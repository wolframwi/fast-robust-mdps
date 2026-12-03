import RobustMDP.L1Roots

/-! # Counting breakpoints of the weighted one-norm dual (Observation 1)

Every zero of a positive-part argument can be charged to a different state
other than a lowest-payoff state. At an effective lower-envelope switch one
of the departing lines has an intermediate slope. If a highest-slope line is
active, every positive part vanishes in a neighborhood and the dual is affine
there, even when several lines switch simultaneously.
-/

open Set Filter
open scoped Topology BigOperators

namespace RobustMDP.L1

variable {S : Type*} [Fintype S] [Nonempty S]

/-- The usual local definition of a piece being affine around an interior point. -/
def AffineAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ m c : ℝ, ∀ᶠ y in 𝓝 x, f y = m * y + c

theorem continuous_envelope (b σ : S → ℝ) : Continuous (envelope b σ) := by
  classical
  unfold envelope
  simp_rw [← Finset.inf'_univ_eq_ciInf]
  exact Continuous.finset_inf'_apply Finset.univ_nonempty (fun _ _ => by fun_prop)

theorem continuous_component (b σ : S → ℝ) (i : S) : Continuous (component b σ i) := by
  unfold component
  exact ((continuous_const.mul continuous_id).sub (continuous_envelope b σ)).sub continuous_const

theorem continuous_dual (b σ n : S → ℝ) (β : ℝ) : Continuous (dual b σ n β) := by
  unfold dual
  have he := continuous_envelope b σ
  fun_prop

private def active (b σ : S → ℝ) (i : S) (x : ℝ) : Prop :=
  b i * x + σ i = envelope b σ x

private def departs (b σ : S → ℝ) (i : S) (x : ℝ) : Prop :=
  active b σ i x ∧ ∃ j, active b σ j x ∧ b j < b i

private theorem departs_unique (b σ : S → ℝ) (i : S) {x y : ℝ}
    (hx : departs b σ i x) (hy : departs b σ i y) : x = y := by
  suffices ∀ {u v : ℝ}, u < v → departs b σ i u → active b σ i v → False by
    rcases lt_trichotomy x y with h | h | h
    · exact (this h hx hy.1).elim
    · exact h
    · exact (this h hy hx.1).elim
  rintro u v huv ⟨hi, j, hj, hji⟩ hv
  have hle := (envelope_min b σ v).choose_spec.2 j
  unfold active at *
  nlinarith [mul_pos (sub_pos.mpr hji) (sub_pos.mpr huv)]

private theorem affine_of_common_slope (b σ : S → ℝ) (x : ℝ)
    (h : ∀ i j, active b σ i x → active b σ j x → b i = b j) : AffineAt (envelope b σ) x := by
  obtain ⟨k, hk, hmin⟩ := envelope_min b σ x
  have hlines (j : S) : ∀ᶠ y in 𝓝 x, b k * y + σ k ≤ b j * y + σ j := by
    by_cases hj : active b σ j x
    · have hb := h k j hk hj
      have hσj : σ k = σ j := by unfold active at hj; rw [hb] at hk; linarith
      exact Eventually.of_forall fun _ => by simp [hb, hσj]
    · have hlt : b k * x + σ k < b j * x + σ j :=
        hk ▸ lt_of_le_of_ne (hmin j) (Ne.symm hj)
      exact ((show ContinuousAt (fun y => b k * y + σ k) x by fun_prop).eventually_lt
        (show ContinuousAt (fun y => b j * y + σ j) x by fun_prop) hlt).mono (fun _ h' => h'.le)
  refine ⟨b k, σ k, (eventually_all.mpr hlines).mono ?_⟩
  intro y hy
  obtain ⟨j, hj, hle⟩ := envelope_min b σ y
  exact le_antisymm (hle k) ((hy j).trans_eq hj)

private theorem affine_dual_of_affine_envelope (b σ n : S → ℝ) (β x : ℝ)
    (he : AffineAt (envelope b σ) x) (hnz : ∀ i, component b σ i x ≠ 0) :
    AffineAt (dual b σ n β) x := by
  classical
  obtain ⟨m, c, ha⟩ := he
  let M := fun i => if 0 < component b σ i x then n i * (b i-m) else 0
  let C := fun i => if 0 < component b σ i x then -n i * (c+σ i) else 0
  have hlin (i) : ∀ᶠ y in 𝓝 x, n i * max (component b σ i y) 0 = M i * y + C i := by
    rcases lt_or_gt_of_ne (hnz i) with h | h
    · have hh := (continuous_component b σ i).continuousAt.eventually_lt continuousAt_const h
      filter_upwards [hh] with y hy
      simp [M, C, max_eq_right hy.le, not_lt.mpr h.le]
    · have hh := continuousAt_const.eventually_lt (continuous_component b σ i).continuousAt h
      filter_upwards [hh, ha] with y hy hey
      rw [max_eq_left hy.le]
      simp only [M, C, if_pos h]
      rw [component, hey]
      ring
  refine ⟨(Reduction.rowPayoff b n - β) - ∑ i, M i, ∑ i, -C i, ?_⟩
  filter_upwards [eventually_all.mpr hlin] with y hy
  change _ - ∑ i, n i * max (component b σ i y) 0 = _
  simp only [hy, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

private theorem affine_dual_of_max_active (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (β x : ℝ) (hx : 0 ≤ x) (k : S) (hmax : ∀ j, b j ≤ b k) (hk : active b σ k x) :
    AffineAt (dual b σ n β) x := by
  have hneg (i : S) : component b σ i x < 0 := by
    unfold component
    unfold active at hk
    nlinarith [mul_le_mul_of_nonneg_right (hmax i) hx, hσ i, hσ k]
  have hev (i : S) : ∀ᶠ y in 𝓝 x, component b σ i y < 0 :=
    (continuous_component b σ i).continuousAt.eventually_lt continuousAt_const (hneg i)
  refine ⟨Reduction.rowPayoff b n - β, 0, ?_⟩
  filter_upwards [eventually_all.mpr hev] with y hy
  change _ - ∑ i, n i * max (component b σ i y) 0 = _
  simp [fun i => max_eq_right (hy i).le]

private noncomputable def representative (P : ℝ → Prop) : ℝ :=
  Classical.epsilon P

private theorem representative_eq {P : ℝ → Prop} {x : ℝ}
    (hx : P x) (hu : ∀ y, P y → y = x) : representative P = x :=
  hu _ (Classical.epsilon_spec (show ∃ y, P y from ⟨x, hx⟩))

/-- Observation 1. For every cap, the continuous dual is locally affine at
every positive multiplier outside a common finite set of at most `2*S-3`
points. Both the exceptional points and their bound are independent of the cap. -/
theorem breakpoint_bound (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hcard : 2 ≤ Fintype.card S) :
    ∃ B : Finset ℝ, B.card ≤ 2 * Fintype.card S - 3 ∧
      ∀ β, Continuous (dual b σ n β) ∧ ∀ x, 0 < x → x ∉ B → AffineAt (dual b σ n β) x := by
  classical
  obtain ⟨lo, _, hlo'⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  obtain ⟨hi, _, hhi'⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hlo (i) : b lo ≤ b i := hlo' i (Finset.mem_univ i)
  have hhi (i) : b i ≤ b hi := hhi' i (Finset.mem_univ i)
  by_cases hconst : b hi = b lo
  · refine ⟨∅, by simp, fun β => ⟨continuous_dual b σ n β, fun x hx _ => ?_⟩⟩
    obtain ⟨k, hk, _⟩ := envelope_min b σ x
    exact affine_dual_of_max_active b σ n hσ β x hx.le k (fun j => (hhi j).trans (hconst ▸ hlo k)) hk
  have hneq : hi ≠ lo := fun h => hconst (congrArg b h)
  let one := Finset.univ.erase lo
  let two := one.erase hi
  let root := fun i => representative (fun x => 0 ≤ x ∧ component b σ i x = 0)
  let crossing := fun i => representative (departs b σ i)
  let B := one.image root ∪ two.image crossing
  refine ⟨B, ?_, ?_⟩
  · have h1 : one.card = Fintype.card S - 1 := Finset.card_erase_of_mem (Finset.mem_univ lo)
    have h2 : two.card = one.card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hneq, Finset.mem_univ hi⟩)
    have hu := Finset.card_union_le (one.image root) (two.image crossing)
    have hr := Finset.card_image_le (f := root) (s := one)
    have hc := Finset.card_image_le (f := crossing) (s := two)
    change (one.image root ∪ two.image crossing).card ≤ _
    omega
  · intro β
    refine ⟨continuous_dual b σ n β, ?_⟩
    intro x hx hB
    by_cases hmax : ∃ k, active b σ k x ∧ b k = b hi
    · obtain ⟨k, hk, he⟩ := hmax
      exact affine_dual_of_max_active b σ n hσ β x hx.le k (fun j => he ▸ hhi j) hk
    have hnz (i) : component b σ i x ≠ 0 := by
      intro hz
      have hil : i ≠ lo := by
        rintro rfl
        obtain ⟨k, hk, _⟩ := envelope_min b σ x
        unfold component at hz
        nlinarith [mul_le_mul_of_nonneg_right (hlo k) hx.le, hσ i, hσ k]
      have hroot : root i = x := representative_eq ⟨hx.le, hz⟩
        (fun y ⟨hy, hyz⟩ => component_root_unique b σ hσ i hy hx.le hyz hz)
      exact hB (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩, hroot⟩))
    have hno (i) : ¬ departs b σ i x := by
      intro hd
      obtain ⟨j, _, hlt⟩ := hd.2
      have hil : i ≠ lo := by rintro rfl; linarith [hlo j]
      have hih : i ≠ hi := by rintro rfl; exact hmax ⟨_, hd.1, rfl⟩
      have hcross : crossing i = x := representative_eq hd (fun y hy => departs_unique b σ i hy hd)
      exact hB (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hih, Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩⟩, hcross⟩))
    apply affine_dual_of_affine_envelope b σ n β x _ hnz
    apply affine_of_common_slope
    intro i j hi hj
    exact le_antisymm (le_of_not_gt (fun h => hno i ⟨hi, j, hj, h⟩))
      (le_of_not_gt (fun h => hno j ⟨hj, i, hi, h⟩))

end RobustMDP.L1
