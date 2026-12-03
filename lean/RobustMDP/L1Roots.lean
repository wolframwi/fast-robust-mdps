import RobustMDP.L1Dual

/-! # Computing the roots used by the weighted one-norm dual (Lemma 2)

The input describes the ordered supporting pieces of the lower envelope,
as delivered by Step 2 and restricted to the nonnegative half-line.
Segment indices are zero-based. The last segment is a ray.
-/

open Set
open scoped BigOperators

namespace RobustMDP.L1

variable {S : Type*} [Fintype S] [Nonempty S]

/-- A representation of the lower envelope on nonnegative multipliers. -/
structure Segments (b σ : S → ℝ) where
  last : ℕ
  key : ℕ → S
  start : ℕ → ℝ
  start_zero : start 0 = 0
  increasing : ∀ j, j < last → start j ≤ start (j+1)
  nonnegative : ∀ j, j ≤ last → 0 ≤ start j
  finite_piece : ∀ j, j < last → ∀ x ∈ Icc (start j) (start (j+1)),
    envelope b σ x = b (key j) * x + σ (key j)
  tail : ∀ x, start last ≤ x → envelope b σ x = b (key last) * x + σ (key last)
  last_slope : ∀ i, b (key last) ≤ b i
  count_le : last + 1 ≤ Fintype.card S

noncomputable def component (b σ : S → ℝ) (i : S) (x : ℝ) : ℝ :=
  b i * x - envelope b σ x - σ i

/-- After a zero of a component, the component is strictly positive. -/
theorem component_pos_after_root (b σ : S → ℝ) (hσ : ∀ j, 0 < σ j) (i : S) {x y : ℝ}
    (hx : 0 ≤ x) (hz : component b σ i x = 0) (hxy : x < y) : 0 < component b σ i y := by
  obtain ⟨j, hj, _⟩ := envelope_min b σ x
  obtain ⟨_, _, he⟩ := envelope_min b σ y
  unfold component at *
  have hslope : b j < b i := by
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hx, hσ i, hσ j]
  nlinarith [he j, mul_pos (sub_pos.mpr hslope) (sub_pos.mpr hxy)]

theorem component_root_unique (b σ : S → ℝ) (hσ : ∀ j, 0 < σ j) (i : S) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : component b σ i x = 0) (h2 : component b σ i y = 0) :
    x = y := by
  rcases lt_trichotomy x y with h | h | h
  · linarith [component_pos_after_root b σ hσ i hx h1 h]
  · exact h
  · linarith [component_pos_after_root b σ hσ i hy h2 h]

private theorem component_neg_zero (b σ : S → ℝ) (hσ : ∀ j, 0 < σ j) (i : S) :
    component b σ i 0 < 0 := by
  obtain ⟨j, hj, _⟩ := envelope_min b σ 0
  simp only [component, mul_zero, zero_sub] at *
  linarith [hσ i, hσ j]

/-- Coordinate evaluation at a stored endpoint uses only its supporting line. -/
def endpoint (b σ : S → ℝ) (seg : Segments b σ) (i : S) (j : ℕ) : ℝ :=
  (b i - b (seg.key j)) * seg.start j - (σ i + σ (seg.key j))

private theorem endpoint_eq (b σ : S → ℝ) (seg : Segments b σ) (i : S) {j : ℕ} (hj : j ≤ seg.last) :
    endpoint b σ seg i j = component b σ i (seg.start j) := by
  have he : envelope b σ (seg.start j) = b (seg.key j) * seg.start j + σ (seg.key j) := by
    rcases hj.lt_or_eq with h | rfl
    · exact seg.finite_piece j h _ ⟨le_rfl, seg.increasing j h⟩
    · exact seg.tail _ le_rfl
  unfold endpoint component
  rw [he]
  ring

/-- Binary search with a bound on iterations. The second result counts sign tests. -/
noncomputable def bisectIndices (f : ℕ → ℝ) (lo hi : ℕ) : ℕ → ℕ × ℕ
  | 0 => (lo, 0)
  | fuel+1 =>
    if hi ≤ lo+1 then (lo, 0) else
      let mid := (lo+hi)/2
      let rest := if f mid ≤ 0 then bisectIndices f mid hi fuel else bisectIndices f lo mid fuel
      (rest.1, rest.2 + 1)

private theorem bisectIndices_spec (f : ℕ → ℝ) (fuel lo hi : ℕ) (hlh : lo < hi)
    (hsize : hi-lo ≤ 2^fuel) (hl : f lo ≤ 0) (hh : 0 ≤ f hi) :
    let result := bisectIndices f lo hi fuel
    lo ≤ result.1 ∧ result.1 < hi ∧ f result.1 ≤ 0 ∧ 0 ≤ f (result.1+1) ∧ result.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    have h : hi = lo + 1 := by simp only [pow_zero] at hsize; omega
    subst hi
    exact ⟨le_rfl, Nat.lt_succ_self lo, hl, hh, le_rfl⟩
  | succ n ih =>
    rw [bisectIndices]
    by_cases hstop : hi ≤ lo+1
    · simp only [if_pos hstop]
      have h : hi = lo+1 := by omega
      subst hi
      exact ⟨le_rfl, by omega, hl, hh, Nat.zero_le _⟩
    · simp only [if_neg hstop]
      let mid := (lo+hi)/2
      have hm₁ : lo < mid := by dsimp [mid]; omega
      have hm₂ : mid < hi := by dsimp [mid]; omega
      rw [pow_succ] at hsize
      by_cases h : f mid ≤ 0
      · have H := ih mid hi hm₂ (by dsimp [mid]; omega) h hh
        simp only [show (lo+hi)/2 = mid by rfl, if_pos h]
        exact ⟨hm₁.le.trans H.1, H.2.1, H.2.2.1, H.2.2.2.1, by omega⟩
      · have H := ih lo mid hm₁ (by dsimp [mid]; omega) hl (le_of_not_ge h)
        simp only [show (lo+hi)/2 = mid by rfl, if_neg h]
        exact ⟨H.1, H.2.1.trans hm₂, H.2.2.1, H.2.2.2.1, by omega⟩

/-- The infinity marker is `none`. The count includes the slope, ray and initial
segment tests, followed by at most one sign test per bisection iteration. -/
noncomputable def findRoot (b σ : S → ℝ) (seg : Segments b σ) (i : S) : Option ℝ × ℕ :=
  let ratio := fun j => (σ i + σ (seg.key j)) / (b i - b (seg.key j))
  let f := endpoint b σ seg i
  if b i = b (seg.key seg.last) then (none, 1) else
  if f seg.last ≤ 0 then (some (ratio seg.last), 2) else
  if 0 ≤ f 1 then (some (ratio 0), 3) else
  let (j, count) := bisectIndices f 1 seg.last (Nat.clog 2 (Fintype.card S))
  (some (ratio j), count+3)

/-- Specification for a root or the infinity marker. -/
def RootResult (b σ : S → ℝ) (i : S) : Option ℝ → Prop
  | none => ∀ x, 0 ≤ x → component b σ i x ≠ 0
  | some r => 0 ≤ r ∧ component b σ i r = 0 ∧
    ∀ x, 0 ≤ x → component b σ i x = 0 → x = r

private theorem root_on_segment (b σ : S → ℝ) (hσ : ∀ j, 0 < σ j) (seg : Segments b σ)
    (i : S) (j : ℕ) (hj : j < seg.last) (hl : endpoint b σ seg i j ≤ 0)
    (hu : 0 ≤ endpoint b σ seg i (j+1)) :
    RootResult b σ i (some ((σ i + σ (seg.key j)) / (b i - b (seg.key j)))) := by
  let m := b i - b (seg.key j)
  let z := σ i + σ (seg.key j)
  let r := z / m
  have hz : 0 < z := add_pos (hσ i) (hσ _)
  have hlo : m * seg.start j ≤ z := by exact sub_nonpos.mp hl
  have hhi : z ≤ m * seg.start (j+1) := by
    rw [endpoint_eq _ _ _ _ (by omega)] at hu
    unfold component at hu
    rw [seg.finite_piece j hj _ ⟨seg.increasing j hj, le_rfl⟩] at hu
    dsimp [z,m]; linarith
  have hm : 0 < m := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (seg.nonnegative (j+1) (by omega))
    linarith
  have hr : 0 ≤ r := (div_pos hz hm).le
  have hrl : seg.start j ≤ r := (le_div_iff₀ hm).2 (by linarith only [hlo, mul_comm m (seg.start j)])
  have hru : r ≤ seg.start (j+1) := (div_le_iff₀ hm).2 (by linarith only [hhi, mul_comm m (seg.start (j+1))])
  have hrzero : component b σ i r = 0 := by
    unfold component
    rw [seg.finite_piece j hj _ ⟨hrl, hru⟩]
    have he : r * m = z := div_mul_cancel₀ _ hm.ne'
    dsimp [m,z] at he
    nlinarith
  exact ⟨hr, hrzero, fun x hx hx0 => component_root_unique b σ hσ i hx hr hx0 hrzero⟩

/-- Per component, the procedure returns all nonnegative roots and uses at most
three endpoint/slope tests plus the ceiling of the base-two logarithm of S. -/
theorem findRoot_spec (b σ : S → ℝ) (hσ : ∀ j, 0 < σ j) (seg : Segments b σ) (i : S) :
    RootResult b σ i (findRoot b σ seg i).1 ∧
      (findRoot b σ seg i).2 ≤ Nat.clog 2 (Fintype.card S) + 3 := by
  classical
  let f := endpoint b σ seg i
  have h0 : f 0 < 0 := by
    rw [show f 0 = _ from endpoint_eq b σ seg i (Nat.zero_le _), seg.start_zero]
    exact component_neg_zero b σ hσ i
  by_cases hmin : b i = b (seg.key seg.last)
  · simp only [findRoot, if_pos hmin, RootResult]
    refine ⟨?_, by omega⟩
    intro x hx hz
    obtain ⟨j, he, _⟩ := envelope_min b σ x
    have hc : b i ≤ b j := hmin ▸ seg.last_slope j
    unfold component at hz
    nlinarith [mul_le_mul_of_nonneg_right hc hx, hσ j, hσ i]
  · simp only [findRoot, if_neg hmin]
    by_cases htail : f seg.last ≤ 0
    · simp only [show endpoint b σ seg i seg.last ≤ 0 from htail, if_true]
      refine ⟨?_, by omega⟩
      let m := b i - b (seg.key seg.last)
      let z := σ i + σ (seg.key seg.last)
      let r := z / m
      have hm : 0 < m := sub_pos.mpr (lt_of_le_of_ne (seg.last_slope i) (Ne.symm hmin))
      have hr : 0 ≤ r := (div_pos (add_pos (hσ i) (hσ _)) hm).le
      have hrl : seg.start seg.last ≤ r := by
        apply (le_div_iff₀ hm).2
        change m * seg.start seg.last - z ≤ 0 at htail
        linarith only [htail, mul_comm m (seg.start seg.last)]
      have hz : component b σ i r = 0 := by
        unfold component
        rw [seg.tail _ hrl]
        have he : r * m = z := div_mul_cancel₀ _ hm.ne'
        dsimp [m,z] at he
        nlinarith
      exact ⟨hr, hz, fun x hx hx0 => component_root_unique b σ hσ i hx hr hx0 hz⟩
    · have hlast : 0 < f seg.last := lt_of_not_ge htail
      have hlast_pos : 0 < seg.last := by
        by_contra h
        have hz : seg.last = 0 := by omega
        rw [hz] at hlast
        linarith
      simp only [show ¬ endpoint b σ seg i seg.last ≤ 0 from htail, if_false]
      by_cases hfirst : 0 ≤ f 1
      · simp only [show 0 ≤ endpoint b σ seg i 1 from hfirst, if_true]
        exact ⟨root_on_segment b σ hσ seg i 0 hlast_pos h0.le hfirst, by omega⟩
      · simp only [show ¬ 0 ≤ endpoint b σ seg i 1 from hfirst, if_false]
        have htwo : 1 < seg.last := by
          by_contra h
          have he : seg.last = 1 := by omega
          rw [he] at hlast
          linarith
        have hlen := seg.count_le
        have hpow := Nat.le_pow_clog (b := 2) (by decide) (Fintype.card S)
        obtain ⟨_, hj, hl, hu, hlen'⟩ := bisectIndices_spec f (Nat.clog 2 (Fintype.card S))
          1 seg.last htwo (by omega) (le_of_not_ge hfirst) hlast.le
        exact ⟨root_on_segment b σ hσ seg i _ hj hl hu, Nat.add_le_add_right hlen' 3⟩

theorem findAllRoots_test_bound (b σ : S → ℝ) (hσ : ∀ j, 0 < σ j) (seg : Segments b σ) :
    (∑ i, (findRoot b σ seg i).2) ≤ Fintype.card S * (Nat.clog 2 (Fintype.card S) + 3) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (findRoot_spec b σ hσ seg i).2)

end RobustMDP.L1
