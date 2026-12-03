import RobustMDP.Bisection

/-! # Certificates for midpoint searches on a concave dual objective

A supporting slope at every queried point suffices. This also handles a flat
interval of maximizers and an optimum at the right endpoint. The upper bound
only uses the supporting line at the lower endpoint.
-/

namespace RobustMDP.Bisection

open Set

/-- The endpoints of the interval after `n` midpoint slope tests contain a
global maximizer on the domain whenever the initial endpoints do. -/
theorem preserves_max (D : Set ℝ) (f s : ℝ → ℝ) (l u : ℝ)
    (hdom : Icc l u ⊆ D)
    (hinit : ∃ x ∈ Icc l u, ∀ y ∈ D, f y ≤ f x)
    (hs : ∀ m ∈ Icc l u, ∀ y ∈ D, f y ≤ f m + s m * (y - m)) (n : ℕ) :
    let p := bracket (fun m => decide (0 < s m)) l u n
    l ≤ p.1 ∧ p.2 ≤ u ∧ ∃ x ∈ Icc p.1 p.2, ∀ y ∈ D, f y ≤ f x := by
  classical
  induction n with
  | zero => exact ⟨le_rfl, le_rfl, hinit⟩
  | succ n ih =>
    let p := bracket (fun m => decide (0 < s m)) l u n
    change l ≤ p.1 ∧ p.2 ≤ u ∧ _ at ih
    obtain ⟨hl, hu, x, hx, hmax⟩ := ih
    change x ∈ Icc p.1 p.2 at hx
    let m := (p.1 + p.2) / 2
    have hml : p.1 ≤ m := by dsimp [m]; linarith [hx.1, hx.2]
    have hmu : m ≤ p.2 := by dsimp [m]; linarith [hx.1, hx.2]
    have hm : m ∈ Icc l u := ⟨hl.trans hml, hmu.trans hu⟩
    have hxd : x ∈ D := hdom ⟨hl.trans hx.1, hx.2.trans hu⟩
    have hlow := hmax m (hdom hm)
    have ht := hs m hm x hxd
    change let p' := if decide (0 < s m) then (m, p.2) else (p.1, m)
           l ≤ p'.1 ∧ p'.2 ≤ u ∧ ∃ x ∈ Icc p'.1 p'.2, ∀ y ∈ D, f y ≤ f x
    rcases lt_trichotomy (s m) 0 with hneg | heq | hpos
    · have hxm : x ≤ m := by
        by_contra! h
        linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr h)]
      simp only [decide_eq_true_eq, if_neg (not_lt.mpr hneg.le)]
      exact ⟨hl, hm.2, x, ⟨hx.1, hxm⟩, hmax⟩
    · simp only [decide_eq_true_eq, heq, lt_irrefl, if_false]
      refine ⟨hl, hm.2, m, ⟨hml, le_rfl⟩, fun y hy => ?_⟩
      simpa [heq] using hs m hm y hy
    · have hmx : m ≤ x := by
        by_contra! h
        linarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)]
      simp only [decide_eq_true_eq, if_pos hpos]
      exact ⟨hm.1, hu, x, ⟨hmx, hx.2⟩, hmax⟩

/-- The dual value lies in this interval of width `M * (u-l) / 2^n` after
exactly `n` midpoint decisions. -/
theorem value_interval (D : Set ℝ) (f s : ℝ → ℝ) (l u : ℝ)
    (hdom : Icc l u ⊆ D)
    (hinit : ∃ x ∈ Icc l u, ∀ y ∈ D, f y ≤ f x)
    (hs : ∀ m ∈ Icc l u, ∀ y ∈ D, f y ≤ f m + s m * (y - m))
    {M : ℝ} (hM : 0 ≤ M) (hsM : ∀ m ∈ Icc l u, s m ≤ M) (n : ℕ) :
    let p := bracket (fun m => decide (0 < s m)) l u n
    ∃ x ∈ D, (∀ y ∈ D, f y ≤ f x) ∧ f p.1 ≤ f x ∧
      f x ≤ f p.1 + M * ((u - l) / 2 ^ n) := by
  let p := bracket (fun m => decide (0 < s m)) l u n
  obtain ⟨hl, hu, x, hx, ho⟩ := preserves_max D f s l u hdom hinit hs n
  change x ∈ Icc p.1 p.2 at hx
  have hxd := hdom (show x ∈ Icc l u from ⟨hl.trans hx.1, hx.2.trans hu⟩)
  have hp : p.1 ∈ Icc l u := ⟨hl, hx.1.trans (hx.2.trans hu)⟩
  refine ⟨x, hxd, ho, ho _ (hdom hp), ?_⟩
  rw [← bracket_width (fun m => decide (0 < s m)) l u n]
  exact (objective_certificate f hx.1 hx.2 (ho _ (hdom hp))
    (hs p.1 hp x hxd) (hsM p.1 hp) hM le_rfl).2.1

/-- The endpoints of the interval after `n` midpoint slope tests contain a
global maximizer on the domain whenever the initial endpoints do. -/
theorem preserves_max_Ico (D : Set ℝ) (f s : ℝ → ℝ) (l u : ℝ)
    (hlt : l < u) (hdom : Ico l u ⊆ D)
    (hinit : ∃ x ∈ Icc l u, x ∈ D ∧ ∀ y ∈ D, f y ≤ f x)
    (hs : ∀ m ∈ Ico l u, ∀ y ∈ D, f y ≤ f m + s m * (y - m)) (n : ℕ) :
    let p := bracket (fun m => decide (0 < s m)) l u n
    l ≤ p.1 ∧ p.2 ≤ u ∧ p.1 < p.2 ∧ ∃ x ∈ Icc p.1 p.2, x ∈ D ∧ ∀ y ∈ D, f y ≤ f x := by
  classical
  induction n with
  | zero => exact ⟨le_rfl, le_rfl, hlt, hinit⟩
  | succ n ih =>
    let p := bracket (fun m => decide (0 < s m)) l u n
    change l ≤ p.1 ∧ p.2 ≤ u ∧ _ at ih
    obtain ⟨hl, hu, hstrict, x, hx, hxd, hmax⟩ := ih
    change x ∈ Icc p.1 p.2 at hx
    let m := (p.1 + p.2) / 2
    have hml : p.1 < m := by dsimp [m]; linarith
    have hmu : m < p.2 := by dsimp [m]; linarith
    have hm : m ∈ Ico l u := ⟨hl.trans hml.le, hmu.trans_le hu⟩
    have hlow := hmax m (hdom hm)
    have ht := hs m hm x hxd
    change let p' := if decide (0 < s m) then (m, p.2) else (p.1, m)
           l ≤ p'.1 ∧ p'.2 ≤ u ∧ p'.1 < p'.2 ∧ ∃ x ∈ Icc p'.1 p'.2, x ∈ D ∧ ∀ y ∈ D, f y ≤ f x
    rcases lt_trichotomy (s m) 0 with hneg | heq | hpos
    · have hxm : x ≤ m := by
        by_contra! h
        linarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr h)]
      simp only [decide_eq_true_eq, if_neg (not_lt.mpr hneg.le)]
      exact ⟨hl, hm.2.le, hml, x, ⟨hx.1, hxm⟩, hxd, hmax⟩
    · simp only [decide_eq_true_eq, heq, lt_irrefl, if_false]
      refine ⟨hl, hm.2.le, hml, m, ⟨hml.le, le_rfl⟩, hdom hm, fun y hy => ?_⟩
      simpa [heq] using hs m hm y hy
    · have hmx : m ≤ x := by
        by_contra! h
        linarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)]
      simp only [decide_eq_true_eq, if_pos hpos]
      exact ⟨hm.1, hu, hmu, x, ⟨hmx, hx.2⟩, hxd, hmax⟩

/-- The dual value lies in this interval of width `M * (u-l) / 2^n` after
exactly `n` midpoint decisions. -/
theorem value_interval_Ico (D : Set ℝ) (f s : ℝ → ℝ) (l u : ℝ)
    (hlt : l < u) (hdom : Ico l u ⊆ D)
    (hinit : ∃ x ∈ Icc l u, x ∈ D ∧ ∀ y ∈ D, f y ≤ f x)
    (hs : ∀ m ∈ Ico l u, ∀ y ∈ D, f y ≤ f m + s m * (y - m))
    {M : ℝ} (hM : 0 ≤ M) (hsM : ∀ m ∈ Ico l u, s m ≤ M) (n : ℕ) :
    let p := bracket (fun m => decide (0 < s m)) l u n
    ∃ x ∈ D, (∀ y ∈ D, f y ≤ f x) ∧ f p.1 ≤ f x ∧
      f x ≤ f p.1 + M * ((u - l) / 2 ^ n) := by
  let p := bracket (fun m => decide (0 < s m)) l u n
  obtain ⟨hl, hu, hstrict, x, hx, hxd, ho⟩ := preserves_max_Ico D f s l u hlt hdom hinit hs n
  change x ∈ Icc p.1 p.2 at hx
  have hp : p.1 ∈ Ico l u := ⟨hl, hstrict.trans_le hu⟩
  refine ⟨x, hxd, ho, ho _ (hdom hp), ?_⟩
  rw [← bracket_width (fun m => decide (0 < s m)) l u n]
  exact (objective_certificate f hx.1 hx.2 (ho _ (hdom hp))
    (hs p.1 hp x hxd) (hsM p.1 hp) hM le_rfl).2.1

/-- Natural-number ceiling gives zero halvings if the initial interval
already meets the tolerance. -/
noncomputable def steps (scale δ : ℝ) : ℕ := ⌈Real.logb 2 (scale / δ)⌉₊

theorem steps_suffice {scale δ : ℝ} (hδ : 0 < δ) :
    scale / 2 ^ steps scale δ ≤ δ := by
  apply (div_le_iff₀ (by positivity)).2
  by_cases h : 0 < scale
  · have hl := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) (div_pos h hδ)).mp
      (Nat.le_ceil (Real.logb 2 (scale / δ)))
    rw [Real.rpow_natCast] at hl
    exact (div_le_iff₀ hδ).mp hl |> fun h' => by simpa [steps, mul_comm δ] using h'
  · exact (le_of_not_gt h).trans (by positivity)

/-- Fewer halvings suffice when the initial bracket is shorter. -/
theorem steps_mono {x y δ : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hδ : 0 < δ) :
    steps x δ ≤ steps y δ := by
  rcases hx.eq_or_lt with hz | h
  · simp [← hz, steps, Real.logb]
  · exact Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
      (div_pos h hδ) (div_le_div_of_nonneg_right hxy hδ.le))

/-- If at least one test is needed, the last width exceeds half the tolerance.
Thus every midpoint at which a projection is requested has strict feasibility
slack above the initial lower endpoint. -/
theorem steps_minimal {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (n : ℕ)
    (hn : n < steps x δ) : δ < x / 2^n := by
  have hn' : (n : ℝ) < Real.logb 2 (x/δ) := Nat.lt_ceil.mp hn
  have hr := (Real.lt_logb_iff_rpow_lt (by norm_num : 1 < (2 : ℝ)) (div_pos hx hδ)).1 hn'
  rw [Real.rpow_natCast, lt_div_iff₀ hδ] at hr
  exact (lt_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hr)

end RobustMDP.Bisection
