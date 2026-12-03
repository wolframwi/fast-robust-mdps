import Mathlib

/-! # Bisection and accuracy certificates in Theorems 1, 6 and 7 -/

namespace RobustMDP.Bisection

/-- Endpoints after exactly `n` calls to the midpoint decision procedure. -/
noncomputable def bracket (goRight : ℝ → Bool) (l u : ℝ) : ℕ → ℝ × ℝ
  | 0 => (l, u)
  | n + 1 =>
    let p := bracket goRight l u n
    let mid := (p.1 + p.2) / 2
    if goRight mid then (mid, p.2) else (p.1, mid)

theorem bracket_width (goRight : ℝ → Bool) (l u : ℝ) (n : ℕ) :
    (bracket goRight l u n).2 - (bracket goRight l u n).1 = (u - l) / 2 ^ n := by
  induction n with
  | zero => simp [bracket]
  | succ n ih =>
    rw [bracket]
    split <;> rw [pow_succ, div_mul_eq_div_div, ← ih] <;> ring

/-- A decision only needs to be correct on the original search interval. -/
theorem bracket_contains (goRight : ℝ → Bool) {l u x : ℝ}
    (hx : x ∈ Set.Icc l u)
    (hr : ∀ m ∈ Set.Icc l u, goRight m = true → m ≤ x)
    (hl : ∀ m ∈ Set.Icc l u, goRight m = false → x ≤ m) (n : ℕ) :
    l ≤ (bracket goRight l u n).1 ∧ (bracket goRight l u n).1 ≤ x ∧
      x ≤ (bracket goRight l u n).2 ∧ (bracket goRight l u n).2 ≤ u := by
  induction n with
  | zero => exact ⟨le_rfl, hx.1, hx.2, le_rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    let m := ((bracket goRight l u n).1 + (bracket goRight l u n).2) / 2
    have hm : m ∈ Set.Icc l u := by constructor <;> dsimp [m] <;> linarith
    cases h : goRight m with
    | false =>
      have hm' := h
      dsimp [m] at hm'
      simpa [bracket, hm', m] using (show l ≤ (bracket goRight l u n).1 ∧
            (bracket goRight l u n).1 ≤ x ∧ x ≤ m ∧ m ≤ u from
              ⟨h₁, h₂, hl m hm h, hm.2⟩)
    | true =>
      have hm' := h
      dsimp [m] at hm'
      simpa [bracket, hm', m] using (show l ≤ m ∧ m ≤ x ∧ x ≤ (bracket goRight l u n).2 ∧
            (bracket goRight l u n).2 ≤ u from ⟨hm.1, hr m hm h, h₃, h₄⟩)

/-- The lower endpoint certifies the optimal value when its supporting
line has slope at most `M`. This applies also to an endpoint maximizer. -/
theorem objective_certificate (f : ℝ → ℝ) {l u x slope M δ : ℝ}
    (hl : l ≤ x) (hu : x ≤ u) (hoptimal : f l ≤ f x)
    (htangent : f x ≤ f l + slope * (x - l)) (hs : slope ≤ M)
    (hM : 0 ≤ M) (hwidth : M * (u - l) ≤ δ) :
    f l ≤ f x ∧ f x ≤ f l + M * (u - l) ∧ M * (u - l) ≤ δ := by
  refine ⟨hoptimal, htangent.trans (add_le_add (le_refl _) ?_), hwidth⟩
  exact (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hl)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hu l) hM)

/-- The shared-budget ambiguity band used for early termination in Theorem 1. -/
theorem early_stop_error {ε R k : ℝ} (hε : 0 < ε) (hR : 0 < R) (hk : 0 < k) :
    let e := ε * k / (2 * R + ε)
    0 < k - e ∧ (1 - (k - e) / (k + e)) * R < ε := by
  let e := ε * k / (2 * R + ε)
  change 0 < k - e ∧ (1 - (k - e) / (k + e)) * R < ε
  have hd : 0 < 2 * R + ε := by positivity
  have he : 0 < e := div_pos (mul_pos hε hk) hd
  have hident : e * (2 * R + ε) = ε * k := div_mul_cancel₀ _ hd.ne'
  constructor
  · change 0 < k - ε * k / (2 * R + ε)
    apply sub_pos.mpr
    apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos hk hR]
  · have hs : 0 < k + e := add_pos hk he
    have hh : 1 - (k - e) / (k + e) = 2 * e / (k + e) := by
      field_simp
      ring
    rw [hh, div_mul_eq_mul_div]
    apply (div_lt_iff₀ hs).2
    nlinarith [mul_pos he hε]

end RobustMDP.Bisection
