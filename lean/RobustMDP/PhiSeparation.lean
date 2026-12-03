import Mathlib

/-! # Scalar separation for the inequality and mass constraints in Proposition 5

Convex mixing of two candidate rows gives an intermediate row with exactly
the interpolated constraint coordinate and at most the interpolated cost.
The slope of a supporting line is the supremum of the left secant slopes.
-/

namespace RobustMDP.PhiSeparation

open Set

variable {X : Type*}

def Mixing (m f : X → ℝ) : Prop :=
  ∀ x y (u v : ℝ), 0 ≤ u → 0 ≤ v → u + v = 1 →
    ∃ z, m z = u * m x + v * m y ∧ f z ≤ u * f x + v * f y

private def leftSecants (m f : X → ℝ) (k V : ℝ) : Set ℝ :=
  {s | ∃ x, m x < k ∧ s = (V - f x) / (k - m x)}

private theorem adjacent {m f : X → ℝ} {k V : ℝ} (hm : Mixing m f)
    (hval : ∀ z, m z = k → V ≤ f z) {x y : X} (hx : m x < k) (hy : k < m y) :
    (V - f x) / (k - m x) ≤ (f y - V) / (m y - k) := by
  let D := m y - m x
  have hd : 0 < D := sub_pos.mpr (hx.trans hy)
  let u := (m y - k) / D
  let v := (k - m x) / D
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.le) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.le) hd.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [← add_div, div_eq_iff hd.ne']
    dsimp [D]
    ring
  obtain ⟨z, hz, hcost⟩ := hm x y u v hu hv huv
  have hcoord : m z = k := by
    rw [hz]
    dsimp [u, v]
    field_simp [hd.ne']
    dsimp [D]
    ring
  have h := (hval z hcoord).trans hcost
  have hweighted : V * D ≤ (m y - k) * f x + (k - m x) * f y := by
    calc
      V * D ≤ (u * f x + v * f y) * D := mul_le_mul_of_nonneg_right h hd.le
      _ = _ := by dsimp [u, v]; field_simp [hd.ne']
  rw [div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  dsimp [D] at hweighted
  linarith

private theorem supports {m f : X → ℝ} {k V : ℝ} (hm : Mixing m f)
    (hval : ∀ z, m z = k → V ≤ f z) (hl : ∃ x, m x < k)
    (hb : BddAbove (leftSecants m f k V)) :
    ∀ x, V + sSup (leftSecants m f k V) * (m x - k) ≤ f x := by
  obtain ⟨l, hleft⟩ := hl
  have hn : (leftSecants m f k V).Nonempty := ⟨_, l, hleft, rfl⟩
  intro x
  rcases lt_trichotomy (m x) k with h | h | h
  · have hsec := le_csSup hb (show (V - f x) / (k - m x) ∈ leftSecants m f k V
      from ⟨x, h, rfl⟩)
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hsec
    linarith
  · simpa [h] using hval x h
  · have hu : sSup (leftSecants m f k V) ≤ (f x - V) / (m x - k) := by
      apply csSup_le hn
      rintro _ ⟨y, hy, rfl⟩
      exact adjacent hm hval hy h
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hu
    linarith

/-- A lower bound at one equality slice extends to an affine lower bound at every row. -/
theorem equality_support {m f : X → ℝ} {k V : ℝ} (hm : Mixing m f)
    (hval : ∀ z, m z = k → V ≤ f z) (hl : ∃ x, m x < k) (hr : ∃ y, k < m y) :
    ∃ ζ : ℝ, ∀ x, V + ζ * (m x - k) ≤ f x := by
  obtain ⟨y, hy⟩ := hr
  refine ⟨_, supports hm hval hl ⟨(f y - V) / (m y - k), ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact adjacent hm hval hx hy

/-- For an upper-bound constraint the outward multiplier is nonnegative. -/
theorem inequality_support {m f : X → ℝ} {k V : ℝ} (hm : Mixing m f)
    (hval : ∀ z, m z ≤ k → V ≤ f z) (hl : ∃ x, m x < k) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ x, V ≤ f x + α * (m x - k) := by
  have hb : 0 ∈ upperBounds (leftSecants m f k V) := by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hval x hx.le)) (sub_nonneg.mpr hx.le)
  obtain ⟨l, hleft⟩ := hl
  have hn : (leftSecants m f k V).Nonempty := ⟨_, l, hleft, rfl⟩
  refine ⟨-sSup (leftSecants m f k V), neg_nonneg.mpr (csSup_le hn hb), fun x => ?_⟩
  have h := supports hm (fun z hz => hval z hz.le) ⟨l, hleft⟩ ⟨0, hb⟩ x
  linarith

end RobustMDP.PhiSeparation
