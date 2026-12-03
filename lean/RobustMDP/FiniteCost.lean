import Mathlib

namespace RobustMDP.FiniteCost

open scoped NNReal ENNReal BigOperators

/-- Components of a finite budget and their sum can safely be read as reals. -/
theorem budget_toReal {A : Type*} [Fintype A] {f : A → ℝ≥0∞} {κ : ℝ≥0}
    (h : (∑ a, f a) ≤ (κ : ℝ≥0∞)) :
    (∀ a, f a ≠ ⊤) ∧ (∑ a, (f a).toReal) ≤ (κ : ℝ) := by
  have hf (a : A) : f a ≠ ⊤ := by
    have hle : f a ≤ ∑ i, f i :=
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)
    exact (lt_of_le_of_lt (hle.trans h) ENNReal.coe_lt_top).ne
  refine ⟨hf, ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.coe_ne_top h
  simpa only [ENNReal.toReal_sum (fun a _ => hf a), ENNReal.coe_toReal] using hr

end RobustMDP.FiniteCost
