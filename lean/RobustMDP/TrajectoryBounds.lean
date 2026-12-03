import Mathlib

/-! # Discounted reward lost when a simulated trajectory is truncated -/

namespace RobustMDP.TrajectoryBounds

open Real
open scoped BigOperators

/-- The estimate is pathwise and applies to every stochastic sampling rule
whose realized rewards lie between zero and the given upper bound. -/
theorem discounted_tail (r : ℕ → ℝ) (R γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hr : ∀ n, 0 ≤ r n ∧ r n ≤ R) (T : ℕ) :
    let loss := (∑' n : ℕ, γ^n*r n) - ∑ n ∈ Finset.range T, γ^n*r n
    0 ≤ loss ∧ loss ≤ γ^T*(R/(1-γ)) := by
  let f := fun n : ℕ => γ^n * r n
  have hnn (n : ℕ) : 0 ≤ f n := mul_nonneg (pow_nonneg hγ n) (hr n).1
  have hle (n : ℕ) : f n ≤ γ^n*R := mul_le_mul_of_nonneg_left (hr n).2 (pow_nonneg hγ n)
  have hg := summable_geometric_of_lt_one hγ hlt
  have hf : Summable f := Summable.of_nonneg_of_le hnn hle (hg.mul_right R)
  have ht := hf.sum_add_tsum_nat_add T
  have hshift (n : ℕ) : f (n+T) ≤ γ^n * (γ^T*R) := (hle (n+T)).trans_eq (by rw [pow_add]; ring)
  have hu := ((summable_nat_add_iff T).2 hf).tsum_le_tsum hshift (hg.mul_right (γ^T*R))
  rw [tsum_mul_right,tsum_geometric_of_lt_one hγ hlt] at hu
  have he : (∑' n, f n) - ∑ n ∈ Finset.range T, f n = ∑' n, f (n+T) := by linarith
  change 0 ≤ (∑' n, f n) - ∑ n ∈ Finset.range T, f n ∧ _
  rw [he]
  exact ⟨tsum_nonneg fun n => hnn (n+T),hu.trans_eq (by ring)⟩

/-- The logarithmic truncation horizon used in the paper. -/
theorem horizon_suffices {R γ ε : ℝ} (hR : 0 < R) (hγ : 0 < γ) (hlt : γ < 1) (hε : 0 < ε)
    (T : ℕ) (hT : log (R/ε) / log (1/γ) ≤ T) : γ^T*R ≤ ε := by
  have hlog : 0 < log (1/γ) := log_pos ((one_lt_div hγ).2 hlt)
  have h := (div_le_iff₀ hlog).1 hT
  rw [log_div hR.ne' hε.ne',one_div,log_inv] at h
  apply (log_le_log_iff (mul_pos (pow_pos hγ T) hR) hε).1
  rw [log_mul (pow_pos hγ T).ne' hR.ne',log_pow]
  linarith

end RobustMDP.TrajectoryBounds
