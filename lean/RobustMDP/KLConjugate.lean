import RobustMDP.KullbackLeibler
import RobustMDP.PhiDivergence

/-! # Eliminating the KL conjugate and the mass multiplier in Proposition 6 -/

namespace RobustMDP.KLConjugate

open Set Real InformationTheory RobustMDP.PhiDuality
open scoped BigOperators
variable {S : Type*} [Fintype S] [Nonempty S]

theorem generator_conjugate (y : ℝ) : conjugate (Ici 0) klFun y (exp y-1) := by
  apply IsGreatest.isLUB
  refine ⟨⟨exp y,(exp_pos y).le,by dsimp; rw [klFun_apply,log_exp]; ring⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change (0 : ℝ) ≤ x at hx
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [klFun_apply,(exp_pos y).le]
  · have h := log_le_sub_one_of_pos (div_pos (exp_pos y) hx)
    rw [log_div (exp_pos y).ne' hx.ne',log_exp] at h
    have hh := mul_le_mul_of_nonneg_right h hx.le
    simp only [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at hh
    dsimp only
    rw [klFun_apply]
    linarith

noncomputable def biValue (q b : S → ℝ) (β a z : ℝ) := -β*a + z - ∑ i, q i*(exp (z-a*b i)-1)

omit [Nonempty S] in
theorem biValue_formula {q : S → ℝ} (hs : ∑ i, q i=1) (b : S → ℝ) (β a z : ℝ) :
    biValue q b β a z = 1-β*a+z-exp z * KL.partition q b a := by
  unfold biValue KL.partition
  have he (i : S) : q i*(exp (z-a*b i)-1) = exp z*(q i*exp (-a*b i))-q i := by
    rw [show z-a*b i = z+-a*b i by ring,exp_add]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, hs, Finset.mul_sum]
  ring

/-- Maximizing the conjugate dual over the free mass multiplier produces
the paper's logarithmic objective at every fixed payoff multiplier. -/
theorem eliminate_mass {q : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i=1)
    (b : S → ℝ) (β a : ℝ) :
    biValue q b β a (-log (KL.partition q b a)) = KL.dual q b β a ∧
      ∀ z, biValue q b β a z ≤ KL.dual q b β a := by
  have hZ := KL.partition_pos hq b a
  constructor
  · rw [biValue_formula hs,exp_neg,exp_log hZ,inv_mul_cancel₀ hZ.ne',KL.dual]
    ring
  · intro z
    have h := log_le_sub_one_of_pos (mul_pos (exp_pos z) hZ)
    rw [log_mul (exp_pos z).ne' hZ.ne',log_exp] at h
    rw [biValue_formula hs,KL.dual]
    linarith

end RobustMDP.KLConjugate
