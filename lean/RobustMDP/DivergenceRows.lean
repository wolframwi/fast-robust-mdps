import RobustMDP.KLSupport
import RobustMDP.BurgProjection

/-! # The sparse KL and Burg rows obey the Bellman deviation assumptions -/

namespace RobustMDP.DivergenceRows

open Set Real InformationTheory RobustMDP.Reduction RobustMDP.PhiProjection
open scoped BigOperators ENNReal
variable {S : Type*} [Fintype S]

private theorem component_mix (F : ℝ → ℝ≥0∞)
    (hc : ConvexOn ℝ (dom F) (fun t => (F t).toReal))
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    F (u*x+v*y) ≤ ENNReal.ofReal u * F x + ENNReal.ofReal v * F y := by
  rcases hu.eq_or_lt with rfl | hu
  · simp_all
  rcases hv.eq_or_lt with rfl | hv
  · simp_all
  by_cases hfx : F x = ⊤
  · simp [hfx, ENNReal.ofReal_ne_zero_iff.mpr hu]
  by_cases hfy : F y = ⊤
  · simp [hfy, ENNReal.ofReal_ne_zero_iff.mpr hv]
  have hdx : x ∈ dom F := ⟨hx,lt_top_iff_ne_top.2 hfx⟩
  have hdy : y ∈ dom F := ⟨hy,lt_top_iff_ne_top.2 hfy⟩
  have hdz := hc.1 hdx hdy hu.le hv.le hs
  have hu' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := u)) hfx
  have hv' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := v)) hfy
  apply (ENNReal.toReal_le_toReal hdz.2.ne (ENNReal.add_ne_top.2 ⟨hu',hv'⟩)).mp
  simpa only [ENNReal.toReal_add hu' hv',ENNReal.toReal_mul,ENNReal.toReal_ofReal hu.le,
    ENNReal.toReal_ofReal hv.le,smul_eq_mul] using hc.2 hdx hdy hu.le hv.le hs

private theorem separable_convex (F : S → ℝ → ℝ≥0∞)
    (hc : ∀ i, ConvexOn ℝ (dom (F i)) (fun t => (F i t).toReal)) : RowConvex (deviation F) := by
  intro x hx y hy u v hu hv huv
  unfold deviation
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => component_mix (F i) (hc i) (hx.1 i) (hy.1 i) hu hv huv

private theorem separable_lsc (F : S → ℝ → ℝ≥0∞) (hl : ∀ i, LowerSemicontinuousOn (F i) (Ici 0)) :
    LowerSemicontinuousOn (deviation F) (stdSimplex ℝ S) :=
  lowerSemicontinuousOn_sum fun i _ => (hl i).comp (continuous_apply i).continuousOn (fun _ hp => hp.1 i)

/-- All three Bellman assumptions for Burg when nominal states can have zero
probability. A zero nominal coordinate can gain finite positive mass. -/
theorem burg_row {q : S → ℝ} (hq : q ∈ stdSimplex ℝ S) :
    let d := deviation (fun i => BurgEntropy.fee (q i))
    d q = 0 ∧ LowerSemicontinuousOn d (stdSimplex ℝ S) ∧ RowConvex d := by
  refine ⟨Finset.sum_eq_zero (fun i _ => ?_),separable_lsc _ (fun i => ?_),
    separable_convex _ (fun i => BurgProjection.fee_convex (hq.1 i))⟩
  · by_cases h : q i = 0
    · simp [BurgEntropy.fee,h]
    · simp [BurgEntropy.fee,PhiDivergence.fee,BurgEntropy.generator,h]
  · rcases (hq.1 i).eq_or_lt with hz | hz
    · have he : BurgEntropy.fee (q i) = ENNReal.ofReal := by funext x; simp [BurgEntropy.fee,← hz]
      rw [he]
      exact ENNReal.continuous_ofReal.continuousOn.lowerSemicontinuousOn
    · have he : BurgEntropy.fee (q i) = PhiDivergence.fee BurgEntropy.generator (q i) := by
        funext x; simp [BurgEntropy.fee,hz.ne']
      rw [he]
      exact PhiDivergence.fee_lsc hz BurgEntropy.generator_lsc

private noncomputable def klFee (q p : ℝ) : ℝ≥0∞ :=
  if q=0 then (if p=0 then 0 else ⊤) else ENNReal.ofReal (q*klFun (p/q))

private theorem kl_lsc {q : ℝ} : LowerSemicontinuousOn (klFee q) (Ici 0) := by
  by_cases h : q=0
  · subst q
    apply LowerSemicontinuous.lowerSemicontinuousOn
    apply lowerSemicontinuous_iff_isClosed_preimage.2
    intro k
    by_cases hk : k=⊤
    · simp [hk]
    · have he : klFee 0 ⁻¹' Iic k = {0} := by
        ext x
        by_cases hx : x=0 <;> simp [klFee,hx,hk,Set.mem_preimage]
      rw [he]
      exact isClosed_singleton
  · have hc : Continuous (fun p : ℝ => ENNReal.ofReal (q*klFun (p/q))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul
        (continuous_klFun.comp (continuous_id.div_const q)))
    have he : klFee q = (fun p => ENNReal.ofReal (q*klFun (p/q))) := by funext p; simp [klFee,h]
    rw [he]
    exact hc.continuousOn.lowerSemicontinuousOn

private theorem kl_convex {q : ℝ} (hq : 0 ≤ q) :
    ConvexOn ℝ (dom (klFee q)) (fun t => (klFee q t).toReal) := by
  rcases hq.eq_or_lt with hz | hz
  · subst q
    have he : dom (klFee 0) = {0} := by
      ext x
      by_cases hx : x=0 <;> simp [dom,klFee,hx]
    rw [he]
    refine ⟨convex_singleton _,?_⟩
    rintro x (rfl : x=0) y (rfl : y=0) u v hu hv huv
    simp [klFee]
  · have he : dom (klFee q) = Ici 0 := by ext x; simp [dom,klFee,hz.ne']
    rw [he]
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy u v hu hv huv
    have h (t : ℝ) (ht : 0 ≤ t) : (klFee q t).toReal = q*klFun (t/q) := by
      simp [klFee,hz.ne',ENNReal.toReal_ofReal (mul_nonneg hz.le (klFun_nonneg (div_nonneg ht hz.le)))]
    have hp := convexOn_klFun.2 (div_nonneg hx hz.le) (div_nonneg hy hz.le) hu hv huv
    simp only [smul_eq_mul] at hp ⊢
    rw [h _ (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)), h _ hx, h _ hy,
      show (u*x+v*y)/q = u*(x/q)+v*(y/q) by ring]
    linarith [mul_le_mul_of_nonneg_left hp hz.le]

/-- All three Bellman assumptions for KL on the original state space,
including the hard support constraint enforced by a zero nominal coordinate. -/
theorem kl_row {q : S → ℝ} (hq : q ∈ stdSimplex ℝ S) :
    KLSupport.fullCost q q = 0 ∧ LowerSemicontinuousOn (KLSupport.fullCost q) (stdSimplex ℝ S) ∧
      RowConvex (KLSupport.fullCost q) := by
  let F := fun i => klFee (q i)
  have he (p : S → ℝ) (hp : p ∈ stdSimplex ℝ S) : KLSupport.fullCost q p = deviation F p :=
    KLSupport.fullCost_eq_components q p hq.1 hp.1
  refine ⟨?_,?_,?_⟩
  · rw [he q hq]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : q i=0 <;> simp [F,klFee,h,klFun_one]
  · rw [← lowerSemicontinuous_restrict_iff]
    have e : (stdSimplex ℝ S).restrict (KLSupport.fullCost q) = (stdSimplex ℝ S).restrict (deviation F) :=
      funext (fun p => he p p.property)
    rw [e, lowerSemicontinuous_restrict_iff]
    exact separable_lsc F (fun _ => kl_lsc)
  · intro x hx y hy u v hu hv hs
    rw [he x hx,he y hy,he _ ((convex_stdSimplex ℝ S) hx hy hu hv hs)]
    exact separable_convex F (fun i => kl_convex (hq.1 i)) x hx y hy u v hu hv hs

/-- The initial lower endpoint in the outer KL bisection only uses payoffs
from the positive nominal support. -/
theorem kl_infinite_below_support {q b : S → ℝ} (hq : q ∈ stdSimplex ℝ S) {β m : ℝ}
    (hm : ∀ i, 0 < q i → m ≤ b i) (hβ : β < m) :
    projection (KLSupport.fullCost q) b β = ⊤ := by
  rw [KLSupport.projection_eq q b hq.1 β]
  apply top_unique
  apply le_sInf
  rintro _ ⟨p,⟨hp,hcap⟩,rfl⟩
  have hmin : m ≤ rowPayoff (KLSupport.restrict q b) p := calc
    _ = ∑ i, p i*m := by rw [← Finset.sum_mul,hp.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm i i.property) (hp.1 i))
  exact (hβ.not_ge (hmin.trans hcap)).elim

end RobustMDP.DivergenceRows
