import RobustMDP.BurgEntropy
import RobustMDP.BurgNormalization

/-! # Proposition 7 for arbitrary nominal support -/

namespace RobustMDP.BurgProjection

open Set Real RobustMDP.PhiProjection RobustMDP.PhiDuality RobustMDP.BurgNormalization
open scoped ENNReal BigOperators

variable {S : Type*} [Fintype S]

private theorem fee_pos {q : ℝ} (hq : 0 < q) :
    BurgEntropy.fee q = PhiDivergence.fee BurgEntropy.generator q := by
  funext t; simp [BurgEntropy.fee, hq.ne']

private theorem fee_zero : BurgEntropy.fee 0 = ENNReal.ofReal := by
  funext t; simp [BurgEntropy.fee]

theorem coordinate_conjugate {q y k : ℝ} (hq : 0 ≤ q) :
    conjugate (dom (BurgEntropy.fee q)) (fun t => (BurgEntropy.fee q t).toReal) y k ↔
      y ≤ 1 ∧ (0 < q → y < 1) ∧ k = -q * log (1-y) := by
  rcases hq.eq_or_lt with hz | hz
  · subst q
    simp [BurgEntropy.zero_conjugate]
  · have he : q*(k/q) = k := by field_simp [hz.ne']
    have h := PhiDivergence.conjugate_fee (φ := BurgEntropy.generator) (y := y) (k := k/q) hz
    simp only [he, BurgEntropy.generator_conjugate] at h
    simp only [fee_pos hz, h, hz, true_implies]
    constructor
    · rintro ⟨hy,hk⟩
      refine ⟨hy.le,hy,?_⟩
      rw [div_eq_iff hz.ne'] at hk; linarith
    · rintro ⟨_,hy,hk⟩
      refine ⟨hy,(div_eq_iff hz.ne').mpr ?_⟩; linarith

theorem objective_values_eq (q b : S → ℝ) (β : ℝ) (hq : ∀ i, 0 ≤ q i) :
    dualValues (fun i => dom (BurgEntropy.fee (q i))) (realFee (fun i => BurgEntropy.fee (q i))) b β =
      biValues q b β := by
  ext w
  constructor
  · rintro ⟨η,ζ,k,hη,hk,hw⟩
    have h i := (coordinate_conjugate (hq i)).mp (hk i)
    change ∀ i, _ at h
    have he (i : S) : 1-(ζ-η*b i) = biArg b η ζ i := by unfold biArg; ring
    have harg (i : S) : 0 ≤ biArg b η ζ i := by rw [← he]; linarith [(h i).1]
    have hstrict (i : S) (hi : 0 < q i) : 0 < biArg b η ζ i := by
      rw [← he]; linarith [(h i).2.1 hi]
    refine ⟨η,ζ,⟨hη,harg,hstrict⟩,?_⟩
    have hks (i : S) : k i = -(q i*log (biArg b η ζ i)) := by
      rw [(h i).2.2, he, neg_mul]
    simpa only [hks, Finset.sum_neg_distrib, sub_neg_eq_add, biValue] using hw
  · rintro ⟨η,ζ,h,hw⟩
    refine ⟨η,ζ,fun i => -(q i*log (biArg b η ζ i)),h.1,?_,?_⟩
    · intro i
      apply (coordinate_conjugate (hq i)).mpr
      have h0 := h.2.1 i
      have hs := h.2.2 i
      dsimp [biArg] at h0 hs ⊢
      exact ⟨by linarith, fun hi => by linarith [hs hi],
        by rw [show 1-(ζ-η*b i) = 1+η*b i-ζ by ring]; ring⟩
    · simpa only [Finset.sum_neg_distrib, sub_neg_eq_add, biValue] using hw

theorem fee_convex {q : ℝ} (hq : 0 ≤ q) :
    ConvexOn ℝ (dom (BurgEntropy.fee q)) (fun x => (BurgEntropy.fee q x).toReal) := by
  rcases hq.eq_or_lt with hz | hz
  · subst q
    rw [BurgEntropy.dom_zero]
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy u v hu hv huv
    have hz : 0 ≤ u • x + v • y := (convex_Ici (0 : ℝ)) hx hy hu hv huv
    change 0 ≤ u*x + v*y at hz
    simp [BurgEntropy.fee, ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy, ENNReal.toReal_ofReal hz]
  · simpa only [fee_pos hz] using
      PhiDivergence.fee_convex hz BurgEntropy.generator_convex

/-- A positive reference row used only to witness strict feasibility for
the separable strong-duality theorem, even if nominal coordinates vanish. -/
private theorem positive_reference [Nonempty S] :
    ∃ r : S → ℝ, (∀ i, 0 < r i) ∧ mass r = 1 := by
  have hc : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => ((Fintype.card S : ℝ))⁻¹, fun _ => inv_pos.mpr hc, ?_⟩
  simp [mass, hc.ne']

theorem intermediate_max (q b : S → ℝ) (β : ℝ) (hq : ∀ i, 0 ≤ q i)
    (hmin : ∃ i, b i < β) :
    let d := deviation (fun i => BurgEntropy.fee (q i))
    Reduction.projection d b β < ⊤ ∧ IsGreatest (biValues q b β)
      (Reduction.projection d b β).toReal := by
  haveI : Nonempty S := ⟨hmin.choose⟩
  obtain ⟨r,hr,hmr⟩ := positive_reference (S := S)
  let F := fun i => BurgEntropy.fee (q i)
  have hp (i : S) (t : ℝ) (ht : 0 < t) : F i t < ⊤ := by
    rcases (hq i).eq_or_lt with hz | hz
    · simp [F, BurgEntropy.fee, ← hz]
    · exact lt_top_iff_ne_top.mpr (by
        simpa only [F, BurgEntropy.fee, if_neg hz.ne', PhiDivergence.fee] using
          ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := q i))
            (BurgEntropy.generator_finite.mpr (div_pos ht hz)).ne)
  have hl (i : S) : LowerSemicontinuousOn (F i) (Ici 0) := by
    rcases (hq i).eq_or_lt with hz | hz
    · simpa only [F, ← hz, fee_zero] using
        (ENNReal.continuous_ofReal.continuousOn : ContinuousOn ENNReal.ofReal (Ici 0)).lowerSemicontinuousOn
    · simpa only [F, fee_pos hz] using
        PhiDivergence.fee_lsc hz BurgEntropy.generator_lsc
  have h := separable_projection_duality F b r β hr hmr hmin hp hl (fun i => fee_convex (hq i))
  exact ⟨h.1, (objective_values_eq q b β hq) ▸ h.2⟩

/-- The normalized scalar objective is written as a sum over all coordinates.
A zero nominal coordinate contributes zero to the logarithmic sum and still
participates in the minimum `m` defining its interval. -/
theorem burg_projection (q b : S → ℝ) {β m : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i = 1) (hm : ∀ i, m ≤ b i) (hmin : ∃ i, b i = m) (hβ : m < β) :
    let d := deviation (fun i => BurgEntropy.fee (q i))
    Reduction.projection d b β < ⊤ ∧ IsGreatest (uniValues q b β m)
      (Reduction.projection d b β).toReal := by
  obtain ⟨i,hi⟩ := hmin
  obtain ⟨hf,hmax⟩ := intermediate_max q b β hq ⟨i, hi ▸ hβ⟩
  exact ⟨hf, max_normalized q b (sub_pos.mpr hβ) hm ⟨i,hi⟩ hq hsum hmax⟩

end RobustMDP.BurgProjection
