import RobustMDP.Reduction

/-! # Lower semicontinuity of the scalar profiles in Appendix A -/

namespace RobustMDP.Reduction

open Set
open scoped ENNReal BigOperators
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Each finite sublevel of the projection is either empty or the closed
upper ray starting at the minimum payoff of an affordable row. -/
theorem projection_lowerSemicontinuous (d : (S → ℝ) → ℝ≥0∞) (b : S → ℝ)
    (hlsc : LowerSemicontinuousOn d (stdSimplex ℝ S)) : LowerSemicontinuous (projection d b) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.2
  intro k
  by_cases ht : k = ⊤
  · simp [ht]
  let rows := stdSimplex ℝ S ∩ d ⁻¹' Iic k
  have hfeas (t : ℝ) : projection d b t ≤ k ↔ ∃ p ∈ rows, rowPayoff b p ≤ t := by
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := projection_attained hlsc (h.trans_lt (lt_top_iff_ne_top.2 ht))
      exact ⟨p,⟨hp.1,he.le.trans h⟩,hp.2⟩
    · rintro ⟨p,⟨hp,hc⟩,hpay⟩
      exact (projection_le_cost ⟨hp,hpay⟩).trans hc
  by_cases hn : rows.Nonempty
  · obtain ⟨v,hv,he⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hlsc k
    have hk : IsCompact rows := by
      rw [show rows = stdSimplex ℝ S ∩ v from he]
      exact (isCompact_stdSimplex ℝ S).inter_right hv
    have hc : Continuous (rowPayoff b) := by unfold rowPayoff; fun_prop
    obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hn hc.continuousOn
    have he' : projection d b ⁻¹' Iic k = Ici (rowPayoff b p) := by
      ext t
      change projection d b t ≤ k ↔ rowPayoff b p ≤ t
      rw [hfeas]
      exact ⟨fun ⟨r,hr,hrt⟩ => (isMinOn_iff.1 hmin r hr).trans hrt,
        fun h => ⟨p,hp,h⟩⟩
    rw [he']
    exact isClosed_Ici
  · have he : projection d b ⁻¹' Iic k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨p,hp,_⟩ := (hfeas t).1 ht
      exact hn ⟨p,hp⟩
    rw [he]
    exact isClosed_empty

theorem totalProjection_lowerSemicontinuous (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (hlsc : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    LowerSemicontinuous (totalProjection d b) :=
  lowerSemicontinuous_sum fun a _ => projection_lowerSemicontinuous (d a) (b a) (hlsc a)

end RobustMDP.Reduction
