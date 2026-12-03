import RobustMDP.PhiDivergence

/-! # The Burg generator and its conjugate, including zero nominal mass -/

namespace RobustMDP.BurgEntropy

open Set Filter Real RobustMDP.PhiProjection RobustMDP.PhiDuality
open scoped Topology ENNReal BigOperators

noncomputable def generator (t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (t - 1 - log t) else ⊤

theorem generator_finite {t : ℝ} : generator t < ⊤ ↔ 0 < t := by
  by_cases h : 0 < t <;> simp [generator, h]

theorem dom_generator : dom generator = Ioi 0 := by
  ext t
  change 0 ≤ t ∧ generator t < ⊤ ↔ 0 < t
  rw [generator_finite]
  exact ⟨And.right, fun h => ⟨h.le,h⟩⟩

theorem generator_toReal {t : ℝ} (ht : 0 < t) : (generator t).toReal = t-1-log t := by
  simp [generator, ht, ENNReal.toReal_ofReal (sub_nonneg.mpr (log_le_sub_one_of_pos ht))]

/-- The slope at infinity is one. The perspective therefore charges the
entire new mass in a coordinate whose nominal mass is zero. -/
theorem recession : Tendsto (fun t : ℝ => (generator t).toReal/t) atTop (𝓝 1) := by
  have hlog : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun t : ℝ => 1-t⁻¹-log t/t) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero).sub hlog
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [generator_toReal ht]
  field_simp [ht.ne']

theorem generator_convex : ConvexOn ℝ (dom generator) (fun t => (generator t).toReal) := by
  rw [dom_generator]
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hz : 0 < u • x + v • y := (convex_Ioi (0 : ℝ)) hx hy hu hv huv
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx hy hu hv huv
  dsimp only
  rw [generator_toReal hz, generator_toReal hx, generator_toReal hy]
  simp only [smul_eq_mul] at h ⊢
  linarith

theorem generator_lsc : LowerSemicontinuousOn generator (Ici 0) := by
  have hcont : ContinuousOn generator (Ici 0) := by
    intro x hx
    change 0 ≤ x at hx
    rcases eq_or_lt_of_le hx with h | h
    · subst x
      have hi : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
        ext y
        change 0 ≤ y ↔ y = 0 ∨ 0 < y
        rw [le_iff_eq_or_lt, eq_comm]
      rw [hi, continuousWithinAt_insert_self]
      change Tendsto generator (𝓝[>] (0 : ℝ)) (𝓝 (generator 0))
      simp only [generator, lt_irrefl, if_false]
      have hdiv : Tendsto (fun t : ℝ => t-1-log t) (𝓝[>] 0) atTop := by
        apply tendsto_atTop.2
        intro k
        filter_upwards [self_mem_nhdsWithin, (tendsto_atBot.1 tendsto_log_nhdsGT_zero) (-k-1)]
          with t (ht : 0 < t) hk
        linarith
      apply (ENNReal.tendsto_ofReal_atTop.comp hdiv).congr'
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [generator, ht]
    · have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal (t-1-log t)) x := by
        apply ENNReal.continuous_ofReal.continuousAt.comp
        exact (continuousAt_id.sub continuousAt_const).sub (continuousAt_log h.ne')
      apply (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp [generator, show 0 < t from ht]
  exact hcont.lowerSemicontinuousOn

/-- Finite conjugates of the generator occur exactly for `y < 1`. -/
theorem generator_conjugate (y k : ℝ) :
    conjugate (dom generator) (fun t => (generator t).toReal) y k ↔
      y < 1 ∧ k = -log (1-y) := by
  have hfinite (hy : y < 1) : conjugate (dom generator) (fun t => (generator t).toReal)
      y (-log (1-y)) := by
    rw [dom_generator]
    apply IsGreatest.isLUB
    constructor
    · refine ⟨(1-y)⁻¹, inv_pos.mpr (sub_pos.mpr hy), ?_⟩
      dsimp only
      rw [generator_toReal (inv_pos.mpr (sub_pos.mpr hy)), log_inv]
      field_simp [(sub_pos.mpr hy).ne']
      ring
    · rintro _ ⟨t,ht,rfl⟩
      have h := log_le_sub_one_of_pos (mul_pos ht (sub_pos.mpr hy))
      rw [log_mul (ne_of_gt ht) (sub_pos.mpr hy).ne'] at h
      dsimp only
      rw [generator_toReal ht]
      linarith
  constructor
  · intro h
    have hy : y < 1 := by
      by_contra! hy
      let t := exp (k+1)
      have ht : 0 < t := exp_pos _
      have hle := h.1 (show y*t-(generator t).toReal ∈
          (fun t => y*t-(generator t).toReal) '' dom generator from
        ⟨t, dom_generator.symm ▸ ht, rfl⟩)
      rw [generator_toReal ht, show log t = k+1 from log_exp _] at hle
      linarith [mul_nonneg (sub_nonneg.mpr hy) ht.le]
    exact ⟨hy, h.unique (hfinite hy)⟩
  · rintro ⟨hy,rfl⟩
    exact hfinite hy

/-- The perspective at zero nominal mass is the linear deviation `p`. -/
noncomputable def fee (q p : ℝ) := if q = 0 then ENNReal.ofReal p else PhiDivergence.fee generator q p

theorem dom_zero : dom (fee 0) = Ici 0 := by
  ext t; simp [dom, fee]

theorem zero_conjugate (y k : ℝ) :
    conjugate (dom (fee 0)) (fun t => (fee 0 t).toReal) y k ↔ y ≤ 1 ∧ k = 0 := by
  have hzero (hy : y ≤ 1) : conjugate (dom (fee 0)) (fun t => (fee 0 t).toReal) y 0 := by
    rw [dom_zero]
    apply IsGreatest.isLUB
    constructor
    · exact ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl), by simp [fee]⟩
    · rintro _ ⟨t,ht,rfl⟩
      change 0 ≤ t at ht
      simp [fee, ENNReal.toReal_ofReal ht]
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) ht]
  constructor
  · intro h
    have hy : y ≤ 1 := by
      by_contra! hy
      let t := (|k|+1)/(y-1)
      have ht : 0 < t := div_pos (by positivity) (sub_pos.mpr hy)
      have he : (y-1)*t = |k|+1 := by dsimp [t]; field_simp [(sub_pos.mpr hy).ne']
      have hb := h.1 (show y*t-(fee 0 t).toReal ∈
          (fun t => y*t-(fee 0 t).toReal) '' dom (fee 0) from
        ⟨t, dom_zero.symm ▸ ht.le, rfl⟩)
      simp [fee, ENNReal.toReal_ofReal ht.le] at hb
      linarith [le_abs_self k]
    exact ⟨hy,h.unique (hzero hy)⟩
  · rintro ⟨hy,rfl⟩
    exact hzero hy

end RobustMDP.BurgEntropy
