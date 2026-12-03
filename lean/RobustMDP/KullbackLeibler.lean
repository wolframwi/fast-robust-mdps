import Mathlib

/-! # The support-restricted KL projection (Proposition 6)

All state indices here have positive nominal probability, as stipulated in
Section 5.1. Candidate rows may have zero coordinates. The primal objective is
the perspective of mathlib's `klFun`, including its value at zero.
-/

namespace RobustMDP.KL

open scoped BigOperators Topology
open Set Filter Real InformationTheory

variable {S : Type*} [Fintype S] [Nonempty S]

noncomputable def deviation (q p : S → ℝ) : ℝ := ∑ i, q i * klFun (p i / q i)
noncomputable def mean (b p : S → ℝ) : ℝ := ∑ i, p i * b i
noncomputable def partition (q b : S → ℝ) (α : ℝ) : ℝ := ∑ i, q i * exp (-α * b i)
noncomputable def tilted (q b : S → ℝ) (α : ℝ) (i : S) : ℝ :=
  q i * exp (-α * b i) / partition q b α
noncomputable def dual (q b : S → ℝ) (β α : ℝ) : ℝ := -β * α - log (partition q b α)

theorem partition_pos {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) (α : ℝ) :
    0 < partition q b α :=
  Finset.sum_pos (fun i _ => mul_pos (hq i) (exp_pos _)) Finset.univ_nonempty

theorem tilted_pos {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) (α : ℝ) (i : S) :
    0 < tilted q b α i := div_pos (mul_pos (hq i) (exp_pos _)) (partition_pos hq b α)

theorem tilted_simplex {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) (α : ℝ) :
    tilted q b α ∈ stdSimplex ℝ S := by
  refine ⟨fun i => (tilted_pos hq b α i).le, ?_⟩
  simp only [tilted, ← Finset.sum_div]
  exact div_self (partition_pos hq b α).ne'

omit [Nonempty S] in
private theorem deviation_entropy {p q : S → ℝ} (hq : ∀ i, 0 < q i)
    (hp : p ∈ stdSimplex ℝ S) (hs : ∑ i, q i = 1) :
    deviation q p = ∑ i, p i * log (p i / q i) := by
  unfold deviation
  calc
    _ = ∑ i, (p i * log (p i / q i) + q i - p i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [klFun_apply]
      field_simp [(hq i).ne']
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, hp.2]; ring

theorem tilted_gap {q p : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (hp : p ∈ stdSimplex ℝ S) (b : S → ℝ) (β α : ℝ) :
    deviation q p - dual q b β α =
      deviation (tilted q b α) p + α * (β - mean b p) := by
  have z := (partition_pos hq b α).ne'
  have H (i : S) : p i * log (p i / tilted q b α i) =
      p i * log (p i / q i) + α * (p i * b i) + p i * log (partition q b α) := by
    by_cases hz : p i = 0
    · simp [hz]
    · rw [Real.log_div hz (tilted_pos hq b α i).ne', Real.log_div hz (hq i).ne']
      simp only [tilted, Real.log_div (mul_pos (hq i) (exp_pos _)).ne' z,
        Real.log_mul (hq i).ne' (exp_pos _).ne', Real.log_exp]
      ring
  rw [deviation_entropy hq hp hs,
    deviation_entropy (tilted_pos hq b α) hp (tilted_simplex hq b α).2]
  simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
  unfold dual mean
  ring

theorem weak_duality {q p : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (hp : p ∈ stdSimplex ℝ S) (b : S → ℝ) {β α : ℝ} (hβ : mean b p ≤ β) (hα : 0 ≤ α) :
    dual q b β α ≤ deviation q p := by
  have hD : 0 ≤ deviation (tilted q b α) p := Finset.sum_nonneg fun i _ =>
    mul_nonneg (tilted_pos hq b α i).le
      (klFun_nonneg (div_nonneg (hp.1 i) (tilted_pos hq b α i).le))
  linarith [tilted_gap hq hs hp b β α, mul_nonneg hα (sub_nonneg.mpr hβ)]

theorem dual_attained_at_tilt {q : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (b : S → ℝ) (β α : ℝ) (hcomp : α * (β - mean b (tilted q b α)) = 0) :
    deviation q (tilted q b α) = dual q b β α := by
  have hD : deviation (tilted q b α) (tilted q b α) = 0 := by
    simp [deviation, klFun_one, (tilted_pos hq b α _).ne']
  linarith [tilted_gap hq hs (tilted_simplex hq b α) b β α]

/-- The tilted row can achieve the cap exactly whenever the nominal payoff
exceeds it. The finite sum is shifted by the minimum payoff before taking
the limit, keeping every minimal-payoff state, including ties. -/
theorem exists_tilt {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) {β : ℝ}
    (hi : ∃ i, b i < β) (hs : ∑ i, q i = 1) (hmean : β ≤ mean b q) :
    ∃ α : ℝ, 0 ≤ α ∧ mean b (tilted q b α) = β := by
  classical
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  have hmin' (i : S) := hmin i (Finset.mem_univ i)
  obtain ⟨j, hj⟩ := hi
  have hk : b k < β := (hmin' j).trans_lt hj
  let w (i : S) := q i * (b i - β)
  let F (x : ℝ) := ∑ i, w i * exp (-(x * (b i - b k)))
  let g (i : S) := if b i = b k then w i else 0
  have hlim : Tendsto F atTop (𝓝 (∑ i, g i)) := by
    apply tendsto_finsetSum
    intro i _
    by_cases he : b i = b k
    · simp [g, he]
    · have hpos : 0 < b i - b k := sub_pos.mpr (lt_of_le_of_ne (hmin' i) (Ne.symm he))
      have ht : Tendsto (fun x : ℝ => x * (b i - b k)) atTop atTop :=
        (tendsto_mul_const_atTop_of_pos hpos).2 tendsto_id
      simpa [g, he, Function.comp_def] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (w i)
  have hneg : (∑ i, g i) < 0 := by
    apply Finset.sum_neg'
    · intro i _
      dsimp [g, w]
      split_ifs with he
      · exact mul_nonpos_of_nonneg_of_nonpos (hq i).le (sub_nonpos.mpr (he ▸ hk.le))
      · exact le_rfl
    · exact ⟨k, Finset.mem_univ k, by simpa [g, w] using mul_neg_of_pos_of_neg (hq k) (sub_neg.mpr hk)⟩
  have hn : ∀ᶠ x in atTop, F x < 0 := hlim (Iio_mem_nhds hneg)
  obtain ⟨u, hu, huF⟩ := ((eventually_ge_atTop (0 : ℝ)).and hn).exists
  have h0 : 0 ≤ F 0 := by
    simpa [F, w, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, mean] using
      (show 0 ≤ mean b q - β from sub_nonneg.mpr hmean)
  have hcont : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨α, hα, hF⟩ := intermediate_value_Icc' hu hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (F u) (F 0) from ⟨huF.le, h0⟩)
  refine ⟨α, hα.1, ?_⟩
  have hf : F α = exp (α * b k) *
      ((∑ i, q i * exp (-α * b i) * b i) - partition q b α * β) := by
    dsimp [F, w, partition]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(α * (b i - b k)) = -α * b i + α * b k by ring, exp_add]
    ring
  have H : (∑ i, q i * exp (-α * b i) * b i) - partition q b α * β = 0 :=
    (mul_eq_zero.mp (hf.symm.trans hF)).resolve_left (exp_pos _).ne'
  unfold mean tilted
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_eq_iff (partition_pos hq b α).ne']
  linarith [mul_comm β (partition q b α)]

/-- Proposition 6. A feasible row and a nonnegative dual multiplier attain
the very same value, and bound the objective of every primal and dual competitor. -/
theorem projection_duality {q : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (b : S → ℝ) {β : ℝ} (hstrict : ∃ i, b i < β) :
    ∃ p ∈ stdSimplex ℝ S, mean b p ≤ β ∧ ∃ α : ℝ, 0 ≤ α ∧
      deviation q p = dual q b β α ∧
      (∀ r ∈ stdSimplex ℝ S, mean b r ≤ β → deviation q p ≤ deviation q r) ∧
      (∀ a : ℝ, 0 ≤ a → dual q b β a ≤ dual q b β α) := by
  have hex : ∃ α : ℝ, 0 ≤ α ∧ mean b (tilted q b α) ≤ β ∧
      α * (β - mean b (tilted q b α)) = 0 := by
    by_cases h : mean b q ≤ β
    · refine ⟨0, le_rfl, ?_, by ring⟩
      simpa [tilted, partition, hs, mean] using h
    · obtain ⟨α, hα, he⟩ := exists_tilt hq b hstrict hs (le_of_not_ge h)
      exact ⟨α, hα, he.le, by rw [he, sub_self, mul_zero]⟩
  obtain ⟨α, hα, hβ, hcomp⟩ := hex
  have hp := tilted_simplex hq b α
  have he := dual_attained_at_tilt hq hs b β α hcomp
  exact ⟨_, hp, hβ, α, hα, he, fun r hr hc => he.le.trans (weak_duality hq hs hr b hc hα),
    fun a ha => (weak_duality hq hs hp b hβ ha).trans he.le⟩

end RobustMDP.KL
