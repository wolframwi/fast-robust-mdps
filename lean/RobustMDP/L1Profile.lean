import RobustMDP.L1Breakpoints

/-! # The weighted one-norm projection profile (Theorem 3, piece-count clause)

The least nonnegative maximizer of a locally affine function is either the
left endpoint or a breakpoint. This gives a single finite list of multipliers
for every feasible cap. Each resulting affine formula is maximal on an interval.
-/

open Set Filter
open scoped Topology BigOperators

namespace RobustMDP.L1

private theorem extreme_maximizer (f : ℝ → ℝ) (B : Finset ℝ) (hc : Continuous f)
    (ha : ∀ x, 0 < x → x ∉ B → AffineAt f x) {t : ℝ} (ht : 0 ≤ t)
    (hmax : ∀ x, 0 ≤ x → f x ≤ f t) :
    ∃ r, 0 ≤ r ∧ (r = 0 ∨ r ∈ B) ∧ f r = f t := by
  let C := Icc 0 t ∩ f ⁻¹' {f t}
  have hcompact : IsCompact C := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have htn : t ∈ C := ⟨⟨ht, le_rfl⟩, rfl⟩
  obtain ⟨u, hu, hleast⟩ := hcompact.exists_isMinOn ⟨t, htn⟩ continuous_id.continuousOn
  obtain ⟨⟨hu0, hut⟩, (huf : f u = f t)⟩ := hu
  refine ⟨u, hu0, ?_, huf⟩
  by_contra! h
  have hup := lt_of_le_of_ne hu0 (Ne.symm h.1)
  obtain ⟨m, c, he⟩ := ha u hup h.2
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (ε / 2) (u / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδu : δ ≤ u := (min_le_right _ _).trans (by linarith)
  have hleft : f (u-δ) = m * (u-δ) + c :=
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using hδε)
  have hright : f (u+δ) = m * (u+δ) + c :=
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using hδε)
  have hc0 : f u = m * u + c := he.self_of_nhds
  have hr := hmax (u+δ) (by linarith)
  have hl := hmax (u-δ) (by linarith)
  have hleftEq : f (u-δ) = f t := by nlinarith
  have hleftC : u-δ ∈ C := ⟨⟨by linarith, by linarith⟩, hleftEq⟩
  have hcontr : u ≤ u-δ := isMinOn_iff.mp hleast _ hleftC
  linarith

variable {S : Type*} [Fintype S] [Nonempty S]

/-- The actual real primal minimum at feasible caps. -/
noncomputable def profile (b σ n : S → ℝ) (β : ℝ) : ℝ :=
  sInf (cost σ n '' Reduction.cappedRows b β)

/-- Theorem 3's piece bound for at least two states. Each eligible multiplier
`k` contributes the affine function `dual b σ n 0 k - k * β` to the maximum.
The same multipliers apply simultaneously to every feasible cap. -/
theorem profile_pieces (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i) (hn : n ∈ stdSimplex ℝ S)
    (hcard : 2 ≤ Fintype.card S) :
    ∃ K : Finset ℝ, K.card ≤ 2 * Fintype.card S - 2 ∧
      (∀ β, (Reduction.cappedRows b β).Nonempty →
        IsGreatest ((fun k => dual b σ n 0 k - k * β) '' (K : Set ℝ)) (profile b σ n β)) ∧
      (∀ k ∈ K, Convex ℝ {β : ℝ | ∀ j ∈ K,
        dual b σ n 0 j - j * β ≤ dual b σ n 0 k - k * β}) := by
  classical
  obtain ⟨B, hB, hshape⟩ := breakpoint_bound b σ n hσ hcard
  let K := insert 0 (B.filter (0 ≤ ·))
  have hK (z : ℝ) (hz : z ∈ K) : 0 ≤ z := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · exact (Finset.mem_filter.mp hz).2
  have he (β k : ℝ) : dual b σ n 0 k - k * β = dual b σ n β k := by
    unfold dual
    ring
  refine ⟨K, ?_, ?_, ?_⟩
  · have h₁ := Finset.card_insert_le 0 (B.filter (0 ≤ ·))
    have h₂ := Finset.card_filter_le B (0 ≤ ·)
    dsimp only [K]; omega
  · rintro β ⟨q, hq, hqcap⟩
    obtain ⟨p, hp, a, ha, hcap, hpd, hopt, hmax⟩ :=
      projection_duality b σ n β (fun i => (hσ i).le) hn ⟨q, hq, hqcap⟩
    have hpval : profile b σ n β = cost σ n p := by
      apply IsLeast.csInf_eq
      refine ⟨⟨p, ⟨hp,hcap⟩, rfl⟩, ?_⟩
      rintro _ ⟨p', hp', rfl⟩
      exact hopt p' hp'.1 hp'.2
    obtain ⟨r, hr, hrB, hrval⟩ := extreme_maximizer _ B (hshape β).1 (hshape β).2 ha hmax
    refine ⟨⟨r, ?_, (he β r).trans (hrval.trans (hpd.symm.trans hpval.symm))⟩, ?_⟩
    · rcases hrB with rfl | hrB
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrB,hr⟩)
    · rintro _ ⟨j,hj,rfl⟩
      change dual b σ n 0 j - j * β ≤ _
      rw [he, hpval, hpd]
      exact hmax j (hK j hj)
  · intro k _ x hx y hy t u ht hu htu j hj
    have H := add_le_add (mul_le_mul_of_nonneg_left (hx j hj) ht)
      (mul_le_mul_of_nonneg_left (hy j hj) hu)
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun r : ℝ => (dual b σ n 0 j-dual b σ n 0 k) * r) htu]

end RobustMDP.L1
