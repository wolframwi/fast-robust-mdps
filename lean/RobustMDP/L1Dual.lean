import RobustMDP.Reduction

/-!
# Weighted one-norm projection (Proposition 2)

The minimization of the Lagrangian has an explicit solution. At a given
multiplier, move the entire nominal mass of each strictly penalized state
to a state attaining the lower envelope. This also works at tied breakpoints.
-/

open Set
open scoped BigOperators

namespace RobustMDP.L1

variable {S : Type*} [Fintype S]

def cost (σ n p : S → ℝ) : ℝ := ∑ i, σ i * |p i - n i|

def lagrangian (b σ n : S → ℝ) (β : ℝ) (p : S → ℝ) (α : ℝ) : ℝ :=
  cost σ n p + α * (Reduction.rowPayoff b p - β)

noncomputable def envelope [Nonempty S] (b σ : S → ℝ) (α : ℝ) : ℝ :=
  ⨅ i, b i * α + σ i

noncomputable def dual [Nonempty S] (b σ n : S → ℝ) (β α : ℝ) : ℝ :=
  (Reduction.rowPayoff b n - β) * α -
    ∑ i, n i * max (b i * α - envelope b σ α - σ i) 0

theorem envelope_min [Nonempty S] (b σ : S → ℝ) (α : ℝ) :
    ∃ k, b k * α + σ k = envelope b σ α ∧ ∀ i, envelope b σ α ≤ b i * α + σ i := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => b i * α + σ i)
    Finset.univ_nonempty
  have hmin (i) : b k * α + σ k ≤ b i * α + σ i := hk i (Finset.mem_univ i)
  have he : envelope b σ α = b k * α + σ k := by
    apply le_antisymm (ciInf_le (Set.finite_range _).bddBelow k) (le_ciInf hmin)
  exact ⟨k, he.symm, fun i => he ▸ hmin i⟩

private def gap (σ n p c : ℝ) : ℝ :=
  σ * |p - n| + c * (p - n) + n * max (c - σ) 0

private theorem gap_nonneg {σ n p c : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hc : 0 ≤ σ + c) : 0 ≤ gap σ n p c := by
  unfold gap
  by_cases hd : n ≤ p
  · rw [abs_of_nonneg (sub_nonneg.mpr hd)]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hd), mul_nonneg hn (le_max_right (c-σ) 0)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hd))]
    by_cases h : c ≤ σ
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge hd))]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr (le_of_not_ge h))]

private theorem gap_pos {σ n p c : ℝ} (hσ : 0 ≤ σ) (hp : 0 < p)
    (hc : σ < c) : 0 < gap σ n p c := by
  unfold gap
  rw [max_eq_left (sub_nonneg.mpr hc.le)]
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (p-n)) hσ, mul_pos hp (sub_pos.mpr hc)]

private theorem sum_gap [Nonempty S] (b σ n p : S → ℝ) (β α : ℝ)
    (hn : n ∈ stdSimplex ℝ S) (hp : p ∈ stdSimplex ℝ S) :
    (∑ i, gap (σ i) (n i) (p i) (b i * α - envelope b σ α)) =
      lagrangian b σ n β p α - dual b σ n β α := by
  let e := envelope b σ α
  unfold lagrangian cost dual Reduction.rowPayoff
  change _ = (∑ i, σ i * |p i - n i|) + α * ((∑ i, p i * b i) - β) -
    (((∑ i, n i * b i) - β) * α - ∑ i, n i * max (b i * α - e - σ i) 0)
  calc
    _ = ∑ i, (σ i * |p i - n i| + α * (p i * b i) - α * (n i * b i) -
        e * p i + e * n i + n i * max (b i * α - e - σ i) 0) := by
          apply Finset.sum_congr rfl
          intro i _
          change gap (σ i) (n i) (p i) (b i * α - e) = _
          unfold gap
          ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hn.2, hp.2]
      ring

/-- The closed-form dual value gives a lower bound for the Lagrangian of every row. -/
theorem dual_le_lagrangian [Nonempty S] (b σ n : S → ℝ) (β α : ℝ)
    (hn : n ∈ stdSimplex ℝ S) {p : S → ℝ} (hp : p ∈ stdSimplex ℝ S) :
    dual b σ n β α ≤ lagrangian b σ n β p α := by
  obtain ⟨_, _, he⟩ := envelope_min b σ α
  apply sub_nonneg.mp
  rw [← sum_gap _ _ _ _ _ _ hn hp]
  exact Finset.sum_nonneg fun i _ => gap_nonneg (hn.1 i) (hp.1 i) (by linarith [he i])

/-- Evaluating the Lagrange dual of the capped problem at a fixed multiplier
gives exactly the formula appearing in Proposition 2. -/
theorem exists_lagrangian_minimizer [Nonempty S] (b σ n : S → ℝ) (β α : ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hn : n ∈ stdSimplex ℝ S) :
    ∃ p ∈ stdSimplex ℝ S, lagrangian b σ n β p α = dual b σ n β α := by
  classical
  obtain ⟨k, hk, _⟩ := envelope_min b σ α
  let c := fun i => b i * α - envelope b σ α
  let dropped := fun i => if σ i < c i then n i else 0
  let mass := ∑ i, dropped i
  let p := fun i => n i - dropped i + if i = k then mass else 0
  have hdrop (i) : 0 ≤ dropped i ∧ dropped i ≤ n i := by
    dsimp [dropped]
    split_ifs <;> simp [hn.1 i]
  have hm : 0 ≤ mass := Finset.sum_nonneg fun i _ => (hdrop i).1
  have hp : p ∈ stdSimplex ℝ S := by
    constructor
    · intro i
      exact add_nonneg (sub_nonneg.mpr (hdrop i).2) (by split_ifs <;> positivity)
    · simp [p, Finset.sum_add_distrib, Finset.sum_sub_distrib, hn.2, mass]
  refine ⟨p, hp, sub_eq_zero.mp ?_⟩
  rw [← sum_gap _ _ _ _ _ _ hn hp]
  apply Finset.sum_eq_zero
  intro i _
  change gap (σ i) (n i) (p i) (c i) = 0
  by_cases hik : i = k
  · subst i
    have hc : c k = -σ k := by dsimp [c]; linarith
    have hle : c k ≤ σ k := by linarith [hσ k]
    have hpk : p k = n k + mass := by simp [p, dropped, not_lt.mpr hle]
    rw [gap, hpk, max_eq_right (sub_nonpos.mpr hle), hc,
      abs_of_nonneg (show 0 ≤ n k + mass - n k by linarith)]
    ring
  · by_cases hd : σ i < c i
    · have hpi : p i = 0 := by simp [p, dropped, hd, hik]
      rw [gap, hpi, zero_sub, abs_neg, abs_of_nonneg (hn.1 i), max_eq_left (sub_nonneg.mpr hd.le)]
      ring
    · have hpi : p i = n i := by simp [p, dropped, hd, hik]
      simp [gap, hpi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hd))]

theorem cost_combo (σ n p q : S → ℝ) (hσ : ∀ i, 0 ≤ σ i) (t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u = 1) :
    cost σ n (t • p + u • q) ≤ t * cost σ n p + u * cost σ n q := by
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hei : (t * p i + u * q i) - n i = t * (p i - n i) + u * (q i - n i) := by
    nlinarith [congrArg (fun r : ℝ => r * n i) htu]
  change σ i * |t * p i + u * q i - n i| ≤ _
  rw [hei]
  calc
    _ ≤ σ i * (|t * (p i - n i)| + |u * (q i - n i)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (hσ i)
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hu]; ring

private theorem convex_lagrangian_left (b σ n : S → ℝ) (β α : ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    ConvexOn ℝ (stdSimplex ℝ S) (fun p => lagrangian b σ n β p α) := by
  refine ⟨convex_stdSimplex ℝ S, ?_⟩
  intro p _ q _ t u ht hu htu
  simp only [lagrangian, Reduction.rowPayoff_combo, smul_eq_mul]
  have hβ : t * β + u * β = β := by rw [← add_mul, htu, one_mul]
  nlinarith [cost_combo σ n p q hσ t u ht hu htu,
    congrArg (fun r : ℝ => α * r) hβ]

/-- At a sufficiently large penalty, all minimizers of the Lagrangian are
supported on the states with the smallest payoff. This includes the case where
the cap is exactly that smallest payoff. -/
private theorem exists_exact_penalty [Nonempty S] (b σ n : S → ℝ) (β : ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hn : n ∈ stdSimplex ℝ S)
    (hfeas : ∃ q ∈ stdSimplex ℝ S, Reduction.rowPayoff b q ≤ β) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ stdSimplex ℝ S,
      lagrangian b σ n β p M = dual b σ n β M → Reduction.rowPayoff b p ≤ β := by
  classical
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  have hbk (i) : b k ≤ b i := hmin i (Finset.mem_univ i)
  let T := fun i => max ((σ i + σ k) / (b i - b k)) 0
  let M := (∑ i, T i) + 1
  have hT (i) : 0 ≤ T i := le_max_right _ _
  have hsumT : 0 ≤ ∑ i, T i := Finset.sum_nonneg fun i _ => hT i
  have hM : 0 < M := by dsimp [M]; linarith
  refine ⟨M, hM, ?_⟩
  intro p hp hv
  obtain ⟨_, _, he⟩ := envelope_min b σ M
  let c := fun i => b i * M - envelope b σ M
  have hgap (i) : 0 ≤ gap (σ i) (n i) (p i) (c i) := by
    exact gap_nonneg (hn.1 i) (hp.1 i) (by dsimp [c]; linarith [he i])
  have hsum : (∑ i, gap (σ i) (n i) (p i) (c i)) = 0 := by
    rw [sum_gap _ _ _ _ _ _ hn hp, hv, sub_self]
  have hpay : Reduction.rowPayoff b p = b k := by
    calc
      _ = ∑ i, p i * b k := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : b i = b k
        · rw [hi]
        · have hdiff : 0 < b i - b k := sub_pos.mpr (lt_of_le_of_ne (hbk i) (Ne.symm hi))
          have hTi : T i ≤ ∑ j, T j := Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)
          have hlarge : (σ i + σ k) / (b i - b k) < M :=
            lt_of_le_of_lt ((le_max_left _ _).trans hTi) (by dsimp [M]; linarith)
          have hc : σ i < c i := by
            have := (div_lt_iff₀ hdiff).mp hlarge
            dsimp [c]
            nlinarith [he k]
          have hpzero : p i = 0 := by
            by_contra h
            have hpos := gap_pos (σ := σ i) (n := n i) (hσ i) (lt_of_le_of_ne (hp.1 i) (Ne.symm h)) hc
            have hsingle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hgap j) (Finset.mem_univ i)
            linarith
          rw [hpzero, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  rw [hpay]
  obtain ⟨q, hq, hqβ⟩ := hfeas
  calc
    b k = ∑ i, q i * b k := by rw [← Finset.sum_mul, hq.2, one_mul]
    _ ≤ Reduction.rowPayoff b q := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hbk i) (hq.1 i)
    _ ≤ β := hqβ

/-- Proposition 2. A feasible primal row and a nonnegative multiplier attain
the minimum and the maximum respectively, with the same objective value. -/
theorem projection_duality [Nonempty S] (b σ n : S → ℝ) (β : ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hn : n ∈ stdSimplex ℝ S)
    (hfeas : ∃ q ∈ stdSimplex ℝ S, Reduction.rowPayoff b q ≤ β) :
    ∃ p ∈ stdSimplex ℝ S, ∃ α : ℝ, 0 ≤ α ∧ Reduction.rowPayoff b p ≤ β ∧
      cost σ n p = dual b σ n β α ∧
      (∀ q ∈ stdSimplex ℝ S, Reduction.rowPayoff b q ≤ β → cost σ n p ≤ cost σ n q) ∧
      (∀ z : ℝ, 0 ≤ z → dual b σ n β z ≤ dual b σ n β α) := by
  classical
  obtain ⟨M, hM, hexact⟩ := exists_exact_penalty b σ n β hσ hn hfeas
  let f := lagrangian b σ n β
  have h0 : 0 ∈ Icc (0 : ℝ) M := ⟨le_rfl, hM.le⟩
  have hMmem : M ∈ Icc (0 : ℝ) M := ⟨hM.le, le_rfl⟩
  obtain ⟨p, hp, α, hα, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    (show (stdSimplex ℝ S).Nonempty from ⟨n, hn⟩)
    (convex_stdSimplex ℝ S) (isCompact_stdSimplex ℝ S)
    (fun z _ => (show Continuous (fun q => f q z) by
      unfold f lagrangian cost Reduction.rowPayoff; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun z _ => (convex_lagrangian_left b σ n β z hσ).quasiconvexOn)
    (convex_Icc 0 M) ⟨0, h0⟩ isCompact_Icc
    (fun q _ => (show Continuous (f q) by unfold f lagrangian; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun q _ => (show ConcaveOn ℝ (Icc 0 M) (f q) from by
      refine ⟨convex_Icc 0 M, ?_⟩
      intro x _ y _ t u ht hu htu
      simp only [f, lagrangian, smul_eq_mul]
      nlinarith [congrArg (fun r : ℝ => r * cost σ n q) htu]).quasiconcaveOn)
  have hval : f p α = dual b σ n β α := by
    obtain ⟨q, hq, he⟩ := exists_lagrangian_minimizer b σ n β α hσ hn
    exact le_antisymm ((hs q hq α hα).trans_eq he) (dual_le_lagrangian b σ n β α hn hp)
  have hcap : Reduction.rowPayoff b p ≤ β := by
    by_cases he : α = M
    · subst α
      exact hexact p hp hval
    · have hlt : α < M := lt_of_le_of_ne hα.2 he
      by_contra h
      have hbetter := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (lt_of_not_ge h))
      have hsM := hs p hp M hMmem
      dsimp [f, lagrangian] at hsM
      nlinarith
  have hpr : cost σ n p = f p α := by
    have hs0 := hs p hp 0 h0
    dsimp [f, lagrangian] at hs0 ⊢
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.1 (sub_nonpos.mpr hcap)]
  refine ⟨p, hp, α, hα.1, hcap, hpr.trans hval, ?_, ?_⟩
  · intro q hq hqcap
    calc
      _ = f p α := hpr
      _ ≤ f q α := hs q hq α hα
      _ ≤ _ := by dsimp [f, lagrangian]; linarith [mul_nonpos_of_nonneg_of_nonpos hα.1 (sub_nonpos.mpr hqcap)]
  · intro z hz
    calc
      _ ≤ f p z := dual_le_lagrangian b σ n β z hn hp
      _ ≤ cost σ n p := by dsimp [f, lagrangian]; linarith [mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hcap)]
      _ = _ := hpr.trans hval

end RobustMDP.L1
