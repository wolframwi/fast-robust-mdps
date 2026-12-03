import RobustMDP.KLSupport
import RobustMDP.BurgSearch
import RobustMDP.InexactSearch

/-! Concrete projection oracles for the outer Bellman search. Each answer
contains the interval, the supporting multiplier and the inner-loop visit
count including the final objective evaluation. -/

namespace RobustMDP.DivergenceOracle

open Reduction Real
open scoped ENNReal BigOperators

variable {S : Type*} [Fintype S]

structure Report where
  lo : ℝ
  hi : ℝ
  multiplier : ℝ
  visits : ℕ

def Valid (P : ℝ → ℝ≥0∞) (θ δ : ℝ) (r : Report) : Prop :=
  Inexact.Bounds (P θ) δ (some (r.lo,r.hi)) ∧ 0 ≤ r.multiplier ∧
    ∀ t, ENNReal.ofReal (r.lo-r.multiplier*(t-θ)) ≤ P t

private theorem bracket_lower (test : ℝ → Bool) (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (Bisection.bracket test 0 u n).1 ∧ 0 ≤ (Bisection.bracket test 0 u n).2 := by
  induction n with
  | zero => exact ⟨le_rfl, hu⟩
  | succ n ih =>
    rw [Bisection.bracket]
    split <;> constructor <;> simp only <;> first | positivity | exact ih.1 | exact ih.2 | linarith [ih.1, ih.2]

/-- KL on the positive support. The last pass evaluates the returned lower bound. -/
noncomputable def kl (q b : S → ℝ) (θ M ω qmin δ : ℝ) : Report :=
  let q' := KLSupport.restrict q q
  let b' := KLSupport.restrict q b
  let U := -log qmin / ω
  let n := Bisection.steps (M*U) δ
  let r := KL.run q' b' θ U n
  let low := KL.dual q' b' θ r.1.1
  ⟨low,low+M*U/2^n,r.1.1,r.2+Fintype.card (KLSupport.Support q)⟩

theorem kl_valid (q b : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (i : KLSupport.Support q)
    {θ M ω qmin δ : ℝ} (hθ : 0 ≤ θ) (hω : 0 < ω) (hgap : ω ≤ θ-b i)
    (hmin : 0 < qmin) (hmq : qmin ≤ q i) (hM : 0 ≤ M) (hb : ∀ j, b j ≤ M) (hδ : 0 < δ) :
    let n := Bisection.steps (M*(-log qmin / ω)) δ
    Valid (projection (KLSupport.fullCost q) b) θ δ (kl q b θ M ω qmin δ) ∧
      (kl q b θ M ω qmin δ).visits ≤ (n+1)*Fintype.card S := by
  letI : Nonempty (KLSupport.Support q) := ⟨i⟩
  have hq' : ∀ i, 0 < KLSupport.restrict q q i := fun j => j.property
  obtain ⟨hl,hu,hw,hcert⟩ := KLSupport.full_projection_search q b hq.1 hq.2 i hθ hω hgap
    hmin hmq hM (fun j => hb j) hδ
  obtain ⟨α,_,he,_⟩ := KLSupport.full_projection_duality q b hq.1 hq.2
    (show ∃ j, 0 < q j ∧ b j < θ from ⟨i,i.property,by linarith⟩)
  have hfin : projection (KLSupport.fullCost q) b θ ≠ ⊤ := he.trans_ne ENNReal.ofReal_ne_top
  have hqi : q i ≤ 1 := by
    rw [← hq.2]
    exact Finset.single_le_sum (f := q) (fun j _ => hq.1 j) (Finset.mem_univ i.val)
  have hU : 0 ≤ -log qmin / ω := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hmin.le (hmq.trans hqi))) hω.le
  simp only [kl, KL.run_spec hq', KLSupport.restrict_dual hq.1, Valid]
  refine ⟨⟨⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm, hl, hu, ?_⟩,
    (bracket_lower _ _ hU _).1, hcert⟩, ?_⟩
  · linarith only [hw]
  · rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)

/-- Burg retains zero-probability states. Its scale uses the minimum payoff
over the original state space. -/
noncomputable def burg (q b : S → ℝ) (θ m M ω δ : ℝ) : Report :=
  let n := Bisection.steps (M/ω) δ
  let r := BurgSearch.run q b θ m n
  let low := BurgNormalization.uniValue q b θ m r.1.1
  ⟨low,low+(M/ω)/2^n,r.1.1/(θ-m),r.2+Fintype.card S⟩

theorem burg_valid (q b : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (m : ℝ)
    (hm : ∀ i, m ≤ b i) (hmin : ∃ i, b i = m) {θ M ω δ : ℝ}
    (hθ : 0 ≤ θ) (hω : 0 < ω) (hgap : ω ≤ θ-m)
    (hM : 0 ≤ M) (hb : ∀ j, b j ≤ M) (hδ : 0 < δ) :
    let n := Bisection.steps (M/ω) δ
    let d := PhiProjection.deviation (fun i => BurgEntropy.fee (q i))
    Valid (projection d b) θ δ (burg q b θ m M ω δ) ∧
      (burg q b θ m M ω δ).visits = (n+1)*Fintype.card S := by
  obtain ⟨hl,hu,hw,hcert⟩ := BurgSearch.burg_search q b hq.1 hq.2 hm hmin hb hM hθ hω hgap hδ
  have hfin := (BurgProjection.burg_projection q b hq.1 hq.2 hm hmin (show m < θ by linarith)).1.ne
  simp only [burg, BurgSearch.run_spec, Valid]
  refine ⟨⟨⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm, hl, hu, ?_⟩,
    div_nonneg (bracket_lower _ 1 zero_le_one _).1 (by linarith), hcert⟩, ?_⟩
  · linarith only [hw]
  · rw [Nat.succ_mul]

end RobustMDP.DivergenceOracle
