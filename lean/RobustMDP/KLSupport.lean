import RobustMDP.KLSearch
import RobustMDP.Reduction

/-! # Restricting KL costs to positive nominal support

The perspective at zero nominal probability charges zero for a zero
coordinate and infinite cost for any positive coordinate. The supported
problem and the full-space generalized projection agree at every cap,
including infeasible caps.
-/

namespace RobustMDP.KLSupport

open Set Filter Real InformationTheory
open scoped ENNReal BigOperators Topology

variable {S : Type*} [Fintype S]

abbrev Support (q : S → ℝ) := {i : S // 0 < q i}
def restrict (q f : S → ℝ) (i : Support q) : ℝ := f i
noncomputable def lift (q : S → ℝ) (r : Support q → ℝ) (i : S) :=
  if hi : 0 < q i then r ⟨i,hi⟩ else 0

def supported (q p : S → ℝ) : Prop := ∀ i, ¬0 < q i → p i = 0

/-- This is the extended KL divergence on the full simplex. -/
noncomputable def fullCost (q p : S → ℝ) : ℝ≥0∞ := by
  classical
  exact if supported q p then ENNReal.ofReal (KL.deviation q p) else ⊤

theorem sum_support {M : Type*} [AddCommMonoid M] (q : S → ℝ) (f : S → M)
    (hz : ∀ i, ¬0 < q i → f i = 0) : (∑ i : Support q, f i.val) = ∑ i, f i := by
  have hz' : ∀ j : {i : S // ¬0 < q i}, f j.val = 0 := fun j => hz j j.property
  simpa only [hz', Finset.sum_const_zero, add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun i => 0 < q i) f

theorem sum_nominal {q : S → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    ∑ i, restrict q q i = 1 := (sum_support q q (fun i hi => le_antisymm (le_of_not_gt hi) (hq i))).trans hs

theorem recession : Tendsto (fun t : ℝ => klFun t / t) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(tendsto_atTop.1 tendsto_log_atTop) (k+1), eventually_gt_atTop (0:ℝ)] with t h ht
  rw [klFun_apply, le_div_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_left h ht.le]

theorem fullCost_eq_components (q p : S → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) :
    fullCost q p = ∑ i, (if q i = 0 then (if p i = 0 then 0 else ⊤)
      else ENNReal.ofReal (q i*klFun (p i/q i))) := by
  classical
  by_cases h : supported q p
  · rw [fullCost, if_pos h, KL.deviation, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl; intro i _
      by_cases hi : q i = 0
      · simp [hi, h i (by simp [hi])]
      · simp [hi]
    · intro i _
      exact mul_nonneg (hq i) (klFun_nonneg (div_nonneg (hp i) (hq i)))
  · rw [fullCost, if_neg h]
    apply Eq.symm
    have hx : ∃ i, ¬0 < q i ∧ p i ≠ 0 := by
      by_contra! hn
      exact h (fun i hi => hn i (le_of_not_gt hi))
    obtain ⟨i,hq',hp'⟩ := hx
    exact ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, by
      simp [le_antisymm (le_of_not_gt hq') (hq i), hp']⟩

theorem restrict_simplex {q p : S → ℝ} (hp : p ∈ stdSimplex ℝ S) (hz : supported q p) :
    restrict q p ∈ stdSimplex ℝ (Support q) :=
  ⟨fun i => hp.1 i.val, (sum_support q p hz).trans hp.2⟩

theorem lift_simplex {q : S → ℝ} {r : Support q → ℝ} (hr : r ∈ stdSimplex ℝ (Support q)) :
    lift q r ∈ stdSimplex ℝ S := by
  have hz : supported q (lift q r) := fun i hi => by simp [lift,hi]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : 0 < q i
    · simpa [lift,hi] using hr.1 ⟨i,hi⟩
    · simp [lift,hi]
  · rw [← sum_support q _ hz]
    have he (i : Support q) : lift q r i.val = r i := by simp [lift,i.property]
    simpa only [he] using hr.2

theorem restrict_mean (q b p : S → ℝ) (hz : supported q p) :
    KL.mean (restrict q b) (restrict q p) = Reduction.rowPayoff b p :=
  sum_support q (fun i => p i * b i) (fun i hi => by simp [hz i hi])

theorem restrict_deviation {q : S → ℝ} (hq : ∀ i, 0 ≤ q i) (p : S → ℝ) :
    KL.deviation (restrict q q) (restrict q p) = KL.deviation q p := by
  apply sum_support q (fun i => q i * klFun (p i/q i))
  intro i hi
  simp [le_antisymm (le_of_not_gt hi) (hq i)]

theorem restrict_dual {q : S → ℝ} (hq : ∀ i, 0 ≤ q i) (b : S → ℝ) (β α : ℝ) :
    KL.dual (restrict q q) (restrict q b) β α = KL.dual q b β α := by
  unfold KL.dual
  congr 2
  apply sum_support q (fun i => q i * exp (-α*b i))
  intro i hi
  simp [le_antisymm (le_of_not_gt hi) (hq i)]

theorem projection_eq (q b : S → ℝ) (hq : ∀ i, 0 ≤ q i) (β : ℝ) :
    Reduction.projection (fullCost q) b β =
      Reduction.projection (fun p => ENNReal.ofReal (KL.deviation (restrict q q) p))
        (restrict q b) β := by
  classical
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    have hs : supported q (lift q r) := fun i hi => by simp [lift,hi]
    have hres : restrict q (lift q r) = r := by funext i; simp [restrict, lift, i.property]
    have he := restrict_mean q b (lift q r) hs
    rw [hres] at he
    have h := Reduction.projection_le_cost (d := fullCost q) (b := b)
      (show lift q r ∈ Reduction.cappedRows b β from ⟨lift_simplex hr.1, he.ge.trans hr.2⟩)
    rw [fullCost, if_pos hs, ← restrict_deviation hq _, hres] at h
    exact h
  · apply le_sInf
    rintro _ ⟨p,hp,rfl⟩
    by_cases hz : supported q p
    · have h := Reduction.projection_le_cost (d := fun r => ENNReal.ofReal (KL.deviation (restrict q q) r))
        (show restrict q p ∈ Reduction.cappedRows (restrict q b) β from
          ⟨restrict_simplex hp.1 hz, (restrict_mean q b p hz).le.trans hp.2⟩)
      simpa only [fullCost, if_pos hz, restrict_deviation hq] using h
    · simp [fullCost,hz]

theorem projection_of_optimizer (q b : S → ℝ) (hq : ∀ i, 0 ≤ q i) (β : ℝ)
    (p : Support q → ℝ) (hp : p ∈ stdSimplex ℝ (Support q)) (hc : KL.mean (restrict q b) p ≤ β)
    (hopt : ∀ r ∈ stdSimplex ℝ (Support q), KL.mean (restrict q b) r ≤ β →
      KL.deviation (restrict q q) p ≤ KL.deviation (restrict q q) r) :
    Reduction.projection (fullCost q) b β = ENNReal.ofReal (KL.deviation (restrict q q) p) := by
  rw [projection_eq q b hq β]
  apply le_antisymm (Reduction.projection_le_cost ⟨hp,hc⟩)
  apply le_sInf
  rintro _ ⟨r,hr,rfl⟩
  exact ENNReal.ofReal_le_ofReal (hopt r hr.1 hr.2)

/-- Proposition 6 in the original state space. The strict cap compares against
the minimum payoff on positive nominal support. -/
theorem full_projection_duality (q b : S → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {β : ℝ} (hstrict : ∃ i, 0 < q i ∧ b i < β) :
    ∃ α : ℝ, 0 ≤ α ∧
      Reduction.projection (fullCost q) b β = ENNReal.ofReal (KL.dual q b β α) ∧
      ∀ a : ℝ, 0 ≤ a → KL.dual q b β a ≤ KL.dual q b β α := by
  obtain ⟨i,hi,hb⟩ := hstrict
  let j : Support q := ⟨i,hi⟩
  letI : Nonempty (Support q) := ⟨j⟩
  obtain ⟨p,hp,hcap,α,ha,he,hopt,hmax⟩ := KL.projection_duality (q := restrict q q)
    (fun k : Support q => k.property : ∀ k, 0 < restrict q q k)
    (sum_nominal hq hs) (restrict q b) (show ∃ k, restrict q b k < β from ⟨j,hb⟩)
  refine ⟨α,ha,?_,?_⟩
  · rw [projection_of_optimizer q b hq β p hp hcap hopt, he, restrict_dual hq b]
  · simpa only [restrict_dual hq b] using hmax

/-- Theorem 6 in the original state space. The midpoint calculation only
visits positive-probability states. Its affine certificate is valid at every
cap, including caps with infinite projection cost. -/
theorem full_projection_search (q b : S → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (i : Support q) {β ω qmin M δ : ℝ} (hβ : 0 ≤ β) (hω : 0 < ω)
    (hslack : ω ≤ β - b i) (hmin : 0 < qmin) (hmq : qmin ≤ q i)
    (hM : 0 ≤ M) (hb : ∀ j : Support q, b j ≤ M) (hδ : 0 < δ) :
    let U := -log qmin / ω
    let n := Bisection.steps (M * U) δ
    let m := (Bisection.bracket (fun a => decide (0 <
      KL.mean (restrict q b) (KL.tilted (restrict q q) (restrict q b) a) - β)) 0 U n).1
    let low := KL.dual q b β m
    low ≤ (Reduction.projection (fullCost q) b β).toReal ∧
      (Reduction.projection (fullCost q) b β).toReal ≤ low + M*U/2^n ∧
      M*U/2^n ≤ δ ∧ ∀ β', ENNReal.ofReal (low-m*(β'-β)) ≤ Reduction.projection (fullCost q) b β' := by
  letI : Nonempty (Support q) := ⟨i⟩
  obtain ⟨p,hp,hcap,hopt,hlo,hhi,hδ',hcert⟩ := KL.bisection_accuracy (q := restrict q q)
    (fun k => k.property) (sum_nominal hq hs) (restrict q b) i hβ hω hslack hmin hmq hM hb hδ
  have hn : 0 ≤ KL.deviation (restrict q q) p := Finset.sum_nonneg (fun j _ =>
    mul_nonneg j.property.le (klFun_nonneg (div_nonneg (hp.1 j) j.property.le)))
  have hval := projection_of_optimizer q b hq β p hp hcap hopt
  simp only [restrict_dual hq b] at hlo hhi hcert
  refine ⟨?_, ?_, hδ', ?_⟩
  · simpa only [hval, ENNReal.toReal_ofReal hn] using hlo
  · simpa only [hval, ENNReal.toReal_ofReal hn] using hhi
  · intro β'
    rw [projection_eq q b hq β']
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hcert β' r hr.1 hr.2)

end RobustMDP.KLSupport
