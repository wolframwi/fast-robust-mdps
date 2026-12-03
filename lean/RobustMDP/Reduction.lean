import Mathlib

/-!
# Proposition 1: reduction of a robust Bellman update

We fix a state and absorb the reward and continuation value into the real array
`b`. Each `d a` is the deviation from the fixed nominal row of action `a`.
Only restrictions of these functions to the probability simplex affect the
definitions. Extended nonnegative reals give an empty projection the value
`⊤` and allow infinite deviation on feasible rows.

The final theorem states both attainment and the value identity, with the
Bellman value defined by the original order of play. Its assumptions are
the Jensen inequality, relative lower semicontinuity, and zero deviation
at a nominal distribution. The proof permits any finite nonnegative budget.
-/

open Set
open scoped BigOperators ENNReal NNReal

namespace RobustMDP.Reduction

variable {A S : Type*} [Fintype A] [Fintype S]

/-- Expected payoff for a single transition row. -/
def rowPayoff (b p : S → ℝ) : ℝ := ∑ s, p s * b s

/-- Expected payoff for a randomized action and a collection of transition rows. -/
def mixedPayoff (b p : A → S → ℝ) (π : A → ℝ) : ℝ :=
  ∑ a, π a * rowPayoff (b a) (p a)

def rows (A S : Type*) [Fintype S] : Set (A → S → ℝ) :=
  {p | ∀ a, p a ∈ stdSimplex ℝ S}

def ambiguity (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0) : Set (A → S → ℝ) :=
  rows A S ∩ (fun p => ∑ a, d a (p a)) ⁻¹' Iic (κ : ℝ≥0∞)

def cappedRows (b : S → ℝ) (θ : ℝ) : Set (S → ℝ) :=
  stdSimplex ℝ S ∩ (rowPayoff b) ⁻¹' Iic θ

noncomputable def projection (d : (S → ℝ) → ℝ≥0∞) (b : S → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  sInf (d '' cappedRows b θ)

noncomputable def totalProjection (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (θ : ℝ) : ℝ≥0∞ := ∑ a, projection (d a) (b a) θ

noncomputable def worstPayoff (b : A → S → ℝ) (C : Set (A → S → ℝ)) (π : A → ℝ) : ℝ :=
  sInf ((fun p => mixedPayoff b p π) '' C)

noncomputable def bellmanValue (b : A → S → ℝ) (C : Set (A → S → ℝ)) : ℝ :=
  sSup (worstPayoff b C '' stdSimplex ℝ A)

private theorem continuous_rowPayoff (b : S → ℝ) : Continuous (rowPayoff b) := by
  unfold rowPayoff
  fun_prop

private theorem continuous_payoff_left (b : A → S → ℝ) (π : A → ℝ) :
    Continuous (fun p => mixedPayoff b p π) := by
  unfold mixedPayoff rowPayoff
  fun_prop

private theorem continuous_payoff_right (b p : A → S → ℝ) :
    Continuous (mixedPayoff b p) := by
  unfold mixedPayoff
  fun_prop

theorem projection_le_cost {d : (S → ℝ) → ℝ≥0∞} {b p : S → ℝ} {θ : ℝ}
    (hp : p ∈ cappedRows b θ) : projection d b θ ≤ d p :=
  sInf_le ⟨p, hp, rfl⟩

/-- A finite profile value is attained even if the deviation can be infinite elsewhere. -/
theorem projection_attained {d : (S → ℝ) → ℝ≥0∞} {b : S → ℝ} {θ : ℝ}
    (hlsc : LowerSemicontinuousOn d (stdSimplex ℝ S))
    (hfinite : projection d b θ < ⊤) :
    ∃ p ∈ cappedRows b θ, d p = projection d b θ := by
  have hn : (cappedRows b θ).Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    simp [projection, he] at hfinite
  have hk : IsCompact (cappedRows b θ) :=
    (isCompact_stdSimplex ℝ S).inter_right (isClosed_Iic.preimage (continuous_rowPayoff b))
  obtain ⟨p, hp, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hn hk (hlsc.mono fun _ h => h.1)
  refine ⟨p, hp, le_antisymm ?_ (projection_le_cost hp)⟩
  apply le_sInf
  rintro _ ⟨q, hq, rfl⟩
  exact (isMinOn_iff.mp hmin) q hq

/-- Actionwise projection budgets characterize the simultaneous payoff cap. -/
theorem totalProjection_le_iff (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (κ : ℝ≥0) (θ : ℝ) (hlsc : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    totalProjection d b θ ≤ κ ↔
      ∃ p ∈ ambiguity d κ, ∀ a, rowPayoff (b a) (p a) ≤ θ := by
  classical
  constructor
  · intro h
    have hrow (a : A) : projection (d a) (b a) θ < ⊤ := by
      have hle : projection (d a) (b a) θ ≤ totalProjection d b θ :=
        Finset.single_le_sum (f := fun i => projection (d i) (b i) θ)
          (fun _ _ => bot_le) (Finset.mem_univ a)
      exact lt_of_le_of_lt (hle.trans h) ENNReal.coe_lt_top
    choose p hp hcost using fun a => projection_attained (hlsc a) (hrow a)
    refine ⟨p, ⟨fun a => (hp a).1, ?_⟩, fun a => (hp a).2⟩
    change (∑ a, d a (p a)) ≤ (κ : ℝ≥0∞)
    simpa only [hcost, totalProjection] using h
  · rintro ⟨p, hp, hcap⟩
    apply le_trans _ hp.2
    exact Finset.sum_le_sum fun a _ => projection_le_cost ⟨hp.1 a, hcap a⟩

/-- Convexity of an extended-real deviation on the simplex, with real simplex coefficients. -/
def RowConvex (d : (S → ℝ) → ℝ≥0∞) : Prop :=
  ∀ x ∈ stdSimplex ℝ S, ∀ y ∈ stdSimplex ℝ S, ∀ t u : ℝ,
    0 ≤ t → 0 ≤ u → t + u = 1 →
    d (t • x + u • y) ≤ ENNReal.ofReal t * d x + ENNReal.ofReal u * d y

theorem convex_ambiguity (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0)
    (hconv : ∀ a, RowConvex (d a)) : Convex ℝ (ambiguity d κ) := by
  intro p hp q hq t u ht hu htu
  refine ⟨fun a => convex_stdSimplex ℝ S (hp.1 a) (hq.1 a) ht hu htu, ?_⟩
  change (∑ a, d a (t • p a + u • q a)) ≤ (κ : ℝ≥0∞)
  calc
    _ ≤ ∑ a, (ENNReal.ofReal t * d a (p a) + ENNReal.ofReal u * d a (q a)) :=
      Finset.sum_le_sum fun a _ => hconv a _ (hp.1 a) _ (hq.1 a) t u ht hu htu
    _ = ENNReal.ofReal t * (∑ a, d a (p a)) + ENNReal.ofReal u * (∑ a, d a (q a)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal t * κ + ENNReal.ofReal u * κ :=
      add_le_add (mul_le_mul_right hp.2 _) (mul_le_mul_right hq.2 _)
    _ = κ := by rw [← add_mul, ← ENNReal.ofReal_add ht hu, htu]; simp

theorem compact_ambiguity (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0)
    (hlsc : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    IsCompact (ambiguity d κ) := by
  have hd : ∀ a : A, LowerSemicontinuousOn (fun p : A → S → ℝ => d a (p a)) (rows A S) := by
    intro a
    exact (hlsc a).comp (continuous_apply a).continuousOn (fun _ hp => hp a)
  have hsum : LowerSemicontinuousOn (fun p : A → S → ℝ => ∑ a, d a (p a)) (rows A S) :=
    lowerSemicontinuousOn_sum (fun a _ => hd a)
  obtain ⟨closedSet, hclosed, he⟩ := (lowerSemicontinuousOn_iff_preimage_Iic.mp hsum) (κ : ℝ≥0∞)
  have hrows : IsCompact (rows A S) := isCompact_pi_infinite (fun _ => isCompact_stdSimplex ℝ S)
  unfold ambiguity
  rw [he]
  exact hrows.inter_right hclosed

theorem rowPayoff_combo (b x y : S → ℝ) (t u : ℝ) :
    rowPayoff b (t • x + u • y) = t * rowPayoff b x + u * rowPayoff b y := by
  unfold rowPayoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem mixed_combo_left (b p q : A → S → ℝ) (π : A → ℝ) (t u : ℝ) :
    mixedPayoff b (t • p + u • q) π = t * mixedPayoff b p π + u * mixedPayoff b q π := by
  unfold mixedPayoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change π a * rowPayoff (b a) (t • p a + u • q a) = _
  rw [rowPayoff_combo]
  ring

private theorem mixed_combo_right (b p : A → S → ℝ) (π ν : A → ℝ) (t u : ℝ) :
    mixedPayoff b p (t • π + u • ν) = t * mixedPayoff b p π + u * mixedPayoff b p ν := by
  unfold mixedPayoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem mixedPayoff_le_of_caps (b p : A → S → ℝ) {π : A → ℝ} (hπ : π ∈ stdSimplex ℝ A)
    {θ : ℝ} (hcap : ∀ a, rowPayoff (b a) (p a) ≤ θ) : mixedPayoff b p π ≤ θ := by
  calc
    _ ≤ ∑ a, π a * θ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcap a) (hπ.1 a)
    _ = θ := by rw [← Finset.sum_mul, hπ.2, one_mul]

/-- For a compact convex set of transition rows, Sion's theorem identifies
the order-of-play value with the least jointly achievable payoff cap. -/
theorem bellman_least_common_cap [Nonempty A] (b : A → S → ℝ) (C : Set (A → S → ℝ))
    (hnC : C.Nonempty) (hcC : Convex ℝ C) (hkC : IsCompact C) :
    IsLeast {θ : ℝ | ∃ p ∈ C, ∀ a, rowPayoff (b a) (p a) ≤ θ} (bellmanValue b C) := by
  classical
  have hsimplex : (stdSimplex ℝ A).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.choice (inferInstance : Nonempty A))⟩
  obtain ⟨p, hp, π, hπ, hs⟩ := Sion.exists_isSaddlePointOn (f := mixedPayoff b)
    hnC hcC hkC
    (fun ν _ => (continuous_payoff_left b ν).continuousOn.lowerSemicontinuousOn)
    (fun ν _ => (show ConvexOn ℝ C (fun q => mixedPayoff b q ν) from
      ⟨hcC, fun x _ y _ t u _ _ _ => le_of_eq (mixed_combo_left b x y ν t u)⟩).quasiconvexOn)
    (convex_stdSimplex ℝ A) hsimplex (isCompact_stdSimplex ℝ A)
    (fun q _ => (continuous_payoff_right b q).continuousOn.upperSemicontinuousOn)
    (fun q _ => (show ConcaveOn ℝ (stdSimplex ℝ A) (mixedPayoff b q) from
      ⟨convex_stdSimplex ℝ A,
        fun ν _ μ _ t u _ _ _ => le_of_eq (mixed_combo_right b q ν μ t u).symm⟩).quasiconcaveOn)
  let value := mixedPayoff b p π
  have hbound (ν : A → ℝ) {q : A → S → ℝ} (hq : q ∈ C) :
      worstPayoff b C ν ≤ mixedPayoff b q ν := by
    exact csInf_le (hkC.image (continuous_payoff_left b ν)).bddBelow ⟨q, hq, rfl⟩
  have hπval : worstPayoff b C π = value := by
    refine le_antisymm (hbound π hp) (le_csInf ⟨_, p, hp, rfl⟩ ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hs q hq π hπ
  have hval : bellmanValue b C = value := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨π, hπ, hπval⟩, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    exact (hbound ν hp).trans (hs p hp ν hν)
  rw [hval]
  constructor
  · refine ⟨p, hp, fun a => ?_⟩
    have hvert := hs p hp _ (ite_eq_mem_stdSimplex ℝ a)
    simpa [mixedPayoff, ite_mul] using hvert
  · intro θ hθ
    obtain ⟨q, hq, hcap⟩ := hθ
    exact (hs q hq π hπ).trans (mixedPayoff_le_of_caps b q hπ hcap)

/-- Proposition 1. The max-min from the Bellman equation is the *least* feasible
cap. All extensions of the row deviations outside the simplex give the same result. -/
theorem bellmanValue_isLeast [Nonempty A]
    (b : A → S → ℝ) (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0)
    (nominal : A → S → ℝ) (hn : ∀ a, nominal a ∈ stdSimplex ℝ S)
    (hzero : ∀ a, d a (nominal a) = 0)
    (hlsc : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hconv : ∀ a, RowConvex (d a)) :
    IsLeast {θ : ℝ | totalProjection d b θ ≤ κ} (bellmanValue b (ambiguity d κ)) := by
  classical
  let C := ambiguity d κ
  have hnC : C.Nonempty := by
    refine ⟨nominal, hn, ?_⟩
    change (∑ a, d a (nominal a)) ≤ (κ : ℝ≥0∞)
    simp [hzero]
  have hkC : IsCompact C := compact_ambiguity d κ hlsc
  have hcC : Convex ℝ C := convex_ambiguity d κ hconv
  have capsEq : {θ : ℝ | totalProjection d b θ ≤ κ} =
      {θ : ℝ | ∃ p ∈ C, ∀ a, rowPayoff (b a) (p a) ≤ θ} :=
    Set.ext (fun θ => totalProjection_le_iff d b κ θ hlsc)
  rw [capsEq]
  exact bellman_least_common_cap b C hnC hcC hkC

end RobustMDP.Reduction
