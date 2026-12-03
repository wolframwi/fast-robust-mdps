import RobustMDP.Policy
import RobustMDP.Reduction
import RobustMDP.FiniteCost

/-! # Corollary 1 for the Bellman operator and ambiguity set of Proposition 1 -/

namespace RobustMDP.PolicyRecovery

open RobustMDP.Reduction
open scoped ENNReal NNReal BigOperators

variable {A S : Type*} [Fintype A] [Fintype S]

/-- Retain infinity when viewing a nonnegative deviation as an extended real cost. -/
noncomputable def signedCost (x : ℝ≥0∞) : WithTop ℝ :=
  if x = ⊤ then ⊤ else ↑x.toReal

@[simp] theorem signedCost_top : signedCost ⊤ = ⊤ := by simp [signedCost]

@[simp] theorem signedCost_coe (x : ℝ≥0) : signedCost x = ↑(x : ℝ) := by simp [signedCost]

theorem signedCost_lt_top {x : ℝ≥0∞} : signedCost x < ⊤ ↔ x < ⊤ := by
  by_cases h : x = ⊤ <;> simp [signedCost, h, lt_top_iff_ne_top]

theorem signedCost_le {x y : ℝ≥0∞} : signedCost x ≤ signedCost y ↔ x ≤ y := by
  by_cases hx : x = ⊤
  · by_cases hy : y = ⊤ <;> simp [signedCost, hx, hy]
  · by_cases hy : y = ⊤
    · simp [hy]
    · simp only [signedCost, if_neg hx, if_neg hy, WithTop.coe_le_coe]
      exact ENNReal.toReal_le_toReal hx hy

theorem signedCost_sum (f : A → ℝ≥0∞) : signedCost (∑ a, f a) = ∑ a, signedCost (f a) := by
  classical
  by_cases hf : ∀ a, f a ≠ ⊤
  · have hs : (∑ a, f a) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => hf a
    simp only [signedCost, if_neg hs, if_neg (hf _), ENNReal.toReal_sum (fun a _ => hf a),
      WithTop.coe_sum]
  · push Not at hf
    obtain ⟨a, ha⟩ := hf
    have he : (∑ i, f i) = ⊤ := ENNReal.sum_eq_top.mpr ⟨a, Finset.mem_univ a, ha⟩
    rw [he, signedCost_top]
    symm
    exact WithTop.sum_eq_top.mpr ⟨a, Finset.mem_univ a, by simp [ha]⟩

/-- Transition rows which can occur in a finite uncertainty budget. -/
def Row (d : (S → ℝ) → ℝ≥0∞) := {p : S → ℝ // p ∈ stdSimplex ℝ S ∧ d p ≠ ⊤}

noncomputable def cost (d : A → (S → ℝ) → ℝ≥0∞) (a : A) (p : Row (d a)) : ℝ :=
  (d a p.val).toReal

def payoff (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (a : A) (p : Row (d a)) : ℝ :=
  rowPayoff (b a) p.val

noncomputable def profile (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (a : A) (t : ℝ) :
    WithTop ℝ := signedCost (projection (d a) (b a) t)

omit [Fintype A] in
theorem isProjection (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    Policy.IsProjection (payoff d b) (cost d) (profile d b) := by
  intro a t
  constructor
  · rintro c ⟨x, hx, rfl⟩
    have he := signedCost_le.mpr (projection_le_cost (d := d a) (b := b a)
      (p := x.val) (θ := t) ⟨x.property.1, hx⟩)
    simpa [profile, cost, signedCost, x.property.2] using he
  · intro c hc
    by_cases hf : projection (d a) (b a) t < ⊤
    · obtain ⟨p, hcap, he⟩ := projection_attained (hl a) hf
      let x : Row (d a) := ⟨p, hcap.1, he.trans_ne hf.ne⟩
      have hle : c ≤ (↑(cost d a x) : WithTop ℝ) := hc ⟨x, hcap.2, rfl⟩
      simpa [cost, x, profile, signedCost, hf.ne, he] using hle
    · simp [profile, (not_lt_top_iff.mp hf)]

omit [Fintype A] in
theorem finiteAttainment (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    Policy.FiniteAttainment (payoff d b) (cost d) (profile d b) := by
  intro a t ht
  have hf : projection (d a) (b a) t < ⊤ := signedCost_lt_top.mp ht
  obtain ⟨p, hcap, he⟩ := projection_attained (hl a) hf
  exact ⟨⟨p, hcap.1, he.trans_ne hf.ne⟩, hcap.2,
    by simp [cost, Policy.finiteValue, profile, signedCost, hf.ne, he]⟩

omit [Fintype A] in
theorem canMix (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (hconv : ∀ a, RowConvex (d a)) : Policy.CanMix (payoff d b) (cost d) := by
  intro a x y u v hu hv huv
  let z := u • x.val + v • y.val
  have hz : z ∈ stdSimplex ℝ S := convex_stdSimplex ℝ S x.property.1 y.property.1 hu hv huv
  have hj := hconv a x.val x.property.1 y.val y.property.1 u v hu hv huv
  have hux := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := u)) x.property.2
  have hvy := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := v)) y.property.2
  have hf := ENNReal.add_ne_top.mpr ⟨hux, hvy⟩
  refine ⟨⟨z, hz, ne_top_of_le_ne_top hf hj⟩, ?_, ?_⟩
  · exact le_of_eq (rowPayoff_combo (b a) x.val y.val u v)
  · have h := ENNReal.toReal_mono hf hj
    simpa only [cost, z, ENNReal.toReal_add hux hvy, ENNReal.toReal_ofReal_mul _ _ hu,
      ENNReal.toReal_ofReal_mul _ _ hv] using h

theorem feasible_cap_iff (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (κ : ℝ≥0) (t : ℝ) :
    (∑ a, profile d b a t) ≤ (↑(κ : ℝ) : WithTop ℝ) ↔ totalProjection d b t ≤ κ := by
  simpa only [profile, totalProjection, signedCost_sum, signedCost_coe] using
    (signedCost_le (x := totalProjection d b t) (y := κ))

private theorem capped_opponent (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (κ : ℝ≥0) (θ : ℝ)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hb : totalProjection d b θ ≤ κ) :
    ∃ p : (a : A) → Row (d a), (∑ a, cost d a (p a)) ≤ (κ : ℝ) ∧
      ∀ a, payoff d b a (p a) ≤ θ := by
  obtain ⟨p, hp, hcap⟩ := (totalProjection_le_iff d b κ θ hl).mp hb
  obtain ⟨hf, hr⟩ := FiniteCost.budget_toReal (f := fun a => d a (p a)) hp.2
  exact ⟨fun a => ⟨p a, hp.1 a, hf a⟩, hr, hcap⟩

private theorem worst_eq_of_guarantee (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (κ : ℝ≥0) {θ : ℝ} {π : A → ℝ} (hπ : Policy.IsPolicy π)
    (hg : Policy.Guarantees (payoff d b) (cost d) κ π θ)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hb : totalProjection d b θ ≤ κ) :
    worstPayoff b (ambiguity d κ) π = θ := by
  obtain ⟨p, hp, hcap⟩ := (totalProjection_le_iff d b κ θ hl).mp hb
  have hlow (q : A → S → ℝ) (hq : q ∈ ambiguity d κ) : θ ≤ mixedPayoff b q π := by
    obtain ⟨hf, hr⟩ := FiniteCost.budget_toReal (f := fun a => d a (q a)) hq.2
    exact hg (fun a => ⟨q a, hq.1 a, hf a⟩) hr
  have hbound : θ ∈ lowerBounds ((fun q => mixedPayoff b q π) '' ambiguity d κ) := by
    rintro _ ⟨q, hq, rfl⟩
    exact hlow q hq
  have hu : mixedPayoff b p π ≤ θ := by
    calc
      _ ≤ ∑ a, π a * θ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hcap a) (hπ.1 a)
      _ = θ := by rw [← Finset.sum_mul, hπ.2, one_mul]
  exact le_antisymm ((csInf_le ⟨θ, hbound⟩ ⟨p, hp, rfl⟩).trans hu)
    (le_csInf ⟨_, p, hp, rfl⟩ hbound)

/-- The global supporting-line condition defining the subdifferential at a finite cap. -/
def Supports (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (θ : ℝ) (g : A → ℝ) : Prop :=
  ∀ a t, (↑(Policy.finiteValue (profile d b a) θ + g a * (t - θ)) : WithTop ℝ) ≤
    profile d b a t

/-- Corollary 1. The first branch gives the deterministic optimizer. In the
second branch the budget is tight, all profiles are finite near the optimum,
subgradients exist, and *every* choice of subgradients recovers a policy
attaining the original max-min Bellman value. -/
theorem policy_recovery [Nonempty A] [DecidableEq A]
    (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (κ : ℝ≥0) (hκ : 0 < κ)
    (nominal : A → S → ℝ) (hn : ∀ a, nominal a ∈ stdSimplex ℝ S)
    (hzero : ∀ a, d a (nominal a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hv : ∀ a, RowConvex (d a)) :
    let θ := bellmanValue b (ambiguity d κ)
    (∀ i : A, (∀ t < θ, projection (d i) (b i) t = ⊤) →
      (fun a => if a = i then (1 : ℝ) else 0) ∈ stdSimplex ℝ A ∧
      worstPayoff b (ambiguity d κ) (fun a => if a = i then 1 else 0) = θ) ∧
    ((∀ a, ∃ t < θ, projection (d a) (b a) t < ⊤) →
      totalProjection d b θ = (κ : ℝ≥0∞) ∧
      (∀ a, ∃ l < θ, ∀ t ∈ Set.Ioi l, projection (d a) (b a) t < ⊤) ∧
      (∃ g, Supports d b θ g) ∧
      ∀ g, Supports d b θ g → (∑ a, g a) < 0 ∧
        (fun a => g a / ∑ j, g j) ∈ stdSimplex ℝ A ∧
        worstPayoff b (ambiguity d κ) (fun a => g a / ∑ j, g j) = θ) := by
  dsimp only
  set θ := bellmanValue b (ambiguity d κ)
  have hp := isProjection d b hl
  have hf := bellmanValue_isLeast b d κ nominal hn hzero hl hv
  have hfirst : IsLeast {t : ℝ | (∑ a, profile d b a t) ≤ (↑(κ : ℝ) : WithTop ℝ)} θ :=
    ⟨(feasible_cap_iff d b κ θ).mpr hf.1, fun _ ht => hf.2 ((feasible_cap_iff d b κ _).mp ht)⟩
  have hcap := capped_opponent d b κ θ hl hf.1
  constructor
  · intro i hinf
    obtain ⟨hπ, hg, _⟩ := Policy.pure_recovery hp i
      (fun t ht => by simp [profile, hinf t ht]) hcap
    exact ⟨hπ, worst_eq_of_guarantee d b κ hπ hg hl hf.1⟩
  · intro hleft
    have hfinite (a : A) : ∃ l < θ, profile d b a l < ⊤ := by
      obtain ⟨l, hθ, ht⟩ := hleft a
      exact ⟨l, hθ, signedCost_lt_top.mpr ht⟩
    have hi (a : A) := Policy.interior_of_finite_left hp (hfinite a)
    have hconv (a : A) := Policy.convex_profile hp (finiteAttainment d b hl) (canMix d b hv) a
    have hcont := Policy.continuous_aggregate hconv hi
    have hext := Policy.tight_at_first_cap hfirst hcont
    have he : signedCost (totalProjection d b θ) = signedCost (κ : ℝ≥0∞) := by
      simpa only [totalProjection, signedCost_sum, signedCost_coe, profile] using hext
    refine ⟨le_antisymm (signedCost_le.mp he.le) (signedCost_le.mp he.ge), ?_, ?_, ?_⟩
    · intro a
      obtain ⟨l, hθ, ht⟩ := Policy.finite_near_cap hp (hfinite a)
      exact ⟨l, hθ, fun t h => signedCost_lt_top.mp (ht t h)⟩
    · choose g hg using fun a => Policy.supporting_slope_exists (hconv a) (hi a)
      exact ⟨g, hg⟩
    · intro g hg
      let nom (a : A) : Row (d a) := ⟨nominal a, hn a, by simp [hzero a]⟩
      have hreal (a : A) :
          profile d b a θ = ↑(Policy.finiteValue (profile d b a) θ) :=
        (Policy.coe_finiteValue (interior_subset (hi a))).symm
      obtain ⟨hneg, hπ, hguar, _⟩ := Policy.mixed_recovery hp
        (fun _ _ => ENNReal.toReal_nonneg) nom (fun a => by simp [nom, cost, hzero a])
        (show (0 : ℝ) < κ by exact_mod_cast hκ) hfirst hcont hcap
        (fun a => Policy.finiteValue (profile d b a) θ) g hreal hg
      exact ⟨hneg, hπ, worst_eq_of_guarantee d b κ hπ hguar hl hf.1⟩

end RobustMDP.PolicyRecovery
