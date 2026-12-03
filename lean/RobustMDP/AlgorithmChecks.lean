import Mathlib

/-!
# The one-state boundary case of Theorem 3

At one state the nominal row and every candidate probability row have sole
coordinate 1. Choose unit weight and payoff zero. The first theorem below
computes the optimum for every feasible real cap. The second obstruction
is polymorphic in the cap type, so it also applies to a cover by real intervals.
-/

namespace RobustMDP.AlgorithmChecks

/-- The one-state simplex and the cap constraint with payoff zero. -/
noncomputable def singletonFeasible (p cap : ℝ) : Prop :=
  0 ≤ p ∧ p = 1 ∧ 0 * p ≤ cap

/-- Unit-weight distance from the unique nominal row of the one-state simplex. -/
noncomputable def singletonDeviation (p : ℝ) : ℝ :=
  |p - 1|

/-- An attained minimum in the one-state instance of the projection problem. -/
noncomputable def singletonHasValue (cap value : ℝ) : Prop :=
  (∃ p, singletonFeasible p cap ∧ singletonDeviation p = value) ∧
  ∀ p, singletonFeasible p cap → value ≤ singletonDeviation p

theorem singletonProfileZero (cap : ℝ) (hcap : 0 ≤ cap) :
    singletonHasValue cap 0 := by
  constructor
  · exact ⟨1, ⟨zero_le_one, rfl, by simpa using hcap⟩, by simp [singletonDeviation]⟩
  · intro p hp
    obtain ⟨_, hpOne, _⟩ := hp
    subst p
    simp [singletonDeviation]

/-- Any representation by pieces must at least cover every point in its domain.
No assumptions on the shapes of the pieces or the formulas on them are needed. -/
def CoveredBy {X : Type} (n : Nat) (domain : X → Prop) : Prop :=
  ∃ pieces : Fin n → X → Prop, ∀ x, domain x → ∃ i, pieces i x

theorem singletonBoundCannotCover {X : Type} (domain : X → Prop)
    (witness : X) (hwitness : domain witness) :
    ¬ CoveredBy (2 * 1 - 2) domain := by
  rintro ⟨pieces, cover⟩
  obtain ⟨i, _⟩ := cover witness hwitness
  exact Fin.elim0 i

/-- The domain of finite attained optima contains cap zero, so the printed
piece count cannot represent this instance of the weighted one-norm problem. -/
theorem oneStatePieceCountCounterexample :
    ¬ CoveredBy (2 * 1 - 2) (fun cap => ∃ v, singletonHasValue cap v) :=
  singletonBoundCannotCover _ (0 : ℝ) ⟨0, singletonProfileZero 0 (le_refl 0)⟩

end RobustMDP.AlgorithmChecks
