import RobustMDP.PolicyPerformance

/-! # Finite-horizon backward induction for stagewise rectangular ambiguity

The deviation budgets, stage rewards, nominal transitions and discount may
vary by stage. The terminal value is arbitrary. A plan is a sequence of
state-dependent randomized decisions, one per remaining stage.
-/

namespace RobustMDP.FiniteHorizon

open RobustMDP.Reduction RobustMDP.PolicyPerformance
open scoped BigOperators NNReal ENNReal

variable {A S : Type*} [Fintype A] [Fintype S] [Nonempty A]

structure Stage (A S : Type*) [Fintype S] where
  reward : S → A → S → ℝ
  discount : ℝ≥0
  deviation : S → A → (S → ℝ) → ℝ≥0∞
  budget : S → ℝ≥0
  positive : ∀ s, 0 < budget s
  nominal : S → A → S → ℝ
  simplex : ∀ s a, nominal s a ∈ stdSimplex ℝ S
  nominal_zero : ∀ s a, deviation s a (nominal s a) = 0
  lsc : ∀ s a, LowerSemicontinuousOn (deviation s a) (stdSimplex ℝ S)
  convex : ∀ s a, RowConvex (deviation s a)

def Stage.model (t : Stage A S) : Model A S where
  reward := t.reward
  C s := ambiguity (t.deviation s) (t.budget s)
  nonempty s := by
    refine ⟨t.nominal s,t.simplex s,?_⟩
    change (∑ a, t.deviation s a (t.nominal s a)) ≤ (t.budget s : ℝ≥0∞)
    simp [t.nominal_zero]
  compact s := compact_ambiguity _ _ (t.lsc s)
  convex s := convex_ambiguity _ _ (t.convex s)
  stochastic _ _ hp := hp.1

noncomputable def value (terminal : S → ℝ) : List (Stage A S) → S → ℝ
  | [] => terminal
  | t :: ts => t.model.optimal t.discount (value terminal ts)

/-- At every nonterminal stage and state, the least common cap with total
projection cost within budget gives the dynamic-programming value. -/
theorem backward_projection (terminal : S → ℝ) (t : Stage A S) (ts : List (Stage A S)) (s : S) :
    IsLeast {θ : ℝ | totalProjection (t.deviation s)
      (t.model.payoff t.discount (value terminal ts) s) θ ≤ t.budget s} (value terminal (t::ts) s) :=
  bellmanValue_isLeast _ _ _ (t.nominal s) (t.simplex s) (t.nominal_zero s) (t.lsc s) (t.convex s)

private theorem stage_policy (t : Stage A S) (v : S → ℝ) :
    ∃ π : S → A → ℝ, (∀ s, π s ∈ stdSimplex ℝ A) ∧
      t.model.evaluation t.discount π v = t.model.optimal t.discount v := by
  classical
  have h (s : S) : ∃ π ∈ stdSimplex ℝ A,
      worstPayoff (t.model.payoff t.discount v s) (t.model.C s) π = t.model.optimal t.discount v s := by
    let b := t.model.payoff t.discount v s
    let θ := t.model.optimal t.discount v s
    have hr := PolicyRecovery.policy_recovery (t.deviation s) b (t.budget s) (t.positive s)
      (t.nominal s) (t.simplex s) (t.nominal_zero s) (t.lsc s) (t.convex s)
    by_cases H : ∃ a, ∀ x < θ, projection (t.deviation s a) (b a) x = ⊤
    · obtain ⟨a,ha⟩ := H
      exact ⟨_,hr.1 a ha⟩
    · have hf (a : A) : ∃ x < θ, projection (t.deviation s a) (b a) x < ⊤ := by
        by_contra! h'
        exact H ⟨a,fun x hx => top_unique (h' x hx)⟩
      obtain ⟨_,_,⟨g,hg⟩,hopt⟩ := hr.2 hf
      exact ⟨_,(hopt g hg).2⟩
  choose π hπ hv using h
  exact ⟨π,hπ,funext hv⟩

inductive Plan (A S : Type*) [Fintype S] [Fintype A] : List (Stage A S) → Type _
  | nil : Plan A S []
  | cons {t : Stage A S} {ts : List (Stage A S)} (π : S → A → ℝ)
      (valid : ∀ s, π s ∈ stdSimplex ℝ A) (tail : Plan A S ts) : Plan A S (t::ts)

noncomputable def Plan.evaluate (terminal : S → ℝ) : {ts : List (Stage A S)} → Plan A S ts → S → ℝ
  | _, .nil => terminal
  | t :: _, .cons π _ tail => t.model.evaluation t.discount π (tail.evaluate terminal)

/-- Backward induction computes the value of an attaining plan, and bounds
the evaluation of every sequence of admissible Markov decisions. -/
theorem backward_optimal (terminal : S → ℝ) (ts : List (Stage A S)) :
    (∃ p : Plan A S ts, p.evaluate terminal = value terminal ts) ∧
      ∀ p : Plan A S ts, p.evaluate terminal ≤ value terminal ts := by
  induction ts with
  | nil =>
    exact ⟨⟨.nil,rfl⟩,fun p => by cases p; exact le_rfl⟩
  | cons t ts ih =>
    obtain ⟨p,hp⟩ := ih.1
    obtain ⟨π,hπ,he⟩ := stage_policy t (value terminal ts)
    constructor
    · exact ⟨.cons π hπ p,by simpa only [Plan.evaluate,value,hp] using he⟩
    · intro plan
      cases plan with
      | cons μ hμ tail =>
        exact (t.model.evaluation_monotone t.discount.coe_nonneg μ hμ (ih.2 tail)).trans
          (t.model.evaluation_le_optimal t.discount μ hμ (value terminal ts))

end RobustMDP.FiniteHorizon
