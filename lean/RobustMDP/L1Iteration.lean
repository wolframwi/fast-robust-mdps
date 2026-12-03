import RobustMDP.L1Bellman
import RobustMDP.L1Table
import RobustMDP.Selection

/-! # Exact weighted one-norm iteration from raw action rows

The state enumeration stores an integer tag on each input line and recovers
the original state after the supporting stack has been computed.
-/

open scoped NNReal BigOperators

namespace RobustMDP.L1

variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]

noncomputable def stateTag (s : S) : ℕ := (Fintype.equivFin S s).val

noncomputable def fromStateTag (j : ℕ) : S :=
  if hj : j < Fintype.card S then (Fintype.equivFin S).symm ⟨j,hj⟩
  else Classical.choice inferInstance

theorem stateTag_inverse (s : S) : fromStateTag (stateTag s) = s := by
  unfold stateTag fromStateTag
  simp [(Fintype.equivFin S s).isLt]

/-- Action data compiled directly from unsorted payoffs, positive weights,
and a nominal probability row. -/
noncomputable def rawActionData (b σ n : S → ℝ) : ExactPolicy.Profile :=
  actionData b σ n (Prepare.segments b σ stateTag fromStateTag stateTag_inverse)

/-- Corollary 2, per state, using the verified median-of-medians selector. -/
theorem weighted_bellman [DecidableEq A] [DecidableEq S]
    (b σ n : A → S → ℝ) (hσ : ∀ a i, 0 < σ a i) (hn : ∀ a, n a ∈ stdSimplex ℝ S)
    (κ : ℝ≥0) (hκ : 0 < κ) :
    let p := fun a => rawActionData (b a) (σ a) (n a)
    let lower := fun a => (p a).lower
    let nom := fun a => Reduction.rowPayoff (b a) (n a)
    let merged := Exact.merge (Finset.univ.toList.map fun a => ((p a).first,(p a).events))
    let out := Exact.solve Exact.Selection.linearMedian merged.1 merged.2 (κ:ℝ)
      (lower (ExactPolicy.maxIndex lower)) (nom (ExactPolicy.maxIndex nom))
    let π := ExactPolicy.recoveredPolicy p out.1
    let d := fun a => deviation (σ a) (n a)
    out.1 = Reduction.bellmanValue b (Reduction.ambiguity d κ) ∧
      π ∈ stdSimplex ℝ A ∧ Reduction.worstPayoff b (Reduction.ambiguity d κ) π = out.1 ∧
      out.2 ≤ 4 * Fintype.card A * Fintype.card S := by
  exact bellman_from_segments Exact.Selection.linearMedian b σ n hσ hn κ hκ
    (fun a => Prepare.segments (b a) (σ a) stateTag fromStateTag stateTag_inverse)
    (fun a => Prepare.segments_descending (b a) (σ a) stateTag fromStateTag stateTag_inverse)

end RobustMDP.L1
