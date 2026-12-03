import RobustMDP.QuadraticEvents
import RobustMDP.Selection

/-! # Deterministic exact squared-norm Bellman update and its work

Counts use real-RAM operations and indexed active-set masks. The state work
charges coordinate or event visits. Selection charges the input length at
each of its recursive calls, including its bounded-size base cases.
-/

namespace RobustMDP.QuadraticEvents

open RobustMDP.Exact RobustMDP.ExactPolicy RobustMDP.Exact.Selection
open scoped BigOperators NNReal ENNReal

variable {S A : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
variable [Fintype A] [Nonempty A] [DecidableEq A]

noncomputable def rowSlots (I : A → Instance S) := ∑ a, ((I a).eventProfile.events.length+1)

noncomputable def combine (I : A → Instance S) :=
  merge (Finset.univ.toList.map (fun (a : A) => ((I a).eventProfile.first, (I a).eventProfile.events)))

noncomputable def lowerBound (I : A → Instance S) : ℝ :=
  let lo := fun a => (I a).eventProfile.lower
  lo (maxIndex lo)

noncomputable def upperBound (I : A → Instance S) : ℝ :=
  let up := fun a => RobustMDP.Reduction.rowPayoff (I a).b (I a).q
  up (maxIndex up)

noncomputable def deterministicUpdate (I : A → Instance S) (k : NNReal) : ℝ × ℕ :=
  let merged := combine I
  solve linearMedian merged.1 merged.2 (k:ℝ) (lowerBound I) (upperBound I)

/-- An upper envelope on the charged work after profiles have been constructed.
The initial and final passes merge profiles, form the initial polynomial and
bracket, and find and normalize the active action slopes. A pivot node has a
bounded number of passes for evaluating, shifting and filtering its list.
The last unit covers solving the final constant-degree equation. -/
noncomputable def updateVisits (I : A → Instance S) (k : NNReal) : ℕ :=
  let m := combine I
  12*rowSlots I + 6*(deterministicUpdate I k).2 +
    solvePivotWork m.1 m.2 (k:ℝ) (lowerBound I) (upperBound I) + 1

/-- Corollary 3 using deterministic groups-of-five median selection. Every
nominal row is an arbitrary simplex point and may contain zeros. -/
theorem deterministic_squared_bellman (I : A → Instance S) (k : NNReal) (hk : 0 < k) :
    let b := fun a => (I a).b
    let d := fun a => (I a).deviation
    let out := deterministicUpdate I k
    let π := recoveredPolicy (fun a => (I a).eventProfile) out.1
    out.1 = RobustMDP.Reduction.bellmanValue b (RobustMDP.Reduction.ambiguity d k) ∧
    π ∈ stdSimplex ℝ A ∧ RobustMDP.Reduction.worstPayoff b (RobustMDP.Reduction.ambiguity d k) π = out.1 ∧
    updateVisits I k ≤ 85*rowSlots I := by
  obtain ⟨hv,hπ,ho,_⟩ := squared_bellman linearMedian I k hk
  refine ⟨hv,hπ,ho,?_⟩
  have hr := exact_update linearMedian (fun a => (I a).deviation) (fun a => (I a).b) k hk
    (fun a => (I a).q) (fun a => ⟨(I a).hq,(I a).hn⟩) (fun a => (I a).nominal_zero)
    (fun a => (I a).deviation_lsc) (fun a => (I a).deviation_convex) _
    (event_representation I) (fun a => ((I a).encoded_correct _ (I a).domain_minimum).1.joins)
  have hscan : (deterministicUpdate I k).2 ≤ 2 * ∑ a, (I a).eventProfile.events.length := hr.2.2.2
  have hsel := solve_pivot_work (combine I).1 (combine I).2 (k:ℝ) (lowerBound I) (upperBound I)
  change _ ≤ 30*(deterministicUpdate I k).2 at hsel
  have hs : rowSlots I = (∑ a, (I a).eventProfile.events.length) + Fintype.card A := by
    simp [rowSlots, Finset.sum_add_distrib]
  have hn : 0 < Fintype.card A := Fintype.card_pos
  change 12*rowSlots I + 6*(deterministicUpdate I k).2 + solvePivotWork (combine I).1 (combine I).2 (k:ℝ) (lowerBound I) (upperBound I) + 1 ≤ _
  omega

/-- A single all-state bound includes the implemented deterministic search
along each instance's actual search path. -/
theorem deterministic_all_states_work (I : S → A → Instance S) (k : S → NNReal) (hk : ∀ s, 0 < k s) :
    (∑ s, ((∑ a, (I s a).eventWork) + updateVisits (I s) (k s))) ≤
    100 * Fintype.card A * (Fintype.card S)^3 := by
  calc
    _ ≤ ∑ s, ((∑ a, (I s a).eventWork) + 85*rowSlots (I s)) :=
      Finset.sum_le_sum fun s _ => Nat.add_le_add_left (deterministic_squared_bellman (I s) (k s) (hk s)).2.2.2 _
    _ ≤ _ := all_states_work I 85

end RobustMDP.QuadraticEvents
