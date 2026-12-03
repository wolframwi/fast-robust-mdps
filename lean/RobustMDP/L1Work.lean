import RobustMDP.L1Iteration
import RobustMDP.L1SortWork

/-! # Operation counts of weighted one-norm preprocessing and iteration

These are real-RAM comparison and traversal counts, with indexed rows and
constant-time indexed table access. A sorting node is charged its input
length for splitting and merging. Actual comparisons are charged separately.
A stack test, a search comparison, an event merge step, and an emitted
or encoded coefficient each require a bounded number of scalar operations.
-/

namespace RobustMDP.L1.Work
open RobustMDP.L1.Prepare RobustMDP.Exact
open scoped BigOperators NNReal

variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

private def sorting (le : I → I → Bool) (xs : List I) :=
  let d := Nat.clog 2 xs.length
  (SortWork.sort le d xs).2 + SortWork.traversalVolume xs.length d

private theorem sorting_le (le : I → I → Bool) (xs : List I) {n : ℕ} (h : xs.length ≤ n) :
    sorting le xs ≤ 2*(n * Nat.clog 2 n) := by
  have h₁ := (SortWork.comparisons le xs).2
  have h₂ := SortWork.traversal_bound xs.length (Nat.clog 2 xs.length)
  have h₃ := Nat.mul_le_mul h (Nat.clog_mono_right 2 h)
  dsimp only [sorting]; omega

private noncomputable def lines (b σ : S → ℝ) :=
  Finset.univ.toList.map (stateLine b σ stateTag)
private noncomputable def roots (b σ : S → ℝ) (seg : Segments b σ) :=
  Finset.univ.toList.filterMap (fun i => (findRoot b σ seg i).1.map (fun r => (i,r)))

/-- The three event passes merge, emit hinges, and encode coefficients.
The finite-state passes form lines, compact sorted slopes, filter roots,
and accumulate the nominal mean. The table pass visits each hull node. -/
noncomputable def preparation (b σ : S → ℝ) :=
  let seg := segments b σ stateTag fromStateTag stateTag_inverse
  let ls := lines b σ
  let rs := roots b σ seg
  sorting (fun x y => decide (sortKey x ≤ sortKey y)) ls +
    sorting (fun x y : S × ℝ => decide (x.2 ≤ y.2)) rs +
    4*Fintype.card S + stackTests b σ stateTag + (prepareHull b σ stateTag).depth +
    (∑ i, (findRoot b σ seg i).2) + 3*(sortedEvents b σ seg).length

theorem preparation_bound [DecidableEq S] (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i) :
    preparation b σ ≤ Fintype.card S * (5 * Nat.clog 2 (Fintype.card S) + 16) := by
  let m := Fintype.card S
  let seg := segments b σ stateTag fromStateTag stateTag_inverse
  have hlen : (lines b σ).length ≤ m := by simp [lines,m]
  have hroot : (roots b σ seg).length ≤ m := by
    unfold roots
    exact (List.length_filterMap_le _ _).trans (by simp [m])
  have h₁ := sorting_le (fun x y => decide (sortKey x ≤ sortKey y)) _ hlen
  have h₂ := sorting_le (fun x y : S × ℝ => decide (x.2 ≤ y.2)) _ hroot
  have h₃ := stackTests_le b σ stateTag
  have h₄ := (prepare_spec b σ stateTag).2.2.1
  have h₅ := findAllRoots_test_bound b σ hσ seg
  have h₆ := orderedEvents_length (sortedEvents_spec b σ hσ seg
    (segments_descending b σ stateTag fromStateTag stateTag_inverse))
  have h₇ := Finset.card_le_univ (Finset.univ.filter (fun i => b i < b (seg.key 0)))
  simp only [Finset.card_empty,Nat.add_zero] at h₆
  change _ + _ + 4*m + _ + _ + (∑ i, (findRoot b σ seg i).2) + 3*(sortedEvents b σ seg).length ≤ _
  dsimp [m] at *
  simp only [Nat.mul_add] at h₅ ⊢
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

private noncomputable def profiles (b σ n : A → S → ℝ) :=
  fun a => rawActionData (b a) (σ a) (n a)

private noncomputable def merged (b σ n : A → S → ℝ) :=
  let p := profiles b σ n
  Exact.merge (Finset.univ.toList.map fun a => ((p a).first,(p a).events))

private noncomputable def lower (b σ n : A → S → ℝ) :=
  let lo := fun a => (profiles b σ n a).lower
  lo (ExactPolicy.maxIndex lo)

private noncomputable def upper (b n : A → S → ℝ) :=
  let hi := fun a => Reduction.rowPayoff (b a) (n a)
  hi (ExactPolicy.maxIndex hi)

/-- The same charges as for the squared-norm event search. The twelve
initial/final visits per coefficient or action cover merging, filtering,
bracketing and finding and normalizing the policy slopes. Six visits per
pivot input cover the bounded number of evaluation and filtering passes. -/
noncomputable def searchVisits (b σ n : A → S → ℝ) (κ : ℝ≥0) : ℕ :=
  let p := profiles b σ n
  let m := merged b σ n
  let L := lower b σ n
  let U := upper b n
  let out := solve Selection.linearMedian m.1 m.2 κ L U
  12*(∑ a, ((p a).events.length+1)) + 6*out.2 + Selection.solvePivotWork m.1 m.2 κ L U + 1

theorem search_bound [DecidableEq A] [DecidableEq S]
    (b σ n : A → S → ℝ) (hσ : ∀ a i, 0 < σ a i) (hn : ∀ a, n a ∈ stdSimplex ℝ S)
    (κ : ℝ≥0) (hκ : 0 < κ) : searchVisits b σ n κ ≤ 200*Fintype.card A*Fintype.card S := by
  let p := profiles b σ n
  let m := merged b σ n
  let L := lower b σ n
  let U := upper b n
  let out := solve Selection.linearMedian m.1 m.2 κ L U
  have hw : out.2 ≤ 4*Fintype.card A*Fintype.card S :=
    (weighted_bellman b σ n hσ hn κ hκ).2.2.2
  have hp : Selection.solvePivotWork m.1 m.2 κ L U ≤ 30*out.2 := Selection.solve_pivot_work ..
  have hle (a : A) : (p a).events.length+1 ≤ 2*Fintype.card S+1 := by
    let seg := segments (b a) (σ a) stateTag fromStateTag stateTag_inverse
    let es := sortedEvents (b a) (σ a) seg
    have h := orderedEvents_length (sortedEvents_spec (b a) (σ a) (hσ a) seg
      (segments_descending _ _ stateTag fromStateTag stateTag_inverse))
    have h' := Finset.card_le_univ (Finset.univ.filter (fun i => b a i < b a (seg.key 0)))
    change (coefficients (b a) (n a) _ es).2.length + 1 ≤ _
    rw [coefficients_length]
    simp only [Finset.card_empty,Nat.add_zero] at h
    dsimp [es]; omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hle a)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hAS : Fintype.card A ≤ Fintype.card A*Fintype.card S :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  change 12*(∑ a, ((p a).events.length+1)) + 6*out.2 +
    Selection.solvePivotWork m.1 m.2 κ L U + 1 ≤ _
  nlinarith only [hw,hp,hs,hAS,hA]

/-- Corollary 2's all-state operation bound, including deterministic pivot
selection and policy recovery. The added constant covers the singleton case. -/
theorem all_states [DecidableEq A] [DecidableEq S] (b σ n : S → A → S → ℝ)
    (hσ : ∀ t a i, 0 < σ t a i) (hn : ∀ t a, n t a ∈ stdSimplex ℝ S)
    (κ : S → ℝ≥0) (hκ : ∀ t, 0 < κ t) :
    (∑ t, ((∑ a, preparation (b t a) (σ t a)) + searchVisits (b t) (σ t) (n t) (κ t))) ≤
      Fintype.card A * (Fintype.card S)^2 * (5*Nat.clog 2 (Fintype.card S)+216) := by
  let V := Fintype.card S * (5 * Nat.clog 2 (Fintype.card S) + 16)
  have h (t : S) : (∑ a, preparation (b t a) (σ t a)) + searchVisits (b t) (σ t) (n t) (κ t) ≤
      Fintype.card A*V + 200*Fintype.card A*Fintype.card S := by
    apply Nat.add_le_add _ (search_bound _ _ _ (hσ t) (hn t) _ (hκ t))
    simpa [V] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => preparation_bound (b t a) (σ t a) (hσ t a))
  calc
    _ ≤ ∑ _t : S, (Fintype.card A*V + 200*Fintype.card A*Fintype.card S) :=
      Finset.sum_le_sum fun t _ => h t
    _ = _ := by simp [V]; ring

end RobustMDP.L1.Work
