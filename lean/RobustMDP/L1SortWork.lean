import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Comparison count for the two sorts in one-norm preprocessing

The instrumented algorithm uses the same split, comparison, and merge as
`List.mergeSort`. One unit is a call to the supplied comparison function.
-/

namespace RobustMDP.L1.SortWork

variable {I : Type*}

/-- Merge and count the comparisons actually taken. -/
def merge (le : I → I → Bool) : List I → List I → List I × ℕ
  | [], ys => (ys,0)
  | x::xs, [] => (x::xs,0)
  | x::xs, y::ys =>
    if le x y then
      let out := merge le xs (y::ys)
      (x::out.1, out.2+1)
    else
      let out := merge le (x::xs) ys
      (y::out.1, out.2+1)
termination_by xs ys => xs.length + ys.length

theorem merge_spec (le : I → I → Bool) (xs ys : List I) :
    (merge le xs ys).1 = List.merge xs ys le ∧
    (merge le xs ys).2 ≤ xs.length + ys.length := by
  induction xs, ys using merge.induct le with
  | case1 ys => simp [merge]
  | case2 x xs => simp [merge]
  | case3 x xs y ys lt ih =>
    rw [merge, if_pos lt, List.merge, if_pos lt]
    obtain ⟨he,hw⟩ := ih
    refine ⟨congrArg _ he,?_⟩
    simp only [List.length_cons] at hw ⊢
    omega
  | case4 x xs y ys lt ih =>
    rw [merge, if_neg lt, List.merge, if_neg lt]
    obtain ⟨he,hw⟩ := ih
    refine ⟨congrArg _ he,?_⟩
    simp only [List.length_cons] at hw ⊢
    omega

/-- Split into halves down to singletons, then merge. The verified fuel is
the ceiling of the binary logarithm of the input size. -/
def sort (le : I → I → Bool) : ℕ → List I → List I × ℕ
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [a] => ([a],0)
  | fuel+1, a::b::xs =>
    let halves := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
    let left := sort le fuel halves.1.1
    let right := sort le fuel halves.2.1
    let out := merge le left.1 right.1
    (out.1,left.2+right.2+out.2)

theorem sort_spec (le : I → I → Bool) (fuel : ℕ) (xs : List I)
    (hn : xs.length ≤ 2^fuel) :
    (sort le fuel xs).1 = xs.mergeSort le ∧ (sort le fuel xs).2 ≤ xs.length*fuel := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons a xs =>
      cases xs with
      | nil => simp [sort]
      | cons b xs => simp at hn
  | succ k ih =>
    cases xs with
    | nil => simp [sort]
    | cons a xs =>
      cases xs with
      | nil => simp [sort]
      | cons b xs =>
        let h := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
        have hl := h.1.2
        have hr := h.2.2
        simp only [List.length_cons, pow_succ] at hn hl hr
        obtain ⟨hlv,hlw⟩ := ih h.1.1 (by omega)
        obtain ⟨hrv,hrw⟩ := ih h.2.1 (by omega)
        let l := sort le k h.1.1
        let r := sort le k h.2.1
        have hm := merge_spec le l.1 r.1
        have he₁ : l.1.length = h.1.1.length := by rw [show l.1 = _ from hlv,List.length_mergeSort]
        have he₂ : r.1.length = h.2.1.length := by rw [show r.1 = _ from hrv,List.length_mergeSort]
        refine ⟨?_,?_⟩
        · rw [sort,List.mergeSort]
          exact hm.1.trans (congrArg₂ (fun u v => List.merge u v le) hlv hrv)
        · change l.2 + r.2 + (merge le l.1 r.1).2 ≤ (a::b::xs).length*(k+1)
          have htot : h.1.1.length+h.2.1.length = (a::b::xs).length := by
            simp only [List.length_cons]; omega
          have hab := Nat.add_le_add hlw hrw
          rw [← Nat.add_mul,htot] at hab
          have hwork := hm.2
          rw [he₁,he₂,htot] at hwork
          calc
            _ ≤ (a::b::xs).length*k + (a::b::xs).length := Nat.add_le_add hab hwork
            _ = _ := (Nat.mul_succ _ _).symm

theorem comparisons (le : I → I → Bool) (xs : List I) :
    let out := sort le (Nat.clog 2 xs.length) xs
    out.1 = xs.mergeSort le ∧ out.2 ≤ xs.length * Nat.clog 2 xs.length :=
  sort_spec le _ _ (Nat.le_pow_clog (by decide) _)

/-- Sum of input lengths at all splitting nodes. This also budgets the
linear traversals used to split and merge on each recursion level. -/
def traversalVolume (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | f+1 => if n ≤ 1 then 0 else n + traversalVolume ((n+1)/2) f + traversalVolume (n/2) f

theorem traversal_bound (n f : ℕ) : traversalVolume n f ≤ n*f := by
  induction f generalizing n with
  | zero => simp [traversalVolume]
  | succ f ih =>
    rw [traversalVolume]
    split_ifs
    · exact Nat.zero_le _
    · have h := Nat.add_le_add (ih ((n+1)/2)) (ih (n/2))
      rw [← Nat.add_mul, show (n+1)/2+n/2 = n by omega] at h
      rw [Nat.mul_succ]; omega

end RobustMDP.L1.SortWork
