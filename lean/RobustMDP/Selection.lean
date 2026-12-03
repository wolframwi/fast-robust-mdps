import RobustMDP.Median
import RobustMDP.ExactBellman

/-! # Linear-time selection of a median

Full groups of five provide the pivot. Calls with fewer than 100 elements
are sorted directly. The work counter charges a linear scan to each recursive
call and each base case. All groups and all base-case sorts have bounded size.
-/

namespace RobustMDP.Exact.Selection

noncomputable def below (xs : List ℝ) (z : ℝ) := xs.filter (fun a => decide (a < z))
noncomputable def above (xs : List ℝ) (z : ℝ) := xs.filter (fun a => decide (z < a))

def Ranked (xs : List ℝ) (k : ℕ) (z : ℝ) : Prop :=
  z ∈ xs ∧ (below xs z).length ≤ k ∧ (above xs z).length + k < xs.length

noncomputable def smallSelect (xs : List ℝ) (k : ℕ) : ℝ :=
  ((xs.mergeSort (fun a b => decide (a ≤ b)))[k]?).getD 0

theorem small_rank (xs : List ℝ) (k : ℕ) (hk : k < xs.length) : Ranked xs k (smallSelect xs k) := by
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  have hlen : ys.length = xs.length := by simp [ys]
  have hy : k < ys.length := hlen ▸ hk
  have hz : smallSelect xs k = ys[k] := by simp [smallSelect, ys, List.getElem?_eq_getElem hy]
  rw [hz]
  have hb := balanced_at ys (List.pairwise_mergeSort' (· ≤ ·) xs) k hy
  have hp : ys.Perm xs := List.mergeSort_perm xs _
  have h₁ := (hp.filter (fun a => decide (a < ys[k]))).length_eq
  have h₂ := (hp.filter (fun a => decide (ys[k] < a))).length_eq
  refine ⟨hp.mem_iff.1 (List.getElem_mem hy), ?_, ?_⟩
  · exact h₁ ▸ hb.1
  · change (xs.filter (fun a => decide (ys[k] < a))).length + k < xs.length
    omega

noncomputable def groupMedians : List ℝ → List ℝ
  | a::b::c::d::e::rest => smallSelect [a,b,c,d,e] 2 :: groupMedians rest
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => []

theorem groups_length (xs : List ℝ) : (groupMedians xs).length = xs.length / 5 := by
  fun_induction groupMedians xs <;> simp_all
  omega

private theorem card_below_mono (xs : List ℝ) {p q : ℝ} (h : p ≤ q) :
    (below xs p).length ≤ (below xs q).length := by
  simp only [below, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun x _ hx => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hx) h)

private theorem card_above_anti (xs : List ℝ) {p q : ℝ} (h : p ≤ q) :
    (above xs q).length ≤ (above xs p).length := by
  simp only [above, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun x _ hx => decide_eq_true (lt_of_le_of_lt h (of_decide_eq_true hx))

/-- Every group whose median is at least `z` discards at least three
elements when recursing below `z`. The symmetric bound holds above. -/
theorem discarded (xs : List ℝ) (z : ℝ) :
    (below xs z).length + 3 * ((groupMedians xs).length - (below (groupMedians xs) z).length) ≤ xs.length ∧
    (above xs z).length + 3 * ((groupMedians xs).length - (above (groupMedians xs) z).length) ≤ xs.length := by
  fun_induction groupMedians xs
  case case1 a b c d e rest ih =>
    let block := [a,b,c,d,e]
    let t := smallSelect block 2
    have hb := small_rank block 2 (by simp [block])
    have hbl : block.length = 5 := rfl
    have hL : (below block t).length ≤ 2 := hb.2.1
    have hU : (above block t).length ≤ 2 := by have hh : (above block t).length + 2 < 5 := hb.2.2; omega
    have h₁ := List.length_filter_le (fun a => decide (a < z)) block
    have h₂ := List.length_filter_le (fun a => decide (z < a)) block
    change (below block z).length ≤ _ at h₁
    change (above block z).length ≤ _ at h₂
    have hnL := List.length_filter_le (fun a => decide (a < z)) (groupMedians rest)
    have hnU := List.length_filter_le (fun a => decide (z < a)) (groupMedians rest)
    change (below _ _).length ≤ _ at hnL
    change (above _ _).length ≤ _ at hnU
    change (below (block ++ rest) z).length + 3 * ((t::groupMedians rest).length -
      (below (t::groupMedians rest) z).length) ≤ (block ++ rest).length ∧
      (above (block ++ rest) z).length + 3 * ((t::groupMedians rest).length -
      (above (t::groupMedians rest) z).length) ≤ (block ++ rest).length
    have bl := fun (h : z ≤ t) => (card_below_mono block h).trans hL
    have bu := fun (h : t ≤ z) => (card_above_anti block h).trans hU
    simp only [below, above, List.filter_append, List.length_append, List.length_cons,
      List.filter_cons]
    change _ ∧ _ at ih
    unfold below above at *
    constructor
    · by_cases h : t < z <;> simp [h] <;> first | omega | have := bl (le_of_not_gt h); omega
    · by_cases h : z < t <;> simp [h] <;> first | omega | have := bu (le_of_not_gt h); omega
  all_goals
    simp only [List.length_nil, below, above, List.filter_nil, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    first | exact ⟨le_rfl, le_rfl⟩ | exact ⟨List.length_filter_le _ _, List.length_filter_le _ _⟩

private theorem left_counts (xs : List ℝ) {z p : ℝ} (h : z < p) :
    (below (below xs p) z).length = (below xs z).length ∧
    (above (below xs p) z).length + xs.length =
      (above xs z).length + (below xs p).length := by
  induction xs with
  | nil => simp [below,above]
  | cons a xs ih =>
    simp only [below, above] at ih ⊢
    by_cases h₁ : a < z <;> by_cases h₂ : z < a <;> by_cases h₃ : a < p <;>
      first | (exfalso; linarith) | (simp only [List.filter_cons, h₁, h₂, h₃,
        decide_true, decide_false, Bool.false_eq_true, if_true, if_false, List.length_cons]; omega)

private theorem right_counts (xs : List ℝ) {z p : ℝ} (h : p < z) :
    (above (above xs p) z).length = (above xs z).length ∧
    (below (above xs p) z).length + xs.length =
      (below xs z).length + (above xs p).length := by
  induction xs with
  | nil => simp [below,above]
  | cons a xs ih =>
    simp only [below, above] at ih ⊢
    by_cases h₁ : a < z <;> by_cases h₂ : z < a <;> by_cases h₃ : p < a <;>
      first | (exfalso; linarith) | (simp only [List.filter_cons, h₁, h₂, h₃,
        decide_true, decide_false, Bool.false_eq_true, if_true, if_false, List.length_cons]; omega)

/-- Rank selection and total length of all inputs processed. The second
recursive call is confined to the side containing rank `k`. -/
noncomputable def select : ℕ → List ℝ → ℕ → ℝ × ℕ
  | 0, xs, k => (smallSelect xs k, xs.length)
  | fuel+1, xs, k =>
    if xs.length < 100 then (smallSelect xs k, xs.length) else
      let gs := groupMedians xs
      let (pivot, w) := select fuel gs (gs.length/2)
      let left := below xs pivot
      let right := above xs pivot
      let off := xs.length-right.length
      if k < left.length then
        let (v,c) := select fuel left k
        (v, xs.length+w+c)
      else if off ≤ k then
        let (v,c) := select fuel right (k-off)
        (v, xs.length+w+c)
      else (pivot, xs.length+w)

private theorem group_member {xs : List ℝ} {p : ℝ} (h : p ∈ groupMedians xs) : p ∈ xs := by
  fun_induction groupMedians xs
  case case1 a b c d e rest ih =>
    rcases List.mem_cons.mp h with hp|hp
    · rw [hp]
      have hmem := (small_rank [a,b,c,d,e] 2 (by simp)).1
      exact List.mem_append_left rest hmem
    · exact List.mem_append_right [a,b,c,d,e] (ih hp)
  all_goals simp_all

theorem select_spec (fuel : ℕ) (xs : List ℝ) (k : ℕ)
    (hsize : xs.length ≤ fuel) (hk : k < xs.length) :
    Ranked xs k (select fuel xs k).1 ∧ (select fuel xs k).2 ≤ 30*xs.length := by
  induction fuel generalizing xs k with
  | zero => omega
  | succ fuel ih =>
    by_cases hsmall : xs.length < 100
    · simp only [select,hsmall,if_true]
      exact ⟨small_rank xs k hk, by omega⟩
    · let gs := groupMedians xs
      have hn : gs.length = xs.length / 5 := groups_length xs
      let p := (select fuel gs (gs.length/2)).1
      let w := (select fuel gs (gs.length/2)).2
      have HG := ih gs (gs.length/2) (by omega) (by omega)
      obtain ⟨⟨hpm,hpl,hpr⟩, hwork⟩ := HG
      change p ∈ gs at hpm
      change (below gs p).length ≤ _ at hpl
      change (above gs p).length + _ < _ at hpr
      change w ≤ _ at hwork
      have hm := group_member hpm
      let low := below xs p
      let high := above xs p
      have hd := discarded xs p
      change low.length + 3*(gs.length-(below gs p).length) ≤ xs.length ∧
        high.length + 3*(gs.length-(above gs p).length) ≤ xs.length at hd
      have hlwork : xs.length + w + 30*low.length ≤ 30*xs.length := by omega
      have hrwork : xs.length + w + 30*high.length ≤ 30*xs.length := by omega
      have hlow : low.length ≤ fuel := by omega
      have hhigh : high.length ≤ fuel := by omega
      let off := xs.length-high.length
      have hoff : off = xs.length-high.length := rfl
      have hhsize : high.length ≤ xs.length := List.length_filter_le _ _
      let ret := if k < low.length then
        ((select fuel low k).1, xs.length+w+(select fuel low k).2) else
        if off ≤ k then ((select fuel high (k-off)).1,xs.length+w+(select fuel high (k-off)).2)
        else (p,xs.length+w)
      simp only [select,hsmall,if_false]
      change Ranked xs k ret.1 ∧ ret.2 ≤ 30*xs.length
      dsimp only [ret]
      by_cases h₁ : k < low.length
      · have H := ih low k hlow h₁
        let z := (select fuel low k).1
        obtain ⟨⟨hz,hzl,hzr⟩, hw⟩ := H
        obtain ⟨hmem, hzp⟩ := List.mem_filter.1 hz
        obtain ⟨he,he'⟩ := left_counts xs (of_decide_eq_true hzp)
        simp only [h₁,if_true]
        refine ⟨⟨hmem, he ▸ hzl, ?_⟩, ?_⟩
        · change (above low z).length + k < low.length at hzr
          change (above low z).length + xs.length = (above xs z).length + low.length at he'
          change (above xs z).length + k < xs.length
          omega
        · change xs.length + w + (select fuel low k).2 ≤ _; omega
      · by_cases h₂ : off ≤ k
        · have H := ih high (k-off) hhigh (by omega)
          let z := (select fuel high (k-off)).1
          obtain ⟨⟨hz,hzl,hzr⟩, hw⟩ := H
          obtain ⟨hmem,hpz⟩ := List.mem_filter.1 hz
          obtain ⟨he, he'⟩ := right_counts xs (of_decide_eq_true hpz)
          change (below high z).length + xs.length = (below xs z).length + high.length at he'
          change (above high z).length + (k-off) < high.length at hzr
          change (below high z).length ≤ k-off at hzl
          simp only [h₁,if_false,h₂,if_true]
          refine ⟨⟨hmem, ?_, ?_⟩, ?_⟩
          · change (below xs z).length ≤ k; omega
          · change (above xs z).length + k < xs.length
            change (above high z).length = (above xs z).length at he
            omega
          · change xs.length+w+(select fuel high (k-off)).2 ≤ _; omega
        · simp only [h₁,if_false,h₂]
          exact ⟨⟨hm, Nat.le_of_not_gt h₁, by change high.length+k < xs.length; dsimp [off] at h₂; omega⟩,
            by omega⟩


/-- Return a pivot from the event list and the number of input entries
charged over both branches of every internal selection call. -/
noncomputable def medianCall (es : List Event) : ℝ × ℕ :=
  let xs := es.map Event.atCap
  select xs.length xs (xs.length/2)

theorem median_call_spec (es : List Event) (h : es ≠ []) :
    (∃ e ∈ es, e.atCap = (medianCall es).1) ∧
    (es.filter fun e => decide (e.atCap < (medianCall es).1)).length ≤ es.length/2 ∧
    (es.filter fun e => decide ((medianCall es).1 < e.atCap)).length ≤ es.length/2 ∧
    (medianCall es).2 ≤ 30*es.length := by
  let xs := es.map Event.atCap
  let p := (medianCall es).1
  have hn : xs.length = es.length := by simp [xs]
  have hpos := List.length_pos_iff.mpr h
  obtain ⟨⟨hm,hl,hr⟩,hw⟩ := select_spec xs.length xs (xs.length/2) le_rfl (by omega)
  change p ∈ xs at hm
  change (below xs p).length ≤ _ at hl
  change (above xs p).length + _ < _ at hr
  have he₁ : (below xs p).length = (es.filter (fun e => decide (e.atCap < p))).length := by
    simp [below, xs, List.filter_map, Function.comp_def]
  have he₂ : (above xs p).length = (es.filter (fun e => decide (p < e.atCap))).length := by
    simp [above, xs, List.filter_map, Function.comp_def]
  exact ⟨List.mem_map.mp hm, he₁ ▸ hn ▸ hl, he₂ ▸ (by omega), hn ▸ hw⟩

/-- Deterministic selection for the exact Bellman update. -/
noncomputable def linearMedian : Median where
  pick es := (medianCall es).1
  member es h := (median_call_spec es h).1
  leftSize es := by
    by_cases h : es = []
    · simp [h]
    · exact (median_call_spec es h).2.1
  rightSize es := by
    by_cases h : es = []
    · simp [h]
    · exact (median_call_spec es h).2.2.1

theorem median_work (es : List Event) : (medianCall es).2 ≤ 30*es.length := by
  by_cases h : es = []
  · subst es; decide
  · exact (median_call_spec es h).2.2.2


/-- Charge the actual selection traversals along precisely the path taken by
`locate linearMedian`. Other work at a node consists of a constant number of
passes over its event list. -/
noncomputable def pivotWork (k : ℝ) : ℕ → Quad → List Event → ℕ
  | 0, _, _ => 0
  | n+1, p, es =>
    if es.isEmpty then 0 else
      let z := medianCall es
      z.2 + if k < value p es z.1 then
        pivotWork k n (shift p es z.1) (es.filter fun e => decide (z.1 < e.atCap))
      else pivotWork k n p (es.filter fun e => decide (e.atCap < z.1))

theorem pivot_work_bound (k : ℝ) (n : ℕ) (p : Quad) (es : List Event) (l u : ℝ) :
    pivotWork k n p es ≤ 30*(locate linearMedian k n p es l u).2 := by
  induction n generalizing p es l u with
  | zero => simp [pivotWork, locate]
  | succ n ih =>
    by_cases hn : es.isEmpty = true
    · simp [hn, pivotWork, locate]
    · have h₀ : es.isEmpty = false := Bool.eq_false_iff.mpr hn
      let m := (medianCall es).1
      have hm := median_work es
      simp only [pivotWork, locate, linearMedian, h₀, Bool.false_eq_true, if_false]
      split_ifs with ht
      · have hi := ih (shift p es m) (es.filter (fun e => decide (m < e.atCap))) m u
        rw [Nat.mul_add]; exact Nat.add_le_add hm hi
      · have hi := ih p (es.filter (fun e => decide (e.atCap < m))) l m
        rw [Nat.mul_add]; exact Nat.add_le_add hm hi

/-- Charge the median calls executed by `solve`, including its endpoint shortcut. -/
noncomputable def solvePivotWork (p : Quad) (es : List Event) (k L U : ℝ) : ℕ :=
  if value p es L ≤ k then 0 else
    let rest := (es.filter fun e => decide (L < e.atCap)).filter fun e => decide (e.atCap < U)
    pivotWork k rest.length (shift p es L) rest

theorem solve_pivot_work (p : Quad) (es : List Event) (k L U : ℝ) :
    solvePivotWork p es k L U ≤ 30*(solve linearMedian p es k L U).2 := by
  unfold solvePivotWork solve
  split_ifs
  · exact Nat.zero_le _
  · exact pivot_work_bound ..

end RobustMDP.Exact.Selection
