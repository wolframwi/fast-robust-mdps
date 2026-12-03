import RobustMDP.ExactSearch

/-! # Existence of a balanced pivot, including repeated breakpoints

Sorting gives a concrete reference implementation. The linear operation bound
for the search in the paper uses a linear-time selection routine implementing
the same specification.
-/

namespace RobustMDP.Exact

theorem balanced_at (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k < xs.length) :
    (xs.filter (fun x => decide (x < xs[k]))).length ≤ k ∧
    (xs.filter (fun x => decide (xs[k] < x))).length ≤ xs.length - (k+1) := by
  have hsort {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
      xs[i] ≤ xs[j] := by
    rcases hij.eq_or_lt with h|h
    · subst j; rfl
    · exact List.pairwise_iff_getElem.mp hs i j hi hj h
  constructor
  · let f (x : ℝ) := decide (x < xs[k])
    have hnone : (xs.drop k).filter f = [] := by
      apply List.filter_eq_nil_iff.2
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [f, List.getElem_drop, decide_eq_true_eq, not_lt]
      exact hsort hk (by simp at hi; omega) (by omega)
    have he := congrArg (fun l : List ℝ => (l.filter f).length) (List.take_append_drop k xs)
    simp only [List.filter_append, hnone, List.append_nil] at he
    change (xs.filter f).length ≤ k
    rw [← he]
    exact (List.length_filter_le _ _).trans (by simp)
  · let f (x : ℝ) := decide (xs[k] < x)
    have hnone : (xs.take (k+1)).filter f = [] := by
      apply List.filter_eq_nil_iff.2
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [f, List.getElem_take, decide_eq_true_eq, not_lt]
      simp at hi
      exact hsort (by omega) hk (by omega)
    have he := congrArg (fun l : List ℝ => (l.filter f).length) (List.take_append_drop (k+1) xs)
    simp only [List.filter_append, hnone, List.nil_append] at he
    change (xs.filter f).length ≤ xs.length - (k+1)
    rw [← he]
    exact (List.length_filter_le _ _).trans (by simp)

private theorem median_exists (es : List Event) (hn : es ≠ []) :
    ∃ m, (∃ e ∈ es, e.atCap = m) ∧
      (es.filter fun e => decide (e.atCap < m)).length ≤ es.length/2 ∧
      (es.filter fun e => decide (m < e.atCap)).length ≤ es.length/2 := by
  let caps := es.map Event.atCap
  let xs := caps.mergeSort (fun x y => decide (x ≤ y))
  have hlen : xs.length = es.length := by simp [xs, caps]
  have hk : es.length / 2 < xs.length := by
    have := List.length_pos_iff.mpr hn; omega
  let m := xs[es.length/2]
  have hm : m ∈ caps := List.mem_mergeSort.mp (List.getElem_mem hk)
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  refine ⟨m, ⟨e, he, heq⟩, ?_⟩
  have hb := balanced_at xs (List.pairwise_mergeSort' (· ≤ ·) caps) _ hk
  have hf (f : ℝ → Bool) :
      (xs.filter f).length = (es.filter (f ∘ Event.atCap)).length := by
    have he := ((List.mergeSort_perm caps (fun x y => decide (x ≤ y))).filter f).length_eq
    simpa [xs, caps, List.filter_map] using he
  have hlo := hf (fun x => decide (x < m))
  have hhi := hf (fun x => decide (m < x))
  change (es.filter ((fun x => decide (x < m)) ∘ Event.atCap)).length ≤ _ ∧
    (es.filter ((fun x => decide (m < x)) ∘ Event.atCap)).length ≤ _
  rw [← hlo, ← hhi]
  exact ⟨hb.1, hb.2.trans (by omega)⟩

/-- A median satisfying the search interface exists for all finite lists. -/
noncomputable def referenceMedian : Median where
  pick es := if h : es = [] then 0 else (median_exists es h).choose
  member es h := by simpa only [dif_neg h] using (median_exists es h).choose_spec.1
  leftSize es := by
    by_cases h : es = []
    · subst es; simp
    · simpa only [dif_neg h] using (median_exists es h).choose_spec.2.1
  rightSize es := by
    by_cases h : es = []
    · subst es; simp
    · simpa only [dif_neg h] using (median_exists es h).choose_spec.2.2

end RobustMDP.Exact
