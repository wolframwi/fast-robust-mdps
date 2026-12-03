import RobustMDP.L1Preparation

/-! # Indexed supporting segments on the nonnegative half-line

The array is constructed by visiting each stack node once. A line whose
start lies at or to the left of zero replaces the earlier prefix. A positive
start appends one row. The resulting random-access table drives the binary
searches of Lemma 2.
-/

namespace RobustMDP.L1.Prepare
open RobustMDP.L1.Envelope

structure Entry where
  start : ℝ
  line : Line
  deriving Inhabited

noncomputable def table : Hull → Array Entry
  | .bottom l => #[⟨0,l⟩]
  | .push old l t => if 0 < t then (table old).push ⟨t,l⟩ else #[⟨0,l⟩]

private def fetch (t : Array Entry) (i : ℕ) : Entry := t[i]?.getD default

private theorem fetch_push_lt (t : Array Entry) (e : Entry) {i : ℕ} (hi : i < t.size) :
    fetch (t.push e) i = fetch t i := by
  simp [fetch,Array.getElem?_push_lt hi,Array.getElem?_eq_getElem hi]

private theorem fetch_push_end (t : Array Entry) (e : Entry) : fetch (t.push e) t.size = e := by
  simp [fetch]

private def startOf : Hull → ℝ
  | .bottom _ => 0
  | .push _ _ t => max 0 t

private theorem maxStart_lt {h : Hull} {t : ℝ} (hpos : 0 < t) (hv : h.strictlyAfter t) :
    startOf h < t := by cases h with | bottom => exact hpos | push _ _ u => exact max_lt hpos hv

private theorem hull_value_before {old : Hull} {a : Line} {t x : ℝ}
    (ha : old.strictlyAfter t) (he : old.top.atPoint t = a.atPoint t) (hx : x ≤ t) :
    (Hull.push old a t).value x = old.value x := by
  rcases hx.lt_or_eq with h | rfl
  · simp [Hull.value,not_le.mpr h]
  · rw [Hull.value,if_pos le_rfl,← he]
    cases old with
    | bottom => rfl
    | push prev l u => simp [Hull.value,show u ≤ x from le_of_lt ha,Hull.top]

private structure TableSpec (h : Hull) (T : Array Entry) : Prop where
  pos : 0 < T.size
  len : T.size ≤ h.depth
  zero : (fetch T 0).start = 0
  last_line : (fetch T (T.size-1)).line = h.top
  last_start : (fetch T (T.size-1)).start = startOf h
  member : ∀ (P : Line → Prop), h.all P → ∀ i < T.size, P (fetch T i).line
  sorted : ∀ i j, i < j → j < T.size →
    (fetch T i).start ≤ (fetch T j).start ∧ (fetch T j).line.slope < (fetch T i).line.slope
  covers : ∀ i < T.size, ∀ x, (fetch T i).start ≤ x →
    (∀ j, i < j → j < T.size → x ≤ (fetch T j).start) → h.value x = (fetch T i).line.atPoint x

private theorem singleton_spec {h : Hull} (hz : startOf h = 0)
    (hx : ∀ x, 0 ≤ x → h.value x = h.top.atPoint x) :
    TableSpec h #[⟨0,h.top⟩] := by
  have hd : 0 < h.depth := by cases h <;> simp [Hull.depth]
  refine ⟨by simp,hd,rfl,rfl,by simpa [fetch] using hz.symm,?_,?_,?_⟩
  · intro P hP i hi
    have hzero : i=0 := by simpa using hi
    subst i
    exact h.all_top hP
  · intro i j hij hj
    simp at hj
    omega
  · intro i hi x hpos _
    have hzero : i = 0 := by simpa using hi
    subst i
    exact hx x hpos

set_option maxHeartbeats 1000000 in
private theorem table_spec (h : Hull) (hv : h.valid) : TableSpec h (table h) := by
  induction h with
  | bottom l => exact singleton_spec rfl (fun _ _ => rfl)
  | push old l t ih =>
    obtain ⟨hold,hs,hstart,he⟩ := hv
    by_cases ht : 0 < t
    · rw [table,if_pos ht]
      let T := table old
      let e : Entry := ⟨t,l⟩
      have v : TableSpec old T := ih hold
      have holdpos := v.pos
      have endlt : (fetch T (T.size-1)).start < t := v.last_start ▸ maxStart_lt ht hstart
      have hlast : T.size + 1 - 1 = T.size := by omega
      have all_le (i : ℕ) (hi : i < T.size) :
          (fetch T i).start ≤ t ∧ l.slope < (fetch T i).line.slope := by
        rcases lt_or_eq_of_le (show i ≤ T.size-1 by omega) with hlt | rfl
        · have hi' := v.sorted i (T.size-1) hlt (by omega)
          exact ⟨hi'.1.trans endlt.le,hs.trans (v.last_line ▸ hi'.2)⟩
        · exact ⟨endlt.le,v.last_line ▸ hs⟩
      change TableSpec (.push old l t) (T.push e)
      refine ⟨by simp,by simpa [Hull.depth] using v.len,?_,?_,?_,?_,?_,?_⟩
      · exact (congrArg Entry.start (fetch_push_lt T e holdpos)).trans v.zero
      · simp only [Array.size_push,hlast,fetch_push_end,e,Hull.top]
      · simp only [Array.size_push,hlast,fetch_push_end,e,startOf,max_eq_right ht.le]
      · intro P hp i hi
        rw [Array.size_push] at hi
        rcases lt_or_eq_of_le (show i ≤ T.size by omega) with hh | rfl
        · rw [fetch_push_lt T e hh]; exact v.member P hp.1 i hh
        · rw [fetch_push_end]; exact hp.2
      · intro i j hij hj
        rw [Array.size_push] at hj
        have hi : i < T.size := by omega
        rw [fetch_push_lt T e hi]
        rcases lt_or_eq_of_le (show j ≤ T.size by omega) with hlt | rfl
        · rw [fetch_push_lt T e hlt]; exact v.sorted _ _ hij hlt
        · rw [fetch_push_end]; exact all_le _ hi
      · intro i hi x hleft hright
        rw [Array.size_push] at hi
        rcases lt_or_eq_of_le (show i ≤ T.size by omega) with hl | rfl
        · rw [fetch_push_lt T e hl] at hleft ⊢
          have hxt := hright T.size hl (by simp)
          rw [fetch_push_end] at hxt
          rw [hull_value_before hstart he hxt]
          exact v.covers i hl x hleft (fun j hj hj' => by
            have hh := hright j hj (by rw [Array.size_push]; omega)
            rwa [fetch_push_lt T e hj'] at hh)
        · rw [fetch_push_end] at hleft ⊢
          simp [Hull.value,show t ≤ x from hleft,e]
    · rw [table,if_neg ht]
      apply singleton_spec (by simp [startOf,max_eq_left (le_of_not_gt ht)])
      intro x hx
      simp [Hull.value,(le_of_not_gt ht).trans hx,Hull.top]

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Preprocess the raw lines to an indexed table. `tag` and `decode` store an
input state as its integer row number and retrieve that state. -/
noncomputable def segments (b σ : S → ℝ) (tag : S → ℕ) (decode : ℕ → S)
    (inv : ∀ i, decode (tag i) = i) : Segments b σ := by
  let h := prepareHull b σ tag
  let T := table h
  let pick := fun i => decode (fetch T i).line.tag
  have hv := (prepare_spec b σ tag).1
  have hall := (prepare_spec b σ tag).2.1
  have hlen := (prepare_spec b σ tag).2.2.1
  have hvalue := (prepare_spec b σ tag).2.2.2
  have v : TableSpec h T := table_spec h hv
  have hpos := v.pos
  have hkey (i) (hi : i < T.size) : (fetch T i).line = stateLine b σ tag (pick i) := by
    obtain ⟨j,hj⟩ := v.member _ hall i hi
    have hp : pick i = j := by dsimp [pick]; rw [hj]; exact inv j
    rwa [hp]
  refine ⟨T.size-1,pick,fun i => (fetch T i).start,v.zero,?_,?_,?_,?_,?_,?_⟩
  · intro j hj; exact (v.sorted j (j+1) (by omega) (by omega)).1
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact v.zero.ge
    · exact v.zero ▸ (v.sorted 0 j h (by omega)).1
  · intro j hj x hx
    have hcov := v.covers j (by omega) x hx.1 (fun k hk hk' => by
      rcases lt_or_eq_of_le (show j+1 ≤ k by omega) with hlt | rfl
      · exact hx.2.trans (v.sorted _ _ hlt hk').1
      · exact hx.2)
    rw [hkey _ (by omega)] at hcov
    exact (hvalue x).symm.trans hcov
  · intro x hx
    have hcov := v.covers (T.size-1) (by omega) x hx (by intro i hi hle; omega)
    rw [hkey _ (by omega)] at hcov
    exact (hvalue x).symm.trans hcov
  · intro i
    let j := T.size-1
    have hj : j < T.size := by dsimp [j]; omega
    have eventual (x : ℝ) (hx : (fetch T j).start ≤ x) :
        b (pick j) * x + σ (pick j) ≤ b i * x + σ i := by
      obtain ⟨_,_,he⟩ := envelope_min b σ x
      have hcov := v.covers j hj x hx (by dsimp [j]; intro k hk hk'; omega)
      rw [hkey j hj] at hcov
      exact (hcov.symm.trans (hvalue x)).le.trans (he i)
    by_contra hh
    have H : 0 < b (pick j)-b i := sub_pos.mpr (lt_of_not_ge hh)
    let x := max (fetch T j).start ((σ i - σ (pick j))/(b (pick j)-b i) + 1)
    have hlarge : (σ i - σ (pick j))/(b (pick j)-b i) < x :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have bound := (div_lt_iff₀ H).mp hlarge
    nlinarith [eventual x (le_max_left _ _)]
  · have hd := v.len
    change h.depth ≤ Fintype.card S at hlen
    change T.size-1+1 ≤ _
    omega

theorem segments_descending (b σ : S → ℝ) (tag : S → ℕ) (decode : ℕ → S)
    (inv : ∀ i, decode (tag i) = i) :
    let seg := segments b σ tag decode inv
    ∀ k, k < seg.last → b (seg.key (k+1)) < b (seg.key k) := by
  let h := prepareHull b σ tag
  let T := table h
  obtain ⟨hv,hall,_,_⟩ := prepare_spec b σ tag
  have V : TableSpec h T := table_spec h hv
  have hn := V.pos
  dsimp only
  intro k hk
  change k < T.size-1 at hk
  change b (decode (fetch T (k+1)).line.tag) < b (decode (fetch T k).line.tag)
  have hh := (V.sorted k (k+1) (by omega) (by omega)).2
  obtain ⟨i,hi⟩ := V.member _ hall k (by omega)
  obtain ⟨j,hj⟩ := V.member _ hall (k+1) (by omega)
  have pull (q : ℕ) (v : S) (hv : (fetch T q).line = stateLine b σ tag v) :
      b (decode (fetch T q).line.tag) = (fetch T q).line.slope := by rw [hv]; simp [stateLine,inv]
  rw [pull _ j hj,pull _ i hi]
  exact hh

end RobustMDP.L1.Prepare
