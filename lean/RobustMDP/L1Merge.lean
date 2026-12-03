import RobustMDP.L1Events

/-! # Merging the roots and supporting lines for the weighted one-norm scan

The two streams use the same closed-endpoint convention. A root at a switch
is processed before the switch. Its component vanishes at the common endpoint.
-/

open Set
open scoped BigOperators

namespace RobustMDP.L1

variable {S : Type*} [Fintype S] [Nonempty S]

private theorem comp_neg_initial (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i) (i : S) :
    component b σ i 0 < 0 := by
  obtain ⟨k, he, _⟩ := envelope_min b σ 0
  simp only [component,mul_zero,zero_sub] at *
  linarith [hσ k,hσ i]

private theorem sign_before_or_missing (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (i : S) (R : Option ℝ) (hR : RootResult b σ i R)
    {x : ℝ} (hx : 0 ≤ x) (hbefore : ∀ r, R = some r → x ≤ r) : component b σ i x ≤ 0 := by
  by_contra h
  have hpos := lt_of_not_ge h
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc hx (continuous_component b σ i).continuousOn
    (show 0 ∈ Icc (component b σ i 0) (component b σ i x) from ⟨(comp_neg_initial b σ hσ i).le,hpos.le⟩)
  cases R with
  | none => exact hR u hu.1 hz
  | some r =>
    have he := hR.2.2 u hu.1 hz
    have hux : u = x := le_antisymm hu.2 (he ▸ hbefore r rfl)
    rw [hux] at hz
    linarith

private theorem sign_after (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i) (i : S) {r x : ℝ}
    (hR : RootResult b σ i (some r)) (hx : r ≤ x) : 0 ≤ component b σ i x := by
  rcases hx.lt_or_eq with h | rfl
  · exact (component_pos_after_root b σ hσ i hR.1 hR.2.1 h).le
  · exact hR.2.1.ge

private def Pending (R : S → Option ℝ) (x : ℝ) (I : Finset S) (q : List (S × ℝ)) : Prop :=
  (∀ i ∈ I, ∃ r ≤ x, R i = some r) ∧
  (∀ e ∈ q, R e.1 = some e.2 ∧ e.1 ∉ I) ∧
  (∀ i r, R i = some r → i ∉ I → (i,r) ∈ q) ∧ q.Nodup

omit [Fintype S] [Nonempty S] in
private theorem pending_later {R : S → Option ℝ} {x y : ℝ} {I : Finset S} {q : List (S × ℝ)}
    (hp : Pending R x I q) (hxy : x ≤ y) : Pending R y I q :=
  ⟨fun i hi => by obtain ⟨r,hr,hR⟩ := hp.1 i hi; exact ⟨r,hr.trans hxy,hR⟩,hp.2⟩

omit [Fintype S] [Nonempty S] in
private theorem pending_cons [DecidableEq S] {R : S → Option ℝ} {x r : ℝ}
    {I : Finset S} {i : S} {q : List (S × ℝ)}
    (hp : Pending R x I ((i,r) :: q)) (hxr : x ≤ r) : Pending R r (insert i I) q := by
  obtain ⟨hiR, hiI⟩ := hp.2.1 (i,r) List.mem_cons_self
  refine ⟨?_,?_,?_,hp.2.2.2.tail⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨r,le_rfl,hiR⟩
    · obtain ⟨u,hu,hR⟩ := hp.1 j hj; exact ⟨u,hu.trans hxr,hR⟩
  · rintro ⟨j,u⟩ hmem
    obtain ⟨hR,hI⟩ := hp.2.1 _ (List.mem_cons_of_mem _ hmem)
    refine ⟨hR,(by simp only [Finset.mem_insert, not_or]; exact id : (_ ∧ _) → _) ⟨?_,hI⟩⟩
    rintro rfl
    have he : u = r := Option.some.inj (hR.symm.trans hiR)
    subst u
    exact (List.nodup_cons.mp hp.2.2.2).1 hmem
  · intro j u hR hn
    rcases List.mem_cons.mp (hp.2.2.1 j u hR (fun h => hn (Finset.mem_insert_of_mem h))) with h | h
    · exact (hn (Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst h)))).elim
    · exact h

private theorem support_of_pending (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i) (R : S → Option ℝ)
    (hR : ∀ i, RootResult b σ i (R i)) {x : ℝ} {I : Finset S} {q : List (S × ℝ)}
    (hp : Pending R x I q) (j : S) (D : Set ℝ) (hx : 0 ≤ x)
    (hline : ∀ y ∈ D, envelope b σ y = b j * y + σ j)
    (hge : ∀ y ∈ D, x ≤ y) (hle : ∀ y ∈ D, ∀ z ∈ q, y ≤ z.2) : Supports b σ j I D := by
  intro y hy
  refine ⟨hline y hy,?_,?_⟩
  · intro i hi
    obtain ⟨r,hr,he⟩ := hp.1 i hi
    exact sign_after b σ hσ i (he ▸ hR i) (hr.trans (hge y hy))
  · intro i hi
    exact sign_before_or_missing b σ hσ i (R i) (hR i) (hx.trans (hge y hy))
      (fun u hu => hle y hy _ (hp.2.2.1 i u hu hi))

/-- Merge a queue sorted by root multiplier with increasing starts of the
supporting pieces. Each recursive call consumes one queue entry or one
supporting-line change. -/
noncomputable def mergeEvents (b σ : S → ℝ) (seg : Segments b σ) (k : ℕ)
    (q : List (S × ℝ)) : ℕ → List (Event S)
  | 0 => []
  | fuel+1 =>
    match q with
    | [] => if k < seg.last then
        ⟨seg.start (k+1),.line (seg.key (k+1))⟩ :: mergeEvents b σ seg (k+1) [] fuel else []
    | (i,r) :: rest => if k < seg.last ∧ seg.start (k+1) < r then
        ⟨seg.start (k+1),.line (seg.key (k+1))⟩ :: mergeEvents b σ seg (k+1) q fuel
      else ⟨r,.root i⟩ :: mergeEvents b σ seg k rest fuel

private theorem merge_from [DecidableEq S] (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (seg : Segments b σ) (hdesc : ∀ k, k < seg.last → b (seg.key (k+1)) < b (seg.key k))
    (R : S → Option ℝ) (hR : ∀ i, RootResult b σ i (R i))
    (hfinite : ∀ i, b (seg.key seg.last) < b i → ∃ r, R i = some r)
    (fuel k : ℕ) (x : ℝ) (I : Finset S) (q : List (S × ℝ))
    (hsize : seg.last - k + q.length ≤ fuel) (hk : k ≤ seg.last)
    (hleft : seg.start k ≤ x) (hright : k < seg.last → x ≤ seg.start (k+1))
    (hbeg : ∀ z ∈ q, x ≤ z.2) (hp : Pending R x I q)
    (hsort : q.Pairwise (fun a b => a.2 ≤ b.2)) :
    OrderedEvents b σ x (seg.key k) I (mergeEvents b σ seg k q fuel) := by
  have finish (k : ℕ) (x : ℝ) (I : Finset S) (q : List (S × ℝ)) (hk : k ≤ seg.last)
      (hleft : seg.start k ≤ x) (hp : Pending R x I q)
      (he : k = seg.last) (hq : q = []) : OrderedEvents b σ x (seg.key k) I [] := by
    subst k q
    apply OrderedEvents.done _ seg.last_slope
    · intro i hi
      obtain ⟨r,hfin⟩ := hfinite i hi
      by_contra hn
      exact List.not_mem_nil (hp.2.2.1 i r hfin hn)
    · apply support_of_pending b σ hσ R hR hp _ _ ((seg.nonnegative _ hk).trans hleft)
        (fun y hy => seg.tail _ (hleft.trans hy)) (fun _ hy => hy)
      simp
  induction fuel generalizing k x I q with
  | zero =>
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    exact finish _ _ _ _ hk hleft hp (by omega) hq
  | succ fuel ih =>
    have hx := (seg.nonnegative k hk).trans hleft
    cases q with
    | nil =>
      by_cases hnext : k < seg.last
      · rw [mergeEvents, if_pos hnext]
        have hr := hright hnext
        refine OrderedEvents.line (hdesc k hnext) hr ?_ ?_
        · refine support_of_pending b σ hσ R hR hp _ _ hx ?_ (fun y hy => hy.1) ?_
          · exact fun y hy => seg.finite_piece k hnext y ⟨hleft.trans hy.1,hy.2⟩
          · simp
        · apply ih (k+1) (seg.start (k+1)) I [] (by simp at hsize ⊢; omega) (by omega) le_rfl
            (fun h => seg.increasing _ h) (by simp) (pending_later hp hr) (by simp)
      · simpa [mergeEvents,hnext] using finish _ _ _ _ hk hleft hp (by omega) rfl
    | cons z rest =>
      obtain ⟨i,r⟩ := z
      obtain ⟨hfirst,hsorted⟩ := List.pairwise_cons.mp hsort
      have hr : x ≤ r := hbeg _ List.mem_cons_self
      have hlen : seg.last-k + (rest.length+1) ≤ fuel+1 := hsize
      by_cases hnext : k < seg.last ∧ seg.start (k+1) < r
      · rw [mergeEvents, if_pos hnext]
        have hs := hright hnext.1
        refine OrderedEvents.line (hdesc k hnext.1) hs ?_ ?_
        · refine support_of_pending b σ hσ R hR hp _ _ hx ?_ (fun y hy => hy.1) ?_
          · exact fun y hy => seg.finite_piece k hnext.1 y ⟨hleft.trans hy.1,hy.2⟩
          · intro y hy z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hy.2.trans hnext.2.le
            · exact hy.2.trans (hnext.2.le.trans (hfirst _ hz))
        · apply ih (k+1) _ I ((i,r)::rest) (by simp; omega) (by omega) le_rfl
            (fun h => seg.increasing _ h) _ (pending_later hp hs) hsort
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hnext.2.le
            · exact hnext.2.le.trans (hfirst _ hz)
      · rw [mergeEvents, if_neg hnext]
        have hbound (h : k < seg.last) : r ≤ seg.start (k+1) := le_of_not_gt (fun hc => hnext ⟨h,hc⟩)
        refine OrderedEvents.root hr ?_ (hp.2.1 _ List.mem_cons_self).2 ?_
        · refine support_of_pending b σ hσ R hR hp _ _ hx ?_ (fun y hy => hy.1) ?_
          · intro y hy
            rcases hk.lt_or_eq with h | rfl
            · exact seg.finite_piece k h y ⟨hleft.trans hy.1,hy.2.trans (hbound h)⟩
            · exact seg.tail _ (hleft.trans hy.1)
          · intro y hy z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hy.2
            · exact hy.2.trans (hfirst _ hz)
        · apply ih k r (insert i I) rest (by omega) hk (hleft.trans hr) hbound hfirst
            (pending_cons hp hr) hsorted

/-- Compute each component root once, discard infinity markers, and sort by
the multiplier. Ties may retain any order. -/
noncomputable def rootQueue (R : S → Option ℝ) : List (S × ℝ) :=
  (Finset.univ.toList.filterMap
    (fun i => (R i).map (fun r => (i,r)))).mergeSort (fun a b => decide (a.2 ≤ b.2))

omit [Nonempty S] in
private theorem queue_mem (R : S → Option ℝ) (i : S) (r : ℝ) :
    (i,r) ∈ rootQueue R ↔ R i = some r := by
  classical
  unfold rootQueue
  rw [List.mem_mergeSort,List.mem_filterMap]
  constructor
  · rintro ⟨j,_,hj⟩
    obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hj
    cases he
    exact hu
  · intro h
    exact ⟨i,by simp,h ▸ rfl⟩

omit [Nonempty S] in
private theorem queue_nodup (R : S → Option ℝ) : (rootQueue R).Nodup := by
  classical
  unfold rootQueue
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  apply List.Nodup.filterMap _ (Finset.univ.nodup_toList)
  intro i j z hi hj
  obtain ⟨r,_,hr⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨u,_,hu⟩ := Option.map_eq_some_iff.mp hj
  exact congrArg Prod.fst (hr.trans hu.symm)

omit [Nonempty S] in
private theorem queue_sorted (R : S → Option ℝ) : (rootQueue R).Pairwise (fun a b => a.2 ≤ b.2) := by
  unfold rootQueue
  apply (List.pairwise_mergeSort (le := fun a b : S × ℝ => decide (a.2 ≤ b.2)) _ _ _).imp
  · simp
  · simpa using (fun (a b c : S × ℝ) (h : a.2 ≤ b.2) (h' : b.2 ≤ c.2) => h.trans h')
  · simpa using (fun a b : S × ℝ => le_total a.2 b.2)

/-- Convert the segments through component search, sorting and a linear merge
to the exact event stream consumed by the objective and coefficient scans. -/
noncomputable def sortedEvents (b σ : S → ℝ) (seg : Segments b σ) : List (Event S) :=
  let q := rootQueue (fun i => (findRoot b σ seg i).1)
  mergeEvents b σ seg 0 q (seg.last + q.length)

theorem sortedEvents_spec [DecidableEq S] (b σ : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (seg : Segments b σ) (hdesc : ∀ k, k < seg.last → b (seg.key (k+1)) < b (seg.key k)) :
    OrderedEvents b σ 0 (seg.key 0) ∅ (sortedEvents b σ seg) := by
  let R := fun i => (findRoot b σ seg i).1
  have hR (i) : RootResult b σ i (R i) := (findRoot_spec b σ hσ seg i).1
  have hp : Pending R 0 ∅ (rootQueue R) := by
    refine ⟨by simp,?_,?_,queue_nodup R⟩
    · rintro ⟨i,r⟩ h; exact ⟨(queue_mem _ _ _).mp h,by simp⟩
    · intro i r h _; exact (queue_mem _ _ _).mpr h
  apply merge_from b σ hσ seg hdesc R hR _ _ 0 0 ∅ _ (by simp [R]) (Nat.zero_le _) seg.start_zero.le
    (fun h => seg.nonnegative 1 h) _ hp (queue_sorted R)
  · intro i hi
    unfold R findRoot
    simp only [if_neg (Ne.symm hi.ne)]
    split_ifs <;> simp
  · rintro ⟨i,r⟩ h
    have hroot := (queue_mem R i r).mp h ▸ hR i
    exact hroot.1

end RobustMDP.L1
