import RobustMDP.L1Envelope
import RobustMDP.L1Roots

/-! # Preparing the lower-envelope stack from raw payoff and weight vectors

Sort by decreasing payoff and then increasing weight, keeping one row at each
payoff. The row tag allows the later array of supporting lines to identify
the original state in constant time for the manuscript's numbered states.
-/

open Set

namespace RobustMDP.L1.Prepare
open RobustMDP.L1.Envelope

def sortKey (l : Line) : ℝ ×ₗ ℝ := toLex (-l.slope,l.intercept)

noncomputable def orderLines (ls : List Line) :=
  ls.mergeSort (fun x y => decide (sortKey x ≤ sortKey y))

private theorem orderLines_sorted (ls : List Line) :
    (orderLines ls).Pairwise (fun x y => sortKey x ≤ sortKey y) := by
  unfold orderLines
  apply (List.pairwise_mergeSort (le := fun x y : Line => decide (sortKey x ≤ sortKey y)) _ _ _).imp
  · simp
  · simpa using fun (a b c : Line) (h : sortKey a ≤ sortKey b) (h' : sortKey b ≤ sortKey c) => h.trans h'
  · simpa using fun a b : Line => le_total (sortKey a) (sortKey b)

noncomputable def compactSlopes (last : Line) : List Line → List Line
  | [] => []
  | l :: ls =>
    if l.slope = last.slope then compactSlopes last ls
    else l :: compactSlopes l ls

private theorem compactSlopes_spec (first : Line) (ls : List Line)
    (ho : (first :: ls).Pairwise (fun x y => sortKey x ≤ sortKey y)) :
    DescendingFrom first (compactSlopes first ls) ∧
      (∀ l ∈ first :: compactSlopes first ls, l ∈ first :: ls) ∧
      (∀ j ∈ first :: ls, ∃ k ∈ first :: compactSlopes first ls,
        k.slope = j.slope ∧ k.intercept ≤ j.intercept) ∧ (compactSlopes first ls).length ≤ ls.length := by
  induction ls generalizing first with
  | nil => simp [compactSlopes,DescendingFrom]
  | cons l ls ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp ho
    obtain ⟨hl,hls⟩ := List.pairwise_cons.mp ht
    have hkey := Prod.Lex.toLex_le_toLex'.mp (hf _ List.mem_cons_self)
    change -first.slope ≤ -l.slope ∧ (-first.slope = -l.slope → first.intercept ≤ l.intercept) at hkey
    by_cases h : l.slope = first.slope
    · rw [compactSlopes, if_pos h]
      obtain ⟨hd,hm,hall,hlen⟩ := ih first
        (List.pairwise_cons.mpr ⟨fun k hk => hf k (List.mem_cons_of_mem l hk),hls⟩)
      refine ⟨hd,?_,?_,by simp; omega⟩
      · intro k hk
        rcases List.mem_cons.mp (hm k hk) with he | he
        · exact List.mem_cons.mpr (.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨_,List.mem_cons_self,rfl,le_rfl⟩
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨_,List.mem_cons_self,h.symm,hkey.2 (by rw [h])⟩
          · exact hall _ (List.mem_cons_of_mem _ hk)
    · rw [compactSlopes, if_neg h]
      obtain ⟨hd,hm,hall,hlen⟩ := ih l ht
      refine ⟨⟨by simpa using (lt_of_le_of_ne (by linarith only [hkey.1] : l.slope ≤ first.slope) h),hd⟩,
        ?_,?_,by simpa using hlen⟩
      · intro k hk
        rcases List.mem_cons.mp hk with he | he
        · exact List.mem_cons.mpr (.inl he)
        · exact List.mem_cons_of_mem _ (hm k he)
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨_,List.mem_cons_self,rfl,le_rfl⟩
        · obtain ⟨j,hj,hs,hi⟩ := hall k hk
          exact ⟨j,List.mem_cons_of_mem _ hj,hs,hi⟩

variable {S : Type*} [Fintype S] [Nonempty S]

def stateLine (b σ : S → ℝ) (tag : S → ℕ) (i : S) : Line := ⟨b i,σ i,tag i⟩

noncomputable def prepareHull (b σ : S → ℝ) (tag : S → ℕ) : Hull :=
  match orderLines (Finset.univ.toList.map (stateLine b σ tag)) with
  | [] => .bottom default
  | f :: fs => ((Hull.bottom f).build (compactSlopes f fs)).1

/-- The prepared stack has the right value everywhere, including ties, and
retains the original row labels. -/
theorem prepare_spec (b σ : S → ℝ) (tag : S → ℕ) :
    let h := prepareHull b σ tag
    h.valid ∧ h.all (fun l => ∃ i, l = stateLine b σ tag i) ∧ h.depth ≤ Fintype.card S ∧
      ∀ x, h.value x = envelope b σ x := by
  classical
  let raw := Finset.univ.toList.map (stateLine b σ tag)
  let ordered := orderLines raw
  have hperm : ordered.Perm raw := List.mergeSort_perm _ _
  have hlen : ordered.length = Fintype.card S := by simpa [raw] using hperm.length_eq
  have hnon : ordered ≠ [] := by
    intro he
    have := Fintype.card_pos (α := S)
    rw [he,List.length_nil] at hlen
    omega
  have hs : ordered.Pairwise (fun x y => sortKey x ≤ sortKey y) := orderLines_sorted _
  have hm (l : Line) : l ∈ ordered ↔ ∃ i, l = stateLine b σ tag i := by
    rw [hperm.mem_iff]
    simp [raw,eq_comm]
  cases hh : ordered with
  | nil => exact (hnon hh).elim
  | cons f fs =>
    rw [hh] at hs hm hlen
    have hd := compactSlopes_spec f fs hs
    have H := lowerEnvelope f (compactSlopes f fs) hd.1
    let out := ((Hull.bottom f).build (compactSlopes f fs)).1
    have hout : prepareHull b σ tag = out := by
      change (match ordered with | [] => _ | _ :: _ => _) = _
      rw [hh]
    change (prepareHull b σ tag).valid ∧ _
    rw [hout]
    refine ⟨H.1,(Hull.bottom f).build_all _ ((hm f).mp List.mem_cons_self) ?_, ?_, ?_⟩
    · intro l hl
      exact (hm l).mp (hd.2.1 _ (List.mem_cons_of_mem _ hl))
    · have dep (h : Hull) (ls : List Line) : (h.build ls).1.depth ≤ h.depth + ls.length := by
        induction ls generalizing h with
        | nil => simp [Hull.build]
        | cons l ls ih =>
          have step (q : Hull) : (q.insert l).1.depth ≤ q.depth + 1 := by
            induction q with
            | bottom a => exact le_rfl
            | push a b t ih =>
              rw [Hull.insert]
              split_ifs
              · exact ih.trans (by simp [Hull.depth])
              · simp [Hull.depth]
          have h₁ := step h
          have h₂ := ih (h.insert l).1
          change ((h.insert l).1.build ls).1.depth ≤ h.depth + (l :: ls).length
          simp only [List.length_cons]
          omega
      have := dep (.bottom f) (compactSlopes f fs)
      have htr := hd.2.2.2
      dsimp [out,Hull.depth] at *
      omega
    · intro x
      obtain ⟨_, hglb⟩ := H.2.1 x
      obtain ⟨j,hj,hmin⟩ := envelope_min b σ x
      apply le_antisymm
      · obtain ⟨k,hk,hsk,hik⟩ := hd.2.2.1 _ ((hm _).mpr ⟨j,rfl⟩)
        have h₁ := hglb ⟨k,hk,rfl⟩
        change k.slope = b j at hsk
        change k.intercept ≤ σ j at hik
        exact h₁.trans (by unfold Line.atPoint; rw [hsk]; linarith)
      · obtain ⟨l,hl,he⟩ := (H.2.1 x).1
        obtain ⟨i,rfl⟩ := (hm _).mp (hd.2.1 l hl)
        change envelope b σ x ≤ out.value x
        exact (hmin i).trans_eq he

/-- Number of actual stack tests in the raw preprocessing pipeline. -/
noncomputable def stackTests (b σ : S → ℝ) (tag : S → ℕ) : ℕ :=
  match orderLines (Finset.univ.toList.map (stateLine b σ tag)) with
  | [] => 0
  | f :: fs => ((Hull.bottom f).build (compactSlopes f fs)).2

omit [Nonempty S] in
theorem stackTests_le (b σ : S → ℝ) (tag : S → ℕ) :
    stackTests b σ tag ≤ 2 * Fintype.card S := by
  let xs := Finset.univ.toList.map (stateLine b σ tag)
  have hlen : (orderLines xs).length = Fintype.card S := by simp [orderLines,xs]
  have hs := orderLines_sorted xs
  change (match orderLines xs with | [] => _ | _ :: _ => _) ≤ _
  cases hh : orderLines xs with
  | nil => exact Nat.zero_le _
  | cons f fs =>
    rw [hh] at hs hlen
    have hc := compactSlopes_spec f fs hs
    have h := (lowerEnvelope f (compactSlopes f fs) hc.1).2.2
    simp only [List.length_cons] at h hlen
    have hv := hc.2.2.2
    change ((Hull.bottom f).build (compactSlopes f fs)).2 ≤ _
    omega

end RobustMDP.L1.Prepare
