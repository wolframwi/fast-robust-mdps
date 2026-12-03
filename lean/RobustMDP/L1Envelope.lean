import Mathlib

/-! # Lower envelope of lines with decreasing slopes (Lemma 1)

The stack stores its bottom line separately, so its implicit left endpoint is
minus infinity. The insertion loop pops coincident breakpoints as in Algorithm 1.
-/

namespace RobustMDP.L1.Envelope

structure Line where
  slope : ℝ
  intercept : ℝ
  /-- Input row carried through pushes and pops. -/
  tag : ℕ := 0
  deriving Inhabited

def Line.atPoint (l : Line) (x : ℝ) : ℝ := l.slope * x + l.intercept

noncomputable def intersection (old newLine : Line) : ℝ :=
  (newLine.intercept - old.intercept) / (old.slope - newLine.slope)

private theorem intersection_spec {a b : Line} (h : b.slope < a.slope) :
    a.atPoint (intersection a b) = b.atPoint (intersection a b) := by
  have hz := div_mul_cancel₀ (b.intercept - a.intercept) (sub_ne_zero.mpr h.ne')
  unfold Line.atPoint intersection
  nlinarith

private theorem order_after {a b : Line} {t x : ℝ} (h : b.slope < a.slope)
    (ht : a.atPoint t = b.atPoint t) (hx : t ≤ x) : b.atPoint x ≤ a.atPoint x := by
  unfold Line.atPoint at *
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx)]

private theorem order_before {a b : Line} {t x : ℝ} (h : b.slope < a.slope)
    (ht : a.atPoint t = b.atPoint t) (hx : x ≤ t) : a.atPoint x ≤ b.atPoint x := by
  unfold Line.atPoint at *
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx)]

inductive Hull where
  | bottom (line : Line)
  | push (previous : Hull) (line : Line) (start : ℝ)

def Hull.top : Hull → Line
  | .bottom l | .push _ l _ => l

def Hull.depth : Hull → ℕ
  | .bottom _ => 1
  | .push h _ _ => h.depth + 1

/-- `after h x` includes the left endpoint of the top line. -/
def Hull.after : Hull → ℝ → Prop
  | .bottom _, _ => True
  | .push _ _ t, x => t ≤ x

/-- Successive finite endpoints must strictly increase. -/
def Hull.strictlyAfter : Hull → ℝ → Prop
  | .bottom _, _ => True
  | .push _ _ t, x => t < x

def Hull.valid : Hull → Prop
  | .bottom _ => True
  | .push h l t => h.valid ∧ l.slope < h.top.slope ∧ h.strictlyAfter t ∧
    h.top.atPoint t = l.atPoint t

noncomputable def Hull.value : Hull → ℝ → ℝ
  | .bottom l, x => l.atPoint x
  | .push h l t, x => if t ≤ x then l.atPoint x else h.value x

private theorem Hull.after_of_strictlyAfter {h : Hull} {x : ℝ} (hx : h.strictlyAfter x) :
    h.after x := by cases h with | bottom => trivial | push _ _ _ => exact le_of_lt hx

private theorem Hull.after_mono {h : Hull} {x y : ℝ} (hx : h.after x) (hxy : x ≤ y) :
    h.after y := by cases h with | bottom => trivial | push _ _ _ => exact le_trans hx hxy

private theorem Hull.value_after {h : Hull} {x : ℝ} (hx : h.after x) :
    h.value x = h.top.atPoint x := by
  cases h with
  | bottom => rfl
  | push old l t => simp only [Hull.value, Hull.top, if_pos (show t ≤ x from hx)]

private theorem Hull.value_le_top (h : Hull) (hv : h.valid) (x : ℝ) :
    h.value x ≤ h.top.atPoint x := by
  induction h with
  | bottom => exact le_rfl
  | push old l t ih =>
    rcases hv with ⟨ho, hs, _, he⟩
    by_cases ht : t ≤ x
    · simp [Hull.value, Hull.top, ht]
    · simpa only [Hull.value, Hull.top, if_neg ht] using
        (ih ho).trans (order_before hs he (le_of_not_ge ht))

/-- A successful push records an entire affine ray; previous segments remain
correct to the left of the new intersection. -/
private theorem push_value (h : Hull) (l : Line) (t : ℝ) (hv : h.valid)
    (hs : l.slope < h.top.slope) (ht : h.after t) (he : h.top.atPoint t = l.atPoint t)
    (x : ℝ) : (Hull.push h l t).value x = min (h.value x) (l.atPoint x) := by
  by_cases hx : t ≤ x
  · rw [Hull.value, if_pos hx, Hull.value_after (Hull.after_mono ht hx)]
    exact (min_eq_right (order_after hs he hx)).symm
  · rw [Hull.value, if_neg hx]
    exact (min_eq_left ((h.value_le_top hv x).trans (order_before hs he (le_of_not_ge hx)))).symm

/-- Return the new stack and count the pops made by this insertion. -/
noncomputable def Hull.insert : Hull → Line → Hull × ℕ
  | .bottom a, l => (.push (.bottom a) l (intersection a l), 0)
  | .push old a t, l =>
    if intersection a l ≤ t then
      let result := old.insert l
      (result.1, result.2 + 1)
    else (.push (.push old a t) l (intersection a l), 0)

/-- One insertion preserves increasing endpoints and exactly takes the
pointwise minimum with the newly inserted line. The pop count telescopes. -/
theorem Hull.insert_spec (h : Hull) (l : Line) (hv : h.valid) (hs : l.slope < h.top.slope) :
    let result := h.insert l
    result.1.valid ∧ result.1.top = l ∧
      (∀ x, result.1.value x = min (h.value x) (l.atPoint x)) ∧
      result.2 + result.1.depth = h.depth + 1 := by
  induction h with
  | bottom a =>
    refine ⟨⟨trivial, hs, trivial, intersection_spec hs⟩, rfl, ?_, rfl⟩
    exact push_value (.bottom a) l _ trivial hs trivial (intersection_spec hs)
  | push old a t ih =>
    have hv' := hv
    rcases hv' with ⟨hold, ha, ht, he⟩
    change l.slope < a.slope at hs
    by_cases hr : intersection a l ≤ t
    · simp only [Hull.insert, if_pos hr]
      obtain ⟨hvalid, htop, hval, hdepth⟩ := ih hold (hs.trans ha)
      refine ⟨hvalid, htop, ?_, ?_⟩
      · intro x
        rw [hval x]
        by_cases hx : t ≤ x
        · have hprev : old.value x = old.top.atPoint x :=
            Hull.value_after (Hull.after_mono (Hull.after_of_strictlyAfter ht) hx)
          have hl := order_after hs (intersection_spec hs) (hr.trans hx)
          have ha' := order_after ha he hx
          rw [Hull.value, if_pos hx, hprev, min_eq_right (hl.trans ha'), min_eq_right hl]
        · simp [Hull.value, hx]
      · change (old.insert l).2 + 1 + (old.insert l).1.depth = old.depth + 1 + 1
        omega
    · simp only [Hull.insert, if_neg hr]
      have hstrict : (Hull.push old a t).strictlyAfter (intersection a l) := lt_of_not_ge hr
      refine ⟨⟨hv, hs, hstrict, intersection_spec hs⟩, rfl, ?_, ?_⟩
      · exact push_value (.push old a t) l _ hv hs (Hull.after_of_strictlyAfter hstrict)
          (intersection_spec hs)
      · simp [Hull.depth]

/-- Sorting and duplicate-slope removal precede this routine. -/
def DescendingFrom (a : Line) : List Line → Prop
  | [] => True
  | b :: tail => b.slope < a.slope ∧ DescendingFrom b tail

/-- The count charges each inserted line once for its successful push and once
for every popped line. A comparison against the bottom sentinel is also covered
by the successful-push charge. -/
noncomputable def Hull.build (h : Hull) : List Line → Hull × ℕ
  | [] => (h, 0)
  | l :: tail =>
    let (newHull, pops) := h.insert l
    let (finalHull, tailWork) := newHull.build tail
    (finalHull, 1 + pops + tailWork)

private theorem build_spec (h : Hull) (ls : List Line) (hv : h.valid) (hd : DescendingFrom h.top ls) :
    let (out, work) := h.build ls
    out.valid ∧
      (∀ x, IsLeast (insert (h.value x) {y | ∃ l ∈ ls, l.atPoint x = y}) (out.value x)) ∧
      work + out.depth = 2 * ls.length + h.depth := by
  induction ls generalizing h with
  | nil =>
    refine ⟨hv, ?_, ?_⟩
    · intro x
      simp [IsLeast, lowerBounds]
    · simp
  | cons l ls ih =>
    obtain ⟨hi, htop, hval, hdep⟩ := h.insert_spec l hv hd.1
    obtain ⟨hout, hmin, hcost⟩ := ih (h.insert l).1 hi (by rw [htop]; exact hd.2)
    refine ⟨hout, ?_, ?_⟩
    · intro x
      specialize hmin x
      change IsLeast (insert (h.value x) {y | ∃ k ∈ l :: ls, k.atPoint x = y})
        (((h.insert l).1.build ls).1.value x)
      rw [hval x] at hmin
      rcases hmin with ⟨hatt, hle⟩
      constructor
      · rcases hatt with hatt | ⟨j, hj, he⟩
        · rcases le_total (h.value x) (l.atPoint x) with hle | hle
          · exact Or.inl (hatt.trans (min_eq_left hle))
          · exact Or.inr ⟨l, List.mem_cons_self, (hatt.trans (min_eq_right hle)).symm⟩
        · exact Or.inr ⟨j, List.mem_cons_of_mem l hj, he⟩
      · intro y hy
        rcases hy with hy | ⟨j, hj, rfl⟩
        · rw [hy]
          exact (hle (Or.inl rfl)).trans (min_le_left _ _)
        · rcases List.mem_cons.mp hj with rfl | hmem
          · exact (hle (Or.inl rfl)).trans (min_le_right _ _)
          · exact hle (Or.inr ⟨j, hmem, rfl⟩)
    · change 1 + (h.insert l).2 + ((h.insert l).1.build ls).2 +
        ((h.insert l).1.build ls).1.depth = 2 * (l :: ls).length + h.depth
      rw [List.length_cons]
      omega

/-- Lemma 1. The resulting stack evaluates the lower envelope on the entire
real axis and its supporting intervals have strictly increasing left endpoints.
At most twice as many stack tests as input lines are performed. -/
theorem lowerEnvelope (first : Line) (remaining : List Line) (hd : DescendingFrom first remaining) :
    let (out, work) := (Hull.bottom first).build remaining
    out.valid ∧ (∀ x, IsLeast {y | ∃ l ∈ first :: remaining, l.atPoint x = y} (out.value x)) ∧
      work ≤ 2 * (first :: remaining).length := by
  obtain ⟨hv, hmin, hcost⟩ := build_spec (.bottom first) remaining trivial hd
  refine ⟨hv, ?_, ?_⟩
  · intro x
    have hsets :
        {y | ∃ l ∈ first :: remaining, l.atPoint x = y} =
          insert ((Hull.bottom first).value x) {y | ∃ l ∈ remaining, l.atPoint x = y} := by
      ext y
      simp [Hull.value, eq_comm]
    rw [hsets]
    exact hmin x
  · change ((Hull.bottom first).build remaining).2 ≤ 2 * (first :: remaining).length
    change _ + _ = 2 * remaining.length + 1 at hcost
    rw [List.length_cons]
    omega

def Hull.all (P : Line → Prop) : Hull → Prop
  | .bottom l => P l
  | .push h l _ => h.all P ∧ P l

theorem Hull.insert_all {P : Line → Prop} (h : Hull) (l : Line) (hh : h.all P) (hl : P l) :
    (h.insert l).1.all P := by
  induction h with
  | bottom _ => exact ⟨hh,hl⟩
  | push h a t ih =>
    rw [Hull.insert]
    split_ifs
    · exact ih hh.1
    · exact ⟨hh,hl⟩

theorem Hull.build_all {P : Line → Prop} (h : Hull) (ls : List Line) (hh : h.all P)
    (hl : ∀ l ∈ ls, P l) : (h.build ls).1.all P := by
  induction ls generalizing h with
  | nil => exact hh
  | cons l ls ih =>
    exact ih _ (h.insert_all l hh (hl l List.mem_cons_self))
      (fun k hk => hl k (List.mem_cons_of_mem _ hk))

theorem Hull.all_top {P : Line → Prop} (h : Hull) (hh : h.all P) : P h.top := by
  cases h with | bottom _ => exact hh | push _ _ _ => exact hh.2

end RobustMDP.L1.Envelope
