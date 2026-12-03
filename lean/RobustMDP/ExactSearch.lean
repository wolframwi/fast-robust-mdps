import Mathlib

/-! # Locating the polynomial piece in Theorem 2

Breakpoints may coincide across actions. The polynomial stored at the left
endpoint is updated by all coefficient changes at or below a discarded pivot.
The supplied median operation is charged separately; the manuscript uses
linear-time selection on an unsorted list.
-/

namespace RobustMDP.Exact

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  deriving Inhabited

def Quad.eval (q : Quad) (x : ℝ) := q.a * (x*x) + q.b*x + q.c
def Quad.plus (p q : Quad) : Quad := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
theorem Quad.eval_plus (p q : Quad) (x : ℝ) :
    (p.plus q).eval x = p.eval x + q.eval x := by simp [Quad.eval, Quad.plus]; ring

structure Event where
  atCap : ℝ
  delta : Quad

/-- A change at `c` is included strictly to the right of `c`. On a
continuous piecewise-quadratic profile either polynomial agrees at `c`. -/
noncomputable def value (p : Quad) (es : List Event) (x : ℝ) : ℝ :=
  p.eval x + ((es.map fun e => if e.atCap < x then e.delta.eval x else 0)).sum

noncomputable def shift (p : Quad) (es : List Event) (m : ℝ) : Quad :=
  es.foldl (fun q e => if e.atCap ≤ m then q.plus e.delta else q) p

theorem cut_left (es : List Event) (p : Quad) {x m : ℝ} (hx : x ≤ m) :
    value p (es.filter fun e => decide (e.atCap < m)) x = value p es x := by
  unfold value
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.atCap < m
    · simp [h, ih]
    · have he : ¬ e.atCap < x := fun h' => h (h'.trans_le hx)
      simp [h, he, ih]

theorem cut_right (es : List Event) (p : Quad) {m x : ℝ} (hx : m < x) :
    value (shift p es m) (es.filter fun e => decide (m < e.atCap)) x = value p es x := by
  induction es generalizing p with
  | nil => simp [shift, value]
  | cons e es ih =>
    by_cases h : e.atCap ≤ m
    · have he := h.trans_lt hx
      simp only [shift, List.foldl_cons, if_pos h]
      change value (shift (p.plus e.delta) es m) _ x = _
      rw [List.filter_cons_of_neg (by simpa using not_lt.mpr h), ih]
      simp [value, Quad.eval_plus, he, add_assoc]
    · simp only [shift, List.foldl_cons, if_neg h]
      change value (shift p es m) _ x = _
      rw [List.filter_cons_of_pos (by simpa using lt_of_not_ge h)]
      have hh := ih p
      unfold value at hh ⊢
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- First root in a known crossing interval. The admissible set has at most
two candidates, with real square root counted as one primitive. -/
noncomputable def root (q : Quad) (k l u : ℝ) : ℝ :=
  if q.a = 0 then (k-q.c)/q.b else
    let s := Real.sqrt (discrim q.a q.b (q.c-k))
    let x := (-q.b+s)/(2*q.a)
    let y := (-q.b-s)/(2*q.a)
    if l < x ∧ x ≤ u then if l < y ∧ y ≤ u then min x y else x else y

theorem root_eq (q : Quad) {k l u v : ℝ} (hv : l < v ∧ v ≤ u)
    (he : q.eval v = k) (hbefore : ∀ z, l < z → z < v → k < q.eval z) :
    root q k l u = v := by
  have eqn : q.a*(v*v) + q.b*v + (q.c-k) = 0 := by unfold Quad.eval at he; linarith
  by_cases ha : q.a = 0
  · have hb : q.b ≠ 0 := by
      intro hz
      have ht := hbefore ((l+v)/2) (by linarith [hv.1]) (by linarith [hv.1])
      simp [Quad.eval, ha, hz] at he ht
      linarith
    simp only [root, if_pos ha, div_eq_iff hb]
    nlinarith [show q.b*v + (q.c-k) = 0 by simpa [ha] using eqn]
  · let s := Real.sqrt (discrim q.a q.b (q.c-k))
    have hd : discrim q.a q.b (q.c-k) = s*s := by
      have hn : 0 ≤ discrim q.a q.b (q.c-k) := by
        rw [discrim_eq_sq_of_quadratic_eq_zero eqn]; positivity
      exact (Real.mul_self_sqrt hn).symm
    let x := (-q.b+s)/(2*q.a)
    let y := (-q.b-s)/(2*q.a)
    have hh (z : ℝ) : q.eval z = k ↔ z=x ∨ z=y := by
      rw [← quadratic_eq_zero_iff ha hd]
      unfold Quad.eval
      constructor <;> intro h <;> linarith
    have hleast (z : ℝ) (hz : l < z) (hzroot : q.eval z = k) : v ≤ z := by
      by_contra! hb
      linarith [hbefore z hz hb]
    have hcases := (hh v).1 he
    have hxr : q.eval x = k := (hh x).2 (.inl rfl)
    have hyr : q.eval y = k := (hh y).2 (.inr rfl)
    simp only [root, if_neg ha]
    change (if l < x ∧ x ≤ u then if l < y ∧ y ≤ u then min x y else x else y) = v
    split_ifs with hx hy
    · exact le_antisymm (hcases.elim (fun h => h ▸ min_le_left _ _) (fun h => h ▸ min_le_right _ _))
        (le_min (hleast x hx.1 hxr) (hleast y hy.1 hyr))
    · rcases hcases with h | h
      · exact h.symm
      · exact (hy (h ▸ hv)).elim
    · rcases hcases with h | h
      · exact (hx (h ▸ hv)).elim
      · exact h.symm


/-- Specification of the linear-time selection primitive cited in Theorem 2.
The two strict filters discard all copies tied at the median. -/
structure Median where
  pick : List Event → ℝ
  member : ∀ es, es ≠ [] → ∃ e ∈ es, e.atCap = pick es
  leftSize : ∀ es : List Event, (es.filter (fun e => decide (e.atCap < pick es))).length ≤ es.length / 2
  rightSize : ∀ es : List Event, (es.filter (fun e => decide (pick es < e.atCap))).length ≤ es.length / 2

/-- The second component accumulates input lengths of all median calls.
At each call the remaining work consists of a bounded number of scans. -/
noncomputable def locate (med : Median) (k : ℝ) : ℕ → Quad → List Event → ℝ → ℝ → ℝ × ℕ
  | 0, p, _, l, u => (root p k l u, 0)
  | n+1, p, es, l, u =>
    if es.isEmpty then (root p k l u, 0) else
      let m := med.pick es
      let child := if k < value p es m then
        locate med k n (shift p es m) (es.filter fun e => decide (m < e.atCap)) m u
      else locate med k n p (es.filter fun e => decide (e.atCap < m)) l m
      (child.1, es.length + child.2)

private theorem empty_solution {H : ℝ → ℝ} {k v : ℝ}
    (he : H v = k) (hgt : ∀ x, x < v → k < H x)
    (p : Quad) (es : List Event) (l u : ℝ) (hv : l < v ∧ v ≤ u)
    (hpoly : ∀ x, l < x → x ≤ u → H x = value p es x) (hn : es = []) :
    root p k l u = v := by
  have hh (x) (h₁ : l < x) (h₂ : x ≤ u) : H x = p.eval x := by
    simpa [hn, value] using hpoly x h₁ h₂
  exact root_eq p hv ((hh v hv.1 hv.2).symm.trans he)
    (fun z hz hz' => hh z hz (hz'.le.trans hv.2) ▸ hgt z hz')

/-- Correctness and linear total scan volume of the median search. The
semantic value `v` and aggregate profile `H` are used only in this proof. -/
theorem locate_spec (med : Median) (H : ℝ → ℝ) {k v : ℝ}
    (he : H v = k) (hle : ∀ x, v ≤ x → H x ≤ k)
    (hgt : ∀ x, x < v → k < H x) (n : ℕ)
    (p : Quad) (es : List Event) (l u : ℝ) (hsize : es.length ≤ n)
    (hv : l < v ∧ v ≤ u) (hev : ∀ e ∈ es, l < e.atCap ∧ e.atCap < u)
    (hpoly : ∀ x, l < x → x ≤ u → H x = value p es x) :
    (locate med k n p es l u).1 = v ∧ (locate med k n p es l u).2 ≤ 2 * es.length := by
  induction n generalizing p es l u with
  | zero =>
    have hn : es = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨empty_solution he hgt p es l u hv hpoly hn, Nat.zero_le _⟩
  | succ n ih =>
    by_cases hn : es = []
    · simp [locate, hn, empty_solution he hgt p es l u hv hpoly hn]
    · have hp : es.isEmpty = false := by simpa using hn
      have hlen : 0 < es.length := List.length_pos_iff.mpr hn
      let m := med.pick es
      obtain ⟨e, hem, heq⟩ := med.member es hn
      have hm : l < m ∧ m < u := by simpa only [heq, m] using hev e hem
      have hM := hpoly m hm.1 hm.2.le
      by_cases hc : k < value p es m
      · have hmv : m < v := lt_of_not_ge (fun h => (not_lt.mpr (hle m h)) (hM ▸ hc))
        let next := es.filter fun e => decide (m < e.atCap)
        have hhalf : next.length ≤ es.length / 2 := med.rightSize es
        have hne (e) (h : e ∈ next) : m < e.atCap ∧ e.atCap < u := by
          obtain ⟨hen, hcmp⟩ := List.mem_filter.mp h
          exact ⟨of_decide_eq_true hcmp, (hev e hen).2⟩
        have ih' := ih (shift p es m) next m u (by omega) ⟨hmv,hv.2⟩ hne
          (fun x hx hxu => (hpoly x (hm.1.trans hx) hxu).trans (cut_right es p hx).symm)
        have hdec : k < value p es (med.pick es) := hc
        simp only [locate, hp, Bool.false_eq_true, if_false, hdec, if_true]
        exact ⟨ih'.1, by change es.length + (locate med k n (shift p es m) next m u).2 ≤ _;
                         omega⟩
      · have hvm : v ≤ m := le_of_not_gt (fun h => hc (hM ▸ hgt m h))
        let next := es.filter fun e => decide (e.atCap < m)
        have hhalf : next.length ≤ es.length / 2 := med.leftSize es
        have hne (e) (h : e ∈ next) : l < e.atCap ∧ e.atCap < m := by
          obtain ⟨hen, hcmp⟩ := List.mem_filter.mp h
          exact ⟨(hev e hen).1, of_decide_eq_true hcmp⟩
        have ih' := ih p next l m (by omega) ⟨hv.1,hvm⟩ hne
          (fun x hx hxm => (hpoly x hx (hxm.trans hm.2.le)).trans (cut_left es p hxm).symm)
        have hdec : ¬ k < value p es (med.pick es) := hc
        simp only [locate, hp, Bool.false_eq_true, if_false, hdec]
        exact ⟨ih'.1, by change es.length + (locate med k n p next l m).2 ≤ _; omega⟩

end RobustMDP.Exact
