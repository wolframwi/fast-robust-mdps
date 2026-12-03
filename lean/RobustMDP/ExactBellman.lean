import RobustMDP.ExactSearch
import RobustMDP.InexactSearch

/-! # Exact scalar Bellman update from the per-action polynomial profiles -/

namespace RobustMDP.Exact

open Set
open scoped NNReal ENNReal BigOperators

noncomputable def merge : List (Quad × List Event) → Quad × List Event
  | [] => (⟨0,0,0⟩, [])
  | (q,ev)::xs =>
    let rest := merge xs
    (q.plus rest.1, ev ++ rest.2)

theorem merge_value (xs : List (Quad × List Event)) (x : ℝ) :
    value (merge xs).1 (merge xs).2 x = (xs.map fun j => value j.1 j.2 x).sum := by
  induction xs with
  | nil => simp [merge, value, Quad.eval]
  | cons a xs ih =>
    obtain ⟨q,ev⟩ := a
    simp only [merge, value, List.map_cons, List.map_append, List.sum_append,
      List.sum_cons, Quad.eval_plus] at ih ⊢
    linarith

theorem merge_length (xs : List (Quad × List Event)) :
    (merge xs).2.length = (xs.map (fun j => j.2.length)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [merge, ih]

theorem continuous_value (q : Quad) (ev : List Event)
    (he : ∀ e ∈ ev, e.delta.eval e.atCap = 0) : Continuous (value q ev) := by
  have hq (p : Quad) : Continuous p.eval := by unfold Quad.eval; fun_prop
  unfold value
  apply (hq q).add
  induction ev with
  | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Continuous.add _ (ih fun a ha => he a (List.mem_cons_of_mem _ ha))
    have hE := he e (List.mem_cons_self ..)
    have h := (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).if_le
      (hq e.delta) continuous_id (continuous_const (y := e.atCap))
      (fun x (hx : x = e.atCap) => hx ▸ hE.symm)
    convert h using 1
    ext x
    simp only [id_eq]
    split_ifs <;> first | rfl | linarith

/-- Discard outside breakpoints once before the median loop. The upper
endpoint can be the largest nominal expected reward. -/
noncomputable def solve (med : Median) (p : Quad) (es : List Event) (k L U : ℝ) :
    ℝ × ℕ :=
  if value p es L ≤ k then (L,0) else
    let rest := (es.filter fun e => decide (L < e.atCap)).filter fun e => decide (e.atCap < U)
    locate med k rest.length (shift p es L) rest L U

theorem solve_spec (med : Median) (p : Quad) (es : List Event)
    (hjoin : ∀ e ∈ es, e.delta.eval e.atCap = 0)
    {k L U v : ℝ} (hv : v ∈ Icc L U)
    (hc : ∀ x ∈ Icc L U, value p es x ≤ k ↔ v ≤ x) :
    (solve med p es k L U).1 = v ∧ (solve med p es k L U).2 ≤ 2 * es.length := by
  have hL : L ∈ Icc L U := ⟨le_rfl,hv.1.trans hv.2⟩
  unfold solve
  split_ifs with h
  · exact ⟨le_antisymm hv.1 ((hc L hL).1 h), Nat.zero_le _⟩
  · have hlv : L < v := lt_of_not_ge (fun hh => h ((hc L hL).2 hh))
    have vv := (hc v hv).2 le_rfl
    obtain ⟨c, hci, hck⟩ := intermediate_value_Icc' hlv.le (continuous_value p es hjoin).continuousOn
      (show k ∈ Icc (value p es v) (value p es L) from ⟨vv,le_of_not_ge h⟩)
    have hvc : v ≤ c := (hc c ⟨hci.1,hci.2.trans hv.2⟩).1 hck.le
    have heq : value p es v = k := (le_antisymm hci.2 hvc) ▸ hck
    let H := fun x => if x < L then k+1 else if U < x then k else value p es x
    have hH (x) (hx : x ∈ Icc L U) : H x = value p es x := by
      simp [H, not_lt.mpr hx.1, not_lt.mpr hx.2]
    have hbig (x) (hx : v ≤ x) : H x ≤ k := by
      by_cases hu : U < x
      · simp [H, hu, not_lt.mpr (hv.1.trans hx)]
      · exact (hH _ ⟨hv.1.trans hx,le_of_not_gt hu⟩).le.trans
          ((hc _ ⟨hv.1.trans hx,le_of_not_gt hu⟩).2 hx)
    have hsmall (x) (hx : x < v) : k < H x := by
      by_cases hlow : x < L
      · simp [H, hlow]
      · have hi : x ∈ Icc L U := ⟨le_of_not_gt hlow, hx.le.trans hv.2⟩
        rw [hH x hi]; exact lt_of_not_ge (fun h => hx.not_ge ((hc x hi).1 h))
    let tail' := es.filter fun e => decide (L < e.atCap)
    let rest := tail'.filter fun e => decide (e.atCap < U)
    have hmem (e) (h : e ∈ rest) : L < e.atCap ∧ e.atCap < U := by
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
      exact ⟨of_decide_eq_true (List.mem_filter.mp h₁).2, of_decide_eq_true h₂⟩
    have hrep (x : ℝ) (hl : L < x) (hu : x ≤ U) :
        H x = value (shift p es L) rest x := by
      rw [hH x ⟨hl.le,hu⟩]
      exact (cut_right es p hl).symm.trans (cut_left tail' _ hu).symm
    have hsol := locate_spec med H ((hH _ hv).trans heq) hbig hsmall rest.length _ rest
      L U le_rfl ⟨hlv,hv.2⟩ hmem hrep
    have hlen : rest.length ≤ es.length :=
      (List.length_filter_le _ tail').trans (List.length_filter_le _ es)
    exact ⟨hsol.1,hsol.2.trans (Nat.mul_le_mul_left _ hlen)⟩

variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]

/-- Theorem 2, value and search work. Every action gives its polynomial and
coefficient changes on the common finite domain. The combined list is
unsorted and may contain multiple events at the same cap. -/
theorem bellman_exact (med : Median)
    (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ) (k : ℝ≥0)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hc : ∀ a, Reduction.RowConvex (d a))
    (q : A → Quad) (ev : A → List Event) {L U : ℝ}
    (hdom : ∀ x < L, ¬ Reduction.totalProjection d b x ≤ k)
    (hupper : Reduction.totalProjection d b U ≤ k)
    (hprofile : ∀ a x, x ∈ Icc L U → 0 ≤ value (q a) (ev a) x ∧
      Reduction.projection (d a) (b a) x = ENNReal.ofReal (value (q a) (ev a) x))
    (hjoin : ∀ a e, e ∈ ev a → e.delta.eval e.atCap = 0) :
    let xs := Finset.univ.toList.map (fun a => (q a, ev a))
    let merged := merge xs
    let out := solve med merged.1 merged.2 (k:ℝ) L U
    out.1 = Reduction.bellmanValue b (Reduction.ambiguity d k) ∧
      out.2 ≤ 2 * ∑ a, (ev a).length := by
  classical
  let xs := Finset.univ.toList.map (fun a => (q a, ev a))
  let merged := merge xs
  let v := Reduction.bellmanValue b (Reduction.ambiguity d k)
  have iffCap := Inexact.cap_iff d b nom hn hz hl hc k
  have hv : v ∈ Icc L U :=
    ⟨le_of_not_gt (fun h => hdom v h ((iffCap v).2 le_rfl)), (iffCap U).1 hupper⟩
  have hsum (x : ℝ) : value merged.1 merged.2 x = ∑ a, value (q a) (ev a) x := by
    simpa [merged, xs, List.map_map, Function.comp_def] using merge_value xs x
  have hlen : merged.2.length = ∑ a, (ev a).length := by
    simpa [merged, xs, List.map_map, Function.comp_def] using merge_length xs
  have hjaux (ys : List (Quad × List Event)) (hh : ∀ j ∈ ys, ∀ e ∈ j.2, e.delta.eval e.atCap = 0) :
      ∀ e ∈ (merge ys).2, e.delta.eval e.atCap = 0 := by
    induction ys with
    | nil => simp [merge]
    | cons a ys ih =>
      intro e he
      rcases List.mem_append.1 he with h|h
      · exact hh a (by simp) e h
      · exact ih (fun j hj => hh j (List.mem_cons_of_mem _ hj)) e h
  have hej : ∀ e ∈ merged.2, e.delta.eval e.atCap = 0 := by
    apply hjaux
    intro j hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hj
    exact hjoin a
  have hreal (x : ℝ) (hx : x ∈ Icc L U) : value merged.1 merged.2 x ≤ k ↔ v ≤ x := by
    rw [hsum, ← iffCap]
    change _ ↔ (∑ a, Reduction.projection (d a) (b a) x) ≤ (k : ℝ≥0∞)
    simp_rw [fun a => (hprofile a x hx).2]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hprofile a x hx).1)]
    rw [← ENNReal.ofReal_coe_nnreal (p := k)]
    exact (ENNReal.ofReal_le_ofReal_iff (p := ∑ a, value (q a) (ev a) x) (q := (k:ℝ)) k.2).symm
  have H := solve_spec med merged.1 merged.2 hej hv hreal
  exact ⟨H.1, hlen ▸ H.2⟩
end RobustMDP.Exact
