import RobustMDP.QuadraticEncoder

/-! # Indexed binary search in stored weighted squared-projection profiles

A linear prefix pass over the ordered coefficient changes stores the active
quadratic for each piece. A query then compares the cap to indexed breakpoints.
Equal breakpoints are handled by selecting the quadratic just to their left.
-/

namespace RobustMDP.QuadraticLookup

open RobustMDP.Exact RobustMDP.ExactPolicy RobustMDP.QuadraticEvents
open scoped ENNReal

/-- The index of the first false predicate in a presorted Boolean array.
The second result counts actual index probes. The predicate is only called
with indices in the current half-open interval. -/
def binary (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel+1, lo, n =>
    if n = 0 then (lo,0) else
      let m := n/2
      let r := if test (lo+m) then binary test fuel (lo+m+1) (n-m-1)
               else binary test fuel lo m
      (r.1, r.2+1)

theorem binary_spec (test : ℕ → Bool) (fuel lo n cut : ℕ) (hs : n < 2^fuel)
    (hlo : lo ≤ cut) (hhi : cut ≤ lo+n)
    (ht : ∀ i, lo ≤ i → i < lo+n → (test i = true ↔ i < cut)) :
    (binary test fuel lo n).1 = cut ∧ (binary test fuel lo n).2 ≤ fuel := by
  induction fuel generalizing n lo with
  | zero => simp only [pow_zero] at hs; change lo = cut ∧ 0 ≤ 0; omega
  | succ f ih =>
    by_cases hn : n=0
    · subst n; simp only [binary, if_true]; omega
    · let m := n/2
      have hm : m < n := by dsimp [m]; omega
      have htest := ht (lo+m) (by omega) (by omega)
      rw [pow_succ] at hs
      simp only [binary, if_neg hn]
      by_cases h : test (lo+m) = true
      · simp only [show test (lo+n/2)=true from h, if_true]
        have hc := htest.mp h
        have H := ih (lo+m+1) (n-m-1) (by dsimp [m]; omega) (by omega) (by omega)
          (fun i h₁ h₂ => ht i (by omega) (by omega))
        exact ⟨H.1, Nat.succ_le_succ H.2⟩
      · have hf : test (lo+n/2) = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, if_false]
        have hcmp : cut ≤ lo+m := le_of_not_gt (fun hc => h (htest.mpr hc))
        have H := ih lo m (by dsimp [m]; omega) hlo hcmp
          (fun i h₁ h₂ => ht i h₁ (by omega))
        exact ⟨H.1, Nat.succ_le_succ H.2⟩

noncomputable def cut (es : List Event) (β : ℝ) := es.countP (fun e => decide (e.atCap < β))

private theorem none_before (es : List Event) {β : ℝ} (h : ∀ e ∈ es, β ≤ e.atCap) :
    cut es β = 0 := List.countP_eq_zero.mpr (fun e he => by simp [not_lt.mpr (h _ he)])

private theorem test_cut (es : List Event) (hs : es.Pairwise (fun x y => x.atCap ≤ y.atCap))
    (β : ℝ) (i : ℕ) (hi : i < es.length) : es[i].atCap < β ↔ i < cut es β := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    by_cases he : e.atCap < β
    · cases i with
      | zero => simp [cut, he]
      | succ i =>
        have hlt : i < es.length := by simpa using hi
        simpa [cut, he, List.countP_cons] using ih ht i hlt
    · have hl : ∀ z ∈ e::es, β ≤ z.atCap := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact le_of_not_gt he
        · exact (le_of_not_gt he).trans (hh _ h)
      have hn := none_before (e::es) hl
      simp only [hn,Nat.not_lt_zero,iff_false]
      exact not_lt.mpr (hl _ (List.getElem_mem hi))

/-- Polynomial at index `j` incorporates the first `j` coefficient changes. -/
def coefficients : Quad → List Event → List Quad
  | q, [] => [q]
  | q, e::es => q :: coefficients (q.plus e.delta) es

private theorem coefficient_at_cut (q : Quad) (es : List Event)
    (hs : es.Pairwise (fun x y => x.atCap ≤ y.atCap)) (β : ℝ) :
    (((coefficients q es)[cut es β]?).getD default).eval β = value q es β := by
  induction es generalizing q with
  | nil => simp [cut, coefficients, value]
  | cons e es ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    by_cases h : e.atCap < β
    · have hc : cut (e::es) β = cut es β + 1 := by simp [cut, h]
      simp only [hc,coefficients,List.getElem?_cons_succ,ih _ ht,value,List.map_cons,
        List.sum_cons, if_pos h, Quad.eval_plus]
      ring
    · have hl : ∀ z ∈ e::es, β ≤ z.atCap := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hx
        · exact le_of_not_gt h
        · exact (le_of_not_gt h).trans (hh _ hx)
      have hz := none_before (e::es) hl
      have he : ((e::es).map fun z => if z.atCap < β then z.delta.eval β else 0) = (e::es).map (fun _ => (0:ℝ)) := by
        apply List.map_congr_left
        intro z hz'
        simp [not_lt.mpr (hl _ hz')]
      simp [hz, coefficients, value, he]

structure Table where
  lower : ℝ
  cuts : Array ℝ
  polys : Array Quad

noncomputable def prepare (p : Profile) : Table :=
  ⟨p.lower,(p.events.map Event.atCap).toArray,(coefficients p.first p.events).toArray⟩

noncomputable def query (T : Table) (β : ℝ) : Option ℝ × ℕ :=
  if β < T.lower then (none,0) else
    let test := fun (i : ℕ) => decide ((T.cuts[i]?).getD 0 < β)
    let r := binary test (Nat.clog 2 (T.cuts.size+1)) 0 T.cuts.size
    (some (((T.polys[r.1]?).getD default).eval β),r.2)

theorem query_spec (p : Profile) (hs : p.events.Pairwise (fun x y => x.atCap ≤ y.atCap)) (β : ℝ) :
    (query (prepare p) β).1 = (if β < p.lower then none else some (value p.first p.events β)) ∧
    (query (prepare p) β).2 ≤ Nat.clog 2 (p.events.length+1) := by
  by_cases h : β < p.lower
  · simp [query,prepare,h]
  · let test := fun (i : ℕ) => decide ((((prepare p).cuts[i]?).getD 0) < β)
    have hn : (prepare p).cuts.size = p.events.length := by simp [prepare]
    have hp := Nat.le_pow_clog (b := 2) (by decide) (p.events.length+1)
    have hc : cut p.events β ≤ p.events.length := List.countP_le_length
    have hx := binary_spec test (Nat.clog 2 (p.events.length+1)) 0 p.events.length (cut p.events β)
      (by omega) (Nat.zero_le _) (by omega) (by
        intro i _ hi
        rw [Nat.zero_add] at hi
        simpa [test,prepare,List.getElem?_eq_getElem hi] using test_cut p.events hs β i hi)
    simp only [query, show (prepare p).lower = p.lower from rfl, if_neg h, hn]
    change some (((((prepare p).polys)[(binary test _ _ _).1]?).getD default).eval β) = some _ ∧ _
    rw [hx.1]
    exact ⟨congrArg some (by simpa [prepare] using coefficient_at_cut p.first p.events hs β),hx.2⟩

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Algorithm 5 for a preprocessed weighted squared-norm instance. A query
uses one domain comparison, at most `clog 2 S` indexed breakpoint probes,
and a constant number of real operations to evaluate the selected quadratic. -/
theorem squared_query (I : Instance S) (β : ℝ) :
    let r := query (prepare I.cachedProfile) β
    (match r.1 with | none => I.P β = ⊤ | some v => 0 ≤ v ∧ I.P β = ENNReal.ofReal v) ∧
    r.2 ≤ Nat.clog 2 (Fintype.card S) := by
  rw [I.cachedProfile_eq]
  obtain ⟨hS,hsize⟩ := I.encoded_correct _ I.domain_minimum
  have hs : I.eventProfile.events.Pairwise (fun x y => x.atCap ≤ y.atCap) := hS.ordered
  obtain ⟨hval,hcount⟩ := query_spec I.eventProfile hs β
  change (match (query (prepare I.eventProfile) β).1 with | none => _ | some v => _) ∧ _
  rw [hval]
  refine ⟨?_, hcount.trans (Nat.clog_mono_right 2 hsize)⟩
  split_ifs with h
  · exact I.infeasible _ I.domain_minimum _ h
  · exact hS.represents _ (le_of_not_gt h)

end RobustMDP.QuadraticLookup
