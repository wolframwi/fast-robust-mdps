import RobustMDP.InexactSearch

/-! The strict payoff slack at every inner projection requested by the outer
bisection. Taking the ceiling for the actual initial width implements the
width termination test in Appendix A, including a bracket short enough to
stop before the first query. -/

namespace RobustMDP.Inexact

noncomputable def queries (test : ℝ → Decision) (l u : ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 =>
    let m := (l+u)/2
    m :: match test m with
      | .close => []
      | .below => queries test m u n
      | .above => queries test l m n

theorem queries_count (test : ℝ → Decision) (n : ℕ) (l u : ℝ) :
    (queries test l u n).length = (search test l u n).2 := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    cases h : test ((l+u)/2) <;> simp [queries, search, h, ih]

theorem query_offset (test : ℝ → Decision) (n : ℕ) (l u : ℝ) (hl : l ≤ u)
    {t : ℝ} (ht : t ∈ queries test l u n) :
    l + (u-l)/2^n ≤ t := by
  induction n generalizing l u with
  | zero => simp [queries] at ht
  | succ n ih =>
    let m := (l+u)/2
    have hm : l ≤ m ∧ m ≤ u := by dsimp [m]; constructor <;> linarith
    have half : (m-l)/2^n = (u-l)/2^(n+1) := by dsimp [m]; rw [pow_succ]; ring
    have half' : (u-m)/2^n = (u-l)/2^(n+1) := by dsimp [m]; rw [pow_succ]; ring
    change t ∈ m :: _ at ht
    rcases List.mem_cons.mp ht with he | hrest
    · rw [he, ←half]
      have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have hh := div_le_self (sub_nonneg.2 hm.1) hp
      linarith
    · cases h : test m with
      | close => simp only [←show m = (l+u)/2 from rfl, h, List.not_mem_nil] at hrest
      | below =>
        have hq : t ∈ queries test m u n := by simpa only [←show m = (l+u)/2 from rfl, h] using hrest
        have hle := ih m u hm.2 hq
        rw [half'] at hle
        linarith [hm.1]
      | above =>
        have hq : t ∈ queries test l m n := by simpa only [←show m = (l+u)/2 from rfl, h] using hrest
        rw [←half]
        exact ih l m hm.1 hq

/-- Theorems 6 and 7 may use ω = ε/2 whenever the global lower endpoint
dominates the corresponding action's minimum payoff. For KL this is its
minimum on positive nominal support. -/
theorem projection_query_slack (test : ℝ → Decision) (l u ε : ℝ)
    (hl : l ≤ u) (hε : 0 < ε) (base : ℝ) (hb : base ≤ l) {t : ℝ}
    (ht : t ∈ queries test l u (Bisection.steps (u-l) ε)) : ε / 2 < t - base := by
  cases he : Bisection.steps (u-l) ε with
  | zero => simp [he, queries] at ht
  | succ n =>
    have hpos : 0 < u-l := by
      rcases hl.eq_or_lt with h | h
      · simp [h, Bisection.steps, Real.logb] at he
      · exact sub_pos.mpr h
    have hmin := Bisection.steps_minimal hpos hε n (by omega)
    rw [he] at ht
    have hq := query_offset test (n+1) l u hl ht
    rw [pow_succ, div_mul_eq_div_div] at hq
    linarith

/-- Search depends only on decisions at caps visited on its actual path. -/
theorem search_congr_on_queries (f g : ℝ → Decision) (n : ℕ) (l u : ℝ)
    (h : ∀ t ∈ queries f l u n, f t = g t) : search f l u n = search g l u n := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    let m := (l+u)/2
    have hm := h m (List.mem_cons_self ..)
    cases he : f m with
    | close => simp [search, ← show m = (l+u)/2 from rfl, ←hm,he]
    | below =>
      have hr := ih m u (fun t ht => h t (List.mem_cons_of_mem _
        (by simpa only [← show m = (l+u)/2 from rfl, he] using ht)))
      simp [search, ← show m = (l+u)/2 from rfl, ←hm,he,hr]
    | above =>
      have hr := ih l m (fun t ht => h t (List.mem_cons_of_mem _
        (by simpa only [← show m = (l+u)/2 from rfl, he] using ht)))
      simp [search, ← show m = (l+u)/2 from rfl, ←hm,he,hr]

open scoped ENNReal NNReal BigOperators
open RobustMDP.Reduction

/-- A mathematical extension outside the queried region. It appears only in
this proof of localization, and is never inspected by the actual search. -/
private noncomputable def exactReport (P : ℝ≥0∞) : Option (ℝ × ℝ) :=
  if P = ⊤ then none else some (P.toReal,P.toReal)

private theorem exactReport_bounds (P : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ) : Bounds P δ (exactReport P) := by
  by_cases h : P = ⊤
  · simp [exactReport,h,Bounds]
  · simp only [exactReport, if_neg h, Bounds]
    exact ⟨P.toReal, ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal h).symm, le_rfl,le_rfl,by simpa using hδ⟩

variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]

/-- Value accuracy and oracle count only require interval accuracy above
`L+ε/2`, where the rounded outer bisection actually queries. -/
theorem bellman_search_local (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hc : ∀ a, RowConvex (d a)) (k : ℝ≥0) (hk : 0 < k) {R ε L : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hb₀ : ∀ a s, 0 ≤ b a s) (hbR : ∀ a s, b a s ≤ R)
    (hL0 : 0 ≤ L) (hLR : L ≤ R) (hL : L ≤ bellmanValue b (ambiguity d k))
    (oracle : A → ℝ → Option (ℝ × ℝ))
    (ho : ∀ a t, ε/2 < t-L → Bounds (projection (d a) (b a) t)
      (ε * k / ((Fintype.card A : ℝ) * (2*R + ε))) (oracle a t)) :
    let test := fun t => decideCap k (combine (fun a => oracle a t))
    let n := Bisection.steps (R-L) ε
    |(search test L R n).1 - bellmanValue b (ambiguity d k)| ≤ ε ∧
      (search test L R n).2 * Fintype.card A ≤ Bisection.steps R ε * Fintype.card A := by
  let ext := fun a t => if ε/2 < t-L then oracle a t else exactReport (projection (d a) (b a) t)
  let f := fun t => decideCap k (combine (fun a => oracle a t))
  let g := fun t => decideCap k (combine (fun a => ext a t))
  have he (a : A) (t : ℝ) : Bounds (projection (d a) (b a) t)
      (ε*k/((Fintype.card A : ℝ)*(2*R+ε))) (ext a t) := by
    by_cases h : ε/2 < t-L
    · simpa [ext,h] using ho a t h
    · simp only [ext,if_neg h]
      exact exactReport_bounds _ (by positivity)
  have hs := search_congr_on_queries f g (Bisection.steps (R-L) ε) L R (by
    intro t ht
    have ht' := projection_query_slack f L R ε hLR hε L le_rfl ht
    simp [f,g,ext,ht'])
  have hg := bellman_search d b nom hn hz hl hc k hk hε hR hb₀ hbR hL0 hL ext he
  change |(search f L R _).1 - _| ≤ ε ∧ (search f L R _).2*_ ≤ _
  rw [hs]
  exact hg

end RobustMDP.Inexact
