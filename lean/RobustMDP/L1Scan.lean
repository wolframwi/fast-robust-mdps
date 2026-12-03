import RobustMDP.L1Roots

/-! # The linear scan of the one-norm dual (Observation 2)

The input is a sorted merge of the component roots and lower-envelope
breakpoints. Its geometric specification describes the supporting line and
the signs of the components between successive events. The executable updates
use four real accumulators and treat coincident roots and line changes one
at a time. Finite index sets appear only in the correctness proof.
-/

open Set
open scoped BigOperators

namespace RobustMDP.L1

variable {S : Type*} [Fintype S] [Nonempty S]

inductive Change (S : Type*) where
  | root (i : S)
  | line (j : S)

structure Event (S : Type*) where
  atValue : ℝ
  change : Change S

/-- The cache corresponds to the scalar variables in Algorithm 3. -/
structure ScanState where
  cap : ℝ
  value : ℝ
  lineSlope : ℝ
  mass : ℝ
  penaltySlope : ℝ

def ScanState.advance (b n : S → ℝ) (initialSlope : ℝ) (s : ScanState) (e : Event S) : ScanState :=
  let z := s.value + (initialSlope - s.penaltySlope) * (e.atValue - s.cap)
  match e.change with
  | .root i => ⟨e.atValue, z, s.lineSlope, s.mass+n i, s.penaltySlope + n i * (b i - s.lineSlope)⟩
  | .line j => ⟨e.atValue, z, b j, s.mass, s.penaltySlope - (b j - s.lineSlope)*s.mass⟩

/-- Returned state and the number of event visits. -/
noncomputable def scan (b n : S → ℝ) (initialSlope : ℝ) (s : ScanState) :
    List (Event S) → ScanState × ℕ
  | [] => (s, 0)
  | e :: es =>
    if s.cap < e.atValue ∧ initialSlope - s.penaltySlope ≤ 0 then (s, 1) else
      let result := scan b n initialSlope (s.advance b n initialSlope e) es
      (result.1, 1 + result.2)

omit [Fintype S] [Nonempty S] in
theorem scan_visits (b n : S → ℝ) (initialSlope : ℝ) (s : ScanState) (es : List (Event S)) :
    (scan b n initialSlope s es).2 ≤ es.length := by
  induction es generalizing s with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [scan]
    split_ifs <;> simp only [List.length_cons]
    · omega
    · have := ih (s.advance b n initialSlope e); omega

/-- Geometric data on a closed interval, including both endpoints. -/
def Supports (b σ : S → ℝ) (j : S) (I : Finset S) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, envelope b σ x = b j * x + σ j ∧
    (∀ i ∈ I, 0 ≤ component b σ i x) ∧ (∀ i ∉ I, component b σ i x ≤ 0)

/-- Conditions on the *input* to the scan. They record the geometry of the
merged event list without making any hypotheses about the objective values
or slope updates computed by the scan. -/
inductive OrderedEvents (b σ : S → ℝ) [DecidableEq S] :
    ℝ → S → Finset S → List (Event S) → Prop where
  | done {x j I} (tail : Supports b σ j I (Ici x)) (lowest : ∀ i, b j ≤ b i)
      (active : ∀ i, b j < b i → i ∈ I) : OrderedEvents b σ x j I []
  | root {x j I i r es} (ordered : x ≤ r) (before : Supports b σ j I (Icc x r))
      (fresh : i ∉ I) (after : OrderedEvents b σ r j (insert i I) es) :
      OrderedEvents b σ x j I (⟨r, .root i⟩ :: es)
  | line {x j I k r es} (slope_lt : b k < b j) (ordered : x ≤ r) (before : Supports b σ j I (Icc x r))
      (after : OrderedEvents b σ r k I es) :
      OrderedEvents b σ x j I (⟨r, .line k⟩ :: es)

/-- Each root event adds one new state to the active set. Each line event
strictly lowers the envelope slope, crossing at least one of the remaining
input slopes. This bounds the total number of events even with ties. -/
theorem orderedEvents_length [DecidableEq S] {b σ : S → ℝ} {x : ℝ} {j : S}
    {I : Finset S} {events : List (Event S)} (input : OrderedEvents b σ x j I events) :
    events.length + I.card ≤ Fintype.card S + (Finset.univ.filter (fun k => b k < b j)).card := by
  classical
  induction input with
  | done => simp only [List.length_nil,zero_add]; exact (Finset.card_le_univ _).trans (Nat.le_add_right ..)
  | @root x j I i r es ordered before fresh after ih =>
    rw [Finset.card_insert_of_notMem fresh] at ih
    rw [List.length_cons]
    omega
  | @line x j I k r es slope_lt ordered before after ih =>
    have hstrict : (Finset.univ.filter (fun i => b i < b k)) ⊂
        (Finset.univ.filter (fun i => b i < b j)) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.2 ?_
      · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          ((Finset.mem_filter.mp hi).2).trans slope_lt⟩
      · exact ⟨k, by simp [slope_lt], by simp⟩
    have hcard := Finset.card_lt_card hstrict
    rw [List.length_cons]
    omega

private theorem dual_difference (b σ n : S → ℝ) (β : ℝ) {j : S} {I : Finset S} {D : Set ℝ}
    (hs : Supports b σ j I D) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dual b σ n β y = dual b σ n β x +
      ((Reduction.rowPayoff b n - β) - ∑ i ∈ I, n i * (b i - b j)) * (y-x) := by
  classical
  have hsum (z : ℝ) (hz : z ∈ D) :
      (∑ i, n i * max (component b σ i z) 0) =
        ∑ i ∈ I, n i * (b i * z - (b j * z + σ j) - σ i) := by
    rw [← Finset.sum_subset (Finset.subset_univ I)
      (fun i _ hi => by rw [max_eq_right ((hs z hz).2.2 i hi), mul_zero])]
    apply Finset.sum_congr rfl
    intro i hi
    rw [max_eq_left ((hs z hz).2.1 i hi), component, (hs z hz).1]
  change _ - (∑ i, n i * max (component b σ i y) 0) =
    (_ - (∑ i, n i * max (component b σ i x) 0)) + _
  rw [hsum y hy, hsum x hx]
  have hparts :
      (∑ i ∈ I, n i * (b i * y - (b j * y + σ j) - σ i)) =
        (∑ i ∈ I, n i * (b i * x - (b j * x + σ j) - σ i)) +
          (∑ i ∈ I, n i * (b i - b j)) * (y-x) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hparts]
  ring

private theorem dual_concave (b σ n : S → ℝ) (β : ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hn : n ∈ stdSimplex ℝ S) : ConcaveOn ℝ univ (dual b σ n β) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t u ht hu htu
  obtain ⟨p, hp, hm⟩ := exists_lagrangian_minimizer b σ n β (t • x + u • y) hσ hn
  rw [← hm]
  simp only [smul_eq_mul]
  have hL := add_le_add (mul_le_mul_of_nonneg_left (dual_le_lagrangian b σ n β x hn hp) ht)
    (mul_le_mul_of_nonneg_left (dual_le_lagrangian b σ n β y hn hp) hu)
  unfold lagrangian at *
  nlinarith [congrArg (fun r : ℝ => r * cost σ n p) htu]

private theorem no_improvement {f : ℝ → ℝ} (hc : ConcaveOn ℝ univ f) {x r d : ℝ}
    (hx : x < r) (hd : d ≤ 0) (hpiece : ∀ y ∈ Icc x r, f y = f x + d*(y-x))
    {z : ℝ} (hz : x ≤ z) : f z ≤ f x := by
  by_cases hzr : z ≤ r
  · rw [hpiece z ⟨hz,hzr⟩]
    linarith [mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hz)]
  · have hr := hpiece r ⟨hx.le,le_rfl⟩
    have hzr' := lt_of_not_ge hzr
    have hmono := hc.slope_anti_adjacent (mem_univ x) (mem_univ z) hx hzr'
    have hs : (f r - f x) / (r-x) = d := (div_eq_iff (sub_ne_zero.mpr hx.ne')).2 (by linarith)
    rw [hs] at hmono
    have := (div_le_iff₀ (sub_pos.mpr hzr')).1 hmono
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hz)]

omit [Nonempty S] in
private theorem tail_slope (b n : S → ℝ) (hn : n ∈ stdSimplex ℝ S) (j : S) (I : Finset S)
    (hmin : ∀ i, b j ≤ b i) (hall : ∀ i, b j < b i → i ∈ I) :
    Reduction.rowPayoff b n - ∑ i ∈ I, n i * (b i - b j) = b j := by
  classical
  have hzero (i) (_ : i ∈ Finset.univ) (hi : i ∉ I) : n i * (b i - b j) = 0 := by
    have he := le_antisymm (le_of_not_gt (fun h => hi (hall _ h))) (hmin i)
    simp [he]
  rw [Finset.sum_subset (Finset.subset_univ I) hzero]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn.2, one_mul, Reduction.rowPayoff]
  ring

private def Cache (b n : S → ℝ) (j : S) (I : Finset S) (s : ScanState) : Prop :=
  s.lineSlope = b j ∧ s.mass = ∑ i ∈ I, n i ∧ s.penaltySlope = ∑ i ∈ I, n i*(b i-b j)

private theorem input_induction (b σ n : S → ℝ) (β : ℝ) [DecidableEq S]
    (hσ : ∀ i, 0 ≤ σ i) (hn : n ∈ stdSimplex ℝ S)
    (hfeas : ∃ q ∈ stdSimplex ℝ S, Reduction.rowPayoff b q ≤ β)
    {x : ℝ} {j : S} {I : Finset S} {events : List (Event S)}
    (input : OrderedEvents b σ x j I events)
    (s : ScanState) (hc : Cache b n j I s) (hx : s.cap = x) (hv : s.value = dual b σ n β x)
    (hxn : 0 ≤ x) (past : ∀ z ∈ Icc 0 x, dual b σ n β z ≤ dual b σ n β x) :
    let out := (scan b n (Reduction.rowPayoff b n - β) s events).1
    0 ≤ out.cap ∧ out.value = dual b σ n β out.cap ∧ ∀ z, 0 ≤ z → dual b σ n β z ≤ out.value := by
  let f := dual b σ n β
  let v := Reduction.rowPayoff b n - β
  have convexity := dual_concave b σ n β hσ hn
  induction input generalizing s with
  | @done x j I tail lowest active =>
    change 0 ≤ s.cap ∧ s.value = f s.cap ∧ ∀ z, 0 ≤ z → f z ≤ s.value
    rw [hx,hv]
    refine ⟨hxn, rfl, ?_⟩
    intro z hz
    by_cases hzx : z ≤ x
    · exact past z ⟨hz,hzx⟩
    · have hpiece := dual_difference b σ n β tail (x := x) (y := z) (show x ∈ Ici x from le_refl x) (le_of_not_ge hzx)
      have ht := tail_slope b n hn j I lowest active
      obtain ⟨q, hq, hβ⟩ := hfeas
      have hjβ : b j ≤ β := by
        calc
          _ = ∑ i, q i * b j := by rw [← Finset.sum_mul, hq.2, one_mul]
          _ ≤ Reduction.rowPayoff b q := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lowest i) (hq.1 i)
          _ ≤ _ := hβ
      change dual b σ n β z ≤ _
      have hs : Reduction.rowPayoff b n - β - ∑ i ∈ I, n i * (b i - b j) ≤ 0 := by linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr (le_of_not_ge hzx))]
  | @root x j I i r es ordered before fresh after ih
  | @line x j I i r es slope_lt ordered before after ih =>
    all_goals
      let d := v - s.penaltySlope
      have hpiece (y : ℝ) (hy : y ∈ Icc x r) : f y = f x + d*(y-x) := by
        simpa only [f, d, v, hc.2.2] using dual_difference b σ n β before ⟨le_rfl,ordered⟩ hy
      rw [scan]
      split
      · rename_i hstop
        refine ⟨hx ▸ hxn, by simpa only [hx] using hv, ?_⟩
        intro z hz
        rw [hv]
        by_cases hzx : z ≤ x
        · exact past z ⟨hz,hzx⟩
        · exact no_improvement convexity (hx ▸ hstop.1) hstop.2 hpiece (le_of_not_ge hzx)
      · rename_i hgo
        have hnext : s.value + d*(r - s.cap) = f r := by rw [hx,hv,hpiece r ⟨ordered,le_rfl⟩]
        have gain (z : ℝ) (hz : z ∈ Icc x r) : f z ≤ f r := by
          by_cases heq : x = r
          · have hz' : z = r := le_antisymm hz.2 (heq ▸ hz.1)
            rw [hz']
          · have hpos : 0 < d := lt_of_not_ge (fun hd => hgo ⟨hx ▸ (lt_of_le_of_ne ordered heq), hd⟩)
            rw [hpiece z hz, hpiece r ⟨ordered,le_rfl⟩]
            nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hz.2)]
        have hp' (z : ℝ) (hz : z ∈ Icc 0 r) : f z ≤ f r := by
          rcases le_total z x with h | h
          · exact (past z ⟨hz.1,h⟩).trans (gain x ⟨le_rfl,ordered⟩)
          · exact gain z ⟨h,hz.2⟩
        apply ih _ _ rfl hnext (hxn.trans ordered) hp'
        first
          | exact ⟨hc.1, by simp [ScanState.advance, Finset.sum_insert fresh, hc.2.1, add_comm],
                by simp [ScanState.advance, Finset.sum_insert fresh, hc.1, hc.2.2, add_comm]⟩
          | refine ⟨rfl,hc.2.1,?_⟩
            change s.penaltySlope - (b i - s.lineSlope)*s.mass = _
            rw [hc.1, hc.2.1, hc.2.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring

/-- Observation 2, given the sorted roots and supporting lines that Algorithm 3
takes as input. The returned multiplier is feasible and globally optimal and
the value in the cache is its actual objective value. -/
theorem scan_optimal [DecidableEq S] (b σ n : S → ℝ) (β : ℝ) (j : S) (events : List (Event S))
    (hσ : ∀ i, 0 < σ i) (hn : n ∈ stdSimplex ℝ S)
    (hfeas : ∃ q ∈ stdSimplex ℝ S, Reduction.rowPayoff b q ≤ β)
    (input : OrderedEvents b σ 0 j ∅ events) :
    let out := scan b n (Reduction.rowPayoff b n - β) ⟨0,0,b j,0,0⟩ events
    0 ≤ out.1.cap ∧ out.1.value = dual b σ n β out.1.cap ∧
      (∀ z, 0 ≤ z → dual b σ n β z ≤ out.1.value) ∧ out.2 ≤ events.length := by
  have hzero : dual b σ n β 0 = 0 := by
    obtain ⟨k, hk, _⟩ := envelope_min b σ 0
    have hneg (i) : b i * 0 - envelope b σ 0 - σ i ≤ 0 := by
      simp only [mul_zero,zero_add] at hk ⊢
      linarith [hσ k,hσ i]
    unfold dual
    simp only [fun i => max_eq_right (hneg i)]
    simp
  obtain ⟨ha,hv,hm⟩ := input_induction b σ n β (fun i => (hσ i).le) hn hfeas input
    ⟨0,0,b j,0,0⟩ (by simp [Cache]) rfl hzero.symm le_rfl
    (fun z hz => by have : z = 0 := le_antisymm hz.2 hz.1; rw [this])
  exact ⟨ha,hv,hm,scan_visits _ _ _ _ _⟩

/-- Explicit linear work bound for the full scan, in the paper's unit-cost
real-arithmetic model. Each visit reads one event and performs a bounded
number of scalar arithmetic operations and comparisons. -/
theorem scan_linear [DecidableEq S] (b σ n : S → ℝ) (β : ℝ) (j : S) (events : List (Event S))
    (input : OrderedEvents b σ 0 j ∅ events) :
    (scan b n (Reduction.rowPayoff b n - β) ⟨0,0,b j,0,0⟩ events).2 ≤ 2 * Fintype.card S := by
  have hl := orderedEvents_length input
  have hc := Finset.card_le_univ (Finset.univ.filter (fun k => b k < b j))
  have hw := scan_visits b n (Reduction.rowPayoff b n - β) ⟨0,0,b j,0,0⟩ events
  omega

end RobustMDP.L1
