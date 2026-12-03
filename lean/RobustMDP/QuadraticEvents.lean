import RobustMDP.QuadraticProfile
import RobustMDP.ExactPolicy

/-! # Coefficient-event lists for the squared-norm specialization -/

namespace RobustMDP.QuadraticEvents

open RobustMDP.Exact RobustMDP.ExactPolicy RobustMDP.SquaredProjection
open RobustMDP.QuadraticProfile RobustMDP.SolutionPath RobustMDP.WaterLevel
open scoped BigOperators ENNReal NNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

structure Instance (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  q : ι → ℝ
  b : ι → ℝ
  hw : ∀ i, 0 < w i
  hq : ∀ i, 0 ≤ q i
  hn : (∑ i, q i) = 1

namespace Instance

variable (I : Instance ι)

noncomputable def D := dataOf I.w I.q I.b I.hw I.hq I.hn
noncomputable def nominal := payoff I.b I.q
noncomputable def deviation (p : ι → ℝ) := ENNReal.ofReal (cost I.w I.q p)
noncomputable def P (β : ℝ) := RobustMDP.Reduction.projection I.deviation I.b β
noncomputable def cap (x : ℝ) := payoffMass I.D.a I.D.b I.D.c x
  (level I.D.a I.D.b I.D.c I.D.a_pos I.D.ρ I.D.target_pos x) / 2

omit [Nonempty ι] [DecidableEq ι] in
theorem projection_value {β v : ℝ} (hv : IsValue I.w I.q I.b β v) :
    0 ≤ v ∧ I.P β = ENNReal.ofReal v := by
  have hpay (p : ι → ℝ) : RobustMDP.Reduction.rowPayoff I.b p = payoff I.b p :=
    Finset.sum_congr rfl (fun i _ => mul_comm ..)
  rcases hv with ⟨⟨p, hp, hs, hc, heq⟩, hopt⟩
  have hn : 0 ≤ cost I.w I.q p := Finset.sum_nonneg fun i _ => mul_nonneg (I.hw i).le (sq_nonneg _)
  refine ⟨heq ▸ hn, le_antisymm ?_ ?_⟩
  · have h := RobustMDP.Reduction.projection_le_cost (d := I.deviation) (b := I.b) (p := p) (θ := β)
      ⟨⟨hp, hs⟩, (hpay p).trans_le hc⟩
    simpa [P, deviation, heq] using h
  · apply le_sInf
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hopt r hr.1.1 hr.1.2 ((hpay r).symm.trans_le hr.2))

omit [DecidableEq ι] in
theorem cap_zero : I.cap 0 = I.nominal := by
  let D := I.D
  have he : level D.a D.b D.c D.a_pos D.ρ D.target_pos 0 = 0 :=
    (unique_level D.a D.b D.c D.a_pos D.ρ D.target_pos 0).unique
      (level_solves D.a D.b D.c D.a_pos D.ρ D.target_pos 0)
      (by simpa [mass, fun i => max_eq_left (D.c_nonneg i)] using D.normalized)
  change payoffMass D.a D.b D.c 0 _ / 2 = _
  rw [he]
  simp only [payoffMass, mul_zero, sub_zero, zero_add, fun i => max_eq_left (D.c_nonneg i)]
  change (∑ i, I.b i*((1/I.w i)*(2*I.w i*I.q i)))/2 = ∑ i, I.b i*I.q i
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by field_simp [(I.hw i).ne'])

noncomputable def poly (s : Finset ι) : Quad :=
  let V := variance I.D s
  let B := offset I.D s
  ⟨1/V, -B/V, constantCoeff I.D s + B^2/(4*V)⟩

omit [Nonempty ι] in
theorem poly_eval (s : Finset ι) (x : ℝ) : (I.poly s).eval x = quadratic I.D s x := by
  simp only [poly, Quad.eval, quadratic]
  ring

noncomputable def rightCap (s : Finset ι) :=
  (-(variance I.D s)*I.D.breakpoint s + offset I.D s)/2

theorem piece_interval (s : Finset ι) (u : ℝ) (hu : 0 ≤ u)
    (inv : Invariant I.D s (some u)) (hvar : 0 < variance I.D s) :
    let t := I.D.breakpoint s
    I.cap u ≤ I.cap t ∧ I.rightCap s = I.cap t ∧
    ∀ β ∈ Set.Icc (I.cap u) (I.cap t), 0 ≤ (I.poly s).eval β ∧ I.P β = ENNReal.ofReal ((I.poly s).eval β) := by
  let t := I.D.breakpoint s
  let z : Segment ι := ⟨s,t,some u⟩
  have hc : z.correct I.D := I.D.segment_correct s (some u) inv
  have ht0 : 0 ≤ t := I.D.break_nonneg s
  have ht : t ≤ u := by
    rcases ht0.eq_or_lt with he | he
    · exact he ▸ hu
    · exact (I.D.next_invariant s (some u) inv he).2.2 u rfl
  have segment (x : ℝ) (hlo : t ≤ x) (hhi : x ≤ u) : z.contains x :=
    ⟨hlo, fun _ hv => by cases hv; exact hhi⟩
  have hcap (x : ℝ) (hlo : t ≤ x) (hhi : x ≤ u) :
      I.cap x = (-(variance I.D s)*x+offset I.D s)/2 := by
    have hz := segment x hlo hhi
    unfold cap
    rw [(hc x hz).1, affine_payoff I.D z inv.nonempty hc x hz]
  have hup := hcap u ht le_rfl
  have hlo := hcap t le_rfl ht
  refine ⟨?_, hlo.symm, ?_⟩
  · nlinarith only [hup, hlo, mul_nonneg hvar.le (sub_nonneg.mpr ht)]
  · intro β hb
    let x := multiplier I.D s β
    have he : variance I.D s*x = offset I.D s-2*β := by
      dsimp [x, multiplier]
      field_simp [hvar.ne']
    have hx1 : t ≤ x := by
      apply (mul_le_mul_iff_right₀ hvar).mp
      nlinarith only [hb.2, hlo, he]
    have hx2 : x ≤ u := by
      apply (mul_le_mul_iff_right₀ hvar).mp
      nlinarith only [hb.1, hup, he]
    rw [poly_eval]
    exact I.projection_value (quadratic_value I.w I.q I.b I.hw I.hq I.hn z inv.nonempty hc β
      (Or.inr (ht0.trans hx1)) hvar (segment x hx1 hx2))

end Instance

def minus (p q : Quad) : Quad := ⟨p.a-q.a,p.b-q.b,p.c-q.c⟩

theorem eval_minus (p q : Quad) (x : ℝ) : (minus p q).eval x = p.eval x - q.eval x := by
  unfold minus Quad.eval
  ring

private theorem no_events_yet (p : Quad) (ev : List Event) (t : ℝ)
    (h : ∀ e ∈ ev, t ≤ e.atCap) : value p ev t = p.eval t := by
  unfold value
  have he : (ev.map fun e => if e.atCap < t then e.delta.eval t else 0) = ev.map (fun _ => (0:ℝ)) := by
    apply List.map_congr_left
    intro e he
    simp [not_lt.mpr (h e he)]
  simp [he]

/-- An exact finite profile on the suffix from the current cap to infinity. -/
structure Suffix (P : ℝ → ENNReal) (start : ℝ) (out : Quad × List Event) : Prop where
  future : ∀ e ∈ out.2, start ≤ e.atCap
  joins : ∀ e ∈ out.2, e.delta.eval e.atCap = 0
  represents : ∀ β, start ≤ β → 0 ≤ value out.1 out.2 β ∧ P β = ENNReal.ofReal (value out.1 out.2 β)
  ordered : out.2.Pairwise (fun x y => x.atCap ≤ y.atCap)

noncomputable def prepend (q : Quad) (cut : ℝ) (rest : Quad × List Event) : Quad × List Event :=
  (q, ⟨cut,minus rest.1 q⟩ :: rest.2)

private theorem prepend_spec (P : ℝ → ENNReal) (q : Quad) (l t : ℝ) (hlt : l ≤ t)
    (hq : ∀ β ∈ Set.Icc l t, 0 ≤ q.eval β ∧ P β = ENNReal.ofReal (q.eval β))
    (rest : Quad × List Event) (hr : Suffix P t rest) : Suffix P l (prepend q t rest) := by
  have he : q.eval t = rest.1.eval t := by
    have h₁ := hq t ⟨hlt,le_rfl⟩
    have h₂ := hr.represents t le_rfl
    rw [no_events_yet _ _ _ hr.future] at h₂
    exact (ENNReal.ofReal_eq_ofReal_iff h₁.1 h₂.1).mp (h₁.2.symm.trans h₂.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he'
    rcases List.mem_cons.mp he' with rfl | hm
    · exact hlt
    · exact hlt.trans (hr.future e hm)
  · intro e he'
    rcases List.mem_cons.mp he' with rfl | hm
    · simp [eval_minus, he]
    · exact hr.joins _ hm
  · intro β hβ
    by_cases h : t < β
    · have eqn : value (prepend q t rest).1 (prepend q t rest).2 β = value rest.1 rest.2 β := by
        simp [prepend, value, h, eval_minus]
        ring
      rw [eqn]
      exact hr.represents β h.le
    · have eqn : value (prepend q t rest).1 (prepend q t rest).2 β = q.eval β := by
        apply no_events_yet
        intro e he'
        rcases List.mem_cons.mp he' with rfl | hm
        · exact le_of_not_gt h
        · exact (le_of_not_gt h).trans (hr.future _ hm)
      rw [eqn]
      exact hq β ⟨hβ,le_of_not_gt h⟩
  · exact List.pairwise_cons.mpr ⟨hr.future,hr.ordered⟩

namespace Instance

variable (I : Instance ι)

noncomputable def zeros : Quad × List Event := (⟨0,0,0⟩,[])

omit [Nonempty ι] [DecidableEq ι] in
theorem zero_suffix : Suffix I.P I.nominal zeros := by
  refine ⟨by simp [zeros], by simp [zeros], ?_, by simp [zeros]⟩
  intro β hβ
  have h := I.projection_value (nominal_value I.w I.q I.b I.hw I.hq I.hn β hβ)
  simpa [zeros, value, Quad.eval] using h

/-- Encode each computed branch and its next coefficient change. The initial
constant-payoff ray is skipped, as in Algorithm 5. -/
noncomputable def encode : Nat → Finset ι → Quad × List Event
  | 0, s => prepend (I.poly s) (I.rightCap s) zeros
  | n+1, s =>
    if 0 < I.D.breakpoint s then
      prepend (I.poly s) (I.rightCap s) (encode n (I.D.after s))
    else prepend (I.poly s) (I.rightCap s) zeros

theorem encode_correct (n : ℕ) (s : Finset ι) (u : ℝ) (hu : 0 ≤ u)
    (inv : Invariant I.D s (some u)) (fuel : Fintype.card ι-s.card ≤ n)
    (diff : ∃ i ∈ s, ∃ j ∈ s, I.D.b i ≠ I.D.b j) : Suffix I.P (I.cap u) (I.encode n s) := by
  induction n generalizing s u with
  | zero =>
    have hz : I.D.breakpoint s = 0 := by
      apply le_antisymm _ (I.D.break_nonneg _)
      by_contra! h
      have hlt := Finset.card_lt_card (I.D.next_invariant s (some u) inv h).2.1
      have := Finset.card_le_univ (I.D.after s)
      omega
    obtain ⟨i, hi, j, hj, hne⟩ := diff
    obtain ⟨hlo, he, hlocal⟩ := I.piece_interval s u hu inv (variance_positive _ hi hj hne)
    rw [encode, he]
    apply prepend_spec _ _ _ _ hlo hlocal
    rw [hz, cap_zero]
    exact I.zero_suffix
  | succ n ih =>
    obtain ⟨i, hi, j, hj, hne⟩ := diff
    obtain ⟨hlo, he, hlocal⟩ := I.piece_interval s u hu inv (variance_positive _ hi hj hne)
    rw [encode]
    split_ifs with h
    · obtain ⟨inv', hlt, _⟩ := I.D.next_invariant s (some u) inv h
      have hf : Fintype.card ι - (I.D.after s).card ≤ n := by
        have := Finset.card_lt_card hlt
        omega
      have sub := (Finset.ssubset_iff_subset_ne.mp hlt).1
      rw [he]
      exact prepend_spec _ _ _ _ hlo hlocal _ (ih _ _ h.le inv' hf ⟨i,sub hi,j,sub hj,hne⟩)
    · rw [he]
      apply prepend_spec _ _ _ _ hlo hlocal
      rw [le_antisymm (le_of_not_gt h) (I.D.break_nonneg s), cap_zero]
      exact I.zero_suffix

omit [Nonempty ι] in
theorem encode_length (n : ℕ) (s : Finset ι) : (I.encode n s).2.length ≤ n+1 := by
  induction n generalizing s with
  | zero => simp [encode, prepend, zeros]
  | succ n ih =>
    simp only [encode]
    split_ifs
    · exact Nat.succ_le_succ (ih _)
    · simp [prepend, zeros]

noncomputable def encoded (j : ι) : Quad × List Event :=
  let s := I.D.initial j
  if 0 < I.D.breakpoint s then I.encode (Fintype.card ι-s.card-1) (I.D.after s) else zeros

theorem encoded_correct (j : ι) (hj : ∀ i, I.b j ≤ I.b i) :
    Suffix I.P (I.b j) (I.encoded j) ∧ (I.encoded j).2.length+1 ≤ Fintype.card ι := by
  let s := I.D.initial j
  let t := I.D.breakpoint s
  have hmin (i : ι) : I.D.b j ≤ I.D.b i := hj i
  have inv := I.D.initial_invariant j hmin
  have hcap : I.cap t = I.b j := by
    have h := at_minimum_segment I.D j hmin
    change payoffMass I.D.a I.D.b I.D.c t (level I.D.a I.D.b I.D.c I.D.a_pos I.D.ρ I.D.target_pos t) = I.b j*2 at h
    unfold cap
    rw [h]
    ring
  change Suffix I.P (I.b j) (if 0 < t then I.encode (Fintype.card ι-s.card-1) (I.D.after s) else zeros) ∧ _
  by_cases ht : 0 < t
  · obtain ⟨inv', hlt, _⟩ := I.D.next_invariant s none inv ht
    have hltc := Finset.card_lt_card hlt
    have hmax := Finset.card_le_univ (I.D.after s)
    have hpos : 0 < s.card := Finset.card_pos.mpr inv.nonempty
    have hf : Fintype.card ι - (I.D.after s).card ≤ Fintype.card ι - s.card - 1 := by omega
    obtain ⟨k, hk, hks⟩ := Finset.exists_of_ssubset hlt
    have hneq : I.D.b k ≠ I.D.b j := fun he => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have hjin : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have htrace := I.encode_correct _ _ _ ht.le inv' hf
      ⟨k,hk,j,(Finset.ssubset_iff_subset_ne.mp hlt).1 hjin,hneq⟩
    rw [if_pos ht, ← hcap]
    refine ⟨htrace, ?_⟩
    change (if 0 < t then I.encode (Fintype.card ι-s.card-1) (I.D.after s) else zeros).2.length+1 ≤ _
    rw [if_pos ht]
    have := I.encode_length (Fintype.card ι-s.card-1) (I.D.after s)
    omega
  · have he : t = 0 := le_antisymm (le_of_not_gt ht) (I.D.break_nonneg s)
    rw [he, cap_zero] at hcap
    rw [if_neg ht, ← hcap]
    refine ⟨I.zero_suffix, ?_⟩
    change (if 0 < t then I.encode (Fintype.card ι-s.card-1) (I.D.after s) else zeros).2.length+1 ≤ _
    rw [if_neg ht]
    exact Fintype.card_pos

noncomputable def domainMinimum := Classical.choose
  (Finset.univ.exists_min_image I.b (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty))

omit [DecidableEq ι] in
theorem domain_minimum (i : ι) : I.b I.domainMinimum ≤ I.b i :=
  (Classical.choose_spec (Finset.univ.exists_min_image I.b Finset.univ_nonempty)).2 i (Finset.mem_univ _)

noncomputable def eventProfile : Profile :=
  let j := I.domainMinimum
  let out := I.encoded j
  ⟨I.b j,out.1,out.2⟩

omit [Nonempty ι] [DecidableEq ι] in
theorem infeasible (j : ι) (hj : ∀ i, I.b j ≤ I.b i) (x : ℝ) (hx : x < I.b j) : I.P x = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨p,hp,rfl⟩
  have hle : I.b j ≤ RobustMDP.Reduction.rowPayoff I.b p := calc
    I.b j = ∑ i, p i*I.b j := by rw [← Finset.sum_mul,hp.1.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (hp.1.1 i)
  exact False.elim (hx.not_ge (hle.trans hp.2))

omit [Nonempty ι] [DecidableEq ι] in
theorem nominal_zero : I.deviation I.q = 0 := by simp [deviation, cost]

omit [Nonempty ι] [DecidableEq ι] in
theorem deviation_lsc : LowerSemicontinuousOn I.deviation (stdSimplex ℝ ι) := by
  apply ContinuousOn.lowerSemicontinuousOn
  apply Continuous.continuousOn
  apply ENNReal.continuous_ofReal.comp
  unfold cost
  fun_prop

omit [Nonempty ι] [DecidableEq ι] in
theorem deviation_convex : RobustMDP.Reduction.RowConvex I.deviation := by
  intro x hx y hy t u ht hu htu
  have nonneg (p : ι → ℝ) : 0 ≤ cost I.w I.q p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (I.hw i).le (sq_nonneg _)
  have h (i : ι) : (t*x i+u*y i-I.q i)^2 ≤ t*(x i-I.q i)^2 + u*(y i-I.q i)^2 := by
    have heq : t*(x i-I.q i)^2 + u*(y i-I.q i)^2 - (t*x i+u*y i-I.q i)^2 =
        t*u*(x i-y i)^2 := by
      linear_combination (-(t*(x i)^2 + u*(y i)^2) + (I.q i)^2) * htu
    have hn := mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x i-y i))
    linarith
  unfold deviation
  rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_add
    (mul_nonneg ht (nonneg x)) (mul_nonneg hu (nonneg y))]
  apply ENNReal.ofReal_le_ofReal
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change I.w i*(t*x i+u*y i-I.q i)^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left (h i) (I.hw i).le]

/-- Coordinates and pieces visited by the direct event-list encoder. Each
emitted quadratic needs four bounded-work sweeps of the states (coefficients,
root maximum, tie membership, and quadratic coefficients) and constant work
to form the coefficient change. The initial allowance covers finding and marking the minimum,
computing the nominal mean, and processing the first constant-payoff ray. -/
noncomputable def eventWork : Nat :=
  let n := Fintype.card ι
  8*n + (4*n+2)*I.eventProfile.events.length + 1

theorem event_work : I.eventWork ≤ 15*(Fintype.card ι)^2 := by
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hnn : n ≤ n^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  have hlen : I.eventProfile.events.length+1 ≤ n := (I.encoded_correct _ I.domain_minimum).2
  have hm := Nat.mul_le_mul_left (4*n+2) (show I.eventProfile.events.length ≤ n by omega)
  change 8*n+(4*n+2)*I.eventProfile.events.length+1 ≤ 15*n^2
  nlinarith only [hn, hnn, hm]

end Instance

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem event_representation (I : A → Instance ι) :
    Represents (fun a => (I a).deviation) (fun a => (I a).b) (fun a => (I a).eventProfile) := by
  intro a x
  let m := I a
  let j := m.domainMinimum
  have hs := (m.encoded_correct j m.domain_minimum).1
  refine ⟨m.infeasible j m.domain_minimum x, ?_⟩
  intro hx
  obtain ⟨hval, hproj⟩ := hs.represents x hx
  change RobustMDP.PolicyRecovery.signedCost (m.P x) = ↑(value (m.encoded j).1 (m.encoded j).2 x)
  simp [hproj, RobustMDP.PolicyRecovery.signedCost, ENNReal.toReal_ofReal hval]

/-- Corollary 3 for a fixed state. All action coefficient lists are computed
from the actual weights, nominal rows and payoffs. Both the scalar update and
the policy use those computed lists. -/
theorem squared_bellman (median : Median) (I : A → Instance ι) (k : NNReal) (hk : 0 < k) :
    let b := fun a => (I a).b
    let d := fun a => (I a).deviation
    let p := fun a => (I a).eventProfile
    let lower := fun a => (p a).lower
    let nominal := fun a => RobustMDP.Reduction.rowPayoff (b a) (I a).q
    let merged := merge (Finset.univ.toList.map (fun a => ((p a).first, (p a).events)))
    let out := solve median merged.1 merged.2 (k:ℝ) (lower (maxIndex lower)) (nominal (maxIndex nominal))
    let π := recoveredPolicy p out.1
    out.1 = RobustMDP.Reduction.bellmanValue b (RobustMDP.Reduction.ambiguity d k) ∧
    π ∈ stdSimplex ℝ A ∧ RobustMDP.Reduction.worstPayoff b (RobustMDP.Reduction.ambiguity d k) π = out.1 ∧
    out.2 ≤ 2*(Fintype.card A)*(Fintype.card ι) := by
  have result := exact_update median (fun a => (I a).deviation) (fun a => (I a).b) k hk
    (fun a => (I a).q) (fun a => ⟨(I a).hq,(I a).hn⟩) (fun a => (I a).nominal_zero)
    (fun a => (I a).deviation_lsc) (fun a => (I a).deviation_convex) _
    (event_representation I) (fun a => ((I a).encoded_correct _ (I a).domain_minimum).1.joins)
  obtain ⟨hv,hπ,ho,hc⟩ := result
  refine ⟨hv,hπ,ho,hc.trans ?_⟩
  have hn (a : A) : (I a).eventProfile.events.length ≤ Fintype.card ι :=
    (Nat.le_add_right _ 1).trans ((I a).encoded_correct _ (I a).domain_minimum).2
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hn a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  nlinarith only [h]

omit [Nonempty A] [DecidableEq A] in
/-- The all-state count combines the proved size and construction cost of the
actual event lists. The linear selection primitive and the constant number of
scans of the lists per pivot cost at most one fixed factor times the total
number of input events, as specified by the search work model. -/
theorem all_states_work (I : ι → A → Instance ι) (factor : Nat) :
    (∑ s, ((∑ a, (I s a).eventWork) +
      factor * ∑ a, ((I s a).eventProfile.events.length+1))) ≤
      (15+factor)*(Fintype.card A)*(Fintype.card ι)^3 := by
  let n := Fintype.card ι
  have hn : n ≤ n^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n (show 1 ≤ n from Fintype.card_pos)
  have hstate (s : ι) :
      ((∑ a, (I s a).eventWork) + factor*∑ a, ((I s a).eventProfile.events.length+1)) ≤
        Fintype.card A*((15+factor)*n^2) := by
    have he (a : A) : (I s a).eventProfile.events.length+1 ≤ n :=
      ((I s a).encoded_correct _ (I s a).domain_minimum).2
    calc
      _ ≤ (∑ _a : A, 15*n^2) + factor*(∑ _a : A, n^2) := by
        exact Nat.add_le_add (Finset.sum_le_sum fun a _ => (I s a).event_work)
          (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun a _ => (he a).trans hn)))
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ _s : ι, Fintype.card A*((15+factor)*n^2) := Finset.sum_le_sum fun s _ => hstate s
    _ = _ := by simp [n]; ring

end RobustMDP.QuadraticEvents
