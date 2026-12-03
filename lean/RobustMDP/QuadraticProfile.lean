import RobustMDP.SolutionPath
import RobustMDP.SquaredProjection
import RobustMDP.Reduction

/-!
# Algorithms 4 and 5 and the quadratic pieces of the projection profile
-/

namespace RobustMDP.QuadraticProfile

open scoped BigOperators
open RobustMDP.SolutionPath RobustMDP.WaterLevel RobustMDP.SquaredProjection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- The coefficients used by the second equation (Section 4.2). The manuscript's
A is minus `variance`. -/
noncomputable def variance (D : Data ι) (s : Finset ι) :=
  ∑ i ∈ s, D.a i*(D.b i-D.slope s)^2

noncomputable def offset (D : Data ι) (s : Finset ι) :=
  ∑ i ∈ s, D.b i*(D.a i*(D.intercept s+D.c i))

noncomputable def constantCoeff (D : Data ι) (s : Finset ι) :=
  ((∑ i ∈ Finset.univ \ s, D.a i*(D.c i)^2) + D.intercept s^2 * ∑ i ∈ s, D.a i)/4

noncomputable def quadratic (D : Data ι) (s : Finset ι) (β : ℝ) :=
  constantCoeff D s + (2*β-offset D s)^2/(4*variance D s)

omit [Nonempty ι] [DecidableEq ι] in
/-- Every positive active weight contributes to the weighted variance. -/
theorem variance_positive (D : Data ι) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : D.b i ≠ D.b j) : 0 < variance D s := by
  apply Finset.sum_pos' (fun k _ => mul_nonneg (D.a_pos k).le (sq_nonneg _))
  by_cases h : D.b i = D.slope s
  · exact ⟨j, hj, mul_pos (D.a_pos j) (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun hj => hne (h.trans hj.symm))))⟩
  · exact ⟨i, hi, mul_pos (D.a_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))⟩

omit [Nonempty ι] [DecidableEq ι] in
theorem weighted_center (D : Data ι) {s : Finset ι} (hs : s.Nonempty) :
    ∑ i ∈ s, D.a i*(D.slope s-D.b i) = 0 := by
  have hp : 0 < ∑ i ∈ s, D.a i := Finset.sum_pos (fun i _ => D.a_pos i) hs
  have h := (div_mul_cancel₀ (∑ i ∈ s, D.a i*D.b i) hp.ne')
  calc
    _ = (D.slope s)*(∑ i ∈ s, D.a i) - ∑ i ∈ s, D.a i*D.b i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = 0 := by simp [Data.slope, h]

omit [DecidableEq ι] in
theorem affine_payoff (D : Data ι) (z : Segment ι) (hs : z.active.Nonempty)
    (hz : z.correct D) (x : ℝ) (hx : z.contains x) :
    payoffMass D.a D.b D.c x (D.height z.active x) =
      -(variance D z.active)*x + offset D z.active := by
  obtain ⟨_, hin, hout⟩ := hz x hx
  let s := z.active
  unfold Data.residual at hin hout
  have hmean := weighted_center D hs
  have hv := active_slope_eq_neg_variance D.a D.b s (D.slope s) hmean
  calc
    _ = ∑ i ∈ s, D.b i*(D.a i*(D.height s x-D.b i*x+D.c i)) := by
      unfold payoffMass
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi =>
        show D.b i*(D.a i*max (D.height s x-D.b i*x+D.c i) 0) = 0 by
          rw [max_eq_right (hout i hi), mul_zero, mul_zero])]
      exact Finset.sum_congr rfl (fun i hi => by rw [max_eq_left (hin i hi)])
    _ = (∑ i ∈ s, D.a i*D.b i*(D.slope s-D.b i))*x + offset D s := by
      unfold offset
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by unfold Data.height; ring)
    _ = _ := by rw [hv]; rfl

/-- Conversion of the squared positive weights and nominal probability row
to Algorithm 4's data. -/
noncomputable def dataOf (w q b : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hq : ∀ i, 0 ≤ q i) (hn : (∑ i, q i) = 1) : Data ι where
  a i := 1/w i
  b := b
  c i := 2*w i*q i
  ρ := 2
  a_pos i := one_div_pos.mpr (hw i)
  c_nonneg i := mul_nonneg (mul_nonneg (by norm_num) (hw i).le) (hq i)
  target_pos := by norm_num
  normalized := by
    have h (i) : (1/w i)*(2*w i*q i) = 2*q i := by field_simp [(hw i).ne']
    simp_rw [h]
    rw [← Finset.mul_sum, hn, mul_one]

/-- Reconstructing a transition row on the affine piece for an interval. -/
noncomputable def recovered (D : Data ι) (s : Finset ι) (x : ℝ) (i : ι) :=
  D.a i * max (D.residual s i x) 0 / 2

omit [Nonempty ι] [DecidableEq ι] in
theorem recovered_row (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i)
    (hn : (∑ i, q i) = 1) (s : Finset ι) (x : ℝ) :
    let D := dataOf w q b hw hq hn
    recovered D s x = row w q b x (D.height s x) := by
  let D := dataOf w q b hw hq hn
  funext i
  change (1/w i)*max (D.height s x-b i*x+2*w i*q i) 0/2 =
    max (2*w i*q i-(b i*x-D.height s x)) 0/(2*w i)
  rw [show D.height s x-b i*x+2*w i*q i = 2*w i*q i-(b i*x-D.height s x) by ring]
  ring

/-- The primal quadratic objective equals C + variance * α² / 4. -/
theorem objective_on_segment (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i)
    (hn : (∑ i, q i) = 1) (z : Segment ι) (hs : z.active.Nonempty)
    (hz : z.correct (dataOf w q b hw hq hn)) (x : ℝ) (hx : z.contains x) :
    let D := dataOf w q b hw hq hn
    cost w q (recovered D z.active x) = constantCoeff D z.active + variance D z.active*x^2/4 := by
  let D := dataOf w q b hw hq hn
  let s := z.active
  let m := D.slope s
  let v := D.intercept s
  obtain ⟨_, hin, hout⟩ := hz x hx
  have hactive (i : ι) (hi : i ∈ s) :
      w i*(recovered D s x i-q i)^2 = D.a i*((m-D.b i)*x+v)^2/4 := by
    unfold recovered
    rw [max_eq_left (hin i hi)]
    change w i*((1/w i)*(m*x+v-b i*x+2*w i*q i)/2-q i)^2 = (1/w i)*((m-b i)*x+v)^2/4
    field_simp [(hw i).ne']; ring
  have hinactive (i : ι) (hi : i ∉ s) :
      w i*(recovered D s x i-q i)^2 = D.a i*D.c i^2/4 := by
    unfold recovered
    rw [max_eq_right (hout i hi), mul_zero, zero_div]
    change w i*(0-q i)^2 = (1/w i)*(2*w i*q i)^2/4
    field_simp [(hw i).ne']; ring
  have hcenter : (∑ i ∈ s, D.a i*(m-D.b i)) = 0 := weighted_center D hs
  have hexpand : (∑ i ∈ s, D.a i*((m-D.b i)*x+v)^2) =
      variance D s*x^2 + 2*x*v*(∑ i ∈ s, D.a i*(m-D.b i)) + v^2*∑ i ∈ s, D.a i := by
    unfold variance
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp only [m]; ring)
  change (∑ i, w i*(recovered D s x i-q i)^2) = _
  rw [← Finset.sum_sdiff (Finset.subset_univ s) (f := fun i => w i*(recovered D s x i-q i)^2)]
  rw [Finset.sum_congr rfl (fun i hi => hinactive i (Finset.mem_sdiff.mp hi).2),
    Finset.sum_congr rfl (fun i hi => hactive i hi), ← Finset.sum_div, ← Finset.sum_div, hexpand, hcenter]
  unfold constantCoeff
  change _ = ((∑ i ∈ Finset.univ \ s, D.a i*D.c i^2) + v^2*∑ i ∈ s, D.a i)/4 + variance D s*x^2/4
  ring

/-- Inverting the affine payoff with known positive variance. -/
noncomputable def multiplier (D : Data ι) (s : Finset ι) (β : ℝ) :=
  (offset D s-2*β)/variance D s

theorem quadratic_value (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i)
    (hn : (∑ i, q i) = 1) (z : Segment ι) (hs : z.active.Nonempty)
    (hz : z.correct (dataOf w q b hw hq hn)) (β : ℝ)
    (hβ : β < payoff b q ∨ 0 ≤ multiplier (dataOf w q b hw hq hn) z.active β)
    (hv : 0 < variance (dataOf w q b hw hq hn) z.active)
    (hx : z.contains (multiplier (dataOf w q b hw hq hn) z.active β)) :
    IsValue w q b β (quadratic (dataOf w q b hw hq hn) z.active β) := by
  let D := dataOf w q b hw hq hn
  let s := z.active
  let x := multiplier D s β
  let y := D.height s x
  have hx' : variance D s*x = offset D s-2*β := by
    change variance D s*((offset D s-2*β)/variance D s) = _
    have hv' : variance D s ≠ 0 := hv.ne'
    field_simp [hv']
  have h1 : mass D.a b D.c x y = 2 := by
    have he := (hz x hx).1
    change level D.a D.b D.c D.a_pos D.ρ D.target_pos x = y at he
    change mass D.a D.b D.c x y = D.ρ
    rw [← he]
    exact level_solves D.a D.b D.c D.a_pos D.ρ D.target_pos x
  have h2 : payoffMass D.a b D.c x y = 2*β := by
    change payoffMass D.a D.b D.c x (D.height s x) = _
    rw [affine_payoff D z hs hz x hx]
    linarith only [hx']
  obtain ⟨hr1, hr2⟩ := rescale w q b x y
  have hp1 : (∑ i, row w q b x y i) = 1 := by
    change _ = 2*(∑ i, row w q b x y i) at hr1
    change mass (fun i => 1/w i) b (fun i => 2*w i*q i) x y = 2 at h1
    linarith only [hr1, h1]
  have hp2 : payoff b (row w q b x y) = β := by
    change payoffMass (fun i => 1/w i) b (fun i => 2*w i*q i) x y = 2*β at h2
    linarith only [hr2, h2]
  have hv' : 0 < variance D s := hv
  have hcost : cost w q (row w q b x y) = quadratic D s β := by
    rw [← recovered_row w q b hw hq hn s x, objective_on_segment w q b hw hq hn z hs hz x hx]
    change constantCoeff D s + variance D s*((offset D s-2*β)/variance D s)^2/4 = _
    unfold quadratic
    field_simp [hv'.ne']; ring
  rw [← hcost, candidate_attains w q b hw β x y hp1 hp2]
  exact hβ.elim (fun hb => value_of_parameters w q b hw hq hn β x y hb hp1 hp2)
    (fun hx => value_of_nonnegative_parameters w q b hw β x y hx hp1 hp2)

/-- A segment with positive variance represents an interval of caps. Both
endpoints of a multiplier segment may be used. -/
noncomputable def capDomain (D : Data ι) (z : Segment ι) (bmin nominal : ℝ) : Set ℝ :=
  {β | bmin ≤ β ∧ β < nominal ∧ z.contains (multiplier D z.active β)}

omit [Nonempty ι] [DecidableEq ι] in
theorem capDomain_convex (D : Data ι) (z : Segment ι) (bmin nominal : ℝ) :
    Convex ℝ (capDomain D z bmin nominal) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  have havg (a b lo : ℝ) (ha : lo ≤ a) (hb : lo ≤ b) : lo ≤ u*a+v*b := by
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr ha), mul_nonneg hv (sub_nonneg.mpr hb),
      congrArg (fun t : ℝ => t*lo) huv]
  have hupper (a b hi : ℝ) (ha : a ≤ hi) (hb : b ≤ hi) : u*a+v*b ≤ hi := by
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr ha), mul_nonneg hv (sub_nonneg.mpr hb),
      congrArg (fun t : ℝ => t*hi) huv]
  change bmin ≤ u*x+v*y ∧ u*x+v*y < nominal ∧ z.contains (multiplier D z.active (u*x+v*y))
  have haff : multiplier D z.active (u*x+v*y) =
      u*multiplier D z.active x + v*multiplier D z.active y := by
    unfold multiplier
    linear_combination -(offset D z.active / variance D z.active) * huv
  rw [haff]
  refine ⟨havg _ _ _ hx1 hy1, ?_, havg _ _ _ hx3 hy3, fun t ht => hupper _ _ t (hx4 t ht) (hy4 t ht)⟩
  exact (hupper x y (max x y) (le_max_left ..) (le_max_right ..)).trans_lt (max_lt hx2 hy2)

/-- A real quadratic formula stored with its interval of validity. -/
structure Piece where
  domain : Set ℝ
  constantTerm : ℝ
  offsetTerm : ℝ
  varianceTerm : ℝ

noncomputable def Piece.value (p : Piece) (β : ℝ) :=
  p.constantTerm + (2*β-p.offsetTerm)^2/(4*p.varianceTerm)

theorem Piece.polynomial (p : Piece) :
    ∃ q₂ q₁ q₀ : ℝ, ∀ β, p.value β = q₂*β^2+q₁*β+q₀ := by
  refine ⟨1/p.varianceTerm, -p.offsetTerm/p.varianceTerm,
    p.constantTerm+p.offsetTerm^2/(4*p.varianceTerm), ?_⟩
  intro β
  unfold value
  ring

noncomputable def branchPiece (D : Data ι) (z : Segment ι) (bmin nominal : ℝ) : Piece :=
  ⟨capDomain D z bmin nominal, constantCoeff D z.active, offset D z.active, variance D z.active⟩

def zeroPiece (nominal : ℝ) : Piece := ⟨Set.Ici nominal, 0, 0, 0⟩

theorem at_minimum_segment (D : Data ι) (j : ι) (hj : ∀ i, D.b j ≤ D.b i) :
    let s := D.initial j
    let t := D.breakpoint s
    let g := level D.a D.b D.c D.a_pos D.ρ D.target_pos
    payoffMass D.a D.b D.c t (g t) = D.b j*D.ρ := by
  let s := D.initial j
  let t := D.breakpoint s
  let g := level D.a D.b D.c D.a_pos D.ρ D.target_pos
  have hseg := D.segment_correct s none (D.initial_invariant j hj)
  obtain ⟨heq, _, hout⟩ := hseg t ⟨le_rfl, fun _ h => nomatch h⟩
  change payoffMass D.a D.b D.c t (g t) = D.b j*D.ρ
  rw [← level_solves D.a D.b D.c D.a_pos D.ρ D.target_pos t]
  unfold payoffMass mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · have he : D.b i = D.b j := (Finset.mem_filter.mp hi).2
    rw [he]
  · change D.b i*(D.a i*max (g t-D.b i*t+D.c i) 0) = D.b j*(D.a i*max (g t-D.b i*t+D.c i) 0)
    have ht : g t-D.b i*t+D.c i ≤ 0 := by rw [show g t = D.height s t from heq]; exact hout i hi
    rw [max_eq_right ht, mul_zero, mul_zero, mul_zero]

/-- All caps between the minimum and nominal payoffs, including the minimum
itself, have a multiplier at or below the first breakpoint. -/
theorem exists_before_first (D : Data ι) (j : ι) (hj : ∀ i, D.b j ≤ D.b i)
    (target : ℝ) (hlo : D.b j*D.ρ ≤ target)
    (hhi : target < ∑ i, D.b i*(D.a i*D.c i)) :
    let t := D.breakpoint (D.initial j)
    let g := level D.a D.b D.c D.a_pos D.ρ D.target_pos
    0 < t ∧ ∃ x, x ∈ Set.Icc 0 t ∧ payoffMass D.a D.b D.c x (g x) = target := by
  let t := D.breakpoint (D.initial j)
  let g := level D.a D.b D.c D.a_pos D.ρ D.target_pos
  let F := fun x => payoffMass D.a D.b D.c x (g x)
  have hzero : g 0 = 0 := (unique_level D.a D.b D.c D.a_pos D.ρ D.target_pos 0).unique
    (level_solves D.a D.b D.c D.a_pos D.ρ D.target_pos 0)
    (by simpa [mass, fun i => max_eq_left (D.c_nonneg i)] using D.normalized)
  have hF0 : F 0 = ∑ i, D.b i*(D.a i*D.c i) := by
    simp [F, payoffMass, hzero, fun i => max_eq_left (D.c_nonneg i)]
  have hFt : F t = D.b j*D.ρ := at_minimum_segment D j hj
  have ht : 0 ≤ t := D.break_nonneg _
  have hpos : 0 < t := by
    apply lt_of_le_of_ne ht
    intro he
    have h := hFt
    rw [← he, hF0] at h
    linarith
  have hf : Continuous F := by
    have cg : Continuous g := level_continuous D.a D.b D.c D.a_pos D.ρ D.target_pos
    unfold F payoffMass
    fun_prop
  exact ⟨hpos, intermediate_value_Icc' ht hf.continuousOn
    (show target ∈ Set.Icc (F t) (F 0) by simpa [hFt, hF0] using And.intro hlo hhi.le)⟩

noncomputable def remaining (D : Data ι) (j : ι) : List (Segment ι) :=
  let s := D.initial j
  let t := D.breakpoint s
  if 0 < t then D.scan (Fintype.card ι - s.card - 1) (D.after s) (some t) else []

private theorem remaining_spec (D : Data ι) (j : ι) (hj : ∀ i, D.b j ≤ D.b i)
    (ht : 0 < D.breakpoint (D.initial j)) :
    D.TraceSpec (some (D.breakpoint (D.initial j))) (remaining D j) ∧
    ∀ z ∈ remaining D j, z.active.Nonempty ∧ 0 < variance D z.active := by
  let s := D.initial j
  have h := D.initial_invariant j hj
  obtain ⟨hinv, hlt, _⟩ := D.next_invariant s none h ht
  have hfuel : Fintype.card ι - (D.after s).card ≤ Fintype.card ι - s.card - 1 := by
    have := Finset.card_lt_card hlt
    omega
  have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨k, hk, hks⟩ := Finset.exists_of_ssubset hlt
  have hn : D.b k ≠ D.b j := fun he => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  rw [remaining, if_pos ht]
  refine ⟨D.scan_spec _ _ _ hinv hfuel, ?_⟩
  intro z hz
  have hsub := D.scan_active_superset _ _ _ z hz
  have hjz := hsub ((Finset.ssubset_iff_subset_ne.mp hlt).1 hm)
  exact ⟨⟨j, hjz⟩, variance_positive D (hsub hk) hjz hn⟩

private theorem remaining_length (D : Data ι) (j : ι) (hj : ∀ i, D.b j ≤ D.b i) :
    (remaining D j).length + 1 ≤ Fintype.card ι := by
  let s := D.initial j
  have inv := D.initial_invariant j hj
  have hcard : 0 < s.card := Finset.card_pos.mpr inv.nonempty
  dsimp only [remaining]
  split_ifs with h
  · have hlt := Finset.card_lt_card (D.next_invariant s none inv h).2.1
    have hmax := Finset.card_le_univ (D.after s)
    have hlen := D.scan_length (Fintype.card ι - s.card - 1) (D.after s) (some (D.breakpoint s))
    change (D.scan (Fintype.card ι - s.card - 1) (D.after s) (some (D.breakpoint s))).length + 1 ≤ _
    omega
  · simpa using Fintype.card_pos (α := ι)

noncomputable def profilePieces (D : Data ι) (j : ι) (nominal : ℝ) : List Piece :=
  zeroPiece nominal :: (remaining D j).map (fun z => branchPiece D z (D.b j) nominal)

/-- Theorem 5. The list has at most S quadratic pieces on intervals and covers
exactly the feasible half-line. Every piece supplies an attained optimum on
its interval. Caps below that half-line have no feasible row. -/
theorem profile_correct (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i)
    (hn : (∑ i, q i) = 1) (j : ι) (hj : ∀ i, b j ≤ b i) :
    let D := dataOf w q b hw hq hn
    let pieces := profilePieces D j (payoff b q)
    pieces.length ≤ Fintype.card ι ∧
    (∀ piece ∈ pieces, Convex ℝ piece.domain ∧ ∀ β ∈ piece.domain, IsValue w q b β (piece.value β)) ∧
    (∀ β, b j ≤ β ↔ ∃ piece ∈ pieces, β ∈ piece.domain) ∧
    (∀ β < b j, ¬ ∃ value, IsValue w q b β value) := by
  classical
  let D := dataOf w q b hw hq hn
  let nominal := payoff b q
  let pieces := profilePieces D j nominal
  have hmin (i : ι) : D.b j ≤ D.b i := hj i
  have min_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hnorm : (∑ i, p i) = 1) :
      b j ≤ payoff b p := by
    calc
      b j = ∑ i, b j*p i := by rw [← Finset.mul_sum, hnorm, mul_one]
      _ ≤ payoff b p := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hj i) (hp i))
  have htotal : (∑ i, D.b i*(D.a i*D.c i)) = 2*nominal := by
    change (∑ i, b i*((1/w i)*(2*w i*q i))) = 2*∑ i, b i*q i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by field_simp [(hw i).ne'])
  have hmem (p : Piece) : p ∈ pieces ↔ p = zeroPiece nominal ∨
      ∃ z ∈ remaining D j, branchPiece D z (D.b j) nominal = p := by
    simp [pieces, profilePieces]
  change pieces.length ≤ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pieces, profilePieces] using remaining_length D j hmin
  · intro p hp
    rcases (hmem p).mp hp with rfl | ⟨z, hz, rfl⟩
    · refine ⟨convex_Ici _, ?_⟩
      intro β hβ
      simpa [zeroPiece, Piece.value] using nominal_value w q b hw hq hn β hβ
    · have ht : 0 < D.breakpoint (D.initial j) := by
        by_contra ht
        simp [remaining, ht] at hz
      obtain ⟨htrace, hvar⟩ := remaining_spec D j hmin ht
      obtain ⟨hs, hv⟩ := hvar z hz
      refine ⟨capDomain_convex _ _ _ _, ?_⟩
      intro β hβ
      exact quadratic_value w q b hw hq hn z hs (htrace.valid z hz) β (Or.inl hβ.2.1) hv hβ.2.2
  · intro β
    constructor
    · intro hlo
      by_cases hnom : nominal ≤ β
      · exact ⟨zeroPiece nominal, (hmem _).mpr (Or.inl rfl), hnom⟩
      · have hhi := lt_of_not_ge hnom
        have hlow : D.b j*D.ρ ≤ 2*β := by change b j*2 ≤ _; linarith
        obtain ⟨ht, x, hx, hpay⟩ := exists_before_first D j hmin (2*β) hlow
          (by rw [htotal]; linarith)
        obtain ⟨htrace, hvar⟩ := remaining_spec D j hmin ht
        obtain ⟨z, hz, hin⟩ := htrace.covers x hx.1 (fun u hu => by cases hu; exact hx.2)
        obtain ⟨hs, hv⟩ := hvar z hz
        have hc := htrace.valid z hz
        have hg := (hc x hin).1
        change payoffMass D.a D.b D.c x (level D.a D.b D.c D.a_pos D.ρ D.target_pos x) = 2*β at hpay
        rw [hg, affine_payoff D z hs hc x hin] at hpay
        have he : multiplier D z.active β = x := by
          unfold multiplier
          apply (div_eq_iff hv.ne').mpr
          linarith only [hpay]
        exact ⟨_, (hmem _).mpr (Or.inr ⟨z, hz, rfl⟩), hlo, hhi, he.symm ▸ hin⟩
    · rintro ⟨p, hp, hβ⟩
      rcases (hmem p).mp hp with rfl | ⟨z, _, rfl⟩
      · exact (min_le hq hn).trans hβ
      · exact hβ.1
  · rintro β hβ ⟨_, ⟨⟨p, hp, hsum, hpay, _⟩, _⟩⟩
    exact (not_le_of_gt hβ) ((min_le hp hsum).trans hpay)

/-- Work of a direct real-RAM implementation. The three initial sweeps find and
mark minimum-payoff states and compute the nominal payoff. After Algorithm 4,
one state-coordinate sweep per nonconstant piece accumulates its coefficients
(using the stored slope and intercept), followed by constant work for endpoints.
The final unit emits the constant piece. A state or piece visit costs a bounded
number of indexed reads, comparisons and real arithmetic operations. -/
noncomputable def preprocessingWork (D : Data ι) (j : ι) : Nat :=
  let n := Fintype.card ι
  3*n + D.scanVisits (n-(D.initial j).card) (D.initial j) +
    (n+1)*(remaining D j).length + 1

theorem preprocessing_work (D : Data ι) (j : ι) (hj : ∀ i, D.b j ≤ D.b i) :
    preprocessingWork D j ≤ 9*(Fintype.card ι)^2 := by
  let n := Fintype.card ι
  have h1 := D.quadratic_work j hj
  have h2 := remaining_length D j hj
  change 2*n + D.scanVisits (n-(D.initial j).card) (D.initial j) ≤ 3*n^2+2*n at h1
  have hl : (remaining D j).length ≤ n := by omega
  have hprod := Nat.mul_le_mul_left (n+1) hl
  have hn : 0 < n := Fintype.card_pos
  have hns : n ≤ n^2 := by
    have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    simpa [pow_two] using this
  change 3*n + D.scanVisits (n-(D.initial j).card) (D.initial j) +
    (n+1)*(remaining D j).length + 1 ≤ 9*n^2
  nlinarith only [h1, hprod, hns, hn]

/-- Evaluating a cap by a linear scan of the stored piece intervals costs at
most S more piece visits, including ties at a shared endpoint. -/
theorem projection_work (D : Data ι) (j : ι) (hj : ∀ i, D.b j ≤ D.b i) (nominal : ℝ) :
    preprocessingWork D j + (profilePieces D j nominal).length ≤ 10*(Fintype.card ι)^2 := by
  have hp := preprocessing_work D j hj
  have hl : (profilePieces D j nominal).length ≤ Fintype.card ι := by
    simpa [profilePieces] using remaining_length D j hj
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsq := Nat.mul_le_mul_left (Fintype.card ι) hn
  simp only [Nat.mul_one] at hsq
  nlinarith only [hp, hl, hsq]

/-- Corollary 3's operation count for Theorem 2's linear breakpoint inversion
and policy recovery. The inversion cost hypothesis is explicit at each state.
The other terms are the counted preprocessors and actual lengths of the
profile lists of all state-action pairs. -/
theorem bellman_work (A k : Nat) (D : ι → Fin A → Data ι) (j : ι → Fin A → ι)
    (hmin : ∀ s a i, (D s a).b (j s a) ≤ (D s a).b i)
    (nominal : ι → Fin A → ℝ) (inversion : ι → Nat)
    (hwork : ∀ s, inversion s ≤ k * ∑ a, (profilePieces (D s a) (j s a) (nominal s a)).length) :
    (∑ s, ((∑ a, preprocessingWork (D s a) (j s a)) + inversion s))
      ≤ (9+k)*A*(Fintype.card ι)^3 := by
  let n := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  have hsq : n ≤ n^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n hn
  have hstate (s : ι) :
      (∑ a, preprocessingWork (D s a) (j s a)) + inversion s ≤ A*((9+k)*n^2) := by
    have hrow (a : Fin A) : (profilePieces (D s a) (j s a) (nominal s a)).length ≤ n := by
      simpa [profilePieces, n] using remaining_length (D s a) (j s a) (hmin s a)
    calc
      _ ≤ (∑ a : Fin A, 9*n^2) + k*(∑ _a : Fin A, n^2) := by
        exact Nat.add_le_add (Finset.sum_le_sum (fun a _ => preprocessing_work _ _ (hmin s a)))
          ((hwork s).trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun a _ => (hrow a).trans hsq))))
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ _s : ι, A*((9+k)*n^2) := Finset.sum_le_sum fun s _ => hstate s
    _ = _ := by simp [n]; ring

/-- Evaluate a cap by scanning the precomputed intervals in order.
The result is absent exactly when no interval contains the cap. -/
noncomputable def evaluate (pieces : List Piece) (β : ℝ) : Option ℝ := by
  classical
  exact (pieces.find? (fun p => decide (β ∈ p.domain))).map (fun p => p.value β)

theorem evaluate_spec (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i)
    (hn : (∑ i, q i) = 1) (j : ι) (hj : ∀ i, b j ≤ b i) (β : ℝ) :
    let pieces := profilePieces (dataOf w q b hw hq hn) j (payoff b q)
    match evaluate pieces β with
    | none => β < b j
    | some value => IsValue w q b β value := by
  classical
  let pieces := profilePieces (dataOf w q b hw hq hn) j (payoff b q)
  obtain ⟨_, hpieces, hc, _⟩ := profile_correct w q b hw hq hn j hj
  change (match evaluate pieces β with | none => _ | some _ => _)
  unfold evaluate
  cases he : pieces.find? (fun p => decide (β ∈ p.domain)) with
  | none =>
    change β < b j
    by_contra! h
    obtain ⟨p, hp, hm⟩ := (hc β).mp h
    have hn := List.find?_eq_none.mp he p hp
    simp [hm] at hn
  | some p =>
    apply (hpieces p (List.mem_of_find?_eq_some he)).2 β
    simpa using (List.find?_some he)

/-- The squared projection is also the extended-real projection used by the
Bellman reduction. A missing value returned by interval lookup means +∞. -/
theorem evaluate_projection (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i)
    (hn : (∑ i, q i) = 1) (j : ι) (hj : ∀ i, b j ≤ b i) (β : ℝ) :
    let pieces := profilePieces (dataOf w q b hw hq hn) j (payoff b q)
    let proj := Reduction.projection (fun p => ENNReal.ofReal (cost w q p)) b β
    match evaluate pieces β with
    | none => proj = ⊤
    | some v => 0 ≤ v ∧ proj = ENNReal.ofReal v := by
  classical
  let pieces := profilePieces (dataOf w q b hw hq hn) j (payoff b q)
  let d := fun p => ENNReal.ofReal (cost w q p)
  have h := evaluate_spec w q b hw hq hn j hj β
  change (match evaluate pieces β with | none => _ | some _ => _) at h ⊢
  have hpayeq (p : ι → ℝ) : Reduction.rowPayoff b p = payoff b p :=
    Finset.sum_congr rfl (fun i _ => mul_comm ..)
  cases he : evaluate pieces β with
  | none =>
    rw [he] at h
    change β < b j at h
    apply top_unique
    apply le_sInf
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hs, hc⟩ := hp
    have hlow : b j ≤ Reduction.rowPayoff b p := calc
      b j = ∑ i, p i*b j := by rw [← Finset.sum_mul, hs.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (hs.1 i)
    exact False.elim (h.not_ge (hlow.trans hc))
  | some v =>
    rw [he] at h
    obtain ⟨⟨p, hp, hs, hc, heq⟩, hopt⟩ := h
    have hnonneg : 0 ≤ cost w q p := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
    refine ⟨heq ▸ hnonneg, le_antisymm ?_ ?_⟩
    · have hpr := Reduction.projection_le_cost (d := d) (b := b) (p := p) (θ := β)
        ⟨⟨hp, hs⟩, (hpayeq p).trans_le hc⟩
      simpa [d, heq] using hpr
    · apply le_sInf
      rintro _ ⟨r, hr, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hopt r hr.1.1 hr.1.2 ((hpayeq r).symm.trans_le hr.2))

end RobustMDP.QuadraticProfile
