import RobustMDP.DivergenceRows
import RobustMDP.DivergenceOracle
import RobustMDP.ApproxPolicy
import RobustMDP.ExactPolicy

/-! Instantiating the projection-oracle theorem for the KL and Burg Bellman
updates. The positive-support minimum is used for KL, the full minimum for
Burg. The two constructors supply all row, interval and multiplier hypotheses. -/

namespace RobustMDP.DivergenceUpdate
open RobustMDP.Reduction RobustMDP.DivergenceOracle RobustMDP.Inexact RobustMDP.ApproxPolicy
open scoped ENNReal NNReal BigOperators

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

structure Row (S : Type*) [Fintype S] (R ε δ : ℝ) (bound : ℕ) where
  q : S → ℝ
  simplex : q ∈ stdSimplex ℝ S
  b : S → ℝ
  nonneg : ∀ i, 0 ≤ b i
  upper : ∀ i, b i ≤ R
  d : (S → ℝ) → ℝ≥0∞
  nominal_zero : d q = 0
  lsc : LowerSemicontinuousOn d (stdSimplex ℝ S)
  convex : RowConvex d
  floor : ℝ
  floor_attained : ∃ i, b i = floor
  floor_le : ∀ p ∈ stdSimplex ℝ S, d p ≠ ⊤ → floor ≤ rowPayoff b p
  report : ℝ → Report
  valid : ∀ θ, ε/2 < θ-floor → Valid (projection d b) θ δ (report θ) ∧ (report θ).visits ≤ bound

private theorem mean_ge (b p : S → ℝ) (m : ℝ) (hp : p ∈ stdSimplex ℝ S)
    (hm : ∀ i, p i ≠ 0 → m ≤ b i) : m ≤ rowPayoff b p := by
  calc
    m = ∑ i, p i*m := by rw [← Finset.sum_mul, hp.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      by_cases hz : p i = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hm i hz) (hp.1 i))

/-- A finite minimum on the nonempty positive nominal support. -/
theorem kl_minimum (q b : S → ℝ) (hq : q ∈ stdSimplex ℝ S) :
    ∃ j : KLSupport.Support q, ∀ i : KLSupport.Support q, b j ≤ b i := by
  classical
  have hn : ∃ i, 0 < q i := by
    by_contra! h
    have hz (i) : q i = 0 := le_antisymm (h i) (hq.1 i)
    simpa [hz] using hq.2
  obtain ⟨i,hi⟩ := hn
  letI : Nonempty (KLSupport.Support q) := ⟨⟨i,hi⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun j : KLSupport.Support q => b j) Finset.univ_nonempty
  exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩

noncomputable def klRow (q b : S → ℝ) (hq : q ∈ stdSimplex ℝ S) {R ε δ qmin : ℝ}
    (hb₀ : ∀ i, 0 ≤ b i) (hbR : ∀ i, b i ≤ R) (hε : 0 < ε) (hδ : 0 < δ)
    (hmin : 0 < qmin) (hmq : ∀ i : KLSupport.Support q, qmin ≤ q i) :
    Row S R ε δ ((Bisection.steps (R * (-Real.log qmin / (ε/2))) δ + 1)*Fintype.card S) := by
  let j := (kl_minimum q b hq).choose
  have hj := (kl_minimum q b hq).choose_spec
  obtain ⟨hz,hl,hc⟩ := DivergenceRows.kl_row hq
  refine ⟨q,hq,b,hb₀,hbR,KLSupport.fullCost q,hz,hl,hc,b j,⟨j,rfl⟩,?_,
    (fun θ => kl q b θ R (ε/2) qmin δ),?_⟩
  · intro p hp hfin
    have hs : KLSupport.supported q p := by
      by_contra h
      simp [KLSupport.fullCost,h] at hfin
    exact mean_ge b p (b j) hp (fun i hi => hj ⟨i,by
      by_contra hn
      exact hi (hs i hn)⟩)
  · intro θ hgap
    exact kl_valid q b hq j (by linarith [hb₀ j]) (by positivity) hgap.le hmin (hmq j)
      ((hb₀ j).trans (hbR j)) hbR hδ

noncomputable def burgRow [Nonempty S] (q b : S → ℝ) (hq : q ∈ stdSimplex ℝ S) {R ε δ : ℝ}
    (hb₀ : ∀ i, 0 ≤ b i) (hbR : ∀ i, b i ≤ R) (hε : 0 < ε) (hδ : 0 < δ) :
    Row S R ε δ ((Bisection.steps (R/(ε/2)) δ + 1)*Fintype.card S) := by
  classical
  let j := (Finset.univ.exists_min_image b Finset.univ_nonempty).choose
  have hm (i : S) : b j ≤ b i :=
    (Finset.univ.exists_min_image b Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)
  obtain ⟨hz,hl,hc⟩ := DivergenceRows.burg_row hq
  refine ⟨q,hq,b,hb₀,hbR,_,hz,hl,hc,b j,⟨j,rfl⟩,fun p hp _ => mean_ge b p (b j) hp
    (fun i _ => hm i), (fun θ => burg q b θ (b j) R (ε/2) δ),?_⟩
  intro θ hgap
  obtain ⟨h,hw⟩ := burg_valid q b hq (b j) hm ⟨j,rfl⟩ (by linarith [hb₀ j])
    (show 0 < ε/2 by positivity) hgap.le ((hb₀ j).trans (hbR j)) hbR hδ
  exact ⟨h,hw.le⟩

/-- The maximum of the actionwise floors is a valid initial cap and the
maximizing action supplies the initial pure policy. -/
theorem initial {R ε δ : ℝ} {bound : ℕ} (I : A → Row S R ε δ bound) (k : ℝ≥0) :
    let a := ExactPolicy.maxIndex (fun a => (I a).floor)
    let L := (I a).floor
    0 ≤ L ∧ L ≤ R ∧ ∀ p ∈ ambiguity (fun a => (I a).d) k,
      L ≤ rowPayoff (I a).b (p a) := by
  let a := ExactPolicy.maxIndex (fun a => (I a).floor)
  obtain ⟨i,hi⟩ := (I a).floor_attained
  refine ⟨hi ▸ (I a).nonneg i, hi ▸ (I a).upper i, ?_⟩
  intro p hp
  exact (I a).floor_le (p a) (hp.1 a) ((FiniteCost.budget_toReal hp.2).1 a)

/-- Projection accuracy used by the paper, split between A actions. -/
noncomputable def rowTolerance (A : Type*) [Fintype A] (k : ℝ≥0) (R ε : ℝ) :=
  ε * k / ((Fintype.card A : ℝ) * (2*R+ε))

theorem tolerance_pos (A : Type*) [Fintype A] [Nonempty A] {k : ℝ≥0} {R ε : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) : 0 < rowTolerance A k R ε := by
  unfold rowTolerance
  have hk' : (0 : ℝ) < k := hk
  positivity

noncomputable def update {R ε : ℝ} (k : ℝ≥0) {bound : ℕ}
    (I : A → Row S R ε (rowTolerance A k R ε) bound) :=
  let i := ExactPolicy.maxIndex (fun a => (I a).floor)
  let L := (I i).floor
  let r := fun a θ => some (((I a).report θ).lo, ((I a).report θ).hi)
  let η := fun a θ => ((I a).report θ).multiplier
  searchUpdate (observe k r η) L R (pureAction i) (Bisection.steps (R-L) ε)

/-- Coordinate visits charged to both the midpoint queries and final
certificate evaluations of the inner solvers, on the actual outer trace. -/
noncomputable def visits {R ε : ℝ} (k : ℝ≥0) {bound : ℕ}
    (I : A → Row S R ε (rowTolerance A k R ε) bound) :=
  let i := ExactPolicy.maxIndex (fun a => (I a).floor)
  let L := (I i).floor
  let r := fun a θ => some (((I a).report θ).lo, ((I a).report θ).hi)
  let test := fun θ => decideCap k (combine (fun a => r a θ))
  ((queries test L R (Bisection.steps (R-L) ε)).map (fun t => ∑ a, ((I a).report t).visits)).sum

/-- One outer run uses the chosen concrete divergence solver at every tested
cap and simultaneously returns the value, policy and a coordinate-visit bound.
The bound per inner call comes from `klRow` or `burgRow`. -/
theorem update_spec {R ε : ℝ} (k : ℝ≥0) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε) {bound : ℕ}
    (I : A → Row S R ε (rowTolerance A k R ε) bound) :
    let d := fun a => (I a).d
    let b := fun a => (I a).b
    let V := bellmanValue b (ambiguity d k)
    let out := update k I
    |out.value-V| ≤ ε ∧ Guarantees d b k out.policy (V-ε) ∧
      visits k I ≤ Bisection.steps R ε * Fintype.card A * bound := by
  let i := ExactPolicy.maxIndex (fun a => (I a).floor)
  let L := (I i).floor
  let r := fun a θ => some (((I a).report θ).lo, ((I a).report θ).hi)
  let η := fun a θ => ((I a).report θ).multiplier
  let test := fun θ => decideCap k (combine (fun a => r a θ))
  let n := Bisection.steps (R-L) ε
  obtain ⟨hL,hLR,hinit⟩ := initial I k
  have hf (a : A) : (I a).floor ≤ L := ExactPolicy.le_maxIndex (fun a => (I a).floor) a
  have answer (a : A) (t : ℝ) (ht : ε/2 < t-L) := (I a).valid t (by linarith [hf a])
  have H := bellman_update_local (fun a => (I a).d) (fun a => (I a).b) (fun a => (I a).q)
    (fun a => (I a).simplex) (fun a => (I a).nominal_zero) (fun a => (I a).lsc)
    (fun a => (I a).convex) k hk R ε L hR hε hL hLR (fun a => (I a).nonneg)
    (fun a => (I a).upper) i hinit r η (fun a t ht => (answer a t ht).1.1) (by
      intro a t ht l u he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact (answer a t ht).1.2)
  refine ⟨H.1,H.2.1,?_⟩
  have rowWork (t : ℝ) (ht : t ∈ queries test L R n) :
      (∑ a, ((I a).report t).visits) ≤ Fintype.card A * bound := by
    have hslack := projection_query_slack test L R ε hLR hε L le_rfl ht
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (answer a t hslack).2)
  have sumWork (ts : List ℝ) (hs : ∀ t ∈ ts, (∑ a, ((I a).report t).visits) ≤ Fintype.card A * bound) :
      (ts.map (fun t => ∑ a, ((I a).report t).visits)).sum ≤ ts.length * (Fintype.card A * bound) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      have h' := hs t List.mem_cons_self
      omega
  have hcost := sumWork _ rowWork
  have eqRounds := (searchUpdate_eq (observe k r η) n L R (pureAction i)).2.2
  have hlen : (queries test L R n).length = (update k I).rounds :=
    (queries_count test n L R).trans eqRounds.symm
  calc
    visits k I ≤ _ := hcost
    _ = (update k I).rounds * Fintype.card A * bound := by rw [hlen,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ H.2.2

/-- Full-vector error and work for one update. Instantiate all rows with
`klRow` using the smallest positive nominal probability as the common lower
bound, or with `burgRow`. Both constructors include the final certificate pass. -/
theorem all_states {R ε : ℝ} (k : ℝ≥0) (hk : 0 < k) (hR : 0 < R) (hε : 0 < ε)
    {bound : ℕ} (I : S → A → Row S R ε (rowTolerance A k R ε) bound) :
    let d := fun s a => (I s a).d
    let b := fun s a => (I s a).b
    let V := fun s => bellmanValue (b s) (ambiguity (d s) k)
    let out := fun s => update k (I s)
    ‖(fun s => (out s).value) - V‖ ≤ ε ∧
      (∀ s, Guarantees (d s) (b s) k (out s).policy (V s-ε)) ∧
      (∑ s, visits k (I s)) ≤ Fintype.card S * (Bisection.steps R ε * Fintype.card A * bound) := by
  have result (s : S) := update_spec k hk hR hε (I s)
  refine ⟨(pi_norm_le_iff_of_nonneg hε.le).2 (fun s => (result s).1), fun s => (result s).2.1, ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => (result s).2.2)

/-- At a deterministic nominal transition, the KL profile is zero from the
sole supported payoff onwards and infinite below it. -/
theorem deterministic_kl_profile (q b : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (j : S)
    (hdet : ∀ i, i ≠ j → q i = 0) (θ : ℝ) :
    projection (KLSupport.fullCost q) b θ = if b j ≤ θ then 0 else ⊤ := by
  split_ifs with h
  · have he : rowPayoff b q = b j := by
      calc
        _ = ∑ i, q i * b j := Finset.sum_congr rfl (fun i _ => by
          by_cases hi : i = j
          · rw [hi]
          · rw [hdet i hi,zero_mul,zero_mul])
        _ = _ := by rw [← Finset.sum_mul, hq.2, one_mul]
    exact le_antisymm ((projection_le_cost (b := b) (d := KLSupport.fullCost q)
      ⟨hq,he.trans_le h⟩).trans_eq (DivergenceRows.kl_row hq).1) bot_le
  · apply DivergenceRows.kl_infinite_below_support hq _ (lt_of_not_ge h)
    intro i hi
    by_cases he : i = j
    · simp [he]
    · rw [hdet i he] at hi; exact (lt_irrefl _ hi).elim

/-- The scale `R * (-log qmin / ω)` of the inner KL bisection vanishes for minimum positive
mass one, so that no halvings are needed. (Table 1 of the manuscript reads `log x` as
`log (2 + x)` in its complexity bounds, so that its entry stays positive.) -/
theorem deterministic_kl_steps (R ω δ : ℝ) :
    Bisection.steps (R * (-Real.log 1 / ω)) δ = 0 := by simp [Bisection.steps, Real.logb]

end RobustMDP.DivergenceUpdate
