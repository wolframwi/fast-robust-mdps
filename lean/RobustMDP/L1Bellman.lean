import RobustMDP.L1Merge
import RobustMDP.ExactPolicy

/-! # Weighted one-norm Bellman iteration (Corollary 2)

From the supporting lines, one root search per state and a merge construct the
coefficient representation used by the exact Bellman value and policy routines.
-/

open Set
open scoped NNReal ENNReal BigOperators

namespace RobustMDP.L1

variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]

/-- The paper's weighted absolute deviation from the nominal row. -/
noncomputable def deviation (σ n : S → ℝ) (p : S → ℝ) : ℝ≥0∞ := ENNReal.ofReal (cost σ n p)

omit [Nonempty S] in
private theorem cost_nonneg (σ n p : S → ℝ) (hσ : ∀ i, 0 ≤ σ i) : 0 ≤ cost σ n p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hσ i) (abs_nonneg _)

omit [Nonempty S] in
private theorem deviation_lsc (σ n : S → ℝ) : LowerSemicontinuousOn (deviation σ n) (stdSimplex ℝ S) := by
  have h : Continuous (deviation σ n) := by
    unfold deviation cost
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  exact h.continuousOn.lowerSemicontinuousOn

omit [Nonempty S] in
private theorem deviation_convex (σ n : S → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    Reduction.RowConvex (deviation σ n) := by
  intro p _ q _ t u ht hu htu
  unfold deviation
  rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul hu,
    ← ENNReal.ofReal_add (mul_nonneg ht (cost_nonneg _ _ _ hσ)) (mul_nonneg hu (cost_nonneg _ _ _ hσ))]
  exact ENNReal.ofReal_le_ofReal (cost_combo σ n p q hσ t u ht hu htu)

noncomputable def actionData (b σ n : S → ℝ) (seg : Segments b σ) : ExactPolicy.Profile :=
  let e := coefficients b n (seg.key 0) (sortedEvents b σ seg)
  ⟨b (seg.key seg.last), e.1, e.2⟩

theorem feasible_domain (b σ : S → ℝ) (seg : Segments b σ) (t : ℝ) :
    (Reduction.cappedRows b t).Nonempty ↔ b (seg.key seg.last) ≤ t := by
  classical
  let k := seg.key seg.last
  constructor
  · rintro ⟨q,hq,hqt⟩
    calc
      _ = ∑ i, q i * b k := by rw [← Finset.sum_mul,hq.2,one_mul]
      _ ≤ Reduction.rowPayoff b q := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (seg.last_slope i) (hq.1 i)
      _ ≤ _ := hqt
  · intro ht
    refine ⟨_,ite_eq_mem_stdSimplex ℝ k,?_⟩
    change Reduction.rowPayoff b (fun i => if k=i then 1 else 0) ≤ t
    simpa [Reduction.rowPayoff,ite_mul] using ht

private theorem action_coeff_join (b σ n : S → ℝ) (seg : Segments b σ) :
    ∀ e ∈ (actionData b σ n seg).events, e.delta.eval e.atCap = 0 := by
  have h (hs : List Hinge) : ∀ e ∈ (encode hs).2, e.delta.eval e.atCap = 0 := by
    induction hs with
    | nil => simp [encode]
    | cons a hs ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · simp [Hinge.event,Exact.Quad.eval]
      · exact ih e hmem
  exact h _

omit [Nonempty A] [Fintype A] in
private theorem action_represents [DecidableEq S] (b σ n : A → S → ℝ)
    (hσ : ∀ a i, 0 < σ a i) (hn : ∀ a, n a ∈ stdSimplex ℝ S)
    (seg : ∀ a, Segments (b a) (σ a))
    (hdesc : ∀ a k, k < (seg a).last →
      b a ((seg a).key (k+1)) < b a ((seg a).key k)) :
    ExactPolicy.Represents (fun a => deviation (σ a) (n a)) b
      (fun a => actionData (b a) (σ a) (n a) (seg a)) := by
  intro a t
  have hdom := feasible_domain (b a) (σ a) (seg a) t
  constructor
  · intro ht
    have hempty : Reduction.cappedRows (b a) t = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun h => (not_le.mpr ht) (hdom.mp h))
    simp [Reduction.projection,hempty]
  · intro ht
    have hf := hdom.mpr ht
    obtain ⟨q,hq,hqt⟩ := hf
    obtain ⟨p,hp,_,_,hpt,_,hopt,_⟩ :=
      projection_duality (b a) (σ a) (n a) t (fun i => (hσ a i).le) (hn a) ⟨q,hq,hqt⟩
    have hr : profile (b a) (σ a) (n a) t = cost (σ a) (n a) p := by
      apply IsLeast.csInf_eq
      refine ⟨⟨p,⟨hp,hpt⟩,rfl⟩,?_⟩
      rintro _ ⟨p',hp',rfl⟩; exact hopt _ hp'.1 hp'.2
    have he : Reduction.projection (deviation (σ a) (n a)) (b a) t =
        ENNReal.ofReal (cost (σ a) (n a) p) := by
      apply le_antisymm (Reduction.projection_le_cost ⟨hp,hpt⟩) (le_sInf _)
      rintro _ ⟨p',hp',rfl⟩; exact ENNReal.ofReal_le_ofReal (hopt _ hp'.1 hp'.2)
    have h := coefficient_profile (b a) (σ a) (n a) (hσ a) (hn a) ((seg a).key 0) _
      (sortedEvents_spec _ _ (hσ a) (seg a) (hdesc a)) t ⟨q,hq,hqt⟩
    change PolicyRecovery.signedCost (Reduction.projection _ _ t) =
      ↑(Exact.value (coefficients _ _ _ _).1 (coefficients _ _ _ _).2 t)
    rw [← h,hr,he]
    simp [PolicyRecovery.signedCost,ENNReal.toReal_ofReal (cost_nonneg _ _ _ (fun i => (hσ a i).le))]

/-- The per-state weighted one-norm Bellman value and an attaining policy from
the indexed supporting lines. The final median search sees at most `4*A*S`
elements over all of its iterations. The preliminary root searches, sorts,
and coefficient construction occur once per action. -/
theorem bellman_from_segments [DecidableEq A] [DecidableEq S] (med : Exact.Median)
    (b σ n : A → S → ℝ) (hσ : ∀ a i, 0 < σ a i) (hn : ∀ a, n a ∈ stdSimplex ℝ S)
    (κ : ℝ≥0) (hκ : 0 < κ) (seg : ∀ a, Segments (b a) (σ a))
    (hdesc : ∀ a k, k < (seg a).last →
      b a ((seg a).key (k+1)) < b a ((seg a).key k)) :
    let p := fun a => actionData (b a) (σ a) (n a) (seg a)
    let lower := fun a => (p a).lower
    let nom := fun a => Reduction.rowPayoff (b a) (n a)
    let merged := Exact.merge (Finset.univ.toList.map fun a => ((p a).first,(p a).events))
    let out := Exact.solve med merged.1 merged.2 (κ:ℝ)
      (lower (ExactPolicy.maxIndex lower)) (nom (ExactPolicy.maxIndex nom))
    let π := ExactPolicy.recoveredPolicy p out.1
    let d := fun a => deviation (σ a) (n a)
    out.1 = Reduction.bellmanValue b (Reduction.ambiguity d κ) ∧
      π ∈ stdSimplex ℝ A ∧ Reduction.worstPayoff b (Reduction.ambiguity d κ) π = out.1 ∧
      out.2 ≤ 4 * Fintype.card A * Fintype.card S := by
  let p := fun a => actionData (b a) (σ a) (n a) (seg a)
  have H := ExactPolicy.exact_update med (fun a => deviation (σ a) (n a)) b κ hκ n hn
    (fun a => by simp [deviation,cost]) (fun a => deviation_lsc _ _)
    (fun a => deviation_convex _ _ (fun i => (hσ a i).le)) p (action_represents b σ n hσ hn seg hdesc)
    (fun a => action_coeff_join (b a) (σ a) (n a) (seg a))
  obtain ⟨he,hp,ho,hw⟩ := H
  refine ⟨he,hp,ho,hw.trans ?_⟩
  have hlen (a) : (p a).events.length ≤ 2 * Fintype.card S := by
    let stream := sortedEvents (b a) (σ a) (seg a)
    have h := orderedEvents_length (sortedEvents_spec _ _ (hσ a) (seg a) (hdesc a))
    have hc := Finset.card_le_univ
      (Finset.univ.filter (fun i => b a i < b a ((seg a).key 0)))
    change (coefficients _ _ _ stream).2.length ≤ _
    rw [coefficients_length]
    dsimp [stream]
    simp only [Finset.card_empty,Nat.add_zero] at h
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hlen a)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  nlinarith only [hs]

end RobustMDP.L1
