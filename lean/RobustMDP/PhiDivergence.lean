import RobustMDP.PhiProjection

/-! # Proposition 5 for a positive nominal distribution -/

namespace RobustMDP.PhiDivergence

open Set RobustMDP.PhiProjection RobustMDP.PhiDuality
open scoped ENNReal BigOperators

variable {S : Type*} [Fintype S]

noncomputable def fee (φ : ℝ → ℝ≥0∞) (q : ℝ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal q * φ (p/q)

def dualObjectives (φ : ℝ → ℝ≥0∞) (q b : S → ℝ) (β : ℝ) : Set ℝ :=
  {v | ∃ (α ζ : ℝ) (k : S → ℝ), 0 ≤ α ∧
    (∀ i, conjugate (dom φ) (fun t => (φ t).toReal) (ζ-α*b i) (k i)) ∧
    v = -β*α + ζ - ∑ i, q i*k i}

/-- The finite hypograph has coordinates (cap multiplier, mass multiplier, objective bound).
Convexity of this set expresses concavity of the bivariate maximization objective. -/
def hypograph (φ : ℝ → ℝ≥0∞) (q b : S → ℝ) (β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ ∃ k : S → ℝ,
    (∀ i, conjugate (dom φ) (fun t => (φ t).toReal) (x.2.1 - x.1*b i) (k i)) ∧
    x.2.2 ≤ -β*x.1+x.2.1-∑ i, q i*k i}

theorem convex_hypograph (φ : ℝ → ℝ≥0∞) (q b : S → ℝ) (β : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hn : (dom φ).Nonempty) : Convex ℝ (hypograph φ q b β) := by
  rintro ⟨a,z,w⟩ ⟨ha,k,hk,hw⟩ ⟨a',z',w'⟩ ⟨ha',k',hk',hw'⟩ u v hu hv huv
  let T (i : S) := (fun t => ((u*z+v*z')-(u*a+v*a')*b i)*t-(φ t).toReal) '' dom φ
  have hnT (i : S) : (T i).Nonempty := hn.image _
  have hb (i : S) : u*k i+v*k' i ∈ upperBounds (T i) := by
    rintro _ ⟨t,ht,rfl⟩
    have h1 := mul_le_mul_of_nonneg_left ((hk i).1 ⟨t,ht,rfl⟩) hu
    have h2 := mul_le_mul_of_nonneg_left ((hk' i).1 ⟨t,ht,rfl⟩) hv
    dsimp only at h1 h2 ⊢
    nlinarith [congrArg (fun s : ℝ => s*(φ t).toReal) huv]
  let K (i : S) := sSup (T i)
  have hs : (∑ i, q i*K i) ≤ u*(∑ i, q i*k i)+v*(∑ i, q i*k' i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (csSup_le (hnT i) (hb i)) (hq i)
    dsimp only [K]
    linarith
  refine ⟨add_nonneg (mul_nonneg hu ha) (mul_nonneg hv ha'), K, ?_, ?_⟩
  · intro i
    exact isLUB_csSup (hnT i) ⟨_, hb i⟩
  · change u*w+v*w' ≤ -β*(u*a+v*a')+(u*z+v*z')-∑ i, q i*K i
    dsimp only at hw hw'
    linarith [mul_le_mul_of_nonneg_left hw hu, mul_le_mul_of_nonneg_left hw' hv]

theorem dom_fee {φ : ℝ → ℝ≥0∞} {q p : ℝ} (hq : 0 < q) :
    p ∈ dom (fee φ q) ↔ p/q ∈ dom φ := by
  have hq' := ENNReal.ofReal_ne_zero_iff.mpr hq
  constructor
  · rintro ⟨hp,hf⟩
    exact ⟨div_nonneg hp hq.le, ENNReal.lt_top_of_mul_ne_top_right hf.ne hq'⟩
  · rintro ⟨hp,hf⟩
    exact ⟨by simpa using (le_div_iff₀ hq).mp hp,
      lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne)⟩

theorem fee_convex {φ : ℝ → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hc : ConvexOn ℝ (dom φ) (fun t => (φ t).toReal)) :
    ConvexOn ℝ (dom (fee φ q)) (fun t => (fee φ q t).toReal) := by
  constructor
  · intro x hx y hy u v hu hv huv
    apply (dom_fee hq).2
    have h := hc.1 ((dom_fee hq).1 hx) ((dom_fee hq).1 hy) hu hv huv
    convert h using 1
    simp only [smul_eq_mul]
    ring
  · intro x hx y hy u v hu hv huv
    have h := hc.2 ((dom_fee hq).1 hx) ((dom_fee hq).1 hy) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    simp only [fee, ENNReal.toReal_ofReal_mul _ _ hq.le]
    rw [show (u*x+v*y)/q = u*(x/q)+v*(y/q) by ring]
    nlinarith [mul_le_mul_of_nonneg_left h hq.le]

theorem fee_lsc {φ : ℝ → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hl : LowerSemicontinuousOn φ (Ici 0)) : LowerSemicontinuousOn (fee φ q) (Ici 0) := by
  have h := hl.comp (show ContinuousOn (fun x : ℝ => x/q) (Ici 0) by fun_prop)
    (fun _ hx => div_nonneg hx hq.le)
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuousOn
    h (fun _ _ hxy => mul_le_mul_right hxy _)

/-- The conjugate of the perspective at a positive fixed mass is the
same mass times the scalar conjugate. -/
theorem conjugate_fee {φ : ℝ → ℝ≥0∞} {q y k : ℝ} (hq : 0 < q) :
    conjugate (dom (fee φ q)) (fun p => (fee φ q p).toReal) y (q*k) ↔
      conjugate (dom φ) (fun t => (φ t).toReal) y k := by
  let T := (fun t => y*t - (φ t).toReal) '' dom φ
  have he : ((fun p => y*p - (fee φ q p).toReal) '' dom (fee φ q)) =
      (fun z => q*z) '' T := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨_, ⟨p/q, (dom_fee hq).mp hp, rfl⟩, ?_⟩
      simp only [fee, ENNReal.toReal_ofReal_mul _ _ hq.le]
      field_simp [hq.ne']
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      have hd : q*t/q = t := by field_simp [hq.ne']
      refine ⟨q*t, (dom_fee hq).mpr (hd.symm ▸ ht), ?_⟩
      simp only [fee, hd, ENNReal.toReal_ofReal_mul _ _ hq.le]
      ring
  unfold conjugate
  rw [he]
  change IsLUB ((fun z => q*z) '' T) (q*k) ↔ IsLUB T k
  constructor
  · intro h
    have h' := h.mul_left (inv_nonneg.mpr hq.le)
    simpa [Set.image_image, ← mul_assoc, hq.ne'] using h'
  · intro h
    exact h.mul_left hq.le

/-- The exact primal value is finite, equals the maximum of the bivariate
conjugate objective, and that maximum is attained. Finite conjugate values
are encoded by the least-upper-bound definition in `dualObjectives`. -/
theorem phi_projection_duality (φ : ℝ → ℝ≥0∞) (q b : S → ℝ) (β : ℝ)
    (hq : ∀ i, 0 < q i) (hm : mass q = 1) (hmin : ∃ i, b i < β)
    (hpos : ∀ t, 0 < t → φ t < ⊤) (hl : LowerSemicontinuousOn φ (Ici 0))
    (hc : ConvexOn ℝ (dom φ) (fun t => (φ t).toReal)) :
    let d := deviation (fun i => fee φ (q i))
    Reduction.projection d b β < ⊤ ∧ IsGreatest (dualObjectives φ q b β)
      (Reduction.projection d b β).toReal := by
  let F := fun i => fee φ (q i)
  obtain ⟨hfin,hmax⟩ := separable_projection_duality F b q β hq hm hmin
    (fun i t ht => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hpos _ (div_pos ht (hq i))).ne)) (fun i => fee_lsc (hq i) hl)
    (fun i => fee_convex (hq i) hc)
  have he : dualObjectives φ q b β = dualValues (fun i => dom (F i)) (realFee F) b β := by
    ext w
    constructor
    · rintro ⟨α,ζ,k,hα,hk,hw⟩
      exact ⟨α,ζ,fun i => q i*k i,hα,fun i => (conjugate_fee (hq i)).mpr (hk i),hw⟩
    · rintro ⟨α,ζ,k,hα,hk,hw⟩
      have hi (i : S) : q i*(k i / q i) = k i := by field_simp [(hq i).ne']
      refine ⟨α,ζ,fun i => k i / q i,hα,?_,?_⟩
      · intro i
        apply (conjugate_fee (hq i)).mp
        rw [hi]
        exact hk i
      · simpa only [hi] using hw
  exact ⟨hfin, he.symm ▸ hmax⟩

end RobustMDP.PhiDivergence
