import RobustMDP.PhiSeparation

/-! # Strong duality with attained conjugate objective

For convex separable costs, the normalization constraint and a single strict
payoff cap admit optimal multipliers. Costs are represented by their finite
domains. A conjugate which is infinite yields dual value minus infinity and
cannot maximize when the primal optimum is finite.
-/

namespace RobustMDP.PhiDuality

open Set
open scoped BigOperators

variable {S : Type*} [Fintype S]

def admissible (D : S → Set ℝ) (p : S → ℝ) := ∀ i, p i ∈ D i
def mass (p : S → ℝ) := ∑ i, p i
def reward (b p : S → ℝ) := ∑ i, b i * p i
def total (f : S → ℝ → ℝ) (p : S → ℝ) := ∑ i, f i (p i)

/-- A finite conjugate is the least upper bound of its defining scalar values. -/
def conjugate (D : Set ℝ) (f : ℝ → ℝ) (y k : ℝ) : Prop :=
  IsLUB ((fun t => y*t - f t) '' D) k

def dualValues (D : S → Set ℝ) (f : S → ℝ → ℝ) (b : S → ℝ) (β : ℝ) : Set ℝ :=
  {v | ∃ (α ζ : ℝ) (k : S → ℝ), 0 ≤ α ∧ (∀ i, conjugate (D i) (f i) (ζ - α*b i) (k i)) ∧
    v = -β*α + ζ - ∑ i, k i}

private theorem mix_rows (D : S → Set ℝ) (f : S → ℝ → ℝ) (b : S → ℝ)
    (hc : ∀ i, ConvexOn ℝ (D i) (f i)) {p q : S → ℝ}
    (hp : admissible D p) (hq : admissible D q) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    ∃ z, admissible D z ∧ mass z = u*mass p + v*mass q ∧
      reward b z = u*reward b p + v*reward b q ∧ total f z ≤ u*total f p + v*total f q := by
  refine ⟨fun i => u*p i + v*q i, (fun i => (hc i).1 (hp i) (hq i) hu hv hs), ?_, ?_, ?_⟩
  · simp [mass, Finset.sum_add_distrib, Finset.mul_sum]
  · unfold reward
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · unfold total
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (hc i).2 (hp i) (hq i) hu hv hs)

private theorem sum_conjugate (f : S → ℝ → ℝ) (b p : S → ℝ) (α ζ : ℝ) :
    (∑ i, ((ζ-α*b i)*p i - f i (p i))) = ζ * mass p - α * reward b p - total f p := by
  unfold mass reward total
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem coordinate_max (D : S → Set ℝ) (h : S → ℝ → ℝ) (p : S → ℝ)
    (hp : admissible D p) (hm : ∀ q, admissible D q → total h q ≤ total h p)
    (i : S) : IsGreatest (h i '' D i) (h i (p i)) := by
  classical
  refine ⟨⟨p i, hp i, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  let q := Function.update p i t
  have hq : admissible D q := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [q] using ht
    · simpa [q, Function.update_of_ne hj] using hp j
  have hle := hm q hq
  have he : ∑ j ∈ Finset.univ.erase i, h j (q j) = ∑ j ∈ Finset.univ.erase i, h j (p j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [q, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold total at hle
  rw [← Finset.sum_erase_add _ (fun j => h j (q j)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => h j (p j)) (Finset.mem_univ i), he] at hle
  simp only [q, Function.update_self] at hle
  linarith

/-- Strong duality, including existence of finite optimal conjugates and
multipliers. The strict-cap row is normalized; the two mass perturbations
need only have finite cost on the nonnegative orthant. -/
theorem strong_duality (D : S → Set ℝ) (f : S → ℝ → ℝ) (b : S → ℝ) (β : ℝ)
    (hc : ∀ i, ConvexOn ℝ (D i) (f i))
    (p : S → ℝ) (hp : admissible D p) (hpm : mass p = 1) (hpb : reward b p ≤ β)
    (hopt : ∀ q, admissible D q → mass q = 1 → reward b q ≤ β → total f p ≤ total f q)
    (hstrict : ∃ q, admissible D q ∧ mass q = 1 ∧ reward b q < β)
    (hleft : ∃ q, admissible D q ∧ mass q < 1)
    (hright : ∃ q, admissible D q ∧ 1 < mass q) :
    IsGreatest (dualValues D f b β) (total f p) := by
  let N := {q : S → ℝ // admissible D q ∧ mass q = 1}
  have hmix : PhiSeparation.Mixing (fun q : N => reward b q) (fun q => total f q) := by
    intro x y u v hu hv huv
    obtain ⟨z,hz,hm,hr,hc'⟩ := mix_rows D f b hc x.property.1 y.property.1 u v hu hv huv
    exact ⟨⟨z,hz,by rw [hm, x.property.2, y.property.2]; linarith⟩,hr,hc'⟩
  obtain ⟨q,hq,hmq,hsq⟩ := hstrict
  obtain ⟨α,hα,hcap⟩ := PhiSeparation.inequality_support hmix
    (fun q hq => hopt q q.property.1 q.property.2 hq)
    (show ∃ q : N, reward b q < β from ⟨⟨q,hq,hmq⟩,hsq⟩)
  have hpα := hcap (⟨p,hp,hpm⟩ : N)
  change total f p ≤ total f p + α*(reward b p-β) at hpα
  have hcompl : α*(reward b p-β) = 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hpb)]
  let X := {q : S → ℝ // admissible D q}
  let L (q : X) := total f q.val + α*(reward b q.val-β)
  have hmix' : PhiSeparation.Mixing (fun q : X => mass q.val) L := by
    intro x y u v hu hv huv
    obtain ⟨z,hz,hm,hr,hzval⟩ := mix_rows D f b hc x.property y.property u v hu hv huv
    refine ⟨⟨z,hz⟩,hm,?_⟩
    change total f z + α*(reward b z-β) ≤ u*L x + v*L y
    dsimp [L]
    rw [hr]
    nlinarith [congrArg (fun t : ℝ => α*β*t) huv]
  obtain ⟨l,hl,hml⟩ := hleft
  obtain ⟨r,hr,hmr⟩ := hright
  obtain ⟨ζ,hall⟩ := PhiSeparation.equality_support hmix'
    (fun x hx => hcap (⟨x.val,x.property,hx⟩ : N))
    (show ∃ x : X, mass x.val < 1 from ⟨⟨l,hl⟩,hml⟩)
    (show ∃ x : X, 1 < mass x.val from ⟨⟨r,hr⟩,hmr⟩)
  let h (i : S) (s : ℝ) := (ζ-α*b i)*s - f i s
  have hm : ∀ z, admissible D z → total h z ≤ total h p := by
    intro z hz
    change (∑ i, ((ζ-α*b i)*z i - f i (z i))) ≤ ∑ i, ((ζ-α*b i)*p i - f i (p i))
    rw [sum_conjugate, sum_conjugate, hpm]
    have h' := hall (⟨z,hz⟩ : X)
    change total f p + ζ*(mass z-1) ≤ total f z + α*(reward b z-β) at h'
    linarith
  constructor
  · refine ⟨α, ζ, fun i => h i (p i), hα, fun i => (coordinate_max D h p hp hm i).isLUB, ?_⟩
    dsimp [h]
    rw [sum_conjugate, hpm]
    linarith
  · rintro _ ⟨a,z,k,ha,hk,rfl⟩
    have low : (∑ i, ((z-a*b i)*p i - f i (p i))) ≤ ∑ i, k i :=
      Finset.sum_le_sum fun i _ => (hk i).1 ⟨p i, hp i, rfl⟩
    rw [sum_conjugate, hpm] at low
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hpb)]

end RobustMDP.PhiDuality
