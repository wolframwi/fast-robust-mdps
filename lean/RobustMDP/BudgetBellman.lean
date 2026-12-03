import RobustMDP.Budget
import RobustMDP.FiniteCost
import RobustMDP.Reduction

/-! # Lemma 3 for the Bellman operator in Proposition 1 -/

namespace RobustMDP.Budget

open Reduction
open scoped ENNReal NNReal BigOperators

variable {S A : Type*} [Fintype S] [Fintype A]

private noncomputable def linearPay (b : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun := rowPayoff b
  map_add' x y := by simp [rowPayoff, add_mul, Finset.sum_add_distrib]
  map_smul' t x := by simp [rowPayoff, Finset.mul_sum, mul_assoc]

private def rowEpi (d : (S → ℝ) → ℝ≥0∞) : Set ((S → ℝ) × ℝ) :=
  {z | z.1 ∈ stdSimplex ℝ S ∧ 0 ≤ z.2 ∧ d z.1 ≤ ENNReal.ofReal z.2}

private theorem convex_rowEpi {d : (S → ℝ) → ℝ≥0∞} (hc : RowConvex d) :
    Convex ℝ (rowEpi d) := by
  rintro x ⟨hx, hr, hdx⟩ y ⟨hy, hs, hdy⟩ t u ht hu htu
  change _ ∈ stdSimplex ℝ S ∧ 0 ≤ t * x.2 + u * y.2 ∧
    d (t • x.1 + u • y.1) ≤ ENNReal.ofReal (t * x.2 + u * y.2)
  refine ⟨convex_stdSimplex ℝ S hx hy ht hu htu, by positivity, ?_⟩
  rw [ENNReal.ofReal_add (mul_nonneg ht hr) (mul_nonneg hu hs),
    ENNReal.ofReal_mul ht, ENNReal.ofReal_mul hu]
  exact (hc x.1 hx y.1 hy t u ht hu htu).trans
    (add_le_add (mul_le_mul_right hdx _) (mul_le_mul_right hdy _))

private theorem row_caps_iff (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (κ : ℝ≥0) (θ : ℝ) (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    θ ∈ caps (fun a => rowEpi (d a)) (fun a => linearPay (b a)) (κ : ℝ) ↔
      totalProjection d b θ ≤ κ := by
  rw [totalProjection_le_iff d b κ θ hl]
  constructor
  · rintro ⟨p, r, hr, hk, hpay⟩
    refine ⟨p, ⟨fun a => (hr a).1, ?_⟩, hpay⟩
    change (∑ a, d a (p a)) ≤ (κ : ℝ≥0∞)
    calc
      _ ≤ ∑ a, ENNReal.ofReal (r a) := Finset.sum_le_sum fun a _ => (hr a).2.2
      _ = ENNReal.ofReal (∑ a, r a) :=
        (ENNReal.ofReal_sum_of_nonneg (fun a _ => (hr a).2.1)).symm
      _ ≤ _ := by simpa using ENNReal.ofReal_le_ofReal hk
  · rintro ⟨p, hp, hpay⟩
    obtain ⟨hfin, hsum⟩ := FiniteCost.budget_toReal
      (show (∑ a, d a (p a)) ≤ (κ : ℝ≥0∞) from hp.2)
    exact ⟨p, fun a => (d a (p a)).toReal, fun a => ⟨hp.1 a, ENNReal.toReal_nonneg,
      le_of_eq (ENNReal.ofReal_toReal (hfin a)).symm⟩, hsum, hpay⟩

/-- The sensitivity bound in the paper. The array of immediate payoffs plus
discounted continuation values is `b`; its entries are between zero and `R`. -/
theorem bellman_budget_sensitivity [Nonempty A] (b : A → S → ℝ)
    (d : A → (S → ℝ) → ℝ≥0∞) (nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hc : ∀ a, RowConvex (d a)) {k k' : ℝ≥0} (hk : 0 < k) (hkk : k ≤ k')
    {R : ℝ} (hb₀ : ∀ a s, 0 ≤ b a s) (hbR : ∀ a s, b a s ≤ R) :
    0 ≤ bellmanValue b (ambiguity d k) - bellmanValue b (ambiguity d k') ∧
    bellmanValue b (ambiguity d k) - bellmanValue b (ambiguity d k') ≤
      (1 - (k : ℝ) / (k' : ℝ)) * R := by
  have hv (j : ℝ≥0) : IsLeast
      (caps (fun a => rowEpi (d a)) (fun a => linearPay (b a)) (j : ℝ))
      (bellmanValue b (ambiguity d j)) := by
    have he : caps (fun a => rowEpi (d a)) (fun a => linearPay (b a)) (j : ℝ) =
        {θ : ℝ | totalProjection d b θ ≤ j} := Set.ext (fun θ => row_caps_iff d b j θ hl)
    rw [he]
    exact bellmanValue_isLeast b d j nom hn hz hl hc
  apply budget_sensitivity _ _ nom (fun a => convex_rowEpi (hc a))
    (fun a => ⟨hn a, le_rfl, by simp [hz]⟩) (show (0 : ℝ) < k from hk)
    (show (k : ℝ) ≤ k' from hkk) _ _ (hv k) (hv k')
  · intro a
    change (∑ s, nom a s * b a s) ≤ R
    calc
      _ ≤ ∑ s, nom a s * R := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hbR a s) ((hn a).1 s)
      _ = R := by rw [← Finset.sum_mul, (hn a).2, one_mul]
  · intro a x r hx
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hx.1.1 s) (hb₀ a s)

end RobustMDP.Budget
