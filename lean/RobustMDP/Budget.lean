import Mathlib

/-! # Appendix A. Sensitivity with respect to the shared budget

A row's finite epigraph consists of pairs of an admissible transition row
and a real upper bound on its deviation. A row of infinite deviation has no
such upper bound. For the paper take `E = S → ℝ`, restrict each epigraph to
the probability simplex, and let `pay a` be the linear expected payoff.
-/

namespace RobustMDP.Budget

open scoped BigOperators

variable {A E : Type*} [Fintype A] [AddCommGroup E] [Module ℝ E]

/-- Caps simultaneously achievable by all actions at the specified budget. -/
def caps (epi : A → Set (E × ℝ)) (pay : A → E →ₗ[ℝ] ℝ) (k : ℝ) : Set ℝ :=
  {c | ∃ (p : A → E) (d : A → ℝ),
    (∀ a, (p a, d a) ∈ epi a) ∧ (∑ a, d a) ≤ k ∧ ∀ a, pay a (p a) ≤ c}

theorem caps_mono (epi : A → Set (E × ℝ)) (pay : A → E →ₗ[ℝ] ℝ)
    {k k' : ℝ} (hk : k ≤ k') : caps epi pay k ⊆ caps epi pay k' := by
  rintro c ⟨p, d, hrow, hsum, hpay⟩
  exact ⟨p, d, hrow, hsum.trans hk, hpay⟩

/-- Mixing every action row with its nominal row uses at most a fraction
`t` of the old budget and gives an explicit cap at the smaller budget. -/
theorem mix_cap (epi : A → Set (E × ℝ)) (pay : A → E →ₗ[ℝ] ℝ)
    (nom : A → E) (hconv : ∀ a, Convex ℝ (epi a))
    (hnom : ∀ a, (nom a, (0 : ℝ)) ∈ epi a)
    {R t k' c : ℝ} (hR : ∀ a, pay a (nom a) ≤ R)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : c ∈ caps epi pay k') :
    t * c + (1 - t) * R ∈ caps epi pay (t * k') := by
  obtain ⟨p, d, hrow, hsum, hcap⟩ := hc
  refine ⟨fun a => t • p a + (1 - t) • nom a, fun a => t * d a, ?_, ?_, ?_⟩
  · intro a
    have h := hconv a (hrow a) (hnom a) ht (sub_nonneg.mpr ht')
      (show t + (1 - t) = 1 by ring)
    change (t • p a + (1 - t) • nom a, t * d a + (1 - t) * 0) ∈ epi a at h
    simpa using h
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum ht
  · intro a
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcap a) ht)
      (mul_le_mul_of_nonneg_left (hR a) (sub_nonneg.mpr ht'))

/-- Lemma 3 for the least feasible caps. Proposition 1 identifies those
caps with the two robust Bellman values. The hypotheses on the epigraphs
encode convexity and zero deviation at the nominal rows. -/
theorem budget_sensitivity [Nonempty A]
    (epi : A → Set (E × ℝ)) (pay : A → E →ₗ[ℝ] ℝ) (nom : A → E)
    (hconv : ∀ a, Convex ℝ (epi a)) (hnom : ∀ a, (nom a, (0 : ℝ)) ∈ epi a)
    {k k' R v v' : ℝ} (hk : 0 < k) (hkk : k ≤ k')
    (hR : ∀ a, pay a (nom a) ≤ R)
    (hpos : ∀ a x d, (x, d) ∈ epi a → 0 ≤ pay a x)
    (hv : IsLeast (caps epi pay k) v) (hv' : IsLeast (caps epi pay k') v') :
    0 ≤ v - v' ∧ v - v' ≤ (1 - k / k') * R := by
  have hk' : 0 < k' := lt_of_lt_of_le hk hkk
  have ht : 0 ≤ k / k' := div_nonneg hk.le hk'.le
  have ht' : k / k' ≤ 1 := (div_le_one hk').2 hkk
  have hmix := mix_cap epi pay nom hconv hnom hR ht ht' hv'.1
  rw [div_mul_cancel₀ k hk'.ne'] at hmix
  have hupper := hv.2 hmix
  have horder := hv'.2 (caps_mono epi pay hkk hv.1)
  obtain ⟨p, d, hrow, _, hcap⟩ := hv'.1
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have hv'pos := (hpos a (p a) (d a) (hrow a)).trans (hcap a)
  have hscale := mul_le_mul_of_nonneg_right ht' hv'pos
  constructor <;> linarith

end RobustMDP.Budget
