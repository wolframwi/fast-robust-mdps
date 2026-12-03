import RobustMDP.Reduction

/-! The convex, monotone aggregate in Remark 1. Compactness follows by projecting
the closed row epigraphs restricted to a common aggregate sublevel. -/

open Set
open scoped ENNReal NNReal

namespace RobustMDP.GeneralBudget

open Reduction
variable {A S : Type*} [Fintype A] [Fintype S]

def feasible (G : (A → ℝ≥0∞) → ℝ≥0∞) (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0) :
    Set (A → S → ℝ) :=
  {p | (∀ a, p a ∈ stdSimplex ℝ S) ∧ G (fun a => d a (p a)) ≤ κ}

def Jensen (G : (A → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ x y : A → ℝ≥0∞, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t + u = 1 →
    G (fun a => ENNReal.ofReal t * x a + ENNReal.ofReal u * y a) ≤
      ENNReal.ofReal t * G x + ENNReal.ofReal u * G y

omit [Fintype A] in
theorem convex_feasible (G : (A → ℝ≥0∞) → ℝ≥0∞) (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0)
    (hmon : Monotone G) (hj : Jensen G) (hc : ∀ a, RowConvex (d a)) :
    Convex ℝ (feasible G d κ) := by
  intro p hp q hq t u ht hu htu
  refine ⟨fun a => convex_stdSimplex ℝ S (hp.1 a) (hq.1 a) ht hu htu, ?_⟩
  calc
    _ ≤ G (fun a => ENNReal.ofReal t * d a (p a) + ENNReal.ofReal u * d a (q a)) :=
      hmon (fun a => hc a _ (hp.1 a) _ (hq.1 a) t u ht hu htu)
    _ ≤ _ := hj _ _ t u ht hu htu
    _ ≤ ENNReal.ofReal t * κ + ENNReal.ofReal u * κ :=
      add_le_add (mul_le_mul_right hp.2 _) (mul_le_mul_right hq.2 _)
    _ = κ := by rw [← add_mul, ← ENNReal.ofReal_add ht hu, htu]; simp

omit [Fintype A] in
theorem compact_feasible (G : (A → ℝ≥0∞) → ℝ≥0∞) (d : A → (S → ℝ) → ℝ≥0∞) (κ : ℝ≥0)
    (hmon : Monotone G) (hG : LowerSemicontinuous G)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    IsCompact (feasible G d κ) := by
  let W : Set ((A → S → ℝ) × (A → ℝ≥0∞)) :=
    (⋂ a, {z | z.1 a ∈ stdSimplex ℝ S ∧ d a (z.1 a) ≤ z.2 a}) ∩
      Prod.snd ⁻¹' (G ⁻¹' Iic (κ : ℝ≥0∞))
  have hclosed : IsClosed W := by
    apply IsClosed.inter _ ((hG.isClosed_preimage κ).preimage continuous_snd)
    apply isClosed_iInter
    intro a
    have he := (lowerSemicontinuousOn_iff_isClosed_epigraph (isClosed_stdSimplex ℝ S)).1 (hl a)
    exact he.preimage (f := fun z : (A → S → ℝ) × (A → ℝ≥0∞) => (z.1 a, z.2 a))
      (by fun_prop)
  have hrows : IsCompact (rows A S) := isCompact_pi_infinite (fun _ => isCompact_stdSimplex ℝ S)
  have hk : IsCompact W := (hrows.prod (isCompact_univ (X := A → ℝ≥0∞))).of_isClosed_subset hclosed
    (fun z hz => ⟨fun a => ((Set.mem_iInter.mp hz.1) a).1, Set.mem_univ _⟩)
  have him : Prod.fst '' W = feasible G d κ := by
    ext p
    constructor
    · rintro ⟨⟨p,x⟩, hz, rfl⟩
      have hr := Set.mem_iInter.mp hz.1
      exact ⟨fun a => (hr a).1, (hmon (fun a => (hr a).2)).trans hz.2⟩
    · rintro ⟨hp,hk'⟩
      exact ⟨⟨p, fun a => d a (p a)⟩, ⟨Set.mem_iInter.mpr (fun a => ⟨hp a, le_rfl⟩), hk'⟩, rfl⟩
  rw [← him]
  exact hk.image continuous_fst

theorem aggregate_reduction [Nonempty A] (G : (A → ℝ≥0∞) → ℝ≥0∞)
    (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ) (κ : ℝ≥0)
    (hmon : Monotone G) (hG : LowerSemicontinuous G) (hj : Jensen G) (h0 : G 0 = 0)
    (hfinite : ∀ x, G x < ⊤ → ∀ a, x a < ⊤) (hn : ∀ a, nom a ∈ stdSimplex ℝ S)
    (hz : ∀ a, d a (nom a) = 0) (hc : ∀ a, RowConvex (d a))
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) :
    IsLeast {θ : ℝ | G (fun a => projection (d a) (b a) θ) ≤ κ}
      (bellmanValue b (feasible G d κ)) := by
  have hnC : (feasible G d κ).Nonempty := by
    refine ⟨nom, hn, ?_⟩
    simpa only [hz, ← Pi.zero_def, h0] using (bot_le : (0 : ℝ≥0∞) ≤ κ)
  have h := bellman_least_common_cap b _ hnC (convex_feasible G d κ hmon hj hc)
    (compact_feasible G d κ hmon hG hl)
  have he : {θ : ℝ | G (fun a => projection (d a) (b a) θ) ≤ κ} =
      {θ : ℝ | ∃ p ∈ feasible G d κ, ∀ a, rowPayoff (b a) (p a) ≤ θ} := by
    ext θ
    constructor
    · intro hcap
      choose p hp hd using fun a => projection_attained (hl a)
        (hfinite _ (lt_of_le_of_lt hcap ENNReal.coe_lt_top) a)
      refine ⟨p, ⟨fun a => (hp a).1, ?_⟩, fun a => (hp a).2⟩
      simpa only [hd] using hcap
    · rintro ⟨p,hp,hcap⟩
      exact (hmon fun a => projection_le_cost ⟨hp.1 a, hcap a⟩).trans hp.2
  rw [he]
  exact h

end RobustMDP.GeneralBudget
