import RobustMDP.PolicyRecovery

/-! # Discounted Bellman and policy evaluation operators

The fixed points here belong to the finite state, rectangular dynamic
program. The policy performance estimate uses both contractions on this
model. Identification with a path-space max-min objective is a separate
result of the cited robust-MDP literature.
-/

namespace RobustMDP.PolicyPerformance

open Set RobustMDP.Reduction
open scoped BigOperators ENNReal NNReal

variable {A S : Type*} [Fintype A] [Fintype S] [Nonempty A]

structure Model (A S : Type*) [Fintype S] where
  reward : S → A → S → ℝ
  C : S → Set (A → S → ℝ)
  nonempty : ∀ s, (C s).Nonempty
  compact : ∀ s, IsCompact (C s)
  convex : ∀ s, Convex ℝ (C s)
  stochastic : ∀ s, C s ⊆ rows A S

namespace Model
variable (M : Model A S)

def payoff (γ : ℝ) (v : S → ℝ) (s : S) (a : A) (i : S) := M.reward s a i + γ*v i
noncomputable def optimal (γ : ℝ) (v : S → ℝ) (s : S) := bellmanValue (M.payoff γ v s) (M.C s)
noncomputable def evaluation (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) (s : S) :=
  worstPayoff (M.payoff γ v s) (M.C s) (π s)

omit [Fintype A] [Nonempty A] in
private theorem row_le {γ : ℝ} (hγ : 0 ≤ γ) (v w : S → ℝ) (s : S) (a : A) (p : S → ℝ)
    (hp : p ∈ stdSimplex ℝ S) : rowPayoff (M.payoff γ v s a) p ≤
      rowPayoff (M.payoff γ w s a) p + γ*dist v w := by
  have h (i : S) := (le_abs_self (v i-w i)).trans
    (show |v i-w i| ≤ dist v w from dist_le_pi_dist v w i)
  calc
    _ ≤ ∑ i, p i * (M.payoff γ w s a i + γ*dist v w) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp.1 i)
      dsimp [payoff]
      linarith [mul_le_mul_of_nonneg_left (h i) hγ]
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp.2,one_mul,rowPayoff]

theorem optimal_lipschitz (γ : ℝ≥0) : LipschitzWith γ (M.optimal γ) := by
  have h (v w : S → ℝ) (s : S) : M.optimal γ v s ≤ M.optimal γ w s + γ*dist v w := by
    have cap (u : S → ℝ) := bellman_least_common_cap (M.payoff γ u s) (M.C s)
      (M.nonempty s) (M.convex s) (M.compact s)
    obtain ⟨p,hp,hmax⟩ := (cap w).1
    apply (cap v).2
    exact ⟨p,hp,fun a => (M.row_le γ.coe_nonneg v w s a (p a) (M.stochastic s hp a)).trans
      (add_le_add_left (hmax a) _)⟩
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (mul_nonneg γ.coe_nonneg dist_nonneg)).2
  intro s
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := h v w s
  have h2 := h w v s
  rw [dist_comm w v] at h2
  constructor <;> linarith

omit [Nonempty A] in
theorem evaluation_lipschitz (γ : ℝ≥0) (π : S → A → ℝ) (hπ : ∀ s, π s ∈ stdSimplex ℝ A) :
    LipschitzWith γ (M.evaluation γ π) := by
  have h (v w : S → ℝ) (s : S) : M.evaluation γ π v s ≤ M.evaluation γ π w s + γ*dist v w := by
    let F := fun (u : S → ℝ) (p : A → S → ℝ) => mixedPayoff (M.payoff γ u s) p (π s)
    have hc (u : S → ℝ) : Continuous (F u) := by unfold F mixedPayoff rowPayoff; fun_prop
    obtain ⟨p,hp,hmin⟩ := (M.compact s).exists_isMinOn (M.nonempty s) (hc w).continuousOn
    have he : M.evaluation γ π w s = F w p := IsLeast.csInf_eq
      ⟨⟨p,hp,rfl⟩,fun _ ⟨q,hq,e⟩ => e ▸ (isMinOn_iff.1 hmin q hq)⟩
    rw [he]
    calc
      _ ≤ F v p := csInf_le ((M.compact s).image (hc v)).bddBelow ⟨p,hp,rfl⟩
      _ ≤ ∑ a, π s a * (rowPayoff (M.payoff γ w s a) (p a) + γ*dist v w) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (M.row_le γ.coe_nonneg v w s a (p a) (M.stochastic s hp a)) ((hπ s).1 a)
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,(hπ s).2,
          one_mul,F,mixedPayoff]
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (mul_nonneg γ.coe_nonneg dist_nonneg)).2
  intro s
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := h v w s
  have h2 := h w v s
  rw [dist_comm w v] at h2
  constructor <;> linarith

theorem evaluation_le_optimal (γ : ℝ) (π : S → A → ℝ) (hπ : ∀ s, π s ∈ stdSimplex ℝ A)
    (v : S → ℝ) (s : S) : M.evaluation γ π v s ≤ M.optimal γ v s := by
  obtain ⟨p,hp,hcap⟩ := (bellman_least_common_cap (M.payoff γ v s) (M.C s)
    (M.nonempty s) (M.convex s) (M.compact s)).1
  have hc : Continuous (fun q => mixedPayoff (M.payoff γ v s) q (π s)) := by
    unfold mixedPayoff rowPayoff; fun_prop
  calc
    _ ≤ mixedPayoff (M.payoff γ v s) p (π s) :=
      csInf_le ((M.compact s).image hc).bddBelow ⟨p,hp,rfl⟩
    _ ≤ ∑ a, π s a * M.optimal γ v s := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hcap a) ((hπ s).1 a)
    _ = _ := by rw [← Finset.sum_mul,(hπ s).2,one_mul]

omit [Nonempty A] in
theorem evaluation_monotone {γ : ℝ} (hγ : 0 ≤ γ) (π : S → A → ℝ) (hπ : ∀ s, π s ∈ stdSimplex ℝ A) :
    Monotone (M.evaluation γ π) := by
  intro v w h s
  let F := fun (u : S → ℝ) (p : A → S → ℝ) => mixedPayoff (M.payoff γ u s) p (π s)
  have hc (u : S → ℝ) : Continuous (F u) := by unfold F mixedPayoff rowPayoff; fun_prop
  apply le_csInf ((M.nonempty s).image _)
  rintro _ ⟨p,hp,rfl⟩
  calc
    _ ≤ F v p := csInf_le ((M.compact s).image (hc v)).bddBelow ⟨p,hp,rfl⟩
    _ ≤ F w p := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ((hπ s).1 a)
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ ((M.stochastic s hp a).1 i)
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (h i) hγ)

/-- The robust Bellman and fixed-policy operators have unique discounted
fixed points. A policy that is ξ-accurate at a value iterate within η of
the Bellman fixed point incurs the stated performance loss. -/
theorem policy_performance [Nonempty S] (γ : ℝ≥0) (hγ : γ < 1) (π : S → A → ℝ)
    (hπ : ∀ s, π s ∈ stdSimplex ℝ A) :
    let hB : ContractingWith γ (M.optimal γ) := ⟨hγ,M.optimal_lipschitz γ⟩
    let hP : ContractingWith γ (M.evaluation γ π) := ⟨hγ,M.evaluation_lipschitz γ π hπ⟩
    let V := hB.fixedPoint (M.optimal γ)
    let W := hP.fixedPoint (M.evaluation γ π)
    ∀ (v : S → ℝ) (η ξ : ℝ), dist v V ≤ η → (∀ s, M.optimal γ v s - M.evaluation γ π v s ≤ ξ) →
      dist V W ≤ (2*γ*η+ξ)/(1-γ) := by
  intro hB hP V W v η ξ hv ha
  have g := M.evaluation_le_optimal γ π hπ v
  have hξ : dist (M.optimal γ v) (M.evaluation γ π v) ≤ max ξ 0 := by
    apply (dist_pi_le_iff (le_max_right _ _)).2
    intro s
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (g s))]
    exact (ha s).trans (le_max_left _ _)
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  rw [max_eq_left ((sub_nonneg.mpr (g s)).trans (ha s))] at hξ
  have e : M.optimal γ V = V := hB.fixedPoint_isFixedPt
  have r : dist V (M.evaluation γ π V) ≤ 2*γ*η+ξ := calc
    _ = dist (M.optimal γ V) (M.evaluation γ π V) := by rw [e]
    _ ≤ dist (M.optimal γ V) (M.optimal γ v) + dist (M.optimal γ v) (M.evaluation γ π v) +
        dist (M.evaluation γ π v) (M.evaluation γ π V) := dist_triangle4 _ _ _ _
    _ ≤ _ := by
      have h1 := hB.dist_le_mul V v
      rw [dist_comm V v] at h1
      linarith [hP.dist_le_mul v V, mul_le_mul_of_nonneg_left hv γ.coe_nonneg]
  exact (hP.dist_fixedPoint_le V).trans (div_le_div_of_nonneg_right r hP.one_sub_K_pos.le)

end Model

omit [Fintype A] [Nonempty A] in
/-- Averaging the pointwise value loss over an arbitrary initial state
distribution preserves a sup-norm performance guarantee. -/
theorem initial_distribution_bound (q V W : S → ℝ) (hq : q ∈ stdSimplex ℝ S) :
    |rowPayoff V q - rowPayoff W q| ≤ dist V W := by
  have h (v w : S → ℝ) : rowPayoff v q - rowPayoff w q ≤ dist v w := calc
    _ = ∑ i, q i*(v i-w i) := by simp [rowPayoff,mul_sub,Finset.sum_sub_distrib]
    _ ≤ ∑ i, q i*dist v w := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((le_abs_self (v i-w i)).trans (show |v i-w i| ≤ dist v w from dist_le_pi_dist v w i)) (hq.1 i)
    _ = _ := by rw [← Finset.sum_mul,hq.2,one_mul]
  exact abs_sub_le_iff.2 ⟨h V W,by simpa [dist_comm W V] using h W V⟩

end RobustMDP.PolicyPerformance
