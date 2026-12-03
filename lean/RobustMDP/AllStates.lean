import RobustMDP.ApproxPolicy
import RobustMDP.Selection
import RobustMDP.ExactPolicy

/-! Lifting the statewise Bellman algorithms of Theorems 1 and 2 to a vector
in the sup norm. Work is summed over states, as in one full Bellman update. -/

open scoped ENNReal NNReal BigOperators
open RobustMDP.Reduction

namespace RobustMDP.AllStates

variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]

/-- One projection oracle call per action at each tested cap. The statewise
budgets and nominal kernels may differ. -/
theorem inexact_update (b nom : S → A → S → ℝ) (d : S → A → (S → ℝ) → ℝ≥0∞)
    (k : S → ℝ≥0) (hk : ∀ s, 0 < k s) (hn : ∀ s a, nom s a ∈ stdSimplex ℝ S)
    (hz : ∀ s a, d s a (nom s a) = 0)
    (hl : ∀ s a, LowerSemicontinuousOn (d s a) (stdSimplex ℝ S))
    (hc : ∀ s a, RowConvex (d s a)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hb₀ : ∀ s a i, 0 ≤ b s a i) (hbR : ∀ s a i, b s a i ≤ R) (L : S → ℝ)
    (hL₀ : ∀ s, 0 ≤ L s) (hL : ∀ s, L s ≤ bellmanValue (b s) (ambiguity (d s) (k s)))
    (oracle : S → A → ℝ → Option (ℝ × ℝ))
    (ho : ∀ s a t, Inexact.Bounds (projection (d s a) (b s a) t)
      (ε * k s / ((Fintype.card A : ℝ) * (2*R + ε))) (oracle s a t)) :
    let test := fun s t => Inexact.decideCap (k s) (Inexact.combine (fun a => oracle s a t))
    let n := Bisection.steps R ε
    let out := fun s => Inexact.search (test s) (L s) R (Bisection.steps (R - L s) ε)
    let optimum := fun s => bellmanValue (b s) (ambiguity (d s) (k s))
    ‖(fun s => (out s).1) - optimum‖ ≤ ε ∧
      (∑ s, (out s).2 * Fintype.card A) ≤ Fintype.card S * (n * Fintype.card A) := by
  let result := fun s => Inexact.bellman_search (d s) (b s) (nom s) (hn s) (hz s) (hl s)
    (hc s) (k s) (hk s) hε hR (hb₀ s) (hbR s) (hL₀ s) (hL s) (oracle s) (ho s)
  constructor
  · apply (pi_norm_le_iff_of_nonneg hε.le).2
    intro s
    exact (result s).1
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => (result s).2)

open Exact ExactPolicy Exact.Selection

/-- Compute one exact update using the supplied reward bound as upper cap.
The second component measures the inputs inspected by the breakpoint search. -/
noncomputable def exactOut (p : A → Profile) (k R : ℝ) : ℝ × ℕ :=
  let lower := fun a => (p a).lower
  let merged := merge (Finset.univ.toList.map (fun a => ((p a).first,(p a).events)))
  solve linearMedian merged.1 merged.2 k (lower (maxIndex lower)) R

/-- Theorem 2 with the deterministic selector and a single bound for all states.
Every action supplies its first polynomial and successive coefficient changes.
Continuity at a supplied transition means its coefficient difference vanishes
there. The production cost of those pieces is the oracle cost in the theorem. -/
theorem exact_update [DecidableEq A] (d : S → A → (S → ℝ) → ℝ≥0∞) (b nom : S → A → S → ℝ)
    (k : S → ℝ≥0) (hk : ∀ s, 0 < k s) (hn : ∀ s a, nom s a ∈ stdSimplex ℝ S)
    (hz : ∀ s a, d s a (nom s a) = 0)
    (hl : ∀ s a, LowerSemicontinuousOn (d s a) (stdSimplex ℝ S))
    (hc : ∀ s a, RowConvex (d s a)) (R : ℝ) (hR : ∀ s a, rowPayoff (b s a) (nom s a) ≤ R)
    (p : S → A → Profile) (hp : ∀ s, Represents (d s) (b s) (p s))
    (hj : ∀ s a e, e ∈ (p s a).events → e.delta.eval e.atCap = 0)
    (preprocessing : S → A → ℕ) (g N : ℕ) (hg : ∀ s a, preprocessing s a ≤ g)
    (hN : ∀ s a, (p s a).events.length + 1 ≤ N) :
    let out := fun s => exactOut (p s) (k s) R
    let policy := fun s => recoveredPolicy (p s) (out s).1
    let selector := fun s =>
      let merged := merge (Finset.univ.toList.map (fun a => ((p s a).first, (p s a).events)))
      let l := fun a => (p s a).lower
      solvePivotWork merged.1 merged.2 (k s) (l (maxIndex l)) R
    (∀ s, (out s).1 = bellmanValue (b s) (ambiguity (d s) (k s)) ∧
      policy s ∈ stdSimplex ℝ A ∧ worstPayoff (b s) (ambiguity (d s) (k s)) (policy s) = (out s).1) ∧
    (∑ s, ((∑ a, preprocessing s a) + 6*(out s).2 + selector s +
      12*(∑ a, ((p s a).events.length+1)) + 1)) ≤
      Fintype.card S * Fintype.card A * (g + 84*N + 1) := by
  let res := fun s => exact_update_to_cap linearMedian (d s) (b s) (k s) (hk s) (nom s)
    (hn s) (hz s) (hl s) (hc s) (p s) (hp s) (hj s) R (hR s)
  constructor
  · exact fun s => ⟨(res s).1, (res s).2.1, (res s).2.2.1⟩
  · let visits := fun s => (exactOut (p s) (k s) R).2
    let selectWork := fun s =>
      let merged := merge (Finset.univ.toList.map (fun a => ((p s a).first, (p s a).events)))
      let l := fun a => (p s a).lower
      solvePivotWork merged.1 merged.2 (k s) (l (maxIndex l)) R
    have one (s : S) :
        (∑ a, preprocessing s a) + 6*visits s + selectWork s +
          12*(∑ a, ((p s a).events.length+1)) + 1 ≤
          Fintype.card A * (g + 84*N + 1) := by
      have hv : visits s ≤ 2*∑ a, (p s a).events.length := (res s).2.2.2
      have hsel : selectWork s ≤ 30 * visits s := solve_pivot_work ..
      have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hg s a)
      have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hN s a)
      have h₃ := Finset.sum_le_sum (s := Finset.univ)
        (fun a _ => (Nat.le_succ (p s a).events.length).trans (hN s a))
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂ h₃
      have ha : 0 < Fintype.card A := Fintype.card_pos
      nlinarith only [hv,hsel,h₁,h₂,h₃,ha]
    simpa [Nat.mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun s _ => one s)

end RobustMDP.AllStates
