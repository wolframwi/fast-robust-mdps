import RobustMDP.QuadraticEncoder

/-! # Running sums for the coefficients in Algorithm 5

Algorithm 4 can emit newly activated indices in the same traversal that marks
its mask. Six active moments and the initial total of `a*c²` then suffice to
compute the coefficients of every piece. A state is added at most once.
-/

namespace RobustMDP.QuadraticEvents.Instance

open RobustMDP.QuadraticProfile RobustMDP.SolutionPath RobustMDP.Exact
open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Constant arithmetic from the six active moments, the fixed total of
`a*c²`, and the target mass. The result includes the affine payoff coefficients
as well as the deviation polynomial. -/
noncomputable def fromMoments (a ab ac abb abc acc total ρ : ℝ) : ℝ × ℝ × Quad :=
  let m := ab/a
  let v := (ρ-ac)/a
  let V := abb-2*m*ab + m^2*a
  let B := v*ab+abc
  let C := ((total-acc)+v^2*a)/4
  (V,B,⟨1/V,-B/V,C+B^2/(4*V)⟩)

theorem moment_coefficients (I : Instance S) (s : Finset S) :
    let D := I.D
    fromMoments (∑ i ∈ s, D.a i) (∑ i ∈ s, D.a i*D.b i) (∑ i ∈ s, D.a i*D.c i)
      (∑ i ∈ s, D.a i*(D.b i)^2) (∑ i ∈ s, D.a i*D.b i*D.c i)
      (∑ i ∈ s, D.a i*(D.c i)^2) (∑ i, D.a i*(D.c i)^2) D.ρ =
    (variance D s, offset D s, I.poly s) := by
  let D := I.D
  have var : variance D s = (∑ i ∈ s, D.a i*(D.b i)^2) -
      2*D.slope s*(∑ i ∈ s, D.a i*D.b i) + (D.slope s)^2*(∑ i ∈ s, D.a i) := by
    unfold variance
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have off : offset D s = D.intercept s*(∑ i ∈ s, D.a i*D.b i) + ∑ i ∈ s, D.a i*D.b i*D.c i := by
    unfold offset
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have out : (∑ i ∈ Finset.univ \ s, D.a i*(D.c i)^2) =
      (∑ i, D.a i*(D.c i)^2) - ∑ i ∈ s, D.a i*(D.c i)^2 :=
    eq_sub_of_add_eq (Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ) (f := fun i => D.a i*(D.c i)^2) (Finset.subset_univ s))
  simp only [fromMoments, poly, constantCoeff]
  change (_,_,({a:=_, b:=_, c:=_} : Quad)) = (variance D s, offset D s,
    ⟨1/variance D s, -offset D s / variance D s,
      ((∑ i ∈ Finset.univ \ s, D.a i*(D.c i)^2)+D.intercept s^2*(∑ i ∈ s, D.a i))/4 +
        offset D s^2/(4*variance D s)⟩)
  rw [var,off,out]
  rfl

/-- The generic update applies independently to each of the six moments. -/
theorem update_moment (D : Data S) (f : S → ℝ) (s : Finset S) :
    (∑ i ∈ s, f i) + (∑ i ∈ D.after s \ s, f i) = ∑ i ∈ D.after s, f i := by
  rw [add_comm]
  exact Finset.sum_sdiff (show s ⊆ D.after s from Finset.subset_union_left)

noncomputable def newIndices (D : Data S) : ℕ → Finset S → ℕ
  | 0, _ => 0
  | n+1, s => if 0 < D.breakpoint s then
    (D.after s \ s).card + newIndices D n (D.after s) else 0

theorem new_indices_bound (D : Data S) (n : ℕ) (s : Finset S) :
    s.card + newIndices D n s ≤ Fintype.card S := by
  induction n generalizing s with
  | zero => simpa [newIndices] using Finset.card_le_univ s
  | succ n ih =>
    rw [newIndices]
    split_ifs with h
    · have hsub : s ⊆ D.after s := Finset.subset_union_left
      have heq := Finset.card_sdiff_add_card_eq_card hsub
      have h' := ih (D.after s)
      omega
    · simpa using Finset.card_le_univ s

/-- One initial pass forms the total of `a*c²`. The initial active states
and all subsequent admissions cost at most six moment updates per state. -/
theorem moment_work (D : Data S) (n : ℕ) (s : Finset S) :
    Fintype.card S + 6*(s.card + newIndices D n s) ≤ 7*Fintype.card S := by
  have := new_indices_bound D n s
  omega

end RobustMDP.QuadraticEvents.Instance
