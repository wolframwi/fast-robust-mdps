import RobustMDP.KullbackLeibler
import RobustMDP.ConcaveSearch

/-! # The KL dual bisection and its lower certificate (Theorem 6) -/

namespace RobustMDP.KL

open scoped BigOperators
open Set Real InformationTheory
variable {S : Type*} [Fintype S] [Nonempty S]

/-- A supporting line for the dual, including at zero. -/
theorem tangent {q : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (b : S → ℝ) (β m y : ℝ) :
    dual q b β y ≤ dual q b β m + (mean b (tilted q b m) - β) * (y-m) := by
  let p := tilted q b m
  have hp := tilted_simplex hq b m
  have hn : 0 ≤ deviation (tilted q b y) p := Finset.sum_nonneg fun i _ =>
    mul_nonneg (tilted_pos hq b y i).le
      (klFun_nonneg (div_nonneg (hp.1 i) (tilted_pos hq b y i).le))
  have hz : deviation p p = 0 := by
    simp [p, deviation, (tilted_pos hq b m _).ne', klFun_one]
  have h₁ := tilted_gap hq hs hp b β m
  have h₂ := tilted_gap hq hs hp b β y
  change deviation q p - _ = deviation p p + _ at h₁
  change deviation q p - _ = deviation _ p + _ at h₂
  change _ ≤ _ + (mean b p - β) * (y-m)
  rw [hz] at h₁
  dsimp [p] at *
  linear_combination (norm := ring_nf) hn + h₁ - h₂
  exact le_rfl

omit [Nonempty S] in
/-- The contribution of any one state bounds the entire dual from above. -/
theorem state_bound {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) (i : S)
    (β α : ℝ) : dual q b β α ≤ -log (q i) - α * (β - b i) := by
  have ht : q i * exp (-α * b i) ≤ partition q b α := Finset.single_le_sum
    (f := fun j => q j * exp (-α * b j))
    (fun j _ => (mul_pos (hq j) (exp_pos _)).le) (Finset.mem_univ i)
  have hlog := Real.log_le_log (mul_pos (hq i) (exp_pos _)) ht
  rw [Real.log_mul (hq i).ne' (exp_pos _).ne', Real.log_exp] at hlog
  unfold dual
  linarith only [hlog, show α*(β-b i) = β*α + -α*b i by ring]

/-- After the stated number of decisions, the two endpoints of the
certificate enclose the primal optimum with width at most `δ`. The state
`i` may be a minimizer of `b`, and `qmin` is any positive lower bound on its
nominal probability. -/
theorem bisection_accuracy {q : S → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (b : S → ℝ) (i : S) {β ω qmin M δ : ℝ} (hβ : 0 ≤ β) (hω : 0 < ω)
    (hslack : ω ≤ β - b i) (hmin : 0 < qmin) (hmq : qmin ≤ q i)
    (hM : 0 ≤ M) (hb : ∀ j, b j ≤ M) (hδ : 0 < δ) :
    let U := -log qmin / ω
    let n := Bisection.steps (M * U) δ
    let m := (Bisection.bracket (fun a => decide (0 < mean b (tilted q b a) - β)) 0 U n).1
    ∃ p ∈ stdSimplex ℝ S, mean b p ≤ β ∧
      (∀ r ∈ stdSimplex ℝ S, mean b r ≤ β → deviation q p ≤ deviation q r) ∧
      dual q b β m ≤ deviation q p ∧ deviation q p ≤ dual q b β m + M * U / 2 ^ n ∧
      M * U / 2 ^ n ≤ δ ∧
      (∀ β' r, r ∈ stdSimplex ℝ S → mean b r ≤ β' →
        dual q b β m - m * (β' - β) ≤ deviation q r) := by
  let U := -log qmin / ω
  let n := Bisection.steps (M * U) δ
  let s := fun a => mean b (tilted q b a) - β
  have hz : dual q b β 0 = 0 := by simp [dual, partition, hs]
  obtain ⟨p, hp, hcap, α, hα, he, hleast, hmax⟩ :=
    projection_duality hq hs b (show ∃ j, b j < β from ⟨i, by linarith⟩)
  have h0 : 0 ≤ dual q b β α := hz ▸ hmax 0 le_rfl
  have hbound : α ≤ U := by
    apply (le_div_iff₀ hω).2
    have he₁ := state_bound hq b i β α
    have he₂ := Real.log_le_log hmin hmq
    have he₃ := mul_le_mul_of_nonneg_left hslack hα
    linarith
  have hd : Icc 0 U ⊆ Ici 0 := fun _ ha => ha.1
  have hinit : ∃ x ∈ Icc 0 U, ∀ a ∈ Ici 0, dual q b β a ≤ dual q b β x :=
    ⟨α, ⟨hα,hbound⟩, hmax⟩
  have ht : ∀ m ∈ Icc 0 U, ∀ a ∈ Ici 0,
      dual q b β a ≤ dual q b β m + s m * (a-m) := fun m _ a _ => tangent hq hs b β m a
  have hsup (m : ℝ) (_ : m ∈ Icc 0 U) : s m ≤ M := by
    have hh := tilted_simplex hq b m
    have h : mean b (tilted q b m) ≤ M := by
      calc
        _ ≤ ∑ j, tilted q b m j * M := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hb j) (hh.1 j)
        _ = M := by rw [← Finset.sum_mul, hh.2, one_mul]
    dsimp [s]
    linarith
  obtain ⟨x, hx, hxo, hlo, hhi⟩ := Bisection.value_interval (Ici 0) (dual q b β) s
    0 U hd hinit ht hM hsup n
  have hxe : dual q b β x = dual q b β α := le_antisymm (hmax _ hx) (hxo _ hα)
  rw [hxe, ← he] at hlo hhi
  simp only [sub_zero] at hhi
  refine ⟨p, hp, hcap, hleast, hlo, ?_, Bisection.steps_suffice hδ, ?_⟩
  · simpa only [mul_div_assoc] using hhi
  · let m := (Bisection.bracket (fun a => decide (0 < s a)) 0 U n).1
    have hm := (Bisection.preserves_max (Ici 0) (dual q b β) s 0 U hd hinit ht n).1
    intro β' r hr hβ'
    calc
      dual q b β m - m * (β' - β) = dual q b β' m := by unfold dual; ring
      _ ≤ deviation q r := weak_duality hq hs hr b hβ' hm


/-- One pass over the states computes the partition function and first
moment together. The third field counts states visited. Each visit uses
one exponential and a constant number of real arithmetic operations. -/
structure Moments where
  mass : ℝ
  weighted : ℝ
  visits : ℕ

noncomputable def moments (q b : S → ℝ) (α : ℝ) : List S → Moments
  | [] => ⟨0, 0, 0⟩
  | i::is =>
    let rest := moments q b α is
    let z := q i * exp (-α * b i)
    ⟨z + rest.mass, z * b i + rest.weighted, rest.visits + 1⟩

omit [Fintype S] [Nonempty S] in
theorem moments_spec (q b : S → ℝ) (α : ℝ) (is : List S) :
    (moments q b α is).mass = (is.map (fun i => q i * exp (-α*b i))).sum ∧
    (moments q b α is).weighted = (is.map (fun i => q i * exp (-α*b i) * b i)).sum ∧
    (moments q b α is).visits = is.length := by
  induction is with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i xs ih => simp [moments, ih.1, ih.2.1, ih.2.2]

/-- The decision in the KL bisection is implemented by a single visit per
state, with no repeated evaluation of the partition function. -/
theorem midpoint_decision {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) (β α : ℝ) :
    let z := moments q b α Finset.univ.toList
    (0 < mean b (tilted q b α) - β ↔ β * z.mass < z.weighted) ∧
      z.mass = partition q b α ∧ z.visits = Fintype.card S := by
  obtain ⟨hm, hw, hv⟩ := moments_spec q b α Finset.univ.toList
  rw [Finset.sum_map_toList] at hm hw
  refine ⟨?_, hm, by simpa using hv⟩
  rw [sub_pos, hm, hw]
  unfold mean tilted
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, lt_div_iff₀ (partition_pos hq b α)]
  rfl


/-- Compute the bracket with the one-pass midpoint test above and count all
state visits. A final evaluation of the certificate takes one further pass. -/
noncomputable def run (q b : S → ℝ) (β U : ℝ) : ℕ → (ℝ × ℝ) × ℕ
  | 0 => ((0,U),0)
  | n+1 =>
    let r := run q b β U n
    let m := (r.1.1+r.1.2)/2
    let z := moments q b m Finset.univ.toList
    (if β*z.mass < z.weighted then (m,r.1.2) else (r.1.1,m), r.2+z.visits)

theorem run_spec {q : S → ℝ} (hq : ∀ i, 0 < q i) (b : S → ℝ) (β U : ℝ) (n : ℕ) :
    run q b β U n =
      (Bisection.bracket (fun a => decide (0 < mean b (tilted q b a) - β)) 0 U n,
        n*Fintype.card S) := by
  induction n with
  | zero => simp [run, Bisection.bracket]
  | succ n ih =>
    simp only [run, ih, Bisection.bracket, Nat.succ_mul, decide_eq_true_eq]
    let r := Bisection.bracket (fun a => decide (0 < mean b (tilted q b a) - β)) 0 U n
    let m := (r.1 + r.2) / 2
    let z := moments q b m Finset.univ.toList
    change ((if β*z.mass < z.weighted then (m,r.2) else (r.1,m)), n*Fintype.card S+z.visits) =
      ((if 0 < mean b (tilted q b m) - β then (m,r.2) else (r.1,m)), _)
    have hv : z.visits = Fintype.card S := (midpoint_decision hq b β m).2.2
    rw [hv]
    by_cases h : 0 < mean b (tilted q b m) - β
    · have hy : β*z.mass < z.weighted := (midpoint_decision hq b β m).1.mp h
      simp only [if_pos h, if_pos hy]
    · have hn : ¬ β*z.mass < z.weighted := fun hx => h ((midpoint_decision hq b β m).1.mpr hx)
      simp only [if_neg h, if_neg hn]

end RobustMDP.KL
