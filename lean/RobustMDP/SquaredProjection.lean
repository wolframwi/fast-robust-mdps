import RobustMDP.WaterLevel

/-!
# The two equations for the weighted squared projection

Coordinates are indexed by an arbitrary finite nonempty state type. In the
manuscript's notation, `a i = σ i ^ (-2)`, `c i = 2 * σ i ^ 2 * p̄ i`,
`ρ = 2`, and the target of the second equation is `2 * β`.
-/

namespace RobustMDP.SquaredProjection

open scoped BigOperators
open RobustMDP.WaterLevel

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def payoffMass (a b c : ι → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, b i * (a i * max (y - b i * x + c i) 0)

/-- Solvability of the two nonlinear equations, including the endpoint
where the payoff cap equals the minimum payoff. -/
theorem exists_multipliers
    (a b c : ι → ℝ) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i)
    (ρ : ℝ) (hρ : 0 < ρ) (hnormal : ∑ i, a i * c i = ρ)
    (j : ι) (hmin : ∀ i, b j ≤ b i) (target : ℝ)
    (hlo : b j * ρ ≤ target) (hhi : target ≤ ∑ i, b i * (a i * c i)) :
    ∃ x y : ℝ, 0 ≤ x ∧ mass a b c x y = ρ ∧ payoffMass a b c x y = target := by
  classical
  let g := level a b c ha ρ hρ
  let F := fun x => payoffMass a b c x (g x)
  have hsol (x : ℝ) : mass a b c x (g x) = ρ := level_solves a b c ha ρ hρ x
  have hzero : g 0 = 0 := by
    apply (unique_level a b c ha ρ hρ 0).unique (hsol 0)
    simpa [mass, fun i => max_eq_left (hc i)] using hnormal
  have hFzero : F 0 = ∑ i, b i * (a i * c i) := by
    simp [F, payoffMass, hzero, fun i => max_eq_left (hc i)]
  let v := (ρ - a j * c j) / a j
  have hg (x : ℝ) : g x ≤ b j * x + v := by
    have bound := (level_envelope a b c ha ρ hρ x).1 {j} (by simp)
    have hslope : a j * b j / a j = b j := by field_simp [(ha j).ne']
    simpa [g, line, v, hslope] using bound
  let threshold (i : ι) := max 0 ((v + c i) / (b i - b j))
  let L := ∑ i, threshold i
  have hpos (i : ι) : 0 ≤ threshold i := le_max_left _ _
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hpos i
  have hcoord (i : ι) (hi : b i ≠ b j) : max (g L - b i * L + c i) 0 = 0 := by
    have hd : 0 < b i - b j := sub_pos.mpr (lt_of_le_of_ne (hmin i) (Ne.symm hi))
    have hterm : threshold i ≤ L := Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_univ i)
    have hx : v + c i ≤ L * (b i - b j) :=
      (div_le_iff₀ hd).mp ((le_max_right _ _).trans hterm)
    apply max_eq_right
    nlinarith only [hg L, hx]
  have hFL : F L = b j * ρ := by
    rw [← hsol L]
    unfold F payoffMass mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b i = b j
    · rw [hi]
    · simp [hcoord i hi]
  have hcont : Continuous F := by
    have hgcont : Continuous g := level_continuous a b c ha ρ hρ
    unfold F payoffMass
    fun_prop
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc' hL hcont.continuousOn
    (show target ∈ Set.Icc (F L) (F 0) by simpa [hFL, hFzero] using And.intro hlo hhi)
  exact ⟨x, g x, hx.1, hsol x, heq⟩

noncomputable def coordinate (w q z : ℝ) : ℝ :=
  max (2*w*q-z) 0 / (2*w)

noncomputable def dualTerm (w q z : ℝ) : ℝ :=
  q * min z (2*w*q) - (min z (2*w*q))^2 / (4*w)

omit [Fintype ι] [Nonempty ι] in
private theorem scalar_bound {w q z r : ℝ} (hw : 0 < w) (hr : 0 ≤ r) :
    dualTerm w q z ≤ w*(r-q)^2 + z*r := by
  by_cases hz : z ≤ 2*w*q
  · simp only [dualTerm, min_eq_left hz]
    calc
      _ ≤ q*z-z^2/(4*w) + w*(r-(q-z/(2*w)))^2 := by
        linarith only [mul_nonneg hw.le (sq_nonneg (r-(q-z/(2*w))))]
      _ = _ := by field_simp; ring
  · have h := le_of_not_ge hz
    simp only [dualTerm, min_eq_right h]
    have heq : q*(2*w*q) - (2*w*q)^2/(4*w) = w*q^2 := by field_simp; ring
    rw [heq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hr, mul_nonneg hw.le (sq_nonneg r)]

omit [Fintype ι] [Nonempty ι] in
private theorem scalar_equal {w q z : ℝ} (hw : 0 < w) :
    dualTerm w q z = w*(coordinate w q z-q)^2 + z*coordinate w q z := by
  by_cases hz : z ≤ 2*w*q
  · simp only [dualTerm, coordinate, min_eq_left hz, max_eq_left (sub_nonneg.mpr hz)]
    field_simp; ring
  · have h := le_of_not_ge hz
    simp only [dualTerm, coordinate, min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    field_simp; ring

noncomputable def cost (w q p : ι → ℝ) : ℝ := ∑ i, w i*(p i-q i)^2
noncomputable def payoff (b p : ι → ℝ) : ℝ := ∑ i, b i*p i

/-- An attained optimal value of the weighted squared projection. -/
def IsValue (w q b : ι → ℝ) (β value : ℝ) : Prop :=
  (∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ payoff b p ≤ β ∧ cost w q p = value) ∧
    ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → payoff b p ≤ β → value ≤ cost w q p

noncomputable def row (w q b : ι → ℝ) (x y : ℝ) (i : ι) : ℝ :=
  coordinate (w i) (q i) (b i*x-y)

noncomputable def dualValue (w q b : ι → ℝ) (β x y : ℝ) : ℝ :=
  -β*x + y + ∑ i, dualTerm (w i) (q i) (b i*x-y)

omit [Nonempty ι] in
private theorem sum_stationarity (w q b p : ι → ℝ) (x y : ℝ) (hp : (∑ i, p i) = 1) :
    (∑ i, (w i*(p i-q i)^2 + (b i*x-y)*p i)) = cost w q p + x*payoff b p - y := by
  calc
    _ = (∑ i, w i*(p i-q i)^2) + (∑ i, x*(b i*p i)) - ∑ i, y*p i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hp]; simp [cost, payoff]

omit [Nonempty ι] in
theorem candidate_attains (w q b : ι → ℝ) (hw : ∀ i, 0 < w i) (β x y : ℝ)
    (hnorm : (∑ i, row w q b x y i) = 1) (hpay : payoff b (row w q b x y) = β) :
    cost w q (row w q b x y) = dualValue w q b β x y := by
  have he : (∑ i, dualTerm (w i) (q i) (b i*x-y)) = cost w q (row w q b x y) + x*β-y := by
    rw [← hpay, ← sum_stationarity w q b _ x y hnorm]
    exact Finset.sum_congr rfl (fun i _ => scalar_equal (hw i))
  unfold dualValue
  rw [he]
  ring

omit [Nonempty ι] in
theorem value_of_nonnegative_parameters (w q b : ι → ℝ) (hw : ∀ i, 0 < w i)
    (β x y : ℝ) (hx : 0 ≤ x) (hnorm : (∑ i, row w q b x y i) = 1)
    (hpay : payoff b (row w q b x y) = β) :
    IsValue w q b β (dualValue w q b β x y) := by
  let p := row w q b x y
  have hp (i : ι) : 0 ≤ p i :=
    div_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (hw i).le)
  refine ⟨⟨p, hp, hnorm, hpay.le, candidate_attains w q b hw β x y hnorm hpay⟩, ?_⟩
  intro r hr hrn hrb
  have hweak : (∑ i, dualTerm (w i) (q i) (b i*x-y)) ≤ cost w q r+x*payoff b r-y := by
    rw [← sum_stationarity w q b r x y hrn]
    exact Finset.sum_le_sum (fun i _ => scalar_bound (hw i) (hr i))
  unfold dualValue
  linarith only [hweak, mul_le_mul_of_nonneg_left hrb hx]

omit [Nonempty ι] in
theorem value_of_parameters (w q b : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hq : ∀ i, 0 ≤ q i) (hn : (∑ i, q i) = 1)
    (β x y : ℝ) (hβ : β < payoff b q)
    (hnorm : (∑ i, row w q b x y i) = 1) (hpay : payoff b (row w q b x y) = β) :
    IsValue w q b β (dualValue w q b β x y) := by
  let p := row w q b x y
  let D := ∑ i, dualTerm (w i) (q i) (b i*x-y)
  have hp (i : ι) : 0 ≤ p i :=
    div_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (hw i).le)
  have weak (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hrnorm : (∑ i, r i) = 1) :
      D ≤ cost w q r + x*payoff b r - y := by
    rw [← sum_stationarity w q b r x y hrnorm]
    exact Finset.sum_le_sum fun i _ => scalar_bound (hw i) (hr i)
  have tight : D = cost w q p + x*β - y := by
    rw [← hpay, ← sum_stationarity w q b p x y hnorm]
    exact Finset.sum_congr rfl (fun i _ => scalar_equal (hw i))
  have hnom := weak q hq hn
  have hzero : cost w q q = 0 := by simp [cost]
  have hcost : 0 ≤ cost w q p := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have hx : 0 ≤ x := by
    by_contra! hneg
    nlinarith only [tight, hnom, hzero, hcost, mul_neg_of_neg_of_pos hneg (sub_pos.mpr hβ)]
  have hval : cost w q p = dualValue w q b β x y := by
    change cost w q p = -β*x+y+D
    linarith only [tight]
  refine ⟨⟨p, hp, hnorm, hpay.le, hval⟩, ?_⟩
  intro r hr hrnorm hrpay
  rw [← hval]
  linarith only [weak r hr hrnorm, tight, mul_le_mul_of_nonneg_left hrpay hx]

omit [Nonempty ι] in
theorem nominal_value (w q b : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hq : ∀ i, 0 ≤ q i) (hn : (∑ i, q i) = 1)
    (β : ℝ) (hpay : payoff b q ≤ β) : IsValue w q b β 0 := by
  exact ⟨⟨q, hq, hn, hpay, by simp [cost]⟩,
    fun r _ _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)⟩

omit [Nonempty ι] in
theorem rescale (w q b : ι → ℝ) (x y : ℝ) :
    mass (fun i => 1/w i) b (fun i => 2*w i*q i) x y = 2*∑ i, row w q b x y i ∧
    payoffMass (fun i => 1/w i) b (fun i => 2*w i*q i) x y =
      2*payoff b (row w q b x y) := by
  have point (i : ι) : (1/w i)*max (y-b i*x+2*w i*q i) 0 = 2*row w q b x y i := by
    have heq : y-b i*x+2*w i*q i = 2*w i*q i-(b i*x-y) := by ring
    rw [heq]
    unfold row coordinate
    ring
  constructor
  · unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => point i)
  · unfold payoffMass payoff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [point]
    ring

/-- The equations are written literally with their two right-hand sides, 2 and 2β.
Here `w i` is the squared positive diagonal weight σᵢ². -/
def Equations (w q b : ι → ℝ) (β x y : ℝ) : Prop :=
  mass (fun i => 1/w i) b (fun i => 2*w i*q i) x y = 2 ∧
    payoffMass (fun i => 1/w i) b (fun i => 2*w i*q i) x y = 2*β

/-- Proposition 3. Feasibility is expressed as the existence of a state with
payoff at most the cap. The second branch allows every real parameter pair that
solves the equations, including pairs with no sign assumed in the premise. -/
theorem squared_projection (w q b : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hq : ∀ i, 0 ≤ q i) (hn : (∑ i, q i) = 1)
    (β : ℝ) (hfeas : ∃ i, b i ≤ β) :
    (payoff b q ≤ β → IsValue w q b β 0) ∧
    (β < payoff b q →
      (∃ x y, 0 ≤ x ∧ Equations w q b β x y) ∧
      ∀ x y, Equations w q b β x y → IsValue w q b β (dualValue w q b β x y)) := by
  classical
  refine ⟨nominal_value w q b hw hq hn β, ?_⟩
  intro hβ
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
  obtain ⟨i, hi⟩ := hfeas
  have hcap : b j ≤ β := (hj i (Finset.mem_univ _)).trans hi
  have hunit (i : ι) : (1/w i)*(2*w i*q i) = 2*q i := by field_simp [(hw i).ne']
  have hnormal : ∑ i, (1/w i)*(2*w i*q i) = 2 := by simp_rw [hunit]; rw [← Finset.mul_sum, hn]; ring
  have htarget : 2*β ≤ ∑ i, b i*((1/w i)*(2*w i*q i)) := by
    simp_rw [hunit, mul_left_comm (b _) 2]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hβ.le (by norm_num)
  obtain ⟨x, y, hx, h1, h2⟩ := exists_multipliers (fun i => 1/w i) b
    (fun i => 2*w i*q i) (fun i => one_div_pos.mpr (hw i))
    (fun i => mul_nonneg (mul_nonneg (by norm_num) (hw i).le) (hq i)) 2 (by norm_num) hnormal j
    (fun i => hj i (Finset.mem_univ i)) (2*β) (by linarith) htarget
  refine ⟨⟨x, y, hx, h1, h2⟩, ?_⟩
  rintro x y ⟨h1, h2⟩
  obtain ⟨hr1, hr2⟩ := rescale w q b x y
  exact value_of_parameters w q b hw hq hn β x y hβ (by linarith only [hr1, h1])
    (by linarith only [hr2, h2])

end RobustMDP.SquaredProjection
