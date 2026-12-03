import Mathlib

/-! # Elimination of the normalization multiplier in the Burg dual -/

namespace RobustMDP.BurgNormalization

open Set Real
open scoped BigOperators

variable {S : Type*} [Fintype S]

def biArg (b : S → ℝ) (η ζ : ℝ) (i : S) : ℝ := 1+η*b i-ζ
noncomputable def uniArg (b : S → ℝ) (β m α : ℝ) (i : S) : ℝ := 1+α*((b i-β)/(β-m))
def biFeasible (q b : S → ℝ) (η ζ : ℝ) : Prop :=
  0 ≤ η ∧ (∀ i, 0 ≤ biArg b η ζ i) ∧ (∀ i, 0 < q i → 0 < biArg b η ζ i)
def uniFeasible (q b : S → ℝ) (β m α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ ∀ i, 0 < q i → 0 < uniArg b β m α i
noncomputable def biValue (q b : S → ℝ) (β η ζ : ℝ) :=
  -β*η+ζ + ∑ i, q i * log (biArg b η ζ i)
noncomputable def uniValue (q b : S → ℝ) (β m α : ℝ) :=
  ∑ i, q i * log (uniArg b β m α i)
def biValues (q b : S → ℝ) (β : ℝ) : Set ℝ :=
  {w | ∃ η ζ, biFeasible q b η ζ ∧ w = biValue q b β η ζ}
def uniValues (q b : S → ℝ) (β m : ℝ) : Set ℝ :=
  {w | ∃ α, uniFeasible q b β m α ∧ w = uniValue q b β m α}

/-- The finite feasible domain is convex and the scalar objective is concave on it,
even if the minimum payoff occurs outside the nominal support. -/
theorem concave_value (q b : S → ℝ) (β m : ℝ) (hq : ∀ i, 0 ≤ q i) :
    ConcaveOn ℝ {α | uniFeasible q b β m α} (uniValue q b β m) := by
  have harg {x y u v : ℝ} (hs : u+v=1) (i : S) :
      uniArg b β m (u*x+v*y) i = u*uniArg b β m x i + v*uniArg b β m y i := by
    dsimp [uniArg]; linarith
  constructor
  · intro x hx y hy u v hu hv hs
    refine ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1), ?_, ?_⟩
    · change u*x+v*y ≤ 1
      linarith [mul_le_mul_of_nonneg_left hx.2.1 hu, mul_le_mul_of_nonneg_left hy.2.1 hv]
    · intro i hi
      rw [show u • x+v • y = u*x+v*y by rfl, harg hs]
      exact (convex_Ioi (0 : ℝ)) (hx.2.2 i hi) (hy.2.2 i hi) hu hv hs
  · intro x hx y hy u v hu hv hs
    change u * (∑ i, q i*log (uniArg b β m x i)) + v * (∑ i, q i*log (uniArg b β m y i)) ≤ _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change u*(q i*log (uniArg b β m x i))+v*(q i*log (uniArg b β m y i)) ≤
      q i*log (uniArg b β m (u*x+v*y) i)
    rcases (hq i).eq_or_lt with hz | hz
    · simp [← hz]
    · rw [harg hs]
      have h := strictConcaveOn_log_Ioi.concaveOn.2 (hx.2.2 i hz) (hy.2.2 i hz) hu hv hs
      simp only [smul_eq_mul] at h
      linarith [mul_le_mul_of_nonneg_left h (hq i)]

/-- A normalized pair has scaling factor `c = 1`. -/
theorem normalized_pair (q b : S → ℝ) {β m α : ℝ} (hΔ : 0 < β-m)
    (hm : ∀ i, m ≤ b i) (h : uniFeasible q b β m α) :
    biFeasible q b (α/(β-m)) (β*(α/(β-m))) ∧
    biValue q b β (α/(β-m)) (β*(α/(β-m))) = uniValue q b β m α := by
  have he (i : S) : biArg b (α/(β-m)) (β*(α/(β-m))) i = uniArg b β m α i := by
    unfold biArg uniArg; ring
  have hn (i : S) : 0 ≤ uniArg b β m α i := by
    have hlin : 0 ≤ α/(β-m)*(b i-m) := mul_nonneg (div_nonneg h.1 hΔ.le)
      (sub_nonneg.mpr (hm i))
    have hid : uniArg b β m α i = 1-α + α/(β-m)*(b i-m) := by
      dsimp [uniArg]
      field_simp [hΔ.ne']
      ring
    rw [hid]; linarith [h.2.1]
  exact ⟨⟨div_nonneg h.1 hΔ.le, fun i => he i ▸ hn i, fun i hq => he i ▸ h.2.2 i hq⟩,
    by simp [biValue, uniValue, he]⟩

theorem optimize_scaling (q b : S → ℝ) {β m η ζ : ℝ} (hΔ : 0 < β-m)
    (hmin : ∃ i, b i = m) (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (h : biFeasible q b η ζ) :
    ∃ α, uniFeasible q b β m α ∧ biValue q b β η ζ ≤ uniValue q b β m α := by
  let c := 1+η*β-ζ
  obtain ⟨j,hj⟩ := hmin
  have hcη : η*(β-m) ≤ c := by
    have h0 := h.2.1 j
    dsimp [biArg] at h0
    rw [hj] at h0
    dsimp [c]; linarith
  have hc : 0 < c := by
    by_contra! hn
    have hη : η = 0 := by
      by_contra hne
      linarith [mul_pos (lt_of_le_of_ne h.1 (Ne.symm hne)) hΔ]
    have hi : ∃ i, 0 < q i := by
      by_contra! hq'
      have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hq' i)
      linarith
    obtain ⟨i,hi⟩ := hi
    have hhi := h.2.2 i hi
    simp only [c, biArg, hη, zero_mul, add_zero] at hn hhi
    linarith
  let α := η*(β-m)/c
  have hα : 0 ≤ α := div_nonneg (mul_nonneg h.1 hΔ.le) hc.le
  have hα1 : α ≤ 1 := (div_le_one hc).mpr hcη
  have factor (i : S) : biArg b η ζ i = c * uniArg b β m α i := by
    unfold biArg uniArg
    dsimp [α]
    field_simp [hc.ne', hΔ.ne']
    dsimp [c]
    ring
  have harg (i : S) (hi : 0 < q i) : 0 < uniArg b β m α i := by
    have hpos := h.2.2 i hi
    rw [factor] at hpos
    exact pos_of_mul_pos_right hpos hc.le
  have logs (i : S) : q i*log (biArg b η ζ i) =
      q i*log c + q i*log (uniArg b β m α i) := by
    rcases (hq i).eq_or_lt with hz | hz
    · simp [← hz]
    · rw [factor, log_mul hc.ne' (harg i hz).ne', mul_add]
  have hobj : biValue q b β η ζ = (1-c+log c) + uniValue q b β m α := by
    unfold biValue uniValue
    simp only [logs, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    dsimp [c]; ring
  exact ⟨α, ⟨hα,hα1,harg⟩, by rw [hobj]; linarith [log_le_sub_one_of_pos hc]⟩

/-- The one-dimensional objective has the same attained maximum, including
the right endpoint whenever all nominally supported logarithms are finite. -/
theorem max_normalized (q b : S → ℝ) {β m w : ℝ} (hΔ : 0 < β-m) (hm : ∀ i, m ≤ b i)
    (hmin : ∃ i, b i = m) (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (hmax : IsGreatest (biValues q b β) w) : IsGreatest (uniValues q b β m) w := by
  have hle {α} (ha : uniFeasible q b β m α) : uniValue q b β m α ≤ w := by
    obtain ⟨hf,he⟩ := normalized_pair q b hΔ hm ha
    exact hmax.2 ⟨_,_,hf,he.symm⟩
  obtain ⟨η,ζ,hfeas,hw⟩ := hmax.1
  obtain ⟨α,ha,hcomp⟩ := optimize_scaling q b hΔ hmin hq hsum hfeas
  refine ⟨⟨α, ha, le_antisymm (hw ▸ hcomp) (hle ha)⟩, ?_⟩
  rintro _ ⟨_,ha,rfl⟩
  exact hle ha

end RobustMDP.BurgNormalization
