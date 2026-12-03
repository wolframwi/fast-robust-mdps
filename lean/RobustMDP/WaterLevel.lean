import Mathlib

/-!
# The first equation of the squared-norm projection (Proposition 4)

The positive-part equation is equivalent to a finite family of affine upper
bounds, one for every nonempty subset of states, with equality in at least
one bound. Their lower envelope specifies the entire solution on the real line.
-/

namespace RobustMDP.WaterLevel

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι]

/-- Left-hand side of the first equation in Section 4.1. -/
noncomputable def mass (a b c : ι → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, a i * max (y - b i * x + c i) 0

private noncomputable def raw (a b c : ι → ℝ) (s : Finset ι) (x y : ℝ) : ℝ :=
  ∑ i ∈ s, a i * (y - b i * x + c i)

/-- The affine upper bound indexed by a nonempty subset of states. -/
noncomputable def line (a b c : ι → ℝ) (ρ : ℝ) (s : Finset ι) (x : ℝ) : ℝ :=
  ((∑ i ∈ s, a i * b i) / (∑ i ∈ s, a i)) * x +
  (ρ - ∑ i ∈ s, a i * c i) / (∑ i ∈ s, a i)

omit [Fintype ι] in
private theorem raw_expand (a b c : ι → ℝ) (s : Finset ι) (x y : ℝ) :
    raw a b c s x y =
      (∑ i ∈ s, a i) * y - (∑ i ∈ s, a i * b i) * x + ∑ i ∈ s, a i * c i := by
  classical
  unfold raw
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem raw_le_mass (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (s : Finset ι) (x y : ℝ) : raw a b c s x y ≤ mass a b c x y := by
  classical
  calc
    raw a b c s x y ≤ ∑ i ∈ s, a i * max (y - b i * x + c i) 0 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (ha i).le
    _ ≤ mass a b c x y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ =>
        mul_nonneg (ha i).le (le_max_right _ _)

private theorem exists_raw_eq_mass (a b c : ι → ℝ) (x y : ℝ) :
    ∃ s : Finset ι, raw a b c s x y = mass a b c x y := by
  classical
  refine ⟨Finset.univ.filter (fun i => 0 ≤ y - b i * x + c i), ?_⟩
  unfold raw mass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ y - b i * x + c i
  · simp [h]
  · simp [h, max_eq_right (le_of_not_ge h)]

omit [Fintype ι] in
private theorem comparison (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (s : Finset ι) (hs : s.Nonempty) (x y : ℝ) :
    (raw a b c s x y ≤ ρ ↔ y ≤ line a b c ρ s x) ∧
    (raw a b c s x y = ρ ↔ y = line a b c ρ s x) := by
  have hpos : 0 < ∑ i ∈ s, a i := Finset.sum_pos (fun i _ => ha i) hs
  have hline : line a b c ρ s x =
      ((∑ i ∈ s, a i * b i) * x + (ρ - ∑ i ∈ s, a i * c i)) / (∑ i ∈ s, a i) := by
    unfold line
    ring
  rw [raw_expand, hline, le_div_iff₀ hpos, eq_div_iff hpos.ne']
  constructor <;> constructor <;> intro h <;> linarith

/-- The characterization proves the finite affine lower-envelope representation.
The number of nonempty subsets can be exponential. This representation is for
the shape result and does not assert Algorithm 4's running time. -/
theorem equation_iff_envelope (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) (x y : ℝ) :
    mass a b c x y = ρ ↔
      (∀ s : Finset ι, s.Nonempty → y ≤ line a b c ρ s x) ∧
      ∃ s : Finset ι, s.Nonempty ∧ y = line a b c ρ s x := by
  classical
  obtain ⟨active, hactive⟩ := exists_raw_eq_mass a b c x y
  constructor
  · intro hmass
    have hne : active.Nonempty := by
      by_contra h
      have he : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [he] at hactive
      simp only [raw, Finset.sum_empty] at hactive
      linarith
    refine ⟨fun s hs => (comparison a b c ha ρ s hs x y).1.mp ?_, active, hne, ?_⟩
    · exact (raw_le_mass a b c ha s x y).trans hmass.le
    · exact (comparison a b c ha ρ active hne x y).2.mp (hactive.trans hmass)
  · rintro ⟨hupper, s, hs, htight⟩
    apply le_antisymm
    · rw [← hactive]
      by_cases hne : active.Nonempty
      · exact (comparison a b c ha ρ active hne x y).1.mpr (hupper active hne)
      · have he : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simpa [he, raw] using hρ.le
    · have hvalue := (comparison a b c ha ρ s hs x y).2.mpr htight
      exact hvalue ▸ raw_le_mass a b c ha s x y

variable [Nonempty ι]

theorem unique_level (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ) : ∃! y : ℝ, mass a b c x y = ρ := by
  classical
  let family : Finset (Finset ι) := Finset.univ.filter (fun s : Finset ι => s.Nonempty)
  have hmem (s : Finset ι) : s ∈ family ↔ s.Nonempty := by simp [family]
  have hex : family.Nonempty :=
    ⟨Finset.univ, (hmem _).mpr Finset.univ_nonempty⟩
  obtain ⟨s, hs, hmin⟩ := family.exists_min_image (fun t => line a b c ρ t x) hex
  have hsne := (hmem s).mp hs
  refine ⟨line a b c ρ s x, (equation_iff_envelope a b c ha ρ hρ x _).mpr ?_, ?_⟩
  · exact ⟨fun t ht => hmin t ((hmem t).mpr ht), s, hsne, rfl⟩
  · intro y hy
    obtain ⟨hyupper, t, ht, hyt⟩ := (equation_iff_envelope a b c ha ρ hρ x y).mp hy
    apply le_antisymm (hyupper s hsne)
    rw [hyt]
    exact hmin t ((hmem t).mpr ht)

/-- The unique level, at each value of the parameter. -/
noncomputable def level (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ) : ℝ :=
  Classical.choose (unique_level a b c ha ρ hρ x).exists

theorem level_solves (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ) : mass a b c x (level a b c ha ρ hρ x) = ρ :=
  Classical.choose_spec (unique_level a b c ha ρ hρ x).exists

/-- Every optimal level is the minimum of the explicitly affine functions
`line` indexed by the nonempty subsets of the finite state set. -/
theorem level_envelope (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ) :
    (∀ s : Finset ι, s.Nonempty → level a b c ha ρ hρ x ≤ line a b c ρ s x) ∧
    ∃ s : Finset ι, s.Nonempty ∧ level a b c ha ρ hρ x = line a b c ρ s x :=
  (equation_iff_envelope a b c ha ρ hρ x _).mp (level_solves a b c ha ρ hρ x)

theorem level_monotone (a b c : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (ρ : ℝ) (hρ : 0 < ρ) : Monotone (level a b c ha ρ hρ) := by
  intro x y hxy
  obtain ⟨s, hs, heq⟩ := (level_envelope a b c ha ρ hρ y).2
  rw [heq]
  apply ((level_envelope a b c ha ρ hρ x).1 s hs).trans
  unfold line
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left hxy
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (hb i))
    (Finset.sum_nonneg fun i _ => (ha i).le)

theorem level_concave (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) : ConcaveOn ℝ Set.univ (level a b c ha ρ hρ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨s, hs, heq⟩ := (level_envelope a b c ha ρ hρ (u * x + v * y)).2
  rw [heq]
  calc
    _ ≤ u * line a b c ρ s x + v * line a b c ρ s y :=
      add_le_add (mul_le_mul_of_nonneg_left ((level_envelope a b c ha ρ hρ x).1 s hs) hu)
        (mul_le_mul_of_nonneg_left ((level_envelope a b c ha ρ hρ y).1 s hs) hv)
    _ = line a b c ρ s (u * x + v * y) := by
      unfold line
      linear_combination ((ρ - ∑ i ∈ s, a i * c i) / (∑ i ∈ s, a i)) * huv

/-- An explicit finite cover by intervals on each of which the level is affine.
Convex subsets of the real line are intervals, possibly unbounded or empty. -/
theorem affine_interval_cover (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ region : Finset ι → Set ℝ,
      (∀ s, Convex ℝ (region s)) ∧ (∀ x, ∃ s, s.Nonempty ∧ x ∈ region s) ∧
      ∀ s, s.Nonempty → ∀ x ∈ region s, level a b c ha ρ hρ x = line a b c ρ s x := by
  let region (s : Finset ι) : Set ℝ :=
    {x | ∀ t : Finset ι, t.Nonempty → line a b c ρ s x ≤ line a b c ρ t x}
  have hlin (s : Finset ι) (x y u v : ℝ) (huv : u + v = 1) :
      line a b c ρ s (u*x + v*y) = u*line a b c ρ s x + v*line a b c ρ s y := by
    unfold line
    linear_combination -((ρ - ∑ i ∈ s, a i*c i) / (∑ i ∈ s, a i)) * huv
  refine ⟨region, ?_, ?_, ?_⟩
  · intro s x hx y hy u v hu hv huv t ht
    change line a b c ρ s (u*x + v*y) ≤ line a b c ρ t (u*x + v*y)
    rw [hlin s x y u v huv, hlin t x y u v huv]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx t ht) hu)
      (mul_le_mul_of_nonneg_left (hy t ht) hv)
  · intro x
    obtain ⟨s, hs, heq⟩ := (level_envelope a b c ha ρ hρ x).2
    exact ⟨s, hs, fun t ht => heq ▸ (level_envelope a b c ha ρ hρ x).1 t ht⟩
  · intro s hs x hx
    obtain ⟨t, ht, heq⟩ := (level_envelope a b c ha ρ hρ x).2
    exact le_antisymm ((level_envelope a b c ha ρ hρ x).1 s hs) (heq.symm ▸ hx t ht)

theorem level_continuous (a b c : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) : Continuous (level a b c ha ρ hρ) :=
  continuousOn_univ.mp (ConcaveOn.continuousOn isOpen_univ (level_concave a b c ha ρ hρ))

omit [Nonempty ι] [Fintype ι] in
/-- Weighted variance identity used for the slope of the second equation. -/
theorem active_slope_eq_neg_variance (a b : ι → ℝ) (s : Finset ι) (m : ℝ)
    (hmean : (∑ i ∈ s, a i * (m - b i)) = 0) :
    (∑ i ∈ s, a i * b i * (m - b i)) = -∑ i ∈ s, a i * (b i - m)^2 := by
  calc
    _ = (∑ i ∈ s, m * (a i * (m - b i))) - ∑ i ∈ s, a i * (b i - m)^2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [← Finset.mul_sum, hmean]; ring

end RobustMDP.WaterLevel
