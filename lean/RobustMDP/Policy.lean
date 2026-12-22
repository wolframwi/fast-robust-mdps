import Mathlib

/-!
# Recovery of the policy from the one-action projections

This module treats one state and a fixed value estimate (Corollary 1 and
Observation 3, Appendix A).
`Row a` ranges over the transition rows with finite deviation for action `a`.
The omitted infinite-deviation rows cannot occur under a finite budget. The
projection itself may equal `⊤`, for example when no such row satisfies the cap.

Finite attainment and convex mixing yield convexity on the effective
domain. At an interior cap the one-sided derivative supports the full profile,
and the aggregate is continuous. The companion module `PolicyRecovery`
instantiates these results with the concrete simplex model of Proposition 1.
-/

namespace RobustMDP.Policy

open scoped BigOperators Topology

variable {A : Type*} {Row : A → Type*}

/-- Project by minimizing the deviation over all rows satisfying the payoff cap. -/
def IsProjection (payoff cost : (a : A) → Row a → ℝ)
    (profile : A → ℝ → WithTop ℝ) : Prop :=
  ∀ a t, IsGLB {c : WithTop ℝ | ∃ x : Row a, payoff a x ≤ t ∧ c = ↑(cost a x)}
    (profile a t)

theorem profile_antitone {payoff cost : (a : A) → Row a → ℝ}
    {profile : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost profile)
    (a : A) : Antitone (profile a) := by
  intro s t hst
  apply (hp a s).2
  rintro c ⟨x, hx, rfl⟩
  exact (hp a t).1 ⟨x, hx.trans hst, rfl⟩

/-- A finite profile value to the left gives finiteness on an open neighborhood. -/
theorem finite_near_cap {payoff cost : (a : A) → Row a → ℝ}
    {profile : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost profile)
    {θ : ℝ} {a : A} (hleft : ∃ l < θ, profile a l < ⊤) :
    ∃ l < θ, ∀ t ∈ Set.Ioi l, profile a t < ⊤ := by
  obtain ⟨l, hl, hfinite⟩ := hleft
  exact ⟨l, hl, fun _ ht => lt_of_le_of_lt (profile_antitone hp a (le_of_lt ht)) hfinite⟩

/-- Finite parts are used only on the domain where the corresponding cost is finite. -/
def finiteDomain (P : ℝ → WithTop ℝ) : Set ℝ := {t | P t < ⊤}

def finiteValue (P : ℝ → WithTop ℝ) (t : ℝ) : ℝ := (P t).untopD 0

theorem coe_finiteValue {P : ℝ → WithTop ℝ} {t : ℝ} (ht : t ∈ finiteDomain P) :
    (↑(finiteValue P t) : WithTop ℝ) = P t := by
  unfold finiteValue
  change P t < ⊤ at ht
  cases h : P t using WithTop.recTopCoe <;> simp_all

def FiniteAttainment (payoff cost : (a : A) → Row a → ℝ)
    (profile : A → ℝ → WithTop ℝ) : Prop :=
  ∀ a t, t ∈ finiteDomain (profile a) →
    ∃ x : Row a, payoff a x ≤ t ∧ cost a x = finiteValue (profile a) t

/-- Convex mixing of transition rows bounds the deviation and expected payoff. -/
def CanMix (payoff cost : (a : A) → Row a → ℝ) : Prop :=
  ∀ a (x y : Row a) (u v : ℝ), 0 ≤ u → 0 ≤ v → u + v = 1 →
    ∃ z : Row a, payoff a z ≤ u * payoff a x + v * payoff a y ∧
      cost a z ≤ u * cost a x + v * cost a y

theorem convex_profile {payoff cost : (a : A) → Row a → ℝ}
    {P : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost P)
    (ha : FiniteAttainment payoff cost P) (hmix : CanMix payoff cost) (a : A) :
    ConvexOn ℝ (finiteDomain (P a)) (finiteValue (P a)) := by
  have mix {s t : ℝ} (hs : s ∈ finiteDomain (P a)) (ht : t ∈ finiteDomain (P a))
      (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
      P a (u * s + v * t) ≤ ↑(u * finiteValue (P a) s + v * finiteValue (P a) t) := by
    obtain ⟨x, hx, hcx⟩ := ha a s hs
    obtain ⟨y, hy, hcy⟩ := ha a t ht
    obtain ⟨z, hz, hcz⟩ := hmix a x y u v hu hv huv
    have hcap := hz.trans (add_le_add (mul_le_mul_of_nonneg_left hx hu)
      (mul_le_mul_of_nonneg_left hy hv))
    have hle : P a (u * s + v * t) ≤ ↑(cost a z) := (hp a _).1 ⟨z, hcap, rfl⟩
    rw [hcx, hcy] at hcz
    exact hle.trans (WithTop.coe_le_coe.mpr hcz)
  constructor
  · intro s hs t ht u v hu hv huv
    exact lt_of_le_of_lt (mix hs ht u v hu hv huv) (WithTop.coe_lt_top _)
  · intro s hs t ht u v hu hv huv
    have hbound := mix hs ht u v hu hv huv
    have hfinite : u * s + v * t ∈ finiteDomain (P a) :=
      lt_of_le_of_lt hbound (WithTop.coe_lt_top _)
    exact WithTop.coe_le_coe.mp ((coe_finiteValue hfinite).le.trans hbound)

theorem interior_of_finite_left {payoff cost : (a : A) → Row a → ℝ}
    {P : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost P)
    {a : A} {θ : ℝ} (hleft : ∃ l < θ, P a l < ⊤) :
    θ ∈ interior (finiteDomain (P a)) := by
  obtain ⟨l, hl, hfinite⟩ := finite_near_cap hp hleft
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Ioi_mem_nhds hl) fun t ht => hfinite t ht)

/-- The right derivative on the interior supports the whole extended-real profile. -/
theorem supporting_slope_exists {P : ℝ → WithTop ℝ} {θ : ℝ}
    (hv : ConvexOn ℝ (finiteDomain P) (finiteValue P))
    (hi : θ ∈ interior (finiteDomain P)) :
    ∃ g : ℝ, ∀ t, (↑(finiteValue P θ + g * (t - θ)) : WithTop ℝ) ≤ P t := by
  let f := finiteValue P
  let g := derivWithin f (Set.Ioi θ) θ
  refine ⟨g, fun t => ?_⟩
  by_cases ht : t ∈ finiteDomain P
  · rw [← coe_finiteValue ht]
    apply WithTop.coe_le_coe.mpr
    rcases lt_trichotomy t θ with h | rfl | h
    · have hsec : slope f t θ ≤ g :=
        (hv.slope_le_leftDeriv_of_mem_interior ht hi h).trans
          (hv.leftDeriv_le_rightDeriv_of_mem_interior hi)
      rw [slope_def_field] at hsec
      have := (div_le_iff₀ (sub_pos.mpr h)).mp hsec
      change f θ + g * (t - θ) ≤ f t
      linarith
    · simp
    · have hsec : g ≤ slope f θ t := hv.rightDeriv_le_slope_of_mem_interior hi ht h
      rw [slope_def_field] at hsec
      have := (le_div_iff₀ (sub_pos.mpr h)).mp hsec
      change f θ + g * (t - θ) ≤ f t
      linarith
  · have htop : P t = ⊤ := top_unique (le_of_not_gt ht)
    simp [htop]

variable [Fintype A]

/-- Nearby, each finite part is continuous and the aggregate equals their real sum. -/
theorem continuous_aggregate {P : A → ℝ → WithTop ℝ} {θ : ℝ}
    (hv : ∀ a, ConvexOn ℝ (finiteDomain (P a)) (finiteValue (P a)))
    (hi : ∀ a, θ ∈ interior (finiteDomain (P a))) :
    ContinuousAt (fun t => ∑ a, P a t) θ := by
  classical
  have hr (a : A) : ContinuousAt (finiteValue (P a)) θ :=
    ((hv a).continuousOn_interior).continuousAt (isOpen_interior.mem_nhds (hi a))
  have hc : ContinuousAt (fun t => ∑ a, finiteValue (P a) t) θ := by fun_prop
  have hext : ContinuousAt (fun t => (↑(∑ a, finiteValue (P a) t) : WithTop ℝ)) θ :=
    WithTop.continuous_coe.continuousAt.comp hc
  apply hext.congr_of_eventuallyEq
  have hall : ∀ᶠ t in 𝓝 θ, ∀ a, t ∈ finiteDomain (P a) :=
    Filter.eventually_all.mpr fun a => mem_interior_iff_mem_nhds.mp (hi a)
  filter_upwards [hall] with t ht
  simp only [WithTop.coe_sum]
  exact Finset.sum_congr rfl fun a _ => (coe_finiteValue (ht a)).symm

omit [Fintype A] in
/-- On finite-cost rows, a supporting slope is equivalent to its negative
satisfying the Lagrangian lower bound (Observation 3). -/
theorem support_iff_multiplier_bound {payoff cost : (a : A) → Row a → ℝ}
    {profile : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost profile)
    (a : A) {θ base g : ℝ} (hg : g ≤ 0) :
    (∀ t, (↑(base + g * (t - θ)) : WithTop ℝ) ≤ profile a t) ↔
    (∀ x : Row a, base ≤ cost a x + (-g) * (payoff a x - θ)) := by
  constructor
  · intro hs x
    have hcost : profile a (payoff a x) ≤ (↑(cost a x) : WithTop ℝ) :=
      (hp a _).1 ⟨x, le_rfl, rfl⟩
    have h := WithTop.coe_le_coe.mp ((hs (payoff a x)).trans hcost)
    linarith [neg_mul g (payoff a x - θ)]
  · intro hl t
    apply (hp a t).2
    rintro _ ⟨x, hx, rfl⟩
    apply WithTop.coe_le_coe.mpr
    have hm := mul_le_mul_of_nonpos_left (sub_le_sub_right hx θ) hg
    linarith [hl x, neg_mul g (payoff a x - θ)]

/-- At a continuous first crossing of the budget, the budget is exhausted. -/
theorem tight_at_first_cap {H : ℝ → WithTop ℝ} {θ κ : ℝ}
    (hfirst : IsLeast {t : ℝ | H t ≤ (κ : WithTop ℝ)} θ)
    (hc : ContinuousAt H θ) : H θ = (κ : WithTop ℝ) := by
  apply le_antisymm hfirst.1
  by_contra! hlt
  have hnear : {t | H t < (κ : WithTop ℝ)} ∈ 𝓝 θ :=
    hc (Iio_mem_nhds hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hm : θ - r / 2 ∈ Metric.ball θ r := by
    change dist (θ - r / 2) θ < r
    rw [Real.dist_eq, abs_of_nonpos (by linarith : θ - r / 2 - θ ≤ 0)]
    linarith
  have hsmall : H (θ - r / 2) < (κ : WithTop ℝ) := hball hm
  have horder : θ ≤ θ - r / 2 := hfirst.2 hsmall.le
  linarith

def IsPolicy (π : A → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1

/-- Every admissible collection of rows delivers at least this expected payoff. -/
def Guarantees (payoff cost : (a : A) → Row a → ℝ) (κ : ℝ) (π : A → ℝ) (t : ℝ) : Prop :=
  ∀ p : (a : A) → Row a, (∑ a, cost a (p a)) ≤ κ → t ≤ ∑ a, π a * payoff a (p a)

/-- A feasible opponent whose action payoffs are all capped bounds every guarantee. -/
theorem guarantee_le_cap {payoff cost : (a : A) → Row a → ℝ} {κ θ t : ℝ}
    (hcapped : ∃ p : (a : A) → Row a, (∑ a, cost a (p a)) ≤ κ ∧
      ∀ a, payoff a (p a) ≤ θ)
    {π : A → ℝ} (hπ : IsPolicy π) (ht : Guarantees payoff cost κ π t) : t ≤ θ := by
  obtain ⟨p, hbudget, hcap⟩ := hcapped
  calc
    t ≤ ∑ a, π a * payoff a (p a) := ht p hbudget
    _ ≤ ∑ a, π a * θ := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hcap a) (hπ.1 a)
    _ = θ := by rw [← Finset.sum_mul, hπ.2, one_mul]

/-- Case (i). An infinite profile below the cap certifies a pure action. -/
theorem pure_recovery [DecidableEq A] {payoff cost : (a : A) → Row a → ℝ}
    {profile : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost profile)
    {κ θ : ℝ} (i : A) (hinf : ∀ t < θ, profile i t = ⊤)
    (hcapped : ∃ p : (a : A) → Row a, (∑ a, cost a (p a)) ≤ κ ∧
      ∀ a, payoff a (p a) ≤ θ) :
    IsPolicy (fun a => if a = i then 1 else 0) ∧
    Guarantees payoff cost κ (fun a => if a = i then 1 else 0) θ ∧
    ∀ (π : A → ℝ) (t : ℝ), IsPolicy π → Guarantees payoff cost κ π t → t ≤ θ := by
  refine ⟨⟨fun a => by by_cases h : a = i <;> simp [h], by simp⟩, ?_, ?_⟩
  · intro p _
    have hbound : θ ≤ payoff i (p i) := by
      by_contra! hlt
      have h := (hp i (payoff i (p i))).1
        (show (↑(cost i (p i)) : WithTop ℝ) ∈
            {c : WithTop ℝ | ∃ x : Row i, payoff i x ≤ payoff i (p i) ∧ c = ↑(cost i x)}
          from ⟨p i, le_rfl, rfl⟩)
      simp [hinf _ hlt] at h
    simpa [ite_mul] using hbound
  · intro π t hπ ht
    exact guarantee_le_cap hcapped hπ ht

/-- Case (ii). Normalize any collection of supporting slopes at the least cap.
The conclusion includes validity of the policy, its guarantee against every
feasible opponent, and an upper bound on every competing policy's guarantee. -/
theorem mixed_recovery {payoff cost : (a : A) → Row a → ℝ}
    {profile : A → ℝ → WithTop ℝ} (hp : IsProjection payoff cost profile)
    (hnonneg : ∀ a x, 0 ≤ cost a x)
    (nominal : (a : A) → Row a) (hzero : ∀ a, cost a (nominal a) = 0)
    {κ θ : ℝ} (hκ : 0 < κ)
    (hfirst : IsLeast {t : ℝ | (∑ a, profile a t) ≤ (κ : WithTop ℝ)} θ)
    (hcont : ContinuousAt (fun t => ∑ a, profile a t) θ)
    (hcapped : ∃ p : (a : A) → Row a, (∑ a, cost a (p a)) ≤ κ ∧
      ∀ a, payoff a (p a) ≤ θ)
    (base g : A → ℝ) (hbase : ∀ a, profile a θ = ↑(base a))
    (hsupport : ∀ a t, (↑(base a + g a * (t - θ)) : WithTop ℝ) ≤ profile a t) :
    (∑ a, g a) < 0 ∧ IsPolicy (fun a => g a / ∑ j, g j) ∧
    Guarantees payoff cost κ (fun a => g a / ∑ j, g j) θ ∧
    ∀ (π : A → ℝ) (t : ℝ), IsPolicy π → Guarantees payoff cost κ π t → t ≤ θ := by
  classical
  have htight : (∑ a, base a) = κ := by
    have h := tight_at_first_cap hfirst hcont
    change (∑ a, profile a θ) = (κ : WithTop ℝ) at h
    simpa only [hbase, ← WithTop.coe_sum, WithTop.coe_inj] using h
  have hbase_nonneg (a : A) : 0 ≤ base a := by
    have hl : (↑(0 : ℝ) : WithTop ℝ) ≤ profile a θ := by
      apply (hp a θ).2
      rintro _ ⟨x, _, rfl⟩
      exact WithTop.coe_le_coe.mpr (hnonneg a x)
    rw [hbase a] at hl
    exact WithTop.coe_le_coe.mp hl
  have hrow (a : A) (x : Row a) (t : ℝ) (hx : payoff a x ≤ t) :
      base a + g a * (t - θ) ≤ cost a x :=
    WithTop.coe_le_coe.mp ((hsupport a t).trans ((hp a t).1 ⟨x, hx, rfl⟩))
  have hg (a : A) : g a ≤ 0 := by
    let t := max θ (payoff a (nominal a)) + 1
    have ht : θ < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hx : payoff a (nominal a) ≤ t :=
      (le_max_right _ _).trans (le_of_lt (lt_add_one _))
    have hb := hrow a (nominal a) t hx
    rw [hzero a] at hb
    by_contra! hpos
    linarith [hbase_nonneg a, mul_pos hpos (sub_pos.mpr ht)]
  have hsum : (∑ a, g a) < 0 := by
    have hle : (∑ a, g a) ≤ 0 := Finset.sum_nonpos fun a _ => hg a
    by_contra! hn
    have hgz := (Finset.sum_eq_zero_iff_of_nonpos
      (fun a (_ : a ∈ (Finset.univ : Finset A)) => hg a)).mp (le_antisymm hle hn)
    have hbase_le (a : A) : base a ≤ 0 := by
      have hb := hrow a (nominal a) (payoff a (nominal a)) le_rfl
      simpa [hgz a (Finset.mem_univ a), hzero a] using hb
    have hbad : (∑ a, base a) ≤ 0 := Finset.sum_nonpos fun a _ => hbase_le a
    linarith
  refine ⟨hsum, ⟨fun a => div_nonneg_of_nonpos (hg a) hsum.le, ?_⟩, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self (ne_of_lt hsum)]
  · intro p hbudget
    have hb := Finset.sum_le_sum (s := (Finset.univ : Finset A))
      (fun a _ => hrow a (p a) (payoff a (p a)) le_rfl)
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, htight] at hb
    have hweighted : (∑ a, g a * payoff a (p a)) ≤ (∑ a, g a) * θ := by
      linarith
    calc
      θ ≤ (∑ a, g a * payoff a (p a)) / (∑ a, g a) :=
        (le_div_iff_of_neg hsum).mpr (by simpa [mul_comm θ] using hweighted)
      _ = ∑ a, (g a / (∑ j, g j)) * payoff a (p a) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        ring
  · intro π t hπ ht
    exact guarantee_le_cap hcapped hπ ht

end RobustMDP.Policy
