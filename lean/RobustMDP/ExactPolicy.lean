import RobustMDP.ExactBellman
import RobustMDP.PolicyRecovery

/-! # Exact policy recovery from quadratic profile coefficients in Theorem 2 -/

namespace RobustMDP.ExactPolicy

open RobustMDP.Exact RobustMDP.Reduction RobustMDP.PolicyRecovery
open Set
open scoped BigOperators NNReal ENNReal Topology

/-- Scanning an action's coefficient changes with a strict comparison computes
the polynomial immediately to the left of the requested cap. -/
noncomputable def leftPiece (q : Quad) (es : List Event) (θ : ℝ) : Quad :=
  es.foldl (fun p e => if e.atCap < θ then p.plus e.delta else p) q

theorem leftPiece_agrees (q : Quad) (es : List Event) (θ : ℝ) :
    ∃ l < θ, ∀ x ∈ Ioc l θ, value q es x = (leftPiece q es θ).eval x := by
  induction es generalizing q with
  | nil => exact ⟨θ-1, by linarith, fun _ _ => by simp [value, leftPiece]⟩
  | cons e es ih =>
    by_cases h : e.atCap < θ
    · obtain ⟨l, hl, he⟩ := ih (q.plus e.delta)
      refine ⟨max l e.atCap, max_lt hl h, ?_⟩
      intro x hx
      have hlx : l < x := (le_max_left ..).trans_lt hx.1
      have hex : e.atCap < x := (le_max_right ..).trans_lt hx.1
      change value q (e::es) x = (leftPiece (if e.atCap < θ then q.plus e.delta else q) es θ).eval x
      rw [if_pos h, ← he x ⟨hlx,hx.2⟩]
      simp [value, Quad.eval_plus, hex, add_assoc]
    · obtain ⟨l, hl, he⟩ := ih q
      refine ⟨l, hl, ?_⟩
      intro x hx
      have hex : ¬ e.atCap < x := fun h' => h (h'.trans_le hx.2)
      change value q (e::es) x = (leftPiece (if e.atCap < θ then q.plus e.delta else q) es θ).eval x
      rw [if_neg h, ← he x hx]
      simp [value, hex]

def derivative (q : Quad) (x : ℝ) := 2*q.a*x+q.b

theorem derivative_correct (q : Quad) (x : ℝ) : HasDerivAt q.eval (derivative q x) x := by
  have hi := hasDerivAt_id x
  convert (((hi.mul hi).const_mul q.a).add (hi.const_mul q.b)).add_const q.c using 1
  simp [derivative]
  ring

/-- An action profile has finite values on the closed half-line and is given
there by the same list of polynomial coefficient changes as the value search. -/
structure Profile where
  lower : ℝ
  first : Quad
  events : List Event

def Represents {A S : Type*} [Fintype S] (d : A → (S → ℝ) → ℝ≥0∞)
    (b : A → S → ℝ) (p : A → Profile) : Prop :=
  ∀ a t, (t < (p a).lower → projection (d a) (b a) t = ⊤) ∧
    ((p a).lower ≤ t → profile d b a t = ↑(value (p a).first (p a).events t))

noncomputable def slope (p : Profile) (θ : ℝ) : ℝ :=
  derivative (leftPiece p.first p.events θ) θ

variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]

omit [Nonempty A] [Fintype A] in
private theorem above_finite (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    {p : A → Profile} (hp : Represents d b p) (a : A) {t : ℝ} (ht : (p a).lower ≤ t) :
    projection (d a) (b a) t < ⊤ := signedCost_lt_top.mp <| by
  change profile d b a t < ⊤
  rw [(hp a t).2 ht]
  exact WithTop.coe_lt_top _

omit [Nonempty A] [Fintype A] in
theorem left_derivative (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    {p : A → Profile} (hp : Represents d b p) (a : A) (θ : ℝ) (hasLeft : (p a).lower < θ) :
    derivWithin (Policy.finiteValue (profile d b a)) (Iio θ) θ = slope (p a) θ := by
  let q := leftPiece (p a).first (p a).events θ
  obtain ⟨l, hl, hline⟩ := leftPiece_agrees (p a).first (p a).events θ
  let l' := max l (p a).lower
  have hl' : l' < θ := max_lt hl hasLeft
  have hagree (x) (hx : x ∈ Ioc l' θ) : Policy.finiteValue (profile d b a) x = q.eval x := by
    have hlow := (le_max_right l (p a).lower).trans hx.1.le
    have he := (hp a x).2 hlow
    simp only [Policy.finiteValue, he, WithTop.untopD_coe]
    exact hline x ⟨(le_max_left ..).trans_lt hx.1, hx.2⟩
  have hder := (derivative_correct q θ).hasDerivWithinAt (s := Iio θ)
  have hnear : Policy.finiteValue (profile d b a) =ᶠ[𝓝[<] θ] q.eval := by
    filter_upwards [Ioo_mem_nhdsLT hl'] with x hx using hagree x ⟨hx.1,hx.2.le⟩
  exact (hder.congr_of_eventuallyEq hnear (hagree θ ⟨hl',le_rfl⟩)).derivWithin
    (uniqueDiffWithinAt_Iio θ)

omit [Fintype A] [Nonempty A] in
theorem slopes_support (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hv : ∀ a, RowConvex (d a)) {p : A → Profile} (hp : Represents d b p)
    (θ : ℝ) (hleft : ∀ a, (p a).lower < θ) :
    Supports d b θ (fun a => slope (p a) θ) := by
  intro a t
  let P := profile d b a
  let f := Policy.finiteValue P
  have hg := Policy.convex_profile (isProjection d b hl) (finiteAttainment d b hl) (canMix d b hv) a
  have hi : θ ∈ interior (Policy.finiteDomain P) :=
    Policy.interior_of_finite_left (isProjection d b hl)
      ⟨(p a).lower, hleft a, signedCost_lt_top.mpr (above_finite d b hp a le_rfl)⟩
  have hder := left_derivative d b hp a θ (hleft a)
  by_cases ht : t ∈ Policy.finiteDomain P
  · change (↑(Policy.finiteValue P θ + slope (p a) θ * (t - θ)) : WithTop ℝ) ≤ P t
    rw [← Policy.coe_finiteValue ht]
    apply WithTop.coe_le_coe.mpr
    rcases lt_trichotomy t θ with h | rfl | h
    · have hs := hg.slope_le_leftDeriv_of_mem_interior ht hi h
      rw [slope_def_field, hder] at hs
      have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
      linarith
    · simp
    · have hs := (hg.leftDeriv_le_rightDeriv_of_mem_interior hi).trans
        (hg.rightDeriv_le_slope_of_mem_interior hi ht h)
      rw [slope_def_field, hder] at hs
      have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
      linarith
  · have hh : P t = ⊤ := top_unique (le_of_not_gt ht)
    change _ ≤ P t
    rw [hh]
    exact le_top

noncomputable def recoveredPolicy [DecidableEq A] (p : A → Profile) (θ : ℝ) : A → ℝ := by
  classical
  exact if h : ∃ i, θ = (p i).lower then fun a => if a = h.choose then 1 else 0
    else let total := ∑ a, slope (p a) θ
         fun a => slope (p a) θ / total

/-- The computed policy attains the original max–min Bellman value. Its only
inputs besides the computed cap are the action profile domains and the
coefficients of their polynomial pieces. -/
theorem exact_policy [DecidableEq A]
    (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0) (hk : 0 < k)
    (nom : A → S → ℝ) (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hv : ∀ a, RowConvex (d a))
    (p : A → Profile) (hp : Represents d b p) :
    let θ := bellmanValue b (ambiguity d k)
    let π := recoveredPolicy p θ
    π ∈ stdSimplex ℝ A ∧ worstPayoff b (ambiguity d k) π = θ := by
  let θ := bellmanValue b (ambiguity d k)
  have hr := policy_recovery d b k hk nom hn hz hl hv
  by_cases h : ∃ i, θ = (p i).lower
  · have inf (t : ℝ) (ht : t < θ) := (hp h.choose t).1 (ht.trans_eq h.choose_spec)
    simpa [recoveredPolicy, θ, h] using hr.1 h.choose inf
  · have ht := (bellmanValue_isLeast b d k nom hn hz hl hv).1
    have hleft (i : A) : (p i).lower < θ := by
      apply lt_of_le_of_ne _ (fun he => h ⟨i, he.symm⟩)
      by_contra! hbad
      have hi := (hp i θ).1 hbad
      have hsum : projection (d i) (b i) θ ≤ totalProjection d b θ :=
        Finset.single_le_sum (f := fun a => projection (d a) (b a) θ) (fun _ _ => bot_le) (Finset.mem_univ i)
      have hb := (hsum.trans ht).trans_lt ENNReal.coe_lt_top
      rw [hi] at hb
      exact (lt_irrefl _ hb)
    have fint (i : A) := above_finite d b hp i (le_refl (p i).lower)
    have hrec := hr.2 (fun i => ⟨(p i).lower, hleft i, fint i⟩)
    have res := (hrec.2.2.2 (fun i => slope (p i) θ) (slopes_support d b hl hv hp θ hleft)).2
    simpa [recoveredPolicy, θ, h] using res

omit [Nonempty A] in
/-- Each action needs one endpoint comparison and at most one visit to each
coefficient change. The two additional action passes sum and normalize slopes. -/
theorem policy_scan_work (p : A → Profile) (N : ℕ) (hN : ∀ a, (p a).events.length+1 ≤ N) :
    ((∑ a, ((p a).events.length+1)) + 2*Fintype.card A) ≤ Fintype.card A*(N+2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hN a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  nlinarith only [h]

/-- A finite maximum, including an index that attains it. -/
noncomputable def maxIndex (f : A → ℝ) : A :=
  Classical.choose (Finset.univ.exists_max_image f Finset.univ_nonempty)

theorem le_maxIndex (f : A → ℝ) (i : A) : f i ≤ f (maxIndex f) :=
  (Classical.choose_spec (Finset.univ.exists_max_image f Finset.univ_nonempty)).2 i (Finset.mem_univ _)

/-- A known upper bound for the nominal row payoffs can be supplied directly.
For bounded rewards the global reward bound is available in constant time. -/
theorem exact_update_to_cap [DecidableEq A]
    (median : Median) (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0) (hk : 0 < k)
    (nom : A → S → ℝ) (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hv : ∀ a, RowConvex (d a))
    (p : A → Profile) (hp : Represents d b p)
    (hjoin : ∀ a e, e ∈ (p a).events → e.delta.eval e.atCap = 0)
    (U : ℝ) (hU : ∀ a, rowPayoff (b a) (nom a) ≤ U) :
    let lower := fun a => (p a).lower
    let xs := Finset.univ.toList.map (fun a => ((p a).first, (p a).events))
    let merged := merge xs
    let out := solve median merged.1 merged.2 (k:ℝ) (lower (maxIndex lower)) U
    let π := recoveredPolicy p out.1
    out.1 = bellmanValue b (ambiguity d k) ∧
    π ∈ stdSimplex ℝ A ∧ worstPayoff b (ambiguity d k) π = out.1 ∧
    out.2 ≤ 2 * ∑ a, (p a).events.length := by
  classical
  let lower := fun a => (p a).lower
  let L := lower (maxIndex lower)
  have hmin (t : ℝ) (ht : t < L) : ¬ totalProjection d b t ≤ k := by
    intro h
    let i := maxIndex lower
    have hi := (hp i t).1 ht
    have hsum : projection (d i) (b i) t ≤ totalProjection d b t :=
      Finset.single_le_sum (f := fun a => projection (d a) (b a) t) (fun _ _ => bot_le) (Finset.mem_univ i)
    have hbad := (hsum.trans h).trans_lt ENNReal.coe_lt_top
    rw [hi] at hbad
    exact lt_irrefl _ hbad
  have hmax : totalProjection d b U ≤ k := by
    apply (totalProjection_le_iff d b k U hl).2
    refine ⟨nom, ⟨hn, ?_⟩, hU⟩
    change (∑ a, d a (nom a)) ≤ (k : ℝ≥0∞)
    simp [hz]
  have hrep (a : A) (x : ℝ) (hx : x ∈ Icc L U) :
      0 ≤ value (p a).first (p a).events x ∧
      projection (d a) (b a) x = ENNReal.ofReal (value (p a).first (p a).events x) := by
    have hlow := (le_maxIndex lower a).trans hx.1
    have hf := above_finite d b hp a hlow
    have he := (hp a x).2 hlow
    simp only [profile, signedCost, if_neg hf.ne, WithTop.coe_inj] at he
    rw [← he]
    exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hf.ne).symm⟩
  obtain ⟨hval, hcost⟩ := bellman_exact median d b nom k hn hz hl hv
    (fun a => (p a).first) (fun a => (p a).events) hmin hmax hrep hjoin
  obtain ⟨hπ, hopt⟩ := exact_policy d b k hk nom hn hz hl hv p hp
  dsimp only at hval hcost ⊢
  exact ⟨hval, hval.symm ▸ hπ, hval.symm ▸ hopt, hcost⟩

/-- Run the median-based value search and compute the exact policy from that
returned cap. The common lower endpoint and nominal upper bound are computed
from the action profiles and nominal rows. -/
theorem exact_update [DecidableEq A]
    (median : Median) (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0) (hk : 0 < k)
    (nom : A → S → ℝ) (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hv : ∀ a, RowConvex (d a))
    (p : A → Profile) (hp : Represents d b p)
    (hjoin : ∀ a e, e ∈ (p a).events → e.delta.eval e.atCap = 0) :
    let lower := fun a => (p a).lower
    let nominal := fun a => rowPayoff (b a) (nom a)
    let xs := Finset.univ.toList.map (fun a => ((p a).first, (p a).events))
    let merged := merge xs
    let out := solve median merged.1 merged.2 (k:ℝ) (lower (maxIndex lower)) (nominal (maxIndex nominal))
    let π := recoveredPolicy p out.1
    out.1 = bellmanValue b (ambiguity d k) ∧
    π ∈ stdSimplex ℝ A ∧ worstPayoff b (ambiguity d k) π = out.1 ∧
    out.2 ≤ 2 * ∑ a, (p a).events.length := by
  exact exact_update_to_cap median d b k hk nom hn hz hl hv p hp hjoin _
    (le_maxIndex (fun a => rowPayoff (b a) (nom a)))

end RobustMDP.ExactPolicy
