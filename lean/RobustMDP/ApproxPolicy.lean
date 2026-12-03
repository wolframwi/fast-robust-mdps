import RobustMDP.QuerySlack
import RobustMDP.FiniteCost

/-! # The certified-policy part of Theorem 1 -/

namespace RobustMDP.ApproxPolicy

open RobustMDP.Reduction RobustMDP.Inexact
open scoped BigOperators NNReal ENNReal

variable {A S : Type*} [Fintype A] [Fintype S]

def Guarantees (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (π : A → ℝ) (target : ℝ) :=
  π ∈ stdSimplex ℝ A ∧ ∀ p ∈ ambiguity d k, target ≤ mixedPayoff b p π

theorem weaken {d : A → (S → ℝ) → ℝ≥0∞} {b : A → S → ℝ} {k : ℝ≥0} {π : A → ℝ}
    {x y : ℝ} (h : Guarantees d b k π x) (hxy : y ≤ x) : Guarantees d b k π y :=
  ⟨h.1, fun p hp => hxy.trans (h.2 p hp)⟩

noncomputable def pureAction (i : A) (a : A) : ℝ := by
  classical
  exact if a = i then 1 else 0

theorem pure_guarantee (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (θ : ℝ) (i : A) (hp : ∀ p ∈ ambiguity d k, θ ≤ rowPayoff (b i) (p i)) :
    Guarantees d b k (pureAction i) θ := by
  classical
  refine ⟨⟨fun a => by by_cases h : a = i <;> simp [pureAction, h], by simp [pureAction]⟩, ?_⟩
  intro p h
  simpa [mixedPayoff, pureAction, ite_mul] using hp p h

theorem infinite_guarantee (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (θ : ℝ) (i : A) (hinf : projection (d i) (b i) θ = ⊤) :
    Guarantees d b k (pureAction i) θ := by
  apply pure_guarantee
  intro p hp
  by_contra! h
  have hbad := projection_le_cost (d := d i)
    (show p i ∈ cappedRows (b i) θ from ⟨hp.1 i, h.le⟩)
  rw [hinf] at hbad
  exact (FiniteCost.budget_toReal hp.2).1 i (top_unique hbad)

noncomputable def normalized (η : A → ℝ) (i : A) := η i / ∑ a, η a

/-- A multiplier certificate at a single tested cap, allowing negative finite
lower bounds and infinite values of the projection at other caps. -/
def Certified (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (θ : ℝ) (l η : A → ℝ) :=
  ∀ a, 0 ≤ η a ∧ ∀ t, ENNReal.ofReal (l a-η a*(t-θ)) ≤ projection (d a) (b a) t

theorem certify_sum (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (θ : ℝ) (l η : A → ℝ) (hc : Certified d b θ l η) {p : A → S → ℝ} (hp : p ∈ ambiguity d k) :
    (∑ a, l a) - (∑ a, η a*rowPayoff (b a) (p a)) + θ*(∑ a, η a) ≤ k := by
  obtain ⟨hfin, htotal⟩ := FiniteCost.budget_toReal hp.2
  calc
    _ = ∑ a, (l a-η a*(rowPayoff (b a) (p a)-θ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    _ ≤ ∑ a, (d a (p a)).toReal := Finset.sum_le_sum (fun a _ =>
      (ENNReal.ofReal_le_iff_le_toReal (hfin a)).mp (((hc a).2 _).trans
        (projection_le_cost ⟨hp.1 a, show rowPayoff (b a) (p a) ≤ rowPayoff (b a) (p a) from le_rfl⟩)))
    _ ≤ _ := htotal

theorem normalize_guarantee (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (θ target : ℝ) (l η : A → ℝ) (hc : Certified d b θ l η)
    (hη : 0 < ∑ a, η a) (hgap : target*(∑ a, η a) ≤ θ*(∑ a, η a) - ((k:ℝ) - ∑ a, l a)) :
    Guarantees d b k (normalized η) target := by
  refine ⟨⟨fun a => div_nonneg (hc a).1 hη.le, ?_⟩, ?_⟩
  · simp [normalized, ← Finset.sum_div, hη.ne']
  · intro p hp
    have h := certify_sum d b k θ l η hc hp
    have he : mixedPayoff b p (normalized η) = (∑ a, η a*rowPayoff (b a) (p a))/(∑ a, η a) := by
      unfold mixedPayoff normalized
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [he, le_div_iff₀ hη]
    linarith only [h, hgap]

/-- The nominal model bounds the total multiplier from below. -/
theorem denominator_bound (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (R θ : ℝ) (hθ : 0 ≤ θ) (hR : ∀ a i, b a i ≤ R) (l η : A → ℝ)
    (hc : Certified d b θ l η) : (∑ a, l a) ≤ R*(∑ a, η a) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hpay : rowPayoff (b a) (nom a) ≤ R := calc
    _ ≤ ∑ i, nom a i*R := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR a i) ((hn a).1 i)
    _ = _ := by rw [← Finset.sum_mul, (hn a).2, one_mul]
  have hzero := ((hc a).2 _).trans (projection_le_cost (d := d a)
    (show nom a ∈ cappedRows (b a) (rowPayoff (b a) (nom a)) from ⟨hn a, show rowPayoff (b a) (nom a) ≤ rowPayoff (b a) (nom a) from le_rfl⟩))
  rw [hz] at hzero
  have hb := ENNReal.ofReal_eq_zero.mp (le_antisymm hzero bot_le)
  nlinarith only [hb, mul_le_mul_of_nonneg_left (show rowPayoff (b a) (nom a) - θ ≤ R by linarith) (hc a).1]

/-- A strictly rejected finite lower aggregate gives a policy guaranteeing the
last lower endpoint of the outer bisection. -/
theorem rejected_guarantee (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (k : ℝ≥0) (R θ : ℝ) (hθ : 0 ≤ θ) (hb : ∀ a i, b a i ≤ R) (hR : 0 < R)
    (l η : A → ℝ) (hc : Certified d b θ l η) (hl : (k : ℝ) < ∑ a, l a) :
    Guarantees d b k (normalized η) θ := by
  have hden := denominator_bound d b nom hn hz R θ hθ hb l η hc
  apply normalize_guarantee d b k θ θ l η hc
  · by_contra! h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hR.le h, hden, hl, k.2]
  · linarith only [hl]

/-- When the certified intervals straddle the budget, the normalized policy
guarantees the tested cap minus ε/2. -/
theorem straddling_guarantee (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (k : ℝ≥0) (hk : 0 < k) (R ε θ : ℝ) (hθ : 0 ≤ θ) (hb : ∀ a i, b a i ≤ R)
    (hR : 0 < R) (hε : 0 < ε) (l η : A → ℝ) (hc : Certified d b θ l η)
    (hl : (k:ℝ) - ε*k/(2*R+ε) < ∑ a, l a) :
    Guarantees d b k (normalized η) (θ-ε/2) := by
  let e := ε*(k:ℝ)/(2*R+ε)
  have hk' : 0 < (k:ℝ) := hk
  have he : 0 < e := div_pos (mul_pos hε hk') (by positivity)
  have eid : e*(2*R+ε) = ε*(k:ℝ) := div_mul_cancel₀ _ (by positivity)
  have hden := denominator_bound d b nom hn hz R θ hθ hb l η hc
  have hL : (k:ℝ)-e < R*(∑ a, η a) := hl.trans_le hden
  have hfrac : e < ε/2*(∑ a, η a) := by
    apply (mul_lt_mul_iff_left₀ hR).mp
    nlinarith only [mul_lt_mul_of_pos_left hL hε, eid]
  have hη : 0 < ∑ a, η a := by
    by_contra! h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ε/2 by linarith) h, he, hfrac]
  apply normalize_guarantee d b k θ _ l η hc hη
  change (k:ℝ)-e < _ at hl
  linarith only [hl, hfrac]

/-- For a finite projection, the oracle's multiplier supports its reported
lower endpoint. An infinite report carries no multiplier requirement. -/
def OracleCertified (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ)
    (r : A → ℝ → Option (ℝ × ℝ)) (η : A → ℝ → ℝ) : Prop :=
  ∀ a t l u, r a t = some (l,u) → 0 ≤ η a t ∧ ∀ t',
    ENNReal.ofReal (l-η a t*(t'-t)) ≤ projection (d a) (b a) t'

noncomputable def policyAt (r : A → Option (ℝ × ℝ)) (η : A → ℝ) : A → ℝ := by
  classical
  exact if h : ∃ a, r a = none then pureAction h.choose else normalized η

variable [Nonempty A]

private theorem cap_policy (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hc : ∀ a, RowConvex (d a))
    (k : ℝ≥0) (hk : 0 < k) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hb0 : ∀ a i, 0 ≤ b a i) (hbR : ∀ a i, b a i ≤ R)
    (r : A → ℝ → Option (ℝ × ℝ)) (η : A → ℝ → ℝ)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (ho : ∀ a, Bounds (projection (d a) (b a) θ)
      (ε*k/((Fintype.card A : ℝ)*(2*R+ε))) (r a θ))
    (hcert : ∀ a l u, r a θ = some (l,u) → 0 ≤ η a θ ∧ ∀ t,
      ENNReal.ofReal (l-η a θ*(t-θ)) ≤ projection (d a) (b a) t) :
    let test := decideCap k (combine (fun a => r a θ))
    let π := policyAt (fun a => r a θ) (fun a => η a θ)
    (test = .below → Guarantees d b k π θ) ∧
    (test = .above → bellmanValue b (ambiguity d k) ≤ θ) ∧
    (test = .close → Guarantees d b k π (bellmanValue b (ambiguity d k)-ε)) := by
  classical
  dsimp only
  by_cases missing : ∃ a, r a θ = none
  · have h := missing.choose_spec
    have hbar : ¬ ∀ i, (r i θ).isSome = true := by
      intro hall
      simpa [h] using hall missing.choose
    have hinf := ho missing.choose
    rw [h] at hinf
    simp [combine, policyAt, missing, hbar, decideCap,
      infinite_guarantee d b k θ missing.choose hinf]
  · let lo := fun a => ((r a θ).getD (0,0)).1
    let up := fun a => ((r a θ).getD (0,0)).2
    let e := ε*(k:ℝ)/(2*R+ε)
    have hall (a : A) : (r a θ).isSome = true := by
      cases he : r a θ with
      | none => exact False.elim (missing ⟨a, he⟩)
      | some => rfl
    have entry (a : A) : r a θ = some (lo a, up a) := by
      cases he : r a θ with
      | none => exact False.elim (missing ⟨a, he⟩)
      | some pair => simp [lo, up, he]
    have cert : Certified d b θ lo (fun a => η a θ) :=
      fun a => hcert a (lo a) (up a) (entry a)
    have hcombine : combine (fun a => r a θ) = some (∑ a, lo a, ∑ a, up a) := by
      simp [combine, hall, lo, up]
    have hπ : policyAt (fun a => r a θ) (fun a => η a θ) = normalized (fun a => η a θ) := by
      simp [policyAt, missing]
    have hbounds := combine_spec (fun a => r a θ) (fun a => projection (d a) (b a) θ) _ ho
    rw [hcombine] at hbounds
    obtain ⟨Y, hY0, hY, hlow, hupper, hw⟩ := hbounds
    have cardA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hband : (Fintype.card A : ℝ)*(ε*(k:ℝ)/((Fintype.card A : ℝ)*(2*R+ε))) = e := by
      dsimp [e]; field_simp
    rw [hband] at hw
    rw [hcombine, hπ]
    change totalProjection d b θ = ENNReal.ofReal Y at hY
    by_cases above : (∑ a, up a) ≤ k
    · have hbound : totalProjection d b θ ≤ (k : ℝ≥0∞) := by
        rw [hY, ← ENNReal.ofReal_coe_nnreal (p := k)]
        exact ENNReal.ofReal_le_ofReal (hupper.trans above)
      simp [decideCap, above, (cap_iff d b nom hn hz hl hc k θ).mp hbound]
    · by_cases below : (k:ℝ) < ∑ a, lo a
      · simp [decideCap, above, below,
          rejected_guarantee d b nom hn hz k R θ hθ hbR hR lo _ cert below]
      · have hL : (k:ℝ)-e < ∑ a, lo a := by linarith only [hw, lt_of_not_ge above]
        have hlarge : Y ≤ (k:ℝ)+e := by linarith only [hupper, hw, le_of_not_gt below]
        have he : 0 ≤ e := div_nonneg (mul_nonneg hε.le k.2) (by positivity)
        let big : ℝ≥0 := ⟨(k:ℝ)+e, add_nonneg k.2 he⟩
        have hbudget : totalProjection d b θ ≤ (big : ℝ≥0∞) := by
          rw [hY, ← ENNReal.ofReal_coe_nnreal (p := big)]
          exact ENNReal.ofReal_le_ofReal hlarge
        have hfeas := (cap_iff d b nom hn hz hl hc big θ).mp hbudget
        have hkb : k ≤ big := by change (k:ℝ) ≤ k+e; linarith
        have hsens := (Budget.bellman_budget_sensitivity b d nom hn hz hl hc hk hkb hb0 hbR).2
        have hk' : 0 < (k:ℝ) := hk
        have eid : e*(2*R+ε) = ε*(k:ℝ) := div_mul_cancel₀ _ (by positivity)
        have hhalf : (1 - (k:ℝ)/big)*R ≤ ε/2 := by
          change (1-(k:ℝ)/(k+e))*R ≤ ε/2
          have hbpos : 0 < (k:ℝ)+e := add_pos_of_pos_of_nonneg hk' he
          have heq : (1-(k:ℝ)/(k+e))*R = e*R/(k+e) := by field_simp; ring
          rw [heq, div_le_iff₀ hbpos]
          nlinarith only [eid, mul_nonneg hε.le he]
        have hguar := straddling_guarantee d b nom hn hz k hk R ε θ hθ hbR hR hε lo _ cert hL
        have g := weaken hguar (show bellmanValue b (ambiguity d k)-ε ≤ θ-ε/2 by
          linarith only [hfeas, hsens, hhalf])
        simp [decideCap, above, below, g]

/-- Replay the same decisions as the value search, carrying the policy from the
most recent rejected lower endpoint. An uncertain cap uses its own policy. -/
noncomputable def searchPolicy (test : ℝ → Decision) (atCap : ℝ → A → ℝ)
    (l u : ℝ) (π : A → ℝ) : ℕ → (A → ℝ)
  | 0 => π
  | n+1 =>
    let m := (l+u)/2
    match test m with
    | .below => searchPolicy test atCap m u (atCap m) n
    | .above => searchPolicy test atCap l m π n
    | .close => atCap m

omit [Nonempty A] in
private theorem carried_policy (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (test : ℝ → Decision) (atCap : ℝ → A → ℝ) (V ε : ℝ) (good : ℝ → Prop)
    (hbelow : ∀ m, good m → 0 ≤ m → test m = .below → Guarantees d b k (atCap m) m)
    (habove : ∀ m, good m → 0 ≤ m → test m = .above → V ≤ m)
    (hclose : ∀ m, good m → 0 ≤ m → test m = .close → Guarantees d b k (atCap m) (V-ε))
    (n : ℕ) (l u : ℝ) (π : A → ℝ) (hπ : Guarantees d b k π l) (hl : 0 ≤ l)
    (hlu : l ≤ u) (hu : V ≤ u) (hw : (u-l)/2^n ≤ ε)
    (hgood : ∀ m ∈ queries test l u n, good m) :
    Guarantees d b k (searchPolicy test atCap l u π n) (V-ε) := by
  induction n generalizing l u π with
  | zero =>
    simp only [pow_zero, div_one] at hw
    exact weaken hπ (by linarith)
  | succ n ih =>
    let m := (l+u)/2
    have hml : l ≤ m := by dsimp [m]; linarith
    have hmu : m ≤ u := by dsimp [m]; linarith
    have hm := hl.trans hml
    rw [pow_succ, div_mul_eq_div_div] at hw
    have hw₁ : (u-m)/2^n ≤ ε := by convert hw using 1; dsimp [m]; ring
    have hw₂ : (m-l)/2^n ≤ ε := by convert hw using 1; dsimp [m]; ring
    have hgm := hgood m (List.mem_cons_self ..)
    cases h : test m with
    | below =>
      simpa [searchPolicy, ← show m = (l+u)/2 from rfl, h] using
        (ih m u (atCap m) (hbelow m hgm hm h) hm hmu hu hw₁ (fun t ht => hgood t (List.mem_cons_of_mem _
          (by simpa only [← show m = (l+u)/2 from rfl, h] using ht))))
    | above =>
      simpa [searchPolicy, ← show m = (l+u)/2 from rfl, h] using
        (ih l m π hπ hl hml (habove m hgm hm h) hw₂ (fun t ht => hgood t (List.mem_cons_of_mem _
          (by simpa only [← show m = (l+u)/2 from rfl, h] using ht))))
    | close => simpa [searchPolicy, ← show m = (l+u)/2 from rfl, h] using hclose m hgm hm h

/-- Theorem 1's policy guarantee against every admissible array of rows. The
initial action is the action attaining the max in the chosen lower endpoint.
For the ordinary bound its minimum payoff is L; under KL it suffices to take
its minimum over nominal support. -/
theorem bellman_policy_local (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hc : ∀ a, RowConvex (d a))
    (k : ℝ≥0) (hk : 0 < k) (R ε L : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hL : 0 ≤ L) (hLR : L ≤ R) (hb0 : ∀ a i, 0 ≤ b a i) (hbR : ∀ a i, b a i ≤ R)
    (initial : A) (hi : ∀ p ∈ ambiguity d k, L ≤ rowPayoff (b initial) (p initial))
    (r : A → ℝ → Option (ℝ × ℝ)) (η : A → ℝ → ℝ)
    (ho : ∀ a t, ε/2 < t-L → Bounds (projection (d a) (b a) t)
      (ε*k/((Fintype.card A : ℝ)*(2*R+ε))) (r a t))
    (hcert : ∀ a t, ε/2 < t-L → ∀ l u, r a t = some (l,u) → 0 ≤ η a t ∧ ∀ t',
      ENNReal.ofReal (l-η a t*(t'-t)) ≤ projection (d a) (b a) t') :
    let test := fun t => decideCap k (combine (fun a => r a t))
    let atCap := fun t => policyAt (fun a => r a t) (fun a => η a t)
    let π := searchPolicy test atCap L R (pureAction initial) (Bisection.steps (R-L) ε)
    Guarantees d b k π (bellmanValue b (ambiguity d k)-ε) := by
  have hcap (m : ℝ) (hgood : ε/2 < m-L) (hm : 0 ≤ m) :=
    cap_policy d b nom hn hz hl hc k hk R ε hR hε hb0 hbR r η m hm
      (fun a => ho a m hgood) (fun a => hcert a m hgood)
  have hu : bellmanValue b (ambiguity d k) ≤ R := by
    apply (cap_iff d b nom hn hz hl hc k R).1
    apply (totalProjection_le_iff d b k R hl).2
    refine ⟨nom, ⟨hn, ?_⟩, fun a => ?_⟩
    · change (∑ a, d a (nom a)) ≤ (k : ℝ≥0∞)
      simp [hz]
    · calc
        _ ≤ ∑ i, nom a i*R := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbR a i) ((hn a).1 i)
        _ = _ := by rw [← Finset.sum_mul, (hn a).2, one_mul]
  exact carried_policy d b k _ _ _ ε (fun m => ε/2 < m-L) (fun m hg hm => (hcap m hg hm).1)
    (fun m hg hm => (hcap m hg hm).2.1) (fun m hg hm => (hcap m hg hm).2.2) _ L R _
    (pure_guarantee d b k L initial hi) hL hLR hu
    (Bisection.steps_suffice hε) (fun _ ht => projection_query_slack _ _ _ _ hLR hε L le_rfl ht)

/-- Global certification implies certification on the queried caps. -/
theorem bellman_policy (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hc : ∀ a, RowConvex (d a))
    (k : ℝ≥0) (hk : 0 < k) (R ε L : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hL : 0 ≤ L) (hLR : L ≤ R) (hb0 : ∀ a i, 0 ≤ b a i) (hbR : ∀ a i, b a i ≤ R)
    (initial : A) (hi : ∀ p ∈ ambiguity d k, L ≤ rowPayoff (b initial) (p initial))
    (r : A → ℝ → Option (ℝ × ℝ)) (η : A → ℝ → ℝ)
    (ho : ∀ a t, Bounds (projection (d a) (b a) t)
      (ε*k/((Fintype.card A : ℝ)*(2*R+ε))) (r a t))
    (hcert : OracleCertified d b r η) :
    let test := fun t => decideCap k (combine (fun a => r a t))
    let atCap := fun t => policyAt (fun a => r a t) (fun a => η a t)
    let π := searchPolicy test atCap L R (pureAction initial) (Bisection.steps (R-L) ε)
    Guarantees d b k π (bellmanValue b (ambiguity d k)-ε) := by
  exact bellman_policy_local d b nom hn hz hl hc k hk R ε L hR hε hL hLR hb0 hbR initial hi r η
    (fun a t _ => ho a t) (fun a t _ => hcert a t)

/-- The ordinary initialization of the paper always supplies the certificate
needed by `bellman_policy`. The two extremal properties characterize the
chosen number as the maximum, over actions, of the minimum state payoff. -/
theorem ordinary_initial [Nonempty S] (d : A → (S → ℝ) → ℝ≥0∞) (b : A → S → ℝ) (k : ℝ≥0)
    (R : ℝ) (hb0 : ∀ a i, 0 ≤ b a i) (hbR : ∀ a i, b a i ≤ R) :
    ∃ (a : A) (j : S), (∀ i, b a j ≤ b a i) ∧ (∀ a', ∃ i, b a' i ≤ b a j) ∧
      0 ≤ b a j ∧ b a j ≤ R ∧ ∀ p ∈ ambiguity d k, b a j ≤ rowPayoff (b a) (p a) := by
  classical
  have hm (a : A) : ∃ j, ∀ i, b a j ≤ b a i := by
    obtain ⟨j, _, h⟩ := Finset.univ.exists_min_image (b a) Finset.univ_nonempty
    exact ⟨j, fun i => h i (Finset.mem_univ _)⟩
  choose j hj using hm
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun a => b a (j a)) Finset.univ_nonempty
  refine ⟨a, j a, hj a, fun a' => ⟨j a', ha a' (Finset.mem_univ _)⟩,
    hb0 a (j a), hbR a (j a), ?_⟩
  intro p hp
  calc
    b a (j a) = ∑ i, p a i*b a (j a) := by rw [← Finset.sum_mul, (hp.1 a).2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj a i) ((hp.1 a).1 i)

/-- One outer pass yields both a cap and a policy, and records the number of
rounds of action-oracle requests. -/
structure Update (A : Type*) where
  value : ℝ
  policy : A → ℝ
  rounds : ℕ

noncomputable def searchUpdate (observe : ℝ → Decision × (A → ℝ)) (l u : ℝ) (π : A → ℝ) : ℕ → Update A
  | 0 => ⟨(l+u)/2,π,0⟩
  | n+1 =>
    let m := (l+u)/2
    let ans := observe m
    match ans.1 with
    | .close => ⟨m,ans.2,1⟩
    | .below =>
      let rest := searchUpdate observe m u ans.2 n
      {rest with rounds := rest.rounds+1}
    | .above =>
      let rest := searchUpdate observe l m π n
      {rest with rounds := rest.rounds+1}

omit [Fintype A] [Nonempty A] in
theorem searchUpdate_eq (observe : ℝ → Decision × (A → ℝ)) (n : ℕ) (l u : ℝ) (π : A → ℝ) :
    let test := fun t => (observe t).1
    let atCap := fun t => (observe t).2
    let out := searchUpdate observe l u π n
    out.value = (search test l u n).1 ∧ out.policy = searchPolicy test atCap l u π n ∧
    out.rounds = (search test l u n).2 := by
  induction n generalizing l u π with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    let m := (l+u)/2
    cases h : (observe m).1 with
    | close => simp [searchUpdate,search,searchPolicy,← show m = (l+u)/2 from rfl,h]
    | below =>
      obtain ⟨hv,hp,hr⟩ := ih m u (observe m).2
      simpa only [searchUpdate,search,searchPolicy,← show m = (l+u)/2 from rfl,h,
        Nat.add_left_inj] using And.intro hv (And.intro hp hr)
    | above =>
      obtain ⟨hv,hp,hr⟩ := ih l m π
      simpa only [searchUpdate,search,searchPolicy,← show m = (l+u)/2 from rfl,h,
        Nat.add_left_inj] using And.intro hv (And.intro hp hr)

/-- Each action supplies its interval and multiplier at the same tested cap. -/
noncomputable def observe (k : ℝ≥0) (r : A → ℝ → Option (ℝ × ℝ)) (η : A → ℝ → ℝ)
    (t : ℝ) : Decision × (A → ℝ) :=
  let intervals := fun a => r a t
  (decideCap k (combine intervals), policyAt intervals (fun a => η a t))

/-- Theorem 1 for localized action oracles. The interval and multiplier
requirements apply only above `L+ε/2`. The returned scalar, policy and
query count belong to the same outer run starting from the specified action. -/
theorem bellman_update_local (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S)) (hc : ∀ a, RowConvex (d a))
    (k : ℝ≥0) (hk : 0 < k) (R ε L : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hL : 0 ≤ L) (hLR : L ≤ R) (hb0 : ∀ a i, 0 ≤ b a i) (hbR : ∀ a i, b a i ≤ R)
    (initial : A) (hi : ∀ p ∈ ambiguity d k, L ≤ rowPayoff (b initial) (p initial))
    (r : A → ℝ → Option (ℝ × ℝ)) (η : A → ℝ → ℝ)
    (ho : ∀ a t, ε/2 < t-L → Bounds (projection (d a) (b a) t)
      (ε*k/((Fintype.card A : ℝ)*(2*R+ε))) (r a t))
    (hcert : ∀ a t, ε/2 < t-L → ∀ l u, r a t = some (l,u) → 0 ≤ η a t ∧ ∀ t',
      ENNReal.ofReal (l-η a t*(t'-t)) ≤ projection (d a) (b a) t') :
    let out := searchUpdate (observe k r η) L R (pureAction initial) (Bisection.steps (R-L) ε)
    let V := bellmanValue b (ambiguity d k)
    |out.value-V| ≤ ε ∧ Guarantees d b k out.policy (V-ε) ∧
      out.rounds * Fintype.card A ≤ Bisection.steps R ε * Fintype.card A := by
  let V := bellmanValue b (ambiguity d k)
  have hv := (bellmanValue_isLeast b d k nom hn hz hl hc).1
  obtain ⟨p,hp,hcap⟩ := (totalProjection_le_iff d b k V hl).1 hv
  have hiV : L ≤ V := (hi p hp).trans (hcap initial)
  have hval := bellman_search_local d b nom hn hz hl hc k hk hε hR hb0 hbR hL hLR hiV r ho
  have hpol := bellman_policy_local d b nom hn hz hl hc k hk R ε L hR hε hL hLR hb0 hbR initial hi r η ho hcert
  obtain ⟨hv',hp',hc'⟩ := searchUpdate_eq (observe k r η) (Bisection.steps (R-L) ε) L R (pureAction initial)
  dsimp only
  rw [hv',hp',hc']
  exact ⟨hval.1,hpol,hval.2⟩

end RobustMDP.ApproxPolicy
