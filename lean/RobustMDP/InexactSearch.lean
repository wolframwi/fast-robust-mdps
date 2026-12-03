import RobustMDP.BudgetBellman
import RobustMDP.ConcaveSearch

/-! # Bisection with inaccurate projections (Theorem 1, Appendix A)

A missing interval represents an infinite projection. Two finite endpoints may
straddle the budget. In that case the algorithm returns its current cap.
-/

namespace RobustMDP.Inexact

open scoped NNReal ENNReal BigOperators
open RobustMDP Reduction Set

inductive Decision where
  | below | above | close
  deriving DecidableEq

/-- The result stores the cap and the number of oracle calls. -/
noncomputable def search (test : ℝ → Decision) (l u : ℝ) : ℕ → ℝ × ℕ
  | 0 => ((l + u) / 2, 0)
  | n+1 =>
    let m := (l + u) / 2
    match test m with
    | .close => (m, 1)
    | .below =>
      let (v, c) := search test m u n
      (v, c+1)
    | .above =>
      let (v, c) := search test l m n
      (v, c+1)

theorem search_spec (test : ℝ → Decision) {v ε : ℝ}
    (hbelow : ∀ m, test m = .below → m ≤ v)
    (habove : ∀ m, test m = .above → v ≤ m)
    (hclose : ∀ m, test m = .close → |m-v| ≤ ε)
    (n : ℕ) (l u : ℝ) (hl : l ≤ v) (hu : v ≤ u) (hw : (u-l) / 2^n ≤ ε) :
    |(search test l u n).1 - v| ≤ ε ∧ (search test l u n).2 ≤ n := by
  induction n generalizing l u with
  | zero =>
    simp only [pow_zero, div_one] at hw
    exact ⟨abs_le.mpr ⟨by dsimp [search]; linarith, by dsimp [search]; linarith⟩, le_rfl⟩
  | succ n ih =>
    let m := (l+u)/2
    rw [pow_succ, div_mul_eq_div_div] at hw
    have hw₁ : (u-m) / 2^n ≤ ε := by
      convert hw using 1
      dsimp [m]
      ring
    have hw₂ : (m-l) / 2^n ≤ ε := by
      convert hw using 1
      dsimp [m]
      ring
    cases h : test m with
    | below =>
      have h' := ih m u (hbelow _ h) hu hw₁
      simpa only [search, ← show m = (l+u)/2 from rfl, h, Nat.add_le_add_iff_right] using h'
    | above =>
      have h' := ih l m hl (habove _ h) hw₂
      simpa only [search, ← show m = (l+u)/2 from rfl, h, Nat.add_le_add_iff_right] using h'
    | close =>
      simp only [search, ← show m = (l+u)/2 from rfl, h]
      exact ⟨hclose m h, by omega⟩

/-- Each finite interval gives a real value for the extended projection.
This allows negative certified lower bounds. -/
def Bounds (P : ℝ≥0∞) (δ : ℝ) : Option (ℝ × ℝ) → Prop
  | none => P = ⊤
  | some (l,u) => ∃ y : ℝ, 0 ≤ y ∧ P = ENNReal.ofReal y ∧ l ≤ y ∧ y ≤ u ∧ u-l ≤ δ

noncomputable def combine {A : Type*} [Fintype A] (r : A → Option (ℝ × ℝ)) :
    Option (ℝ × ℝ) := by
  classical
  exact if ∀ i, (r i).isSome then
    some (∑ i, ((r i).getD (0,0)).1, ∑ i, ((r i).getD (0,0)).2) else none

theorem combine_spec {A : Type*} [Fintype A] (r : A → Option (ℝ × ℝ))
    (P : A → ℝ≥0∞) (δ : ℝ) (h : ∀ i, Bounds (P i) δ (r i)) :
    Bounds (∑ i, P i) (Fintype.card A * δ) (combine r) := by
  classical
  unfold combine
  split_ifs with hall
  · have hf (i : A) : ∃ y : ℝ, 0 ≤ y ∧ P i = ENNReal.ofReal y ∧
        ((r i).getD (0,0)).1 ≤ y ∧ y ≤ ((r i).getD (0,0)).2 ∧
        ((r i).getD (0,0)).2 - ((r i).getD (0,0)).1 ≤ δ := by
      cases hi : r i with
      | none => simpa [hi] using hall i
      | some pair =>
        rcases pair with ⟨l,u⟩
        simpa [hi, Bounds] using h i
    choose y hy hP hl hu hw using hf
    refine ⟨∑ i, y i, Finset.sum_nonneg (fun i _ => hy i), ?_,
      Finset.sum_le_sum (fun i _ => hl i), Finset.sum_le_sum (fun i _ => hu i), ?_⟩
    · simp only [hP, ENNReal.ofReal_sum_of_nonneg (fun i _ => hy i)]
    · rw [← Finset.sum_sub_distrib]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hn : r i = none := by cases he : r i <;> simp_all
    have htop : P i = ⊤ := by simpa [hn, Bounds] using h i
    change (∑ i, P i) = ⊤
    apply top_unique
    rw [← htop]
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)

noncomputable def decideCap (k : ℝ) : Option (ℝ × ℝ) → Decision
  | none => .below
  | some (l,u) => if u ≤ k then .above else if k < l then .below else .close

/-- `value j` is the least feasible cap at shared budget `j`. The only
regularity used by the uncertain branch is the explicit sensitivity estimate. -/
theorem decisions (H : ℝ → ℝ≥0∞) (value : ℝ≥0 → ℝ) (k small large : ℝ≥0)
    (hfirst : ∀ (j : ℝ≥0) (t : ℝ), H t ≤ (j : ℝ≥0∞) ↔ value j ≤ t)
    {e ε : ℝ} (hsmall : (small : ℝ) = k-e) (hlarge : (large : ℝ) = k+e)
    (hord : value large ≤ value k ∧ value k ≤ value small)
    (hwidth : value small - value large ≤ ε)
    (oracle : ℝ → Option (ℝ × ℝ)) (ho : ∀ t, Bounds (H t) e (oracle t)) (t : ℝ) :
    let test := decideCap k (oracle t)
    (test = .below → t ≤ value k) ∧ (test = .above → value k ≤ t) ∧
      (test = .close → |t-value k| ≤ ε) := by
  cases ht : oracle t with
  | none =>
    have h := ho t
    rw [ht] at h
    have hn : ¬ value k ≤ t := by
      rw [← hfirst, (show H t = ⊤ from h)]
      simp
    simp [decideCap, le_of_not_ge hn]
  | some pair =>
    obtain ⟨l,u⟩ := pair
    have h := ho t
    rw [ht] at h
    obtain ⟨y, hy, he, hl, hu, hw⟩ := h
    have hh (j : ℝ≥0) : value j ≤ t ↔ y ≤ j := by
      rw [← hfirst, he, ← ENNReal.ofReal_coe_nnreal (p := j)]
      exact ENNReal.ofReal_le_ofReal_iff (p := y) (q := (j : ℝ)) j.2
    by_cases huc : u ≤ k
    · simp [decideCap, huc, (hh k).2 (hu.trans huc)]
    · by_cases hcl : (k : ℝ) < l
      · have hv : t ≤ value k := le_of_not_ge (fun hbad => (not_lt.mpr ((hh k).1 hbad)) (hcl.trans_le hl))
        simp [decideCap, huc, hcl, hv]
      · have hlo : value large ≤ t := (hh large).2 (by rw [hlarge]; linarith)
        have hup : t ≤ value small := by
          apply le_of_not_ge
          intro hh'
          have := (hh small).1 hh'
          rw [hsmall] at this
          linarith
        have habs : |t - value k| ≤ ε := abs_le.mpr
          ⟨by linarith [hord.2], by linarith [hord.1]⟩
        simp [decideCap, huc, hcl, habs]


variable {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]

/-- Proposition 1 as a test at any cap, using the same Bellman value. -/
theorem cap_iff (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hc : ∀ a, RowConvex (d a)) (k : ℝ≥0) (t : ℝ) :
    totalProjection d b t ≤ (k : ℝ≥0∞) ↔ bellmanValue b (ambiguity d k) ≤ t := by
  have hv := bellmanValue_isLeast b d k nom hn hz hl hc
  refine ⟨fun h => hv.2 h, fun h => ?_⟩
  obtain ⟨p, hp, hpay⟩ := (totalProjection_le_iff d b k _ hl).1 hv.1
  exact (totalProjection_le_iff d b k t hl).2 ⟨p, hp, fun a => (hpay a).trans h⟩

/-- Value part of Theorem 1 for one state. Each call of the test requests one
interval per action. Repeating independently gives the all-state bound.
The lower endpoint can be any valid nonnegative cap lower bound. -/
theorem bellman_search (d : A → (S → ℝ) → ℝ≥0∞) (b nom : A → S → ℝ)
    (hn : ∀ a, nom a ∈ stdSimplex ℝ S) (hz : ∀ a, d a (nom a) = 0)
    (hl : ∀ a, LowerSemicontinuousOn (d a) (stdSimplex ℝ S))
    (hc : ∀ a, RowConvex (d a)) (k : ℝ≥0) (hk : 0 < k) {R ε L : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hb₀ : ∀ a s, 0 ≤ b a s) (hbR : ∀ a s, b a s ≤ R)
    (hL0 : 0 ≤ L) (hL : L ≤ bellmanValue b (ambiguity d k))
    (oracle : A → ℝ → Option (ℝ × ℝ))
    (ho : ∀ a t, Bounds (projection (d a) (b a) t)
      (ε * k / ((Fintype.card A : ℝ) * (2*R + ε))) (oracle a t)) :
    let test := fun t => decideCap k (combine (fun a => oracle a t))
    let n := Bisection.steps (R-L) ε
    |(search test L R n).1 - bellmanValue b (ambiguity d k)| ≤ ε ∧
      (search test L R n).2 * Fintype.card A ≤ Bisection.steps R ε * Fintype.card A := by
  let e := ε * (k : ℝ) / (2 * R + ε)
  have hk' : (0 : ℝ) < k := hk
  have hband := Bisection.early_stop_error hε hR hk'
  change 0 < (k : ℝ) - e ∧ (1 - ((k : ℝ)-e)/(k+e))*R < ε at hband
  have he : 0 ≤ e := by dsimp [e]; positivity
  let small : ℝ≥0 := ⟨(k:ℝ)-e,hband.1.le⟩
  let large : ℝ≥0 := ⟨(k:ℝ)+e, add_nonneg k.2 he⟩
  have hsk : small ≤ k := by change (k:ℝ)-e ≤ k; linarith
  have hkl : k ≤ large := by change (k:ℝ) ≤ k+e; linarith
  let v := fun j => bellmanValue b (ambiguity d j)
  have sensitivity (a b' : ℝ≥0) (h : 0 < a) (h' : a ≤ b') :=
    Budget.bellman_budget_sensitivity b d nom hn hz hl hc h h' hb₀ hbR
  have hs : 0 < small := hband.1
  have hord : v large ≤ v k ∧ v k ≤ v small :=
    ⟨sub_nonneg.mp (sensitivity k large hk hkl).1, sub_nonneg.mp (sensitivity small k hs hsk).1⟩
  have hwidth : v small - v large ≤ ε :=
    (sensitivity small large hs (hsk.trans hkl)).2.trans hband.2.le
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have herm : (Fintype.card A : ℝ) * (ε * k / ((Fintype.card A : ℝ) * (2*R+ε))) = e := by
    dsimp [e]; field_simp
  have hbounds (t : ℝ) : Bounds (totalProjection d b t) e (combine (fun a => oracle a t)) := by
    simpa only [herm, totalProjection] using combine_spec (fun a => oracle a t)
      (fun a => projection (d a) (b a) t) _ (fun a => ho a t)
  have htest := decisions (totalProjection d b) v k small large (cap_iff d b nom hn hz hl hc)
    (e := e) rfl rfl hord hwidth _ hbounds
  have hu : v k ≤ R := by
    apply (cap_iff d b nom hn hz hl hc k R).1
    apply (totalProjection_le_iff d b k R hl).2
    refine ⟨nom, ⟨hn, ?_⟩, fun a => ?_⟩
    · change (∑ a, d a (nom a)) ≤ (k : ℝ≥0∞)
      simp [hz]
    · calc
        rowPayoff (b a) (nom a) ≤ ∑ s, nom a s * R := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hbR a s) ((hn a).1 s)
        _ = R := by rw [← Finset.sum_mul, (hn a).2, one_mul]
  have hw : (R-L) / 2 ^ Bisection.steps (R-L) ε ≤ ε := Bisection.steps_suffice hε
  have hit := search_spec _ (fun m => (htest m).1) (fun m => (htest m).2.1)
    (fun m => (htest m).2.2) _ L R hL hu hw
  have hsteps := Bisection.steps_mono (sub_nonneg.2 (hL.trans hu)) (sub_le_self R hL0) hε
  exact ⟨hit.1, Nat.mul_le_mul_right _ (hit.2.trans hsteps)⟩

end RobustMDP.Inexact
