import RobustMDP.BurgProjection
import RobustMDP.ConcaveSearch

/-! # Theorem 7: certified bisection for the Burg projection -/

namespace RobustMDP.BurgSearch

open Set Real RobustMDP.BurgNormalization RobustMDP.PhiProjection RobustMDP.PhiDuality
open scoped ENNReal BigOperators

variable {S : Type*} [Fintype S]

noncomputable def rate (b : S → ℝ) (β m : ℝ) (i : S) := (b i-β)/(β-m)
noncomputable def slope (q b : S → ℝ) (β m t : ℝ) :=
  ∑ i, q i * (rate b β m i / uniArg b β m t i)

omit [Fintype S] in
theorem arg_pos (b : S → ℝ) {β m t : ℝ} (hβ : m < β) (hm : ∀ i, m ≤ b i)
    (ht : t ∈ Ico 0 1) (i : S) : 0 < uniArg b β m t i := by
  have hrat : -1 ≤ rate b β m i := (le_div_iff₀ (sub_pos.mpr hβ)).mpr (by linarith [hm i])
  have hmul := mul_le_mul_of_nonneg_left hrat ht.1
  change 0 < 1+t*rate b β m i
  linarith [ht.2]

/-- The supporting slope used in a midpoint test is the ordinary derivative. -/
theorem hasDerivAt_value (q b : S → ℝ) {β m t : ℝ} (hβ : m < β) (hm : ∀ i, m ≤ b i)
    (ht : t ∈ Ico 0 1) : HasDerivAt (uniValue q b β m) (slope q b β m t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have harg : HasDerivAt (fun x => uniArg b β m x i) (rate b β m i) t := by
    simpa only [zero_add, one_mul] using (hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_id t).mul_const (rate b β m i))
  exact (harg.log (arg_pos b hβ hm ht i).ne').const_mul (q i)

/-- The sum of the logarithmic tangents bounds the objective on its whole
finite domain, including a finite value at 1. -/
theorem tangent (q b : S → ℝ) {β m t y : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hβ : m < β) (hm : ∀ i, m ≤ b i) (ht : t ∈ Ico 0 1)
    (hy : uniFeasible q b β m y) :
    uniValue q b β m y ≤ uniValue q b β m t + slope q b β m t * (y-t) := by
  unfold uniValue slope
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases (hq i).eq_or_lt with hz | hz
  · simp [← hz]
  · let T := uniArg b β m t i
    let Y := uniArg b β m y i
    have hT : 0 < T := arg_pos b hβ hm ht i
    have hY : 0 < Y := hy.2.2 i hz
    have h := log_le_sub_one_of_pos (div_pos hY hT)
    rw [log_div hY.ne' hT.ne'] at h
    have he : Y/T-1 = (rate b β m i / T)*(y-t) := by
      field_simp [hT.ne']
      dsimp [Y,T,uniArg,rate]
      ring
    rw [he] at h
    have h' := mul_le_mul_of_nonneg_left h hz.le
    change q i*log Y ≤ q i*log T + q i*(rate b β m i/T)*(y-t)
    linarith

theorem slope_le (q b : S → ℝ) {β m t M ω : ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (hβ : m < β) (hm : ∀ i, m ≤ b i) (hb : ∀ i, b i ≤ M) (hβ0 : 0 ≤ β)
    (hM : 0 ≤ M) (hω : 0 < ω) (hgap : ω ≤ β-m) (ht : t ∈ Ico 0 1) :
    slope q b β m t ≤ M/ω := by
  calc
    _ ≤ ∑ i, q i*(M/ω) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hq i)
      have h1 : rate b β m i / uniArg b β m t i ≤ rate b β m i := by
        apply (div_le_iff₀ (arg_pos b hβ hm ht i)).mpr
        change rate b β m i ≤ rate b β m i * (1+t*rate b β m i)
        nlinarith [mul_nonneg ht.1 (sq_nonneg (rate b β m i))]
      exact h1.trans ((div_le_div_of_nonneg_right (by linarith [hb i] : b i-β ≤ M)
        (hω.le.trans hgap)).trans (div_le_div_of_nonneg_left hM hω hgap))
    _ = M/ω := by rw [← Finset.sum_mul, hs, one_mul]

/-- Each normalized dual trial is an affine lower bound for the generalized
projection at any other cap. Infinite-cost or infeasible trials cause no
exception to the order inequality. -/
theorem multiplier_certificate (q b : S → ℝ) {β m t : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hβ : m < β) (hm : ∀ i, m ≤ b i) (ht : uniFeasible q b β m t) (β' : ℝ) :
    ENNReal.ofReal (uniValue q b β m t - t/(β-m)*(β'-β)) ≤
      Reduction.projection (deviation (fun i => BurgEntropy.fee (q i))) b β' := by
  let F := fun i => BurgEntropy.fee (q i)
  let η := t/(β-m)
  let ζ := β*η
  obtain ⟨hfeas,he⟩ := normalized_pair q b (sub_pos.mpr hβ) hm ht
  apply le_sInf
  rintro _ ⟨p,hp,rfl⟩
  by_cases hf : deviation F p = ⊤
  · change _ ≤ deviation F p
    simp [hf]
  have hfp (i : S) : F i (p i) ≠ ⊤ := ENNReal.sum_ne_top.mp hf i (Finset.mem_univ i)
  have harg (i : S) : conjugate (dom (F i)) (fun x => (F i x).toReal)
      (ζ-η*b i) (-(q i*log (biArg b η ζ i))) := by
    apply (BurgProjection.coordinate_conjugate (hq i)).mpr
    have h0 := hfeas.2.1 i
    have hst := hfeas.2.2 i
    change 0 ≤ 1+η*b i-ζ at h0
    change (0 < q i → 0 < 1+η*b i-ζ) at hst
    refine ⟨by linarith, fun hi => by linarith [hst hi], ?_⟩
    rw [show 1-(ζ-η*b i) = biArg b η ζ i by unfold biArg; ring, neg_mul]
  have hb i := (harg i).1
    (show (ζ-η*b i)*p i-(F i (p i)).toReal ∈ (fun x => (ζ-η*b i)*x-(F i x).toReal) '' dom (F i)
      from ⟨p i, ⟨hp.1.1 i,lt_top_iff_ne_top.mpr (hfp i)⟩, rfl⟩)
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun i _ => hb i)
  have hid : (∑ i, ((ζ-η*b i)*p i-(F i (p i)).toReal)) =
      ζ*PhiDuality.mass p - η*PhiDuality.reward b p - (deviation F p).toReal := by
    rw [deviation, ENNReal.toReal_sum (fun i _ => hfp i)]
    unfold PhiDuality.mass PhiDuality.reward
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hid, Finset.sum_neg_distrib, show PhiDuality.mass p = 1 from hp.1.2, mul_one] at hh
  have hpay : PhiDuality.reward b p ≤ β' := (reward_eq b p).le.trans hp.2
  have hη : 0 ≤ η := div_nonneg ht.1 (sub_pos.mpr hβ).le
  have hreal : uniValue q b β m t - η*(β'-β) ≤ (deviation F p).toReal := by
    change -β*η+ζ + (∑ i, q i*log (biArg b η ζ i)) = uniValue q b β m t at he
    rw [← he]
    linarith [mul_le_mul_of_nonneg_left hpay hη]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (by rw [ENNReal.ofReal_toReal hf])

/-- Exactly the prescribed number of midpoint tests yields the certified
objective interval and a lower endpoint valid at every cap. -/
theorem burg_search (q b : S → ℝ) {β m M ω δ : ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (hm : ∀ i, m ≤ b i) (hmin : ∃ i, b i = m) (hb : ∀ i, b i ≤ M)
    (hM : 0 ≤ M) (hβ0 : 0 ≤ β) (hω : 0 < ω) (hgap : ω ≤ β-m) (hδ : 0 < δ) :
    let d := deviation (fun i => BurgEntropy.fee (q i))
    let n := Bisection.steps (M/ω) δ
    let br := Bisection.bracket (fun t => decide (0 < slope q b β m t)) 0 1 n
    let low := uniValue q b β m br.1
    low ≤ (Reduction.projection d b β).toReal ∧
      (Reduction.projection d b β).toReal ≤ low+(M/ω)/2^n ∧ (M/ω)/2^n ≤ δ ∧
      ∀ β', ENNReal.ofReal (low-br.1/(β-m)*(β'-β)) ≤ Reduction.projection d b β' := by
  have hβ : m < β := by linarith
  obtain ⟨_,hmax⟩ := BurgProjection.burg_projection q b hq hs hm hmin hβ
  let D := {t | uniFeasible q b β m t}
  let f := uniValue q b β m
  let s := slope q b β m
  let n := Bisection.steps (M/ω) δ
  have hD : Ico 0 1 ⊆ D := fun t ht => ⟨ht.1,ht.2.le, fun i _ => arg_pos b hβ hm ht i⟩
  obtain ⟨x,hx,he⟩ := hmax.1
  have hinit : ∃ x ∈ Icc 0 1, x ∈ D ∧ ∀ y ∈ D, f y ≤ f x :=
    ⟨x, ⟨hx.1,hx.2.1⟩,hx, fun y hy => (hmax.2 ⟨y, hy, rfl⟩).trans he.le⟩
  have ht : ∀ t ∈ Ico 0 1, ∀ y ∈ D, f y ≤ f t + s t*(y-t) :=
    fun _ ht _ hy => tangent q b hq hβ hm ht hy
  obtain ⟨y,hy,hym,hlo,hhi⟩ := Bisection.value_interval_Ico D f s 0 1 zero_lt_one hD
    hinit ht (div_nonneg hM hω.le) (fun _ ht => slope_le q b hq hs hβ hm hb hβ0 hM hω hgap ht) n
  have hye : f y = (Reduction.projection (deviation (fun i => BurgEntropy.fee (q i))) b β).toReal :=
    le_antisymm (hmax.2 ⟨y,hy,rfl⟩) (he.le.trans (hym x hx))
  rw [hye] at hlo hhi
  refine ⟨hlo, by simpa [mul_div_assoc] using hhi, Bisection.steps_suffice hδ, ?_⟩
  obtain ⟨hl, hu, hlt, _⟩ := Bisection.preserves_max_Ico D f s 0 1 zero_lt_one hD hinit ht n
  exact multiplier_certificate q b hq hβ hm (hD ⟨hl,hlt.trans_le hu⟩)

/-- Each midpoint sums one rational term per state. The returned count is
the number of visits to the list of states. -/
noncomputable def scan (q b : S → ℝ) (β m t : ℝ) : List S → ℝ × ℕ
  | [] => (0, 0)
  | i :: is =>
    let rest := scan q b β m t is
    let z := rate b β m i
    (q i*(z/(1+t*z)) + rest.1, rest.2 + 1)

omit [Fintype S] in
theorem scan_spec (q b : S → ℝ) (β m t : ℝ) (is : List S) :
    (scan q b β m t is).1 = (is.map (fun i => q i*(rate b β m i / uniArg b β m t i))).sum ∧
    (scan q b β m t is).2 = is.length := by
  induction is with
  | nil => exact ⟨rfl, rfl⟩
  | cons i is ih => simp [scan, ih.1, ih.2, uniArg, rate]

theorem midpoint_work (q b : S → ℝ) (β m t : ℝ) :
    let r := scan q b β m t Finset.univ.toList
    r.1 = slope q b β m t ∧ r.2 = Fintype.card S := by
  obtain ⟨h, hn⟩ := scan_spec q b β m t Finset.univ.toList
  exact ⟨by rwa [Finset.sum_map_toList] at h, by simpa using hn⟩

/-- The actual midpoint loop with its accumulated number of state visits. -/
noncomputable def run (q b : S → ℝ) (β m : ℝ) : ℕ → (ℝ × ℝ) × ℕ
  | 0 => ((0,1),0)
  | n+1 =>
    let r := run q b β m n
    let mid := (r.1.1+r.1.2)/2
    let step := scan q b β m mid Finset.univ.toList
    (if 0 < step.1 then (mid,r.1.2) else (r.1.1,mid), r.2+step.2)

theorem run_spec (q b : S → ℝ) (β m : ℝ) (n : ℕ) :
    run q b β m n =
      (Bisection.bracket (fun t => decide (0 < slope q b β m t)) 0 1 n, n*Fintype.card S) := by
  induction n with
  | zero => simp [run, Bisection.bracket]
  | succ n ih =>
    simp only [run, ih, Bisection.bracket, Nat.succ_mul, decide_eq_true_eq]
    rw [(midpoint_work q b β m _).1, (midpoint_work q b β m _).2]

end RobustMDP.BurgSearch
