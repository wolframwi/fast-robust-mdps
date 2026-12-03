import RobustMDP.KLSearch

/-! # The two tightness examples in Remark 4 -/

namespace RobustMDP.KLTightness

open Set Filter Real Asymptotics InformationTheory
open scoped BigOperators Topology Asymptotics

private theorem tilt_odds {q : Fin 2 → ℝ} (hq : ∀ i, 0 < q i) (b : Fin 2 → ℝ) (a : ℝ) :
    KL.tilted q b a 0 * q 1 =
      KL.tilted q b a 1 * q 0 * exp (a*(b 1-b 0)) := by
  unfold KL.tilted
  field_simp [(KL.partition_pos hq b a).ne']
  have he : exp (-a*b 1) * exp (a*(b 1-b 0)) = exp (-a*b 0) := by
    rw [← exp_add]; congr 1; ring
  simp only [neg_mul] at he
  linear_combination -q 0 * q 1 * he

private theorem tilt_injective {q : Fin 2 → ℝ} (hq : ∀ i, 0 < q i) (b : Fin 2 → ℝ)
    (hb : b 0 < b 1) {a y : ℝ} (h : KL.tilted q b a = KL.tilted q b y) : a = y := by
  have e := tilt_odds hq b a
  rw [h, tilt_odds hq b y] at e
  have e' := mul_left_cancel₀ (mul_pos (KL.tilted_pos hq b y 1) (hq 0)).ne' e
  exact mul_right_cancel₀ (sub_pos.mpr hb).ne' (exp_injective e').symm

private theorem unique_at_mean {q : Fin 2 → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (b : Fin 2 → ℝ) (hb : b 0 < b 1) {β a : ℝ} (ha : KL.mean b (KL.tilted q b a) = β) :
    ∀ y, KL.dual q b β y ≤ KL.dual q b β a ∧ (KL.dual q b β y = KL.dual q b β a ↔ y = a) := by
  intro y
  refine ⟨by simpa only [ha,sub_self,zero_mul,add_zero] using KL.tangent hq hs b β a y, ?_⟩
  refine ⟨fun hy => ?_, fun e => e ▸ rfl⟩
  have hv := KL.dual_attained_at_tilt hq hs b β a (by simp [ha])
  have hg := KL.tilted_gap hq hs (KL.tilted_simplex hq b a) b β y
  rw [hv,hy,ha,sub_self,sub_self,mul_zero,add_zero] at hg
  have hn (i : Fin 2) : 0 ≤ KL.tilted q b y i * klFun (KL.tilted q b a i / KL.tilted q b y i) :=
    mul_nonneg (KL.tilted_pos hq b y i).le (klFun_nonneg
      (div_pos (KL.tilted_pos hq b a i) (KL.tilted_pos hq b y i)).le)
  apply tilt_injective hq b hb
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).1 hg.symm i (Finset.mem_univ i)
  have hf := (mul_eq_zero.mp hz).resolve_left (KL.tilted_pos hq b y i).ne'
  have hr := (klFun_eq_zero_iff (div_pos (KL.tilted_pos hq b a i) (KL.tilted_pos hq b y i)).le).1 hf
  exact ((div_eq_one_iff_eq (KL.tilted_pos hq b y i).ne').1 hr).symm

/-- Two distinct payoffs make the logarithmic dual strictly concave. -/
theorem strict_concavity {q : Fin 2 → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (b : Fin 2 → ℝ) (hb : b 0 < b 1) (β : ℝ) : StrictConcaveOn ℝ univ (KL.dual q b β) := by
  have ht (x y : ℝ) (hxy : y ≠ x) : KL.dual q b β y < KL.dual q b β x +
      (KL.mean b (KL.tilted q b x) - β)*(y-x) := by
    let μ := KL.mean b (KL.tilted q b x)
    have h := unique_at_mean hq hs b hb (β := μ) (a := x) rfl y
    have hh := lt_of_le_of_ne h.1 (mt h.2.mp hxy)
    dsimp only [KL.dual, μ] at hh ⊢
    linarith
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy u v hu hv huv
  let z := u*x+v*y
  have h1 : x ≠ z := by
    intro he
    apply hxy
    apply mul_left_cancel₀ hv.ne'
    dsimp [z] at he
    linear_combination x*huv + he
  have h2 : y ≠ z := by
    intro he
    apply hxy
    apply mul_left_cancel₀ hu.ne'
    dsimp [z] at he
    linear_combination -he - y*huv
  change u * KL.dual q b β x + v * KL.dual q b β y < KL.dual q b β z
  have h := add_lt_add (mul_lt_mul_of_pos_left (ht z x h1) hu)
    (mul_lt_mul_of_pos_left (ht z y h2) hv)
  have he : u*(x-z)+v*(y-z)=0 := by
    dsimp [z]
    linear_combination -(u*x+v*y)*huv
  calc
    _ < _ := h
    _ = (u+v)*KL.dual q b β z + (KL.mean b (KL.tilted q b z)-β)*(u*(x-z)+v*(y-z)) := by ring
    _ = _ := by rw [huv,he]; ring

/-- The first example has a unique, strictly positive maximizing multiplier. -/
theorem probability_example (P : ℝ) (hP : 0 < P) (hhalf : P < 1/2) :
    let q : Fin 2 → ℝ := ![P,1-P]
    let b : Fin 2 → ℝ := ![1,2]
    let a := log ((1-P)/P)
    0 < a ∧ ∀ y, KL.dual q b (3/2) y ≤ KL.dual q b (3/2) a ∧
      (KL.dual q b (3/2) y = KL.dual q b (3/2) a ↔ y = a) := by
  intro q b a
  have hq : ∀ i, 0 < q i := by intro i; fin_cases i <;> dsimp [q] <;> linarith
  have hs : ∑ i, q i = 1 := by simp [q, Fin.sum_univ_two]
  have he : exp a = (1-P)/P := exp_log (div_pos (by linarith) hP)
  refine ⟨log_pos ((one_lt_div hP).2 (by linarith)), unique_at_mean hq hs b (by norm_num [b]) ?_⟩
  have ho := tilt_odds hq b a
  change KL.tilted q b a 0 * (1-P) = KL.tilted q b a 1 * P * exp (a*(2-1)) at ho
  rw [show (2 : ℝ)-1 = 1 by norm_num, mul_one, he, mul_assoc, mul_div_cancel₀ _ hP.ne'] at ho
  have hmass := (KL.tilted_simplex hq b a).2
  rw [Fin.sum_univ_two] at hmass
  simp only [KL.mean, Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,mul_one]
  linarith [mul_right_cancel₀ (show 1-P ≠ 0 by linarith) ho]

/-- Near zero the multiplier is even asymptotic to the logarithmic term in
the upper bound, with leading constant one. -/
theorem probability_growth :
    (fun P : ℝ => log ((1-P)/P)) ~[𝓝[>] 0] (fun P => log (1/P)) := by
  have hnum : Tendsto (fun P : ℝ => log (1-P)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun P : ℝ => log (1-P)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0)
  have hden : Tendsto (fun P : ℝ => -log P) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hs : Tendsto (fun P : ℝ => 1 + log (1-P) / -log P) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hnum.div_atTop hden)
  apply isEquivalent_of_tendsto_one
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with P hP h1
  change 0 < P at hP
  change P < 1 at h1
  change 1 + log (1-P) / -log P = log ((1-P)/P) / log (1/P)
  rw [log_div (sub_pos.mpr h1).ne' hP.ne', one_div, log_inv]
  field_simp [(log_neg hP h1).ne]
  ring

theorem probability_lower_limit :
    Tendsto (fun P : ℝ => log ((1-P)/P)) (𝓝[<] (1/2)) (𝓝 0) := by
  have h : ContinuousAt (fun P : ℝ => log ((1-P)/P)) (1/2) :=
    ((continuousAt_const.sub continuousAt_id).div continuousAt_id (by norm_num)).log (by norm_num)
  convert h.continuousWithinAt.tendsto (s := Iio (1/2)) using 2
  norm_num

/-- In the second example the maximizing multiplier is exactly proportional
to the reciprocal of the payoff slack. -/
theorem slack_example (ω : ℝ) (hω : 0 < ω) :
    let q : Fin 2 → ℝ := ![1/2,1/2]
    let b : Fin 2 → ℝ := ![0,3*ω]
    let a := log 2/(3*ω)
    0 < a ∧ ∀ y, KL.dual q b ω y ≤ KL.dual q b ω a ∧
      (KL.dual q b ω y = KL.dual q b ω a ↔ y = a) := by
  intro q b a
  have hq : ∀ i, 0 < q i := by intro i; fin_cases i <;> norm_num [q]
  have hs : ∑ i, q i = 1 := by norm_num [q, Fin.sum_univ_two]
  have hd : 0 < 3*ω := by positivity
  refine ⟨div_pos (log_pos (by norm_num)) hd, unique_at_mean hq hs b (by simpa [b] using hd) ?_⟩
  have ho := tilt_odds hq b a
  change KL.tilted q b a 0 * (1/2) = KL.tilted q b a 1 * (1/2) * exp (a*(3*ω-0)) at ho
  rw [sub_zero, show a*(3*ω)=log 2 from div_mul_cancel₀ _ hd.ne', exp_log (by norm_num)] at ho
  have hmass := (KL.tilted_simplex hq b a).2
  rw [Fin.sum_univ_two] at hmass
  have hp : KL.tilted q b a 1 = 1/3 := by linarith
  simp [KL.mean,Fin.sum_univ_two,b,hp]

end RobustMDP.KLTightness
