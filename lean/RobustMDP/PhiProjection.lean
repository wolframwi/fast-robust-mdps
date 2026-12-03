import RobustMDP.PhiDuality
import RobustMDP.Reduction

/-! # Strong duality on a capped probability simplex with separable deviations -/

namespace RobustMDP.PhiProjection

open Set RobustMDP.PhiDuality
open scoped ENNReal Topology BigOperators

variable {S : Type*} [Fintype S]

def dom (F : ℝ → ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ F t < ⊤}
noncomputable def realFee (F : S → ℝ → ℝ≥0∞) (i : S) (t : ℝ) := (F i t).toReal
noncomputable def deviation (F : S → ℝ → ℝ≥0∞) (p : S → ℝ) := ∑ i, F i (p i)

theorem reward_eq (b p : S → ℝ) : reward b p = Reduction.rowPayoff b p := by
  simp only [reward, Reduction.rowPayoff, mul_comm]

/-- Mix a minimizing coordinate with a positive distribution. Strictness of
the cap persists for sufficiently small positive mixing mass. -/
theorem strictly_feasible (b r : S → ℝ) (hr : ∀ i, 0 < r i) (hrm : mass r = 1)
    {β : ℝ} (s : S) (hs : b s < β) :
    ∃ p : S → ℝ, (∀ i, 0 < p i) ∧ mass p = 1 ∧ reward b p < β := by
  classical
  let B (e : ℝ) := (1-e)*b s + e * reward b r
  have hc : ContinuousAt B 0 := by dsimp [B]; fun_prop
  have hnear : {e : ℝ | B e < β} ∈ 𝓝 0 :=
    hc (Iio_mem_nhds (show B 0 < β by simpa [B] using hs))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let e := min (δ / 2) (1 / 2 : ℝ)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ 1 := (min_le_right ..).trans (by norm_num)
  have heδ : e < δ := (min_le_left ..).trans_lt (by linarith)
  have heB : B e < β := hball (show e ∈ Metric.ball (0 : ℝ) δ by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he] using heδ)
  let v (i : S) : ℝ := if i = s then 1 else 0
  let p (i : S) := (1-e)*v i + e*r i
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    have hvi : 0 ≤ v i := by by_cases hi : i = s <;> simp [v, hi]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he1) hvi) (mul_pos he (hr i))
  · have hv : mass v = 1 := by simp [mass, v]
    change (∑ i, ((1-e)*v i + e*r i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (1-e)*mass v + e*mass r = 1
    rw [hv, hrm]; ring
  · have hv : reward b v = b s := by simp [reward, v, mul_ite]
    have hlin : reward b p = (1-e)*reward b v + e*reward b r := by
      unfold reward
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; dsimp [p]; ring
    simpa [hlin, hv, B] using heB

/-- For lower semicontinuous convex separable fees, positive finite
coordinates yield a finite attained primal optimum and strong duality for
the exact generalized projection in Proposition 1. -/
theorem separable_projection_duality (F : S → ℝ → ℝ≥0∞) (b r : S → ℝ) (β : ℝ)
    (hr : ∀ i, 0 < r i) (hrm : mass r = 1) (hmin : ∃ i, b i < β)
    (hpos : ∀ i t, 0 < t → F i t < ⊤)
    (hls : ∀ i, LowerSemicontinuousOn (F i) (Ici 0))
    (hc : ∀ i, ConvexOn ℝ (dom (F i)) (realFee F i)) :
    Reduction.projection (deviation F) b β < ⊤ ∧
      IsGreatest (dualValues (fun i => dom (F i)) (realFee F) b β)
        (Reduction.projection (deviation F) b β).toReal := by
  classical
  obtain ⟨s,hs⟩ := hmin
  obtain ⟨q,hq,hmq,hbq⟩ := strictly_feasible b r hr hrm s hs
  have hql : ∀ i, F i (q i) ≠ ⊤ := fun i => (hpos i _ (hq i)).ne
  have hqs : q ∈ Reduction.cappedRows b β :=
    ⟨⟨fun i => (hq i).le, hmq⟩, (reward_eq b q).ge.trans hbq.le⟩
  have hfin : Reduction.projection (deviation F) b β < ⊤ :=
    lt_of_le_of_lt (Reduction.projection_le_cost hqs)
      (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun i _ => hql i))
  have hl : LowerSemicontinuousOn (deviation F) (stdSimplex ℝ S) := by
    apply lowerSemicontinuousOn_sum
    intro i _
    exact (hls i).comp (continuous_apply i).continuousOn (fun p hp => hp.1 i)
  obtain ⟨p,hp,hpv⟩ := Reduction.projection_attained hl hfin
  have hfp : ∀ i, F i (p i) ≠ ⊤ := fun i =>
    ENNReal.sum_ne_top.mp (show (∑ j, F j (p j)) ≠ ⊤ from hpv.trans_ne hfin.ne) i (Finset.mem_univ i)
  have hdp : admissible (fun i => dom (F i)) p := fun i => ⟨hp.1.1 i, lt_top_iff_ne_top.mpr (hfp i)⟩
  have heq : total (realFee F) p = (Reduction.projection (deviation F) b β).toReal := by
    rw [← hpv, deviation, ENNReal.toReal_sum (fun i _ => hfp i)]
    rfl
  refine ⟨hfin, heq ▸ strong_duality _ _ b β hc p hdp hp.1.2
    ((reward_eq b p).symm ▸ hp.2) ?_ ?_ ?_ ?_⟩
  · intro z hz hm hb
    have hs : z ∈ Reduction.cappedRows b β :=
      ⟨⟨fun i => (hz i).1, hm⟩, (reward_eq b z).ge.trans hb⟩
    have hzf : ∀ i, F i (z i) ≠ ⊤ := fun i => (hz i).2.ne
    have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => hzf i))
      (Reduction.projection_le_cost (d := deviation F) hs)
    simpa only [← heq, deviation, ENNReal.toReal_sum (fun i _ => hzf i)] using hle
  · exact ⟨q, fun i => ⟨(hq i).le,hpos i _ (hq i)⟩, hmq, hbq⟩
  · refine ⟨fun i => (1/2 : ℝ)*r i, fun i => ⟨mul_nonneg (by norm_num) (hr i).le, ?_⟩, ?_⟩
    · exact hpos i _ (mul_pos (by norm_num) (hr i))
    · change (∑ i, (1/2 : ℝ)*r i) < 1
      rw [← Finset.mul_sum, show (∑ i, r i) = 1 from hrm]; norm_num
  · refine ⟨fun i => 2*r i, fun i => ⟨mul_nonneg (by norm_num) (hr i).le, ?_⟩, ?_⟩
    · exact hpos i _ (mul_pos (by norm_num) (hr i))
    · change 1 < ∑ i, 2*r i
      rw [← Finset.mul_sum, show (∑ i, r i) = 1 from hrm]; norm_num

end RobustMDP.PhiProjection
