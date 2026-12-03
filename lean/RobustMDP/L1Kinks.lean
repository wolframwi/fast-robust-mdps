import RobustMDP.L1Work

/-! # Recovering the distinct breakpoints and affine pieces

A hinge of positive width has a genuine kink at its slope. The event scan
emits slopes in decreasing order. Combining equal neighboring slopes and
discarding zero widths and cuts outside the domain takes one backwards pass.
-/

namespace RobustMDP.L1.Kinks
open Set Filter
open scoped Topology BigOperators

def total (hs : List Hinge) (x : ℝ) := (hs.map (fun h => h.eval x)).sum

noncomputable def push (h : Hinge) : List Hinge → List Hinge
  | [] => [h]
  | k :: ks => if h.slope = k.slope then ⟨h.width+k.width,h.slope⟩ :: ks else h :: k :: ks

noncomputable def compact (L : ℝ) : List Hinge → List Hinge
  | [] => []
  | h :: hs =>
    let out := compact L hs
    if 0 < h.width ∧ L < h.slope then push h out else out

/-- The counter charges each input hinge processed by compaction. -/
noncomputable def compactMetered (L : ℝ) : List Hinge → List Hinge × ℕ
  | [] => ([],0)
  | h :: hs =>
    let out := compactMetered L hs
    ((if 0 < h.width ∧ L < h.slope then push h out.1 else out.1),out.2+1)

theorem compact_work (L : ℝ) (hs : List Hinge) :
    (compactMetered L hs).1 = compact L hs ∧ (compactMetered L hs).2 = hs.length := by
  induction hs with
  | nil => exact ⟨rfl,rfl⟩
  | cons h hs ih => simp [compactMetered,compact,ih.1,ih.2]

def Clean (L : ℝ) (hs : List Hinge) : Prop :=
  (∀ h ∈ hs, 0 < h.width ∧ L < h.slope) ∧ hs.Pairwise (fun x y => y.slope < x.slope)

private theorem total_push (h : Hinge) (hs : List Hinge) (x : ℝ) :
    total (push h hs) x = h.eval x + total hs x := by
  cases hs with
  | nil => simp [push,total]
  | cons k ks =>
    simp only [push]
    split_ifs with e
    · simp [total,Hinge.eval,e,add_mul,add_assoc]
    · simp [total]

private theorem push_spec (L : ℝ) (h : Hinge) (hs : List Hinge) (hw : 0 < h.width)
    (hc : L < h.slope) (hclean : Clean L hs) (hle : ∀ k ∈ hs, k.slope ≤ h.slope) :
    Clean L (push h hs) ∧
      (∀ k ∈ push h hs, k.slope = h.slope ∨ ∃ r ∈ hs, k.slope = r.slope) := by
  cases hs with
  | nil => simp [push,Clean,hw,hc]
  | cons k ks =>
    obtain ⟨hall,hpair⟩ := hclean
    obtain ⟨hk,hrest⟩ := List.pairwise_cons.mp hpair
    have hp := hall k List.mem_cons_self
    simp only [push]
    split_ifs with eq
    · refine ⟨⟨?_,List.pairwise_cons.mpr ⟨fun v hv => (hk v hv).trans_eq eq.symm,hrest⟩⟩,?_⟩
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨add_pos hw hp.1,hc⟩
        · exact hall _ (List.mem_cons_of_mem _ hm)
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl rfl
        · exact .inr ⟨_,List.mem_cons_of_mem _ hm,rfl⟩
    · have hlt := lt_of_le_of_ne (hle k List.mem_cons_self) (Ne.symm eq)
      refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,hpair⟩⟩,?_⟩
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hw,hc⟩
        · exact hall _ hm
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hlt
        · exact (hk _ hm).trans hlt
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl rfl
        · exact .inr ⟨_,hm,rfl⟩

theorem compact_spec (L : ℝ) (hs : List Hinge) (ho : InOrder hs) :
    Clean L (compact L hs) ∧
    (∀ k ∈ compact L hs, ∃ r ∈ hs, k.slope = r.slope) ∧
    ∀ x, L ≤ x → total (compact L hs) x = total hs x := by
  induction hs with
  | nil => simp [compact,Clean,total]
  | cons h hs ih =>
    obtain ⟨hw,hle,ht⟩ := ho
    obtain ⟨hc,hm,he⟩ := ih ht
    rw [compact]
    split_ifs with keep
    · obtain ⟨hp,hm'⟩ := push_spec L h _ keep.1 keep.2 hc (fun k hk => by
        obtain ⟨r,hr,eq⟩ := hm _ hk
        exact eq ▸ hle _ hr)
      refine ⟨hp,?_,fun x hx => by rw [total_push,he x hx]; rfl⟩
      intro k hk
      rcases hm' _ hk with he | ⟨v,hv,e⟩
      · exact ⟨_,List.mem_cons_self,he⟩
      · obtain ⟨r,hr,e'⟩ := hm _ hv
        exact ⟨_,List.mem_cons_of_mem _ hr,e.trans e'⟩
    · refine ⟨hc,?_,?_⟩
      · intro k hk
        obtain ⟨r,hr,e⟩ := hm _ hk
        exact ⟨_,List.mem_cons_of_mem _ hr,e⟩
      · intro x hx
        rw [he x hx]
        have hz : h.eval x = 0 := by
          by_cases hpos : 0 < h.width
          · have hl := le_of_not_gt (fun hh => keep ⟨hpos,hh⟩)
            simp [Hinge.eval,max_eq_right (sub_nonpos.mpr (hl.trans hx))]
          · simp [Hinge.eval,le_antisymm (le_of_not_gt hpos) hw]
        simp [total,hz]

/-- Crossing a listed cap downwards activates this affine formula. Above
the first cap the profile is zero. -/
structure Piece where
  cap : ℝ
  slope : ℝ
  intercept : ℝ

def pieces (m c : ℝ) : List Hinge → List Piece
  | [] => []
  | h :: hs =>
    let m' := m-h.width
    let c' := c+h.width*h.slope
    ⟨h.slope,m',c'⟩ :: pieces m' c' hs

noncomputable def evaluate (x m c : ℝ) : List Piece → ℝ
  | [] => m*x+c
  | p :: ps => if p.cap ≤ x then m*x+c else evaluate x p.slope p.intercept ps

theorem pieces_length (hs : List Hinge) (m c : ℝ) : (pieces m c hs).length = hs.length := by
  induction hs generalizing m c with | nil => rfl | cons h hs ih => simp [pieces,ih]

theorem pieces_spec {L : ℝ} (hs : List Hinge) (hc : Clean L hs) (x m c : ℝ) :
    evaluate x m c (pieces m c hs) = m*x+c+total hs x := by
  induction hs generalizing m c with
  | nil => simp [pieces,evaluate,total]
  | cons h hs ih =>
    obtain ⟨hhead,hrest⟩ := List.pairwise_cons.mp hc.2
    have ci : Clean L hs := ⟨fun p hp => hc.1 p (List.mem_cons_of_mem _ hp),hrest⟩
    simp only [pieces,evaluate]
    split_ifs with he
    · have hz : total (h::hs) x = 0 := by
        apply List.sum_eq_zero
        intro t ht
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        have hh : v.slope ≤ x := (List.mem_cons.mp hv).elim (fun e => e ▸ he)
          (fun hv => (hhead _ hv).le.trans he)
        simp [Hinge.eval,max_eq_right (sub_nonpos.mpr hh)]
      rw [hz,add_zero]
    · rw [ih ci]
      change _ = m*x+c+(h.eval x + total hs x)
      rw [Hinge.eval,max_eq_left (sub_nonneg.mpr (le_of_not_ge he))]
      ring

/-- A positive-width term forces a strict midpoint inequality at its own
slope. Every other term has a nonnegative midpoint gap. -/
private theorem corner (hs : List Hinge) (x d : ℝ) (hd : 0 < d)
    (hw : ∀ h ∈ hs, 0 < h.width) (hx : ∃ h ∈ hs, h.slope = x) :
    2*total hs x < total hs (x-d) + total hs (x+d) := by
  have weak (h : Hinge) (hp : 0 < h.width) :
      2*h.eval x ≤ h.eval (x-d) + h.eval (x+d) := by
    unfold Hinge.eval
    have hsum : 2*max (h.slope-x) 0 ≤ max (h.slope-(x-d)) 0 + max (h.slope-(x+d)) 0 := by
      rcases le_total (h.slope-x) 0 with e | e
      · rw [max_eq_right e]; linarith [le_max_right (h.slope-(x-d)) 0,le_max_right (h.slope-(x+d)) 0]
      · rw [max_eq_left e]; linarith [le_max_left (h.slope-(x-d)) 0,le_max_left (h.slope-(x+d)) 0]
    nlinarith [mul_le_mul_of_nonneg_left hsum hp.le]
  have weakList (ls : List Hinge) (hp : ∀ h ∈ ls, 0 < h.width) :
      2*total ls x ≤ total ls (x-d) + total ls (x+d) := by
    induction ls with
    | nil => simp [total]
    | cons h ls ih =>
      have a := weak h (hp h List.mem_cons_self)
      have b := ih (fun p hm => hp p (List.mem_cons_of_mem _ hm))
      simp only [total,List.map_cons,List.sum_cons] at *; linarith
  induction hs with
  | nil => simp at hx
  | cons h hs ih =>
    obtain ⟨p,hp,hpx⟩ := hx
    have htail : ∀ v ∈ hs, 0 < v.width := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have hpos := hw h List.mem_cons_self
    rcases List.mem_cons.mp hp with rfl | hp
    · have b := weakList hs htail
      have a : 2*p.eval x < p.eval (x-d) + p.eval (x+d) := by
        simp [Hinge.eval,hpx,max_eq_left hd.le,max_eq_right (neg_nonpos.mpr hd.le),mul_pos hpos hd]
      simp only [total,List.map_cons,List.sum_cons] at *; linarith
    · have a := weak h hpos
      have b := ih htail ⟨p,hp,hpx⟩
      simp only [total,List.map_cons,List.sum_cons] at *; linarith

private def MaxModel (f : ℝ → ℝ) (c : ℝ → ℝ) (K : Finset ℝ) (L U : ℝ) : Prop :=
  ∀ t, L < t → t < U → (∃ k ∈ K, f t = c k - k*t) ∧ (∀ k ∈ K, c k - k*t ≤ f t)

private theorem interpolation {j k z s y : ℝ} (c : ℝ → ℝ) (hz : z ≤ y) (hs : y ≤ s)
    (a : c j-j*z ≤ c k-k*z) (b : c j-j*s ≤ c k-k*s) : c j-j*y ≤ c k-k*y := by
  rcases le_total j k with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]

private theorem count (orig cuts : List Hinge) (c : ℝ → ℝ) (L U : ℝ) (K : Finset ℝ)
    (hLU : L < U) (hw : ∀ h ∈ orig, 0 < h.width) (hsub : ∀ h ∈ cuts, h ∈ orig)
    (hp : cuts.Pairwise (fun x y => y.slope < x.slope))
    (hdom : ∀ h ∈ cuts, L < h.slope ∧ h.slope < U)
    (model : MaxModel (total orig) c K L U) : cuts.length+1 ≤ K.card := by
  classical
  induction cuts generalizing U K with
  | nil =>
    obtain ⟨⟨k,hk,_⟩,_⟩ := model ((L+U)/2) (by linarith) (by linarith)
    exact Finset.card_pos.mpr ⟨k,hk⟩
  | cons h hs ih =>
    let x := h.slope
    obtain ⟨hl,hu⟩ := hdom h List.mem_cons_self
    change L < x at hl; change x < U at hu
    let s := (x+U)/2
    have hxs : x < s := by dsimp [s]; linarith
    have hsu : s < U := by dsimp [s]; linarith
    obtain ⟨⟨k,hk,hsk⟩,hal_s⟩ := model s (hl.trans hxs) hsu
    obtain ⟨hhead,hpair⟩ := List.pairwise_cons.mp hp
    have hsmall : MaxModel (total orig) c (K.erase k) L x := by
      intro z hzl hzx
      obtain ⟨⟨j,hj,hzj⟩,hal_z⟩ := model z hzl (hzx.trans hu)
      refine ⟨⟨j,Finset.mem_erase.mpr ⟨?_,hj⟩,hzj⟩,fun i hi => hal_z i (Finset.mem_of_mem_erase hi)⟩
      rintro rfl
      have eqbetween (t : ℝ) (hzt : z ≤ t) (hts : t ≤ s) :
          total orig t = c j - j*t := by
        obtain ⟨⟨v,hv,eq⟩,he⟩ := model t (hzl.trans_le hzt) (hts.trans_lt hsu)
        refine le_antisymm (eq.le.trans ?_) (he j hj)
        exact interpolation c hzt hts ((hal_z _ hv).trans_eq hzj) ((hal_s _ hv).trans_eq hsk)
      let d := min (x-z) (s-x) / 2
      have hpos : 0 < d := by dsimp [d]; exact div_pos (lt_min (sub_pos.mpr hzx) (sub_pos.mpr hxs)) (by norm_num)
      have left : z ≤ x-d := by dsimp [d]; linarith [min_le_left (x-z) (s-x)]
      have right : x+d ≤ s := by dsimp [d]; linarith [min_le_right (x-z) (s-x)]
      have hg := corner orig x d hpos hw ⟨h,hsub h List.mem_cons_self,rfl⟩
      rw [eqbetween x hzx.le hxs.le,eqbetween (x-d) left (by linarith),
        eqbetween (x+d) (by linarith) right] at hg
      linarith
    have hc := ih x (K.erase k) hl (fun v hv => hsub _ (List.mem_cons_of_mem _ hv))
      hpair (fun v hv => ⟨(hdom _ (List.mem_cons_of_mem _ hv)).1,hhead _ hv⟩) hsmall
    rw [Finset.card_erase_of_mem hk] at hc
    simp only [List.length_cons]; omega

private theorem total_affine (hs : List Hinge) {x : ℝ} (hx : ∀ h ∈ hs, h.slope ≠ x) :
    AffineAt (total hs) x := by
  induction hs with
  | nil => exact ⟨0,0,by filter_upwards [] with y; simp [total]⟩
  | cons h hs ih =>
    obtain ⟨m,c,hmc⟩ := ih (fun v hv => hx _ (List.mem_cons_of_mem _ hv))
    rcases lt_or_gt_of_ne (hx h List.mem_cons_self) with lt | gt
    · refine ⟨m,c,?_⟩
      filter_upwards [hmc,lt_mem_nhds lt] with y hy hyl
      change h.eval y + total hs y = _
      simp [Hinge.eval,max_eq_right (sub_nonpos.mpr hyl.le),hy]
    · refine ⟨m-h.width,c+h.width*h.slope,?_⟩
      filter_upwards [hmc,gt_mem_nhds gt] with y hy hyg
      change h.eval y + total hs y = _
      rw [hy,Hinge.eval,max_eq_left (sub_nonneg.mpr hyg.le)]
      ring

variable {S : Type*} [Fintype S] [Nonempty S]

/-- The dimension-sharp piece list is encoded by its distinct interior
breakpoints and positive slope jumps, in descending order. -/
noncomputable def breakpoints (b σ n : S → ℝ) : List Hinge :=
  let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
  compact (b (seg.key seg.last)) (emit b n (Reduction.rowPayoff b n)
    ⟨0,0,b (seg.key 0),0,0⟩ (sortedEvents b σ seg))

/-- The compact scan returns every genuine interior breakpoint, each once.
The affine formula for a cap is the sum of the surviving active hinges.
For S≥2 the number of represented affine pieces is at most 2S−2. -/
theorem breakpoints_spec [DecidableEq S] (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hn : n ∈ stdSimplex ℝ S) (hS : 2 ≤ Fintype.card S) :
    let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
    let L := b (seg.key seg.last)
    let hs := breakpoints b σ n
    Clean L hs ∧ (∀ x, L ≤ x → profile b σ n x = total hs x) ∧
      hs.length+1 ≤ 2*Fintype.card S-2 ∧
      ∀ x, L < x → (¬ AffineAt (profile b σ n) x ↔ ∃ h ∈ hs, h.slope = x) := by
  classical
  let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
  let L := b (seg.key seg.last)
  let s : ScanState := ⟨0,0,b (seg.key 0),0,0⟩
  let es := sortedEvents b σ seg
  let raw := emit b n (Reduction.rowPayoff b n) s es
  let hs := compact L raw
  have hi := sortedEvents_spec b σ hσ seg
    (Prepare.segments_descending b σ stateTag fromStateTag stateTag_inverse)
  have hraw := (emit_ordered b σ n hσ hn (Reduction.rowPayoff b n) hi s rfl le_rfl rfl (by simp [s])).1
  obtain ⟨hc,_,hcompact⟩ := compact_spec L raw hraw
  have hv (x : ℝ) (hx : L ≤ x) : profile b σ n x = total hs x := by
    have h := coefficient_profile b σ n hσ hn (seg.key 0) es hi x ((feasible_domain b σ seg x).mpr hx)
    change profile b σ n x = Exact.value (encode raw).1 (encode raw).2 x at h
    exact h.trans ((encode_spec raw x).trans (hcompact x hx).symm)
  obtain ⟨K,hK,hmodel,_⟩ := profile_pieces b σ n hσ hn hS
  let U := (hs.map Hinge.slope).foldr max (L+1) + 1
  have hup (ls : List ℝ) : L+1 ≤ ls.foldr max (L+1) ∧ ∀ y ∈ ls, y ≤ ls.foldr max (L+1) := by
    induction ls with
    | nil => simp
    | cons y ls ih =>
      refine ⟨ih.1.trans (le_max_right _ _),?_⟩
      intro v hm
      exact (List.mem_cons.mp hm).elim (fun hv => hv ▸ le_max_left _ _) (fun hv => (ih.2 v hv).trans (le_max_right _ _))
  have hu := hup (hs.map Hinge.slope)
  have hLU : L < U := by dsimp [U]; linarith [hu.1]
  have mc : MaxModel (total hs) (dual b σ n 0) K L U := by
    intro t hl _
    obtain ⟨⟨j,hj,he⟩,hal⟩ := hmodel t ((feasible_domain b σ seg t).mpr hl.le)
    refine ⟨⟨j,hj,(hv t hl.le).symm.trans he.symm⟩,?_⟩
    intro k hk
    exact (hal ⟨k,hk,rfl⟩).trans_eq (hv t hl.le)
  have hcnt := count hs hs (dual b σ n 0) L U K hLU (fun v h => (hc.1 _ h).1)
    (fun _ h => h) hc.2 (fun v hm => ⟨(hc.1 v hm).2,by
      have hv := hu.2 _ (List.mem_map.mpr ⟨v,hm,rfl⟩)
      dsimp [U]; linarith⟩) mc
  refine ⟨hc,hv,hcnt.trans hK,?_⟩
  intro x hx
  constructor
  · contrapose!
    intro hnone
    obtain ⟨m,c,he⟩ := total_affine hs hnone
    refine ⟨m,c,?_⟩
    filter_upwards [he,lt_mem_nhds hx] with y hy hyx
    exact (hv _ hyx.le).trans hy
  · intro hcut ha
    obtain ⟨m,c,he⟩ := ha
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
    let d := min δ (x-L) / 2
    have hd : 0 < d := div_pos (lt_min hδ (sub_pos.mpr hx)) (by norm_num)
    have dδ : d < δ := by dsimp [d]; linarith [min_le_left δ (x-L)]
    have dx : L ≤ x-d := by dsimp [d]; linarith [min_le_right δ (x-L)]
    have el := hb (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hd] using dδ :
      x-d ∈ Metric.ball x δ)
    have er := hb (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hd] using dδ :
      x+d ∈ Metric.ball x δ)
    have ez := he.self_of_nhds
    have gap := corner hs x d hd (fun v hv => (hc.1 _ hv).1) hcut
    rw [← hv _ hx.le,← hv _ dx,← hv _ (by linarith : L ≤ x+d),el,er,ez] at gap
    linarith

/-- The materialized output contains one affine formula per actual piece.
Its implicit initial formula is zero above the largest listed cap. -/
theorem piece_table [DecidableEq S] (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hn : n ∈ stdSimplex ℝ S) (hS : 2 ≤ Fintype.card S) :
    let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
    let rows := pieces 0 0 (breakpoints b σ n)
    rows.length+1 ≤ 2*Fintype.card S-2 ∧
      ∀ x, b (seg.key seg.last) ≤ x → evaluate x 0 0 rows = profile b σ n x := by
  obtain ⟨hc,hv,hlen,_⟩ := breakpoints_spec b σ n hσ hn hS
  refine ⟨by simpa [pieces_length] using hlen,?_⟩
  intro x hx
  rw [pieces_spec _ hc,hv x hx]
  ring

/-- If there is one state, the algorithm returns the single zero piece. -/
theorem singleton_piece (b σ n : S → ℝ) (hS : Fintype.card S = 1) :
    breakpoints b σ n = [] := by
  classical
  letI : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS.le
  let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
  have hlast : seg.last = 0 := by have h := seg.count_le; omega
  have hz (i : S) : (findRoot b σ seg i).1 = none := by
    simp [findRoot,show b i = b (seg.key seg.last) from congrArg b (Subsingleton.elim _ _)]
  have hq : rootQueue (fun i => (findRoot b σ seg i).1) = [] := by
    simp [rootQueue,hz]
  have he : sortedEvents b σ seg = [] := by simp [sortedEvents,hq,hlast,mergeEvents]
  change compact _ (emit _ _ _ _ (sortedEvents b σ seg)) = _
  rw [he]; rfl

/-- Corrected sharp storage bound for every nonempty finite state space. -/
theorem all_piece_bound [DecidableEq S] (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hn : n ∈ stdSimplex ℝ S) :
    (pieces 0 0 (breakpoints b σ n)).length+1 ≤ max 1 (2*Fintype.card S-2) := by
  rcases le_or_gt 2 (Fintype.card S) with h | h
  · exact (piece_table b σ n hσ hn h).1.trans (le_max_right _ _)
  · have hp : 0 < Fintype.card S := Fintype.card_pos
    rw [singleton_piece b σ n (by omega),pieces_length]
    exact le_max_left _ _

/-- Work for materializing the sharp table. The preprocessing budget includes
the uncompressed profile. Compaction visits each of its raw intervals once
and `pieces` visits each distinct surviving kink once. -/
noncomputable def tableVisits (b σ n : S → ℝ) : ℕ :=
  let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
  let es := sortedEvents b σ seg
  let hs := emit b n (Reduction.rowPayoff b n) ⟨0,0,b (seg.key 0),0,0⟩ es
  Work.preparation b σ + (compactMetered (b (seg.key seg.last)) hs).2 +
    (pieces 0 0 (breakpoints b σ n)).length

theorem table_work [DecidableEq S] (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hn : n ∈ stdSimplex ℝ S) :
    tableVisits b σ n ≤ Fintype.card S * (5*Nat.clog 2 (Fintype.card S)+20) := by
  let seg := Prepare.segments b σ stateTag fromStateTag stateTag_inverse
  let es := sortedEvents b σ seg
  let hs := emit b n (Reduction.rowPayoff b n) ⟨0,0,b (seg.key 0),0,0⟩ es
  have hcount := all_piece_bound b σ n hσ hn
  have hl := orderedEvents_length (sortedEvents_spec b σ hσ seg
    (Prepare.segments_descending b σ stateTag fromStateTag stateTag_inverse))
  have hcard := Finset.card_le_univ (Finset.univ.filter (fun i => b i < b (seg.key 0)))
  simp only [Finset.card_empty,Nat.add_zero] at hl
  have hem (s : ScanState) (v : ℝ) (l : List (Event S)) : (emit b n v s l).length = l.length := by
    induction l generalizing s with | nil => rfl | cons e l ih => simp [emit,ih]
  have he : hs.length ≤ 2*Fintype.card S := by
    rw [show hs.length = es.length from hem _ _ _]
    dsimp [es]; omega
  have hp := Work.preparation_bound b σ hσ
  have hm := (compact_work (b (seg.key seg.last)) hs).2
  have hpos : 0 < Fintype.card S := Fintype.card_pos
  have hout : (pieces 0 0 (breakpoints b σ n)).length ≤ 2*Fintype.card S := by omega
  change Work.preparation b σ + (compactMetered _ hs).2 + _ ≤ _
  rw [hm]
  simp only [Nat.mul_add] at hp ⊢
  omega

end RobustMDP.L1.Kinks
