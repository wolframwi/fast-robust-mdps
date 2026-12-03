import RobustMDP.ExactSearch
import RobustMDP.L1Profile
import RobustMDP.L1Scan

/-! # Constructing the full one-norm profile in a single scan

An interval in the multiplier of width `w`, on which the zero-cap objective
has slope `d`, contributes `w * max (d - β) 0` to the optimum at cap `β`.
We produce its initial affine coefficients and the coefficient change at `d`.
The result uses the event representation consumed by Theorem 2.
-/

namespace RobustMDP.L1

open Set
open scoped BigOperators

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Record one dual interval, with its width and its slope for cap zero. -/
structure Hinge where
  width : ℝ
  slope : ℝ

def Hinge.eval (h : Hinge) (β : ℝ) : ℝ := h.width * max (h.slope-β) 0

def Hinge.base (h : Hinge) : Exact.Quad := ⟨0,-h.width,h.width*h.slope⟩

def Hinge.event (h : Hinge) : Exact.Event :=
  ⟨h.slope, ⟨0,h.width,-(h.width*h.slope)⟩⟩

private theorem Hinge.eval_encoding (h : Hinge) (β : ℝ) :
    h.eval β = h.base.eval β + if h.event.atCap < β then h.event.delta.eval β else 0 := by
  by_cases hle : h.slope < β
  · simp only [Hinge.eval,Hinge.base,Hinge.event,Exact.Quad.eval,if_pos hle,
      max_eq_right (sub_nonpos.mpr hle.le)]
    ring
  · simp only [Hinge.eval,Hinge.base,Hinge.event,Exact.Quad.eval,if_neg hle,
      max_eq_left (sub_nonneg.mpr (le_of_not_gt hle))]
    ring

/-- Visit every event without the stopping test of the single-cap scan. -/
def emit (b n : S → ℝ) (v : ℝ) (s : ScanState) : List (Event S) → List Hinge
  | [] => []
  | e :: es => ⟨e.atValue - s.cap,v - s.penaltySlope⟩ ::
      emit b n v (s.advance b n v e) es

/-- The initial affine piece and the changes at all candidate caps. -/
def encode : List Hinge → Exact.Quad × List Exact.Event
  | [] => (⟨0,0,0⟩, [])
  | h :: rest =>
    let (q,es) := encode rest
    (h.base.plus q, h.event :: es)

theorem encode_spec (hs : List Hinge) (β : ℝ) :
    Exact.value (encode hs).1 (encode hs).2 β = (hs.map (fun h => h.eval β)).sum := by
  induction hs with
  | nil => simp [encode,Exact.value,Exact.Quad.eval]
  | cons h hs ih =>
    simp only [encode,List.map_cons,List.sum_cons]
    rw [Hinge.eval_encoding h β, ← ih]
    simp [Exact.value,Exact.Quad.eval_plus]
    ring

/-- Equality of the fields used to generate later intervals. -/
private def SameGeometry (s t : ScanState) : Prop :=
  s.cap = t.cap ∧ s.lineSlope = t.lineSlope ∧ s.mass = t.mass ∧ s.penaltySlope = t.penaltySlope

omit [Fintype S] [Nonempty S] in
private theorem advance_geometry (b n : S → ℝ) (v u : ℝ) (s t : ScanState) (e : Event S)
    (h : SameGeometry s t) :
    SameGeometry (s.advance b n v e) (t.advance b n u e) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨r,i | j⟩ := e <;> simp [SameGeometry, ScanState.advance, h2,h3,h4]

omit [Fintype S] [Nonempty S] in
private theorem emit_geometry (b n : S → ℝ) (v : ℝ) (s t : ScanState) (es : List (Event S))
    (h : SameGeometry s t) : emit b n v s es = emit b n v t es := by
  induction es generalizing s t with
  | nil => rfl
  | cons e es ih =>
    simp only [emit,h.1,h.2.2.2]
    rw [ih _ _ (advance_geometry b n v v s t e h)]

omit [Fintype S] in
/-- The start of each geometric interval is occupied by its active rows.
This holds also when two consecutive transitions have the same multiplier. -/
private theorem starting_support [DecidableEq S] {b σ : S → ℝ} {x : ℝ} {j : S}
    {I : Finset S} {es : List (Event S)} (h : OrderedEvents b σ x j I es) :
    envelope b σ x = b j*x + σ j ∧ (∀ i ∈ I, 0 ≤ component b σ i x) ∧
      (∀ i ∉ I, component b σ i x ≤ 0) := by
  cases h with
  | done tail _ _ => exact tail x (le_refl x)
  | root h before _ _ => exact before x ⟨le_rfl,h⟩
  | line _ h before _ => exact before x ⟨le_rfl,h⟩

def InOrder : List Hinge → Prop
  | [] => True
  | h :: hs => 0 ≤ h.width ∧ (∀ k ∈ hs, k.slope ≤ h.slope) ∧ InOrder hs

theorem emit_ordered [DecidableEq S] (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hn : n ∈ stdSimplex ℝ S) (v : ℝ) {x : ℝ} {j : S} {I : Finset S} {es : List (Event S)}
    (input : OrderedEvents b σ x j I es) (s : ScanState)
    (hx : s.cap = x) (hxn : 0 ≤ x) (hs : s.lineSlope = b j) (hm : s.mass = ∑ i ∈ I, n i) :
    InOrder (emit b n v s es) ∧ ∀ h ∈ emit b n v s es, h.slope ≤ v - s.penaltySlope := by
  induction input generalizing s with
  | done => simp [emit,InOrder]
  | @root x j I i r es hr before hnew after ih =>
    let e : Event S := ⟨r,.root i⟩
    obtain ⟨horder,hbound⟩ := ih (s.advance b n v e) rfl (hxn.trans hr) hs
      (by simp [e,ScanState.advance,hm,Finset.sum_insert hnew,add_comm])
    have hcmp := (starting_support after).2.1 i (Finset.mem_insert_self _ _)
    unfold component at hcmp
    rw [(before r ⟨hr,le_rfl⟩).1] at hcmp
    have hbi : b j ≤ b i := by
      by_contra h
      have := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (hxn.trans hr)
      nlinarith [hσ i,hσ j]
    have hpen : s.penaltySlope ≤ (s.advance b n v e).penaltySlope := by
      simp only [e,ScanState.advance,hs,le_add_iff_nonneg_right]
      exact mul_nonneg (hn.1 i) (sub_nonneg.mpr hbi)
    have htail (k) (hk : k ∈ emit b n v (s.advance b n v e) es) :
        k.slope ≤ v-s.penaltySlope := (hbound k hk).trans (sub_le_sub_left hpen v)
    refine ⟨⟨by simpa [hx] using sub_nonneg.mpr hr, htail, horder⟩, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact le_rfl
    · exact htail _ hk
  | @line x j I k r es hlt hr before after ih =>
    let e : Event S := ⟨r,.line k⟩
    obtain ⟨horder,hbound⟩ := ih (s.advance b n v e) rfl (hxn.trans hr) rfl hm
    have hmass : 0 ≤ s.mass := by rw [hm]; exact Finset.sum_nonneg fun i _ => hn.1 i
    have hpen : s.penaltySlope ≤ (s.advance b n v e).penaltySlope := by
      change _ ≤ s.penaltySlope - (b k-s.lineSlope)*s.mass
      rw [hs]
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hmass]
    have htail (z) (hz : z ∈ emit b n v (s.advance b n v e) es) :
        z.slope ≤ v-s.penaltySlope := (hbound z hz).trans (sub_le_sub_left hpen v)
    refine ⟨⟨by simpa [hx] using sub_nonneg.mpr hr, htail, horder⟩, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact htail _ hz

omit [Fintype S] [Nonempty S] in
private theorem scan_eq_hinges (b n : S → ℝ) (v β : ℝ) (s : ScanState) (es : List (Event S))
    (ho : InOrder (emit b n v s es)) :
    (scan b n (v-β) s es).1.value = s.value + ((emit b n v s es).map (fun h => h.eval β)).sum := by
  induction es generalizing s with
  | nil => simp [scan,emit]
  | cons e es ih =>
    let a := s.advance b n v e
    let t := s.advance b n (v-β) e
    have hgeom := emit_geometry b n v t a es
      (advance_geometry b n (v-β) v s s e ⟨rfl,rfl,rfl,rfl⟩)
    obtain ⟨hw,hmono,ho'⟩ := ho
    rw [scan]
    split
    · rename_i hstop
      have hd : v-s.penaltySlope-β ≤ 0 := by linarith [hstop.2]
      have hz (k) (hk : k ∈ emit b n v a es) : k.eval β = 0 := by
        rw [Hinge.eval,max_eq_right (by linarith [hmono k hk]),mul_zero]
      have hs : ((emit b n v a es).map (fun h => h.eval β)).sum = 0 :=
        List.sum_eq_zero (by simpa using hz)
      change s.value = s.value + ((Hinge.mk _ _).eval β + ((emit b n v a es).map _).sum)
      rw [hs]
      simp [Hinge.eval,max_eq_right hd]
    · rename_i hgo
      have ht := ih t (hgeom ▸ ho')
      rw [hgeom] at ht
      have hwidth : 0 ≤ e.atValue - s.cap := hw
      have hincrement : (v-β-s.penaltySlope)*(e.atValue-s.cap) =
          (e.atValue-s.cap)*max (v-s.penaltySlope-β) 0 := by
        by_cases hzero : e.atValue = s.cap
        · simp [hzero]
        · have hpos := lt_of_le_of_ne (sub_nonneg.mp hwidth) (Ne.symm hzero)
          have hder : 0 ≤ v-s.penaltySlope-β := by
            have h := lt_of_not_ge (fun h' => hgo ⟨hpos,h'⟩)
            linarith
          rw [max_eq_left hder]; ring
      have hval : t.value = s.value + (v-β-s.penaltySlope)*(e.atValue-s.cap) := by
        obtain ⟨r,i | j⟩ := e <;> rfl
      change (scan b n (v-β) t es).1.value = s.value + ((Hinge.mk _ _).eval β + ((emit b n v a es).map _).sum)
      rw [ht,hval,hincrement,add_assoc]
      rfl

/-- Once the sorted roots and supporting lines have been merged, the full
profile is obtained by two linear passes which each visit every event once.
No search or repeated projection evaluation is used per cap. -/
def coefficients (b n : S → ℝ) (j : S) (es : List (Event S)) : Exact.Quad × List Exact.Event :=
  encode (emit b n (Reduction.rowPayoff b n) ⟨0,0,b j,0,0⟩ es)

theorem coefficient_profile [DecidableEq S] (b σ n : S → ℝ) (hσ : ∀ i, 0 < σ i)
    (hn : n ∈ stdSimplex ℝ S) (j : S) (es : List (Event S))
    (input : OrderedEvents b σ 0 j ∅ es) (β : ℝ) (hfeas : (Reduction.cappedRows b β).Nonempty) :
    profile b σ n β = Exact.value (coefficients b n j es).1 (coefficients b n j es).2 β := by
  let s : ScanState := ⟨0,0,b j,0,0⟩
  have hf : ∃ p ∈ stdSimplex ℝ S, Reduction.rowPayoff b p ≤ β :=
    by obtain ⟨p,hp⟩ := hfeas; exact ⟨p,hp.1,hp.2⟩
  obtain ⟨hc,hv,hm,_⟩ := scan_optimal b σ n β j es hσ hn hf input
  obtain ⟨p,hp,z,hz,hcap,he,hopt,hmax⟩ := projection_duality b σ n β (fun i => (hσ i).le) hn hf
  have hleast : profile b σ n β = cost σ n p := by
    apply IsLeast.csInf_eq
    refine ⟨⟨p, ⟨hp,hcap⟩, rfl⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hopt q hq.1 hq.2
  have hv' : dual b σ n β z = (scan b n (Reduction.rowPayoff b n - β) s es).1.value :=
    le_antisymm (hm z hz) (hv ▸ hmax _ hc)
  obtain ⟨ho,_⟩ := emit_ordered b σ n hσ hn (Reduction.rowPayoff b n) input s rfl le_rfl rfl (by simp [s])
  rw [hleast,he,hv',scan_eq_hinges b n _ _ _ _ ho]
  unfold coefficients
  rw [encode_spec]
  simp [s]

omit [Nonempty S] in
theorem coefficients_length (b n : S → ℝ) (j : S) (es : List (Event S)) :
    (coefficients b n j es).2.length = es.length := by
  have h₁ (hs : List Hinge) : (encode hs).2.length = hs.length := by
    induction hs with | nil => rfl | cons h hs ih => simp [encode,ih]
  have h₂ (s : ScanState) (v : ℝ) : (emit b n v s es).length = es.length := by
    induction es generalizing s with | nil => rfl | cons e es ih => simp [emit,ih]
  exact (h₁ _).trans (h₂ _ _)

end RobustMDP.L1
