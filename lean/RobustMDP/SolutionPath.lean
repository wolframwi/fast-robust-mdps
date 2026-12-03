import RobustMDP.WaterLevel

/-!
# Algorithm 4, the active-set solution path on the nonnegative half-line
-/

open scoped BigOperators
open RobustMDP.WaterLevel

namespace RobustMDP.SolutionPath

/-- The data in the first equation of the weighted squared projection,
generalized to an arbitrary positive target. -/
structure Data (ι : Type*) [Fintype ι] where
  a : ι → ℝ
  b : ι → ℝ
  c : ι → ℝ
  ρ : ℝ
  a_pos : ∀ i, 0 < a i
  c_nonneg : ∀ i, 0 ≤ c i
  target_pos : 0 < ρ
  normalized : (∑ i, a i*c i) = ρ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Data

variable (D : Data ι)

noncomputable def slope (s : Finset ι) :=
  (∑ i ∈ s, D.a i*D.b i) / ∑ i ∈ s, D.a i

noncomputable def intercept (s : Finset ι) :=
  (D.ρ - ∑ i ∈ s, D.a i*D.c i) / ∑ i ∈ s, D.a i

noncomputable def height (s : Finset ι) (x : ℝ) :=
  D.slope s*x + D.intercept s

noncomputable def residual (s : Finset ι) (i : ι) (x : ℝ) :=
  D.height s x - D.b i*x + D.c i

noncomputable def root (s : Finset ι) (i : ι) :=
  (D.intercept s + D.c i) / (D.b i - D.slope s)

/-- The maximum includes zero even when all states are active. -/
noncomputable def candidates (s : Finset ι) : Finset ℝ :=
  insert 0 ((Finset.univ \ s).image (D.root s))

noncomputable def breakpoint (s : Finset ι) : ℝ :=
  (D.candidates s).max' (by exact ⟨0, Finset.mem_insert_self ..⟩)

noncomputable def after (s : Finset ι) : Finset ι :=
  s ∪ Finset.univ.filter (fun i => D.residual s i (D.breakpoint s) = 0)

omit [DecidableEq ι] in
theorem intercept_nonneg (s : Finset ι) : 0 ≤ D.intercept s := by
  have h : ∑ i ∈ s, D.a i*D.c i ≤ D.ρ := D.normalized ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => mul_nonneg (D.a_pos i).le (D.c_nonneg i))
  exact div_nonneg (sub_nonneg.mpr h) (Finset.sum_nonneg fun i _ => (D.a_pos i).le)

omit [DecidableEq ι] in
theorem at_zero (s : Finset ι) (i : ι) : 0 ≤ D.residual s i 0 := by
  simpa [residual, height] using add_nonneg (D.intercept_nonneg s) (D.c_nonneg i)

theorem root_le_break (s : Finset ι) {i : ι} (hi : i ∉ s) :
    D.root s i ≤ D.breakpoint s := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)

theorem break_nonneg (s : Finset ι) : 0 ≤ D.breakpoint s :=
  Finset.le_max' _ _ (Finset.mem_insert_self ..)

theorem root_at_break (s : Finset ι) (h : 0 < D.breakpoint s) :
    ∃ i ∉ s, D.root s i = D.breakpoint s := by
  have hm : D.breakpoint s ∈ D.candidates s := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with heq | himg
  · exact False.elim (h.ne' heq)
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp himg
    exact ⟨i, (Finset.mem_sdiff.mp hi).2, heq⟩

omit [DecidableEq ι] in
theorem residual_sign (s : Finset ι) (i : ι) (x : ℝ) (hi : D.slope s < D.b i) :
    (D.residual s i x ≤ 0 ↔ D.root s i ≤ x) ∧
    (D.residual s i x = 0 ↔ D.root s i = x) ∧
    (D.residual s i x < 0 ↔ D.root s i < x) := by
  unfold residual height root
  have hp := sub_pos.mpr hi
  rw [div_le_iff₀ hp, div_lt_iff₀ hp, div_eq_iff hp.ne']
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

omit [DecidableEq ι] in
/-- The affine formula uniquely solves the normalization equation restricted
to this active set, before its signs are taken into account. -/
theorem restricted (s : Finset ι) (hs : s.Nonempty) (x y : ℝ) :
    (∑ i ∈ s, D.a i*(y-D.b i*x+D.c i)) = D.ρ ↔ y = D.height s x := by
  have hD : 0 < ∑ i ∈ s, D.a i := Finset.sum_pos (fun i _ => D.a_pos i) hs
  have he : (∑ i ∈ s, D.a i*(y-D.b i*x+D.c i)) =
      (∑ i ∈ s, D.a i)*y - (∑ i ∈ s, D.a i*D.b i)*x + ∑ i ∈ s, D.a i*D.c i := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hf : D.height s x =
      ((∑ i ∈ s, D.a i*D.b i)*x + (D.ρ - ∑ i ∈ s, D.a i*D.c i)) / ∑ i ∈ s, D.a i := by
    unfold height slope intercept
    ring
  rw [he, hf, eq_div_iff hD.ne']
  constructor <;> intro h <;> linarith

theorem boundary_height (s : Finset ι) (hs : s.Nonempty) :
    D.height (D.after s) (D.breakpoint s) = D.height s (D.breakpoint s) := by
  let t := D.breakpoint s
  have hsub : s ⊆ D.after s := Finset.subset_union_left
  apply Eq.symm
  apply (D.restricted (D.after s) (hs.mono hsub) t _).mp
  calc
    _ = ∑ i ∈ s, D.a i*(D.height s t-D.b i*t+D.c i) := by
      symm
      apply Finset.sum_subset hsub
      intro i hi hins
      obtain hi | hi := Finset.mem_union.mp hi
      · contradiction
      · have hz := (Finset.mem_filter.mp hi).2
        change D.height s t-D.b i*t+D.c i = 0 at hz
        rw [hz, mul_zero]
    _ = D.ρ := (D.restricted s hs t _).mpr rfl

end Data

/-- An absent upper endpoint denotes the initial, unbounded ray. -/
def Below (u : Option ℝ) (x : ℝ) : Prop :=
  ∀ t, u = some t → x ≤ t

structure Invariant (D : Data ι) (s : Finset ι) (u : Option ℝ) : Prop where
  nonempty : s.Nonempty
  active : ∀ i ∈ s, ∀ x, 0 ≤ x → Below u x → 0 ≤ D.residual s i x
  steeper : ∀ i ∉ s, D.slope s < D.b i
  prior : ∀ i ∉ s, ∀ v, u = some v → D.root s i < v

namespace Data

variable (D : Data ι)

theorem next_invariant (s : Finset ι) (u : Option ℝ) (inv : Invariant D s u)
    (hpos : 0 < D.breakpoint s) :
    Invariant D (D.after s) (some (D.breakpoint s)) ∧ s ⊂ D.after s ∧ Below u (D.breakpoint s) := by
  let t := D.breakpoint s
  let S := D.after s
  have hold : s ⊆ S := Finset.subset_union_left
  obtain ⟨j, hj, hjroot⟩ := D.root_at_break s hpos
  have hbelow : Below u t := fun v hv => le_trans (le_of_eq hjroot.symm) (inv.prior j hj v hv).le
  have he (i : ι) : D.residual S i t = D.residual s i t := by
    unfold residual
    rw [D.boundary_height s inv.nonempty]
  have hleft (i : ι) (hi : i ∈ S) : 0 ≤ D.residual S i t := by
    rw [he]
    obtain hi | hi := Finset.mem_union.mp hi
    · exact inv.active i hi t hpos.le hbelow
    · exact (Finset.mem_filter.mp hi).2.ge
  have hright (i : ι) (hi : i ∉ S) : D.residual S i t < 0 := by
    rw [he]
    have his : i ∉ s := fun h => hi (hold h)
    apply lt_of_le_of_ne
    · exact (D.residual_sign s i t (inv.steeper i his)).1.mpr (D.root_le_break s his)
    · intro hz
      exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
  have hsteep (i : ι) (hi : i ∉ S) : D.slope S < D.b i := by
    by_contra! h
    have hnonneg := mul_nonneg (sub_nonneg.mpr h) hpos.le
    have hnegative := hright i hi
    change D.slope S*t+D.intercept S-D.b i*t+D.c i < 0 at hnegative
    nlinarith only [hnonneg, hnegative, D.intercept_nonneg S, D.c_nonneg i]
  refine ⟨⟨inv.nonempty.mono hold, ?_, hsteep, ?_⟩, ?_, hbelow⟩
  · intro i hi x hx hxU
    have hxt : x ≤ t := hxU t rfl
    by_cases hm : D.slope S ≤ D.b i
    · have hin := hleft i hi
      have hprod := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hxt)
      unfold residual height at hin ⊢
      nlinarith only [hin, hprod]
    · have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) hx
      unfold residual height
      nlinarith only [hprod, D.intercept_nonneg S, D.c_nonneg i]
  · intro i hi v hv
    cases hv
    exact (D.residual_sign S i t (hsteep i hi)).2.2.mp (hright i hi)
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨hold, ?_⟩
    intro eq
    apply hj
    rw [eq]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (D.residual_sign s j t (inv.steeper j hj)).2.1.mpr hjroot⟩)

end Data

structure Segment (ι : Type*) where
  active : Finset ι
  lower : ℝ
  upper : Option ℝ

def Segment.contains (z : Segment ι) (x : ℝ) : Prop := z.lower ≤ x ∧ Below z.upper x

def Segment.correct [Nonempty ι] (z : Segment ι) (D : Data ι) : Prop :=
  ∀ x, z.contains x →
    level D.a D.b D.c D.a_pos D.ρ D.target_pos x = D.height z.active x ∧
    (∀ i ∈ z.active, 0 ≤ D.residual z.active i x) ∧
    (∀ i ∉ z.active, D.residual z.active i x ≤ 0)

namespace Data

variable (D : Data ι)

theorem segment_correct [Nonempty ι] (s : Finset ι) (u : Option ℝ) (inv : Invariant D s u) :
    (Segment.mk s (D.breakpoint s) u).correct D := by
  intro x h
  obtain ⟨hlo, hup⟩ := h
  have hx := (D.break_nonneg s).trans hlo
  have hin (i) (hi : i ∈ s) := inv.active i hi x hx hup
  have hout (i) (hi : i ∉ s) : D.residual s i x ≤ 0 :=
    (D.residual_sign s i x (inv.steeper i hi)).1.mpr ((D.root_le_break s hi).trans hlo)
  refine ⟨?_, hin, hout⟩
  apply (unique_level D.a D.b D.c D.a_pos D.ρ D.target_pos x).unique
    (level_solves D.a D.b D.c D.a_pos D.ρ D.target_pos x)
  calc
    mass D.a D.b D.c x (D.height s x) = ∑ i ∈ s, D.a i*max (D.residual s i x) 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      change D.a i*max (D.residual s i x) 0 = 0
      rw [max_eq_right (hout i hi), mul_zero]
    _ = ∑ i ∈ s, D.a i*(D.height s x-D.b i*x+D.c i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [max_eq_left (hin i hi)]
      rfl
    _ = D.ρ := (D.restricted s inv.nonempty x _).mpr rfl

noncomputable def initial (j : ι) := Finset.univ.filter (fun i => D.b i = D.b j)

omit [DecidableEq ι] in
theorem initial_invariant (j : ι) (hj : ∀ i, D.b j ≤ D.b i) :
    Invariant D (D.initial j) none := by
  let s := D.initial j
  have hmem (i : ι) : i ∈ s ↔ D.b i = D.b j := by simp [s, initial]
  have hs : s.Nonempty := ⟨j, (hmem j).mpr rfl⟩
  have hsum : (∑ i ∈ s, D.a i*D.b i) = (∑ i ∈ s, D.a i)*D.b j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => by rw [(hmem i).mp hi])
  have hm : D.slope s = D.b j := by
    have hpos : 0 < ∑ i ∈ s, D.a i := Finset.sum_pos (fun i _ => D.a_pos i) hs
    unfold slope
    rw [hsum, div_eq_iff hpos.ne']
    ring
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i hi x _ _
    change 0 ≤ D.slope s*x + D.intercept s - D.b i*x + D.c i
    rw [hm, (hmem i).mp hi]
    linarith only [D.intercept_nonneg s, D.c_nonneg i]
  · intro i hi
    rw [show D.slope (D.initial j) = D.b j from hm]
    exact lt_of_le_of_ne (hj i) (fun he => hi ((hmem i).mpr he.symm))
  · intro _ _ v hv
    cases hv

/-- A fuel argument gives a terminating specification on all inputs. The
invariant proof below shows that the geometric stopping test always fires
before the fuel guard can truncate a valid trace. Ties enter together. -/
noncomputable def scan : Nat → Finset ι → Option ℝ → List (Segment ι)
  | 0, s, u => [⟨s, D.breakpoint s, u⟩]
  | n+1, s, u =>
    let t := D.breakpoint s
    let seg : Segment ι := ⟨s, t, u⟩
    if 0 < t then seg :: scan n (D.after s) (some t) else [seg]

theorem scan_length (n : Nat) (s : Finset ι) (u : Option ℝ) :
    (D.scan n s u).length ≤ n+1 := by
  induction n generalizing s u with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan]
    split_ifs
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)
    · simp

/-- Output obligations for a scan starting at the given upper endpoint. -/
structure TraceSpec [Nonempty ι] (u : Option ℝ) (p : List (Segment ι)) : Prop where
  valid : ∀ z ∈ p, z.correct D
  covers : ∀ x, 0 ≤ x → Below u x → ∃ z ∈ p, z.contains x
  terminal : ∃ xs z, p = xs ++ [z] ∧ z.lower = 0

private theorem scan_stop [Nonempty ι] (s : Finset ι) (u : Option ℝ)
    (inv : Invariant D s u) (ht : D.breakpoint s = 0) :
    TraceSpec D u [⟨s, D.breakpoint s, u⟩] := by
  let head : Segment ι := ⟨s, D.breakpoint s, u⟩
  refine ⟨?_, ?_, ⟨[], head, rfl, ht⟩⟩
  · intro z hz
    simpa only [List.mem_singleton.mp hz] using D.segment_correct s u inv
  · intro x hx hu
    exact ⟨head, List.mem_singleton_self _, ht.le.trans hx, hu⟩

theorem scan_spec [Nonempty ι] (n : Nat) (s : Finset ι) (u : Option ℝ)
    (inv : Invariant D s u) (fuel : Fintype.card ι - s.card ≤ n) :
    TraceSpec D u (D.scan n s u) := by
  induction n generalizing s u with
  | zero =>
    apply D.scan_stop s u inv
    apply le_antisymm _ (D.break_nonneg s)
    by_contra! h
    obtain ⟨_, hlt, _⟩ := D.next_invariant s u inv h
    have hcard := Finset.card_lt_card hlt
    have hmax := Finset.card_le_univ (D.after s)
    omega
  | succ n ih =>
    let head : Segment ι := ⟨s, D.breakpoint s, u⟩
    have hh : head.correct D := D.segment_correct s u inv
    by_cases h : 0 < D.breakpoint s
    · obtain ⟨inv', hlt, _⟩ := D.next_invariant s u inv h
      have hf : Fintype.card ι - (D.after s).card ≤ n := by
        have hcard := Finset.card_lt_card hlt
        have hmax := Finset.card_le_univ (D.after s)
        omega
      have tail := ih (D.after s) (some (D.breakpoint s)) inv' hf
      rw [scan, if_pos h]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        obtain hz | hz := List.mem_cons.mp hz
        · simpa only [hz] using hh
        · exact tail.valid _ hz
      · intro x hx hu
        by_cases hle : D.breakpoint s ≤ x
        · exact ⟨head, List.mem_cons_self, hle, hu⟩
        · obtain ⟨z, hz, hzc⟩ := tail.covers x hx (fun v hv => by cases hv; exact le_of_not_ge hle)
          exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩
      · obtain ⟨pref, z, hlast, hlo⟩ := tail.terminal
        exact ⟨head :: pref, z, by simp only [hlast, List.cons_append]; rfl, hlo⟩
    · simpa [scan, h] using (D.scan_stop s u inv (le_antisymm (le_of_not_gt h) (D.break_nonneg s)))

/-- Algorithm 4 covers the entire half-line, returns the exact affine solution
and all component signs on every segment, ends at zero and takes ≤ S iterations. -/
theorem solution_path [Nonempty ι] (j : ι) (hj : ∀ i, D.b j ≤ D.b i) :
    let s := D.initial j
    let result := D.scan (Fintype.card ι - s.card) s none
    TraceSpec D none result ∧ result.length ≤ Fintype.card ι := by
  let s := D.initial j
  have inv := D.initial_invariant j hj
  refine ⟨D.scan_spec _ _ _ inv (le_refl _), ?_⟩
  apply (D.scan_length _ _ _).trans
  have hcard := Finset.card_pos.mpr inv.nonempty
  have hmax := Finset.card_le_univ s
  change 0 < s.card at hcard
  change Fintype.card ι - s.card + 1 ≤ Fintype.card ι
  omega

theorem scan_active_superset (n : Nat) (s : Finset ι) (u : Option ℝ)
    (z : Segment ι) (hz : z ∈ D.scan n s u) : s ⊆ z.active := by
  induction n generalizing s u with
  | zero =>
    simp only [scan, List.mem_singleton] at hz
    subst z
    exact fun _ hi => hi
  | succ n ih =>
    simp only [scan] at hz
    split_ifs at hz
    · obtain h | h := List.mem_cons.mp hz
      · subst z
        exact fun _ hi => hi
      · exact (show s ⊆ D.after s from Finset.subset_union_left).trans (ih _ _ h)
    · obtain rfl := List.mem_singleton.mp hz
      exact fun _ hi => hi

/-- State-coordinate visits of a direct masked-array implementation of Algorithm
4. In each iteration it scans all coordinates to form the coefficients (three
sums in one pass), then scans all coordinates for the maximum root, then, at a
positive breakpoint, scans all coordinates to mark the tied indices.
Each visit takes a bounded number of real-RAM operations when the mask is an
indexed Boolean table and the coefficients are kept for the whole iteration. -/
noncomputable def scanVisits : Nat → Finset ι → Nat
  | 0, _ => 2 * Fintype.card ι
  | n+1, s =>
    if 0 < D.breakpoint s then 3 * Fintype.card ι + scanVisits n (D.after s)
    else 2 * Fintype.card ι

theorem visits_le_length (n : Nat) (s : Finset ι) (u : Option ℝ) :
    D.scanVisits n s ≤ 3 * Fintype.card ι * (D.scan n s u).length := by
  induction n generalizing s u with
  | zero => simp [scan, scanVisits]; omega
  | succ n ih =>
    by_cases h : 0 < D.breakpoint s
    · simp only [scanVisits, scan, h, if_true, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add_left (ih (D.after s) (some (D.breakpoint s))) _).trans_eq (Nat.add_comm ..)
    · simp [scanVisits, scan, h]; omega

/-- Counting two extra passes for finding the minimum payoff and marking its
ties, the total work is bounded by 3S² + 2S coordinate visits. -/
theorem quadratic_work [Nonempty ι] (j : ι) (hj : ∀ i, D.b j ≤ D.b i) :
    let n := Fintype.card ι
    2*n + D.scanVisits (n - (D.initial j).card) (D.initial j) ≤ 3*n^2 + 2*n := by
  have h := (D.visits_le_length (Fintype.card ι - (D.initial j).card) (D.initial j) none).trans
    (Nat.mul_le_mul_left _ (D.solution_path j hj).2)
  dsimp
  nlinarith only [h]

end Data

end RobustMDP.SolutionPath
