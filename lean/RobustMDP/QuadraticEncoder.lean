import RobustMDP.QuadraticEvents

/-! # Cached coordinate sweeps for constructing weighted 2-norm profiles

The four bounded-work coordinate sweeps per emitted event can be implemented
with an indexed active-state mask. Each step computes the slope and intercept
once, takes a maximum over state indices, updates the mask at the resulting
breakpoint, and accumulates the polynomial coefficients. The finite sums in a
sweep have a fixed number of accumulators independent of the state count.
-/

namespace RobustMDP.QuadraticEvents.Instance

open RobustMDP.Exact RobustMDP.ExactPolicy RobustMDP.QuadraticProfile RobustMDP.SolutionPath
open scoped BigOperators

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
variable (I : Instance S)

/-- One maximum over state positions. Equal roots do not need deduplication. -/
noncomputable def maximumRoot (mask : Finset S) (m v : ℝ) :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun i =>
    if i ∈ mask then 0 else (v+I.D.c i)/(I.D.b i-m))

theorem maximumRoot_eq (s : Finset S) :
    I.maximumRoot s (I.D.slope s) (I.D.intercept s) = I.D.breakpoint s := by
  let f := fun i => if i ∈ s then (0:ℝ) else I.D.root s i
  change max 0 (Finset.univ.sup' Finset.univ_nonempty f) = I.D.breakpoint s
  apply le_antisymm
  · apply max_le (I.D.break_nonneg s)
    apply Finset.sup'_le
    intro i _
    by_cases hi : i ∈ s
    · simpa [f,hi] using I.D.break_nonneg s
    · simpa [f,hi] using I.D.root_le_break s hi
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | he
    · exact le_max_left ..
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have hi' := (Finset.mem_sdiff.mp hi).2
      have h := Finset.le_sup' (s := Finset.univ) f (Finset.mem_univ i)
      exact (show I.D.root s i ≤ _ from by simpa [f,hi'] using h).trans (le_max_right ..)

structure Sweep (S : Type*) where
  breakpoint : ℝ
  next : Finset S
  polynomial : Quad
  cap : ℝ

noncomputable def sweep (s : Finset S) : Sweep S :=
  let m := I.D.slope s
  let v := I.D.intercept s
  let t := I.maximumRoot s m v
  let next := Finset.univ.filter (fun i => i ∈ s ∨ (m*t+v)-I.D.b i*t+I.D.c i = 0)
  let V := ∑ i ∈ s, I.D.a i*(I.D.b i-m)^2
  let B := ∑ i ∈ s, I.D.b i*(I.D.a i*(v+I.D.c i))
  let C := ((∑ i ∈ Finset.univ \ s, I.D.a i*(I.D.c i)^2) + v^2*(∑ i ∈ s, I.D.a i))/4
  ⟨t, next, ⟨1/V, -B/V, C+B^2/(4*V)⟩, (-V*t+B)/2⟩

theorem sweep_spec (s : Finset S) :
    I.sweep s = ⟨I.D.breakpoint s, I.D.after s, I.poly s, I.rightCap s⟩ := by
  simp only [sweep, maximumRoot_eq]
  congr 1
  ext i
  simp [Data.after, Data.residual, Data.height]

/-- The recursive calls consume a single cached sweep record per emitted
coefficient event, including a whole set of tied indices at a breakpoint. -/
noncomputable def encodeSweeps : ℕ → Finset S → Quad × List Event
  | 0, s =>
    let z := I.sweep s
    prepend z.polynomial z.cap zeros
  | n+1, s =>
    let z := I.sweep s
    let rest := if 0 < z.breakpoint then encodeSweeps n z.next else zeros
    prepend z.polynomial z.cap rest

theorem encodeSweeps_eq (n : ℕ) (s : Finset S) : I.encodeSweeps n s = I.encode n s := by
  induction n generalizing s with
  | zero => simp [encodeSweeps, encode, sweep_spec]
  | succ n ih => simp only [encodeSweeps, sweep_spec, encode]; split_ifs <;> simp [ih]

/-- Compute a minimum index by scanning the finite enumeration. -/
noncomputable def minimumIndex : S :=
  (Finset.univ.toList.argmin I.b).getD (Classical.arbitrary S)

omit [DecidableEq S] in
theorem minimumIndex_spec (k : S) : I.b I.minimumIndex ≤ I.b k := by
  have hu : (Finset.univ : Finset S).toList ≠ [] := by
    intro h
    have := Finset.mem_toList.mpr (Finset.mem_univ k)
    simp [h] at this
  cases he : (Finset.univ : Finset S).toList.argmin I.b with
  | none => exact (hu (List.argmin_eq_none.mp he)).elim
  | some j =>
    have hm : j ∈ Finset.univ.toList.argmin I.b := by simp [he]
    simpa [minimumIndex,he] using List.le_of_mem_argmin (Finset.mem_toList.mpr (Finset.mem_univ k)) hm

noncomputable def cachedProfile : Profile :=
  let j := I.minimumIndex
  let s := I.D.initial j
  let z := I.sweep s
  let out := if 0 < z.breakpoint then I.encodeSweeps (Fintype.card S-s.card-1) z.next else zeros
  ⟨I.b j, out.1, out.2⟩

theorem cachedProfile_eq : I.cachedProfile = I.eventProfile := by
  have hb : I.b I.minimumIndex = I.b I.domainMinimum :=
    le_antisymm (I.minimumIndex_spec _) (I.domain_minimum _)
  have hs : I.D.initial I.minimumIndex = I.D.initial I.domainMinimum := by
    unfold Data.initial
    change Finset.univ.filter (fun k => I.b k = I.b I.minimumIndex) = _
    rw [hb]; rfl
  simp only [cachedProfile, sweep_spec, encodeSweeps_eq, eventProfile, encoded, hb, hs]

end RobustMDP.QuadraticEvents.Instance
