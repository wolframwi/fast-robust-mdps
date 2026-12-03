import RobustMDP.QuadraticWork
import RobustMDP.QuadraticEncoder

/-! # Materialized state update for Corollary 3

Action profiles and nominal payoffs are prepared once. The returned policy is
an explicit list of action weights. An endpoint tie selects its first listed
action. In the interior each action slope is computed once and normalized.
-/

namespace RobustMDP.QuadraticEvents

open RobustMDP.Exact RobustMDP.ExactPolicy RobustMDP.Exact.Selection RobustMDP.Reduction
open scoped BigOperators NNReal ENNReal

variable {S A : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
variable [Fintype A] [Nonempty A] [DecidableEq A]

structure ActionRow (A : Type*) where
  action : A
  profile : Profile
  nominal : ℝ

noncomputable def prepareActions (I : A → Instance S) : List (ActionRow A) :=
  Finset.univ.toList.map (fun a => ⟨a, (I a).cachedProfile, rowPayoff (I a).b (I a).q⟩)

noncomputable def runValue (rows : List (ActionRow A)) (k : NNReal) : ℝ × ℕ :=
  let p := merge (rows.map (fun r => (r.profile.first,r.profile.events)))
  let l := ((rows.map fun r => r.profile.lower).max?).getD 0
  let u := ((rows.map ActionRow.nominal).max?).getD 0
  solve linearMedian p.1 p.2 k l u

omit [DecidableEq A] in
private theorem maximum_scan (f : A → ℝ) :
    (Finset.univ.toList.map f).max? = some (f (maxIndex f)) := by
  apply List.max?_eq_some_iff.mpr
  refine ⟨List.mem_map.mpr ⟨maxIndex f, by simp, rfl⟩,?_⟩
  rintro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact le_maxIndex f a

omit [DecidableEq A] in
theorem runValue_eq (I : A → Instance S) (k : NNReal) :
    runValue (prepareActions I) k = deterministicUpdate I k := by
  simp [runValue,prepareActions,Instance.cachedProfile_eq,List.map_map,Function.comp_def,
    maximum_scan,deterministicUpdate,combine,lowerBound,upperBound]

noncomputable def runPolicy (rows : List (ActionRow A)) (θ : ℝ) : List (A × ℝ) :=
  match rows.find? (fun r => decide (θ = r.profile.lower)) with
  | some r => rows.map (fun x => (x.action, if x.action = r.action then 1 else 0))
  | none =>
    let slopes := rows.map fun (r : ActionRow A) => (r.action, ExactPolicy.slope r.profile θ)
    let total := (slopes.map Prod.snd).sum
    slopes.map fun av => (av.1, av.2/total)

noncomputable def run (I : A → Instance S) (k : NNReal) : ℝ × List (A × ℝ) :=
  let rows := prepareActions I
  let θ := (runValue rows k).1
  (θ,runPolicy rows θ)

/-- The scalar and explicit policy vector returned by the cached solver solve
the original Bellman optimization problem. All dependence on the nominal rows
is through nonnegativity and unit mass. -/
theorem run_correct (I : A → Instance S) (k : NNReal) (hk : 0 < k) :
    let out := run I k
    let b := fun a => (I a).b
    let B := ambiguity (fun a => (I a).deviation) k
    out.1 = bellmanValue b B ∧
    ∃ π ∈ stdSimplex ℝ A, out.2 = Finset.univ.toList.map (fun a => (a,π a)) ∧
      worstPayoff b B π = out.1 := by
  let θ := (deterministicUpdate I k).1
  obtain ⟨hv,hπ,ho,_⟩ := deterministic_squared_bellman I k hk
  simp only [run,runValue_eq]
  refine ⟨hv,?_⟩
  change ∃ π ∈ stdSimplex ℝ A, runPolicy (prepareActions I) θ = _ ∧ _
  let rows := prepareActions I
  cases he : rows.find? (fun r => decide (θ = r.profile.lower)) with
  | some r =>
    have hmem := List.mem_of_find?_eq_some he
    obtain ⟨a,_,ha⟩ := List.mem_map.mp (show r ∈ prepareActions I from hmem)
    have ha' : r = ⟨a,(I a).cachedProfile,rowPayoff (I a).b (I a).q⟩ := ha.symm
    subst r
    have hθ : θ = (I a).eventProfile.lower := by
      have hz := List.find?_some he
      change decide (θ = (I a).cachedProfile.lower) = true at hz
      simpa [Instance.cachedProfile_eq] using of_decide_eq_true hz
    let pure := fun x => if x=a then (1:ℝ) else 0
    have hpol := RobustMDP.PolicyRecovery.policy_recovery (fun a => (I a).deviation) (fun a => (I a).b)
      k hk (fun a => (I a).q) (fun a => ⟨(I a).hq,(I a).hn⟩) (fun a => (I a).nominal_zero)
      (fun a => (I a).deviation_lsc) (fun a => (I a).deviation_convex)
    have hp := hpol.1 a (fun t ht => (event_representation I a t).1 (ht.trans_eq (hv.symm.trans hθ)))
    refine ⟨pure,hp.1,?_,hp.2.trans hv.symm⟩
    change runPolicy rows θ = _
    rw [runPolicy,he]
    simp [rows,prepareActions,List.map_map,Function.comp_def,pure]
  | none =>
    have hn : ¬∃ a, θ = (I a).eventProfile.lower := by
      rintro ⟨a, ha⟩
      let r : ActionRow A := ⟨a,(I a).cachedProfile,rowPayoff (I a).b (I a).q⟩
      have hr : r ∈ rows := List.mem_map.mpr ⟨a, by simp, rfl⟩
      have H := List.find?_eq_none.mp he r hr
      simp [r,Instance.cachedProfile_eq,ha] at H
    refine ⟨recoveredPolicy (fun a => (I a).eventProfile) θ,hπ,?_,ho⟩
    change runPolicy rows θ = _
    rw [runPolicy,he]
    simp [rows,prepareActions,List.map_map,Function.comp_def,
      Instance.cachedProfile_eq,recoveredPolicy,hn]

end RobustMDP.QuadraticEvents
