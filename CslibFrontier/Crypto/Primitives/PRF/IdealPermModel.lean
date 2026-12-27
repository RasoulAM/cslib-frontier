/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Basic
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Crypto.Game.StatefulPRHL
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitching
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Keyed-PRF bound for bidirectional ideal permutations

Establishes an unconditional query-bounded keyed-PRF distinguishing advantage bound in the
classical bidirectional ideal-permutation model (`PermOracleSpec State`, granting forward `π` and
inverse `π⁻¹` queries to `π ← uniform (Equiv.Perm State)`):

* Given an output decomposition `stateEquiv : State ≃ Digest × Tail` and a jointly injective
  encoding `encode : Key → In → State`, any adaptive distinguisher making at most `Q_eval` keyed
  evaluation queries `x ↦ (stateEquiv (π (encode k x))).1` (under uniform `k ← Key`) versus an
  independent lazy uniform random function `In → Digest` (`Cslib.memoize`), together with at most
  `Q_perm` bidirectional `(π, π⁻¹)` queries, has advantage at most
  `((Q_eval + Q_perm).choose 2 + Q_perm.choose 2) * |State|⁻¹ + Q_perm * |Key|⁻¹ +
  (Q_eval * Q_perm) * |Tail|⁻¹` (`permPrf_advantage_le`).

## Scope

This is an original information-theoretic bound in the classical query-bounded ideal-permutation
model (`ProbOracleComp`), not a citation of a published theorem endpoint; no computational
running-time claim, concrete permutation (such as Keccak-p), or quantum query bound is asserted.

## Main definitions

* `Cslib.Crypto.PRF.PermPrfOracleSpec`: combined keyed-evaluation and
  bidirectional ideal-permutation oracle specification.
* `Cslib.Crypto.PRF.permPrfEvalCost`,
  `Cslib.Crypto.PRF.permPrfPermCost`: query costs counting evaluation
  calls and bidirectional permutation calls respectively.
* `Cslib.Crypto.PRF.permPrfRealGame`,
  `Cslib.Crypto.PRF.permPrfIdealGame`: real and ideal keyed-PRF games
  in the bidirectional ideal-permutation model.

## Main results

* `Cslib.Crypto.PRF.permPrf_advantage_le`: concrete single-key bidirectional
  ideal-permutation keyed-PRF distinguishing advantage bound.
-/

public section

namespace Cslib.Crypto.PRF

open Probability OracleComp RandomPermutation
open scoped ENNReal NNReal BigOperators

section PermPrf

/-- Oracle specification for a keyed ideal-permutation PRF: `.inl x` queries the keyed function
(or independent lazy random function) at `x : In` for a `Digest`, and `.inr q` queries the
bidirectional ideal permutation `(π, π⁻¹)` on `State`. -/
abbrev PermPrfOracleSpec (In Digest State : Type) : OracleSpec (In ⊕ PermQuery State) :=
  (fun _ : In => Digest) ⊕ₒ PermOracleSpec State

/-- Query cost counting keyed-PRF evaluation calls `.inl x`. -/
@[expose] def permPrfEvalCost (In State : Type) : In ⊕ PermQuery State → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Query cost counting bidirectional permutation calls `.inr q` (forward or inverse). -/
@[expose] def permPrfPermCost (In State : Type) : In ⊕ PermQuery State → ℕ
  | .inl _ => 0
  | .inr _ => 1

variable {Key In Digest Tail State : Type}

/-- Real bidirectional ideal-permutation keyed-PRF experiment: draws `π ← uniform (Equiv.Perm
State)` and `k ← uniform Key`, answers `.inl x` with `(stateEquiv (π (encode k x))).1`, and answers
`.inr q` with `evalPerm π q`. -/
@[expose] noncomputable def permPrfRealGame
    [Fintype Key] [Nonempty Key] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (encode : Key → In → State)
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let k ← PMF.uniformOfFintype Key
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      (OracleComp.sumHandler
        (fun x => PMF.pure (stateEquiv (π (encode k x))).1)
        (fun q => PMF.pure (evalPerm π q)))) A

/-- Ideal bidirectional ideal-permutation keyed-PRF experiment: draws
`π ← uniform (Equiv.Perm State)`, answers `.inl x` with an independent lazy uniform random function
`In → Digest` (`Cslib.memoize`), and answers `.inr q` with `evalPerm π q`. -/
@[expose] noncomputable def permPrfIdealGame
    [DecidableEq In] [Fintype Digest] [Nonempty Digest]
    [Fintype State] [DecidableEq State]
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  (ProbOracleComp.runWith
    (OracleComp.sumHandler
      (Cslib.memoize fun _ : In => PMF.uniformOfFintype Digest)
      (fun q => StateT.lift (PMF.pure (evalPerm π q))))
    A []).map Prod.fst

section PermPrfHelpers

variable [Fintype State] [DecidableEq State] [Nonempty State]

private theorem closeTo_uniformPerm_forgetful
    (P : PRP.StrongAdversary State) {Q : ℕ} (hQ : P.IsQueryBounded Q) :
    Probability.CloseTo
      ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) P)
      ((ProbOracleComp.runWith forgetfulAnswer P []).map Prod.fst)
      ((Q.choose 2 : ℝ≥0∞) * (Fintype.card State : ℝ≥0∞)⁻¹) := by
  rw [← PRP.eval_strongIdealExperiment P, Game.closeTo_iff_coe_advantage_le]
  have hreal := PRP.advantage_strongIdealExperiment_forgetful_le hQ
  rw [div_eq_mul_inv] at hreal
  have hnn : Game.advantage (ProbComp.eval (PRP.strongIdealExperiment P))
      ((ProbOracleComp.runWith forgetfulAnswer P []).map Prod.fst) ≤
      (Q.choose 2 : ℝ≥0) * (Fintype.card State : ℝ≥0)⁻¹ := by
    exact_mod_cast hreal
  have hpos : (Fintype.card State : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc (Game.advantage _ _ : ℝ≥0∞)
      ≤ ((Q.choose 2 : ℝ≥0) * (Fintype.card State : ℝ≥0)⁻¹ : ℝ≥0) := ENNReal.coe_le_coe.mpr hnn
    _ = (Q.choose 2 : ℝ≥0∞) * (Fintype.card State : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.coe_mul, ENNReal.coe_inv hpos, ENNReal.coe_natCast, ENNReal.coe_natCast]

private noncomputable def idealWith [DecidableEq In] [Fintype Digest] [Nonempty Digest] {S : Type}
    (h : (q : PermQuery State) → StateT S PMF State) :
    (q : In ⊕ PermQuery State) →
      StateT (S × List (In × Digest)) PMF (PermPrfOracleSpec In Digest State q)
  | .inl x => fun (s, D) =>
      (Cslib.memoize (fun _ => PMF.uniformOfFintype Digest) x D).map fun (d, D') => (d, (s, D'))
  | .inr pq => fun (s, D) => (h pq s).map fun (a, s') => (a, (s', D))

private noncomputable def eagerWith {S : Type}
    (h : (q : PermQuery State) → StateT S PMF State) :
    (q : In ⊕ PermQuery State) →
      StateT (S × (In → Digest)) PMF (PermPrfOracleSpec In Digest State q)
  | .inl x => fun (s, f) => PMF.pure (f x, (s, f))
  | .inr pq => fun (s, f) => (h pq s).map fun (a, s') => (a, (s', f))

private def evalConst (f : In → Digest) :
    (q : In ⊕ PermQuery State) →
      ProbOracleComp (PermOracleSpec State) (PermPrfOracleSpec In Digest State q)
  | .inl x => pure (f x)
  | .inr pq => ProbOracleComp.query pq

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private theorem runWith_idealWith_eq_bind_uniform [Fintype In] [DecidableEq In]
    [Fintype Digest] [Nonempty Digest] {S α : Type}
    (h : (q : PermQuery State) → StateT S PMF State)
    (prog : ProbOracleComp (PermPrfOracleSpec In Digest State) α) (s₀ : S) :
    (ProbOracleComp.runWith (idealWith h) prog (s₀, [])).map Prod.fst =
      (PMF.uniformOfFintype (In → Digest)).bind fun f =>
        (ProbOracleComp.runWith h
          (ProbOracleComp.simulate (evalConst f) prog) s₀).map Prod.fst := by
  let dist : In → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  let relate : S × List (In × Digest) → PMF (S × (In → Digest)) :=
    fun (s, D) => (RandomOracle.complete dist (RandomOracle.ofList D)).map (s, ·)
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant (idealWith h) (eagerWith h)
    relate (fun _ => True) (by simp) (fun q ⟨s, D⟩ _ => by
      cases q with
      | inl x =>
        have hcomp := congrArg (PMF.map fun (d, f) => (d, (s, f)))
          (RandomOracle.answer_complete dist (RandomOracle.ofList D) x)
        simp only [Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp,
          Function.comp_def, ← RandomOracle.memoize_map_ofList dist x D, PMF.bind_map] at hcomp
        simp only [idealWith, eagerWith, relate, PMF.bind_map, PMF.map_comp, Function.comp_def]
        exact hcomp
      | inr pq =>
        simp only [idealWith, eagerWith, relate, PMF.bind_map, PMF.map_comp, Function.comp_def]
        pmf_swap) prog (s₀, []) trivial
  simp only [relate, RandomOracle.ofList_nil, RandomOracle.complete_empty, dist,
    Probability.PMF.pi_uniformOfFintype, PMF.bind_map, Function.comp_def] at hsim
  rw [hsim]
  congr 1 with f : 1
  rw [ProbOracleComp.runWith_simulate_eta]
  exact ProbOracleComp.runWith_map_fst_of_invariant (eagerWith h)
    (fun q s => ProbOracleComp.runWith h (evalConst f q) s) Prod.fst (fun st => st.2 = f)
    (fun q ⟨s, g⟩ hg a st' hm => by
      subst hg
      cases q with
      | inl x =>
        supp_cases hm [eagerWith]
        rfl
      | inr pq =>
        supp_cases hm [eagerWith]
        rfl)
    (fun q ⟨s, g⟩ hg => by
      subst hg
      cases q with
      | inl x => simp [eagerWith, evalConst, ProbOracleComp.runWith_pure, PMF.pure_map]
      | inr pq =>
        simp only [eagerWith, evalConst, ProbOracleComp.runWith_query, PMF.map_comp,
          Function.comp_def]
        exact PMF.map_id _)
    prog (s₀, f) rfl

private noncomputable def realForgetful (stateEquiv : State ≃ Digest × Tail)
    (encode : Key → In → State) (k : Key) :
    (q : In ⊕ PermQuery State) → StateT (Cache State) PMF (PermPrfOracleSpec In Digest State q)
  | .inl x => fun cache =>
      (forgetfulAnswer (.forward (encode k x)) cache).map fun (y, c') => ((stateEquiv y).1, c')
  | .inr pq => forgetfulAnswer pq

private noncomputable def idealSplit [DecidableEq In] (stateEquiv : State ≃ Digest × Tail) :
    (q : In ⊕ PermQuery State) →
      StateT (Cache State × List (In × State)) PMF (PermPrfOracleSpec In Digest State q)
  | .inl x => fun (P, T) =>
      (Cslib.memoize (fun _ => PMF.uniformOfFintype State) x T).map fun (y, T') =>
        ((stateEquiv y).1, (P, T'))
  | .inr pq => fun (P, T) => (forgetfulAnswer pq P).map fun (a, P') => (a, (P', T))

private noncomputable def attachTails [Fintype Tail] [Nonempty Tail]
    (stateEquiv : State ≃ Digest × Tail) : List (In × Digest) → PMF (List (In × State))
  | [] => PMF.pure []
  | (x, d) :: rest =>
      (PMF.uniformOfFintype Tail).bind fun t =>
        (attachTails stateEquiv rest).map fun T => (x, stateEquiv.symm (d, t)) :: T

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private lemma attachTails_lookup [DecidableEq In] [Fintype Tail] [Nonempty Tail]
    (stateEquiv : State ≃ Digest × Tail) {D : List (In × Digest)} {T : List (In × State)}
    (hT : T ∈ (attachTails stateEquiv D).support) (x : In) :
    (T.lookup x).map (fun y => (stateEquiv y).1) = D.lookup x := by
  induction D generalizing T with
  | nil =>
    supp_cases hT [attachTails]
    rfl
  | cons hd rest ih =>
    rcases hd with ⟨x₀, d₀⟩
    supp_cases hT [attachTails] with ⟨t, T', hT', rfl⟩
    by_cases hx : x = x₀
    · subst hx
      simp only [List.lookup_cons_self, Option.map_some, Equiv.apply_symm_apply]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hx, ih hT']

private theorem idealWith_attachTails_eq_idealSplit [DecidableEq In]
    [Fintype Digest] [Nonempty Digest] [Fintype Tail] [Nonempty Tail]
    (stateEquiv : State ≃ Digest × Tail) {α : Type}
    (prog : ProbOracleComp (PermPrfOracleSpec In Digest State) α) :
    (ProbOracleComp.runWith (idealWith forgetfulAnswer) prog ([], [])).bind
        (fun (a, P, D) => (attachTails stateEquiv D).map fun T => (a, (P, T))) =
      ProbOracleComp.runWith (idealSplit stateEquiv) prog ([], []) := by
  let relate : Cache State × List (In × Digest) → PMF (Cache State × List (In × State)) :=
    fun (P, D) => (attachTails stateEquiv D).map (P, ·)
  have hsim := ProbOracleComp.runWith_simulation (idealWith forgetfulAnswer)
    (idealSplit stateEquiv) relate (fun q ⟨P, D⟩ => by
      cases q with
      | inr pq =>
        simp only [idealWith, idealSplit, relate, PMF.bind_map, PMF.map_comp, Function.comp_def]
        pmf_swap
      | inl x =>
        cases hl : D.lookup x with
        | some d =>
          simp only [idealWith, relate, Cslib.memoize_of_some _ _ _ _ hl,
            Probability.PMF.monad_pure_eq_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map,
            PMF.map_comp, Function.comp_def]
          symm
          refine (Probability.PMF.bind_congr_on_support _ _
            (fun T => PMF.pure (d, (P, T))) fun T hT => ?_).trans rfl
          have hlk := attachTails_lookup stateEquiv hT x
          rw [hl, Option.map_eq_some_iff] at hlk
          obtain ⟨y, hy, rfl⟩ := hlk
          simp only [idealSplit, Cslib.memoize_of_some _ _ _ _ hy,
            Probability.PMF.monad_pure_eq_pure, PMF.pure_map]
        | none =>
          simp only [idealWith, relate, Cslib.memoize_of_none _ _ _ hl, pmf_norm, attachTails]
          trans ((attachTails stateEquiv D).bind fun T =>
            (PMF.uniformOfFintype State).map fun y => ((stateEquiv y).1, (P, (x, y) :: T)))
          · pmf_swap with T
            relabel_uniform stateEquiv.symm
            simp only [Function.comp_def, Equiv.apply_symm_apply]
          · refine Probability.PMF.bind_congr_on_support _ _ _ fun T hT => ?_
            have hlk := attachTails_lookup stateEquiv hT x
            rw [hl, Option.map_eq_none_iff] at hlk
            simp only [idealSplit, Cslib.memoize_of_none _ _ _ hlk, pmf_norm]
            rfl)
    prog ([], [])
  simpa only [relate, attachTails, PMF.pure_map, PMF.pure_bind, PMF.map_comp,
    Function.comp_def] using hsim

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private lemma attachTails_badOut_le [Fintype Tail] [Nonempty Tail]
    (stateEquiv : State ≃ Digest × Tail) (P : Cache State) :
    ∀ D : List (In × Digest),
      (attachTails stateEquiv D).toOuterMeasure {T | ∃ e ∈ P, ∃ p ∈ T, e.2 = p.2} ≤
        ((D.length * P.length : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹
  | [] => by
    simp only [attachTails, List.length_nil, zero_mul, Nat.cast_zero, PMF.toOuterMeasure_pure_apply]
    simp
  | (x, d) :: rest => by
    simp only [attachTails, List.length_cons]
    have hhead : (PMF.uniformOfFintype Tail).toOuterMeasure
        {t : Tail | ∃ e ∈ P, e.2 = stateEquiv.symm (d, t)} ≤
        (P.length : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹ := by
      let targets : List Tail := P.map fun e => (stateEquiv e.2).2
      have hsub : {t : Tail | ∃ e ∈ P, e.2 = stateEquiv.symm (d, t)} ⊆ {t | t ∈ targets} := by
        rintro t ⟨e, he, heq⟩
        exact List.mem_map.mpr ⟨e, he, by rw [heq, Equiv.apply_symm_apply]⟩
      refine (MeasureTheory.measure_mono hsub).trans ?_
      simpa only [targets, List.length_map, one_div] using
        Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
      {t : Tail | ∃ e ∈ P, e.2 = stateEquiv.symm (d, t)} _
      (((rest.length * P.length : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹)
      fun t _ hnt => ?_).trans ?_
    · rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono ?_).trans (attachTails_badOut_le stateEquiv P rest)
      rintro T ⟨e, he, p, hp, heq⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (hnt ⟨e, he, heq⟩).elim
      · exact ⟨e, he, p, hp', heq⟩
    · refine (add_le_add hhead le_rfl).trans_eq ?_
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      ring

private def BadPair (encode : Key → In → State) (k : Key)
    (st : Cache State × List (In × State)) : Prop :=
  (∃ e ∈ st.1, ∃ x : In, e.1 = encode k x) ∨ (∃ e ∈ st.1, ∃ p ∈ st.2, e.2 = p.2)

private def GoodRel [DecidableEq In] (encode : Key → In → State) (k : Key)
    (C P : Cache State) (T : List (In × State)) : Prop :=
  ¬ BadPair encode k (P, T) ∧
  (∀ x, C.lookup (encode k x) = T.lookup x) ∧
  (∀ s, (∀ x, s ≠ encode k x) → C.lookup s = P.lookup s) ∧
  (∀ y, (∀ p ∈ T, p.2 ≠ y) → invLookup C y = invLookup P y)

private def QueryHitsBad (encode : Key → In → State) (k : Key) (T : List (In × State)) :
    PermQuery State → Prop
  | .forward s => ∃ x : In, s = encode k x
  | .inverse y => ∃ p ∈ T, p.2 = y

omit [Fintype State] [Nonempty State] in
private lemma GoodRel.cons_eval [DecidableEq In] {encode : Key → In → State}
    (hencode : Function.Injective2 encode) {k : Key} {C P : Cache State} {T : List (In × State)}
    (hG : GoodRel encode k C P T) {x : In} {y : State}
    (hb : ¬ BadPair encode k (P, (x, y) :: T)) :
    GoodRel encode k ((encode k x, y) :: C) P ((x, y) :: T) := by
  obtain ⟨_, hencC, hneC, hinvC⟩ := hG
  refine ⟨hb, fun x' => ?_, fun s hs => ?_, fun y' hy' => ?_⟩
  · by_cases hxx : x' = x
    · subst hxx
      simp only [List.lookup_cons_self]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hxx,
        beq_eq_false_iff_ne.mpr fun h => hxx (hencode.right k h), hencC x']
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr (hs x), hneC s hs]
  · simp only [invLookup_cons, beq_eq_false_iff_ne.mpr (hy' (x, y) List.mem_cons_self).symm,
      hinvC y' fun p hp => hy' p (List.mem_cons_of_mem _ hp)]

omit [Fintype State] [Nonempty State] in
private lemma GoodRel.queryHitsBad_spec [DecidableEq In] {encode : Key → In → State} {k : Key}
    {C P : Cache State} {T : List (In × State)} (hG : GoodRel encode k C P T) {pq : PermQuery State}
    (hhit : QueryHitsBad encode k T pq) :
    cachedAnswer P pq = none ∧
      ∀ a, BadPair encode k (PermQuery.toCacheEntry ⟨pq, a⟩ :: P, T) := by
  cases pq with
  | forward s =>
    obtain ⟨x, rfl⟩ := hhit
    exact ⟨lookup_eq_none_iff.mpr fun e he heq => hG.1 (Or.inl ⟨e, he, x, heq⟩),
      fun a => Or.inl ⟨(encode k x, a), List.mem_cons_self, x, rfl⟩⟩
  | inverse y =>
    obtain ⟨p, hp, rfl⟩ := hhit
    exact ⟨invLookup_eq_none_iff.mpr fun e he heq => hG.1 (Or.inr ⟨e, he, p, hp, heq⟩),
      fun a => Or.inr ⟨(a, p.2), List.mem_cons_self, p, hp, rfl⟩⟩

omit [Fintype State] [Nonempty State] in
private lemma GoodRel.cachedAnswer_eq [DecidableEq In] {encode : Key → In → State} {k : Key}
    {C P : Cache State} {T : List (In × State)} (hG : GoodRel encode k C P T) {pq : PermQuery State}
    (hnhit : ¬ QueryHitsBad encode k T pq) :
    cachedAnswer C pq = cachedAnswer P pq := by
  cases pq with
  | forward s => exact hG.2.2.1 s fun x hx => hnhit ⟨x, hx⟩
  | inverse y => exact hG.2.2.2 y fun p hp hpy => hnhit ⟨p, hp, hpy⟩

omit [Fintype State] [Nonempty State] in
private lemma GoodRel.cons_perm [DecidableEq In] {encode : Key → In → State} {k : Key}
    {C P : Cache State} {T : List (In × State)} (hG : GoodRel encode k C P T) {e : State × State}
    (hb : ¬ BadPair encode k (e :: P, T)) :
    GoodRel encode k (e :: C) (e :: P) T := by
  rcases e with ⟨e1, e2⟩
  obtain ⟨_, hencC, hneC, hinvC⟩ := hG
  refine ⟨hb, fun x => ?_, fun s hs => ?_, fun y hy => ?_⟩
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr fun h =>
      hb (Or.inl ⟨(e1, e2), List.mem_cons_self, x, h.symm⟩), hencC x]
  · simp only [List.lookup_cons]
    cases s == e1 <;> [exact hneC s hs; rfl]
  · simp only [invLookup_cons]
    cases y == e2 <;> [exact hinvC y hy; rfl]

private theorem closeTo_realForgetful_idealSplit [DecidableEq In]
    (stateEquiv : State ≃ Digest × Tail)
    {encode : Key → In → State} (hencode : Function.Injective2 encode) (k : Key) {α : Type}
    (prog : ProbOracleComp (PermPrfOracleSpec In Digest State) α) :
    ∀ (C P : Cache State) (T : List (In × State)), GoodRel encode k C P T →
      Probability.CloseTo
        ((ProbOracleComp.runWith (realForgetful stateEquiv encode k) prog C).map Prod.fst)
        ((ProbOracleComp.runWith (idealSplit stateEquiv) prog (P, T)).map Prod.fst)
        ((ProbOracleComp.runWith (idealSplit stateEquiv) prog (P, T)).toOuterMeasure
          {z | BadPair encode k z.2}) := by
  open Game.PRHL in
  intro C P T hG
  refine (approxCoupled_eq_iff_closeTo.mp (approxCoupled_map_of_up_to_bad Prod.fst Prod.fst
    (fun z => BadPair encode k z.2) ?_)).symm
  refine rhl_conseq (rhl_symm (rhl_runWith_until
    (fun c st => GoodRel encode k c st.1 st.2) (fun _ st => BadPair encode k st)
    ?_ (fun _ _ _ h _ _ => h) ?_ prog (Or.inl hG))) ?_
  · rintro (x | pq) C ⟨P, T⟩ hG
    · cases hl : T.lookup x with
      | some y =>
        simp only [realForgetful, idealSplit,
          forgetfulAnswer_forward_of_some ((hG.2.1 x).trans hl),
          Cslib.memoize_of_some _ _ _ _ hl, pmf_norm]
        exact rhl_pure (Or.inl ⟨rfl, hG⟩)
      | none =>
        simp only [realForgetful, idealSplit,
          forgetfulAnswer_forward_of_none ((hG.2.1 x).trans hl),
          Cslib.memoize_of_none _ _ _ hl, pmf_norm]
        refine rhl_bind_same (PMF.uniformOfFintype State) fun y _ => rhl_pure ?_
        exact (em (BadPair encode k (P, (x, y) :: T))).symm.imp
          (fun hb => ⟨rfl, hG.cons_eval hencode hb⟩) id
    · by_cases hhit : QueryHitsBad encode k T pq
      · obtain ⟨hnone, hbad⟩ := hG.queryHitsBad_spec hhit
        simp only [idealSplit, forgetfulAnswer_of_cachedAnswer_eq_none hnone, pmf_norm]
        refine rhl_prod fun _ _ _ hz => Or.inr ?_
        supp_cases hz with ⟨a, _, rfl⟩
        exact hbad a
      · have hCeq := hG.cachedAnswer_eq hhit
        cases hca : cachedAnswer P pq with
        | some a =>
          simp only [realForgetful, idealSplit,
            forgetfulAnswer_of_cachedAnswer_eq_some (hCeq.trans hca),
            forgetfulAnswer_of_cachedAnswer_eq_some hca, pmf_norm]
          exact rhl_pure (Or.inl ⟨rfl, hG⟩)
        | none =>
          simp only [realForgetful, idealSplit,
            forgetfulAnswer_of_cachedAnswer_eq_none (hCeq.trans hca),
            forgetfulAnswer_of_cachedAnswer_eq_none hca, pmf_norm]
          refine rhl_bind_same (PMF.uniformOfFintype State) fun a _ => rhl_pure ?_
          exact (em (BadPair encode k (PermQuery.toCacheEntry ⟨pq, a⟩ :: P, T))).symm.imp
            (fun hb => ⟨rfl, hG.cons_perm hb⟩) id
  · rintro (x | pq) _ ⟨P, T⟩ hP ⟨_, st1⟩ h
    · supp_cases h [idealSplit] with ⟨⟨y, T'⟩, hm, _, rfl⟩
      rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hm with ⟨_, hT'⟩ | ⟨_, _, hT'⟩
      · exact (show T' = T from hT') ▸ hP
      · exact (show T' = (x, y) :: T from hT') ▸
          hP.imp id fun ⟨e, he, p, hp, heq⟩ => ⟨e, he, p, List.mem_cons_of_mem _ hp, heq⟩
    · supp_cases h [idealSplit] with ⟨⟨a', P'⟩, hfa, _, rfl⟩
      rcases mem_support_forgetfulAnswer hfa with ⟨_, hP'⟩ | ⟨_, hP'⟩
      · exact (show P' = P from hP') ▸ hP
      · exact (show P' = _ :: P from hP') ▸
          hP.imp (fun ⟨e, he, r⟩ => ⟨e, List.mem_cons_of_mem _ he, r⟩)
            (fun ⟨e, he, r⟩ => ⟨e, List.mem_cons_of_mem _ he, r⟩)
  · rintro _ _ (⟨heq, _⟩ | hb) hnb
    · exact heq.symm
    · exact (hnb hb).elim

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private lemma keyHit_prob_le [Fintype Key] [Nonempty Key]
    {encode : Key → In → State} (hencode : Function.Injective2 encode) (P : Cache State) :
    (PMF.uniformOfFintype Key).toOuterMeasure {k | ∃ e ∈ P, ∃ x : In, e.1 = encode k x} ≤
      (P.length : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  classical
  have hsub : {k : Key | ∃ e ∈ P, ∃ x : In, e.1 = encode k x} ⊆
      ⋃ e ∈ P.toFinset, {k : Key | ∃ x : In, e.1 = encode k x} := fun k ⟨e, he, hx⟩ =>
    Set.mem_biUnion (List.mem_toFinset.mpr he) hx
  calc (PMF.uniformOfFintype Key).toOuterMeasure {k | ∃ e ∈ P, ∃ x : In, e.1 = encode k x}
      ≤ ∑ e ∈ P.toFinset,
          (PMF.uniformOfFintype Key).toOuterMeasure {k : Key | ∃ x : In, e.1 = encode k x} :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    _ ≤ ∑ _e ∈ P.toFinset, (Fintype.card Key : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun _ _ =>
          Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton
            fun _ ⟨_, h₁⟩ _ ⟨_, h₂⟩ => (hencode (h₁.symm.trans h₂)).1
    _ = (P.toFinset.card : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.length : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast List.toFinset_card_le P

private lemma idealWith_cache_lengths_le [DecidableEq In] [Fintype Digest] [Nonempty Digest]
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) {Q_eval Q_perm : ℕ}
    (hEval : IsCostBounded (Sum.elim (fun _ => 0) (permPrfEvalCost In State)) A Q_eval)
    (hPerm : IsCostBounded (Sum.elim (fun _ => 0) (permPrfPermCost In State)) A Q_perm)
    {z : Bool × Cache State × List (In × Digest)}
    (hm : z ∈ (ProbOracleComp.runWith (idealWith forgetfulAnswer) A ([], [])).support) :
    z.2.1.length ≤ Q_perm ∧ z.2.2.length ≤ Q_eval := by
  rcases z with ⟨a, st⟩
  refine ⟨?_, ?_⟩
  · simpa using ProbOracleComp.IsCostBounded.measure_runWith_le hPerm (idealWith forgetfulAnswer)
      (fun s => s.1.length) (fun
        | .inl _, ⟨_, _⟩, _, _, hs => by
          supp_cases hs [idealWith]
          simp [permPrfPermCost]
        | .inr _, ⟨_, _⟩, _, _, hs => by
          supp_cases hs [idealWith] with ⟨⟨_, _⟩, hfa, _, rfl⟩
          rcases mem_support_forgetfulAnswer hfa with ⟨_, hc⟩ | ⟨_, hc⟩
          · dsimp only at hc
            rw [hc]
            simp [permPrfPermCost]
          · dsimp only at hc
            rw [hc]
            simp [permPrfPermCost]) hm
  · simpa using ProbOracleComp.IsCostBounded.measure_runWith_le hEval (idealWith forgetfulAnswer)
      (fun s => s.2.length) (fun
        | .inl _, ⟨_, _⟩, _, _, hs => by
          supp_cases hs [idealWith] with ⟨⟨_, _⟩, hmem, _, rfl⟩
          exact RandomOracle.length_le_of_mem_support_memoize _ _ _ hmem
        | .inr _, ⟨_, _⟩, _, _, hs => by
          supp_cases hs [idealWith]
          simp [permPrfEvalCost]) hm

private theorem idealSplit_bad_avg_le [Fintype Key] [Nonempty Key] [DecidableEq In]
    [Finite Digest] [Nonempty Digest] [Fintype Tail] [Nonempty Tail]
    (stateEquiv : State ≃ Digest × Tail)
    {encode : Key → In → State} (hencode : Function.Injective2 encode)
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) {Q_eval Q_perm : ℕ}
    (hEval : IsCostBounded (Sum.elim (fun _ => 0) (permPrfEvalCost In State)) A Q_eval)
    (hPerm : IsCostBounded (Sum.elim (fun _ => 0) (permPrfPermCost In State)) A Q_perm) :
    ∑' k : Key, (PMF.uniformOfFintype Key) k *
        (ProbOracleComp.runWith (idealSplit stateEquiv) A ([], [])).toOuterMeasure
          {z | BadPair encode k z.2} ≤
      (Q_perm : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
      ((Q_eval * Q_perm : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹ := by
  let : Fintype Digest := Fintype.ofFinite Digest
  set R := ProbOracleComp.runWith (idealWith forgetfulAnswer) A ([], [])
  have hswap : ((PMF.uniformOfFintype Key).bind fun k =>
      (ProbOracleComp.runWith (idealSplit stateEquiv) A ([], [])).map fun z => (k, z.2)) =
    R.bind fun z => (PMF.uniformOfFintype Key).bind fun k =>
      (attachTails stateEquiv z.2.2).map fun T => (k, z.2.1, T) := by
    rw [← idealWith_attachTails_eq_idealSplit stateEquiv A]
    pmf_swap
  rw [show (∑' k : Key, (PMF.uniformOfFintype Key) k *
        (ProbOracleComp.runWith (idealSplit stateEquiv) A ([], [])).toOuterMeasure
          {z | BadPair encode k z.2}) =
      (R.bind fun z => (PMF.uniformOfFintype Key).bind fun k =>
        (attachTails stateEquiv z.2.2).map fun T => (k, z.2.1, T)).toOuterMeasure
          {u | BadPair encode u.1 u.2} by
    rw [← hswap, PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply]
    rfl]
  refine (Probability.PMF.toOuterMeasure_bind_le_add R _ ∅ _ _ fun ⟨a, P, D⟩ hmem _ => ?_).trans
    (by rw [MeasureTheory.measure_empty, zero_add])
  obtain ⟨hlenP, hlenD⟩ := idealWith_cache_lengths_le A hEval hPerm hmem
  rw [show ((PMF.uniformOfFintype Key).bind fun k =>
      (attachTails stateEquiv D).map fun T => (k, P, T)) =
    ((PMF.uniformOfFintype Key).bind fun k =>
      (attachTails stateEquiv D).map (k, ·)).map fun u => (u.1, P, u.2) by simp only [pmf_norm],
    PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_union_le
    (Prod.fst ⁻¹' {k : Key | ∃ e ∈ P, ∃ x : In, e.1 = encode k x})
    (Prod.snd ⁻¹' {T : List (In × State) | ∃ e ∈ P, ∃ p ∈ T, e.2 = p.2})).trans
    (add_le_add ?_ ?_)
  · rw [← PMF.toOuterMeasure_map_apply, show (((PMF.uniformOfFintype Key).bind fun k =>
      (attachTails stateEquiv D).map (k, ·)).map Prod.fst) = PMF.uniformOfFintype Key by pmf_swap]
    refine (keyHit_prob_le hencode P).trans ?_
    gcongr
  · rw [← PMF.toOuterMeasure_map_apply, show (((PMF.uniformOfFintype Key).bind fun k =>
      (attachTails stateEquiv D).map (k, ·)).map Prod.snd) = attachTails stateEquiv D by pmf_swap]
    refine (attachTails_badOut_le stateEquiv P D).trans ?_
    gcongr

private theorem closeTo_permPrfRealGame_realForgetful [Fintype Key] [Nonempty Key]
    (stateEquiv : State ≃ Digest × Tail) (encode : Key → In → State)
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) {Q_eval Q_perm : ℕ}
    (hEval : IsCostBounded (Sum.elim (fun _ => 0) (permPrfEvalCost In State)) A Q_eval)
    (hPerm : IsCostBounded (Sum.elim (fun _ => 0) (permPrfPermCost In State)) A Q_perm) :
    Probability.CloseTo (permPrfRealGame stateEquiv encode A)
      ((PMF.uniformOfFintype Key).bind fun k =>
        (ProbOracleComp.runWith (realForgetful stateEquiv encode k) A []).map Prod.fst)
      (((Q_eval + Q_perm).choose 2 : ℝ≥0∞) * (Fintype.card State : ℝ≥0∞)⁻¹) := by
  have hTot : ProbOracleComp.IsQueryBounded A (Q_eval + Q_perm) :=
    (hEval.add hPerm).of_le fun
      | .inl _ => le_rfl
      | .inr (.inl _) => le_rfl
      | .inr (.inr _) => le_rfl
  rw [show permPrfRealGame stateEquiv encode A = (PMF.uniformOfFintype Key).bind fun k =>
    (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π => OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle (OracleComp.sumHandler
        (fun x => PMF.pure (stateEquiv (π (encode k x))).1)
        (fun q => PMF.pure (evalPerm π q)))) A from by unfold permPrfRealGame; pmf_swap]
  refine Probability.CloseTo.bind_right (PMF.uniformOfFintype Key) fun k _ => ?_
  let hdl : (q : In ⊕ PermQuery State) →
      ProbOracleComp (PermOracleSpec State) (PermPrfOracleSpec In Digest State q)
    | .inl x => (fun y => (stateEquiv y).1) <$> ProbOracleComp.query (.forward (encode k x))
    | .inr pq => ProbOracleComp.query pq
  have hsimQ : (ProbOracleComp.simulate hdl A).IsQueryBounded (Q_eval + Q_perm) :=
    ProbOracleComp.IsQueryBounded.simulate (fun
      | .inl x => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query (PermQuery.forward (encode k x)))
      | .inr pq => ProbOracleComp.IsQueryBounded.query pq) hTot
  convert closeTo_uniformPerm_forgetful (ProbOracleComp.simulate hdl A) hsimQ using 1
  · congr 1 with π : 1
    rw [ProbOracleComp.interpret_simulate]
    congr 1
    funext q
    rcases q with _ | x | pq <;>
      simp [hdl, OracleComp.interpret_map, evalPerm_forward, PMF.pure_map]
  · rw [ProbOracleComp.runWith_simulate_eta]
    congr 2
    funext q c
    cases q with
    | inl x =>
      simp only [hdl, realForgetful, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rfl
    | inr pq => simp [hdl, realForgetful, ProbOracleComp.runWith_query]

omit [Nonempty State] in
private theorem permPrfIdealGame_eq_bind_uniform [Fintype In] [DecidableEq In]
    [Fintype Digest] [Nonempty Digest]
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) :
    permPrfIdealGame A = (PMF.uniformOfFintype (In → Digest)).bind fun f =>
      (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q => PMF.pure (evalPerm π q))) (ProbOracleComp.simulate (evalConst f) A) := by
  have hstep (π : Equiv.Perm State) :
      (ProbOracleComp.runWith (OracleComp.sumHandler
        (Cslib.memoize fun _ : In => PMF.uniformOfFintype Digest)
        (fun q => StateT.lift (PMF.pure (evalPerm π q)))) A []).map Prod.fst =
      (PMF.uniformOfFintype (In → Digest)).bind fun f =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q => PMF.pure (evalPerm π q))) (ProbOracleComp.simulate (evalConst f) A) := by
    let hπ : (q : PermQuery State) → StateT PUnit PMF State :=
      fun q _ => PMF.pure (evalPerm π q, ())
    have hm := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state (idealWith hπ)
      (OracleComp.sumHandler (Cslib.memoize fun _ : In => PMF.uniformOfFintype Digest)
        (fun q => StateT.lift (PMF.pure (evalPerm π q)))) Prod.snd
      (fun
        | .inl _, ⟨_, _⟩ => by simp [idealWith, pmf_norm, PMF.map_id']
        | .inr _, ⟨_, _⟩ => by simp [idealWith, hπ, StateT.lift, pmf_norm]) A ((), []))
    rw [show (ProbOracleComp.runWith _ A []).map Prod.fst =
        (ProbOracleComp.runWith (idealWith hπ) A ((), [])).map Prod.fst by
      simpa only [pmf_norm] using hm.symm, runWith_idealWith_eq_bind_uniform hπ A ()]
    congr 1 with f : 1
    simpa only [hπ, pmf_norm, PMF.map_id', OracleComp.evalWith_eq_interpret] using
      congrArg (PMF.map Prod.fst)
        (ProbOracleComp.runWith_readOnly (fun q (_ : PUnit) => PMF.pure (evalPerm π q))
          (ProbOracleComp.simulate (evalConst f) A) ())
  unfold permPrfIdealGame
  simp only [Probability.PMF.monad_bind_eq_bind, hstep]
  pmf_swap

private theorem closeTo_idealForgetful_permPrfIdealGame [Finite In] [DecidableEq In]
    [Fintype Digest] [Nonempty Digest]
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool) {Q_perm : ℕ}
    (hPerm : IsCostBounded (Sum.elim (fun _ => 0) (permPrfPermCost In State)) A Q_perm) :
    Probability.CloseTo
      ((ProbOracleComp.runWith (idealWith forgetfulAnswer) A ([], [])).map Prod.fst)
      (permPrfIdealGame A)
      ((Q_perm.choose 2 : ℝ≥0∞) * (Fintype.card State : ℝ≥0∞)⁻¹) := by
  let : Fintype In := Fintype.ofFinite In
  rw [runWith_idealWith_eq_bind_uniform forgetfulAnswer A [], permPrfIdealGame_eq_bind_uniform A]
  refine Probability.CloseTo.bind_right (PMF.uniformOfFintype (In → Digest)) fun f _ => ?_
  have hsimQ : (ProbOracleComp.simulate (evalConst f) A).IsQueryBounded Q_perm :=
    ProbOracleComp.isCostBounded_simulate (cost := permPrfPermCost In State) (cost' := fun _ => 1)
      (fun
        | .inl x => .pure (f x) 0
        | .inr pq => ProbOracleComp.IsQueryBounded.query pq) hPerm
  exact (closeTo_uniformPerm_forgetful (ProbOracleComp.simulate (evalConst f) A) hsimQ).symm

end PermPrfHelpers

/-- Single-key bidirectional ideal-permutation keyed-PRF bound: for any output decomposition
`stateEquiv : State ≃ Digest × Tail` and jointly injective encoding `encode : Key → In → State`,
any adaptive distinguisher making at most `Q_eval` evaluation queries and `Q_perm` bidirectional
`(π, π⁻¹)` queries distinguishes `x ↦ (stateEquiv (π (encode k x))).1` (for uniform `k : Key`)
from an independent lazy uniform random function `In → Digest` with advantage at most
`((Q_eval + Q_perm).choose 2 + Q_perm.choose 2) * |State|⁻¹ + Q_perm * |Key|⁻¹ +
(Q_eval * Q_perm) * |Tail|⁻¹`. The `[Nonempty State]` hypothesis ensures `|State|` and `|Tail|` are
positive (avoiding `0⁻¹ = 0` in `ℝ≥0`). -/
theorem permPrf_advantage_le [Fintype Key] [Nonempty Key] [DecidableEq In]
    [Fintype Digest] [Nonempty Digest] [Fintype Tail]
    [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail)
    {encode : Key → In → State} (hencode : Function.Injective2 encode)
    (A : ProbOracleComp (PermPrfOracleSpec In Digest State) Bool)
    {Q_eval Q_perm : ℕ}
    (hEval : IsCostBounded (Sum.elim (fun _ => 0) (permPrfEvalCost In State)) A Q_eval)
    (hPerm : IsCostBounded (Sum.elim (fun _ => 0) (permPrfPermCost In State)) A Q_perm) :
    Game.advantage (permPrfRealGame stateEquiv encode A) (permPrfIdealGame A) ≤
      (((Q_eval + Q_perm).choose 2 + Q_perm.choose 2 : ℕ) : ℝ≥0) * (Fintype.card State : ℝ≥0)⁻¹ +
      (Q_perm : ℝ≥0) * (Fintype.card Key : ℝ≥0)⁻¹ +
      ((Q_eval * Q_perm : ℕ) : ℝ≥0) * (Fintype.card Tail : ℝ≥0)⁻¹ := by
  have : Nonempty Tail := ⟨(stateEquiv (Classical.arbitrary State)).2⟩
  have : Finite In := Finite.of_injective (encode (Classical.arbitrary Key)) (hencode.right _)
  let G₁ : Game := (PMF.uniformOfFintype Key).bind fun k =>
    (ProbOracleComp.runWith (realForgetful stateEquiv encode k) A []).map Prod.fst
  let G₂ : Game := (ProbOracleComp.runWith (idealWith forgetfulAnswer) A ([], [])).map Prod.fst
  have hhop1 := closeTo_permPrfRealGame_realForgetful stateEquiv encode A hEval hPerm
  have hhop2 : Probability.CloseTo G₁ G₂
      ((Q_perm : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
        ((Q_eval * Q_perm : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹) := by
    rw [show G₂ = (PMF.uniformOfFintype Key).bind fun _ =>
        (ProbOracleComp.runWith (idealSplit stateEquiv) A ([], [])).map Prod.fst by
      rw [PMF.bind_const, ← idealWith_attachTails_eq_idealSplit stateEquiv A]
      pmf_swap]
    refine (Probability.CloseTo.bind_right_tsum (PMF.uniformOfFintype Key) fun k _ =>
      closeTo_realForgetful_idealSplit stateEquiv hencode k A [] [] []
        ⟨(fun h => by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> nomatch h),
          fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩).mono
      (idealSplit_bad_avg_le stateEquiv hencode A hEval hPerm)
  have hhop3 := closeTo_idealForgetful_permPrfIdealGame A hPerm
  have hclose : Probability.CloseTo (permPrfRealGame stateEquiv encode A) (permPrfIdealGame A)
      (((Q_eval + Q_perm).choose 2 : ℝ≥0∞) * (Fintype.card State : ℝ≥0∞)⁻¹ +
        (((Q_perm : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
          ((Q_eval * Q_perm : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹) +
        ((Q_perm.choose 2 : ℝ≥0∞) * (Fintype.card State : ℝ≥0∞)⁻¹))) := by
    game_trans [G₁, G₂] using [hhop1, hhop2, hhop3]
  have hle : (Game.advantage (permPrfRealGame stateEquiv encode A) (permPrfIdealGame A) : ℝ≥0∞) ≤
      (((Q_eval + Q_perm).choose 2 + Q_perm.choose 2 : ℕ) : ℝ≥0∞) *
          (Fintype.card State : ℝ≥0∞)⁻¹ +
        (Q_perm : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
        ((Q_eval * Q_perm : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞)⁻¹ :=
    (Game.closeTo_iff_coe_advantage_le.mp hclose).trans_eq (by push_cast; ring)
  have hS : (Fintype.card State : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK : (Fintype.card Key : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card Tail : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_nnreal using hle

end PermPrf

/-! ### Non-vacuity and boundary witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate finite-domain `permPrf_advantage_le` witness: `Key = Fin 8`, `In = Fin 4`,
`Digest = Fin 8`, `Tail = Fin 16`, `State = Fin 8 × Fin 16` (`|State| = 128`), with a concrete
`(Q_eval = 1, Q_perm = 2)` distinguisher making both forward and inverse queries whose advantage is
bounded strictly below `1` (`≤ 52 / 128 < 1`). -/
private example :
    let encode : Fin 8 → Fin 4 → Fin 8 × Fin 16 := fun k x => (k, ⟨x.val, by omega⟩)
    let A : ProbOracleComp (PermPrfOracleSpec (Fin 4) (Fin 8) (Fin 8 × Fin 16)) Bool := do
      let d ← ProbOracleComp.query (Sum.inl (0 : Fin 4))
      let y ← ProbOracleComp.query (Sum.inr (PermQuery.forward ((0 : Fin 8), (0 : Fin 16))))
      let x ← ProbOracleComp.query (Sum.inr (PermQuery.inverse (d, y.2)))
      return decide (x.2.val = 0)
    Game.advantage (permPrfRealGame (Equiv.refl _) encode A) (permPrfIdealGame A) < 1 := by
  intro encode A
  have henc : Function.Injective2 encode := fun k₁ k₂ x₁ x₂ h => by
    have h' := Prod.mk.inj h
    exact ⟨h'.1, Fin.ext (congrArg (fun t : Fin 16 => t.val) h'.2)⟩
  have hEval : IsCostBounded (Sum.elim (fun _ => 0) (permPrfEvalCost (Fin 4) (Fin 8 × Fin 16)))
      A 1 :=
    ((ProbOracleComp.isCostBounded_query (permPrfEvalCost (Fin 4) (Fin 8 × Fin 16))
        (Sum.inl (0 : Fin 4))).bind fun d : Fin 8 =>
      (ProbOracleComp.isCostBounded_query (permPrfEvalCost (Fin 4) (Fin 8 × Fin 16))
          (Sum.inr (PermQuery.forward ((0 : Fin 8), (0 : Fin 16))))).bind
        fun y : Fin 8 × Fin 16 =>
          (ProbOracleComp.isCostBounded_query (permPrfEvalCost (Fin 4) (Fin 8 × Fin 16))
              (Sum.inr (PermQuery.inverse (d, y.2)))).bind fun _ => .pure _ 0).mono (by decide)
  have hPerm : IsCostBounded (Sum.elim (fun _ => 0) (permPrfPermCost (Fin 4) (Fin 8 × Fin 16)))
      A 2 :=
    ((ProbOracleComp.isCostBounded_query (permPrfPermCost (Fin 4) (Fin 8 × Fin 16))
        (Sum.inl (0 : Fin 4))).bind fun d : Fin 8 =>
      (ProbOracleComp.isCostBounded_query (permPrfPermCost (Fin 4) (Fin 8 × Fin 16))
          (Sum.inr (PermQuery.forward ((0 : Fin 8), (0 : Fin 16))))).bind
        fun y : Fin 8 × Fin 16 =>
          (ProbOracleComp.isCostBounded_query (permPrfPermCost (Fin 4) (Fin 8 × Fin 16))
              (Sum.inr (PermQuery.inverse (d, y.2)))).bind fun _ => .pure _ 0).mono (by decide)
  refine (permPrf_advantage_le (Equiv.refl (Fin 8 × Fin 16)) henc A hEval hPerm).trans_lt ?_
  have hcards : Fintype.card (Fin 8 × Fin 16) = 128 ∧ Fintype.card (Fin 8) = 8 ∧
      Fintype.card (Fin 16) = 16 := by simp
  rw [hcards.1, hcards.2.1, hcards.2.2]
  have hc : (1 + 2).choose 2 + (2 : ℕ).choose 2 = 4 := by decide
  rw [hc]
  norm_num

end NonVacuityWitnesses

end Cslib.Crypto.PRF
