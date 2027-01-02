/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Syntax
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Separation Witnesses and Positive Implications for Multi-Show IHAT Definitions

Formalizes separation witnesses and positive implications for the Definition 1 and Definition 2
strengthenings over Jonathan Katz's December 2026 MOLE security definitions and proofs draft (with
comments from Chris Patton; cf. [VOLEIHAT2026], [VoleMole2026], and Flamini et al.,
`eprint.iacr.org/2026/870`):

1. **Malicious-Anchor Completeness (`|P| = 1` Negative Separation, `sabotageSingleton`):**
   * Wrapping any IHAT scheme `S` with `sabotageSingleton S isBadPK` modifies `redeem` to return
     `none` whenever `P` is a singleton `[pk]` satisfying `isBadPK pk = true`.
   * Proves exact Definition 3 distribution equality
     (`advantage_def3WorldGame_sabotageSingleton_eq`): anonymity is preserved with zero loss.
   * Whenever `isBadPK` never holds on honest `keyGen` outputs, `sabotageSingleton` also preserves
     `HonestComplete`, `def2WeakGame`, and `def2StrongGame` identically.
   * Instantiates a concrete scheme `singletonSepBase` (satisfying `HonestComplete 0` and zero
     `Experiment.advantage` on `def3WorldGame` for all adversaries) whose sabotaged variant
     `sabotageSingleton singletonSepBase id` preserves `HonestComplete 0` and zero Definition 3
     `Experiment.advantage` for all adversaries yet violates `MaliciousAnchorComplete` with
     probability `1` on `P = [true]`.
2. **Malicious-Anchor Completeness (`|P| ≥ 2` Positive Implication):**
   * `maliciousAnchor_failure_le_of_anon_two_anchors` proves the exact quantitative positive
     implication when `|P| ≥ 2`: pairing a malicious `pk₁` with an honest `pk₀ ← KeyGen` inside
     `P = pk₀ :: P_rest` yields an explicit Definition 3 adversary `twoAnchorCompletenessAdv`
     bounding joint malicious-anchor redemption failure by `honest_failure` plus the Definition 3
     left-vs-right `Experiment.advantage` on `def3WorldGame`.
3. **Honest-Nullifier Hijacking Separation (`Pi_hijack`, `piHijack`):**
   * Modifies any IHAT scheme `S` by adding an alternate `Vrfy` branch (`Sum.inr`) accepting a
     hijacked honest redemption `(nf, tick, π_hon, P_hon, chal_hon, B_hon)` under any new
     `(P, ctx_iss, ctx_red, chal_2, B)` when `P` contains a key certifying `tick` for
     `(ctx_iss, nf)`.
   * Proves `piHijack` preserves Definition 1 (`HonestComplete` and `MaliciousAnchorComplete`) and
     Definition 3 (`advantage_def3WorldGame_piHijack_eq`) identically, and proves the
     deterministic combinatorial matching step (`piHijack_hasInjectiveMatch_of_matched`) showing
     that given caller-supplied matching maps and domain-separation/uniqueness hypotheses, an
     injective match `HasInjectiveMatch` exists.
   * Constructs an explicit 1-`OIssue`-query adversary `hijackAdversary` and evaluates the
     Definition 2 games directly on `hijackAdversary`: it wins strengthened Definition 2
     (`def2StrongGame`) with probability `1` while winning original Definition 2 (`def2WeakGame`)
     with probability `0`.

Word-level strict oracle-PPT efficiency certificates, word-level Definition 3 games, and exact
`PMF` law-equality theorems for all three Definition 3 adversary reductions live in the sibling
module `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.SeparationsWord`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.isSabotagedSingleton`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.sabotageSingleton`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.wrapSingletonQuery`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.wrapSingletonAnonAdv`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.singletonSepTypes`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.singletonSepBase`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.twoAnchorCompletenessAdv`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.twoAnchorFailureExp`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.HijackProof`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.piHijackTypes`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.piHijack`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.unwrapHijackQuery`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.unwrapHijackAnonAdv`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.hijackAdversary`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_def3WorldGame_sabotageSingleton_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.advantage_def3WorldGame_sabotageSingleton_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.sabotageSingleton_honestComplete`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.sabotageSingleton_def2StrongGame_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.singletonSep_counterexample`: `|P| = 1` malicious-anchor
  completeness separation.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.maliciousAnchor_failure_le_of_anon_two_anchors`:
  positive `|P| ≥ 2` implication from anonymity.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.piHijack_def1Complete`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_def3WorldGame_piHijack_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.advantage_def3WorldGame_piHijack_eq`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.piHijack_hasInjectiveMatch_of_matched`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.hijackAdversary_def2WeakGame_eq_zero`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.hijackAdversary_def2StrongGame_eq_one`: `Pi_hijack`
  honest-nullifier hijacking separation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-! ### Malicious-Anchor Completeness (Negative): `|P| = 1` Separation via `sabotageSingleton` -/

section SingletonSeparation

variable {T : MultiShowTypes}

/-- Predicate testing whether `P` is a singleton policy list `[pk]` with `isBadPK pk = true`. -/
@[expose] def isSabotagedSingleton (isBadPK : T.PK → Bool) (P : List T.PK) : Bool :=
  decide (P.length = 1) && P.all isBadPK

private lemma isSabotagedSingleton_eq_false_of_mem {isBadPK : T.PK → Bool} {P : List T.PK}
    {pk : T.PK} (hmem : pk ∈ P) (hgood : isBadPK pk = false) :
    isSabotagedSingleton isBadPK P = false := by
  unfold isSabotagedSingleton
  have hall : P.all isBadPK = false := List.all_eq_false.mpr ⟨pk, hmem, by simp [hgood]⟩
  simp [hall]

/-- `sabotageSingleton S isBadPK`: identical to `S` except `redeem` returns `none` whenever
`P = [pk]` with `isBadPK pk = true`. -/
@[expose] def sabotageSingleton (S : MultiShowScheme T) (isBadPK : T.PK → Bool) :
    MultiShowScheme T where
  validPK := S.validPK
  maxShowsCap := S.maxShowsCap
  maxAnchorsCap := S.maxAnchorsCap
  keyGen := S.keyGen
  keyGen_validPK := S.keyGen_validPK
  keySample := S.keySample
  request := S.request
  issue := S.issue
  finalize := S.finalize
  redeem e P ctxIss ctxRed chal B ctr :=
    if isSabotagedSingleton isBadPK P then pure none
    else S.redeem e P ctxIss ctxRed chal B ctr
  vrfy := S.vrfy
  nullifierFn := S.nullifierFn

/-- Single-query simulation handler mapping a Definition 3 query against `sabotageSingleton`
to a query against `S`. -/
@[expose] def wrapSingletonQuery (isBadPK : T.PK → Bool) :
    (q : Def3Query T) → ProbOracleComp (def3Reply T) (def3Reply T q)
  | .setCtxIss ctx => ProbOracleComp.query (spec := def3Reply T) (Def3Query.setCtxIss ctx)
  | .request h pk => ProbOracleComp.query (spec := def3Reply T) (Def3Query.request h pk)
  | .finalize h resp => ProbOracleComp.query (spec := def3Reply T) (Def3Query.finalize h resp)
  | .redeem h P ctxRed chal B ctr => do
    let r : Option T.Proof ← ProbOracleComp.query (Def3Query.redeem h P ctxRed chal B ctr)
    return if isSabotagedSingleton isBadPK P then none else r
  | .challenge c => do
    let r : Option (Option T.Proof × Option T.Proof) ←
      ProbOracleComp.query (Def3Query.challenge c)
    return if isSabotagedSingleton isBadPK c.policy then
      Option.map (fun _ => (none, none)) r
    else r

/-- Wrapper adversary translating any Definition 3 adversary against `sabotageSingleton S isBadPK`
into an adversary against `S` with the exact same output distribution for both `b = false` and
`b = true`. -/
@[expose] def wrapSingletonAnonAdv (isBadPK : T.PK → Bool) (A : Def3Adversary T) :
    Def3Adversary T :=
  ProbOracleComp.simulate (wrapSingletonQuery isBadPK) A

/-- Exact per-world `PMF` equality for `sabotageSingleton`: for every challenge bit `b`, the
`def3WorldGame` output distribution under `sabotageSingleton S isBadPK` equals that of
`wrapSingletonAnonAdv isBadPK A` under `S`. -/
theorem eval_def3WorldGame_sabotageSingleton_eq [DecidableEq T.PK] [DecidableEq T.Context]
    (S : MultiShowScheme T) (isBadPK : T.PK → Bool) (A : Def3Adversary T) (b : Bool) :
    ProbComp.eval (def3WorldGame (sabotageSingleton S isBadPK) A b) =
      ProbComp.eval (def3WorldGame S (wrapSingletonAnonAdv isBadPK A) b) := by
  have hStep (q : Def3Query T) (st : Def3State T) :
      ProbComp.eval ((def3Oracle (sabotageSingleton S isBadPK) b q).run st) =
        ProbOracleComp.runWith (fun q' s => ProbComp.eval ((def3Oracle S b q').run s))
          (wrapSingletonQuery isBadPK q) st := by
    have hVP : (sabotageSingleton S isBadPK).validPolicy = S.validPolicy := rfl
    have hVB : (sabotageSingleton S isBadPK).validBound = S.validBound := rfl
    cases q with
    | setCtxIss _ | request _ _ | finalize _ _ =>
      simp only [wrapSingletonQuery, runWith_norm]
      rfl
    | redeem h P ctxRed chal B ctr =>
      simp only [wrapSingletonQuery, runWith_norm, pmf_norm]
      dsimp only [StateT.run, def3Oracle]
      rw [hVB]
      split
      · cases hg : (!(S.validBound B && decide (ctr < B)) ||
            st.conflictsWithChallenge h ctxRed ctr) with
        | true =>
          simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
          cases isSabotagedSingleton isBadPK P <;> rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sabotageSingleton]
          cases hs : isSabotagedSingleton isBadPK P with
          | true => simp [Function.comp_def, PMF.bind_const]
          | false => simp
      · simp [pmf_norm]
    | challenge c =>
      simp only [wrapSingletonQuery, runWith_norm, pmf_norm]
      dsimp only [StateT.run, def3Oracle]
      rw [hVP, hVB]
      split
      · split
        · simp only [ProbComp.eval_pure, PMF.pure_bind]
          cases isSabotagedSingleton isBadPK c.policy <;> rfl
        · split
          · dsimp only [sabotageSingleton]
            cases hs : isSabotagedSingleton isBadPK c.policy with
            | true =>
              simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                PMF.pure_bind]
              cases b <;> simp [PMF.bind_const]
            | false => simp
          · simp only [ProbComp.eval_pure, PMF.pure_bind]
            cases isSabotagedSingleton isBadPK c.policy <;> rfl
      · simp [pmf_norm]
  unfold def3WorldGame wrapSingletonAnonAdv
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 2
  funext q s
  exact hStep q s

/-- **Zero-loss anonymity preservation of `sabotageSingleton`**: for every adversary `A`, the
left-vs-right `def3WorldGame` distinguishing advantage under `sabotageSingleton S isBadPK` equals
that of `wrapSingletonAnonAdv isBadPK A` under `S`. -/
theorem advantage_def3WorldGame_sabotageSingleton_eq [DecidableEq T.PK] [DecidableEq T.Context]
    (S : MultiShowScheme T) (isBadPK : T.PK → Bool) (A : Def3Adversary T) :
    Experiment.advantage (def3WorldGame (sabotageSingleton S isBadPK) A false)
        (def3WorldGame (sabotageSingleton S isBadPK) A true) =
      Experiment.advantage (def3WorldGame S (wrapSingletonAnonAdv isBadPK A) false)
        (def3WorldGame S (wrapSingletonAnonAdv isBadPK A) true) := by
  simp only [Experiment.advantage,
    eval_def3WorldGame_sabotageSingleton_eq S isBadPK A false,
    eval_def3WorldGame_sabotageSingleton_eq S isBadPK A true]

/-- If `isBadPK` never triggers on honest keys from `S.keyGen`, then `sabotageSingleton` preserves
`HonestComplete ε_honest` identically. -/
theorem sabotageSingleton_honestComplete [DecidableEq T.PK] [DecidableEq T.Nullifier]
    (S : MultiShowScheme T) (isBadPK : T.PK → Bool)
    (hGood : ∀ kp ∈ (ProbComp.eval S.keyGen).support, isBadPK kp.pk = false)
    {ε : ℝ≥0} (hH : S.HonestComplete ε) :
    (sabotageSingleton S isBadPK).HonestComplete ε := by
  intro ctxIss key Pother ctxRed chal B ctr hval hnodup hB hctr
  have hEq :
      ProbComp.eval ((sabotageSingleton S isBadPK).honestFailureExp
          ctxIss key Pother ctxRed chal B ctr) =
        ProbComp.eval (S.honestFailureExp ctxIss key Pother ctxRed chal B ctr) := by
    unfold MultiShowScheme.honestFailureExp
    simp only [ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
    have hmem : kp.pk ∈ (if kp.pk ∈ Pother then Pother else kp.pk :: Pother) := by
      split_ifs with h <;> simp [h]
    have hsab : isSabotagedSingleton isBadPK
        (if kp.pk ∈ Pother then Pother else kp.pk :: Pother) = false :=
      isSabotagedSingleton_eq_false_of_mem hmem (hGood kp hkp)
    simp only [sabotageSingleton, MultiShowScheme.validPolicy, MultiShowScheme.validBound,
      MultiShowScheme.obtainAndIssue, hsab, Bool.false_eq_true, ↓reduceIte]
    rfl
  simpa only [Experiment.succProbability, hEq] using
    hH ctxIss key Pother ctxRed chal B ctr hval hnodup hB hctr

/-- If `isBadPK` never triggers on honest keys from `S.keyGen`, then `sabotageSingleton` preserves
the full Definition 2 trace distribution (hence both `def2WeakGame` and `def2StrongGame`
identically). -/
theorem sabotageSingleton_def2StrongGame_eq [DecidableEq T.PK]
    (S : MultiShowScheme T) (isBadPK : T.PK → Bool)
    (hGood : ∀ kp ∈ (ProbComp.eval S.keyGen).support, isBadPK kp.pk = false)
    (A : Def2Adversary T) :
    ProbComp.eval (def2StrongGame (sabotageSingleton S isBadPK) A) =
      ProbComp.eval (def2StrongGame S A) ∧
    ProbComp.eval (def2WeakGame (sabotageSingleton S isBadPK) A) =
      ProbComp.eval (def2WeakGame S A) := by
  let inv : Def2State T → Prop := fun st =>
    (∀ kp ∈ st.keys, isBadPK kp.pk = false) ∧ (∀ hr ∈ st.honest, isBadPK hr.pk = false)
  have hVP : (sabotageSingleton S isBadPK).validPolicy = S.validPolicy := rfl
  have hVB : (sabotageSingleton S isBadPK).validBound = S.validBound := rfl
  have hpres :
      ∀ (q : Def2Query T) (st : Def2State T), inv st →
        ∀ r st', (r, st') ∈ (ProbComp.eval ((def2Oracle S q).run st)).support → inv st' := by
    intro q st ⟨hkeys, hhon⟩ r st' hmem
    cases q with
    | keyGen =>
      dsimp only [StateT.run, def2Oracle] at hmem
      supp_cases hmem with ⟨kp, hkp, -, rfl⟩
      refine ⟨fun k hk => ?_, hhon⟩
      rcases List.mem_append.mp hk with h | h
      · exact hkeys k h
      · exact List.mem_singleton.mp h ▸ hGood kp hkp
    | issue i ctxIss req =>
      dsimp only [StateT.run, def2Oracle] at hmem
      split at hmem <;> supp_cases hmem <;> exact ⟨hkeys, hhon⟩
    | honestIssue i ctxIss =>
      dsimp only [StateT.run, def2Oracle] at hmem
      split at hmem
      · supp_cases hmem
        exact ⟨hkeys, hhon⟩
      · rename_i kp hget
        supp_cases hmem
        refine ⟨hkeys, fun hr hhr => ?_⟩
        rcases List.mem_append.mp hhr with h | h
        · exact hhon hr h
        · exact List.mem_singleton.mp h ▸ hkeys kp (List.mem_of_getElem? hget)
    | honestRedeem h P ctxRed chal B ctr =>
      dsimp only [StateT.run, def2Oracle] at hmem
      split at hmem
      · supp_cases hmem
        exact ⟨hkeys, hhon⟩
      · rename_i hr _
        split at hmem
        · supp_cases hmem
          exact ⟨hkeys, hhon⟩
        · split at hmem
          · supp_cases hmem
            exact ⟨hkeys, hhon⟩
          · supp_cases hmem with ⟨pf?, -, hpost⟩
            cases pf? with
            | none =>
              supp_cases hpost
              exact ⟨hkeys, hhon⟩
            | some pf =>
              dsimp only at hpost
              cases hv : S.vrfy pf P hr.ctxIss ctxRed chal B <;>
                rw [hv] at hpost <;> supp_cases hpost <;> exact ⟨hkeys, hhon⟩
  have hstep :
      ∀ (q : Def2Query T) (st : Def2State T), inv st →
        (ProbComp.eval ((def2Oracle S q).run st)).map (fun p => (p.1, id p.2)) =
          ProbComp.eval ((def2Oracle (sabotageSingleton S isBadPK) q).run st) := by
    intro q st ⟨_, hhon⟩
    rw [show (fun p : def2Reply T q × Def2State T => (p.1, id p.2)) = id from rfl, PMF.map_id]
    cases q with
    | keyGen | issue _ _ _ | honestIssue _ _ => rfl
    | honestRedeem h P ctxRed chal B ctr =>
      dsimp only [StateT.run, def2Oracle]
      rw [hVP, hVB]
      split
      · rfl
      · rename_i hr hget
        split
        · rfl
        · rename_i hguard
          have hmemP : hr.pk ∈ P := by
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
              decide_eq_true_eq] at hguard
            rcases hguard with ⟨⟨⟨_, hmemP⟩, _⟩, _⟩
            exact hmemP
          have hsab := isSabotagedSingleton_eq_false_of_mem hmemP
            (hhon hr (List.mem_of_getElem? hget))
          cases hr.endorsement with
          | none => rfl
          | some e => simp [sabotageSingleton, hsab]
  have htrace := ProbOracleComp.runWith_map_state_of_invariant
    (fun q s => ProbComp.eval ((def2Oracle S q).run s))
    (fun q s => ProbComp.eval ((def2Oracle (sabotageSingleton S isBadPK) q).run s))
    id inv hpres hstep A Def2State.init ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [show (fun p : List (Def2Tuple T) × Def2State T => (p.1, id p.2)) = id from rfl,
    PMF.map_id] at htrace
  dsimp only [StateT.run, id_eq] at htrace
  have hAccS : def2AcceptStrong (sabotageSingleton S isBadPK) = def2AcceptStrong S := rfl
  have hAccW : def2AcceptWeak (sabotageSingleton S isBadPK) = def2AcceptWeak S := rfl
  refine ⟨?_, ?_⟩ <;>
    simp only [def2StrongGame, def2WeakGame, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, ← htrace, hAccS, hAccW]

/-- Concrete carrier bundle for the `|P| = 1` separation witness (`PK = Bool`: `false` is the
honest key, `true` is an adversarially chosen valid key). -/
abbrev singletonSepTypes : MultiShowTypes where
  PK := Bool
  SK := Unit
  Key := Unit
  Context := Unit
  Challenge := Unit
  Nullifier := Unit
  State := Unit
  Req := Unit
  Resp := Unit
  Endorsement := Unit
  Proof := Unit

/-- Trivial complete, perfectly anonymous base scheme over `singletonSepTypes` (`keyGen` outputs
`pk = false`, while both `false` and `true` are valid keys). -/
@[expose] def singletonSepBase : MultiShowScheme singletonSepTypes where
  validPK _ := true
  keyGen := pure ⟨false, ()⟩
  keyGen_validPK _ _ := rfl
  keySample := pure ()
  request _ _ _ := pure ((), ())
  issue _ _ _ := pure (some ())
  finalize _ _ := some ()
  redeem _ P _ _ _ B ctr :=
    if validPolicyList (fun _ => true) none P && decide (1 ≤ B) && decide (ctr < B) then
      pure (some ())
    else pure none
  vrfy _ P _ _ _ B :=
    if validPolicyList (fun _ => true) none P && decide (1 ≤ B) then some () else none
  nullifierFn _ _ _ := ()

/-- **Concrete `|P| = 1` separation witness**: `sabotageSingleton singletonSepBase id` satisfies
exact honest completeness (`HonestComplete 0`) and perfect Definition 3 anonymity (zero
`Experiment.advantage` on `def3WorldGame` for every adversary `A`), yet fails malicious-anchor
redemption completeness with probability `1` on the singleton policy list `P = [true]`. -/
theorem singletonSep_counterexample :
    let S := sabotageSingleton singletonSepBase id
    S.HonestComplete 0 ∧
    (∀ A : Def3Adversary singletonSepTypes,
      Experiment.advantage (def3WorldGame S A false) (def3WorldGame S A true) = 0) ∧
    Experiment.succProbability (S.redeemFailureExp () () [true] () () () 1 0) = 1 ∧
    (∀ ε : ℝ≥0, ε < 1 → ¬ S.MaliciousAnchorComplete ε) := by
  intro S
  have hGood : ∀ kp ∈ (ProbComp.eval singletonSepBase.keyGen).support, id kp.pk = false := by
    intro kp hkp
    dsimp only [singletonSepBase] at hkp
    supp_cases hkp
    rfl
  have hBaseHon : singletonSepBase.HonestComplete 0 := by
    intro ctxIss key Pother ctxRed chal B ctr _ _ _ _
    have hfail : ProbComp.eval (singletonSepBase.honestFailureExp
        ctxIss key Pother ctxRed chal B ctr) = PMF.pure false := by
      unfold MultiShowScheme.honestFailureExp
      simp only [singletonSepBase, MultiShowScheme.validPolicy, MultiShowScheme.validBound,
        MultiShowScheme.obtainAndIssue, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      by_cases hguard : (validPolicyList (fun _ => true) none
          (if false ∈ Pother then Pother else false :: Pother) &&
          decide (1 ≤ B) && decide (ctr < B)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        rcases hguard with ⟨⟨hP, hB1⟩, hlt⟩
        simp [hP, hB1, hlt]
      · simp [hguard]
    simp [Experiment.succProbability, Game.succProbability, hfail]
  have hBaseAnon : ∀ A : Def3Adversary singletonSepTypes,
      Experiment.advantage (def3WorldGame singletonSepBase A false)
        (def3WorldGame singletonSepBase A true) = 0 := by
    intro A
    have hOr : def3Oracle singletonSepBase false = def3Oracle singletonSepBase true := by
      funext q st
      cases q with
      | setCtxIss _ | request _ _ | finalize _ _ | redeem _ _ _ _ _ _ => rfl
      | challenge c =>
        dsimp only [def3Oracle]
        split
        · split
          · rfl
          · rename_i hadm
            have hadm' : validPolicyList (fun _ => true) none c.policy = true ∧
                1 ≤ c.bound ∧ c.ctr0 < c.bound ∧ c.ctr1 < c.bound := by
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
                MultiShowScheme.validPolicy, MultiShowScheme.validBound, singletonSepBase,
                Bool.and_true] at hadm
              rcases hadm with ⟨⟨⟨⟨⟨⟨⟨hP, hB1⟩, hc0⟩, hc1⟩, _⟩, _⟩, _⟩, _⟩
              exact ⟨hP, hB1, hc0, hc1⟩
            rcases hadm' with ⟨hP, hB1, hc0, hc1⟩
            split
            · simp [singletonSepBase, hP, hB1, hc0, hc1]
            · rfl
        · rfl
    simp only [Experiment.advantage, def3WorldGame, hOr, Game.advantage_self]
  have hFail1 : Experiment.succProbability
      (S.redeemFailureExp () () [true] () () () 1 0) = 1 := by
    have h1 : isSabotagedSingleton (T := singletonSepTypes) id [true] = true := rfl
    have heval : ProbComp.eval (S.redeemFailureExp () () [true] () () () 1 0) =
        PMF.pure true := by
      simp [S, MultiShowScheme.redeemFailureExp, sabotageSingleton, singletonSepBase, h1]
    simp [Experiment.succProbability, Game.succProbability, heval]
  refine ⟨sabotageSingleton_honestComplete singletonSepBase id hGood hBaseHon,
    fun A => (advantage_def3WorldGame_sabotageSingleton_eq singletonSepBase id A).trans
      (hBaseAnon _),
    hFail1, fun ε hε hMC => ?_⟩
  have hle := hMC true () () () () () () [true] () () 1 0
    (by simp [S, MultiShowScheme.validPolicy, validPolicyList, sabotageSingleton, singletonSepBase])
    (by simp) (by simp [S, MultiShowScheme.validBound, sabotageSingleton, singletonSepBase])
    (by omega) (by simp [S, sabotageSingleton, singletonSepBase]) rfl
  rw [hFail1] at hle
  exact not_lt_of_ge hle hε

end SingletonSeparation

/-! ### Malicious-Anchor Completeness (Positive): `|P| ≥ 2` Implication from Anonymity -/

section TwoAnchorPositive

variable {T : MultiShowTypes}

/-- Explicit Definition 3 adversary testing whether the first challenge redemption verifies when
pairing an honest anchor `(pk₀, sk₀) ← KeyGen` with an adaptive malicious anchor `(pk₁, malResp)`
inside a policy list `P := pk₀ :: P_rest` (`|P| ≥ 2`). -/
@[expose] def twoAnchorCompletenessAdv
    (S : MultiShowScheme T) (pk₁ : T.PK) (malResp : T.Req → T.Resp) (P_rest : List T.PK)
    (ctxIss ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ) : Def3Adversary T := do
  let _ ← ProbOracleComp.query (Def3Query.setCtxIss ctxIss)
  let kp₀ ← ProbOracleComp.sample S.keyGen
  let some req₀ ← ProbOracleComp.query (Def3Query.request false kp₀.pk) | return false
  let some resp₀ ← ProbOracleComp.sample (S.issue kp₀.sk ctxIss req₀) | return false
  let _ ← ProbOracleComp.query (Def3Query.finalize false resp₀)
  let some req₁ ← ProbOracleComp.query (Def3Query.request true pk₁) | return false
  let _ ← ProbOracleComp.query (Def3Query.finalize true (malResp req₁))
  let P := kp₀.pk :: P_rest
  let optPair ← ProbOracleComp.query (Def3Query.challenge ⟨ctr, ctr, P, ctxRed, chal, B⟩)
  match optPair with
  | none => return false
  | some (pfFirst, _) =>
    match pfFirst with
    | none => return true
    | some pf => return (S.vrfy pf P ctxIss ctxRed chal B).isNone

/-- Joint experiment: generates honest `(pk₀, sk₀) ← KeyGen`, runs honest issuance for `pk₀` and
adaptive malicious-anchor issuance `(pk₁, malResp)`, and returns `true` iff both endorsements
succeed and redeeming client `b` (`false` = honest, `true` = malicious) under `pk₀ :: P_rest`
fails to produce a verifying proof. -/
@[expose] def twoAnchorFailureExp [DecidableEq T.PK]
    (S : MultiShowScheme T) (pk₁ : T.PK) (malResp : T.Req → T.Resp) (P_rest : List T.PK)
    (ctxIss ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ) (b : Bool) : Experiment := do
  let kp₀ ← S.keyGen
  let key₀ ← S.keySample
  let some e₀ ← S.obtainAndIssue kp₀.pk kp₀.sk ctxIss key₀ | return false
  let key₁ ← S.keySample
  let (st₁, req₁) ← S.request pk₁ ctxIss key₁
  let some e₁ := S.finalize st₁ (malResp req₁) | return false
  let P := kp₀.pk :: P_rest
  if !(S.validPolicy P && S.validBound B && decide (ctr < B) &&
      decide (kp₀.pk ∈ P) && decide (pk₁ ∈ P)) then
    return false
  else
    let pf? ← S.redeem (if b then e₁ else e₀) P ctxIss ctxRed chal B ctr
    match pf? with
    | none => return true
    | some pf => return (S.vrfy pf P ctxIss ctxRed chal B).isNone

/-- **Positive `|P| ≥ 2` theorem**: pairing an adaptive malicious anchor `(pk₁, malResp)` with an
honest anchor `pk₀ ← KeyGen` inside `P = pk₀ :: P_rest` bounds the malicious-anchor redemption
failure probability (`twoAnchorFailureExp ... true`) by the honest redemption failure probability
(`twoAnchorFailureExp ... false`) plus the Definition 3 left-vs-right `Experiment.advantage` of
`twoAnchorCompletenessAdv ...` on `def3WorldGame`. -/
theorem maliciousAnchor_failure_le_of_anon_two_anchors [DecidableEq T.PK] [DecidableEq T.Context]
    (S : MultiShowScheme T) (pk₁ : T.PK) (malResp : T.Req → T.Resp)
    (P_rest : List T.PK) (ctxIss ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ) :
    Experiment.succProbability
        (twoAnchorFailureExp S pk₁ malResp P_rest ctxIss ctxRed chal B ctr true) ≤
      Experiment.succProbability
          (twoAnchorFailureExp S pk₁ malResp P_rest ctxIss ctxRed chal B ctr false) +
        Experiment.advantage
          (def3WorldGame S
            (twoAnchorCompletenessAdv S pk₁ malResp P_rest ctxIss ctxRed chal B ctr) false)
          (def3WorldGame S
            (twoAnchorCompletenessAdv S pk₁ malResp P_rest ctxIss ctxRed chal B ctr) true) := by
  have hWorld (b : Bool) :
      ProbComp.eval
          (def3WorldGame S
            (twoAnchorCompletenessAdv S pk₁ malResp P_rest ctxIss ctxRed chal B ctr) b) =
        ProbComp.eval (twoAnchorFailureExp S pk₁ malResp P_rest ctxIss ctxRed chal B ctr b) := by
    unfold def3WorldGame twoAnchorCompletenessAdv twoAnchorFailureExp MultiShowScheme.obtainAndIssue
    simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, runWith_norm, pmf_norm,
      def3Oracle, Def3State.init, Def3State.client, Def3State.setClient, Def3ClientState.init]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kp₀ hkp₀ => ?_
    have hpk₀ : S.validPK kp₀.pk = true := S.keyGen_validPK kp₀ hkp₀
    simp only [hpk₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun key₀ _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st₀, req₀⟩ _ => ?_
    simp only [runWith_norm, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp₀? _ => ?_
    cases resp₀? with
    | none => simp [runWith_norm, pmf_norm]
    | some resp₀ =>
      cases hpk₁ : S.validPK pk₁ with
      | false =>
        have hbad : (S.validPolicy (kp₀.pk :: P_rest) && S.validBound B && decide (ctr < B) &&
            decide (kp₀.pk ∈ kp₀.pk :: P_rest) && decide (pk₁ ∈ kp₀.pk :: P_rest)) = false := by
          by_contra h
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
          exact Bool.false_ne_true (hpk₁ ▸ ((validPolicyList_iff _ _ _).mp h.1.1.1.1).2.2.1 pk₁ h.2)
        simp only [runWith_norm, pmf_norm, hpk₁, hbad, Bool.false_eq_true, Bool.not_false,
          ↓reduceIte]
        cases S.finalize st₀ resp₀ with
        | none => rfl
        | some e₀ =>
          simp only [ProbComp.eval_bind]
          refine Eq.symm ((Probability.PMF.bind_congr_on_support _ _ _ fun key₁ _ => ?_).trans
            (PMF.bind_const _ _))
          refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st₁, req₁⟩ _ => ?_).trans
            (PMF.bind_const _ _)
          cases S.finalize st₁ (malResp req₁) <;> simp only [ProbComp.eval_pure]
      | true =>
        simp only [runWith_norm, pmf_norm, hpk₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hfin₀ : S.finalize st₀ resp₀ with
        | none =>
          refine (Probability.PMF.bind_congr_on_support _ _ _ fun key₁ _ => ?_).trans
            (PMF.bind_const _ _)
          refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st₁, req₁⟩ _ => ?_).trans
            (PMF.bind_const _ _)
          simp only [runWith_norm, pmf_norm]
          split_ifs <;>
            simp only [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
        | some e₀ =>
          simp only [ProbComp.eval_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun key₁ _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st₁, req₁⟩ _ => ?_
          simp only [runWith_norm, pmf_norm]
          cases hfin₁ : S.finalize st₁ (malResp req₁) with
          | none =>
            split_ifs <;>
              simp only [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure,
                PMF.pure_map]
          | some e₁ =>
            have hcond :
                (S.validPolicy (kp₀.pk :: P_rest) && S.validBound B && decide (ctr < B) &&
                    decide (ctr < B) && decide (kp₀.pk ∈ kp₀.pk :: P_rest) &&
                    decide (pk₁ ∈ kp₀.pk :: P_rest) && decide ((false, ctxRed, ctr) ∉ []) &&
                    decide ((true, ctxRed, ctr) ∉ [])) =
                  (S.validPolicy (kp₀.pk :: P_rest) && S.validBound B && decide (ctr < B) &&
                    decide (kp₀.pk ∈ kp₀.pk :: P_rest) && decide (pk₁ ∈ kp₀.pk :: P_rest)) := by
              cases decide (ctr < B) <;>
                simp only [List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true,
                  Bool.and_false, Bool.false_and]
            rw [hcond]
            cases hg : (S.validPolicy (kp₀.pk :: P_rest) && S.validBound B && decide (ctr < B) &&
                decide (kp₀.pk ∈ kp₀.pk :: P_rest) && decide (pk₁ ∈ kp₀.pk :: P_rest)) with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
                ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
              cases b <;>
                (simp only [Bool.false_eq_true, ↓reduceIte]
                 refine Probability.PMF.bind_congr_on_support _ _ _ fun pf₁? _ => ?_
                 cases pf₁? <;>
                   simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
                     PMF.bind_const])
            | false =>
              simp only [Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
                ProbOracleComp.runWith_pure, PMF.pure_map]
  rw [Experiment.advantage, hWorld false, hWorld true]
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add, Game.coe_advantage]
  have habs := neg_le_abs
    ((Experiment.succProbability
        (twoAnchorFailureExp S pk₁ malResp P_rest ctxIss ctxRed chal B ctr false) : ℝ) -
      (Experiment.succProbability
        (twoAnchorFailureExp S pk₁ malResp P_rest ctxIss ctxRed chal B ctr true) : ℝ))
  linarith

end TwoAnchorPositive

/-! ### Honest-Nullifier Hijacking Separation: `Pi_hijack` Witness -/

section PiHijackSeparation

variable {T : MultiShowTypes}

/-- Alternate hijack proof payload `(nf, tick, π_hon, P_hon, chal_hon, B_hon)` added by `piHijack`.
-/
structure HijackProof (T : MultiShowTypes) (Ticket : Type) where
  /-- Claimed honest nullifier `nf_hon`. -/
  nf : T.Nullifier
  /-- Issuance ticket certifying `H_hijack(nf_hon)` under some `pk ∈ P` and `ctx_iss`. -/
  ticket : Ticket
  /-- Observed honest redemption proof `π_hon`. -/
  honestProof : T.Proof
  /-- Policy list `P_hon` under which `π_hon` verified. -/
  honestPolicy : List T.PK
  /-- Original challenge `chal_hon` under which `π_hon` verified. -/
  honestChal : T.Challenge
  /-- Original show bound `B_hon` under which `π_hon` verified. -/
  honestBound : ℕ

/-- Carrier bundle for `piHijack`: identical to `T` except `Proof` is extended with a hijack
branch `HijackProof T Ticket`. -/
abbrev piHijackTypes (T : MultiShowTypes) (Ticket : Type) : MultiShowTypes where
  PK := T.PK
  SK := T.SK
  Key := T.Key
  Context := T.Context
  Challenge := T.Challenge
  Nullifier := T.Nullifier
  State := T.State
  Req := T.Req
  Resp := T.Resp
  Endorsement := T.Endorsement
  Proof := T.Proof ⊕ HijackProof T Ticket

/-- `piHijack S verifyTicket`: keeps `KeyGen`, `Request`, `Issue`, `Finalize`, and `F` completely
unchanged, wraps `Redeem` outputs in `Sum.inl`, and extends `Vrfy` with the hijack branch
`Sum.inr hp`. -/
@[expose] def piHijack [DecidableEq T.PK] [DecidableEq T.Nullifier]
    {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool) :
    MultiShowScheme (piHijackTypes T Ticket) where
  validPK := S.validPK
  maxShowsCap := S.maxShowsCap
  maxAnchorsCap := S.maxAnchorsCap
  keyGen := S.keyGen
  keyGen_validPK := S.keyGen_validPK
  keySample := S.keySample
  request := S.request
  issue := S.issue
  finalize := S.finalize
  redeem e P ctxIss ctxRed chal B ctr :=
    Option.map Sum.inl <$> S.redeem e P ctxIss ctxRed chal B ctr
  vrfy pf P ctxIss ctxRed chal B :=
    match pf with
    | .inl basePf => S.vrfy basePf P ctxIss ctxRed chal B
    | .inr hp =>
      if S.validPolicy P && S.validBound B &&
          decide (S.vrfy hp.honestProof hp.honestPolicy ctxIss ctxRed hp.honestChal
            hp.honestBound = some hp.nf) &&
          P.any (fun pk => verifyTicket pk ctxIss hp.nf hp.ticket) then
        some hp.nf
      else none
  nullifierFn := S.nullifierFn

private lemma piHijack_obtainAndIssue [DecidableEq T.PK] [DecidableEq T.Nullifier]
    {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    (pk : T.PK) (sk : T.SK) (ctx : T.Context) (key : T.Key) :
    (piHijack S verifyTicket).obtainAndIssue pk sk ctx key =
      S.obtainAndIssue pk sk ctx key := by
  simp only [MultiShowScheme.obtainAndIssue, piHijack]
  congr 1
  funext x
  congr 1
  funext y
  cases y <;> rfl

/-- `piHijack` preserves Definition 1 (`HonestComplete` and `MaliciousAnchorComplete`) identically
because honest redemptions always emit `Sum.inl`. -/
theorem piHijack_def1Complete [DecidableEq T.PK] [DecidableEq T.Nullifier]
    {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    {ε_h ε_c : ℝ≥0} (hC : S.Def1Complete ε_h ε_c) :
    (piHijack S verifyTicket).Def1Complete ε_h ε_c := by
  refine ⟨?_, ?_⟩
  · intro ctxIss key Pother ctxRed chal B ctr hval hnodup hB hctr
    have hEq :
        ProbComp.eval ((piHijack S verifyTicket).honestFailureExp
            ctxIss key Pother ctxRed chal B ctr) =
          ProbComp.eval (S.honestFailureExp ctxIss key Pother ctxRed chal B ctr) := by
      unfold MultiShowScheme.honestFailureExp
      have hVP : (piHijack S verifyTicket).validPolicy = S.validPolicy := rfl
      have hVB : (piHijack S verifyTicket).validBound = S.validBound := rfl
      simp only [hVP, hVB, piHijack_obtainAndIssue, ProbComp.eval_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
      set P := if kp.pk ∈ Pother then Pother else kp.pk :: Pother
      cases hg : (!(S.validPolicy P && S.validBound B && decide (ctr < B))) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun e? _ => ?_
        cases e? with
        | none => rfl
        | some e =>
          simp only [piHijack, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun pf? _ => ?_
          cases pf? <;> rfl
    simpa only [Experiment.succProbability, hEq] using
      hC.honest ctxIss key Pother ctxRed chal B ctr hval hnodup hB hctr
  · intro pk ctxIss key st req resp e P ctxRed chal B ctr hP hmem hB hctr hreq hfin
    have hEq :
        ProbComp.eval ((piHijack S verifyTicket).redeemFailureExp
            key e P ctxIss ctxRed chal B ctr) =
          ProbComp.eval (S.redeemFailureExp key e P ctxIss ctxRed chal B ctr) := by
      unfold MultiShowScheme.redeemFailureExp
      simp only [piHijack, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pf? _ => ?_
      cases pf? <;> rfl
    simpa only [Experiment.succProbability, hEq] using
      hC.maliciousAnchor pk ctxIss key st req resp e P ctxRed chal B ctr
        hP hmem hB hctr hreq hfin

/-- Single-query simulation handler mapping a Definition 3 query against `piHijack` to a query
against `S`. -/
@[expose] def unwrapHijackQuery {Ticket : Type} :
    (q : Def3Query (piHijackTypes T Ticket)) →
      ProbOracleComp (def3Reply T) (def3Reply (piHijackTypes T Ticket) q)
  | .setCtxIss ctx => ProbOracleComp.query (spec := def3Reply T) (Def3Query.setCtxIss ctx)
  | .request h pk => ProbOracleComp.query (spec := def3Reply T) (Def3Query.request h pk)
  | .finalize h resp => ProbOracleComp.query (spec := def3Reply T) (Def3Query.finalize h resp)
  | .redeem h P ctxRed chal B ctr =>
    Option.map Sum.inl <$>
      ProbOracleComp.query (spec := def3Reply T) (Def3Query.redeem h P ctxRed chal B ctr)
  | .challenge c =>
    Option.map (fun p : Option T.Proof × Option T.Proof =>
        (Option.map Sum.inl p.1, Option.map Sum.inl p.2)) <$>
      ProbOracleComp.query (spec := def3Reply T)
        (Def3Query.challenge ⟨c.ctr0, c.ctr1, c.policy, c.ctxRed, c.chal, c.bound⟩)

/-- Adapter mapping any Definition 3 adversary against `piHijack` to an adversary against `S` by
tagging every returned proof with `Sum.inl`. -/
@[expose] def unwrapHijackAnonAdv {Ticket : Type}
    (A : Def3Adversary (piHijackTypes T Ticket)) : Def3Adversary T :=
  ProbOracleComp.simulate (unwrapHijackQuery (T := T) (Ticket := Ticket)) A

private abbrev castDef3State {Ticket : Type} (st : Def3State (piHijackTypes T Ticket)) :
    Def3State T where
  ctxIss := st.ctxIss
  c0 := ⟨st.c0.requested, st.c0.finalized⟩
  c1 := ⟨st.c1.requested, st.c1.finalized⟩
  redeemed := st.redeemed
  challenged := st.challenged

private lemma castDef3State_client {Ticket : Type} (st : Def3State (piHijackTypes T Ticket))
    (h : ClientId) :
    (castDef3State st).client h = ⟨(st.client h).requested, (st.client h).finalized⟩ := by
  cases h <;> rfl

/-- Exact per-world `PMF` equality for `piHijack`: for every challenge bit `b`, the
`def3WorldGame` output distribution under `piHijack S verifyTicket` equals that of
`unwrapHijackAnonAdv A` under `S`. -/
theorem eval_def3WorldGame_piHijack_eq [DecidableEq T.PK] [DecidableEq T.Context]
    [DecidableEq T.Nullifier] {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    (A : Def3Adversary (piHijackTypes T Ticket)) (b : Bool) :
    ProbComp.eval (def3WorldGame (piHijack S verifyTicket) A b) =
      ProbComp.eval (def3WorldGame S (unwrapHijackAnonAdv A) b) := by
  have hStep (q : Def3Query (piHijackTypes T Ticket))
      (st : Def3State (piHijackTypes T Ticket)) :
      (ProbComp.eval ((def3Oracle (piHijack S verifyTicket) b q).run st)).map
          (fun p => (p.1, castDef3State p.2)) =
        ProbOracleComp.runWith (fun q' s => ProbComp.eval ((def3Oracle S b q').run s))
          (unwrapHijackQuery q) (castDef3State st) := by
    have hVP : (piHijack S verifyTicket).validPolicy = S.validPolicy := rfl
    have hVB : (piHijack S verifyTicket).validBound = S.validBound := rfl
    have hConf (h : ClientId) (ctx : T.Context) (ctr : ℕ) :
        (castDef3State st).conflictsWithChallenge h ctx ctr =
          st.conflictsWithChallenge h ctx ctr := by
      unfold Def3State.conflictsWithChallenge
      cases st.challenged <;> rfl
    cases q with
    | setCtxIss ctx =>
      simp only [unwrapHijackQuery, ProbOracleComp.runWith_query]
      dsimp only [StateT.run, def3Oracle]
      cases st.ctxIss <;> simp [pmf_norm]
    | request h pk =>
      simp only [unwrapHijackQuery, ProbOracleComp.runWith_query]
      dsimp only [StateT.run, def3Oracle]
      rw [castDef3State_client]
      cases st.ctxIss with
      | none => simp [pmf_norm]
      | some ctx =>
        cases (st.client h).requested with
        | some _ => simp [pmf_norm]
        | none =>
          cases hv : (!S.validPK pk) with
          | true => simp [piHijack, hv, pmf_norm]
          | false => cases h <;> simp [piHijack, hv, pmf_norm]
    | finalize h resp =>
      simp only [unwrapHijackQuery, ProbOracleComp.runWith_query]
      dsimp only [StateT.run, def3Oracle]
      rw [castDef3State_client]
      cases (st.client h).requested <;> cases (st.client h).finalized <;>
        cases h <;> simp [piHijack, pmf_norm]
    | redeem h P ctxRed chal B ctr =>
      simp only [unwrapHijackQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      dsimp only [StateT.run, def3Oracle]
      rw [hVB, castDef3State_client, hConf]
      cases st.ctxIss with
      | none => simp [pmf_norm]
      | some ctx =>
        cases (st.client h).finalized with
        | none => simp [pmf_norm]
        | some e? =>
          cases e? with
          | none => simp [pmf_norm]
          | some e =>
            cases hg : (!(S.validBound B && decide (ctr < B)) ||
                st.conflictsWithChallenge h ctxRed ctr) with
            | true => simp [pmf_norm]
            | false => simp [piHijack, pmf_norm]
    | challenge c =>
      simp only [unwrapHijackQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      dsimp only [StateT.run, def3Oracle]
      rw [hVP, hVB]
      split
      · split
        · simp [pmf_norm]
        · split
          · cases b <;> simp [piHijack, pmf_norm]
          · simp [pmf_norm]
      · simp [pmf_norm]
  unfold def3WorldGame unwrapHijackAnonAdv
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  have hmap := ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval ((def3Oracle (piHijack S verifyTicket) b q).run s))
    (fun q => ProbOracleComp.runWith (fun q' s => ProbComp.eval ((def3Oracle S b q').run s))
      (unwrapHijackQuery q))
    (castDef3State (T := T) (Ticket := Ticket))
    (fun q s => hStep q s) A Def3State.init
  have hfst := congrArg (PMF.map Prod.fst) hmap
  rw [PMF.map_comp] at hfst
  exact hfst

/-- `piHijack` preserves Definition 3 anonymity identically (the left-vs-right `def3WorldGame`
`Experiment.advantage` is unchanged). -/
theorem advantage_def3WorldGame_piHijack_eq [DecidableEq T.PK] [DecidableEq T.Context]
    [DecidableEq T.Nullifier] {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    (A : Def3Adversary (piHijackTypes T Ticket)) :
    Experiment.advantage (def3WorldGame (piHijack S verifyTicket) A false)
        (def3WorldGame (piHijack S verifyTicket) A true) =
      Experiment.advantage (def3WorldGame S (unwrapHijackAnonAdv A) false)
        (def3WorldGame S (unwrapHijackAnonAdv A) true) := by
  simp only [Experiment.advantage,
    eval_def3WorldGame_piHijack_eq S verifyTicket A false,
    eval_def3WorldGame_piHijack_eq S verifyTicket A true]

/-- Deterministic combinatorial matching step for `piHijack`: given caller-supplied matching maps
(`isHijackIssue`, `jOf`, `ctrOf`) where every normal (`Sum.inl`) output matches an issuance index
`j(i)` with counter `ctr(i)` whose nullifier is uniquely determined on `(j(i), ctx_red, ctr)`,
every hijack (`Sum.inr`) output matches a distinct domain-separated issuance index `j(i)` uniquely
binding `nf(i)`, and Condition 2 (distinct nullifiers per `(ctx_iss, ctx_red)`) holds, the combined
map sending hijack outputs to `(j(i), ctxRed_i, 0)` (with `0 < B_i`) is injective, establishing
`HasInjectiveMatch issued outs`. (This is the deterministic matching step rather than a full
probabilistic `def2WeakGame` security reduction; `hijackAdversary_def2WeakGame_eq_zero` evaluates
`def2WeakGame` directly on `hijackAdversary`.) -/
theorem piHijack_hasInjectiveMatch_of_matched {Ticket : Type}
    (issued : List (Def2IssueRecord (piHijackTypes T Ticket)))
    (outs : List (Def2Tuple (piHijackTypes T Ticket)))
    (nfs : Fin outs.length → T.Nullifier)
    (isHijackIssue : Fin issued.length → Bool)
    (jOf : Fin outs.length → Fin issued.length)
    (ctrOf : Fin outs.length → ℕ)
    (hBound : ∀ i : Fin outs.length, 1 ≤ outs[i].bound)
    (hCond2 : ∀ i₁ i₂ : Fin outs.length, i₁ ≠ i₂ →
      outs[i₁].ctxIss = outs[i₂].ctxIss → outs[i₁].ctxRed = outs[i₂].ctxRed → nfs i₁ ≠ nfs i₂)
    (hMatchPK : ∀ i : Fin outs.length,
      (∃ k : Fin outs[i].policy.length, outs[i].policy[k] = issued[jOf i].pk) ∧
        issued[jOf i].ctxIss = outs[i].ctxIss)
    (hDomainSep : ∀ i : Fin outs.length, isHijackIssue (jOf i) = outs[i].proof.isRight)
    (hNormalCtr : ∀ i : Fin outs.length, outs[i].proof.isRight = false → ctrOf i < outs[i].bound)
    (hNormalInj : ∀ i₁ i₂ : Fin outs.length,
      outs[i₁].proof.isRight = false → outs[i₂].proof.isRight = false →
      jOf i₁ = jOf i₂ → outs[i₁].ctxRed = outs[i₂].ctxRed → ctrOf i₁ = ctrOf i₂ →
      nfs i₁ = nfs i₂)
    (hHijackInj : ∀ i₁ i₂ : Fin outs.length,
      outs[i₁].proof.isRight = true → outs[i₂].proof.isRight = true →
      jOf i₁ = jOf i₂ → nfs i₁ = nfs i₂) :
    HasInjectiveMatch issued outs := by
  let f : Fin outs.length → Fin issued.length × T.Context × ℕ := fun i =>
    (jOf i, outs[i].ctxRed, if outs[i].proof.isRight then 0 else ctrOf i)
  refine ⟨f, ?_, fun i => ?_⟩
  · intro i₁ i₂ hfeq
    by_contra hne
    obtain ⟨hj, hrest⟩ := Prod.mk.inj hfeq
    obtain ⟨hcr, hctr⟩ := Prod.mk.inj hrest
    have hci : outs[i₁].ctxIss = outs[i₂].ctxIss :=
      (hMatchPK i₁).2.symm.trans ((congrArg (fun j => issued[j].ctxIss) hj).trans (hMatchPK i₂).2)
    have hkind : outs[i₁].proof.isRight = outs[i₂].proof.isRight :=
      (hDomainSep i₁).symm.trans ((congrArg isHijackIssue hj).trans (hDomainSep i₂))
    cases hk₁ : outs[i₁].proof.isRight with
    | false =>
      have hk₂ : outs[i₂].proof.isRight = false := hkind.symm.trans hk₁
      simp only [hk₁, hk₂, Bool.false_eq_true, ↓reduceIte] at hctr
      exact hCond2 i₁ i₂ hne hci hcr (hNormalInj i₁ i₂ hk₁ hk₂ hj hcr hctr)
    | true =>
      have hk₂ : outs[i₂].proof.isRight = true := hkind.symm.trans hk₁
      exact hCond2 i₁ i₂ hne hci hcr (hHijackInj i₁ i₂ hk₁ hk₂ hj)
  · obtain ⟨⟨k, hk⟩, hci⟩ := hMatchPK i
    refine ⟨hk ▸ List.getElem_mem k.isLt, hci, rfl, ?_⟩
    cases hk : outs[i].proof.isRight with
    | true =>
      simp only [↓reduceIte]
      exact hBound i
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hNormalCtr i hk

/-- Explicit 1-`OIssue`-query adversary against `piHijack`: generates 1 honest anchor, triggers 1
honest issuance and 1 honest redemption under `chal₁`, obtains 1 hijack ticket for `nf_hon` via
`OIssue`, and outputs 1 hijacked redemption under `chal₂ ≠ chal₁` carrying the honest client's
nullifier `nf_hon`. -/
@[expose] def hijackAdversary
    {Ticket : Type} (S : MultiShowScheme T)
    (mkHijackReq : T.Nullifier → T.Req)
    (respToTicket : T.Resp → Ticket)
    (ctxIss ctxRed : T.Context) (chal₁ chal₂ : T.Challenge) :
    Def2Adversary (piHijackTypes T Ticket) := do
  let pk ← ProbOracleComp.query (Def2Query.keyGen (T := piHijackTypes T Ticket))
  let _ ← ProbOracleComp.query (Def2Query.honestIssue (T := piHijackTypes T Ticket) 0 ctxIss)
  let some pfHon ← ProbOracleComp.query
      (Def2Query.honestRedeem (T := piHijackTypes T Ticket) 0 [pk] ctxRed chal₁ 1 0) | return []
  match pfHon with
  | .inr _ => return []
  | .inl basePf =>
    match S.vrfy basePf [pk] ctxIss ctxRed chal₁ 1 with
    | none => return []
    | some nfHon =>
      let some resp ← ProbOracleComp.query
          (Def2Query.issue (T := piHijackTypes T Ticket) 0 ctxIss (mkHijackReq nfHon)) | return []
      let hp : HijackProof T Ticket :=
        ⟨nfHon, respToTicket resp, basePf, [pk], chal₁, 1⟩
      return [⟨Sum.inr hp, [pk], ctxIss, ctxRed, chal₂, 1⟩]

private lemma eval_hijackAdversary_accept [DecidableEq T.PK] [DecidableEq T.Nullifier]
    {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    (mkHijackReq : T.Nullifier → T.Req) (respToTicket : T.Resp → Ticket)
    (ctxIss ctxRed : T.Context) (chal₁ chal₂ : T.Challenge)
    (acc : Def2State (piHijackTypes T Ticket) → List (Def2Tuple (piHijackTypes T Ticket)) → Bool) :
    ProbComp.eval (do
      let (outs, st) ← ((hijackAdversary S mkHijackReq respToTicket ctxIss ctxRed chal₁
        chal₂).runState (def2Oracle (piHijack S verifyTicket))).run Def2State.init
      return acc st outs) =
    (ProbComp.eval S.keyGen).bind fun kp =>
      (ProbComp.eval S.keySample).bind fun key =>
        (ProbComp.eval (S.obtainAndIssue kp.pk kp.sk ctxIss key)).bind fun end? =>
          if !(S.validPolicy [kp.pk] && decide (kp.pk ∈ [kp.pk]) &&
              S.validBound 1 && decide (0 < 1)) then
            PMF.pure (acc ⟨[kp], [], [⟨kp.pk, ctxIss, end?⟩], []⟩ [])
          else
            match end? with
            | none => PMF.pure (acc ⟨[kp], [], [⟨kp.pk, ctxIss, none⟩], []⟩ [])
            | some e =>
              (ProbComp.eval (S.redeem e [kp.pk] ctxIss ctxRed chal₁ 1 0)).bind fun pf? =>
                match pf? with
                | none => PMF.pure (acc ⟨[kp], [], [⟨kp.pk, ctxIss, some e⟩], []⟩ [])
                | some basePf =>
                  match S.vrfy basePf [kp.pk] ctxIss ctxRed chal₁ 1 with
                  | none => PMF.pure (acc ⟨[kp], [], [⟨kp.pk, ctxIss, some e⟩], []⟩ [])
                  | some nfHon =>
                    (ProbComp.eval (S.issue kp.sk ctxIss (mkHijackReq nfHon))).bind fun resp? =>
                      match resp? with
                      | none =>
                        PMF.pure (acc ⟨[kp], [⟨kp.pk, ctxIss⟩], [⟨kp.pk, ctxIss, some e⟩],
                          [⟨[kp.pk], ctxIss, ctxRed, chal₁, 1, nfHon⟩]⟩ [])
                      | some resp =>
                        PMF.pure (acc ⟨[kp], [⟨kp.pk, ctxIss⟩], [⟨kp.pk, ctxIss, some e⟩],
                          [⟨[kp.pk], ctxIss, ctxRed, chal₁, 1, nfHon⟩]⟩
                          [⟨Sum.inr ⟨nfHon, respToTicket resp, basePf, [kp.pk], chal₁, 1⟩,
                            [kp.pk], ctxIss, ctxRed, chal₂, 1⟩]) := by
  unfold hijackAdversary
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState, runWith_norm,
    pmf_norm, def2Oracle, Def2State.init]
  refine congrArg (PMF.bind _) (funext fun kp => ?_)
  have hVP : (piHijack S verifyTicket).validPolicy = S.validPolicy := rfl
  have hVB : (piHijack S verifyTicket).validBound = S.validBound := rfl
  simp only [List.nil_append, List.getElem?_cons_zero, piHijack_obtainAndIssue, hVP, hVB,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun key => congrArg (PMF.bind _) (funext fun end? => ?_))
  split_ifs with hguard
  · simp [runWith_norm, pmf_norm]
  · cases end? with
    | none => simp [runWith_norm, pmf_norm]
    | some e =>
      simp only [piHijack, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun pf? => ?_)
      cases pf? with
      | none => simp [Option.map, runWith_norm, pmf_norm]
      | some basePf =>
        cases hv : S.vrfy basePf [kp.pk] ctxIss ctxRed chal₁ 1 with
        | none => simp [Option.map, hv, runWith_norm, pmf_norm]
        | some nfHon =>
          simp only [Option.map, hv, runWith_norm, pmf_norm, List.getElem?_cons_zero]
          refine congrArg (PMF.bind _) (funext fun resp? => ?_)
          cases resp? with
          | none => simp [runWith_norm, pmf_norm]
          | some resp => simp [runWith_norm, pmf_norm]

/-- **`hijackAdversary` always loses original Definition 2 (`def2WeakGame = 0`)**: whenever it
outputs its 1 hijacked tuple, it has made 1 `OIssue` query `(pk, ctxIss)` so `f(0) = (0, ctxRed,
0)` is trivially injective. -/
theorem hijackAdversary_def2WeakGame_eq_zero [DecidableEq T.PK] [DecidableEq T.Nullifier]
    {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    (mkHijackReq : T.Nullifier → T.Req) (respToTicket : T.Resp → Ticket)
    (ctxIss ctxRed : T.Context) (chal₁ chal₂ : T.Challenge) :
    Experiment.succProbability
      (def2WeakGame (piHijack S verifyTicket)
        (hijackAdversary S mkHijackReq respToTicket ctxIss ctxRed chal₁ chal₂)) = 0 := by
  have hfalse :
      ProbComp.eval (def2WeakGame (piHijack S verifyTicket)
        (hijackAdversary S mkHijackReq respToTicket ctxIss ctxRed chal₁ chal₂)) =
      PMF.pure false := by
    have hNil (st : Def2State (piHijackTypes T Ticket)) :
        def2AcceptWeak (piHijack S verifyTicket) st [] = false := by
      classical
      simp only [def2AcceptWeak, decide_eq_false_iff_not, not_exists, not_and]
      intro _ _
      exact not_not.mpr ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rw [def2WeakGame, eval_hijackAdversary_accept]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun end? _ => ?_).trans (PMF.bind_const _ _)
    split_ifs with hguard
    · exact congrArg PMF.pure (hNil _)
    · cases end? with
      | none => exact congrArg PMF.pure (hNil _)
      | some e =>
        refine (Probability.PMF.bind_congr_on_support _ _ _ fun pf? _ => ?_).trans
          (PMF.bind_const _ _)
        cases pf? with
        | none => exact congrArg PMF.pure (hNil _)
        | some basePf =>
          dsimp only
          cases hv : S.vrfy basePf [kp.pk] ctxIss ctxRed chal₁ 1 with
          | none => exact congrArg PMF.pure (hNil _)
          | some nfHon =>
            dsimp only
            refine (Probability.PMF.bind_congr_on_support _ _ _ fun resp? _ => ?_).trans
              (PMF.bind_const _ _)
            cases resp? with
            | none => exact congrArg PMF.pure (hNil _)
            | some resp =>
              dsimp only
              have hmatch :
                  HasInjectiveMatch (T := piHijackTypes T Ticket) [⟨kp.pk, ctxIss⟩]
                    [⟨Sum.inr ⟨nfHon, respToTicket resp, basePf, [kp.pk], chal₁, 1⟩,
                      [kp.pk], ctxIss, ctxRed, chal₂, 1⟩] := by
                refine ⟨fun _ => (⟨0, by simp⟩, ctxRed, 0), fun a b _ => by
                    fin_cases a
                    fin_cases b
                    rfl, fun i => ?_⟩
                fin_cases i
                exact ⟨List.mem_singleton_self _, rfl, rfl, Nat.zero_lt_one⟩
              refine congrArg PMF.pure ?_
              classical
              simp only [def2AcceptWeak, decide_eq_false_iff_not, not_exists, not_and]
              intro _ _
              exact not_not.mpr hmatch
  simp [Experiment.succProbability, Game.succProbability, hfalse]

/-- **`hijackAdversary` wins strengthened Definition 2 (`def2StrongGame = 1`)** whenever
`chal₁ ≠ chal₂`, the scheme has perfect honest completeness on `[pk]` at `B = 1`, and `issue`
produces a verifying hijack ticket on `mkHijackReq nfHon`. -/
theorem hijackAdversary_def2StrongGame_eq_one [DecidableEq T.PK] [DecidableEq T.Nullifier]
    {Ticket : Type} (S : MultiShowScheme T)
    (verifyTicket : T.PK → T.Context → T.Nullifier → Ticket → Bool)
    (mkHijackReq : T.Nullifier → T.Req) (respToTicket : T.Resp → Ticket)
    (ctxIss ctxRed : T.Context) {chal₁ chal₂ : T.Challenge} (hchal : chal₁ ≠ chal₂)
    (hCapA : ∀ cap, S.maxAnchorsCap = some cap → 1 ≤ cap)
    (hCapB : ∀ cap, S.maxShowsCap = some cap → 1 ≤ cap)
    (hHonEnd : ∀ kp ∈ (ProbComp.eval S.keyGen).support, ∀ key ∈ (ProbComp.eval S.keySample).support,
      ∀ e? ∈ (ProbComp.eval (S.obtainAndIssue kp.pk kp.sk ctxIss key)).support, ∃ e, e? = some e)
    (hHonRed : ∀ kp ∈ (ProbComp.eval S.keyGen).support, ∀ key ∈ (ProbComp.eval S.keySample).support,
      ∀ e, some e ∈ (ProbComp.eval (S.obtainAndIssue kp.pk kp.sk ctxIss key)).support →
      ∀ pf? ∈ (ProbComp.eval (S.redeem e [kp.pk] ctxIss ctxRed chal₁ 1 0)).support,
        ∃ pf nf, pf? = some pf ∧ S.vrfy pf [kp.pk] ctxIss ctxRed chal₁ 1 = some nf)
    (hTick : ∀ kp ∈ (ProbComp.eval S.keyGen).support, ∀ nf,
      ∀ resp? ∈ (ProbComp.eval (S.issue kp.sk ctxIss (mkHijackReq nf))).support,
        ∃ resp, resp? = some resp ∧ verifyTicket kp.pk ctxIss nf (respToTicket resp) = true) :
    Experiment.succProbability
      (def2StrongGame (piHijack S verifyTicket)
        (hijackAdversary S mkHijackReq respToTicket ctxIss ctxRed chal₁ chal₂)) = 1 := by
  have htrue :
      ProbComp.eval (def2StrongGame (piHijack S verifyTicket)
        (hijackAdversary S mkHijackReq respToTicket ctxIss ctxRed chal₁ chal₂)) =
      PMF.pure true := by
    rw [def2StrongGame, eval_hijackAdversary_accept]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_).trans (PMF.bind_const _ _)
    have hPol : S.validPolicy [kp.pk] = true :=
      (validPolicyList_singleton S.validPK S.maxAnchorsCap kp.pk).mpr
        ⟨S.keyGen_validPK kp hkp, hCapA⟩
    have hBnd : S.validBound 1 = true := (MultiShowScheme.validBound_iff S 1).mpr ⟨le_rfl, hCapB⟩
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun key hkey => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun end? hend? => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨e, rfl⟩ := hHonEnd kp hkp key hkey end? hend?
    have hguard : (!(S.validPolicy [kp.pk] && decide (kp.pk ∈ [kp.pk]) &&
        S.validBound 1 && decide (0 < 1))) = false := by
      simp [hPol, hBnd]
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun pf? hpf? => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨basePf, nfHon, rfl, hv⟩ := hHonRed kp hkp key hkey e hend? pf? hpf?
    simp only [hv]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun resp? hresp? => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨resp, rfl, hvt⟩ := hTick kp hkp nfHon resp? hresp?
    refine congrArg PMF.pure ?_
    classical
    simp only [def2AcceptStrong, decide_eq_true_eq]
    refine ⟨fun _ => nfHon, ⟨?_, ?_, ?_, ?_⟩, Or.inl ⟨nfHon, by simp, by simp⟩⟩
    · intro i pk hpk
      fin_cases i
      simpa using hpk
    · intro i
      fin_cases i
      simp [piHijack, hPol, hBnd, hv, hvt]
    · intro i j hne
      fin_cases i
      fin_cases j
      exact absurd rfl hne
    · rintro i e' he' ⟨_, _, _, hch, _, _⟩
      fin_cases i
      simp only [List.mem_singleton] at he'
      subst he'
      exact hchal hch
  simp [Experiment.succProbability, Game.succProbability, htrue]

/-- Concrete non-vacuity witness instantiating `hijackAdversary_def2WeakGame_eq_zero` and
`hijackAdversary_def2StrongGame_eq_one` with `chal₁ = false ≠ true = chal₂`. -/
private example :
    let T : MultiShowTypes :=
      { PK := Unit, SK := Unit, Key := Unit, Context := Unit, Challenge := Bool,
        Nullifier := Unit, State := Unit, Req := Unit, Resp := Unit,
        Endorsement := Unit, Proof := Unit }
    let S : MultiShowScheme T :=
      { validPK := fun _ => true
        keyGen := pure ⟨(), ()⟩
        keyGen_validPK := fun _ _ => rfl
        keySample := pure ()
        request := fun _ _ _ => pure ((), ())
        issue := fun _ _ _ => pure (some ())
        finalize := fun _ _ => some ()
        redeem := fun _ _ _ _ _ _ _ => pure (some ())
        vrfy := fun _ _ _ _ _ _ => some ()
        nullifierFn := fun _ _ _ => () }
    let A := hijackAdversary (Ticket := Unit) S (fun _ => ()) (fun _ => ()) () () false true
    Experiment.succProbability (def2WeakGame (piHijack S fun _ _ _ _ => true) A) = 0 ∧
    Experiment.succProbability (def2StrongGame (piHijack S fun _ _ _ _ => true) A) = 1 := by
  intro T S A
  refine ⟨hijackAdversary_def2WeakGame_eq_zero S _ _ _ () () false true,
    hijackAdversary_def2StrongGame_eq_one S (fun _ _ _ _ => true) (fun _ => ()) (fun _ => ())
      () () (by decide) (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_ ?_⟩
  · intro _ _ _ _ e? he?
    dsimp only [S, MultiShowScheme.obtainAndIssue] at he?
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at he?
    supp_cases he?
    exact ⟨(), rfl⟩
  · intro _ _ _ _ _ _ pf? hpf?
    dsimp only [S] at hpf?
    supp_cases hpf?
    exact ⟨(), (), rfl, rfl⟩
  · intro _ _ _ resp? hresp?
    dsimp only [S] at hresp?
    supp_cases hresp?
    exact ⟨(), rfl, rfl⟩

end PiHijackSeparation


end Cslib.Crypto.AnonymousToken.VoleIHAT
