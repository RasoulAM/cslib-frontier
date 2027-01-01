/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.IdealCap
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGORO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEager
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInvBack
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostSimConfirm
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealCap
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealClean
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimCertificate
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.StolenVerifier
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.NormNum

/-!
# Concrete UC non-realization attack witnesses for `fpake` and `fapake`

Concrete, non-vacuous negative UC attack witnesses certifying that `UC.Realizes` rejects offline
password-leaking and raw-verifier-leaking protocols against `fpake` and `fapake` with explicit
non-negligible distinguishing advantage against **every** simulator:

* **`fpake` (`not_realizes_fpake_pakeLeakProto`):** `pakeLeakProto` leaks party `0`'s `newSession`
  password directly on the network port. A call-bounded environment `pakeLeakEnv`
  (`PolyBounded (Polynomial.C 3)`) draws a uniform password from 4 distinct passwords (`Fin 4`),
  starts party `0`'s session, reads the adversary port, and checks recovery. In the real world
  (`dummyAdversary`) recovery succeeds with probability `1`; in `fpake` under `C = ∅`, at most one
  online `testPwd` guess can inspect the password, bounding every simulator's recovery probability
  by `2 / 4 = 1 / 2` and yielding `advantage ≥ 1 / 2` for every simulator `S` and every `κ`,
  proving `¬ Realizes (pakeLeakProto Key) (fpake sampleKey)`.
* **`fapake` (`not_realizes_fapake_apakeLeakProto`):** `apakeLeakProto` transmits the raw unmasked
  verifier on `storePwdFile` (and client password on `clientSession`) directly on the network port.
  A call-bounded environment `apakeLeakEnv` (`PolyBounded (Polynomial.C 3)`) draws a uniform
  password from `Fin 4`, registers it via `storePwdFile` under `C = ∅`, reads the adversary port,
  and checks recovery. Because `fapake` keeps uncompromised files hidden from every backdoor query
  under `C = ∅`, every simulator recovers the password with probability at most `1 / 4`, yielding
  `advantage ≥ 3 / 4` for every simulator `S` and every `κ`, proving
  `¬ Realizes (apakeLeakProto Key) (fapake sampleKey)`.
* **Salted-hash `PAKE-to-aPAKE` impossibility witnesses (`PAKEtoAPAKE`):** External-`module` checks
  for exposed prefix-free `PAKEtoAPAKEHashQuery.encode` evaluation/distinctness and concrete
  `(1 / 2 : ℝ≥0) < ...` distinguishing-advantage witnesses at `κ = 128` (`Polynomial.C 10`,
  128-bit schedules) for `UC.gRO`, `ObservableRO.obsResource`, and local stolen-verifier
  impersonation, plus concrete local programmable-RO realization and honest-run completeness
  witnesses (`PAKEtoAPAKE.Realize`).
-/

public section

namespace CslibFrontierTests.Crypto.PAKEAttackWitnesses

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.PAKE
  Cslib.Crypto.Protocols.UC.APAKE Cslib.Probability Polynomial
open scoped NNReal ENNReal

/-! ### Shared finite password alphabet, probability sum, and 2-query ideal execution helper -/

/-- Four distinct 2-bit passwords for finite-domain PAKE/aPAKE attack witnesses. -/
private def pwOfFin4 : Fin 4 → List Bool
  | ⟨0, _⟩ => [false, false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true, false]
  | ⟨3, _⟩ => [true, true]

/-- `pwOfFin4` is injective. -/
private theorem pwOfFin4_injective : Function.Injective pwOfFin4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pwOfFin4]

/-- Fixed session identifier for the PAKE attack witness. -/
private def leakSid : PAKESessionId := ⟨[]⟩

/-- Fixed user identifier for the aPAKE attack witness. -/
private def leakUid : APAKEUserId := ⟨[]⟩

/-- Computable check whether a routed network reply equals `.inr (some pw)` without requiring
`DecidableEq Out`. -/
private def isLeakedPw {Out : Type} (pw : List Bool) :
    RoutedNetR Out (Option (List Bool)) → Bool
  | .inr (some w) => w == pw
  | _ => false

/-- If `f a` holds for at most one `i : Fin 4` per outcome `a`, then summing the `true`
probabilities of `μ.map (fun a => f a i)` over `i : Fin 4` is at most `1`. -/
private theorem sum_map_eq_true_le_one {α : Type} (μ : PMF α) (f : α → Fin 4 → Bool)
    (hf : ∀ a, ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) ≤ 1) :
    ∑ i : Fin 4, (μ.map fun a => f a i) true ≤ 1 := by
  have hrew : ∀ i : Fin 4, (μ.map fun a => f a i) true =
      ∑' a : α, μ a * (if f a i = true then (1 : ℝ≥0∞) else 0) := by
    intro i
    rw [PMF.map_apply]
    refine tsum_congr fun a => ?_
    cases f a i <;> simp
  simp_rw [hrew]
  have hswap : ∑ i : Fin 4, ∑' a : α, μ a * (if f a i = true then (1 : ℝ≥0∞) else 0) =
      ∑' a : α, μ a * ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) := by
    simp only [Fin.sum_univ_four, ← tsum_add, mul_add]
  rw [hswap]
  calc
    ∑' a : α, μ a * ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0)
        ≤ ∑' a : α, μ a * 1 := tsum_le_tsum fun a => by gcongr; exact hf a
    _ = 1 := by simp [PMF.tsum_coe]

/-- For `isLeakedPw (pwOfFin4 i)`, at most one `i : Fin 4` matches any fixed routed reply `rep`. -/
private theorem sum_indicator_isLeakedPw_le_one {Out : Type}
    (rep : RoutedNetR Out (Option (List Bool))) :
    ∑ i : Fin 4, (if isLeakedPw (pwOfFin4 i) rep = true then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  cases rep with
  | inl _ => simp [isLeakedPw]
  | inr o =>
    cases o with
    | none => simp [isLeakedPw]
    | some w =>
      by_cases h : ∃ j : Fin 4, w = pwOfFin4 j
      · rcases h with ⟨j, rfl⟩
        rw [Finset.sum_eq_single j]
        · simp [isLeakedPw]
        · intro i _ hij
          have hne : pwOfFin4 j ≠ pwOfFin4 i := fun heq => hij (pwOfFin4_injective heq).symm
          simp [isLeakedPw, beq_eq_false_iff_ne.mpr hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · push Not at h
        have hzero : ∀ i : Fin 4,
            (if isLeakedPw (pwOfFin4 i) (Sum.inr (some w) : RoutedNetR Out _) = true then
              (1 : ℝ≥0∞) else 0) = 0 := fun i => by
          simp [isLeakedPw, beq_eq_false_iff_ne.mpr (h i)]
        simp [hzero]

/-- Shared evaluation lemma for a 2-query `C = ∅` environment that draws `idx ← unifFin 3`, sends
`partyIn idx` to honest party `0`, queries the adversary with `qAdv`, and outputs `check idx rep`
against an ideal functionality `F` with deterministic `init` and `onInput 0`. -/
private theorem eval_exec_party0_then_adv {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In Out BackQ BackR)
    (S : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (initSt : F.State) (partyIn : Fin 4 → In) (nextSt : Fin 4 → F.State)
    (qAdv : AdvQ) (check : Fin 4 → AdvR → Bool)
    (hinit : F.init κ ∅ = pure initSt)
    (honIn : ∀ idx, F.onInput 0 (partyIn idx) initSt = pure (none, nextSt idx)) :
    (exec F.toProtocol S ∅ (fun _ _ => do
        let idx ← ProbOracleComp.sample (ProbComp.unifFin 3)
        let _ ← queryParty (0 : Fin 2) (partyIn idx)
        let rep ← queryAdv qAdv
        return check idx rep) κ []).eval =
      (S κ ∅).init.eval.bind fun sS =>
        (ProbComp.unifFin 3).eval.bind fun idx =>
          (ProbOracleComp.runWith
            (fun q s => Machine.closeEval
              (((corruptRouter ∅ (F.toProtocol κ ∅)).handle (.inr q)).run s))
            (((S κ ∅).handle qAdv).run sS) (nextSt idx)).map fun p =>
              check idx p.1.1 := by
  simp only [exec, Machine.run, Machine.link]
  uc_norm
  have hinit_bind : ∀ (f : (execMachine F.toProtocol S κ ∅).State → PMF Bool),
      (execMachine F.toProtocol S κ ∅).init.eval.bind f =
        (S κ ∅).init.eval.bind fun sS => f (sS, initSt) := by
    intro f
    dsimp only [execMachine, liftAdversary, Machine.comp, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol]
    rw [hinit]
    uc_norm
  rw [hinit_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun idx _ => ?_
  have hstep1 : (Machine.closeProgram
      (((execMachine F.toProtocol S κ ∅).handle (.inl (0, partyIn idx))).run
        (sS, initSt))).eval =
      PMF.pure (none, ((sS, nextSt idx) : (execMachine F.toProtocol S κ ∅).State)) := by
    rw [execMachine_handle_inl_of_notMem F.toProtocol S κ ∅ (Finset.notMem_empty 0)
      (partyIn idx) (sS, initSt)]
    simp only [IdealFunctionality.toProtocol, honIn idx, StateT.run, ProbOracleComp.sample_pure,
      map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
    rfl
  have hstep2 : (Machine.closeProgram
      (((execMachine F.toProtocol S κ ∅).handle (.inr qAdv)).run
        ((sS, nextSt idx) : (execMachine F.toProtocol S κ ∅).State))).eval =
      (ProbOracleComp.runWith
        (fun q s => Machine.closeEval
          (((corruptRouter ∅ (F.toProtocol κ ∅)).handle (.inr q)).run s))
        (((S κ ∅).handle qAdv).run sS) (nextSt idx)).map
        fun p => (p.1.1, ((p.1.2, p.2) : (execMachine F.toProtocol S κ ∅).State)) := by
    rw [execMachine_handle_inr F.toProtocol S κ ∅ qAdv (sS, nextSt idx),
      Machine.closeProgram_map, ProbComp.eval_map]
    exact congrArg (PMF.map _) (closeEval_runFrom_liftNet _ _ _)
  calc
    _ = (PMF.pure (none, ((sS, nextSt idx) : (execMachine F.toProtocol S κ ∅).State))).bind
          (fun a => (Machine.closeProgram
            (((execMachine F.toProtocol S κ ∅).handle (.inr qAdv)).run a.2)).eval.bind
            fun b => PMF.pure (check idx b.1)) :=
        congrArg (fun p => p.bind fun a => (Machine.closeProgram
            (((execMachine F.toProtocol S κ ∅).handle (.inr qAdv)).run a.2)).eval.bind
            fun b => PMF.pure (check idx b.1)) hstep1
    _ = (Machine.closeProgram
          (((execMachine F.toProtocol S κ ∅).handle (.inr qAdv)).run
            ((sS, nextSt idx) : (execMachine F.toProtocol S κ ∅).State))).eval.bind
          (fun b => PMF.pure (check idx b.1)) := PMF.pure_bind _ _
    _ = _ := (congrArg (fun p => p.bind fun b => PMF.pure (check idx b.1)) hstep2).trans
          (PMF.bind_map _ _ _)

/-! ### 1. `fpake` offline password-leaking protocol (`¬ UC.Realizes`) -/

/-- Insecure PAKE protocol that leaks party `0`'s password directly on the network port. -/
def pakeLeakProto (Key : Type) :
    Protocol 2 PAKEInput (PAKEOutput Key) Unit (Option (List Bool)) := fun _ _ =>
  { State := Option (List Bool)
    init := pure none
    handle
      | .inl (i, .newSession _ pw), s =>
        if i = 0 then pure (none, some pw) else pure (none, s)
      | .inl _, s => pure (none, s)
      | .inr (), s => pure (s, s) }

/-- Call-bounded environment distinguishing `pakeLeakProto` from `fpake` under `C = ∅`: samples a
uniform password from `pwOfFin4`, opens party `0`'s session, queries the adversary port once, and
checks whether the adversary recovered the password. -/
def pakeLeakEnv (Key : Type) :
    Environment 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput Unit) (RoutedNetR (PAKEOutput Key) (Option (List Bool))) :=
  fun _ _ => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin 3)
    let _ ← queryParty (0 : Fin 2) (.newSession leakSid (pwOfFin4 idx))
    let rep ← queryAdv (.inr ())
    return isLeakedPw (pwOfFin4 idx) rep

/-- `pakeLeakEnv` uses at most 3 calls in total (1 coin sample + 2 queries). -/
theorem pakeLeakEnv_polyBounded (Key : Type) :
    (pakeLeakEnv Key).PolyBounded (Polynomial.C 3) := by
  intro κ z
  rw [Polynomial.eval_C, show (3 : ℕ) = 1 + (1 + (1 + 0)) by norm_num]
  refine (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 3)).bind fun idx => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inl (0, PAKEInput.newSession leakSid (pwOfFin4 idx))))).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inr (Sum.inr ())))).bind fun rep => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- In the real execution `(pakeLeakProto, dummyAdversary)`, `pakeLeakEnv` outputs `true` with
probability `1`. -/
private theorem eval_exec_pakeLeakProto (Key : Type) (κ : ℕ) :
    (exec (pakeLeakProto Key)
      (dummyAdversary 2 (RoutedNetQ 2 PAKEInput Unit)
        (RoutedNetR (PAKEOutput Key) (Option (List Bool))))
      ∅ (pakeLeakEnv Key) κ []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, pakeLeakEnv]
  uc_norm
  simp only [corruptRouter, pakeLeakProto, routeNet, Finset.notMem_empty, ↓reduceIte,
    StateT.run, Functor.map, StateT.map, pure_bind, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, isLeakedPw, beq_self_eq_true, PMF.bind_const]

/-- Single-session `fpake` state under `C = ∅` with party `0` registered on `leakSid`. -/
private def pakeSingleState {Key : Type} (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (k? : Option Key) : PAKEState Key :=
  ({ secParam := κ, corrupt0 := false, corrupt1 := false } : PAKEState Key).setRecord 0 leakSid
    { password := pw, status := st, key := k? }

private theorem pakeSingleState_getRecord {Key : Type} (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (k? : Option Key) (p : Fin 2) (sid : PAKESessionId) :
    (pakeSingleState κ pw st k?).getRecord p sid =
      if p = 0 ∧ sid = leakSid then some { password := pw, status := st, key := k? } else none := by
  simp [pakeSingleState, PAKEState.getRecord, PAKEState.setRecord,
    Cslib.ForMathlib.List.lookup_upsertAssoc, PAKESessionKey.mk.injEq]

private theorem pakeSingleState_setRecord_self {Key : Type} (κ : ℕ) (pw : List Bool)
    (st st' : PAKEStatus) (k? k?' : Option Key) :
    (pakeSingleState κ pw st k?).setRecord 0 leakSid
      { password := pw, status := st', key := k?' } =
      pakeSingleState κ pw st' k?' := by
  simp [pakeSingleState, PAKEState.setRecord, Cslib.ForMathlib.List.upsertAssoc]

private theorem pakeSingleState_freshPartnerKey {Key : Type} (κ : ℕ) (pw pw' : List Bool)
    (st : PAKEStatus) (k? : Option Key) :
    (pakeSingleState κ pw st k?).freshPartnerKey 0 leakSid pw' = none := by
  rw [PAKEState.freshPartnerKey, pakeSingleState_getRecord]
  simp [PAKEState.isCorrupt, pakeSingleState, PAKEState.setRecord]

private noncomputable def fpakeNetStep {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key) :=
  Machine.closeEval (((corruptRouter ∅ ((fpake sampleKey).toProtocol κ ∅)).handle (.inr q)).run s)

private theorem fpakeNetStep_inl {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (i : Fin 2) (x : PAKEInput) (s : PAKEState Key) :
    fpakeNetStep sampleKey κ (.inl (i, x)) s = PMF.pure (.inl none, s) :=
  closeEval_corruptRouter_inr_inl_notMem ∅
    ((fpake sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x s

private theorem fpakeNetStep_inr {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (bq : PAKEBackQ Key) (s : PAKEState Key) :
    fpakeNetStep sampleKey κ (.inr bq) s =
      (fpakeOnBackdoor sampleKey bq s).eval.map fun (r, s') => (.inr r, s') := by
  have h := closeEval_corruptRouter_inr_inr ∅ ((fpake sampleKey).toProtocol κ ∅) bq s
  exact h.trans (congrArg (PMF.map _) (Machine.closeEval_sample _))

/-- On a closed single-session `fpake` state (`st ≠ .fresh ∨ k?.isSome`), every backdoor step
factors through a password-independent law on `(reply, nextStatus, nextKey?)` whose support stays
closed. -/
private theorem fpakeOnBackdoor_closed_factor {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (bq : PAKEBackQ Key) (st : PAKEStatus) (k? : Option Key)
    (hc : st ≠ .fresh ∨ k?.isSome = true) :
    ∃ μ : PMF (PAKEBackR × PAKEStatus × Option Key),
      (∀ x ∈ μ.support, x.2.1 ≠ .fresh ∨ x.2.2.isSome = true) ∧
      ∀ pw, (fpakeOnBackdoor sampleKey bq (pakeSingleState κ pw st k?)).eval =
        μ.map fun x => (x.1, pakeSingleState κ pw x.2.1 x.2.2) := by
  cases bq with
  | listSessions =>
    refine ⟨PMF.pure (.sessionList [({ party := 0, sid := leakSid }, ⟨st, k?.isSome⟩)], st, k?),
      fun x hx => by simp only [PMF.mem_support_pure_iff] at hx; subst hx; exact hc, fun pw => ?_⟩
    simp [fpakeOnBackdoor, pakeSingleState, PAKEState.sessionViews, PAKEState.setRecord,
      Cslib.ForMathlib.List.upsertAssoc]
  | readSession sid p =>
    refine ⟨PMF.pure (.sessionView (if p = 0 ∧ sid = leakSid then some ⟨st, k?.isSome⟩ else none),
        st, k?),
      fun x hx => by simp only [PMF.mem_support_pure_iff] at hx; subst hx; exact hc, fun pw => ?_⟩
    simp [fpakeOnBackdoor, PAKEState.getView, pakeSingleState_getRecord]
  | testPwd sid p g =>
    have hguard : (st == .fresh && k?.isNone) = false := testGuard_eq_false_of_closed hc
    refine ⟨PMF.pure (.testResult false, st, k?),
      fun x hx => by simp only [PMF.mem_support_pure_iff] at hx; subst hx; exact hc, fun pw => ?_⟩
    simp only [fpakeOnBackdoor, pakeSingleState_getRecord]
    split_ifs <;> simp [hguard]
  | newKey sid p chosen? =>
    by_cases hps : p = 0 ∧ sid = leakSid
    · rcases hps with ⟨rfl, rfl⟩
      cases k? with
      | some k =>
        refine ⟨PMF.pure (.keyDelivered (some ⟨st, true⟩), st, some k),
          fun x hx => by simp only [PMF.mem_support_pure_iff] at hx; subst hx; exact hc,
          fun pw => ?_⟩
        simp [fpakeOnBackdoor, pakeSingleState_getRecord]
      | none =>
        cases st with
        | fresh => simp at hc
        | interrupted =>
          refine ⟨(sampleKey κ).eval.map fun k =>
              (.keyDelivered (some ⟨.interrupted, true⟩), .interrupted, some k),
            fun x hx => by
              simp only [PMF.mem_support_map_iff] at hx
              rcases hx with ⟨k, _, rfl⟩; exact Or.inr rfl,
            fun pw => ?_⟩
          have hsec : (pakeSingleState (Key := Key) κ pw .interrupted none).secParam = κ := rfl
          simp [fpakeOnBackdoor, pakeSingleState_getRecord, pakeSingleState_setRecord_self,
            hsec, PMF.map, Function.comp_def]
        | compromised =>
          cases chosen? with
          | some k =>
            refine ⟨PMF.pure (.keyDelivered (some ⟨.compromised, true⟩), .compromised, some k),
              fun x hx => by simp only [PMF.mem_support_pure_iff] at hx; subst hx; exact Or.inr rfl,
              fun pw => ?_⟩
            simp [fpakeOnBackdoor, pakeSingleState_getRecord, pakeSingleState_setRecord_self]
          | none =>
            refine ⟨(sampleKey κ).eval.map fun k =>
                (.keyDelivered (some ⟨.compromised, true⟩), .compromised, some k),
              fun x hx => by
                simp only [PMF.mem_support_map_iff] at hx
                rcases hx with ⟨k, _, rfl⟩; exact Or.inr rfl,
              fun pw => ?_⟩
            have hsec : (pakeSingleState (Key := Key) κ pw .compromised none).secParam = κ := rfl
            simp [fpakeOnBackdoor, pakeSingleState_getRecord, pakeSingleState_setRecord_self,
              hsec, PMF.map, Function.comp_def]
    · refine ⟨PMF.pure (.keyDelivered none, st, k?),
        fun x hx => by simp only [PMF.mem_support_pure_iff] at hx; subst hx; exact hc, fun pw => ?_⟩
      simp [fpakeOnBackdoor, pakeSingleState_getRecord, hps]

/-- Rewrite the password inside a single-session `fpake` state while keeping `(st, k?)`. -/
private def pakeSwapPw {Key : Type} (pw₂ : List Bool) (s : PAKEState Key) : PAKEState Key :=
  match s.getRecord 0 leakSid with
  | some rec => pakeSingleState s.secParam pw₂ rec.status rec.key
  | none => s

private theorem pakeSwapPw_singleState {Key : Type} (κ : ℕ) (pw₁ pw₂ : List Bool)
    (st : PAKEStatus) (k? : Option Key) :
    pakeSwapPw pw₂ (pakeSingleState κ pw₁ st k?) = pakeSingleState κ pw₂ st k? := by
  rw [pakeSwapPw, pakeSingleState_getRecord]
  simp only [and_self, ↓reduceIte]
  rfl

/-- Invariant asserting that `s` is a closed single-session `fpake` state holding `pw₁`. -/
private def pakeClosedInv {Key : Type} (κ : ℕ) (pw₁ : List Bool) (s : PAKEState Key) : Prop :=
  ∃ st k?, (st ≠ .fresh ∨ k?.isSome = true) ∧ s = pakeSingleState κ pw₁ st k?

/-- Once `(0, leakSid)` is closed (`status ≠ .fresh ∨ key.isSome`), `fpake`'s backdoor output
distribution on any network program is completely independent of the stored password. -/
private theorem fpake_closed_output_indep {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (pw₁ pw₂ : List Bool) (st : PAKEStatus) (k? : Option Key)
    (hclosed : st ≠ .fresh ∨ k?.isSome = true) :
    (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) prog
      (pakeSingleState κ pw₁ st k?)).map Prod.fst =
    (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) prog
      (pakeSingleState κ pw₂ st k?)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (fpakeNetStep sampleKey κ) (fpakeNetStep sampleKey κ)
    (fun s => PMF.pure (pakeSwapPw pw₂ s)) (pakeClosedInv κ pw₁)
    (fun q s hs a s' hmem => by
      rcases hs with ⟨st₀, k₀?, hc₀, rfl⟩
      rcases q with ⟨i, x⟩ | bq
      · rw [fpakeNetStep_inl, PMF.mem_support_pure_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨_, rfl⟩
        exact ⟨st₀, k₀?, hc₀, rfl⟩
      · obtain ⟨μ, hμ, hfac⟩ := fpakeOnBackdoor_closed_factor sampleKey κ bq st₀ k₀? hc₀
        rw [fpakeNetStep_inr, hfac pw₁, PMF.map_comp, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨x, hx, heq⟩
        rcases Prod.mk.inj heq with ⟨_, rfl⟩
        exact ⟨x.2.1, x.2.2, hμ x hx, rfl⟩)
    (fun q s hs => by
      rcases hs with ⟨st₀, k₀?, hc₀, rfl⟩
      rw [PMF.pure_bind, pakeSwapPw_singleState]
      rcases q with ⟨i, x⟩ | bq
      · rw [fpakeNetStep_inl, fpakeNetStep_inl]
        simp [pakeSwapPw_singleState]
      · obtain ⟨μ, _, hfac⟩ := fpakeOnBackdoor_closed_factor sampleKey κ bq st₀ k₀? hc₀
        rw [fpakeNetStep_inr, fpakeNetStep_inr, hfac pw₁, hfac pw₂]
        simp [PMF.map, Function.comp_def, pakeSwapPw_singleState])
    prog (pakeSingleState κ pw₁ st k?) ⟨st, k?, hclosed, rfl⟩
  simpa [pakeSwapPw_singleState] using hsim

/-- `newKey` step bound for `fpake_fresh_sum_le_two`: once a fresh session draws a key, the
continuation is password-independent by `fpake_closed_output_indep`, so the 4-password sum is at
most `1 ≤ 2`. -/
private theorem fpake_fresh_newKey_sum_le_two {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (chosen? : Option Key)
    (cont : RoutedNetR (PAKEOutput Key) PAKEBackR →
      ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (f : α → Fin 4 → Bool)
    (hf : ∀ a, ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) ≤ 1) :
    ∑ i : Fin 4, ((fpakeOnBackdoor sampleKey (.newKey leakSid 0 chosen?)
      (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
      (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
        fun p => f p.1 i) true ≤ 2 := by
  let contK := cont (.inr (.keyDelivered (some ⟨.fresh, true⟩)))
  have hstep : ∀ i : Fin 4,
      ((fpakeOnBackdoor sampleKey (.newKey leakSid 0 chosen?)
        (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
          fun p => f p.1 i) true =
      ∑' k : Key, (sampleKey κ).eval k *
        (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) contK
          (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map
            fun a => f a i) true := by
    intro i
    have hsec : (pakeSingleState (Key := Key) κ (pwOfFin4 i) .fresh none).secParam = κ := rfl
    simp only [fpakeOnBackdoor, pakeSingleState_getRecord, and_self, ↓reduceIte,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, pakeSingleState_freshPartnerKey,
      pakeSingleState_setRecord_self, PAKEPartyRecord.toView_mk, hsec, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    refine tsum_congr fun k => congrArg ((sampleKey κ).eval k * ·) ?_
    have hind := fpake_closed_output_indep sampleKey κ contK
      (pwOfFin4 i) (pwOfFin4 0) .fresh (some k) (Or.inr rfl)
    have hcomp : (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) contK
        (pakeSingleState κ (pwOfFin4 i) .fresh (some k))).map (fun p => f p.1 i) =
        ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) contK
          (pakeSingleState κ (pwOfFin4 i) .fresh (some k))).map Prod.fst).map fun a => f a i := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, hind]
  simp_rw [hstep]
  have hswap : ∑ i : Fin 4, ∑' k : Key, (sampleKey κ).eval k *
      (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) contK
        (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map fun a => f a i) true =
      ∑' k : Key, (sampleKey κ).eval k *
        ∑ i : Fin 4, (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) contK
          (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map
            fun a => f a i) true := by
    simp only [Fin.sum_univ_four, ← tsum_add, mul_add]
  rw [hswap]
  calc
    ∑' k : Key, (sampleKey κ).eval k *
        ∑ i : Fin 4, (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) contK
          (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map fun a => f a i) true
        ≤ ∑' k : Key, (sampleKey κ).eval k * 1 :=
          tsum_le_tsum fun k => by gcongr; exact sum_map_eq_true_le_one _ f hf
    _ = 1 := by simp [PMF.tsum_coe]
    _ ≤ 2 := by norm_num

/-- `testPwd` step bound for `fpake_fresh_sum_le_two`: at most one `i : Fin 4` matches the guess
`g`, and on all remaining passwords the session transitions to `.interrupted` where the
continuation is password-independent (`fpake_closed_output_indep`), giving sum `≤ 1 + 1 = 2`. -/
private theorem fpake_fresh_testPwd_sum_le_two {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (g : List Bool)
    (cont : RoutedNetR (PAKEOutput Key) PAKEBackR →
      ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (f : α → Fin 4 → Bool)
    (hf : ∀ a, ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) ≤ 1) :
    ∑ i : Fin 4, ((fpakeOnBackdoor sampleKey (.testPwd leakSid 0 g)
      (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
      (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
        fun p => f p.1 i) true ≤ 2 := by
  let μMiss : PMF α :=
    (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr (.testResult false)))
      (pakeSingleState κ (pwOfFin4 0) .interrupted none)).map Prod.fst
  have hmiss : ∀ i : Fin 4, pwOfFin4 i ≠ g →
      ((fpakeOnBackdoor sampleKey (.testPwd leakSid 0 g)
        (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
          fun p => f p.1 i) true = (μMiss.map fun a => f a i) true := by
    intro i hne
    have hbeq : (g == pwOfFin4 i) = false := beq_eq_false_iff_ne.mpr hne.symm
    simp only [fpakeOnBackdoor, pakeSingleState_getRecord, and_self, ↓reduceIte,
      beq_self_eq_true, Option.isNone_none, Bool.and_self, hbeq, Bool.false_eq_true,
      pakeSingleState_setRecord_self, ProbComp.eval_pure, PMF.pure_bind]
    have hind := fpake_closed_output_indep sampleKey κ (cont (.inr (.testResult false)))
      (pwOfFin4 i) (pwOfFin4 0) .interrupted none (Or.inl (by decide))
    have hcomp : (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
        (cont (.inr (.testResult false)))
        (pakeSingleState κ (pwOfFin4 i) .interrupted none)).map (fun p => f p.1 i) =
        ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr (.testResult false)))
          (pakeSingleState κ (pwOfFin4 i) .interrupted none)).map Prod.fst).map
          fun a => f a i := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, hind]
  calc
    ∑ i : Fin 4, ((fpakeOnBackdoor sampleKey (.testPwd leakSid 0 g)
        (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
          fun p => f p.1 i) true
        ≤ ∑ i : Fin 4,
            ((if pwOfFin4 i = g then (1 : ℝ≥0∞) else 0) + (μMiss.map fun a => f a i) true) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases heq : pwOfFin4 i = g
          · simp only [heq, ↓reduceIte]
            exact (PMF.coe_le_one _ true).trans le_self_add
          · simp only [heq, ↓reduceIte, zero_add, hmiss i heq, le_rfl]
    _ = (∑ i : Fin 4, if pwOfFin4 i = g then (1 : ℝ≥0∞) else 0) +
          ∑ i : Fin 4, (μMiss.map fun a => f a i) true := Finset.sum_add_distrib
    _ ≤ 1 + 1 := by
      refine add_le_add ?_ (sum_map_eq_true_le_one μMiss f hf)
      by_cases h : ∃ j : Fin 4, pwOfFin4 j = g
      · rcases h with ⟨j, hj⟩
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          have hne : pwOfFin4 i ≠ g := fun hi => hij (pwOfFin4_injective (hi.trans hj.symm))
          simp [hne]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · push Not at h; simp [h]
    _ = 2 := by norm_num

/-- Single-online-guess bound for `fpake` under `C = ∅`: for any network program `prog` and any
1-hot predicate `f : α → Fin 4 → Bool`, summing the success probabilities over the 4 passwords
`pwOfFin4 i` yields at most `2`. -/
private theorem fpake_fresh_sum_le_two {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (f : α → Fin 4 → Bool)
    (hf : ∀ a, ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) ≤ 1) :
    ∑ i : Fin 4, ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) prog
      (pakeSingleState κ (pwOfFin4 i) .fresh none)).map fun p => f p.1 i) true ≤ 2 := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    have h := sum_map_eq_true_le_one (PMF.pure a) f hf
    simpa [ProbOracleComp.runWith_pure] using h.trans (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  | sample_bind m cont ih =>
    simp_rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_unifFin,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ x : Fin (m + 1), ∑ i : Fin 4, ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
            (cont x) (pakeSingleState κ (pwOfFin4 i) .fresh none)).map fun p => f p.1 i) true
          ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _x : Fin (m + 1), (2 : ℝ≥0∞) := by
            gcongr with x; exact ih x
      _ = 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
            (ENNReal.natCast_ne_top _), one_mul]
  | query_bind q cont ih =>
    simp_rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rcases q with ⟨p, x⟩ | bq
    · simp_rw [fpakeNetStep_inl, PMF.pure_bind]
      exact ih (.inl none)
    · simp_rw [fpakeNetStep_inr, PMF.bind_map, Function.comp_def]
      cases bq with
      | listSessions =>
        have hv : ∀ i : Fin 4,
            (pakeSingleState (Key := Key) κ (pwOfFin4 i) .fresh none).sessionViews =
            [({ party := 0, sid := leakSid }, ⟨.fresh, false⟩)] := fun i => by
          simp [pakeSingleState, PAKEState.sessionViews, PAKEState.setRecord,
            Cslib.ForMathlib.List.upsertAssoc]
        simp_rw [fpakeOnBackdoor, ProbComp.eval_pure, PMF.pure_bind, hv]
        exact ih _
      | readSession sid p =>
        have hv : ∀ i : Fin 4,
            (pakeSingleState (Key := Key) κ (pwOfFin4 i) .fresh none).getView p sid =
            if p = 0 ∧ sid = leakSid then some ⟨.fresh, false⟩ else none := fun i => by
          simp [PAKEState.getView, pakeSingleState_getRecord]
        simp_rw [fpakeOnBackdoor, ProbComp.eval_pure, PMF.pure_bind, hv]
        exact ih _
      | newKey sid p chosen? =>
        by_cases hps : p = 0 ∧ sid = leakSid
        · rcases hps with ⟨rfl, rfl⟩
          exact fpake_fresh_newKey_sum_le_two sampleKey κ chosen? cont f hf
        · simp only [fpakeOnBackdoor, pakeSingleState_getRecord, hps, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind]
          exact ih _
      | testPwd sid p g =>
        by_cases hps : p = 0 ∧ sid = leakSid
        · rcases hps with ⟨rfl, rfl⟩
          exact fpake_fresh_testPwd_sum_le_two sampleKey κ g cont f hf
        · simp only [fpakeOnBackdoor, pakeSingleState_getRecord, hps, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind]
          exact ih _

/-- For **every** simulator `S` and every security parameter `κ`, `pakeLeakEnv` succeeds in
`(fpake sampleKey, S)` with probability at most `1 / 2`. -/
private theorem succProbability_exec_fpake_pakeLeakEnv_le {Key : Type}
    (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 PAKEInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR
      (RoutedNetQ 2 PAKEInput Unit) (RoutedNetR (PAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    Game.succProbability
      (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval ≤ 1 / 2 := by
  have heval := eval_exec_party0_then_adv (fpake sampleKey) S κ
    { secParam := κ, corrupt0 := false, corrupt1 := false }
    (fun idx => .newSession leakSid (pwOfFin4 idx))
    (fun idx => pakeSingleState κ (pwOfFin4 idx) .fresh none)
    (.inr ()) (fun idx rep => isLeakedPw (pwOfFin4 idx) rep)
    (by simp [fpake])
    (fun idx => by simp [fpake, fpakeOnInput, PAKEState.isCorrupt, PAKEState.getRecord,
      pakeSingleState])
  have hbound : (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval true ≤
      (1 / 2 : ℝ≥0∞) := by
    unfold pakeLeakEnv
    rw [heval, PMF.bind_apply]
    calc
      ∑' sS, (S κ ∅).init.eval sS *
          ((ProbComp.unifFin 3).eval.bind fun idx =>
            (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
              (((S κ ∅).handle (.inr ())).run sS)
              (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map fun p =>
                isLeakedPw (pwOfFin4 idx) p.1.1) true
          ≤ ∑' sS, (S κ ∅).init.eval sS * (1 / 2 : ℝ≥0∞) := by
            refine tsum_le_tsum fun sS => ?_
            gcongr
            simp only [ProbComp.eval_unifFin, PMF.bind_apply, PMF.uniformOfFintype_apply,
              Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
            have hsum := fpake_fresh_sum_le_two sampleKey κ (((S κ ∅).handle (.inr ())).run sS)
              (fun a i => isLeakedPw (pwOfFin4 i) a.1)
              (fun a => sum_indicator_isLeakedPw_le_one a.1)
            calc
              (4 : ℝ≥0∞)⁻¹ * ∑ idx : Fin 4,
                  ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                    (((S κ ∅).handle (.inr ())).run sS)
                    (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map fun p =>
                      isLeakedPw (pwOfFin4 idx) p.1.1) true
                  ≤ (4 : ℝ≥0∞)⁻¹ * 2 := by gcongr
              _ = (1 / 2 : ℝ≥0∞) := by
                rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                  ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                  mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
                  mul_one, one_div]
      _ = (1 / 2 : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono (by finiteness) hbound).trans_eq (by
    rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])

/-- For **every** simulator `S` and every `κ`, `pakeLeakEnv` distinguishes `pakeLeakProto` from
`fpake sampleKey` with advantage at least `1 / 2`. -/
theorem advantage_pakeLeakProto_fpake_ge {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 PAKEInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR
      (RoutedNetQ 2 PAKEInput Unit) (RoutedNetR (PAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    (1 / 2 : ℝ≥0) ≤ Cslib.Crypto.Protocols.UC.advantage
      (pakeLeakProto Key) (fpake sampleKey).toProtocol
      (dummyAdversary 2 _ _) S ∅ (pakeLeakEnv Key) κ [] := by
  have hreal := eval_exec_pakeLeakProto Key κ
  have hideal := succProbability_exec_fpake_pakeLeakEnv_le sampleKey S κ
  rw [Cslib.Crypto.Protocols.UC.advantage, ← NNReal.coe_le_coe, Game.coe_advantage, hreal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat]
  have hle : (Game.succProbability
      (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval : ℝ) ≤ 1 / 2 := by
    exact_mod_cast hideal
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- `pakeLeakProto` does not UC-realize `fpake sampleKey` (distinguishing advantage `≥ 1 / 2`
against every simulator). -/
theorem not_realizes_fpake_pakeLeakProto {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    ¬ Cslib.Crypto.Protocols.UC.Realizes (pakeLeakProto Key) (fpake sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hbound⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hneg, hle⟩ := hbound (Polynomial.C 3)
  have hge : ∀ κ, (1 / 2 : ℝ≥0) ≤ ν κ := fun κ =>
    (advantage_pakeLeakProto_fpake_ge sampleKey S κ).trans
      (hle ∅ (pakeLeakEnv Key) (pakeLeakEnv_polyBounded Key) κ [])
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall hge) hneg

/-! ### 2. `fapake` raw-verifier-leaking protocol (`¬ UC.Realizes`) -/

/-- Insecure aPAKE protocol that leaks the raw password directly on the network port upon
`storePwdFile` (raw unmasked verifier) or `clientSession`. -/
def apakeLeakProto (Key : Type) :
    Protocol 2 APAKEInput (APAKEOutput Key) Unit (Option (List Bool)) := fun _ _ =>
  { State := Option (List Bool)
    init := pure none
    handle
      | .inl (_, .storePwdFile _ pw), _ => pure (none, some pw)
      | .inl (_, .clientSession _ _ pw), _ => pure (none, some pw)
      | .inl _, s => pure (none, s)
      | .inr (), s => pure (s, s) }

/-- Call-bounded environment distinguishing `apakeLeakProto` from `fapake` under `C = ∅`: draws a
uniform password from `pwOfFin4`, registers `leakUid` via `storePwdFile`, reads the adversary port
once, and checks whether the adversary recovered the password. -/
def apakeLeakEnv (Key : Type) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput Unit) (RoutedNetR (APAKEOutput Key) (Option (List Bool))) :=
  fun _ _ => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin 3)
    let _ ← queryParty (0 : Fin 2) (.storePwdFile leakUid (pwOfFin4 idx))
    let rep ← queryAdv (.inr ())
    return isLeakedPw (pwOfFin4 idx) rep

/-- `apakeLeakEnv` uses at most 3 calls in total. -/
theorem apakeLeakEnv_polyBounded (Key : Type) :
    (apakeLeakEnv Key).PolyBounded (Polynomial.C 3) := by
  intro κ z
  rw [Polynomial.eval_C, show (3 : ℕ) = 1 + (1 + (1 + 0)) by norm_num]
  refine (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 3)).bind fun idx => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inl (0, APAKEInput.storePwdFile leakUid (pwOfFin4 idx))))).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inr (Sum.inr ())))).bind fun rep => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- In the real execution `(apakeLeakProto, dummyAdversary)`, `apakeLeakEnv` outputs `true` with
probability `1`. -/
private theorem eval_exec_apakeLeakProto (Key : Type) (κ : ℕ) :
    (exec (apakeLeakProto Key)
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput Unit)
        (RoutedNetR (APAKEOutput Key) (Option (List Bool))))
      ∅ (apakeLeakEnv Key) κ []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, apakeLeakEnv]
  uc_norm
  simp only [corruptRouter, apakeLeakProto, routeNet, Finset.notMem_empty, ↓reduceIte,
    StateT.run, Functor.map, StateT.map, pure_bind, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, isLeakedPw, beq_self_eq_true, PMF.bind_const]

/-- Uncompromised single-file `fapake` state under `C = ∅` with no active sessions. -/
private def apakeFileState {Key : Type} (κ : ℕ) (pw : List Bool) : APAKEState Key :=
  ({ secParam := κ, serverCorrupt := false, clientCorrupt := false } : APAKEState Key).setFile
    leakUid { password := pw, compromised := false }

private noncomputable def fapakeNetStep {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) (s : APAKEState Key) :
    PMF (RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key) :=
  Machine.closeEval (((corruptRouter ∅ ((fapake sampleKey).toProtocol κ ∅)).handle (.inr q)).run s)

private theorem fapakeNetStep_inl {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) :
    fapakeNetStep sampleKey κ (.inl (i, x)) s = PMF.pure (.inl none, s) :=
  closeEval_corruptRouter_inr_inl_notMem ∅
    ((fapake sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x s

private theorem fapakeNetStep_inr {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (bq : APAKEBackQ Key) (s : APAKEState Key) :
    fapakeNetStep sampleKey κ (.inr bq) s =
      (fapakeOnBackdoor sampleKey bq s).eval.map fun (r, s') => (.inr r, s') := by
  have h := closeEval_corruptRouter_inr_inr ∅ ((fapake sampleKey).toProtocol κ ∅) bq s
  exact h.trans (congrArg (PMF.map _) (Machine.closeEval_sample _))

private theorem fapakeOnBackdoor_apakeFileState {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (pw₁ pw₂ : List Bool) (bq : APAKEBackQ Key) :
    ∃ r : APAKEBackR,
      fapakeOnBackdoor sampleKey bq (apakeFileState κ pw₁) = pure (r, apakeFileState κ pw₁) ∧
      fapakeOnBackdoor sampleKey bq (apakeFileState κ pw₂) = pure (r, apakeFileState κ pw₂) := by
  have hgetFile (pw : List Bool) (uid : APAKEUserId) :
      (apakeFileState (Key := Key) κ pw).getFile uid =
        if uid = leakUid then some { password := pw, compromised := false } else none := by
    simp [apakeFileState, APAKEState.getFile, APAKEState.setFile,
      Cslib.ForMathlib.List.lookup_upsertAssoc]
  have hgetRec (pw : List Bool) (p : Fin 2) (sid : PAKESessionId) :
      (apakeFileState (Key := Key) κ pw).getRecord p sid = none := by
    simp [apakeFileState, APAKEState.getRecord, APAKEState.setFile]
  cases bq with
  | listPendingRegs =>
    refine ⟨.pendingRegList [], ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.pendingRegViews, APAKEState.setFile]
  | readPendingReg uid =>
    refine ⟨.pendingRegStatus none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.getPendingReg, APAKEState.setFile]
  | deliverRegister uid =>
    refine ⟨.regDelivered false, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.getPendingReg, APAKEState.setFile]
  | listFiles =>
    refine ⟨.fileList [(leakUid, false)], ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.fileViews, APAKEState.setFile,
        Cslib.ForMathlib.List.upsertAssoc]
  | listSessions =>
    refine ⟨.sessionList [], ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.sessionViews, APAKEState.setFile]
  | readFile uid =>
    refine ⟨.fileStatus (if uid = leakUid then some false else none), ?_, ?_⟩ <;>
      · simp only [fapakeOnBackdoor, hgetFile]; split_ifs <;> rfl
  | readSession sid p =>
    refine ⟨.sessionView none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, APAKEState.getView, hgetRec]
  | stealPwdFile uid =>
    refine ⟨.fileStatus none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.setFile]
  | offlineTestPwd uid g =>
    refine ⟨.testResult false, ?_, ?_⟩ <;>
      · simp only [fapakeOnBackdoor, hgetFile]; split_ifs <;> simp
  | testPwd sid p g =>
    refine ⟨.testResult false, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, hgetRec]
  | impersonate sid uid =>
    refine ⟨.testResult false, ?_, ?_⟩ <;>
      · simp only [fapakeOnBackdoor, hgetFile, hgetRec]; split_ifs <;> simp
  | abort sid p =>
    refine ⟨.keyDelivered none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, hgetRec]
  | newKey sid p chosen? =>
    refine ⟨.keyDelivered none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, hgetRec]

/-- On an uncompromised single-file `fapake` state under `C = ∅` with no sessions, every backdoor
query leaves the state unchanged and returns a reply completely independent of `pw`. -/
private theorem fapake_uncompromised_output_indep {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (pw₁ pw₂ : List Bool) :
    (ProbOracleComp.runWith (fapakeNetStep sampleKey κ) prog
      (apakeFileState κ pw₁)).map Prod.fst =
    (ProbOracleComp.runWith (fapakeNetStep sampleKey κ) prog
      (apakeFileState κ pw₂)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (fapakeNetStep sampleKey κ) (fapakeNetStep sampleKey κ)
    (fun _ => PMF.pure (apakeFileState κ pw₂)) (fun s => s = apakeFileState κ pw₁)
    (fun q s hs a s' hmem => by
      subst hs
      rcases q with ⟨i, x⟩ | bq
      · rw [fapakeNetStep_inl, PMF.mem_support_pure_iff] at hmem
        exact (Prod.mk.inj hmem).2
      · obtain ⟨r, hr₁, _⟩ := fapakeOnBackdoor_apakeFileState sampleKey κ pw₁ pw₂ bq
        rw [fapakeNetStep_inr, hr₁, ProbComp.eval_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hmem
        exact (Prod.mk.inj hmem).2)
    (fun q s hs => by
      subst hs
      rw [PMF.pure_bind]
      rcases q with ⟨i, x⟩ | bq
      · rw [fapakeNetStep_inl, fapakeNetStep_inl, PMF.pure_bind]
        simp only [PMF.pure_map]
      · obtain ⟨r, hr₁, hr₂⟩ := fapakeOnBackdoor_apakeFileState sampleKey κ pw₁ pw₂ bq
        rw [fapakeNetStep_inr, fapakeNetStep_inr, hr₁, hr₂]
        simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind])
    prog (apakeFileState κ pw₁) rfl
  simpa using hsim

/-- For **every** simulator `S` and every `κ`, `apakeLeakEnv` succeeds in `(fapake sampleKey, S)`
with probability at most `1 / 4`. -/
private theorem succProbability_exec_fapake_apakeLeakEnv_le {Key : Type}
    (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR
      (RoutedNetQ 2 APAKEInput Unit) (RoutedNetR (APAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    Game.succProbability
      (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval ≤ 1 / 4 := by
  have heval := eval_exec_party0_then_adv (fapake sampleKey) S κ
    { secParam := κ, serverCorrupt := false, clientCorrupt := false }
    (fun idx => .storePwdFile leakUid (pwOfFin4 idx))
    (fun idx => apakeFileState κ (pwOfFin4 idx))
    (.inr ()) (fun idx rep => isLeakedPw (pwOfFin4 idx) rep)
    (by simp [fapake])
    (fun idx => by simp [fapake, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile,
      apakeFileState])
  have hbound : (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval true ≤
      (1 / 4 : ℝ≥0∞) := by
    unfold apakeLeakEnv
    rw [heval, PMF.bind_apply]
    calc
      ∑' sS, (S κ ∅).init.eval sS *
          ((ProbComp.unifFin 3).eval.bind fun idx =>
            (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
              (((S κ ∅).handle (.inr ())).run sS)
              (apakeFileState κ (pwOfFin4 idx))).map fun p =>
                isLeakedPw (pwOfFin4 idx) p.1.1) true
          ≤ ∑' sS, (S κ ∅).init.eval sS * (1 / 4 : ℝ≥0∞) := by
            refine tsum_le_tsum fun sS => ?_
            gcongr
            simp only [ProbComp.eval_unifFin, PMF.bind_apply, PMF.uniformOfFintype_apply,
              Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
            let μ := (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
              (((S κ ∅).handle (.inr ())).run sS) (apakeFileState κ (pwOfFin4 0))).map Prod.fst
            have hterm (idx : Fin 4) :
                ((ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
                  (((S κ ∅).handle (.inr ())).run sS)
                  (apakeFileState κ (pwOfFin4 idx))).map fun p =>
                    isLeakedPw (pwOfFin4 idx) p.1.1) true =
                (μ.map fun a => isLeakedPw (pwOfFin4 idx) a.1) true := by
              have hind := fapake_uncompromised_output_indep sampleKey κ
                (((S κ ∅).handle (.inr ())).run sS) (pwOfFin4 idx) (pwOfFin4 0)
              have hcomp : (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
                  (((S κ ∅).handle (.inr ())).run sS)
                  (apakeFileState κ (pwOfFin4 idx))).map
                    (fun p => isLeakedPw (pwOfFin4 idx) p.1.1) =
                  ((ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
                    (((S κ ∅).handle (.inr ())).run sS)
                    (apakeFileState κ (pwOfFin4 idx))).map Prod.fst).map
                    fun a => isLeakedPw (pwOfFin4 idx) a.1 := by
                rw [PMF.map_comp]; rfl
              rw [hcomp, hind]
            simp_rw [hterm]
            calc
              (4 : ℝ≥0∞)⁻¹ * ∑ idx : Fin 4, (μ.map fun a => isLeakedPw (pwOfFin4 idx) a.1) true
                  ≤ (4 : ℝ≥0∞)⁻¹ * 1 := by
                    gcongr
                    exact sum_map_eq_true_le_one μ
                      (fun a i => isLeakedPw (pwOfFin4 i) a.1)
                      (fun a => sum_indicator_isLeakedPw_le_one a.1)
              _ = (1 / 4 : ℝ≥0∞) := by rw [mul_one, one_div]
      _ = (1 / 4 : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono (by finiteness) hbound).trans_eq (by
    rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])

/-- For **every** simulator `S` and every `κ`, `apakeLeakEnv` distinguishes `apakeLeakProto` from
`fapake sampleKey` with advantage at least `3 / 4`. -/
theorem advantage_apakeLeakProto_fapake_ge {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR
      (RoutedNetQ 2 APAKEInput Unit) (RoutedNetR (APAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    (3 / 4 : ℝ≥0) ≤ Cslib.Crypto.Protocols.UC.advantage
      (apakeLeakProto Key) (fapake sampleKey).toProtocol
      (dummyAdversary 2 _ _) S ∅ (apakeLeakEnv Key) κ [] := by
  have hreal := eval_exec_apakeLeakProto Key κ
  have hideal := succProbability_exec_fapake_apakeLeakEnv_le sampleKey S κ
  rw [Cslib.Crypto.Protocols.UC.advantage, ← NNReal.coe_le_coe, Game.coe_advantage, hreal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat]
  have hle : (Game.succProbability
      (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval : ℝ) ≤ 1 / 4 := by
    exact_mod_cast hideal
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- `apakeLeakProto` does not UC-realize `fapake sampleKey` (distinguishing advantage `≥ 3 / 4`
against every simulator). -/
theorem not_realizes_fapake_apakeLeakProto {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    ¬ Cslib.Crypto.Protocols.UC.Realizes (apakeLeakProto Key) (fapake sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hbound⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hneg, hle⟩ := hbound (Polynomial.C 3)
  have hge : ∀ κ, (3 / 4 : ℝ≥0) ≤ ν κ := fun κ =>
    (advantage_apakeLeakProto_fapake_ge sampleKey S κ).trans
      (hle ∅ (apakeLeakEnv Key) (apakeLeakEnv_polyBounded Key) κ [])
  exact not_negligible_of_eventually_ge (by norm_num : (3 / 4 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall hge) hneg

/-! ### 3. External-`module` `PAKE-to-aPAKE` encoding and concrete `> 1 / 2` witnesses -/

section PAKEtoAPAKEWitnesses

open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

/-- Any `ℝ≥0` advantage satisfying `1 ≤ a + ε` with `ε < 1 / 2` strictly exceeds `1 / 2`. -/
private theorem half_lt_of_one_le_add {a ε : ℝ≥0} (hle : (1 : ℝ≥0) ≤ a + ε) (hε : ε < 1 / 2) :
    (1 / 2 : ℝ≥0) < a := by
  have hR := NNReal.coe_le_coe.mpr hle
  have hεR := NNReal.coe_lt_coe.mpr hε
  rw [← NNReal.coe_lt_coe]
  push_cast at hR hεR ⊢
  linarith

/-- `PAKEtoAPAKEHashQuery.encode` reduces cleanly from an external `module` without `import all`. -/
example :
    ({ uid := ⟨[true]⟩, salt := [false], pw := [] } : PAKEtoAPAKEHashQuery).encode =
      [true, true, false, true, false, false, false, true] :=
  rfl

/-- Two queries with identical raw bitstring concatenation `[true, false]` receive distinct
prefix-free encodings under `PAKEtoAPAKEHashQuery.encode`. -/
example :
    ({ uid := ⟨[true]⟩, salt := [false], pw := [] } : PAKEtoAPAKEHashQuery).encode ≠
      ({ uid := ⟨[true]⟩, salt := [], pw := [false] } : PAKEtoAPAKEHashQuery).encode :=
  PAKEtoAPAKEHashQuery.encode_injective.ne (by intro h; cases h)

/-- Concrete `UC.gRO` separation witness: at `κ = 128` and 128-bit RO outputs, any simulator with
budget `Polynomial.C 10` suffers distinguishing advantage strictly greater than `1/2`. -/
example
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (netSpec (List Bool) (List Bool)))
    (hS : S.PolyBounded (Polynomial.C 10)) :
    (1 / 2 : ℝ≥0) <
      gAdvantage (gRO (fun _ => 128))
        (pakeToApakeGROProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) S {0} groOfflineCheckEnv 128 [] := by
  have h := gAdvantage_pakeToApakeGRO_offlineCheck_ge
    (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) S hS 128 []
  simp only [Polynomial.eval_C, add_assoc] at h
  exact half_lt_of_one_le_add h (by norm_num)

/-- Concrete `G_oRO` (`ObservableRO.obsResource`) separation witness: at `κ = 128` and 128-bit
outputs, any raw unstamped simulator `S` with budget `Polynomial.C 10` suffers distinguishing
advantage strictly greater than `1/2` against the `.environment`-stamped `goroOfflineCheckEnv 128`,
no `PolyBounded` simulator achieves negligible advantage, and `GlobalPort.AuthEmulatesWithin` fails
for every negligible error family `ε`. -/
example
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (GOROSpec 128))
    (hS : S.PolyBounded (Polynomial.C 10))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) :
    (1 / 2 : ℝ≥0) <
      gAdvantage (goroSetup 128)
        (GlobalPort.bindTarget (GlobalPort.inside Set.univ)
          (pakeToApakeGOROProtocol 128 true (fun _ => 128) (fun _ => 128) (fun _ => 128)))
        (fapakeUniform (fun _ => 128)).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) S {0}
        (GlobalPort.bindEnv (Prod.mk .environment) (goroOfflineCheckEnvAuth 128)) 128 [] ∧
      ¬ Negligible (fun κ =>
        gAdvantage (goroSetup 128)
          (GlobalPort.bindTarget (GlobalPort.inside Set.univ)
            (pakeToApakeGOROProtocol 128 true (fun _ => 128) (fun _ => 128) (fun _ => 128)))
          (fapakeUniform (fun _ => 128)).toGlobalProtocol
          (gDummyAdversary 2 _ _ _) S {0}
          (GlobalPort.bindEnv (Prod.mk .environment) (goroOfflineCheckEnvAuth 128)) κ []) ∧
      ¬ GlobalPort.AuthEmulatesWithin (goroSetup 128) ProgrammableRO.Position.party
          (pakeToApakeGOROProtocol 128 true (fun _ => 128) (fun _ => 128) (fun _ => 128))
          (fapakeUniform (fun _ => 128)).toGlobalProtocol g ε := by
  have h := gAdvantage_pakeToApakeGORO_offlineCheck_ge 128 true
    (fun _ => 128) (fun _ => 128) (fun _ => 128) S hS 128 []
  simp only [Polynomial.eval_C, add_assoc] at h
  exact ⟨half_lt_of_one_le_add h (by norm_num),
    not_negligible_gAdvantage_pakeToApakeGORO_offlineCheck 128 (by decide) true _ _ _ S hS,
    not_authEmulatesWithin_pakeToApakeGORO 128 (by decide) true _ _ _ g ε hε⟩

/-- Negative boundary witness for raw vs. authenticated `G_oRO` ports: on raw `GOROSpec`, an
unstamped caller can forge `.component ⟨(), none⟩` to read `obsLog ()` via `obsObserve` and forge
`.component ⟨(), some 0⟩` to bypass `crossSessionLog`, whereas `.environment` and every caller in
`GlobalPort.access Set.univ Position.party C` receive `obsObserve = none`. -/
example (C : Finset (Fin 2))
    (c : ↥(GlobalPort.access (Set.univ : Set (ProgrammableRO.Position Unit 2))
      ProgrammableRO.Position.party C))
    (s : ObservableRO.ObsState Unit (GOROVal 128)) :
    ObservableRO.obsObserve (.component (⟨(), none⟩ : ProgrammableRO.Position Unit 2)) s =
        some (s.obsLog ()) ∧
      ObservableRO.crossSessionLog (n := 2) (.component ⟨(), some 0⟩) () = false ∧
      ObservableRO.obsObserve (.environment : GlobalPort.Caller (ProgrammableRO.Position Unit 2))
        s = none ∧
      ObservableRO.obsObserve c.val s = none :=
  ⟨rfl, ObservableRO.crossSessionLog_component_same () (some 0), rfl,
    ObservableRO.obsObserve_access Set.univ C c s⟩

/-- Concrete stolen-verifier separation witness: at `κ = 128`, any local simulator with budget
`Polynomial.C 10` suffers distinguishing advantage strictly greater than `1/2` on `C = {1}`. -/
example
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (hS : S.PolyBounded (Polynomial.C 10)) :
    (1 / 2 : ℝ≥0) <
      advantage
        (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toProtocol
        (dummyAdversary 2 _ _) S {1} (stolenVerifierImpersonateEnv (fun _ => 128)) 128 [] := by
  have h := advantage_pakeToApakeLocal_stolenVerifier_ge
    (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) S hS 128 []
  simp only [Polynomial.eval_C] at h
  exact half_lt_of_one_le_add h (by norm_num)

end PAKEtoAPAKEWitnesses

/-! ### 4. `APAKEState.freshPartnerOutcome` and `fapakeStaticOnInput` boundary witnesses -/

section APAKEBoundaryWitnesses

open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

private theorem pakeSessionKey_one_ne_zero (sid : PAKESessionId) :
    ({ party := 1, sid := sid } : PAKESessionKey) ≠ { party := 0, sid := sid } := by
  intro h
  have hp : (1 : Fin 2) = 0 := congrArg PAKESessionKey.party h
  exact absurd hp (by decide)

/-- Regression witness for `APAKEState.freshPartnerOutcome`: when honest client `(1, sid)` is
`fresh` with matching `(uid, pw)` and was already aborted (`outcome = some .abort`), honest server
`(0, sid)` receives `none` (sample a fresh independent key) rather than propagating `.abort`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let srvRec : APAKESessionRecord (List Bool) := { uid := uid, password := none }
    let clRec : APAKESessionRecord (List Bool) :=
      { uid := uid, password := some pw, status := .fresh, outcome := some .abort }
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := pw, compromised := false })]
        sessions := [({ party := 0, sid := sid }, srvRec), ({ party := 1, sid := sid }, clRec)] }
    st.freshPartnerOutcome 0 sid srvRec = none := by
  simp [APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, APAKEState.getRecord,
    APAKEState.sessionPassword, APAKEState.getFile, partner, List.lookup_cons,
    beq_eq_false_iff_ne.mpr (pakeSessionKey_one_ne_zero ⟨[false]⟩)]

/-- Matching honest `fresh` partner with a delivered key still reuses that key verbatim. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let k : List Bool := [true, true, false]
    let srvRec : APAKESessionRecord (List Bool) := { uid := uid, password := none }
    let clRec : APAKESessionRecord (List Bool) :=
      { uid := uid, password := some pw, status := .fresh, outcome := some (.key k) }
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := pw, compromised := false })]
        sessions := [({ party := 0, sid := sid }, srvRec), ({ party := 1, sid := sid }, clRec)] }
    st.freshPartnerOutcome 0 sid srvRec = some (.key k) := by
  simp [APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, APAKEState.getRecord,
    APAKEState.sessionPassword, APAKEState.getFile, partner, List.lookup_cons,
    beq_eq_false_iff_ne.mpr (pakeSessionKey_one_ne_zero ⟨[false]⟩)]

/-- Mismatched-password partner still yields `some .abort`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let srvRec : APAKESessionRecord (List Bool) := { uid := uid, password := none }
    let clRec : APAKESessionRecord (List Bool) :=
      { uid := uid, password := some [false], status := .fresh, outcome := none }
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := [true], compromised := false })]
        sessions := [({ party := 0, sid := sid }, srvRec), ({ party := 1, sid := sid }, clRec)] }
    st.freshPartnerOutcome 0 sid srvRec = some .abort := by
  simp [APAKEState.freshPartnerOutcome, APAKEState.isCorrupt, APAKEState.getRecord,
    APAKEState.sessionPassword, APAKEState.getFile, partner, List.lookup_cons,
    beq_eq_false_iff_ne.mpr (pakeSessionKey_one_ne_zero ⟨[false]⟩)]

/-- `fapakeStaticOnInput` ignores `compromiseFile` on honest server `0`, whereas `fapakeOnInput`
flips the file's `compromised` bit to `true`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let st : APAKEState (List Bool) :=
      { secParam := 128
        serverCorrupt := false
        clientCorrupt := false
        files := [(uid, { password := [false, true], compromised := false })] }
    fapakeStaticOnInput 0 (.compromiseFile uid) st = (none, st) ∧
      (fapakeOnInput 0 (.compromiseFile uid) st).2.getFile uid =
        some { password := [false, true], compromised := true } := by
  refine ⟨rfl, ?_⟩
  simp [fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile, APAKEState.setFile,
    Cslib.ForMathlib.List.lookup_upsertAssoc]

/-- `findHashPreimage` extracts the matching password from a concrete RO cache without
`import all`. -/
example :
    let q : PAKEtoAPAKEHashQuery := { uid := ⟨[true]⟩, salt := [false], pw := [true, true] }
    findHashPreimage ⟨[true]⟩ [false] [false, false] [(q, [false, false])] =
      some [true, true] := by
  simp [findHashPreimage]

end APAKEBoundaryWitnesses

/-! ### 5. External-`module` `LocalIdealEager` (`EagerIdealState` / Hop 1) witnesses -/

section LocalIdealEagerWitnesses

open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

/-- `eagerIdealInit`, `applyAbort`, `applyTestPwd`, and `applyImpersonate` reduce cleanly on
concrete states from an external `module` without `import all`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let e0 : EagerIdealState := eagerIdealInit
    let e1 : EagerIdealState :=
      { e0 with
        files := Function.update e0.files uid (some (pw, { salt := [false], rw := [true] }))
        fSessions := Function.update e0.fSessions { party := 1, sid := sid }
          (some { uid := uid, password := some pw }) }
    e0.pakeViewOf { party := 0, sid := sid } = { status := .fresh, completed := false } ∧
      (e1.applyTestPwd sid 1 pw).1 = true ∧
      (e1.applyImpersonate {0} sid uid).1 = true ∧
      (e1.applyAbort sid 1).fSessions { party := 1, sid := sid } =
        some { uid := uid, password := some pw, outcome := some .abort } := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [EagerIdealState.applyTestPwd, EagerIdealState.sessionPassword]
  · simp [EagerIdealState.applyImpersonate]
  · simp [EagerIdealState.applyAbort]

/-- Concrete 3-query non-vacuity check under `C = {0}` at `κ = 128`: honest client `1` stages a
registration for `uid`, the network delivers it via `deliverRegister uid`, and then reads the
installed file via `readPwdFile uid`. `eval_idealLocal_eq_idealEager` equates the lazy
`idealLocalStep false` draw at `readPwdFile` with the eager `idealEagerStep` draw at
`deliverRegister`, and both yield `PMF.pure true`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
      fun _ _ => do
        let _ : Option (APAKEOutput (List Bool)) ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inl (1, .register uid [false]))
        let _ : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inr (.inr (.outer (.deliverRegister uid))))
        let r : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inr (.inr (.outer (.readPwdFile uid))))
        pure (match r with | .inr (.inl (.pwdFile (some _))) => true | _ => false)
    (ProbOracleComp.runWith (idealLocalStep false (fun _ => 128) (fun _ => 128) (fun _ => 128)
        (fun _ => 128) 128 {0}) (Z 128 []) (idealLocalInit 128 {0})).map Prod.fst = PMF.pure true ∧
      (ProbOracleComp.runWith (idealEagerStep (fun _ => 128) (fun _ => 128) (fun _ => 128)
        (fun _ => 128) 128 {0}) (Z 128 []) eagerIdealInit).map Prod.fst = PMF.pure true := by
  intro uid Z
  have hEq := eval_idealLocal_eq_idealEager (fun _ => 128) (fun _ => 128) (fun _ => 128)
    (fun _ => 128) {0} Z 128 []
  have hEag : (ProbOracleComp.runWith (idealEagerStep (fun _ => 128) (fun _ => 128) (fun _ => 128)
      (fun _ => 128) 128 {0}) (Z 128 []) eagerIdealInit).map Prod.fst = PMF.pure true := by
    simp [Z, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealEagerStep,
      eagerIdealInit, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.bind_const]
  exact ⟨hEq.trans hEag, hEag⟩

end LocalIdealEagerWitnesses

/-! ### 6. External-`module` `LocalIdealGhost` (`GhostState` / Hop 2a) witnesses -/

section LocalIdealGhostWitnesses

open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

/-- Exposed `GhostState` predicates and `buildMidState` reduce cleanly on a populated fresh-match
session pair from an external `module` without `import all`, and `GhostInv` is non-vacuously
satisfiable on a non-empty state with active server and client bundles. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let salt : List Bool := [false]
    let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
    let b0 : PAKEKeyBundle := { key := [true], kcS := [false, true], kcC := [true, false] }
    let b1 : PAKEKeyBundle := { key := [false], kcS := [true, true], kcC := [false, false] }
    let sv : SimServerRec := { uid := uid, salt := salt, pakeBundle := some b0 }
    let cl : SimClientRec := { uid := uid, salt := salt, pakeBundle := some b1 }
    let g : GhostState :=
      { ghostInit with
        e :=
          { eagerIdealInit with
            files := Function.update eagerIdealInit.files uid
              (some (pw, { salt := salt, rw := [true] }))
            fSessions :=
              Function.update
                (Function.update eagerIdealInit.fSessions { party := 0, sid := sid }
                  (some { uid := uid, password := none }))
                { party := 1, sid := sid }
                (some { uid := uid, password := some pw })
            simServers := Function.update eagerIdealInit.simServers sid (some sv)
            simClients := Function.update eagerIdealInit.simClients sid (some cl) }
        honestKeys := [hq]
        activeSids := [sid] }
    g.isFreshMatch ∅ sid = true ∧
      g.idealAcceptServerConfirm ∅ sid cl b1 b0.kcS = true ∧
      g.idealAcceptClientConfirm ∅ sid sv b0 b1.kcC = true ∧
      ((buildMidState ∅ g (fun _ => none) (fun _ => (b0, b1))).servers sid).map MidServerRec.salt =
        some salt ∧
      GhostInv ∅ g := by
  intro uid sid pw salt hq b0 b1 sv cl g
  have hf_ne (p : Fin 2) (s : PAKESessionId) (hs : s ≠ sid) : g.e.fSessions ⟨p, s⟩ = none := by
    simp [g, eagerIdealInit, PAKESessionKey.mk.injEq, hs]
  have hno_out (p : Fin 2) (s : PAKESessionId) (r : APAKESessionRecord (List Bool))
      (hr : g.e.fSessions ⟨p, s⟩ = some r) : r.outcome = none := by
    rcases eq_or_ne s sid with rfl | hs
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
        exact (Option.some.inj (by simpa [g] using hr)) ▸ rfl
    · simp [hf_ne p s hs] at hr
  refine ⟨by simp [g, GhostState.isFreshMatch, GhostState.regPw, GhostState.clientPw, sv, cl],
    by simp [g, GhostState.idealAcceptServerConfirm, GhostState.regPw, GhostState.clientPw, sv, cl],
    by simp [g, GhostState.idealAcceptClientConfirm, GhostState.regPw, GhostState.clientPw, sv, cl],
    by simp [g, buildMidState, sv],
      { nodupCache := by simp [g, eagerIdealInit]
        nodupHonest := by simp [g]
        disjRO := by simp [g, eagerIdealInit]
        fixedSub := by simp [g, ghostInit]
        fixedFile := by simp [g, ghostInit]
        fileRO := fun u p sf hf => by
          rcases eq_or_ne u uid with rfl | hu
          · obtain ⟨rfl, rfl⟩ : pw = p ∧ { salt := salt, rw := [true] } = sf := by
              simpa [g] using hf
            exact Or.inr (by simp [g, hq])
          · simp [g, eagerIdealInit, Function.update_of_ne hu] at hf
        fileFixed := fun _ _ _ h0 => by simp at h0
        simSvr := fun s r hr => by
          rcases eq_or_ne s sid with rfl | hs
          · obtain rfl : sv = r := by simpa [g] using hr
            exact ⟨by simp, ⟨pw, { salt := salt, rw := [true] }, by simp [g, sv], rfl⟩,
              ⟨{ uid := uid, password := none }, by simp [g], rfl, rfl, fun _ => rfl,
                fun h => by simp [sv] at h, by simp [sv], fun h => by simp [sv] at h⟩,
              fun _ => by simp [g]⟩
          · simp [g, eagerIdealInit, Function.update_of_ne hs] at hr
        fSvr := fun s _ hr => by
          rcases eq_or_ne s sid with rfl | hs
          · simp [g]
          · simp [hf_ne 0 s hs] at hr
        fCl := fun s r hr => by
          rcases eq_or_ne s sid with rfl | hs
          · obtain rfl : ({ uid := uid, password := some pw } : APAKESessionRecord _) = r := by
              simpa [g] using hr
            exact ⟨by simp, rfl, fun h => by simp [g] at h⟩
          · simp [hf_ne 1 s hs] at hr
        simCl := fun s r hr => by
          rcases eq_or_ne s sid with rfl | hs
          · obtain rfl : cl = r := by simpa [g] using hr
            exact ⟨by simp, ⟨{ uid := uid, password := some pw }, pw, by simp [g], rfl, rfl,
              Or.inr (by simp [g, hq, cl]), fun _ => rfl, fun h => by simp [cl] at h, by simp [cl],
              fun h => by simp [cl] at h⟩, fun _ => by simp [g]⟩
          · simp [g, eagerIdealInit, Function.update_of_ne hs] at hr
        nodupActive := by simp [g]
        freshKeyAgree := fun s r0 _ _ _ _ h0 _ hk => by simp [hno_out 0 s r0 h0] at hk
        freshSvrKey := fun s _ r0 _ _ _ h0 hk => by simp [hno_out 0 s r0 h0] at hk
        freshClKey := fun s _ r1 _ _ _ h1 hk => by simp [hno_out 1 s r1 h1] at hk
        pakeOrderMem := by simp [g, eagerIdealInit]
        knownNodup := by simp [g, GhostState.knownROOutputs, ghostInit, eagerIdealInit]
        blindGuessesInv := by simp [g, ghostInit]
        blindTagSInv := by simp [g, ghostInit]
        blindTagCInv := by simp [g, ghostInit] }⟩

/-- Concrete 3-query non-vacuity check under `C = {0}` at `κ = 128` for `G₂` (`ghostStep`):
honest client `1` stages a registration for `uid`, the network delivers it via `deliverRegister`,
and reads it via `readPwdFile uid`. `eval_ghost_eq_idealEager` equates `ghostStep` with
`idealEagerStep`, both evaluate to `PMF.pure true`, `ghostStep_preserves_ghostInv` preserves
`GhostInv {0}` across registration, and `g2Relate_comm_outer` commutes `readPwdFile uid` with
`midStep false`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
      fun _ _ => do
        let _ : Option (APAKEOutput (List Bool)) ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inl (1, .register uid [false]))
        let _ : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inr (.inr (.outer (.deliverRegister uid))))
        let r : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR ←
          ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
            (.inr (.inr (.outer (.readPwdFile uid))))
        pure (match r with | .inr (.inl (.pwdFile (some _))) => true | _ => false)
    (ProbOracleComp.runWith (ghostStep (fun _ => 128) (fun _ => 128) (fun _ => 128)
        (fun _ => 128) 128 {0}) (Z 128 []) ghostInit).map Prod.fst = PMF.pure true ∧
      (∀ a g', (a, g') ∈ (ghostStep (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128)
          128 {0} (.inl (1, .register uid [false])) ghostInit).support →
        g'.saltBad = false → GhostInv {0} g') ∧
      (ghostStep (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) 128 {0}
          (.inr (.inr (.outer (.readPwdFile uid)))) ghostInit).bind
          (fun (a, g') => (g2Relate (fun _ => 128) (fun _ => 128) (fun _ => 128) 128 {0} g').map
            (a, ·)) =
        (g2Relate (fun _ => 128) (fun _ => 128) (fun _ => 128) 128 {0} ghostInit).bind
          (midStep false (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) 128 {0}
            (.inr (.inr (.outer (.readPwdFile uid))))) := by
  intro uid Z
  have hEq := eval_ghost_eq_idealEager (fun _ => 128) (fun _ => 128) (fun _ => 128)
    (fun _ => 128) {0} Z 128 []
  have hEag : (ProbOracleComp.runWith (idealEagerStep (fun _ => 128) (fun _ => 128) (fun _ => 128)
      (fun _ => 128) 128 {0}) (Z 128 []) eagerIdealInit).map Prod.fst = PMF.pure true := by
    simp [Z, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealEagerStep,
      eagerIdealInit, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.bind_const]
  refine ⟨hEq.trans hEag,
    ghostStep_preserves_ghostInv (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) 128
      {0} (.inl (1, .register uid [false])) ghostInit (ghostInv_init {0}),
    g2Relate_comm_outer (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) 128 {0}
      (.readPwdFile uid) (fun _ h => by cases h) ghostInit (ghostInv_init {0})
      (ghostKeyLenInv_init (fun _ => 128) 128)⟩

end LocalIdealGhostWitnesses

/-! ### 7. External-`module` `PAKEtoAPAKE.Realize` witnesses -/

section PAKEtoAPAKERealizeWitnesses

open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open scoped NNReal

/-- Concrete honest-run completeness witness at `κ = 128` for both `pakeToApakeLocalProtocol`
(`allowEnvCompromise = true`) and `pakeToApakeStaticProtocol` (`allowEnvCompromise = false`). -/
example :
    (exec (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        ∅ (pakeToApakeHonestCompleteEnv ⟨[true]⟩ ⟨[false, true]⟩ [true, false]) 128 []).eval =
        PMF.pure true ∧
      (exec (pakeToApakeStaticProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        ∅ (pakeToApakeHonestCompleteEnv ⟨[true]⟩ ⟨[false, true]⟩ [true, false]) 128 []).eval =
        PMF.pure true :=
  ⟨eval_exec_pakeToApakeLocal_honest_complete true _ _ _ _ _ _ _ 128 [],
   eval_exec_pakeToApakeLocal_honest_complete false _ _ _ _ _ _ _ 128 []⟩

private def realizeWitnessEnv :
    Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  fun _ _ => do
    let _ : Option (APAKEOutput (List Bool)) ←
      ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inl (1, .register ⟨[true]⟩ [false]))
    let _ : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR ←
      ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.outer (.deliverRegister ⟨[true]⟩))))
    let r : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR ←
      ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.outer (.readPwdFile ⟨[true]⟩))))
    pure (match r with | .inr (.inl (.pwdFile (some _))) => true | _ => false)

/-- Concrete 3-query non-compromise interactive witness at `κ = 128` (128-bit schedules) exercising
all headline `PAKEtoAPAKE.Realize` theorems from an external `module`: concrete `< 1 / 2 ^ 119`
`Adv[...]` bounds under static server compromise (`C = {0}`, dummy and general adversary), exact
`0` advantage under `C = {0, 1}`, concrete `< 1 / 2 ^ 119` bound under `NoCompromiseLocalEnv` on
`C = {1}`, and asymptotic `Realizes` for linear parameter schedules. -/
example :
    Adv[exec (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
          (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
            (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
          {0} realizeWitnessEnv 128 [],
        exec (fapakeUniform (fun _ => 128)).toProtocol
          (pakeToApakeSim (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
          {0} realizeWitnessEnv 128 []] < (1 : ℝ≥0) / 2 ^ 119 ∧
      Adv[exec (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128)
            (fun _ => 128))
            (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
              (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
            {0} realizeWitnessEnv 128 [],
          exec (fapakeUniform (fun _ => 128)).toProtocol
            (compSim (pakeToApakeSim (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
              (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
                (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)))
            {0} realizeWitnessEnv 128 []] < (1 : ℝ≥0) / 2 ^ 119 ∧
      Adv[exec (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128)
            (fun _ => 128))
            (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
              (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
            {0, 1} realizeWitnessEnv 128 [],
          exec (fapakeUniform (fun _ => 128)).toProtocol
            (pakeToApakeSim (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
            {0, 1} realizeWitnessEnv 128 []] = 0 ∧
      Adv[exec (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128)
            (fun _ => 128))
            (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
              (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
            {1} realizeWitnessEnv 128 [],
          exec (fapakeUniform (fun _ => 128)).toProtocol
            (pakeToApakeSim (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
            {1} realizeWitnessEnv 128 []] < (1 : ℝ≥0) / 2 ^ 119 ∧
      Realizes (pakeToApakeStaticProtocol id id id id) (fapakeStaticUniform id) ∧
      EmulatesDummyWithin (pakeToApakeStaticProtocol id id id id)
        (fapakeStaticUniform id).toProtocol (Polynomial.C 7)
        (fun pZ κ => pakeToApakeLocalDummyError id id id (pZ.eval κ) κ) := by
  have hpolyZ : realizeWitnessEnv.PolyBounded (Polynomial.C 3) := fun κ z => by
    rw [Polynomial.eval_C]
    change (realizeWitnessEnv κ z).IsCostBounded (fun _ => 1) (1 + (1 + (1 + 0)))
    refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr (Sum.inl ((1 : Fin 2), APAKEInput.register ⟨[true]⟩ [false])))).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr (Sum.inr (Sum.inr
        (HetMultiNetQ.outer (PAKEtoAPAKENetQ.deliverRegister ⟨[true]⟩)))))).bind fun _ => ?_
    refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr (Sum.inr (Sum.inr
        (HetMultiNetQ.outer (PAKEtoAPAKENetQ.readPwdFile ⟨[true]⟩)))))).bind fun _ => ?_
    exact OracleComp.IsCostBounded.pure _ 0
  have hqb : ∀ κ z, (realizeWitnessEnv κ z).IsQueryBounded 3 := fun κ z => by
    simpa only [Polynomial.eval_C] using (hpolyZ κ z).of_le fun q => by cases q <;> simp
  have hnc : NoCompromiseLocalEnv realizeWitnessEnv := fun _ _ =>
    OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ =>
      OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ =>
        OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ =>
          OracleComp.QueriesSatisfy.pure _
  have hdiv : ∀ (q : ℕ), 7 * (q * (q - 1) / 2) + 3 * q < 512 →
      pakeToApakeLocalDummyError (fun _ => 128) (fun _ => 128) (fun _ => 128) q 128 <
        (1 : ℝ≥0) / 2 ^ 119 := fun q hq => by
    rw [← NNReal.coe_lt_coe]
    dsimp only [pakeToApakeLocalDummyError]
    rw [Nat.choose_two_right]
    push_cast
    rw [← add_div, ← add_div, show (128 : ℕ) = 9 + 119 by norm_num, pow_add, ← div_div]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    rw [div_lt_one (by norm_num)]
    have hqR : ((7 * (q * (q - 1) / 2) + 3 * q : ℕ) : ℝ) < 512 := by exact_mod_cast hq
    push_cast at hqR
    linarith
  have herr3 :
      pakeToApakeLocalDummyError (fun _ => 128) (fun _ => 128) (fun _ => 128) 3 128 <
        (1 : ℝ≥0) / 2 ^ 119 := hdiv 3 (by norm_num)
  have herrAdv :
      pakeToApakeLocalError (fun _ => 128) (fun _ => 128) (fun _ => 128) 1 (Polynomial.C 3) 128 <
        (1 : ℝ≥0) / 2 ^ 119 := by
    dsimp only [pakeToApakeLocalError]
    rw [show (absorbPoly (Polynomial.C 3) 1).eval 128 = 11 by simp [eval_absorbPoly]]
    exact hdiv 11 (by norm_num)
  refine ⟨(advantage_pakeToApakeLocal_fapake_corruptServer (fun _ => 128) (fun _ => 128)
      (fun _ => 128) (fun _ => 128) realizeWitnessEnv 128 [] (hqb 128 [])).trans_lt herr3,
    (advantage_pakeToApakeLocal_fapake_corruptServer_adv (fun _ => 128) (fun _ => 128)
      (fun _ => 128) (fun _ => 128) (dummyAdversary 2 _ _)
      (dummyAdversary_polyBounded 2 _ _) realizeWitnessEnv hpolyZ 128 []).trans_lt herrAdv,
    advantage_pakeToApakeLocal_fapake_corruptBoth (fun _ => 128) (fun _ => 128) (fun _ => 128)
      (fun _ => 128) realizeWitnessEnv 128 [],
    (advantage_pakeToApakeLocal_fapake_noCompromise (fun _ => 128) (fun _ => 128) (fun _ => 128)
      (fun _ => 128) {1} hnc 128 [] (hqb 128 [])).trans_lt herr3,
    realizes_pakeToApakeStatic (Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun _ => le_rfl),
    emulatesDummyWithin_pakeToApakeStatic id id id id⟩

/-- Positive and negative key-domain enforcement witness on `pakeToApakeLocalProtocol`: when
`keyLen _ = 128` at `κ = 128`, `deliverClientConfirm` rejects an out-of-domain key `[]` injected
via `fpake.newKey` on a compromised server session (producing `some .abort`) and accepts an
in-domain 128-bit key `List.replicate 128 false`. -/
example :
    let keyLen : ℕ → ℕ := fun _ => 128
    let sid : PAKESessionId := ⟨[]⟩
    let bBad : PAKEKeyBundle := { key := [], kcS := [], kcC := [] }
    let bGood : PAKEKeyBundle := { key := List.replicate 128 false, kcS := [], kcC := [] }
    let stBase (b : PAKEKeyBundle) : RealLocalState :=
      { proto := (realLocalInit 128 {1}).proto.setServer sid { uid := ⟨[]⟩, salt := [] }
        pake := (realLocalInit 128 {1}).pake.setRecord 0 sid
          { password := [], status := .compromised, key := some b }
        ro := [] }
    realLocalStepOuterNet keyLen keyLen keyLen 128 {1} (.deliverClientConfirm sid [])
        (stBase bBad) =
      PMF.pure (.inr (.inl (.ack true)),
        { stBase bBad with
          proto := (stBase bBad).proto.setServer sid
            { uid := ⟨[]⟩, salt := [], outcome := some .abort } }) ∧
    realLocalStepOuterNet keyLen keyLen keyLen 128 {1} (.deliverClientConfirm sid [])
        (stBase bGood) =
      PMF.pure (.inr (.inl (.ack true)),
        { stBase bGood with
          proto := (stBase bGood).proto.setServer sid
            { uid := ⟨[]⟩, salt := [], outcome := some (.key bGood.key) } }) := by
  intro keyLen sid bBad bGood stBase
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  constructor
  · simp [realLocalStepOuterNet, h01, stBase, realLocalInit, fpakeOnInput, extractBundle,
      PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer, PAKEState.isCorrupt,
      PAKEState.getRecord, PAKEState.setRecord, bBad, keyLen]
  · simp [realLocalStepOuterNet, h01, stBase, realLocalInit, fpakeOnInput, extractBundle,
      PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer, PAKEState.isCorrupt,
      PAKEState.getRecord, PAKEState.setRecord, bGood, keyLen]

/-- Zero-delivery isolation and staged multi-party registration witnesses for `fapake` and
`pakeToApakeLocalProtocol` under `C = ∅`:
1. `(1, .storePwdFile uid pw₁)` is a no-op on both `fapake` and `pakeToApakeLocalProtocol`.
2. Staging `(1, .register uid pw₁)` with `0` network deliveries leaves `files[uid] = none`, so
   server `0` can still install a different `pw₂` via `(0, .storePwdFile uid pw₂)`.
3. Delivering the staged registration via `.deliverRegister uid` installs `pw₁` in `fapake` and
   lets server `0` and client `1` derive matching keys in `pakeToApakeLocalProtocol` (already
   certified by `eval_exec_pakeToApakeLocal_honest_complete`). -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let pw₁ : List Bool := [true, false]
    let pw₂ : List Bool := [false, true]
    let s0 : APAKEState (List Bool) :=
      { secParam := 128, serverCorrupt := false, clientCorrupt := false }
    let sReg := (fapakeOnInput 1 (.register uid pw₁) s0).2
    let sZeroDel := (fapakeOnInput 0 (.storePwdFile uid pw₂) sReg).2
    let r0 := realLocalInit 128 ∅
    (fapakeOnInput 1 (.storePwdFile uid pw₁) s0).2.getFile uid = none ∧
      sReg.getFile uid = none ∧
      sZeroDel.getFile uid = some { password := pw₂, compromised := false } ∧
      (fapakeOnBackdoor (fun _ => pure [true]) (.deliverRegister uid) sReg).eval =
        PMF.pure (.regDelivered true,
          (sReg.setPendingReg uid { password := pw₁, delivered := true }).setFile uid
            { password := pw₁, compromised := false }) ∧
      realLocalStepParty true (fun _ => 128) (fun _ => 128) 128 ∅ 1
          (.storePwdFile uid pw₁) r0 = PMF.pure (none, r0) ∧
      realLocalStepParty true (fun _ => 128) (fun _ => 128) 128 ∅ 1
          (.register uid pw₁) r0 =
        PMF.pure (none, { r0 with proto := r0.proto.setPendingReg uid { password := pw₁ } }) := by
  intro uid pw₁ pw₂ s0 sReg sZeroDel r0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile]
  · simp [sReg, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getPendingReg,
      APAKEState.getFile, APAKEState.setPendingReg]
  · simp [sZeroDel, sReg, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getPendingReg,
      APAKEState.getFile, APAKEState.setPendingReg, APAKEState.setFile,
      Cslib.ForMathlib.List.lookup_upsertAssoc]
  · simp [sReg, s0, fapakeOnInput, fapakeOnBackdoor, APAKEState.isCorrupt,
      APAKEState.getPendingReg, APAKEState.setPendingReg, APAKEState.getFile,
      Cslib.ForMathlib.List.lookup_upsertAssoc]
  · simp [realLocalStepParty, r0, realLocalInit]
  · simp [realLocalStepParty, r0, realLocalInit, PAKEtoAPAKEState.getPendingReg]

/-- External-`module` negative split-key witness for `fapake`: after honest server `0` completes
`newKey sid 0 none` on a compromised-file fresh session pair, `hasPartnerKey 1 sid = true` blocks
a subsequent zero-guess `impersonate sid uid` (returning `.testResult false`) and forces
`newKey sid 1 (some k_adv)` to deliver `k` rather than `k_adv`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let k : List Bool := [true, true]
    let kAdv : List Bool := [false, false]
    let s0 : APAKEState (List Bool) :=
      { secParam := 128, serverCorrupt := false, clientCorrupt := false }
    let s1 := (fapakeOnInput 0 (.storePwdFile uid pw) s0).2
    let s2 := (fapakeOnInput 0 (.compromiseFile uid) s1).2
    let s3 := (fapakeOnInput 0 (.serverSession sid uid) s2).2
    let s4 := (fapakeOnInput 1 (.clientSession sid uid pw) s3).2
    let s5 := s4.setRecord 0 sid { uid := uid, password := none, outcome := some (.key k) }
    (fapakeOnBackdoor (fun _ => pure k) (.newKey sid 0 none) s4).eval =
        PMF.pure (.keyDelivered (some { uid := uid, status := .fresh, completed := true }), s5) ∧
      (fapakeOnBackdoor (fun _ => pure k) (.impersonate sid uid) s5).eval =
        PMF.pure (.testResult false, s5) ∧
      (fapakeOnBackdoor (fun _ => pure k) (.newKey sid 1 (some kAdv)) s5).eval =
        PMF.pure (.keyDelivered (some { uid := uid, status := .fresh, completed := true }),
          s5.setRecord 1 sid { uid := uid, password := some pw, outcome := some (.key k) }) := by
  intro uid sid pw k kAdv s0 s1 s2 s3 s4 s5
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfile : s4.getFile uid = some { password := pw, compromised := true } := by
    simp [s4, s3, s2, s1, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, APAKEState.getRecord, APAKEState.setRecord,
      Cslib.ForMathlib.List.lookup_upsertAssoc]
  have hrec0 : s4.getRecord 0 sid = some { uid := uid, password := none } := by
    simp [s4, s3, s2, s1, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, APAKEState.getRecord, APAKEState.setRecord,
      Cslib.ForMathlib.List.lookup_upsertAssoc, PAKESessionKey.mk.injEq, h10]
  have hrec1 : s4.getRecord 1 sid = some { uid := uid, password := some pw } := by
    simp [s4, s3, s2, s1, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, APAKEState.getRecord, APAKEState.setRecord,
      Cslib.ForMathlib.List.lookup_upsertAssoc]
  have hs5_0 : s5.getRecord 0 sid =
      some { uid := uid, password := none, outcome := some (.key k) } := by
    simp [s5, APAKEState.getRecord_setRecord]
  have hs5_1 : s5.getRecord 1 sid = some { uid := uid, password := some pw } := by
    simpa [s5, APAKEState.getRecord_setRecord, h10] using hrec1
  have hs5_f : s5.getFile uid = some { password := pw, compromised := true } := by
    simpa [s5, APAKEState.getFile_setRecord] using hfile
  have hsc4 : s4.serverCorrupt = false := by
    simp [s4, s3, s2, s1, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, APAKEState.getRecord, APAKEState.setRecord]
  have hcc4 : s4.clientCorrupt = false := by
    simp [s4, s3, s2, s1, s0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, APAKEState.getRecord, APAKEState.setRecord]
  have hsc5 : s5.serverCorrupt = false := hsc4
  refine ⟨?_, ?_, ?_⟩
  · simp [fapakeOnBackdoor, APAKEState.freshPartnerOutcome, APAKEState.sessionPassword,
      APAKEState.isCorrupt, APAKESessionRecord.toView, hcc4, hfile, hrec0, hrec1, partner, s5]
  · simp [fapakeOnBackdoor, APAKEState.hasPartnerKey, APAKEState.isCorrupt, hsc5, hs5_f,
      hs5_0, hs5_1, partner]
  · simp [fapakeOnBackdoor, APAKEState.freshPartnerOutcome, APAKEState.sessionPassword,
      APAKEState.isCorrupt, APAKESessionRecord.toView, hsc5, hs5_f, hs5_0, hs5_1, partner]

/-- Direct external-`module` invocation witness for `fapake_honest_partner_key_consistency`: a
routed `C = ∅` execution containing `compromiseFile`, `newKey 0`, client-side `testPwd 1`,
`impersonate`, and `newKey 1 (some kAdv)` satisfies `noServerOnlineTestPwd sid`, reaches a
supported state where both honest parties output `some (.key k)`, and
`fapake_honest_partner_key_consistency` forces `k₀ = k₁`. -/
example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let k : List Bool := [true, true]
    let kAdv : List Bool := [false, false]
    let sampleKey : ℕ → ProbComp (List Bool) := fun _ => pure k
    let prog : APAKEProg (List Bool) Unit := do
      let _ ← ProbOracleComp.query (.inl (0, .storePwdFile uid pw))
      let _ ← ProbOracleComp.query (.inl (0, .compromiseFile uid))
      let _ ← ProbOracleComp.query (.inl (0, .serverSession sid uid))
      let _ ← ProbOracleComp.query (.inl (1, .clientSession sid uid pw))
      let _ ← ProbOracleComp.query (.inr (.inr (.newKey sid 0 none)))
      let _ ← ProbOracleComp.query (.inr (.inr (.testPwd sid 1 pw)))
      let _ ← ProbOracleComp.query (.inr (.inr (.impersonate sid uid)))
      let _ ← ProbOracleComp.query (.inr (.inr (.newKey sid 1 (some kAdv))))
      pure ()
    let s0 : APAKEState (List Bool) :=
      { secParam := 128, serverCorrupt := false, clientCorrupt := false }
    (∃ s', ((), s') ∈ (Machine.closeEval
        ((corruptRouter ∅ ((fapake sampleKey).toProtocol 128 ∅)).runFrom prog s0)).support ∧
      (fapakeOnInput 0 (.poll sid) s').1 = some (.key k) ∧
      (fapakeOnInput 1 (.poll sid) s').1 = some (.key k)) ∧
    (∀ s' k₀ k₁,
      ((), s') ∈ (Machine.closeEval
        ((corruptRouter ∅ ((fapake sampleKey).toProtocol 128 ∅)).runFrom prog s0)).support →
      (fapakeOnInput 0 (.poll sid) s').1 = some (.key k₀) →
      (fapakeOnInput 1 (.poll sid) s').1 = some (.key k₁) →
      k₀ = k₁) := by
  intro uid sid pw k kAdv sampleKey prog s0
  have hprog :
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noServerOnlineTestPwd sid)) prog :=
    .bind (.query trivial) fun _ => .bind (.query trivial) fun _ =>
      .bind (.query trivial) fun _ => .bind (.query trivial) fun _ =>
        .bind (.query trivial) fun _ => .bind (.query trivial) fun _ =>
          .bind (.query trivial) fun _ => .bind (.query trivial) fun _ => .pure _
  have hinit : s0 ∈ ((fapake sampleKey).init 128 ∅).eval.support := by
    simp only [fapake, ProbComp.eval_pure, PMF.support_pure, Finset.notMem_empty, decide_false, s0]
    exact Set.mem_singleton_self _
  refine ⟨?_, fun s' k₀ k₁ hx h0 h1 =>
    fapake_honest_partner_key_consistency sampleKey 128 sid prog hprog hinit hx h0 h1⟩
  let s6 : APAKEState (List Bool) :=
    { secParam := 128, serverCorrupt := false, clientCorrupt := false
      files := [(uid, { password := pw, compromised := true })]
      sessions :=
        [({ party := 0, sid := sid }, { uid := uid, password := none, outcome := some (.key k) }),
         ({ party := 1, sid := sid },
           { uid := uid, password := some pw, outcome := some (.key k) })] }
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hkey : ({ party := 1, sid := sid } : PAKESessionKey) ≠ { party := 0, sid := sid } :=
    fun h => h10 (congrArg PAKESessionKey.party h)
  have hrun : Machine.closeEval
      ((corruptRouter ∅ ((fapake sampleKey).toProtocol 128 ∅)).runFrom prog s0) =
      PMF.pure ((), s6) := by
    dsimp only [prog]
    uc_norm
    simp only [corruptRouter, IdealFunctionality.toProtocol, fapake, routeNet, Finset.notMem_empty,
      ↓reduceIte, Functor.map, StateT.map, StateT.run]
    uc_norm
    simp [sampleKey, fapakeOnInput, fapakeOnBackdoor, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, APAKEState.getRecord, APAKEState.setRecord,
      APAKEState.freshPartnerOutcome, APAKEState.sessionPassword, APAKEState.hasPartnerKey,
      APAKESessionRecord.toView, partner, s0, s6, uid, sid, pw, k, kAdv, h10, h10.symm,
      beq_eq_false_iff_ne.mpr hkey, Cslib.ForMathlib.List.upsertAssoc, List.lookup]
  refine ⟨s6, hrun ▸ (PMF.mem_support_pure_iff _ _).mpr rfl, ?_, ?_⟩
  · simp [fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord, s6, sid, k]
  · simp [fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord, List.lookup,
      beq_eq_false_iff_ne.mpr hkey, s6, sid, k, h10]

end PAKEtoAPAKERealizeWitnesses

/-! ### Word ports, strict-PPT certificates, reply caps, and `execCut` emulation (`PAKEtoAPAKE`) -/

section PAKEtoAPAKEExecCutTests

open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE Turing.MultiTapeTM
open Cslib.ForMathlib.List (assocWeightSum assocWeightSum_upsertAssoc_of_none
  assocWeightSum_upsertAssoc_of_some upsertAssoc)

private abbrev p2aBitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private abbrev p2aRealQ : Type := RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ
private abbrev p2aRealR : Type := RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR
private abbrev p2aIdealR : Type := RoutedNetR (APAKEOutput (List Bool)) APAKEBackR
private abbrev p2aBitsExecSpec :=
  execSpec 2 APAKEInput (APAKEOutput (List Bool)) (List Bool) (List Bool)

private abbrev p2aEncInputSum :
    ((APAKEUserId × List Bool) ⊕ (APAKEUserId × List Bool) ⊕ APAKEUserId ⊕
      (PAKESessionId × APAKEUserId) ⊕ (PAKESessionId × APAKEUserId × List Bool) ⊕
      PAKESessionId) ↪ List Bool :=
  encSum (encProd encAPAKEUserId encBits) (encSum (encProd encAPAKEUserId encBits)
    (encSum encAPAKEUserId (encSum (encProd encPAKESessionId encAPAKEUserId)
      (encSum (encProd encPAKESessionId (encProd encAPAKEUserId encBits)) encPAKESessionId))))

/-- Non-constant `(κ, z)`-scaling environment storing a `κ`-bit password under user id `z` and
polling session id `z` on party `0`. -/
private def p2aScaleEnv {Q R : Type} :
    Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R := fun κ z => do
  let _ ← queryParty 0 (.storePwdFile ⟨z⟩ (encUnary κ))
  let o ← queryParty 0 (.poll ⟨z⟩)
  pure o.isSome

private theorem p2aScaleEnv_isPPT {Q R : Type} (port : WordPort Q R) :
    (p2aScaleEnv (Q := Q) (R := R)).IsPPT apakePartyPort port := by
  let iE := WordInterface.exec apakePartyPort port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hsec : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have haux : ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits := by
    fun_prop
  have hpw : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam) encEnvParam encBits :=
    hsec.encoding_comp
  have hs1 : ComputableInPolyTime (fun e : EnvParam =>
      ((0 : Fin 2), Sum.inl (APAKEUserId.mk e.aux, encUnary e.secParam)))
      encEnvParam (encProd encParty2 p2aEncInputSum) := by
    realize_ppt [p2aEncInputSum]
  have hs2 : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((0 : Fin 2), Sum.inr (.inr (.inr (.inr (.inr (PAKESessionId.mk p.1.aux)))))))
      (encProd encEnvParam encBits) (encProd encParty2 p2aEncInputSum) := by
    realize_ppt [p2aEncInputSum]
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hs1.encoding_comp hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hs2.encoding_comp
    (hlim.comp (.fst encEnvParam encBits))
  have _ := apakePartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun u : List Bool =>
      (apakePartyPort.replyDecoder.decode u).isSome) encBits encBool := by realize_ppt
  refine (hq1.bind_with
    (second := fun e _ => (fun u => (apakePartyPort.replyDecoder.decode u).isSome) <$>
      List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), encProd encParty2 p2aEncInputSum
          (0, .inr (.inr (.inr (.inr (.inr (PAKESessionId.mk e.aux))))))))
    (hq2.map hfin)).congr fun _ _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  simp only [p2aScaleEnv, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    map_eq_bind_pure_comp, Function.comp_def, iE, WordInterface.exec,
    WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl]
  rfl

private theorem p2aScaleEnv_cost {Q R : Type} (port : WordPort Q R) :
    HasPolyRequestCost apakePartyPort port (p2aScaleEnv (Q := Q) (R := R)) := by
  refine ⟨fun p => 4 * p.2.length + p.1 + 20, by realize_ppt, fun κ z => ?_⟩
  have hp0 : (encParty2 0).length ≤ 1 := by simp [encParty2, encFinEnum_fin_apply]
  have h1 : (apakePartyPort.query (0, .storePwdFile ⟨z⟩ (encUnary κ))).length ≤
      2 * z.length + κ + 5 := by
    have : (encAPAKEUserId ⟨z⟩).length = z.length := rfl
    have : (encUnary κ).length = κ := by simp [encUnary_apply]
    change (encProd encParty2 p2aEncInputSum (0, .inl (⟨z⟩, encUnary κ))).length ≤ _
    enc_len
  have h2 : (apakePartyPort.query (0, .poll ⟨z⟩)).length ≤ z.length + 8 := by
    have : (encPAKESessionId ⟨z⟩).length = z.length := rfl
    change (encProd encParty2 p2aEncInputSum
      (0, .inr (.inr (.inr (.inr (.inr ⟨z⟩)))))).length ≤ _
    enc_len
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  change (apakePartyPort.query (0, .storePwdFile ⟨z⟩ (encUnary κ))).length + 1 +
    ((apakePartyPort.query (0, .poll ⟨z⟩)).length + 1 + 0) ≤ 4 * z.length + κ + 20
  omega

/-- Stateless echo-doubling adversary over `p2aBitsPort`, parameterized over any network port. -/
private def p2aEchoDoubleAdv {NQ NR : Type} :
    Adversary 2 (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun w _ => pure (w ++ w, PUnit.unit) }

private def p2aEchoDoubleAdvCert {NQ NR : Type} (net : WordPort NQ NR) :
    PPTCertificate (p2aEchoDoubleAdv (NQ := NQ) (NR := NR))
      (WordInterface.net net) (WordInterface.net p2aBitsPort) where
  codec := fun _ _ => punitWordCodec
  init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  handle := by
    let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    have hdbl : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
          let (_, (_, w), _) := x
          (w ++ w, ([] : List Bool)))
        EArg (encProd encBits encBits) := by
      realize_ppt [EArg, encHandlerCall]
    exact hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
  normalize := ComputableInPolyTime.const []
  growth := fun _ _ => 0
  growth_poly := PolyBounded.const 0
  preserve := fun _ _ _ _ hx => by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact le_rfl

private theorem p2aEchoDoubleAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (p2aEchoDoubleAdv (NQ := NQ) (NR := NR)).IsPPT net p2aBitsPort :=
  ⟨p2aEchoDoubleAdvCert net⟩

private theorem p2aEchoDoubleAdv_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net p2aBitsPort p2aEchoDoubleAdv :=
  ⟨⟨p2aEchoDoubleAdvCert net, fun _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

/-- Strict-PPT feedback environment feeding `p2aEchoDoubleAdv`'s reply back `κ + 1` times. -/
private def p2aEchoFeedbackEnv :
    Environment 2 APAKEInput (APAKEOutput (List Bool)) (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := p2aBitsExecSpec) (.inr w)) [true]
  pure true

private theorem p2aEchoFeedbackEnv_isPPT :
    p2aEchoFeedbackEnv.IsPPT apakePartyPort p2aBitsPort := by
  let iE := WordInterface.exec apakePartyPort p2aBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [p2aEchoFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem p2aEcho_not_hasPolyRequestCost :
    ¬ HasPolyRequestCost apakePartyPort p2aBitsPort p2aEchoFeedbackEnv := by
  rintro ⟨B, -, hB⟩
  have h := hB 1 []
  rw [p2aEchoFeedbackEnv, OracleComp.iterate_succ_bind, bind_assoc] at h
  obtain ⟨-, h1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  let big : List Bool := List.replicate (B (1, []) + 1) true
  have hstep : OracleComp.IsCostBounded
      (WordInterface.exec apakePartyPort p2aBitsPort).requestCost
      (OracleComp.iterate 1 (fun w => ProbOracleComp.query (spec := p2aBitsExecSpec) (.inr w)) big
        >>= fun _ => pure true)
      (B (1, []) - (WordInterface.exec apakePartyPort p2aBitsPort).requestCost
        (.inr (.inr [true]))) := by
    simpa only [PFunctor.FreeM.pure_bind] using h1 big
  rw [OracleComp.iterate_succ_bind, bind_assoc] at hstep
  obtain ⟨h2, -⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hstep
  change big.length + 1 ≤ B (1, []) - _ at h2
  have hblen : big.length = B (1, []) + 1 := List.length_replicate
  omega

private theorem p2aEcho_two_pow_mul_le {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I p2aBitsExecSpec}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp p2aBitsExecSpec Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec apakePartyPort p2aBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (spec := p2aBitsExecSpec) (.inr u)) w
        >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := p2aBitsExecSpec) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h

private theorem p2aEcho_not_adversaryCap {NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 APAKEInput NQ) (RoutedNetR (APAKEOutput (List Bool)) NR))
    (C : Finset (Fin 2)) :
    ¬ Computational.AdversaryCap apakePartyPort net p2aBitsPort
        p2aEchoDoubleAdv C p2aEchoFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (p2aEchoDoubleAdv (NQ := RoutedNetQ 2 APAKEInput NQ)
    (NR := RoutedNetR (APAKEOutput (List Bool)) NR) κ C).init.eval.support_nonempty
  have h := p2aEcho_two_pow_mul_le (M := liftAdversary (p2aEchoDoubleAdv κ C))
    (fun _ s => ⟨s, by
      simp only [liftAdversary, Machine.liftRight, p2aEchoDoubleAdv, StateT.run,
        Machine.liftRightProgram_pure]
      rfl⟩)
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Stateful non-steady adversary storing the encoded reply to a fixed network query `q`. -/
private def p2aStashAdv {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary 2 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem p2aStashAdv_isPPT {Q R : Type} (net : WordPort Q R) (q : Q) :
    (p2aStashAdv net q).IsPPT net p2aBitsPort := by
  let iN := WordInterface.net net
  let EArg :=
    encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net p2aBitsPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, p2aStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, p2aStashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem p2aStashAdv_cost {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net p2aBitsPort (p2aStashAdv net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_p2aStashAdv {Q R : Type} (net : WordPort Q R) (q : Q) {r : ℕ → R}
    (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net p2aBitsPort (p2aStashAdv net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (p2aStashAdv net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (p2aStashAdv net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net p2aBitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (p2aStashAdv net q) (WordInterface.net net) (WordInterface.net p2aBitsPort)
        cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [p2aStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

/-! #### 1. `ExecCut` positive witnesses, non-steady laws, separations, and unboundedness -/

/-- Positive `Profile.execCut` emulation of `fapakeStaticUniform` across all `C : Finset (Fin 2)`,
for both `id` and zero `keyLen` (no lower bound on `keyLen`), dummy and non-dummy control ports,
extracting `Negligible` advantage over `BitString.uniformBits`. -/
private example (C : Finset (Fin 2)) :
    (pakeToApakeExecCutSource pakeToApakeRealNetPort).Eligible pakeToApakeRealNetPort
      (dummyAdversary 2 p2aRealQ p2aRealR) ∧
    (pakeToApakeExecCutTarget id pakeToApakeRealNetPort).Tests apakePartyPort
      pakeToApakeRealNetPort (pakeToApakeSimClean id id id id) C p2aScaleEnv ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (pakeToApakeStaticProtocol id id id id)
        (dummyAdversary 2 p2aRealQ p2aRealR) C p2aScaleEnv) BitString.uniformBits κ)
      (Computational.sampled (exec (fapakeStaticUniform id).toProtocol
        (pakeToApakeSimClean id id id id) C p2aScaleEnv) BitString.uniformBits κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (pakeToApakeStaticProtocol id id (fun _ => 0) id)
        p2aEchoDoubleAdv C p2aScaleEnv) BitString.uniformBits κ)
      (Computational.sampled (exec (fapakeStaticUniform (fun _ => 0)).toProtocol
        (compSim (pakeToApakeSimClean id id (fun _ => 0) id) p2aEchoDoubleAdv) C p2aScaleEnv)
        BitString.uniformBits κ)) ∧
    Computational.EmulatesOn apakePartyPort p2aBitsPort
      (pakeToApakeExecCutSource p2aBitsPort) (pakeToApakeExecCutTarget (fun _ => 0) p2aBitsPort)
      (pakeToApakeStaticProtocol id id (fun _ => 0) id)
      (fapakeStaticUniform (fun _ => 0)).toProtocol := by
  have hev : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := Filter.Eventually.of_forall fun _ => le_rfl
  have hP0 : PAKEtoAPAKEParamsEfficient id id (fun _ => 0) id := ⟨.id', .id', .const 0, .id'⟩
  have hdraw : IsPPTOn encUnary encBits BitString.uniformBits :=
    (ComputableInPolyTime.id' (encIn := encUnary)).uniformBits
  have hwD := pakeToApakeStatic_execCut_dummy_witness PAKEtoAPAKEParamsEfficient.id hev hev hev
  have hZR := And.intro (p2aScaleEnv_isPPT pakeToApakeRealNetPort)
    (p2aScaleEnv_cost pakeToApakeRealNetPort)
  have hZB := And.intro (p2aScaleEnv_isPPT p2aBitsPort) (p2aScaleEnv_cost p2aBitsPort)
  have hElig : (pakeToApakeExecCutSource p2aBitsPort).Eligible p2aBitsPort p2aEchoDoubleAdv :=
    ⟨p2aEchoDoubleAdv_isPPT _, p2aEchoDoubleAdv_steady _⟩
  have hwA := pakeToApakeStatic_execCut_witness hP0 hev hev hev p2aBitsPort hElig
  exact ⟨pakeToApakeExecCutSource_eligible_dummy, hwD.carry C p2aScaleEnv hZR,
    hwD.close C p2aScaleEnv hZR BitString.uniformBits hdraw,
    hwA.close C p2aScaleEnv hZB BitString.uniformBits hdraw,
    pakeToApakeStatic_emulatesOn_execCut hP0 hev hev hev p2aBitsPort⟩

/-- Positive corrupt-server (`C = {0}` and `C = {0, 1}`) `Profile.execCut` emulation of unmodified
`fapakeUniform` by `pakeToApakeLocalProtocol`, paired with rejection of `∅` and `{1}`. -/
private example :
    (fapakeExecCutTarget id pakeToApakeRealNetPort).Tests apakePartyPort pakeToApakeRealNetPort
      (pakeToApakeSimClean id id id id) {0} p2aScaleEnv ∧
    (fapakeExecCutTarget id p2aBitsPort).Tests apakePartyPort p2aBitsPort
      (compSim (pakeToApakeSimClean id id id id) p2aEchoDoubleAdv) {0, 1} p2aScaleEnv ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (pakeToApakeLocalProtocol id id id id)
        (dummyAdversary 2 p2aRealQ p2aRealR) {0} p2aScaleEnv) BitString.uniformBits κ)
      (Computational.sampled (exec (fapakeUniform id).toProtocol
        (pakeToApakeSimClean id id id id) {0} p2aScaleEnv) BitString.uniformBits κ)) ∧
    Computational.EmulatesOn apakePartyPort p2aBitsPort
      (pakeToApakeCorruptServerExecCutSource p2aBitsPort) (fapakeExecCutTarget id p2aBitsPort)
      (pakeToApakeLocalProtocol id id id id) (fapakeUniform id).toProtocol ∧
    ¬ (pakeToApakeCorruptServerExecCutSource p2aBitsPort).Tests apakePartyPort p2aBitsPort
        p2aEchoDoubleAdv ∅ p2aScaleEnv ∧
    ¬ (pakeToApakeCorruptServerExecCutSource p2aBitsPort).Tests apakePartyPort p2aBitsPort
        p2aEchoDoubleAdv {1} p2aScaleEnv := by
  have hev : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := Filter.Eventually.of_forall fun _ => le_rfl
  have hP := PAKEtoAPAKEParamsEfficient.id
  have hdraw : IsPPTOn encUnary encBits BitString.uniformBits :=
    (ComputableInPolyTime.id' (encIn := encUnary)).uniformBits
  have hwD := pakeToApakeLocal_execCut_corruptServer_dummy_witness hP hev hev hev
  have hElig : (pakeToApakeCorruptServerExecCutSource p2aBitsPort).Eligible
      p2aBitsPort p2aEchoDoubleAdv := ⟨p2aEchoDoubleAdv_isPPT _, p2aEchoDoubleAdv_steady _⟩
  have hwA := pakeToApakeLocal_execCut_corruptServer_witness hP hev hev hev p2aBitsPort hElig
  have hZ0 : (pakeToApakeCorruptServerExecCutSource pakeToApakeRealNetPort).Tests apakePartyPort
      pakeToApakeRealNetPort (dummyAdversary 2 p2aRealQ p2aRealR) {0} p2aScaleEnv :=
    ⟨p2aScaleEnv_isPPT _, p2aScaleEnv_cost _, by simp⟩
  have hZ01 : (pakeToApakeCorruptServerExecCutSource p2aBitsPort).Tests apakePartyPort
      p2aBitsPort p2aEchoDoubleAdv {0, 1} p2aScaleEnv :=
    ⟨p2aScaleEnv_isPPT _, p2aScaleEnv_cost _, by simp⟩
  exact ⟨hwD.carry {0} p2aScaleEnv hZ0, hwA.carry {0, 1} p2aScaleEnv hZ01,
    hwD.close {0} p2aScaleEnv hZ0 BitString.uniformBits hdraw,
    pakeToApakeLocal_emulatesOn_execCut_corruptServer hP hev hev hev p2aBitsPort,
    fun h => by simpa using h.2.2, fun h => by simpa using h.2.2⟩

/-- Minimal-hypothesis `ProtocolCap` and `ExecCap` with arbitrary `PolynomiallyBounded` schedules
(no `ComputableInPolyTime`), arbitrary ideal adversary `S` (no `IsPPT` or cost bound), and a
non-steady real adversary `p2aStashAdv`. -/
private example (allow : Bool) (C : Finset (Fin 2)) (sL oL kL cL : ℕ → ℕ)
    (hsL : ∀ κ, sL κ ≤ κ) (hoL : ∀ κ, oL κ ≤ κ) (hkL : ∀ κ, kL κ ≤ κ) (hcL : ∀ κ, cL κ ≤ κ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR (List Bool) (List Bool)) :
    let qR : p2aRealQ := .inr (.sub 1 (.inr ⟨⟨[]⟩, [], []⟩))
    let A := p2aStashAdv pakeToApakeRealNetPort qR
    let Sst := p2aStashAdv apakeIdealNetPort (.inr .listFiles)
    ¬ SteadyAdversaryAdmissible pakeToApakeRealNetPort p2aBitsPort A ∧
    ¬ (pakeToApakeExecCutSource p2aBitsPort).Eligible p2aBitsPort A ∧
    Computational.ProtocolCap apakePartyPort apakeBackPort
      (selectFapake allow kL).toProtocol S C p2aScaleEnv ∧
    Computational.ProtocolCap apakePartyPort apakeBackPort
      (fapakeCleanProto allow kL) S C p2aScaleEnv ∧
    Computational.ProtocolCap apakePartyPort pakeToApakeLocalNetPort
      (pakeToApakeLocalClean allow sL oL kL cL) A C p2aScaleEnv ∧
    Computational.ProtocolCap apakePartyPort pakeToApakeLocalNetPort
      (composeHetFamily (pakeToApakeLocalHybrid allow sL kL)
        (pakeToApakeSubProtocols oL kL cL)) A C p2aScaleEnv ∧
    Computational.ExecCap apakePartyPort apakeBackPort p2aBitsPort
      (selectFapake allow kL).toProtocol Sst C p2aScaleEnv ∧
    Computational.ExecCap apakePartyPort apakeBackPort p2aBitsPort
      (selectFapake allow id).toProtocol
      (compSim (pakeToApakeSimClean id id id id) A) C p2aScaleEnv ∧
    Computational.ExecCap apakePartyPort pakeToApakeLocalNetPort p2aBitsPort
      (composeHetFamily (pakeToApakeLocalHybrid allow sL kL)
        (pakeToApakeSubProtocols oL kL cL)) A C p2aScaleEnv := by
  have hp : ∀ {f : ℕ → ℕ}, (∀ κ, f κ ≤ κ) → PolynomiallyBounded f := fun hf =>
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun κ => by simpa using Nat.le_succ_of_le (hf κ)⟩
  have hZ := p2aScaleEnv_cost p2aBitsPort
  let qR : p2aRealQ := .inr (.sub 1 (.inr ⟨⟨[]⟩, [], []⟩))
  have hns : ¬ SteadyAdversaryAdmissible pakeToApakeRealNetPort p2aBitsPort
      (p2aStashAdv pakeToApakeRealNetPort qR) :=
    not_steady_p2aStashAdv _ qR
      (r := fun k => (.inr (.inr ⟨1, .inr (List.replicate k true)⟩) : p2aRealR)) fun _ _ h => by
      have h1 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
      simpa using congrArg List.length (Sum.inr.inj h1)
  have hAp := p2aStashAdv_isPPT pakeToApakeRealNetPort qR
  have hAc := p2aStashAdv_cost pakeToApakeRealNetPort qR
  have hRealCap := protocolCap_pakeToApakeLocal allow (hp hsL) (hp hoL) (hp hkL) (hp hcL)
    p2aBitsPort hAc C p2aScaleEnv hZ
  exact ⟨hns, fun h => hns h.2,
    protocolCap_selectFapake allow (hp hkL) p2aBitsPort S C p2aScaleEnv hZ,
    protocolCap_fapakeCleanProto allow (hp hkL) p2aBitsPort S C p2aScaleEnv hZ,
    Computational.protocolCap_of_eval_exec_eq
      (fun Z' κ => eval_exec_pakeToApakeLocalClean_eq allow sL oL kL cL _ C Z' κ []) hRealCap,
    hRealCap,
    execCap_selectFapake_of_cost allow (hp hkL) p2aBitsPort
      (p2aStashAdv_isPPT apakeIdealNetPort (.inr .listFiles)) C p2aScaleEnv hZ,
    execCap_selectFapake_compSim_pakeToApakeSimClean_of_cost allow
      PAKEtoAPAKEParamsEfficient.id p2aBitsPort hAp hAc C p2aScaleEnv hZ,
    execCap_pakeToApakeLocal_of_cost allow (hp hsL) (hp hoL) (hp hkL) (hp hcL)
      p2aBitsPort hAp hAc C p2aScaleEnv hZ⟩

/-- All four closed steadiness-free `IsPPT` execution laws hold on non-steady `p2aStashAdv` (and
`isPPT_ideal_exec_selectFapake_of_cost` also accepts `pakeToApakeSimClean` directly without any
`AdversaryRequestCostBounded` premise) and with zero length schedules (no eventual lower bounds). -/
private example (allow : Bool) (C : Finset (Fin 2)) :
    let z0 : ℕ → ℕ := fun _ => 0
    let A := p2aStashAdv pakeToApakeRealNetPort (.inr (.sub 1 (.inr ⟨⟨[]⟩, [], []⟩)))
    let Sst := p2aStashAdv apakeIdealNetPort (.inr .listFiles)
    ¬ SteadyAdversaryAdmissible apakeIdealNetPort p2aBitsPort Sst ∧
    IsPPT encBool (fun κ z => exec (selectFapake allow z0).toProtocol Sst C p2aScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (selectFapake allow z0).toProtocol
      (pakeToApakeSimClean z0 z0 z0 z0) C p2aScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (selectFapake allow z0).toProtocol
      (compSim (pakeToApakeSimClean z0 z0 z0 z0) A) C p2aScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (selectFapake allow z0).toProtocol
      (compSim (pakeToApakeSim z0 z0 z0 z0) A) C p2aScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (composeHetFamily (pakeToApakeLocalHybrid allow z0 z0)
      (pakeToApakeSubProtocols z0 z0 z0)) A C p2aScaleEnv κ z) := by
  have hP0 : PAKEtoAPAKEParamsEfficient (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨.const 0, .const 0, .const 0, .const 0⟩
  have hnsI : ¬ SteadyAdversaryAdmissible apakeIdealNetPort p2aBitsPort
      (p2aStashAdv apakeIdealNetPort (.inr .listFiles)) :=
    not_steady_p2aStashAdv apakeIdealNetPort (.inr .listFiles)
      (r := fun k => (.inr (.fileList [(⟨List.replicate k true⟩, false)]) : p2aIdealR))
      fun _ _ h => by
        have h1 := (List.cons.inj (APAKEBackR.fileList.inj (Sum.inr.inj h))).1
        simpa using congrArg (fun p : APAKEUserId × Bool => p.1.raw.length) h1
  let qR : p2aRealQ := .inr (.sub 1 (.inr ⟨⟨[]⟩, [], []⟩))
  have hAp := p2aStashAdv_isPPT pakeToApakeRealNetPort qR
  have hAc := p2aStashAdv_cost pakeToApakeRealNetPort qR
  have hZp := p2aScaleEnv_isPPT p2aBitsPort
  have hZc := p2aScaleEnv_cost p2aBitsPort
  exact ⟨hnsI,
    isPPT_ideal_exec_selectFapake_of_cost allow (.const 0) p2aBitsPort
      (p2aStashAdv_isPPT apakeIdealNetPort (.inr .listFiles)) C hZp hZc,
    isPPT_ideal_exec_selectFapake_of_cost allow (.const 0) pakeToApakeRealNetPort
      (pakeToApakeSimClean_isPPT hP0) C (p2aScaleEnv_isPPT _) (p2aScaleEnv_cost _),
    isPPT_ideal_exec_pakeToApake_of_cost allow hP0 p2aBitsPort hAp hAc C hZp hZc,
    isPPT_ideal_exec_pakeToApakeSim_of_cost allow hP0 p2aBitsPort hAp hAc C hZp hZc,
    isPPT_real_exec_pakeToApake_of_cost allow hP0 p2aBitsPort hAp hAc C hZp hZc⟩

/-- `#10521` echo-doubling separation on the real source profiles: `p2aEchoDoubleAdv` is eligible
(including `SteadyAdversaryAdmissible`) and uncapped `Profile.all` accepts `p2aEchoFeedbackEnv`,
whereas both source profiles reject it via `¬ HasPolyRequestCost` and `AdversaryCap` also fails. -/
private example (C : Finset (Fin 2)) :
    (pakeToApakeExecCutSource p2aBitsPort).Eligible p2aBitsPort p2aEchoDoubleAdv ∧
    (Computational.Profile.all pakeToApakeRealNetPort).Tests
      apakePartyPort p2aBitsPort p2aEchoDoubleAdv C p2aEchoFeedbackEnv ∧
    ¬ (pakeToApakeExecCutSource p2aBitsPort).Tests
      apakePartyPort p2aBitsPort p2aEchoDoubleAdv C p2aEchoFeedbackEnv ∧
    ¬ (pakeToApakeCorruptServerExecCutSource p2aBitsPort).Tests
      apakePartyPort p2aBitsPort p2aEchoDoubleAdv C p2aEchoFeedbackEnv ∧
    ¬ Computational.AdversaryCap apakePartyPort pakeToApakeRealNetPort p2aBitsPort
      p2aEchoDoubleAdv C p2aEchoFeedbackEnv :=
  ⟨⟨p2aEchoDoubleAdv_isPPT _, p2aEchoDoubleAdv_steady _⟩, ⟨p2aEchoFeedbackEnv_isPPT, trivial⟩,
    fun h => p2aEcho_not_hasPolyRequestCost h.2, fun h => p2aEcho_not_hasPolyRequestCost h.2.1,
    p2aEcho_not_adversaryCap pakeToApakeRealNetPort C⟩

/-- `#10521` echo-doubling separation on the ideal `Profile.execCut` target profiles: uncapped
`Profile.all` accepts `p2aEchoFeedbackEnv`, whereas `pakeToApakeExecCutTarget` and
`fapakeExecCutTarget` both reject it via `¬ AdversaryCap`. -/
private example (keyLen : ℕ → ℕ) (C : Finset (Fin 2)) :
    (pakeToApakeExecCutTarget keyLen p2aBitsPort).Eligible p2aBitsPort p2aEchoDoubleAdv ∧
    (Computational.Profile.all apakeIdealNetPort).Tests
      apakePartyPort p2aBitsPort p2aEchoDoubleAdv C p2aEchoFeedbackEnv ∧
    ¬ (pakeToApakeExecCutTarget keyLen p2aBitsPort).Tests
      apakePartyPort p2aBitsPort p2aEchoDoubleAdv C p2aEchoFeedbackEnv ∧
    ¬ (fapakeExecCutTarget keyLen p2aBitsPort).Tests
      apakePartyPort p2aBitsPort p2aEchoDoubleAdv C p2aEchoFeedbackEnv :=
  ⟨⟨p2aEchoDoubleAdv_isPPT _, trivial⟩, ⟨p2aEchoFeedbackEnv_isPPT, trivial⟩,
    fun h => p2aEcho_not_adversaryCap apakeIdealNetPort C h.2.1,
    fun h => p2aEcho_not_adversaryCap apakeIdealNetPort C h.2.1⟩

/-- Global unboundedness of `(fapakeStaticUniform keyLen).toProtocol` and `fapakeCleanProto` via
`listFiles` on a state holding an arbitrarily long user id. -/
private example (allow : Bool) (keyLen : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (fapakeStaticUniform keyLen).toProtocol WordInterface.empty
        (WordInterface.protocol apakePartyPort apakeBackPort) ∧
    ¬ Machine.IsReplyBounded (fapakeCleanProto allow keyLen) WordInterface.empty
        (WordInterface.protocol apakePartyPort apakeBackPort) := by
  have hlen : ∀ (w : List Bool),
      w.length < (apakeBackPort.reply (.fileList [(⟨w⟩, false)])).length := fun w => by
    have : (encAPAKEUserId ⟨w⟩).length = w.length := rfl
    change w.length < (encAPAKEUserFlags [(⟨w⟩, false)]).length + 1
    simp only [encAPAKEUserFlags, length_encList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, length_encProd, this]
    omega
  constructor <;> rintro ⟨bound, -, hb⟩
  · let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let w := List.replicate (bound p + 1) true
    let s : APAKEState (List Bool) :=
      { secParam := 0, serverCorrupt := false, clientCorrupt := false,
        files := [(⟨w⟩, { password := [], compromised := false })] }
    have hmem : (APAKEBackR.fileList [(⟨w⟩, false)], s) ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0
          ((((fapakeStaticUniform keyLen).toProtocol 0 ∅).handle (.inr .listFiles)).run s)) := by
      simp only [fapakeStaticUniform, fapakeStatic, IdealFunctionality.toProtocol, fapakeOnBackdoor,
        APAKEState.fileViews, StateT.run, ProbOracleComp.lowerWith_sample,
        ProbOracleComp.support_sample, ProbComp.eval_pure, PMF.support_pure, List.map_cons,
        List.map_nil, s]
      exact Set.mem_singleton_self _
    have hle := hb p (.inr .listFiles) s _ hmem
    have hgt := hlen w
    change (apakeBackPort.reply (.fileList [(⟨w⟩, false)])).length ≤ bound p at hle
    have hwl : w.length = bound p + 1 := List.length_replicate
    omega
  · let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let w := List.replicate (bound p + 1) true
    let s : APAKEState (List Bool) :=
      { secParam := 0, serverCorrupt := false, clientCorrupt := false,
        files := [(⟨w⟩, { password := [], compromised := false })] }
    have hmem : (APAKEBackR.fileList [(⟨w⟩, false)], s) ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0
          (((fapakeCleanProto allow keyLen 0 ∅).handle (.inr .listFiles)).run s)) := by
      simp only [fapakeCleanProto, cleanAPAKEState, fapakeOnBackdoor, APAKEState.fileViews,
        StateT.run, ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample,
        ProbComp.eval_pure, PMF.support_pure, List.map_cons, List.map_nil, s]
      exact Set.mem_singleton_self _
    have hle := hb p (.inr .listFiles) s _ hmem
    have hgt := hlen w
    change (apakeBackPort.reply (.fileList [(⟨w⟩, false)])).length ≤ bound p at hle
    have hwl : w.length = bound p + 1 := List.length_replicate
    omega

/-- Global unboundedness of `pakeToApakeLocalClean` and `pakeToApakeStaticProtocol` via
`readServerSalt` on a state holding an arbitrarily long user id. -/
private example (allow : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (pakeToApakeLocalClean allow saltLen outLen keyLen kcLen)
        WordInterface.empty (WordInterface.protocol apakePartyPort pakeToApakeLocalNetPort) ∧
    ¬ Machine.IsReplyBounded (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
        WordInterface.empty (WordInterface.protocol apakePartyPort pakeToApakeLocalNetPort) := by
  have hlen : ∀ (w : List Bool),
      w.length < (pakeToApakeLocalNetPort.reply (.inl (.serverSalt (some (⟨w⟩, []))))).length :=
    fun w => by
      rw [length_localNet_reply_outer]
      have : (encAPAKEUserId ⟨w⟩).length = w.length := rfl
      change w.length < (encProd encAPAKEUserId encBits (⟨w⟩, [])).length + 3 + 1
      enc_len
  constructor <;> rintro ⟨bound, -, hb⟩
  · let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let w := List.replicate (bound p + 1) true
    let st : RealLocalState :=
      { realLocalInit 0 ∅ with proto := { (realLocalInit 0 ∅).proto with
          serverSessions := [(⟨[]⟩, { uid := ⟨w⟩, salt := [] })] } }
    have hmem : ((Sum.inl (.serverSalt (some (⟨w⟩, []))) : PAKEtoAPAKELocalNetR), st) ∈
        OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (((pakeToApakeLocalClean allow saltLen outLen keyLen kcLen 0 ∅).handle
            (.inr (.outer (.readServerSalt ⟨[]⟩)))).run st)) := by
      simp only [pakeToApakeLocalClean, cleanRealLocalState, realLocalCleanNet,
        realLocalCleanOuterNet, realLocalInit, PAKEtoAPAKEState.getServer, StateT.run,
        Finset.notMem_empty, ↓reduceIte, List.map_nil, List.lookup_cons, beq_self_eq_true,
        Option.map_some, pure_bind, ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample,
        ProbComp.eval_pure, PMF.support_pure, st]
      exact Set.mem_singleton_self _
    have hle : (pakeToApakeLocalNetPort.reply (.inl (.serverSalt (some (⟨w⟩, []))))).length ≤
        bound p := hb p (.inr (.outer (.readServerSalt ⟨[]⟩))) st _ hmem
    have hgt := hlen w
    have hwl : w.length = bound p + 1 := List.length_replicate
    omega
  · let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let w := List.replicate (bound p + 1) true
    obtain ⟨s₀, -⟩ :=
      (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen 0 ∅).init.eval.support_nonempty
    let pr : PAKEtoAPAKEState :=
      { secParam := 0, serverCorrupt := false, clientCorrupt := false,
        serverSessions := [(⟨[]⟩, { uid := ⟨w⟩, salt := [] })] }
    let s : (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen 0 ∅).State := (pr, s₀.2)
    have hmem : ((Sum.inl (.serverSalt (some (⟨w⟩, []))) : PAKEtoAPAKELocalNetR), s) ∈
        OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (((pakeToApakeStaticProtocol saltLen outLen keyLen kcLen 0 ∅).handle
            (.inr (.outer (.readServerSalt ⟨[]⟩)))).run s)) := by
      have hstep : (((pakeToApakeStaticProtocol saltLen outLen keyLen kcLen 0 ∅).handle
          (.inr (.outer (.readServerSalt ⟨[]⟩)))).run s) =
          pure (.inl (.serverSalt (some (⟨w⟩, []))), s) := by
        dsimp only [pakeToApakeStaticProtocol, composeHetFamily, pkgComposeHetFamily,
          pkgMultiHybridWrap, Machine.comp, pakeToApakeLocalHybrid, pakeToApakeCore,
          PAKEtoAPAKEState.getServer, StateT.run, Functor.map, StateT.map, s, pr]
        simp only [Finset.notMem_empty, ↓reduceIte, List.lookup_cons, beq_self_eq_true]
        rfl
      rw [hstep, ProbOracleComp.lowerWith_pure]
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff]
    have hle : (pakeToApakeLocalNetPort.reply (.inl (.serverSalt (some (⟨w⟩, []))))).length ≤
        bound p := hb p (.inr (.outer (.readServerSalt ⟨[]⟩))) s _ hmem
    have hgt := hlen w
    have hwl : w.length = bound p + 1 := List.length_replicate
    omega

/-- Global unboundedness of `pakeToApakeSimClean`: neither `Machine.IsReplyBounded` (via
`readClientConfirm` echoing a stored `kcC`) nor `AdversaryRequestCostBounded` (via
`deliverServerConfirm` forwarding a stored compromised `b₁.key` to `newKey`). -/
private example (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (pakeToApakeSimClean saltLen outLen keyLen kcLen)
        (WordInterface.net apakeIdealNetPort) (WordInterface.net pakeToApakeRealNetPort) ∧
    ¬ AdversaryRequestCostBounded apakeIdealNetPort pakeToApakeRealNetPort
        (pakeToApakeSimClean saltLen outLen keyLen kcLen) := by
  constructor
  · rintro ⟨bound, -, hb⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let w := List.replicate (bound p + 1) true
    let cr : SimClientRec :=
      { uid := ⟨[]⟩, salt := [], pakeBundle := some { key := [], kcS := [], kcC := w } }
    let s : PAKEtoAPAKESimState :=
      { secParam := 0, serverCorrupt := false, clientCorrupt := false,
        clientSessions := [(⟨[]⟩, cr)] }
    let q : p2aRealQ := .inr (.outer (.readClientConfirm ⟨[]⟩))
    have hmem : ((.inr (.inl (.confirmTag (some w))) : p2aRealR), s) ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) 0
          (((pakeToApakeSimClean saltLen outLen keyLen kcLen 0 ∅).handle q).run s)) := by
      simp only [pakeToApakeSimClean, cleanSimState, pakeToApakeSim, simHandleOuterNet,
        PAKEtoAPAKESimState.getClient, StateT.run, List.map_nil, Bool.false_eq_true, ↓reduceIte,
        List.lookup_cons, beq_self_eq_true, Option.bind_some, Option.map_some, pure_bind,
        ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure, q, s, cr]
      exact Set.mem_singleton_self _
    have hle : (pakeToApakeLocalNetPort.reply (.inl (.confirmTag (some w)))).length + 1 ≤
        bound p := hb p q s _ hmem
    rw [length_localNet_reply_outer] at hle
    change w.length + 4 + 1 + 1 ≤ bound p at hle
    have hwl : w.length = bound p + 1 := List.length_replicate
    omega
  · rintro ⟨budget, -, hb⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let q : p2aRealQ := .inr (.outer (.deliverServerConfirm ⟨[]⟩ []))
    let req := pakeToApakeRealNetPort.query q
    let w := List.replicate (budget p req + 1) true
    let cr : SimClientRec :=
      { uid := ⟨[]⟩, salt := [], pakeStatus := .compromised,
        pakeBundle := some { key := w, kcS := [], kcC := [] }, confirmed := false }
    let s : PAKEtoAPAKESimState :=
      { secParam := 0, serverCorrupt := false, clientCorrupt := false,
        clientSessions := [(⟨[]⟩, cr)] }
    have hc := hb p req s
    rw [show pakeToApakeRealNetPort.queryDecoder.decode req = q from
      pakeToApakeRealNetPort.queryDecoder.decode_enc q] at hc
    simp only [pakeToApakeSimClean, cleanSimState, pakeToApakeSim, simHandleOuterNet,
      queryIdealBackdoor, PAKEtoAPAKESimState.getClient, StateT.run, List.map_nil,
      List.lookup_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind_assoc,
      q, s, cr] at hc
    obtain ⟨h1, -⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
    change (apakeBackPort.query (.newKey ⟨[]⟩ 1 (some w))).length + 1 + 1 ≤ budget p req at h1
    have hw : w.length ≤ (apakeBackPort.query (.newKey ⟨[]⟩ 1 (some w))).length := by
      change w.length ≤
        (encProd encPAKESessionId (encProd encParty2 encOptBits) (⟨[]⟩, 1, some w)).length + 12
      have : (encOptBits (some w)).length = w.length + 1 := rfl
      enc_len
    have hwl : w.length = budget p req + 1 := List.length_replicate
    omega

/-! #### 2. Sanitization clamping boundaries and promoted-helper checks -/

/-- Off-invariant clamping boundaries for `cleanAPAKEState`, `cleanRealLocalState` (clamping
`.fresh` bundles, files, `ro`, and `pake.secParam` while keeping `.compromised` bundles intact), and
`cleanSimState` (clamping `files` and resetting `secParam` while keeping `clientSessions` intact).
-/
private example :
    let u : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let hq : PAKEtoAPAKEHashQuery := ⟨u, [true], [false]⟩
    let bigB : PAKEKeyBundle := ⟨[true, false], [true, true], [false, false]⟩
    let badI : APAKEState (List Bool) :=
      { secParam := 9, serverCorrupt := false, clientCorrupt := false,
        sessions := [(⟨0, sid⟩, ⟨u, some [true], .fresh, some (.key [true, false, true])⟩)] }
    let clI := cleanAPAKEState id 1 badI
    let badR : RealLocalState :=
      { proto := { (realLocalInit 0 ∅).proto with
          files := [(u, ⟨[true, false], [true, true], false⟩)] }
        pake := { (realLocalInit 9 ∅).pake with
          sessions := [(⟨0, sid⟩, ⟨[], .fresh, some bigB⟩),
            (⟨1, sid⟩, ⟨[], .compromised, some bigB⟩)] }
        ro := [(hq, [true, false, true])] }
    let clR := cleanRealLocalState id id id id 1 badR
    let cr : SimClientRec := ⟨u, [false], .compromised, some bigB, true⟩
    let badS : PAKEtoAPAKESimState :=
      { secParam := 7, serverCorrupt := false, clientCorrupt := false,
        files := [(u, ⟨[true, false], [true, true]⟩)], clientSessions := [(sid, cr)] }
    let clS := cleanSimState id id 1 badS
    cleanAPAKEOutput 1 (.key [true, false]) = .key [] ∧
    cleanAPAKEOutput 1 (.key [true]) = .key [true] ∧
    cleanAPAKEOutput 1 .abort = .abort ∧
    clI.secParam = 1 ∧ APAKECleanInv id 1 clI ∧ cleanAPAKEState id 1 clI = clI ∧
    cleanPAKEKeyBundle 1 1 bigB = ⟨[], [], []⟩ ∧
    cleanPAKEKeyBundle 2 2 bigB = bigB ∧
    clR.proto.files = [(u, ⟨[], [], false⟩)] ∧
    clR.pake.secParam = 1 ∧
    clR.pake.sessions = [(⟨0, sid⟩, ⟨[], .fresh, some ⟨[], [], []⟩⟩),
      (⟨1, sid⟩, ⟨[], .compromised, some bigB⟩)] ∧
    clR.ro = [(hq, [])] ∧
    RealCleanInv id id id id 1 clR ∧ cleanRealLocalState id id id id 1 clR = clR ∧
    clS.secParam = 1 ∧ clS.files = [(u, ⟨[], []⟩)] ∧ clS.clientSessions = [(sid, cr)] ∧
    SimCleanInv id id 1 clS ∧ cleanSimState id id 1 clS = clS :=
  ⟨rfl, rfl, rfl, rfl, cleanAPAKEState_inv id 1 _, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, cleanRealLocalState_inv id id id id 1 _,
    cleanRealLocalState_eq_of_inv (cleanRealLocalState_inv id id id id 1 _),
    rfl, rfl, rfl, cleanSimState_inv id id 1 _, rfl⟩

/-- Boundary checks for the promoted `length_clampWord_le_self`,
`assocWeightSum_upsertAssoc_of_{some,none}` (empty, miss, and duplicate-key first-match), and
`encWithReserve` / `decWithReserve` (round-trip and discarding a mismatched reserve prefix). -/
private example :
    let xs : List (ℕ × ℕ) := [(1, 2), (1, 9)]
    let res : List Bool → ℕ := fun _ => 3
    let hres : ComputableInPolyTime res encBits encUnary := .const 3
    (clampWord 1 [true, false]).length ≤ 2 ∧
    (clampWord 2 [true, false]).length ≤ 2 ∧
    assocWeightSum (fun _ v => v) (upsertAssoc 1 5 xs) + 2 =
      assocWeightSum (fun _ v => v) xs + 5 ∧
    assocWeightSum (fun _ v => v) (upsertAssoc 2 7 xs) =
      assocWeightSum (fun _ v => v) xs + 7 ∧
    assocWeightSum (fun _ v => v) (upsertAssoc 0 4 ([] : List (ℕ × ℕ))) = 4 ∧
    (encWithReserve encBits res [true, false]).length = 2 * 3 + 2 + 1 ∧
    (decWithReserve Decoder.bits res hres).decode (encWithReserve encBits res [true, false]) =
      [true, false] ∧
    (decWithReserve Decoder.bits res hres).decode (encProd encUnary encBits (0, [true])) =
      [true] :=
  ⟨length_clampWord_le_self 1 [true, false],
    length_clampWord_le_self 2 [true, false],
    assocWeightSum_upsertAssoc_of_some (fun _ v => v) 5 rfl,
    assocWeightSum_upsertAssoc_of_none (fun _ v => v) 7 rfl,
    assocWeightSum_upsertAssoc_of_none (fun _ v => v) 4 rfl,
    length_encWithReserve encBits _ [true, false],
    (decWithReserve Decoder.bits _ _).decode_enc [true, false],
    by
      change Decoder.bits.decode (dropDelimited (encProd encUnary encBits (0, [true]))) = [true]
      rw [encProd_apply, dropDelimited_delimit_append, Decoder.bits.decode_enc]⟩

end PAKEtoAPAKEExecCutTests

end CslibFrontierTests.Crypto.PAKEAttackWitnesses
