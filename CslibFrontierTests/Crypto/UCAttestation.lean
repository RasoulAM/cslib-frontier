/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# Tests for Platform Quote-Signing (`piPlatQuote`, `fplatQuote`, `attestSim`)

Positive, negative, and boundary witnesses covering:
* **Idealized plaintext storage ledger (`sealState`/`unsealState`):** round-trip unsealing,
  tampered-payload rejection, stale epoch-1 rejection on `piPlatQuote` and `fplatQuote` versus
  stale-epoch acceptance on `fplatQuoteNoCounter`, and explicit cleartext payload export with zero
  cryptographic resource calls;
* **Explicit parameter provisioning and verifier-supplied `(pk, hk)`:** pre-registration denial of
  `pollParams` and `attest`, honest verification under released `(pk, hk)`, rejection under
  mismatched verification key `pk'` or mismatched hash key `hk'` in both `piPlatQuote` and
  `(fplatQuote, attestSim)`, and `AttestState.acceptsParams` pre-acceptance boundary;
* **Post-provisioning hardware signing-key compromise (`0 ∈ C`) vs honest isolation (`0 ∉ C`):**
  `C = {0}` adversary retrieves `keys.sk` via `getSecretKey` and produces quotes for both a
  conflicting `prog₂ ≠ prog₁` tag and an uninstalled `eid'` accepted by honest verifier `1` in
  both `piPlatQuote` and `(fplatQuote, compSim (attestSim ...) _)`, while `C = ∅` returns
  `secretKey none` and `fplatQuote` unconditionally overrides `deliverVerify true` on unquoted
  claims;
* **Universally quantified single-session completeness and negative statement mismatch:**
  distinct input tuples (including empty `eid`, distinct and equal payloads) and rejection when
  verifier `1` checks a mismatched `QuoteClaim`;
* **Word port and `VerifyRequest` codec round-trips.**
-/

namespace CslibFrontierTests.Crypto.UCAttestation

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Attestation
open Cslib.ForMathlib.List (upsertAssoc upsertAssoc_length_le)
open Cslib.Probability Turing.MultiTapeTM

private noncomputable def keyedSig : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign sk msg := pure (sk ++ msg)
  verify pk msg sig := (pk == [true]) && (sig == [false] ++ msg)
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro _ pk sk hkeys msg sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys hsig
    obtain ⟨rfl, rfl⟩ := hkeys
    subst hsig
    simp

private def keyedHash (hk x : List Bool) : List Bool := hk ++ x

private theorem keyedSig_attestKeyGen_keys {κ : ℕ} {keys : AttestKeys}
    (hkeys : keys ∈ (attestKeyGen keyedSig κ).eval.support) :
    keys.pk = [true] ∧ keys.sk = [false] := by
  simp only [attestKeyGen, keyedSig, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨_, -, rfl⟩ := hkeys
  exact ⟨rfl, rfl⟩

private theorem keyedHash_quoteMsg_ne_cons (hk : List Bool) (stmt : QuoteClaim) :
    quoteMsg keyedHash (true :: hk) stmt ≠ quoteMsg keyedHash hk stmt := by
  intro h
  have h1 := congrArg (fun p => p.1) (encQuotePayload.injective h)
  have hlen := congrArg List.length h1
  simp only [Attestation.measure, keyedHash, List.cons_append, List.length_cons,
    List.length_append] at hlen
  omega

private theorem keyedHash_quoteMsg_ne_prog (hk : List Bool) (stmt : QuoteClaim) :
    quoteMsg keyedHash hk { stmt with prog := true :: stmt.prog } ≠ quoteMsg keyedHash hk stmt := by
  intro h
  have h1 := congrArg (fun p => p.1) (encQuotePayload.injective h)
  have h2 := List.append_cancel_left (as := hk) h1
  have h3 := congrArg (fun p => p.2) (encEnclaveIdProg.injective h2)
  have hlen := congrArg List.length h3
  simp only [List.length_cons] at hlen
  omega

private abbrev AttestEnv :=
  Environment 2 AttestInput AttestOutput
    (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)

private theorem none_bne_some_false : ((none : Option Bool) != some false) = true := rfl

local macro "run_piPlatQuote" : tactic => `(tactic| (
  rw [piPlatQuote, HybridFunctionality.exec_close, absorbAdversary_dummy]
  uc_norm [Machine.run, Machine.link, routeCorrupt, routeNet, HybridFunctionality.toMachine,
    attestHybrid, attestResource, queryParty, queryAdv, StateT.run, StateT.lift,
    AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier,
    AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some,
    Option.isNone, Option.isSome, List.contains, List.elem, List.cons_beq_cons, BEq.rfl,
    beq_self_eq_true, Nat.reduceAdd, Nat.reduceBEq, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.or_false, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, Finset.notMem_empty, Finset.mem_singleton, Fin.isValue,
    zero_ne_one, one_ne_zero, ↓reduceIte]))

local macro "run_fplatQuote_sim" : tactic => `(tactic| (
  rw [exec, execMachine, Machine.run_comp]
  uc_norm [Machine.run, Machine.link, corruptRouter, routeNet, liftAdversary, liftNet,
    Machine.liftRight, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
    fplatQuoteOnInputWith, fplatQuoteOnBackdoor, attestSim, queryParty, queryAdv, queryNet,
    StateT.run, StateT.lift, AttestState.acceptsParams, hasAcceptedParams,
    AttestState.acceptsQuote, lookupAttestVerify, none_bne_some_false, AttestState.verdict,
    hasQuotedPair, AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost,
    AttestSlots.onVerifier, AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc,
    List.lookup, Option.map_some, Option.isNone, Option.isSome, List.any_cons, List.any_nil,
    List.cons_beq_cons, BEq.rfl, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.or_false, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, decide_false, decide_true, and_self,
    Finset.notMem_empty, ↓reduceIte]))

/-! ### Cluster A: Idealized plaintext storage ledger (round-trip, tamper, rollback, cleartext) -/

private def storageLedgerEnv : AttestEnv := fun _ _ => do
  let eid := [true]
  let prog := [false]
  let p1 := [true, false]
  let p2 := [false, true]
  let _ ← queryParty (0 : Fin 2) (.install eid prog)
  let rSeal1 ← queryParty (0 : Fin 2) (.sealState eid p1)
  match rSeal1 with
  | some (.sealed (some blob1)) =>
    let expectedBlob : SealedBlob := { eid := eid, prog := prog, epoch := 1, payload := p1 }
    let rUnseal1 ← queryParty (0 : Fin 2) (.unsealState eid blob1)
    let rTamper ← queryParty (0 : Fin 2) (.unsealState eid { blob1 with payload := p2 })
    let rSeal2 ← queryParty (0 : Fin 2) (.sealState eid p2)
    match rSeal2 with
    | some (.sealed (some blob2)) =>
      let rUnseal2 ← queryParty (0 : Fin 2) (.unsealState eid blob2)
      let rStale ← queryParty (0 : Fin 2) (.unsealState eid blob1)
      return (blob1 == expectedBlob) &&
        (rUnseal1 == some (.unsealed (some p1))) &&
        (rTamper == some (.unsealed none)) &&
        (rUnseal2 == some (.unsealed (some p2))) &&
        (rStale == some (.unsealed none))
    | _ => return false
  | _ => return false

/-- Positive storage round-trip, negative tampered-payload and stale-epoch rejection, and explicit
cleartext-payload boundary on `piPlatQuote S H` for arbitrary `S`, `H`, `κ`, `z`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅ storageLedgerEnv κ z).eval =
      PMF.pure true := by
  have hneBlob :
      (({ eid := [true], prog := [false], epoch := 1, payload := [false, true] } : SealedBlob) ==
        { eid := [true], prog := [false], epoch := 1, payload := [true, false] }) = false := rfl
  unfold storageLedgerEnv
  run_piPlatQuote
  uc_norm [hneBlob, Machine.run, Machine.link, routeCorrupt, routeNet,
    HybridFunctionality.toMachine, attestHybrid, attestResource, queryParty, StateT.run,
    StateT.lift, AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some, List.contains, List.elem,
    List.cons_beq_cons, BEq.rfl, Nat.reduceAdd, Nat.reduceBEq, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, Finset.notMem_empty, ↓reduceIte]
  exact PMF.bind_const _ _

/-- Boundary comparison on `fplatQuote` vs `fplatQuoteNoCounter`: tampered blobs are rejected in
both, while stale epoch-1 blobs are rejected on `fplatQuote` (`checkEpoch = true`) and accepted on
`fplatQuoteNoCounter` (`checkEpoch = false`). -/
example :
    let run (checkEpoch : Bool) :=
      let s0 : AttestState := { platformCorrupt := false }
      let (_, s1) := fplatQuoteOnInputWith checkEpoch 0 (.install [true] [false]) s0
      let (oSeal1, s2) := fplatQuoteOnInputWith checkEpoch 0 (.sealState [true] [true, false]) s1
      let blob1 : SealedBlob :=
        { eid := [true], prog := [false], epoch := 1, payload := [true, false] }
      let (oTamper, s3) := fplatQuoteOnInputWith checkEpoch 0
        (.unsealState [true] { blob1 with payload := [false, true] }) s2
      let (_, s4) := fplatQuoteOnInputWith checkEpoch 0 (.sealState [true] [false, true]) s3
      let (oStale, _) := fplatQuoteOnInputWith checkEpoch 0 (.unsealState [true] blob1) s4
      (oSeal1, oTamper, oStale)
    let blob1 : SealedBlob :=
      { eid := [true], prog := [false], epoch := 1, payload := [true, false] }
    run true = (some (.sealed (some blob1)), some (.unsealed none), some (.unsealed none)) ∧
      run false =
        (some (.sealed (some blob1)), some (.unsealed none),
          some (.unsealed (some [true, false]))) := by
  decide

/-- Plaintext storage ledger boundary: `sealState` exports `secret` verbatim in `SealedBlob`
independently of `pub` (requiring no hardware sealing key or cryptographic resource call). -/
example (pub : Option (List Bool × List Bool)) (secret : List Bool) :
    let (_, s1) := ({} : AttestSlots).onInput true pub 0 (.install [true] [false])
    (s1.onInput true pub 0 (.sealState [true] secret)).1 =
      some (.sealed (some { eid := [true], prog := [false], epoch := 1, payload := secret })) := by
  simp [AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc]

/-! ### Cluster B: Explicit parameter provisioning and verifier-supplied `(pk, hk)` -/

private def preReleaseEnv : AttestEnv := fun _ _ => do
  let rParams0 ← queryParty (0 : Fin 2) .pollParams
  let _ ← queryParty (0 : Fin 2) (.install [true] [false])
  let _ ← queryParty (0 : Fin 2) (.attest [true] [] [])
  let _ ← queryAdv (.inr .tickAttest)
  let rQuote0 ← queryParty (0 : Fin 2) .pollQuote
  return (rParams0 == none) && (rQuote0 == none)

/-- Negative pre-registration witness: before `keyGen`/`tickKeyGen`, `pollParams` returns `none`
and `attest`/`tickAttest`/`pollQuote` yields no quote on `piPlatQuote S H`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅ preReleaseEnv κ z).eval =
      PMF.pure true := by
  unfold preReleaseEnv
  run_piPlatQuote
  exact PMF.bind_const _ _

private def verifyParamsEnv : AttestEnv := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) .keyGen
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryParty (0 : Fin 2) .pollParams
  match rParams with
  | some (.params pk hk) =>
    let _ ← queryParty (0 : Fin 2) (.install [true] [false])
    let _ ← queryParty (0 : Fin 2) (.attest [true] [true] [false])
    let _ ← queryAdv (.inr .tickAttest)
    let rQuote ← queryParty (0 : Fin 2) .pollQuote
    match rQuote with
    | some (.quote sig) =>
      let stmt : QuoteClaim := { eid := [true], prog := [false], inp := [true], out := [false] }
      let _ ← queryParty (1 : Fin 2) (.verify pk hk stmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rGood ← queryParty (1 : Fin 2) .pollVerify
      let _ ← queryParty (1 : Fin 2) (.verify [false] hk stmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rBadPk ← queryParty (1 : Fin 2) .pollVerify
      let _ ← queryParty (1 : Fin 2) (.verify pk (true :: hk) stmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rBadHk ← queryParty (1 : Fin 2) .pollVerify
      return (rGood == some (.verified true)) &&
        (rBadPk == some (.verified false)) &&
        (rBadHk == some (.verified false))
    | _ => return false
  | _ => return false

/-- Positive provisioned-`(pk, hk)` verification and negative mismatched-`pk'` / mismatched-`hk'`
rejection on `piPlatQuote keyedSig keyedHash` for every `κ` and `z`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) ∅ verifyParamsEnv κ z).eval =
      PMF.pure true := by
  unfold verifyParamsEnv
  run_piPlatQuote
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
  have hneHk := keyedHash_quoteMsg_ne_cons keys.hk
    { eid := [true], prog := [false], inp := [true], out := [false] }
  have hneSig :
      ([false] ++ quoteMsg keyedHash keys.hk
          { eid := [true], prog := [false], inp := [true], out := [false] }) ≠
        ([false] ++ quoteMsg keyedHash (true :: keys.hk)
          { eid := [true], prog := [false], inp := [true], out := [false] }) := fun h =>
    hneHk (List.append_cancel_left (as := [false]) h).symm
  simp only [attestSign, attestVerify, keyedSig, hpk, hsk, ProbComp.eval_pure, PMF.pure_bind,
    beq_self_eq_true, Bool.true_and, List.cons_beq_cons, beq_false_of_ne hneSig]
  rfl

/-- Ideal-world counterpart of `verifyParamsEnv`: `(fplatQuote, attestSim keyedSig keyedHash)`
accepts under released `(pk, hk)` and rejects under mismatched `pk'` or mismatched `hk'`. -/
example (κ : ℕ) (z : List Bool) :
    (exec fplatQuote.toProtocol (attestSim keyedSig keyedHash) ∅ verifyParamsEnv κ z).eval =
      PMF.pure true := by
  unfold verifyParamsEnv
  run_fplatQuote_sim
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
  have hneHk := keyedHash_quoteMsg_ne_cons keys.hk
    { eid := [true], prog := [false], inp := [true], out := [false] }
  have hneSig :
      ([false] ++ quoteMsg keyedHash keys.hk
          { eid := [true], prog := [false], inp := [true], out := [false] }) ≠
        ([false] ++ quoteMsg keyedHash (true :: keys.hk)
          { eid := [true], prog := [false], inp := [true], out := [false] }) := fun h =>
    hneHk (List.append_cancel_left (as := [false]) h).symm
  have hneConsHk : keys.hk ≠ true :: keys.hk := fun h => by
    have hlen := congrArg List.length h
    simp only [List.length_cons] at hlen
    omega
  have hft : (false == true) = false := rfl
  simp only [attestSign, attestVerify, keyedSig, hpk, hsk, ProbComp.eval_pure, PMF.pure_bind,
    beq_self_eq_true, Bool.true_and, List.cons_beq_cons, beq_false_of_ne hneSig]
  uc_norm [Machine.run, Machine.link, corruptRouter, routeNet, liftAdversary, liftNet,
    Machine.liftRight, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
    fplatQuoteOnInputWith, fplatQuoteOnBackdoor, attestSim, queryParty, queryAdv, queryNet,
    StateT.run, StateT.lift, AttestState.acceptsParams, hasAcceptedParams,
    AttestState.acceptsQuote, lookupAttestVerify, none_bne_some_false, AttestState.verdict,
    hasQuotedPair, AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost,
    AttestSlots.onVerifier, AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc,
    List.lookup, Option.map_some, Option.isNone, Option.isSome, List.any_cons, List.any_nil,
    List.cons_beq_cons, BEq.rfl, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.or_false, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, decide_false, decide_true, and_self, Finset.notMem_empty,
    ↓reduceIte, attestVerify, keyedSig, hpk, beq_false_of_ne hneSig]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Bool.true_eq_false,
    Bool.false_eq_true, false_and, and_false, true_and, and_true, hneConsHk, hft,
    lookupAttestVerify_cons, lookupAttestVerify_nil, VerifyRequest.mk.injEq, ↓reduceIte,
    BEq.rfl, Bool.and_true]

/-- Pre-acceptance boundary on `AttestState.acceptsParams` / `hasAcceptedParams`: if `(pk, hk)`
already had an accepted verification in `verifyTable`, `deliverKeyGen pk hk` registers it only
when `platformCorrupt = true`. -/
example : ∀ c : Bool,
    let req : VerifyRequest :=
      { pk := [true], hk := [false],
        stmt := { eid := [], prog := [], inp := [], out := [] }, quote := [] }
    let s : AttestState :=
      { platformCorrupt := c, keyGenPending := true, verifyTable := [(true, req)] }
    hasAcceptedParams s.verifyTable [true] [false] = true ∧
      s.acceptsParams [true] [false] = c ∧
      (fplatQuoteOnBackdoor (.deliverKeyGen [true] [false]) s).2.params =
        if c then some ([true], [false]) else none := by
  decide

/-! ### Cluster C: Corrupted-platform key exposure (`0 ∈ C`) vs honest isolation (`0 ∉ C`) -/

private def corruptForgeEnv : AttestEnv := fun _ _ => do
  let _ ← queryAdv (.inl (0, .keyGen))
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryAdv (.inl (0, .pollParams))
  let _ ← queryAdv (.inl (0, .install [true] [false]))
  let rSk ← queryAdv (.inr .getSecretKey)
  match rParams, rSk with
  | .inl (some (.params pk hk)), .inr (.secretKey (some sk)) =>
    let stmtConflict : QuoteClaim :=
      { eid := [true], prog := [true], inp := [false], out := [true] }
    let stmtUninst : QuoteClaim :=
      { eid := [false], prog := [true], inp := [], out := [] }
    let sigConflict := sk ++ quoteMsg keyedHash hk stmtConflict
    let sigUninst := sk ++ quoteMsg keyedHash hk stmtUninst
    let _ ← queryParty (1 : Fin 2) (.verify pk hk stmtConflict sigConflict)
    let _ ← queryAdv (.inr .tickVerify)
    let rConflict ← queryParty (1 : Fin 2) .pollVerify
    let _ ← queryParty (1 : Fin 2) (.verify pk hk stmtUninst sigUninst)
    let _ ← queryAdv (.inr .tickVerify)
    let rUninst ← queryParty (1 : Fin 2) .pollVerify
    return (rConflict == some (.verified true)) && (rUninst == some (.verified true))
  | _, _ => return false

/-- Positive `0 ∈ C` (`C = {0}`) witness: corrupted platform retrieves `keys.sk` via
`getSecretKey` and forges quotes for both a conflicting `prog₂ ≠ prog₁` tag on an installed
enclave and an uninstalled `eid'`, both accepted by honest verifier `1` in BOTH `piPlatQuote` and
`(fplatQuote, compSim (attestSim ...) _)`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) {0} corruptForgeEnv κ z).eval =
      PMF.pure true ∧
    (exec fplatQuote.toProtocol
        (compSim (attestSim keyedSig keyedHash) (dummyAdversary 2 _ _))
        {0} corruptForgeEnv κ z).eval =
      PMF.pure true := by
  have hreal :
      (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) {0} corruptForgeEnv κ z).eval =
        PMF.pure true := by
    have hsm : ∀ {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
        (f : α → β) (x : StateT σ m α) (s : σ),
        (f <$> x) s = Prod.map f id <$> x s := StateT.run_map
    unfold corruptForgeEnv
    rw [piPlatQuote, HybridFunctionality.exec_close, absorbAdversary_dummy]
    uc_norm [Machine.run, Machine.link, routeCorrupt, routeNet, HybridFunctionality.toMachine,
      attestHybrid, attestResource, queryParty, queryAdv, StateT.run, StateT.lift, hsm,
      AttestSlots.onInput_zero, AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier,
      AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some,
      Option.isNone, Option.isSome, List.cons_beq_cons, BEq.rfl, beq_self_eq_true, Bool.not_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_eq_true, Finset.mem_singleton,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
    obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
    simp only [attestVerify, keyedSig, hpk, hsk, beq_self_eq_true, Bool.and_self]
  exact ⟨hreal, (eval_exec_piPlatQuote_of_mem keyedSig keyedHash (dummyAdversary 2 _ _)
    (Finset.mem_singleton_self (0 : Fin 2)) corruptForgeEnv κ z).symm.trans hreal⟩

private def honestSecretKeyProbeEnv : AttestEnv := fun _ _ => do
  let rSk ← queryAdv (.inr .getSecretKey)
  return rSk == .inr (.secretKey none)

/-- Negative `0 ∉ C` (`C = ∅`) witness: `getSecretKey` returns `none` in both `piPlatQuote S H`
and `(fplatQuote, attestSim S H)` for arbitrary `S`, `H`, `κ`, `z`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅ honestSecretKeyProbeEnv κ z).eval =
      PMF.pure true ∧
    (exec fplatQuote.toProtocol (attestSim S H) ∅ honestSecretKeyProbeEnv κ z).eval =
      PMF.pure true := by
  constructor
  · unfold honestSecretKeyProbeEnv
    run_piPlatQuote
    exact PMF.bind_const _ _
  · unfold honestSecretKeyProbeEnv
    run_fplatQuote_sim
    exact PMF.bind_const _ _

/-- Negative `0 ∉ C` unforgeability witness on `fplatQuote`: even if the backdoor proposes
`deliverVerify true`, `AttestState.verdict` forces `false` for a conflicting `prog₂ ≠ prog₁` claim
that was never quoted. -/
example :
    let stmtGood : QuoteClaim := { eid := [true], prog := [false], inp := [], out := [] }
    let stmtBad : QuoteClaim := { eid := [true], prog := [true], inp := [], out := [] }
    let reqBad : VerifyRequest := { pk := [true], hk := [false], stmt := stmtBad, quote := [true] }
    let s : AttestState :=
      { platformCorrupt := false, params := some ([true], [false]),
        quoteLog := [(stmtGood, [true])], pendingVerify := some reqBad }
    (fplatQuoteOnBackdoor (.deliverVerify true) s).2.verifyOut = some false := by
  decide

/-! ### Cluster D: Parameterized completeness instances and negative statement mismatch -/

/-- Parameterized honest-execution completeness holds across arbitrary `(eid, prog, inp, out,
payload₁, payload₂)`, including empty `eid`, distinct payloads, and equal payloads. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅
        (attestHonestEnv [] [true, false] [] [true] [false] [true]) κ z).eval = PMF.pure true ∧
    (exec fplatQuote.toProtocol (attestSim S H) ∅
        (attestHonestEnv [] [true, false] [] [true] [false] [true]) κ z).eval = PMF.pure true ∧
    (exec (piPlatQuote S H) (dummyAdversary 2 _ _) ∅
        (attestHonestEnv [false, true] [] [true] [] [true, true] [true, true]) κ z).eval =
      PMF.pure true :=
  ⟨eval_exec_piPlatQuote_honest_complete S H [] [true, false] [] [true] [false] [true] κ z,
    eval_exec_fplatQuote_honest_complete S H [] [true, false] [] [true] [false] [true] κ z,
    eval_exec_piPlatQuote_honest_complete S H [false, true] [] [true] [] [true, true]
      [true, true] κ z⟩

private def mismatchStmtEnv (eid prog inp out : List Bool) : AttestEnv := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) .keyGen
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryParty (0 : Fin 2) .pollParams
  match rParams with
  | some (.params pk hk) =>
    let _ ← queryParty (0 : Fin 2) (.install eid prog)
    let _ ← queryParty (0 : Fin 2) (.attest eid inp out)
    let _ ← queryAdv (.inr .tickAttest)
    let rQuote ← queryParty (0 : Fin 2) .pollQuote
    match rQuote with
    | some (.quote sig) =>
      let badStmt : QuoteClaim := { eid := eid, prog := true :: prog, inp := inp, out := out }
      let _ ← queryParty (1 : Fin 2) (.verify pk hk badStmt sig)
      let _ ← queryAdv (.inr .tickVerify)
      let rVer ← queryParty (1 : Fin 2) .pollVerify
      return rVer == some (.verified false)
    | _ => return false
  | _ => return false

/-- Negative statement-mismatch witness: verifying an honest quote against a modified `prog` tag
returns `some (.verified false)` on `piPlatQuote keyedSig keyedHash` for all inputs. -/
example (eid prog inp out : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (piPlatQuote keyedSig keyedHash) (dummyAdversary 2 _ _) ∅
        (mismatchStmtEnv eid prog inp out) κ z).eval =
      PMF.pure true := by
  unfold mismatchStmtEnv
  run_piPlatQuote
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hpk, hsk⟩ := keyedSig_attestKeyGen_keys hkeys
  have hneProg := keyedHash_quoteMsg_ne_prog keys.hk
    { eid := eid, prog := prog, inp := inp, out := out }
  have hneSig :
      ([false] ++ quoteMsg keyedHash keys.hk { eid := eid, prog := prog, inp := inp, out := out }) ≠
        ([false] ++ quoteMsg keyedHash keys.hk
          { eid := eid, prog := true :: prog, inp := inp, out := out }) := fun h =>
    hneProg (List.append_cancel_left (as := [false]) h).symm
  simp only [attestSign, attestVerify, keyedSig, hpk, hsk, ProbComp.eval_pure, PMF.pure_bind,
    beq_self_eq_true, Bool.true_and, beq_false_of_ne hneSig]

/-! ### Codec round-trips and scoped `grind` automation -/

/-- `VerifyRequest`, `AttestInput`, `AttestOutput`, `AttestNetQ`, and `AttestNetR` word codecs
round-trip cleanly on all new constructors. -/
example (req : VerifyRequest) :
    decVerifyRequest.decode (encVerifyRequest req) = req ∧
    attestIOPort.queryDecoder.decode (attestIOPort.query .keyGen) = .keyGen ∧
    attestIOPort.queryDecoder.decode (attestIOPort.query .pollParams) = .pollParams ∧
    attestIOPort.queryDecoder.decode
      (attestIOPort.query (.verify req.pk req.hk req.stmt req.quote)) =
      .verify req.pk req.hk req.stmt req.quote ∧
    attestIOPort.replyDecoder.decode (attestIOPort.reply (.params req.pk req.hk)) =
      .params req.pk req.hk ∧
    attestNetPort.queryDecoder.decode (attestNetPort.query .tickKeyGen) = .tickKeyGen ∧
    attestNetPort.queryDecoder.decode (attestNetPort.query .getSecretKey) = .getSecretKey ∧
    attestNetPort.replyDecoder.decode (attestNetPort.reply (.secretKey (some req.pk))) =
      .secretKey (some req.pk) :=
  ⟨decVerifyRequest.decode_enc req, decAttestInput.decode_enc .keyGen,
    decAttestInput.decode_enc .pollParams,
    decAttestInput.decode_enc (.verify req.pk req.hk req.stmt req.quote),
    decAttestOutput.decode_enc (.params req.pk req.hk),
    decAttestNetQ.decode_enc .tickKeyGen, decAttestNetQ.decode_enc .getSecretKey,
    decAttestNetR.decode_enc (.secretKey (some req.pk))⟩

section
open scoped Cslib.Crypto.Protocols.UC.Attestation

/-- Scoped `grind` equations resolve `lookupAttestVerify` chains directly for external clients. -/
example (req req' : VerifyRequest) (hne : req ≠ req') :
    lookupAttestVerify [(false, req), (true, req')] req' = some true := by
  grind

/-- Scoped `grind` equations preserve `platformCorrupt` across `fplatQuote` transitions. -/
example (s : AttestState) (i : Fin 2) (x : AttestInput) (q : AttestBackQ) :
    (fplatQuoteOnBackdoor q (fplatQuoteOnInputWith true i x s).2).2.platformCorrupt =
      s.platformCorrupt := by
  grind

end

/-! ### `Profile.execCut` target hardening, minimal hypotheses, and separation tests (`#10521`) -/

/-- Exercise the relocated `LookupUpdate` and `Ports` codec/query bounds and `ExecCut` port/profile
definitions directly. -/
example (k : List Bool) (v : EnclaveRecord) (xs : List (List Bool × EnclaveRecord))
    (stmt : QuoteClaim) {M : ℕ} (h1 : stmt.eid.length ≤ M) (h2 : stmt.prog.length ≤ M)
    (h3 : stmt.inp.length ≤ M) (h4 : stmt.out.length ≤ M)
    {eid prog payload : List Bool}
    (hinst : (attestIOPort.query (.install eid prog)).length ≤ M)
    (hseal : (attestIOPort.query (.sealState eid payload)).length ≤ M)
    (q : Fin 2 × AttestInput) :
    (upsertAssoc k v xs).length ≤ xs.length + 1 ∧
      (encList (encProd encBits encEnclaveRecord) (upsertAssoc k v xs)).length ≤
        (encList (encProd encBits encEnclaveRecord) xs).length +
          2 * ((encProd encBits encEnclaveRecord) (k, v)).length + 1 ∧
      (encQuoteClaim stmt).length ≤ 8 * M + 4 ∧
      (eid.length ≤ M ∧ prog.length ≤ M) ∧
      (eid.length ≤ M ∧ payload.length ≤ M) ∧
      (attestIOPort.query q.2).length ≤ (attestPartyPort.query q).length ∧
      (attestIOPort.query q.2).length ≤ (attestRealNetPort.query (.inl q)).length ∧
      (∃ c d : ℕ, ∀ w : List Bool,
        (attestPartyPort.query (attestPartyPort.queryDecoder.decode w)).length ≤
            c * (w.length + 1) ^ d ∧
          (attestRealNetPort.query (attestRealNetPort.queryDecoder.decode w)).length ≤
            c * (w.length + 1) ^ d) ∧
      attestIdealNetPort = WordPort.sum attestPartyPort attestBackPort ∧
      attestExecCutTarget attestRealNetPort =
        Computational.Profile.execCut attestPartyPort attestBackPort attestRealNetPort
          fplatQuote.toProtocol := by
  refine ⟨upsertAssoc_length_le k v xs, length_encList_upsertAssoc_le _ k v xs,
    length_encQuoteClaim_le h1 h2 h3 h4, length_install_query_le hinst,
    length_sealState_query_le hseal, length_attestIOPort_le_party q,
    length_attestIOPort_le_realNet q, exists_attestQuery_poly_bound, rfl, rfl⟩

private def attestBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def stashAdv {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ) :
    ExecAdversary 2 AttestInput AttestOutput NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle _ _ := do
      let r ← ProbOracleComp.query (.inr q0)
      pure ([], (WordPort.sum attestPartyPort net).reply r) }

private theorem stashAdv_costBounded {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ) :
    AdversaryRequestCostBounded (WordPort.sum attestPartyPort net) attestBitsPort
      (stashAdv net q0) := by
  refine ⟨fun _ _ => (net.query q0).length + 2, .const _, fun _ _ _ => ?_⟩
  refine ((OracleComp.IsCostBounded.query
    (cost := (WordInterface.net (WordPort.sum attestPartyPort net)).requestCost)
    (Sum.inr (Sum.inr q0))).bind fun _ => .pure _ 0).mono ?_
  change (true :: net.query q0).length + 1 ≤ (net.query q0).length + 2
  rw [List.length_cons]

private theorem not_steady_stashAdv {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ)
    (rFn : ∀ m, (Fin m → Bool) → NR)
    (hinj : ∀ m (f₁ f₂ : Fin m → Bool),
      (WordPort.sum attestPartyPort net).reply (.inr (rFn m f₁)) =
        (WordPort.sum attestPartyPort net).reply (.inr (rFn m f₂)) → f₁ = f₂) :
    ¬ SteadyAdversaryAdmissible (WordPort.sum attestPartyPort net) attestBitsPort
      (stashAdv net q0) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let netR := WordPort.sum attestPartyPort net
  let s0 : (stashAdv net q0 0 ∅).State := []
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let m := 2 * L + 1
  let replyOf (f : Fin m → Bool) : List Bool := netR.reply (.inr (rFn m f))
  let cap := (Finset.univ : Finset (Fin m → Bool)).sup fun f => (replyOf f).length
  let req0 : (WordInterface.net attestBitsPort).Channel × List Bool := ((), [])
  have hlen : ∀ f : Fin m → Bool, ((cert.codec 0 ∅).enc (replyOf f)).length ≤ L := fun f => by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle (stashAdv net q0) (WordInterface.net netR) (WordInterface.net attestBitsPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [stashAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf f),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨.inr (rFn m f),
          (WordInterface.net netR).mem_support_lowerWith_query
            (.inr q0) (.inr (rFn m f)) cap
            (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f)), ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve ⟨0, cap, ∅⟩ req0 s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : (Fin m → Bool) → Fin (L + 1) × (Fin L → Bool) := fun f =>
    let w := (cert.codec 0 ∅).enc (replyOf f)
    (⟨w.length, Nat.lt_succ_of_le (hlen f)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun f₁ f₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf f₁)).length =
        ((cert.codec 0 ∅).enc (replyOf f₂)).length := congrArg (fun x => x.1.val) h
    have hw : (cert.codec 0 ∅).enc (replyOf f₁) = (cert.codec 0 ∅).enc (replyOf f₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen f₁)⟩
        simpa only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hlenEq ▸ hi), Option.getD_some] using hbit
    exact hinj m f₁ f₂ ((cert.codec 0 ∅).enc.injective hw)
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] at hcard
  have hpow : (L + 1) * 2 ^ L < 2 ^ m := calc
    (L + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private def attestStashAdv := stashAdv attestNetPort .getSecretKey

private def attestIdealStashAdv := stashAdv attestBackPort .pollAttest

/-- Minimal-hypotheses coverage (`#10521`): `attestSim_isPPT`, `isPPT_compSim_attestSim`, and
all three `protocolCap_*` theorems hold for an arbitrary polynomially length-bounded function `H`
(no `ComputableInPolyTime H` hypothesis), non-steady `attestStashAdv` / `attestIdealStashAdv` (no
`SteadyAdversaryAdmissible` or `A.IsPPT` hypothesis), and an arbitrary deterministic zero-query
environment `fun κ z => pure (f κ z)` (no `Z.IsPPT` hypothesis). -/
example (S : WordSignatureScheme) (C : Finset (Fin 2))
    (H : List Bool → List Bool → List Bool)
    (hH : ∃ ℓ : ℕ → ℕ, Cslib.PolynomiallyBounded ℓ ∧
      ∀ hk x, (H hk x).length ≤ ℓ (hk.length + x.length))
    (f : ℕ → List Bool → Bool) :
    let Z : Environment 2 AttestInput AttestOutput (List Bool) (List Bool) :=
      fun κ z => pure (f κ z)
    (attestSim S keyedHash).IsPPT attestIdealNetPort attestRealNetPort ∧
    (compSim (attestSim S keyedHash) (dummyAdversary 2 _ _)).IsPPT
      attestIdealNetPort attestRealNetPort ∧
    ¬ SteadyAdversaryAdmissible attestRealNetPort attestBitsPort attestStashAdv ∧
    ¬ SteadyAdversaryAdmissible attestIdealNetPort attestBitsPort attestIdealStashAdv ∧
    Computational.ProtocolCap attestPartyPort attestNetPort (piPlatQuote S H)
      attestStashAdv C Z ∧
    Computational.ProtocolCap attestPartyPort attestBackPort fplatQuote.toProtocol
      attestIdealStashAdv C Z ∧
    Computational.ProtocolCap attestPartyPort attestBackPort fplatQuote.toProtocol
      (compSim (attestSim S H) attestStashAdv) C Z := by
  intro Z
  have hkh : ComputableInPolyTime (fun p : List Bool × List Bool => keyedHash p.1 p.2)
      (encProd encBits encBits) encBits := by
    dsimp only [keyedHash]
    realize_ppt
  have hZ : HasPolyRequestCost attestPartyPort attestBitsPort Z :=
    ⟨fun _ => 0, ComputableInPolyTime.const 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hnotReal : ¬ SteadyAdversaryAdmissible attestRealNetPort attestBitsPort attestStashAdv := by
    refine not_steady_stashAdv attestNetPort .getSecretKey
      (fun _ f => .secretKey (some (List.ofFn f))) fun _ f₁ f₂ eq => ?_
    have hinj := attestRealNetPort.replyDecoder.decode_enc (.inr (.secretKey (some (List.ofFn f₁))))
      ▸ attestRealNetPort.replyDecoder.decode_enc (.inr (.secretKey (some (List.ofFn f₂)))) ▸
      congrArg attestRealNetPort.replyDecoder.decode eq
    exact List.ofFn_injective (Option.some.inj (AttestNetR.secretKey.inj (Sum.inr.inj hinj)))
  have hnotIdeal :
      ¬ SteadyAdversaryAdmissible attestIdealNetPort attestBitsPort attestIdealStashAdv := by
    refine not_steady_stashAdv attestBackPort .pollAttest
      (fun _ f => .attestPending (some ⟨List.ofFn f, [], [], []⟩)) fun _ f₁ f₂ eq => ?_
    have hinj := attestIdealNetPort.replyDecoder.decode_enc
        (.inr (.attestPending (some ⟨List.ofFn f₁, [], [], []⟩))) ▸
      attestIdealNetPort.replyDecoder.decode_enc
        (.inr (.attestPending (some ⟨List.ofFn f₂, [], [], []⟩))) ▸
      congrArg attestIdealNetPort.replyDecoder.decode eq
    have hs :=
      QuoteClaim.mk.inj (Option.some.inj (AttestBackR.attestPending.inj (Sum.inr.inj hinj)))
    exact List.ofFn_injective hs.1
  exact ⟨attestSim_isPPT S hkh,
    isPPT_compSim_attestSim S hkh (steadyAdversaryAdmissible_dummy 2 attestRealNetPort),
    hnotReal, hnotIdeal,
    protocolCap_piPlatQuote S hH attestBitsPort
      (stashAdv_costBounded attestNetPort .getSecretKey) C Z hZ,
    protocolCap_fplatQuote attestBitsPort
      (stashAdv_costBounded attestBackPort .pollAttest) C Z hZ,
    protocolCap_fplatQuote_compSim_attestSim S hH attestBitsPort
      (stashAdv_costBounded attestNetPort .getSecretKey) C Z hZ⟩

/-- Scaling auxiliary-input sampler emitting `1^κ` for `attestExecCutSource` tests. -/
private def attestExecCutDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem attestExecCutDraw_isPPT : IsPPTOn encUnary encBits attestExecCutDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private def attestExecCutEnvOf {NQ : Type} (NR : Type) (tickQ : NQ) :
    Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput NQ)
      (RoutedNetR AttestOutput NR) :=
  fun κ z => do
    let _ ← ProbOracleComp.query
      (Sum.inl (1, AttestInput.verify (List.replicate κ false) z
        { eid := [], prog := [], inp := [], out := [] } []))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr tickQ))
    let r : Option AttestOutput ← ProbOracleComp.query (Sum.inl (1, AttestInput.pollVerify))
    return decide (r = some (AttestOutput.verified true))

/-- Scaling real-network interactive environment reading `(κ, z)` (`#10521`). -/
private def attestExecCutEnv := attestExecCutEnvOf AttestNetR AttestNetQ.tickVerify

/-- Scaling ideal-backdoor interactive environment companion (`#10521`). -/
private def attestExecCutIdealEnv :=
  attestExecCutEnvOf AttestBackR (AttestBackQ.deliverVerify true)

private theorem attestExecCutEnv_isPPT :
    attestExecCutEnv.IsPPT attestPartyPort attestRealNetPort := by
  let iE := WordInterface.exec attestPartyPort attestRealNetPort
  have hver : ComputableInPolyTime
      (fun e : EnvParam =>
        ((1 : Fin 2), AttestInput.verify (List.replicate e.secParam false) e.aux
          { eid := [], prog := [], inp := [], out := [] } []))
      encEnvParam (encProd (encFinEnum (Fin 2)) encAttestInput) := by realize_ppt
  have hq1 : IsOraclePPTOn (Operation := iE.Channel) encEnvParam attestPartyPort.reply
      (fun e : EnvParam => ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (Sum.inl (1, AttestInput.verify (List.replicate e.secParam false)
          e.aux { eid := [], prog := [], inp := [], out := [] } [])))) :=
    IsOraclePPTOn.iff_encoded.mpr <| iE.isOraclePPTOn_lowerWith_query
      (limit := EnvParam.replyBound) (.const (Sum.inl ())) hver.encoding_comp (by fun_prop)
  have hget (q : (Fin 2 × AttestInput) ⊕ RoutedNetQ 2 AttestInput AttestNetQ) :
      IsOraclePPTOn (Operation := iE.Channel) encEnvParam (iE.reply q)
        (fun e => ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query q)) :=
    IsOraclePPTOn.iff_encoded.mpr <| iE.isOraclePPTOn_lowerWith_query (query := fun _ => q)
      (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)
  have hseq {α : Type} {eα}
      {p : EnvParam → ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)) α}
      {k : EnvParam → ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)) Bool}
      (hp : IsOraclePPTOn (Operation := iE.Channel) encEnvParam eα
        (fun e => ProbOracleComp.lowerWith iE e.replyBound (p e)))
      (hk : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
        (fun e => ProbOracleComp.lowerWith iE e.replyBound (k e))) :
      IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
        (fun e => ProbOracleComp.lowerWith iE e.replyBound (p e >>= fun _ => k e)) :=
    (hp.bind_with (second := fun e _ => ProbOracleComp.lowerWith iE e.replyBound (k e))
      (hk.preprocess (.fst encEnvParam _))).congr
      fun _ _ o s => congrArg (fun prog => ProbOracleComp.runWith o prog s) (by
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind])
  have hpoll : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e => ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (.inl (1, .pollVerify)) >>= fun r =>
          pure (decide (r = some (.verified true))))) :=
    ((hget (.inl (1, .pollVerify))).map
      (ComputableInPolyTime.id'.decide_eq' (.const (some (AttestOutput.verified true))))).congr
      fun _ _ o s => congrArg (fun p => ProbOracleComp.runWith o p s) (by
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_pure_bind])
  exact hseq hq1 (hseq (hget (.inr (.inr .tickVerify))) hpoll)

private theorem attestExecCutEnvOf_cost {NQ NR : Type} (net : WordPort NQ NR) (tickQ : NQ) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec attestPartyPort (WordPort.sum attestPartyPort net)).requestCost
        (attestExecCutEnvOf NR tickQ κ z) (B (κ, z)) := by
  have hlen : ComputableInPolyTime
      (fun p : ℕ × List Bool => (attestPartyPort.query (1, AttestInput.verify
        (List.replicate p.1 false) p.2 { eid := [], prog := [], inp := [], out := [] } [])).length)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (by
      have hver : ComputableInPolyTime
          (fun p : ℕ × List Bool => ((1 : Fin 2), AttestInput.verify
            (List.replicate p.1 false) p.2 { eid := [], prog := [], inp := [], out := [] } []))
          (encProd encUnary encBits) (encProd (encFinEnum (Fin 2)) encAttestInput) := by
        realize_ppt
      exact hver.encoding_comp)
  let c1 := (net.query tickQ).length + 2
  let c2 := (attestPartyPort.query (1, .pollVerify)).length + 2
  let B (p : ℕ × List Bool) : ℕ :=
    (attestPartyPort.query (1, AttestInput.verify (List.replicate p.1 false) p.2
      { eid := [], prog := [], inp := [], out := [] } [])).length + 2 + c1 + c2
  have hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary := by
    have _ := hlen
    realize_ppt [B]
  refine ⟨B, hB, fun κ z => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum,
      Sum.elim, B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum,
      Sum.elim, encSum_inr, List.length_cons, B, c1]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum,
    Sum.elim, encSum_inr, List.length_cons, B, c1, c2]
  omega

private theorem length_attestVerify_query_ge (κ : ℕ) (z : List Bool) :
    κ + z.length ≤
      (attestPartyPort.query (1, AttestInput.verify (List.replicate κ false) z
        { eid := [], prog := [], inp := [], out := [] } [])).length := by
  have hlo :
      2 * κ + 2 * z.length ≤
        (attestPartyPort.query (1, AttestInput.verify (List.replicate κ false) z
          { eid := [], prog := [], inp := [], out := [] } [])).length := by
    enc_len [attestPartyPort, WordPort.party, attestIOPort, WordPort.ofDecoder,
      encAttestInput_apply, encAttestInput_toSum, encAttestInputPayload,
      encQuoteClaim_apply, encQuoteClaimFields]
  omega

/-- Non-constancy and polynomial request-cost bounds for the `(κ, z)`-scaling environments
`attestExecCutEnv` and `attestExecCutIdealEnv` (`#10521`). -/
example :
    IsPPTOn encUnary encBits attestExecCutDraw ∧
    (¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec attestPartyPort attestRealNetPort).requestCost
      (attestExecCutEnv κ z) B0) ∧
    (¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec attestPartyPort attestIdealNetPort).requestCost
      (attestExecCutIdealEnv κ z) B0) ∧
    (∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec attestPartyPort attestIdealNetPort).requestCost
        (attestExecCutIdealEnv κ z) (B (κ, z))) := by
  refine ⟨attestExecCutDraw_isPPT, ?_, ?_,
    attestExecCutEnvOf_cost attestBackPort (AttestBackQ.deliverVerify true)⟩
  · rintro ⟨B0, hB0⟩
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
    have hlen := length_attestVerify_query_ge (B0 + 1) []
    dsimp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum,
      WordInterface.net, attestRealNetPort, WordPort.sum, Sum.elim] at hle
    omega
  · rintro ⟨B0, hB0⟩
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
    have hlen := length_attestVerify_query_ge (B0 + 1) []
    dsimp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum,
      WordInterface.net, attestIdealNetPort, WordPort.sum, Sum.elim] at hle
    omega

/-- Positive non-vacuity (`#10521`): `attestExecCutSource` is inhabited by `dummyAdversary` and
`attestExecCutEnv`, giving both closed steadiness-free `IsPPT` execution output laws. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) (C : Finset (Fin 2)) :
    let D :=
      dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)
    (attestExecCutSource attestRealNetPort).Tests attestPartyPort attestRealNetPort D C
      attestExecCutEnv ∧
    IsPPT encBool (fun κ z => exec (piPlatQuote S H) D C attestExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec fplatQuote.toProtocol
      (compSim (attestSim S H) D) C attestExecCutEnv κ z) := by
  intro D
  have hD := Adversary.isPPT_dummyAdversary 2 attestRealNetPort
  have hcost := (steadyAdversaryAdmissible_dummy 2 attestRealNetPort).requestCostBounded
  have htest : (attestExecCutSource attestRealNetPort).Tests attestPartyPort attestRealNetPort D C
      attestExecCutEnv :=
    ⟨attestExecCutEnv_isPPT, attestExecCutEnvOf_cost attestNetPort AttestNetQ.tickVerify⟩
  exact ⟨htest,
    isPPT_real_exec_piPlatQuote_execCut S H hH attestRealNetPort hD hcost C htest,
    isPPT_ideal_exec_piPlatQuote_execCut S H hH attestRealNetPort hD hcost C htest⟩

/-- Positive non-vacuity (`#10521`): `piPlatQuote_execCut_witness` and
`piPlatQuote_emulatesOn_execCut` instantiate on `dummyAdversary` and `attestExecCutEnv` with
`Negligible` distinguishing advantage against `attestExecCutDraw`. -/
example (S : WordSignatureScheme) (hS : S.EUFCMA) (H : List Bool → List Bool → List Bool)
    (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) (C : Finset (Fin 2)) :
    let D :=
      dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)
    (attestExecCutSource attestRealNetPort).Eligible attestRealNetPort D ∧
    ∃ Sim, (attestExecCutTarget attestRealNetPort).Eligible attestRealNetPort Sim ∧
      (attestExecCutTarget attestRealNetPort).Tests attestPartyPort attestRealNetPort Sim C
        attestExecCutEnv ∧
      Computational.Close (exec (piPlatQuote S H) D C attestExecCutEnv)
        (exec fplatQuote.toProtocol Sim C attestExecCutEnv) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (piPlatQuote S H) D C attestExecCutEnv)
          attestExecCutDraw κ)
        (Computational.sampled (exec fplatQuote.toProtocol Sim C attestExecCutEnv)
          attestExecCutDraw κ)) := by
  intro D
  have hD : (attestExecCutSource attestRealNetPort).Eligible attestRealNetPort D :=
    ⟨Adversary.isPPT_dummyAdversary 2 attestRealNetPort,
      steadyAdversaryAdmissible_dummy 2 attestRealNetPort⟩
  have htest : (attestExecCutSource attestRealNetPort).Tests attestPartyPort attestRealNetPort D C
      attestExecCutEnv :=
    ⟨attestExecCutEnv_isPPT, attestExecCutEnvOf_cost attestNetPort AttestNetQ.tickVerify⟩
  obtain ⟨Sim, hw⟩ := piPlatQuote_emulatesOn_execCut S hS H hCR hH attestRealNetPort D hD
  have hclose := hw.close C attestExecCutEnv htest
  have _ := (piPlatQuote_execCut_witness S hS H hCR hH attestRealNetPort hD).close C
    attestExecCutEnv htest attestExecCutDraw attestExecCutDraw_isPPT
  exact ⟨hD, Sim, hw.eligible, hw.carry C attestExecCutEnv htest, hclose,
    hclose attestExecCutDraw attestExecCutDraw_isPPT⟩

private def attestDoublingAdv :
    ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem attestDoublingAdv_isPPT :
    attestDoublingAdv.IsPPT attestRealNetPort attestBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
      EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private def attestFeedbackEnv :
    Environment 2 AttestInput AttestOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

/-- `attestFeedbackEnv` is PPT under `attestPartyPort` and `attestBitsPort` (`#10521`). -/
example : attestFeedbackEnv.IsPPT attestPartyPort attestBitsPort := by
  let iE := WordInterface.exec attestPartyPort attestBitsPort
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
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [attestFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

/-- `attestDoublingAdv` is eligible under `attestExecCutSource attestBitsPort` (`#10521`). -/
example : (attestExecCutSource attestBitsPort).Eligible attestBitsPort attestDoublingAdv :=
  ⟨attestDoublingAdv_isPPT,
    (Nonempty.some attestDoublingAdv_isPPT).exists_steady_of_subsingleton
      fun _ _ => inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0,
      fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 2 AttestInput AttestOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec attestPartyPort attestBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 AttestInput AttestOutput (List Bool) (List Bool)) (.inr u)) w >>= cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 AttestInput AttestOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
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
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem attest_not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap attestPartyPort net attestBitsPort S C attestFeedbackEnv := by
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
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Negative `#10521` separation: `attestExecCutTarget attestBitsPort` rejects
`(compSim (attestSim S H) attestDoublingAdv, C, attestFeedbackEnv)` (`¬ AdversaryCap`), so
`attestExecCutSource attestBitsPort` rejects `attestFeedbackEnv`. -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2)) :
    let Sim := compSim (attestSim S H) attestDoublingAdv
    ¬ (attestExecCutTarget attestBitsPort).Tests attestPartyPort attestBitsPort Sim C
      attestFeedbackEnv ∧
    ¬ (attestExecCutSource attestBitsPort).Tests attestPartyPort attestBitsPort attestDoublingAdv C
      attestFeedbackEnv := by
  intro Sim
  have hrej : ¬ (attestExecCutTarget attestBitsPort).Tests attestPartyPort attestBitsPort Sim C
      attestFeedbackEnv := fun h =>
    attest_not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [Sim, compSim, Machine.comp, attestDoublingAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩)
      ((Computational.Profile.tests_execCut_iff attestPartyPort attestBackPort attestBitsPort
        fplatQuote.toProtocol Sim C attestFeedbackEnv).mp h).2.1
  have hnotSrcCap := attest_not_adversaryCap_feedbackEnv (net := attestRealNetPort)
    (S := attestDoublingAdv) C fun _ _ s => ⟨s, by
      dsimp only [attestDoublingAdv, StateT.run]
      rfl⟩
  exact ⟨hrej, fun h => hnotSrcCap
    ((attestDoublingAdv_isPPT.liftAdversary (party := attestPartyPort)).replyCapOn_of_cost C
      attestFeedbackEnv h.2)⟩

/-- Negative `#10521` unboundedness boundaries: `fplatQuote.toProtocol` is not globally
`Machine.IsReplyBounded` and `attestSim S H` is not globally `AdversaryRequestCostBounded`
(motivating the reachable-state `ExecCap` / `ProtocolCap` invariants). -/
example (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) :
    ¬ Machine.IsReplyBounded fplatQuote.toProtocol WordInterface.empty
      (WordInterface.protocol attestPartyPort attestBackPort) ∧
    ¬ AdversaryRequestCostBounded attestIdealNetPort attestRealNetPort (attestSim S H) := by
  have hnoRB : ¬ Machine.IsReplyBounded fplatQuote.toProtocol WordInterface.empty
      (WordInterface.protocol attestPartyPort attestBackPort) := by
    rintro ⟨bound, _, hbound⟩
    let pk : List Bool := List.replicate (bound ⟨0, 0, ∅⟩ + 1) false
    let st : (fplatQuote.toProtocol 0 ∅).State :=
      { platformCorrupt := false, params := some (pk, []) }
    let res : protocolSpec 2 AttestInput AttestOutput AttestBackQ AttestBackR
        (.inl (0, .pollParams)) × (fplatQuote.toProtocol 0 ∅).State :=
      (some (.params pk []), st)
    have hrun : ((fplatQuote.toProtocol 0 ∅).handle (.inl (0, .pollParams))).run st = pure res :=
      rfl
    have hmem : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        (((fplatQuote.toProtocol 0 ∅).handle (.inl (0, .pollParams))).run st)) := by
      rw [hrun, ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    have hle := hbound ⟨0, 0, ∅⟩ (.inl (0, .pollParams)) st res hmem
    change (attestPartyPort.reply (some (.params pk []))).length ≤ bound ⟨0, 0, ∅⟩ at hle
    have hlen : pk.length ≤ (attestPartyPort.reply (some (.params pk []))).length := by
      enc_len [attestPartyPort, WordPort.party, attestIOPort, WordPort.ofDecoder,
        encAttestOutput_apply, encAttestOutput_toSum, encAttestOutputPayload]
    have hpk : pk.length = bound ⟨0, 0, ∅⟩ + 1 := List.length_replicate
    omega
  have hnoCost : ¬ AdversaryRequestCostBounded attestIdealNetPort attestRealNetPort
      (attestSim S H) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let qW : List Bool := attestRealNetPort.query (.inr .tickKeyGen)
    let pk : List Bool := List.replicate (bound p qW + 1) false
    have hc := hbound p qW { pk := pk, hk := [], sk := [] }
    rw [attestRealNetPort.queryDecoder.decode_enc] at hc
    simp only [attestSim, queryNet, StateT.run] at hc
    obtain ⟨_, hc2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hc2 (.inr (.keyGenPending true)))
    have hlen : pk.length ≤ (WordInterface.net attestIdealNetPort).requestCost
        (.inr (.inr (.deliverKeyGen pk []))) := by
      change pk.length ≤ (attestIdealNetPort.query (.inr (.deliverKeyGen pk []))).length + 1
      enc_len [attestIdealNetPort, WordPort.sum, attestBackPort, WordPort.ofDecoder,
        encAttestBackQ_apply, encAttestBackQ_toSum]
    have hpk : pk.length = bound p qW + 1 := List.length_replicate
    omega
  exact ⟨hnoRB, hnoCost⟩

end CslibFrontierTests.Crypto.UCAttestation
