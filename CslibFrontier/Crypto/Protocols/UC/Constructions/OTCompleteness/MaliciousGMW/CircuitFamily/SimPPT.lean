/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Simulator
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Certificates and `compSim` Closure for the Circuit-Family GMW Simulator

Original library infrastructure (no cited external theorem) certifying polynomial-time
computability of the `DenseAuthState` transitions (`evalWireOp`, `stepInput`, `stepBackdoor`,
`syncHonest`) and input extraction (`gmwFamilyExtractInput`), together with the unconditional
encoded-state bound, constant global `Machine.IsReplyBounded`, uniform strict-PPT certificate
(`maliciousGMWCircuitFamilySimCert`, `maliciousGMWCircuitFamilySim_isPPT`), and unrestricted
`compSim` closure (`isPPT_compSim_maliciousGMWCircuitFamilySim`) for
`maliciousGMWCircuitFamilySim` across growing `κ`-indexed families of De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (part of `#1212` / `#5285`).

## Model boundary and encoding choices

* **Fixed party count and word-port UC.** All word-port certificates hold for a fixed constant party
  count `n ≥ 1` (`[NeZero n]`, intrinsically required for a total `WordPort (Fin n × _) _`) in this
  library's static-corruption, pull-based, uniform strict-PPT word-port UC model
  (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with interactive Turing machine UC
  ([Canetti2020]) is claimed. The unconditional state bound
  `maliciousGMWCircuitFamilySim_boundedState` and `DenseAuthState.computableInPolyTime_evalWireOp` /
  `DenseAuthState.computableInPolyTime_syncHonest` / `computableInPolyTime_gmwFamilyExtractInput`
  hold for every `n : ℕ` (including `n = 0`). Top-level UC realization of `fsfeCircuitFamily` and
  OT-hybrid realization of `fAuthGMWWord` remain separate steps under `#1212`.
* **Minimal uniformity premises.** Strict-PPT certification assumes only
  `hwIn : ComputableInPolyTime wIn encUnary encUnary` and
  `hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode`, matching
  `CircuitFamily.HybridPPT`. Because `maliciousGMWCircuitFamilySim` never emits
  `.inl (some (.output _))`, its global reply-length bound is the constant `3 * n + 14` with **no**
  `PolynomiallyBounded wOut` hypothesis; `maliciousGMWCircuitFamilySim_boundedState` requires no
  uniformity hypothesis at all; `polyBounded_maliciousGMWCircuitFamilySim_stateBound` assumes only
  `PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C)` (no computability); and
  `DenseAuthState.computableInPolyTime_syncHonest` takes `wIn` in binary (`encNat`) rather than
  unary (`encUnary`).
* **No `of_finite`, `Decoder.finite`, or `encFinite` on wires, wire tables, states, or circuits.**
  Neither this module nor `CircuitFamily.Simulator` imports `MaliciousGMW.Certificates` or
  `MaliciousGMW.SimStep`. The simulator state uses the computable `denseAuthStateDecoder n` (with
  zero `Decoder.finite`); wire lookups and updates use clamped binary-indexed `listGetD_binary` and
  `listSet_binary_with`; output-bit indexing uses `binary_mod'`; `SFEBackdoorReply` status decoding
  uses `sfeBackPort_reply_status` with a total `Decoder.option` / `Decoder.bitString` decoder and
  equality against `.ack` (no `of_finite`); `Option AuthGMWOutput` replies use Boolean branching
  over constants (no `of_finite`); and `Cset = Finset.univ` / nonemptiness of `Cset` use
  injective-encoding equality against `Finset.univ` / `∅`.
* **Fixed-`n` finite-domain boundary.** As in the rest of the fixed-`n` word-port UC framework,
  `PPTCertificate.handle` tags the `Unit` channel with `encFinite`, `encPPTParam n` encodes
  `Finset (Fin n)` with `encFinite`, `computable_finset_mem` tests `i ∈ Cset` on fixed-`n`
  `Finset (Fin n) × Fin n`, and `finFn_apply'` / `finFn_update` dispatch over fixed `Fin n`. In
  addition, because `authGMWBackPort` is unexposed in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMWConcrete.lean` with no public
  reply-encoding lemma, a single private helper applies `ComputableInPolyTime.of_finite`
  solely to the fixed-`n` status tuple `BitString n × Bool × Bool` to construct
  `AuthGMWBackR.wireStatus` and `AuthGMWBackR.openStatus` (matching `fAuthGMWWord_isPPT` in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW/WordState.lean`). None of these depend on
  `κ`, `wIn`, `wOut`, wire IDs, wire tables, or circuits.
* **Unrestricted `compSim` closure.** Because every activation normalizes its state to capacity
  `M := gmwCircuitFamilyCap n wIn wOut C κ`, every supported post-state encodes in at most
  `denseAuthStateBound n M` bits (polynomial in `κ`, independent of the pre-state, request, and
  number of oracle calls). Combined with the constant global reply bound `3 * n + 14`,
  `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` yields
  `isPPT_compSim_maliciousGMWCircuitFamilySim` for **every** strict-PPT adversary `A` with no
  `SteadyAdversaryAdmissible` or request-cost restriction.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimCert`: uniform strict-PPT certificate for
  `maliciousGMWCircuitFamilySim` using the computable `denseAuthStateDecoder n`.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_setRow_binary`,
  `Cslib.Crypto.Protocols.UC.computable_dense_openedBit`,
  `Cslib.Crypto.Protocols.UC.computable_dense_wireAt`,
  `Cslib.Crypto.Protocols.UC.computable_optBool_map_opened`,
  `Cslib.Crypto.Protocols.UC.computable_spec_lookupInBounds`,
  `Cslib.Crypto.Protocols.UC.computable_finset_nonempty`,
  `Cslib.Crypto.Protocols.UC.computable_idealReply_submitted`,
  `Cslib.Crypto.Protocols.UC.computable_sfeReply_openBit`: shared polynomial-time helpers for
  binary-indexed `DenseAuthState` row updates/lookups, filtered wire-spec lookup, corruption-set
  nonemptiness, and `sfeFamilyIdealNetPort` status/output-bit reply decoding.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.computableInPolyTime_evalWireOp`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.computableInPolyTime_stepInput`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.computableInPolyTime_stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.computableInPolyTime_syncHonest`: polynomial-time
  certificates for the `DenseAuthState` transitions.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwFamilyExtractInput`: polynomial-time
  certificate for row-major corrupted-input extraction.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_boundedState`,
  `Cslib.Crypto.Protocols.UC.polyBounded_maliciousGMWCircuitFamilySim_stateBound`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimCert_boundedState`: unconditional
  encoded-state upper bound `denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C κ)` and its
  polynomial bound in `(encPPTParam n p).length`.
* `Cslib.Crypto.Protocols.UC.length_reply_maliciousGMWCircuitFamilySim_le`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_isReplyBounded`: explicit constant
  `3 * n + 14` reply-length bound and global `Machine.IsReplyBounded`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWCircuitFamilySim`: uniform
  `Adversary.IsPPT` and unrestricted `compSim` closure for arbitrary strict-PPT adversaries.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open Cslib.Complexity (CircuitCode)

/-! ### Polynomial-time certificates for `DenseAuthState` transitions -/

section DensePolyTime

open ComputableInPolyTime

private abbrev encOptBool : Option Bool ↪ List Bool := encSilentOption encBool

private abbrev encSimOut (n : ℕ) [NeZero n] :
    (GMWCircuitFamilyRealR n × DenseAuthState n) ↪ List Bool :=
  encProd (gmwCircuitFamilyRealNetPort n).reply (encDenseAuthState n)

private abbrev encPartyStepOut (n : ℕ) [NeZero n] :
    (Option AuthGMWOutput × DenseAuthState n) ↪ List Bool :=
  encProd (authGMWPartyPort n).reply (encDenseAuthState n)

private abbrev encBackStepOut (n : ℕ) [NeZero n] :
    (AuthGMWBackR n × DenseAuthState n) ↪ List Bool :=
  encProd (authGMWBackPort n).reply (encDenseAuthState n)

private noncomputable abbrev encCorruptSet (n : ℕ) : Finset (Fin n) ↪ List Bool :=
  encFinite (Finset (Fin n))

private abbrev encWireCmdRow (n : ℕ) : (Fin n → Option (AuthGMWWireOp n)) ↪ List Bool :=
  encFinFn n (encSilentOption (encAuthGMWWireOp n))

private abbrev encOpenVoteRow (n : ℕ) : (Fin n → Fin n → Bool) ↪ List Bool :=
  encFinFn n (encBitString n)

private abbrev encBackStatusTuple (n : ℕ) : (BitString n × Bool × Bool) ↪ List Bool :=
  encProd (encBitString n) (encProd encBool encBool)

private theorem computable_bitString_ofFn {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Fin n → Bool}
    (hf : ∀ j : Fin n, ComputableInPolyTime (fun a => f a j) encIn encBool) :
    ComputableInPolyTime f encIn (encBitString n) :=
  (listToBits.comp (ofFn hf)).of_enc_eq fun _ => rfl

/-- Updating a row list at a binary-encoded index via `DenseAuthState.setRow` is polynomial-time. -/
theorem computable_setRow_binary {n : ℕ} {α γ : Type} {encIn : γ ↪ List Bool}
    {encRow : (Fin n → α) ↪ List Bool} {l : γ → List (Fin n → α)}
    {w : γ → ℕ} {row : γ → Fin n → α}
    (hl : ComputableInPolyTime l encIn (encList encRow))
    (hw : ComputableInPolyTime w encIn encNat)
    (hrow : ComputableInPolyTime row encIn encRow) :
    ComputableInPolyTime (fun a => DenseAuthState.setRow (l a) (w a) (row a))
      encIn (encList encRow) :=
  (listSet_binary_with hl hw hrow).of_enc_eq fun a =>
    congrArg (encList encRow) (congrArg ((l a).set (w a)) (funext (Vector.get_ofFn (row a))))

/-- Reading a single `DenseAuthState.opened` bit at a binary-encoded wire ID and unary `Fin n`
party index is polynomial-time. -/
theorem computable_dense_openedBit {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n} {w : γ → ℕ} {r : γ → Fin n}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (s a).opened.getD (w a) (fun _ => false) (r a))
      encIn encBool :=
  computable_bitString_apply
    (listGetD_binary (fun _ => false) (encDenseAuthState_opened_polyTime n hs) hw) hr

/-- Reading a `DenseAuthState.wires` slot at a binary-encoded wire ID is polynomial-time. -/
theorem computable_dense_wireAt {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n} {w : γ → ℕ}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => (s a).wires.getD (w a) none) encIn (encSilentOption encBool) :=
  listGetD_binary none (encDenseAuthState_wires_polyTime n hs) hw

private theorem computable_dense_wireCmdRow {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n} {w : γ → ℕ}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => (s a).wireCmd.getD (w a) (fun _ => none))
      encIn (encWireCmdRow n) :=
  listGetD_binary (encA := encWireCmdRow n) (fun _ => none)
    (encDenseAuthState_wireCmd_polyTime n hs) hw

private theorem computable_dense_openVotesAt {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n} {w : γ → ℕ} {r : γ → Fin n}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (s a).openVote.getD (w a) (fun _ _ => false) (r a))
      encIn (encBitString n) :=
  finFn_apply' (listGetD_binary (encA := encOpenVoteRow n) (fun _ _ => false)
    (encDenseAuthState_openVote_polyTime n hs) hw) hr

private theorem computable_back_ackIte (n : ℕ) [NeZero n] {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Bool} {t e : γ → DenseAuthState n}
    (hc : ComputableInPolyTime c encIn encBool)
    (ht : ComputableInPolyTime t encIn (encDenseAuthState n))
    (he : ComputableInPolyTime e encIn (encDenseAuthState n)) :
    ComputableInPolyTime
      (fun a => if c a then (AuthGMWBackR.ack, t a) else (AuthGMWBackR.ack, e a))
      encIn (encBackStepOut n) :=
  ((const (encOut := (authGMWBackPort n).reply) AuthGMWBackR.ack).prod
    (hc.ite' ht he)).of_enc_eq fun _ => by split_ifs <;> rfl

private theorem computable_dense_withAborted {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => ({ s a with aborted := true } : DenseAuthState n))
      encIn (encDenseAuthState n) :=
  encDenseAuthState_mk_polyTime n (encDenseAuthState_wires_polyTime n hs)
    (encDenseAuthState_inputVal_polyTime n hs) (encDenseAuthState_wireCmd_polyTime n hs)
    (encDenseAuthState_openVote_polyTime n hs) (encDenseAuthState_opened_polyTime n hs)
    (const true) (encDenseAuthState_canAbort_polyTime n hs)

/-- Mapping an `Option Bool` to `Option AuthGMWOutput` via `AuthGMWOutput.opened` is
polynomial-time over `(authGMWPartyPort n).reply` (without `of_finite`). -/
theorem computable_optBool_map_opened (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {o : γ → Option Bool}
    (ho : ComputableInPolyTime o encIn (encSilentOption encBool)) :
    ComputableInPolyTime (fun a => (o a).map AuthGMWOutput.opened)
      encIn (authGMWPartyPort n).reply :=
  (optionElimWithInput (body := fun _ b =>
      if b = true then some (AuthGMWOutput.opened true) else some (AuthGMWOutput.opened false))
    ho (const none)
    ((snd encIn encBool).ite'
      (const (encOut := (authGMWPartyPort n).reply) (some (AuthGMWOutput.opened true)))
      (const (encOut := (authGMWPartyPort n).reply) (some (AuthGMWOutput.opened false))))).of_enc_eq
    fun a => congrArg _ (by rcases o a with _ | (_ | _) <;> rfl)

/-- Fixed-`n` adapter into the unexposed `(authGMWBackPort n).reply` encoding (matching
`fAuthGMWWord_isPPT` in `CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW/WordState.lean`;
`AuthGMWConcrete.lean` provides no public reply-encoding lemma for `authGMWBackPort`). Depends only
on fixed `n`, never on `κ`, wires, or circuits. -/
private theorem computable_authGMWBackR_status (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} (mk : (Fin n → Bool) → Bool → Bool → AuthGMWBackR n)
    {votes : γ → Fin n → Bool} {flag ab : γ → Bool}
    (hv : ComputableInPolyTime votes encIn (encBitString n))
    (hf : ComputableInPolyTime flag encIn encBool)
    (hab : ComputableInPolyTime ab encIn encBool) :
    ComputableInPolyTime (fun a => mk (votes a) (flag a) (ab a))
      encIn (authGMWBackPort n).reply :=
  (ComputableInPolyTime.of_finite (encIn := encBackStatusTuple n)
    (encOut := (authGMWBackPort n).reply)
    (fun (v, d, a) => mk v d a)).comp
    (show ComputableInPolyTime (fun a => (votes a, flag a, ab a))
      encIn (encBackStatusTuple n) by realize_ppt)

private theorem computable_optBool_binop {γ : Type} {encIn : γ ↪ List Bool}
    (op : Bool → Bool → Bool) {x y : γ → Option Bool}
    (hx : ComputableInPolyTime x encIn encOptBool)
    (hy : ComputableInPolyTime y encIn encOptBool)
    (hop : ∀ {δ : Type} {eD : δ ↪ List Bool} {a b : δ → Bool},
      ComputableInPolyTime a eD encBool → ComputableInPolyTime b eD encBool →
      ComputableInPolyTime (fun z => op (a z) (b z)) eD encBool) :
    ComputableInPolyTime (fun z => match x z, y z with
      | some a, some b => some (op a b) | _, _ => none) encIn encOptBool :=
  let hinner : ComputableInPolyTime
      (fun p : γ × Bool => (y p.1).elim none fun b => some (op p.2 b))
      (encProd encIn encBool) encOptBool :=
    optionElimWithInput (body := fun (p : γ × Bool) b => some (op p.2 b))
      (by realize_ppt) (const none)
      ((optionSome encBool).comp (hop (by realize_ppt) (by realize_ppt)))
  (optionElimWithInput (body := fun z a => (y z).elim none fun b => some (op a b))
    hx (const none) hinner).of_enc_eq fun z =>
    congrArg _ (by cases x z <;> cases y z <;> rfl)

/-- Evaluating `DenseAuthState.evalWireOp` at a binary-encoded wire ID `w` and an
`encAuthGMWWireOp n` operation is polynomial-time for every `n : ℕ` (including `n = 0`). -/
@[fun_prop] theorem DenseAuthState.computableInPolyTime_evalWireOp (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {s : γ → DenseAuthState n} {w : γ → ℕ} {op : γ → AuthGMWWireOp n}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hop : ComputableInPolyTime op encIn (encAuthGMWWireOp n)) :
    ComputableInPolyTime (fun a => (s a).evalWireOp (w a) (op a)) encIn (encSilentOption encBool) :=
  let hbin (f : Bool → Bool → Bool)
      (hf : ∀ {δ : Type} {eD : δ ↪ List Bool} {a b : δ → Bool},
        ComputableInPolyTime a eD encBool → ComputableInPolyTime b eD encBool →
        ComputableInPolyTime (fun z => f (a z) (b z)) eD encBool) :=
    let hp := fst encIn (encProd encNat encNat)
    let hq := snd encIn (encProd encNat encNat)
    computable_optBool_binop f
      (computable_dense_wireAt (hs.comp hp) hq.fst')
      (computable_dense_wireAt (hs.comp hp) hq.snd') hf
  ((authGMWWireOp_cases_poly n (eg := encIn) (ed := encOptBool)
    (fI := fun a o => (s a).inputVal.getD (w a) (fun _ => none) o)
    (fC := fun _ b => some b)
    (fN := fun a w₁ => ((s a).wires.getD w₁ none).map (!·))
    (fX := fun a q => match (s a).wires.getD q.1 none, (s a).wires.getD q.2 none with
      | some x, some y => some (x ^^ y) | _, _ => none)
    (fA := fun a q => match (s a).wires.getD q.1 none, (s a).wires.getD q.2 none with
      | some x, some y => some (x && y) | _, _ => none)
    (finFn_apply' (listGetD_binary (fun _ => none)
      (encDenseAuthState_inputVal_polyTime n (hs.comp (fst _ _))) (hw.comp (fst _ _))) (snd _ _))
    (by realize_ppt)
    (optionMapWithInput (computable_dense_wireAt (hs.comp (fst _ _)) (snd _ _))
      (by realize_ppt))
    (hbin xor fun ha hb => bool_xor.comp (ha.prod hb)) (hbin and bool_and')).comp
      (id'.prod hop)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      cases op a with | input _ => rfl | gate g => cases g <;> rfl

private theorem computable_dense_setCmd {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n} {w : γ → ℕ} {i : γ → Fin n} {op : γ → AuthGMWWireOp n}
    {inVal : γ → List (Fin n → Option Bool)}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hop : ComputableInPolyTime op encIn (encAuthGMWWireOp n))
    (hin : ComputableInPolyTime inVal encIn (encList (encFinFn n encOptBool))) :
    ComputableInPolyTime
      (fun a => ({ s a with
        wireCmd := DenseAuthState.setRow (s a).wireCmd (w a)
          (Function.update ((s a).wireCmd.getD (w a) (fun _ => none)) (i a) (some (op a)))
        inputVal := inVal a } : DenseAuthState n))
      encIn (encDenseAuthState n) :=
  let hwc := encDenseAuthState_wireCmd_polyTime n hs
  let hrow := computable_dense_wireCmdRow hs hw
  encDenseAuthState_mk_polyTime n (encDenseAuthState_wires_polyTime n hs) hin
    (computable_setRow_binary hwc hw
      (finFn_update hrow hi ((optionSome (encAuthGMWWireOp n)).comp hop)))
    (encDenseAuthState_openVote_polyTime n hs) (encDenseAuthState_opened_polyTime n hs)
    (encDenseAuthState_aborted_polyTime n hs) (encDenseAuthState_canAbort_polyTime n hs)

private theorem computable_dense_cmdFree {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → DenseAuthState n} {w : γ → ℕ} {i : γ → Fin n}
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun a => ((s a).wireCmd.getD (w a) (fun _ => none) (i a)).isNone) encIn encBool :=
  (finFn_apply' (computable_dense_wireCmdRow hs hw) hi).optionIsNone

private theorem computable_stepInput_commit (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {M : γ → ℕ} {i : γ → Fin n} {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M encIn encNat)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime
      (fun (a, w, o, b) => (s a).stepInput (M a) (i a) (.commitInput w o b))
      (encProd encIn (encAuthGMWCommitPayload n)) (encPartyStepOut n) := by
  have ha := fst encIn (encAuthGMWCommitPayload n)
  have hp := snd encIn (encAuthGMWCommitPayload n)
  have hw := hp.fst'
  have ho := hp.snd'.fst'
  have hb := hp.snd'.snd'
  have hs' := hs.comp ha
  have hi' := hi.comp ha
  have hiv := encDenseAuthState_inputVal_polyTime n hs'
  have hiv' := (hi'.decide_eq' ho).ite_decide
    (computable_setRow_binary hiv hw
      (finFn_update (listGetD_binary (fun _ => none) hiv hw) ho ((optionSome encBool).comp hb))) hiv
  have hlt : ComputableInPolyTime (fun p : γ × (ℕ × Fin n × Bool) => decide (p.2.1 < M p.1))
      (encProd encIn (encAuthGMWCommitPayload n)) encBool := by realize_ppt
  have hcond := bool_and' hlt (computable_dense_cmdFree hs' hw hi')
  have hupd := computable_dense_setCmd hs' hw hi' ((computable_authGMWWireOp_input n).comp ho) hiv'
  exact ((const (encOut := (authGMWPartyPort n).reply) none).prod
    (hcond.ite' hupd hs')).of_enc_eq fun _ => by
    dsimp only [DenseAuthState.stepInput, Function.comp_apply]
    split_ifs <;> rfl

private theorem computable_stepInput_query (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {M : γ → ℕ} {s : γ → DenseAuthState n}
    {flag : γ × ℕ → Bool} {hit : γ × ℕ → Option AuthGMWOutput}
    (hM : ComputableInPolyTime M encIn encNat)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hflag : ComputableInPolyTime flag (encProd encIn encNat) encBool)
    (hhit : ComputableInPolyTime hit (encProd encIn encNat) (authGMWPartyPort n).reply) :
    ComputableInPolyTime
      (fun p : γ × ℕ =>
        if decide (p.2 < M p.1) && flag p then (hit p, s p.1)
        else if (s p.1).aborted then (some .aborted, s p.1) else (none, s p.1))
      (encProd encIn encNat) (encPartyStepOut n) := by
  realize_ppt

/-- Executing `DenseAuthState.stepInput` at a binary-encoded capacity `M`, unary `Fin n` party
index, and `(authGMWInputPort n).query` request is polynomial-time for every fixed `n ≥ 1`
(`[NeZero n]`). -/
@[fun_prop] theorem DenseAuthState.computableInPolyTime_stepInput (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {M : γ → ℕ} {i : γ → Fin n} {x : γ → AuthGMWInput n}
    {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M encIn encNat)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hx : ComputableInPolyTime x encIn (authGMWInputPort n).query)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => (s a).stepInput (M a) (i a) (x a))
      encIn (encProd (authGMWPartyPort n).reply (encDenseAuthState n)) := by
  have hgate : ComputableInPolyTime
      (fun p : γ × (ℕ × AuthGMWGateOp) => (s p.1).stepInput (M p.1) (i p.1) (.gate p.2.1 p.2.2))
      (encProd encIn (encProd encNat encAuthGMWGateOp)) (encPartyStepOut n) := by
    have ha := fst encIn (encProd encNat encAuthGMWGateOp)
    have hw := (snd encIn (encProd encNat encAuthGMWGateOp)).fst'
    have hg := (snd encIn (encProd encNat encAuthGMWGateOp)).snd'
    have hcond := bool_and' (bool_and' (binary_lt' hw (hM.comp ha))
      (computable_authGMWGateOp_inBounds (hM.comp ha) hg))
      (computable_dense_cmdFree (hs.comp ha) hw (hi.comp ha))
    have hupd := computable_dense_setCmd (hs.comp ha) hw (hi.comp ha)
      ((computable_authGMWWireOp_gate n).comp hg)
      (encDenseAuthState_inputVal_polyTime n (hs.comp ha))
    exact ((const none).prod (hcond.ite' hupd (hs.comp ha))).of_enc_eq fun _ => by
      dsimp only [DenseAuthState.stepInput, Function.comp_apply]
      split_ifs <;> rfl
  have hopen : ComputableInPolyTime
      (fun p : γ × (ℕ × Fin n) => (s p.1).stepInput (M p.1) (i p.1) (.openTo p.2.1 p.2.2))
      (encProd encIn (encProd encNat (encFinEnum (Fin n)))) (encPartyStepOut n) := by
    have ha := fst encIn (encProd encNat (encFinEnum (Fin n)))
    have hp := snd encIn (encProd encNat (encFinEnum (Fin n)))
    have hs' := hs.comp ha
    have hov := encDenseAuthState_openVote_polyTime n hs'
    have hrow := listGetD_binary (encA := encOpenVoteRow n) (fun _ _ => false) hov hp.fst'
    have hvr := finFn_apply' hrow hp.snd'
    have hbit := computable_bitString_apply hvr (hi.comp ha)
    have hov' := computable_setRow_binary hov hp.fst'
      (finFn_update hrow hp.snd' (computable_bitString_update_true hvr (hi.comp ha)))
    have hv : ∀ f : Fin n → Bool, (Vector.ofFn f).get = f := fun f => funext (Vector.get_ofFn f)
    dsimp only [DenseAuthState.stepInput]
    simp only [hv]
    dsimp only [Function.comp_apply] at hbit hov' hs'
    realize_ppt
  have haN := fst encIn encNat
  have hwN := snd encIn encNat
  have hwireN := computable_dense_wireAt (hs.comp haN) hwN
  have hqw := computable_stepInput_query n hM hs hwireN.optionIsSome (const (some .wireReady))
  have hqo := computable_stepInput_query n hM hs
    (computable_dense_openedBit (hs.comp haN) hwN (hi.comp haN))
    (computable_optBool_map_opened n hwireN)
  exact ((authGMWInput_elim_poly n (eg := encIn) (ed := encPartyStepOut n)
    (fun a (w, o, b) => (s a).stepInput (M a) (i a) (.commitInput w o b))
    (fun a (w, g) => (s a).stepInput (M a) (i a) (.gate w g))
    (fun a (w, r) => (s a).stepInput (M a) (i a) (.openTo w r))
    (fun a w => (s a).stepInput (M a) (i a) (.queryWire w))
    (fun a w => (s a).stepInput (M a) (i a) (.queryOpen w))
    (computable_stepInput_commit n hM hi hs) hgate hopen hqw hqo).comp (id'.prod hx)).of_enc_eq
    fun a => by
      dsimp only [Function.comp_apply]
      cases x a <;> rfl

private theorem computable_stepBackdoor_status (n : ℕ) [NeZero n] {γ α : Type}
    {encIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    (mk : (Fin n → Bool) → Bool → Bool → AuthGMWBackR n)
    {M : γ → ℕ} {s : γ → DenseAuthState n}
    {votes : γ × (ℕ × α) → Fin n → Bool} {flag : γ × (ℕ × α) → Bool}
    (hM : ComputableInPolyTime M encIn encNat)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hv : ComputableInPolyTime votes (encProd encIn (encProd encNat eA)) (encBitString n))
    (hf : ComputableInPolyTime flag (encProd encIn (encProd encNat eA)) encBool) :
    ComputableInPolyTime
      (fun p : γ × (ℕ × α) =>
        if decide (p.2.1 < M p.1) then
          (mk (Vector.ofFn (votes p)).get (flag p) (s p.1).aborted, s p.1)
        else (mk (fun _ => false) false (s p.1).aborted, s p.1))
      (encProd encIn (encProd encNat eA)) (encBackStepOut n) := by
  have hab := encDenseAuthState_aborted_polyTime n (hs.comp (fst encIn (encProd encNat eA)))
  have h1 := computable_authGMWBackR_status n mk hv hf hab
  have h2 := computable_authGMWBackR_status n mk (const fun _ => false) (const false) hab
  have hvec : ∀ f : Fin n → Bool, (Vector.ofFn f).get = f := fun f => funext (Vector.get_ofFn f)
  simp only [hvec]
  dsimp only [Function.comp_apply] at h1 h2
  realize_ppt

private theorem computable_stepBackdoor_deliverWire (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {M : γ → ℕ} {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M encIn encNat)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime
      (fun p : γ × (ℕ × AuthGMWWireOp n) =>
        (s p.1).stepBackdoor (M p.1) (.deliverWire p.2.1 p.2.2))
      (encProd encIn (encProd encNat (encAuthGMWWireOp n))) (encBackStepOut n) := by
  let eP := encProd encIn (encProd encNat (encAuthGMWWireOp n))
  have ha := fst encIn (encProd encNat (encAuthGMWWireOp n))
  have hw := (snd encIn (encProd encNat (encAuthGMWWireOp n))).fst'
  have hop := (snd encIn (encProd encNat (encAuthGMWWireOp n))).snd'
  have hs' := hs.comp ha
  have hM' := hM.comp ha
  have hrow := computable_dense_wireCmdRow hs' hw
  have hall := allWithInput (encIn := eP) (encA := encFinEnum (Fin n))
    (test := fun (p : γ × (ℕ × AuthGMWWireOp n)) (j : Fin n) =>
      (s p.1).wireCmd.getD p.2.1 (fun _ => none) j == some p.2.2)
    (const (List.finRange n))
    (ComputableInPolyTime.beq (finFn_apply' (hrow.comp (fst _ _)) (snd _ _))
      (((optionSome (encAuthGMWWireOp n)).comp hop).comp (fst _ _)))
  have hcond := bool_and' (bool_and' (bool_and' (bool_and' (binary_lt' hw hM')
    (computable_authGMWWireOp_inBounds n hM' hop))
    (bool_not.comp (encDenseAuthState_aborted_polyTime n hs')))
    (computable_dense_wireAt hs' hw).optionIsNone) hall
  have hev := DenseAuthState.computableInPolyTime_evalWireOp n hs' hw hop
  have hp := fst eP encBool
  have hw' := listSet_binary_with (encDenseAuthState_wires_polyTime n (hs'.comp hp)) (hw.comp hp)
    ((optionSome encBool).comp (snd eP encBool))
  have hbody := optionElimWithInput
    (body := fun (p : γ × (ℕ × AuthGMWWireOp n)) (v : Bool) =>
      { s p.1 with wires := (s p.1).wires.set p.2.1 (some v) }) hev hs' (by
        dsimp only [Function.comp_apply] at hw'
        realize_ppt)
  exact (computable_back_ackIte n hcond hbody hs').of_enc_eq fun p => by
    dsimp only [DenseAuthState.stepBackdoor, Function.comp_apply]
    split_ifs
    · cases (s p.1).evalWireOp p.2.1 p.2.2 <;> rfl
    · rfl

/-- Executing `DenseAuthState.stepBackdoor` at a binary-encoded capacity `M` and an
`(authGMWBackPort n).query` request is polynomial-time for every fixed `n ≥ 1` (`[NeZero n]`). -/
@[fun_prop] theorem DenseAuthState.computableInPolyTime_stepBackdoor (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {M : γ → ℕ} {q : γ → AuthGMWBackQ n} {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M encIn encNat)
    (hq : ComputableInPolyTime q encIn (authGMWBackPort n).query)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => (s a).stepBackdoor (M a) (q a))
      encIn (encProd (authGMWBackPort n).reply (encDenseAuthState n)) := by
  have hqw := by
    have ha := fst encIn (encProd encNat (encAuthGMWWireOp n))
    have hw := (snd encIn (encProd encNat (encAuthGMWWireOp n))).fst'
    have hop := (snd encIn (encProd encNat (encAuthGMWWireOp n))).snd'
    have hrow := computable_dense_wireCmdRow (hs.comp ha) hw
    have hinb := computable_authGMWWireOp_inBounds n (hM.comp ha) hop
    have hsome := (optionSome (encAuthGMWWireOp n)).comp hop
    have hv := computable_bitString_ofFn fun i : Fin n =>
      bool_and' hinb (((finFn_apply _ i).comp hrow).decide_eq' hsome)
    exact computable_stepBackdoor_status n .wireStatus hM hs hv
      (computable_dense_wireAt (hs.comp ha) hw).optionIsSome
  have hqo := by
    have ha := fst encIn (encProd encNat (encFinEnum (Fin n)))
    have hp := snd encIn (encProd encNat (encFinEnum (Fin n)))
    exact computable_stepBackdoor_status n .openStatus hM hs
      (computable_dense_openVotesAt (hs.comp ha) hp.fst' hp.snd')
      (computable_dense_openedBit (hs.comp ha) hp.fst' hp.snd')
  have hdo : ComputableInPolyTime
      (fun p : γ × (ℕ × Fin n) => (s p.1).stepBackdoor (M p.1) (.deliverOpen p.2.1 p.2.2))
      (encProd encIn (encProd encNat (encFinEnum (Fin n)))) (encBackStepOut n) := by
    have ha := fst encIn (encProd encNat (encFinEnum (Fin n)))
    have hw := (snd encIn (encProd encNat (encFinEnum (Fin n)))).fst'
    have hr := (snd encIn (encProd encNat (encFinEnum (Fin n)))).snd'
    have hs' := hs.comp ha
    have hopd := encDenseAuthState_opened_polyTime n hs'
    have hrow := listGetD_binary (encA := encBitString n) (fun _ => false) hopd hw
    have hvr := computable_dense_openVotesAt hs' hw hr
    have hall := allWithInput (encA := encFinEnum (Fin n))
      (test := fun (p : γ × (ℕ × Fin n)) (j : Fin n) =>
        (s p.1).openVote.getD p.2.1 (fun _ _ => false) p.2.2 j)
      (const (List.finRange n)) (computable_bitString_apply (hvr.comp (fst _ _)) (snd _ _))
    have hcond := bool_and' (bool_and' (bool_and' (bool_and' (binary_lt' hw (hM.comp ha))
      (bool_not.comp (encDenseAuthState_aborted_polyTime n hs')))
      (computable_dense_wireAt hs' hw).optionIsSome) hall)
      (bool_not.comp (computable_bitString_apply hrow hr))
    have hopd' := computable_setRow_binary hopd hw (computable_bitString_update_true hrow hr)
    dsimp only [DenseAuthState.stepBackdoor]
    dsimp only [Function.comp_apply] at hcond hopd' hs'
    realize_ppt
  have hsU := hs.comp (fst encIn encUnit)
  have hab := computable_back_ackIte n (encDenseAuthState_canAbort_polyTime n hsU)
    (computable_dense_withAborted hsU) hsU
  exact ((authGMWBackQ_elim_poly n (eg := encIn) (ed := encBackStepOut n)
    (fun a (w, op) => (s a).stepBackdoor (M a) (.queryWire w op))
    (fun a (w, r) => (s a).stepBackdoor (M a) (.queryOpen w r))
    (fun a (w, op) => (s a).stepBackdoor (M a) (.deliverWire w op))
    (fun a (w, r) => (s a).stepBackdoor (M a) (.deliverOpen w r))
    (fun a _ => (s a).stepBackdoor (M a) .abort)
    hqw hqo (computable_stepBackdoor_deliverWire n hM hs) hdo hab).comp (id'.prod hq)).of_enc_eq
    fun a => by
      dsimp only [Function.comp_apply]
      cases q a <;> rfl

/-- Looking up a binary-encoded wire ID `w` in an `encGMWWireSpec n` list and filtering by
`AuthGMWWireOp.inBounds M` (binary `M`) is polynomial-time for every `n : ℕ`. -/
theorem computable_spec_lookupInBounds (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {spec : γ → List (ℕ × AuthGMWWireOp n)} {M w : γ → ℕ}
    (hspec : ComputableInPolyTime spec encIn (encGMWWireSpec n))
    (hM : ComputableInPolyTime M encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun a => (((spec a).find? (·.1 == w a)).map Prod.snd).filter (·.inBounds (M a)))
      encIn (encSilentOption (encAuthGMWWireOp n)) := by
  let eE := encProd encNat (encAuthGMWWireOp n)
  have hfind := findWithInput (test := fun a (e : ℕ × AuthGMWWireOp n) => e.1 == w a)
    hspec (by realize_ppt)
  have hlook := optionMapWithInput (f := fun _ (e : ℕ × AuthGMWWireOp n) => e.2)
    hfind (snd encIn eE).snd'
  exact (optionElimWithInput
    (body := fun a (op : AuthGMWWireOp n) => if op.inBounds (M a) then some op else none)
    hlook (const none)
    ((computable_authGMWWireOp_inBounds n (hM.comp (fst _ _)) (snd _ _)).ite'
      ((optionSome (encAuthGMWWireOp n)).comp (snd _ _)) (const none))).of_enc_eq fun a =>
    congrArg _ (by cases (spec a).find? (·.1 == w a) <;> rfl)

/-- Synchronizing honest parties via `DenseAuthState.syncHonest` from unary capacity `M`, binary
input width `wIn` (`encNat`), `encGMWWireSpec n` specification, `encFinFn n (encList encNat)`
per-party opening lists, `encFinite (Finset (Fin n))` corruption set, and `encBitString n`
submission flags is polynomial-time for every `n : ℕ` (including `n = 0`). -/
@[fun_prop] theorem DenseAuthState.computableInPolyTime_syncHonest (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {M wIn : γ → ℕ} {spec : γ → List (ℕ × AuthGMWWireOp n)}
    {openWires : γ → Fin n → List ℕ} {Cset : γ → Finset (Fin n)}
    {submitted : γ → Fin n → Bool} {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M encIn encUnary)
    (hwIn : ComputableInPolyTime wIn encIn encNat)
    (hspec : ComputableInPolyTime spec encIn (encGMWWireSpec n))
    (hopen : ComputableInPolyTime openWires encIn (encFinFn n (encList encNat)))
    (hCset : ComputableInPolyTime Cset encIn (encFinite (Finset (Fin n))))
    (hsub : ComputableInPolyTime submitted encIn (encBitString n))
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime
      (fun a => (s a).syncHonest (M a) (wIn a) (spec a) (openWires a) (Cset a) (submitted a))
      encIn (encDenseAuthState n) := by
  let eP := encProd encIn encUnary
  have ha := fst encIn encUnary
  have hwU := snd encIn encUnary
  have hwB : ComputableInPolyTime (fun p : γ × ℕ => p.2) eP encNat := by realize_ppt [eP]
  have hsyncJ (j : Fin n) : ComputableInPolyTime
      (fun p : γ × ℕ => decide (j ∉ Cset p.1) && submitted p.1 j) eP encBool :=
    (bool_and' (bool_not.comp (computable_finset_mem (hCset.comp ha)
        (const (encOut := encFinEnum (Fin n)) j)))
      (computable_bitString_apply (hsub.comp ha) (const j))).of_enc_eq fun p =>
      congrArg encBool (by by_cases hj : j ∈ Cset p.1 <;> simp [hj])
  have hiv : ComputableInPolyTime
      (fun a => (List.range (M a)).map fun w (j : Fin n) =>
        if decide (j ∉ Cset a) && submitted a j then
          if j.val * wIn a ≤ w ∧ w < (j.val + 1) * wIn a then some false else none
        else (s a).inputVal.getD w (fun _ => none) j)
      encIn (encList (encFinFn n encOptBool)) :=
    listTabulate hM (finFn fun j : Fin n => by
      have hslot := bool_and' (binary_le' (binary_mul' (const j.val) (hwIn.comp ha)) hwB)
        (binary_lt' hwB (binary_mul' (const (j.val + 1)) (hwIn.comp ha)))
      have hold := (finFn_apply encOptBool j).comp
        (listGetDWithInput (encDenseAuthState_inputVal_polyTime n (hs.comp ha)) hwU (fun _ => none))
      exact ((hsyncJ j).ite' (hslot.ite' (const (some false)) (const none)) hold).of_enc_eq fun p =>
        congrArg _ (by
          dsimp only [Function.comp_apply]
          by_cases h1 : j.val * wIn p.1 ≤ p.2 <;>
            by_cases h2 : p.2 < (j.val + 1) * wIn p.1 <;> simp [h1, h2]))
  have hfilt := computable_spec_lookupInBounds n (hspec.comp ha)
    (unary_to_binary.comp (hM.comp ha)) hwB
  have hwc : ComputableInPolyTime
      (fun a => (List.range (M a)).map fun w (j : Fin n) =>
        if decide (j ∉ Cset a) && submitted a j then
          (((spec a).find? (·.1 == w)).map Prod.snd).filter (·.inBounds (M a))
        else (s a).wireCmd.getD w (fun _ => none) j)
      encIn (encList (encWireCmdRow n)) :=
    listTabulate hM (finFn fun j : Fin n =>
      (hsyncJ j).ite' hfilt ((finFn_apply _ j).comp
        (listGetDWithInput (encDenseAuthState_wireCmd_polyTime n (hs.comp ha)) hwU
          (fun _ => none))))
  have hov : ComputableInPolyTime
      (fun a => (List.range (M a)).map fun w (r j : Fin n) =>
        if decide (j ∉ Cset a) && submitted a j then (openWires a r).contains w
        else (s a).openVote.getD w (fun _ _ => false) r j)
      encIn (encList (encOpenVoteRow n)) :=
    listTabulate hM (finFn fun r : Fin n => computable_bitString_ofFn fun j : Fin n =>
      (hsyncJ j).ite'
        (ComputableInPolyTime.contains ((finFn_apply _ r).comp (hopen.comp ha)) hwB)
        (computable_bitString_apply ((finFn_apply _ r).comp
          (listGetDWithInput (encDenseAuthState_openVote_polyTime n (hs.comp ha)) hwU
            (fun _ _ => false))) (const j)))
  simp only [DenseAuthState.syncHonest_eq]
  exact encDenseAuthState_mk_polyTime n (by realize_ppt) hiv hwc hov
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Extracting a party's `wIn`-bit committed input via `gmwFamilyExtractInput` from unary `wIn`,
`encDenseAuthState n`, and a unary `Fin n` party index is polynomial-time for every `n : ℕ`
(including `n = 0`). -/
@[fun_prop] theorem computableInPolyTime_gmwFamilyExtractInput (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {s : γ → DenseAuthState n} {c : γ → Fin n}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hc : ComputableInPolyTime c encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => gmwFamilyExtractInput (wIn a) (s a) (c a)) encIn encBits := by
  have ha := fst encIn encUnary
  have hcv := finVal hc
  have hidx : ComputableInPolyTime (fun p : γ × ℕ => (c p.1).val * wIn p.1 + p.2)
      (encProd encIn encUnary) encUnary := by realize_ppt
  have hopt := finFn_apply'
    (listGetDWithInput (encDenseAuthState_inputVal_polyTime n (hs.comp ha)) hidx (fun _ => none))
    (hc.comp ha)
  simp only [gmwFamilyExtractInput, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
  exact listToBits.comp (listTabulate hwIn (optionGetDWithInput hopt (const false)))

end DensePolyTime

/-! ### Strict-PPT certificate for `maliciousGMWCircuitFamilySim` -/

noncomputable section SimCert

open ComputableInPolyTime

private structure SimCtx (n : ℕ) : Type where
  secParam : ℕ
  replyBound : ℕ
  corrupted : Finset (Fin n)
  state : DenseAuthState n

private enc_structure encSimCtx (n : ℕ) : SimCtx n where
  secParam : encUnary,
  replyBound : encUnary,
  corrupted : (encCorruptSet n),
  state : (encDenseAuthState n)

/-- Deciding `Finset.Nonempty` on a fixed-`n` `encFinite (Finset (Fin n))` corruption set is
polynomial-time via encoding equality against `∅`. -/
theorem computable_finset_nonempty {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {Cset : γ → Finset (Fin n)}
    (hCset : ComputableInPolyTime Cset encIn (encFinite (Finset (Fin n)))) :
    ComputableInPolyTime (fun a => decide (Cset a).Nonempty) encIn encBool :=
  (bool_not.comp (hCset.decide_eq' (const ∅))).of_enc_eq fun a =>
    congrArg encBool (by by_cases h : Cset a = ∅ <;> simp [h, ← Finset.ne_empty_iff_nonempty])

/-- Extracting the `submitted` bitvector from a routed SFE ideal-network reply (defaulting to all
`false` on non-status replies) is polynomial-time over `(sfeFamilyIdealNetPort n).reply`. -/
theorem computable_idealReply_submitted (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun r : GMWCircuitFamilyIdealR n =>
        match r with | .inr (.status st) => st.submitted | _ => fun _ => false)
      (sfeFamilyIdealNetPort n).reply (encBitString n) := by
  let dec := Decoder.option ((Decoder.bitString n).pair ((Decoder.bitString n).pair Decoder.bool))
  have hraw : ComputableInPolyTime (sfeBackPort n).reply (sfeBackPort n).reply encBits :=
    of_eq fun _ => rfl
  have hdec := optionGetDWithInput
    (optionMapWithInput (f := fun _ (t : BitString n × BitString n × Bool) => t.1)
      (dec.computableInPolyTime.comp hraw) (by realize_ppt))
    (const (fun _ : Fin n => false))
  have hback := (hraw.decide_eq' (const ((sfeBackPort n).reply .ack))).ite'
    (const fun _ : Fin n => false) hdec
  refine (sumElim (const fun _ => false) hback).of_enc_eq fun r => congrArg (encBitString n) ?_
  rcases r with _ | (st | _)
  · rfl
  · have hne : (sfeBackPort n).reply (.status st) ≠ (sfeBackPort n).reply .ack :=
      (sfeBackPort n).reply.injective.ne (by simp)
    simp only [Sum.elim_inr, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
      Function.comp_apply]
    rw [sfeBackPort_reply_status]
    exact (congrArg (fun o => (o.map Prod.fst).getD (fun _ => false))
      (dec.decode_enc (some (st.submitted, st.delivered, st.aborted)))).symm
  · simp

private theorem isOraclePPTOn_gmwFamilyPollSubmitted (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {lim : γ → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) :
    IsOraclePPTOn (Operation := Unit) encIn (encBitString n) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) (lim a)
        (gmwFamilyPollSubmitted n) :=
  let port := sfeFamilyIdealNetPort n
  port.lowerWith_bind
    (port.isOraclePPTOn_netCall (const (Sum.inr SFEBackdoor.query)) hlim)
    ((port.lowerWith_pure (lim := fun z => lim z.1)
      ((computable_idealReply_submitted n).comp (snd encIn port.reply))).of_eq
      fun ⟨_, r⟩ => by rcases r with _ | (_ | _) <;> rfl)

private theorem isOraclePPTOn_gmwFamilyFlushCorrupt (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {lim wIn : γ → ℕ} {Cset : γ → Finset (Fin n)}
    {s : γ → DenseAuthState n}
    (hlim : ComputableInPolyTime lim encIn encUnary)
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hCset : ComputableInPolyTime Cset encIn (encFinite (Finset (Fin n))))
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    IsOraclePPTOn (Operation := Unit) encIn encUnit fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) (lim a)
        (gmwFamilyFlushCorrupt (wIn a) (Cset a) (s a)) := by
  let port := sfeFamilyIdealNetPort n
  refine (WordInterface.net port).isOraclePPTOn_lowerWith_foldlM_const
    (List.finRange n) (const ()) fun c _ => ?_
  have ha := fst encIn encUnit
  have hin : ComputableInPolyTime
      (fun p : γ × Unit => SFEInput.input (gmwFamilyExtractInput (wIn p.1) (s p.1) c))
      (encProd encIn encUnit) sfeFamilyInputPort.query :=
    ((optionSome encBits).comp
      (computableInPolyTime_gmwFamilyExtractInput n (hwIn.comp ha) (hs.comp ha)
        (const c))).of_enc_eq fun _ => rfl
  exact port.lowerWith_ite
    (computable_finset_mem (hCset.comp ha) (const (encOut := encFinEnum (Fin n)) c))
    (port.lowerWith_queryPure (by realize_ppt) (by realize_ppt [port]) (const ()))
    (port.lowerWith_pure (const ()))

/-- Decoding bit `idx` of a routed SFE `.inl (some (.output y))` reply as `some (.opened _)` (with
fallback `fall` on all other replies) is polynomial-time over `(sfeFamilyIdealNetPort n).reply`. -/
theorem computable_sfeReply_openBit (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {idx : γ → ℕ} {fall : γ → Option AuthGMWOutput}
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hfall : ComputableInPolyTime fall encIn (authGMWPartyPort n).reply) :
    ComputableInPolyTime
      (fun p : γ × GMWCircuitFamilyIdealR n => match p.2 with
        | .inl (some (.output y)) => some (AuthGMWOutput.opened (y.getD (idx p.1) false))
        | _ => fall p.1)
      (encProd encIn (sfeFamilyIdealNetPort n).reply) (authGMWPartyPort n).reply := by
  have hL : ComputableInPolyTime
      (fun o : Option (SFEOutput (List Bool)) => o.map (sfeOutputEquiv (List Bool)))
      (sfeFamilyPartyPort n).reply (encSilentOption (encSilentOption encBits)) :=
    of_eq fun o => by rcases o with _ | (_ | _) <;> rfl
  have hout := (sumElim (optionGetDWithInput hL (const none))
    (const (encIn := (sfeBackPort n).reply) none)).comp (snd encIn (sfeFamilyIdealNetPort n).reply)
  have hbit := listGetD_binary (encA := encBool) false (bitsToList.comp (snd _ encBits))
    (hidx.comp ((fst encIn (sfeFamilyIdealNetPort n).reply).comp (fst _ encBits)))
  exact (optionElimWithInput (fallback := fun p : γ × GMWCircuitFamilyIdealR n => fall p.1)
    (body := fun (p : γ × GMWCircuitFamilyIdealR n) (y : List Bool) =>
      some (AuthGMWOutput.opened (y.getD (idx p.1) false)))
    hout (by realize_ppt)
    (computable_optBool_map_opened n ((optionSome encBool).comp hbit))).of_enc_eq fun ⟨_, r⟩ => by
    rcases r with (_ | (_ | _)) | _ <;> rfl

private theorem isOraclePPTOn_gmwFamilyCorruptOpenReply (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {lim wIn : γ → ℕ} {code : γ → CircuitCode}
    {s : γ → DenseAuthState n} {i : γ → Fin n} {w : γ → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary)
    (hwIn : ComputableInPolyTime wIn encIn encNat)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w encIn encNat) :
    IsOraclePPTOn (Operation := Unit) encIn (authGMWPartyPort n).reply fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) (lim a)
        (gmwFamilyCorruptOpenReply (wIn a) (code a) (s a) (i a) (w a)) := by
  let port := sfeFamilyIdealNetPort n
  have h2nw := binary_mul' (const 2) (binary_mul' (const n) hwIn)
  have hbaseB := binary_add' (binary_add' h2nw (const 2))
    (binary_mul' (const 3) (unary_to_binary.comp (length_list' hcode.fst')))
  have hMB := binary_add' hbaseB (unary_to_binary.comp (length_list' hcode.snd'))
  have hwOutB := unary_to_binary.comp ((unary_div_const n).comp (length_list' hcode.snd'))
  have hfall := computable_optBool_map_opened n (computable_dense_wireAt hs hw)
  have hpost := computable_sfeReply_openBit n (binary_mod' (binary_sub' hw hbaseB) hwOutB) hfall
  exact port.lowerWith_cond (bool_and' (binary_lt' hw hMB) (computable_dense_openedBit hs hw hi))
    (port.lowerWith_ite (hw.decide_eq' (binary_add' h2nw (const 1)))
      (port.lowerWith_pure (const (some (AuthGMWOutput.opened false))))
      (port.lowerWith_ite (binary_le' hbaseB hw)
        (port.lowerWith_bind
          (port.isOraclePPTOn_netCall (by realize_ppt [port]) hlim)
          ((port.lowerWith_pure (lim := fun z => lim z.1) hpost).of_eq
            fun ⟨_, r⟩ => by rcases r with (_ | (_ | _)) | _ <;> rfl))
        (port.lowerWith_pure hfall)))
    (port.lowerWith_cond (encDenseAuthState_aborted_polyTime n hs)
      (port.lowerWith_pure (const (some AuthGMWOutput.aborted))) (port.lowerWith_pure (const none)))

private theorem isOraclePPTOn_gmwFamilyDeliverOpenSync (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {lim wIn : γ → ℕ} {code : γ → CircuitCode}
    {Cset : γ → Finset (Fin n)} {s₁ s₂ : γ → DenseAuthState n} {w : γ → ℕ} {r : γ → Fin n}
    (hlim : ComputableInPolyTime lim encIn encUnary)
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hCset : ComputableInPolyTime Cset encIn (encFinite (Finset (Fin n))))
    (hs₁ : ComputableInPolyTime s₁ encIn (encDenseAuthState n))
    (hs₂ : ComputableInPolyTime s₂ encIn (encDenseAuthState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin n))) :
    IsOraclePPTOn (Operation := Unit) encIn encUnit fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) (lim a)
        (gmwFamilyDeliverOpenSync (wIn a) (code a) (Cset a) (s₁ a) (s₂ a) (w a) (r a)) := by
  let port := sfeFamilyIdealNetPort n
  have hall := allWithInput (test := fun a u => (s₂ a).opened.getD u (fun _ => false) (r a))
    (computableInPolyTime_gmwCodePartyOpenWires n hwIn hcode hr)
    (computable_dense_openedBit (hs₂.comp (fst encIn encNat)) (snd encIn encNat)
      (hr.comp (fst encIn encNat)))
  have hdelB : ComputableInPolyTime (fun a => SFEBackdoor.deliver (r a))
      encIn (sfeBackPort n).query :=
    ((optionSome _).comp ((optionSome (encFinEnum (Fin n))).comp hr)).of_enc_eq fun a =>
      sfeBackPort_query_apply n (.deliver (r a))
  have hdel := port.lowerWith_cond (ec := encUnit) (bool_or' (computable_finset_mem hCset hr) hall)
    (port.lowerWith_queryPure (q := fun a => Sum.inr (.deliver (r a))) hlim
      (by realize_ppt [port]) (const (encOut := encUnit) ()))
    (port.lowerWith_pure (const (encOut := encUnit) ()))
  simp only [gmwFamilyDeliverOpenSync, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
  exact port.lowerWith_cond
    (bool_and' (computable_dense_openedBit hs₂ hw hr)
      (bool_not.comp (computable_dense_openedBit hs₁ hw hr)))
    (port.lowerWith_bind (isOraclePPTOn_gmwFamilyFlushCorrupt n hlim hwIn hCset hs₁)
      (hdel.preprocess (fst encIn encUnit)))
    (port.lowerWith_pure (const ()))

private theorem computable_sim_sync (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {γ : Type} {encIn : γ ↪ List Bool} {ctx : γ → SimCtx n} {sub : γ → Fin n → Bool}
    (hctx : ComputableInPolyTime ctx encIn (encSimCtx n))
    (hsub : ComputableInPolyTime sub encIn (encBitString n)) :
    ComputableInPolyTime
      (fun a =>
        let κ := (ctx a).secParam
        (ctx a).state.syncHonest (gmwCodeCap n (wIn κ) (C κ).code) (wIn κ)
          (gmwCodeWireSpec n (wIn κ) (C κ).code) (gmwCodePartyOpenWires n (wIn κ) (C κ).code)
          (ctx a).corrupted (sub a))
      encIn (encDenseAuthState n) := by
  have hκ := encSimCtx_secParam_polyTime n hctx
  have hw := hwIn.comp hκ
  have hc := hC.comp hκ
  exact DenseAuthState.computableInPolyTime_syncHonest n
    (computableInPolyTime_gmwCodeCap n hw hc) (by realize_ppt)
    (computableInPolyTime_gmwCodeWireSpec n hw hc)
    (finFn fun r => computableInPolyTime_gmwCodePartyOpenWires n hw hc (const r))
    (encSimCtx_corrupted_polyTime n hctx) hsub (encSimCtx_state_polyTime n hctx)

private theorem computable_wrapPartyOut (n : ℕ) [NeZero n] {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Option AuthGMWOutput} {s : γ → DenseAuthState n}
    (hr : ComputableInPolyTime r encIn (authGMWPartyPort n).reply)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => ((.inr (.inr (.inl (r a))) : GMWCircuitFamilyRealR n), s a))
      encIn (encSimOut n) := by
  realize_ppt

private theorem computable_wrapBackOut (n : ℕ) [NeZero n] {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → AuthGMWBackR n} {s : γ → DenseAuthState n}
    (hr : ComputableInPolyTime r encIn (authGMWBackPort n).reply)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => ((.inr (.inr (.inr (r a))) : GMWCircuitFamilyRealR n), s a))
      encIn (encSimOut n) := by
  realize_ppt

private theorem isOraclePPTOn_sim_pollSync (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q : Type} {eQ : Q ↪ List Bool}
    {k : SimCtx n × Q →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
        (GMWCircuitFamilyRealR n × DenseAuthState n)}
    (hk : IsOraclePPTOn (Operation := Unit) (encProd (encSimCtx n) eQ) (encSimOut n)
      fun p => ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n))
        p.1.replyBound (k p)) :
    IsOraclePPTOn (Operation := Unit) (encProd (encSimCtx n) eQ) (encSimOut n) fun p =>
      ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) p.1.replyBound (do
        let sub ← gmwFamilyPollSubmitted n
        let s₁ := p.1.state.syncHonest
          (gmwCodeCap n (wIn p.1.secParam) (C p.1.secParam).code) (wIn p.1.secParam)
          (gmwCodeWireSpec n (wIn p.1.secParam) (C p.1.secParam).code)
          (gmwCodePartyOpenWires n (wIn p.1.secParam) (C p.1.secParam).code)
          p.1.corrupted sub
        k ({ p.1 with state := s₁ }, p.2)) :=
  let hp := fst (encProd (encSimCtx n) eQ) (encBitString n)
  let hctx := hp.fst'
  let hctx' := encSimCtx_mk_polyTime n (encSimCtx_secParam_polyTime n hctx)
    (encSimCtx_replyBound_polyTime n hctx) (encSimCtx_corrupted_polyTime n hctx)
    (computable_sim_sync n C hwIn hC hctx (snd _ _))
  (sfeFamilyIdealNetPort n).lowerWith_bind
    (isOraclePPTOn_gmwFamilyPollSubmitted n (by realize_ppt))
    (hk.preprocess (hctx'.prod hp.snd'))

private theorem computable_sim_capBin (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {γ : Type} {encIn : γ ↪ List Bool} {ctx : γ → SimCtx n}
    (hctx : ComputableInPolyTime ctx encIn (encSimCtx n)) :
    ComputableInPolyTime
      (fun a => gmwCodeCap n (wIn (ctx a).secParam) (C (ctx a).secParam).code) encIn encNat := by
  realize_ppt

private theorem computable_authGMWInput_queryOpen? (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun x : AuthGMWInput n => match x with | .queryOpen w => some w | _ => none)
      (authGMWInputPort n).query (encSilentOption encNat) :=
  ((authGMWInput_elim_poly n (eg := encUnit) (ed := encSilentOption encNat)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ w => some w)
    (const none) (const none) (const none) (const none)
    (by realize_ppt)).comp ((const ()).prod id')).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases x <;> rfl

private theorem computable_authGMWBackQ_deliverOpen? (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun q : AuthGMWBackQ n => match q with | .deliverOpen w r => some (w, r) | _ => none)
      (authGMWBackPort n).query (encSilentOption (encProd encNat (encFinEnum (Fin n)))) :=
  ((authGMWBackQ_elim_poly n (eg := encUnit)
    (ed := encSilentOption (encProd encNat (encFinEnum (Fin n))))
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ wr => some wr) (fun _ _ => none)
    (const none) (const none) (const none) (by realize_ppt) (const none)).comp
    ((const ()).prod id')).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    cases q <;> rfl

private def simPartyCont (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (p : SimCtx n × (Fin n × AuthGMWInput n)) :
    ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
      (GMWCircuitFamilyRealR n × DenseAuthState n) :=
  let wI := wIn p.1.secParam
  let code := (C p.1.secParam).code
  match p.2.2 with
  | .queryOpen w => do
    let rep ← gmwFamilyCorruptOpenReply wI code p.1.state p.2.1 w
    return (.inr (.inr (.inl rep)), p.1.state)
  | _ =>
    let (rep, s₂) := p.1.state.stepInput (gmwCodeCap n wI code) p.2.1 p.2.2
    return (.inr (.inr (.inl rep)), s₂)

private def simBackCont (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (p : SimCtx n × AuthGMWBackQ n) :
    ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
      (GMWCircuitFamilyRealR n × DenseAuthState n) :=
  let wI := wIn p.1.secParam
  let code := (C p.1.secParam).code
  let M := gmwCodeCap n wI code
  match p.2 with
  | .abort =>
    if p.1.corrupted.Nonempty then do
      let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n)
        (NetR := GMWCircuitFamilyIdealR n) (.inr .abort)
      return (.inr (.inr (.inr .ack)), { p.1.state with aborted := true })
    else
      return (.inr (.inr (.inr .ack)), p.1.state)
  | .deliverOpen w r =>
    let s₂ := (p.1.state.stepBackdoor M (.deliverOpen w r)).2
    gmwFamilyDeliverOpenSync wI code p.1.corrupted p.1.state s₂ w r >>= fun _ =>
      pure (.inr (.inr (.inr .ack)), s₂)
  | _ =>
    let (rep, s₂) := p.1.state.stepBackdoor M p.2
    return (.inr (.inr (.inr rep)), s₂)

private theorem isOraclePPTOn_sim_party (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encSimCtx n) (authGMWPartyPort n).query) (encSimOut n)
      fun (ctx, (i, x)) =>
        let wI := wIn ctx.secParam
        let code := (C ctx.secParam).code
        let M := gmwCodeCap n wI code
        ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) ctx.replyBound
          (if ctx.corrupted = Finset.univ then
            let (rep, s') := ctx.state.stepInput M i x
            pure (.inr (.inr (.inl rep)), s')
          else if i ∈ ctx.corrupted then do
            let sub ← gmwFamilyPollSubmitted n
            let s₁ := ctx.state.syncHonest M wI (gmwCodeWireSpec n wI code)
              (gmwCodePartyOpenWires n wI code) ctx.corrupted sub
            simPartyCont n C ({ ctx with state := s₁ }, (i, x))
          else
            pure (.inr (.inr (.inl none)), ctx.state)) := by
  let port := sfeFamilyIdealNetPort n
  have hctx := fst (encSimCtx n) (authGMWPartyPort n).query
  have hi := (snd (encSimCtx n) (authGMWPartyPort n).query).fst'
  have hx := (snd (encSimCtx n) (authGMWPartyPort n).query).snd'
  have hs := encSimCtx_state_polyTime n hctx
  have hCs := encSimCtx_corrupted_polyTime n hctx
  have hst := DenseAuthState.computableInPolyTime_stepInput n
    (computable_sim_capBin n C hwIn hC hctx) hi hx hs
  have hstep := port.lowerWith_pure (lim := fun p => p.1.replyBound)
    (computable_wrapPartyOut n hst.fst' hst.snd')
  refine port.lowerWith_ite (by realize_ppt) hstep
    (port.lowerWith_ite (computable_finset_mem hCs hi)
      (isOraclePPTOn_sim_pollSync n C hwIn hC (k := simPartyCont n C) ?_)
      (port.lowerWith_pure (computable_wrapPartyOut n (const none) hs)))
  have hpw := fst (encProd (encSimCtx n) (authGMWPartyPort n).query) encNat
  have hκw := encSimCtx_secParam_polyTime n (hctx.comp hpw)
  exact ((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases encNat
    (hs := fun (ctx, i, _) w => simPartyCont n C (ctx, i, .queryOpen w))
    ((computable_authGMWInput_queryOpen? n).comp hx)
    (port.lowerWith_bind
      (isOraclePPTOn_gmwFamilyCorruptOpenReply n
        (encSimCtx_replyBound_polyTime n (hctx.comp hpw))
        (unary_to_binary.comp (hwIn.comp hκw)) (hC.comp hκw) (hs.comp hpw)
        (hi.comp hpw) (snd _ encNat))
      (port.lowerWith_pure (computable_wrapPartyOut n (snd _ _) ((hs.comp hpw).comp (fst _ _)))))
    hstep).of_eq fun ⟨_, _, x⟩ => by cases x <;> rfl

private theorem isOraclePPTOn_sim_backdoor (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encSimCtx n) (authGMWBackPort n).query) (encSimOut n)
      fun (ctx, bq) =>
        let wI := wIn ctx.secParam
        let code := (C ctx.secParam).code
        let M := gmwCodeCap n wI code
        ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) ctx.replyBound
          (if ctx.corrupted = Finset.univ then
            let (rep, s') := ctx.state.stepBackdoor M bq
            pure (.inr (.inr (.inr rep)), s')
          else do
            let sub ← gmwFamilyPollSubmitted n
            let s₁ := ctx.state.syncHonest M wI (gmwCodeWireSpec n wI code)
              (gmwCodePartyOpenWires n wI code) ctx.corrupted sub
            simBackCont n C ({ ctx with state := s₁ }, bq)) := by
  let port := sfeFamilyIdealNetPort n
  let eWR := encProd encNat (encFinEnum (Fin n))
  have hctx := fst (encSimCtx n) (authGMWBackPort n).query
  have hbq := snd (encSimCtx n) (authGMWBackPort n).query
  have hs := encSimCtx_state_polyTime n hctx
  have hCs := encSimCtx_corrupted_polyTime n hctx
  have hlim := encSimCtx_replyBound_polyTime n hctx
  have hMB := computable_sim_capBin n C hwIn hC hctx
  have hst := DenseAuthState.computableInPolyTime_stepBackdoor n hMB hbq hs
  have hstep := port.lowerWith_pure (lim := fun p => p.1.replyBound)
    (computable_wrapBackOut n hst.fst' hst.snd')
  refine port.lowerWith_ite (by realize_ppt) hstep
    (isOraclePPTOn_sim_pollSync n C hwIn hC (k := simBackCont n C) ?_)
  have hab := port.lowerWith_ite (computable_finset_nonempty hCs)
    (port.lowerWith_queryPure hlim (const (.inr .abort))
      (computable_wrapBackOut n (const AuthGMWBackR.ack) (computable_dense_withAborted hs)))
    (port.lowerWith_pure (computable_wrapBackOut n (const AuthGMWBackR.ack) hs))
  have hpd := fst (encProd (encSimCtx n) (authGMWBackPort n).query) eWR
  have hwr := snd (encProd (encSimCtx n) (authGMWBackPort n).query) eWR
  have hκd := encSimCtx_secParam_polyTime n (hctx.comp hpd)
  have hs₂ := (DenseAuthState.computableInPolyTime_stepBackdoor n (hMB.comp hpd)
    (computable_authGMWBackQ_deliverOpen hwr.fst' hwr.snd') (hs.comp hpd)).snd'
  exact (port.lowerWith_ite (hbq.decide_eq' (const AuthGMWBackQ.abort)) hab
    ((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases eWR
      (hs := fun (ctx, _) (w, r) => simBackCont n C (ctx, .deliverOpen w r))
      ((computable_authGMWBackQ_deliverOpen? n).comp hbq)
      (port.lowerWith_bind
        (isOraclePPTOn_gmwFamilyDeliverOpenSync n (hlim.comp hpd) (hwIn.comp hκd) (hC.comp hκd)
          (hCs.comp hpd) (hs.comp hpd) hs₂ hwr.fst' hwr.snd')
        (port.lowerWith_pure (computable_wrapBackOut n (const AuthGMWBackR.ack)
          (hs₂.comp (fst _ _)))))
      hstep)).of_eq fun ⟨_, bq⟩ => by cases bq <;> rfl

private theorem isOraclePPTOn_simCert_handle (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    let iE := WordInterface.net (gmwCircuitFamilyRealNetPort n)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun (p, req, sw) =>
        wordHandle (maliciousGMWCircuitFamilySim n wIn wOut C)
          (WordInterface.net (sfeFamilyIdealNetPort n)) iE
          (fun _ _ => WordCodec.ofDecoder (denseAuthStateDecoder n)) p req sw) := by
  let port := sfeFamilyIdealNetPort n
  let real := gmwCircuitFamilyRealNetPort n
  have hnoop {Q : Type} (eQ : Q ↪ List Bool) (r : GMWCircuitFamilyRealR n) :=
    port.lowerWith_pure (lim := fun p : SimCtx n × Q => p.1.replyBound)
      ((const (encOut := real.reply) r).prod (encSimCtx_state_polyTime n (fst (encSimCtx n) eQ)))
  have hdisp := IsOraclePPTOn.sumElimSnd (hnoop (sfeFamilyPartyPort n).query (.inl none))
    (IsOraclePPTOn.sumElimSnd (hnoop encUnit (.inr (.inl ())))
      (IsOraclePPTOn.sumElimSnd
        (isOraclePPTOn_sim_party n C hwIn hC) (isOraclePPTOn_sim_backdoor n C hwIn hC)))
  have hqd := real.queryDecoder.computableInPolyTime
  have hsd := (denseAuthStateDecoder n).computableInPolyTime
  have hin : ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
      (({ secParam := x.1.secParam, replyBound := x.1.replyBound, corrupted := x.1.corrupted,
          state := ((denseAuthStateDecoder n).decode x.2.2).normalizeCap
            (gmwCodeCap n (wIn x.1.secParam) (C x.1.secParam).code) } : SimCtx n),
       real.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
      (encProd (encSimCtx n) real.query) := by realize_ppt
  exact ((hdisp.map (of_eq (encOut := encProd encBits encBits)
    (f := fun r : GMWCircuitFamilyRealR n × DenseAuthState n =>
      (real.reply r.1, encDenseAuthState n r.2)) fun _ => rfl)).preprocess hin).of_eq
    fun ⟨_, ⟨⟨⟩, w⟩, _⟩ => by
      dsimp only [wordHandle, WordInterface.net, real]
      rcases (gmwCircuitFamilyRealNetPort n).queryDecoder.decode w with _ | (⟨⟩ | (_ | _)) <;> rfl

end SimCert

/-! ### Unconditional state bound, global reply bound, `Adversary.IsPPT`, and `compSim` -/

/-- **Unconditional encoded-state bound:** starting from *any* (possibly unreachable)
`s : DenseAuthState n` and against arbitrary oracle replies, every supported successor state `y.2`
of `maliciousGMWCircuitFamilySimHandle` encodes under `encDenseAuthState n` in at most
`denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C κ)` bits (for every `n : ℕ`, including
`n = 0`, with no uniformity premise). -/
theorem maliciousGMWCircuitFamilySim_boundedState (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n)
    {y : GMWCircuitFamilyRealR n × DenseAuthState n}
    (hy : y ∈ OracleComp.support
      ((maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q).run s)) :
    (encDenseAuthState n y.2).length ≤
      denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C κ) :=
  DenseAuthState.length_enc_le_of_valid
    (allOut_maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q s y hy).1

/-- Whenever the wire-ID capacity schedule `gmwCircuitFamilyCap n wIn wOut C` is
`PolynomiallyBounded`, the simulator's encoded-state cap
`p ↦ denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam)` is `PolyBounded` in
`(encPPTParam n p).length` (for every `n : ℕ`, including `n = 0`, with no computability
hypothesis). -/
theorem polyBounded_maliciousGMWCircuitFamilySim_stateBound (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C)) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam)) := by
  have hcapP := PolyBounded.of_polynomiallyBounded_comp hcap
    (encPPTParam_secParam_polyTime n .id').polyBounded
  dsimp only [denseAuthStateBound]
  growth_poly [hcapP]

/-- Explicit constant reply-length bound: every supported reply of
`maliciousGMWCircuitFamilySimHandle` encodes under `gmwCircuitFamilyRealNetPort n` in at most
`3 * n + 14` bits (regardless of `κ`, `wIn`, `wOut`, `C`, pre-state `s`, or oracle replies, because
no outer-port `.inl (some (.output _))` payload is ever returned). -/
theorem length_reply_maliciousGMWCircuitFamilySim_le (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n)
    {y : GMWCircuitFamilyRealR n × DenseAuthState n}
    (hy : y ∈ OracleComp.support
      ((maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q).run s)) :
    ((gmwCircuitFamilyRealNetPort n).reply y.1).length ≤ 3 * n + 14 := by
  have hno := (allOut_maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q s y hy).2
  exact (length_gmwCircuitFamilyRealNetPort_reply_le n y.1 (B := 0)
    fun v hv => absurd hv (hno v)).trans (by omega)

/-- Global (all-state) `Machine.IsReplyBounded` for `maliciousGMWCircuitFamilySim`, witnessed by the
constant `3 * n + 14` (requiring **no** `PolynomiallyBounded wOut` or uniformity hypothesis). -/
theorem maliciousGMWCircuitFamilySim_isReplyBounded (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Machine.IsReplyBounded (maliciousGMWCircuitFamilySim n wIn wOut C)
      (WordInterface.net (sfeFamilyIdealNetPort n))
      (WordInterface.net (gmwCircuitFamilyRealNetPort n)) :=
  ⟨fun _ => 3 * n + 14, PolyBounded.const _, fun p q s _ hy =>
    length_reply_maliciousGMWCircuitFamilySim_le n wIn wOut C p.secParam p.corrupted q s
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)⟩

private theorem isPPTOn_simCert_init (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    IsPPTOn (encPPTParam n) encBits fun p =>
      encDenseAuthState n <$>
        (maliciousGMWCircuitFamilySim n wIn wOut C p.secParam p.corrupted).init := by
  have hκ := encPPTParam_secParam_polyTime n .id'
  have hM := computableInPolyTime_gmwCodeCap n (hwIn.comp hκ) (hC.comp hκ)
  have hca := computable_finset_nonempty (encPPTParam_corrupted_polyTime n .id')
  exact (DenseAuthState.computableInPolyTime_empty n hM hca).encoding_comp.isPPTOn

/-- Uniform strict-PPT certificate for `maliciousGMWCircuitFamilySim n wIn wOut C` over
`(sfeFamilyIdealNetPort n, gmwCircuitFamilyRealNetPort n)` for fixed `n ≥ 1` (`[NeZero n]`), using
the computable `denseAuthStateDecoder n` (no `of_finite`, `Decoder.finite`, or `encFinite` on wires,
wire tables, states, or circuits; see the module docstring for the fixed-`n` `authGMWBackPort` and
`Finset (Fin n)` boundary). -/
def maliciousGMWCircuitFamilySimCert (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    PPTCertificate (maliciousGMWCircuitFamilySim n wIn wOut C)
      (WordInterface.net (sfeFamilyIdealNetPort n))
      (WordInterface.net (gmwCircuitFamilyRealNetPort n)) where
  codec _ _ := WordCodec.ofDecoder (denseAuthStateDecoder n)
  init := isPPTOn_simCert_init n C hwIn hC
  handle := isOraclePPTOn_simCert_handle n C hwIn hC
  normalize := WordCodec.computable_normalize_ofDecoder (denseAuthStateDecoder n)
  growth p _ := denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam)
  growth_poly := (polyBounded_maliciousGMWCircuitFamilySim_stateBound n C
      (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).polynomiallyBounded).comp
    (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  preserve p _ _ _ h := by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact (maliciousGMWCircuitFamilySim_boundedState n wIn wOut C p.secParam p.corrupted _ _
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).trans (Nat.le_add_left _ _)

/-- Every lowered supported successor state of `maliciousGMWCircuitFamilySim` encodes under
`maliciousGMWCircuitFamilySimCert`'s state codec in at most
`denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam)` bits, even from unreachable
pre-states. -/
theorem maliciousGMWCircuitFamilySimCert_boundedState (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (p : PPTParam n) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n)
    {y : GMWCircuitFamilyRealR n × DenseAuthState n}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort n)) p.replyBound
        (((maliciousGMWCircuitFamilySim n wIn wOut C p.secParam p.corrupted).handle q).run s))) :
    (((maliciousGMWCircuitFamilySimCert n C hwIn hC).codec p.secParam p.corrupted).enc y.2).length ≤
      denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam) :=
  maliciousGMWCircuitFamilySim_boundedState n wIn wOut C p.secParam p.corrupted q s
    (ProbOracleComp.support_lowerWith_subset _ _ _ hy)

/-- **Uniform strict-PPT certificate for `maliciousGMWCircuitFamilySim`:** for every fixed `n ≥ 1`
(`[NeZero n]`), whenever `wIn` is polynomial-time computable from unary `κ` to unary `encUnary` and
`κ ↦ (C κ).code` is polynomial-time computable from unary `κ` to `Boolean.encCode`,
`maliciousGMWCircuitFamilySim n wIn wOut C` satisfies `Adversary.IsPPT` over
`(sfeFamilyIdealNetPort n, gmwCircuitFamilyRealNetPort n)` in the static-corruption, pull-based
word-port UC model (not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilySim_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilySim n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (gmwCircuitFamilyRealNetPort n) :=
  ⟨maliciousGMWCircuitFamilySimCert n C hwIn hC⟩

/-- **Unrestricted strict-PPT `compSim` closure:** for every fixed `n ≥ 1` (`[NeZero n]`), uniform
circuit family `(hwIn, hC)`, control word port `ctl`, and **arbitrary** uniform strict-PPT
real-world adversary `A` (no `SteadyAdversaryAdmissible` or request-cost condition),
`compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A` satisfies `Adversary.IsPPT` over
`(sfeFamilyIdealNetPort n, ctl)` in the static-corruption, pull-based word-port UC model (not ITM
UC [Canetti2020]). -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySim (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : A.IsPPT (gmwCircuitFamilyRealNetPort n) ctl) :
    (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl := by
  obtain ⟨certA⟩ := hA
  exact certA.isPPT_comp_of_replyBounded_boundedState
    (maliciousGMWCircuitFamilySimCert n C hwIn hC)
    (maliciousGMWCircuitFamilySim_isReplyBounded n wIn wOut C)
    (fun p => denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam))
    (polyBounded_maliciousGMWCircuitFamilySim_stateBound n C
      (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).polynomiallyBounded)
    fun p q s _ hy =>
      (maliciousGMWCircuitFamilySimCert_boundedState n C hwIn hC p q s hy).trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC

end
