/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordSim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-session EUF-CMA forger and strict oracle-PPT certificate for `multiSyncSigProtocol`

Defines the latching multi-session, shared-key EUF-CMA reduction machine
`multiSyncSigForgeMachine`, the per-target and uniform-target forgers `multiSyncSigForgerAt` and
`multiSyncSigForger`, the reply-windowing environment wrapper `multiSyncSigWindowEnv`, and the
dyadic-sampled, reply-cut wrapper `multiSyncSigCutForger`, together with the uniform strict
oracle-PPT certificate `isOraclePPT_multiSyncSigCutForger` (`#1212`, `#10521`).

## Scope and reuse

* Mirrors `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/ForgerCertificate.lean` and
  reuses its promoted single-session encodings and step lemmas (`encSyncSigForgery`,
  `encSyncSigForgeRaw`, `encSyncSigForgePadded`, `syncSigCutTargetSign`, `syncSigForgeCutStep`,
  `isOraclePPTOn_syncSigForgeCutStep_party`, `isOraclePPTOn_syncSigForgeCutStep_net`,
  `length_syncSigForgeCutStep_le`, and `simulate_syncSigForgeMachine_handle`) together with the
  key-tagged scheme `keyTaggedWordSig` and helpers from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordCertificates.lean`
  (`tagSyncSigKeys`, `tagSyncSigNet`, `tagSyncSigFullNetQ`, `untagSyncSigFullNetR`,
  `keyTaggedWordSig_sign_tag`, `verify_keyTaggedWordSig`, `registerKey_tagSyncSigNet`,
  `syncSigProtocolStep_keyTagged_inr`, `length_tagSyncSigFullNetQ_equiv_le`,
  `computable_tagSyncSigFullNetQ`, `computable_untagSyncSigFullNetR`) and
  `computable_tagSyncSigMsg`.
* Each active session `k : MultiBCSid (m + 1)` is stored key-tagged in a lazy association list,
  while the global freeze flag stores only the latched session key `Option (MultiBCSid (m + 1))`
  (the extracted forgery stays inside that session's `SyncSigForgeState.latch`, already paid for by
  `length_syncSigForgeCutStep_le`). Signing-oracle truncation uses a session-independent polynomial
  majorant at shifted parameter `κ + (encMultiBCSid (m + 1) k).length + 1`.
* `cap, msgCap : ℕ → ℕ` need only `ComputableInPolyTime · encUnary encNat` (neither needs
  `PolynomiallyBounded`, so e.g. `2 ^ κ` is allowed).
* `multiSyncSigCutForger` is marked `noncomputable` solely because `ProbComp.sampleDyadicIndex` is
  `noncomputable`; all other public definitions here are computable.
* `n ≥ 1` and `rounds : ℕ` are fixed constants, and the inherited `encSyncSigForgePadded`
  potential-padding factor is exponential in `n * rounds` (constant in `κ` and query/state
  lengths). No advantage bound or `Computational.EmulatesOn` claim is proved here; those live in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordRealize.lean` (which publicly
  re-exports this module).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiSyncSigForgeState`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigForgeState.getSession`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigForgeState.updateSession`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigForgeMachine`: latching multi-session EUF-CMA reduction
  machine sharing one `O(n)` key table with `tagSyncSigMsg` domain separation.
* `Cslib.Crypto.Protocols.UC.multiSyncSigForgerAt`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigForger`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigWindowEnv`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigCutForger`: per-target, uniform-target, and dyadic-sampled
  reply-cut multi-session EUF-CMA forgers.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPT_multiSyncSigCutForger`: uniform strict oracle-PPT
  certificate for `multiSyncSigCutForger`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background; original multi-session model here).
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open Turing.MultiTapeTM.ComputableInPolyTime
  (fst snd sumInl sumInr sumElim const listLookup_with upsertAssoc_with)
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc lookup_map_pair map_pair_upsertAssoc)
open DolevStrong
  (MultiSyncSigIn multiSyncSigPartyPort syncSigInFits computable_syncSigInFits)

private abbrev MExecQ (n : ℕ) := (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n
private abbrev SExecQ (n : ℕ) := (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n
private abbrev MForgeEnv (n : ℕ) :=
  Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigRealQ n) (SyncSigRealR n)
private abbrev mExecIface (n : ℕ) [NeZero n] : WordInterface (MultiSyncSigExecSpec n) :=
  WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)

/-! ### Multi-session latching EUF-CMA forger -/

/-- State of the latching multi-session EUF-CMA reduction machine `multiSyncSigForgeMachine`. -/
structure MultiSyncSigForgeState (n : ℕ) : Type where
  /-- Shared key pairs for all parties (`target`'s `pk` is the challenge key; `sk` is unused). -/
  keys : Fin n → SyncSigKeyPair
  /-- Active per-session `SyncSigForgeState` records, updated in place via `upsertAssoc`. -/
  sessions : List (MultiBCSid n × SyncSigForgeState n) := []
  /-- First honest-signer forgery detected across all sessions, tagged with its session key. -/
  latch : Option (MultiSyncSigLatch n) := none

/-- Look up session `k`'s `SyncSigForgeState`, defaulting to `{ keys := s.keys, net := { corrupt :=
C } }` when untouched. -/
@[expose] def MultiSyncSigForgeState.getSession {n : ℕ} (s : MultiSyncSigForgeState n)
    (C : Finset (Fin n)) (k : MultiBCSid n) : SyncSigForgeState n :=
  (s.sessions.lookup k).getD { keys := s.keys, net := { corrupt := C } }

/-- Update session `k` in place with `fs'`, recording `⟨k, fg⟩` if no forgery was previously
latched. -/
@[expose] def MultiSyncSigForgeState.updateSession {n : ℕ} (s : MultiSyncSigForgeState n)
    (k : MultiBCSid n) (fs' : SyncSigForgeState n) : MultiSyncSigForgeState n :=
  { s with
    sessions := upsertAssoc k fs' s.sessions
    latch := s.latch.orElse fun _ => fs'.latch.map fun fg => ⟨k, fg⟩ }

/-- Latching multi-session reduction machine embedding the external EUF-CMA signing oracle at
`target` with `tagSyncSigMsg k` domain separation across sessions `k : MultiBCSid n`. Once a forgery
is recorded in `latch`, every subsequent activation returns `multiSyncSigExecDefault` without
modifying state or calling the signing oracle. -/
@[expose] def multiSyncSigForgeMachine (S : WordSignatureScheme) (n rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (target : Fin n) :
    Machine (fun _ : Unit × List Bool => List Bool) (MultiSyncSigExecSpec n) where
  State := MultiSyncSigForgeState n
  init := pure { keys := fun _ => ⟨[], []⟩ }
  handle q := fun s =>
    if s.latch.isSome then pure (multiSyncSigExecDefault q, s)
    else
      let runSess (k : MultiBCSid n)
          (sq : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) :=
        ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), tagSyncSigMsg k req.2))
          (((syncSigForgeMachine (taggedWordSig S k) n k.sender rounds C target).handle sq).run
            (s.getSession C k))
      match q with
      | .inl (i, (k, x)) =>
        if i ∉ C ∧ k.sid < cap ∧ syncSigInFits msgCap x = true then
          (fun r => (r.1.map (filterSyncSigOut msgCap), s.updateSession k r.2)) <$>
            runSess k (.inl (i, x))
        else pure (none, s)
      | .inr (.inl _) => pure (.inl none, s)
      | .inr (.inr nq) =>
        if multiSyncSigNetQFits C cap nq = true then
          let p := multiSyncSigFullNetQEquiv n nq
          (fun r => (r.1, s.updateSession p.1 r.2)) <$> runSess p.1 (.inr (.inr p.2))
        else pure (.inr (multiSyncSigNetReject nq), s)

/-- Per-target multi-session EUF-CMA forger embedding the challenge key `pk` at party `target` and
returning the session-tagged forgery `(tagSyncSigMsg l.session l.forgery.msg, l.forgery.sig)` when
the first latched forgery targets `target`. -/
@[expose] def multiSyncSigForgerAt (S : WordSignatureScheme) (n rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (target : Fin n) : Forger := fun κ pk => do
  let z ← ProbOracleComp.sample (draw κ)
  let keys ← ProbOracleComp.sample (sampleHonestKeys S n κ C)
  let initSt : MultiSyncSigForgeState n :=
    { keys := Function.update keys target ⟨pk, []⟩ }
  let out ← (multiSyncSigForgeMachine S n rounds (cap κ) (msgCap κ) C target).runFrom
    (Z κ z) initSt
  return match out.2.latch with
    | some l =>
      if l.forgery.signer = target then (tagSyncSigMsg l.session l.forgery.msg, l.forgery.sig)
      else ([], [])
    | none => ([], [])

/-- Explicit multi-session, multi-user EUF-CMA forger: guesses an honest signer uniformly from
`honestSignersList C` via `ProbComp.unifFin` (returning `([], [])` when every party is corrupted,
including `n = 0`) and invokes `multiSyncSigForgerAt`. Its strict oracle-PPT dyadic-sampled,
reply-cut wrapper is `multiSyncSigCutForger`. -/
@[expose] def multiSyncSigForger (S : WordSignatureScheme) (n rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) : Forger := fun κ pk =>
  match honestSignersList C with
  | [] => pure ([], [])
  | d :: tl => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin tl.length)
    multiSyncSigForgerAt S n rounds cap msgCap C Z draw ((d :: tl).getD idx.val d) κ pk

/-- Library construction (no cited definition): environment wrapper windowing every reply of the
routed `multiSyncSigProtocol` interface to `replyCap ⟨κ, 0, z⟩` bits through
`WordInterface.exec (DolevStrong.multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)`. -/
@[expose] def multiSyncSigWindowEnv (n : ℕ) [NeZero n]
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (replyCap : EnvParam → ℕ) :
    Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) :=
  fun κ z =>
    let iE := WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
    ProbOracleComp.simulate
      (fun q => (fun r => iE.decodeReply q ((iE.reply q r).take (replyCap ⟨κ, 0, z⟩))) <$>
        ProbOracleComp.query q)
      (Z κ z)

/-- Library construction (no cited definition): dyadic-sampled, reply-cut wrapper invoking
`multiSyncSigForger` on active indices `guess < (honestSignersList C).length` (with signing-oracle
replies truncated via `syncSigCutTargetSign sigBound κ` and environment replies windowed to
`replyCap ⟨κ, 0, z⟩` bits), and querying `[]` (reading `0` reply bits) before returning `([], [])`
on padding indices so `WordSignatureScheme.eufCmaGame` unconditionally rejects. Marked
`noncomputable` solely via `ProbComp.sampleDyadicIndex`; certified strict oracle PPT by
`isOraclePPT_multiSyncSigCutForger`. -/
@[expose] noncomputable def multiSyncSigCutForger (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (replyCap : EnvParam → ℕ) : Forger :=
  fun κ pk => do
    let hs := honestSignersList C
    let guess ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex hs.length)
    if guess < hs.length then
      ProbOracleComp.simulate
        (fun req : Unit × List Bool => syncSigCutTargetSign sigBound κ req.2)
        (multiSyncSigForger S n rounds cap msgCap C
          (multiSyncSigWindowEnv n Z replyCap) draw κ pk)
    else do
      let _ ← List.take 0 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
      return ([], [])

/-! ### Key-tagged word-level forger and strict oracle-PPT certificate -/

private abbrev SigBoundPPT (sb : ℕ → ℕ → ℕ) :=
  ComputableInPolyTime (fun p : ℕ × ℕ => sb p.1 p.2) (encProd encUnary encUnary) encUnary
private abbrev SignLenOk (S : WordSignatureScheme) (cS dS : ℕ) :=
  ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
    sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS
private abbrev SigBoundLe (sb : ℕ → ℕ → ℕ) (cB dB : ℕ) :=
  ∀ κ L, sb κ L ≤ cB * (2 * κ + L + 2) ^ dB
private abbrev polySigBound (cB dB κ L : ℕ) : ℕ := cB * (2 * κ + L + 2) ^ dB

private structure MForgeCaller (m : ℕ) where
  secParam : ℕ
  aux : List Bool
  keys : Fin (m + 1) → SyncSigKeyPair
private enc_structure encMForgeCaller (m : ℕ) : MForgeCaller m where
  secParam : encUnary, aux : encBits, keys : (encSyncSigKeys (m + 1))

private structure WordForgeState (m : ℕ) where
  latchedKey : Option (MultiBCSid (m + 1)) := none
  sessions : List (MultiBCSid (m + 1) × SyncSigForgeState (m + 1)) := []

private abbrev encWordForgeTbl (m rounds cS dS : ℕ) :=
  encList (encProd (encMultiBCSid (m + 1)) (encSyncSigForgePadded m rounds cS dS))

private enc_structure encWordForgeState (m : ℕ) (rounds : ℕ) (cS : ℕ) (dS : ℕ) :
    WordForgeState m where
  latchedKey : (encSilentOption (encMultiBCSid (m + 1))),
  sessions : (encWordForgeTbl m rounds cS dS)

private abbrev WFBase (m : ℕ) := MForgeCaller m × WordForgeState m
private abbrev encWFBase (m rounds cS dS : ℕ) :=
  encProd (encMForgeCaller m) (encWordForgeState m rounds cS dS)
private abbrev WFHC (m : ℕ) := MForgeCaller m × ((Unit ⊕ Unit) × List Bool) × WordForgeState m
private noncomputable abbrev encWFHC (m rounds cS dS : ℕ) : WFHC m ↪ List Bool :=
  encHandlerCall (encMForgeCaller m) (encFinite (Unit ⊕ Unit))
    (encWordForgeState m rounds cS dS)

private def tagForgeState {n : ℕ} (k : MultiBCSid n) (fs : SyncSigForgeState n) :
    SyncSigForgeState n :=
  ⟨tagSyncSigKeys k fs.keys, tagSyncSigNet k fs.net, fs.signed, fs.latch⟩

private def toWordForgeState {m : ℕ} (s : MultiSyncSigForgeState (m + 1)) : WordForgeState m :=
  ⟨s.latch.map MultiSyncSigLatch.session, s.sessions.map fun e => (e.1, tagForgeState e.1 e.2)⟩

private def wordForgeInitSess {m : ℕ} (C : Finset (Fin (m + 1)))
    (keys : Fin (m + 1) → SyncSigKeyPair) (k : MultiBCSid (m + 1)) : SyncSigForgeState (m + 1) :=
  { keys := tagSyncSigKeys k keys, net := { corrupt := C } }

private def wordForgeUpdate {m : ℕ} (ws : WordForgeState m) (k : MultiBCSid (m + 1))
    (fs' : SyncSigForgeState (m + 1)) : WordForgeState m :=
  ⟨if fs'.latch.isSome then some k else none, upsertAssoc k fs' ws.sessions⟩

private def tagCutSign {n : ℕ} (sigBound : ℕ → ℕ → ℕ) (κ : ℕ) (k : MultiBCSid n)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  syncSigCutTargetSign sigBound κ (tagSyncSigMsg k req.2)

private def wordForgeOut {m : ℕ} (target : Fin (m + 1)) (ws : WordForgeState m) :
    List Bool × List Bool :=
  ws.latchedKey.elim ([], []) fun k =>
    (ws.sessions.lookup k).elim ([], []) fun fs =>
      fs.latch.elim ([], []) fun fg =>
        if fg.signer = target then (tagSyncSigMsg k fg.msg, fg.sig) else ([], [])

private def wordForgeStep {m : ℕ} (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (sigBound : ℕ → ℕ → ℕ) (cB dB : ℕ)
    (c : MForgeCaller m) (q : MExecQ (m + 1)) (ws : WordForgeState m) :
    FunctionOracleComp Unit (MultiSyncSigExecSpec (m + 1) q × WordForgeState m) :=
  let κ := c.secParam
  let getS (k : MultiBCSid (m + 1)) :=
    (ws.sessions.lookup k).getD (wordForgeInitSess C c.keys k)
  if ws.latchedKey.isSome then pure (multiSyncSigExecDefault q, ws)
  else match q with
    | .inl (i, (k, x)) =>
      if i ∉ C ∧ k.sid < cap κ ∧ syncSigInFits (msgCap κ) x = true then
        (fun r => (r.1.map (filterSyncSigOut (msgCap κ)), wordForgeUpdate ws k r.2)) <$>
          ProbOracleComp.simulate (tagCutSign sigBound κ k)
            (syncSigForgeCutStep (keyTaggedWordSig S (m + 1)) k.sender rounds C target
              (polySigBound cB dB) (κ + (encMultiBCSid (m + 1) k).length + 1)
              (.inl (i, x)) (getS k))
      else pure (none, ws)
    | .inr (.inl _) => pure (.inl none, ws)
    | .inr (.inr nq) =>
      if multiSyncSigNetQFits C (cap κ) nq = true then
        let p := multiSyncSigFullNetQEquiv (m + 1) nq
        (fun r => (Sum.map id (untagSyncSigFullNetR (m + 1)) r.1, wordForgeUpdate ws p.1 r.2)) <$>
          syncSigForgeCutStep (keyTaggedWordSig S (m + 1)) p.1.sender rounds C target
            (polySigBound cB dB) 0 (.inr (.inr (tagSyncSigFullNetQ p.1 p.2))) (getS p.1)
      else pure (.inr (multiSyncSigNetReject nq), ws)

private def wordForgeHandler {m : ℕ} (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (sigBound : ℕ → ℕ → ℕ) (cB dB : ℕ)
    (c : MForgeCaller m) (req : (mExecIface (m + 1)).Channel × List Bool) (ws : WordForgeState m) :
    FunctionOracleComp Unit (List Bool × WordForgeState m) :=
  let q := (mExecIface (m + 1)).decodeQuery req.1 req.2
  (fun r => ((mExecIface (m + 1)).reply q r.1, r.2)) <$>
    wordForgeStep S rounds cap msgCap C target sigBound cB dB c q ws

private def multiWordForgerAt {m : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin (m + 1))) (Z : MForgeEnv (m + 1))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (cB dB : ℕ)
    (replyCap : EnvParam → ℕ) (target : Fin (m + 1)) : Forger := fun κ pk => do
  let z ← ProbOracleComp.sample (draw κ)
  let keys ← ProbOracleComp.sample (sampleHonestKeys S (m + 1) κ C)
  let c : MForgeCaller m := ⟨κ, z, Function.update keys target ⟨pk, []⟩⟩
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (wordForgeHandler S rounds cap msgCap C target sigBound cB dB c))
    (ProbOracleComp.lowerWith (mExecIface (m + 1)) (replyCap ⟨κ, 0, z⟩) (Z κ z))).run {}
  return wordForgeOut target out.2

private theorem cpt_wordForgeInitSess {m : ℕ} (C : Finset (Fin (m + 1))) :
    ComputableInPolyTime
      (fun p : (Fin (m + 1) → SyncSigKeyPair) × MultiBCSid (m + 1) =>
        wordForgeInitSess C p.1 p.2)
      (encProd (encSyncSigKeys (m + 1)) (encMultiBCSid (m + 1))) (encSyncSigForgeRaw m) := by
  let E := encProd (encSyncSigKeys (m + 1)) (encMultiBCSid (m + 1))
  have hks := fst (encSyncSigKeys (m + 1)) (encMultiBCSid (m + 1))
  have hk := snd (encSyncSigKeys (m + 1)) (encMultiBCSid (m + 1))
  have _ : ComputableInPolyTime (fun p => tagSyncSigKeys p.2 p.1) E (encSyncSigKeys (m + 1)) :=
    ComputableInPolyTime.finFn fun i => by
      have _ := (ComputableInPolyTime.finFn_apply encSyncSigKeyPair i).comp hks
      have hpk : ComputableInPolyTime (fun p => (p.1 i).pk) E encBits := by realize_ppt
      have hsk : ComputableInPolyTime (fun p => (p.1 i).sk) E encBits := by realize_ppt
      have _ : ComputableInPolyTime (fun p => tagSyncSigMsg p.2 (p.1 i).pk) E encBits :=
        (hk.prod hpk).encoding_comp
      have _ : ComputableInPolyTime (fun p => tagSyncSigMsg p.2 (p.1 i).sk) E encBits :=
        (hk.prod hsk).encoding_comp
      realize_ppt [tagSyncSigKeys]
  realize_ppt [wordForgeInitSess]

private theorem cpt_forge_pad_unpad (m rounds cS dS : ℕ) :
    ComputableInPolyTime (id : SyncSigForgeState (m + 1) → SyncSigForgeState (m + 1))
        (encSyncSigForgeRaw m) (encSyncSigForgePadded m rounds cS dS) ∧
      ComputableInPolyTime (id : SyncSigForgeState (m + 1) → SyncSigForgeState (m + 1))
        (encSyncSigForgePadded m rounds cS dS) (encSyncSigForgeRaw m) :=
  computable_syncSigPadded_pad_unpad (encSyncSigForgeRaw m) SyncSigForgeState.keys
    SyncSigForgeState.net rounds cS dS (by realize_ppt) (by realize_ppt)

private theorem cpt_wf_prep {m rounds cS dS : ℕ} {Q R : Type} (port : WordPort Q R) :
    ComputableInPolyTime
      (fun x : WFHC m =>
        let req := x.2.1
        ((x.1, x.2.2), port.queryDecoder.decode req.2))
      (encWFHC m rounds cS dS) (encProd (encWFBase m rounds cS dS) port.query) := by
  have _ := port.queryDecoder.computableInPolyTime
  realize_ppt [encWFHC, encWFBase, encHandlerCall]

private theorem oppt_wordForge_branch {m rounds cS dS : ℕ} {Q R : Type}
    {eQ : Q ↪ List Bool} {eR : R ↪ List Bool} (C : Finset (Fin (m + 1))) (dflt : List Bool)
    {guard : WFBase m × Q → Bool} {key : WFBase m × Q → MultiBCSid (m + 1)}
    {rej : WFBase m × Q → List Bool} {postR : (WFBase m × Q) × R → List Bool}
    {run : Fin (m + 1) → (WFBase m × Q) × SyncSigForgeState (m + 1) →
      FunctionOracleComp Unit (R × SyncSigForgeState (m + 1))}
    (hguard : ComputableInPolyTime guard (encProd (encWFBase m rounds cS dS) eQ) encBool)
    (hkey : ComputableInPolyTime key (encProd (encWFBase m rounds cS dS) eQ)
      (encMultiBCSid (m + 1)))
    (hrej : ComputableInPolyTime rej (encProd (encWFBase m rounds cS dS) eQ) encBits)
    (hpostR : ComputableInPolyTime postR
      (encProd (encProd (encWFBase m rounds cS dS) eQ) eR) encBits)
    (hrun : ∀ sd, IsOraclePPTOn
      (encProd (encProd (encWFBase m rounds cS dS) eQ) (encSyncSigForgeRaw m))
      (encProd eR (encSyncSigForgeRaw m)) (run sd)) :
    IsOraclePPTOn (encProd (encWFBase m rounds cS dS) eQ)
      (encProd encBits (encWordForgeState m rounds cS dS)) fun x =>
        let c := x.1.1
        let ws := x.1.2
        if ws.latchedKey.isSome then pure (dflt, ws)
        else if guard x = true then
          let k := key x
          let fs := (ws.sessions.lookup k).getD (wordForgeInitSess C c.keys k)
          (fun r => (postR (x, r.1), wordForgeUpdate ws k r.2)) <$> run k.sender (x, fs)
        else pure (rej x, ws) := by
  obtain ⟨hpad, hunpad⟩ := cpt_forge_pad_unpad m rounds cS dS
  let eB := encWFBase m rounds cS dS
  let E := encProd eB eQ
  let eP := encSyncSigForgePadded m rounds cS dS
  have hws := (fst eB eQ).snd'
  have hks : ComputableInPolyTime (fun x : WFBase m × Q => x.1.1.keys) E
      (encSyncSigKeys (m + 1)) := by realize_ppt [E, eB, encWFBase]
  have htbl : ComputableInPolyTime (fun x : WFBase m × Q => x.1.2.sessions) E
      (encWordForgeTbl m rounds cS dS) := by realize_ppt [E, eB, encWFBase]
  have hinit := hpad.comp ((cpt_wordForgeInitSess C).comp (hks.prod hkey))
  have hfs := hunpad.comp ((listLookup_with htbl hkey).optionElimWithInput
    (body := fun _ fs => fs) hinit (snd E eP))
  have hstep := IsOraclePPTOn.finite_cases (computable_multiBCSid_sender hkey) fun sd =>
    (hrun sd).preprocess (ComputableInPolyTime.id'.prod hfs)
  let eRes := encProd eR (encSyncSigForgeRaw m)
  have hf := fst E eRes
  have hs := snd E eRes
  have hlk' : ComputableInPolyTime (fun z : (WFBase m × Q) × (R × SyncSigForgeState (m + 1)) =>
      if z.2.2.latch.isSome then some (key z.1) else none)
      (encProd E eRes) (encSilentOption (encMultiBCSid (m + 1))) :=
    ComputableInPolyTime.ite_decide (by realize_ppt [eRes])
      ((ComputableInPolyTime.optionSome (encMultiBCSid (m + 1))).comp (hkey.comp hf)) (const none)
  have hup := upsertAssoc_with (hkey.comp hf) (hpad.comp hs.snd') (htbl.comp hf)
  have hws' : ComputableInPolyTime (fun z : (WFBase m × Q) × (R × SyncSigForgeState (m + 1)) =>
      let b := z.1.1
      wordForgeUpdate b.2 (key z.1) z.2.2)
      (encProd E eRes) (encWordForgeState m rounds cS dS) := by
    have _ := hlk'
    have _ := hup
    realize_ppt [wordForgeUpdate]
  have hlive := IsOraclePPTOn.cond hguard
    (hstep.map_with (f := fun x (r : R × SyncSigForgeState (m + 1)) =>
        (postR (x, r.1), wordForgeUpdate x.1.2 (key x) r.2))
      ((hpostR.comp (hf.prod hs.fst')).prod hws'))
    (hrej.prod hws).isOraclePPTOn
  have hcond : ComputableInPolyTime
      (fun x : WFBase m × Q => decide (x.1.2.latchedKey.isSome = true)) E encBool := by
    realize_ppt [E, eB, encWFBase]
  refine (IsOraclePPTOn.ite (condition := fun x : WFBase m × Q => x.1.2.latchedKey.isSome = true)
    hcond ((const dflt).prod hws).isOraclePPTOn hlive).of_eq fun x => ?_
  cases h : x.1.2.sessions.lookup (key x) <;> simp [h]

private theorem oppt_tagCut_party {K : Type} (encK : K ↪ List Bool)
    {tag : K → List Bool → List Bool}
    (htag : ComputableInPolyTime (fun p : K × List Bool => tag p.1 p.2)
      (encProd encK encBits) encBits)
    {m rounds cB dB : ℕ} (S : WordSignatureScheme)
    (sd : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ} (hsigBound : SigBoundPPT sigBound) :
    IsOraclePPTOn
      (encProd (encProd encUnary encK)
        (encProd (encSyncSigForgeRaw m) (syncSigPartyPort (m + 1)).query))
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigForgeRaw m)) fun ctx =>
        ProbOracleComp.simulate
          (fun req => syncSigCutTargetSign sigBound ctx.1.1 (tag ctx.1.2 req.2))
          (syncSigForgeCutStep (keyTaggedWordSig S (m + 1)) sd rounds C target
            (polySigBound cB dB) (ctx.1.1 + (encK ctx.1.2).length + 1)
            (.inl ctx.2.2) ctx.2.1) := by
  have hpoly : SigBoundPPT (polySigBound cB dB) := by realize_ppt [polySigBound]
  let eL := encProd encUnary encK
  let eR := encProd (encSyncSigForgeRaw m) (syncSigPartyPort (m + 1)).query
  let eCtx := encProd eL eR
  let eReq := encProd encUnit encBits
  have hL0 := (fst eCtx eReq).fst'
  have htagM := htag.comp (hL0.snd'.prod (snd eCtx eReq).snd')
  let handler (ctx : (ℕ × K) × (SyncSigForgeState (m + 1) ×
      (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)))) (req : Unit × List Bool) :=
    syncSigCutTargetSign sigBound ctx.1.1 (tag ctx.1.2 req.2)
  have hhand : IsOraclePPTOn (encStatelessHandlerCall eCtx encUnit) encBits
      (fun pair => handler pair.1 pair.2) :=
    IsOraclePPTOn.query_take (Operation := Unit) () htagM
      (hsigBound.comp (hL0.fst'.prod (ComputableInPolyTime.length_bits.comp htagM)))
  have hkLen : ComputableInPolyTime (fun k : K => (encK k).length) encK encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.id' : ComputableInPolyTime id encK encK).encoding_comp
  have hκ' := ((fst eL eR).fst'.unary_add' (hkLen.comp (fst eL eR).snd')).unary_add' (const 1)
  have hprep := (hκ'.prod (snd eL eR).fst').prod (snd eL eR).snd'
  exact (isOraclePPTOn_syncSigForgeCutStep_party (keyTaggedWordSig S (m + 1)) sd rounds C
    target hpoly).isOraclePPTOn_simulate (input := eCtx) (operationEncoding := encUnit)
    (handler := handler) hprep hhand

private theorem oppt_wordForge_party {m rounds cS dS cB dB : ℕ} (S : WordSignatureScheme)
    {cap msgCap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ} (hsigBound : SigBoundPPT sigBound) :
    IsOraclePPTOn (encWFHC m rounds cS dS)
      (encProd encBits (encWordForgeState m rounds cS dS)) fun x =>
        let req := x.2.1
        wordForgeHandler S rounds cap msgCap C target sigBound cB dB
          x.1 (.inl (), req.2) x.2.2 := by
  let party := multiSyncSigPartyPort (m + 1)
  let sParty := syncSigPartyPort (m + 1)
  let eB := encWFBase m rounds cS dS
  let E := encProd eB party.query
  let eRaw := encSyncSigForgeRaw m
  have hκ : ComputableInPolyTime (fun x : WFBase m × _ => x.1.1.secParam) E encUnary :=
    (by realize_ppt : ComputableInPolyTime MForgeCaller.secParam (encMForgeCaller m) encUnary).comp
      (fst eB party.query).fst'
  have hq := snd eB party.query
  have hk : ComputableInPolyTime (fun x : WFBase m × (Fin (m + 1) × MultiSyncSigIn (m + 1)) =>
      let q := x.2.2
      q.1) E (encMultiBCSid (m + 1)) := hq.snd'.fst'
  have hmc := hmsgCap.comp hκ
  have hguard := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_not.comp
      (computable_finset_mem (const (encOut := encFinite (Finset (Fin (m + 1)))) C) hq.fst'))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hk) (hcap.comp hκ))
      ((computable_syncSigInFits (m + 1)).comp (hmc.prod hq.snd'.snd')))
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × Option (SyncSigOut (m + 1) (List Bool)) => p.2.map (filterSyncSigOut p.1))
      (encProd encNat sParty.reply) sParty.reply :=
    (snd encNat sParty.reply).optionMapWithInput (f := fun p o => filterSyncSigOut p.1 o)
      ((computable_filterSyncSigOut (m + 1)).comp
        ((fst (encProd encNat sParty.reply) _).fst'.prod (snd (encProd encNat sParty.reply) _)))
  have hpostR := (hfilt.comp ((hmc.comp (fst E sParty.reply)).prod (snd E sParty.reply)))
    |>.encoding_comp
  have hprepCtx : ComputableInPolyTime
      (fun u : (WFBase m × (Fin (m + 1) × MultiSyncSigIn (m + 1))) × SyncSigForgeState (m + 1) =>
        let b := u.1.1
        let q := u.1.2
        ((b.1.secParam, q.2.1), (u.2, (q.1, q.2.2))))
      (encProd E eRaw)
      (encProd (encProd encUnary (encMultiBCSid (m + 1))) (encProd eRaw sParty.query)) :=
    ((hκ.comp (fst E eRaw)).prod (hk.comp (fst E eRaw))).prod
      ((snd E eRaw).prod ((hq.fst'.comp (fst E eRaw)).prod (hq.snd'.snd'.comp (fst E eRaw))))
  have hbr := oppt_wordForge_branch (eQ := party.query) (eR := sParty.reply)
    C (party.reply none) hguard hk (const (party.reply none)) hpostR fun sd =>
      (oppt_tagCut_party (encMultiBCSid (m + 1)) (computable_tagSyncSigMsg (m + 1))
        (rounds := rounds) (cB := cB) (dB := dB) S sd C target hsigBound).preprocess hprepCtx
  refine (hbr.preprocess (cpt_wf_prep party)).of_eq fun ⟨c, ⟨_, w⟩, ws⟩ => ?_
  dsimp only [Function.comp_apply, wordForgeHandler, wordForgeStep, mExecIface, WordInterface.exec,
    WordInterface.sum, WordInterface.net, multiSyncSigExecDefault, party]
  set pq := (multiSyncSigPartyPort (m + 1)).queryDecoder.decode w
  have hiff : (!decide (pq.1 ∈ C) && (decide (pq.2.1.sid < cap c.secParam) &&
      syncSigInFits (msgCap c.secParam) pq.2.2)) = true ↔
      pq.1 ∉ C ∧ pq.2.1.sid < cap c.secParam ∧ syncSigInFits (msgCap c.secParam) pq.2.2 = true := by
    simp [Bool.and_eq_true]
  by_cases hl : ws.latchedKey.isSome = true
  · rw [ite_eq_left hl, ite_eq_left hl, map_pure]
    rfl
  rw [ite_eq_right hl, ite_eq_right hl]
  by_cases hg : pq.1 ∉ C ∧ pq.2.1.sid < cap c.secParam ∧
      syncSigInFits (msgCap c.secParam) pq.2.2 = true
  · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg, Functor.map_map]
    rfl
  · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg, map_pure]
    rfl

private theorem oppt_wordForge_net {m rounds cS dS cB dB : ℕ} (S : WordSignatureScheme)
    {cap msgCap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (sigBound : ℕ → ℕ → ℕ) :
    IsOraclePPTOn (encWFHC m rounds cS dS)
      (encProd encBits (encWordForgeState m rounds cS dS)) fun x =>
        let req := x.2.1
        wordForgeHandler S rounds cap msgCap C target sigBound cB dB
          x.1 (.inr (), req.2) x.2.2 := by
  let realP := multiSyncSigRealNetPort (m + 1)
  let netP := multiSyncSigFullNetPort (m + 1)
  let eB := encWFBase m rounds cS dS
  let E := encProd eB netP.query
  have hκ : ComputableInPolyTime (fun x : WFBase m × _ => x.1.1.secParam) E encUnary := by
    realize_ppt [E, eB, encWFBase]
  have hq := snd eB netP.query
  have hkiq := (computable_multiSyncSigFullNetQEquiv (m + 1)).comp hq
  have hguard := (computable_multiSyncSigNetQFits (m + 1)).comp
    (((const C).prod (hcap.comp hκ)).prod hq)
  have hrej := ((sumInr (multiSyncSigPartyPort (m + 1)).reply netP.reply).comp
    ((computable_multiSyncSigNetReject (m + 1)).comp hq)).encoding_comp
  have huntag : ComputableInPolyTime (Sum.map id (untagSyncSigFullNetR (m + 1)))
      (syncSigRealNetPort (m + 1)).reply realP.reply :=
    (sumElim (sumInl _ _) ((sumInr _ _).comp (computable_untagSyncSigFullNetR m))).of_enc_eq
      fun | .inl _ => rfl | .inr _ => rfl
  have htagQ := (sumInr (syncSigPartyPort (m + 1)).query (syncSigFullNetPort (m + 1)).query).comp
    ((computable_tagSyncSigFullNetQ (m + 1)).comp hkiq)
  have hR := oppt_wordForge_branch (eQ := netP.query) (eR := (syncSigRealNetPort (m + 1)).reply)
    C (realP.reply (.inl none)) hguard hkiq.fst' hrej
    (huntag.comp (snd E _)).encoding_comp fun sd =>
      (isOraclePPTOn_syncSigForgeCutStep_net (keyTaggedWordSig S (m + 1)) sd rounds C target
        (polySigBound cB dB) 0).preprocess ((snd E _).prod (htagQ.comp (fst E _)))
  have hL : IsOraclePPTOn (Operation := Unit)
      (encProd eB (multiSyncSigPartyPort (m + 1)).query)
      (encProd encBits (encWordForgeState m rounds cS dS)) _ :=
    ((const (realP.reply (.inl none))).prod (fst eB _).snd').isOraclePPTOn
  refine ((IsOraclePPTOn.sumElimSnd hL hR).preprocess (cpt_wf_prep realP)).of_eq
    fun ⟨c, ⟨_, w⟩, ws⟩ => ?_
  dsimp only [Function.comp_apply, wordForgeHandler, wordForgeStep, mExecIface, WordInterface.exec,
    WordInterface.sum, WordInterface.net, multiSyncSigExecDefault]
  rcases realP.queryDecoder.decode w with _ | nq
  · by_cases hl : ws.latchedKey.isSome = true <;>
      simp only [hl, Bool.false_eq_true, ↓reduceIte, map_pure] <;> rfl
  · by_cases hl : ws.latchedKey.isSome = true
    · simp only [hl, ↓reduceIte, map_pure]
      rfl
    · by_cases hg : multiSyncSigNetQFits C (cap c.secParam) nq = true <;>
        simp only [Sum.elim_inr, hl, hg, Bool.false_eq_true, ↓reduceIte, Functor.map_map,
          map_pure] <;> rfl

private abbrev wfQBound (m : ℕ) (w : List Bool) : ℕ :=
  ((multiSyncSigPartyPort (m + 1)).query
      ((multiSyncSigPartyPort (m + 1)).queryDecoder.decode w)).length +
    ((multiSyncSigRealNetPort (m + 1)).query
      ((multiSyncSigRealNetPort (m + 1)).queryDecoder.decode w)).length

private def wordForgeGrowth (m rounds cS dS cB dB cI dI : ℕ)
    (c : MForgeCaller m) (w : List Bool) : ℕ :=
  let qB := wfQBound m w
  let initB := cI * (2 * (encSyncSigKeys (m + 1) c.keys).length + qB + 2) ^ dI
  let κB := c.secParam + qB + 1
  let δ := syncSigBatchExtra (m + 1) cS dS qB + 4 * qB * (cB * (2 * κB + qB + 2) ^ dB)
  let g := syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
    (16 * δ + 32 * qB + 16 * (m + 2) + 32)
  6 * qB + 2 * initB + 2 * g + 5

private abbrev sExecQLen (m : ℕ) (q : SExecQ (m + 1)) : ℕ :=
  Sum.elim (fun pq => ((syncSigPartyPort (m + 1)).query pq).length)
    (fun nq => ((syncSigRealNetPort (m + 1)).query nq).length) q

private theorem length_wordForgeUpdate_le {m rounds cS dS cB dB cI dI : ℕ}
    {S : WordSignatureScheme} (hsign : SignLenOk (keyTaggedWordSig S (m + 1)) cS dS)
    (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (hinit : ∀ (ks : Fin (m + 1) → SyncSigKeyPair) (k : MultiBCSid (m + 1)),
      (encSyncSigForgePadded m rounds cS dS (wordForgeInitSess C ks k)).length ≤
        cI * (2 * (encSyncSigKeys (m + 1) ks).length + (encMultiBCSid (m + 1) k).length + 2) ^ dI)
    (c : MForgeCaller m) (w : List Bool) (ws : WordForgeState m) (hln : ws.latchedKey = none)
    (k : MultiBCSid (m + 1)) (κ' : ℕ) (qT : SExecQ (m + 1)) {y}
    (hy : y ∈ OracleComp.support (syncSigForgeCutStep (keyTaggedWordSig S (m + 1)) k.sender rounds
      C target (polySigBound cB dB) κ' qT
      ((ws.sessions.lookup k).getD (wordForgeInitSess C c.keys k))))
    (hk : (encMultiBCSid (m + 1) k).length ≤ wfQBound m w)
    (hκ' : κ' ≤ c.secParam + (encMultiBCSid (m + 1) k).length + 1)
    (hqT : sExecQLen m qT ≤ wfQBound m w) :
    (encWordForgeState m rounds cS dS (wordForgeUpdate ws k y.2)).length ≤
      (encWordForgeState m rounds cS dS ws).length +
        wordForgeGrowth m rounds cS dS cB dB cI dI c w := by
  let eP := encSyncSigForgePadded m rounds cS dS
  set qB := wfQBound m w
  set qL := sExecQLen m qT
  have hraw := length_syncSigForgeCutStep_le hsign (fun _ _ => le_rfl) k.sender C target κ' qT _ hy
  have hraw' : (eP y.2).length ≤ (eP ((ws.sessions.lookup k).getD
        (wordForgeInitSess C c.keys k))).length +
      syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
        (16 * (syncSigBatchExtra (m + 1) cS dS qL +
          4 * qL * (cB * (2 * κ' + qL + 2) ^ dB)) + 32 * qL + 16 * (m + 2) + 32) := by
    cases qT <;> exact hraw
  clear hraw hy
  have htblEq : ∀ t, encMultiBCTable (fun _ : Fin (m + 1) => eP) t =
      encWordForgeTbl m rounds cS dS t := fun t => by
    rw [encMultiBCTable, encList_eq_encList_bits_map (encMultiBCEntry _), encWordForgeTbl,
      encList_eq_encList_bits_map (encProd (encMultiBCSid (m + 1)) eP)]
    rfl
  have hbe := syncSigBatchExtra_mono (m + 1) cS dS hqT
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hqT)
    (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left
      (show 2 * κ' + qL + 2 ≤ 2 * (c.secParam + qB + 1) + qB + 2 by omega) dB))
  have hinner : 16 * (syncSigBatchExtra (m + 1) cS dS qL +
        4 * qL * (cB * (2 * κ' + qL + 2) ^ dB)) + 32 * qL + 16 * (m + 2) + 32 ≤
      16 * (syncSigBatchExtra (m + 1) cS dS qB +
        4 * qB * (cB * (2 * (c.secParam + qB + 1) + qB + 2) ^ dB)) +
        32 * qB + 16 * (m + 2) + 32 := by omega
  have hstep := hraw'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hinner) _)
  have hi := (hinit c.keys k).trans (Nat.mul_le_mul_left cI (Nat.pow_le_pow_left
    (show 2 * (encSyncSigKeys (m + 1) c.keys).length + (encMultiBCSid (m + 1) k).length + 2 ≤
      2 * (encSyncSigKeys (m + 1) c.keys).length + qB + 2 by omega) dI))
  have ht := length_encMultiBCTable_upsertAssoc_le (fun _ => eP) ws.sessions k
    (wordForgeInitSess C c.keys k) y.2 hi hstep
  rw [htblEq, htblEq] at ht
  have hlk : (encSilentOption (encMultiBCSid (m + 1))
      (if y.2.latch.isSome then some k else none)).length ≤
      (encMultiBCSid (m + 1) k).length + 1 := by
    split_ifs <;> enc_len
  dsimp only [wordForgeUpdate, wordForgeGrowth]
  dsimp only [qB] at ht
  enc_len [encWordForgeState_apply, encWordForgeStateFields, hln]

private theorem wordForgeHandler_growth_ok {m rounds cS dS cB dB cI dI : ℕ}
    {S : WordSignatureScheme} (hsign : SignLenOk (keyTaggedWordSig S (m + 1)) cS dS)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (sigBound : ℕ → ℕ → ℕ)
    (hinit : ∀ (ks : Fin (m + 1) → SyncSigKeyPair) (k : MultiBCSid (m + 1)),
      (encSyncSigForgePadded m rounds cS dS (wordForgeInitSess C ks k)).length ≤
        cI * (2 * (encSyncSigKeys (m + 1) ks).length + (encMultiBCSid (m + 1) k).length + 2) ^ dI)
    (c : MForgeCaller m) (req : (mExecIface (m + 1)).Channel × List Bool)
    (ws : WordForgeState m) {res}
    (hres : res ∈ OracleComp.support
      (wordForgeHandler S rounds cap msgCap C target sigBound cB dB c req ws)) :
    (encWordForgeState m rounds cS dS res.2).length ≤
      (encWordForgeState m rounds cS dS ws).length +
        wordForgeGrowth m rounds cS dS cB dB cI dI c req.2 := by
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  cases hln : ws.latchedKey with
  | some _ =>
    dsimp only [wordForgeStep] at hy
    simp only [hln, Option.isSome_some, ↓reduceIte] at hy
    exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
  | none =>
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · change y ∈ OracleComp.support (wordForgeStep S rounds cap msgCap C target sigBound cB dB c
        (.inl ((multiSyncSigPartyPort (m + 1)).queryDecoder.decode w)) ws) at hy
      rcases hq : (multiSyncSigPartyPort (m + 1)).queryDecoder.decode w with ⟨i, k, x⟩
      rw [hq] at hy
      simp only [wordForgeStep, hln, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy
      split_ifs at hy
      · obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        have hlen : 2 * (encMultiBCSid (m + 1) k).length +
            ((syncSigPartyPort (m + 1)).query (i, x)).length ≤
            ((multiSyncSigPartyPort (m + 1)).query (i, (k, x))).length :=
          length_multiBCKeyedParty_query_le (syncSigInPort (m + 1)) i k x
        have hqe : ((multiSyncSigPartyPort (m + 1)).query (i, (k, x))).length ≤ wfQBound m w := by
          dsimp only [wfQBound]
          rw [hq]
          exact Nat.le_add_right _ _
        exact length_wordForgeUpdate_le hsign C target hinit c w ws hln k _ (.inl (i, x))
          (ProbOracleComp.support_simulate_subset _ _ hr) (by omega) le_rfl
          (show ((syncSigPartyPort (m + 1)).query (i, x)).length ≤ wfQBound m w by omega)
      · exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
    · change y ∈ OracleComp.support (wordForgeStep S rounds cap msgCap C target sigBound cB dB c
        (.inr ((multiSyncSigRealNetPort (m + 1)).queryDecoder.decode w)) ws) at hy
      rcases hq : (multiSyncSigRealNetPort (m + 1)).queryDecoder.decode w with _ | nq <;>
        rw [hq] at hy <;>
        simp only [wordForgeStep, hln, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy
      · exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
      · split_ifs at hy
        · obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
          obtain ⟨hk, hql⟩ := length_tagSyncSigFullNetQ_equiv_le nq
          have hqe : ((multiSyncSigFullNetPort (m + 1)).query nq).length + 1 ≤ wfQBound m w := by
            dsimp only [wfQBound]
            rw [hq]
            exact Nat.le_add_left _ _
          set p := multiSyncSigFullNetQEquiv (m + 1) nq
          exact length_wordForgeUpdate_le hsign C target hinit c w ws hln p.1 0
            (.inr (.inr (tagSyncSigFullNetQ p.1 p.2))) hr (by omega) (Nat.zero_le _)
            (show ((syncSigFullNetPort (m + 1)).query (tagSyncSigFullNetQ p.1 p.2)).length + 1 ≤
              wfQBound m w by omega)
        · exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _

private theorem forgeMachine_keyTagged_inl {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n)
    (pq : Fin n × SyncSigIn n (List Bool)) (fs : SyncSigForgeState n) :
    ((syncSigForgeMachine (keyTaggedWordSig S n) n sd rounds C target).handle (.inl pq)).run
        (tagForgeState k fs) =
      (fun r => (r.1, tagForgeState k r.2)) <$>
        ((syncSigForgeMachine (taggedWordSig S k) n sd rounds C target).handle (.inl pq)).run
          fs := by
  have hvi : ∀ prev, verifiedInbox (keyTaggedWordSig S n) sd (tagSyncSigNet k fs.net).pks
      fs.net.currentRound prev = verifiedInbox (taggedWordSig S k) sd fs.net.pks
      fs.net.currentRound prev := fun _ => by simp only [verifiedInbox, verify_keyTaggedWordSig]
  have hcr : (tagSyncSigNet k fs.net).currentRound = fs.net.currentRound := rfl
  rcases pq with ⟨i, x⟩
  have hrdy : (tagSyncSigNet k fs.net).ready i = fs.net.ready i := rfl
  have hprev : (tagSyncSigNet k fs.net).prevInbox i = fs.net.prevInbox i := rfl
  dsimp only [syncSigForgeMachine, StateT.run, tagForgeState]
  by_cases hl : fs.latch.isSome = true
  · simp [hl, syncSigExecDefault]
  by_cases hi : i ∈ C
  · simp [hl, hi, syncSigForgeLive]
  cases x with
  | readInbox => simp [hl, hi, syncSigForgeLive, hcr, hprev, hvi]
  | sendRound r chains =>
    simp only [hl, hi, Bool.false_eq_true, ↓reduceIte, syncSigForgeLive, hcr, hrdy, hprev]
    by_cases hc : r = fs.net.currentRound ∧ fs.net.currentRound < rounds ∧ fs.net.ready i = false
    · rw [ite_eq_left hc, ite_eq_left hc, map_bind]
      simp only [signRoundBatchM, validSendList, validSendChains, hvi, map_pure,
        tagSyncSigKeys, keyTaggedWordSig_sign_tag, taggedWordSig, registerKey_tagSyncSigNet]
      refine congrArg (Bind.bind _) (funext fun _ => ?_)
      dsimp only [SyncNetState.onInput, tagSyncSigNet]
      split_ifs <;> rfl
    · simp [hc]

private theorem forgeMachine_keyTagged_inr {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n)
    (nq : SyncSigFullNetQ n) (fs : SyncSigForgeState n) :
    (fun r => (Sum.map id (untagSyncSigFullNetR n) r.1, r.2)) <$>
        ((syncSigForgeMachine (keyTaggedWordSig S n) n sd rounds C target).handle
          (.inr (.inr (tagSyncSigFullNetQ k nq)))).run (tagForgeState k fs) =
      (fun r => (r.1, tagForgeState k r.2)) <$>
        ((syncSigForgeMachine (taggedWordSig S k) n sd rounds C target).handle
          (.inr (.inr nq))).run fs := by
  have hpinj : ∀ {α : Type} {a b : α}, (pure a : ProbComp α) = pure b → a = b := fun h =>
    OracleComp.eq_of_mem_supportWith_pure
      (Eq.mp (congrArg (fun c => _ ∈ OracleComp.support c) h) (Set.mem_singleton_self _))
  dsimp only [syncSigForgeMachine, StateT.run, tagForgeState]
  by_cases hl : fs.latch.isSome = true
  · simp [hl, syncSigExecDefault]
  have hp := syncSigProtocolStep_keyTagged_inr S k sd rounds C nq fs.keys fs.net
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  rcases nq with ⟨⟨i⟩⟩ | ⟨i, _ | _ | _⟩ | (_ | _ | _ | _)
  · by_cases hi : i ∈ C <;>
      simp only [tagSyncSigFullNetQ, syncSigProtocolStep, hi, ↓reduceIte, map_pure] at hp <;>
      have h1 := (Prod.mk.inj (hpinj hp)).1
    · simp [tagSyncSigFullNetQ, syncSigForgeLive, hi, h1]
    · simp [tagSyncSigFullNetQ, syncSigForgeLive, hi, h1, tagSyncSigKeys,
        registerKey_tagSyncSigNet]
  all_goals
    simp only [tagSyncSigFullNetQ, syncSigProtocolStep, map_pure] at hp
    have hi := Prod.mk.inj (hpinj hp)
    have hn := (Prod.mk.inj hi.2).2
    simp only [tagSyncSigFullNetQ, syncSigForgeLive, map_pure, Sum.map_inr, hi.1, hn]
  have hfg : findSyncSigForgery (keyTaggedWordSig S n) sd C (tagSyncSigNet k fs.net).pks
      fs.net.currentRound fs.signed fs.net.injected =
      findSyncSigForgery (taggedWordSig S k) sd C fs.net.pks
        fs.net.currentRound fs.signed fs.net.injected := by
    simp only [findSyncSigForgery, verifiedInjectedEntries, verify_keyTaggedWordSig]
  have hcr : (tagSyncSigNet k fs.net).currentRound = fs.net.currentRound := rfl
  have hco : (tagSyncSigNet k fs.net).corrupt = fs.net.corrupt := rfl
  have hrd : (tagSyncSigNet k fs.net).ready = fs.net.ready := rfl
  have hin : (tagSyncSigNet k fs.net).injected = fs.net.injected := rfl
  simp only [hcr, hco, hrd, hin, hfg]

private theorem simulate_forgeMachine_inr {n : ℕ} (S : WordSignatureScheme) (sd : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n)
    (h : Unit × List Bool → FunctionOracleComp Unit (List Bool))
    (q : SyncSigRealQ n) (fs : SyncSigForgeState n) :
    ProbOracleComp.simulate h
        (((syncSigForgeMachine S n sd rounds C target).handle (.inr q)).run fs) =
      ((syncSigForgeMachine S n sd rounds C target).handle (.inr q)).run fs := by
  dsimp only [syncSigForgeMachine, StateT.run, syncSigForgeLive]
  by_cases hl : fs.latch.isSome = true
  · simp [hl]
  rcases q with _ | ⟨⟨_⟩⟩ | _ <;> simp only [hl, Bool.false_eq_true, ↓reduceIte]
  all_goals try split_ifs
  all_goals exact ProbOracleComp.simulate_pure _ _

private theorem simulate_tagCut_forgeCutStep_inl {m cB dB : ℕ} (S : WordSignatureScheme)
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB) (κ : ℕ)
    (k : MultiBCSid (m + 1)) (pq : Fin (m + 1) × SyncSigIn (m + 1) (List Bool))
    (fs : SyncSigForgeState (m + 1)) :
    ProbOracleComp.simulate (tagCutSign sigBound κ k)
        (syncSigForgeCutStep (keyTaggedWordSig S (m + 1)) k.sender rounds C target
          (polySigBound cB dB) (κ + (encMultiBCSid (m + 1) k).length + 1)
          (.inl pq) (tagForgeState k fs)) =
      (fun r => (r.1, tagForgeState k r.2)) <$>
        ProbOracleComp.simulate (fun req => syncSigCutTargetSign sigBound κ req.2)
          (ProbOracleComp.simulate (fun req : Unit × List Bool =>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), tagSyncSigMsg k req.2))
            (((syncSigForgeMachine (taggedWordSig S k) (m + 1) k.sender rounds C
              target).handle (.inl pq)).run fs)) := by
  let cut := fun req : Unit × List Bool => syncSigCutTargetSign sigBound κ req.2
  let tagQ := fun req : Unit × List Bool =>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), tagSyncSigMsg k req.2)
  let κ' := κ + (encMultiBCSid (m + 1) k).length + 1
  have htake : (fun req : Unit × List Bool =>
        ProbOracleComp.simulate (tagCutSign sigBound κ k)
          (syncSigCutTargetSign (polySigBound cB dB) κ' req.2)) =
      (fun req => ProbOracleComp.simulate cut (tagQ req)) := funext fun req => by
    have htl := length_tagSyncSigMsg k req.2
    have hle : sigBound κ (tagSyncSigMsg k req.2).length ≤ polySigBound cB dB κ' req.2.length :=
      (hsigB _ _).trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by omega) dB))
    simp only [syncSigCutTargetSign, tagCutSign, cut, tagQ, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, Functor.map_map, List.take_take, Nat.min_eq_right hle]
  let prog := ((syncSigForgeMachine (taggedWordSig S k) (m + 1) k.sender rounds C
    target).handle (.inl pq)).run fs
  exact (congrArg (ProbOracleComp.simulate (tagCutSign sigBound κ k))
    (simulate_syncSigForgeMachine_handle (keyTaggedWordSig S (m + 1)) k.sender rounds C target
      (polySigBound cB dB) κ' (.inl pq) (tagForgeState k fs)).symm).trans
    ((ProbOracleComp.simulate_simulate _ _ _).trans
      ((congrArg (fun h => ProbOracleComp.simulate h _) htake).trans
        ((congrArg (ProbOracleComp.simulate _) (forgeMachine_keyTagged_inl S k k.sender rounds
          C target pq fs)).trans ((ProbOracleComp.simulate_map _ _ _).trans
            (congrArg ((fun r => (r.1, tagForgeState k r.2)) <$> ·)
              (ProbOracleComp.simulate_simulate tagQ cut prog).symm)))))

private theorem wordForgeStep_eq_simulate {m cB dB : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB)
    (c : MForgeCaller m) (q : MExecQ (m + 1)) (s : MultiSyncSigForgeState (m + 1))
    (hk : s.keys = c.keys) :
    wordForgeStep S rounds cap msgCap C target sigBound cB dB c q (toWordForgeState s) =
      (fun r => (r.1, toWordForgeState r.2)) <$>
        ProbOracleComp.simulate (fun req => syncSigCutTargetSign sigBound c.secParam req.2)
          (((multiSyncSigForgeMachine S (m + 1) rounds (cap c.secParam) (msgCap c.secParam)
            C target).handle q).run s) := by
  have hget : ∀ k, ((toWordForgeState s).sessions.lookup k).getD (wordForgeInitSess C c.keys k) =
      tagForgeState k (s.getSession C k) := fun k => by
    dsimp only [toWordForgeState, MultiSyncSigForgeState.getSession]
    rw [lookup_map_pair tagForgeState]
    cases s.sessions.lookup k <;> simp [wordForgeInitSess, tagForgeState, tagSyncSigNet, hk]
  dsimp only [wordForgeStep, multiSyncSigForgeMachine, StateT.run]
  cases hln : s.latch with
  | some _ => simp [toWordForgeState, hln]
  | none =>
    let cut := fun req : Unit × List Bool => syncSigCutTargetSign sigBound c.secParam req.2
    have hmap : ∀ {α β : Type} (k : MultiBCSid (m + 1)) (g : α → β)
        {u v : FunctionOracleComp Unit (α × SyncSigForgeState (m + 1))},
        u = (fun r => (r.1, tagForgeState k r.2)) <$> ProbOracleComp.simulate cut v →
        (fun r => (g r.1, wordForgeUpdate (toWordForgeState s) k r.2)) <$> u =
          (fun r => (r.1, toWordForgeState r.2)) <$>
            ProbOracleComp.simulate cut ((fun r => (g r.1, s.updateSession k r.2)) <$> v) :=
      fun k g _ v huv => by
        rw [huv, ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map]
        refine congrArg (· <$> _) (funext fun r => Prod.ext rfl ?_)
        dsimp only [wordForgeUpdate, toWordForgeState, MultiSyncSigForgeState.updateSession]
        rw [hln, map_pair_upsertAssoc tagForgeState]
        cases hf : r.2.latch <;> simp [tagForgeState, hf, Option.orElse]
    have hlk : (toWordForgeState s).latchedKey.isSome = false := by simp [toWordForgeState, hln]
    simp only [hlk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases q with ⟨i, k, x⟩ | _ | nq <;> dsimp only
    · by_cases hg : i ∉ C ∧ k.sid < cap c.secParam ∧ syncSigInFits (msgCap c.secParam) x = true
      · rw [ite_eq_left hg, ite_eq_left hg, hget k]
        exact hmap k (Option.map (filterSyncSigOut (msgCap c.secParam)))
          (simulate_tagCut_forgeCutStep_inl S rounds C target hsigB c.secParam k (i, x)
            (s.getSession C k))
      · simp [hg]
    · simp
    · by_cases hg : multiSyncSigNetQFits C (cap c.secParam) nq = true
      · let p := multiSyncSigFullNetQEquiv (m + 1) nq
        let fU := fun r : SyncSigRealR (m + 1) × SyncSigForgeState (m + 1) =>
          (Sum.map id (untagSyncSigFullNetR (m + 1)) r.1, r.2)
        rw [ite_eq_left hg, ite_eq_left hg, hget p.1]
        have h1 := (simulate_syncSigForgeMachine_handle (keyTaggedWordSig S (m + 1)) p.1.sender
          rounds C target (polySigBound cB dB) 0 (.inr (.inr (tagSyncSigFullNetQ p.1 p.2)))
          (tagForgeState p.1 (s.getSession C p.1))).symm.trans
          (simulate_forgeMachine_inr _ _ _ _ _ _ _ _)
        exact (Functor.map_map fU (fun r => (r.1, wordForgeUpdate (toWordForgeState s) p.1 r.2))
          _).symm.trans (hmap p.1 id (((congrArg (fU <$> ·) h1).trans
            (forgeMachine_keyTagged_inr S p.1 p.1.sender rounds C target p.2
              (s.getSession C p.1))).trans
            (congrArg ((fun r => (r.1, tagForgeState p.1 r.2)) <$> ·)
              ((congrArg (ProbOracleComp.simulate cut)
                (simulate_forgeMachine_inr _ _ _ _ _
                  (fun req => ProbOracleComp.query ((), tagSyncSigMsg p.1 req.2)) _ _)).trans
                (simulate_forgeMachine_inr _ _ _ _ _ cut _ _)).symm)))
      · simp [hg]

private def WordForgeInv {n : ℕ} (keys₀ : Fin n → SyncSigKeyPair)
    (s : MultiSyncSigForgeState n) : Prop :=
  s.keys = keys₀ ∧ ∀ l, s.latch = some l →
    (s.sessions.lookup l.session).bind SyncSigForgeState.latch = some l.forgery

private theorem runWith_interpret_sim_query {ι₁ ι₂ ιO σ₁ σ₂ α : Type}
    {E₁ : ι₁ → Type} {E₂ : ι₂ → Type} {O : ιO → Type}
    (h : ∀ q, E₂ q |> StateT σ₁ (ProbOracleComp O))
    (oracle : ∀ q, StateT σ₂ PMF (O q)) (toQ : ι₁ → ι₂) (dec : ∀ q, E₂ (toQ q) → E₁ q)
    (P : ProbOracleComp E₁ α) (s₁ : σ₁) (s₂ : σ₂) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            h)
          (ProbOracleComp.simulate (fun q => dec q <$> ProbOracleComp.query (toQ q)) P)).run s₁)
        s₂ =
      (ProbOracleComp.runWith (fun q (t : σ₁ × σ₂) =>
        (ProbOracleComp.runWith oracle (h (toQ q) t.1) t.2).map fun x =>
          (dec q x.1.1, (x.1.2, x.2))) P (s₁, s₂)).map fun x => ((x.1, x.2.1), x.2.2) := by
  refine (ProbOracleComp.runWith_run_interpret h oracle _ s₁ s₂).trans ?_
  rw [ProbOracleComp.runWith_simulate]
  exact congrArg (PMF.map _) (congrArg (fun o => ProbOracleComp.runWith o P (s₁, s₂))
    (funext fun q => funext fun t => by
      simp [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
        Function.comp_def, StateT.run]))

private theorem wordForgeInv_of_mem_support {n : ℕ} {S : WordSignatureScheme}
    {rounds cap msgCap : ℕ} {C : Finset (Fin n)} {target : Fin n}
    {keys₀ : Fin n → SyncSigKeyPair} {q : MExecQ n} {s : MultiSyncSigForgeState n}
    {y : MultiSyncSigExecSpec n q × MultiSyncSigForgeState n} (hi : WordForgeInv keys₀ s)
    (hy : y ∈ OracleComp.support
      (((multiSyncSigForgeMachine S n rounds cap msgCap C target).handle q).run s)) :
    WordForgeInv keys₀ y.2 := by
  dsimp only [multiSyncSigForgeMachine, StateT.run] at hy
  cases hln : s.latch with
  | some _ =>
    simp only [hln, Option.isSome_some, ↓reduceIte] at hy
    exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ hi
  | none =>
    have hlu : ∀ (k : MultiBCSid n) (v : SyncSigForgeState n),
        (upsertAssoc k v s.sessions).lookup k = some v := fun k v => by
      simp [lookup_upsertAssoc]
    simp only [hln, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy
    rcases q with ⟨_, _, _⟩ | _ | _ <;> dsimp only at hy <;> try split_ifs at hy
    all_goals try exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ hi
    all_goals
      obtain ⟨⟨_, fs'⟩, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      refine ⟨hi.1, fun l hl => ?_⟩
      simp only [MultiSyncSigForgeState.updateSession, hln, Option.orElse,
        Option.map_eq_some_iff] at hl
      obtain ⟨fg, hfg, rfl⟩ := hl
      exact (congrArg (Option.bind · SyncSigForgeState.latch) (hlu _ fs')).trans hfg

private theorem runWith_multiWordForgerAt_eq {m cB dB : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin (m + 1))) (Z : MForgeEnv (m + 1))
    (draw : Computational.Sampler) {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB)
    (replyCap : EnvParam → ℕ) (target : Fin (m + 1)) (κ : ℕ) (pk : List Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (sO : State) :
    ProbOracleComp.runWith oracle
        (multiWordForgerAt S rounds cap msgCap C Z draw sigBound cB dB replyCap target κ pk) sO =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun req => syncSigCutTargetSign sigBound κ req.2)
          (multiSyncSigForgerAt S (m + 1) rounds cap msgCap C
            (multiSyncSigWindowEnv (m + 1) Z replyCap) draw target κ pk)) sO := by
  let iE := mExecIface (m + 1)
  let hM : ∀ q, StateT (MultiSyncSigForgeState (m + 1)) (FunctionOracleComp Unit)
      (MultiSyncSigExecSpec (m + 1) q) :=
    (multiSyncSigForgeMachine S (m + 1) rounds (cap κ) (msgCap κ) C target).handle
  let oCut : Unit × List Bool → StateT State PMF (List Bool) :=
    fun r => ProbOracleComp.runWith oracle (syncSigCutTargetSign sigBound κ r.2)
  rw [ProbOracleComp.runWith_simulate]
  simp only [multiWordForgerAt, multiSyncSigForgerAt, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun keys => ?_))
  let c : MForgeCaller m := ⟨κ, z, Function.update keys target ⟨pk, []⟩⟩
  let b := replyCap ⟨κ, 0, z⟩
  let hW := wordForgeHandler S rounds cap msgCap C target sigBound cB dB c
  let stepM (q : MExecQ (m + 1)) (t : MultiSyncSigForgeState (m + 1) × State) :=
    (ProbOracleComp.runWith oCut (hM q t.1) t.2).map fun x =>
      (iE.decodeReply q ((iE.reply q x.1.1).take b), (x.1.2, x.2))
  let stepW (q : MExecQ (m + 1)) (t : WordForgeState m × State) :=
    (ProbOracleComp.runWith oracle (hW (iE.channel q, iE.request q) t.1) t.2).map fun x =>
      (iE.decodeReply q (x.1.1.take b), (x.1.2, x.2))
  have hpres : ∀ q t, WordForgeInv c.keys t.1 → ∀ a t', (a, t') ∈ (stepM q t).support →
      WordForgeInv c.keys t'.1 := fun _ _ hi _ _ hm =>
    let ⟨_, hx, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    (Prod.mk.inj (Prod.mk.inj he).2).1 ▸
      wordForgeInv_of_mem_support hi (ProbOracleComp.mem_support_of_mem oCut hx)
  have hsim := ProbOracleComp.runWith_map_state_of_invariant stepM stepW
    (Prod.map toWordForgeState id) (fun t => WordForgeInv c.keys t.1) hpres
    (fun q ⟨s, _⟩ ⟨hk, _⟩ => by
      have hfw := congrArg (fun q' => (fun r => (iE.reply q' r.1, r.2)) <$>
        wordForgeStep S rounds cap msgCap C target sigBound cB dB c q' (toWordForgeState s))
        (iE.decodeQuery_request q)
      dsimp only [stepM, stepW, hW, wordForgeHandler, Prod.map_apply, id_eq]
      rw [hfw, wordForgeStep_eq_simulate S rounds cap msgCap C target hsigB c q s hk]
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
        PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq, hM, oCut, StateT.run, c]
      rfl)
    (Z κ z) ({ keys := c.keys }, sO) ⟨rfl, fun _ h => by cases h⟩
  have hL := runWith_interpret_sim_query hW oracle (fun q => (iE.channel q, iE.request q))
    (fun q w => iE.decodeReply q (w.take b)) (Z κ z) ({} : WordForgeState m) sO
  have hR := runWith_interpret_sim_query hM oCut id
    (fun q r => iE.decodeReply q ((iE.reply q r).take b)) (Z κ z) { keys := c.keys } sO
  refine (congrArg (fun μ : PMF _ => PMF.bind μ _) hL).trans
    (Eq.trans ?_ ((congrArg (fun μ : PMF ((Bool × MultiSyncSigForgeState (m + 1)) × State) =>
      PMF.bind μ fun x => PMF.pure (x.1.2.latch.elim ([], []) fun l =>
        if l.forgery.signer = target then (tagSyncSigMsg l.session l.forgery.msg, l.forgery.sig)
        else ([], []), x.2)) hR).symm.trans (congrArg (PMF.bind _)
          (funext fun x : (Bool × MultiSyncSigForgeState (m + 1)) × State => by
            cases x.1.2.latch <;> rfl))))
  change ((ProbOracleComp.runWith stepW (Z κ z) (Prod.map toWordForgeState id
      ({ keys := c.keys }, sO))).map _).bind _ = _
  simp only [← hsim, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨a, s, st⟩ hsupp => ?_
  have hinv := (ProbOracleComp.runWith_invariant stepM (fun t => WordForgeInv c.keys t.1) hpres
    (Z κ z) _ ⟨rfl, fun _ h => by cases h⟩ a (s, st) hsupp).2
  cases hl : s.latch with
  | none => simp [wordForgeOut, toWordForgeState, hl]
  | some l =>
    have hlk := hinv l hl
    simp only [Prod.map_apply, id_eq, wordForgeOut, toWordForgeState, hl, Option.map, Option.elim,
      lookup_map_pair tagForgeState]
    cases hs : s.sessions.lookup l.session <;> simp_all [tagForgeState]

private theorem polyBounded_wordForgeGrowth (m rounds cS dS cB dB cI dI : ℕ) :
    PolyBounded (fun p : MForgeCaller m × List Bool =>
        (encProd (encMForgeCaller m) encBits p).length)
      (fun p => wordForgeGrowth m rounds cS dS cB dB cI dI p.1 p.2) := by
  let eCW := encProd (encMForgeCaller m) encBits
  have hsnd := (snd (encMForgeCaller m) encBits).polyBounded_length
  have hqP := ((multiSyncSigPartyPort (m + 1)).queryDecoder.computableInPolyTime.polyBounded_length
      |>.comp hsnd).add
    ((multiSyncSigRealNetPort (m + 1)).queryDecoder.computableInPolyTime.polyBounded_length
      |>.comp hsnd)
  have hκP : PolyBounded (fun p => (eCW p).length) (fun p => p.1.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt [eCW] : ComputableInPolyTime (fun p : MForgeCaller m × List Bool =>
        p.1.secParam) eCW encUnary).polyBounded_length
  have hkP := (by realize_ppt [eCW] : ComputableInPolyTime (fun p : MForgeCaller m × List Bool =>
    p.1.keys) eCW (encSyncSigKeys (m + 1))).polyBounded_length
  dsimp only [wordForgeGrowth, wfQBound, syncSigBatchExtra]
  growth_poly [hqP, hκP, hkP]

private theorem cpt_wordForgeOut {m rounds cS dS : ℕ} (target : Fin (m + 1)) :
    ComputableInPolyTime (wordForgeOut target)
      (encWordForgeState m rounds cS dS) (encProd encBits encBits) := by
  let eW := encWordForgeState m rounds cS dS
  let eWK := encProd eW (encMultiBCSid (m + 1))
  let eWKF := encProd eWK (encSyncSigForgePadded m rounds cS dS)
  have hunpad := (cpt_forge_pad_unpad m rounds cS dS).2
  have hlk : ComputableInPolyTime WordForgeState.latchedKey eW
      (encSilentOption (encMultiBCSid (m + 1))) := by realize_ppt [eW]
  have htb : ComputableInPolyTime WordForgeState.sessions eW
      (encWordForgeTbl m rounds cS dS) := by realize_ppt [eW]
  have hfl : ComputableInPolyTime SyncSigForgeState.latch (encSyncSigForgeRaw m)
      (encSilentOption (encSyncSigForgery m)) := by realize_ppt
  have hmsg : ComputableInPolyTime SyncSigForgery.msg (encSyncSigForgery m) encBits := by
    realize_ppt
  have hsig : ComputableInPolyTime SyncSigForgery.sig (encSyncSigForgery m) encBits := by
    realize_ppt
  refine hlk.optionElimWithInput (const ([], [])) <|
    (listLookup_with (htb.comp (fst eW _)) (snd eW _)).optionElimWithInput (const ([], [])) <|
      (hfl.comp (hunpad.comp (snd eWK _))).optionElimWithInput (const ([], [])) <|
        ComputableInPolyTime.ite_decide
          (by realize_ppt [eWKF] : ComputableInPolyTime (fun u : _ × SyncSigForgery (m + 1) =>
            decide (u.2.signer = target)) (encProd eWKF (encSyncSigForgery m)) encBool)
          (((computable_tagSyncSigMsg (m + 1)).comp
            (((snd eW _).comp ((fst eWK _).comp (fst eWKF _))).prod
              (hmsg.comp (snd eWKF _)))).prod (hsig.comp (snd eWKF _)))
          (const ([], []))

private theorem isOraclePPTOn_multiWordForgerAt {m cB dB : ℕ} (S : WordSignatureScheme)
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (C : Finset (Fin (m + 1))) {Z : MForgeEnv (m + 1)}
    (hZ : Z.IsPPT (multiSyncSigPartyPort (m + 1)) (multiSyncSigRealNetPort (m + 1)))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {sigBound : ℕ → ℕ → ℕ} (hsigBound : SigBoundPPT sigBound)
    {replyCap : EnvParam → ℕ} (hreplyCap : ComputableInPolyTime replyCap encEnvParam encUnary)
    (target : Fin (m + 1)) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits) fun p =>
      multiWordForgerAt S rounds cap msgCap C Z draw sigBound cB dB replyCap target p.1 p.2 := by
  obtain ⟨cS, dS, hsign⟩ := (keyTaggedWordSig S (m + 1)).sign_ppt.length_le
  obtain ⟨cI, dI, hinit₀⟩ :=
    ((cpt_forge_pad_unpad m rounds cS dS).1.comp (cpt_wordForgeInitSess C))
      |>.polyBounded_length.exists_le
  have hinit : ∀ ks k, (encSyncSigForgePadded m rounds cS dS (wordForgeInitSess C ks k)).length ≤
      cI * (2 * (encSyncSigKeys (m + 1) ks).length + (encMultiBCSid (m + 1) k).length + 2) ^ dI :=
    fun ks k => by
      simpa only [Function.comp_apply, id_eq, length_encProd,
        show ∀ a b : ℕ, 2 * a + 1 + b + 1 = 2 * a + b + 2 from fun _ _ => by omega] using
        hinit₀ (ks, k)
  have hhand : IsOraclePPTOn (encWFHC m rounds cS dS)
      (encProd encBits (encWordForgeState m rounds cS dS)) fun x =>
        wordForgeHandler S rounds cap msgCap C target sigBound cB dB x.1 x.2.1 x.2.2 :=
    IsOraclePPTOn.finite_cases (Tag := Unit ⊕ Unit) (Operation := Unit)
      (branch := fun ch (x : WFHC m) =>
        let req := x.2.1
        wordForgeHandler S rounds cap msgCap C target sigBound cB dB x.1 (ch, req.2) x.2.2)
      (by realize_ppt [encWFHC, encHandlerCall])
      (fun | .inl () => oppt_wordForge_party S hcap hmsgCap C target hsigBound
           | .inr () => oppt_wordForge_net S hcap C target sigBound)
  have _ := hreplyCap.comp (g := fun c : MForgeCaller m => (⟨c.secParam, 0, c.aux⟩ : EnvParam))
    (by realize_ppt)
  have hrun := hZ.run_interpret_preprocess_open_of_bounded_growth
    (prepare := fun c : MForgeCaller m => ⟨c.secParam, replyCap ⟨c.secParam, 0, c.aux⟩, c.aux⟩)
    (initial := fun _ : MForgeCaller m => ({} : WordForgeState m))
    (growth := wordForgeGrowth m rounds cS dS cB dB cI dI) (by realize_ppt) hhand
    (const ({} : WordForgeState m))
    (fun _ _ => True) (fun _ => trivial) (polyBounded_wordForgeGrowth m rounds cS dS cB dB cI dI)
    fun c req ws _ _ hr =>
      ⟨trivial, wordForgeHandler_growth_ok hsign cap msgCap C target sigBound hinit c req ws hr⟩
  have hkeys := ((isPPTOn_sampleHonestKeys S (m + 1)).preprocess
    (input := encProd (encProd encUnary encBits) encBits)
    (prepare := fun q => (q.1.1, C)) (by realize_ppt)).map_with
    (f := fun (q : (ℕ × List Bool) × List Bool) keys =>
      (⟨q.1.1, q.2, Function.update keys target ⟨q.1.2, []⟩⟩ : MForgeCaller m)) (by realize_ppt)
  have hcaller : IsPPTOn (encProd encUnary encBits) (encMForgeCaller m) (fun p =>
      draw p.1 >>= fun z => sampleHonestKeys S (m + 1) p.1 C >>= fun keys =>
        pure ⟨p.1, z, Function.update keys target ⟨p.2, []⟩⟩) :=
    (hdraw.preprocess (fst encUnary encBits)).bind_with
      (hkeys.congr fun _ => by simp [bind_pure_comp])
  exact ((hcaller.isOraclePPTOn (Operation := Unit)).bind
    (hrun.map ((cpt_wordForgeOut target).comp (snd encBool _)))).of_eq fun _ => by
      simp only [multiWordForgerAt, ← bind_pure_comp, ProbOracleComp.sample_bind,
        ProbOracleComp.sample_pure, bind_assoc, pure_bind, Function.comp_apply]

/-- `multiSyncSigCutForger` is uniformly strict oracle PPT whenever `cap` and `msgCap` are
polynomial-time computable from unary `κ` to binary `encNat` (neither needs `PolynomiallyBounded`)
and `Z`, `draw`, `sigBound`, and `replyCap` are, for every fixed `n ≥ 1`, `rounds : ℕ`, and static
corruption set `C : Finset (Fin n)`. -/
theorem isOraclePPT_multiSyncSigCutForger (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (C : Finset (Fin n))
    {Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n)}
    (hZ : Z.IsPPT (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {replyCap : EnvParam → ℕ} (hreplyCap : ComputableInPolyTime replyCap encEnvParam encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (multiSyncSigCutForger S n rounds cap msgCap C Z draw sigBound replyCap) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨cB, dB, hsigB₀⟩ := hsigBound.polyBounded_length.exists_le
  have hsigB : SigBoundLe sigBound cB dB := fun κ L => by
    simpa only [encUnary_apply, List.length_replicate, length_encProd,
      show 2 * κ + 1 + L + 1 = 2 * κ + L + 2 by omega] using hsigB₀ (κ, L)
  let hs := honestSignersList C
  let d₀ := hs.headD 0
  let pad : FunctionOracleComp Unit (List Bool × List Bool) := do
    let _ ← List.take 0 <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
    return ([], [])
  have hact : IsOraclePPTOn (encProd (encProd encUnary encBits) encUnary)
      (encProd encBits encBits) fun p =>
      multiWordForgerAt S rounds cap msgCap C Z draw sigBound cB dB replyCap
        (hs.getD p.2 d₀) p.1.1 p.1.2 :=
    IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin (m + 1)))
      (ComputableInPolyTime.listGetDWithInput (encA := encFinEnum (Fin (m + 1)))
        (const hs) (snd _ _) d₀) fun target =>
        (isOraclePPTOn_multiWordForgerAt (cB := cB) (dB := dB) S rounds hcap hmsgCap C hZ hdraw
          hsigBound hreplyCap target).preprocess (fst _ _)
  have himpl : IsOraclePPT (encProd encBits encBits) (fun κ pk => do
      let guess ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex hs.length)
      if guess < hs.length then
        multiWordForgerAt S rounds cap msgCap C Z draw sigBound cB dB replyCap
          (hs.getD guess d₀) κ pk
      else pad) :=
    ((isPPTOn_sampleDyadicIndex (const hs.length)).isOraclePPTOn (Operation := Unit)).bind_with
      (IsOraclePPTOn.ite (by realize_ppt) hact
        (((IsOraclePPTOn.query_take () (const []) (const 0)).map (const ([], []))).of_eq
          fun _ => by simp [pad, bind_pure_comp]))
  refine himpl.congr fun κ pk _ oracle sO => ?_
  dsimp only [d₀, hs, multiSyncSigCutForger]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def, pad]
  cases hhs : honestSignersList C with
  | nil => exact congrArg (PMF.bind _) (funext fun _ => by simp)
  | cons d tl =>
    have _ : NeZero (dyadicSize (tl.length + 1)) :=
      ⟨(lt_trans (Nat.succ_pos _) (lt_dyadicSize _)).ne'⟩
    let f : Fin (tl.length + 1) → PMF ((List Bool × List Bool) × _) := fun idx =>
      ProbOracleComp.runWith oracle (ProbOracleComp.simulate
        (fun req => syncSigCutTargetSign sigBound κ req.2)
        (multiSyncSigForgerAt S (m + 1) rounds cap msgCap C
          (multiSyncSigWindowEnv (m + 1) Z replyCap) draw ((d :: tl).getD idx.val d) κ pk)) sO
    let fb := ProbOracleComp.runWith oracle pad sO
    refine (congrArg (PMF.bind _) (funext fun j : Fin (dyadicSize (tl.length + 1)) =>
      show _ = if h : j.val < tl.length + 1 then f ⟨j.val, h⟩ else fb by
        by_cases h : j.val < tl.length + 1
        · simpa only [List.length_cons, List.headD_cons, h, ↓reduceIte, ↓reduceDIte, f] using
            runWith_multiWordForgerAt_eq S rounds cap msgCap C Z draw hsigB replyCap
              ((d :: tl).getD j.val d) κ pk oracle sO
        · simp only [List.length_cons, h, ↓reduceIte, ↓reduceDIte, fb, pad])).trans
      ((uniformOfFintype_bind_dite_eq_bind_uniform (lt_dyadicSize _).le f fb).trans
        (congrArg (PMF.bind _) (funext fun j : Fin (dyadicSize (tl.length + 1)) => by
          by_cases h : j.val < tl.length + 1
          · simp only [List.length_cons, h, ↓reduceIte, f, multiSyncSigForger, hhs,
              ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_unifFin,
              PMF.bind_map, Function.comp_def]
          · simp only [List.length_cons, h, ↓reduceIte, fb, pad])))

end Cslib.Crypto.Protocols.UC

end
