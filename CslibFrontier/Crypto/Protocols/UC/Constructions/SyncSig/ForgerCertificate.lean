/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.StateCodec
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FinFnLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# EUF-CMA forger reduction machine and strict oracle-PPT certificate for `syncSigProtocol`

Defines the forgery detector `findSyncSigForgery`, the latching multi-user EUF-CMA reduction
machine `syncSigForgeMachine`, the uniform-target forger `syncSigForger`, the reply-windowing
environment wrapper `syncSigWindowEnv`, and the dyadic-sampled, reply-cut wrapper
`syncSigCutForger`, together with batch-verification lemmas and the uniform strict oracle-PPT
certificate `isOraclePPT_syncSigCutForger` (`#1212`).

## Scope and reuse

* Reuses the potential-padded encoding `encSyncSigPadded`, additive growth bounds, and
  polynomial-time transition lemmas from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/StateCodec.lean`.
* `syncSigCutForger` is marked `noncomputable` solely because `ProbComp.sampleDyadicIndex` is
  `noncomputable`; `isOraclePPT_syncSigCutForger` certifies a uniform strict oracle-PPT
  multi-tape Turing machine realizing its exact distribution.
* As in `StateCodec.lean` and `Certificates.lean`, `n ≥ 1` and `rounds : ℕ` are fixed constants,
  and the potential-padding factor is exponential in `n * rounds` (constant in `κ` and message or
  query lengths). No security or `EmulatesOn` claim is proved here; those live in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Realize.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigForgery`,
  `Cslib.Crypto.Protocols.UC.verifiedInjectedEntries`,
  `Cslib.Crypto.Protocols.UC.findSyncSigForgery`: deterministic honest-signer forgery extractor.
* `Cslib.Crypto.Protocols.UC.syncSigExecDefault`,
  `Cslib.Crypto.Protocols.UC.SyncSigForgeState`,
  `Cslib.Crypto.Protocols.UC.syncSigForgeLive`,
  `Cslib.Crypto.Protocols.UC.syncSigForgeMachine`: latching reduction machine embedding the
  external EUF-CMA signing oracle at a designated target party.
* `Cslib.Crypto.Protocols.UC.honestSignersList`,
  `Cslib.Crypto.Protocols.UC.syncSigForgerAt`,
  `Cslib.Crypto.Protocols.UC.syncSigForger`,
  `Cslib.Crypto.Protocols.UC.syncSigWindowEnv`,
  `Cslib.Crypto.Protocols.UC.syncSigCutForger`: per-target, uniform-target, and dyadic-sampled
  reply-cut EUF-CMA forgers.
* `Cslib.Crypto.Protocols.UC.encSyncSigForgery`,
  `Cslib.Crypto.Protocols.UC.encSyncSigForgeRaw`,
  `Cslib.Crypto.Protocols.UC.encSyncSigForgePadded`: framed and potential-padded encodings of
  `SyncSigForgery` and `SyncSigForgeState` (reused by the multi-session forger certificate).
* `Cslib.Crypto.Protocols.UC.syncSigCutTargetSign`,
  `Cslib.Crypto.Protocols.UC.syncSigForgeCutStep`: reply-truncated signing-oracle call and
  single-activation forger step (reused by the multi-session forger certificate).
* `Cslib.Crypto.Protocols.UC.signStep`: single-query PMF step of
  `WordSignatureScheme.signingOracle`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_honestSignersList`,
  `Cslib.Crypto.Protocols.UC.mem_honestSignersList`,
  `Cslib.Crypto.Protocols.UC.nodup_honestSignersList`: cardinality, membership, and uniqueness of
  `honestSignersList`.
* `Cslib.Crypto.Protocols.UC.extendSignedChain_spec`,
  `Cslib.Crypto.Protocols.UC.assembleSignedBatch_spec`,
  `Cslib.Crypto.Protocols.UC.mem_support_mapM_sign`: correctness of signed-chain extension and
  batch assembly under `WordSignatureScheme.verify`.
* `Cslib.Crypto.Protocols.UC.findSyncSigForgery_eq_none`,
  `Cslib.Crypto.Protocols.UC.findSyncSigForgery_eq_some`: soundness of the forgery detector.
* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_syncSigForgeCutStep_party`,
  `Cslib.Crypto.Protocols.UC.isOraclePPTOn_syncSigForgeCutStep_net`,
  `Cslib.Crypto.Protocols.UC.length_syncSigForgeCutStep_le`,
  `Cslib.Crypto.Protocols.UC.simulate_syncSigForgeMachine_handle`: unpadded single-activation
  oracle-PPT, padded-state growth, and oracle-truncation commutation lemmas for
  `syncSigForgeCutStep` (reused by the multi-session forger certificate).
* `Cslib.Crypto.Protocols.UC.isOraclePPT_syncSigCutForger`: uniform strict oracle-PPT
  certificate for `syncSigCutForger`.
* `Cslib.Crypto.Protocols.UC.eval_eufCmaGame_eq`: unfolding `WordSignatureScheme.eufCmaGame`
  into `ProbOracleComp.runWith` against `signStep`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signature realization context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: UC polynomial-time
  context (the word-model forger machine here is original library infrastructure).
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA game context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Forgery detector and explicit EUF-CMA forger -/

/-- A candidate forgery extracted from a verified adversary-injected chain: an honest signer
`signer` together with an unsigned message `msg` and verifying signature `sig`. -/
structure SyncSigForgery (n : ℕ) : Type where
  /-- Honest party whose public key verified `(msg, sig)`. -/
  signer : Fin n
  /-- Message not previously signed by `signer`. -/
  msg : List Bool
  /-- Signature verifying `msg` under `signer`'s registered public key. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- All `(signer, msg, sig)` triples occurring in verified injected chains at round `curR`. -/
@[expose] def verifiedInjectedEntries {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (curR : ℕ)
    (injected : Fin n → Finset (SyncSignedChain n)) : List (SyncSigForgery n) :=
  (List.finRange n).flatMap fun j =>
    (sortedFinsetList (encSyncSignedChain n) (injected j)).flatMap fun sc =>
      if sc.verify S sender pks curR = true then
        sc.entries.map fun e => ⟨e.signer, sc.msg, e.sig⟩
      else []

/-- Find the first honest-signer forgery among all verified injected chains at round `curR`. -/
@[expose] def findSyncSigForgery {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (C : Finset (Fin n)) (pks : Fin n → Option (List Bool)) (curR : ℕ)
    (signed : Fin n → Finset (List Bool))
    (injected : Fin n → Finset (SyncSignedChain n)) : Option (SyncSigForgery n) :=
  (verifiedInjectedEntries S sender pks curR injected).find? fun fg =>
    decide (fg.signer ∉ C) && !decide (fg.msg ∈ signed fg.signer)

/-- Default reply returned by `syncSigForgeMachine` once a forgery has been latched. -/
@[expose] def syncSigExecDefault {n : ℕ} :
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) → SyncSigExecSpec n q
  | .inl _ => none
  | .inr _ => .inl none

/-- State of the latching EUF-CMA reduction machine `syncSigForgeMachine`. -/
structure SyncSigForgeState (n : ℕ) : Type where
  /-- Key pairs for all parties (`target`'s `pk` is the challenge key; its `sk` is unused). -/
  keys : Fin n → SyncSigKeyPair
  /-- Simulated `fSyncNet` state. -/
  net : SyncNetState n (SyncSignedChain n)
  /-- Messages signed so far by each honest party. -/
  signed : Fin n → Finset (List Bool) := fun _ => ∅
  /-- First honest-signer forgery detected at a successful `advanceRound`, if any. -/
  latch : Option (SyncSigForgery n) := none

/-- Single live (unlatched) activation of `syncSigForgeMachine`, parameterized by the signing
procedure `targetSign` used for `target`. -/
@[expose] def syncSigForgeLive {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n)
    (targetSign : List Bool → FunctionOracleComp Unit (List Bool))
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) (s : SyncSigForgeState n) :
    FunctionOracleComp Unit (SyncSigExecSpec n q × SyncSigForgeState n) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then pure (none, s)
    else match x with
      | .readInbox =>
        let prev := if s.net.currentRound = 0 then ∅ else s.net.prevInbox i
        let out := (verifiedInbox S sender s.net.pks s.net.currentRound prev).image
          SyncSignedChain.toChain
        pure (some (.inbox s.net.currentRound out), s)
      | .sendRound r chains =>
        if r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false then do
          let prev := if s.net.currentRound = 0 then ∅ else s.net.prevInbox i
          let signFn : List Bool → FunctionOracleComp Unit (List Bool) :=
            if i = target then targetSign
            else fun msg => ProbOracleComp.sample (S.sign (s.keys i).sk msg)
          let pkts ← signRoundBatchM S sender i signFn s.net.currentRound s.net.pks prev chains
          let vc := validSendChains S sender i s.net.currentRound s.net.pks prev chains
          let net₁ := s.net.registerKey i (s.keys i).pk
          let net₂ := (net₁.onInput rounds i (.sendRound r pkts)).2
          let signed' := Function.update s.signed i (vc.image SyncSigChain.msg ∪ s.signed i)
          return (some .ack, { s with net := net₂, signed := signed' })
        else pure (some .ack, s)
  | .inr (.inl _) => pure (.inl none, s)
  | .inr (.inr (.inl (.publishKey i))) =>
    if i ∈ C then pure (.inr (.inl .ack), s)
    else pure (.inr (.inl .ack), { s with net := s.net.registerKey i (s.keys i).pk })
  | .inr (.inr (.inr subQ)) =>
    let res := routedPure C (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds)
      subQ s.net
    let latch' :=
      match subQ with
      | .inr .advanceRound =>
        if s.net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.net.corrupt → s.net.ready i = true then
          findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed s.net.injected
        else none
      | _ => none
    pure (.inr (.inr res.1), { s with net := res.2, latch := latch' })

/-- Latching reduction machine embedding the external EUF-CMA signing oracle at `target`. Once a
forgery is recorded in `latch`, every subsequent activation returns `syncSigExecDefault` without
modifying state or calling the signing oracle. -/
@[expose] def syncSigForgeMachine (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) :
    Machine (fun _ : Unit × List Bool => List Bool) (SyncSigExecSpec n) where
  State := SyncSigForgeState n
  init := pure { keys := fun _ => ⟨[], []⟩, net := { corrupt := C } }
  handle q := fun s =>
    if s.latch.isSome then pure (syncSigExecDefault q, s)
    else syncSigForgeLive S sender rounds C target
      (fun msg => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg))
      q s

/-- Canonical ascending list of honest parties `i ∉ C`. -/
@[expose] def honestSignersList {n : ℕ} (C : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∉ C)

/-- Per-target EUF-CMA forger embedding the challenge key `pk` at honest party `target`. -/
@[expose] def syncSigForgerAt (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (target : Fin n) : Forger := fun κ pk => do
  let z ← ProbOracleComp.sample (draw κ)
  let keys ← ProbOracleComp.sample (sampleHonestKeys S n κ C)
  let initSt : SyncSigForgeState n :=
    { keys := Function.update keys target ⟨pk, []⟩, net := { corrupt := C } }
  let out ← (syncSigForgeMachine S n sender rounds C target).runFrom (Z κ z) initSt
  return match out.2.latch with
    | some fg => if fg.signer = target then (fg.msg, fg.sig) else ([], [])
    | none => ([], [])

/-- Explicit multi-user EUF-CMA forger: guesses an honest signer `target ∈ honestSignersList C`
uniformly via `ProbComp.unifFin` (returning `([], [])` when every party is corrupted) and invokes
`syncSigForgerAt`. Its strict oracle-PPT dyadic-sampled, reply-cut wrapper `syncSigCutForger` is
defined and certified below. -/
@[expose] def syncSigForger (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) : Forger := fun κ pk =>
  let hs := honestSignersList C
  if hs.length = 0 then pure ([], [])
  else do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin (hs.length - 1))
    syncSigForgerAt S n sender rounds C Z draw (hs.getD idx.val sender) κ pk

/-- Single-query PMF transition of `WordSignatureScheme.signingOracle`. -/
noncomputable abbrev signStep (S : WordSignatureScheme) (sk : List Bool)
    (req : Unit × List Bool) : StateT (List (List Bool)) PMF (List Bool) :=
  fun queried => (S.signingOracle sk req queried).eval

/-- Evaluating `S.eufCmaGame adv κ` unfolds to sampling a key pair and running `adv κ kp.1` against
`signStep S kp.2` from an empty query log. -/
theorem eval_eufCmaGame_eq (S : WordSignatureScheme) (adv : Forger) (κ : ℕ) :
    (S.eufCmaGame adv κ).eval = (S.keyGen κ).eval.bind fun kp =>
      (ProbOracleComp.runWith (signStep S kp.2) (adv κ kp.1) []).map
        fun ⟨⟨msg, sig⟩, queried⟩ => !queried.contains msg && S.verify kp.1 msg sig := by
  simp only [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  rfl

/-! ### Pure verification, batch-assembly, and forgery-detector lemmas -/

/-- `honestSignersList C` has no duplicates. -/
theorem nodup_honestSignersList {n : ℕ} (C : Finset (Fin n)) :
    (honestSignersList C).Nodup :=
  (List.nodup_finRange n).filter _

/-- `honestSignersList C` has length `n - C.card`. -/
theorem length_honestSignersList {n : ℕ} (C : Finset (Fin n)) :
    (honestSignersList C).length = n - C.card := by
  have hcard : (Finset.univ.filter fun i : Fin n => i ∉ C).card = n - C.card := by
    rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← List.toFinset_card_of_nodup (nodup_honestSignersList C)]
  exact congrArg Finset.card (Finset.ext fun _ => by simp [honestSignersList])

/-- Membership in `honestSignersList C` is `i ∉ C`. -/
@[simp] theorem mem_honestSignersList {n : ℕ} {C : Finset (Fin n)} {i : Fin n} :
    i ∈ honestSignersList C ↔ i ∉ C := by
  simp [honestSignersList]

/-- Extending a valid chain `ch ∈ validSendChains` with a signature verifying under `pks i` yields a
verified signed chain whose `toChain` equals `ch`. -/
theorem extendSignedChain_spec {n : ℕ} {S : WordSignatureScheme} {sender i : Fin n}
    {curR : ℕ} {pks : Fin n → Option (List Bool)} {prevPkts : Finset (SyncSignedChain n)}
    {chains : Finset (SyncSigChain n (List Bool))} {ch : SyncSigChain n (List Bool)}
    {pk sig : List Bool}
    (hch : ch ∈ validSendChains S sender i curR pks prevPkts chains)
    (hpk : pks i = some pk) (hsig : S.verify pk ch.msg sig = true) :
    let sc := extendSignedChain i curR (verifiedInbox S sender pks curR prevPkts) ch sig
    sc.toChain = ch ∧ sc.verify S sender pks curR = true := by
  have hcan := (Finset.mem_filter.mp hch).2
  rcases ch with ⟨msg, signers⟩
  by_cases hr : curR = 0
  · subst hr
    rcases (by simpa [canSendFrom] using hcan : i = sender ∧ signers = [sender]) with ⟨rfl, rfl⟩
    exact ⟨rfl, SyncSignedChain.verify_iff.mpr ⟨rfl, List.nodup_singleton _, rfl, fun e he => by
      simp only [extendSignedChain, ↓reduceIte, List.nil_append, List.mem_singleton] at he
      exact he ▸ ⟨pk, hpk, hsig⟩⟩⟩
  · simp only [canSendFrom, hr, ↓reduceIte, decide_eq_true_eq] at hcan
    obtain ⟨hlast, hnot, hmem⟩ := hcan
    obtain ⟨sc₀, hsc₀, hpick, hto⟩ := pickPrefixChain?_spec (ch := ⟨msg, signers⟩) hmem
    have hsc₀' : sc₀ ∈ prevPkts.filter (fun sc => sc.verify S sender pks (curR - 1) = true) := by
      simpa only [verifiedInbox, hr, ↓reduceIte] using hsc₀
    have hv₀ := SyncSignedChain.verify_iff.mp (Finset.mem_filter.mp hsc₀').2
    have hmsg₀ : sc₀.msg = msg := congrArg SyncSigChain.msg hto
    have hsig₀ : sc₀.entries.map SyncSignedEntry.signer = signers.dropLast :=
      congrArg SyncSigChain.signers hto
    have hne : signers ≠ [] := fun h => by simp [h] at hlast
    have hsplit : signers.dropLast ++ [i] = signers := by
      rw [← Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)]
      exact List.dropLast_append_getLast hne
    have hchain : (extendSignedChain i curR (verifiedInbox S sender pks curR prevPkts)
        ⟨msg, signers⟩ sig).toChain = ⟨msg, signers⟩ := by
      simp only [extendSignedChain, hr, ↓reduceIte, pickPrefixEntries, hpick, Option.elim_some,
        SyncSignedChain.toChain, List.map_append, List.map_singleton, hsig₀, hsplit]
    have hlen : signers.dropLast.length = curR - 1 + 1 := by
      simpa [SyncSignedChain.toChain, hsig₀] using hv₀.2.2.1
    refine ⟨hchain, SyncSignedChain.verify_iff.mpr ?_⟩
    rw [hchain]
    refine ⟨?_, ?_, ?_, fun e he => ?_⟩
    · rw [← hsplit, List.head?_append_of_ne_nil _ fun h => by simp [h] at hlen, ← hsig₀]
      exact hv₀.1
    · rw [← hsplit, List.nodup_append]
      exact ⟨hsig₀ ▸ hv₀.2.1, List.nodup_singleton i, fun a ha b hb hab =>
        hnot (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
    · rw [← hsplit, List.length_append, List.length_singleton, hlen]
      omega
    · simp only [extendSignedChain, hr, ↓reduceIte, pickPrefixEntries, hpick, Option.elim_some,
        List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · simpa only [extendSignedChain, hmsg₀] using hv₀.2.2.2 e he
      · exact ⟨pk, hpk, hsig⟩

/-- Assembling `validSendList` with a matching-length list of valid signatures yields a set of
verified chains (under any `pks'` agreeing with `pks` for `0 < curR` and satisfying
`pks' i = some pk`) whose `toChain` image is exactly `validSendChains`. -/
theorem assembleSignedBatch_spec {n : ℕ} {S : WordSignatureScheme} {sender i : Fin n}
    {curR : ℕ} {pks pks' : Fin n → Option (List Bool)} {prevPkts : Finset (SyncSignedChain n)}
    {chains : Finset (SyncSigChain n (List Bool))} {sigs : List (List Bool)} {pk : List Bool}
    (hpks_pos : 0 < curR → pks' = pks) (hpk : pks' i = some pk)
    (hlen : sigs.length = (validSendList S sender i curR pks prevPkts chains).length)
    (hsigs : ∀ p ∈ (validSendList S sender i curR pks prevPkts chains).zip sigs,
      S.verify pk p.1.msg p.2 = true) :
    let out := assembleSignedBatch i curR (verifiedInbox S sender pks curR prevPkts)
      (validSendList S sender i curR pks prevPkts chains) sigs
    out.image SyncSignedChain.toChain = validSendChains S sender i curR pks prevPkts chains ∧
      ∀ sc ∈ out, sc.verify S sender pks' curR = true := by
  have hvp : verifiedInbox S sender pks curR prevPkts =
      verifiedInbox S sender pks' curR prevPkts := by
    by_cases hr : curR = 0
    · simp [hr]
    · rw [hpks_pos (Nat.pos_of_ne_zero hr)]
  have hvc : validSendChains S sender i curR pks prevPkts chains =
      validSendChains S sender i curR pks' prevPkts chains := by simp only [validSendChains, hvp]
  set items := validSendList S sender i curR pks prevPkts chains
  have hstep : ∀ p ∈ items.zip sigs,
      (extendSignedChain i curR (verifiedInbox S sender pks curR prevPkts) p.1 p.2).toChain = p.1 ∧
      (extendSignedChain i curR (verifiedInbox S sender pks curR prevPkts) p.1 p.2).verify
        S sender pks' curR = true := fun p hp => by
    have hm : p.1 ∈ validSendChains S sender i curR pks' prevPkts chains :=
      hvc ▸ (mem_sortedFinsetList _ _ _).mp (List.of_mem_zip hp).1
    rw [hvp]
    exact extendSignedChain_spec hm hpk (hsigs p hp)
  refine ⟨Finset.ext fun ch => ?_, fun sc hsc => ?_⟩
  · simp only [assembleSignedBatch, Finset.mem_image, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ => by
      rw [← h, (hstep p hp).1]
      exact (mem_sortedFinsetList _ _ _).mp (List.of_mem_zip hp).1, fun hch => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (l := items) ((mem_sortedFinsetList _ _ _).mpr hch)
    have hkz : k < (items.zip sigs).length := by simp [hk, hlen]
    have hzp : (items[k], sigs[k]) ∈ items.zip sigs := by
      simpa only [List.getElem_zip] using List.getElem_mem hkz
    exact ⟨_, ⟨(items[k], sigs[k]), hzp, rfl⟩, (hstep _ hzp).1⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hsc)
    exact (hstep p hp).2

/-- Every supported output of `msgs.mapM (S.sign sk)` has the same length as `msgs` and verifies
componentwise under `pk` for any supported key pair `(pk, sk)`. -/
theorem mem_support_mapM_sign {S : WordSignatureScheme} {κ : ℕ} {pk sk : List Bool}
    (hk : (pk, sk) ∈ (S.keyGen κ).eval.support) (msgs : List (List Bool))
    {sigs : List (List Bool)} (hs : sigs ∈ (msgs.mapM (S.sign sk)).eval.support) :
    sigs.length = msgs.length ∧ ∀ p ∈ msgs.zip sigs, S.verify pk p.1 p.2 = true := by
  have hall := (ProbComp.mem_support_mapM_iff (S.sign sk) msgs sigs).mp hs
  refine ⟨hall.length_eq.symm, fun p hp => ?_⟩
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hp
  have hki : k < msgs.length := lt_of_lt_of_le (by simpa using hk') (Nat.min_le_left _ _)
  have hks : k < sigs.length := lt_of_lt_of_le (by simpa using hk') (Nat.min_le_right _ _)
  rw [List.getElem_zip]
  have hrel := (List.forall₂_iff_get.mp hall).2 k hki hks
  simp only [List.get_eq_getElem] at hrel
  exact S.verify_sign κ pk sk hk msgs[k] sigs[k] hrel

/-- When `findSyncSigForgery` returns `none`, every verified injected chain satisfies ideal-PKI
`SyncSigChain.isValid`. -/
theorem findSyncSigForgery_eq_none {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {C : Finset (Fin n)} {pks : Fin n → Option (List Bool)} {curR : ℕ}
    {signed : Fin n → Finset (List Bool)} {injected : Fin n → Finset (SyncSignedChain n)}
    (hnone : findSyncSigForgery S sender C pks curR signed injected = none)
    {j : Fin n} {sc : SyncSignedChain n} (hsc : sc ∈ injected j)
    (hv : sc.verify S sender pks curR = true) :
    sc.toChain.isValid sender C signed curR = true := by
  obtain ⟨hhead, hnodup, hlen, _⟩ := SyncSignedChain.verify_iff.mp hv
  refine SyncSigChain.isValid_iff.mpr ⟨hhead, hnodup, hlen, fun p hp => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have hmem : (⟨e.signer, sc.msg, e.sig⟩ : SyncSigForgery n) ∈
      verifiedInjectedEntries S sender pks curR injected := by
    simp only [verifiedInjectedEntries, List.mem_flatMap, List.mem_finRange, true_and,
      mem_sortedFinsetList]
    exact ⟨j, sc, hsc, (ite_eq_left hv).symm ▸ List.mem_map_of_mem he⟩
  have hpred := List.find?_eq_none.mp hnone _ hmem
  by_cases hpC : e.signer ∈ C
  · exact Or.inl hpC
  · right
    by_contra hns
    have hns' : sc.msg ∉ signed e.signer := hns
    exact hpred (by simp [hpC, hns'])

/-- When `findSyncSigForgery` returns `some fg`, `fg` names an honest signer, an unsigned message,
a signature verifying under `pks fg.signer`, and originates from an injected chain. -/
theorem findSyncSigForgery_eq_some {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {C : Finset (Fin n)} {pks : Fin n → Option (List Bool)} {curR : ℕ}
    {signed : Fin n → Finset (List Bool)} {injected : Fin n → Finset (SyncSignedChain n)}
    {fg : SyncSigForgery n}
    (hsome : findSyncSigForgery S sender C pks curR signed injected = some fg) :
    fg.signer ∉ C ∧ fg.msg ∉ signed fg.signer ∧
      (∃ pk, pks fg.signer = some pk ∧ S.verify pk fg.msg fg.sig = true) ∧
      ∃ j, ∃ sc ∈ injected j, ∃ e ∈ sc.entries, fg = ⟨e.signer, sc.msg, e.sig⟩ := by
  have hpred := List.find?_some hsome
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hpred
  have hmem := List.mem_of_find?_eq_some hsome
  simp only [verifiedInjectedEntries, List.mem_flatMap, List.mem_finRange, true_and,
    mem_sortedFinsetList] at hmem
  obtain ⟨j, sc, hsc, hscmem⟩ := hmem
  split_ifs at hscmem with hv
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hscmem
    exact ⟨hpred.1, hpred.2, (SyncSignedChain.verify_iff.mp hv).2.2.2 e he, j, sc, hsc, e, he, rfl⟩
  · cases hscmem

/-! ### Forger-only codecs and polytime accessors -/

private abbrev ForgeEnv (n : ℕ) :=
  Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
    (SyncSigRealQ n) (SyncSigRealR n)
private abbrev encSignedMap (n : ℕ) : (Fin n → Finset (List Bool)) ↪ List Bool :=
  encFinFn n (encSortedFinset encBits)
private abbrev execIface (n : ℕ) [NeZero n] : WordInterface (SyncSigExecSpec n) :=
  WordInterface.exec (syncSigPartyPort n) (syncSigRealNetPort n)

/-- Framed binary encoding of `SyncSigForgery (m + 1)`. -/
enc_structure encSyncSigForgery (m : ℕ) : SyncSigForgery (m + 1) where
  signer : (encFinEnum (Fin (m + 1))),
  msg : encBits,
  sig : encBits

/-- Unpadded framed binary encoding of `SyncSigForgeState (m + 1)`. -/
enc_structure encSyncSigForgeRaw (m : ℕ) : SyncSigForgeState (m + 1) where
  keys : (encSyncSigKeys (m + 1)),
  net : (encSyncNetState m),
  signed : (encFinFn (m + 1) (encSortedFinset encBits)),
  latch : (encSilentOption (encSyncSigForgery m))

/-- Potential-padded binary encoding of `SyncSigForgeState (m + 1)` at signing-length monomial
parameters `(cS, dS)`. -/
abbrev encSyncSigForgePadded (m rounds cS dS : ℕ) : SyncSigForgeState (m + 1) ↪ List Bool :=
  encSyncSigPadded (encSyncSigForgeRaw m) SyncSigForgeState.keys SyncSigForgeState.net rounds cS dS

private abbrev encForgery (m : ℕ) := encSyncSigForgery m
private abbrev encForgeRaw (m : ℕ) := encSyncSigForgeRaw m
private abbrev encForgePadded (m rounds cS dS : ℕ) := encSyncSigForgePadded m rounds cS dS

private theorem length_encForgeRaw {m : ℕ} (s : SyncSigForgeState (m + 1)) :
    (encForgeRaw m s).length =
      2 * (encSyncSigKeys (m + 1) s.keys).length + 2 * (encSyncNetState m s.net).length +
      2 * (encSignedMap (m + 1) s.signed).length +
      (encSilentOption (encForgery m) s.latch).length + 3 := by
  enc_len [encForgeRaw, encForgery, encSyncSigForgeRaw_apply, encSyncSigForgeRawFields,
    encSyncSigKeys, encSignedMap]

private theorem length_encForgery {m : ℕ} (fg : SyncSigForgery (m + 1)) :
    (encForgery m fg).length = 2 * fg.signer.val + 2 * fg.msg.length + fg.sig.length + 2 := by
  rw [encForgery, encSyncSigForgery_apply, encSyncSigForgeryFields, length_encProd, length_encProd,
    encFinEnum_fin_apply, encUnary_apply, List.length_replicate, encBits_apply, encBits_apply]
  dsimp only
  omega

@[local fun_prop] private theorem cpt_forge_keys_apply {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → SyncSigForgeState (m + 1)} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encForgeRaw m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).keys (i x)) eg encSyncSigKeyPair :=
  .finFn_apply' (by realize_ppt) hi

@[local fun_prop] private theorem cpt_forge_signed_apply {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → SyncSigForgeState (m + 1)} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encForgeRaw m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).signed (i x)) eg (encSortedFinset encBits) :=
  .finFn_apply' (by realize_ppt) hi

/-! ### Dyadic-sampled, reply-cut EUF-CMA forger -/

/-- Library construction (no cited definition): environment wrapper windowing every reply of the
routed `syncSigProtocol` interface to `cap ⟨κ, 0, z⟩` bits through
`WordInterface.exec (syncSigPartyPort n) (syncSigRealNetPort n)`. -/
@[expose] def syncSigWindowEnv (n : ℕ) [NeZero n]
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (cap : EnvParam → ℕ) :
    Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n) :=
  fun κ z =>
    let iE := WordInterface.exec (syncSigPartyPort n) (syncSigRealNetPort n)
    ProbOracleComp.simulate
      (fun q => (fun r => iE.decodeReply q ((iE.reply q r).take (cap ⟨κ, 0, z⟩))) <$>
        ProbOracleComp.query q)
      (Z κ z)

/-- Library construction (no cited definition): dyadic-sampled, reply-cut wrapper invoking
`syncSigForger` on active indices `guess < (honestSignersList C).length` (with signing-oracle
replies truncated to `sigBound κ msg.length` bits and environment replies windowed to
`cap ⟨κ, 0, z⟩` bits), and querying `[]` (reading `0` reply bits) before returning `([], [])` on
padding indices so `WordSignatureScheme.eufCmaGame` unconditionally rejects. Marked
`noncomputable` only via `ProbComp.sampleDyadicIndex`; certified strict oracle PPT by
`isOraclePPT_syncSigCutForger`. -/
@[expose] noncomputable def syncSigCutForger (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (cap : EnvParam → ℕ) : Forger :=
  fun κ pk => do
    let hs := honestSignersList C
    let guess ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex hs.length)
    if guess < hs.length then
      ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          List.take (sigBound κ req.2.length) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req)
        (syncSigForger S n sender rounds C (syncSigWindowEnv n Z cap) draw κ pk)
    else do
      let _ ← List.take 0 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
      return ([], [])

/-! ### Internal word-level reduction machine and strict oracle-PPT certificate -/

private abbrev FState (m : ℕ) := SyncSigForgeState (m + 1)
private abbrev FExecQ (m : ℕ) :=
  (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigRealQ (m + 1)
private abbrev FSubQ (m : ℕ) :=
  RoutedNetQ (m + 1) (SyncNetIn (SyncSignedChain (m + 1)))
    (SyncNetBackQ (m + 1) (SyncSignedChain (m + 1)))
private abbrev FChainSet (m : ℕ) := Finset (SyncSigChain (m + 1) (List Bool))
private abbrev FSChainSet (m : ℕ) := Finset (SyncSignedChain (m + 1))
private abbrev SigBoundPPT (sb : ℕ → ℕ → ℕ) :=
  ComputableInPolyTime (fun p : ℕ × ℕ => sb p.1 p.2) (encProd encUnary encUnary) encUnary
private abbrev SignLenOk (S : WordSignatureScheme) (cS dS : ℕ) :=
  ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
    sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS
private abbrev SigBoundLe (sb : ℕ → ℕ → ℕ) (cB dB : ℕ) :=
  ∀ κ L, sb κ L ≤ cB * (2 * κ + L + 2) ^ dB

private structure ForgeCaller (m : ℕ) where
  secParam : ℕ
  aux : List Bool
  keys : Fin (m + 1) → SyncSigKeyPair
private enc_structure encForgeCaller (m : ℕ) : ForgeCaller m where
  secParam : encUnary, aux : encBits, keys : (encSyncSigKeys (m + 1))

private structure ForgePartyCtx (m : ℕ) where
  secParam : ℕ
  st : FState m
  party : Fin (m + 1)
private enc_structure encForgePartyCtx (m : ℕ) : ForgePartyCtx m where
  secParam : encUnary, st : (encForgeRaw m), party : (encFinEnum (Fin (m + 1)))

private structure ForgeSendCtx (m : ℕ) where
  ctx : ForgePartyCtx m
  round : ℕ
  chains : FChainSet m
private enc_structure encForgeSendCtx (m : ℕ) : ForgeSendCtx m where
  ctx : (encForgePartyCtx m), round : encNat, chains : (encChainSet (m + 1))

private def forgePrev {m : ℕ} (s : FState m) (i : Fin (m + 1)) : FSChainSet m :=
  if s.net.currentRound = 0 then ∅ else s.net.prevInbox i

@[local fun_prop] private theorem cpt_forgePrev {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → FState m} {i : γ → Fin (m + 1)} (hs : ComputableInPolyTime s eg (encForgeRaw m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => forgePrev (s x) (i x)) eg (encSignedChainSet (m + 1)) := by
  realize_ppt [forgePrev]

/-- External signing-oracle query on `msg` with its reply truncated to `sigBound κ msg.length`
bits. -/
@[expose] def syncSigCutTargetSign (sigBound : ℕ → ℕ → ℕ) (κ : ℕ) (msg : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take (sigBound κ msg.length) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg)

/-- Single activation of `syncSigForgeMachine` with `target`'s signing-oracle replies truncated by
`syncSigCutTargetSign sigBound κ`. -/
@[expose] def syncSigForgeCutStep {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (sigBound : ℕ → ℕ → ℕ) (κ : ℕ)
    (q : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigRealQ (m + 1))
    (s : SyncSigForgeState (m + 1)) :
    FunctionOracleComp Unit (SyncSigExecSpec (m + 1) q × SyncSigForgeState (m + 1)) :=
  if s.latch.isSome then pure (syncSigExecDefault q, s)
  else syncSigForgeLive S sender rounds C target (syncSigCutTargetSign sigBound κ) q s

private abbrev cutTargetSign := syncSigCutTargetSign
private abbrev forgeCutStep {m : ℕ} := @syncSigForgeCutStep m

private def forgeWordHandler {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1)) (rounds : ℕ)
    (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (sigBound : ℕ → ℕ → ℕ)
    (c : ForgeCaller m) (req : (execIface (m + 1)).Channel × List Bool) (s : FState m) :
    FunctionOracleComp Unit (List Bool × FState m) :=
  let q := (execIface (m + 1)).decodeQuery req.1 req.2
  (fun r => ((execIface (m + 1)).reply q r.1, r.2)) <$>
    forgeCutStep S sender rounds C target sigBound c.secParam q s

private def forgePubPure {m : ℕ} (C : Finset (Fin (m + 1))) (s : FState m)
    (q : SyncSigNetQ (m + 1)) : SyncSigRealR (m + 1) × FState m :=
  let i := syncSigNetQEquiv (m + 1) q
  if i ∈ C then (.inr (.inl .ack), s)
  else (.inr (.inl .ack), { s with net := s.net.registerKey i (s.keys i).pk })

private def forgeSubPure {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1)) (rounds : ℕ)
    (C : Finset (Fin (m + 1))) (s : FState m) (q : FSubQ m) : SyncSigRealR (m + 1) × FState m :=
  let res := routedPure C (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds) q s.net
  let latch' :=
    if q = .inr .advanceRound ∧ s.net.currentRound < rounds ∧
        ∀ i : Fin (m + 1), i ∉ s.net.corrupt → s.net.ready i = true then
      findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed s.net.injected
    else none
  (.inr (.inr res.1), { s with net := res.2, latch := latch' })

private def forgeNetPure {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1)) (rounds : ℕ)
    (C : Finset (Fin (m + 1))) (s : FState m) (q : SyncSigRealQ (m + 1)) :
    SyncSigRealR (m + 1) × FState m :=
  if s.latch.isSome then (.inl none, s)
  else q.elim (fun _ => (.inl none, s))
    (Sum.elim (forgePubPure C s) (forgeSubPure S sender rounds C s))

private def forgePadQuery : FunctionOracleComp Unit (List Bool × List Bool) := do
  let _ ← List.take 0 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
  return ([], [])

private theorem cpt_verifiedInjectedEntries {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) :
    ComputableInPolyTime
      (fun s : SyncSigForgeState (m + 1) =>
        verifiedInjectedEntries S sender s.net.pks s.net.currentRound s.net.injected)
      (encForgeRaw m) (encList (encForgery m)) :=
  ComputableInPolyTime.flatMapConst (List.finRange (m + 1)) fun j _ => by
    have hinj : ComputableInPolyTime
        (fun s : SyncSigForgeState (m + 1) =>
          sortedFinsetList (encSyncSignedChain (m + 1)) (s.net.injected j))
        (encForgeRaw m) (encList (encSyncSignedChain (m + 1))) :=
      ((ComputableInPolyTime.finFn_apply (encSignedChainSet (m + 1)) j).comp
        (by realize_ppt : ComputableInPolyTime (fun s => s.net.injected)
          (encForgeRaw m) _)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.flatMapWithInput hinj <|
      ComputableInPolyTime.ite_decide (by realize_ppt)
        (ComputableInPolyTime.mapWithInput (by realize_ppt) (by realize_ppt)) (.const [])

private theorem cpt_findForgery {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (C : Finset (Fin (m + 1))) :
    ComputableInPolyTime
      (fun s : SyncSigForgeState (m + 1) =>
        findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed s.net.injected)
      (encForgeRaw m) (encSilentOption (encForgery m)) := by
  refine ComputableInPolyTime.findWithInput (cpt_verifiedInjectedEntries S sender) ?_
  have _ := computable_sortedFinset_mem (encIn := encProd (encForgeRaw m) (encForgery m))
    (a := fun z : _ × SyncSigForgery (m + 1) => z.2.signer) (by realize_ppt) (.const C)
  realize_ppt

private theorem cpt_forge_pad_unpad (m rounds cS dS : ℕ) :
    ComputableInPolyTime (fun s : FState m => s) (encForgeRaw m) (encForgePadded m rounds cS dS) ∧
      ComputableInPolyTime (fun s : FState m => s) (encForgePadded m rounds cS dS)
        (encForgeRaw m) :=
  computable_syncSigPadded_pad_unpad (encForgeRaw m) SyncSigForgeState.keys SyncSigForgeState.net
    rounds cS dS (by realize_ppt) (by realize_ppt)

private theorem cpt_forge_readInbox {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (C : Finset (Fin (m + 1))) :
    ComputableInPolyTime (fun c : ForgePartyCtx m =>
        if c.party ∈ C then (none, c.st)
        else (some (SyncSigOut.inbox c.st.net.currentRound
          ((verifiedInbox S sender c.st.net.pks c.st.net.currentRound
            (forgePrev c.st c.party)).image SyncSignedChain.toChain)), c.st))
      (encForgePartyCtx m) (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m)) := by
  have _ : ComputableInPolyTime (syncSigOutEquiv (m + 1)).symm
      (encSilentOption (encProd encNat (encChainSet (m + 1)))) (syncSigInPort (m + 1)).reply :=
    .of_eq fun _ => by simp [syncSigInPort]
  have _ := computable_sortedFinset_mem (encIn := encForgePartyCtx m) (a := ForgePartyCtx.party)
    (by realize_ppt) (.const C)
  have _ := computable_sortedFinset_image (encIn := encForgePartyCtx m) (s := fun c =>
    verifiedInbox S sender c.st.net.pks c.st.net.currentRound (forgePrev c.st c.party))
    (f := fun _ => SyncSignedChain.toChain) (by realize_ppt) (by realize_ppt)
  exact (show ComputableInPolyTime (fun c : ForgePartyCtx m =>
      if c.party ∈ C then (none, c.st) else (some ((syncSigOutEquiv (m + 1)).symm (some
        (c.st.net.currentRound, (verifiedInbox S sender c.st.net.pks c.st.net.currentRound
          (forgePrev c.st c.party)).image SyncSignedChain.toChain))), c.st))
      _ _ by realize_ppt).of_enc_eq fun _ => rfl

private theorem oppt_forge_signBatch {m : ℕ} (S : WordSignatureScheme) (sender target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ} (hsigBound : SigBoundPPT sigBound) :
    IsOraclePPTOn (encForgeSendCtx m) (encSignedChainSet (m + 1)) fun z =>
      signRoundBatchM S sender z.ctx.party
        (if z.ctx.party = target then cutTargetSign sigBound z.ctx.secParam
          else fun msg => ProbOracleComp.sample (S.sign (z.ctx.st.keys z.ctx.party).sk msg))
        z.ctx.st.net.currentRound z.ctx.st.net.pks (forgePrev z.ctx.st z.ctx.party) z.chains := by
  have hitems : ComputableInPolyTime (fun z : ForgeSendCtx m => validSendList S sender z.ctx.party
      z.ctx.st.net.currentRound z.ctx.st.net.pks (forgePrev z.ctx.st z.ctx.party) z.chains)
      (encForgeSendCtx m) (encList (encSyncSigChain (m + 1))) :=
    (show ComputableInPolyTime (fun z : ForgeSendCtx m => validSendChains S sender z.ctx.party
      z.ctx.st.net.currentRound z.ctx.st.net.pks (forgePrev z.ctx.st z.ctx.party) z.chains)
      _ (encChainSet (m + 1)) by realize_ppt).of_enc_eq fun _ => rfl
  have hsign : IsOraclePPTOn (encProd (encForgeSendCtx m) encBits) encBits fun p =>
      if p.1.ctx.party = target then cutTargetSign sigBound p.1.ctx.secParam p.2
      else ProbOracleComp.sample (S.sign (p.1.ctx.st.keys p.1.ctx.party).sk p.2) :=
    IsOraclePPTOn.ite (by realize_ppt) (IsOraclePPTOn.query_take () (.snd _ _) (hsigBound.comp
        (by realize_ppt : ComputableInPolyTime (fun p : ForgeSendCtx m × List Bool =>
          (p.1.ctx.secParam, p.2.length)) _ _)))
      ((S.isPPTOn_sign_comp (by realize_ppt) (.snd _ _)).isOraclePPTOn (Operation := Unit))
  have hmap := (IsOraclePPTOn.mapMWith (item := encBits) (output := encBits)
      (program := fun z msg => if z.ctx.party = target then cutTargetSign sigBound z.ctx.secParam
        msg else ProbOracleComp.sample (S.sign (z.ctx.st.keys z.ctx.party).sk msg))
      (ComputableInPolyTime.mapWithInput hitems (f := fun _ (ch : SyncSigChain (m + 1)
        (List Bool)) => ch.msg) (by realize_ppt)) hsign).map_with
    (f := fun z sigs => assembleSignedBatch z.ctx.party z.ctx.st.net.currentRound
      (verifiedInbox S sender z.ctx.st.net.pks z.ctx.st.net.currentRound
        (forgePrev z.ctx.st z.ctx.party))
      (validSendList S sender z.ctx.party z.ctx.st.net.currentRound z.ctx.st.net.pks
        (forgePrev z.ctx.st z.ctx.party) z.chains) sigs)
    ((computable_assembleSignedBatch (m + 1)).comp' (by
      realize_ppt : ComputableInPolyTime (fun p : ForgeSendCtx m × List (List Bool) =>
        ⟨p.1.ctx.party, p.1.ctx.st.net.currentRound,
          verifiedInbox S sender p.1.ctx.st.net.pks p.1.ctx.st.net.currentRound
            (forgePrev p.1.ctx.st p.1.ctx.party),
          validSendList S sender p.1.ctx.party p.1.ctx.st.net.currentRound p.1.ctx.st.net.pks
            (forgePrev p.1.ctx.st p.1.ctx.party) p.1.chains, p.2⟩)
        (encProd (encForgeSendCtx m) (encList encBits)) _))
  exact hmap.of_eq fun z => by
    dsimp only [signRoundBatchM, validSendList]
    by_cases ht : z.ctx.party = target <;> simp [ht]

private theorem cpt_forge_sendUpdate {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    ComputableInPolyTime (fun w : ForgeSendCtx m × FSChainSet m =>
        let z := w.1
        let s := z.ctx.st
        let i := z.ctx.party
        let vc := validSendChains S sender i s.net.currentRound s.net.pks (forgePrev s i) z.chains
        (some SyncSigOut.ack, { s with
          net := ((s.net.registerKey i (s.keys i).pk).onInput rounds i (.sendRound z.round w.2)).2
          signed := Function.update s.signed i (vc.image SyncSigChain.msg ∪ s.signed i) }))
      (encProd (encForgeSendCtx m) (encSignedChainSet (m + 1)))
      (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m)) := by
  have _ := computable_sortedFinset_image
    (encIn := encProd (encForgeSendCtx m) (encSignedChainSet (m + 1))) (s := fun w =>
      validSendChains S sender w.1.ctx.party w.1.ctx.st.net.currentRound w.1.ctx.st.net.pks
        (forgePrev w.1.ctx.st w.1.ctx.party) w.1.chains)
    (f := fun _ => SyncSigChain.msg) (by realize_ppt) (by realize_ppt)
  have _ := computable_syncNet_sendRound rounds
    (eg := encProd (encForgeSendCtx m) (encSignedChainSet (m + 1)))
    (s := fun w => w.1.ctx.st.net.registerKey w.1.ctx.party (w.1.ctx.st.keys w.1.ctx.party).pk)
    (i := fun w => w.1.ctx.party) (r := fun w => w.1.round) (pkts := Prod.snd)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (.snd _ _)
  realize_ppt

private theorem oppt_forge_send {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : SigBoundPPT sigBound) :
    IsOraclePPTOn (encForgeSendCtx m)
      (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m)) fun z =>
      syncSigForgeLive S sender rounds C target (cutTargetSign sigBound z.ctx.secParam)
        (.inl (z.ctx.party, .sendRound z.round z.chains)) z.ctx.st :=
  IsOraclePPTOn.ite (computable_sortedFinset_mem (encIn := encForgeSendCtx m)
      (a := fun z : ForgeSendCtx m => z.ctx.party) (by realize_ppt) (.const C))
    (by realize_ppt : ComputableInPolyTime (fun z : ForgeSendCtx m => (none, z.ctx.st))
      _ (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m))).isOraclePPTOn <|
    IsOraclePPTOn.ite (by realize_ppt)
      (((oppt_forge_signBatch S sender target hsigBound).map_with
        (cpt_forge_sendUpdate S sender rounds)).of_eq fun _ => by
          dsimp only [forgePrev, syncSigForgeLive]
          rw [← bind_pure_comp])
      (by realize_ppt : ComputableInPolyTime (fun z : ForgeSendCtx m =>
        (some SyncSigOut.ack, z.ctx.st))
        _ (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m))).isOraclePPTOn

private theorem oppt_forge_party {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : SigBoundPPT sigBound) :
    IsOraclePPTOn (encProd (encProd encUnary (encForgeRaw m)) (syncSigPartyPort (m + 1)).query)
      (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m))
      (fun x => forgeCutStep S sender rounds C target sigBound x.1.1 (.inl x.2) x.1.2) := by
  have hinner : IsOraclePPTOn (encProd (encForgePartyCtx m) (syncSigInPort (m + 1)).query)
      (encProd (syncSigPartyPort (m + 1)).reply (encForgeRaw m)) fun z =>
      syncSigForgeLive S sender rounds C target (cutTargetSign sigBound z.1.secParam)
        (.inl (z.1.party, z.2)) z.1.st :=
    IsOraclePPTOn.transport_snd (syncSigInEquiv (m + 1)) (.of_eq fun _ => rfl)
      (IsOraclePPTOn.of_option_snd ((cpt_forge_readInbox S sender C).isOraclePPTOn.of_eq fun _ => by
          dsimp only [syncSigForgeLive, forgePrev]
          split_ifs <;> rfl)
        ((oppt_forge_send S sender rounds C target hsigBound).preprocess (prepare := fun
          z : ForgePartyCtx m × (ℕ × FChainSet m) => ⟨z.1, z.2.1, z.2.2⟩) (by realize_ppt)))
  exact IsOraclePPTOn.ite (by realize_ppt)
    ((ComputableInPolyTime.const none).prod (ComputableInPolyTime.fst _ _).snd').isOraclePPTOn
    (hinner.preprocess (prepare := fun x : (ℕ × FState m) ×
      (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) => (⟨x.1.1, x.1.2, x.2.1⟩, x.2.2))
      (by realize_ppt))

private theorem cpt_forge_pub {m : ℕ} (C : Finset (Fin (m + 1))) :
    ComputableInPolyTime (fun x : FState m × SyncSigNetQ (m + 1) => forgePubPure C x.1 x.2)
      (encProd (encForgeRaw m) (syncSigProtoNetPort (m + 1)).query)
      (encProd (syncSigRealNetPort (m + 1)).reply (encForgeRaw m)) := by
  have hi : ComputableInPolyTime (fun x : FState m × SyncSigNetQ (m + 1) =>
      syncSigNetQEquiv (m + 1) x.2) (encProd (encForgeRaw m) (syncSigProtoNetPort (m + 1)).query)
      (encFinEnum (Fin (m + 1))) :=
    (ComputableInPolyTime.of_eq (f := syncSigNetQEquiv (m + 1))
      (encIn := (syncSigProtoNetPort (m + 1)).query) (encOut := encFinEnum (Fin (m + 1)))
      fun _ => rfl).comp (.snd _ _)
  have _ : ComputableInPolyTime (fun x : FState m × SyncSigNetQ (m + 1) =>
      x.1.keys (syncSigNetQEquiv (m + 1) x.2)) _ encSyncSigKeyPair :=
    .finFn_apply' (by realize_ppt) hi
  exact (ComputableInPolyTime.ite_decide (computable_sortedFinset_mem hi (.const C))
    ((ComputableInPolyTime.const _).prod (.fst _ _))
    ((ComputableInPolyTime.const _).prod (by realize_ppt))).of_enc_eq fun _ => rfl

private theorem cpt_forge_sub {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) :
    ComputableInPolyTime (fun x : FState m × FSubQ m => forgeSubPure S sender rounds C x.1 x.2)
      (encProd (encForgeRaw m) (encSyncNetRoutedQ (m + 1)))
      (encProd (syncSigRealNetPort (m + 1)).reply (encForgeRaw m)) := by
  have hres := (computable_syncNet_routed rounds).comp (g := fun x : FState m × FSubQ m =>
      ((C, x.1.net), x.2))
    (((ComputableInPolyTime.const C).prod (by realize_ppt)).prod (.snd _ _))
  have _ := computable_syncSig_allHonestReady (eg := encForgeRaw m)
    (C := fun s => s.net.corrupt) (rdy := fun s => s.net.ready) (by realize_ppt) (by realize_ppt)
  have _ := cpt_findForgery S sender C
  have _ := hres.fst'
  have _ := hres.snd'
  realize_ppt [forgeSubPure]

private theorem cpt_forge_net {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) :
    ComputableInPolyTime (fun x : FState m × SyncSigRealQ (m + 1) =>
        forgeNetPure S sender rounds C x.1 x.2)
      (encProd (encForgeRaw m) (syncSigRealNetPort (m + 1)).query)
      (encProd (syncSigRealNetPort (m + 1)).reply (encForgeRaw m)) :=
  (ComputableInPolyTime.ite_decide (by
      realize_ppt : ComputableInPolyTime (fun x : FState m × SyncSigRealQ (m + 1) =>
        decide (x.1.latch.isSome = true))
        (encProd (encForgeRaw m) (syncSigRealNetPort (m + 1)).query) encBool)
    ((ComputableInPolyTime.const _).prod (.fst _ _))
    ((ComputableInPolyTime.sumElimSnd (left := fun s _ => (Sum.inl none, s))
      (right := fun s q => Sum.elim (forgePubPure C s) (forgeSubPure S sender rounds C s) q)
      ((ComputableInPolyTime.const (Sum.inl none : SyncSigRealR (m + 1))).prod
        (.fst (encForgeRaw m) (syncSigPartyPort (m + 1)).query))
      (ComputableInPolyTime.sumElimSnd (cpt_forge_pub C) (cpt_forge_sub S sender rounds C))).comp
      (.of_eq fun _ => rfl))).of_enc_eq fun _ => rfl

/-- Single party-port activation of `syncSigForgeCutStep` is uniform strict oracle PPT over the
unpadded `encSyncSigForgeRaw` state encoding whenever `sigBound` is polynomial-time computable in
unary. -/
theorem isOraclePPTOn_syncSigForgeCutStep_party {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encProd (encProd encUnary (encSyncSigForgeRaw m)) (syncSigPartyPort (m + 1)).query)
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigForgeRaw m))
      (fun x => syncSigForgeCutStep S sender rounds C target sigBound x.1.1 (.inl x.2) x.1.2) :=
  oppt_forge_party S sender rounds C target hsigBound

private theorem forgeCutStep_inr_eq {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (sigBound : ℕ → ℕ → ℕ) (κ : ℕ)
    (q : SyncSigRealQ (m + 1)) (s : FState m) :
    (pure (forgeNetPure S sender rounds C s q) :
        FunctionOracleComp Unit (SyncSigRealR (m + 1) × FState m)) =
      syncSigForgeCutStep S sender rounds C target sigBound κ (.inr q) s := by
  dsimp only [syncSigForgeCutStep, syncSigForgeLive, syncSigExecDefault, forgeNetPure,
    forgePubPure, forgeSubPure, Sum.elim]
  by_cases hl : s.latch.isSome = true
  · simp [hl]
  rcases q with _ | ⟨⟨i⟩⟩ | _ | (_ | _ | _ | _) <;>
    simp only [hl, Bool.false_eq_true, ↓reduceIte, syncSigNetQEquiv, Equiv.coe_fn_mk,
      Sum.inr.injEq, reduceCtorEq, false_and, true_and]
  by_cases hi : i ∈ C <;> simp [hi]

/-- Single network-port activation of `syncSigForgeCutStep` is uniform strict oracle PPT over the
unpadded `encSyncSigForgeRaw` state encoding (making no signing-oracle queries, so `sigBound` needs
no computability hypothesis). -/
theorem isOraclePPTOn_syncSigForgeCutStep_net {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (sigBound : ℕ → ℕ → ℕ) (κ : ℕ) :
    IsOraclePPTOn
      (encProd (encSyncSigForgeRaw m) (syncSigRealNetPort (m + 1)).query)
      (encProd (syncSigRealNetPort (m + 1)).reply (encSyncSigForgeRaw m))
      (fun x => syncSigForgeCutStep S sender rounds C target sigBound κ (.inr x.2) x.1) :=
  (cpt_forge_net S sender rounds C).isOraclePPTOn.of_eq fun ⟨s, q⟩ =>
    forgeCutStep_inr_eq S sender rounds C target sigBound κ q s

private theorem forgePadded_of_le {m rounds cS dS δ B : ℕ} {s s' : FState m}
    (hkeys : s'.keys = s.keys)
    (hsteps : syncNetStepsLeft rounds s'.net ≤ syncNetStepsLeft rounds s.net)
    (hraw : (encForgeRaw m s').length ≤ (encForgeRaw m s).length + δ) (hB : 2 * δ ≤ B) :
    (encForgePadded m rounds cS dS s').length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B :=
  (length_encSyncSigPadded_of_le (encForgeRaw m) SyncSigForgeState.keys SyncSigForgeState.net
    hkeys hsteps hraw).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)

private theorem forgePadded_regOwn_le {m rounds cS dS qlen B : ℕ} (s : FState m)
    (i : Fin (m + 1)) (sg' : Fin (m + 1) → Finset (List Bool))
    (hsg : (encSignedMap (m + 1) sg').length ≤ (encSignedMap (m + 1) s.signed).length + 2 * qlen)
    (hB : 8 * qlen + 24 ≤ B) :
    (encForgePadded m rounds cS dS
        { s with net := s.net.registerKey i (s.keys i).pk, signed := sg' }).length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B := by
  by_cases hc : s.net.currentRound = 0 ∧ s.net.pks i = none
  · refine (length_encSyncSigPadded_of_drop (encForgeRaw m) SyncSigForgeState.keys
      SyncSigForgeState.net (s := s)
      (s' := { s with net := s.net.registerKey i (s.keys i).pk, signed := sg' })
      (syncNetStepsLeft_registerKey_lt rounds (s.keys i).pk hc) (δ := 8 * qlen + 24) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)
    have hr := length_syncNet_registerKey_le s.net i (s.keys i).pk
    have hpk := (length_syncSigKey_pk_sk_le s.keys i).1
    dsimp only [syncSigPadBase, syncSigStepFactor]
    rw [length_encForgeRaw, length_encForgeRaw]
    nlinarith
  · simp only [SyncNetState.registerKey, hc, ↓reduceIte]
    refine forgePadded_of_le (s := s) (s' := { s with signed := sg' }) rfl le_rfl (δ := 4 * qlen)
      ?_ (by omega)
    simp only [length_encForgeRaw]
    omega

private theorem forge_signed_growth {m qlen : ℕ} (S : WordSignatureScheme) (sender i : Fin (m + 1))
    (curR : ℕ) (pks : Fin (m + 1) → Option (List Bool)) (prev : FSChainSet m) (chains : FChainSet m)
    (hq : (encChainSet (m + 1) chains).length ≤ qlen) (signed : Fin (m + 1) → Finset (List Bool)) :
    let vc := validSendChains S sender i curR pks prev chains
    (encSignedMap (m + 1)
        (Function.update signed i (vc.image SyncSigChain.msg ∪ signed i))).length ≤
      (encSignedMap (m + 1) signed).length + 2 * qlen := by
  intro vc
  have hvc : (encChainSet (m + 1) vc).length ≤ qlen :=
    (length_encSortedFinset_subset _ (Finset.filter_subset _ _)).trans hq
  have himg := length_encSortedFinset_image_le (encSyncSigChain (m + 1)) encBits
    (f := SyncSigChain.msg) (fun ch => by
      rw [encBits_apply, length_encSyncSigChain]
      omega) vc
  exact length_encFinFn_update_le (encSortedFinset encBits) signed i _ (growth := qlen)
    ((length_encSortedFinset_union_le _ _ _).trans (by
      dsimp only [encChainSet] at hvc
      omega))

private theorem forge_batch_target_le {m cS dS cB dB κ qlen : ℕ} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB) (sender target : Fin (m + 1))
    (s : FState m) (chains : FChainSet m) (hq : (encChainSet (m + 1) chains).length ≤ qlen)
    {pkts : FSChainSet m} (hpkts : pkts ∈ OracleComp.support (signRoundBatchM S sender target
      (cutTargetSign sigBound κ) s.net.currentRound s.net.pks (forgePrev s target) chains)) :
    (encSignedChainSet (m + 1) pkts).length ≤
      (encSyncNetState m s.net).length +
        syncSigBatchExtra (m + 1) cS dS qlen + 4 * qlen * (cB * (2 * κ + qlen + 2) ^ dB) := by
  obtain ⟨sigs, hsigs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hpkts
  rw [OracleComp.mem_supportWith_mapM_iff, List.forall₂_map_left_iff] at hsigs
  set items :=
    validSendList S sender target s.net.currentRound s.net.pks (forgePrev s target) chains
  have ha := length_assembleSignedBatch_le S sender target s.net.currentRound s.net.pks
    (forgePrev s target) chains sigs (cB * (2 * κ + qlen + 2) ^ dB) fun p hp => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have ⟨hki, hks⟩ : k < items.length ∧ k < sigs.length := by simpa using hk
      obtain ⟨w, -, hw⟩ := OracleComp.mem_supportWith_map_iff.mp (by
        simpa only [List.get_eq_getElem, cutTargetSign, syncSigCutTargetSign] using
          (List.forall₂_iff_get.mp hsigs).2 k hki hks)
      have hml := Finset.single_le_sum (f := fun c => 2 * (encSyncSigChain (m + 1) c).length + 1)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mp ((mem_sortedFinsetList _ _ _).mp (List.getElem_mem hki))).1
      rw [← length_encSortedFinset, length_encSyncSigChain] at hml
      rw [List.getElem_zip, ← hw]
      exact ((List.length_take_le _ w).trans (hsigB κ _)).trans
        (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (Nat.add_le_add_right
          (Nat.add_le_add_left (le_trans (show items[k].msg.length ≤
            (encSortedFinset (encSyncSigChain (m + 1)) chains).length by omega) hq) _) _) dB))
  have hprev : (encSignedChainSet (m + 1) (forgePrev s target)).length ≤
      (encSyncNetState m s.net).length := by
    dsimp only [forgePrev, encSignedChainSet]
    split_ifs
    · simpa only [length_encSortedFinset, Finset.sum_empty] using Nat.zero_le _
    · exact length_syncNet_prevInbox_le s.net target
  have h1 : (8 * (m + 1) + 9) * (encChainSet (m + 1) chains).length ≤
      syncSigBatchExtra (m + 1) cS dS qlen :=
    (Nat.mul_le_mul_left _ hq).trans (Nat.le_add_right _ _)
  have h2 := Nat.mul_le_mul_right (cB * (2 * κ + qlen + 2) ^ dB) (Nat.mul_le_mul_left 4 hq)
  dsimp only [items, encSignedChainSet] at ha hprev ⊢
  omega

private theorem forge_batch_other_le {m cS dS qlen : ℕ} {S : WordSignatureScheme}
    (hsign : SignLenOk S cS dS) (sender i : Fin (m + 1)) (s : FState m) (chains : FChainSet m)
    (hq : (encChainSet (m + 1) chains).length ≤ qlen) {pkts : FSChainSet m}
    (hpkts : pkts ∈ OracleComp.support (signRoundBatchM S sender i
      (fun msg => (ProbOracleComp.sample (S.sign (s.keys i).sk msg) :
        FunctionOracleComp Unit (List Bool)))
      s.net.currentRound s.net.pks (forgePrev s i) chains)) :
    (encSignedChainSet (m + 1) pkts).length ≤
      (encSyncNetState m s.net).length + 4 * syncSigKeyReserve (m + 1) cS dS s.keys +
        syncSigBatchExtra (m + 1) cS dS qlen := by
  dsimp only [forgePrev] at hpkts
  rw [signRoundBatchM_congr_pks S sender i _ s.net.currentRound
    (pks₂ := s.net.pks) (prev₂ := s.net.prevInbox i)
    (fun hp => ⟨rfl, ite_eq_right (Nat.ne_of_gt hp)⟩)] at hpkts
  obtain ⟨sigs, hsigs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hpkts
  exact length_syncSigBatch_le hsign sender i ⟨s.keys, s.net⟩ chains hq
    (OracleComp.mem_supportWith_map_iff.mpr ⟨sigs,
      (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mpr <|
        ((OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hsigs).imp fun _ _ h => by
          change _ ∈ OracleComp.support _ at h ⊢
          rwa [ProbOracleComp.support_sample, ProbComp.support_eval] at h,
      rfl⟩)

private theorem length_forge_latch_le {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (C : Finset (Fin (m + 1))) (s : FState m) :
    (encSilentOption (encForgery m) (findSyncSigForgery S sender C s.net.pks
        s.net.currentRound s.signed s.net.injected)).length ≤
      (encSyncNetState m s.net).length + 2 := by
  cases hf : findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed s.net.injected with
  | none => enc_len
  | some fg =>
    obtain ⟨-, -, -, j, sc, hsc, e, he, rfl⟩ := findSyncSigForgery_eq_some hf
    have heL := length_le_encList_of_mem (encSyncSignedEntry (m + 1)) he
    have hscL := Finset.single_le_sum (f := fun c => 2 * (encSyncSignedChain (m + 1) c).length + 1)
      (fun _ _ => Nat.zero_le _) hsc
    have hjL := length_encFinFn_entry_le (encSignedChainSet (m + 1)) s.net.injected j
    rw [← length_encSortedFinset, length_encSyncSignedChain] at hscL
    rw [length_encSyncSignedEntry] at heL
    change (encForgery m ⟨e.signer, sc.msg, e.sig⟩).length + 1 ≤ _
    rw [length_encForgery, length_encSyncNetState]
    dsimp only [encSignedChainSet] at hscL hjL ⊢
    omega

private theorem forge_supp_pure_eq {α β : Type} {a : α × β} {r : α} {s' : β}
    {m : FunctionOracleComp Unit (α × β)} (hm : a ∈ OracleComp.support m)
    (hp : m = pure (r, s')) : a.2 = s' :=
  congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure (hp ▸ hm))

private theorem forge_supp_stay_le {m rounds cS dS k : ℕ} {α : Type} {a : α × FState m} {r : α}
    {s : FState m} {p : FunctionOracleComp Unit (α × FState m)} (hm : a ∈ OracleComp.support p)
    (hp : p = pure (r, s)) :
    (encForgePadded m rounds cS dS a.2).length ≤ (encForgePadded m rounds cS dS s).length + k :=
  forge_supp_pure_eq hm hp ▸ Nat.le_add_right _ _

private theorem length_forge_send_le {m rounds cS dS cB dB κ qlen : ℕ} {S : WordSignatureScheme}
    (hsign : SignLenOk S cS dS) {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB)
    (sender target i : Fin (m + 1)) (C : Finset (Fin (m + 1))) (r : ℕ) (chains : FChainSet m)
    (hq : (encChainSet (m + 1) chains).length ≤ qlen) (s : FState m) {y}
    (hy : y ∈ OracleComp.support (syncSigForgeLive S sender rounds C target
      (cutTargetSign sigBound κ) (.inl (i, .sendRound r chains)) s)) :
    let δ := syncSigBatchExtra (m + 1) cS dS qlen + 4 * qlen * (cB * (2 * κ + qlen + 2) ^ dB)
    (encForgePadded m rounds cS dS y.2).length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
          (16 * δ + 32 * qlen + 16 * (m + 2) + 32) := by
  intro δ
  by_cases hi : i ∈ C
  · exact forge_supp_stay_le hy (r := none) (by simp [syncSigForgeLive, hi])
  by_cases hc : r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false
  · simp only [syncSigForgeLive, hi, hc, and_self, ↓reduceIte] at hy
    obtain ⟨pkts, hpkts, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
    have hsg := forge_signed_growth S sender i s.net.currentRound s.net.pks (forgePrev s i) chains
      hq s.signed
    dsimp only [SyncNetState.onInput]
    by_cases hnc : i ∉ s.net.corrupt
    · rw [ite_eq_left (by simp [hnc, hc.2.1, hc.2.2])]
      have hplen : (encSignedChainSet (m + 1) pkts).length ≤
          (encSyncNetState m s.net).length + 4 * syncSigKeyReserve (m + 1) cS dS s.keys + δ := by
        by_cases ht : i = target
        · subst ht
          exact (forge_batch_target_le (cS := cS) (dS := dS) hsigB sender i s chains hq
            (by simpa only [↓reduceIte, forgePrev] using hpkts)).trans (by omega)
        · exact (forge_batch_other_le hsign sender i s chains hq
            (by simpa only [ht, ↓reduceIte, forgePrev] using hpkts)).trans (by omega)
      refine length_encSyncSigPadded_of_drop (encForgeRaw m) SyncSigForgeState.keys
        SyncSigForgeState.net (s := s)
        (syncNetStepsLeft_setOutbox_lt rounds (s.keys i).pk pkts hc.2.1 hc.2.2)
        (δ := 16 * δ + 32 * qlen + 16 * (m + 2) + 32) ?_
      have hr := length_syncNet_registerKey_le s.net i (s.keys i).pk
      have ho := length_syncNet_setOutbox_le (s.net.registerKey i (s.keys i).pk) i pkts
      have hpk := (length_syncSigKey_pk_sk_le s.keys i).1
      dsimp only [syncSigPadBase, syncSigStepFactor, forgePrev] at hsg ⊢
      simp only [length_encForgeRaw]
      nlinarith
    · rw [ite_eq_right (by simpa using fun h => absurd h hnc)]
      exact forgePadded_regOwn_le (qlen := qlen) (B := 16 * δ + 32 * qlen + 16 * (m + 2) + 32)
        s i _ hsg (by omega)
  · exact forge_supp_stay_le hy (r := some .ack) (by simp [syncSigForgeLive, hi, hc])

private theorem forgePadded_netNone_le {m rounds cS dS δ B : ℕ} {s : FState m}
    (hnone : s.latch = none) {net' : SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    (hsteps : syncNetStepsLeft rounds net' ≤ syncNetStepsLeft rounds s.net)
    (hlen : (encSyncNetState m net').length ≤ (encSyncNetState m s.net).length + δ)
    (hB : 4 * δ ≤ B) :
    (encForgePadded m rounds cS dS { s with net := net', latch := none }).length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B :=
  forgePadded_of_le (s := s) (s' := { s with net := net', latch := none }) (δ := 2 * δ) (B := B)
    rfl hsteps (by
      rw [length_encForgeRaw, length_encForgeRaw, hnone]
      dsimp only
      omega) (by omega)

private theorem length_forge_advance_le {m rounds cS dS B : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) {s : FState m}
    (hc : s.net.currentRound < rounds ∧
      ∀ i : Fin (m + 1), i ∉ s.net.corrupt → s.net.ready i = true)
    (hB : 32 * ((syncNetBackPort (m + 1)).query .advanceRound).length + 16 * (m + 2) + 8 ≤ B) :
    (encForgePadded m rounds cS dS { s with
        net := (s.net.onBackdoor rounds .advanceRound).2
        latch := findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed
          s.net.injected }).length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B := by
  have hlen := (length_syncNet_onBackdoor_le rounds .advanceRound s.net).2
  have hlat := length_forge_latch_le S sender C s
  have hdrop : syncNetStepsLeft rounds (s.net.onBackdoor rounds .advanceRound).2 + 1 ≤
      syncNetStepsLeft rounds s.net := by
    dsimp only [SyncNetState.onBackdoor]
    rw [ite_eq_left hc]
    exact syncNetStepsLeft_advance_lt hc.1 rfl le_rfl
  refine length_encSyncSigPadded_of_drop (encForgeRaw m) SyncSigForgeState.keys
    SyncSigForgeState.net (s := s) hdrop (δ := B) ?_
  dsimp only [syncSigPadBase, syncSigStepFactor]
  rw [length_encForgeRaw, length_encForgeRaw]
  nlinarith

private theorem length_forge_sub_le {m rounds cS dS qlen B : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (subQ : FSubQ m)
    (hq : match subQ with
      | .inl p => ((syncNetPartyPort (m + 1)).query p).length ≤ qlen
      | .inr b => ((syncNetBackPort (m + 1)).query b).length ≤ qlen)
    {s : FState m} (hnone : s.latch = none) (hB : 32 * qlen + 16 * (m + 2) + 8 ≤ B) :
    (encForgePadded m rounds cS dS (forgeSubPure S sender rounds C s subQ).2).length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B := by
  rcases subQ with ⟨i, x⟩ | bq
  · obtain ⟨hst, hlen⟩ := length_syncNet_onInput_le rounds i x s.net
    by_cases hi : i ∈ C <;> simp only [forgeSubPure, routedPure_inl, hi, ↓reduceIte]
    · exact forgePadded_netNone_le hnone hst hlen (by omega)
    · exact forgePadded_netNone_le (δ := 0) hnone le_rfl (Nat.le_add_right _ _) (Nat.zero_le _)
  · obtain ⟨hst, hlen⟩ := length_syncNet_onBackdoor_le rounds bq s.net
    have hb := forgePadded_netNone_le (m := m) (rounds := rounds) (cS := cS) (dS := dS) (B := B)
      hnone hst hlen (by omega)
    cases bq <;> simp only [forgeSubPure, routedPure_inr, Sum.inr.injEq, reduceCtorEq, false_and,
      ↓reduceIte]
    all_goals try exact hb
    split_ifs with h
    · exact length_forge_advance_le S sender C h.2 (by omega)
    · exact hb

private theorem length_forge_step_le {m rounds cS dS cB dB : ℕ} {S : WordSignatureScheme}
    (hsign : SignLenOk S cS dS) {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (κ : ℕ)
    (q : FExecQ m) (s : FState m) {y}
    (hy : y ∈ OracleComp.support (forgeCutStep S sender rounds C target sigBound κ q s)) :
    let qlen := match q with
      | .inl pq => ((syncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((syncSigRealNetPort (m + 1)).query nq).length
    let δ := syncSigBatchExtra (m + 1) cS dS qlen + 4 * qlen * (cB * (2 * κ + qlen + 2) ^ dB)
    (encForgePadded m rounds cS dS y.2).length ≤
      (encForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
          (16 * δ + 32 * qlen + 16 * (m + 2) + 32) := by
  intro qlen δ
  cases hln : s.latch with
  | some _ =>
    exact forge_supp_stay_le hy (r := syncSigExecDefault q)
      (by simp [forgeCutStep, syncSigForgeCutStep, hln])
  | none =>
    simp only [forgeCutStep, syncSigForgeCutStep, hln, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at hy
    rcases q with ⟨i, _ | ⟨r, chains⟩⟩ | _ | ⟨⟨i⟩⟩ | subQ
    · by_cases hi : i ∈ C <;> simp only [syncSigForgeLive, hi, ↓reduceIte] at hy
      all_goals exact forge_supp_stay_le hy rfl
    · refine length_forge_send_le hsign hsigB sender target i C r chains ?_ s hy
      exact length_syncSigPartyPort_query_sendRound_le i r chains
    · exact forge_supp_stay_le hy (r := .inl none) rfl
    · by_cases hi : i ∈ C <;> simp only [syncSigForgeLive, hi, ↓reduceIte] at hy
      · exact forge_supp_stay_le hy rfl
      · exact forge_supp_pure_eq hy rfl ▸
          forgePadded_regOwn_le (qlen := qlen) s i s.signed (Nat.le_add_right _ _) (by omega)
    · have hs := length_forge_sub_le (rounds := rounds) (cS := cS) (dS := dS) S sender C subQ
        (qlen := qlen) (B := 16 * δ + 32 * qlen + 16 * (m + 2) + 32)
        (by cases subQ <;> exact ((Nat.le_succ _).trans (Nat.le_succ _)).trans (Nat.le_succ _))
        hln (by omega)
      rcases subQ with _ | (_ | _ | _ | _) <;> exact forge_supp_pure_eq hy rfl ▸ by
        simpa only [forgeSubPure, Sum.inr.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
          using hs

/-- Additive per-step padded-state growth bound for `syncSigForgeCutStep` under `S.sign` and
`sigBound` polynomial output-length bounds. -/
theorem length_syncSigForgeCutStep_le {m rounds cS dS cB dB : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    {sigBound : ℕ → ℕ → ℕ} (hsigB : ∀ κ L, sigBound κ L ≤ cB * (2 * κ + L + 2) ^ dB)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1)) (κ : ℕ)
    (q : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigRealQ (m + 1))
    (s : SyncSigForgeState (m + 1)) {y}
    (hy : y ∈ OracleComp.support (syncSigForgeCutStep S sender rounds C target sigBound κ q s)) :
    let qlen := match q with
      | .inl pq => ((syncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((syncSigRealNetPort (m + 1)).query nq).length
    let δ := syncSigBatchExtra (m + 1) cS dS qlen + 4 * qlen * (cB * (2 * κ + qlen + 2) ^ dB)
    (encSyncSigForgePadded m rounds cS dS y.2).length ≤
      (encSyncSigForgePadded m rounds cS dS s).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
          (16 * δ + 32 * qlen + 16 * (m + 2) + 32) :=
  length_forge_step_le hsign hsigB sender C target κ q s hy

private def syncSigWordForgerAt {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (Z : ForgeEnv (m + 1)) (draw : Computational.Sampler)
    (sigBound : ℕ → ℕ → ℕ) (cap : EnvParam → ℕ) (target : Fin (m + 1)) : Forger := fun κ pk => do
  let z ← ProbOracleComp.sample (draw κ)
  let keys ← ProbOracleComp.sample (sampleHonestKeys S (m + 1) κ C)
  let c : ForgeCaller m := ⟨κ, z, Function.update keys target ⟨pk, []⟩⟩
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (forgeWordHandler S sender rounds C target sigBound c))
    (ProbOracleComp.lowerWith (execIface (m + 1)) (cap ⟨κ, 0, z⟩) (Z κ z))).run
    { keys := c.keys, net := { corrupt := C } }
  return match out.2.latch with
    | some fg => if fg.signer = target then (fg.msg, fg.sig) else ([], [])
    | none => ([], [])

private theorem forgeWordHandler_inr_eq {m rounds : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (sigBound : ℕ → ℕ → ℕ) (c : ForgeCaller m) (w : List Bool) (s : FState m) :
    let res := forgeNetPure S sender rounds C s ((syncSigRealNetPort (m + 1)).queryDecoder.decode w)
    (pure ((syncSigRealNetPort (m + 1)).reply res.1, res.2) :
        FunctionOracleComp Unit (List Bool × FState m)) =
      forgeWordHandler S sender rounds C target sigBound c (.inr (), w) s := by
  have h := forgeCutStep_inr_eq S sender rounds C target sigBound c.secParam
    ((syncSigRealNetPort (m + 1)).queryDecoder.decode w) s
  exact (map_pure (fun r : SyncSigRealR (m + 1) × FState m =>
    ((syncSigRealNetPort (m + 1)).reply r.1, r.2)) _).symm.trans (congrArg (_ <$> ·) h)

private abbrev ForgeHC (m : ℕ) := ForgeCaller m × ((Unit ⊕ Unit) × List Bool) × FState m

private noncomputable abbrev encForgeHC (m rounds cS dS : ℕ) : ForgeHC m ↪ List Bool :=
  encHandlerCall (encForgeCaller m) (encFinite (Unit ⊕ Unit)) (encForgePadded m rounds cS dS)

private theorem cpt_forge_decodeQuery {m rounds cS dS : ℕ} {Q R : Type} (port : WordPort Q R) :
    ComputableInPolyTime (fun x : ForgeHC m => port.queryDecoder.decode x.2.1.2)
      (encForgeHC m rounds cS dS) port.query := by
  have _ := port.queryDecoder.computableInPolyTime
  realize_ppt [encForgeHC, encHandlerCall]

private theorem cpt_forgeHC_proj (m rounds cS dS : ℕ) :
    ComputableInPolyTime (fun x : ForgeHC m => x.1.secParam) (encForgeHC m rounds cS dS) encUnary ∧
      ComputableInPolyTime (fun x : ForgeHC m => x.2.1.1) (encForgeHC m rounds cS dS)
        (encFinite (Unit ⊕ Unit)) ∧
      ComputableInPolyTime (fun x : ForgeHC m => x.2.2) (encForgeHC m rounds cS dS)
        (encForgePadded m rounds cS dS) := by
  unfold encForgeHC encHandlerCall
  exact ⟨by realize_ppt, by realize_ppt, by realize_ppt⟩

private theorem oppt_forgeWordHandler {m rounds cS dS : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    {sigBound : ℕ → ℕ → ℕ} (hsigBound : SigBoundPPT sigBound) :
    IsOraclePPTOn (encForgeHC m rounds cS dS) (encProd encBits (encForgePadded m rounds cS dS))
      fun x => forgeWordHandler S sender rounds C target sigBound x.1 x.2.1 x.2.2 := by
  obtain ⟨hpad, hunpad⟩ := cpt_forge_pad_unpad m rounds cS dS
  obtain ⟨hc, ht, hs⟩ := cpt_forgeHC_proj m rounds cS dS
  refine IsOraclePPTOn.finite_cases (Tag := Unit ⊕ Unit) (Operation := Unit) (branch := fun ch
    (x : ForgeHC m) => forgeWordHandler S sender rounds C target sigBound x.1 (ch, x.2.1.2) x.2.2)
    ht fun | .inl () => ?_ | .inr () => ?_
  · exact (((oppt_forge_party S sender rounds C target hsigBound).preprocess
      ((hc.prod (hunpad.comp hs)).prod (cpt_forge_decodeQuery (syncSigPartyPort (m + 1))))).map
      (((ComputableInPolyTime.of_eq (f := (syncSigPartyPort (m + 1)).reply) fun _ => rfl).comp
        (.fst _ _)).prod (hpad.comp (.snd _ _)))).of_eq fun _ => rfl
  · have hn := (cpt_forge_net S sender rounds C).comp
      ((hunpad.comp hs).prod (cpt_forge_decodeQuery (syncSigRealNetPort (m + 1))))
    exact (((ComputableInPolyTime.of_eq (f := (syncSigRealNetPort (m + 1)).reply)
      fun _ => rfl).comp hn.fst').prod (hpad.comp hn.snd')).isOraclePPTOn.of_eq
      fun ⟨c, ⟨_, w⟩, s⟩ => forgeWordHandler_inr_eq S sender C target sigBound c w s

private theorem isPPTOn_forgeCaller {m : ℕ} (S : WordSignatureScheme) (C : Finset (Fin (m + 1)))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) (target : Fin (m + 1)) :
    IsPPTOn (encProd encUnary encBits) (encForgeCaller m) (fun p => do
      let z ← draw p.1
      let keys ← sampleHonestKeys S (m + 1) p.1 C
      pure ⟨p.1, z, Function.update keys target ⟨p.2, []⟩⟩) :=
  (hdraw.preprocess (.fst encUnary encBits)).bind_with
    ((((isPPTOn_sampleHonestKeys S (m + 1)).preprocess
      (input := encProd (encProd encUnary encBits) encBits)
      (prepare := fun q => (q.1.1, C)) (by realize_ppt)).map_with
      (f := fun (q : (ℕ × List Bool) × List Bool) (keys : Fin (m + 1) → SyncSigKeyPair) =>
        (⟨q.1.1, q.2, Function.update keys target ⟨q.1.2, []⟩⟩ : ForgeCaller m))
      (by realize_ppt)).congr fun _ => by simp [bind_pure_comp])

private theorem cpt_forgeLatchPost {m rounds cS dS : ℕ} (target : Fin (m + 1)) :
    ComputableInPolyTime (fun out : Bool × SyncSigForgeState (m + 1) =>
        match out.2.latch with
        | some fg => if fg.signer = target then (fg.msg, fg.sig) else ([], [])
        | none => ([], []))
      (encProd encBool (encForgePadded m rounds cS dS)) (encProd encBits encBits) :=
  (((by realize_ppt : ComputableInPolyTime SyncSigForgeState.latch (encForgeRaw m) _).comp
      ((cpt_forge_pad_unpad m rounds cS dS).2.comp (.snd _ _))).optionElimWithInput
    (body := fun _ fg => if fg.signer = target then (fg.msg, fg.sig) else ([], []))
    (.const (encOut := encProd encBits encBits) ([], [])) (by realize_ppt)).of_enc_eq
    fun ⟨_, s⟩ => by cases hl : s.latch <;> simp [hl]

private def forgeWordGrowth (m rounds cS dS cB dB : ℕ) (c : ForgeCaller m) (w : List Bool) : ℕ :=
  let qB := ((syncSigPartyPort (m + 1)).query
      ((syncSigPartyPort (m + 1)).queryDecoder.decode w)).length +
    ((syncSigRealNetPort (m + 1)).query ((syncSigRealNetPort (m + 1)).queryDecoder.decode w)).length
  syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * (16 * (syncSigBatchExtra (m + 1) cS
    dS qB + 4 * qB * (cB * (2 * c.secParam + qB + 2) ^ dB)) + 32 * qB + 16 * (m + 2) + 32)

private theorem forgeWordHandler_growth_ok {m rounds cS dS cB dB : ℕ} {S : WordSignatureScheme}
    (hsign : SignLenOk S cS dS) {sigBound : ℕ → ℕ → ℕ} (hsigB : SigBoundLe sigBound cB dB)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (c : ForgeCaller m) (req : (Unit ⊕ Unit) × List Bool) (s : FState m) {res}
    (hres : res ∈ OracleComp.support (forgeWordHandler S sender rounds C target sigBound c req s)) :
    (encForgePadded m rounds cS dS res.2).length ≤
      (encForgePadded m rounds cS dS s).length + forgeWordGrowth m rounds cS dS cB dB c req.2 := by
  obtain ⟨⟨⟩ | ⟨⟩, w⟩ := req
  all_goals
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    refine (length_forge_step_le hsign hsigB sender C target c.secParam _ s hy).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    dsimp only [forgeWordGrowth, syncSigBatchExtra, execIface, WordInterface.exec,
      WordInterface.sum, WordInterface.net]
  · gcongr <;> exact Nat.le_add_right _ _
  · gcongr <;> exact Nat.le_add_left _ _

private theorem polyBounded_forgeWordGrowth (m rounds cS dS cB dB : ℕ) :
    PolyBounded (fun p : ForgeCaller m × List Bool => (encProd (encForgeCaller m) encBits p).length)
      (fun p => forgeWordGrowth m rounds cS dS cB dB p.1 p.2) := by
  have hqP := ((syncSigPartyPort (m + 1)).polyBounded_decodeQuery (encForgeCaller m)).add
    ((syncSigRealNetPort (m + 1)).polyBounded_decodeQuery (encForgeCaller m))
  have hκP : PolyBounded (fun p : ForgeCaller m × List Bool =>
      (encProd (encForgeCaller m) encBits p).length) (fun p => p.1.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun p : ForgeCaller m × List Bool => p.1.secParam)
        (encProd (encForgeCaller m) encBits) encUnary).polyBounded_length
  dsimp only [forgeWordGrowth, syncSigBatchExtra]
  growth_poly [hqP, hκP]

private theorem isOraclePPTOn_wordForgerAt {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) {Z : ForgeEnv (m + 1)}
    (hZ : Z.IsPPT (syncSigPartyPort (m + 1)) (syncSigRealNetPort (m + 1)))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {sigBound : ℕ → ℕ → ℕ} (hsigBound : SigBoundPPT sigBound)
    {cap : EnvParam → ℕ} (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (target : Fin (m + 1)) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits) fun p =>
      syncSigWordForgerAt S sender rounds C Z draw sigBound cap target p.1 p.2 := by
  obtain ⟨cS, dS, hsign⟩ := S.sign_ppt.length_le
  obtain ⟨cB, dB, hsigB₀⟩ := hsigBound.polyBounded_length.exists_le
  have hsigB : SigBoundLe sigBound cB dB := fun κ L => by
    simpa only [encUnary_apply, List.length_replicate, length_encProd,
      show 2 * κ + 1 + L + 1 = 2 * κ + L + 2 by omega] using hsigB₀ (κ, L)
  have _ := hcap.comp (g := fun c : ForgeCaller m => (⟨c.secParam, 0, c.aux⟩ : EnvParam))
    (by realize_ppt)
  have hrun := hZ.run_interpret_preprocess_open_of_bounded_growth
    (prepare := fun c : ForgeCaller m => ⟨c.secParam, cap ⟨c.secParam, 0, c.aux⟩, c.aux⟩)
    (initial := fun c : ForgeCaller m => ({ keys := c.keys, net := { corrupt := C } } : FState m))
    (growth := forgeWordGrowth m rounds cS dS cB dB) (by realize_ppt)
    (oppt_forgeWordHandler S sender C target hsigBound)
    ((cpt_forge_pad_unpad m rounds cS dS).1.comp (by realize_ppt)) (fun _ _ => True)
    (fun _ => trivial) (polyBounded_forgeWordGrowth m rounds cS dS cB dB)
    fun c req s _ _ hr =>
      ⟨trivial, forgeWordHandler_growth_ok hsign hsigB sender C target c req s hr⟩
  exact (((isPPTOn_forgeCaller S C hdraw target).isOraclePPTOn (Operation := Unit)).bind
    (hrun.map (cpt_forgeLatchPost target))).of_eq fun _ => by
      simp only [syncSigWordForgerAt, ← bind_pure_comp, ProbOracleComp.sample_bind,
        ProbOracleComp.sample_pure, bind_assoc, pure_bind]

private theorem simulate_forgeMachine_handle {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (sigBound : ℕ → ℕ → ℕ) (κ : ℕ) (q : FExecQ m) (s : FState m) :
    ProbOracleComp.simulate (fun req : Unit × List Bool => cutTargetSign sigBound κ req.2)
        (((syncSigForgeMachine S (m + 1) sender rounds C target).handle q).run s) =
      forgeCutStep S sender rounds C target sigBound κ q s := by
  dsimp only [syncSigForgeMachine, StateT.run, forgeCutStep, syncSigForgeCutStep]
  by_cases hl : s.latch.isSome = true
  · simp [hl]
  rcases q with ⟨i, _ | ⟨r, chains⟩⟩ | _ | ⟨⟨i⟩⟩ | subQ <;>
    simp only [hl, Bool.false_eq_true, ↓reduceIte, syncSigForgeLive]
  · split_ifs <;> simp
  · by_cases hi : i ∈ C
    · simp [hi]
    by_cases hc : r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false
    · simp only [hi, ↓reduceIte, hc, and_self, signRoundBatchM, List.mapM_map]
      by_cases ht : i = target <;> simp [ht, Function.comp_def, ProbOracleComp.simulate_mapM]
    · simp [hi, hc]
  all_goals try split_ifs
  all_goals exact ProbOracleComp.simulate_pure _ _

/-- Truncating every signing-oracle reply of one `syncSigForgeMachine` activation with
`syncSigCutTargetSign sigBound κ` equals `syncSigForgeCutStep`. -/
theorem simulate_syncSigForgeMachine_handle {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (sigBound : ℕ → ℕ → ℕ) (κ : ℕ)
    (q : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigRealQ (m + 1))
    (s : SyncSigForgeState (m + 1)) :
    ProbOracleComp.simulate (fun req : Unit × List Bool => syncSigCutTargetSign sigBound κ req.2)
        (((syncSigForgeMachine S (m + 1) sender rounds C target).handle q).run s) =
      syncSigForgeCutStep S sender rounds C target sigBound κ q s :=
  simulate_forgeMachine_handle S sender rounds C target sigBound κ q s

private theorem forgeWordHandler_step_eq {m rounds : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (target : Fin (m + 1))
    (sigBound : ℕ → ℕ → ℕ) (c : ForgeCaller m) (q) (s : SyncSigForgeState (m + 1)) :
    forgeWordHandler S sender rounds C target sigBound c
        ((execIface (m + 1)).channel q, (execIface (m + 1)).request q) s =
      (fun r => ((execIface (m + 1)).reply q r.1, r.2)) <$>
        forgeCutStep S sender rounds C target sigBound c.secParam q s := by
  dsimp only [forgeWordHandler]
  have hdq := (execIface (m + 1)).decodeQuery_request q
  generalize (execIface (m + 1)).decodeQuery ((execIface (m + 1)).channel q)
    ((execIface (m + 1)).request q) = q' at hdq
  subst hdq
  rfl

private theorem runWith_wordForgerAt_step {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) (C : Finset (Fin (m + 1))) (sigBound : ℕ → ℕ → ℕ) (cap : EnvParam → ℕ)
    (target : Fin (m + 1)) (c : ForgeCaller m) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (q : FExecQ m)
    (t : FState m × State) :
    ProbOracleComp.runWith (fun r (st : FState m × State) =>
        (ProbOracleComp.runWith oracle
          (forgeWordHandler S sender rounds C target sigBound c r st.1) st.2).map
          fun x => (x.1.1, x.1.2, x.2))
      ((execIface (m + 1)).lowerQuery (cap ⟨c.secParam, 0, c.aux⟩) q) t =
      ProbOracleComp.runWith (fun q (state : FState m × State) =>
        (ProbOracleComp.runWith (fun r => ProbOracleComp.runWith oracle
          (cutTargetSign sigBound c.secParam r.2))
          ((syncSigForgeMachine S (m + 1) sender rounds C target).handle q state.1) state.2).map
          fun x => (x.1.1, x.1.2, x.2))
      ((fun r => (execIface (m + 1)).decodeReply q
        (((execIface (m + 1)).reply q r).take (cap ⟨c.secParam, 0, c.aux⟩))) <$>
        ProbOracleComp.query (spec := SyncSigExecSpec (m + 1)) q) t := by
  have hfw := forgeWordHandler_step_eq (rounds := rounds) S sender C target sigBound c q t.1
  have hsim := simulate_forgeMachine_handle S sender rounds C target sigBound c.secParam q t.1
  simp only [WordInterface.lowerQuery, StateT.run, hfw, ← hsim, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  dsimp only [syncSigForgeMachine]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.map_comp]
  rfl

private theorem runWith_wordForgerAt_eq {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) (Z : ForgeEnv (m + 1))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (cap : EnvParam → ℕ)
    (target : Fin (m + 1)) (κ : ℕ) (pk : List Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (sO : State) :
    ProbOracleComp.runWith oracle
        (syncSigWordForgerAt S sender rounds C Z draw sigBound cap target κ pk) sO =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun req => cutTargetSign sigBound κ req.2)
          (syncSigForgerAt S (m + 1) sender rounds C (syncSigWindowEnv (m + 1) Z cap)
            draw target κ pk)) sO := by
  rw [ProbOracleComp.runWith_simulate]
  simp only [syncSigWordForgerAt, syncSigForgerAt, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun keys =>
    congr (congrArg PMF.bind ?_) (funext fun ⟨⟨_, s⟩, _⟩ => by cases s.latch <;> rfl)))
  refine (ProbOracleComp.runWith_run_interpret
    (forgeWordHandler S sender rounds C target sigBound ⟨κ, z, _⟩) oracle _ _ sO).trans
    (Eq.trans ?_ (ProbOracleComp.runWith_run_interpret
      (syncSigForgeMachine S (m + 1) sender rounds C target).handle _ _ _ sO).symm)
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.runWith_simulate, syncSigWindowEnv]
  exact congrArg (PMF.map _) (congrArg (fun o => ProbOracleComp.runWith o (Z κ z) _)
    (funext fun q => funext fun t => runWith_wordForgerAt_step S sender rounds C sigBound cap target
      ⟨κ, z, Function.update keys target ⟨pk, []⟩⟩ oracle q t))

private theorem runWith_cutForger_active {m k : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) (C : Finset (Fin (m + 1))) (Z : ForgeEnv (m + 1))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (cap : EnvParam → ℕ)
    (κ : ℕ) (pk : List Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (sO : State)
    (hlen : (honestSignersList C).length = k + 1) :
    (PMF.uniformOfFintype (Fin (k + 1))).bind (fun idx =>
        ProbOracleComp.runWith oracle (ProbOracleComp.simulate
          (fun req => cutTargetSign sigBound κ req.2)
          (syncSigForgerAt S (m + 1) sender rounds C (syncSigWindowEnv (m + 1) Z cap)
            draw ((honestSignersList C).getD idx.val sender) κ pk)) sO) =
      ProbOracleComp.runWith oracle (ProbOracleComp.simulate
        (fun req : Unit × List Bool => List.take (sigBound κ req.2.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req)
        (syncSigForger S (m + 1) sender rounds C (syncSigWindowEnv (m + 1) Z cap) draw κ pk))
        sO := by
  have hsub : (fun req : Unit × List Bool => List.take (sigBound κ req.2.length) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req) =
      fun req => cutTargetSign sigBound κ req.2 := funext fun ⟨_, _⟩ => rfl
  simp only [hsub, syncSigForger, hlen, Nat.succ_ne_zero, ↓reduceIte, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_unifFin, PMF.bind_map, Function.comp_def]
  exact congrArg (fun r => (PMF.uniformOfFintype (Fin (r + 1))).bind fun idx =>
    ProbOracleComp.runWith oracle (ProbOracleComp.simulate (fun req => cutTargetSign sigBound κ
      req.2) (syncSigForgerAt S (m + 1) sender rounds C (syncSigWindowEnv (m + 1) Z cap)
        draw ((honestSignersList C).getD idx.val sender) κ pk)) sO)
    (show k = (honestSignersList C).length - 1 by omega)

/-- `syncSigCutForger` is uniformly strict oracle PPT whenever `Z`, `draw`, `sigBound`, and `cap`
are, for every fixed `n ≥ 1`, `sender : Fin n`, `rounds : ℕ`, and static corruption set
`C : Finset (Fin n)`. -/
theorem isOraclePPT_syncSigCutForger (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n)}
    (hZ : Z.IsPPT (syncSigPartyPort n) (syncSigRealNetPort n))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {cap : EnvParam → ℕ} (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (syncSigCutForger S n sender rounds C Z draw sigBound cap) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    let hs := honestSignersList C
    let impl : Forger := fun κ pk => do
      let guess ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex hs.length)
      if guess < hs.length then
        syncSigWordForgerAt S sender rounds C Z draw sigBound cap (hs.getD guess sender) κ pk
      else forgePadQuery
    have hact : IsOraclePPTOn (encProd (encProd encUnary encBits) encUnary)
        (encProd encBits encBits) fun p =>
        syncSigWordForgerAt S sender rounds C Z draw sigBound cap
          (hs.getD p.2 sender) p.1.1 p.1.2 :=
      IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin (m + 1)))
        (ComputableInPolyTime.listGetDWithInput (encA := encFinEnum (Fin (m + 1)))
          (.const hs) (.snd _ _) sender) fun target =>
          (isOraclePPTOn_wordForgerAt S sender rounds C hZ hdraw hsigBound hcap target).preprocess
            (.fst _ _)
    have himpl : IsOraclePPT (encProd encBits encBits) impl :=
      ((isPPTOn_sampleDyadicIndex (.const hs.length)).isOraclePPTOn (Operation := Unit)).bind_with
        (IsOraclePPTOn.ite (by realize_ppt) hact
          (((IsOraclePPTOn.query_take () (.const []) (.const 0)).map (.const ([], []))).of_eq
            fun _ => by simp [forgePadQuery, bind_pure_comp]))
    refine himpl.congr fun κ pk _ oracle sO => ?_
    simp only [impl, syncSigCutForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def, forgePadQuery]
    cases hlen : hs.length with
    | zero => exact congrArg (PMF.bind _) (funext fun _ => by simp)
    | succ k =>
      have _ : NeZero (dyadicSize (k + 1)) :=
        ⟨Nat.ne_of_gt (lt_trans (Nat.succ_pos k) (lt_dyadicSize (k + 1)))⟩
      let f : Fin (k + 1) → PMF ((List Bool × List Bool) × _) := fun idx =>
        ProbOracleComp.runWith oracle (ProbOracleComp.simulate (fun req => cutTargetSign sigBound κ
          req.2) (syncSigForgerAt S (m + 1) sender rounds C (syncSigWindowEnv (m + 1) Z cap)
            draw (hs.getD idx.val sender) κ pk)) sO
      let fb := ProbOracleComp.runWith oracle forgePadQuery sO
      refine (congrArg (PMF.bind _) (funext fun j : Fin (dyadicSize (k + 1)) =>
        show _ = if h : j.val < k + 1 then f ⟨j.val, h⟩ else fb by
          by_cases h : j.val < k + 1
          · simpa only [h, ↓reduceIte, ↓reduceDIte, f] using
              runWith_wordForgerAt_eq S sender rounds C Z draw sigBound cap _ κ pk oracle sO
          · simp [h, fb, forgePadQuery])).trans
        ((uniformOfFintype_bind_dite_eq_bind_uniform (lt_dyadicSize (k + 1)).le f fb).trans
          (congrArg (PMF.bind _) (funext fun j : Fin (dyadicSize (k + 1)) => by
            by_cases h : j.val < k + 1
            · simpa only [h, ↓reduceIte, f, hs] using
                runWith_cutForger_active S sender rounds C Z draw sigBound cap κ pk oracle sO hlen
            · simp [h, fb, forgePadQuery])))

end Cslib.Crypto.Protocols.UC

end
