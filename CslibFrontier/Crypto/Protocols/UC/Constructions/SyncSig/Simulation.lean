/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ForgerCertificate
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.LazySim
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Identical-until-bad coupling for `syncSigProtocol`

Proves the second simulation hybrid for `#1212`, building on the lazy-to-eager equivalence in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/LazySim.lean`: for every supported honest
key tuple (`SyncSigKeysOk`), `syncSigRealStep` and `syncSigIdealStep` agree identically until a
successful `advanceRound` encounters a verified adversary-injected chain carrying an honest party's
signature on an unsigned message (`findSyncSigForgery = some fg`). Freezing the joint transition
upon latching (`syncSigFrozenStep`) preserves the bad-event probability via
`OracleComp.IdenticalUntilBad`.

Consumed by `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Realize.lean` to derive the
`0`-error endpoints, the concrete `(n - C.card)`-loss EUF-CMA advantage bound, and strict-PPT
`Computational.EmulatesOn`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigKeysOk`: predicate that every honest party holds a supported
  `WordSignatureScheme.keyGen` key pair.
* `Cslib.Crypto.Protocols.UC.SyncSigJointState`,
  `Cslib.Crypto.Protocols.UC.syncSigJointInit`,
  `Cslib.Crypto.Protocols.UC.syncSigNextSigned`,
  `Cslib.Crypto.Protocols.UC.syncSigNextLatch`,
  `Cslib.Crypto.Protocols.UC.syncSigNextIdeal`,
  `Cslib.Crypto.Protocols.UC.syncSigRoutedProtoStep`: joint real/ideal state and transition
  components.
* `Cslib.Crypto.Protocols.UC.SyncSigJointGood`: unlatched coupling invariant relating the real
  `fSyncNet` state, honest signing ledger, and ideal `fSyncSigWord` state.
* `Cslib.Crypto.Protocols.UC.syncSigRealStep`,
  `Cslib.Crypto.Protocols.UC.syncSigIdealStep`,
  `Cslib.Crypto.Protocols.UC.syncSigFrozenStep`: noncomputable `PMF`-valued real, eager-ideal, and
  latched-frozen joint steps.

## Main results

* `Cslib.Crypto.Protocols.UC.syncSigKeysOk_of_mem_support`: supported outputs of
  `sampleHonestKeys` satisfy `SyncSigKeysOk`.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_syncSigProtocol`: step-level presentation of
  `corruptRouter C (syncSigProtocol ...)` in terms of `syncSigRoutedProtoStep`.
* `Cslib.Crypto.Protocols.UC.SyncSigJointGood.init`,
  `Cslib.Crypto.Protocols.UC.syncSigRealStep_eq_syncSigIdealStep`,
  `Cslib.Crypto.Protocols.UC.syncSigRealStep_preserves_good`: initial invariant, single-step
  real/ideal agreement, and unlatched invariant preservation (reused by multi-session coupling).
* `Cslib.Crypto.Protocols.UC.closeTo_syncSigReal_ideal`: identical-until-bad statistical distance
  bound between `syncSigRealStep` and `syncSigIdealStep` controlled by `syncSigFrozenStep`.
* `Cslib.Crypto.Protocols.UC.eval_exec_syncSigReal_eq_joint`,
  `Cslib.Crypto.Protocols.UC.eval_exec_syncSigIdeal_eq_joint`: rewriting real and simulated ideal
  executions as runs of `syncSigRealStep` and `syncSigIdealStep`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signature simulation context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Turing.MultiTapeTM (sortedFinsetList mem_sortedFinsetList)

private abbrev ExecQ (n : ℕ) := (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n

/-! ### Joint real/ideal/frozen steps and identical-until-bad coupling -/

/-- Predicate that every honest party holds a key pair in the support of `S.keyGen κ`. -/
@[expose] def SyncSigKeysOk {n : ℕ} (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin n))
    (keys : Fin n → SyncSigKeyPair) : Prop :=
  ∀ i, i ∉ C → ((keys i).pk, (keys i).sk) ∈ (S.keyGen κ).eval.support

/-- Every key tuple in the support of `sampleHonestKeys` satisfies `SyncSigKeysOk`. -/
theorem syncSigKeysOk_of_mem_support {n κ : ℕ} {S : WordSignatureScheme} {C : Finset (Fin n)}
    {keys : Fin n → SyncSigKeyPair} (hk : keys ∈ (sampleHonestKeys S n κ C).eval.support) :
    SyncSigKeysOk S κ C keys := fun i hi => by
  have h := (ProbComp.mem_support_pi_iff _ keys).mp hk i
  simp only [hi, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨⟨pk, sk⟩, hkp, heq⟩ := h
  simpa [← heq] using hkp

/-- Coupled state tracking the real `fSyncNet` state, the honest signing ledger, the ideal
`fSyncSigWord` state, and the first latched honest-signer forgery. -/
structure SyncSigJointState (n : ℕ) where
  /-- Simulated `fSyncNet` state. -/
  net : SyncNetState n (SyncSignedChain n)
  /-- Messages signed so far by each party. -/
  signed : Fin n → Finset (List Bool) := fun _ => ∅
  /-- Coupled `fSyncSigWord` state. -/
  ideal : SyncSigWordState n
  /-- First latched honest-signer forgery, if any. -/
  latch : Option (SyncSigForgery n) := none

/-- Initial joint state for static corruption set `C`. -/
@[expose] def syncSigJointInit {n : ℕ} (C : Finset (Fin n)) : SyncSigJointState n :=
  { net := { corrupt := C }, ideal := { corrupt := C } }

/-- Deterministic honest-signing ledger update induced by query `q`. -/
@[expose] def syncSigNextSigned {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (net : SyncNetState n (SyncSignedChain n)) (signed : Fin n → Finset (List Bool)) :
    Fin n → Finset (List Bool) :=
  match q with
  | .inl (i, .sendRound r chains) =>
    if i ∉ C ∧ r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false then
      let prev := if net.currentRound = 0 then ∅ else net.prevInbox i
      let vc := validSendChains S sender i net.currentRound net.pks prev chains
      Function.update signed i (vc.image SyncSigChain.msg ∪ signed i)
    else signed
  | _ => signed

/-- Latching update of the honest-signer forgery flag on query `q`. -/
@[expose] def syncSigNextLatch {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (net : SyncNetState n (SyncSignedChain n)) (signed : Fin n → Finset (List Bool))
    (latch : Option (SyncSigForgery n)) : Option (SyncSigForgery n) :=
  if latch.isSome then latch
  else match q with
    | .inr (.inr (.inr (.inr .advanceRound))) =>
      if net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ net.corrupt → net.ready i = true then
        findSyncSigForgery S sender C net.pks net.currentRound signed net.injected
      else none
    | _ => none

/-- Deterministic ideal-state transition induced by query `q`. -/
@[expose] def syncSigNextIdeal {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (net : SyncNetState n (SyncSignedChain n)) (ideal : SyncSigWordState n) :
    SyncSigWordState n :=
  match q with
  | .inl (i, x) => if i ∈ C then ideal else (ideal.onInput sender rounds i x).2
  | .inr (.inr (.inr (.inr .advanceRound))) =>
    if net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ C → net.ready i = true then
      syncSigIdealAdvance sender rounds
        (syncSigVerifiedInjections S sender net.pks net.currentRound net.injected) ideal
    else ideal
  | _ => ideal

/-- Routed single-step transition of `syncSigProtocol` under fixed key table `keys`. -/
@[expose] def syncSigRoutedProtoStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (net : SyncNetState n (SyncSignedChain n)) :
    ProbComp (SyncSigExecSpec n q × SyncNetState n (SyncSignedChain n)) :=
  match q with
  | .inl pq => (fun ⟨out, _, net'⟩ => (out, net')) <$>
      syncSigProtocolStep S sender rounds C (.inl pq) (keys, net)
  | .inr (.inl _) => pure (.inl none, net)
  | .inr (.inr nq) => (fun ⟨out, _, net'⟩ => (Sum.inr out, net')) <$>
      syncSigProtocolStep S sender rounds C (.inr nq) (keys, net)

/-- Closed evaluation of a single `corruptRouter C (syncSigProtocol ...)` activation. -/
theorem closeEval_corruptRouter_syncSigProtocol {n : ℕ} (S : WordSignatureScheme)
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) (st : SyncSigProtoState n) :
    Machine.closeEval (((corruptRouter C (syncSigProtocol S n sender rounds κ C)).handle q).run
        st) =
      (syncSigRoutedProtoStep S sender rounds C st.1 q st.2).eval.map fun r =>
        (r.1, (st.1, r.2)) := by
  rcases st with ⟨keys, net⟩
  let hmap (q' : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigFullNetQ n) {β : Type}
      (f : _ → β) {m}
      (hm : m = (Prod.map f id) <$>
        ((syncSigProtocol S n sender rounds κ C).handle q').run (keys, net)) :
      Machine.closeEval m = (syncSigProtocolStep S sender rounds C q' (keys, net)).eval.map
        (Prod.map f id) :=
    (congrArg Machine.closeEval hm).trans <| (Machine.closeEval_map _ _).trans <|
      congrArg (PMF.map (Prod.map f id)) ((congrArg Machine.closeEval
        (syncSigProtocol_handle_eq S sender rounds κ C q' (keys, net))).trans
        (Machine.closeEval_sample _))
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi]
      exact (congrArg Machine.closeEval (StateT.run_pure _ _)).trans <|
        (Machine.closeEval_pure _).trans <| by
          simp only [syncSigRoutedProtoStep, syncSigProtocolStep, hi, ↓reduceIte, map_pure,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
    · refine (congrArg Machine.closeEval ((congrArg (fun m => StateT.run m (keys, net))
          (corruptRouter_handle_inl_of_notMem C _ hi x)).trans
          (syncSigProtocol_handle_eq S sender rounds κ C (.inl (i, x)) (keys, net)))).trans ?_
      rw [Machine.closeEval_sample]
      cases x <;> dsimp only [syncSigRoutedProtoStep, syncSigProtocolStep]
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        split_ifs <;> simp [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  · by_cases hi : i ∈ C
    · refine (hmap (.inl (i, x)) Sum.inl ((congrArg (fun m => StateT.run m (keys, net))
        (corruptRouter_handle_inr_inl_of_mem C _ hi x)).trans (StateT.run_map _ _ _))).trans ?_
      simp only [syncSigRoutedProtoStep, syncSigProtocolStep, hi, ↓reduceIte, ProbComp.eval_pure,
        PMF.pure_map]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact (congrArg Machine.closeEval (StateT.run_pure _ _)).trans <|
        (Machine.closeEval_pure _).trans <| by
          simp only [syncSigRoutedProtoStep, ProbComp.eval_pure, PMF.pure_map]
          rfl
  · refine (hmap (.inr nq) Sum.inr ((congrArg (fun m => StateT.run m (keys, net))
      (corruptRouter_handle_inr_inr C _ nq)).trans (StateT.run_map _ _ _))).trans ?_
    rcases nq with ⟨i⟩ | _
    · dsimp only [syncSigRoutedProtoStep, syncSigProtocolStep]
      split_ifs <;> simp only [map_pure, ProbComp.eval_pure, PMF.pure_map]
      all_goals rfl
    · simp only [syncSigRoutedProtoStep, syncSigProtocolStep, map_pure, ProbComp.eval_pure,
        PMF.pure_map]
      rfl

/-- Noncomputable `PMF`-valued real-world joint transition step. -/
@[expose] noncomputable def syncSigRealStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) (s : SyncSigJointState n) :
    PMF (SyncSigExecSpec n q × SyncSigJointState n) :=
  (syncSigRoutedProtoStep S sender rounds C keys q s.net).eval.map fun r =>
    (r.1, ⟨r.2, syncSigNextSigned S sender rounds C q s.net s.signed,
      syncSigNextIdeal S sender rounds C q s.net s.ideal,
      syncSigNextLatch S sender rounds C q s.net s.signed s.latch⟩)

/-- Noncomputable `PMF`-valued eager ideal-world joint transition step. -/
@[expose] noncomputable def syncSigIdealStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) (s : SyncSigJointState n) :
    PMF (SyncSigExecSpec n q × SyncSigJointState n) :=
  (syncSigEagerStep S sender rounds C keys q s.net s.ideal).eval.map fun ⟨out, net', ideal'⟩ =>
    (out, ⟨net', syncSigNextSigned S sender rounds C q s.net s.signed, ideal',
      syncSigNextLatch S sender rounds C q s.net s.signed s.latch⟩)

/-- Noncomputable `PMF`-valued joint transition step frozen after the first latched forgery. -/
@[expose] noncomputable def syncSigFrozenStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) (s : SyncSigJointState n) :
    PMF (SyncSigExecSpec n q × SyncSigJointState n) :=
  if s.latch.isSome then PMF.pure (syncSigExecDefault q, s)
  else syncSigRealStep S sender rounds C keys q s

/-- Unlatched coupling invariant relating the real `fSyncNet` state, honest signing ledger, and
ideal `fSyncSigWord` state of a `SyncSigJointState n` under fixed honest keys `keys`. -/
structure SyncSigJointGood {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (C : Finset (Fin n))
    (keys : Fin n → SyncSigKeyPair) (s : SyncSigJointState n) : Prop where
  /-- The real network state records static corruption set `C`. -/
  netCorrupt : s.net.corrupt = C
  /-- The ideal state records static corruption set `C`. -/
  idealCorrupt : s.ideal.corrupt = C
  /-- Real and ideal round counters agree. -/
  roundEq : s.net.currentRound = s.ideal.currentRound
  /-- Real and ideal readiness flags agree. -/
  readyEq : s.net.ready = s.ideal.ready
  /-- The tracked signing ledger matches the ideal signing ledger. -/
  signedEq : s.signed = s.ideal.signed
  /-- Corrupted parties are never marked ready in `s.net`. -/
  corruptNotReady : ∀ i ∈ C, s.net.ready i = false
  /-- Every honest party's directory slot is either empty or holds `(keys i).pk`. -/
  honestPk : ∀ i, i ∉ C → s.net.pks i = none ∨ s.net.pks i = some (keys i).pk
  /-- Every honest party's key is registered once it is ready or after round `0`. -/
  honestPkSet : ∀ i, i ∉ C → (0 < s.net.currentRound ∨ s.net.ready i = true) →
    s.net.pks i = some (keys i).pk
  /-- Every honest party's signed outbox strips to the ideal outbox and verifies in the current
  round. -/
  honestOutbox : ∀ i, i ∉ C →
    (s.net.outbox i).image SyncSignedChain.toChain = s.ideal.outbox i ∧
      ∀ sc ∈ s.net.outbox i, sc.verify S sender s.net.pks s.net.currentRound = true
  /-- Pending ideal injections stay empty between `advanceRound` activations. -/
  idealInjEmpty : s.ideal.injected = fun _ => ∅
  /-- When no party is corrupted, no raw network packets are injected. -/
  emptyNoInj : C = ∅ → ∀ j, s.net.injected j = ∅
  /-- After round `0`, every party's verified previous-round inbox strips to the ideal inbox. -/
  prevEq : 0 < s.net.currentRound → ∀ j,
    (verifiedInbox S sender s.net.pks s.net.currentRound (s.net.prevInbox j)).image
      SyncSignedChain.toChain = s.ideal.prevInbox j

/-- `syncSigJointInit C` satisfies `SyncSigJointGood` for every key tuple `keys`. -/
theorem SyncSigJointGood.init {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) :
    SyncSigJointGood S sender C keys (syncSigJointInit C) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl,
    fun _ _ h => by simp [syncSigJointInit] at h, fun _ _ => ⟨by simp [syncSigJointInit],
      fun _ h => by simp [syncSigJointInit] at h⟩, rfl, fun _ _ => rfl,
    fun h => by simp [syncSigJointInit] at h⟩

private abbrev Good {n : ℕ} := @SyncSigJointGood n

section UntilBad

variable {n rounds κ : ℕ} {S : WordSignatureScheme} {sender : Fin n} {C : Finset (Fin n)}
  {keys : Fin n → SyncSigKeyPair} {s : SyncSigJointState n}

private theorem good_validSendChains_eq (hg : Good S sender C keys s) (i : Fin n)
    (chains : Finset (SyncSigChain n (List Bool))) :
    validSendChains S sender i s.net.currentRound s.net.pks
        (if s.net.currentRound = 0 then ∅ else s.net.prevInbox i) chains =
      chains.filter (fun ch => s.ideal.canSendChain sender i ch = true) := by
  rw [validSendChains, verifiedInbox_ite_zero]
  refine Finset.filter_congr fun ch _ => ?_
  by_cases hr : s.net.currentRound = 0
  · simp [canSendFrom, SyncSigWordState.canSendChain, hr, ← hg.roundEq]
  · simp [canSendFrom, SyncSigWordState.canSendChain, hr, ← hg.roundEq,
      hg.prevEq (Nat.pos_of_ne_zero hr) i]

private theorem good_send_inactive (hg : Good S sender C keys s) {i : Fin n} {r : ℕ}
    {chains : Finset (SyncSigChain n (List Bool))}
    (hc : ¬ (r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false)) :
    ¬ (r = s.ideal.currentRound ∧ s.ideal.currentRound < rounds ∧ s.ideal.ready i = false) ∧
      (s.ideal.onInput sender rounds i (.sendRound r chains)).2 = s.ideal := by
  have hci : ¬ (r = s.ideal.currentRound ∧ s.ideal.currentRound < rounds ∧
      s.ideal.ready i = false) := by simpa [← hg.roundEq, ← hg.readyEq] using hc
  refine ⟨hci, ?_⟩
  dsimp only [SyncSigWordState.onInput]
  rw [ite_eq_right fun h' => hci h'.2]

private theorem syncSigRealStep_eq_ideal_send (hg : Good S sender C keys s) {i : Fin n}
    (hi : i ∉ C) (r : ℕ) (chains : Finset (SyncSigChain n (List Bool))) :
    syncSigRealStep S sender rounds C keys (.inl (i, .sendRound r chains)) s =
      syncSigIdealStep S sender rounds C keys (.inl (i, .sendRound r chains)) s := by
  by_cases hc : r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false
  · rcases hc with ⟨rfl, hlt, hrdy⟩
    have hci : s.net.currentRound = s.ideal.currentRound ∧ s.ideal.currentRound < rounds ∧
        s.ideal.ready i = false := ⟨hg.roundEq, hg.roundEq ▸ hlt, hg.readyEq ▸ hrdy⟩
    have hvc : validSendChains S sender i s.net.currentRound s.net.pks (s.net.prevInbox i) chains =
        (s.ideal.onInput sender rounds i (.sendRound s.net.currentRound chains)).2.outbox i := by
      simp [validSendChains, verifiedInbox_ite_zero, ← good_validSendChains_eq hg i chains,
        SyncSigWordState.onInput, hg.idealCorrupt, hi, hci.1, hci.2.1, hci.2.2]
    simp only [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigProtocolStep,
      syncSigEagerStep, syncSigNextIdeal, hi, ↓reduceIte, hlt, hrdy, ite_eq_left hci, and_self,
      signRoundBatch, signRoundBatchM, validSendList, ← hvc, validSendChains,
      verifiedInbox_ite_zero, Finset.filter_filter, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def, SyncNetState.onInput, SyncNetState.registerKey_corrupt,
      SyncNetState.registerKey_currentRound, SyncNetState.registerKey_ready,
      SyncNetState.registerKey_outbox, SyncNetState.registerKey_injected,
      SyncNetState.registerKey_prevHonest, SyncNetState.registerKey_prevInjected,
      hg.netCorrupt, not_false_eq_true,
      SyncSigSimState.cacheOutbox]
  · obtain ⟨hci, hno⟩ := good_send_inactive (chains := chains) hg hc
    simp only [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigProtocolStep,
      syncSigEagerStep, syncSigNextIdeal, hi, ↓reduceIte, ite_eq_right hc, ite_eq_right hci, hno,
      map_pure, ProbComp.eval_pure, PMF.pure_map]

private theorem syncSigRealStep_eq_ideal_party (hg : Good S sender C keys s) (i : Fin n)
    (x : SyncSigIn n (List Bool)) :
    syncSigRealStep S sender rounds C keys (.inl (i, x)) s =
      syncSigIdealStep S sender rounds C keys (.inl (i, x)) s := by
  by_cases hi : i ∈ C
  · simp [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigProtocolStep,
      syncSigEagerStep, syncSigNextIdeal, hi]
  cases x with
  | readInbox =>
    simp only [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigProtocolStep,
      syncSigEagerStep, syncSigNextIdeal, hi, ↓reduceIte, verifiedInbox_ite_zero,
      SyncSigWordState.onInput, map_pure, ProbComp.eval_pure, PMF.pure_map]
    by_cases hr : s.net.currentRound = 0
    · simp [hr, ← hg.roundEq]
    · simp [hr, ← hg.roundEq, hg.prevEq (Nat.pos_of_ne_zero hr) i]
  | sendRound r chains => exact syncSigRealStep_eq_ideal_send hg hi r chains

/-- On every state satisfying `SyncSigJointGood`, one activation of `syncSigRealStep` agrees
identically with `syncSigIdealStep`. -/
theorem syncSigRealStep_eq_syncSigIdealStep (hg : SyncSigJointGood S sender C keys s)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) :
    syncSigRealStep S sender rounds C keys q s = syncSigIdealStep S sender rounds C keys q s := by
  rcases q with ⟨i, x⟩ | _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | bq
  · exact syncSigRealStep_eq_ideal_party hg i x
  · simp [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigEagerStep,
      syncSigNextIdeal]
  · simp only [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigProtocolStep,
      syncSigEagerStep, syncSigNextIdeal]
    split_ifs <;> simp
  · by_cases hi : i ∈ C
    · cases x <;> simp [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep,
        syncSigProtocolStep, syncSigEagerStep, syncSigNextIdeal, routedPure_inl, hi,
        SyncNetState.onInput, hg.netCorrupt, hg.corruptNotReady]
    · simp [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep, syncSigProtocolStep,
        syncSigEagerStep, syncSigNextIdeal, routedPure_inl, hi]
  · cases bq <;> simp [syncSigRealStep, syncSigIdealStep, syncSigRoutedProtoStep,
      syncSigProtocolStep, syncSigEagerStep, syncSigNextIdeal, routedPure_inr,
      SyncNetState.onBackdoor, hg.netCorrupt, SyncSigSimState.advance]
    split_ifs <;> simp

private theorem good_regKey (hg : Good S sender C keys s) (i : Fin n) (pk : List Bool)
    (hpk : i ∉ C → pk = (keys i).pk) :
    Good S sender C keys { s with net := s.net.registerKey i pk } :=
  ⟨by simp [hg.netCorrupt], hg.idealCorrupt, by simp [hg.roundEq], by simp [hg.readyEq],
    hg.signedEq, fun j hj => by simpa using hg.corruptNotReady j hj,
    syncNet_registerKey_honestPk hg.honestPk i pk hpk,
    fun j hj hc => s.net.registerKey_pks_mono i j pk _ (hg.honestPkSet j hj (by simpa using hc)),
    fun j hj => ⟨by simpa using (hg.honestOutbox j hj).1, fun sc hsc =>
      SyncSignedChain.verify_mono (s.net.registerKey_pks_mono i · pk ·)
        (by simpa using (hg.honestOutbox j hj).2 sc (by simpa using hsc))⟩,
    hg.idealInjEmpty, fun hC j => by simpa using hg.emptyNoInj hC j, fun hr j => by
      have hr' : 0 < s.net.currentRound := by simpa using hr
      simpa [SyncNetState.prevInbox, SyncNetState.registerKey_pks_of_pos hr'] using hg.prevEq hr' j⟩

private theorem good_advance_inj (hg : Good S sender C keys s)
    (hlt : s.net.currentRound < rounds)
    (hnone : findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed
      s.net.injected = none) (j : Fin n) (ch : SyncSigChain n (List Bool)) :
    (∃ sc ∈ s.net.injected j,
        sc.verify S sender s.net.pks s.net.currentRound = true ∧ sc.toChain = ch) ↔
      ch ∈ (syncSigApplyInjections sender rounds
        (syncSigVerifiedInjections S sender s.net.pks s.net.currentRound s.net.injected)
        s.ideal).injected j := by
  set injs := syncSigVerifiedInjections S sender s.net.pks s.net.currentRound s.net.injected
  rcases C.eq_empty_or_nonempty with hC | hne
  · have hemp : injs = [] := by
      simp [injs, syncSigVerifiedInjections, hg.emptyNoInj hC, sortedFinsetList]
    simp [hg.emptyNoInj hC j, hemp, syncSigApplyInjections, hg.idealInjEmpty]
  rw [mem_syncSigApplyInjections_injected sender rounds injs s.ideal (hg.idealCorrupt ▸ hne)
    (hg.roundEq ▸ hlt) (fun p hp => by
      simp only [injs, syncSigVerifiedInjections, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, mem_sortedFinsetList, Finset.mem_filter] at hp
      obtain ⟨_, sc, ⟨hsc, hv⟩, rfl⟩ := hp
      rw [hg.idealCorrupt, ← hg.signedEq, ← hg.roundEq]
      exact findSyncSigForgery_eq_none hnone hsc hv)]
  simp only [hg.idealInjEmpty, Finset.notMem_empty, false_or, injs, syncSigVerifiedInjections,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, mem_sortedFinsetList,
    Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨sc, hsc, hv, hto⟩ => ⟨j, sc, ⟨hsc, hv⟩, rfl, hto⟩,
    fun ⟨_, sc, ⟨hsc, hv⟩, rfl, hto⟩ => ⟨sc, hsc, hv, hto⟩⟩

private theorem good_advance (hg : Good S sender C keys s) (hlt : s.net.currentRound < rounds)
    (hall : ∀ i : Fin n, i ∉ C → s.net.ready i = true)
    (hnone : findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed
      s.net.injected = none) :
    Good S sender C keys
      ⟨(s.net.onBackdoor rounds .advanceRound).2, s.signed,
        syncSigIdealAdvance sender rounds
          (syncSigVerifiedInjections S sender s.net.pks s.net.currentRound s.net.injected) s.ideal,
        none⟩ := by
  have hidl := syncSigIdealAdvance_eq sender rounds
    (syncSigVerifiedInjections S sender s.net.pks s.net.currentRound s.net.injected) s.ideal
    (hg.roundEq ▸ hlt) (fun i hi => hg.readyEq ▸ hall i (hg.idealCorrupt ▸ hi))
  have hnet : (s.net.onBackdoor rounds .advanceRound).2 =
      { s.net with
        currentRound := s.net.currentRound + 1
        ready := fun _ => false
        outbox := fun _ => ∅
        injected := fun _ => ∅
        prevHonest := honestOutboxPkts C s.net.outbox
        prevInjected := s.net.injected } := by
    simp only [SyncNetState.onBackdoor, hg.netCorrupt, hlt, true_and, ite_eq_left hall]
  rw [hnet, hidl]
  refine ⟨hg.netCorrupt, hg.idealCorrupt, by simp [hg.roundEq], rfl, hg.signedEq,
    fun _ _ => rfl, hg.honestPk, fun i hi _ => hg.honestPkSet i hi (Or.inr (hall i hi)),
    fun _ _ => ⟨by simp, fun _ h => by simp at h⟩, rfl, fun _ _ => rfl, fun _ j => ?_⟩
  ext ch
  simp only [verifiedInbox, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, SyncNetState.prevInbox, SyncSigWordState.prevInbox, Finset.mem_image,
    Finset.mem_filter, Finset.mem_union, mem_honestOutboxPkts_iff, mem_honestOutboxChains_iff,
    hg.idealCorrupt, ← good_advance_inj hg hlt hnone j ch]
  constructor
  · rintro ⟨sc, ⟨⟨p, hp, hsc⟩ | h2, hv⟩, rfl⟩
    · exact Or.inl ⟨p, hp, (hg.honestOutbox p hp).1 ▸ Finset.mem_image_of_mem _ hsc⟩
    · exact Or.inr ⟨sc, h2, hv, rfl⟩
  · rintro (⟨p, hp, hch⟩ | ⟨sc, h2, hv, hto⟩)
    · obtain ⟨sc, hsc, rfl⟩ := Finset.mem_image.mp ((hg.honestOutbox p hp).1.symm ▸ hch)
      exact ⟨sc, ⟨Or.inl ⟨p, hp, hsc⟩, (hg.honestOutbox p hp).2 sc hsc⟩, rfl⟩
    · exact ⟨sc, ⟨Or.inr h2, hv⟩, hto⟩

private theorem good_sendRound (hk : SyncSigKeysOk S κ C keys) (hg : Good S sender C keys s)
    {i : Fin n} (hi : i ∉ C) (rd : ℕ) (chains : Finset (SyncSigChain n (List Bool)))
    (hc : rd = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false)
    {pkts : Finset (SyncSignedChain n)}
    (hpkts : pkts ∈ (signRoundBatch S sender i (keys i).sk s.net.currentRound s.net.pks
      (if s.net.currentRound = 0 then ∅ else s.net.prevInbox i) chains).eval.support) :
    Good S sender C keys
      ⟨((s.net.registerKey i (keys i).pk).onInput rounds i (.sendRound rd pkts)).2,
        syncSigNextSigned S sender rounds C (.inl (i, .sendRound rd chains)) s.net s.signed,
        syncSigNextIdeal S sender rounds C (.inl (i, .sendRound rd chains)) s.net s.ideal,
        none⟩ := by
  rcases hc with ⟨rfl, hlt, hrdy⟩
  set net₁ := s.net.registerKey i (keys i).pk
  have hpk₁ := SyncNetState.registerKey_pks_self_of_or (hg.honestPk i hi)
    (fun h => hg.honestPkSet i hi (Or.inl h))
  obtain ⟨sigs, hsigs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (by simpa only [signRoundBatch, signRoundBatchM, ProbComp.eval_map] using hpkts)
  obtain ⟨hslen, hsver⟩ := mem_support_mapM_sign (hk i hi) _ hsigs
  obtain ⟨himg, hver⟩ := assembleSignedBatch_spec (pks' := net₁.pks)
    (fun h => SyncNetState.registerKey_pks_of_pos h i _) hpk₁ (by simpa using hslen)
    (fun p hp => by
      rw [List.zip_map_left] at hsver
      exact hsver _ (List.mem_map_of_mem hp))
  have hvc := good_validSendChains_eq hg i chains
  have hgr := good_regKey hg i (keys i).pk (fun _ => rfl)
  have hgood : i ∉ s.ideal.corrupt ∧ s.net.currentRound = s.ideal.currentRound ∧
      s.ideal.currentRound < rounds ∧ s.ideal.ready i = false :=
    ⟨hg.idealCorrupt ▸ hi, hg.roundEq, hg.roundEq ▸ hlt, hg.readyEq ▸ hrdy⟩
  simp only [net₁, SyncNetState.onInput, SyncNetState.registerKey_corrupt,
    SyncNetState.registerKey_currentRound, SyncNetState.registerKey_ready, hg.netCorrupt, hi,
    not_false_eq_true, hlt, hrdy, and_self, ↓reduceIte, syncSigNextSigned, syncSigNextIdeal,
    SyncSigWordState.onInput, ite_eq_left hgood]
  refine ⟨rfl, hg.idealCorrupt, hg.roundEq, by simp [hg.readyEq],
    by simp [hg.signedEq, hvc],
    fun j hj => by
      simpa [Function.update_of_ne (fun he : j = i => hi (he ▸ hj))] using hg.corruptNotReady j hj,
    hgr.honestPk, fun j hj hcond => ?_, fun j hj => ?_, hg.idealInjEmpty,
    fun hC j => by simpa using hg.emptyNoInj hC j,
    fun hr j => by
      simpa [SyncNetState.prevInbox, SyncSigWordState.prevInbox] using
        hgr.prevEq (by simpa [net₁] using hr) j⟩
  · rcases eq_or_ne j i with rfl | hne
    · exact hpk₁
    · exact hgr.honestPkSet j hj (by simpa [hne] using hcond)
  · rcases eq_or_ne j i with rfl | hne
    · exact ⟨by simpa [hvc] using himg, by simpa [net₁] using hver⟩
    · simpa [hne] using hgr.honestOutbox j hj

private theorem good_backdoor_step {net signed ideal}
    (hg : Good S sender C keys ⟨net, signed, ideal, none⟩)
    (bq : SyncNetBackQ n (SyncSignedChain n))
    (hl' : ¬ (syncSigNextLatch S sender rounds C (.inr (.inr (.inr (.inr bq)))) net signed
      none).isSome = true) :
    Good S sender C keys ⟨(net.onBackdoor rounds bq).2, signed,
      syncSigNextIdeal S sender rounds C (.inr (.inr (.inr (.inr bq)))) net ideal, none⟩ := by
  cases bq with
  | inspectKey _ | inspectParty _ => simpa [syncSigNextIdeal, SyncNetState.onBackdoor] using hg
  | inject j pkt =>
    dsimp only [SyncNetState.onBackdoor, syncSigNextIdeal]
    split_ifs with hc
    · exact ⟨hg.netCorrupt, hg.idealCorrupt, hg.roundEq, hg.readyEq, hg.signedEq,
        hg.corruptNotReady, hg.honestPk, hg.honestPkSet, hg.honestOutbox, hg.idealInjEmpty,
        fun hC => absurd (hg.netCorrupt ▸ hc.1) (by simp [hC]), hg.prevEq⟩
    · simpa using hg
  | advanceRound =>
    by_cases hc : net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ C → net.ready i = true
    · have hcor : net.corrupt = C := hg.netCorrupt
      have hall : ∀ i : Fin n, i ∉ net.corrupt → net.ready i = true := by simpa [hcor] using hc.2
      simp only [syncSigNextIdeal, ite_eq_left hc]
      exact good_advance hg hc.1 hc.2 (Option.not_isSome_iff_eq_none.mp <| by
        simpa [syncSigNextLatch, hc.1, ite_eq_left hall] using hl')
    · have hcor : net.corrupt = C := hg.netCorrupt
      have hno : ¬ (net.currentRound < rounds ∧
          ∀ i : Fin n, i ∉ net.corrupt → net.ready i = true) := by simpa [hcor] using hc
      simp only [syncSigNextIdeal, SyncNetState.onBackdoor, ite_eq_right hc, ite_eq_right hno]
      exact hg

private theorem supp_pure_snd {α β : Type} {a b : α} {x y : β} {m : ProbComp (α × β)}
    (hm : (a, x) ∈ m.eval.support) (hp : m = pure (b, y)) : x = y :=
  (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (by simpa [hp] using hm))).2

private theorem good_net_party {net signed ideal}
    (hg : Good S sender C keys ⟨net, signed, ideal, none⟩) (i : Fin n)
    (x : SyncNetIn (SyncSignedChain n)) {r net'}
    (hr : (r, net') ∈ (syncSigRoutedProtoStep S sender rounds C keys
      (.inr (.inr (.inr (.inl (i, x))))) net).eval.support) :
    Good S sender C keys ⟨net', signed, ideal, none⟩ := by
  by_cases hi : i ∈ C
  · cases x with
    | registerKey pk =>
      exact supp_pure_snd hr (b := .inr (.inr (.inl (some .ack))))
        (y := net.registerKey i pk) (by simp [syncSigRoutedProtoStep, syncSigProtocolStep,
          routedPure_inl, hi, SyncNetState.onInput]) ▸ good_regKey hg i pk (absurd hi)
    | readInbox =>
      exact supp_pure_snd hr (b := .inr (.inr (.inl (some (.inbox net.currentRound
        (net.ready i) net.pks (if net.currentRound = 0 then ∅ else net.prevInbox i)))))) (y := net)
        (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, routedPure_inl, hi,
          SyncNetState.onInput]) ▸ hg
    | sendRound _ _ =>
      have hcor : net.corrupt = C := hg.netCorrupt
      exact supp_pure_snd hr (b := .inr (.inr (.inl (some .ack)))) (y := net) (by simp
        [syncSigRoutedProtoStep, syncSigProtocolStep, routedPure_inl, hi, SyncNetState.onInput,
          hcor]) ▸ hg
  · exact supp_pure_snd hr (b := .inr (.inr (.inl none))) (y := net)
      (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, routedPure_inl, hi]) ▸ hg

private theorem good_net_step {net signed ideal}
    (hg : Good S sender C keys ⟨net, signed, ideal, none⟩) (nq : SyncSigFullNetQ n) {r net'}
    (hr : (r, net') ∈ (syncSigRoutedProtoStep S sender rounds C keys (.inr (.inr nq))
      net).eval.support)
    (hl' : ¬ (syncSigNextLatch S sender rounds C (.inr (.inr nq)) net signed none).isSome = true) :
    Good S sender C keys ⟨net', signed,
      syncSigNextIdeal S sender rounds C (.inr (.inr nq)) net ideal, none⟩ := by
  rcases nq with ⟨⟨i⟩⟩ | ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · exact supp_pure_snd hr (b := .inr (.inl .ack)) (y := net)
        (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, hi]) ▸ hg
    exact supp_pure_snd hr (b := .inr (.inl .ack)) (y := net.registerKey i (keys i).pk)
      (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, hi]) ▸
      good_regKey hg i (keys i).pk (fun _ => rfl)
  · exact good_net_party hg i x hr
  · exact supp_pure_snd hr (b := .inr (.inr (.inr (net.onBackdoor rounds bq).1)))
      (y := (net.onBackdoor rounds bq).2) (by simp [syncSigRoutedProtoStep, syncSigProtocolStep,
        routedPure_inr]) ▸ good_backdoor_step hg bq hl'

private theorem good_party_step (hk : SyncSigKeysOk S κ C keys) {net signed ideal}
    (hg : Good S sender C keys ⟨net, signed, ideal, none⟩) (i : Fin n)
    (x : SyncSigIn n (List Bool)) {r net'}
    (hr : (r, net') ∈ (syncSigRoutedProtoStep S sender rounds C keys (.inl (i, x))
      net).eval.support) :
    Good S sender C keys ⟨net', syncSigNextSigned S sender rounds C (.inl (i, x)) net signed,
      syncSigNextIdeal S sender rounds C (.inl (i, x)) net ideal, none⟩ := by
  by_cases hi : i ∈ C
  · cases x <;> simpa [syncSigNextSigned, syncSigNextIdeal, hi,
      supp_pure_snd hr (b := none) (y := net)
        (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, hi])] using hg
  cases x with
  | readInbox =>
    simpa [syncSigNextSigned, syncSigNextIdeal, hi, SyncSigWordState.onInput, supp_pure_snd hr
      (b := some (.inbox net.currentRound ((verifiedInbox S sender net.pks net.currentRound
        (if net.currentRound = 0 then ∅ else net.prevInbox i)).image SyncSignedChain.toChain)))
      (y := net) (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, hi])] using hg
  | sendRound rd chains =>
    by_cases hc : rd = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
    · simp only [syncSigRoutedProtoStep, syncSigProtocolStep, hi, ↓reduceIte, hc, and_self,
        ProbComp.eval_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_, ⟨pkts, hpkts, h1⟩, h2⟩ := hr
      rw [← (Prod.mk.inj h2).2, ← h1]
      simpa [← hc.1] using good_sendRound hk hg hi rd chains hc hpkts
    simpa [syncSigNextSigned, syncSigNextIdeal, hi, hc, (good_send_inactive hg hc).2,
      supp_pure_snd hr (b := some .ack) (y := net)
        (by simp [syncSigRoutedProtoStep, syncSigProtocolStep, hi, hc])] using hg

/-- Under `SyncSigKeysOk`, every activation of `syncSigRealStep` that starts and ends unlatched
preserves `SyncSigJointGood`. -/
theorem syncSigRealStep_preserves_good (hk : SyncSigKeysOk S κ C keys)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (s : SyncSigJointState n) (hg : SyncSigJointGood S sender C keys s)
    (hl : ¬ s.latch.isSome = true)
    (a : SyncSigExecSpec n q) (s' : SyncSigJointState n)
    (hm : (a, s') ∈ (syncSigRealStep S sender rounds C keys q s).support)
    (hl' : ¬ s'.latch.isSome = true) : SyncSigJointGood S sender C keys s' := by
  obtain ⟨net, signed, ideal, latch⟩ := s
  obtain rfl : latch = none := Option.not_isSome_iff_eq_none.mp hl
  obtain ⟨⟨r, net'⟩, hr, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj heq
  rcases q with ⟨i, x⟩ | _ | nq
  · simpa [syncSigNextLatch] using good_party_step hk hg i x hr
  · simpa [syncSigNextSigned, syncSigNextIdeal, syncSigNextLatch,
      supp_pure_snd hr (by rfl)] using hg
  · have hlt : syncSigNextLatch S sender rounds C (.inr (.inr nq)) net signed none = none :=
      Option.not_isSome_iff_eq_none.mp hl'
    simpa [syncSigNextSigned, hlt] using good_net_step hg nq hr hl'

private theorem eval_exec_eq_joint_of_map (M : Machine OracleSpec.empty (SyncSigExecSpec n))
    (step : (Fin n → SyncSigKeyPair) → (q : ExecQ n) → StateT (SyncSigJointState n) PMF
      (SyncSigExecSpec n q)) (proj : (Fin n → SyncSigKeyPair) → SyncSigJointState n → M.State)
    (hinit : M.init.eval =
      (sampleHonestKeys S n κ C).eval.map fun k => proj k (syncSigJointInit C))
    (hstep : ∀ k q (s : SyncSigJointState n),
      (step k q s).map (Prod.map id (proj k)) = Machine.closeEval ((M.handle q).run (proj k s)))
    (P : ProbOracleComp (SyncSigExecSpec n) Bool) :
    (M.run P).eval = (sampleHonestKeys S n κ C).eval.bind fun k =>
      (ProbOracleComp.runWith (step k) P (syncSigJointInit C)).map Prod.fst := by
  rw [Machine.eval_run_eq_bind_closeEval]
  refine (congrArg (fun μ : PMF M.State => μ.bind fun s =>
    (Machine.closeEval (M.runFrom P s)).map Prod.fst) hinit).trans
      ((PMF.bind_map _ _ _).trans (congrArg (PMF.bind _) (funext fun k => ?_)))
  have hmap := ProbOracleComp.runWith_map_state (step k)
    (fun q (t : M.State) => Machine.closeEval ((M.handle q).run t)) (proj k) (hstep k) P
    (syncSigJointInit C)
  exact (congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom M P _).trans hmap.symm)).trans
    (PMF.map_comp _ _ _)

end UntilBad

/-- Identical-until-bad coupling: for every supported honest key tuple, `syncSigRealStep` and
`syncSigIdealStep` are close within the forgery-latch probability of `syncSigFrozenStep`. -/
theorem closeTo_syncSigReal_ideal {n rounds κ : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {C : Finset (Fin n)} {keys : Fin n → SyncSigKeyPair} (hk : SyncSigKeysOk S κ C keys)
    (P : ProbOracleComp (SyncSigExecSpec n) Bool) :
    CloseTo
      ((ProbOracleComp.runWith (syncSigRealStep S sender rounds C keys) P
        (syncSigJointInit C)).map Prod.fst)
      ((ProbOracleComp.runWith (syncSigIdealStep S sender rounds C keys) P
        (syncSigJointInit C)).map Prod.fst)
      ((ProbOracleComp.runWith (syncSigFrozenStep S sender rounds C keys) P
        (syncSigJointInit C)).toOuterMeasure {x | x.2.latch.isSome = true}) := by
  have hi₀ : SyncSigJointGood S sender C keys (syncSigJointInit C) :=
    SyncSigJointGood.init S sender C keys
  have habs : ∀ q s, s.latch.isSome = true →
      ∀ x ∈ (syncSigRealStep S sender rounds C keys q s).support, x.2.latch.isSome = true :=
    fun _ _ hs _ hx => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      simp [syncSigNextLatch, hs]
  have hiub := (⟨fun _ s (hs : ¬ s.latch.isSome = true) _ _ _ => by simp [syncSigFrozenStep, hs],
    habs, fun _ s (hs : s.latch.isSome = true) _ hx =>
      (PMF.mem_support_pure_iff _ _).mp (by simpa [syncSigFrozenStep, hs] using hx) ▸ hs⟩ :
    OracleComp.IdenticalUntilBad (syncSigRealStep S sender rounds C keys)
      (syncSigFrozenStep S sender rounds C keys) (fun s => s.latch.isSome = true)).probOracleComp
  rw [← hiub.bad_eq P (syncSigJointInit C)]
  exact (ProbOracleComp.closeTo_runWith_of_untilBad_inv (syncSigRealStep S sender rounds C keys)
    (syncSigIdealStep S sender rounds C keys) (Good S sender C keys)
    (fun s => s.latch.isSome = true) (syncSigRealStep_preserves_good hk) habs
    (fun q s hg _ _ _ _ => by rw [syncSigRealStep_eq_syncSigIdealStep hg q])
    P hi₀ (by simp [syncSigJointInit])).map Prod.fst

/-- Real-world execution of `syncSigProtocol` with `dummyAdversary` equals running
`syncSigRealStep` over `sampleHonestKeys`. -/
theorem eval_exec_syncSigReal_eq_joint {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n)) (z : List Bool) :
    (exec (syncSigProtocol S n sender rounds) (dummyAdversary n _ _) C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith (syncSigRealStep S sender rounds C keys) (Z κ z)
          (syncSigJointInit C)).map Prod.fst :=
  (congrArg ProbComp.eval (exec_dummyAdversary _ C Z κ z)).trans <| eval_exec_eq_joint_of_map
    (corruptRouter C (syncSigProtocol S n sender rounds κ C))
    (syncSigRealStep S sender rounds C) (fun k s => ((k, s.net) : SyncSigProtoState n))
    ((congrArg ProbComp.eval (syncSigProtocol_init_eq S sender rounds κ C)).trans
      (ProbComp.eval_map _ _))
    (fun k q s => Eq.trans (by
      simp only [syncSigRealStep, PMF.map_comp, Function.comp_def]
      rfl)
      (closeEval_corruptRouter_syncSigProtocol S sender rounds κ C q (k, s.net)).symm)
    (Z κ z)

/-- Ideal-world execution of `fSyncSigWord` with `syncSigSim` equals running `syncSigIdealStep`
over `sampleHonestKeys`. -/
theorem eval_exec_syncSigIdeal_eq_joint {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n)) (z : List Bool) :
    (exec (fSyncSigWord n sender rounds).toProtocol (syncSigSim S n sender rounds) C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith (syncSigIdealStep S sender rounds C keys) (Z κ z)
          (syncSigJointInit C)).map Prod.fst := by
  rw [eval_exec_fSyncSigWord_syncSigSim]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  have hmap := ProbOracleComp.runWith_map_state
    (syncSigIdealStep S sender rounds C keys)
    (fun q (t : SyncNetState n (SyncSignedChain n) × SyncSigWordState n) =>
      (syncSigEagerStep S sender rounds C keys q t.1 t.2).eval)
    (fun s : SyncSigJointState n => (s.net, s.ideal))
    (fun _ _ => by
      simp only [syncSigIdealStep, PMF.map_comp, Function.comp_def]
      change PMF.map id _ = _
      simp only [PMF.map_id])
    (Z κ z) (syncSigJointInit C)
  exact (congrArg (PMF.map Prod.fst) hmap.symm).trans (PMF.map_comp _ _ _)

end Cslib.Crypto.Protocols.UC

end
