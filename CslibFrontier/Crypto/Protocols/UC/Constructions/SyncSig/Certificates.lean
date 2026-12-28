/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.StateCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Protocols.UC.PPT.LowerPi
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certificates for `syncSigProtocol` and `syncSigSim`

Certifies the concrete `WordSignatureScheme`-based protocol `syncSigProtocol`, its straight-line
lazy-signing simulator `syncSigSim`, and the composed simulator `compSim (syncSigSim ...) A` for
every `SteadyAdversaryAdmissible` adversary `A` as uniform strict polynomial time for every fixed
party count `n ≥ 1`, `sender : Fin n`, and round count `rounds : ℕ` (`#1212`).

## Scope and model boundaries

* **Intermediate step of `#1212`.** This module certifies efficiency only; it does **not** prove the
  multi-user EUF-CMA forger reduction, `Computational.EmulatesOn`, `BoundedEmulation`, or
  `Realizes` (the EUF-CMA reduction and profile-restricted emulation theorem follow in a separate
  step).
* **Fixed `n` and `rounds`, exponential padding factor.** Both certificates use
  `encSyncSigSimPadded` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/StateCodec.lean`,
  whose implicit growth factor `syncSigStepFactor n ^ syncNetMaxSteps n rounds` is exponential in
  `n * rounds` (constant in `κ`, `replyBound`, request length, and state length).
* **Adversary class and word-port model.** `isPPT_compSim_syncSigSim` restricts to
  `SteadyAdversaryAdmissible` adversaries (`#5293`) in this library's static-corruption,
  pull-based, reply-bounded word-port model (`#10521`). No `of_finite` or `Decoder.finite` is used
  on payloads, keys, or signatures; no equivalence with interactive Turing machine UC [Canetti2020]
  is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSyncSigSimCtx`: framed encoding of a `PPTParam` and unpadded
  `SyncSigSimState` activation context.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_syncSigProtocolStep_party`,
  `Cslib.Crypto.Protocols.UC.isOraclePPTOn_syncSigProtocolStep_net`,
  `Cslib.Crypto.Protocols.UC.isOraclePPTOn_syncSigSim_handle`: unpadded single-activation strict
  oracle-PPT certificates reused by the multi-session certificates.
* `Cslib.Crypto.Protocols.UC.syncSigProtocol_isPPT`: uniform strict-PPT certificate for
  `syncSigProtocol`.
* `Cslib.Crypto.Protocols.UC.syncSigSim_isPPT`: uniform strict-PPT certificate for `syncSigSim`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_syncSigSim`: strict-PPT closure of
  `compSim (syncSigSim ...) A` for every `SteadyAdversaryAdmissible` adversary `A`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: UC polynomial-time
  context (the word-model certificates here are original library infrastructure).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Shared activation-context records and branch-lifting helpers -/

private structure SimCtx (m : ℕ) where
  param : PPTParam (m + 1)
  st : SyncSigSimState (m + 1)

private structure SimPartyCtx (m : ℕ) where
  param : PPTParam (m + 1)
  st : SyncSigSimState (m + 1)
  i : Fin (m + 1)

private structure SimViewCtx (m : ℕ) where
  param : PPTParam (m + 1)
  st : SyncSigSimState (m + 1)
  views : Fin (m + 1) → SyncSigPartyView (m + 1)

noncomputable section

/-- Framed binary encoding of a `PPTParam (m + 1)` paired with an unpadded
`SyncSigSimState (m + 1)` activation context. -/
abbrev encSyncSigSimCtx (m : ℕ) :
    PPTParam (m + 1) × SyncSigSimState (m + 1) ↪ List Bool :=
  encProd (encPPTParam (m + 1)) (encSyncSigSimRaw m)

private enc_structure encSimCtx (m : ℕ) : SimCtx m where
  param : (encPPTParam (m + 1)), st : (encSyncSigSimRaw m)

private enc_structure encSimPartyCtx (m : ℕ) : SimPartyCtx m where
  param : (encPPTParam (m + 1)), st : (encSyncSigSimRaw m), i : (encFinEnum (Fin (m + 1)))

private enc_structure encSimViewCtx (m : ℕ) : SimViewCtx m where
  param : (encPPTParam (m + 1)), st : (encSyncSigSimRaw m),
  views : (encFinFn (m + 1) (encSyncSigPartyView m))

private abbrev idealIface (n : ℕ) [NeZero n] :
    WordInterface (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) :=
  WordInterface.net (syncSigIdealNetPort n)

private abbrev encSimOut (m : ℕ) : SyncSigRealR (m + 1) × SyncSigSimState (m + 1) ↪ List Bool :=
  encProd (syncSigRealNetPort (m + 1)).reply (encSyncSigSimRaw m)

private theorem lift_sim_branch {Op Q R S₂ : Type} {m : ℕ} [DecidableEq Op]
    {ePad : S₂ ↪ List Bool} {eQ : Q ↪ List Bool} {eR : R ↪ List Bool}
    {toRaw : S₂ → SyncSigSimState (m + 1)} {ofRaw : SyncSigSimState (m + 1) → S₂}
    {f : SimCtx m × Q → FunctionOracleComp Op (R × SyncSigSimState (m + 1))}
    (hto : ComputableInPolyTime toRaw ePad (encSyncSigSimRaw m))
    (hof : ComputableInPolyTime ofRaw (encSyncSigSimRaw m) ePad)
    (hf : IsOraclePPTOn (encProd (encSimCtx m) eQ) (encProd eR (encSyncSigSimRaw m)) f) :
    IsOraclePPTOn (encProd (encProd (encPPTParam (m + 1)) ePad) eQ) (encProd eR ePad) fun x =>
      (fun r => (r.1, ofRaw r.2)) <$> f (⟨x.1.1, toRaw x.1.2⟩, x.2) :=
  (hf.preprocess (by
    have _ := hto.comp (ComputableInPolyTime.fst (encProd (encPPTParam (m + 1)) ePad) eQ).snd'
    realize_ppt)).map ((ComputableInPolyTime.fst eR _).prod (hof.comp (.snd eR _)))

private theorem of_party_ctx {Op X Y : Type} {m : ℕ} [DecidableEq Op]
    {eX : X ↪ List Bool} {eY : Y ↪ List Bool}
    {f : SimPartyCtx m × X → FunctionOracleComp Op Y}
    (hf : IsOraclePPTOn (encProd (encSimPartyCtx m) eX) eY f) :
    IsOraclePPTOn (encProd (encSimCtx m) (encProd (encFinEnum (Fin (m + 1))) eX)) eY fun x =>
      f (⟨x.1.param, x.1.st, x.2.1⟩, x.2.2) :=
  hf.preprocess (by realize_ppt)

private theorem cpt_publishKey_state (m : ℕ) :
    ComputableInPolyTime (fun x : SimCtx m × SyncSigNetQ (m + 1) =>
        let i := syncSigNetQEquiv (m + 1) x.2
        if i ∈ x.1.param.corrupted then x.1.st
        else { x.1.st with net := x.1.st.net.registerKey i (x.1.st.keys i).pk })
      (encProd (encSimCtx m) (syncSigProtoNetPort (m + 1)).query) (encSyncSigSimRaw m) := by
  have hi : ComputableInPolyTime (fun x : SimCtx m × SyncSigNetQ (m + 1) =>
      syncSigNetQEquiv (m + 1) x.2)
      (encProd (encSimCtx m) (syncSigProtoNetPort (m + 1)).query) (encFinEnum (Fin (m + 1))) :=
    (ComputableInPolyTime.of_eq (f := syncSigNetQEquiv (m + 1))
      (encIn := (syncSigProtoNetPort (m + 1)).query) (encOut := encFinEnum (Fin (m + 1)))
      fun _ => rfl).comp (.snd _ _)
  exact ComputableInPolyTime.ite_decide (computable_finset_mem (by realize_ppt) hi)
    (by realize_ppt) (by realize_ppt)

private theorem cpt_sim_pad_unpad (m rounds cS dS : ℕ) :
    ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
        (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS) ∧
      ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
        (encSyncSigSimPadded m rounds cS dS) (encSyncSigSimRaw m) :=
  computable_syncSigPadded_pad_unpad (encSyncSigSimRaw m) SyncSigSimState.keys SyncSigSimState.net
    rounds cS dS (by realize_ppt) (by realize_ppt)

private abbrev simPaddedDec {m rounds cS dS : ℕ}
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    Decoder (encSyncSigSimPadded m rounds cS dS) :=
  syncSigPaddedDecoder (encSyncSigSimRaw m) SyncSigSimState.keys SyncSigSimState.net
    (syncSigSimRawDecoder m) rounds cS dS hpad

private theorem polyBounded_decodeQuery {n : ℕ} {Q R : Type} (port : WordPort Q R) :
    PolyBounded (fun pair : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits pair).length)
      (fun pair => (port.query (port.queryDecoder.decode pair.2)).length) :=
  port.queryDecoder.computableInPolyTime.polyBounded_length.comp (g := Prod.snd)
    (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length

/-! ### Strict-PPT certificate for `syncSigProtocol` -/

private theorem oppt_proto_readInbox {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (Operation := Empty) (encSimPartyCtx m)
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigSimRaw m)) fun c =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep S sender rounds c.param.corrupted (.inl (c.i, .readInbox))
            (c.st.keys, c.st.net)) := by
  have _ : ComputableInPolyTime (syncSigOutEquiv (m + 1)).symm
      (encSilentOption (encProd encNat (encChainSet (m + 1))))
      (syncSigInPort (m + 1)).reply := .of_eq fun _ => by simp [syncSigInPort]
  have _ := computable_sortedFinset_image (encB := encSyncSigChain (m + 1))
    (f := fun _ => SyncSignedChain.toChain)
    (computable_verifiedInbox S sender (eg := encSimPartyCtx m) (pks := fun c => c.st.net.pks)
      (curR := fun c => c.st.net.currentRound) (prev := fun c => c.st.net.prevInbox c.i)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (by realize_ppt)
  have hfn : ComputableInPolyTime (fun c : SimPartyCtx m =>
      if c.i ∈ c.param.corrupted then (none, c.st)
      else (some ((syncSigOutEquiv (m + 1)).symm (some (c.st.net.currentRound,
        (verifiedInbox S sender c.st.net.pks c.st.net.currentRound
          (c.st.net.prevInbox c.i)).image SyncSignedChain.toChain))), c.st))
      (encSimPartyCtx m) (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigSimRaw m)) :=
    ComputableInPolyTime.ite_decide (computable_finset_mem (by realize_ppt) (by realize_ppt))
      (by realize_ppt) (by realize_ppt)
  exact hfn.isOraclePPTOn.of_eq fun c => by
    dsimp only [syncSigOutEquiv, Equiv.coe_fn_symm_mk, syncSigProtocolStep]
    rw [verifiedInbox_ite_zero]
    split_ifs <;> rfl

private theorem oppt_proto_sendRound {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (Operation := Empty)
      (encProd (encSimPartyCtx m) (encProd encNat (encChainSet (m + 1))))
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigSimRaw m)) fun z =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep S sender rounds z.1.param.corrupted
            (.inl (z.1.i, .sendRound z.2.1 z.2.2)) (z.1.st.keys, z.1.st.net)) := by
  let eOut := encProd (syncSigPartyPort (m + 1)).reply (encSyncSigSimRaw m)
  let eS := encProd (encSimPartyCtx m) (encProd encNat (encChainSet (m + 1)))
  have hbatch := (isPPTOn_signRoundBatch S sender).preprocess (input := eS)
    (prepare := fun z => ⟨z.1.i, (z.1.st.keys z.1.i).sk, z.1.st.net.currentRound,
      z.1.st.net.pks, z.1.st.net.prevInbox z.1.i, z.2.2⟩) (by realize_ppt)
  have hgo : IsPPTOn eS eOut fun z =>
      (fun pkts => (some SyncSigOut.ack, ({
        keys := z.1.st.keys
        net := ((z.1.st.net.registerKey z.1.i (z.1.st.keys z.1.i).pk).onInput rounds z.1.i
          (.sendRound z.2.1 pkts)).2 } : SyncSigSimState (m + 1)))) <$>
        signRoundBatch S sender z.1.i (z.1.st.keys z.1.i).sk z.1.st.net.currentRound
          z.1.st.net.pks (z.1.st.net.prevInbox z.1.i) z.2.2 :=
    hbatch.map_with ((ComputableInPolyTime.const _).prod (by realize_ppt))
  have hall := IsPPTOn.ite
    (condition := fun z : SimPartyCtx m × (ℕ × Finset (SyncSigChain (m + 1) (List Bool))) =>
      z.1.i ∈ z.1.param.corrupted)
    (computable_finset_mem (encIn := eS) (by realize_ppt) (by realize_ppt))
    (show ComputableInPolyTime (fun z => (none, z.1.st)) eS eOut by realize_ppt).isPPTOn
    (IsPPTOn.ite
      (condition := fun z => z.2.1 = z.1.st.net.currentRound ∧
        z.1.st.net.currentRound < rounds ∧ z.1.st.net.ready z.1.i = false)
      (by realize_ppt) hgo
      (show ComputableInPolyTime (fun z => (some SyncSigOut.ack, z.1.st)) eS eOut by
        realize_ppt).isPPTOn)
  exact (hall.isOraclePPTOn (Operation := Empty)).of_eq fun ⟨c, r, chs⟩ => by
    dsimp only [syncSigProtocolStep, syncSigProtoSimEquiv]
    simp only [signRoundBatch]
    rw [signRoundBatchM_congr_pks S sender c.i _ c.st.net.currentRound
      (pks₂ := c.st.net.pks) (prev₂ := c.st.net.prevInbox c.i)
      (fun hp => ⟨rfl, ite_eq_right (Nat.ne_of_gt hp)⟩)]
    split_ifs <;> simp [Functor.map_map]

private theorem oppt_proto_party {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (Operation := Empty)
      (encProd (encSimCtx m) (syncSigPartyPort (m + 1)).query)
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigSimRaw m)) fun x =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep S sender rounds x.1.param.corrupted (.inl x.2)
            (x.1.st.keys, x.1.st.net)) :=
  of_party_ctx (Op := Empty) (f := fun z =>
    ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
      syncSigProtocolStep S sender rounds z.1.param.corrupted (.inl (z.1.i, z.2))
        (z.1.st.keys, z.1.st.net)))
    (IsOraclePPTOn.transport_snd (eb := (syncSigInPort (m + 1)).query)
      (eb' := encSilentOption (encProd encNat (encChainSet (m + 1))))
      (syncSigInEquiv (m + 1)) (.of_eq fun _ => rfl)
      (IsOraclePPTOn.of_option_snd (oppt_proto_readInbox S sender rounds)
        (oppt_proto_sendRound S sender rounds)))

private theorem oppt_proto_net {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (Operation := Empty)
      (encProd (encSimCtx m) (syncSigFullNetPort (m + 1)).query)
      (encProd (syncSigFullNetPort (m + 1)).reply (encSyncSigSimRaw m)) fun x =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep S sender rounds x.1.param.corrupted (.inr x.2)
            (x.1.st.keys, x.1.st.net)) := by
  refine IsOraclePPTOn.of_sum_snd ?_ ?_
  · refine ((ComputableInPolyTime.const (Sum.inl SyncSigNetR.ack : SyncSigFullNetR (m + 1))).prod
      (cpt_publishKey_state m)).isOraclePPTOn.of_eq fun ⟨_, ⟨_⟩⟩ => ?_
    dsimp only [syncSigProtocolStep, syncSigNetQEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  · have hres := (computable_syncNet_routed (m := m) rounds).comp
      ((show ComputableInPolyTime (fun x : SimCtx m × _ => (x.1.param.corrupted, x.1.st.net))
        (encProd (encSimCtx m) (encSyncNetRoutedQ (m + 1))) _ by realize_ppt).prod (.snd _ _))
    exact (((ComputableInPolyTime.sumInr (syncSigProtoNetPort (m + 1)).reply
      (encSyncNetRoutedR (m + 1))).comp hres.fst').prod (by
        have _ := hres.snd'
        dsimp only [syncSigProtoSimEquiv, Equiv.coe_fn_mk]
        realize_ppt)).isOraclePPTOn.of_eq fun _ => rfl

/-- Single party-port activation of `syncSigProtocolStep` is uniform strict oracle PPT over the
unpadded `encSyncSigSimRaw` state encoding (with no oracle calls). -/
theorem isOraclePPTOn_syncSigProtocolStep_party {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) :
    IsOraclePPTOn (Operation := Empty)
      (encProd (encSyncSigSimCtx m) (syncSigPartyPort (m + 1)).query)
      (encProd (syncSigPartyPort (m + 1)).reply (encSyncSigSimRaw m)) fun x =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep S sender rounds x.1.1.corrupted (.inl x.2)
            (x.1.2.keys, x.1.2.net)) :=
  (oppt_proto_party S sender rounds).preprocess
    (prepare := fun x : (PPTParam (m + 1) × SyncSigSimState (m + 1)) × _ =>
      (⟨x.1.1, x.1.2⟩, x.2)) (by realize_ppt)

/-- Single network-port activation of `syncSigProtocolStep` is uniform strict oracle PPT over the
unpadded `encSyncSigSimRaw` state encoding (with no oracle calls). -/
theorem isOraclePPTOn_syncSigProtocolStep_net {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (rounds : ℕ) :
    IsOraclePPTOn (Operation := Empty)
      (encProd (encSyncSigSimCtx m) (syncSigFullNetPort (m + 1)).query)
      (encProd (syncSigFullNetPort (m + 1)).reply (encSyncSigSimRaw m)) fun x =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep S sender rounds x.1.1.corrupted (.inr x.2)
            (x.1.2.keys, x.1.2.net)) :=
  (oppt_proto_net S sender rounds).preprocess
    (prepare := fun x : (PPTParam (m + 1) × SyncSigSimState (m + 1)) × _ =>
      (⟨x.1.1, x.1.2⟩, x.2)) (by realize_ppt)

private theorem proto_word_branch {m rounds cS dS : ℕ} {Q R ch : Type} [Finite ch]
    (port : WordPort Q R)
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS))
    (hunpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimPadded m rounds cS dS) (encSyncSigSimRaw m))
    (step : Finset (Fin (m + 1)) → Q → SyncSigProtoState (m + 1) →
      ProbComp (R × SyncSigProtoState (m + 1)))
    (hf : IsOraclePPTOn (Operation := Empty) (encProd (encSimCtx m) port.query)
      (encProd port.reply (encSyncSigSimRaw m)) fun x =>
        ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          step x.1.param.corrupted x.2 (x.1.st.keys, x.1.st.net))) :
    let dProto := (simPaddedDec hpad).mapEquiv (syncSigProtoSimEquiv (m + 1))
    IsOraclePPTOn (Operation := Empty)
      (encHandlerCall (encPPTParam (m + 1)) (encFinite ch) encBits)
      (encProd encBits encBits) fun x =>
        (fun r => (port.reply r.1, (WordCodec.ofDecoder dProto).enc r.2)) <$>
          ProbOracleComp.sample (step x.1.corrupted (port.queryDecoder.decode (Prod.snd x.2.1))
            (dProto.decode x.2.2)) := by
  intro dProto
  let eqv := syncSigProtoSimEquiv (m + 1)
  let eProto := eqv.toEmbedding.trans (encSyncSigSimPadded m rounds cS dS)
  have hto : ComputableInPolyTime eqv eProto (encSyncSigSimRaw m) :=
    hunpad.comp (.of_eq fun _ => rfl)
  have hof : ComputableInPolyTime eqv.symm (encSyncSigSimRaw m) eProto :=
    (ComputableInPolyTime.of_eq (f := eqv.symm) (encIn := encSyncSigSimPadded m rounds cS dS)
      (encOut := eProto) fun _ => rfl).comp hpad
  refine (PPTCertificate.ofDecoder_branch (iI := WordInterface.empty) dProto port
    (lift_sim_branch hto hof hf)).of_eq fun _ => ?_
  exact (congrArg (_ <$> ·) ((congrArg (_ <$> ·) (ProbOracleComp.sample_map _ _)).trans
    (Functor.map_map _ _ _))).trans (Functor.map_map _ _ _)

private theorem proto_lowerWith_handle {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (p : PPTParam n) (q) (t : SyncSigProtoState n) :
    ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((syncSigProtocol S n sender rounds p.secParam p.corrupted).handle q).run t) =
      ProbOracleComp.sample (syncSigProtocolStep S sender rounds p.corrupted q t) :=
  (congrArg _ (syncSigProtocol_handle_eq S sender rounds p.secParam p.corrupted q t)).trans
    (ProbOracleComp.lowerWith_sample _ _ _)

private theorem proto_init_enc_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n)) (enc : SyncSigSimState n → List Bool) :
    enc <$> ((fun keys => ({ keys := keys, net := { corrupt := C } } : SyncSigSimState n)) <$>
        sampleHonestKeys S n κ C) =
      (fun s : SyncSigProtoState n => enc (syncSigProtoSimEquiv n s)) <$>
        (syncSigProtocol S n sender rounds κ C).init :=
  let g : SyncSigProtoState n → List Bool := fun s => enc (syncSigProtoSimEquiv n s)
  (Functor.map_map _ _ _).trans
    ((Functor.map_map (fun keys => ((keys, { corrupt := C }) : SyncSigProtoState n)) g
      (sampleHonestKeys S n κ C)).symm.trans
      (congrArg (g <$> ·) (syncSigProtocol_init_eq S sender rounds κ C).symm))

/-- For every fixed `n ≥ 1`, `sender : Fin n`, and `rounds : ℕ`, `syncSigProtocol S n sender rounds`
is uniform strict PPT over `(syncSigPartyPort n, syncSigFullNetPort n)`. The implicit
potential-padding growth factor is exponential in `n * rounds` (constant in `κ` and request
length). -/
theorem syncSigProtocol_isPPT (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) :
    (syncSigProtocol S n sender rounds).IsPPT (syncSigPartyPort n) (syncSigFullNetPort n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨cS, dS, hsign⟩ := S.sign_ppt.length_le
    obtain ⟨hpad, hunpad⟩ := cpt_sim_pad_unpad m rounds cS dS
    let dProto := (simPaddedDec hpad).mapEquiv (syncSigProtoSimEquiv (m + 1))
    let party := syncSigPartyPort (m + 1)
    let netP := syncSigFullNetPort (m + 1)
    let iE := WordInterface.protocol party netP
    let qBound (w : List Bool) := (party.query (party.queryDecoder.decode w)).length +
      (netP.query (netP.queryDecoder.decode w)).length
    have hqP := (polyBounded_decodeQuery (n := m + 1) party).add (polyBounded_decodeQuery netP)
    have hlow := proto_lowerWith_handle S sender rounds
    refine ⟨{
      codec := fun _ _ => WordCodec.ofDecoder dProto
      init := (isPPTOn_syncSigSimInit S m rounds cS dS hpad).congr fun p =>
        congrArg ProbComp.eval (proto_init_enc_eq S sender rounds p.secParam p.corrupted
          (encSyncSigSimPadded m rounds cS dS))
      normalize := WordCodec.computable_normalize_ofDecoder dProto
      growth := fun _ w => syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
        (8 * syncSigBatchExtra (m + 1) cS dS (qBound w) + 16 * qBound w + 8 * (m + 2) + 16)
      growth_poly := by
        dsimp only [syncSigBatchExtra]
        growth_poly [hqP]
      handle := ?_
      preserve := fun p req s _ hres => ?_ }⟩
    · refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
        (tag := fun x : PPTParam (m + 1) × (iE.Channel × List Bool) × List Bool => Prod.fst x.2.1)
        (branch := fun c x => wordHandle (syncSigProtocol S (m + 1) sender rounds)
          WordInterface.empty iE (fun _ _ => WordCodec.ofDecoder dProto)
          x.1 (c, Prod.snd x.2.1) x.2.2)
        (by
          unfold encHandlerCall
          realize_ppt) ?_
      rintro (⟨⟩ | ⟨⟩)
      · exact (proto_word_branch party hpad hunpad
          (fun C q => syncSigProtocolStep S sender rounds C (.inl q))
          (oppt_proto_party S sender rounds)).of_eq fun x => congrArg _ (hlow x.1 _ _).symm
      · exact (proto_word_branch netP hpad hunpad
          (fun C q => syncSigProtocolStep S sender rounds C (.inr q))
          (oppt_proto_net S sender rounds)).of_eq fun x => congrArg _ (hlow x.1 _ _).symm
    · obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have hy' : y ∈ OracleComp.support (ProbOracleComp.sample
          (syncSigProtocolStep S sender rounds p.corrupted (iE.decodeQuery req.1 req.2)
            (dProto.decode ((WordCodec.ofDecoder dProto).enc s)))) := (hlow p _ _) ▸ hy
      rw [show dProto.decode ((WordCodec.ofDecoder dProto).enc s) = s from dProto.decode_enc s,
        ProbOracleComp.support_sample, ProbComp.support_eval] at hy'
      refine (length_syncSigProtocolStep_le hsign sender p.corrupted _ s hy').trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)) _)
      have hql {q : ℕ} (hq : q ≤ qBound req.2) :
          8 * syncSigBatchExtra (m + 1) cS dS q + 16 * q ≤
            8 * syncSigBatchExtra (m + 1) cS dS (qBound req.2) + 16 * qBound req.2 :=
        Nat.add_le_add (Nat.mul_le_mul_left 8 (syncSigBatchExtra_mono (m + 1) cS dS hq))
          (Nat.mul_le_mul_left 16 hq)
      rcases req with ⟨_ | _, _⟩
      · exact hql (Nat.le_add_right _ _)
      · exact hql (Nat.le_add_left _ _)

/-! ### Strict-PPT certificate for `syncSigSim` and `compSim` closure -/

private theorem cpt_extractPartyView (m : ℕ) :
    ComputableInPolyTime (extractSyncSigPartyView (n := m + 1))
      (syncSigIdealNetPort (m + 1)).reply (encSyncSigPartyView m) := by
  let eT := encProd encNat (encProd encBool (encChainSet (m + 1)))
  have hback := (ComputableInPolyTime.sumElim
    (show ComputableInPolyTime (fun t => (⟨t.2.1, t.2.2⟩ : SyncSigPartyView (m + 1)))
      eT (encSyncSigPartyView m) by realize_ppt)
    (.const ⟨false, ∅⟩)).comp
    (ComputableInPolyTime.of_eq (f := syncSigBackREquiv (m + 1))
      (encIn := (syncSigBackPort (m + 1)).reply)
      (encOut := encSum eT (encSum encBool encBool)) fun _ => rfl)
  exact (ComputableInPolyTime.sumElim (.const ⟨false, ∅⟩) hback).of_enc_eq fun r => by
    rcases r with _ | (⟨_, _, _⟩ | _ | _) <;> rfl

private theorem oppt_pollParties {m : ℕ} {α : Type} {eA : α ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim eA encUnary) :
    IsOraclePPTOn eA (encFinFn (m + 1) (encSyncSigPartyView m)) fun a =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) (lim a) (pollSyncSigParties (m + 1)) :=
  (idealIface (m + 1)).isOraclePPTOn_lowerWith_pi fun i =>
    (((syncSigIdealNetPort (m + 1)).isOraclePPTOn_netCall
      (.const (.inr (.inspectParty i))) hlim).map (cpt_extractPartyView m)).of_eq fun _ => by
      rw [ProbOracleComp.lowerWith_map]
      rfl

private theorem cpt_views_ready {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {v : γ → Fin (m + 1) → SyncSigPartyView (m + 1)}
    (hv : ComputableInPolyTime v eg (encFinFn (m + 1) (encSyncSigPartyView m))) :
    ComputableInPolyTime (fun x j => (v x j).ready) eg (encFinFn (m + 1) encBool) :=
  ComputableInPolyTime.finFn fun j => by
    have _ := (ComputableInPolyTime.finFn_apply (encSyncSigPartyView m) j).comp hv
    realize_ppt

private theorem cpt_idealBackQ_some (m : ℕ) :
    ComputableInPolyTime (fun s : Fin (m + 1) ⊕ (Fin (m + 1) × SyncSigChain (m + 1) (List Bool)) =>
        (Sum.inr ((syncSigBackQEquiv (m + 1)).symm (some s)) : SyncSigIdealQ (m + 1)))
      (encSum (encFinEnum (Fin (m + 1)))
        (encProd (encFinEnum (Fin (m + 1))) (encSyncSigChain (m + 1))))
      (syncSigIdealNetPort (m + 1)).query :=
  (show ComputableInPolyTime (fun s => (Sum.inr (some s) : _ ⊕ Option _)) _
    (encSum (syncSigPartyPort (m + 1)).query (encSilentOption _)) by realize_ppt).of_enc_eq
    fun s => by rcases s with _ | ⟨_, _⟩ <;> rfl

private theorem cpt_realBackR (m : ℕ) :
    ComputableInPolyTime (fun r : SyncNetBackR (SyncSignedChain (m + 1)) =>
        (Sum.inr (Sum.inr (Sum.inr r)) : SyncSigRealR (m + 1)))
      (syncNetBackPort (m + 1)).reply (syncSigRealNetPort (m + 1)).reply :=
  (ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    (ComputableInPolyTime.sumInr _ _))

private theorem cpt_realNetPartyR (m : ℕ) :
    ComputableInPolyTime (fun r : Option (SyncNetOut (m + 1) (SyncSignedChain (m + 1))) =>
        (Sum.inr (Sum.inr (Sum.inl r)) : SyncSigRealR (m + 1)))
      (syncNetPartyPort (m + 1)).reply (syncSigRealNetPort (m + 1)).reply :=
  (ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    (ComputableInPolyTime.sumInl _ _))

private theorem oppt_sim_netParty {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSimCtx m) (syncNetPartyPort (m + 1)).query) (encSimOut m) fun x =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound
        (((syncSigSim S (m + 1) sender rounds x.1.param.secParam x.1.param.corrupted).handle
          (.inr (.inr (.inl x.2)))).run x.1.st) := by
  let port := syncSigIdealNetPort (m + 1)
  refine of_party_ctx (Op := Unit) (eX := (syncNetInPort (m + 1)).query) (eY := encSimOut m)
    (f := fun z => ProbOracleComp.lowerWith (WordInterface.net port) z.1.param.replyBound
      (show ProbOracleComp _ (SyncSigRealR (m + 1) × SyncSigSimState (m + 1)) from
        ((syncSigSim S (m + 1) sender rounds z.1.param.secParam z.1.param.corrupted).handle
          (.inr (.inr (.inl (z.1.i, z.2))))).run z.1.st)) ?_
  refine IsOraclePPTOn.transport_snd (eb := (syncNetInPort (m + 1)).query)
    (eb' := encSilentOption (encSum encBits (encProd encNat (encSignedChainSet (m + 1)))))
    (syncNetInEquiv (m + 1)) (.of_eq fun _ => rfl)
    (IsOraclePPTOn.of_option_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_))
  · have _ := computable_syncNetOut_symm m
    refine port.lowerWith_ite (computable_finset_mem (by realize_ppt) (by realize_ppt)) ?_
      (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
    refine port.lowerWith_bind (oppt_pollParties (by realize_ppt)) ?_
    let eV := encProd (encSimPartyCtx m) (encFinFn (m + 1) (encSyncSigPartyView m))
    have _ := computable_syncSigPksView (eg := eV) (C := fun w => w.1.param.corrupted)
      (keys := fun w => w.1.st.keys) (curR := fun w => w.1.st.net.currentRound)
      (pks := fun w => w.1.st.net.pks) (rdy := fun w j => (w.2 j).ready)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (cpt_views_ready (.snd _ _))
    have hrep : ComputableInPolyTime (fun w : SimPartyCtx m × _ =>
        some ((syncNetOutEquiv (m + 1)).symm (some (w.1.st.net.currentRound, false,
          syncSigPksView w.1.param.corrupted w.1.st.keys w.1.st.net.currentRound w.1.st.net.pks
            (fun j => (w.2 j).ready),
          if w.1.st.net.currentRound = 0 then ∅ else w.1.st.net.prevInbox w.1.i))))
        eV (syncNetPartyPort (m + 1)).reply := by realize_ppt
    exact port.lowerWith_pure (((cpt_realNetPartyR m).comp hrep).prod (by realize_ppt))
  · exact port.lowerWith_ite (computable_finset_mem (by realize_ppt) (by realize_ppt))
      (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
      (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
  · exact port.lowerWith_ite (computable_finset_mem (by realize_ppt) (by realize_ppt))
      (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
      (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))

private theorem cpt_sim_pksNow (m : ℕ) :
    ComputableInPolyTime (fun v : SimViewCtx m =>
        fun j => if j ∉ v.param.corrupted then some (v.st.keys j).pk else v.st.net.pks j)
      (encSimViewCtx m) (encSyncSigPks (m + 1)) :=
  (computable_syncSigPksView (eg := encSimViewCtx m) (C := fun v => v.param.corrupted)
    (keys := fun v => v.st.keys) (curR := fun _ => 1) (pks := fun v => v.st.net.pks)
    (rdy := fun _ _ => true) (by realize_ppt) (by realize_ppt) (.const 1) (by realize_ppt)
    (.const _)).of_enc_eq fun _ => congrArg _ (funext fun _ => by simp [syncSigPksView])

private theorem cpt_sim_advance {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {st : γ → SyncSigSimState (m + 1)} {pks : γ → Fin (m + 1) → Option (List Bool)}
    {ho : γ → Finset (SyncSignedChain (m + 1))}
    (hst : ComputableInPolyTime st eg (encSyncSigSimRaw m))
    (hpks : ComputableInPolyTime pks eg (encSyncSigPks (m + 1)))
    (hho : ComputableInPolyTime ho eg (encSignedChainSet (m + 1))) :
    ComputableInPolyTime (fun x => ({ keys := (st x).keys, net := { (st x).net with
        currentRound := (st x).net.currentRound + 1, pks := pks x,
        ready := fun _ => false, outbox := fun _ => ∅, injected := fun _ => ∅,
        prevHonest := ho x, prevInjected := (st x).net.injected } } : SyncSigSimState (m + 1)))
      eg (encSyncSigSimRaw m) := by
  realize_ppt

private theorem oppt_sim_advance {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encSimCtx m) (encSimOut m) fun x =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) x.param.replyBound
        (((syncSigSim S (m + 1) sender rounds x.param.secParam x.param.corrupted).handle
          (.inr (.inr (.inr .advanceRound)))).run x.st) := by
  let port := syncSigIdealNetPort (m + 1)
  have hc := computable_syncSig_corrupt_sorted (m + 1)
  refine port.lowerWith_ite (by realize_ppt) ?_
    (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
  refine port.lowerWith_bind (oppt_pollParties (by realize_ppt)) ?_
  have hbody : IsOraclePPTOn (encSimViewCtx m) (encSimOut m) fun v =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) v.param.replyBound
        (if ∀ i : Fin (m + 1), i ∉ v.param.corrupted → (v.views i).ready = true then do
          let pksNow j := if j ∉ v.param.corrupted then some (v.st.keys j).pk else v.st.net.pks j
          let injs := syncSigVerifiedInjections S sender pksNow v.st.net.currentRound
            v.st.net.injected
          let _ ← injs.mapM fun p => queryNet (.inr (.inject p.1 p.2))
          let fullOutbox ← ProbOracleComp.sample
            (sampleMissingOutboxes S sender v.param.corrupted v.st v.views)
          let _ ← queryNet (.inr .advanceRound)
          return (.inr (.inr (.inr (.advanced true))),
            v.st.advance v.param.corrupted pksNow fullOutbox)
        else return (.inr (.inr (.inr (.advanced false))), v.st)) := by
    have hall := computable_syncSig_allHonestReady (eg := encSimViewCtx m)
      (C := fun v => v.param.corrupted) (rdy := fun v j => (v.views j).ready)
      (hc.comp (by realize_ppt)) (cpt_views_ready (by realize_ppt))
    refine port.lowerWith_ite hall ?_
      (port.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
    have hinjs := computable_syncSigVerifiedInjections S sender (cpt_sim_pksNow m)
      (curR := fun v => v.st.net.currentRound) (inj := fun v => v.st.net.injected)
      (by realize_ppt) (by realize_ppt)
    let eItem := encProd (encFinEnum (Fin (m + 1))) (encSyncSigChain (m + 1))
    have hcall : IsOraclePPTOn (encProd (encSimViewCtx m) eItem) port.reply fun z =>
        ProbOracleComp.lowerWith (idealIface (m + 1)) z.1.param.replyBound
          (queryNet (.inr (.inject z.2.1 z.2.2))) :=
      port.isOraclePPTOn_netCall
        (((cpt_idealBackQ_some m).comp (ComputableInPolyTime.sumInr _ _)).comp (.snd _ _))
        (by realize_ppt)
    have hmapM := (IsOraclePPTOn.mapMWith
      (program := fun v p => ProbOracleComp.lowerWith (idealIface (m + 1)) v.param.replyBound
        (queryNet (.inr (.inject p.1 p.2)))) hinjs hcall).of_eq fun _ =>
        (ProbOracleComp.simulate_mapM _ _ _).symm
    refine port.lowerWith_bind hmapM ?_
    refine port.lowerWith_sampleBind (isPPTOn_sampleMissingOutboxes S sender
      (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
    refine (idealIface (m + 1)).isOraclePPTOn_lowerWith_queryIgnore
      (fun _ => (.inr .advanceRound : SyncSigIdealQ (m + 1))) (.const ()) (.const _)
      (by realize_ppt) (port.lowerWith_pure ((ComputableInPolyTime.const _).prod ?_))
    let eL := encProd (encSimViewCtx m) (encList port.reply)
    let eR := encFinFn (m + 1) (encSignedChainSet (m + 1))
    exact cpt_sim_advance (by realize_ppt)
      ((cpt_sim_pksNow m).comp (ComputableInPolyTime.fst eL eR).fst')
      (computable_honestOutboxPkts (eg := encProd eL eR)
        (C := fun t => t.1.1.param.corrupted) (ob := fun t => t.2)
        (hc.comp (by realize_ppt)) (.snd _ _))
  exact hbody.preprocess (prepare := fun w : SimCtx m × (Fin (m + 1) → SyncSigPartyView (m + 1)) =>
    ⟨w.1.param, w.1.st, w.2⟩) (by realize_ppt)

private theorem oppt_sim_inspectKey {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSimCtx m) (encFinEnum (Fin (m + 1)))) (encSimOut m) fun z =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) z.1.param.replyBound
        (((syncSigSim S (m + 1) sender rounds z.1.param.secParam z.1.param.corrupted).handle
          (.inr (.inr (.inr (.inspectKey z.2))))).run z.1.st) := by
  let port := syncSigIdealNetPort (m + 1)
  have hkeyR := (cpt_realBackR m).comp
    ((computable_syncNetBackR_symm m).comp (ComputableInPolyTime.sumInl _ _))
  have hq := ((cpt_idealBackQ_some m).comp (ComputableInPolyTime.sumInl _ _)).comp
    (ComputableInPolyTime.snd (encSimCtx m) (encFinEnum (Fin (m + 1))))
  refine port.lowerWith_ite (computable_finset_mem (by realize_ppt) (.snd _ _))
    (port.lowerWith_pure ((hkeyR.comp (by realize_ppt)).prod (by realize_ppt)))
    (port.lowerWith_bind (port.isOraclePPTOn_netCall hq (by realize_ppt)) ?_)
  have _ := (cpt_extractPartyView m).comp
    (ComputableInPolyTime.snd (encProd (encSimCtx m) (encFinEnum (Fin (m + 1)))) port.reply)
  exact port.lowerWith_pure ((hkeyR.comp (by realize_ppt)).prod (by realize_ppt))

private theorem oppt_sim_inspectParty {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSimCtx m) (encFinEnum (Fin (m + 1)))) (encSimOut m) fun z =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) z.1.param.replyBound
        (((syncSigSim S (m + 1) sender rounds z.1.param.secParam z.1.param.corrupted).handle
          (.inr (.inr (.inr (.inspectParty z.2))))).run z.1.st) := by
  let port := syncSigIdealNetPort (m + 1)
  let eCI := encProd (encSimCtx m) (encFinEnum (Fin (m + 1)))
  have hpv := (cpt_realBackR m).comp ((computable_syncNetBackR_symm m).comp
    ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))
  have _ := computable_finset_mem (encIn := eCI) (encS := encFinite (Finset (Fin (m + 1))))
    (C := fun z : SimCtx m × Fin (m + 1) => z.1.param.corrupted) (by realize_ppt) (.snd _ _)
  dsimp only [syncSigSim, StateT.run]
  refine port.lowerWith_ite (by realize_ppt) ?_
    (port.lowerWith_pure ((hpv.comp (g := fun z : SimCtx m × Fin (m + 1) =>
      (z.1.st.net.currentRound, z.1.st.net.ready z.2, z.1.st.net.outbox z.2))
      (by realize_ppt)).prod (by realize_ppt)))
  have hq := ((cpt_idealBackQ_some m).comp (ComputableInPolyTime.sumInl _ _)).comp
    (ComputableInPolyTime.snd (encSimCtx m) (encFinEnum (Fin (m + 1))))
  refine port.lowerWith_bind (port.isOraclePPTOn_netCall hq (by realize_ppt)) ?_
  have _ := (cpt_extractPartyView m).comp (ComputableInPolyTime.snd eCI port.reply)
  refine port.lowerWith_ite (by realize_ppt) ?_
    (port.lowerWith_pure ((hpv.comp
      (g := fun w : (SimCtx m × Fin (m + 1)) × SyncSigIdealR (m + 1) =>
        (w.1.1.st.net.currentRound, false, ∅)) (by realize_ppt)).prod (by realize_ppt)))
  refine port.lowerWith_sampleBind ((isPPTOn_signRoundBatch S sender).preprocess
    (prepare := fun w : (SimCtx m × Fin (m + 1)) × SyncSigIdealR (m + 1) =>
      ⟨w.1.2, (w.1.1.st.keys w.1.2).sk, w.1.1.st.net.currentRound,
        w.1.1.st.net.pks, w.1.1.st.net.prevInbox w.1.2, (extractSyncSigPartyView w.2).outbox⟩)
    (by realize_ppt)) ?_
  exact port.lowerWith_pure ((hpv.comp
    (g := fun u : ((SimCtx m × Fin (m + 1)) × SyncSigIdealR (m + 1)) ×
        Finset (SyncSignedChain (m + 1)) => ((Prod.fst u.1.1).st.net.currentRound, true, u.2))
    (by realize_ppt)).prod (by realize_ppt [SyncSigSimState.cacheOutbox]))

private theorem oppt_sim_inject {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSimCtx m)
        (encProd (encFinEnum (Fin (m + 1))) (encSyncSignedChain (m + 1))))
      (encSimOut m) fun z =>
        ProbOracleComp.lowerWith (idealIface (m + 1)) z.1.param.replyBound
          (((syncSigSim S (m + 1) sender rounds z.1.param.secParam z.1.param.corrupted).handle
            (.inr (.inr (.inr (.inject z.2.1 z.2.2))))).run z.1.st) := by
  let eInj := encProd (encFinEnum (Fin (m + 1))) (encSyncSignedChain (m + 1))
  have hres := (computable_syncNet_inject (m := m) rounds).comp
    ((show ComputableInPolyTime (fun z : SimCtx m × _ => z.1.st.net)
      (encProd (encSimCtx m) eInj) (encSyncNetState m) by realize_ppt).prod (.snd _ _))
  refine (syncSigIdealNetPort (m + 1)).lowerWith_pure
    (((cpt_realBackR m).comp hres.fst').prod ?_)
  have _ := hres.snd'
  realize_ppt

private theorem oppt_sim_back {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSimCtx m) (syncNetBackPort (m + 1)).query) (encSimOut m) fun x =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound
        (((syncSigSim S (m + 1) sender rounds x.1.param.secParam x.1.param.corrupted).handle
          (.inr (.inr (.inr x.2)))).run x.1.st) :=
  IsOraclePPTOn.transport_snd (eb := (syncNetBackPort (m + 1)).query)
    (eb' := encSilentOption (encSum (encFinEnum (Fin (m + 1)))
      (encSum (encFinEnum (Fin (m + 1)))
        (encProd (encFinEnum (Fin (m + 1))) (encSyncSignedChain (m + 1))))))
    (syncNetBackQEquiv (m + 1)) (.of_eq fun _ => rfl)
    (IsOraclePPTOn.of_option_snd (oppt_sim_advance S sender rounds)
      (IsOraclePPTOn.of_sum_snd (oppt_sim_inspectKey S sender rounds)
        (IsOraclePPTOn.of_sum_snd (oppt_sim_inspectParty S sender rounds)
          (oppt_sim_inject S sender rounds))))

private theorem oppt_sim_handle {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSimCtx m) (syncSigRealNetPort (m + 1)).query) (encSimOut m) fun x =>
      ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound
        (((syncSigSim S (m + 1) sender rounds x.1.param.secParam x.1.param.corrupted).handle
          x.2).run x.1.st) := by
  let port := syncSigIdealNetPort (m + 1)
  have hpub : IsOraclePPTOn (encProd (encSimCtx m) (syncSigProtoNetPort (m + 1)).query)
      (encSimOut m) fun x =>
        ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound
          (((syncSigSim S (m + 1) sender rounds x.1.param.secParam x.1.param.corrupted).handle
            (.inr (.inl x.2))).run x.1.st) :=
    (port.lowerWith_pure (lim := fun x => x.1.param.replyBound)
      ((ComputableInPolyTime.const
        (Sum.inr (Sum.inl SyncSigNetR.ack) : SyncSigRealR (m + 1))).prod
        (cpt_publishKey_state m))).of_eq
      fun ⟨_, ⟨_⟩⟩ => by
        dsimp only [syncSigSim, StateT.run, syncSigNetQEquiv, Equiv.coe_fn_mk]
        split_ifs <;> rfl
  exact IsOraclePPTOn.of_sum_snd
    (port.lowerWith_pure ((ComputableInPolyTime.const (Sum.inl none)).prod (by realize_ppt)))
    (IsOraclePPTOn.of_sum_snd hpub
      (IsOraclePPTOn.of_sum_snd (oppt_sim_netParty S sender rounds)
        (oppt_sim_back S sender rounds)))

/-- Single lowered activation of `syncSigSim` is uniform strict oracle PPT over the unpadded
`encSyncSigSimRaw` state encoding. -/
theorem isOraclePPTOn_syncSigSim_handle {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (rounds : ℕ) :
    IsOraclePPTOn (encProd (encSyncSigSimCtx m) (syncSigRealNetPort (m + 1)).query)
      (encProd (syncSigRealNetPort (m + 1)).reply (encSyncSigSimRaw m)) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net (syncSigIdealNetPort (m + 1))) x.1.1.replyBound
          (((syncSigSim S (m + 1) sender rounds x.1.1.secParam x.1.1.corrupted).handle
            x.2).run x.1.2) :=
  (oppt_sim_handle S sender rounds).preprocess
    (prepare := fun x : (PPTParam (m + 1) × SyncSigSimState (m + 1)) × _ =>
      (⟨x.1.1, x.1.2⟩, x.2)) (by realize_ppt)

/-- For every fixed `n ≥ 1`, `sender : Fin n`, and `rounds : ℕ`, `syncSigSim S n sender rounds` is
uniform strict PPT over `(syncSigIdealNetPort n, syncSigRealNetPort n)`. The implicit
potential-padding growth factor is exponential in `n * rounds`. -/
theorem syncSigSim_isPPT (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) :
    (syncSigSim S n sender rounds).IsPPT (syncSigIdealNetPort n) (syncSigRealNetPort n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨cS, dS, hsign⟩ := S.sign_ppt.length_le
    obtain ⟨cR, dR, hrep⟩ := (syncSigIdealNetPort (m + 1)).exists_decodeReply_length_bound
    obtain ⟨hpad, hunpad⟩ := cpt_sim_pad_unpad m rounds cS dS
    let dSim := simPaddedDec hpad
    let port := syncSigIdealNetPort (m + 1)
    let realP := syncSigRealNetPort (m + 1)
    have hraw := oppt_sim_handle S sender rounds
    have hqP := polyBounded_decodeQuery (n := m + 1) realP
    have hbP : PolyBounded
        (fun pair : PPTParam (m + 1) × List Bool =>
          (encProd (encPPTParam (m + 1)) encBits pair).length)
        (fun pair => pair.1.replyBound) :=
      (ComputableInPolyTime.fst (encPPTParam (m + 1)) encBits).polyBounded_length.mono fun _ => by
        enc_len [encPPTParam_apply, encPPTParamFields]
    exact ⟨{
      codec := fun _ _ => WordCodec.ofDecoder dSim
      init := isPPTOn_syncSigSimInit S m rounds cS dS hpad
      handle := (PPTCertificate.ofDecoder_branch (iI := idealIface (m + 1)) dSim realP
        (lift_sim_branch hunpad hpad hraw)).of_eq fun _ => Functor.map_map _ _ _
      normalize := WordCodec.computable_normalize_ofDecoder dSim
      growth := fun p w => syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
        (8 * (m + 1) * syncSigBatchExtra (m + 1) cS dS (cR * (p.replyBound + 1) ^ dR) +
          16 * (realP.query (realP.queryDecoder.decode w)).length + 16 * (m + 2))
      growth_poly := by
        dsimp only [syncSigBatchExtra]
        growth_poly [hqP, hbP]
      preserve := fun p req s _ hres => by
        obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        let s' : SyncSigSimState (m + 1) := s
        exact length_syncSigSim_handle_le hsign hrep sender p _ s'
          (Eq.mp (congrArg (fun t : SyncSigSimState (m + 1) =>
            y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net port) p.replyBound
              (((syncSigSim S (m + 1) sender rounds p.secParam p.corrupted).handle
                (realP.queryDecoder.decode req.2)).run t))) (dSim.decode_enc s')) hy) }⟩

/-- Composing `syncSigSim S n sender rounds` with any `SteadyAdversaryAdmissible` adversary `A`
yields a uniform strict-PPT ideal-world adversary over `(syncSigIdealNetPort n, control)`
(`#5293`). -/
theorem isPPT_compSim_syncSigSim (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (syncSigRealNetPort n) control A) :
    (compSim (syncSigSim S n sender rounds) A).IsPPT (syncSigIdealNetPort n) control :=
  hA.isPPT_compSim (syncSigSim_isPPT S n sender rounds)

end

end Cslib.Crypto.Protocols.UC

end
