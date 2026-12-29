/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnifiedRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.WordHandler
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT for the fair-coin VOPRF simulator

In the pull-based word-port model, `voprfSimSampled` stores replies, random-oracle caches, and
Chaum–Pedersen DLEQ transcripts across activations. The descriptor guard in
`voprfSimWithCoreSampled`, modular reduction of cached challenge-hash hits in
`voprfSimEnsureHChalSampled`, and `DecodablePrimeOrderGroupFamily.isElem` guards on the committed
key and simulated blinded element in `voprfSimHandleNetSampled` bound fresh state growth by the
decoded status reply, reply window, and decoded request even from an arbitrary initial state. This
yields additive growth depending on the reply window, not steadiness.

Original library infrastructure mirroring `UCOPRF.ExecCut.Simulator` (no cited theorem; part of
`#8377`, `#10521`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfBackPort`: word port for the ideal VOPRF backdoor.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfIdealNetPort`: routed ideal network word port.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.length_voprfBackPort_status`,
  `Cslib.Crypto.Protocols.UC.VOPRF.length_voprfBackPort_evalResult`: reply-length formulas for the
  ideal backdoor port.
* `Cslib.Crypto.Protocols.UC.VOPRF.isPPT_voprfSimSampled`: uniform strict-PPT certificate for the
  fair-coin VOPRF simulator.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

private enc_structure encStatus (F : DecodablePrimeOrderGroupFamily) :
    VOPRFStatus F.Desc (List Bool) where
  param : F.encDesc, committedKey : (encOption encBits), allowed : encNat, pending : encBool

private def statusDecoder (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc) :
    Decoder (encStatus F) :=
  (Decoder.pair dd (Decoder.pair (Decoder.option Decoder.bits)
    (Decoder.pair Decoder.nat Decoder.bool))).map
    (fun ⟨d, pk, a, p⟩ => ⟨d, pk, a, p⟩)
    (fun st => (st.param, st.committedKey, st.allowed, st.pending))
    (fun _ => rfl) (fun _ => rfl)

private def backQ : VOPRFBackQ (List Bool) ≃ Unit ⊕ List Bool ⊕ Unit ⊕ (List Bool × List Bool) :=
  port_equiv% (VOPRFBackQ (List Bool) ≃ Unit ⊕ List Bool ⊕ Unit ⊕ (List Bool × List Bool))
    | .status <=> .inl ()
    | .registerKey pk <=> .inr (.inl pk)
    | .deliver <=> .inr (.inr (.inl ()))
    | .offlineEval pk x <=> .inr (.inr (.inr (pk, x)))

private def backR (D : Type) : VOPRFBackR D (List Bool) ≃ VOPRFStatus D (List Bool) ⊕ Option ℕ :=
  port_equiv% (VOPRFBackR D (List Bool) ≃ VOPRFStatus D (List Bool) ⊕ Option ℕ)
    | .status st <=> .inl st
    | .evalResult v <=> .inr v

/-- Backdoor word port of the ideal VOPRF. Requests encode status, key registration, delivery, or
offline evaluation by nested sum tags. Replies carry a status record (framed parameter, optional
committed public key, binary allowance, pending bit) or an optional binary digest. -/
def voprfBackPort (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc) :
    WordPort (VOPRFBackQ (List Bool)) (VOPRFBackR F.Desc (List Bool)) :=
  WordPort.ofEquiv backQ
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.unit (Decoder.pair Decoder.bits Decoder.bits))))
    (backR F.Desc) (Decoder.sum (statusDecoder F dd) (Decoder.option Decoder.nat))

/-- Routed ideal network word port: party and backdoor requests distinguished by a sum tag. -/
@[expose] def voprfIdealNetPort (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc) :
    WordPort VOPRFIdealNetQ (VOPRFIdealNetR F) :=
  WordPort.sum (voprfPartyPort F dd) (voprfBackPort F dd)

private dec_structure encScalar scalarDecoder : UnitScalar where
  fwd : Decoder.nat, inv : Decoder.nat

private dec_structure encCore coreDecoder (F : DecodablePrimeOrderGroupFamily)
    (dd : Decoder F.encDesc) : VOPRFSimCore F where
  desc : dd, simKey : Decoder.nat,
  h1Trapdoor : (Decoder.list (Decoder.pair Decoder.bits scalarDecoder)),
  h2Cache : (Decoder.list (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.nat)),
  hChalCache : (Decoder.list (Decoder.pair dleqTranscriptDecoder Decoder.nat)),
  roOther : (Decoder.list (Decoder.pair (voprfROPort F dd).queryDecoder
    (voprfROPort F dd).replyDecoder)),
  simBlinded : (Decoder.option (Decoder.pair scalarDecoder Decoder.bits)),
  simResp : (Decoder.option voprfServerRespDecoder), serverUsed : Decoder.nat

private dec_structure encState stateDecoder (F : DecodablePrimeOrderGroupFamily)
    (dd : Decoder F.encDesc) : VOPRFSimState F where
  secParam : Decoder.unary, core : (Decoder.option (coreDecoder F dd))

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)

private abbrev wire := WordInterface.net (voprfIdealNetPort F dd)

private abbrev RealR := RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)

private abbrev encBackQRaw :=
  encSum encUnit (encSum encBits (encSum encUnit (encProd encBits encBits)))

private abbrev encROQRaw :=
  encSum (encProd F.encDesc encBits)
    (encSum (encProd encBits encBits) (encProd F.encDesc encDLEQTranscript))

/-! ### Polynomial-time component rules -/

@[local fun_prop] private theorem sampleUnit_ppt {α : Type} {e : α ↪ List Bool}
    {k : α → ℕ} {d : α → F.Desc} (hk : ComputableInPolyTime k e encUnary)
    (hd : ComputableInPolyTime d e F.encDesc) :
    IsPPTOn e (encProd encScalar encBits) (fun a => sampleUnitElemSampled F (k a) (d a)) := by
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hk hd
  have _ := @computableInPolyTime_powMod
  realize_ppt [sampleUnitElemSampled, unitScalarOfNat]

@[local fun_prop] private theorem dleqCommit_ppt {α : Type} {e : α ↪ List Bool}
    {d : α → F.Desc} {pk a b : α → List Bool} {r : α → ℕ}
    (hd : ComputableInPolyTime d e F.encDesc) (hpk : ComputableInPolyTime pk e encBits)
    (ha : ComputableInPolyTime a e encBits) (hb : ComputableInPolyTime b e encBits)
    (hr : ComputableInPolyTime r e encNat) :
    ComputableInPolyTime
      (fun x => dleqCommitTranscript F (d x) (pk x) (a x) (b x) (r x : ZMod (F.order (d x))))
      e encDLEQTranscript := by
  have _ := hr.binary_mod' (F.computableInPolyTime_order.comp hd)
  refine (show ComputableInPolyTime (fun x =>
      ({ pk := pk x, blinded := a x, evaluated := b x,
         commitG := F.smul (d x, r x, F.encode (d x) (F.generator (d x))),
         commitA := F.smul (d x, r x % F.order (d x), a x) } : DLEQTranscript))
      e encDLEQTranscript by fun_prop).of_enc_eq fun x => congrArg encDLEQTranscript ?_
  simp only [dleqCommitTranscript, F.smul_encode, ZMod.val_natCast]

@[local fun_prop] private theorem dleqRespond_ppt {α : Type} {e : α ↪ List Bool}
    {d : α → F.Desc} {r ch sk : α → ℕ}
    (hd : ComputableInPolyTime d e F.encDesc) (hr : ComputableInPolyTime r e encNat)
    (hch : ComputableInPolyTime ch e encNat) (hsk : ComputableInPolyTime sk e encNat) :
    ComputableInPolyTime
      (fun x => dleqRespond F (d x) (r x : ZMod (F.order (d x)))
        (ch x : ZMod (F.order (d x))) (sk x : ZMod (F.order (d x)))) e encNat := by
  have _ := @ComputableInPolyTime.binary_mod'
  have hraw : ComputableInPolyTime (fun x =>
      (r x + (F.order (d x) - ch x * sk x % F.order (d x))) % F.order (d x)) e encNat := by
    realize_ppt
  refine hraw.of_enc_eq fun x => congrArg encNat ?_
  let q := F.order (d x)
  have hlt : ch x * sk x % q ≤ q := (Nat.mod_lt _ (F.prime_order (d x)).pos).le
  have hcast : ((r x + (q - ch x * sk x % q) : ℕ) : ZMod q) =
      (r x : ZMod q) - (ch x : ZMod q) * (sk x : ZMod q) := by
    rw [Nat.cast_add, Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_mul,
      zero_sub, sub_eq_add_neg]
  simpa only [dleqRespond, ZMod.val_natCast, q] using (congrArg ZMod.val hcast).symm

@[local fun_prop] private theorem registerKey_ppt {α : Type} {e : α ↪ List Bool}
    {pk : α → List Bool} (hpk : ComputableInPolyTime pk e encBits) :
    ComputableInPolyTime (fun a => VOPRFBackQ.registerKey (pk a)) e
      (voprfBackPort F dd).query :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inl (pk a))) e encBackQRaw by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem offline_ppt {α : Type} {e : α ↪ List Bool}
    {pk x : α → List Bool} (hpk : ComputableInPolyTime pk e encBits)
    (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => VOPRFBackQ.offlineEval (pk a) (x a)) e
      (voprfBackPort F dd).query :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inr (Sum.inr (pk a, x a)))) e encBackQRaw by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem inputEval_ppt {α : Type} {e : α ↪ List Bool}
    {x : α → List Bool} (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => VOPRFInput.eval (x a)) e (voprfInputPort F dd).query :=
  (show ComputableInPolyTime
      (fun a => (Sum.inr (.inr (.inr (.inl (x a)))) : Unit ⊕ List Bool ⊕ Unit ⊕ List Bool ⊕ Unit))
      e (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits encUnit)))) by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem hashGroup_ppt {α : Type} {e : α ↪ List Bool}
    {d : α → F.Desc} {x : α → List Bool} (hd : ComputableInPolyTime d e F.encDesc)
    (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => VOPRFROQuery.hashGroup (F := F) (d a) (x a)) e
      (voprfROPort F dd).query :=
  (show ComputableInPolyTime (fun a => Sum.inl (d a, x a)) e (encROQRaw F) by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem hashChal_ppt {α : Type} {e : α ↪ List Bool}
    {d : α → F.Desc} {tr : α → DLEQTranscript} (hd : ComputableInPolyTime d e F.encDesc)
    (htr : ComputableInPolyTime tr e encDLEQTranscript) :
    ComputableInPolyTime (fun a => VOPRFROQuery.hashChal (F := F) (d a) (tr a)) e
      (voprfROPort F dd).query :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inr (d a, tr a))) e (encROQRaw F) by
    realize_ppt).of_enc_eq fun _ => rfl

private theorem ensureH1_ppt {α : Type} {e : α ↪ List Bool}
    {p : α → PPTParam 2} {x : α → List Bool} {c : α → VOPRFSimCore F}
    (hp : ComputableInPolyTime p e (encPPTParam 2)) (hx : ComputableInPolyTime x e encBits)
    (hc : ComputableInPolyTime c e (encCore F dd)) :
    IsOraclePPTOn e (encProd encScalar (encCore F dd)) fun a =>
      ProbOracleComp.lowerWith (wire F dd) (p a).replyBound
        (voprfSimEnsureH1Sampled F (p a).secParam (x a) (c a)) := by
  unfold voprfSimEnsureH1Sampled
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem ensureHChal_ppt {α : Type} {e : α ↪ List Bool}
    {p : α → PPTParam 2} {tr : α → DLEQTranscript} {c : α → VOPRFSimCore F}
    (hp : ComputableInPolyTime p e (encPPTParam 2))
    (htr : ComputableInPolyTime tr e encDLEQTranscript)
    (hc : ComputableInPolyTime c e (encCore F dd)) :
    IsOraclePPTOn e (encProd encNat (encCore F dd)) fun a =>
      ProbOracleComp.lowerWith (wire F dd) (p a).replyBound
        (voprfSimEnsureHChalSampled F (p a).secParam (tr a) (c a)) := by
  have _ := @PrimeOrderGroupFamily.isPPTOn_sampleExp
  have _ := @ComputableInPolyTime.binary_mod'
  unfold voprfSimEnsureHChalSampled
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem replyCases {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {k : α × VOPRFIdealNetR F → FunctionOracleComp Unit β}
    (hn : IsOraclePPTOn ea eb fun x => k (x, .inl none))
    (hd : IsOraclePPTOn (encProd ea (encProd F.encDesc encBits)) eb
      fun x => k (x.1, .inl (some (.params x.2.1 x.2.2))))
    (hv : IsOraclePPTOn (encProd ea encNat) eb fun x => k (x.1, .inl (some (.value x.2))))
    (hs : IsOraclePPTOn (encProd ea (encStatus F)) eb fun x => k (x.1, .inr (.status x.2)))
    (he : IsOraclePPTOn ea eb fun x => k (x, .inr (.evalResult none)))
    (hy : IsOraclePPTOn (encProd ea encNat) eb fun x => k (x.1, .inr (.evalResult (some x.2)))) :
    IsOraclePPTOn (encProd ea (voprfIdealNetPort F dd).reply) eb k := by
  refine IsOraclePPTOn.of_sum_snd (IsOraclePPTOn.of_option_snd hn ?_) ?_
  · exact IsOraclePPTOn.transport_snd (voprfOutputEquiv F.Desc)
      (eb' := encSum (encProd F.encDesc encBits) encNat) (.of_eq fun _ => rfl)
      (IsOraclePPTOn.of_sum_snd hd hv)
  · exact IsOraclePPTOn.transport_snd (backR F.Desc)
      (eb' := encSum (encStatus F) (encOption encNat)) (.of_eq fun _ => rfl)
      (IsOraclePPTOn.of_sum_snd hs (IsOraclePPTOn.of_option_snd he hy))

private theorem callAck_ppt {α : Type} {e : α ↪ List Bool}
    {b : α → ℕ} {q : α → VOPRFIdealNetQ} {c : α → VOPRFSimCore F}
    (hb : ComputableInPolyTime b e encUnary)
    (hq : ComputableInPolyTime q e (voprfIdealNetPort F dd).query)
    (hc : ComputableInPolyTime c e (encCore F dd)) :
    IsOraclePPTOn e (encProd (voprfOwnNetPort F dd).reply (encCore F dd)) fun a =>
      ProbOracleComp.lowerWith (wire F dd) (b a) (do
        let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (q a)
        return (.ack, c a)) := by
  refine WordInterface.isOraclePPTOn_lowerWith_bind _
    ((voprfIdealNetPort F dd).isOraclePPTOn_netCall hq hb) ?_
  simp only [ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem sampleH2_ppt {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary)
    {α : Type} {e : α ↪ List Bool}
    {p : α → PPTParam 2} {x u : α → List Bool} {c : α → VOPRFSimCore F}
    (hp : ComputableInPolyTime p e (encPPTParam 2)) (hx : ComputableInPolyTime x e encBits)
    (hu : ComputableInPolyTime u e encBits) (hc : ComputableInPolyTime c e (encCore F dd)) :
    IsOraclePPTOn e (encProd (voprfROPort F dd).reply (encCore F dd)) fun a =>
      ProbOracleComp.lowerWith (wire F dd) (p a).replyBound
        (voprfSimSampleH2 F outBits (p a).secParam (x a) (u a) (c a)) := by
  simp only [voprfSimSampleH2, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
    ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem pureAck_ppt {α : Type} {e : α ↪ List Bool}
    {b : α → ℕ} {c : α → VOPRFSimCore F} (hc : ComputableInPolyTime c e (encCore F dd)) :
    IsOraclePPTOn e (encProd (voprfOwnNetPort F dd).reply (encCore F dd)) fun a =>
      ProbOracleComp.lowerWith (wire F dd) (b a) (pure (.ack, c a)) := by
  simp only [ProbOracleComp.lowerWith_pure]
  realize_ppt

private abbrev NetCtx := (PPTParam 2 × VOPRFStatus F.Desc (List Bool)) × VOPRFSimCore F

private noncomputable abbrev encNetCtx :=
  encProd (encProd (encPPTParam 2) (encStatus F)) (encCore F dd)

private theorem net_ppt :
    IsOraclePPTOn (encProd (encNetCtx F dd) (voprfOwnNetPort F dd).query)
      (encProd (voprfOwnNetPort F dd).reply (encCore F dd)) fun ⟨⟨⟨p, st⟩, c⟩, q⟩ =>
      ProbOracleComp.lowerWith (wire F dd) p.replyBound
        (voprfSimHandleNetSampled F p.secParam p.corrupted st q c) := by
  have _ := @PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
  refine isOraclePPTOn_of_voprfNetQ_snd dd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet, unblindWord]
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  · simp only [← F.smul_encode]
    exact WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
      (callAck_ppt F dd (by fun_prop) (by realize_ppt [voprfIdealNetPort, WordPort.sum])
        (by fun_prop)) (pureAck_ppt F dd (by fun_prop))
  · exact WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
      (callAck_ppt F dd (by fun_prop) (by realize_ppt [voprfIdealNetPort, WordPort.sum])
        (by fun_prop)) (pureAck_ppt F dd (by fun_prop))
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  · option_match_to_elim
    simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_pure]
    refine IsOraclePPTOn.optionElim (payload := encBits) (by fun_prop) (by realize_ppt) ?_
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt [allowVDeliverToServer]) ?_
      (pureAck_ppt F dd (by fun_prop))
    refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encNat) ?_ ?_
    · simp only [ProbOracleComp.lowerWith_sample]
      realize_ppt
    · exact WordInterface.isOraclePPTOn_lowerWith_bind _
        (ensureHChal_ppt F dd (by fun_prop) (by fun_prop) (by fun_prop))
        (pureAck_ppt F dd (by fun_prop))
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  · refine (IsOraclePPTOn.optionElim (payload := encBits)
        (opt := fun z : NetCtx F × VOPRFServerResp => z.1.1.2.committedKey) (by fun_prop)
        (onNone := fun z => pure (.ack, z.1.2)) (by realize_ppt)
        (onSome := fun z pk => z.1.2.simBlinded.elim (pure (.ack, z.1.2)) fun sb =>
          ProbOracleComp.lowerWith (wire F dd) z.1.1.1.replyBound
            (voprfSimHandleNetSampled F z.1.1.1.secParam z.1.1.1.corrupted
              { z.1.1.2 with committedKey := some pk } (.deliverToClient z.2)
              { z.1.2 with simBlinded := some sb })) ?_).of_eq fun ⟨⟨⟨_, st⟩, c⟩, _⟩ => ?_
    · refine IsOraclePPTOn.optionElim (payload := encProd encScalar encBits) (by fun_prop)
        (by realize_ppt) ?_
      dsimp only [voprfSimHandleNetSampled, unblindWord]
      refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt [allowVDeliverToClient])
        ?_ (pureAck_ppt F dd (by fun_prop))
      refine WordInterface.isOraclePPTOn_lowerWith_bind _
        (ensureHChal_ppt F dd (by fun_prop) (by fun_prop) (by fun_prop)) ?_
      exact WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
        (WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
          (WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
            (callAck_ppt F dd (by fun_prop) (.const _) (by fun_prop))
            (pureAck_ppt F dd (by fun_prop)))
          (callAck_ppt F dd (by fun_prop) (.const _) (by fun_prop)))
        (pureAck_ppt F dd (by fun_prop))
    · rcases st with ⟨_, _ | _, _, _⟩ <;> rcases c with ⟨_, _, _, _, _, _, _ | ⟨_, _⟩, _, _⟩ <;>
        simp only [Option.elim_none, Option.elim_some, ProbOracleComp.lowerWith_pure,
          voprfSimHandleNetSampled, unblindWord]

private theorem hashOutStep_ppt {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encCore F dd)) (encProd encBits encBits))
      (encProd (voprfROPort F dd).reply (encCore F dd)) fun ⟨⟨p, c⟩, x, u⟩ =>
      ProbOracleComp.lowerWith (wire F dd) p.replyBound
        (voprfSimHandleROSampled F outBits p.secParam p.corrupted (.hashOut x u) c) := by
  dsimp only [voprfSimHandleROSampled, blindWord, unblindWord]
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim]
  refine IsOraclePPTOn.optionElim (payload := encNat) (by fun_prop) ?_ ?_
  case refine_2 =>
    simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  have he := ensureH1_ppt F dd
    (e := encProd (encProd (encPPTParam 2) (encCore F dd)) (encProd encBits encBits))
    (p := fun z => z.1.1) (x := fun z => z.2.1) (c := fun z => z.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_
    (WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_)
  · refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
      (WordInterface.isOraclePPTOn_lowerWith_bind _ he ?_) ?_
    · refine WordInterface.isOraclePPTOn_lowerWith_bind _
        ((voprfIdealNetPort F dd).isOraclePPTOn_netCall
          (by realize_ppt [voprfIdealNetPort, WordPort.sum]) (by fun_prop)) ?_
      refine replyCases F dd ?_ ?_ ?_ ?_ ?_ (by
        dsimp only
        simp only [ProbOracleComp.lowerWith_pure]
        realize_ppt)
      all_goals exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · refine WordInterface.isOraclePPTOn_lowerWith_bind _ he ?_
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
    · refine WordInterface.isOraclePPTOn_lowerWith_bind _
        ((voprfIdealNetPort F dd).isOraclePPTOn_netCall
          (by realize_ppt [voprfIdealNetPort, WordPort.sum, voprfPartyPort, WordPort.party])
          (by fun_prop)) ?_
      refine replyCases F dd ?_ ?_ (by
        dsimp only
        simp only [ProbOracleComp.lowerWith_pure]
        realize_ppt) ?_ ?_ ?_
      all_goals exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem ro_ppt {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encCore F dd)) (voprfROPort F dd).query)
      (encProd (voprfROPort F dd).reply (encCore F dd)) fun ⟨⟨p, c⟩, q⟩ =>
      ProbOracleComp.lowerWith (wire F dd) p.replyBound
        (voprfSimHandleROSampled F outBits p.secParam p.corrupted q c) := by
  have _ := @PrimeOrderGroupFamily.isPPTOn_sampleExp
  refine isOraclePPTOn_of_voprfROQuery_snd dd ?_ (hashOutStep_ppt F dd hout) ?_
  · dsimp only [voprfSimHandleROSampled, blindWord]
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
    · refine WordInterface.isOraclePPTOn_lowerWith_bind _
        (ensureH1_ppt F dd (by fun_prop) (by fun_prop) (by fun_prop)) ?_
      simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt
    · option_match_to_elim
      simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
      realize_ppt
  · dsimp only [voprfSimHandleROSampled]
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
    · refine WordInterface.isOraclePPTOn_lowerWith_bind _
        (ensureHChal_ppt F dd (by fun_prop) (by fun_prop) (by fun_prop)) ?_
      simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt
    · option_match_to_elim
      simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
      realize_ppt

private theorem withCore_ppt {Q R : Type} (eq : Q ↪ List Bool) (er : R ↪ List Bool)
    (fallback : RealR F) (wrap : R → RealR F)
    (step : PPTParam 2 → VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → Q →
      VSimProg F (R × VOPRFSimCore F))
    (hwrap : ComputableInPolyTime wrap er (voprfRealNetPort F dd).reply)
    (hstep : IsOraclePPTOn (encProd (encNetCtx F dd) eq) (encProd er (encCore F dd))
      fun ⟨⟨⟨p, st⟩, c⟩, q⟩ => ProbOracleComp.lowerWith (wire F dd) p.replyBound (step p st c q)) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encState F dd)) eq)
      (encProd (voprfRealNetPort F dd).reply (encState F dd)) fun ⟨⟨p, s⟩, q⟩ =>
      ProbOracleComp.lowerWith (wire F dd) p.replyBound
        (voprfSimWithCoreSampled F p.secParam p.corrupted fallback (fun st c => do
          let (r, c') ← step p st c q
          return (wrap r, c')) s) := by
  have _ := @PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
  unfold voprfSimWithCoreSampled
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encOption (encStatus F)) ?_ ?_
  · unfold voprfSimQueryStatus
    refine WordInterface.isOraclePPTOn_lowerWith_bind _
      ((voprfIdealNetPort F dd).isOraclePPTOn_netCall (.const _) (by fun_prop)) ?_
    refine replyCases F dd ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ProbOracleComp.lowerWith_pure] <;>
      realize_ppt
  refine IsOraclePPTOn.of_option_snd ?_ ?_
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encCore F dd) ?_ ?_
  · unfold voprfSimInitCoreSampled
    option_match_to_elim
    simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_ite,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
    realize_ppt
  refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
  case refine_2 =>
    simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encCore F dd) ?_ ?_
  · unfold voprfSimSyncBlindedSampled
    option_match_to_elim
    simp only [ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_option_elim,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
    realize_ppt
  simp only [bind_assoc, pure_bind]
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encProd er (encCore F dd)) ?_ ?_
  · exact hstep.preprocess
      (input := encProd (encProd (encProd (encProd (encProd (encPPTParam 2) (encState F dd)) eq)
        (encStatus F)) (encCore F dd)) (encCore F dd))
      (prepare := fun ⟨⟨⟨⟨⟨p, _⟩, q⟩, st⟩, _⟩, c⟩ => (((p, st), c), q)) (by fun_prop)
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt

private def voprfSimStateCodec : WordCodec (VOPRFSimState F) :=
  WordCodec.ofDecoder (stateDecoder F dd)

private theorem isOraclePPTOn_voprfSimSampledHandle {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (voprfSimStateCodec F dd).enc)
        (voprfRealNetPort F dd).query)
      (encProd (voprfRealNetPort F dd).reply (voprfSimStateCodec F dd).enc) fun ⟨⟨p, s⟩, q⟩ =>
      ProbOracleComp.lowerWith (wire F dd) p.replyBound
        (voprfSimSampledHandle F outBits p.secParam p.corrupted q s) := by
  unfold voprfSimStateCodec
  dsimp only [WordCodec.ofDecoder]
  let ro := voprfROPort F dd
  have hro := ro_ppt F dd hout
  have hwrap (wrap : VOPRFROValue → RealR F) (fb : RealR F)
      (hw : ComputableInPolyTime wrap ro.reply (voprfRealNetPort F dd).reply) :=
    withCore_ppt F dd ro.query ro.reply fb wrap
      (fun p _ c q => voprfSimHandleROSampled F outBits p.secParam p.corrupted q c) hw
      (hro.preprocess (input := encProd (encNetCtx F dd) ro.query)
        (prepare := fun ⟨⟨⟨p, _⟩, c⟩, q⟩ => ((p, c), q)) (by fun_prop))
  refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_
    (IsOraclePPTOn.of_sum_snd ?_ ?_))
  · simp only [voprfSimSampledHandle, ProbOracleComp.lowerWith_pure]
    realize_ppt
  · exact withCore_ppt F dd _ _ (.inr (.inl .ack)) (fun r => .inr (.inl r))
      (fun p st c q => voprfSimHandleNetSampled F p.secParam p.corrupted st q c)
      (by realize_ppt [voprfRealNetPort, WordPort.sum]) (net_ppt F dd)
  · dsimp only [voprfSimSampledHandle]
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
    · exact (hwrap (fun r => .inr (.inr (.inl (some r)))) (.inr (.inr (.inl none)))
        (by realize_ppt [voprfRealNetPort, WordPort.sum, WordPort.party, ro])).preprocess
        (input := encProd (encProd (encPPTParam 2) (encState F dd)) (WordPort.party ro).query)
        (prepare := fun z : (PPTParam 2 × VOPRFSimState F) × Fin 2 × VOPRFROQuery F =>
          (z.1, z.2.2)) (by fun_prop)
    · simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt
  · exact hwrap (fun r => .inr (.inr (.inr r))) (.inr (.inr (.inr (.digest 0))))
      (by realize_ppt [voprfRealNetPort, WordPort.sum, ro])

/-! ### Backdoor reply lengths and additive state growth -/

/-- The ideal status reply costs two copies of the framed descriptor, optional committed public key,
and binary allowance, plus the pending bit and fixed framing. -/
theorem length_voprfBackPort_status (st : VOPRFStatus F.Desc (List Bool)) :
    ((voprfBackPort F dd).reply (.status st)).length =
      2 * (F.encDesc st.param).length + 2 * (encOption encBits st.committedKey).length +
        2 * (encNat st.allowed).length + 5 := by
  change (encSum (encStatus F) (encOption encNat) (.inl st)).length = _
  enc_len [encStatus_apply, encStatusFields]

/-- The offline evaluation reply carries a sum tag and an optional binary digest. -/
theorem length_voprfBackPort_evalResult (v : Option ℕ) :
    ((voprfBackPort F dd).reply (.evalResult v)).length = (encOption encNat v).length + 1 := by
  change (encSum (encStatus F) (encOption encNat) (.inr v)).length = _
  enc_len

private theorem unit_bounds {k : ℕ} {d : F.Desc} {sc : UnitScalar} {w : List Bool}
    (h : (sc, w) ∈ (sampleUnitElemSampled F k d).eval.support) :
    (encScalar sc).length ≤ 3 * (encNat (F.order d)).length + 1 ∧ w.length ≤ F.elemLenBound d := by
  obtain ⟨u, rfl, rfl⟩ := mem_support_sampleUnitElemSampled F k d h
  have _ := length_encNat_mono u.val.val_lt.le
  have _ := length_encNat_mono (u⁻¹).val.val_lt.le
  exact ⟨by enc_len [encScalar_apply, UnitScalar.ofUnit], F.length_encode_le_elemLenBound _ _⟩

private theorem length_dleqCommit_le {d : F.Desc} {pk a b : List Bool} (r : ZMod (F.order d))
    (hpk : F.isElem (d, pk) = true) (ha : F.isElem (d, a) = true) (hb : F.isElem (d, b) = true) :
    (encDLEQTranscript (dleqCommitTranscript F d pk a b r)).length ≤
      10 * F.elemLenBound d + 16 := by
  obtain ⟨PK, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hpk
  obtain ⟨A, -, rfl⟩ := F.exists_decode_eq_some_of_isElem ha
  obtain ⟨B, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hb
  have _ := F.length_encode_le_elemLenBound d PK
  have _ := F.length_encode_le_elemLenBound d A
  have _ := F.length_encode_le_elemLenBound d B
  have _ := F.length_encode_le_elemLenBound d (r • F.generator d)
  have _ := F.length_smul_encode_le_elemLenBound d r.val A
  enc_len [dleqCommitTranscript, encDLEQTranscript_apply]

private theorem init_growth {b k B : ℕ} {C : Finset (Fin 2)} {st : VOPRFStatus F.Desc (List Bool)}
    {s : VOPRFSimState F} {c : VOPRFSimCore F} (hd : (F.encDesc st.param).length ≤ B)
    (ho : (encNat (F.order st.param)).length ≤ B)
    (h : c ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimInitCoreSampled F k C st s))) :
    (encState F dd { s with core := some c }).length ≤ (encState F dd s).length + 4 * B + 32 := by
  have _ := length_encNat_le_self 0
  cases he : s.core with
  | some _ =>
    simp only [voprfSimInitCoreSampled, he] at h
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure h
    enc_len [encState_apply, he]
  | none =>
    simp only [voprfSimInitCoreSampled, he] at h
    split_ifs at h
    · rw [WordInterface.eq_of_mem_lowerWith_pure h]
      enc_len [encState_apply, encCore_apply, he]
    · obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hr
      have _ := length_encNat_mono
        (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp k st.param hr).2.le
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      enc_len [encState_apply, encCore_apply, he]

private theorem sync_growth {b k B : ℕ} {C : Finset (Fin 2)} {st : VOPRFStatus F.Desc (List Bool)}
    {c c' : VOPRFSimCore F} (ho : (encNat (F.order c.desc)).length ≤ B)
    (he : F.elemLenBound c.desc ≤ B)
    (h : c' ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimSyncBlindedSampled F k C st c))) :
    c'.desc = c.desc ∧ (encCore F dd c').length ≤ (encCore F dd c).length + 16 * B + 12 := by
  unfold voprfSimSyncBlindedSampled at h
  split_ifs at h
  · rw [WordInterface.eq_of_mem_lowerWith_pure h]
    exact ⟨rfl, by omega⟩
  · split at h
    · rw [WordInterface.eq_of_mem_lowerWith_pure h]
      exact ⟨rfl, by omega⟩
    · obtain ⟨⟨sc, w⟩, hp, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hp
      obtain ⟨_, _⟩ := unit_bounds F hp
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      exact ⟨rfl, by enc_len [encCore_apply]⟩
  · rw [WordInterface.eq_of_mem_lowerWith_pure h]
    exact ⟨rfl, by enc_len [encCore_apply]⟩

private theorem ensureH1_growth {b k B : ℕ} {c c' : VOPRFSimCore F} {sc : UnitScalar}
    {x : List Bool} (hx : x.length ≤ B) (ho : (encNat (F.order c.desc)).length ≤ B)
    (h : (sc, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimEnsureH1Sampled F k x c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 20 * B + 16 := by
  unfold voprfSimEnsureH1Sampled at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  · obtain ⟨⟨_, _⟩, hp, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hp
    have _ := (unit_bounds F hp).1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
    enc_len [encCore_apply]

private theorem ensureHChal_growth {b k B T : ℕ} {c c' : VOPRFSimCore F} {ch : ℕ}
    {tr : DLEQTranscript} (htr : (encDLEQTranscript tr).length ≤ T)
    (ho : (encNat (F.order c.desc)).length ≤ B)
    (h : (ch, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimEnsureHChalSampled F k tr c))) :
    (encNat ch).length ≤ B ∧
      (encCore F dd c').length ≤ (encCore F dd c).length + 8 * T + 4 * B + 16 := by
  unfold voprfSimEnsureHChalSampled at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    exact ⟨(length_encNat_mono (Nat.mod_lt _ (F.prime_order c'.desc).pos).le).trans ho, by omega⟩
  · obtain ⟨_, hp, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hp
    have hch := (length_encNat_mono
      (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hp).le).trans ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
    exact ⟨hch, by enc_len [encCore_apply]⟩

private theorem net_growth {b k B : ℕ} {c c' : VOPRFSimCore F} {r : VOPRFNetR F.Desc}
    {C : Finset (Fin 2)} {st : VOPRFStatus F.Desc (List Bool)} {q : VOPRFNetQ}
    (ho : (encNat (F.order c.desc)).length ≤ B) (he : F.elemLenBound c.desc ≤ B)
    (h : (r, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimHandleNetSampled F k C st q c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 100 * B + 200 := by
  have hsame {v : VOPRFNetR F.Desc} {c₀ : VOPRFSimCore F}
      (hm : (r, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b (pure (v, c₀))))
      (hle : (encCore F dd c₀).length ≤ (encCore F dd c).length + 100 * B + 200) :
      (encCore F dd c').length ≤ (encCore F dd c).length + 100 * B + 200 :=
    (Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hm)).2 ▸ hle
  cases q with
  | readParams | readBlinded | readResponse => exact hsame h (by omega)
  | publishPK | registerPK _ =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet] at h
    split_ifs at h
    · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      exact hsame hret (by omega)
    · exact hsame h (by omega)
  | deliverToServer a =>
    dsimp only [voprfSimHandleNetSampled] at h
    cases hck : st.committedKey with
    | none =>
      simp only [hck] at h
      exact hsame h (by omega)
    | some pk =>
      simp only [hck] at h
      split_ifs at h with hg
      · obtain ⟨hpk, hall⟩ := Bool.and_eq_true_iff.mp hg
        have ha := (allowVDeliverToServer_honest hall).2
        have hb := F.isElem_smul_of_isElem c.simKey ha
        have _ := length_smul_le_elemLenBound_of_isElem F (a := c.simKey) ha
        obtain ⟨rn, _, hrest⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
        obtain ⟨⟨ch, c₁⟩, hch, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
        obtain ⟨_, hc₁⟩ := ensureHChal_growth F dd (length_dleqCommit_le F _ hpk ha hb) ho hch
        have _ := length_encNat_mono (ZMod.val_lt ((rn : ZMod (F.order c.desc)) -
          (ch : ZMod (F.order c.desc)) * (c.simKey : ZMod (F.order c.desc)))).le
        have _ := length_encNat_add_le c₁.serverUsed 1
        refine hsame hret ?_
        enc_len [dleqRespond, encCore_apply, encVOPRFServerResp_apply, encDLEQProof_apply] at hc₁ ⊢
      · exact hsame h (by omega)
  | deliverToClient resp =>
    dsimp only [voprfSimHandleNetSampled] at h
    split at h
    · rename_i pk sc aSim _ _
      rcases WordInterface.mem_lowerWith_ite h with ⟨hg, h⟩ | ⟨_, h⟩
      · obtain ⟨⟨hpk, ha⟩, hall⟩ := (by simpa only [Bool.and_eq_true] using hg :
          (F.isElem (c.desc, pk) = true ∧ F.isElem (c.desc, aSim) = true) ∧ _)
        have htr := length_encDLEQTranscript_dleqVerifyTranscript_le F resp.proof hpk ha
          (allowVDeliverToClient_parts hall).2.2
        obtain ⟨⟨_, c₁⟩, hch, hrest⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
        have hc₁ := (ensureHChal_growth F dd htr ho hch).2
        dsimp only at hrest
        split_ifs at hrest
        · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
          exact hsame hret (by enc_len [encCore_apply] at hc₁ ⊢)
        · exact hsame hrest (by omega)
        · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
          exact hsame hret (by enc_len [encCore_apply] at hc₁ ⊢)
        · exact hsame hrest (by omega)
      · exact hsame h (by omega)
    · exact hsame h (by omega)

private theorem store_growth {B : ℕ} (c : VOPRFSimCore F) {x u : List Bool}
    (hx : x.length ≤ B) (hu : u.length ≤ B) {y : ℕ} (hy : (encNat y).length ≤ B) :
    (encCore F dd { c with h2Cache := ((x, u), y) :: c.h2Cache }).length ≤
      (encCore F dd c).length + 28 * B + 20 := by
  enc_len [encCore_apply]

private theorem fresh_growth {out : ℕ → ℕ} {b k B : ℕ} {c c' : VOPRFSimCore F}
    {x u : List Bool} {v : VOPRFROValue} (hx : x.length ≤ B) (hu : u.length ≤ B)
    (hout : out k ≤ B) (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimSampleH2 F out k x u c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 28 * B + 20 := by
  obtain ⟨y, hy, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hy
  obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
  exact store_growth F dd c hx hu ((mem_support_dyadicSample_length out k hy).trans hout)

private theorem roOther_growth {α : Type} {b B : ℕ} {c c' : VOPRFSimCore F}
    {key : VOPRFROQuery F} {v : VOPRFROValue} {samp : ProbComp α} {tag : α → VOPRFROValue}
    (hkey : ((voprfROPort F dd).query key).length ≤ 2 * B + 3)
    (hval : ∀ a ∈ samp.eval.support, ((voprfROPort F dd).reply (tag a)).length ≤ B + 2)
    (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (match c.roOther.lookup key with
        | some r => pure (r, c)
        | none => do
          let a ← ProbOracleComp.sample samp
          return (tag a, { c with roOther := (key, tag a) :: c.roOther })))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 48 * B + 48 := by
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  · obtain ⟨a, ha, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at ha
    have _ := hval a ha
    obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
    enc_len [encCore_apply]

private abbrev Window (b D : ℕ) := ∀ w : List Bool, w.length ≤ b →
  ((voprfIdealNetPort F dd).reply ((voprfIdealNetPort F dd).replyDecoder.decode w)).length ≤ D

private theorem query_bound {b D : ℕ} (hw : Window F dd b D) {q : VOPRFIdealNetQ}
    {r : VOPRFIdealNetR F} (h : r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (wire F dd) b (queryNet q))) :
    ((voprfIdealNetPort F dd).reply r).length ≤ D := by
  obtain ⟨w, hl, rfl⟩ := (wire F dd).exists_word_of_mem_support_lowerWith_query b q h
  exact hw w hl

private theorem hashOut_growth {out : ℕ → ℕ} {b k B D : ℕ} {C : Finset (Fin 2)}
    {c c' : VOPRFSimCore F} {v : VOPRFROValue} {x u : List Bool}
    (hx : x.length ≤ B) (hu : u.length ≤ B) (ho : (encNat (F.order c.desc)).length ≤ B)
    (hout : out k ≤ B) (hw : Window F dd b D) (hD : D ≤ B)
    (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimHandleROSampled F out k C (.hashOut x u) c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 48 * B + 48 := by
  simp only [voprfSimHandleROSampled] at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  have hf := fun c₁ => fresh_growth F dd (v := v) (c := c₁) (c' := c') (b := b) hx hu hout
  split_ifs at h
  all_goals try exact (hf c h).trans (by omega)
  all_goals
    obtain ⟨⟨_, c₁⟩, he, hrest⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    have _ := ensureH1_growth F dd hx ho he
    try split at hrest
  all_goals try exact (hf c₁ hrest).trans (by omega)
  all_goals
    obtain ⟨_, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
    have hlen := query_bound F dd hw hr
    split at hret
    · rename_i y
      have hy' : (encNat y).length ≤ B := by
        enc_len [voprfIdealNetPort, WordPort.sum, length_voprfBackPort_evalResult,
          voprfPartyPort, WordPort.party, voprfInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
          voprfOutputEquiv, Equiv.toEmbedding, Function.Embedding.trans_apply,
          Function.Embedding.coeFn_mk, Equiv.coe_fn_mk] at hlen ⊢
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
      exact (store_growth F dd c₁ hx hu hy').trans (by omega)
    · exact (hf c₁ hret).trans (by omega)

private theorem ro_growth {out : ℕ → ℕ} {b k B D : ℕ} {C : Finset (Fin 2)}
    {c c' : VOPRFSimCore F} {v : VOPRFROValue} {q : VOPRFROQuery F}
    (hq : voprfROPayloadLen F q ≤ B) (ho : (encNat (F.order c.desc)).length ≤ B)
    (hout : out k ≤ B) (hw : Window F dd b D) (hD : D ≤ B)
    (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimHandleROSampled F out k C q c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 48 * B + 48 := by
  cases q with
  | hashOut x u =>
    simp only [voprfROPayloadLen] at hq
    exact hashOut_growth F dd (by omega) (by omega) ho hout hw hD h
  | hashGroup d x =>
    simp only [voprfROPayloadLen] at hq
    dsimp only [voprfSimHandleROSampled] at h
    split_ifs at h
    · obtain ⟨⟨_, c₁⟩, he, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      have _ := ensureH1_growth F dd (by omega) ho he
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
      omega
    · refine roOther_growth F dd (b := b) (B := B) (c := c) (c' := c') (v := v)
        (key := .hashGroup d x) (samp := sampleUnitElemSampled F k d)
        (tag := fun p => .groupElem p.2) ?_ (fun ⟨_, w⟩ hp => ?_) h
      · change (encROQRaw F (.inl (d, x))).length ≤ _
        enc_len [encROQRaw]
      · have _ := (unit_bounds F hp).2
        change (encSum encBits (encSum encNat encNat) (.inl w)).length ≤ _
        enc_len
  | hashChal d tr =>
    simp only [voprfROPayloadLen] at hq
    dsimp only [voprfSimHandleROSampled] at h
    split_ifs at h
    · obtain ⟨⟨_, c₁⟩, hc, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      have _ := (ensureHChal_growth F dd (T := B) (by omega) ho hc).2
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
      omega
    · refine roOther_growth F dd (b := b) (B := B) (c := c) (c' := c') (v := v)
        (key := .hashChal d tr) (samp := F.toPrimeOrderGroupFamily.sampleExp k d)
        (tag := VOPRFROValue.chal) ?_ (fun ch hp => ?_) h
      · change (encROQRaw F (.inr (.inr (d, tr)))).length ≤ _
        enc_len [encROQRaw]
      · have _ := length_encNat_mono
          (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hp).le
        change (encSum encBits (encSum encNat encNat) (.inr (.inr ch))).length ≤ _
        enc_len

private theorem withCore_growth {α β : Type} {b k B D : ℕ} {C : Finset (Fin 2)}
    {s s' : VOPRFSimState F} {v fb : α} (wrap : β → α)
    (step : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (β × VOPRFSimCore F))
    (hw : Window F dd b D) (hD : D ≤ B)
    (hgroup : ∀ d, (F.encDesc d).length ≤ D →
      (encNat (F.order d)).length ≤ B ∧ F.elemLenBound d ≤ B)
    (hstep : ∀ st (c : VOPRFSimCore F) r c', (encNat (F.order c.desc)).length ≤ B →
      F.elemLenBound c.desc ≤ B → (r, c') ∈ OracleComp.support
        (ProbOracleComp.lowerWith (wire F dd) b (step st c)) →
      (encCore F dd c').length ≤ (encCore F dd c).length + 100 * B + 200)
    (h : (v, s') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimWithCoreSampled F k C fb (fun st c => do
        let (r, c') ← step st c
        return (wrap r, c')) s))) :
    (encState F dd s').length ≤ (encState F dd s).length + (120 * B + 244) := by
  unfold voprfSimWithCoreSampled at h
  obtain ⟨_ | st, hst, hrest⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrest)
    omega
  have hd : (F.encDesc st.param).length ≤ D := by
    obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hst
    have hlen := query_bound F dd hw hr
    rcases r with _ | (st' | _) <;> dsimp only at hret <;>
      have heq := WordInterface.eq_of_mem_lowerWith_pure hret
    · contradiction
    · obtain rfl := Option.some.inj heq
      enc_len [voprfIdealNetPort, WordPort.sum, length_voprfBackPort_status] at hlen ⊢
    · contradiction
  obtain ⟨ho, he⟩ := hgroup st.param hd
  obtain ⟨c₀, hi, hguard⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
  have h₀ := init_growth F dd (hd.trans hD) ho hi
  rcases WordInterface.mem_lowerWith_ite hguard with ⟨hg, hsync⟩ | ⟨_, hf⟩
  · have heq := F.encDesc.injective (beq_iff_eq.mp hg)
    rw [← heq] at ho he
    obtain ⟨c₁, h₁, hrun⟩ := WordInterface.mem_lowerWith_bind_iff.mp hsync
    obtain ⟨hd₁, _⟩ := sync_growth F dd ho he h₁
    rw [← hd₁] at ho he
    simp only [bind_assoc, pure_bind] at hrun
    obtain ⟨⟨r, c₂⟩, h₂, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrun
    have _ := hstep st c₁ r c₂ ho he h₂
    obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
    enc_len [encState_apply] at h₀ ⊢
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hf)
    omega

private theorem length_voprfSimSampledHandle {out : ℕ → ℕ} {k b B D : ℕ} {C : Finset (Fin 2)}
    {s s' : VOPRFSimState F} {v : RealR F} {q : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)}
    (hq : voprfExecPayloadLen F (.inr q) ≤ B) (hout : out k ≤ B)
    (hw : Window F dd b D) (hD : D ≤ B)
    (hgroup : ∀ d, (F.encDesc d).length ≤ D →
      (encNat (F.order d)).length ≤ B ∧ F.elemLenBound d ≤ B)
    (h : (v, s') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (voprfSimSampledHandle F out k C q s))) :
    ((voprfSimStateCodec F dd).enc s').length ≤
      ((voprfSimStateCodec F dd).enc s).length + (120 * B + 244) := by
  dsimp only [voprfSimStateCodec, WordCodec.ofDecoder]
  have hro (rq : VOPRFROQuery F) (fb : RealR F) (wrap : VOPRFROValue → RealR F)
      (hrq : voprfROPayloadLen F rq ≤ B) :=
    withCore_growth F dd (k := k) (C := C) (s := s) (s' := s') (fb := fb) (v := v)
      wrap (fun _ c => voprfSimHandleROSampled F out k C rq c) hw hD hgroup
      (fun _ _ _ _ ho _ hm => (ro_growth F dd hrq ho hout hw hD hm).trans (by omega))
  rcases q with _ | (nq | (⟨_, rq⟩ | rq)) <;> dsimp only [voprfSimSampledHandle] at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  · exact withCore_growth F dd (α := RealR F) (β := VOPRFNetR F.Desc) (b := b) (k := k)
      (B := B) (D := D) (C := C) (s := s) (s' := s') (v := v) (fb := .inr (.inl .ack))
      (fun r => .inr (.inl r)) (fun st c => voprfSimHandleNetSampled F k C st nq c) hw hD hgroup
      (fun _ _ _ _ ho he hm => net_growth F dd ho he hm) h
  · split_ifs at h
    · exact hro rq (.inr (.inr (.inl none))) (fun r => .inr (.inr (.inl (some r)))) hq h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      omega
  · exact hro rq (.inr (.inr (.inr (.digest 0)))) (fun r => .inr (.inr (.inr r))) hq h

/-- The fair-coin VOPRF simulator is strict PPT with arbitrary reply windows and arbitrary stored
states. The additive bound charges new descriptors, DLEQ transcripts, and digests to the reply
decoder, and new off-group or challenge-oracle entries to the decoded request. No group hardness is
needed. -/
theorem isPPT_voprfSimSampled {out : ℕ → ℕ} (hout : ComputableInPolyTime out encUnary encUnary) :
    (voprfSimSampled F out).IsPPT (voprfIdealNetPort F dd) (voprfRealNetPort F dd) := by
  obtain ⟨a, b, hw⟩ := (voprfIdealNetPort F dd).exists_decodeReply_length_bound
  obtain ⟨c, d, ho⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨e, f, he⟩ := (F.computableInPolyTime_elemLenBound
    (show ComputableInPolyTime (fun x => x) F.encDesc F.encDesc from .id')).polyBounded.exists_le
  obtain ⟨u, g, hu⟩ := (polyBounded_voprfReqPayloadBound F dd).exists_le
  let D (p : PPTParam 2) := a * (p.replyBound + 1) ^ b
  let B (p : PPTParam 2) (w : List Bool) := D p + c * (D p + 1) ^ d + e * (D p + 1) ^ f +
    out p.secParam + u * (w.length + 1) ^ g
  have hi : ComputableInPolyTime (fun p : PPTParam 2 =>
      ({ secParam := p.secParam } : VOPRFSimState F)) (encPPTParam 2) (encState F dd) := by fun_prop
  refine ⟨{
    codec := fun _ _ => voprfSimStateCodec F dd
    init := (isPPTOn_iff_encoded.mp hi.isPPTOn).congr fun _ => rfl
    handle := (PPTCertificate.ofDecoder_branch (stateDecoder F dd) (voprfRealNetPort F dd)
      (isOraclePPTOn_voprfSimSampledHandle F dd hout)).congr fun _ _ _ _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder (stateDecoder F dd)
    growth := fun p w => 120 * B p w + 244
    growth_poly := (show ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool => 120 * B x.1 x.2 + 244)
        (encProd (encPPTParam 2) encBits) encUnary by realize_ppt [B, D]).polyBounded
    preserve := ?_ }⟩
  rintro p ⟨_, w⟩ s res hres
  obtain ⟨⟨v, s'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  change VOPRFSimState F at s s'
  change RealR F at v
  change (v, s') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) p.replyBound
    (voprfSimSampledHandle F out p.secParam p.corrupted
      ((voprfRealNetPort F dd).queryDecoder.decode w)
      ((stateDecoder F dd).decode (encState F dd s)))) at hy
  rw [(stateDecoder F dd).decode_enc s] at hy
  refine length_voprfSimSampledHandle F dd (B := B p w) (D := D p)
    ((Nat.le_add_left _ _).trans ((hu w).trans ?_)) ?_ (hw p.replyBound) ?_ (fun x hx => ?_) hy
  · dsimp only [B]
    omega
  · dsimp only [B]
    omega
  · dsimp only [B]
    omega
  have _ := (ho x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.add_le_add_right hx 1) d))
  have _ := (he x).trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_left
    (Nat.add_le_add_right hx 1) f))
  dsimp only [B]
  omega

end Cslib.Crypto.Protocols.UC.VOPRF

end
