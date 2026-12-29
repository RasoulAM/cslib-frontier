/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT for the fair-coin OPRF simulator

In the pull-based word-port model, `oprfSimSampled` stores replies across activations.
The descriptor guard bounds fresh state by the decoded status reply even from an arbitrary
initial state. This gives additive growth depending on the reply window, not steadiness.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.oprfBackPort`: word port for the ideal OPRF backdoor.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfIdealNetPort`: routed ideal network word port.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.length_oprfBackPort_status`,
  `Cslib.Crypto.Protocols.UC.OPRF.length_oprfBackPort_evalResult`: reply-length formulas for the
  ideal backdoor port.
* `Cslib.Crypto.Protocols.UC.OPRF.isPPT_oprfSimSampled`: uniform strict-PPT certificate for the
  fair-coin simulator.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC

private enc_structure encStatus (F : DecodablePrimeOrderGroupFamily) : OPRFStatus F.Desc where
  param : F.encDesc, allowed : encNat, pending : encBool

private def statusDecoder (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc) :
    Decoder (encStatus F) :=
  (Decoder.pair dd (Decoder.pair Decoder.nat Decoder.bool)).map
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun st => (st.param, st.allowed, st.pending))
    (fun _ => rfl) (fun _ => rfl)

private def backQ : OPRFBackQ ≃ Unit ⊕ Option (List Bool) ⊕ (List Bool × List Bool) :=
  port_equiv% (OPRFBackQ ≃ Unit ⊕ Option (List Bool) ⊕ (List Bool × List Bool))
    | .status <=> .inl ()
    | .deliver t <=> .inr (.inl t)
    | .offlineEval t x <=> .inr (.inr (t, x))

private def backR (D : Type) : OPRFBackR D ≃ OPRFStatus D ⊕ Option ℕ :=
  port_equiv% (OPRFBackR D ≃ OPRFStatus D ⊕ Option ℕ)
    | .status st <=> .inl st
    | .evalResult v <=> .inr v

/-- Backdoor of the ideal OPRF. Requests encode status,
delivery or offline evaluation by nested sum tags. Replies carry a status record (framed
parameter, binary allowance, pending bit) or an optional binary digest. -/
def oprfBackPort (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc) :
    WordPort OPRFBackQ (OPRFBackR F.Desc) :=
  WordPort.ofEquiv backQ
    (Decoder.sum Decoder.unit (Decoder.sum (Decoder.option Decoder.bits)
      (Decoder.pair Decoder.bits Decoder.bits))) (backR F.Desc)
    (Decoder.sum (statusDecoder F dd) (Decoder.option Decoder.nat))

/-- Routed ideal network: party and backdoor requests distinguished by a sum tag. -/
@[expose] def oprfIdealNetPort (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc) :
    WordPort OPRFIdealNetQ (OPRFIdealNetR F) :=
  WordPort.sum (oprfPartyPort F dd) (oprfBackPort F dd)

private dec_structure encScalar scalarDecoder : UnitScalar where
  fwd : Decoder.nat, inv : Decoder.nat

private dec_structure encCore coreDecoder (F : DecodablePrimeOrderGroupFamily)
    (dd : Decoder F.encDesc) : OPRFSimCore F where
  desc : dd, key : Decoder.nat,
  h1Trapdoor : (Decoder.list (Decoder.pair Decoder.bits scalarDecoder)),
  h1Other : (Decoder.list (Decoder.pair (oprfROPort F dd).queryDecoder Decoder.bits)),
  h2Cache : (Decoder.list (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.nat)),
  simBlinded : (Decoder.option (Decoder.pair scalarDecoder Decoder.bits)),
  simResp : (Decoder.option Decoder.bits), serverUsed : Decoder.nat

private dec_structure encState stateDecoder (F : DecodablePrimeOrderGroupFamily)
    (dd : Decoder F.encDesc) : OPRFSimState F where
  secParam : Decoder.unary, core : (Decoder.option (coreDecoder F dd))

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)

@[local fun_prop] private theorem sampleUnit_ppt {α : Type} {e : α ↪ List Bool}
    {k : α → ℕ} {d : α → F.Desc} (hk : ComputableInPolyTime k e encUnary)
    (hd : ComputableInPolyTime d e F.encDesc) :
    IsPPTOn e (encProd encScalar encBits) (fun a => sampleUnitElemSampled F (k a) (d a)) := by
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hk hd
  have _ := @computableInPolyTime_powMod
  realize_ppt [sampleUnitElemSampled, unitScalarOfNat]

private abbrev wire := WordInterface.net (oprfIdealNetPort F dd)

private theorem init_ppt :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encState F dd)) (encStatus F))
      (encCore F dd) fun z => ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simInitCoreSampled F z.1.1.secParam z.2 z.1.2) := by
  have _ := @PrimeOrderGroupFamily.isPPTOn_sampleExp
  unfold simInitCoreSampled
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem sync_ppt :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encStatus F)) (encCore F dd))
      (encCore F dd) fun z => ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simSyncBlindedSampled F z.1.1.secParam z.1.1.corrupted z.1.2 z.2) := by
  unfold simSyncBlindedSampled
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_option_elim,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem ensure_ppt :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) encBits) (encCore F dd))
      (encProd encScalar (encCore F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simEnsureH1Sampled F z.1.1.secParam z.1.2 z.2) := by
  unfold simEnsureH1Sampled
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem replyCases {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {k : α × OPRFIdealNetR F → FunctionOracleComp Unit β}
    (hn : IsOraclePPTOn ea eb fun x => k (x, .inl none))
    (hd : IsOraclePPTOn (encProd ea F.encDesc) eb fun x => k (x.1, .inl (some (.params x.2))))
    (hv : IsOraclePPTOn (encProd ea encNat) eb fun x => k (x.1, .inl (some (.value x.2))))
    (hs : IsOraclePPTOn (encProd ea (encStatus F)) eb fun x => k (x.1, .inr (.status x.2)))
    (he : IsOraclePPTOn ea eb fun x => k (x, .inr (.evalResult none)))
    (hy : IsOraclePPTOn (encProd ea encNat) eb fun x => k (x.1, .inr (.evalResult (some x.2)))) :
    IsOraclePPTOn (encProd ea (oprfIdealNetPort F dd).reply) eb k := by
  refine IsOraclePPTOn.of_sum_snd (IsOraclePPTOn.of_option_snd hn ?_) ?_
  · exact IsOraclePPTOn.transport_snd (oprfOutputEquiv F.Desc)
      (eb' := encSum F.encDesc encNat) (.of_eq fun _ => rfl) (IsOraclePPTOn.of_sum_snd hd hv)
  · exact IsOraclePPTOn.transport_snd (backR F.Desc)
      (eb' := encSum (encStatus F) (encOption encNat)) (.of_eq fun _ => rfl)
      (IsOraclePPTOn.of_sum_snd hs (IsOraclePPTOn.of_option_snd he hy))

private theorem status_ppt :
    IsOraclePPTOn (encPPTParam 2) (encOption (encStatus F)) fun p =>
      ProbOracleComp.lowerWith (wire F dd) p.replyBound (simQueryStatus F) := by
  unfold simQueryStatus
  refine WordInterface.isOraclePPTOn_lowerWith_bind _
    ((oprfIdealNetPort F dd).isOraclePPTOn_netCall (by fun_prop) (by fun_prop)) ?_
  refine replyCases F dd ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ProbOracleComp.lowerWith_pure] <;>
    realize_ppt

@[local fun_prop] private theorem deliver_ppt {α : Type} {e : α ↪ List Bool}
    {t : α → Option (List Bool)} (ht : ComputableInPolyTime t e (encOption encBits)) :
    ComputableInPolyTime (fun a => OPRFBackQ.deliver (t a)) e (oprfBackPort F dd).query := by
  have h : ComputableInPolyTime (fun a => Sum.inr (Sum.inl (t a))) e
      (encSum encUnit (encSum (encOption encBits) (encProd encBits encBits))) := by realize_ppt
  exact h.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem offline_ppt {α : Type} {e : α ↪ List Bool}
    {t x : α → List Bool} (ht : ComputableInPolyTime t e encBits)
    (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => OPRFBackQ.offlineEval (t a) (x a)) e
      (oprfBackPort F dd).query := by
  have h : ComputableInPolyTime (fun a => Sum.inr (Sum.inr (t a, x a))) e
      (encSum encUnit (encSum (encOption encBits) (encProd encBits encBits))) := by realize_ppt
  exact h.of_enc_eq fun _ => rfl

private theorem net_ppt :
    IsOraclePPTOn
      (encProd (encProd (encProd (encPPTParam 2) (encStatus F)) (encCore F dd))
        (oprfOwnNetPort F dd).query)
      (encProd (oprfOwnNetPort F dd).reply (encCore F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.1.replyBound
        (simHandleNet F z.1.1.1.corrupted z.1.1.2 z.2 z.1.2) := by
  refine isOraclePPTOn_of_oprfNetQ_snd dd ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [simHandleNet, unblindWord]
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  · simp only [ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
    realize_ppt [allowDeliverToServer]
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_pure]
  refine IsOraclePPTOn.optionElim (payload := encProd encScalar encBits) (by fun_prop)
    (by realize_ppt) ?_
  refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt [allowDeliverToClient]) ?_ ?_
  · refine WordInterface.isOraclePPTOn_lowerWith_bind _
      ((oprfIdealNetPort F dd).isOraclePPTOn_netCall ?_ (by fun_prop)) ?_
    · realize_ppt [oprfIdealNetPort, WordPort.sum]
    · simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt

@[local fun_prop] private theorem inputEval_ppt {α : Type} {e : α ↪ List Bool}
    {x : α → List Bool} (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => OPRFInput.eval (x a)) e (oprfInputPort F dd).query := by
  have h : ComputableInPolyTime
      (fun a => (Sum.inr (.inr (.inr (.inl (x a)))) : Unit ⊕ List Bool ⊕ Unit ⊕ List Bool ⊕ Unit))
      e (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits encUnit)))) := by
    realize_ppt
  exact h.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem hashGroup_ppt {α : Type} {e : α ↪ List Bool}
    {d : α → F.Desc} {x : α → List Bool} (hd : ComputableInPolyTime d e F.encDesc)
    (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => OPRFROQuery.hashGroup (F := F) (d a) (x a)) e
      (oprfROPort F dd).query :=
  ((ComputableInPolyTime.sumInl (encProd F.encDesc encBits) (encProd encBits encBits)).comp
    (hd.prod hx)).of_enc_eq fun _ => rfl

private theorem hashGroupStep_ppt (outBits : ℕ → ℕ) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encCore F dd)) (encProd F.encDesc encBits))
      (encProd (oprfROPort F dd).reply (encCore F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simHandleROSampled F outBits z.1.1.secParam z.1.1.corrupted
          (.hashGroup z.2.1 z.2.2) z.1.2) := by
  dsimp only [simHandleROSampled, blindWord]
  refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
  · refine WordInterface.isOraclePPTOn_lowerWith_bind _
      (eb := encProd encScalar (encCore F dd)) ?_ ?_
    · refine (ensure_ppt F dd).preprocess
        (input := encProd (encProd (encPPTParam 2) (encCore F dd)) (encProd F.encDesc encBits))
        (prepare := fun z => ((z.1.1, z.2.2), z.1.2)) (by fun_prop)
    · simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt
  · option_match_to_elim
    simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
    realize_ppt

private theorem sampleH2_ppt {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary)
    {α : Type} {e : α ↪ List Bool}
    {p : α → PPTParam 2} {x u : α → List Bool} {c : α → OPRFSimCore F}
    (hp : ComputableInPolyTime p e (encPPTParam 2))
    (hx : ComputableInPolyTime x e encBits)
    (hu : ComputableInPolyTime u e encBits)
    (hc : ComputableInPolyTime c e (encCore F dd)) :
    IsOraclePPTOn e (encProd (oprfROPort F dd).reply (encCore F dd)) fun a =>
      ProbOracleComp.lowerWith (wire F dd) (p a).replyBound
        (simSampleH2 F outBits (p a).secParam (x a) (u a) (c a)) := by
  simp only [simSampleH2, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
    ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem hashOutStep_ppt {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encCore F dd)) (encProd encBits encBits))
      (encProd (oprfROPort F dd).reply (encCore F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simHandleROSampled F outBits z.1.1.secParam z.1.1.corrupted
          (.hashOut z.2.1 z.2.2) z.1.2) := by
  dsimp only [simHandleROSampled, blindWord, unblindWord]
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim]
  refine IsOraclePPTOn.optionElim (payload := encNat) (by fun_prop) ?_ ?_
  case refine_2 =>
    simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  have he := (ensure_ppt F dd).preprocess
    (input := encProd (encProd (encPPTParam 2) (encCore F dd)) (encProd encBits encBits))
    (prepare := fun z => ((z.1.1, z.2.1), z.1.2)) (by fun_prop)
  refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_
    (WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_)
  · refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt)
      (WordInterface.isOraclePPTOn_lowerWith_bind _ he ?_) ?_
    · refine WordInterface.isOraclePPTOn_lowerWith_bind _
        ((oprfIdealNetPort F dd).isOraclePPTOn_netCall ?_ (by fun_prop)) ?_
      · realize_ppt [oprfIdealNetPort, WordPort.sum]
      · refine replyCases F dd ?_ ?_ ?_ ?_ ?_ (by
          dsimp only
          simp only [ProbOracleComp.lowerWith_pure]
          realize_ppt)
        all_goals
          exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · refine WordInterface.isOraclePPTOn_lowerWith_bind _ he ?_
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
    · refine WordInterface.isOraclePPTOn_lowerWith_bind _
        ((oprfIdealNetPort F dd).isOraclePPTOn_netCall ?_ (by fun_prop)) ?_
      · realize_ppt [oprfIdealNetPort, WordPort.sum, oprfPartyPort, WordPort.party]
      · refine replyCases F dd ?_ ?_ (by
          dsimp only
          simp only [ProbOracleComp.lowerWith_pure]
          realize_ppt) ?_ ?_ ?_
        all_goals
          exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact sampleH2_ppt F dd hout (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private abbrev RealR := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)

private theorem withCore_ppt {Q R : Type} (eq : Q ↪ List Bool) (er : R ↪ List Bool)
    (fallback : RealR F) (wrap : R → RealR F)
    (step : PPTParam 2 → OPRFStatus F.Desc → OPRFSimCore F → Q → SimProg F (R × OPRFSimCore F))
    (hwrap : ComputableInPolyTime wrap er (oprfRealNetPort F dd).reply)
    (hstep : IsOraclePPTOn
      (encProd (encProd (encProd (encPPTParam 2) (encStatus F)) (encCore F dd)) eq)
      (encProd er (encCore F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.1.replyBound
        (step z.1.1.1 z.1.1.2 z.1.2 z.2)) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encState F dd)) eq)
      (encProd (oprfRealNetPort F dd).reply (encState F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simWithCoreSampled F z.1.1.secParam z.1.1.corrupted fallback (fun st c => do
          let (r, c') ← step z.1.1 st c z.2
          return (wrap r, c')) z.1.2) := by
  unfold simWithCoreSampled
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encOption (encStatus F)) ?_ ?_
  · exact (status_ppt F dd).preprocess ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  refine IsOraclePPTOn.of_option_snd ?_ ?_
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encCore F dd) ?_ ?_
  · exact (init_ppt F dd).preprocess
      (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))
  refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
  case refine_2 =>
    simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encCore F dd) ?_ ?_
  · refine (sync_ppt F dd).preprocess
      (prepare := fun z : (((PPTParam 2 × OPRFSimState F) × Q) × OPRFStatus F.Desc) ×
        OPRFSimCore F => ((z.1.1.1.1, z.1.2), z.2)) ?_
    fun_prop
  simp only [bind_assoc, pure_bind]
  refine WordInterface.isOraclePPTOn_lowerWith_bind _ (eb := encProd er (encCore F dd)) ?_ ?_
  · refine hstep.preprocess
      (prepare := fun z : ((((PPTParam 2 × OPRFSimState F) × Q) × OPRFStatus F.Desc) ×
        OPRFSimCore F) × OPRFSimCore F =>
          (((z.1.1.1.1.1, z.1.1.2), z.2), z.1.1.1.2)) ?_
    fun_prop
  · simp only [ProbOracleComp.lowerWith_pure]
    realize_ppt

private def oprfSimStateCodec : WordCodec (OPRFSimState F) :=
  WordCodec.ofDecoder (stateDecoder F dd)

private theorem isOraclePPTOn_oprfSimSampledHandle {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (oprfSimStateCodec F dd).enc)
        (oprfRealNetPort F dd).query)
      (encProd (oprfRealNetPort F dd).reply (oprfSimStateCodec F dd).enc) fun z =>
      ProbOracleComp.lowerWith (WordInterface.net (oprfIdealNetPort F dd)) z.1.1.replyBound
        (oprfSimSampledHandle F outBits z.1.1.secParam z.1.1.corrupted z.2 z.1.2) := by
  unfold oprfSimStateCodec
  dsimp only [WordCodec.ofDecoder]
  let ro := oprfROPort F dd
  have hro : IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encCore F dd)) ro.query)
      (encProd ro.reply (encCore F dd)) fun z =>
      ProbOracleComp.lowerWith (wire F dd) z.1.1.replyBound
        (simHandleROSampled F outBits z.1.1.secParam z.1.1.corrupted z.2 z.1.2) :=
    isOraclePPTOn_of_oprfROQuery_snd dd (hashGroupStep_ppt F dd outBits) (hashOutStep_ppt F dd hout)
  have hwrap (wrap : OPRFROValue → RealR F) (fb : RealR F)
      (hw : ComputableInPolyTime wrap ro.reply (oprfRealNetPort F dd).reply) :=
    withCore_ppt F dd ro.query ro.reply fb wrap
      (fun p _ c q => simHandleROSampled F outBits p.secParam p.corrupted q c) hw
      (by
        refine hro.preprocess (prepare := fun z :
          ((PPTParam 2 × OPRFStatus F.Desc) × OPRFSimCore F) × OPRFROQuery F =>
            ((z.1.1.1, z.1.2), z.2)) ?_
        fun_prop)
  refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_
    (IsOraclePPTOn.of_sum_snd ?_ ?_))
  · simp only [oprfSimSampledHandle, ProbOracleComp.lowerWith_pure]
    realize_ppt
  · exact withCore_ppt F dd _ _ (.inr (.inl .ack)) (fun r => .inr (.inl r))
      (fun p st c q => simHandleNet F p.corrupted st q c)
      (by realize_ppt [oprfRealNetPort, WordPort.sum]) (net_ppt F dd)
  · dsimp only [oprfSimSampledHandle]
    refine WordInterface.isOraclePPTOn_lowerWith_ite _ (by realize_ppt) ?_ ?_
    · refine (hwrap (fun r => .inr (.inr (.inl (some r)))) (.inr (.inr (.inl none)))
        (by realize_ppt [oprfRealNetPort, WordPort.sum, WordPort.party, ro])).preprocess
        (prepare := fun z : (PPTParam 2 × OPRFSimState F) × Fin 2 × OPRFROQuery F =>
          (z.1, z.2.2)) ?_
      fun_prop
    · simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt
  · exact hwrap (fun r => .inr (.inr (.inr r))) (.inr (.inr (.inr (.digest 0))))
      (by realize_ppt [oprfRealNetPort, WordPort.sum, ro])

/-! ### Additive state growth -/

/-- The ideal status reply costs two copies of the framed descriptor and allowance,
plus the pending bit and fixed framing. -/
theorem length_oprfBackPort_status (st : OPRFStatus F.Desc) :
    ((oprfBackPort F dd).reply (.status st)).length =
      2 * (F.encDesc st.param).length + 2 * (encNat st.allowed).length + 4 := by
  change (encSum (encStatus F) (encOption encNat) (.inl st)).length = _
  enc_len [encStatus_apply, encStatusFields]

/-- The offline evaluation reply carries a sum tag and an optional binary digest. -/
theorem length_oprfBackPort_evalResult (v : Option ℕ) :
    ((oprfBackPort F dd).reply (.evalResult v)).length = (encOption encNat v).length + 1 := by
  change (encSum (encStatus F) (encOption encNat) (.inr v)).length = _
  enc_len

private theorem unit_bounds {k : ℕ} {d : F.Desc} {sc : UnitScalar} {w : List Bool}
    (h : (sc, w) ∈ (sampleUnitElemSampled F k d).eval.support) :
    (encScalar sc).length ≤ 3 * (encNat (F.order d)).length + 1 ∧ w.length ≤ F.elemLenBound d := by
  obtain ⟨u, rfl, rfl⟩ := mem_support_sampleUnitElemSampled F k d h
  have hf := length_encNat_mono u.val.val_lt.le
  have hi := length_encNat_mono (u⁻¹).val.val_lt.le
  exact ⟨by enc_len [encScalar_apply, UnitScalar.ofUnit], F.length_encode_le_elemLenBound _ _⟩

private theorem init_growth {b k B : ℕ} {st : OPRFStatus F.Desc} {s : OPRFSimState F}
    {c : OPRFSimCore F} (hd : (F.encDesc st.param).length ≤ B)
    (ho : (encNat (F.order st.param)).length ≤ B)
    (h : c ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simInitCoreSampled F k st s))) :
    (encState F dd { s with core := some c }).length ≤ (encState F dd s).length + 4 * B + 32 := by
  cases he : s.core with
  | some c' =>
    simp only [simInitCoreSampled, he] at h
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure h
    enc_len [encState_apply, he]
  | none =>
    simp only [simInitCoreSampled, he] at h
    obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hr
    have hr' := length_encNat_mono
      (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hr).le
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    have hz := length_encNat_le_self 0
    enc_len [encState_apply, encCore_apply, he]

private theorem sync_growth {b k B : ℕ} {C : Finset (Fin 2)} {st : OPRFStatus F.Desc}
    {c c' : OPRFSimCore F} (ho : (encNat (F.order c.desc)).length ≤ B)
    (he : F.elemLenBound c.desc ≤ B)
    (h : c' ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simSyncBlindedSampled F k C st c))) :
    c'.desc = c.desc ∧ (encCore F dd c').length ≤ (encCore F dd c).length + 16 * B + 12 := by
  unfold simSyncBlindedSampled at h
  split_ifs at h
  · rw [WordInterface.eq_of_mem_lowerWith_pure h]
    exact ⟨rfl, by omega⟩
  · split at h
    · rw [WordInterface.eq_of_mem_lowerWith_pure h]
      exact ⟨rfl, by omega⟩
    · obtain ⟨⟨sc, w⟩, hp, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hp
      obtain ⟨hsc, hw⟩ := unit_bounds F hp
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      exact ⟨rfl, by enc_len [encCore_apply]⟩
  · rw [WordInterface.eq_of_mem_lowerWith_pure h]
    exact ⟨rfl, by enc_len [encCore_apply]⟩

private theorem ensure_growth {b k B : ℕ} {c c' : OPRFSimCore F} {sc : UnitScalar}
    {x : List Bool} (hx : x.length ≤ B) (ho : (encNat (F.order c.desc)).length ≤ B)
    (h : (sc, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simEnsureH1Sampled F k x c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 20 * B + 16 := by
  unfold simEnsureH1Sampled at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  · obtain ⟨⟨r, w⟩, hp, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hp
    have hr := (unit_bounds F hp).1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
    enc_len [encCore_apply]

private theorem net_growth {b B : ℕ} {c c' : OPRFSimCore F} {r : OPRFNetR F.Desc}
    {C : Finset (Fin 2)} {st : OPRFStatus F.Desc} {q : OPRFNetQ} (he : F.elemLenBound c.desc ≤ B)
    (h : (r, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simHandleNet F C st q c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 2 * B + 8 := by
  cases q <;> simp only [simHandleNet] at h
  all_goals try
    obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  · split at h
    · rename_i a ha
      have hel := length_smul_le_elemLenBound_of_isElem F (a := c.key)
        ((Bool.and_eq_true _ _).mp ha).2
      have hs := length_encNat_add_le c.serverUsed 1
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      enc_len [encCore_apply]
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      omega
  · split at h
    · split at h
      · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
        split_ifs <;> enc_len [encCore_apply]
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
        omega
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      omega

private theorem store_growth {B : ℕ} (c : OPRFSimCore F) {x u : List Bool}
    (hx : x.length ≤ B) (hu : u.length ≤ B) {y : ℕ} (hy : (encNat y).length ≤ B) :
    (encCore F dd { c with h2Cache := ((x, u), y) :: c.h2Cache }).length ≤
      (encCore F dd c).length + 28 * B + 20 := by
  enc_len [encCore_apply]

private theorem fresh_growth {out : ℕ → ℕ} {b k B : ℕ} {c c' : OPRFSimCore F}
    {x u : List Bool} {v : OPRFROValue} (hx : x.length ≤ B) (hu : u.length ≤ B)
    (hout : out k ≤ B) (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simSampleH2 F out k x u c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 28 * B + 20 := by
  obtain ⟨y, hy, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hy
  obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
  exact store_growth F dd c hx hu ((mem_support_dyadicSample_length out k hy).trans hout)

private abbrev Window (b D : ℕ) := ∀ w : List Bool, w.length ≤ b →
  ((oprfIdealNetPort F dd).reply ((oprfIdealNetPort F dd).replyDecoder.decode w)).length ≤ D

private theorem query_bound {b D : ℕ} (hw : Window F dd b D) {q : OPRFIdealNetQ}
    {r : OPRFIdealNetR F} (h : r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (wire F dd) b (queryNet q))) :
    ((oprfIdealNetPort F dd).reply r).length ≤ D := by
  obtain ⟨w, hl, rfl⟩ := (wire F dd).exists_word_of_mem_support_lowerWith_query b q h
  exact hw w hl

private theorem status_bound {b D : ℕ} (hw : Window F dd b D) {st : OPRFStatus F.Desc}
    (h : some st ∈ OracleComp.support
      (ProbOracleComp.lowerWith (wire F dd) b (simQueryStatus F))) :
    (F.encDesc st.param).length ≤ D := by
  unfold simQueryStatus at h
  obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  have hlen := query_bound F dd hw hr
  rcases r with _ | (st' | _) <;> dsimp only at hret <;>
    have he := WordInterface.eq_of_mem_lowerWith_pure hret
  · contradiction
  · obtain rfl := Option.some.inj he
    enc_len [oprfIdealNetPort, WordPort.sum, length_oprfBackPort_status] at hlen ⊢
  · contradiction

private theorem hashOut_growth {out : ℕ → ℕ} {b k B D : ℕ} {C : Finset (Fin 2)}
    {c c' : OPRFSimCore F} {v : OPRFROValue} {x u : List Bool}
    (hx : x.length ≤ B) (hu : u.length ≤ B) (ho : (encNat (F.order c.desc)).length ≤ B)
    (hout : out k ≤ B) (hw : Window F dd b D) (hD : D ≤ B)
    (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simHandleROSampled F out k C (.hashOut x u) c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 48 * B + 36 := by
  simp only [simHandleROSampled] at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  have hf := fun c₁ => fresh_growth F dd (v := v) (c := c₁) (c' := c') (b := b) hx hu hout
  split_ifs at h
  all_goals try exact (hf c h).trans (by omega)
  all_goals
    obtain ⟨⟨sc, c₁⟩, he, hrest⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    have h₁ := ensure_growth F dd hx ho he
    try split at hrest
  all_goals try exact (hf c₁ hrest).trans (by omega)
  all_goals
    obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
    have hlen := query_bound F dd hw hr
    split at hret
    · rename_i y
      have hy' : (encNat y).length ≤ B := by
        enc_len [oprfIdealNetPort, WordPort.sum, length_oprfBackPort_evalResult,
          oprfPartyPort, WordPort.party, oprfInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
          oprfOutputEquiv, Equiv.toEmbedding, Function.Embedding.trans_apply,
          Function.Embedding.coeFn_mk, Equiv.coe_fn_mk] at hlen ⊢
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
      exact (store_growth F dd c₁ hx hu hy').trans (by omega)
    · exact (hf c₁ hret).trans (by omega)

private theorem ro_growth {out : ℕ → ℕ} {b k B D : ℕ} {C : Finset (Fin 2)}
    {c c' : OPRFSimCore F} {v : OPRFROValue} {q : OPRFROQuery F}
    (hq : oprfExecPayloadLen F (.inr (.inr (.inr (.inr q)))) ≤ B)
    (ho : (encNat (F.order c.desc)).length ≤ B)
    (hout : out k ≤ B) (hw : Window F dd b D) (hD : D ≤ B)
    (h : (v, c') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simHandleROSampled F out k C q c))) :
    (encCore F dd c').length ≤ (encCore F dd c).length + 48 * B + 36 := by
  cases q with
  | hashOut x u =>
    simp only [oprfExecPayloadLen] at hq
    exact hashOut_growth F dd (by omega) (by omega) ho hout hw hD h
  | hashGroup d x =>
    simp only [oprfExecPayloadLen] at hq
    simp only [simHandleROSampled] at h
    split at h
    · obtain ⟨⟨sc, c₁⟩, he, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
      have h₁ := ensure_growth F dd (by omega) ho he
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
      omega
    · split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
        omega
      · obtain ⟨⟨sc, w⟩, hp, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
        rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hp
        have hwl := (unit_bounds F hp).2
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
        have hkey : ((oprfROPort F dd).query (.hashGroup d x)).length ≤ 2 * B + 2 := by
          change (encSum (encProd F.encDesc encBits) (encProd encBits encBits)
            (.inl (d, x))).length ≤ _
          enc_len
        enc_len [encCore_apply]

private theorem withCore_growth {α β : Type} {b k B D : ℕ} {C : Finset (Fin 2)}
    {s s' : OPRFSimState F} {v fb : α} (wrap : β → α)
    (step : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (β × OPRFSimCore F))
    (hw : Window F dd b D) (hD : D ≤ B)
    (hgroup : ∀ d, (F.encDesc d).length ≤ D →
      (encNat (F.order d)).length ≤ B ∧ F.elemLenBound d ≤ B)
    (hstep : ∀ st (c : OPRFSimCore F) r c', (encNat (F.order c.desc)).length ≤ B →
      F.elemLenBound c.desc ≤ B → (r, c') ∈ OracleComp.support
        (ProbOracleComp.lowerWith (wire F dd) b (step st c)) →
      (encCore F dd c').length ≤ (encCore F dd c).length + 48 * B + 36)
    (h : (v, s') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) b
      (simWithCoreSampled F k C fb (fun st c => do
        let (r, c') ← step st c
        return (wrap r, c')) s))) :
    (encState F dd s').length ≤ (encState F dd s).length + (68 * B + 80) := by
  unfold simWithCoreSampled at h
  obtain ⟨_ | st, hst, hrest⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrest)
    omega
  have hd := status_bound F dd hw hst
  obtain ⟨ho, he⟩ := hgroup st.param hd
  obtain ⟨c₀, hi, hguard⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrest
  have h₀ := init_growth F dd (hd.trans hD) ho hi
  rcases WordInterface.mem_lowerWith_ite hguard with ⟨hg, hsync⟩ | ⟨_, hf⟩
  · have heq := F.encDesc.injective (beq_iff_eq.mp hg)
    rw [← heq] at ho he
    obtain ⟨c₁, h₁, hrun⟩ := WordInterface.mem_lowerWith_bind_iff.mp hsync
    obtain ⟨hd₁, h₁'⟩ := sync_growth F dd ho he h₁
    rw [← hd₁] at ho he
    simp only [bind_assoc, pure_bind] at hrun
    obtain ⟨⟨r, c₂⟩, h₂, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hrun
    have h₂' := hstep st c₁ r c₂ ho he h₂
    obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret)
    enc_len [encState_apply] at h₀ ⊢
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hf)
    omega

private theorem length_oprfSimSampledHandle {out : ℕ → ℕ} {k b B D : ℕ} {C : Finset (Fin 2)}
    {s s' : OPRFSimState F}
    {v : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)}
    {q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)}
    (hq : oprfExecPayloadLen F (.inr q) ≤ B) (hout : out k ≤ B)
    (hw : ∀ w : List Bool, w.length ≤ b →
      ((oprfIdealNetPort F dd).reply ((oprfIdealNetPort F dd).replyDecoder.decode w)).length ≤ D)
    (hD : D ≤ B)
    (hgroup : ∀ d, (F.encDesc d).length ≤ D →
      (encNat (F.order d)).length ≤ B ∧ F.elemLenBound d ≤ B)
    (h : (v, s') ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (oprfIdealNetPort F dd)) b
      (oprfSimSampledHandle F out k C q s))) :
    ((oprfSimStateCodec F dd).enc s').length ≤
      ((oprfSimStateCodec F dd).enc s).length + (68 * B + 80) := by
  dsimp only [oprfSimStateCodec, WordCodec.ofDecoder]
  have hro (rq : OPRFROQuery F) (fb : RealR F) (wrap : OPRFROValue → RealR F)
      (hrq : oprfExecPayloadLen F (.inr (.inr (.inr (.inr rq)))) ≤ B) :=
    withCore_growth F dd (k := k) (C := C) (s := s) (s' := s') (fb := fb) (v := v)
      wrap (fun _ c => simHandleROSampled F out k C rq c) hw hD hgroup
      (fun _ _ _ _ ho _ hm => ro_growth F dd hrq ho hout hw hD hm)
  rcases q with _ | (q | (⟨i, rq⟩ | rq)) <;> dsimp only [oprfSimSampledHandle] at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
    omega
  · refine withCore_growth F dd (α := RealR F) (β := OPRFNetR F.Desc)
      (k := k) (C := C) (s := s) (s' := s') (v := v) (fb := .inr (.inl .ack))
      (fun r => .inr (.inl r)) (fun st c => simHandleNet F C st q c) hw hD hgroup ?_ h
    exact fun _ _ _ _ _ he hm => (net_growth F dd he hm).trans (by omega)
  · split at h
    · exact hro rq (.inr (.inr (.inl none))) (fun r => .inr (.inr (.inl (some r))))
        (by cases rq <;> exact hq) h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      omega
  · exact hro rq (.inr (.inr (.inr (.digest 0)))) (fun r => .inr (.inr (.inr r))) hq h

/-- The fair-coin simulator is strict PPT with arbitrary reply windows and arbitrary stored
states. The additive bound charges new descriptors and digests to the reply decoder, and new
non-session group entries to the decoded request. No group hardness is needed. -/
theorem isPPT_oprfSimSampled {out : ℕ → ℕ} (hout : ComputableInPolyTime out encUnary encUnary) :
    (oprfSimSampled F out).IsPPT (oprfIdealNetPort F dd) (oprfRealNetPort F dd) := by
  obtain ⟨a, b, hw⟩ := (oprfIdealNetPort F dd).exists_decodeReply_length_bound
  obtain ⟨c, d, ho⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨e, f, he⟩ := (F.computableInPolyTime_elemLenBound
    (show ComputableInPolyTime (fun x => x) F.encDesc F.encDesc from .id')).polyBounded.exists_le
  let D (p : PPTParam 2) := a * (p.replyBound + 1) ^ b
  let B (p : PPTParam 2) (w : List Bool) := D p + c * (D p + 1) ^ d + e * (D p + 1) ^ f +
    out p.secParam + oprfPartyReqPayloadLen F dd w + oprfNetReqPayloadLen F dd w
  have hi : ComputableInPolyTime (fun p : PPTParam 2 =>
      ({ secParam := p.secParam } : OPRFSimState F)) (encPPTParam 2) (encState F dd) := by fun_prop
  refine ⟨{
    codec := fun _ _ => oprfSimStateCodec F dd
    init := (isPPTOn_iff_encoded.mp hi.isPPTOn).congr fun _ => rfl
    handle := (PPTCertificate.ofDecoder_branch (stateDecoder F dd) (oprfRealNetPort F dd)
      (isOraclePPTOn_oprfSimSampledHandle F dd hout)).congr fun _ _ _ _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder (stateDecoder F dd)
    growth := fun p w => 68 * B p w + 80
    growth_poly := ?_
    preserve := ?_ }⟩
  · have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => 68 * B x.1 x.2 + 80)
        (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt [B, D]
    exact hp.polyBounded
  · rintro p ⟨_, w⟩ s res hres
    obtain ⟨⟨v, s'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    change OPRFSimState F at s s'
    change RealR F at v
    change (v, s') ∈ OracleComp.support (ProbOracleComp.lowerWith (wire F dd) p.replyBound
      (oprfSimSampledHandle F out p.secParam p.corrupted
        ((oprfRealNetPort F dd).queryDecoder.decode w)
        ((stateDecoder F dd).decode (encState F dd s)))) at hy
    rw [(stateDecoder F dd).decode_enc s] at hy
    refine length_oprfSimSampledHandle F dd
      (q := (oprfRealNetPort F dd).queryDecoder.decode w)
      (k := p.secParam) (C := p.corrupted) (s := s) (s' := s') (v := v) (B := B p w)
      ?_ (out := out) ?_ (hw p.replyBound) ?_ ?_ hy
    · refine (oprfExecPayloadLen_decodeQuery_le F dd (oprfNetCh F dd) w).trans ?_
      unfold B
      omega
    · unfold B
      omega
    · unfold B D
      omega
    · intro x hx
      have h₁ := (ho x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
        (Nat.add_le_add_right hx 1) d))
      have h₂ := (he x).trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_left
        (Nat.add_le_add_right hx 1) f))
      unfold B D
      omega

end Cslib.Crypto.Protocols.UC.OPRF

end
