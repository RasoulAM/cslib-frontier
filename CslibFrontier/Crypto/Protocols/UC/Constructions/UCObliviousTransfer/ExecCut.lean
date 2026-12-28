/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped UC emulation for the dual-mode DDH 1-out-of-2 OT

`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean` proves that
`pvwOTProtocol` emulates `fot Bool` under DDH, into the target profile `pvwOTTarget`, which does
not bound the replies exchanged in the ideal execution (`#10521`). This module proves emulation
into the execution-capped profile `pvwOTExecCutTarget` and certifies `pvwOTProtocol` itself as
strict PPT, which together give `Computational.BoundedEmulation` (`#1212`, `#10521`; original to
this library).

## Proof structure

* **Strict PPT of `pvwOTProtocol`.** One activation of `pvwOTHybrid` makes at most one CRS query
  and then runs `pvwStep`, which sanitizes its state on entry and exit. State growth is therefore
  bounded independently of the replies received, and `PPTCertificate.isPPT_comp_of_steady_cost`
  composes the hybrid protocol with `fcrs`.
* **Real-side cap.** `fcrs` returns its stored string, so its replies are bounded only on reachable
  states. The invariant that the stored string is a triple of encoded group elements yields
  `Computational.ProtocolCap` for every adversary and environment.
* **Ideal-side caps.** Replies of `pvwOTSim` and `fot Bool` are bounded from every state, so
  `Computational.AdversaryCap` for `A` implies `Computational.ExecCap` for the simulator composed
  with `A`.

No restriction on the adversary beyond strict PPT is needed: neither `SteadyAdversaryAdmissible`
nor `AdversaryRequestCostBounded` occurs as a hypothesis.

## Model boundary

All results hold in this library's static-corruption, two-party, single-session, pull-based,
uniform strict-PPT word model, over a local `fcrs` with authenticated channels and deterministic
setup `fun n => PMF.pure (d n)`. No equivalence with ITM UC [Canetti2020] is claimed. An admitted
environment must satisfy `Computational.AdversaryCap` for the adversary at hand, or the
adversary-independent condition `HasPolyRequestCost` in `pvwOTExecCutSource`. The caps and output
laws do not use DDH. The reply-cap theorems require only
`Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ)` (no computability
hypothesis on `d`); the strict-PPT, emulation, output-law, and concrete-security theorems require
`ComputableInPolyTime d encUnary F.encDesc`. The concrete witness for an honest sender takes the DDH
advantage of the designated distinguisher as a parameter and gives no running-time bound for that
distinguisher.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pvwOTProtocolNetPort`: network port of `pvwOTProtocol`.
* `Cslib.Crypto.Protocols.UC.pvwOTExecCutSource`, `Cslib.Crypto.Protocols.UC.pvwOTExecCutTarget`:
  request-cost-bounded source and execution-capped target profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOTProtocol_isPPT`: `pvwOTProtocol` is strict PPT.
* `Cslib.Crypto.Protocols.UC.protocolCap_pvwOTProtocol`,
  `Cslib.Crypto.Protocols.UC.execCap_pvwOTProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fot_pvwOTSim`,
  `Cslib.Crypto.Protocols.UC.execCap_fot_compSim_pvwOTSim`: reply caps of the real and ideal
  executions.
* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_pvwOTSim`: request cost of the simulator.
* `Cslib.Crypto.Protocols.UC.pvwOT_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.pvwOT_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.pvwOT_emulatesOn_execCut_admissible`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_pvwOTProtocol`: emulation of `fot Bool` under DDH.
* `Cslib.Crypto.Protocols.UC.isPPT_real_exec_pvwOT_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_pvwOT_execCut`: strict-PPT output laws.
* `Cslib.Crypto.Protocols.UC.pvwOT_execCut_concreteWitness_of_ddhAdvantage_le`,
  `Cslib.Crypto.Protocols.UC.pvwOT_execCut_concreteEmulates_corruptSender`: concrete error bounds.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

noncomputable section

/-! ### Word presentation of the hybrid state and requests -/

private abbrev encOTOutput : OTOutput Bool ↪ List Bool :=
  (otOutputEquiv Bool).toEmbedding.trans (encSilentOption encBool)

private abbrev otOutputDecoder : Decoder encOTOutput :=
  (Decoder.option Decoder.bool).mapEquiv (otOutputEquiv Bool)

private dec_structure encPVWRecvChoice pvwRecvChoiceDecoder : PVWRecvChoice where
  bit : Decoder.bool, rand : Decoder.nat, pk : pvwRecvMsgDecoder

private dec_structure encPVWState pvwStateDecoder : PVWState where
  senderMsgs : (Decoder.option otBoolMsgsDecoder), senderCT : (Decoder.option pvwSendMsgDecoder),
  recvChoice : (Decoder.option pvwRecvChoiceDecoder), recvOut : (Decoder.option otOutputDecoder)

private abbrev crsPort : WordPort (Fin 2 × Unit) (Option CRSTriple) :=
  crsPartyPort 2 crsTripleDecoder

private abbrev hybridI : WordInterface (protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ
    PVWNetR) :=
  WordInterface.protocol fotBoolPartyPort pvwOTRawNetPort

/-- Constructor of a request of `pvwOTHybrid`, with the finite payload of a party request. -/
private abbrev HybridShape : Type := (Fin 2 × OTInput Bool) ⊕ Fin 5

/-- Reconstruct a request from its shape and its two possible payloads. -/
private def mkHybridQ : HybridShape → PVWRecvMsg → PVWSendMsg → (Fin 2 × OTInput Bool) ⊕ PVWNetQ
  | .inl iq, _, _ => .inl iq
  | .inr 0, _, _ => .inr .readPK
  | .inr 1, pk, _ => .inr (.deliverPK pk)
  | .inr 2, _, _ => .inr .readCT
  | .inr 3, _, ct => .inr (.deliverCT ct)
  | .inr 4, _, _ => .inr .abort

/-- The stored receiver choice, or a default record. -/
private def recvChoiceOf (st : PVWState) : PVWRecvChoice :=
  st.recvChoice.getD ⟨false, 0, ⟨[], []⟩⟩

/-- The stored sender ciphertext, or a default record. -/
private def senderCTOf (st : PVWState) : PVWSendMsg :=
  st.senderCT.getD ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-- Everything one evaluation of `pvwStep` reads. -/
private structure StepFrame (F : DecodablePrimeOrderGroupFamily) : Type where
  secParam : ℕ
  desc : F.Desc
  corrupted : Finset (Fin 2)
  crs : Option CRSTriple
  shape : HybridShape
  pk : PVWRecvMsg
  ct : PVWSendMsg
  st : PVWState

attribute [local instance] finite_otInputBool finite_otOutputBool

private instance : Finite (OTMessages Bool) :=
  Finite.of_injective (β := OTInput Bool) OTInput.send fun _ _ => OTInput.send.inj

private enc_structure encStepFrame (F : DecodablePrimeOrderGroupFamily) : StepFrame F where
  secParam : encUnary, desc : F.encDesc, corrupted : (encFinite (Finset (Fin 2))),
  crs : (encSilentOption encCRSTriple), shape : (encFinite HybridShape), pk : encPVWRecvMsg,
  ct : encPVWSendMsg, st : encPVWState

/-- The finite part of a `StepFrame`, which determines the branch of `pvwStep`. -/
private structure StepTag : Type where
  corrupted : Finset (Fin 2)
  shape : HybridShape
  hasCRS : Bool
  msgs : Option (OTMessages Bool)
  hasCT : Bool
  hasChoice : Bool
  out : Option (OTOutput Bool)

private instance : Finite StepTag :=
  Finite.of_injective
    (β := Finset (Fin 2) × HybridShape × Bool × Option (OTMessages Bool) × Bool × Bool ×
      Option (OTOutput Bool))
    (fun t => (t.corrupted, t.shape, t.hasCRS, t.msgs, t.hasCT, t.hasChoice, t.out))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by simpa using h

private enc_structure encStepTag : StepTag where
  corrupted : (encFinite (Finset (Fin 2))), shape : (encFinite HybridShape), hasCRS : encBool,
  msgs : (encSilentOption encOTBoolMsgs), hasCT : encBool, hasChoice : encBool,
  out : (encSilentOption encOTOutput)

/-- State `st` with its finite fields and the presence of its optional fields taken from `t`. -/
private def fixState (t : StepTag) (st : PVWState) : PVWState where
  senderMsgs := t.msgs
  senderCT := if t.hasCT then some (senderCTOf st) else none
  recvChoice := if t.hasChoice then some (recvChoiceOf st) else none
  recvOut := t.out

/-- One evaluation of `pvwStep` on a frame, along the branch selected by `t`. -/
private def stepBranch (F : DecodablePrimeOrderGroupFamily) (t : StepTag) (fr : StepFrame F) :
    ProbComp (List Bool × List Bool) :=
  let q := mkHybridQ t.shape fr.pk fr.ct
  (fun y => (hybridI.reply q y.1, encPVWState y.2)) <$>
    pvwStep F fr.desc fr.secParam t.corrupted
      (if t.hasCRS then some (fr.crs.getD ⟨[], [], []⟩) else none) q (fixState t fr.st)

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

@[local fun_prop] private theorem computable_recvChoiceOf {α : Type} {enc : α ↪ List Bool}
    {st : α → PVWState} (hst : ComputableInPolyTime st enc encPVWState) :
    ComputableInPolyTime (fun a => recvChoiceOf (st a)) enc encPVWRecvChoice := by
  unfold recvChoiceOf
  fun_prop

@[local fun_prop] private theorem computable_senderCTOf {α : Type} {enc : α ↪ List Bool}
    {st : α → PVWState} (hst : ComputableInPolyTime st enc encPVWState) :
    ComputableInPolyTime (fun a => senderCTOf (st a)) enc encPVWSendMsg := by
  unfold senderCTOf
  fun_prop

@[local fun_prop] private theorem computable_sanitizePVWState {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → PVWState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encPVWState) :
    ComputableInPolyTime (fun a => sanitizePVWState (B a) (q a) (st a)) enc encPVWState := by
  unfold sanitizePVWState
  fun_prop

@[local fun_prop] private theorem computable_fixState {α : Type} {enc : α ↪ List Bool}
    {st : α → PVWState} (t : StepTag) (hst : ComputableInPolyTime st enc encPVWState) :
    ComputableInPolyTime (fun a => fixState t (st a)) enc encPVWState := by
  rcases t with ⟨_, _, _, _, _ | _, _ | _, _⟩ <;>
    simp only [fixState, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

@[local fun_prop] private theorem computable_pvwChoosePK (F : PrimeOrderGroupFamily) (b : Bool)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple} {r : α → ℕ}
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => pvwChoosePK F (desc a) (crs a) b (r a)) enc encPVWRecvMsg := by
  have hrG := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr
    (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)
  have hrH := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr
    (encCRSTriple_h_polyTime hcrs)
  cases b
  · exact encPVWRecvMsg_mk_polyTime hrG hrH
  · exact encPVWRecvMsg_mk_polyTime
      (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hrG (encCRSTriple_u_polyTime hcrs))
      (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hrH (encCRSTriple_v_polyTime hcrs))

private theorem senderMsgs_fix (B q : ℕ) (t : StepTag) (st : PVWState) :
    (sanitizePVWState B q (fixState t st)).senderMsgs = t.msgs := rfl

private theorem recvOut_fix (B q : ℕ) (t : StepTag) (st : PVWState) :
    (sanitizePVWState B q (fixState t st)).recvOut = t.out := rfl

private theorem senderCT_fix (B q : ℕ) (t : StepTag) (st : PVWState) :
    (sanitizePVWState B q (fixState t st)).senderCT =
      if t.hasCT then some (pvwClampSendMsg B (senderCTOf st)) else none := by
  rcases t with ⟨_, _, _, _, _ | _, _, _⟩ <;> rfl

private theorem recvChoice_fix (B q : ℕ) (t : StepTag) (st : PVWState) :
    (sanitizePVWState B q (fixState t st)).recvChoice =
      if t.hasChoice then some ⟨(recvChoiceOf st).bit, (recvChoiceOf st).rand % q,
        pvwClampRecvMsg B (recvChoiceOf st).pk⟩ else none := by
  rcases t with ⟨_, _, _, _, _, _ | _, _⟩ <;> rfl

private theorem isPPTOn_stepBranch_party (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (i : Fin 2) (x : OTInput Bool) (bcrs : Bool) (sm : Option (OTMessages Bool)) (bct brc : Bool)
    (out : Option (OTOutput Bool)) :
    IsPPTOn (encStepFrame F) (encProd encBits encBits)
      (stepBranch F ⟨C, .inl (i, x), bcrs, sm, bct, brc, out⟩) := by
  unfold stepBranch pvwStep
  by_cases hi : i ∈ C
  · simp only [mkHybridQ, hi, ↓reduceIte, map_pure, Prod.map_apply, id_eq]
    realize_ppt
  · rcases eq_or_ne i 0 with rfl | hi0
    · cases x <;> cases sm <;> simp only [mkHybridQ, hi, ↓reduceIte, senderMsgs_fix,
        map_pure, Prod.map_apply, id_eq] <;> realize_ppt
    · cases x <;> cases brc <;> cases bcrs <;> simp only [mkHybridQ, hi, hi0, ↓reduceIte,
        recvChoice_fix, map_pure, map_bind, Bool.false_eq_true,
        Prod.map_apply, id_eq, recvOut_fix] <;>
        realize_ppt

private theorem isPPTOn_stepBranch_net (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (k : Fin 5) (bcrs : Bool) (sm : Option (OTMessages Bool)) (bct brc : Bool)
    (out : Option (OTOutput Bool)) :
    IsPPTOn (encStepFrame F) (encProd encBits encBits)
      (stepBranch F ⟨C, .inr k, bcrs, sm, bct, brc, out⟩) := by
  unfold stepBranch pvwStep
  fin_cases k
  · cases brc <;> by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [mkHybridQ, h1, ↓reduceIte, map_pure,
      Prod.map_apply, id_eq, recvChoice_fix, Option.map_some] <;> realize_ppt
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [mkHybridQ, h0, ↓reduceIte, map_pure, Prod.map_apply, id_eq]
      realize_ppt
    · cases sm <;> cases bct <;> cases bcrs <;> cases brc <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp only [mkHybridQ, h0, h1, ↓reduceIte, map_pure, Prod.map_apply, id_eq,
          senderMsgs_fix, senderCT_fix, recvChoice_fix,
          Option.map_some, Option.map_none, Bool.false_eq_true, apply_ite,
          map_bind, pvwSampleEncPairSampled, bind_assoc, pure_bind] <;> realize_ppt
  · cases bct <;> by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [mkHybridQ, h0, ↓reduceIte, map_pure,
      Prod.map_apply, id_eq, senderCT_fix] <;> realize_ppt
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [mkHybridQ, h1, ↓reduceIte, map_pure, Prod.map_apply, id_eq]
      realize_ppt
    · cases out <;> cases brc <;> cases bct <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
        simp only [mkHybridQ, h0, h1, ↓reduceIte, map_pure, Prod.map_apply, id_eq, recvOut_fix,
          senderCT_fix, recvChoice_fix, apply_ite, Bool.false_eq_true] <;> realize_ppt
  · by_cases h1 : (1 : Fin 2) ∈ C <;> cases out <;> simp only [mkHybridQ, h1, ↓reduceIte, map_pure,
      Prod.map_apply, id_eq, recvOut_fix] <;> realize_ppt

/-! ### The hybrid activation as one optional CRS query followed by `pvwStep` -/

/-- The branch of `pvwStep` that a frame selects. -/
private def stepTag {F : DecodablePrimeOrderGroupFamily} (fr : StepFrame F) : StepTag where
  corrupted := fr.corrupted
  shape := fr.shape
  hasCRS := fr.crs.isSome
  msgs := fr.st.senderMsgs
  hasCT := fr.st.senderCT.isSome
  hasChoice := fr.st.recvChoice.isSome
  out := fr.st.recvOut

private theorem computable_stepTag {F : DecodablePrimeOrderGroupFamily} :
    ComputableInPolyTime stepTag (encStepFrame F) encStepTag := by
  unfold stepTag
  fun_prop

/-- One evaluation of `pvwStep` on a frame, with encoded reply and state. -/
private def stepWord (F : DecodablePrimeOrderGroupFamily) (fr : StepFrame F) :
    ProbComp (List Bool × List Bool) :=
  let q := mkHybridQ fr.shape fr.pk fr.ct
  (fun y => (hybridI.reply q y.1, encPVWState y.2)) <$>
    pvwStep F fr.desc fr.secParam fr.corrupted fr.crs q fr.st

private theorem isPPTOn_stepWord (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encStepFrame F) (encProd encBits encBits) (stepWord F) := by
  have hbr : ∀ t, IsPPTOn (encStepFrame F) (encProd encBits encBits) (stepBranch F t)
    | ⟨C, .inl (i, x), crs, sm, ct, rc, out⟩ => isPPTOn_stepBranch_party F C i x crs sm ct rc out
    | ⟨C, .inr k, crs, sm, ct, rc, out⟩ => isPPTOn_stepBranch_net F C k crs sm ct rc out
  refine (IsPPTOn.finite_cases (tagEncoding := encStepTag) (tag := stepTag)
    (branch := stepBranch F) computable_stepTag hbr).congr fun fr => ?_
  obtain ⟨κ, desc, C, _ | crs, kind, pk, ct, ⟨sm, _ | sct, _ | rc, out⟩⟩ := fr <;> rfl

/-- The party whose CRS query an activation makes, if any. -/
private def hybridCall (t : StepTag) : Option (Fin 2) :=
  match t.shape with
  | .inl (i, .choose _) =>
    if decide (i ∈ t.corrupted) || decide (i = 0) || t.hasChoice then none else some 1
  | .inr 1 =>
    if decide ((0 : Fin 2) ∈ t.corrupted) || t.msgs.isNone || t.hasCT then none else some 0
  | _ => none

private def hybridShape : (Fin 2 × OTInput Bool) ⊕ PVWNetQ → HybridShape
  | .inl iq => .inl iq
  | .inr nq => pvwOTNetQElim (.inr 0) (.inr 0) (.inr 2) (.inr 4) (fun _ => .inr 1)
      (fun _ => .inr 3) (fun _ => .inr 0) (.inr 0) (.inr (.inl nq))

private def hybridPK : (Fin 2 × OTInput Bool) ⊕ PVWNetQ → PVWRecvMsg
  | .inl _ => ⟨[], []⟩
  | .inr nq => pvwOTNetQPK (.inr (.inl nq))

private def hybridCT : (Fin 2 × OTInput Bool) ⊕ PVWNetQ → PVWSendMsg
  | .inl _ => ⟨⟨[], []⟩, ⟨[], []⟩⟩
  | .inr nq => pvwOTNetQCT (.inr (.inl nq))

private theorem mkHybridQ_shape (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) :
    mkHybridQ (hybridShape q) (hybridPK q) (hybridCT q) = q := by
  rcases q with _ | (_ | _ | _ | _ | _) <;> rfl

private def hybridFrame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (st : PVWState)
    (crs : Option CRSTriple) : StepFrame F where
  secParam := κ
  desc := d κ
  corrupted := C
  crs := crs
  shape := hybridShape q
  pk := hybridPK q
  ct := hybridCT q
  st := st

/-- One activation of `pvwOTHybrid` is at most one CRS query followed by `pvwStep`. -/
private theorem hybrid_handle_eq (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (st : PVWState) :
    ((pvwOTHybrid F d κ C).handle q).run st =
      match hybridCall (stepTag (hybridFrame F d κ C q st none)) with
      | none => ProbOracleComp.sample (pvwStep F (d κ) κ C none q st)
      | some i => queryNet (i, ()) >>= fun crs =>
          ProbOracleComp.sample (pvwStep F (d κ) κ C crs q st) := by
  obtain ⟨sm, sct, rc, out⟩ := st
  rcases q with ⟨i, _ | _ | _⟩ | (_ | _ | _ | _ | _)
  case inl.choose b =>
    dsimp only [pvwOTHybrid, pvwOTHybridAt, StateT.run, hybridCall, stepTag, hybridFrame,
      hybridShape, sanitizePVWState]
    rw [Option.isSome_map]
    split_ifs <;> rfl
  case inr.deliverPK pk =>
    dsimp only [pvwOTHybrid, pvwOTHybridAt, StateT.run, hybridCall, stepTag, hybridFrame,
      hybridShape, sanitizePVWState, pvwOTNetQElim, Sum.elim_inl, Sum.elim_inr]
    rw [Option.isSome_map]
    split_ifs <;> rfl
  all_goals rfl

private theorem stepWord_hybridFrame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (st : PVWState)
    (crs : Option CRSTriple) :
    stepWord F (hybridFrame F d κ C q st crs) =
      (fun y => (hybridI.reply q y.1, encPVWState y.2)) <$> pvwStep F (d κ) κ C crs q st := by
  dsimp only [stepWord, hybridFrame]
  rw [mkHybridQ_shape]

private theorem computable_embedRaw {α : Type} {enc : α ↪ List Bool} {nq : α → PVWNetQ}
    (hnq : ComputableInPolyTime nq enc pvwOTRawNetPort.query) :
    ComputableInPolyTime
      (fun a => (.inr (.inl (nq a)) : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)) enc
      pvwOTRealNetPort.query :=
  (ComputableInPolyTime.sumInr fotBoolPartyPort.query
    (encSum pvwOTRawNetPort.query (crsPort.sum (crsBackPort crsTripleDecoder)).query)).comp
      ((ComputableInPolyTime.sumInl pvwOTRawNetPort.query _).comp hnq)

private theorem computable_hybridFrame (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (ch : hybridI.Channel)
    {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {C : α → Finset (Fin 2)} {w : α → List Bool}
    {st : α → PVWState} {crs : α → Option CRSTriple}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hC : ComputableInPolyTime C enc (encFinite (Finset (Fin 2))))
    (hw : ComputableInPolyTime w enc encBits) (hst : ComputableInPolyTime st enc encPVWState)
    (hcrs : ComputableInPolyTime crs enc (encSilentOption encCRSTriple)) :
    ComputableInPolyTime
      (fun a => hybridFrame F d (κ a) (C a) (hybridI.decodeQuery ch (w a)) (st a) (crs a))
      enc (encStepFrame F) := by
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have hq : ComputableInPolyTime
        (fun a => (.inl (fotBoolPartyPort.queryDecoder.decode (w a)) : HybridShape)) enc
        (encFinite HybridShape) :=
      (ComputableInPolyTime.of_finite (encIn := fotBoolPartyPort.query)
        fun iq => (.inl iq : HybridShape)).comp
          (fotBoolPartyPort.queryDecoder.computableInPolyTime.comp hw)
    change ComputableInPolyTime (fun a => (⟨κ a, d (κ a), C a, crs a,
      .inl (fotBoolPartyPort.queryDecoder.decode (w a)), ⟨[], []⟩, ⟨⟨[], []⟩, ⟨[], []⟩⟩, st a⟩ :
        StepFrame F)) enc (encStepFrame F)
    fun_prop
  · have hnq := computable_embedRaw (pvwOTRawNetPort.queryDecoder.computableInPolyTime.comp hw)
    have hsh := (computableInPolyTime_pvwOTNetQElim (encOut := encFinite HybridShape)
      (.inr 0) (.inr 0) (.inr 2) (.inr 4) (fun _ => .inr 0) (.inr 0) (.const (.inr 1))
      (.const (.inr 3))).comp hnq
    have hpk := computableInPolyTime_pvwOTNetQPK hnq
    have hct := computableInPolyTime_pvwOTNetQCT hnq
    change ComputableInPolyTime (fun a => (⟨κ a, d (κ a), C a, crs a,
      pvwOTNetQElim (.inr 0) (.inr 0) (.inr 2) (.inr 4) (fun _ => .inr 1) (fun _ => .inr 3)
        (fun _ => .inr 0) (.inr 0)
        (.inr (.inl (pvwOTRawNetPort.queryDecoder.decode (w a)))),
      pvwOTNetQPK (.inr (.inl (pvwOTRawNetPort.queryDecoder.decode (w a)))),
      pvwOTNetQCT (.inr (.inl (pvwOTRawNetPort.queryDecoder.decode (w a)))), st a⟩ :
        StepFrame F)) enc (encStepFrame F)
    fun_prop

private theorem computable_hybridCall (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun fr : StepFrame F => hybridCall (stepTag fr)) (encStepFrame F)
      (encFinite (Option (Fin 2))) :=
  (ComputableInPolyTime.of_finite (encIn := encStepTag) hybridCall).comp
    computable_stepTag

private theorem pvwOTHybrid_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite hybridI.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pvwOTHybrid F d) (WordInterface.net crsPort) hybridI
        (fun _ _ => WordCodec.ofDecoder pvwStateDecoder) x.1 x.2.1 x.2.2) := by
  let eH := encHandlerCall (encPPTParam 2) (encFinite hybridI.Channel) encBits
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite hybridI.Channel)
    (tag := fun x : PPTParam 2 × (hybridI.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (pvwOTHybrid F d) (WordInterface.net crsPort) hybridI
      (fun _ _ => WordCodec.ofDecoder pvwStateDecoder) x.1 (ch, x.2.1.2) x.2.2)
    (by realize_ppt [encHandlerCall]) fun ch => ?_
  let q (x : PPTParam 2 × (hybridI.Channel × List Bool) × List Bool) :=
    hybridI.decodeQuery ch x.2.1.2
  let fr (x : PPTParam 2 × (hybridI.Channel × List Bool) × List Bool) (crs : Option CRSTriple) :=
    hybridFrame F d x.1.secParam x.1.corrupted (q x) (pvwStateDecoder.decode x.2.2) crs
  have hfr {α : Type} {enc : α ↪ List Bool}
      {x : α → PPTParam 2 × (hybridI.Channel × List Bool) × List Bool} {crs : α → Option CRSTriple}
      (hx : ComputableInPolyTime x enc eH)
      (hcrs : ComputableInPolyTime crs enc (encSilentOption encCRSTriple)) :
      ComputableInPolyTime (fun a => fr (x a) (crs a)) enc (encStepFrame F) := by
    dsimp only [eH, encHandlerCall] at hx
    exact computable_hybridFrame F hd ch (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      hcrs
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (hybridI.Channel × List Bool) × List Bool => x.1.replyBound) eH
      encUnary := by
    dsimp only [eH, encHandlerCall]
    fun_prop
  refine (IsOraclePPTOn.finite_cases (Operation := Unit) (tagEncoding := encFinite (Option (Fin 2)))
    (tag := fun x => hybridCall (stepTag (fr x none)))
    (branch := fun c x => ProbOracleComp.lowerWith (WordInterface.net crsPort) x.1.replyBound
      (match c with
        | none => ProbOracleComp.sample (stepWord F (fr x none))
        | some i => queryNet (i, ()) >>= fun crs => ProbOracleComp.sample (stepWord F (fr x crs))))
    ((computable_hybridCall F).comp (hfr .id' (.const none))) ?_).congr fun x _ oracle s => ?_
  · rintro (_ | i)
    · exact crsPort.lowerWith_sample ((isPPTOn_stepWord F).preprocess (hfr .id' (.const none)))
    · exact crsPort.lowerWith_bind (crsPort.isOraclePPTOn_netCall (.const (i, ())) hlim)
        (crsPort.lowerWith_sample ((isPPTOn_stepWord F).preprocess
          (hfr (ComputableInPolyTime.fst eH crsPort.reply)
            (ComputableInPolyTime.snd eH crsPort.reply))))
  · refine congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
    dsimp only [wordHandle]
    rw [hybrid_handle_eq, ← ProbOracleComp.lowerWith_map]
    dsimp only [fr, q]
    generalize hybridCall _ = c
    rcases c with _ | i
    · simp only [stepWord_hybridFrame, ProbOracleComp.sample_map]
      rfl
    · simp only [stepWord_hybridFrame, ProbOracleComp.sample_map, map_bind]
      rfl

/-! ### Bounds on one hybrid activation -/

/-- Postcondition of `pvwStep` at `desc`: the encoded reply has at most `9 * B + 12` bits for
`B = F.elemLenBound desc`, and the state is sanitized. -/
private abbrev StepPost (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ)
    (y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState) : Prop :=
  (hybridI.reply q y.1).length ≤ 9 * F.toPrimeOrderGroupFamily.elemLenBound desc + 12 ∧
    ∃ st, y.2 = sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st

private theorem length_rawReply_le {B : ℕ} {r : PVWNetR}
    (h : PVWOTReplyFits B (.inr (.inl r))) : (pvwOTRawNetPort.reply r).length ≤ 9 * B + 12 := by
  have hle := length_pvwOTRealNetPort_reply_le h
  change (true :: false :: pvwOTRawNetPort.reply r).length ≤ _ at hle
  simp only [List.length_cons] at hle
  omega

private theorem stepPost_of_sample (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (crs : Option CRSTriple) (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ)
    (st : PVWState) (y)
    (hy : y ∈ OracleComp.support (ProbOracleComp.sample
      (spec := netSpec (Fin 2 × Unit) (Option CRSTriple)) (pvwStep F desc κ C crs q st))) :
    StepPost F desc q y := by
  rw [ProbOracleComp.support_sample] at hy
  unfold pvwStep at hy
  supp_cases hy with ⟨z, hz, rfl⟩
  refine ⟨?_, z.2, rfl⟩
  rcases q with ⟨i, x⟩ | nq
  · exact (length_fotBoolPartyPort_reply_le z.1).trans (by omega)
  refine length_rawReply_le ?_
  cases nq with
  | readPK =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    dsimp only [Prod.map_fst, id_eq, sanitizePVWState]
    split_ifs
    · trivial
    · rcases st.recvChoice with _ | rc
      · trivial
      · exact length_pvwClampRecvMsg_le _ _
  | readCT =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    dsimp only [Prod.map_fst, id_eq, sanitizePVWState]
    split_ifs
    · trivial
    · rcases st.senderCT with _ | ct
      · trivial
      · exact length_pvwClampSendMsg_le _ _
  | deliverPK _ | deliverCT _ | abort =>
    have hack : z.1 = .ack := by
      dsimp only at hz
      repeat' split at hz
      all_goals
        supp_cases hz
        rfl
    rw [Prod.map_fst, hack]
    trivial

private theorem hybrid_post (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ b : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (st : PVWState) (y)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net crsPort) b
      (((pvwOTHybrid F d κ C).handle q).run st))) :
    StepPost F (d κ) q y := by
  have hy' := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rw [hybrid_handle_eq] at hy'
  generalize hybridCall _ = c at hy'
  rcases c with _ | i
  · exact stepPost_of_sample F _ κ C none q st y hy'
  · obtain ⟨crs, -, hcrs⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
    exact stepPost_of_sample F _ κ C crs q st y hcrs

private theorem length_encPVWState_sanitize_le {q : ℕ} (hq : 0 < q) (B : ℕ) (st : PVWState) :
    (encPVWState (sanitizePVWState B q st)).length ≤ 40 * B + 10 * (encNat q).length + 60 := by
  rcases st with ⟨sm, sct, rc, out⟩
  have hsm : (encSilentOption encOTBoolMsgs sm).length ≤ 5 := by
    rcases sm with _ | ⟨_ | _, _ | _⟩ <;> decide
  have hout : (encSilentOption encOTOutput out).length ≤ 3 := by
    rcases out with _ | (_ | _) | _ <;> decide
  have hct : (encSilentOption encPVWSendMsg (sct.map (pvwClampSendMsg B))).length ≤
      9 * B + 5 := by
    rcases sct with _ | ct
    · simp
    · obtain ⟨h1, h2, h3, h4⟩ := length_pvwClampSendMsg_le B ct
      simp only [Option.map_some, encSilentOption_some, List.length_cons, length_encPVWSendMsg]
      omega
  have hrc : (encSilentOption encPVWRecvChoice (rc.map fun r =>
      (⟨r.bit, r.rand % q, pvwClampRecvMsg B r.pk⟩ : PVWRecvChoice))).length ≤
      3 * B + 2 * (encNat q).length + 6 := by
    rcases rc with _ | r
    · simp
    · obtain ⟨ha, hb⟩ := length_pvwClampRecvMsg_le B r.pk
      have hr := length_encNat_mono (Nat.mod_lt r.rand hq).le
      simp only [Option.map_some, encSilentOption_some, List.length_cons, encPVWRecvChoice_apply,
        encPVWRecvChoiceFields, length_encProd, encBool_apply, List.length_nil,
        length_encPVWRecvMsg]
      omega
  simp only [encPVWState_apply, encPVWStateFields, sanitizePVWState, length_encProd]
  omega

private abbrev hybridStateBound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) : ℕ :=
  40 * F.toPrimeOrderGroupFamily.elemLenBound (d p.secParam) +
    10 * (encNat (F.order (d p.secParam))).length + 60

private theorem polyBounded_hybridStateBound (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (hybridStateBound F d) :=
  (((PolyBounded.const 40).mul (polyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)).add
    ((PolyBounded.const 10).mul
      (polyBounded_length_order F.toPrimeOrderGroupFamily hd))).add (PolyBounded.const 60)

/-- Strict-PPT certificate of `pvwOTHybrid`, with state growth independent of the reply bound. -/
private def pvwOTHybridCertificate (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PPTCertificate (pvwOTHybrid F d) (WordInterface.net crsPort) hybridI where
  codec _ _ := WordCodec.ofDecoder pvwStateDecoder
  init := (ComputableInPolyTime.isPPTOn (.const (encPVWState {}))).congr fun _ => by
    simp only [pvwOTHybrid, pvwOTHybridAt, map_pure]
    rfl
  handle := pvwOTHybrid_handle_isOraclePPTOn F hd
  normalize := WordCodec.computable_normalize_ofDecoder pvwStateDecoder
  growth p _ := hybridStateBound F d p
  growth_poly := (polyBounded_hybridStateBound F hd).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  preserve p request s result hresult := by
    unfold wordHandle at hresult
    dsimp only at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    obtain ⟨st, hst⟩ := (hybrid_post F d _ _ _ _ _ y hy).2
    dsimp only
    rw [hst]
    exact (length_encPVWState_sanitize_le (F.prime_order _).pos _ _).trans (Nat.le_add_left _ _)

private theorem elemLenBound_poly (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ) :=
  PolyBounded.polynomiallyBounded <| by
    simpa only [encUnary_apply, List.length_replicate, Function.id_def] using
      (F.toPrimeOrderGroupFamily.computableInPolyTime_elemLenBound hd).polyBounded_length

private theorem pvwOTHybrid_isReplyBounded (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ)) :
    Machine.IsReplyBounded (pvwOTHybrid F d) (WordInterface.net crsPort) hybridI :=
  ⟨fun p => 9 * F.toPrimeOrderGroupFamily.elemLenBound (d p.secParam) + 12,
    ((PolyBounded.const 9).mul
      ((PolyBounded.of_polynomiallyBounded id hB).comp
        (by
          simpa only [encUnary_apply, List.length_replicate, id_eq] using
            (encPPTParam_secParam_polyTime 2 .id').polyBounded_length))).add
      (PolyBounded.const 12),
    fun _ _ _ _ hx => (hybrid_post F d _ _ _ _ _ _ hx).1⟩

/-! ### Strict PPT of the composed protocol -/

/-- Library definition: network port of `pvwOTProtocol`, the OT channel port beside the routed port
of `fcrs`. `pvwOTRealNetPort` is `WordPort.sum fotBoolPartyPort pvwOTProtocolNetPort`. -/
@[expose] def pvwOTProtocolNetPort : WordPort PVWFullNetQ PVWFullNetR :=
  WordPort.sum pvwOTRawNetPort
    (WordPort.sum (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder))

private abbrev crsNet : WordPort (RoutedNetQ 2 Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  crsPort.sum (crsBackPort crsTripleDecoder)

/-- The hybrid protocol with the network port of `fcrs` passed through. -/
private abbrev wrapped (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) :
    Machine (protocolSpec 2 Unit CRSTriple (RoutedNetQ 2 Unit Unit)
        (RoutedNetR CRSTriple CRSTriple))
      (protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR) :=
  hybridWrap (pvwOTHybrid F d κ C)

private theorem isCostBounded_hybrid (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (st : PVWState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q => (crsPort.query q).length + 1)
      (((pvwOTHybrid F d κ C).handle q).run st) 6 := by
  rw [hybrid_handle_eq]
  generalize hybridCall _ = c
  rcases c with _ | i
  · exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)
  · refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun q =>
      (crsPort.query q).length + 1) (Sum.inr (i, ()))).bind fun _ =>
        ProbOracleComp.isCostBounded_sample _ _).mono ?_
    fin_cases i <;> decide

private theorem requestCost_crsNet_le (sq : RoutedNetQ 2 Unit Unit) :
    (WordInterface.protocol crsPort crsNet).requestCost (.inr (.inr sq)) ≤ 6 := by
  match sq with
  | .inl (i, ()) => fin_cases i <;> decide
  | .inr () => decide

private theorem isCostBounded_wrapped (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × OTInput Bool) ⊕ PVWFullNetQ) (st : PVWState) :
    OracleComp.IsCostBounded (WordInterface.protocol crsPort crsNet).requestCost
      (((wrapped F d κ C).handle q).run st) 6 := by
  rcases q with iq | nq | sq
  · exact isCostBounded_liftParty _ (isCostBounded_hybrid F d κ C (.inl iq) st)
  · rw [show ((wrapped F d κ C).handle (.inr (.inl nq))).run st = _ from
      hybridWrap_handle_inr_inl (NQ := RoutedNetQ 2 Unit Unit)
        (NR := RoutedNetR CRSTriple CRSTriple) (pvwOTHybrid F d κ C) nq st]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_liftParty _ (isCostBounded_hybrid F d κ C (.inr nq) st))
  · refine ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol crsPort crsNet).requestCost) (Sum.inr (.inr sq))).bind
        fun r => OracleComp.IsCostBounded.pure (Sum.inr r, st) 0).mono (requestCost_crsNet_le sq)

private theorem isPPTOn_pvwCRS (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary encCRSTriple (pvwCRS F d) := by
  unfold pvwCRS
  realize_ppt

private theorem fcrsRouter_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Protocol.IsPPT (fun κ C => corruptRouter C ((fcrs 2 (pvwCRS F d)).toProtocol κ C))
      crsPort crsNet :=
  (fcrs_isPPT crsTripleDecoder (isPPTOn_pvwCRS F hd)).toProtocol.corruptRouter
    (WordPort.computable_partyIndex (crsIOPort crsTripleDecoder))

/-- `pvwOTProtocol F d` is uniform strict PPT when the group descriptions `d κ` are computable in
polynomial time from the unary security parameter (`#1212`; not ITM UC [Canetti2020]). -/
theorem pvwOTProtocol_isPPT (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (pvwOTProtocol F d).IsPPT fotBoolPartyPort pvwOTProtocolNetPort :=
  ((pvwOTHybridCertificate F hd).hybridWrap (nq := crsNet)).isPPT_comp_of_steady_cost
    (fcrsRouter_isPPT F.toPrimeOrderGroupFamily hd) (fun _ _ _ => le_rfl) (fun _ _ => 6)
    (.const 6) fun p _ s => isCostBounded_wrapped F d p.secParam p.corrupted _ s

/-! ### Reachable replies of the routed protocol -/

private theorem fcrsRouter_step (sample : ℕ → ProbComp CRSTriple) (κ b : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit Unit) (crs : CRSTriple) (y)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fcrs 2 sample).toProtocol κ C)).handle q).run crs))) :
    ((WordInterface.protocol crsPort crsNet).reply q y.1).length ≤ (encCRSTriple crs).length + 2 ∧
      y.2 = crs := by
  have ofPure {r} (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (pure (r, crs) : ProbOracleComp OracleSpec.empty
        (protocolSpec 2 Unit CRSTriple (RoutedNetQ 2 Unit Unit)
          (RoutedNetR CRSTriple CRSTriple) q × CRSTriple))))
      (hr : ((WordInterface.protocol crsPort crsNet).reply q r).length ≤
        (encCRSTriple crs).length + 2) :
      ((WordInterface.protocol crsPort crsNet).reply q y.1).length ≤ (encCRSTriple crs).length + 2 ∧
        y.2 = crs := by
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure h
    exact ⟨hr, rfl⟩
  rcases q with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | u
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
      exact ofPure hy (Nat.zero_le _)
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
      exact ofPure hy (Nat.le_succ _)
  · by_cases hi : i ∈ C <;> simp only [corruptRouter, routeNet, hi, ↓reduceIte] at hy
    · exact ofPure hy le_rfl
    · exact ofPure hy (Nat.succ_le_succ (Nat.zero_le _))
  · exact ofPure hy (Nat.succ_le_succ (Nat.le_succ _))

private theorem isCostBounded_routeCorrupt {ιJ In Out NetQ NetR : Type} {J : ιJ → Type}
    {cost : ℕ ⊕ ιJ → ℕ} {B : ℕ} (C : Finset (Fin 2))
    (P : Machine J (protocolSpec 2 In Out NetQ NetR))
    (h : ∀ q s, OracleComp.IsCostBounded cost ((P.handle q).run s) B) (q) (s : P.State) :
    OracleComp.IsCostBounded cost (((routeCorrupt C P).handle q).run s) B := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C <;> simp only [routeCorrupt, hi, ↓reduceIte]
    exacts [.pure _ _, h _ s]
  · by_cases hi : i ∈ C <;> simp only [routeCorrupt, routeNet, hi, ↓reduceIte]
    · rw [StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h _ s)
    · exact .pure _ _
  · rw [routeCorrupt_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h _ s)

private theorem corruptRouter_pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    corruptRouter C (pvwOTProtocol F d κ C) =
      (routeCorrupt C (wrapped F d κ C)).comp
        (corruptRouter C ((fcrs 2 (pvwCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C)) :=
  corruptRouter_comp C _ _

private theorem length_encCRS_le_of_mem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    {crs : CRSTriple} (h : crs ∈ (pvwCRS F d κ).eval.support) :
    (encCRSTriple crs).length ≤ 5 * F.elemLenBound (d κ) + 2 := by
  obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS F d κ h
  have hle (x : F.Carrier (d κ)) := F.length_encode_le_elemLenBound (d κ) x
  rw [length_encCRSTriple]
  dsimp only [crsOfExponents]
  have h1 := hle (α • F.generator (d κ))
  have h2 := hle (y • F.generator (d κ))
  have h3 := hle ((α * y) • F.generator (d κ))
  omega

/-- The routed real protocol answers every absorbed environment within a polynomial-time computable
reply cap, for every adversary, environment and corruption set, with no efficiency or cost
hypothesis on them and only a polynomial bound on `fun κ => F.elemLenBound (d κ)` (`#10521`). The
bound holds on reachable states, where the CRS consists of encoded group elements. -/
theorem protocolCap_pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ))
    {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R) :
    Computational.ProtocolCap fotBoolPartyPort pvwOTProtocolNetPort (pvwOTProtocol F d) A C Z := by
  let Fp := F.toPrimeOrderGroupFamily
  obtain ⟨bound, hpoly, hle⟩ :=
    ((pvwOTHybrid_isReplyBounded F hB).hybridWrap (nq := crsNet)).routeCorrupt
  obtain ⟨c, k, hc⟩ := hpoly.exists_le
  obtain ⟨c', k', hc'⟩ := Cslib.polynomiallyBounded_iff_le.mp hB
  let M (κ : ℕ) : ℕ := 5 * (c' * (κ + 1) ^ k') + 2
  let cap (e : EnvParam) : ℕ :=
    c * ((encPPTParam 2 ⟨e.secParam, M e.secParam + 2, C⟩).length + 1) ^ k
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
    (encFinite (Finset (Fin 2))) := .const C
  refine ⟨cap, by realize_ppt [cap, M], fun e _ oracle sO s0 hs0 => ?_⟩
  revert s0
  beta_reduce
  rw [corruptRouter_pvwOTProtocol]
  intro s0 hs0
  refine RepliesFitOn.of_inv _ _ _ _ _
    (fun s : PVWState × CRSTriple => (encCRSTriple s.2).length ≤ M e.secParam)
    (fun q s y hs hy => ?_) oracle _ s0 ?_ sO
  · change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
      (Equiv.prodAssoc _ _ _ <$> (corruptRouter C ((fcrs 2 (pvwCRS Fp d)).toProtocol e.secParam
        C)).runFrom (((routeCorrupt C (wrapped F d e.secParam C)).handle q).run s.1) s.2)) at hy
    rw [ProbOracleComp.lowerWith_map] at hy
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨hsup, hsize⟩ := Machine.runFrom_cost_bounds
      (iJ := WordInterface.protocol crsPort crsNet) (L := M e.secParam + 2) (G := 0)
      (M := M e.secParam) (fun crs : CRSTriple => (encCRSTriple crs).length)
      (fun q crs y hcrs _ hy =>
        have h := fcrsRouter_step (pvwCRS Fp d) e.secParam e.replyBound C q crs y hy
        ⟨h.1.trans (Nat.add_le_add_right hcrs 2), h.2 ▸ Nat.le_refl _⟩)
      _ le_rfl (isCostBounded_routeCorrupt C _ (isCostBounded_wrapped F d e.secParam C) q s.1)
      s.2 (by simpa only [Nat.zero_mul, Nat.add_zero] using hs) v hv
    rw [Nat.zero_mul] at hsize
    exact ⟨(hle ⟨e.secParam, M e.secParam + 2, C⟩ q s.1 v.1 hsup).trans (hc _), hsize.trans hs⟩
  · supp_cases hs0 [Machine.comp] with ⟨crs, hcrs, _, _, rfl⟩
    exact (length_encCRS_le_of_mem Fp d e.secParam hcrs).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (hc' e.secParam)) 2)

/-! ### Request cost of the simulator -/

private theorem requestCost_idealQuery_le (q : RoutedNetQ 2 (OTInput Bool) OTBackdoor) :
    (WordInterface.net fotBoolIdealNetPort).requestCost (.inr q) ≤ 10 := by
  rcases q with ⟨i, ⟨_ | _, _ | _⟩ | (_ | _) | _⟩ | _ | _ | _ <;> first
    | (fin_cases i <;> decide)
    | decide

private theorem isCostBounded_idealCall {α : Type}
    {q : RoutedNetQ 2 (OTInput Bool) OTBackdoor} {m : ℕ}
    {k : RoutedNetR (OTOutput Bool) OTBackdoorReply → ProbOracleComp (netSpec
      (RoutedNetQ 2 (OTInput Bool) OTBackdoor) (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α}
    (hk : ∀ r, OracleComp.IsCostBounded (WordInterface.net fotBoolIdealNetPort).requestCost
      (k r) m) :
    OracleComp.IsCostBounded (WordInterface.net fotBoolIdealNetPort).requestCost
      (queryNet q >>= k) (10 + m) :=
  ((OracleComp.IsCostBounded.query
    (cost := (WordInterface.net fotBoolIdealNetPort).requestCost) (Sum.inr q)).bind hk).mono
      (Nat.add_le_add_right (requestCost_idealQuery_le q) m)

private theorem isCostBounded_idealSample {α β : Type} {p : ProbComp β} {m : ℕ}
    {k : β → ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α}
    (hk : ∀ b, OracleComp.IsCostBounded (WordInterface.net fotBoolIdealNetPort).requestCost
      (k b) m) :
    OracleComp.IsCostBounded (WordInterface.net fotBoolIdealNetPort).requestCost
      (ProbOracleComp.sample p >>= k) m :=
  ProbOracleComp.isCostBounded_sample_bind hk

private theorem isCostBounded_pvwOTSimAt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState) :
    OracleComp.IsCostBounded (WordInterface.net fotBoolIdealNetPort).requestCost
      (((pvwOTSimAt F desc κ C).handle q).run s) (10 + (10 + (10 + (10 + 0)))) := by
  rcases q with x | (_ | pk | _ | ct | _) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [pvwOTSimAt, StateT.run] <;>
    repeat' first
      | exact .pure _ _
      | split
      | refine isCostBounded_idealSample fun _ => ?_
      | refine isCostBounded_idealCall fun _ => ?_
      | rw [pure_bind]

/-- Every activation of `pvwOTSim F d` has request cost at most `40`: it makes at most four calls
to `fot Bool`. With `AdversaryRequestCostBounded.compSim`, composition with an adversary preserves
that adversary's `AdversaryRequestCostBounded` property. -/
theorem adversaryRequestCostBounded_pvwOTSim (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) :
    AdversaryRequestCostBounded fotBoolIdealNetPort pvwOTRealNetPort (pvwOTSim F d) :=
  ⟨fun _ _ => 40, .const 40, fun p _ s =>
    isCostBounded_pvwOTSimAt F (d p.secParam) p.secParam p.corrupted _ s⟩

/-! ### Profiles -/

/-- Library definition: source profile for `pvwOTProtocol` over `control` that admits every
strict-PPT adversary and every environment satisfying `HasPolyRequestCost`, a condition that does
not mention the adversary (`#1212`, `#10521`). Its tests are tests of `pvwOTSource`
(`pvwOTSource_tests_of_execCutSource`). -/
@[expose] def pvwOTExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R where
  network := pvwOTRealNetPort
  adversary _ := True
  tester _ _ Z := HasPolyRequestCost fotBoolPartyPort control Z

/-- Library definition: `Computational.Profile.execCut` target for `fot Bool` over `control`
(`#1212`, `#10521`). Unlike `pvwOTTarget`, it requires `Computational.ExecCap` of every admitted
test. -/
@[expose] def pvwOTExecCutTarget {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply Q R :=
  Computational.Profile.execCut fotBoolPartyPort fotBoolBackPort control (fot Bool).toProtocol

/-- The dummy adversary is eligible under `pvwOTExecCutSource`. -/
theorem pvwOTExecCutSource_eligible_dummy :
    (pvwOTExecCutSource pvwOTRealNetPort).Eligible pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 pvwOTRealNetPort, trivial⟩

section Caps

variable {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
  (C : Finset (Fin 2)) {Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R}

/-- For a strict-PPT adversary, every test of `pvwOTExecCutSource` is a test of `pvwOTSource`: the
request-cost bound on `Z` implies `Computational.AdversaryCap`. -/
theorem pvwOTSource_tests_of_execCutSource (hA : A.IsPPT pvwOTRealNetPort control)
    (hZ : (pvwOTExecCutSource control).Tests fotBoolPartyPort control A C Z) :
    (pvwOTSource control).Tests fotBoolPartyPort control A C Z :=
  ⟨hZ.1, trivial, (hA.liftAdversary (party := fotBoolPartyPort)).replyCapOn_of_cost C Z hZ.2⟩

/-- Real-side `Computational.ExecCap` for every strict-PPT adversary and every environment
satisfying `HasPolyRequestCost`, requiring only a polynomial bound on `fun κ => F.elemLenBound
(d κ)` (`#10521`). -/
theorem execCap_pvwOTProtocol_of_cost (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ))
    (hA : A.IsPPT pvwOTRealNetPort control)
    (hZ : HasPolyRequestCost fotBoolPartyPort control Z) :
    Computational.ExecCap fotBoolPartyPort pvwOTProtocolNetPort control (pvwOTProtocol F d) A C Z :=
  ⟨(hA.liftAdversary (party := fotBoolPartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_pvwOTProtocol F hB A C Z⟩

private theorem protocolCap_fot
    (S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply Q R)
    (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R) :
    Computational.ProtocolCap fotBoolPartyPort fotBoolBackPort (fot Bool).toProtocol S C Z :=
  Computational.ReplyCap.of_global _ C fotBool_isReplyBounded.routeCorrupt

/-- Ideal-side `Computational.ExecCap` for `fot Bool` with `pvwOTSim F d`, for every environment,
requiring only a polynomial bound on `fun κ => F.elemLenBound (d κ)` (`#10521`). -/
theorem execCap_fot_pvwOTSim (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ))
    (Z : PVWEnvironment) :
    Computational.ExecCap fotBoolPartyPort fotBoolBackPort pvwOTRealNetPort (fot Bool).toProtocol
      (pvwOTSim F d) C Z :=
  ⟨Computational.ReplyCap.of_global Z C (pvwOTSim_isReplyBounded F hB).liftRight,
    protocolCap_fot C _ Z⟩

/-- Ideal-side `Computational.ExecCap` for `fot Bool` with `compSim (pvwOTSim F d) A`, from
`Computational.AdversaryCap` of `A` in the real execution, requiring only a polynomial bound on
`fun κ => F.elemLenBound (d κ)` (`#10521`). -/
theorem execCap_fot_compSim_pvwOTSim (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.toPrimeOrderGroupFamily.elemLenBound (d κ))
    (hcap : Computational.AdversaryCap fotBoolPartyPort pvwOTRealNetPort control A C Z) :
    Computational.ExecCap fotBoolPartyPort fotBoolBackPort control (fot Bool).toProtocol
      (compSim (pvwOTSim F d) A) C Z :=
  ⟨Computational.adversaryCap_compSim (pvwOTSim_isReplyBounded F hB) hcap, protocolCap_fot C _ Z⟩

end Caps

/-! ### Emulation -/

/-- Under DDH, `pvwOTSim F d` simulates the dummy adversary into `pvwOTExecCutTarget`, for every
corruption set and every strict-PPT environment (`#1212`, `#10521`; model boundary as in the module
docstring, not ITM UC [Canetti2020]). -/
theorem pvwOT_execCut_dummy_witness (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness fotBoolPartyPort pvwOTRealNetPort
      (pvwOTSource pvwOTRealNetPort) (pvwOTExecCutTarget pvwOTRealNetPort)
      (pvwOTProtocol F d) (fot Bool).toProtocol (dummyAdversary 2 _ _) (pvwOTSim F d) :=
  (pvwOTDummyWitness_of_ddh F hd hddh).mono id (fun _ _ hZ => hZ)
    fun C Z hZ _ => ⟨hZ.1, execCap_fot_pvwOTSim C F (elemLenBound_poly F hd) Z⟩

/-- Under DDH, `compSim (pvwOTSim F d) A` simulates every strict-PPT adversary `A` into
`pvwOTExecCutTarget`, for every corruption set and every test of `pvwOTSource` (`#1212`, `#10521`;
not ITM UC [Canetti2020]). -/
theorem pvwOT_execCut_admissible_witness (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
    (hA : A.IsPPT pvwOTRealNetPort control) :
    Computational.Witness fotBoolPartyPort control
      (pvwOTSource control) (pvwOTExecCutTarget control)
      (pvwOTProtocol F d) (fot Bool).toProtocol A (compSim (pvwOTSim F d) A) :=
  (pvwOTWitness_of_ddh F hd control hddh A ⟨hA, trivial⟩).mono id (fun _ _ hZ => hZ)
    fun C _ hZ _ =>
      ⟨hZ.1, execCap_fot_compSim_pvwOTSim control C F (elemLenBound_poly F hd) hZ.2.2⟩

/-- Under DDH, `pvwOTProtocol F d` emulates `fot Bool` from `pvwOTExecCutSource` into
`pvwOTExecCutTarget`, for every control port and corruption set (`#1212`, `#10521`; not ITM UC
[Canetti2020]). -/
theorem pvwOT_emulatesOn_execCut_admissible (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn fotBoolPartyPort control
      (pvwOTExecCutSource control) (pvwOTExecCutTarget control)
      (pvwOTProtocol F d) (fot Bool).toProtocol :=
  fun _ hA => ⟨_, (pvwOT_execCut_admissible_witness F hd hddh control hA.1).mono id
    (fun C _ hZ => pvwOTSource_tests_of_execCutSource control C hA.1 hZ) fun _ _ _ hZ => hZ⟩

/-- Under DDH, `pvwOTProtocol F d` and `fot Bool` satisfy `Computational.BoundedEmulation` for
every control port: both are strict PPT, and emulation holds between the matched execution-capped
profiles for every strict-PPT adversary and every corruption set (`#1212`, `#10521`; not ITM UC
[Canetti2020]). -/
theorem boundedEmulation_pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Q R : Type} (control : WordPort Q R) :
    Computational.BoundedEmulation fotBoolPartyPort control pvwOTProtocolNetPort fotBoolBackPort
      (pvwOTProtocol F d) (fot Bool).toProtocol where
  routing := WordPort.computable_partyIndex _
  real := pvwOTProtocol_isPPT F hd
  ideal := fotBool_isPPT.toProtocol
  emulates _ hA := ⟨_, (pvwOT_execCut_admissible_witness F hd hddh control hA.1).mono id
    (fun _ _ hZ => ⟨hZ.1, trivial, hZ.2.1⟩) fun _ _ _ hZ => hZ⟩

/-! ### Output laws -/

section Laws

variable {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
  (C : Finset (Fin 2)) {Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R}

/-- The output law of the untruncated real execution is realized by one strict-PPT machine in
`(1^κ, z)`, for every strict-PPT adversary and every test of `pvwOTSource`, without DDH (`#10521`).
-/
theorem isPPT_real_exec_pvwOT_execCut (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (hA : A.IsPPT pvwOTRealNetPort control)
    (hZ : (pvwOTSource control).Tests fotBoolPartyPort control A C Z) :
    IsPPT encBool (exec (pvwOTProtocol F d) A C Z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex _) (pvwOTProtocol_isPPT F hd) hA hZ.1 C
    hZ.2.2 (protocolCap_pvwOTProtocol F (elemLenBound_poly F hd) A C Z)

/-- The output law of the untruncated ideal execution with `compSim (pvwOTSim F d) A` is realized
by one strict-PPT machine in `(1^κ, z)`, for every strict-PPT adversary and every test of
`pvwOTSource`, without DDH (`#10521`). -/
theorem isPPT_ideal_exec_pvwOT_execCut (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (hA : A.IsPPT pvwOTRealNetPort control)
    (hZ : (pvwOTSource control).Tests fotBoolPartyPort control A C Z) :
    IsPPT encBool (exec (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z) :=
  have hcap := execCap_fot_compSim_pvwOTSim control C F (elemLenBound_poly F hd) hZ.2.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex _) fotBool_isPPT.toProtocol
    (isPPT_compSim_pvwOTSim F hd control hA) hZ.1 C hcap.1 hcap.2

end Laws

/-! ### Concrete error bounds -/

section Concrete

open scoped NNReal

variable {Q R : Type} (control : WordPort Q R) {Res : Type*}
  (within : ℕ → Res → Finset (Fin 2) → Environment 2 (OTInput Bool) (OTOutput Bool) Q R →
    Computational.Sampler → Prop)

/-- Concrete reduction step toward DDH security, falling short of a runtime-indexed security
theorem: if every test of `pvwOTSource control` admitted by `within` at resource `r` with an honest
sender gives the designated distinguisher DDH advantage at most `εDDH κ r`, then
`compSim (pvwOTSim F d) A` simulates `A` with error `εDDH κ r + 6 * q⁻¹ + 25 / 2 ^ κ`, where
`q = F.order (d κ)`, and every test is carried to `pvwOTExecCutTarget` (`#1212`, `#10521`). -/
theorem pvwOT_execCut_concreteWitness_of_ddhAdvantage_le (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
    (hA : A.IsPPT pvwOTRealNetPort control) (εDDH : ℕ → Res → ℝ≥0)
    (hddh : ∀ κ r C Z draw, (0 : Fin 2) ∉ C →
      (pvwOTSource control).Tests fotBoolPartyPort control A C Z → within κ r C Z draw →
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw) κ) ≤ εDDH κ r) :
    Computational.ConcreteWitness
      { adversary := (pvwOTSource control).Eligible control
        tester := fun κ r A C Z draw =>
          (pvwOTSource control).Tests fotBoolPartyPort control A C Z ∧ within κ r C Z draw }
      { adversary := (pvwOTExecCutTarget control).Eligible control
        tester := fun κ r S C Z draw =>
          (pvwOTExecCutTarget control).Tests fotBoolPartyPort control S C Z ∧
            within κ r C Z draw }
      (pvwOTProtocol F d) (fot Bool).toProtocol A (compSim (pvwOTSim F d) A) (fun _ r => r)
      (fun κ r => εDDH κ r + 6 * (F.order (d κ) : ℝ≥0)⁻¹ + 25 / 2 ^ κ) := by
  have child : Computational.ConcreteWitness (Res₁ := Res) (Res₂ := Res)
      { adversary := fun _ => True
        tester := fun κ r _ C Z draw => (0 : Fin 2) ∉ C →
          Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
              (pvwDDHDistinguisherSampled F C Z draw) κ)
            (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
              (pvwDDHDistinguisherSampled F C Z draw) κ) ≤ εDDH κ r }
      { adversary := fun _ => True, tester := fun _ _ _ _ _ _ => True }
      (pvwOTProtocol F d) (fot Bool).toProtocol (dummyAdversary 2 _ _) (pvwOTSim F d)
      (fun _ r => r) (fun κ r => εDDH κ r + 6 * (F.order (d κ) : ℝ≥0)⁻¹ + 25 / 2 ^ κ) := by
    refine ⟨trivial, fun _ _ _ _ _ _ => trivial, fun κ r C Z draw h => ?_⟩
    refine (advantage_pvwOT_dummy_sampled_le F d C Z draw κ).trans ?_
    split_ifs with h0 h1
    · exact zero_le
    · exact add_le_add ((le_mul_of_one_le_left zero_le (by norm_num)).trans le_add_self)
        (div_le_div_of_nonneg_right (by norm_num) zero_le)
    · exact add_le_add_left (add_le_add_left (h h0) _) _
  exact child.of_dummy (fun _ r => r) (fun _ r => r)
    ⟨isPPT_compSim_pvwOTSim F hd control hA, trivial⟩
    (fun κ r C Z draw h h0 => hddh κ r C Z draw h0 h.1 h.2)
    fun _ _ C _ _ h _ =>
      ⟨⟨h.1.1, execCap_fot_compSim_pvwOTSim control C F (elemLenBound_poly F hd) h.1.2.2⟩, h.2⟩

/-- For a corrupt sender (`0 ∈ C`), concrete emulation into `pvwOTExecCutTarget` with statistical
error `q⁻¹ + 6 / 2 ^ κ`, where `q = F.order (d κ)`, and no hardness assumption (`#1212`, `#10521`).
-/
theorem pvwOT_execCut_concreteEmulates_corruptSender (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Computational.ConcreteEmulates
      { adversary := (pvwOTSource control).Eligible control
        tester := fun κ r A C Z draw => (0 : Fin 2) ∈ C ∧
          (pvwOTSource control).Tests fotBoolPartyPort control A C Z ∧ within κ r C Z draw }
      { adversary := (pvwOTExecCutTarget control).Eligible control
        tester := fun κ r S C Z draw =>
          (pvwOTExecCutTarget control).Tests fotBoolPartyPort control S C Z ∧
            within κ r C Z draw }
      (pvwOTProtocol F d) (fot Bool).toProtocol (fun _ r => r)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 6 / 2 ^ κ) := by
  intro A hA
  refine ⟨compSim (pvwOTSim F d) A, ⟨isPPT_compSim_pvwOTSim F hd control hA.1, trivial⟩,
    fun _ _ C _ _ h =>
      ⟨⟨h.2.1.1,
        execCap_fot_compSim_pvwOTSim control C F (elemLenBound_poly F hd) h.2.1.2.2⟩, h.2.2⟩,
    fun κ _ C Z draw h => ?_⟩
  refine (pvwOT_corruptSender_indistinguishableWithin F d h.1 A (Resource := Unit)
    (fun _ _ _ => True) κ () (Z, draw) trivial).trans ?_
  dsimp only
  split_ifs
  exacts [zero_le, le_rfl]

end Concrete

end

end Cslib.Crypto.Protocols.UC
