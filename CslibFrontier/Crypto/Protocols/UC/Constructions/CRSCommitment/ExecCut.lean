/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped UC emulation for the dual-mode DDH commitment

`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Realize.lean` proves that
`crsCommitProtocol` emulates `fcom` under DDH into the uncapped target profile `crsCommitTarget`,
which imposes no `Computational.ExecCap` on the untruncated ideal execution (`#10521`), and leaves
`crsCommitProtocol` itself without a `Protocol.IsPPT` certificate. This module certifies
`crsCommitHybrid` and `crsCommitProtocol` as uniform strict PPT, proves reachable reply caps on
both sides, lifts emulation into the `Computational.Profile.execCut` target
`crsCommitExecCutTarget`, obtains `Computational.BoundedEmulation`, and gives uniform strict-PPT
output laws for both untruncated executions without DDH (`#10521`, `#8377`, `#5293`; original to
this library).

## Proof structure

* **Strict PPT of `crsCommitHybrid` and `crsCommitProtocol`.** States of `crsCommitHybrid` are
  encoded through `CRSCommitmentInternal.FixedCRSFlat` and `CRSCommitmentInternal.encFixedCRSFlat`.
  Each activation makes at most one constant-length query to `fcrs` (on an honest commit or an
  allowed opening delivery). Because `crsCommitHybridAt` clamps the received CRS triple with
  `clampCRS` and reduces the sampled exponent modulo the group order, additive state growth depends
  only on the security parameter and the request word, never on `PPTParam.replyBound`. Composing
  the wrapped hybrid with `fcrs_isPPT` via `PPTCertificate.isPPT_comp_of_steady_cost` yields
  `crsCommitProtocol_isPPT`.
* **Real-side cap.** On arbitrary unreachable states, `crsCommitProtocol` stores an unclamped CRS
  and committer message. On reachable states, `CRSCommitmentInternal.mem_support_crsSample` and
  `CRSCommitmentInternal.fixedCRSInv` (preserved by
  `CRSCommitmentInternal.fixedCRS_step_party_notMem` and
  `CRSCommitmentInternal.fixedCRS_step_channel`) keep every reply within
  `5 * F.elemLenBound (d κ) + (encNat (F.order (d κ))).length + 8 ≤ 6 * F.elemLenBound (d κ) + 9`
  bits (using `CRSCommitmentInternal.length_encNat_order_le_elemLenBound`), even when a corrupt
  committer delivers an arbitrarily long commitment (stored only in the receiver state and never
  echoed). Thus `protocolCap_crsCommitProtocol` holds for every adversary, environment, and
  corruption set assuming only `Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no
  computability of `d`), and real-side `Computational.ExecCap` reduces to
  `Computational.AdversaryCap` (`execCap_crsCommitProtocol_iff`).
* **Ideal-side caps.** Every reply of `fcom` fits in `3` bits (`length_fcomPartyPort_reply_le`),
  and `crsCommitSim` is globally reply-bounded under the same `Cslib.PolynomiallyBounded` bound on
  `F.elemLenBound (d κ)` (`crsCommitSim_isReplyBounded`). Hence `execCap_fcom_crsCommitSim` holds
  for every environment, and `execCap_fcom_compSim_crsCommitSim` transports
  `Computational.AdversaryCap` from any adversary `A` via `Computational.adversaryCap_compSim`,
  neither requiring `d` to be computable.
* **No adversary restriction beyond strict PPT.** Neither `SteadyAdversaryAdmissible` nor
  `AdversaryRequestCostBounded` appears as a hypothesis anywhere in this module.

## Model boundary

Every result holds in this library's static-corruption, two-party, single-session, pull-based,
uniform strict-PPT word model, over a local (non-global) `fcrs` with an authenticated `0 → 1`
channel, approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`), and a deterministic
polynomial-time setup `d : ℕ → F.Desc` (`fun n => PMF.pure (d n)`). No equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

* **Environments (`#10521`).** `crsCommit_execCut_dummy_witness_of_ddh`,
  `crsCommit_execCut_witness_of_ddh`, and both output laws take the weaker source profile
  `crsCommitSource` (strict PPT plus `Computational.AdversaryCap`; every strict-PPT environment for
  `dummyAdversary` via `crsCommitSource_tests_dummy`). `crsCommitExecCutSource` replaces
  `Computational.AdversaryCap` with an adversary-, simulator-, protocol-, group-, and
  corruption-set-independent polynomial-time unary bound on total `WordInterface.requestCost` over
  all reply sequences (stated inline, definitionally equal to `HasPolyRequestCost`, so that
  `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import). That bound excludes
  reply-feedback strict-PPT environments; removing such conditions in general remains open in
  `#10521`.
* **Assumptions and concrete bounds.** Strict-PPT certificates, execution caps, and closed output
  laws do not assume DDH. The five reply/execution-cap theorems assume only
  `Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (not computability of `d`, and no
  separate order-length bound); the PPT, emulation, output-law, and concrete theorems assume
  `ComputableInPolyTime d encUnary F.encDesc` and derive the bound via
  `CRSCommitmentInternal.polynomiallyBounded_elemLenBound`.
  `crsCommit_execCut_concreteEmulates_corruptCommitter` is unconditional
  and statistical (`q⁻¹ + 1 / 2 ^ κ`, where `q = F.order (d κ)`).
  `crsCommit_execCut_concreteWitness_of_ddhAdvantage_le` is a concrete reduction step, not a
  runtime-indexed security theorem: it takes an upper bound on the DDH advantage of the designated
  distinguisher `fixedCRSRun` (certified uniform strict PPT separately by `isPPT_fixedCRSRun`)
  without deriving a concrete running-time bound for it.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsCommitProtocolNetPort`: unrouted network word port of
  `crsCommitProtocol`.
* `Cslib.Crypto.Protocols.UC.crsCommitExecCutSource`,
  `Cslib.Crypto.Protocols.UC.crsCommitExecCutTarget`: request-cost-bounded source profile and
  `Computational.Profile.execCut` target profile for `fcom`.

## Main results

* `Cslib.Crypto.Protocols.UC.crsCommitHybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.crsCommitProtocol_isPPT`: uniform strict-PPT certificates for the
  hybrid and composed protocols.
* `Cslib.Crypto.Protocols.UC.protocolCap_crsCommitProtocol`,
  `Cslib.Crypto.Protocols.UC.execCap_crsCommitProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_crsCommitProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fcom_crsCommitSim`,
  `Cslib.Crypto.Protocols.UC.execCap_fcom_compSim_crsCommitSim`: real- and ideal-side reply and
  execution caps.
* `Cslib.Crypto.Protocols.UC.crsCommitExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.crsCommitSource_tests_of_execCutSource`: dummy eligibility and
  inclusion into `crsCommitSource`.
* `Cslib.Crypto.Protocols.UC.crsCommit_execCut_dummy_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.crsCommit_execCut_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.crsCommit_emulatesOn_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_crsCommitProtocol_of_ddh`: execution-capped
  emulation of `fcom` under DDH.
* `Cslib.Crypto.Protocols.UC.isPPT_real_exec_crsCommit_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_crsCommit_execCut`: uniform strict-PPT output laws of
  both untruncated executions, without DDH.
* `Cslib.Crypto.Protocols.UC.crsCommit_execCut_concreteWitness_of_ddhAdvantage_le`,
  `Cslib.Crypto.Protocols.UC.crsCommit_execCut_concreteEmulates_corruptCommitter`: concrete
  execution-capped error bounds.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM CRSCommitmentInternal

/-! ### Word presentation and strict PPT of `crsCommitHybrid` and `crsCommitProtocol` -/

private abbrev HybridState : Type := CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState

private abbrev crsPort : WordPort (Fin 2 × Unit) (Option CRSTriple) :=
  crsPartyPort 2 crsTripleDecoder

private abbrev crsNet : WordPort (RoutedNetQ 2 Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  crsPort.sum (crsBackPort crsTripleDecoder)

private abbrev hybridI :
    WordInterface (protocolSpec 2 CommitmentInput CommitmentOutput CRSCommitNetQ CRSCommitNetR) :=
  WordInterface.protocol fcomPartyPort crsCommitRawNetPort

private def fromFlat (g : FixedCRSFlat) : HybridState :=
  (if g.sent then (if g.opened then .opened g.msg g.opening else .committed g.msg g.opening)
    else .idle,
   if g.done then .opened g.bit else if g.got then .committed g.recMsg else .waiting)

private theorem fromFlat_ofState (s : HybridState) : fromFlat (FixedCRSFlat.ofState s) = s := by
  rcases s with ⟨_ | _ | _, _ | _ | _⟩ <;> rfl

private def fixedCRSFlatDecoder : Decoder encFixedCRSFlat :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.pair crsCommitMsgDecoder
    (Decoder.pair crsOpenMsgDecoder (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
      (Decoder.pair crsCommitMsgDecoder Decoder.bool))))))).map
    (fun (sent, opened, msg, opening, got, done, recMsg, bit) =>
      ⟨sent, opened, msg, opening, got, done, recMsg, bit⟩)
    (fun g => (g.sent, g.opened, g.msg, g.opening, g.got, g.done, g.recMsg, g.bit))
    (fun _ => rfl) (fun _ => rfl)

private def hybridCodec : WordCodec HybridState where
  enc := (⟨FixedCRSFlat.ofState, fun _ _ h => by
    simpa only [fromFlat_ofState] using congrArg fromFlat h⟩ :
      HybridState ↪ FixedCRSFlat).trans encFixedCRSFlat
  decode w := fromFlat (fixedCRSFlatDecoder.decode w)
  decode_enc s := by
    change fromFlat (fixedCRSFlatDecoder.decode (encFixedCRSFlat (FixedCRSFlat.ofState s))) = s
    rw [fixedCRSFlatDecoder.decode_enc, fromFlat_ofState]

private def canonFlat (g : FixedCRSFlat) : FixedCRSFlat where
  sent := g.sent
  opened := g.sent && g.opened
  msg := if g.sent then g.msg else ⟨[], []⟩
  opening := if g.sent then g.opening else ⟨false, 0⟩
  got := !g.done && g.got
  done := g.done
  recMsg := if !g.done && g.got then g.recMsg else ⟨[], []⟩
  bit := if g.done then g.bit else false

private theorem computable_decodeFlat :
    ComputableInPolyTime (fun w => FixedCRSFlat.ofState (hybridCodec.decode w))
      encBits encFixedCRSFlat := by
  have hd := fixedCRSFlatDecoder.computableInPolyTime
  have hc : ComputableInPolyTime canonFlat encFixedCRSFlat encFixedCRSFlat := by
    realize_ppt [canonFlat]
  refine (hc.comp hd).of_enc_eq fun w => congrArg encFixedCRSFlat ?_
  change FixedCRSFlat.ofState (fromFlat (fixedCRSFlatDecoder.decode w)) =
    canonFlat (fixedCRSFlatDecoder.decode w)
  rcases fixedCRSFlatDecoder.decode w with ⟨_ | _, _ | _, _, _, _ | _, _ | _, _, _⟩ <;> rfl

private structure HybInput : Type where
  param : PPTParam 2
  req : List Bool
  flat : FixedCRSFlat

noncomputable section

private enc_structure encHybInput : HybInput where
  param : (encPPTParam 2), req : encBits, flat : encFixedCRSFlat

private abbrev HCall : Type := PPTParam 2 × (hybridI.Channel × List Bool) × List Bool

private abbrev encHCall : HCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite hybridI.Channel) encBits

private def toHybInput (x : HCall) : HybInput :=
  ⟨x.1, (x.2.1).2, FixedCRSFlat.ofState (hybridCodec.decode x.2.2)⟩

private theorem computable_toHybInput : ComputableInPolyTime toHybInput encHCall encHybInput := by
  have _ := computable_decodeFlat
  realize_ppt [toHybInput, encHCall, encHandlerCall]

private def partyCommit (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) (g : FixedCRSFlat)
    (crs : CRSTriple) (r : ℕ) : List Bool × List Bool :=
  let r' := r % F.order desc
  let c := dualModeCommit F desc (clampCRS (F.elemLenBound desc) crs) b r'
  (fcomPartyPort.reply none, encFixedCRSFlat { g with sent := true, msg := c, opening := ⟨b, r'⟩ })

private def partyCommitComp (F : PrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) (b : Bool)
    (g : FixedCRSFlat) (crs? : Option CRSTriple) : ProbComp (List Bool × List Bool) :=
  if crs?.isSome then
    F.sampleExp κ desc >>= fun r => pure (partyCommit F desc b g (crs?.getD ⟨[], [], []⟩) r)
  else pure (fcomPartyPort.reply none, encFixedCRSFlat g)

private def partyPure (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (g : FixedCRSFlat) :
    List Bool × List Bool :=
  (partyReplyWord C iq g.got g.done g.bit,
    encFixedCRSFlat { g with opened := g.opened || openNow C iq g.sent g.opened })

private def rawKind (q : CRSCommitNetQ) : Fin 4 :=
  match q with
  | .readCommit => 0
  | .readOpen => 1
  | .deliverCommit _ => 2
  | .deliverOpen _ => 3

private def rawCommit (q : CRSCommitNetQ) : CRSCommitMsg :=
  match q with
  | .readCommit => ⟨[], []⟩
  | .readOpen => ⟨[], []⟩
  | .deliverCommit c => c
  | .deliverOpen _ => ⟨[], []⟩

private def rawOpen (q : CRSCommitNetQ) : CRSOpenMsg :=
  match q with
  | .readCommit => ⟨false, 0⟩
  | .readOpen => ⟨false, 0⟩
  | .deliverCommit _ => ⟨false, 0⟩
  | .deliverOpen o => o

private def openCheckNow (C : Finset (Fin 2)) (k : Fin 4) (o : CRSOpenMsg) (g : FixedCRSFlat) :
    Bool :=
  decide (k = 3) && !decide ((1 : Fin 2) ∈ C) && g.got &&
    (decide ((0 : Fin 2) ∈ C) || (g.opened && (o == g.opening)))

private def netOpenOut (F : PrimeOrderGroupFamily) (desc : F.Desc) (o : CRSOpenMsg)
    (g : FixedCRSFlat) (crs? : Option CRSTriple) : List Bool × List Bool :=
  let ok := crs?.isSome &&
    dualModeVerify F desc (clampCRS (F.elemLenBound desc) (crs?.getD ⟨[], [], []⟩)) g.recMsg o
  (crsCommitRawNetPort.reply .ack, encFixedCRSFlat
    (if ok then { g with got := false, done := true, recMsg := ⟨[], []⟩, bit := o.bit } else g))

private def netPure (C : Finset (Fin 2)) (k : Fin 4) (c : CRSCommitMsg) (g : FixedCRSFlat) :
    List Bool × List Bool :=
  let rep : CRSCommitNetR :=
    if k = 0 then .commitMsg (if g.sent then some g.msg else none)
    else if k = 1 then .openMsg (if g.opened then some g.opening else none)
    else .ack
  let dc := decide (k = 2) && !decide ((1 : Fin 2) ∈ C) && !g.got && !g.done &&
    (decide ((0 : Fin 2) ∈ C) || (g.sent && (c == g.msg)))
  (crsCommitRawNetPort.reply rep,
    encFixedCRSFlat (if dc then { g with got := true, recMsg := c } else g))

private def hybridCall (C : Finset (Fin 2)) (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitNetQ)
    (g : FixedCRSFlat) : Option (Fin 2) :=
  match q with
  | .inl iq => if commitNow C iq g.sent then some 0 else none
  | .inr nq => if openCheckNow C (rawKind nq) (rawOpen nq) g then some 1 else none

private def hybridStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitNetQ) (g : FixedCRSFlat)
    (crs? : Option CRSTriple) : ProbComp (List Bool × List Bool) :=
  match q with
  | .inl iq =>
    if commitNow C iq g.sent then partyCommitComp F desc κ (commitBit iq.2) g crs?
    else pure (partyPure C iq g)
  | .inr nq =>
    if openCheckNow C (rawKind nq) (rawOpen nq) g then
      pure (netOpenOut F desc (rawOpen nq) g crs?)
    else pure (netPure C (rawKind nq) (rawCommit nq) g)

private def hybridProg (F : PrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitNetQ) (g : FixedCRSFlat) :
    ProbOracleComp (partySpec 2 Unit CRSTriple) (List Bool × List Bool) :=
  match hybridCall C q g with
  | none => ProbOracleComp.sample (hybridStep F desc κ C q g none)
  | some i => queryNet (i, ()) >>= fun crs? =>
      ProbOracleComp.sample (hybridStep F desc κ C q g crs?)

/-- One activation of `crsCommitHybridAt` makes at most one CRS query followed by `hybridStep`.
Shared by the strict-PPT handler, the state-growth bound, and the request-cost bound. -/
private theorem map_crsCommitHybrid_handle (F : PrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitNetQ) (st : HybridState) :
    (fun y => (hybridI.reply q y.1, hybridCodec.enc y.2)) <$>
        ((crsCommitHybridAt F desc κ C).handle q).run st =
      hybridProg F desc κ C q (FixedCRSFlat.ofState st) := by
  rcases st with ⟨cs, rs⟩
  rcases q with ⟨i, x⟩ | nq
  · change (fun y => (fcomPartyPort.reply y.1, encFixedCRSFlat (FixedCRSFlat.ofState y.2))) <$>
      ((crsCommitHybridAt F desc κ C).handle (.inl (i, x))).run (cs, rs) = _
    dsimp only [crsCommitHybridAt, StateT.run, hybridProg, hybridCall, hybridStep]
    by_cases hi : i ∈ C
    · simp only [commitNow, partyPure, partyReplyWord, openNow, hi, not_true_eq_false, false_and,
        true_or, decide_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        map_pure, ProbOracleComp.sample_pure]
    · by_cases h0 : i = 0
      · subst h0
        rcases x with b | _ | _ <;> rcases cs with _ | _ | _
        on_goal 1 =>
          simp only [commitNow, FixedCRSFlat.ofState, hi, not_false_eq_true, and_self, decide_true,
            Bool.not_false, Bool.and_self, ↓reduceIte, commitBit, map_bind]
          refine congrArg (Bind.bind _) (funext fun crs? => ?_)
          cases crs? <;> simp only [partyCommitComp, partyCommit, Option.isSome_none,
            Option.isSome_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte, map_bind,
            map_pure, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure]
        all_goals
          simp only [commitNow, partyPure, partyReplyWord, openNow, FixedCRSFlat.ofState, hi,
            not_false_eq_true, and_self, or_true, decide_true, Bool.not_true, Bool.not_false,
            Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte, map_pure, ProbOracleComp.sample_pure]
      · rcases x with _ | _ | _ <;> rcases rs with _ | _ | _ <;>
          simp only [commitNow, partyPure, partyReplyWord, openNow, FixedCRSFlat.ofState, hi, h0,
            and_false, or_self, decide_false, Bool.false_and, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte, map_pure, ProbOracleComp.sample_pure]
  · change (fun y => (crsCommitRawNetPort.reply y.1, encFixedCRSFlat (.ofState y.2))) <$>
      ((crsCommitHybridAt F desc κ C).handle (.inr nq)).run (cs, rs) = _
    rcases nq with _ | _ | c | o
    · rcases cs with _ | _ | _ <;> rfl
    · rcases cs with _ | _ | _ <;> rfl
    · by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
        rcases rs with _ | _ | _ <;> rcases cs with _ | ⟨c', _⟩ | ⟨c', _⟩ <;>
        simp only [crsCommitHybridAt, StateT.run, hybridProg, hybridCall, hybridStep, openCheckNow,
          rawKind, rawCommit, netPure, FixedCRSFlat.ofState, h0, h1, beq_eq_decide, decide_true,
          decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
          Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.false_eq_true,
          decide_eq_true_eq, ↓reduceIte, Fin.reduceEq, map_pure, ProbOracleComp.sample_pure] <;>
        split_ifs <;> simp only [map_pure]
    · by_cases h1 : (1 : Fin 2) ∈ C <;> rcases rs with _ | c' | _ <;>
        by_cases h0 : (0 : Fin 2) ∈ C <;> rcases cs with _ | _ | ⟨_, o'⟩ <;>
        simp only [crsCommitHybridAt, StateT.run, hybridProg, hybridCall, hybridStep, openCheckNow,
          rawKind, rawOpen, netPure, netOpenOut, FixedCRSFlat.ofState, h0, h1, beq_eq_decide,
          decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
          Bool.true_and, Bool.false_and, Bool.or_false, Bool.true_or, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, map_pure, map_bind,
          ProbOracleComp.sample_pure]
      on_goal 4 => by_cases ho' : o = o' <;> simp only [ho', decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, map_pure, map_bind, ProbOracleComp.sample_pure]
      all_goals
        refine congrArg (Bind.bind _) (funext fun crs? => ?_)
        cases crs? with
        | none => rfl
        | some crs =>
          simp only [Option.isSome_some, Option.getD_some, Bool.true_and]
          split_ifs <;> rfl

private abbrev PartyTag : Type :=
  (Finset (Fin 2) × (Fin 2 × CommitmentInput)) × Bool × Bool × Bool × Bool × Bool

private abbrev encPartyTag : PartyTag ↪ List Bool :=
  encProd (encProd (encFinite (Finset (Fin 2))) fcomPartyPort.query)
    (encProd encBool (encProd encBool (encProd encBool (encProd encBool encBool))))

private def partyTag (u : HybInput) : PartyTag :=
  ((u.param.corrupted, fcomPartyPort.queryDecoder.decode u.req),
    u.flat.sent, u.flat.opened, u.flat.got, u.flat.done, u.flat.bit)

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

private theorem isOraclePPTOn_party (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn (Operation := Unit) encHybInput (encProd encBits encBits) fun u =>
      ProbOracleComp.lowerWith (WordInterface.net crsPort) u.param.replyBound
        (hybridProg F (d u.param.secParam) u.param.secParam u.param.corrupted
          (.inl (fcomPartyPort.queryDecoder.decode u.req)) u.flat) := by
  have := finite_commitmentInput
  have hqd := fcomPartyPort.queryDecoder.computableInPolyTime
  have ht : ComputableInPolyTime partyTag encHybInput encPartyTag := by
    realize_ppt [partyTag, encPartyTag]
  have hfin {β : Type} {e : β ↪ List Bool} (f : PartyTag → β) :=
    (ComputableInPolyTime.of_finite (encIn := encPartyTag) (encOut := e) f).comp ht
  have hcN := hfin (e := encBool) fun ((C, iq), s, _) => commitNow C iq s
  have hoN := hfin (e := encBool) fun ((C, iq), s, o, _) => openNow C iq s o
  have hrep := hfin (e := encBits) fun ((C, iq), _, _, g, dn, b) => partyReplyWord C iq g dn b
  have hcb := hfin (e := encBool) fun ((_, iq), _) => commitBit iq.2
  dsimp only [Function.comp_def, partyTag] at hcN hoN hrep hcb
  have hyes : IsOraclePPTOn (Operation := Unit) encHybInput (encProd encBits encBits) fun u =>
      ProbOracleComp.lowerWith (WordInterface.net crsPort) u.param.replyBound
        (queryNet (0, ()) >>= fun crs? => ProbOracleComp.sample (partyCommitComp F
          (d u.param.secParam) u.param.secParam
          (commitBit (fcomPartyPort.queryDecoder.decode u.req).2) u.flat crs?)) :=
    crsPort.lowerWith_bind (crsPort.isOraclePPTOn_netCall (.const (0, ())) (by realize_ppt))
      (crsPort.lowerWith_sample (show IsPPTOn (encProd encHybInput (encSilentOption encCRSTriple))
        (encProd encBits encBits) _ by realize_ppt [partyCommitComp, partyCommit]))
  have hno := crsPort.lowerWith_pure (lim := fun u : HybInput => u.param.replyBound)
    (show ComputableInPolyTime (fun u : HybInput =>
      partyPure u.param.corrupted (fcomPartyPort.queryDecoder.decode u.req) u.flat)
      encHybInput (encProd encBits encBits) by realize_ppt [partyPure])
  refine (IsOraclePPTOn.cond hcN hyes hno).of_eq fun u => ?_
  dsimp only [hybridProg, hybridCall, hybridStep]
  cases commitNow u.param.corrupted (fcomPartyPort.queryDecoder.decode u.req) u.flat.sent <;> rfl

private theorem isOraclePPTOn_net (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn (Operation := Unit) encHybInput (encProd encBits encBits) fun u =>
      ProbOracleComp.lowerWith (WordInterface.net crsPort) u.param.replyBound
        (hybridProg F (d u.param.secParam) u.param.secParam u.param.corrupted
          (.inr (crsCommitRawNetPort.queryDecoder.decode u.req)) u.flat) := by
  have hqd := crsCommitRawNetPort.queryDecoder.computableInPolyTime
  have hk : ComputableInPolyTime rawKind crsCommitRawNetPort.query (encFinite (Fin 4)) :=
    computableInPolyTime_crsCommitRawNetPort_query_elim 0 1 (.const 2) (.const 3)
  have hc : ComputableInPolyTime rawCommit crsCommitRawNetPort.query encCRSCommitMsg :=
    computableInPolyTime_crsCommitRawNetPort_query_elim (β := CRSCommitMsg) ⟨[], []⟩ ⟨[], []⟩ .id'
      (.const (⟨[], []⟩ : CRSCommitMsg))
  have ho : ComputableInPolyTime rawOpen crsCommitRawNetPort.query encCRSOpenMsg :=
    computableInPolyTime_crsCommitRawNetPort_query_elim (β := CRSOpenMsg) ⟨false, 0⟩ ⟨false, 0⟩
      (.const (⟨false, 0⟩ : CRSOpenMsg)) .id'
  have hcond : ComputableInPolyTime (fun u : HybInput =>
      let nq := crsCommitRawNetPort.queryDecoder.decode u.req
      openCheckNow u.param.corrupted (rawKind nq) (rawOpen nq) u.flat) encHybInput encBool := by
    realize_ppt [openCheckNow]
  have hyes : IsOraclePPTOn (Operation := Unit) encHybInput (encProd encBits encBits) fun u =>
      ProbOracleComp.lowerWith (WordInterface.net crsPort) u.param.replyBound
        (queryNet (1, ()) >>= fun crs? => pure (netOpenOut F (d u.param.secParam)
          (rawOpen (crsCommitRawNetPort.queryDecoder.decode u.req)) u.flat crs?)) :=
    crsPort.lowerWith_bind (crsPort.isOraclePPTOn_netCall (.const (1, ())) (by realize_ppt))
      (crsPort.lowerWith_pure (show ComputableInPolyTime _
        (encProd encHybInput (encSilentOption encCRSTriple)) (encProd encBits encBits) by
          realize_ppt [netOpenOut]))
  have hno := crsPort.lowerWith_pure (lim := fun u : HybInput => u.param.replyBound)
    (show ComputableInPolyTime (fun u : HybInput =>
      let nq := crsCommitRawNetPort.queryDecoder.decode u.req
      netPure u.param.corrupted (rawKind nq) (rawCommit nq) u.flat)
      encHybInput (encProd encBits encBits) by realize_ppt [netPure])
  refine (IsOraclePPTOn.cond hcond hyes hno).of_eq fun u => ?_
  dsimp only [hybridProg, hybridCall, hybridStep]
  cases openCheckNow u.param.corrupted (rawKind (crsCommitRawNetPort.queryDecoder.decode u.req))
    (rawOpen (crsCommitRawNetPort.queryDecoder.decode u.req)) u.flat <;> rfl

private theorem crsCommitHybrid_handle_isOraclePPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn encHCall (encProd encBits encBits) fun x =>
      wordHandle (crsCommitHybrid F d) (WordInterface.net crsPort) hybridI
        (fun _ _ => hybridCodec) x.1 x.2.1 x.2.2 := by
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite hybridI.Channel)
    (tag := fun x : HCall => (x.2.1).1)
    (branch := fun ch x => wordHandle (crsCommitHybrid F d) (WordInterface.net crsPort) hybridI
      (fun _ _ => hybridCodec) x.1 (ch, (x.2.1).2) x.2.2)
    (by realize_ppt [encHCall, encHandlerCall]) fun ch => ?_
  have heq (x : HCall) :
      ProbOracleComp.lowerWith (WordInterface.net crsPort) x.1.replyBound
        (hybridProg F (d x.1.secParam) x.1.secParam x.1.corrupted
          (hybridI.decodeQuery ch (x.2.1).2) (FixedCRSFlat.ofState (hybridCodec.decode x.2.2))) =
        wordHandle (crsCommitHybrid F d) (WordInterface.net crsPort) hybridI
          (fun _ _ => hybridCodec) x.1 (ch, (x.2.1).2) x.2.2 :=
    (congrArg (ProbOracleComp.lowerWith (WordInterface.net crsPort) x.1.replyBound)
      (map_crsCommitHybrid_handle F (d x.1.secParam) x.1.secParam x.1.corrupted _ _)).symm.trans
      (ProbOracleComp.lowerWith_map _ _ _ _)
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact ((isOraclePPTOn_party F hd).preprocess computable_toHybInput).of_eq heq
  · exact ((isOraclePPTOn_net F hd).preprocess computable_toHybInput).of_eq heq

private theorem exists_dualModeCommit_bound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ∃ K : ℕ → ℕ,
      PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => K p.secParam) ∧
      ∀ κ crs b r, (encCRSCommitMsg (dualModeCommit F (d κ)
        (clampCRS (F.elemLenBound (d κ)) crs) b (r % F.order (d κ)))).length ≤ K κ := by
  have hdm : ComputableInPolyTime
      (fun t : (F.Desc × CRSTriple) × (Bool × ℕ) => dualModeCommit F t.1.1 t.1.2 t.2.1 t.2.2)
      (encProd (encProd F.encDesc encCRSTriple) (encProd encBool encNat)) encCRSCommitMsg := by
    realize_ppt
  obtain ⟨c, e, hce⟩ := hdm.polyBounded_length.exists_le
  let base (κ : ℕ) := 4 * (F.encDesc (d κ)).length + 10 * F.elemLenBound (d κ) +
    (encNat (F.order (d κ))).length + 12
  have hκ : ComputableInPolyTime (PPTParam.secParam (n := 2)) (encPPTParam 2) encUnary := by
    realize_ppt
  have hbase : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => base p.secParam) :=
    (((PolyBounded.const 4).mul (hd.comp hκ).polyBounded_length).add
      ((PolyBounded.const 10).mul (polyBounded_elemLenBound F hd))).add
      (polyBounded_length_order F hd) |>.add (.const 12)
  refine ⟨fun κ => c * base κ ^ e, (PolyBounded.const c).mul (hbase.pow e), fun κ crs b r =>
    (hce ((d κ, clampCRS _ crs), (b, r % F.order (d κ)))).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ e))⟩
  obtain ⟨hh, hu, hv⟩ := length_clampCRS_le (F.elemLenBound (d κ)) crs
  have hr := length_encNat_mono (Nat.mod_lt r (F.prime_order (d κ)).pos).le
  enc_len [base, length_encCRSTriple]

private theorem crsCommitHybrid_preserve (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {K : ℕ → ℕ} (hKle : ∀ κ crs b r, (encCRSCommitMsg (dualModeCommit F (d κ)
      (clampCRS (F.elemLenBound (d κ)) crs) b (r % F.order (d κ)))).length ≤ K κ)
    (p : PPTParam 2) (ch : hybridI.Channel) (w : List Bool) (st : HybridState)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (crsCommitHybrid F d) (WordInterface.net crsPort)
      hybridI (fun _ _ => hybridCodec) p (ch, w) (hybridCodec.enc st))) :
    res.2.length ≤ (hybridCodec.enc st).length +
      (2 * K p.secParam + 2 * (encNat (F.order (d p.secParam))).length + 2 * w.length + 10) := by
  let q := hybridI.decodeQuery ch w
  have h1 : res ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net crsPort)
      p.replyBound ((fun y => (hybridI.reply q y.1, hybridCodec.enc y.2)) <$>
        ((crsCommitHybridAt F (d p.secParam) p.secParam p.corrupted).handle q).run
          (hybridCodec.decode (hybridCodec.enc st)))) :=
    (ProbOracleComp.lowerWith_map _ _ _ _).symm ▸ hres
  rw [hybridCodec.decode_enc, map_crsCommitHybrid_handle] at h1
  have h2 := ProbOracleComp.support_lowerWith_subset _ _ _ h1
  have ⟨crs?, hs⟩ : ∃ crs?, res ∈ (hybridStep F (d p.secParam) p.secParam p.corrupted q
      (FixedCRSFlat.ofState st) crs?).eval.support := by
    dsimp only [hybridProg] at h2
    split at h2
    · exact ⟨none, by simpa only [ProbOracleComp.support_sample] using h2⟩
    · obtain ⟨crs?, -, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp h2
      exact ⟨crs?, by simpa only [ProbOracleComp.support_sample] using h3⟩
  change res.2.length ≤ (encFixedCRSFlat (FixedCRSFlat.ofState st)).length + _
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · dsimp only [q, hybridI, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      hybridStep, partyCommitComp] at hs
    split_ifs at hs
    · supp_cases hs with ⟨r, -, rfl⟩
      have := hKle p.secParam (crs?.getD ⟨[], [], []⟩)
        (commitBit (fcomPartyPort.queryDecoder.decode w).2) r
      have := length_encNat_mono (Nat.mod_lt r (F.prime_order (d p.secParam)).pos).le
      simp only [partyCommit, length_encFixedCRSFlat, length_encCRSOpenMsg]
      omega
    · supp_cases hs
      exact Nat.le_add_right _ _
    · supp_cases hs
      simp only [partyPure, length_encFixedCRSFlat]
      omega
  · dsimp only [q, hybridI, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      hybridStep] at hs
    split_ifs at hs <;> supp_cases hs
    · dsimp only [netOpenOut]
      split_ifs <;>
        simp only [length_encFixedCRSFlat, length_encCRSCommitMsg, List.length_nil] <;> omega
    · dsimp only [netPure]
      split_ifs
      · have hc : (encCRSCommitMsg (rawCommit (crsCommitRawNetPort.queryDecoder.decode w))).length ≤
            w.length + 2 := by
          rcases hnq : crsCommitRawNetPort.queryDecoder.decode w with _ | _ | c | _
          case deliverCommit =>
            exact length_deliverCommit_le_of_decode_crsCommitRealNetPort (true :: false :: w) c
              (congrArg (fun x => Sum.inr (Sum.inl x)) hnq)
          all_goals
            simp only [rawCommit, length_encCRSCommitMsg, List.length_nil]
            omega
        simp only [length_encFixedCRSFlat]
        omega
      · exact Nat.le_add_right _ _

/-- Strict-PPT certificate for `crsCommitHybrid F d` whose additive state growth is independent of
`PPTParam.replyBound`. -/
private def crsCommitHybridCert (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {K : ℕ → ℕ}
    (hK : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => K p.secParam))
    (hKle : ∀ κ crs b r, (encCRSCommitMsg (dualModeCommit F (d κ)
      (clampCRS (F.elemLenBound (d κ)) crs) b (r % F.order (d κ)))).length ≤ K κ) :
    PPTCertificate (crsCommitHybrid F d) (WordInterface.net crsPort) hybridI where
  codec _ _ := hybridCodec
  init := (ComputableInPolyTime.const (hybridCodec.enc (.idle, .waiting))).isPPTOn
  handle := crsCommitHybrid_handle_isOraclePPTOn F hd
  normalize := (computable_decodeFlat.comp (.snd (encPPTParam 2) encBits)).encoding_comp
  growth p w := 2 * K p.secParam + 2 * (encNat (F.order (d p.secParam))).length + 2 * w.length + 10
  growth_poly :=
    let hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
    let hsnd := (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length
    ((((PolyBounded.const 2).mul (hK.comp hfst)).add
      ((PolyBounded.const 2).mul ((polyBounded_length_order F hd).comp hfst))).add
      ((PolyBounded.const 2).mul hsnd)).add (.const 10)
  preserve p req st res hres := crsCommitHybrid_preserve F d hKle p req.1 req.2 st res hres

/-- `crsCommitHybrid F d` is uniform strict PPT when the group descriptions `d κ` are computable in
polynomial time from the unary security parameter (`#10521`, `#8377`; not ITM UC [Canetti2020]). -/
theorem crsCommitHybrid_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (crsCommitHybrid F d).IsPPT fcomPartyPort crsCommitRawNetPort
      (crsPartyPort 2 crsTripleDecoder) :=
  let ⟨_, hK, hKle⟩ := exists_dualModeCommit_bound F hd
  ⟨crsCommitHybridCert F hd hK hKle⟩

end

/-- Library definition (no cited definition): unrouted network word port of `crsCommitProtocol`,
pairing the commitment channel `crsCommitRawNetPort` with the routed `fcrs` port.
`crsCommitRealNetPort` is definitionally `WordPort.sum fcomPartyPort crsCommitProtocolNetPort`. -/
@[expose] def crsCommitProtocolNetPort : WordPort CRSCommitFullNetQ CRSCommitFullNetR :=
  WordPort.sum crsCommitRawNetPort
    (WordPort.sum (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder))

private theorem isCostBounded_crsCommitHybrid (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × CommitmentInput) ⊕ CRSCommitNetQ)
    (st : HybridState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q => (crsPort.query q).length + 1)
      (((crsCommitHybrid F d κ C).handle q).run st) 6 := by
  refine (OracleComp.isCostBounded_map_iff
    (fun y => (hybridI.reply q y.1, hybridCodec.enc y.2)) _ _).mp ?_
  change OracleComp.IsCostBounded _
    ((fun y => (hybridI.reply q y.1, hybridCodec.enc y.2)) <$>
      ((crsCommitHybridAt F (d κ) κ C).handle q).run st) 6
  rw [map_crsCommitHybrid_handle]
  dsimp only [hybridProg]
  cases hybridCall C q (FixedCRSFlat.ofState st) with
  | none => exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le 6)
  | some i =>
    refine ((ProbOracleComp.isCostBounded_query (fun q => (crsPort.query q).length + 1)
      (i, ())).bind fun _ => ProbOracleComp.isCostBounded_sample _ _).mono ?_
    fin_cases i <;> decide

/-- `crsCommitProtocol F d` is uniform strict PPT when the group descriptions `d κ` are computable
in polynomial time from the unary security parameter (`#10521`, `#8377`; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem crsCommitProtocol_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (crsCommitProtocol F d).IsPPT fcomPartyPort crsCommitProtocolNetPort := by
  obtain ⟨_, hK, hKle⟩ := exists_dualModeCommit_bound F hd
  have hsample : IsPPTOn encUnary encCRSTriple (crsSample F d) := by
    unfold crsSample
    realize_ppt
  have hfcrs : Protocol.IsPPT
      (fun κ C => corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)) crsPort crsNet :=
    (fcrs_isPPT crsTripleDecoder hsample).toProtocol.corruptRouter
      (WordPort.computable_partyIndex (crsIOPort crsTripleDecoder))
  refine ((crsCommitHybridCert F hd hK hKle).hybridWrap (nq := crsNet)).isPPT_comp_of_steady_cost
    hfcrs (fun _ _ _ => le_rfl) (fun _ _ => 6) (.const 6) fun p req st => ?_
  let outerI := WordInterface.protocol fcomPartyPort (WordPort.sum crsCommitRawNetPort crsNet)
  rcases outerI.decodeQuery req.1 req.2 with iq | nq | sq
  · exact isCostBounded_liftParty _
      (isCostBounded_crsCommitHybrid F d p.secParam p.corrupted (.inl iq) st)
  · refine (hybridWrap_handle_inr_inl (NQ := RoutedNetQ 2 Unit Unit)
      (NR := RoutedNetR CRSTriple CRSTriple)
      (crsCommitHybrid F d p.secParam p.corrupted) nq st).symm ▸ ?_
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_liftParty _
      (isCostBounded_crsCommitHybrid F d p.secParam p.corrupted (.inr nq) st))
  · refine ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol crsPort crsNet).requestCost) (Sum.inr (.inr sq))).bind
        fun r => OracleComp.IsCostBounded.pure (Sum.inr r, st) 0).mono ?_
    match sq with
    | .inl (i, ()) => fin_cases i <;> decide
    | .inr () => decide

/-! ### Reachable real-side reply cap -/

/-- The statically routed real protocol `crsCommitProtocol F d` answers every absorbed environment
within a polynomial-time computable reply cap `6 * (c * (κ + 1) ^ k) + 9` whenever
`fun κ => F.elemLenBound (d κ)` is polynomially bounded (no computability of `d` is needed), for
every adversary, environment, and corruption set, with no efficiency, request-cost, or DDH
hypothesis on them (`#10521`). On reachable states the stored CRS has the canonical form
`crsOfExponents` and any committer message satisfies `CRSCommitmentInternal.fixedCRSInv`, so every
reply fits in `5 * F.elemLenBound (d κ) + (encNat (F.order (d κ))).length + 8 ≤
6 * F.elemLenBound (d κ) + 9` bits. -/
theorem protocolCap_crsCommitProtocol (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    Computational.ProtocolCap fcomPartyPort crsCommitProtocolNetPort (crsCommitProtocol F d)
      A C Z := by
  obtain ⟨c, k, hck⟩ := Cslib.polynomiallyBounded_iff_le.mp hB
  refine ⟨fun e => 6 * (c * (e.secParam + 1) ^ k) + 9, by realize_ppt,
    fun e _ oracle sO s0 hs0 => ?_⟩
  have hBe := hck e.secParam
  have hord := length_encNat_order_le_elemLenBound F (d e.secParam)
  have hcap : 5 * F.elemLenBound (d e.secParam) + (encNat (F.order (d e.secParam))).length + 8 ≤
      6 * (c * (e.secParam + 1) ^ k) + 9 := by omega
  supp_cases hs0 [corruptRouter, crsCommitProtocol, compose, Machine.comp, hybridWrap,
    crsCommitHybrid, crsCommitHybridAt, fcrs, IdealFunctionality.toProtocol] with ⟨crs₀, hcrs₀, rfl⟩
  obtain ⟨x, s, t, rfl⟩ := mem_support_crsSample hcrs₀
  set crs₀ := crsOfExponents F (d e.secParam) x s t
  have hclamp := clampCRS_crsOfExponents F (d e.secParam) x s t
  have hcrsFit := hclamp ▸ length_clampCRS_le (F.elemLenBound (d e.secParam)) crs₀
  have hm {α} {p₁ p₂ : PMF α} {a} (h : p₁ = p₂) (ha : a ∈ p₁.support) : a ∈ p₂.support := h ▸ ha
  let H := crsCommitHybrid F d
  let S := crsSample F d
  refine RepliesFitOn.of_inv (corruptRouter C (compose H (fcrs 2 S).toProtocol e.secParam C))
    _ _ _ _ (fixedCRSInv F (d e.secParam) crs₀)
    (fun q (s : HybridState × CRSTriple) y hs hy => ?_) oracle _
    ((CommitterState.idle, CRSReceiverState.waiting), crs₀) ⟨rfl, trivial⟩ sO
  rcases s with ⟨st, _⟩
  rcases hs with ⟨rfl, hst⟩
  obtain ⟨_, _, _, _, hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
  rw [← ProbOracleComp.runWith_eq_run_interpret, runWith_lowerWith_empty] at hmem
  supp_cases hmem with ⟨y, hclose, rfl, -⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq | cq
  · refine ⟨(length_fcomPartyPort_reply_le y.1).trans
      ((by decide : 3 ≤ 9).trans (Nat.le_add_left 9 _)), ?_⟩
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hclose
      have h1 := hm (Machine.closeEval_pure ((none : Option CommitmentOutput), (st, crs₀))) hclose
      supp_cases h1
      exact ⟨rfl, hst⟩
    · have h1 := hm (closeEval_corruptRouter_compose_fcrs_inl_of_notMem H S e.secParam hi inp st
        crs₀) hclose
      supp_cases h1 with ⟨⟨⟨r, st'⟩, crs'⟩, hr, rfl⟩
      exact (fixedCRS_step_party_notMem F d e.secParam C x s t hi inp st ⟨rfl, hst⟩).1 r st' crs' hr
  · have h1 := hm (closeEval_corruptRouter_compose_routed_party H (fcrs 2 S).toProtocol e.secParam C
      i inp st crs₀ fun hi => by
        simp only [H, crsCommitHybrid, crsCommitHybridAt, hi, ↓reduceIte, StateT.run]) hclose
    supp_cases h1
    exact ⟨le_trans (length_crsCommitRealNetPort_reply_le trivial) hcap, rfl, hst⟩
  · have h1 := hm (closeEval_corruptRouter_compose_fcrs_net H S e.secParam C nq st crs₀) hclose
    supp_cases h1 with ⟨⟨⟨r, st'⟩, crs'⟩, hr, rfl⟩
    obtain ⟨hinv, hmap⟩ := fixedCRS_step_channel F d e.secParam C crs₀ hclamp nq st ⟨rfl, hst⟩
    have hfix := hm hmap ((PMF.mem_support_map_iff _ _ _).mpr ⟨((r, st'), crs'), hr, rfl⟩)
    rw [closeEval_fixedCRSMachine_eq_stepWithPMF] at hfix
    have hflat := hm (map_fixedCRSStep F (d e.secParam) crs₀ C _ (.inr (.inr (.inl nq))) st)
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨(.inr (.inl r), st'), hfix, rfl⟩)
    supp_cases hflat with ⟨ρ, -, heq⟩
    exact ⟨(congrArg (fun p => p.1.length) heq).symm ▸
      (length_flatStep_fst_le F (d e.secParam) crs₀ C _ _ ρ.val).trans hcap, hinv r st' crs' hr⟩
  · have h1 := hm (closeEval_corruptRouter_compose_fcrs_sub H S e.secParam C cq st crs₀) hclose
    supp_cases h1
    refine ⟨le_trans (length_crsCommitRealNetPort_reply_le ?_) hcap, rfl, hst⟩
    rcases cq with ⟨i, ⟨⟩⟩ | ⟨⟩
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, CRSCommitReplyFits]
      exact hcrsFit
    · exact hcrsFit

/-! ### Profiles and execution caps -/

/-- Library definition (no cited definition): source profile for `crsCommitProtocol` over `control`
admitting every strict-PPT adversary and every environment whose total `WordInterface.requestCost`
is bounded by a polynomial-time computable unary function of `(1^κ, z)` across all reply sequences
(`#10521`). The tester is stated inline (definitionally equal to `HasPolyRequestCost`) to keep
`CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` a private import, and does not mention the
adversary, simulator, protocol, group family, setup, or corruption set. -/
@[expose] def crsCommitExecCutSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR where
  network := crsCommitRealNetPort
  adversary _ := True
  tester _ _ Z := ∃ B : ℕ × List Bool → ℕ,
    ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec fcomPartyPort control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut` ideal-world target
profile for `fcom` over `control` (`#10521`). Unlike `crsCommitTarget`, every admitted test must
satisfy `Computational.ExecCap` on the untruncated ideal execution. -/
@[expose] def crsCommitExecCutTarget {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.execCut fcomPartyPort fcomBackPort control fcom.toProtocol

/-- The dummy adversary is eligible under `crsCommitExecCutSource`. -/
theorem crsCommitExecCutSource_eligible_dummy :
    (crsCommitExecCutSource crsCommitRealNetPort).Eligible crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 crsCommitRealNetPort, trivial⟩

section Caps

variable {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
  {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
    AdvQ AdvR}
  (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}

/-- For every strict-PPT adversary `A`, every test of `crsCommitExecCutSource` is a test of
`crsCommitSource`: the polynomial request-cost bound on `Z` yields `Computational.AdversaryCap`. -/
theorem crsCommitSource_tests_of_execCutSource (hA : A.IsPPT crsCommitRealNetPort control)
    (hZ : (crsCommitExecCutSource control).Tests fcomPartyPort control A C Z) :
    (crsCommitSource control).Tests fcomPartyPort control A C Z :=
  ⟨hZ.1, trivial, (hA.liftAdversary (party := fcomPartyPort)).replyCapOn_of_cost C Z hZ.2⟩

/-- Real-side `Computational.ExecCap` for `crsCommitProtocol F d` reduces to
`Computational.AdversaryCap` alone whenever `fun κ => F.elemLenBound (d κ)` is polynomially bounded
(no computability of `d`), because `protocolCap_crsCommitProtocol` holds for every adversary,
environment, and corruption set (`#10521`). -/
theorem execCap_crsCommitProtocol_iff (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    Computational.ExecCap fcomPartyPort crsCommitProtocolNetPort control
        (crsCommitProtocol F d) A C Z ↔
      Computational.AdversaryCap fcomPartyPort crsCommitRealNetPort control A C Z :=
  ⟨And.left, fun h => ⟨h, protocolCap_crsCommitProtocol F hB A C Z⟩⟩

/-- Real-side `Computational.ExecCap` for every strict-PPT adversary and every environment with a
polynomial-time computable unary `WordInterface.requestCost` bound (definitionally equal to
`HasPolyRequestCost`), whenever `fun κ => F.elemLenBound (d κ)` is polynomially bounded, with no
computability of `d`, steadiness, adversary request-cost, environment strict-PPT, or DDH hypothesis
(`#10521`). -/
theorem execCap_crsCommitProtocol_of_cost (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (hA : A.IsPPT crsCommitRealNetPort control)
    (hZ : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec fcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap fcomPartyPort crsCommitProtocolNetPort control
      (crsCommitProtocol F d) A C Z :=
  (execCap_crsCommitProtocol_iff control C F hB).mpr
    ((hA.liftAdversary (party := fcomPartyPort)).replyCapOn_of_cost C Z hZ)

/-- Ideal-side `Computational.ExecCap` for `fcom` with `crsCommitSim F d`, whenever
`fun κ => F.elemLenBound (d κ)` is polynomially bounded (no computability of `d`), for every
corruption set and every (possibly unbounded) environment, without DDH (`#10521`). -/
theorem execCap_fcom_crsCommitSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :
    Computational.ExecCap fcomPartyPort fcomBackPort crsCommitRealNetPort fcom.toProtocol
      (crsCommitSim F d) C Z :=
  ⟨Computational.ReplyCap.of_global Z C (crsCommitSim_isReplyBounded F hB).liftRight,
    protocolCap_fcom _ C Z⟩

/-- Ideal-side `Computational.ExecCap` for `fcom` with `compSim (crsCommitSim F d) A`, from
`Computational.AdversaryCap` of `A` in the real execution whenever `fun κ => F.elemLenBound (d κ)`
is polynomially bounded (no computability of `d`), with no efficiency or cost hypothesis on `A` or
`Z` and without DDH (`#10521`). -/
theorem execCap_fcom_compSim_crsCommitSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : Cslib.PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (hcap : Computational.AdversaryCap fcomPartyPort crsCommitRealNetPort control A C Z) :
    Computational.ExecCap fcomPartyPort fcomBackPort control fcom.toProtocol
      (compSim (crsCommitSim F d) A) C Z :=
  ⟨Computational.adversaryCap_compSim (crsCommitSim_isReplyBounded F hB) hcap,
    protocolCap_fcom _ C Z⟩

end Caps

/-! ### Execution-capped emulation under DDH -/

/-- Under DDH, `crsCommitSim F d` simulates `dummyAdversary` from `crsCommitSource` into
`crsCommitExecCutTarget`, covering every strict-PPT environment (via `crsCommitSource_tests_dummy`)
and every static corruption set (`#10521`, `#8377`; model boundary as in the module docstring, not
ITM UC [Canetti2020]). -/
theorem crsCommit_execCut_dummy_witness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness fcomPartyPort crsCommitRealNetPort
      (crsCommitSource crsCommitRealNetPort) (crsCommitExecCutTarget crsCommitRealNetPort)
      (crsCommitProtocol F d) fcom.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) (crsCommitSim F d) :=
  (crsCommitDummyWitness_of_ddh F hd hddh).mono id (fun _ _ hZ => hZ)
    fun C Z hZ _ => ⟨hZ.1, execCap_fcom_crsCommitSim C F
      (polynomiallyBounded_elemLenBound F hd) Z⟩

/-- Under DDH, `compSim (crsCommitSim F d) A` simulates every strict-PPT adversary `A` from
`crsCommitSource` into `crsCommitExecCutTarget`, for every static corruption set and every control
port (`#10521`, `#8377`, `#5293`; model boundary as in the module docstring, not ITM UC
[Canetti2020]). -/
theorem crsCommit_execCut_witness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT crsCommitRealNetPort control) :
    Computational.Witness fcomPartyPort control
      (crsCommitSource control) (crsCommitExecCutTarget control)
      (crsCommitProtocol F d) fcom.toProtocol A (compSim (crsCommitSim F d) A) :=
  (crsCommitWitness_of_ddh F hd control hddh A ⟨hA, trivial⟩).mono id (fun _ _ hZ => hZ)
    fun C _ hZ _ => ⟨hZ.1, execCap_fcom_compSim_crsCommitSim control C F
      (polynomiallyBounded_elemLenBound F hd) hZ.2.2⟩

/-- Under DDH, `crsCommitProtocol F d` emulates `fcom` from the adversary-independent
request-cost-bounded source `crsCommitExecCutSource` into `crsCommitExecCutTarget`, for every
control port, every strict-PPT adversary, and every static corruption set (`#10521`, `#8377`,
`#5293`; model boundary as in the module docstring, not ITM UC [Canetti2020]). -/
theorem crsCommit_emulatesOn_execCut_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control
      (crsCommitExecCutSource control) (crsCommitExecCutTarget control)
      (crsCommitProtocol F d) fcom.toProtocol :=
  fun _ hA => ⟨_, (crsCommit_execCut_witness_of_ddh F hd hddh control hA.1).mono id
    (fun C _ hZ => crsCommitSource_tests_of_execCutSource control C hA.1 hZ) fun _ _ _ hZ => hZ⟩

/-- Under DDH, `crsCommitProtocol F d` and `fcom` satisfy `Computational.BoundedEmulation` for every
control port: both protocols are uniform strict PPT, and emulation holds between the matched
`Computational.Profile.execCut` profiles for every strict-PPT adversary and every static corruption
set (`#10521`, `#8377`, `#5293`; model boundary as in the module docstring, not ITM UC
[Canetti2020]). -/
theorem boundedEmulation_crsCommitProtocol_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.BoundedEmulation fcomPartyPort control crsCommitProtocolNetPort fcomBackPort
      (crsCommitProtocol F d) fcom.toProtocol where
  routing := WordPort.computable_partyIndex (valComInputPort Decoder.bool)
  real := crsCommitProtocol_isPPT F hd
  ideal := fcom_isPPT.toProtocol
  emulates _ hA := ⟨_, (crsCommit_execCut_witness_of_ddh F hd hddh control hA.1).mono id
    (fun _ _ hZ => ⟨hZ.1, trivial, hZ.2.1⟩) fun _ _ _ hZ => hZ⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

section Laws

variable {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
  {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
    AdvQ AdvR}
  (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}

/-- The output law of the untruncated real execution of `crsCommitProtocol F d` is realized by one
uniform strict-PPT machine in `(1^κ, z)`, for every strict-PPT adversary and every test of
`crsCommitSource`, without DDH (`#10521`). -/
theorem isPPT_real_exec_crsCommit_execCut (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (hA : A.IsPPT crsCommitRealNetPort control)
    (hZ : (crsCommitSource control).Tests fcomPartyPort control A C Z) :
    IsPPT encBool (exec (crsCommitProtocol F d) A C Z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (valComInputPort Decoder.bool))
    (crsCommitProtocol_isPPT F hd) hA hZ.1 C hZ.2.2
    (protocolCap_crsCommitProtocol F (polynomiallyBounded_elemLenBound F hd) A C Z)

/-- The output law of the untruncated ideal execution of `fcom` with `compSim (crsCommitSim F d) A`
is realized by one uniform strict-PPT machine in `(1^κ, z)`, for every strict-PPT adversary and
every test of `crsCommitSource`, without DDH (`#10521`). -/
theorem isPPT_ideal_exec_crsCommit_execCut (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (hA : A.IsPPT crsCommitRealNetPort control)
    (hZ : (crsCommitSource control).Tests fcomPartyPort control A C Z) :
    IsPPT encBool (exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z) :=
  have hcap := execCap_fcom_compSim_crsCommitSim control C F
    (polynomiallyBounded_elemLenBound F hd) hZ.2.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (valComInputPort Decoder.bool))
    fcom_isPPT.toProtocol (isPPT_compSim_crsCommitSim F hd control hA) hZ.1 C hcap.1 hcap.2

end Laws

/-! ### Concrete execution-capped error bounds -/

section Concrete

open scoped NNReal

variable {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) {Res : Type*}
  (within : ℕ → Res → Finset (Fin 2) →
    Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR → Computational.Sampler → Prop)

/-- Concrete reduction step toward DDH security (not a runtime-indexed security theorem: it assumes
a bound on the DDH advantage of the designated distinguisher `fixedCRSRun`, certified uniform strict
PPT separately by `isPPT_fixedCRSRun`, without deriving a concrete running-time bound for it): if
every admitted test at resource `r` with an honest committer (`0 ∉ C`) gives
`fixedCRSRun F C (absorbAdversary C A Z) draw` DDH advantage at most `εDDH κ r`, then
`compSim (crsCommitSim F d) A` simulates `A` into `crsCommitExecCutTarget` with error
`max (q⁻¹ + 1 / 2 ^ κ) (εDDH κ r + 7 / 2 ^ κ)`, where `q = F.order (d κ)` (`#10521`, `#8377`; not
ITM UC [Canetti2020]). -/
theorem crsCommit_execCut_concreteWitness_of_ddhAdvantage_le (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT crsCommitRealNetPort control) (εDDH : ℕ → Res → ℝ≥0)
    (hddh : ∀ κ r C Z draw, (0 : Fin 2) ∉ C →
      (crsCommitSource control).Tests fcomPartyPort control A C Z → within κ r C Z draw →
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (fixedCRSRun F C (absorbAdversary C A Z) draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (fixedCRSRun F C (absorbAdversary C A Z) draw) κ) ≤ εDDH κ r) :
    Computational.ConcreteWitness
      { adversary := (crsCommitSource control).Eligible control
        tester := fun κ r A C Z draw =>
          (crsCommitSource control).Tests fcomPartyPort control A C Z ∧ within κ r C Z draw }
      { adversary := (crsCommitExecCutTarget control).Eligible control
        tester := fun κ r S C Z draw =>
          (crsCommitExecCutTarget control).Tests fcomPartyPort control S C Z ∧
            within κ r C Z draw }
      (crsCommitProtocol F d) fcom.toProtocol A (compSim (crsCommitSim F d) A) (fun _ r => r)
      (fun κ r => max ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / 2 ^ κ) (εDDH κ r + 7 / 2 ^ κ)) := by
  have child : Computational.ConcreteWitness (Res₁ := Res) (Res₂ := Res)
      { adversary := fun _ => True
        tester := fun κ r _ C Z draw => (0 : Fin 2) ∉ C →
          Game.advantage
            (F.ddhRealGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ)
            (F.ddhRandomGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ) ≤ εDDH κ r }
      { adversary := fun _ => True, tester := fun _ _ _ _ _ _ => True }
      (crsCommitProtocol F d) fcom.toProtocol (dummyAdversary 2 _ _) (crsCommitSim F d)
      (fun _ r => r)
      (fun κ r => max ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / 2 ^ κ) (εDDH κ r + 7 / 2 ^ κ)) := by
    refine ⟨trivial, fun _ _ _ _ _ _ => trivial, fun κ r C Z draw h => ?_⟩
    refine (advantage_crsCommit_dummy_le F d C Z draw κ).trans ?_
    split_ifs with h0 h1
    · exact zero_le
    · exact le_max_left _ _
    · exact (add_le_add_left (h h0) _).trans (le_max_right _ _)
  exact child.of_dummy (fun _ r => r) (fun _ r => r)
    ⟨isPPT_compSim_crsCommitSim F hd control hA, trivial⟩
    (fun κ r C Z draw h h0 => hddh κ r C Z draw h0 h.1 h.2)
    fun _ _ C _ _ ⟨⟨hZ, _, hcap⟩, hw⟩ _ =>
      ⟨⟨hZ, execCap_fcom_compSim_crsCommitSim control C F
        (polynomiallyBounded_elemLenBound F hd) hcap⟩, hw⟩

/-- For a corrupt committer (`0 ∈ C`), unconditional concrete emulation into
`crsCommitExecCutTarget` with statistical error `q⁻¹ + 1 / 2 ^ κ`, where `q = F.order (d κ)`, and
no hardness assumption (`#10521`, `#8377`; when `1 ∈ C` as well,
`crsCommit_corrupt_indistinguishableWithin` gives exact error `0`; not ITM UC [Canetti2020]). -/
theorem crsCommit_execCut_concreteEmulates_corruptCommitter (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Computational.ConcreteEmulates
      { adversary := (crsCommitSource control).Eligible control
        tester := fun κ r A C Z draw => (0 : Fin 2) ∈ C ∧
          (crsCommitSource control).Tests fcomPartyPort control A C Z ∧ within κ r C Z draw }
      { adversary := (crsCommitExecCutTarget control).Eligible control
        tester := fun κ r S C Z draw =>
          (crsCommitExecCutTarget control).Tests fcomPartyPort control S C Z ∧
            within κ r C Z draw }
      (crsCommitProtocol F d) fcom.toProtocol (fun _ r => r)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / 2 ^ κ) := by
  intro A hA
  refine ⟨compSim (crsCommitSim F d) A, ⟨isPPT_compSim_crsCommitSim F hd control hA.1, trivial⟩,
    fun _ _ C _ _ ⟨_, ⟨hZ, _, hcap⟩, hw⟩ =>
      ⟨⟨hZ, execCap_fcom_compSim_crsCommitSim control C F
        (polynomiallyBounded_elemLenBound F hd) hcap⟩, hw⟩,
    fun κ _ C Z draw h => ?_⟩
  refine (crsCommit_corrupt_indistinguishableWithin d A h.1 (Res := Unit)
    (fun _ _ _ => True) κ () (Z, draw) trivial).trans ?_
  dsimp only
  split_ifs
  exacts [zero_le, le_rfl]

end Concrete

end Cslib.Crypto.Protocols.UC
