/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveComposition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingRealize
import CslibFrontier.Tactic.RealizePPT

/-!
# Replacing an adaptive secure channel under an erasing outer protocol

Original results in the library's single-session, pull-only snapshot model (#8377, #10559,
#10521). A caller `ρ` of `fsmtGroupAdaptive` can use the erasing `bhOTPChannel` instead. The
simulator runs the original adversary over `adaptiveHybridSim` with `bhOTPSim` underneath.

* We cannot use all-states `AdaptiveAdversary.CorruptSync`: on a repeated corruption the
  simulator may rely on its own record rather than querying the functionality. Instead,
  `eval_adaptiveExec_compose_sim_of_dummy_eq` transfers exact agreement of `bhMidPlainProtocol`
  with the ideal execution without call-bound hypotheses, hence the actual DDH distinguisher need
  not run status checks and no `IsBounded`/`IsQueryBounded` premise leaks onto the public theorems.
* The strict oracle-PPT proof translates the canonical adaptive word interface to the original
  `bhDummyInterface` (reusing `encBHView` and `bhViewDecoder` from `ErasingPPT`), including
  truncated or malformed replies. Only the empty initial corruption set needs a computational
  reduction; nonempty sets give exact agreement. No computability of the initial schedule is
  required.
* `Computational.Close` quantifies over uniform strict-PPT auxiliary samplers, not arbitrary
  advice. The inner simulator has a nine-call budget, hence the hybrid simulator has ten calls per
  activation. This is **not** strict-PPT certification of the channel or simulator (exact group
  sampling, #8377), nor a claim about ITM UC or non-erasing storage.

## Main results

* `Cslib.Crypto.Protocols.UC.close_composeAdaptive_bhOTPChannel_fsmt_of_ddh`: sampled closeness
  under DDH for strict-PPT outer adversaries and environments with a reachable adversary reply cap.
* `Cslib.Crypto.Protocols.UC.advantage_composeAdaptive_bhOTPChannel_fsmt_le_ddh`: pointwise
  zero-slack reduction with no call-bound or efficiency hypotheses.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

variable {In Out NetQ NetR View AdvQ AdvR : Type}
  {ρ : AdaptiveHybridProtocol 2 In Out NetQ NetR SmtInput (List Bool) View}
  {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
    (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView View BHView) AdvQ AdvR}
  {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR}

/-! ### Pointwise DDH reduction -/

/-- Original pointwise reduction in the snapshot model. Only stability of the caller's view on
corruption is needed here (automatic for erasing callers), with no call-bound or efficiency
hypotheses. -/
theorem advantage_composeAdaptive_bhOTPChannel_fsmt_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (hview : ρ.ViewStableOnCorrupt)
    {κ : ℕ} {z : List Bool} :
    let D := bhDDHDistinguisher F A.initial
      (absorbAdaptiveHybrid .adaptive A.initial ρ (absorbAdaptiveAdversary A Z)) z
    adaptiveAdvantage .adaptive (composeAdaptive ρ (bhOTPChannel F d))
        (composeAdaptive ρ (fsmtGroupAdaptive F d)) A
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSim F d A.initial)) A) Z κ z ≤
      Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) := by
  intro D
  rw [adaptiveAdvantage_compAdaptiveSim, adaptiveAdvantage,
    adaptiveExec_compose_dummy .adaptive A.initial ρ _ hview (.of_erasing rfl),
    eval_adaptiveExec_compose_sim_of_dummy_eq .adaptive A.initial
      (π := bhMidPlainProtocol F d) (φ := fsmtGroupAdaptive F d) hview (.of_erasing rfl)
      (.of_erasing rfl) (bhOTPSim F d A.initial) (absorbAdaptiveAdversary A Z) κ z
      fun E' => (eval_adaptiveExec_bhMidPlainProtocol_dummy_eq F d A.initial E' κ z).trans
        (eval_bhMidPlain_eq_fsmt_bhOTPSim F d A.initial κ (E' κ z))]
  exact advantage_bhOTPChannel_fsmt_le_ddh F d A.initial _ κ z

/-! ### Word-interface transport -/

noncomputable section

-- Only corruption requests change on the network channel: convert the finite party index.
private def bhRequest (w : List Bool) : List Bool :=
  if w.headD false && !w.tail.headD false then
    true :: false :: encFinEnum (Fin 2) ((Decoder.finite (Fin 2)).decode w.tail.tail) else w

-- Decode the possibly truncated status reply before converting the finite set.
private def bhStatus (w : List Bool) : List Bool :=
  encFinite (Finset (Fin 2)) (bhAdaptivePartyInterface.decodeReply .status w)

private def bhPortMap : WordInterface.PortMap (WordInterface.adaptiveExec smtParty
    (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder)) bhDummyInterface where
  queryMap := id
  replyBack _ := id
  channelMap := Sum.map (fun (b : Bool) => if b then .inr () else .inl ()) id
  wordMap := Sum.elim (fun _ => id) (fun _ => bhRequest)
  replyMap := Sum.elim (fun (b : Bool) w => if b then bhStatus w else w) (fun _ => id)
  channelMap_channel := by rintro ((_ | _) | _) <;> rfl
  wordMap_request := by
    rintro ((_ | _) | (_ | i | _)) <;> try rfl
    exact congrArg (fun j => true :: false :: encFinEnum (Fin 2) j)
      ((Decoder.finite (Fin 2)).decode_enc i)
  decodeReply_replyMap := by
    rintro ((_ | _) | _) w <;> try rfl
    · exact (Decoder.finite (Finset (Fin 2))).decode_enc _
    · rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  wordMap_poly := by
    have _ : ComputableInPolyTime (encFinEnum (Fin 2)) (encFinite (Fin 2)) encBits := .of_finite _
    refine WordInterface.computable_sum_channel_word (.snd _ _) ?_
    realize_ppt [bhRequest]
  replyMap_poly := by
    have _ : ComputableInPolyTime bhStatus encBits encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encFinite (Finset (Fin 2)))
        (fun p : Bool × Bool => (if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅))).comp
        (Decoder.bool.pair .bool).computableInPolyTime).encoding_comp
    refine WordInterface.computable_sum_channel_word ?_ (.snd _ _)
    realize_ppt

/-- Translate a uniform strict oracle-PPT adaptive environment over
`WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder` to `bhDummyInterface`. -/
theorem ppt_bhDummyInterface
    {E : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hE : E.IsPPT smtParty (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder)) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (E e.secParam e.aux) := by
  let cap (e : EnvParam) := e.replyBound + Nat.card (Finset (Fin 2))
  have hp := IsOraclePPTOn.preprocess (prepare := fun e => { e with replyBound := cap e })
    hE (by realize_ppt [cap] : ComputableInPolyTime _ encEnvParam _)
  refine (WordInterface.isOraclePPTOn_lowerWith_adapt bhPortMap (r := EnvParam.replyBound)
    (program := fun e => E e.secParam e.aux) hp (by realize_ppt) ?_).of_eq fun e => ?_
  · rintro e ((_ | _) | _) w <;> try exact (List.length_take_le _ _).trans (Nat.le_add_right _ _)
    exact (length_encFinite_lt (α := Finset (Fin 2))
      (bhAdaptivePartyInterface.decodeReply .status (List.take e.replyBound w))).le.trans
        (Nat.le_add_left _ _)
  · refine congrArg (ProbOracleComp.lowerWith bhDummyInterface e.replyBound) ?_
    change ProbOracleComp.simulate (fun q => id <$> ProbOracleComp.query (spec := BHDummySpec) q)
      (E e.secParam e.aux) = _
    simp only [id_map, ProbOracleComp.simulate_query_self]

end

/-! ### Sampled computational closeness -/

/-- Original result in the pull-only snapshot model: under DDH, replacing `fsmtGroupAdaptive` in
an erasing, reply-bounded strict-PPT hybrid caller by `bhOTPChannel` preserves sampled closeness
with no extra call-bound hypotheses. The simulator is explicit, not asserted strict PPT (#8377). -/
theorem close_composeAdaptive_bhOTPChannel_fsmt_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {party : WordPort (Fin 2 × In) (Option Out)} {net : WordPort NetQ NetR}
    {control : WordPort AdvQ AdvR} {encView : View ↪ List Bool} {dv : Decoder encView}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (herase : ρ.memory = .erasing) (hρ : ρ.IsPPT party net smtParty dv)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net smtParty) (WordInterface.protocol party net))
    (hA : A.IsPPT (WordPort.adaptiveNet party (net.sum (smtParty.sum bhNetPort))
      (adaptiveHybridViewDecoder dv bhViewDecoder)) control)
    (hZ : Z.IsPPT party control)
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => liftAdaptiveAdversary (A.machine κ))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (net.sum (smtParty.sum bhNetPort)) (adaptiveHybridViewDecoder dv bhViewDecoder)))
      (WordInterface.adaptiveExec party control) ∅ Z) :
    Computational.Close
      (adaptiveExec .adaptive (composeAdaptive ρ (bhOTPChannel F d)) A Z)
      (adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSim F d A.initial)) A)
        Z) := by
  have hv := AdaptiveHybridProtocol.ViewStableOnCorrupt.of_erasing herase
  have hE := hZ.absorbAdaptiveAdversary_of_reachable hA hcap
  have hP := hE.absorbAdaptiveHybrid_of_erasing .adaptive (C₀ := fun _ => ∅)
    (.const ∅) bhViewDecoder hparty herase hρ hρR
  intro draw hdraw
  have hc := close_bhOTPChannel_fsmt_of_ddh F (C₀ := A.initial) hddh
    (ppt_bhDummyInterface hP) draw hdraw
  refine Eq.mpr (congrArg Negligible ?_) hc
  funext κ
  have heq (z : List Bool) := eval_adaptiveExec_compose_sim_of_dummy_eq .adaptive A.initial
    (π := bhMidPlainProtocol F d) (φ := fsmtGroupAdaptive F d) hv (.of_erasing rfl)
    (.of_erasing rfl) (bhOTPSim F d A.initial) (absorbAdaptiveAdversary A Z) κ z
    fun E' => (eval_adaptiveExec_bhMidPlainProtocol_dummy_eq F d A.initial E' κ z).trans
      (eval_bhMidPlain_eq_fsmt_bhOTPSim F d A.initial κ (E' κ z))
  dsimp only [Computational.sampled]
  simp_rw [adaptiveExec_eq_adaptiveExec_dummy .adaptive (composeAdaptive ρ (bhOTPChannel F d)) A,
    adaptiveExec_compose_dummy .adaptive A.initial ρ (bhOTPChannel F d) hv (.of_erasing rfl),
    adaptiveExec_compAdaptiveSim, heq, eval_bhReal_eq_bhMid_false,
    ← eval_bhMid_true_eq_fsmt_bhOTPSim]
  by_cases h : A.initial κ = ∅
  · simp only [absorbAdaptiveHybrid_apply, h]
  · simp_rw [bhMid_nonempty_eq F (d κ) (A.initial κ) h, Game.advantage_self]

end Cslib.Crypto.Protocols.UC
