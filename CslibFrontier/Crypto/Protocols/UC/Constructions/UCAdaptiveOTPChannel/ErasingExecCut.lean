/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingComposition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut.FsmtPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingRealize
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut.Separations
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped computational adaptive UC for the sampled erasing DH-OTP channel

Original formalization (no cited theorem) lifting the fair-coin sampled Beaver–Haber erasing
adaptive DH-OTP channel `bhOTPChannelSampled` and simulator `bhOTPSimSampled`
(`UCAdaptiveOTPChannel.ErasingSampling`, `ErasingSamplingPPT`, `ErasingSamplingRealize`) into the
execution-capped computational adaptive UC framework of
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut`.

## Proof structure

* **Canonical adaptive word-port transport.** `ErasingPPT` and `ErasingSamplingPPT` certify
  `bhDDHDistinguisher`, `bhDDHDistinguisherSampled`, `bhOTPSimSampled`, and
  `bhOTPChannelSampled`'s `adaptiveRouter` over `bhAdaptiveNetPort` and `bhDummyInterface`, which
  encode `.corrupt i` with `encFinEnum (Fin 2)` and `.status` replies as `Bool × Bool`.
  `Computational.AdaptiveProfile.execCut` instead uses the canonical
  `WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder` (`encFinite (Fin 2)`) and
  `WordInterface.adaptiveExec` (`encFinite (Finset (Fin 2))`), while sharing identical reply words
  on the routed network port and agreeing definitionally with `fsmtAdaptiveNetPort` on the ideal
  side. `ppt_bhDummyInterface` (`ErasingComposition`) transports canonical environments to
  `bhDummyInterface`, and `ErasingSamplingPPT` exports the reply bound and bounded-state strict-PPT
  certificate of `bhOTPSimSampled` directly over the canonical port `bhCanonNetPort`. Composing that
  certificate with *every* strict-PPT adversary `A` over the canonical port yields strict-PPT
  `compAdaptiveSim (bhOTPSimSampled F d C₀) A` with **no** `AdaptiveAdversary.IsSteady` or
  request-cost restriction on `A`.
* **Reachable reply bounds and `AdaptiveExecCap`.** Whenever `fun κ => F.elemLenBound (d κ)` is
  `PolynomiallyBounded` (no computability of `d` or `C₀`), `bhOTPChannelSampled F d` satisfies
  `AdaptiveProtocol.IsReachableReplyBounded` (the ideal-side counterpart for `fsmtGroupAdaptive`
  lives in `UCAdaptiveOTPChannel.ErasingExecCut.FsmtPPT`). Because `memory = .erasing`,
  `AdaptiveProtocolCap` holds unconditionally in every `CorruptionMode`, collapsing
  `AdaptiveExecCap` to `AdaptiveAdversaryCap`.
* **Asymptotic and concrete `AdaptiveProfile.execCut` emulation.** Under
  `ComputableInPolyTime d encUnary F.encDesc` and `PrimeOrderGroupFamily.DDH` for the deterministic
  setup `fun n => PMF.pure (d n)`, `bhOTPChannelSampled_emulatesOn_execCut_of_ddh` establishes
  `Computational.AdaptiveEmulatesOn` in `.adaptive` mode between matched
  `Computational.AdaptiveProfile.execCut` profiles over every control port (with no steadiness
  restriction), backed by explicit dummy and general `Computational.AdaptiveWitness` theorems, a
  DDH-free `AdaptiveWitness` whenever `∀ κ, A.initial κ ≠ ∅` (pairing with the `4 / 2 ^ κ` bound of
  `advantage_bhOTPChannelSampled_fsmt_of_nonempty`), and the concrete `DDH + 5 / 2 ^ κ` reduction
  lemma `bhOTPChannelSampled_execCut_concrete_ddh` reusing the explicit `bhDDHDistinguisher` and
  `bhDDHDistinguisherSampled` together with their strict-PPT witnesses.
* **Closed strict-PPT execution law and `AdaptiveBoundedEmulation` boundary.** Without assuming
  DDH, the untruncated execution of `bhOTPChannelSampled` has a closed uniform strict-PPT output law
  (`IsPPT encBool`) in every `CorruptionMode` on every strict-PPT adversary with polynomial-time
  computable `initial` and every strict-PPT environment satisfying `AdaptiveAdversaryCap`,
  specializing `bhOTPChannelSampled_router_isPPT` directly. The companion module
  `UCAdaptiveOTPChannel.ErasingExecCut.FsmtPPT` proves the matching closed `IsPPT encBool` law for
  `fsmtGroupAdaptive` together with `not_isPPT_fsmtGroupAdaptive` (unsanitized `s.smt.msg` exposure
  on unreachable states), showing `Computational.AdaptiveBoundedEmulation` fails for
  `fsmtGroupAdaptive` as defined. A standalone `AdaptiveProtocol.IsPPT` certificate for
  `bhOTPChannelSampled` is not included here.

## Model and scope

Every result holds in this library's fixed-two-party (`Fin 2`), single-session, single-message,
pull-only, snapshot erasing adaptive-corruption, uniform strict-PPT word-port UC model over a
`DecodablePrimeOrderGroupFamily` with deterministic group-description schedule `d : ℕ → F.Desc`,
inlined authenticated slots (`pubA`, `pubB`, `pubC`), and fair-coin approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). `Computational.Close` quantifies over uniform strict-PPT
auxiliary-input samplers, not non-uniform advice. `AdaptiveProfile.execCut` enforces
`AdaptiveExecCap` (excluding control-port echo-doubling pairs, witnessed inline via
`exists_adaptive_control_echoDouble_separation`) and polynomial-time computable `A.initial`; it is
neither static `Computational.Realizes` nor `Computational.BoundedEmulation` nor
`Computational.AdaptiveBoundedEmulation`. Emulation holds in `CorruptionMode.adaptive` only
(`bhOTPSimSampled` always returns a `some` corruption report, so it fails in `.static` mode when
`C₀ κ ≠ Finset.univ`). No concrete runtime-indexed DDH transfer is claimed (`#11047`), and no
equivalence is claimed to Canetti's ITM UC model or Section 7.1.1 write-once non-erasing storage
and coin exposure ([Canetti2020]). Single-session composition under erasing hybrid callers lives in
`UCAdaptiveOTPChannel.ErasingExecCut.Composition`.

## Main results

* `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_emulatesOn_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_dummy_witness_of_ddh`: asymptotic
  `.adaptive`-mode `AdaptiveEmulatesOn` and explicit `AdaptiveWitness` theorems at matched
  `AdaptiveProfile.execCut` profiles under `PrimeOrderGroupFamily.DDH` (no steadiness restriction).
* `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_witness_of_nonempty`: DDH-free
  `AdaptiveWitness` theorem at matched `AdaptiveProfile.execCut` when initial corruptions are
  always nonempty.
* `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_execCut_concrete_ddh`: concrete
  `AdaptiveProfile.execCut` DDH reduction lemma (`DDH + 5 / 2 ^ κ`, fixed and sampled auxiliary
  input) bundling ideal eligibility, tester carry, and strict-PPT certificates for
  `bhDDHDistinguisher` and `bhDDHDistinguisherSampled`.
* `Cslib.Crypto.Protocols.UC.isPPT_bhDDHDistinguisher_of_adaptiveEnv`,
  `Cslib.Crypto.Protocols.UC.isPPT_bhDDHDistinguisherSampled_of_adaptiveEnv`: strict-PPT
  certificates for the DDH distinguishers from canonical-port environments.
* `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_isReachableReplyBounded`: reachable reply bound for
  `bhOTPChannelSampled`.
* `Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_bhOTPChannelSampled`: DDH-free closed strict-PPT
  output law for untruncated `adaptiveExec` of `bhOTPChannelSampled` in every `CorruptionMode`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing DH-OTP
  protocol context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, Definition 10.8, DDH, pp. 410–411).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 7.1.1 and 7.2: model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### 1. Canonical adaptive word-port transport and strict-PPT certificates -/

private abbrev fsmtViewDec : Decoder (encSilentOption encBits) := Decoder.option Decoder.bits

private theorem bhCanonNetPort_decodeReply_eq (w : List Bool) :
    bhCanonNetPort.replyDecoder.decode w = bhAdaptiveNetPort.replyDecoder.decode w := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

private theorem bhReqToCanon_query (q : AdaptiveNetQ 2 SmtInput BHNetQ) :
    bhReqConvert (WordPort.finDecoder 2) (encFinite (Fin 2)) (bhAdaptiveNetPort.query q) =
      bhCanonNetPort.query q := by
  rcases q with _ | i | _ <;> try rfl
  exact congrArg (fun j => true :: false :: encFinite (Fin 2) j)
    ((WordPort.finDecoder 2).decode_enc i)

private noncomputable def bhStatusToLegacy (w : List Bool) : List Bool :=
  bhAdaptivePartyInterface.reply .status ((Decoder.finite (Finset (Fin 2))).decode w)

private noncomputable def bhExecToCanon :
    WordInterface.PortMap bhDummyInterface
      (WordInterface.adaptiveExec smtParty bhCanonNetPort) where
  queryMap := id
  replyBack _ := id
  channelMap := Sum.map (Sum.elim (fun _ => false) (fun _ => true)) id
  wordMap := Sum.elim (fun _ => id)
    (fun _ => bhReqConvert (WordPort.finDecoder 2) (encFinite (Fin 2)))
  replyMap := Sum.elim (Sum.elim (fun _ => id) (fun _ => bhStatusToLegacy)) (fun _ => id)
  channelMap_channel := by rintro ((_ | _) | _) <;> rfl
  wordMap_request := by
    rintro ((_ | _) | q) <;> first | rfl | exact bhReqToCanon_query q
  decodeReply_replyMap := by
    rintro ((_ | _) | _) w
    · rfl
    · exact bhAdaptivePartyInterface.decodeReply_reply .status _
    · exact (bhCanonNetPort_decodeReply_eq w).symm
  wordMap_poly := WordInterface.computable_sum_channel_word (.snd _ _)
    ((computable_bhReqConvert (WordPort.finDecoder 2) (encFinite (Fin 2))).comp (.snd _ _))
  replyMap_poly := by
    have hst : ComputableInPolyTime bhStatusToLegacy encBits encBits :=
      (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) =>
        bhAdaptivePartyInterface.reply .status C)).comp
        (Decoder.finite (Finset (Fin 2))).computableInPolyTime
    exact WordInterface.computable_sum_channel_word
      (WordInterface.computable_sum_channel_word (.snd _ _) (hst.comp (.snd _ _))) (.snd _ _)

private theorem env_of_bhDummy
    {E : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hE : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (E e.secParam e.aux)) :
    E.IsPPT smtParty bhCanonNetPort := by
  have hprep : ComputableInPolyTime
      (fun e : EnvParam => { e with replyBound := e.replyBound + 4 })
      encEnvParam encEnvParam := by realize_ppt
  have hadapt (p : ProbOracleComp BHDummySpec Bool) : bhExecToCanon.adapt p = p := by
    change ProbOracleComp.simulate (fun q => id <$> ProbOracleComp.query q) p = p
    simp only [id_map, ProbOracleComp.simulate_query_self]
  exact (WordInterface.isOraclePPTOn_lowerWith_adapt bhExecToCanon (r := EnvParam.replyBound)
    (program := fun e => E e.secParam e.aux) (hE.preprocess hprep) (by realize_ppt)
    (fun _ c _ => by
      rcases c with (⟨⟩ | ⟨⟩) | ⟨⟩
      · exact (List.length_take_le _ _).trans (Nat.le_add_right _ _)
      · change (encProd encBool encBool _).length ≤ _
        enc_len
      · exact (List.length_take_le _ _).trans (Nat.le_add_right _ _))).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith (WordInterface.adaptiveExec smtParty bhCanonNetPort)
        e.replyBound) (hadapt (E e.secParam e.aux))

private theorem cpt_decide_nonempty {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    ComputableInPolyTime (fun κ => decide (C₀ κ ≠ ∅)) encUnary encBool :=
  (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide (C ≠ ∅))).comp hC₀

/-- Composing `bhOTPSimSampled F d C₀` with any uniform strict-PPT adaptive adversary `A` over the
canonical `WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder` yields a uniform strict-PPT ideal
adaptive adversary over `fsmtAdaptiveNetPort` and `control`, with no steadiness or request-cost
hypothesis on `A`. -/
private theorem isPPT_compAdaptiveSim_bhOTPSimSampled_adaptiveNet
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : A.IsPPT (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder) control) :
    (compAdaptiveSim (bhOTPSimSampled F d C₀) A).IsPPT fsmtAdaptiveNetPort control := by
  obtain ⟨certS, B, hB, hstate⟩ :=
    exists_bhOTPSimSampled_cert_boundedState_adaptiveNet F hd hC₀
  exact hA.elim fun certA => certA.isPPT_comp_of_replyBounded_boundedState certS
    (bhOTPSimSampled_isReplyBounded_adaptiveNet F C₀
      (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)) B hB hstate

/-- Uniform strict-PPT witness for `bhDDHDistinguisher F C₀ Z z` from a canonical
`AdaptiveEnvironment.IsPPT` certificate on `Z` and a polynomial-time non-emptiness test for `C₀`. -/
theorem isPPT_bhDDHDistinguisher_of_adaptiveEnv (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime (fun κ => decide (C₀ κ ≠ ∅)) encUnary encBool)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : Z.IsPPT smtParty (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder))
    (z : List Bool) :
    (bhDDHDistinguisher F C₀ Z z).IsPPT :=
  isPPT_bhDDHDistinguisher F hC₀ (ppt_bhDummyInterface hZ) z

/-- Uniform strict-PPT witness for `bhDDHDistinguisherSampled F C₀ Z draw` from a canonical
`AdaptiveEnvironment.IsPPT` certificate on `Z`, a polynomial-time non-emptiness test for `C₀`, and
a uniform strict-PPT auxiliary-input sampler `draw`. -/
theorem isPPT_bhDDHDistinguisherSampled_of_adaptiveEnv (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime (fun κ => decide (C₀ κ ≠ ∅)) encUnary encBool)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : Z.IsPPT smtParty (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    (bhDDHDistinguisherSampled F C₀ Z draw).IsPPT :=
  isPPT_bhDDHDistinguisherSampled F hC₀ (ppt_bhDummyInterface hZ) hdraw

/-! ### 2. Reachable reply bounds and `AdaptiveExecCap` characterization -/

private theorem polyBounded_unary_elem (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (c k : ℕ) (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    PolyBounded (fun κ => (encUnary κ).length) (fun κ => c * F.elemLenBound (d κ) + k) := by
  have h0 : PolyBounded (fun κ => (encUnary κ).length) (fun κ => F.elemLenBound (d κ)) := by
    simpa only [encUnary_apply, List.length_replicate] using
      PolyBounded.of_polynomiallyBounded (fun κ => κ) hB
  growth_poly [h0]

/-- `bhOTPChannelSampled F d` satisfies `AdaptiveProtocol.IsReachableReplyBounded` whenever
`fun κ => F.elemLenBound (d κ)` is polynomially bounded (no computability of `d` required). -/
theorem bhOTPChannelSampled_isReachableReplyBounded (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) :
    (bhOTPChannelSampled F d).IsReachableReplyBounded smtParty bhNetPort encBHView := by
  refine AdaptiveMachineReplyBounded.of_isReplyBounded (bhOTPChannelSampled F d).onCorrupt
    (bhOTPChannelSampled_machine_isReplyBounded F hB)
    (polyBounded_unary_elem F.toPrimeOrderGroupFamily 4 10 hB) fun κ i s => ?_
  have hexp : (encSilentOption encNat (s.senderExp.map (· % F.order (d κ)))).length ≤
      F.elemLenBound (d κ) + 2 := by
    cases s.senderExp with
    | none => simp
    | some a =>
      have _ := length_encNat_mono (Nat.mod_lt a (F.prime_order (d κ)).pos).le
      have _ := length_encNat_order_le_elemLenBound_succ F.toPrimeOrderGroupFamily (d κ)
      dsimp only [Option.map_some]
      enc_len
  have _ := length_encSilentOption_bhSanitizeOpt_le F (d κ) s.pendingMsg
  have _ := length_encSilentOption_bhSanitizeOpt_le F (d κ) s.recvKey
  have _ := length_encSilentOption_bhSanitizeOpt_le F (d κ) s.delivered
  dsimp only [bhOTPChannelSampled, bhViewOf, bhSanitizeState]
  split_ifs
  · change (encSum (encProd (encSilentOption encNat) (encProd (encSilentOption encBits) encBool))
      encUnit (.inl (s.senderExp.map (· % F.order (d κ)),
        bhSanitizeOpt F (d κ) s.pendingMsg, s.senderSent))).length ≤ _
    enc_len
  · change (encSum encUnit (encProd (encSilentOption encBits) (encSilentOption encBits))
      (.inr (bhSanitizeOpt F (d κ) s.recvKey, bhSanitizeOpt F (d κ) s.delivered))).length ≤ _
    enc_len

/-- Because `bhOTPChannelSampled F d` is `.erasing` and reachably reply-bounded, its
`AdaptiveExecCap` reduces to `AdaptiveAdversaryCap` alone in every `CorruptionMode` (no
computability of `d` or `A.initial` required). -/
private theorem adaptiveExecCap_bhOTPChannelSampled_iff (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) :
    AdaptiveExecCap mode smtParty bhNetPort bhViewDecoder control (bhOTPChannelSampled F d) A Z ↔
      AdaptiveAdversaryCap smtParty (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder)
        control A Z :=
  ⟨And.left, fun hcap => ⟨hcap,
    (bhOTPChannelSampled_isReachableReplyBounded F hB).replyCapOn_router
      bhViewDecoder rfl mode A.initial _⟩⟩

/-! ### 3. Concrete and asymptotic `AdaptiveProfile.execCut` emulation -/

private theorem bhOTP_dummy_witness_of_close (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hclose : ∀ Z : AdaptiveEnvironment 2 SmtInput (List Bool)
        (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView),
      Z.IsPPT smtParty bhCanonNetPort →
      Close (adaptiveExec .adaptive (bhOTPChannelSampled F d)
          (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
        (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) Z)) :
    AdaptiveWitness .adaptive smtParty bhCanonNetPort
      (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder bhCanonNetPort
        (bhOTPChannelSampled F d))
      (AdaptiveProfile.execCut .adaptive smtParty smtBack fsmtViewDec bhCanonNetPort
        (fsmtGroupAdaptive F d))
      (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (bhOTPSimSampled F d C₀) :=
  let hB := polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd
  ⟨⟨bhOTPSimSampled_isPPT_adaptiveNet F hd hC₀, hC₀⟩,
    fun Z hz => ⟨hz.1, AdaptiveExecCap.of_erasing_reachable .adaptive fsmtViewDec
      (fsmtGroupAdaptive_isReachableReplyBounded F hB) rfl
      (bhOTPSimSampled_isReplyBounded_adaptiveNet F C₀ hB).isReachableReplyBounded Z⟩,
    fun Z hz => hclose Z hz.1⟩

/-- Concrete `AdaptiveProfile.execCut` DDH reduction lemma (not a runtime-indexed security theorem;
see `#11047`): for every polynomial-time computable group schedule `d`, every
control port, and every `execCut`-eligible adaptive adversary `A` (no steadiness restriction),
`S = compAdaptiveSim (bhOTPSimSampled F d A.initial) A` is ideal `execCut`-eligible, carries every
admitted real test `Z` to an admitted ideal test, and for both fixed auxiliary input `z` and
uniform strict-PPT sampled auxiliary input `draw`, the explicit distinguishers
`bhDDHDistinguisher` and `bhDDHDistinguisherSampled` on `absorbAdaptiveAdversary A Z` are uniform
strict PPT and bound the distinguishing advantage up to additive sampling error `5 / 2 ^ κ`. -/
theorem bhOTPChannelSampled_execCut_concrete_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Eligible control A) :
    let p := AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)
    let t := AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits)
      control (fsmtGroupAdaptive F d)
    let S := compAdaptiveSim (bhOTPSimSampled F d A.initial) A
    let setup : ℕ → PMF F.Desc := fun n => PMF.pure (d n)
    t.Eligible control S ∧
      ∀ Z, p.Tests smtParty control A Z →
        t.Tests smtParty control S Z ∧
        (∀ z : List Bool,
          (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z).IsPPT ∧
          ∀ κ : ℕ, adaptiveAdvantage .adaptive (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
              A S Z κ z ≤
            Game.advantage
              (F.ddhRealGame setup (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z)
                κ)
              (F.ddhRandomGame setup
                (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z) κ) +
              (5 : ℝ≥0) / 2 ^ κ) ∧
        (∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
          (bhDDHDistinguisherSampled F A.initial (absorbAdaptiveAdversary A Z) draw).IsPPT ∧
          ∀ κ : ℕ, Game.advantage
              (Computational.sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z) draw κ)
              (Computational.sampled (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S Z) draw κ) ≤
            Game.advantage
              (F.ddhRealGame setup
                (bhDDHDistinguisherSampled F A.initial (absorbAdaptiveAdversary A Z) draw) κ)
              (F.ddhRandomGame setup
                (bhDDHDistinguisherSampled F A.initial (absorbAdaptiveAdversary A Z) draw) κ) +
              (5 : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨hAP, hAinit⟩ := hA
  have hB := polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd
  have hne := cpt_decide_nonempty hAinit
  refine ⟨⟨isPPT_compAdaptiveSim_bhOTPSimSampled_adaptiveNet F hd hAinit control hAP, hAinit⟩,
    fun Z ⟨hZ, capA, _⟩ => ?_⟩
  have hE := hZ.absorbAdaptiveAdversary_of_reachable hAP capA
  have capS : AdaptiveAdversaryCap smtParty fsmtAdaptiveNetPort bhCanonNetPort
      (bhOTPSimSampled F d A.initial) (absorbAdaptiveAdversary A Z) :=
    ((bhOTPSimSampled_isReplyBounded_adaptiveNet F A.initial hB).isReachableReplyBounded.liftRight
      (WordInterface.adaptiveParty smtParty)).replyCapOn _ ∅
  refine ⟨⟨hZ, (adaptiveExecCap_fsmtGroupAdaptive_iff .adaptive F hB control _ Z).mpr
      (adaptiveAdversaryCap_compAdaptiveSim capA capS)⟩,
    fun z => ⟨isPPT_bhDDHDistinguisher_of_adaptiveEnv F hne hE z,
      fun κ => advantage_bhOTPChannelSampled_fsmt_compAdaptiveSim_le_ddh F d A Z κ z⟩,
    fun draw hdraw => ⟨isPPT_bhDDHDistinguisherSampled_of_adaptiveEnv F hne hE hdraw, fun κ => ?_⟩⟩
  simpa only [Computational.sampled, adaptiveExec_eq_adaptiveExec_dummy .adaptive
      (bhOTPChannelSampled F d) A Z, adaptiveExec_compAdaptiveSim] using
    advantage_bhOTPChannelSampled_fsmt_sampled_le_ddh F d A.initial
      (absorbAdaptiveAdversary A Z) draw κ

/-- Original DDH-free dummy-adversary `AdaptiveWitness` at matched `AdaptiveProfile.execCut`
profiles in `.adaptive` mode whenever `C₀` is polynomial-time computable and always nonempty
(pairing with the `4 / 2 ^ κ` bound `advantage_bhOTPChannelSampled_fsmt_of_nonempty`). -/
private theorem bhOTPChannelSampled_execCut_dummy_witness_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hne : ∀ κ, C₀ κ ≠ ∅) :
    let aNet := WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder
    AdaptiveWitness .adaptive smtParty aNet
      (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder aNet
        (bhOTPChannelSampled F d))
      (AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits) aNet
        (fsmtGroupAdaptive F d))
      (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (bhOTPSimSampled F d C₀) :=
  bhOTP_dummy_witness_of_close F hd hC₀ fun Z _ =>
    close_of_eval_congr (fun _ _ => rfl)
      (fun _ _ => by
        rw [adaptiveExec_compAdaptiveSim, absorbAdaptiveAdversary_dummy]
        rfl)
      (close_bhOTPChannelSampled_fsmt_of_nonempty F d
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) hne Z)

/-- Original DDH-free `AdaptiveWitness` at matched `AdaptiveProfile.execCut` profiles in `.adaptive`
mode for any `execCut`-eligible adaptive adversary `A` (no steadiness restriction) whose initial
corruption set `A.initial κ` is always nonempty. -/
theorem bhOTPChannelSampled_execCut_witness_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Eligible control A)
    (hne : ∀ κ, A.initial κ ≠ ∅) :
    AdaptiveWitness .adaptive smtParty control
      (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
        (bhOTPChannelSampled F d))
      (AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits) control
        (fsmtGroupAdaptive F d))
      (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
      A (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) :=
  (bhOTPChannelSampled_execCut_dummy_witness_of_nonempty F hd hA.2 hne).of_dummy_execCut hA.1
    (isPPT_compAdaptiveSim_bhOTPSimSampled_adaptiveNet F hd hA.2 control hA.1)

/-- Original dummy-adversary `AdaptiveWitness` at matched `AdaptiveProfile.execCut` profiles in
`.adaptive` mode under `PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`, witnessed by
`bhOTPSimSampled F d C₀` (single-session, pull-only, snapshot erasing word-port model; not ITM UC
[Canetti2020]). -/
theorem bhOTPChannelSampled_execCut_dummy_witness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    let aNet := WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder
    AdaptiveWitness .adaptive smtParty aNet
      (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder aNet
        (bhOTPChannelSampled F d))
      (AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits) aNet
        (fsmtGroupAdaptive F d))
      (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (bhOTPSimSampled F d C₀) :=
  bhOTP_dummy_witness_of_close F hd hC₀ fun _ hZ =>
    close_bhOTPChannelSampled_fsmt_of_ddh F hddh (ppt_bhDummyInterface hZ)

/-- Original explicit-simulator `AdaptiveWitness` at matched `AdaptiveProfile.execCut` profiles in
`.adaptive` mode under `PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`, for every
`execCut`-eligible adaptive adversary `A` with no steadiness or request-cost restriction (not ITM
UC [Canetti2020]). -/
theorem bhOTPChannelSampled_execCut_witness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Eligible control A) :
    AdaptiveWitness .adaptive smtParty control
      (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
        (bhOTPChannelSampled F d))
      (AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits) control
        (fsmtGroupAdaptive F d))
      (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
      A (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) :=
  (bhOTPChannelSampled_execCut_dummy_witness_of_ddh F hd hA.2 hddh).of_dummy_execCut hA.1
    (isPPT_compAdaptiveSim_bhOTPSimSampled_adaptiveNet F hd hA.2 control hA.1)

/-- Original execution-capped computational adaptive UC emulation theorem (single-session,
two-party, pull-only, snapshot erasing word-port model; not static `Realizes`/`BoundedEmulation`,
not `AdaptiveBoundedEmulation`, and not ITM UC [Canetti2020]): under
`PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)` and a polynomial-time computable group
schedule `d`, `bhOTPChannelSampled F d` adaptively emulates `fsmtGroupAdaptive F d` between matched
`AdaptiveProfile.execCut` profiles over every control port, with no steadiness restriction on the
adversary. -/
theorem bhOTPChannelSampled_emulatesOn_execCut_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    AdaptiveEmulatesOn .adaptive smtParty control
      (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
        (bhOTPChannelSampled F d))
      (AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits) control
        (fsmtGroupAdaptive F d))
      (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d) :=
  fun A hA => ⟨compAdaptiveSim (bhOTPSimSampled F d A.initial) A,
    bhOTPChannelSampled_execCut_witness_of_ddh F hd hddh control hA⟩

/-! ### 4. Closed strict-PPT execution law -/

private theorem isPPTFamily_at_schedule {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {M : ℕ → Finset (Fin 2) → Machine OracleSpec.empty E}
    (hM : Machine.IsPPTFamily M WordInterface.empty iE) {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2)))) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => M κ (C₀ κ)) WordInterface.empty iE := by
  obtain ⟨cert⟩ := hM
  let liftP (p : PPTParam 0) : PPTParam 2 := ⟨p.secParam, p.replyBound, C₀ p.secParam⟩
  have hL : ComputableInPolyTime liftP (encPPTParam 0) (encPPTParam 2) := by
    realize_ppt [liftP]
  have hpair := (hL.comp (ComputableInPolyTime.fst (encPPTParam 0) encBits)).prod (.snd _ _)
  let eRest := encProd (encProd (encFinite iE.Channel) encBits) encBits
  have hcall := (hL.comp (ComputableInPolyTime.fst (encPPTParam 0) eRest)).prod (.snd _ _)
  exact ⟨⟨fun κ _ => cert.codec κ (C₀ κ), cert.init.preprocess hL,
    cert.handle.preprocess hcall, cert.normalize.comp hpair,
    fun p w => cert.growth (liftP p) w, cert.growth_poly.comp hpair.polyBounded_length,
    fun p req s res hres => cert.preserve (liftP p) req s res hres⟩⟩

/-- DDH-free closed strict-PPT output law for the untruncated execution of `bhOTPChannelSampled F d`
in every `CorruptionMode`, given a polynomial-time computable schedule `d`, a strict-PPT adversary
`A` with polynomial-time computable `A.initial`, and a strict-PPT environment `Z` satisfying
`AdaptiveAdversaryCap` (no steadiness restriction and no separate `AdaptiveProtocolCap` premise). -/
theorem isPPT_adaptiveExec_bhOTPChannelSampled (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : A.IsPPT (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT smtParty control)
    (hcap : AdaptiveAdversaryCap smtParty (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder)
      control A Z) :
    IsPPT encBool (fun κ z => adaptiveExec mode (bhOTPChannelSampled F d) A Z κ z) := by
  let liftP (p : PPTParam 0) : PPTParam 2 := ⟨p.secParam, p.replyBound, A.initial p.secParam⟩
  have hL : ComputableInPolyTime liftP (encPPTParam 0) (encPPTParam 2) := by realize_ppt [liftP]
  obtain ⟨b, hb, hle⟩ := bhOTPChannelSampled_router_isReplyBounded mode F
    (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)
  have hR : Machine.IsReplyBounded (n := 0)
      (fun κ _ => adaptiveRouter mode (bhOTPChannelSampled F d) κ (A.initial κ))
      WordInterface.empty bhDummyInterface :=
    ⟨fun p => b (liftP p), hb.comp hL.polyBounded_length,
      fun p q s y hy => hle (liftP p) q s y hy⟩
  have hE := ppt_bhDummyInterface (hZ.absorbAdaptiveAdversary_of_reachable hA hcap)
  exact (Machine.isPPT_run_of_reachable hE
    (isPPTFamily_at_schedule (bhOTPChannelSampled_router_isPPT mode F hd) hAinit) ∅
    (ReplyCapOn.of_global _ ∅ hR)).congr fun _ _ => by
      rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary]

/-! ### 5. Inline non-vacuity, boundary, and echo-doubling separation witnesses -/

noncomputable section Witnesses

private def exD23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev exConstD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => exD23
private abbrev exReal := bhOTPChannelSampled schnorrDecodableGroups exConstD23
private abbrev exIdeal := fsmtGroupAdaptive schnorrDecodableGroups exConstD23
private abbrev exDummy (C : ℕ → Finset (Fin 2)) :=
  adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView) C BHNetQ BHNetR
private abbrev exRealProf :=
  AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder bhCanonNetPort exReal
private abbrev exIdealProf :=
  AdaptiveProfile.execCut .adaptive smtParty smtBack fsmtViewDec bhCanonNetPort exIdeal

private theorem exZeroPad_tests (C : ℕ → Finset (Fin 2)) :
    exRealProf.Tests smtParty bhCanonNetPort (exDummy C)
      (bhZeroPadEnv schnorrDecodableGroups exConstD23) := by
  have hB := polynomiallyBounded_elemLenBound schnorrDecodableGroups.toPrimeOrderGroupFamily
    (ComputableInPolyTime.const exD23)
  exact ⟨env_of_bhDummy (isOraclePPTOn_bhZeroPadEnv schnorrDecodableGroups
      (.const (schnorrDecodableGroups.encode exD23 0))),
    (adaptiveExecCap_bhOTPChannelSampled_iff .adaptive schnorrDecodableGroups hB bhCanonNetPort
      (exDummy C) _).mpr (adaptiveAdversaryCap_dummy smtParty bhCanonNetPort C _)⟩

/-- Positive closed non-vacuity (order-`11` Schnorr group, `C₁ = {0}`, no DDH assumption): the
active 8-query `bhZeroPadEnv` is `execCut`-admitted, the DDH-free `AdaptiveWitness` holds with
concrete advantage `≤ 4 / 2 ^ κ` (`< 1` at `κ = 3`), and both untruncated executions are closed
`IsPPT encBool`. -/
private example :
    let F := schnorrDecodableGroups
    let C₁ : ℕ → Finset (Fin 2) := fun _ => {0}
    let S := bhOTPSimSampled F exConstD23 C₁
    let Z := bhZeroPadEnv F exConstD23
    AdaptiveWitness .adaptive smtParty bhCanonNetPort exRealProf exIdealProf
        exReal exIdeal (exDummy C₁) S ∧
      exRealProf.Tests smtParty bhCanonNetPort (exDummy C₁) Z ∧
      adaptiveAdvantage .adaptive exReal exIdeal (exDummy C₁)
        (compAdaptiveSim S (exDummy C₁)) Z 3 [] < 1 ∧
      IsPPT encBool (fun κ z => adaptiveExec .adaptive exReal (exDummy C₁) Z κ z) ∧
      IsPPT encBool (fun κ z => adaptiveExec .adaptive exIdeal S Z κ z) := by
  intro F C₁ S Z
  have hd : ComputableInPolyTime exConstD23 encUnary F.encDesc := .const exD23
  have hC₁ : ComputableInPolyTime C₁ encUnary (encFinite (Finset (Fin 2))) := .const {0}
  have hT := exZeroPad_tests C₁
  have ⟨hZ, hcapD, _⟩ := hT
  have hw := bhOTPChannelSampled_execCut_dummy_witness_of_nonempty F hd hC₁
    (fun _ => (Finset.singleton_nonempty 0).ne_empty)
  obtain ⟨hZ', hcapS, _⟩ := hw.carry Z hT
  refine ⟨hw, hT, (advantage_bhOTPChannelSampled_fsmt_of_nonempty F exConstD23 (exDummy C₁) Z 3
      (Finset.singleton_nonempty 0).ne_empty []).trans_lt (by norm_num),
    isPPT_adaptiveExec_bhOTPChannelSampled .adaptive F hd bhCanonNetPort (A := exDummy C₁)
      (Machine.isPPTFamily_id _) hC₁ hZ hcapD,
    isPPT_adaptiveExec_fsmtGroupAdaptive .adaptive F hd bhCanonNetPort hw.eligible.1 hC₁ hZ' hcapS⟩

/-- Negative falsifiability of dropping `DDH` (or `∀ κ, C₀ κ ≠ ∅`): on the constant order-`11`
Schnorr group at `C₀ = ∅`, `bhOTPChannelSampled_execCut_concrete_ddh` certifies `bhDDHDistinguisher`
as strict PPT while `bhZeroPadEnv` achieves advantage `≥ 10 / 121 - 5 / 2 ^ κ`, refuting
`AdaptiveWitness` for `bhOTPSimSampled` (and hence `DDH`). -/
private example :
    let F := schnorrDecodableGroups
    let C₀ : ℕ → Finset (Fin 2) := fun _ => ∅
    let Z := bhZeroPadEnv F exConstD23
    (bhDDHDistinguisher F C₀ (absorbAdaptiveAdversary (exDummy C₀) Z) []).IsPPT ∧
      ¬ AdaptiveWitness .adaptive smtParty bhCanonNetPort exRealProf exIdealProf
        exReal exIdeal (exDummy C₀) (bhOTPSimSampled F exConstD23 C₀) := by
  intro F C₀ Z
  have hT := exZeroPad_tests C₀
  obtain ⟨_, hconc⟩ := bhOTPChannelSampled_execCut_concrete_ddh F (.const exD23) bhCanonNetPort
    (A := exDummy C₀) ⟨Machine.isPPTFamily_id _, .const ∅⟩
  obtain ⟨_, hfix, _⟩ := hconc Z hT
  refine ⟨(hfix []).1, fun hw => not_negligible_const (c := (10 : ℝ≥0) / 121) (by norm_num) ?_⟩
  have hcl := hw.close Z hT (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
  have h5 := Cslib.Crypto.negligible_const_div_two_pow 5
  have hle : ∀ κ, (10 : ℝ≥0) / 121 ≤
      Game.advantage (sampled (adaptiveExec .adaptive exReal (exDummy C₀) Z) (fun _ => pure []) κ)
        (sampled (adaptiveExec .adaptive exIdeal (bhOTPSimSampled F exConstD23 C₀) Z)
          (fun _ => pure []) κ) + (5 : ℝ≥0) / 2 ^ κ := fun κ => by
    have hL := Game.closeTo_iff_advantage_le.mp
      (closeTo_eval_adaptiveExec_bhOTPChannelSampled .adaptive F exConstD23
        (exDummy C₀) Z κ []).symm
    have hR := Game.closeTo_iff_advantage_le.mp
      (closeTo_eval_adaptiveExec_bhOTPSimSampled F exConstD23 C₀ Z κ [])
    have heq := bhZeroPadEnv_fsmt_advantage_eq F exConstD23 [] κ
    have h10 : ((F.order exD23 - 1 : ℕ) : ℝ≥0) / (F.order exD23 : ℝ≥0) ^ 2 = 10 / 121 := by
      change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = 10 / 121
      norm_num
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [adaptiveAdvantage] at heq
    rw [← h10, ← heq]
    game_trans using [hL, le_rfl, hR]
  negligible using hle

/-- Control-port echo-doubling separation, directly instantiating
`exists_adaptive_control_echoDouble_separation` on `bhOTPChannelSampled`: a `steadyExecCut`-eligible
adversary `A` (whose composed simulator is also ideal `execCut`-eligible) and strict-PPT `Z` pass
`AdaptiveProfile.all` and `AdaptiveProtocolCap` with exact threshold `2 ^ (κ + 1) ≤ L`, yet fail
`AdaptiveAdversaryCap` and `AdaptiveProfile.execCut`. -/
private example (mode : CorruptionMode) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    ∃ (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView (List Bool) (List Bool))
      (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (List Bool) (List Bool)),
      (AdaptiveProfile.steadyExecCut mode smtParty bhNetPort bhViewDecoder bits exReal).Eligible
        bits A ∧
      (AdaptiveProfile.execCut mode smtParty smtBack fsmtViewDec bits exIdeal).Eligible bits
        (compAdaptiveSim (bhOTPSimSampled schnorrDecodableGroups exConstD23 A.initial) A) ∧
      (AdaptiveProfile.all bhCanonNetPort).Tests smtParty bits A Z ∧
      AdaptiveProtocolCap mode smtParty bhNetPort bhViewDecoder exReal A Z ∧
      (∀ (κ b L : ℕ) (z : List Bool) (State : Type)
        (o : (WordInterface.adaptiveExec smtParty bhCanonNetPort).Channel × List Bool →
          StateT State PMF (List Bool)) (sO : State) (s₀ : (A.machine κ).State),
        RepliesFitOn (liftAdaptiveAdversary (A.machine κ))
          (WordInterface.adaptiveExec smtParty bhCanonNetPort)
          (WordInterface.adaptiveExec smtParty bits) b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      ¬ AdaptiveAdversaryCap smtParty bhCanonNetPort bits A Z ∧
      ¬ (AdaptiveProfile.execCut mode smtParty bhNetPort bhViewDecoder bits exReal).Tests
        smtParty bits A Z := by
  intro bits
  obtain ⟨A, Z, _, ⟨hAP, hAinit, hAst⟩, hAll, hPCap, hThr, hNotACap, hNotT⟩ :=
    exists_adaptive_control_echoDouble_separation mode smtParty bhNetPort bhViewDecoder exReal
      (C₀ := fun _ => ∅) (.const ∅)
  exact ⟨A, Z, ⟨hAP, hAinit, hAst⟩,
    ⟨isPPT_compAdaptiveSim_bhOTPSimSampled_adaptiveNet schnorrDecodableGroups (.const exD23)
      hAinit bits hAP, hAinit⟩, hAll, hPCap, hThr, hNotACap, hNotT⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
