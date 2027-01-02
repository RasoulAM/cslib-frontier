/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSampling
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut.FsmtPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingComposition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSync
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut.Separations
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped adaptive UC composition for the sampled erasing DH-OTP channel

Original formalization (no cited theorem) lifting the standalone `AdaptiveProfile.execCut`
emulation of `UCAdaptiveOTPChannel.ErasingExecCut` and the sampled-channel composition results of
`UCAdaptiveOTPChannel.ErasingSamplingComposition` through single-session `composeAdaptive` under any
`.erasing`, strict-PPT, reachably reply-bounded outer hybrid protocol `ρ`.

## Exact regrouping without all-states `CorruptSync`

`bhOTPSimSampled` does not satisfy all-states `AdaptiveAdversary.CorruptSync` (witnessed inline
below): on an unreachable state where `i ∈ st.bh.corrupted` while `i ∉ rs.corrupted`, it answers
`.corrupt i` from its local record without querying `fsmtGroupAdaptive`, so
`adaptiveComposeDummy_execCut_of_erasing` cannot be applied directly. Instead,
`eval_adaptiveExec_compose_fsmt_bhOTPSimSampled` (`ErasingSamplingComposition`), which rests on the
reachable `st.bh.corrupted ⊆ C` invariant, gives exact ideal-world regrouping for the unmodified
`bhOTPSimSampled` with no call-bound or `CorruptSync` hypotheses.

## Model and scope

Inherits the fixed-two-party (`Fin 2`), single-session, pull-only, snapshot erasing
adaptive-corruption, uniform strict-PPT word-port UC model of `ErasingExecCut` (not ITM UC
[Canetti2020], not [Canetti2020] Theorem 3, and not non-erasing storage). Unlike
`close_composeAdaptive_bhOTPChannelSampled_fsmt_of_ddh` (`ErasingSamplingComposition`), which
requires global `Machine.IsReplyBounded` on `ρ`, the outer caller `ρ` here needs only
`AdaptiveHybridProtocol.IsReachableReplyBounded`. Reusing
`adaptiveHybridSim_bhOTPSimSampled_isReplyBounded`, `adaptiveHybridSim_bhOTPSimSampled_isPPT`,
`isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled`, and
`advantage_composeAdaptive_bhOTPChannelSampled_fsmt_le_ddh` from `ErasingSamplingComposition` yields
full matched `AdaptiveProfile.execCut` emulation, explicit witnesses, and the concrete
`DDH + 5 / 2 ^ κ` reduction over every control port with **no** `AdaptiveAdversary.IsSteady` or
request-cost restriction on the outer adversary `A`. Both closed untruncated `IsPPT encBool`
execution laws likewise hold without `IsSteady` and without DDH. No concrete runtime-indexed DDH
transfer is claimed (`#11047`).

## Main results

* `Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_emulatesOn_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_ddh`:
  asymptotic `.adaptive`-mode `AdaptiveEmulatesOn` and explicit `AdaptiveWitness` theorems at
  matched `AdaptiveProfile.execCut` profiles under `PrimeOrderGroupFamily.DDH` (no steadiness
  restriction).
* `Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_witness_of_nonempty`:
  DDH-free composed `AdaptiveWitness` theorem at matched `AdaptiveProfile.execCut` when initial
  corruptions are always nonempty (requiring no `ρ.IsPPT` or party-index-decoding premise).
* `Cslib.Crypto.Protocols.UC.composeAdaptive_bhOTPChannelSampled_execCut_concrete_ddh`: concrete
  `DDH + 5 / 2 ^ κ` reduction lemma (fixed and sampled auxiliary input) for `execCut`-eligible outer
  adversaries, bundling ideal eligibility, tester carry, and strict-PPT witnesses for
  `bhDDHDistinguisher` and `bhDDHDistinguisherSampled` on `adaptiveInnerTester`.
* `Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_composeAdaptive_bhOTPChannelSampled`,
  `Cslib.Crypto.Protocols.UC.isPPT_adaptiveExec_composeAdaptive_fsmtGroupAdaptive_bhOTPSimSampled`:
  DDH-free, steadiness-free closed strict-PPT output laws for both untruncated composed executions.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, Definition 10.8, DDH, pp. 410–411).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3, 4.3, and 7.1.1: model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### 1. Execution-capped single-session composition theorems -/

section Compose

variable {In Out NetQ NetR Viewρ AdvQ AdvR : Type}
  {ρ : AdaptiveHybridProtocol 2 In Out NetQ NetR SmtInput (List Bool) Viewρ}
  {party : WordPort (Fin 2 × In) (Option Out)} {raw : WordPort NetQ NetR}
  {encVρ : Viewρ ↪ List Bool} {dVρ : Decoder encVρ}

private abbrev fsmtVDec : Decoder (encSilentOption encBits) := Decoder.option Decoder.bits

private theorem composeDummy_of_close (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {C₀ : ℕ → Finset (Fin 2)} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    (hclose : ∀ Z : AdaptiveEnvironment 2 In Out
        (AdaptiveNetQ 2 In (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView)),
      Z.IsPPT party (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) →
      Close (adaptiveExec .adaptive (bhOTPChannelSampled F d)
          (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (absorbAdaptiveHybrid .adaptive C₀ ρ Z))
        (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀)
          (absorbAdaptiveHybrid .adaptive C₀ ρ Z))) :
    let oNet := adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder
    AdaptiveWitness .adaptive party oNet
      (AdaptiveProfile.execCut .adaptive party (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dVρ bhViewDecoder) oNet
        (composeAdaptive ρ (bhOTPChannelSampled F d)))
      (AdaptiveProfile.execCut .adaptive party (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dVρ fsmtVDec) oNet
        (composeAdaptive ρ (fsmtGroupAdaptive F d)))
      (composeAdaptive ρ (bhOTPChannelSampled F d))
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
      (adaptiveDummyAdversary C₀ _ _)
      (adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)) := by
  have hB := polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd
  have hρV : ρ.ViewStableOnCorrupt := .of_erasing hρE
  have hHSR := (adaptiveHybridSim_bhOTPSimSampled_isReplyBounded F C₀ hB party raw
    dVρ).isReachableReplyBounded
  let S_out := adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (Viewρ := Viewρ) .adaptive C₀ (bhOTPSimSampled F d C₀)
  exact ⟨⟨adaptiveHybridSim_bhOTPSimSampled_isPPT F hd hC₀ party raw dVρ, hC₀⟩,
    fun Z hz => ⟨hz.1,
      (hHSR.liftRight (WordInterface.adaptiveParty party)).replyCapOn Z ∅,
      adaptiveProtocolCap_composeAdaptive .adaptive hρV (.of_erasing rfl) (A := S_out)
        (hρR.replyCapOn_absorb dVρ smtBack fsmtVDec hρE .adaptive C₀ _)
        ((fsmtGroupAdaptive_isReachableReplyBounded F hB).replyCapOn_router fsmtVDec rfl
          .adaptive C₀ _)⟩,
    fun Z hz => close_of_eval_congr
      (fun _ _ => by rw [adaptiveExec_compose_dummy .adaptive C₀ ρ _ hρV (.of_erasing rfl)])
      (eval_adaptiveExec_compose_fsmt_bhOTPSimSampled F d C₀ hρV Z) (hclose Z hz.1)⟩

/-- Original composed dummy-adversary `AdaptiveWitness` at matched `AdaptiveProfile.execCut`
profiles in `.adaptive` mode under `PrimeOrderGroupFamily.DDH`, for any `.erasing`, strict-PPT,
reachably reply-bounded outer hybrid protocol `ρ` (no `CorruptSync` or call-bound hypothesis; not
[Canetti2020] Theorem 3). -/
theorem composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ) :
    let oNet := adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder
    AdaptiveWitness .adaptive party oNet
      (AdaptiveProfile.execCut .adaptive party (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dVρ bhViewDecoder) oNet
        (composeAdaptive ρ (bhOTPChannelSampled F d)))
      (AdaptiveProfile.execCut .adaptive party (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) oNet
        (composeAdaptive ρ (fsmtGroupAdaptive F d)))
      (composeAdaptive ρ (bhOTPChannelSampled F d))
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
      (adaptiveDummyAdversary C₀ _ _)
      (adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)) :=
  composeDummy_of_close F hd hC₀ hρE hρR fun Z hZ =>
    (bhOTPChannelSampled_execCut_dummy_witness_of_ddh F hd hC₀ hddh).close
      (absorbAdaptiveHybrid .adaptive C₀ ρ Z)
      ⟨hZ.absorbAdaptiveHybrid_of_reachable .adaptive hC₀ bhViewDecoder hparty hρ
          (hρR.replyCapOn_absorb dVρ bhNetPort bhViewDecoder hρE .adaptive C₀ Z),
        adaptiveAdversaryCap_dummy smtParty _ C₀ _,
        (bhOTPChannelSampled_isReachableReplyBounded F
          (polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd)).replyCapOn_router
          bhViewDecoder rfl .adaptive C₀ _⟩

/-- Original explicit-simulator composed `AdaptiveWitness` at matched `AdaptiveProfile.execCut`
profiles in `.adaptive` mode under `PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`, for
any `.erasing`, strict-PPT, reachably reply-bounded hybrid caller `ρ` and every `execCut`-eligible
outer adversary `A` with no steadiness or request-cost restriction (not [Canetti2020] Theorem 3). -/
theorem composeAdaptive_bhOTPChannelSampled_execCut_witness_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))).Eligible control A) :
    AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party
        (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
        (composeAdaptive ρ (bhOTPChannelSampled F d)))
      (AdaptiveProfile.execCut .adaptive party
        (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) control
        (composeAdaptive ρ (fsmtGroupAdaptive F d)))
      (composeAdaptive ρ (bhOTPChannelSampled F d))
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
      A (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
        (bhOTPSimSampled F d A.initial)) A) :=
  (composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_ddh F hd hA.2 hddh
    hparty hρ hρE hρR).of_dummy_execCut hA.1
    (isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled F hd party raw dVρ control hA.1 hA.2)

/-- Original execution-capped single-session adaptive UC composition theorem for
`bhOTPChannelSampled` (two-party, pull-only, snapshot erasing word-port model; not [Canetti2020]
Theorem 3): under `PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`,
replacing `fsmtGroupAdaptive F d` by `bhOTPChannelSampled F d` inside any `.erasing`, strict-PPT,
reachably reply-bounded hybrid caller `ρ` achieves `AdaptiveEmulatesOn` between matched
`AdaptiveProfile.execCut` profiles over every control port, with no steadiness or request-cost
restriction on the outer adversary. -/
theorem composeAdaptive_bhOTPChannelSampled_emulatesOn_execCut_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ) :
    AdaptiveEmulatesOn .adaptive party control
      (AdaptiveProfile.execCut .adaptive party
        (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
        (composeAdaptive ρ (bhOTPChannelSampled F d)))
      (AdaptiveProfile.execCut .adaptive party
        (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) control
        (composeAdaptive ρ (fsmtGroupAdaptive F d)))
      (composeAdaptive ρ (bhOTPChannelSampled F d))
      (composeAdaptive ρ (fsmtGroupAdaptive F d)) :=
  fun A hA => ⟨compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
      (bhOTPSimSampled F d A.initial)) A,
    composeAdaptive_bhOTPChannelSampled_execCut_witness_of_ddh F hd hddh control
      hparty hρ hρE hρR hA⟩

/-- Original DDH-free composed dummy-adversary `AdaptiveWitness` at matched
`AdaptiveProfile.execCut` profiles whenever `C₀` is polynomial-time computable and always nonempty.
Because `close_bhOTPChannelSampled_fsmt_of_nonempty` is information-theoretic (`4 / 2 ^ κ`), neither
`ρ.IsPPT` nor polynomial-time party-index decoding is required. -/
private theorem composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hne : ∀ κ, C₀ κ ≠ ∅) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ) :
    let oNet := adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder
    AdaptiveWitness .adaptive party oNet
      (AdaptiveProfile.execCut .adaptive party (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dVρ bhViewDecoder) oNet
        (composeAdaptive ρ (bhOTPChannelSampled F d)))
      (AdaptiveProfile.execCut .adaptive party (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) oNet
        (composeAdaptive ρ (fsmtGroupAdaptive F d)))
      (composeAdaptive ρ (bhOTPChannelSampled F d))
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
      (adaptiveDummyAdversary C₀ _ _)
      (adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀)) :=
  composeDummy_of_close F hd hC₀ hρE hρR fun Z _ =>
    close_of_eval_congr (fun _ _ => rfl)
      (fun _ _ => by
        rw [adaptiveExec_compAdaptiveSim, absorbAdaptiveAdversary_dummy]
        rfl)
      (close_bhOTPChannelSampled_fsmt_of_nonempty F d
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) hne (absorbAdaptiveHybrid .adaptive C₀ ρ Z))

/-- Original DDH-free composed `AdaptiveWitness` at matched `AdaptiveProfile.execCut` profiles in
`.adaptive` mode for any `execCut`-eligible outer adversary `A` (no steadiness restriction) whose
initial corruption set `A.initial κ` is always nonempty, requiring neither `ρ.IsPPT` nor
polynomial-time party-index decoding. -/
theorem composeAdaptive_bhOTPChannelSampled_execCut_witness_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (control : WordPort AdvQ AdvR) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))).Eligible control A)
    (hne : ∀ κ, A.initial κ ≠ ∅) :
    AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party
        (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
        (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
        (composeAdaptive ρ (bhOTPChannelSampled F d)))
      (AdaptiveProfile.execCut .adaptive party
        (WordPort.sum raw (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) control
        (composeAdaptive ρ (fsmtGroupAdaptive F d)))
      (composeAdaptive ρ (bhOTPChannelSampled F d))
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
      A (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
        (bhOTPSimSampled F d A.initial)) A) :=
  (composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_nonempty F hd hA.2 hne
    hρE hρR).of_dummy_execCut hA.1
    (isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled F hd party raw dVρ control hA.1 hA.2)

/-- Concrete composed `AdaptiveProfile.execCut` DDH reduction lemma (not a runtime-indexed security
theorem; see `#11047`): for any `.erasing`, strict-PPT, reachably reply-bounded
hybrid caller `ρ` and any `execCut`-eligible outer adversary `A` (no steadiness restriction), the
composed simulator is ideal `execCut`-eligible, carries every admitted real test `Z`, and yields
uniform strict-PPT `bhDDHDistinguisher` and `bhDDHDistinguisherSampled` on
`adaptiveInnerTester .adaptive ρ A Z` bounding the fixed- and sampled-auxiliary distinguishing
advantage by `DDH + 5 / 2 ^ κ`. -/
theorem composeAdaptive_bhOTPChannelSampled_execCut_concrete_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))).Eligible control A) :
    let p := AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))
    let t := AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty smtBack))
      (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) control
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
    let S := compAdaptiveSim
      (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A
    let setup : ℕ → PMF F.Desc := fun n => PMF.pure (d n)
    t.Eligible control S ∧
      ∀ Z, p.Tests party control A Z →
        let E := adaptiveInnerTester .adaptive ρ A Z
        t.Tests party control S Z ∧
        (∀ z : List Bool,
          (bhDDHDistinguisher F A.initial E z).IsPPT ∧
          ∀ κ : ℕ, adaptiveAdvantage .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d))
              (composeAdaptive ρ (fsmtGroupAdaptive F d)) A S Z κ z ≤
            Game.advantage (F.ddhRealGame setup (bhDDHDistinguisher F A.initial E z) κ)
              (F.ddhRandomGame setup (bhDDHDistinguisher F A.initial E z) κ) +
              (5 : ℝ≥0) / 2 ^ κ) ∧
        (∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
          (bhDDHDistinguisherSampled F A.initial E draw).IsPPT ∧
          ∀ κ : ℕ, Game.advantage
              (Computational.sampled (adaptiveExec .adaptive
                (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z) draw κ)
              (Computational.sampled (adaptiveExec .adaptive
                (composeAdaptive ρ (fsmtGroupAdaptive F d)) S Z) draw κ) ≤
            Game.advantage (F.ddhRealGame setup (bhDDHDistinguisherSampled F A.initial E draw) κ)
              (F.ddhRandomGame setup (bhDDHDistinguisherSampled F A.initial E draw) κ) +
              (5 : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨hAP, hAinit⟩ := hA
  have hB := polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd
  have hρV : ρ.ViewStableOnCorrupt := .of_erasing hρE
  have hHSR := (adaptiveHybridSim_bhOTPSimSampled_isReplyBounded F A.initial hB party raw
    dVρ).isReachableReplyBounded
  have hne : ComputableInPolyTime (fun κ => decide (A.initial κ ≠ ∅)) encUnary encBool :=
    (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide (C ≠ ∅))).comp hAinit
  refine ⟨⟨isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled F hd party raw dVρ control
      hAP hAinit, hAinit⟩, fun Z ⟨hZ, capA, _⟩ => ?_⟩
  have hE := adaptiveInnerTester_ppt_of_cuts .adaptive bhViewDecoder hρ hparty hAP hAinit hZ capA
    (hρR.replyCapOn_absorb dVρ bhNetPort bhViewDecoder hρE .adaptive A.initial _)
  have capHS := (hHSR.liftRight (WordInterface.adaptiveParty party)).replyCapOn
    (absorbAdaptiveAdversary A Z) ∅
  have hreal (κ : ℕ) (z : List Bool) :=
    (adaptiveExec_eq_adaptiveExec_dummy .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d))
      A Z κ z).trans
      (adaptiveExec_compose_dummy .adaptive A.initial ρ (bhOTPChannelSampled F d) hρV
        (.of_erasing rfl) (absorbAdaptiveAdversary A Z) κ z)
  have hideal (κ : ℕ) (z : List Bool) :=
    (congrArg ProbComp.eval (adaptiveExec_compAdaptiveSim .adaptive
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
      (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A Z κ z)).trans
      (eval_adaptiveExec_compose_fsmt_bhOTPSimSampled F d A.initial hρV
        (absorbAdaptiveAdversary A Z) κ z)
  refine ⟨⟨hZ, adaptiveAdversaryCap_compAdaptiveSim capA capHS,
      adaptiveProtocolCap_composeAdaptive .adaptive hρV (.of_erasing rfl)
        (hρR.replyCapOn_absorb dVρ smtBack fsmtVDec hρE .adaptive A.initial _)
        ((fsmtGroupAdaptive_isReachableReplyBounded F hB).replyCapOn_router fsmtVDec rfl
          .adaptive A.initial _)⟩,
    fun z => ⟨isPPT_bhDDHDistinguisher_of_adaptiveEnv F hne hE z,
      fun _ => advantage_composeAdaptive_bhOTPChannelSampled_fsmt_le_ddh F d hρV⟩,
    fun draw hdraw => ⟨isPPT_bhDDHDistinguisherSampled_of_adaptiveEnv F hne hE hdraw, fun κ => by
      dsimp only [Computational.sampled]
      simp_rw [hreal κ, hideal κ]
      exact advantage_bhOTPChannelSampled_fsmt_sampled_le_ddh F d A.initial _ draw κ⟩⟩

/-- DDH-free, steadiness-free closed strict-PPT output law for the untruncated composed execution of
`composeAdaptive ρ (bhOTPChannelSampled F d)` in every `CorruptionMode`, for any `.erasing`,
strict-PPT, reachably reply-bounded hybrid caller `ρ`. -/
theorem isPPT_adaptiveExec_composeAdaptive_bhOTPChannelSampled (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : A.IsPPT (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hcap : AdaptiveAdversaryCap party
      (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) control A Z) :
    IsPPT encBool (fun κ z =>
      adaptiveExec mode (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ z) := by
  let sNet := WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder
  have hE := adaptiveInnerTester_ppt_of_cuts mode bhViewDecoder hρ hparty hA hAinit hZ hcap
    (hρR.replyCapOn_absorb dVρ bhNetPort bhViewDecoder hρE mode A.initial _)
  exact (isPPT_adaptiveExec_bhOTPChannelSampled mode F hd sNet
    (A := adaptiveDummyAdversary A.initial BHNetQ BHNetR) (Machine.isPPTFamily_id _) hAinit hE
    (adaptiveAdversaryCap_dummy smtParty sNet A.initial _)).congr fun _ _ => by
      rw [adaptiveExec_eq_adaptiveExec_dummy mode (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z,
        adaptiveExec_compose_dummy mode A.initial ρ _ (.of_erasing hρE) (.of_erasing rfl)]

/-- DDH-free, steadiness-free closed strict-PPT output law for the untruncated composed ideal
execution of `composeAdaptive ρ (fsmtGroupAdaptive F d)` against
`compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A`, for
any `.erasing`, strict-PPT, reachably reply-bounded hybrid caller `ρ`. -/
theorem isPPT_adaptiveExec_composeAdaptive_fsmtGroupAdaptive_bhOTPSimSampled
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : A.IsPPT (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hcap : AdaptiveAdversaryCap party
      (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) control A Z) :
    IsPPT encBool (fun κ z =>
      adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled F d A.initial)) A) Z κ z) := by
  let sNet := WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder
  have hB := polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd
  have hE := adaptiveInnerTester_ppt_of_cuts .adaptive bhViewDecoder hρ hparty hA hAinit hZ hcap
    (hρR.replyCapOn_absorb dVρ bhNetPort bhViewDecoder hρE .adaptive A.initial _)
  have capS := ((bhOTPSimSampled_isReplyBounded_adaptiveNet F A.initial
    hB).isReachableReplyBounded.liftRight (WordInterface.adaptiveParty smtParty)).replyCapOn
    (adaptiveInnerTester .adaptive ρ A Z) ∅
  exact (isPPT_adaptiveExec_fsmtGroupAdaptive .adaptive F hd sNet
    (bhOTPSimSampled_isPPT_adaptiveNet F hd hAinit) hAinit hE capS).congr fun _ _ => by
      rw [adaptiveExec_compAdaptiveSim,
        eval_adaptiveExec_compose_fsmt_bhOTPSimSampled F d A.initial (.of_erasing hρE)]

end Compose

/-! ### 2. Inline composition non-vacuity and boundary witnesses -/

noncomputable section Witnesses

private def compExD23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev compExUnit : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

private def compExFwd :
    AdaptiveHybridProtocol 2 SmtInput (List Bool) Unit Unit SmtInput (List Bool) Unit where
  machine _ := {
    State := PUnit, init := pure PUnit.unit
    handle
      | .inl q => fun _ => (·, PUnit.unit) <$>
          ProbOracleComp.query (spec := partySpec 2 SmtInput (List Bool)) q
      | .inr _ => fun _ => pure ((), PUnit.unit) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private theorem compExFwd_isPPT : compExFwd.IsPPT smtParty compExUnit smtParty Decoder.unit := by
  let iS := WordInterface.net smtParty
  let eP := encPPTParam 0
  let eCh := encFinite (Unit ⊕ Unit)
  let eReq := encProd eCh encBits
  let eRest := encProd eReq encBits
  let eH := encHandlerCall eP eCh encBits
  have hreq := (ComputableInPolyTime.fst eReq encBits).comp (ComputableInPolyTime.snd eP eRest)
  have hch := (ComputableInPolyTime.fst eCh encBits).comp hreq
  have hw := (ComputableInPolyTime.snd eCh encBits).comp hreq
  have hlim := (by fun_prop : ComputableInPolyTime PPTParam.replyBound eP encUnary).comp
    (ComputableInPolyTime.fst eP eRest)
  let chOf (x : PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool) :=
    let rest := x.2
    let req := rest.1
    req.1
  let wOf (x : PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool) :=
    let rest := x.2
    let req := rest.1
    req.2
  let sOf (x : PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool) :=
    let rest := x.2
    rest.2
  have hL : IsOraclePPTOn eH (encProd encBits encBits) fun x =>
      wordHandle (fun κ _ => compExFwd.machine κ) iS (WordInterface.protocol smtParty compExUnit)
        (fun _ _ => punitWordCodec) x.1 (.inl (), wOf x) (sOf x) :=
    ((iS.isOraclePPTOn_lowerWith_query (input := eH)
        (query := fun x => smtParty.queryDecoder.decode (wOf x)) (limit := fun x => x.1.replyBound)
        (.const ()) (smtParty.queryDecoder.computableInPolyTime.encoding_comp.comp hw) hlim).map
      ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const ([] : List Bool)))).of_eq
      fun x => (Functor.map_map _ _ _).trans <|
        (Functor.map_map (·, PUnit.unit)
          (fun r => (smtParty.reply r.1, ([] : List Bool))) _).symm.trans
          (congrArg _ (ProbOracleComp.lowerWith_map iS x.1.replyBound (·, PUnit.unit) _).symm)
  have hR : IsOraclePPTOn eH (encProd encBits encBits) fun x =>
      wordHandle (fun κ _ => compExFwd.machine κ) iS (WordInterface.protocol smtParty compExUnit)
        (fun _ _ => punitWordCodec) x.1 (.inr (), wOf x) (sOf x) :=
    (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isOraclePPTOn.of_eq
      fun _ => rfl
  refine ⟨{
    machine := {
      codec := fun _ _ => punitWordCodec
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
      normalize := by realize_ppt [punitWordCodec]
      growth := fun _ _ => 0, growth_poly := by growth_poly
      handle := (IsOraclePPTOn.finite_cases (tagEncoding := eCh) (tag := chOf)
        (branch := fun c x => wordHandle (fun κ _ => compExFwd.machine κ) iS
          (WordInterface.protocol smtParty compExUnit) (fun _ _ => punitWordCodec)
          x.1 (c, wOf x) (sOf x))
        hch (fun | .inl () => hL | .inr () => hR)).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      preserve := fun _ _ _ _ hx => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        exact le_rfl }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := by growth_poly
    view_le := fun _ _ _ => le_rfl, onCorrupt_poly := .const []
    corruptGrowth := fun _ => 0, corruptGrowth_poly := by growth_poly
    corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem compExFwd_reachable :
    compExFwd.IsReachableReplyBounded smtParty compExUnit smtParty encUnit := by
  obtain ⟨b, hb, hle⟩ := (WordInterface.net smtParty).exists_polyBounded_reply_take (n := 0)
  refine ⟨b, fun _ _ => True, hb, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => Nat.zero_le _, fun p q _ _ y hy => ?_⟩
  rcases q with q | ⟨⟩
  · dsimp only [compExFwd, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ :=
      (WordInterface.net smtParty).exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    exact ⟨List.take_of_length_le hu ▸ hle p q u, trivial⟩
  · supp_cases hy [compExFwd, StateT.run, ProbOracleComp.lowerWith_pure]
    exact ⟨Nat.zero_le _, trivial⟩

private abbrev compExRaw := WordPort.sum compExUnit (WordPort.sum smtParty bhNetPort)
private abbrev compExView := adaptiveHybridViewDecoder Decoder.unit bhViewDecoder
private noncomputable abbrev compExNet :=
  adaptiveOuterNetPort smtParty compExUnit smtParty bhNetPort Decoder.unit bhViewDecoder
private abbrev compExReal :=
  composeAdaptive compExFwd (bhOTPChannelSampled schnorrDecodableGroups (fun _ => compExD23))
private abbrev compExIdeal :=
  composeAdaptive compExFwd (fsmtGroupAdaptive schnorrDecodableGroups (fun _ => compExD23))

/-- Positive closed non-vacuity for composed `bhOTPChannelSampled` over the active party-forwarding
caller `compExFwd` (order-`11` Schnorr group, `C₁ = {1}`, no DDH assumption): the DDH-free composed
`AdaptiveWitness` and both closed `IsPPT` execution laws hold. -/
private example :
    let F := schnorrDecodableGroups
    let d : ℕ → F.Desc := fun _ => compExD23
    let C₁ : ℕ → Finset (Fin 2) := fun _ => {1}
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool)
      (View := AdaptiveHybridView Unit BHView) C₁ _ _
    let Z : AdaptiveEnvironment 2 SmtInput (List Bool) _ _ := fun _ _ => pure true
    let S := adaptiveHybridSim .adaptive C₁ (bhOTPSimSampled F d C₁)
    AdaptiveWitness .adaptive smtParty compExNet
        (AdaptiveProfile.execCut .adaptive smtParty compExRaw compExView compExNet compExReal)
        (AdaptiveProfile.execCut .adaptive smtParty
          (WordPort.sum compExUnit (WordPort.sum smtParty smtBack))
          (adaptiveHybridViewDecoder Decoder.unit fsmtVDec) compExNet compExIdeal)
        compExReal compExIdeal D S ∧
      IsPPT encBool (fun κ z => adaptiveExec .adaptive compExReal D Z κ z) ∧
      IsPPT encBool (fun κ z =>
        adaptiveExec .adaptive compExIdeal (compAdaptiveSim S D) Z κ z) := by
  intro F d C₁ D Z _
  have hd : ComputableInPolyTime d encUnary F.encDesc := .const compExD23
  have hC₁ : ComputableInPolyTime C₁ encUnary (encFinite (Finset (Fin 2))) := .const {1}
  have hidx := WordPort.computable_partyIndex (n := 2) smtIn
  have hZ : Z.IsPPT smtParty compExNet :=
    (WordInterface.adaptiveExec smtParty compExNet).isOraclePPTOn_lowerWith_pure (.const true)
  have hD : D.IsPPT compExNet compExNet := Machine.isPPTFamily_id _
  have hcap := adaptiveAdversaryCap_dummy smtParty compExNet C₁ Z
  exact ⟨composeAdaptive_bhOTPChannelSampled_execCut_dummy_witness_of_nonempty F hd hC₁
      (fun _ => (Finset.singleton_nonempty 1).ne_empty) rfl compExFwd_reachable,
    isPPT_adaptiveExec_composeAdaptive_bhOTPChannelSampled .adaptive F hd compExNet hidx
      compExFwd_isPPT rfl compExFwd_reachable hD hC₁ hZ hcap,
    isPPT_adaptiveExec_composeAdaptive_fsmtGroupAdaptive_bhOTPSimSampled F hd compExNet hidx
      compExFwd_isPPT rfl compExFwd_reachable hD hC₁ hZ hcap⟩

/-- Composed control-port echo-doubling sharpness, instantiating
`exists_adaptive_control_echoDouble_separation` on `composeAdaptive compExFwd bhOTPChannelSampled`
and verifying ideal `execCut` eligibility of the composed simulator via
`composeAdaptive_bhOTPChannelSampled_execCut_concrete_ddh`. -/
private example :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let d : ℕ → schnorrDecodableGroups.Desc := fun _ => compExD23
    ∃ A Z',
      (AdaptiveProfile.steadyExecCut .adaptive smtParty compExRaw compExView bits
        compExReal).Eligible bits A ∧
      (AdaptiveProfile.execCut .adaptive smtParty
        (WordPort.sum compExUnit (WordPort.sum smtParty smtBack))
        (adaptiveHybridViewDecoder Decoder.unit fsmtVDec) bits compExIdeal).Eligible bits
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled schnorrDecodableGroups d A.initial)) A) ∧
      (AdaptiveProfile.all compExNet).Tests smtParty bits A Z' ∧
      ¬ (AdaptiveProfile.execCut .adaptive smtParty compExRaw compExView bits compExReal).Tests
        smtParty bits A Z' := by
  intro bits d
  obtain ⟨A, Z', _, ⟨hAP, hAinit, hAst⟩, hAll, _, _, _, hNot⟩ :=
    exists_adaptive_control_echoDouble_separation .adaptive smtParty compExRaw compExView
      compExReal (C₀ := fun _ => {1}) (.const {1})
  exact ⟨A, Z', ⟨hAP, hAinit, hAst⟩,
    (composeAdaptive_bhOTPChannelSampled_execCut_concrete_ddh schnorrDecodableGroups
      (.const compExD23) bits (WordPort.computable_partyIndex (n := 2) smtIn)
      compExFwd_isPPT rfl compExFwd_reachable ⟨hAP, hAinit⟩).1, hAll, hNot⟩

/-- Boundary witness showing why `adaptiveComposeDummy_execCut_of_erasing` cannot apply directly
to `bhOTPSimSampled`: on the unreachable state where `st.bh.corrupted = {0}` and
`rs.corrupted = ∅`, `bhOTPSimSampled` skips querying `.corrupt 0`, violating all-states
`AdaptiveAdversary.CorruptSync`. -/
private example :
    ¬ (bhOTPSimSampled schnorrDecodableGroups (fun _ => compExD23) (fun _ => ∅)).CorruptSync
      .adaptive (fun _ => ∅) (fsmtGroupAdaptive schnorrDecodableGroups (fun _ => compExD23)) := by
  rintro ⟨_, hsync⟩
  let st : BHSimState := { bh := { corrupted := {0} } }
  let rs : BHFsmtRS schnorrDecodableGroups (fun _ => compExD23) 0 :=
    { inner := { smt := { secParam := 0 } }, corrupted := ∅, trace := fun _ => [none] }
  let rs₁ := (fsmtGroupAdaptive schnorrDecodableGroups (fun _ => compExD23)).recordSnapshot 0
    (AdaptiveSmtState.backdoor .status rs.inner).2 ∅ rs.trace
  have heq : bhEvalFsmtNet schnorrDecodableGroups (fun _ => compExD23) 0 ∅
      ((((bhOTPSimSampled schnorrDecodableGroups (fun _ => compExD23) (fun _ => ∅)).machine
        0).handle (.corrupt 0)).run st) rs =
      PMF.pure ((AdaptiveNetR.corrupt (some { current := bhViewOf 0 st.bh, history := none }), st),
        rs₁) := by
    dsimp only [bhOTPSimSampled, StateT.run, StateT.mk, bhSimSyncSampled]
    rw [bhEvalFsmtNet_bind, bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor]
    simp [PMF.pure_bind, bhSanitizeState, bhSanitizeOpt, bhSimSyncSenderSampled,
      bhSimSyncRecvSampled, bhSimSyncDeliverSampled, bhSimBodySampled, bhEvalFsmtNet_pure,
      AdaptiveSmtState.backdoor, SmtState.backdoor, st, rs, rs₁]
  have hbad := hsync 0 (.corrupt 0) st rs (Finset.empty_subset _) _
    (heq.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)
  simp only [↓reduceIte, rs₁, AdaptiveProtocol.recordSnapshot, rs] at hbad
  exact (Finset.singleton_nonempty (0 : Fin 2)).ne_empty hbad.symm

end Witnesses

end Cslib.Crypto.Protocols.UC
