/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen

/-!
# Execution-Capped Target Hardening for `UCJointStateCRS`

Advancing `#10521` (and still within the scope of `#1212`, `#8377`, and `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Realize.lean`, the `m`-session
shared-CRS commitment protocol `jucCRSProtocol F d m` emulates
`(fcom.multiSession (Fin m)).toProtocol` from `jucCRSSource m control` into the uncapped target
profile `jucCRSTarget m AdvQ AdvR := Profile.all (fcomMultiIdealNetPort m)`. Because
`jucCRSTarget` imposes no `Computational.ExecCap` (`AdversaryCap` or `ProtocolCap`) on the
untruncated ideal execution, it accepts strict-PPT environment–adversary pairs whose control-port
replies grow exponentially (such as an echo-doubling adversary paired with a linear-round feedback
environment), and does not supply the target-side `ExecCap` premise of
`Computational.Witness.isPPT_ideal_exec` (`#10521`).

This leaf module provides `Computational.Profile.execCut` target hardening for `UCJointStateCRS`:

* `jucCRSProtocolNetPort m`: the unrouted network word port of `jucCRSProtocol F d m`, matching
  `jucCRSRealNetPort m = WordPort.sum (fcomMultiPartyPort m) (jucCRSProtocolNetPort m)`.
* `jucCRSExecCutTarget m control`: the `Computational.Profile.execCut`-hardened ideal target
  profile over `(fcom.multiSession (Fin m)).toProtocol` on
  `(fcomMultiPartyPort m, fcomMultiBackPort m)`.
* `jucCRSExecCutSource m control`: an adversary-independent (on `tester`), group-family- and
  simulator-independent source profile requiring a uniform polynomial-time computable unary bound
  on total per-run `WordInterface.requestCost` over all oracle replies (kept expanded so
  `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import), together with
  `jucCRSExecCutSource_eligible_dummy` and `jucCRSSource_tests_of_execCutSource`.
* `fcomMultiSession_isReplyBounded`, `protocolCap_fcomMultiSession`,
  `tests_jucCRSExecCutTarget_iff`, and `fcom_multiSession_isPPT`: unconditional `3`-bit global
  reply bound, unconditional `ProtocolCap` (reducing `jucCRSExecCutTarget` admission to
  `Environment.IsPPT` and `AdversaryCap`), and uniform strict-PPT certificate for
  `fcom.multiSession (Fin m)`.
* Minimal-hypothesis length-bounded reply and execution caps under
  `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` alone (without requiring
  `ComputableInPolyTime d encUnary F.encDesc`), reusing `jucCRSSim_isReplyBounded` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Certificates.lean` and
  `length_encNat_order_le_elemLenBound_succ` / `polynomiallyBounded_elemLenBound` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DualModeCRS.lean`:
  `execCap_fcomMultiSession_jucCRSSim`, `execCap_fcomMultiSession_compSim_jucCRSSim`,
  `execCap_fcomMultiSession_compSim_jucCRSSim_of_cost`, `protocolCap_jucCRSProtocol`,
  `execCap_jucCRSProtocol`, `execCap_jucCRSProtocol_of_cost`, and
  `tests_profileExecCut_jucCRSProtocol_iff`, plus unconditional
  `adversaryRequestCostBounded_jucCRSSim`.
* `Profile.execCut`-hardened witnesses and emulation under DDH:
  `jucCRSDummyWitness_execCut_of_ddh`, `jucCRSWitness_execCut_of_ddh`, and
  `jucCRS_emulatesOn_execCut_admissible_of_ddh` directly from the weaker source profile
  `jucCRSSource m control`, plus `jucCRS_emulatesOn_execCut_of_ddh` from
  `jucCRSExecCutSource m control` and `jucCRS_emulatesOn_profileExecCut_of_ddh` on matched
  `Profile.execCut` profiles.
* Closed uniform strict-PPT ideal execution output laws (`IsPPT encBool`) without DDH or
  `SteadyAdversaryAdmissible`: `isPPT_ideal_exec_fcomMultiSession`,
  `isPPT_ideal_exec_jucCRS_dummy`, `isPPT_ideal_exec_jucCRS_compSim` (delegating to
  `isPPT_ideal_exec_jucCRS_dummy` via `exec_compSim` and
  `Environment.IsPPT.absorbAdversary_of_reachable`), and `isPPT_ideal_exec_jucCRS_of_cost`.

## Model boundary

Every result lives in this library's fixed-`m` (`m ≥ 1`, `[NeZero m]`), single-committer (`0 → 1`),
single static corruption set `C ⊆ Fin 2`, pull-based, adversary-scheduled, uniform strict-PPT
word-port UC model over one shared local `fcrs` instance and selected-slot authenticated channels,
with approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`). No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Group-order bound from `elemLenBound`:** because `F.encode desc` injects `F.Carrier desc`
  (of cardinality `F.order desc`) into bit strings of length at most `F.elemLenBound desc`, we have
  `F.order desc < 2 ^ (F.elemLenBound desc + 1)` and hence
  `(encNat (F.order desc)).length ≤ F.elemLenBound desc + 1`. Consequently, every `ProtocolCap`,
  `ExecCap`, and `Machine.IsReplyBounded` theorem in this module assumes only
  `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (never `ComputableInPolyTime d encUnary
  F.encDesc`), and holds for arbitrary (even non-computable) group-description schedules `d`.
* **No `SteadyAdversaryAdmissible` or `OutputBounded` restriction:** `jucCRSSource` admits every
  strict-PPT adversary `A` (no `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded`
  condition; `#5293`) and every strict-PPT environment `Z` carrying `Computational.AdversaryCap`.
  Unlike `jucCRSExecCutSource`, `jucCRSSource` also admits environments that forward replies into
  subsequent queries and therefore fail a global all-reply `WordInterface.requestCost` bound.
* **Real protocol strict PPT:** this module gives no `Protocol.IsPPT` certificate for
  `jucCRSProtocol F d m` itself (matching
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Realize.lean`), so it proves
  `Computational.EmulatesOn` rather than `Computational.BoundedEmulation`, and certifies closed
  output-law `IsPPT encBool` on the ideal side only.
* **DDH and auxiliary input:** DDH (`F.DDH (fun n => PMF.pure (d n))`) appears only in the witness
  and `EmulatesOn` theorems, and `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocolNetPort`: unrouted real network `WordPort`
  of `jucCRSProtocol F d m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSExecCutSource`: adversary-independent (on
  `tester`) `WordInterface.requestCost`-bounded source profile for `jucCRSProtocol`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSExecCutTarget`:
  `Computational.Profile.execCut`-hardened ideal target profile for
  `(fcom.multiSession (Fin m)).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSource_tests_of_execCutSource`: eligibility of
  `dummyAdversary` and source-profile inclusion into `jucCRSSource`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.fcomMultiSession_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.protocolCap_fcomMultiSession`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.tests_jucCRSExecCutTarget_iff`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.fcom_multiSession_isPPT`: global reply bound,
  unconditional `ProtocolCap`, target admission characterization, and uniform strict-PPT
  certificate for `fcom.multiSession (Fin m)`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.adversaryRequestCostBounded_jucCRSSim`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.execCap_fcomMultiSession_jucCRSSim`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.execCap_fcomMultiSession_compSim_jucCRSSim`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.execCap_fcomMultiSession_compSim_jucCRSSim_of_cost`:
  simulator request-cost bound and ideal-side `ExecCap` theorems.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.protocolCap_jucCRSProtocol`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.execCap_jucCRSProtocol`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.execCap_jucCRSProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.tests_profileExecCut_jucCRSProtocol_iff`: real-side
  `ProtocolCap`, `ExecCap`, and equivalence of `Profile.execCut` with `jucCRSSource`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSDummyWitness_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSWitness_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRS_emulatesOn_execCut_admissible_of_ddh`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRS_emulatesOn_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRS_emulatesOn_profileExecCut_of_ddh`:
  `Profile.execCut`-hardened witnesses and `Computational.EmulatesOn` under DDH.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.isPPT_ideal_exec_fcomMultiSession`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.isPPT_ideal_exec_jucCRS_dummy`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.isPPT_ideal_exec_jucCRS_compSim`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.isPPT_ideal_exec_jucCRS_of_cost`: closed uniform
  strict-PPT output laws for untruncated ideal execution without DDH or `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  and $\mathcal{F}_{\mathrm{com}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal Cslib.Probability
  Turing.MultiTapeTM

/-! ### 1. Unrouted real network port and execution-capped profiles -/

/-- Library definition (no cited definition): unrouted network word port of `jucCRSProtocol F d m`
combining `jucCRSRawPort m` with the routed shared `fcrs` port (`crsPartyPort 2` and `crsBackPort`),
so `WordPort.sum (fcomMultiPartyPort m) (jucCRSProtocolNetPort m)` is `jucCRSRealNetPort m`. -/
abbrev jucCRSProtocolNetPort (m : ℕ) [NeZero m] :
    WordPort (JucCRSFullNetQ m) CRSCommitFullNetR :=
  WordPort.sum (jucCRSRawPort m)
    (WordPort.sum (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder))

/-- Library definition (no cited definition): group-family-, schedule-, protocol-, simulator-,
adversary- (on `tester`), and corruption-set-independent source profile for `jucCRSProtocol` at
control port `control` (`#10521`, `#5293`). Adversaries are unrestricted strict-PPT machines, and
admitted environments carry a uniform polynomial-time computable unary bound on total per-run
`WordInterface.requestCost` over all oracle replies. -/
@[expose] def jucCRSExecCutSource (m : ℕ) [NeZero m] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR where
  network := jucCRSRealNetPort m
  adversary _ := True
  tester _ _ Z :=
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (fcomMultiPartyPort m) control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut`-hardened ideal target
profile for `(fcom.multiSession (Fin m)).toProtocol` at control port `control` (`#10521`), on
`(fcomMultiPartyPort m, fcomMultiBackPort m)`. Unlike `jucCRSTarget`, it enforces full ideal-side
`Computational.ExecCap` (`AdversaryCap` and `ProtocolCap`) on every admitted test. -/
@[expose] def jucCRSExecCutTarget (m : ℕ) [NeZero m] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.execCut (fcomMultiPartyPort m) (fcomMultiBackPort m) control
    (fcom.multiSession (Fin m)).toProtocol

/-- `dummyAdversary` is eligible in `jucCRSExecCutSource m (jucCRSRealNetPort m)`. -/
theorem jucCRSExecCutSource_eligible_dummy (m : ℕ) [NeZero m] :
    (jucCRSExecCutSource m (jucCRSRealNetPort m)).Eligible (jucCRSRealNetPort m)
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (jucCRSRealNetPort m), trivial⟩

/-- Every test admitted by `jucCRSExecCutSource` for a strict-PPT adversary `A` is also admitted by
`jucCRSSource`, because `A.IsPPT` together with a polynomial-time `WordInterface.requestCost` bound
implies `Computational.AdversaryCap`. -/
theorem jucCRSSource_tests_of_execCutSource (m : ℕ) [NeZero m] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (hA : A.IsPPT (jucCRSRealNetPort m) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR}
    (hZ : (jucCRSExecCutSource m control).Tests (fcomMultiPartyPort m) control A C Z) :
    (jucCRSSource m control).Tests (fcomMultiPartyPort m) control A C Z :=
  ⟨hZ.1, trivial,
    (hA.liftAdversary (party := fcomMultiPartyPort m)).replyCapOn_of_cost C Z hZ.2⟩

/-! ### 2. `fcom.multiSession (Fin m)` reply cap and strict-PPT certificate -/

/-- Every encoded reply of `(fcom.multiSession (Fin m)).toProtocol` on both party and backdoor
ports has at most `3` bits, unconditionally across all states and corruption sets. -/
theorem fcomMultiSession_isReplyBounded (m : ℕ) [NeZero m] :
    Machine.IsReplyBounded (fcom.multiSession (Fin m)).toProtocol WordInterface.empty
      (WordInterface.protocol (fcomMultiPartyPort m) (fcomMultiBackPort m)) :=
  ⟨fun _ => 3, PolyBounded.const 3, fun _ q _ x _ => by
    rcases q with _ | _ <;> exact length_fcomPartyPort_reply_le x.1⟩

/-- `(fcom.multiSession (Fin m)).toProtocol` satisfies `Computational.ProtocolCap` unconditionally
for every ideal adversary `S`, corruption set `C`, and environment `Z` (`#10521`). -/
theorem protocolCap_fcomMultiSession (m : ℕ) [NeZero m] {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR) :
    Computational.ProtocolCap (fcomMultiPartyPort m) (fcomMultiBackPort m)
      (fcom.multiSession (Fin m)).toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (fcomMultiSession_isReplyBounded m).routeCorrupt

/-- Because `protocolCap_fcomMultiSession` holds unconditionally, test admission under
`jucCRSExecCutTarget m control` is equivalent to `Environment.IsPPT` together with
`Computational.AdversaryCap`. -/
theorem tests_jucCRSExecCutTarget_iff (m : ℕ) [NeZero m] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (S : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR) :
    (jucCRSExecCutTarget m control).Tests (fcomMultiPartyPort m) control S C Z ↔
      Z.IsPPT (fcomMultiPartyPort m) control ∧
        Computational.AdversaryCap (fcomMultiPartyPort m) (fcomMultiIdealNetPort m) control
          S C Z := by
  simp only [jucCRSExecCutTarget, Computational.Profile.tests_execCut_iff, Computational.ExecCap,
    protocolCap_fcomMultiSession m S C Z, and_true]

private abbrev MultiComTail (m : ℕ) : Type :=
  Finset (Fin 2) × (Fin m → Option CommitmentState)

private theorem finite_commitmentState : Finite CommitmentState :=
  Finite.of_equiv (Option (Bool × CommitmentPhase))
    { toFun := fun | none => .idle | some (b, ph) => .active b ph
      invFun := fun | .idle => none | .active b ph => some (b, ph)
      left_inv := by rintro (_ | ⟨_, _⟩) <;> rfl
      right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl }

private def multiComEquiv (m : ℕ) :
    MultiSessionState 2 (Fin m) CommitmentState ≃ ℕ × MultiComTail m where
  toFun s := (s.secParam, (s.corrupted, s.sessions))
  invFun p := { secParam := p.1, corrupted := p.2.1, sessions := p.2.2 }
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

private theorem multiCom_lazyStep_eval {m : ℕ} {α : Type} (j : Fin m)
    (step : StateT CommitmentState ProbComp α) (f : CommitmentState → α × CommitmentState)
    (hf : ∀ cs, step.run cs = pure (f cs)) (s : MultiSessionState 2 (Fin m) CommitmentState) :
    (lazySessionStep (pure .idle) step j s.sessions fun ss => { s with sessions := ss }).eval =
      let r := f ((s.sessions j).getD .idle)
      PMF.pure (r.1, { s with sessions := Function.update s.sessions j (some r.2) }) := by
  dsimp only [lazySessionStep]
  cases s.sessions j <;>
    simp only [Option.getD_none, Option.getD_some, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hf]

private theorem multiCom_step_ppt {m : ℕ} [NeZero m] {α : Type} {enc : α ↪ List Bool} [Finite α]
    [Finite (MultiComTail m)] [Nonempty (MultiComTail m)]
    (f : α × MultiComTail m → Option CommitmentOutput × MultiComTail m)
    (g : List Bool × List Bool → α) (hg : ComputableInPolyTime g (encProd encBits encBits) enc) :
    let dec := (Decoder.pair Decoder.unary (Decoder.finite (MultiComTail m))).mapEquiv
      (multiComEquiv m)
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let s := dec.decode p.2
        let r := f (g p, (s.corrupted, s.sessions))
        ((fcomMultiPartyPort m).reply r.1,
          (WordCodec.ofDecoder dec).enc ⟨s.secParam, r.2.1, r.2.2⟩))
      (encProd encBits encBits) (encProd encBits encBits) := by
  intro dec
  have hs : ComputableInPolyTime (fun p : List Bool × List Bool => multiComEquiv m (dec.decode p.2))
      (encProd encBits encBits) (encProd encUnary (encFinite (MultiComTail m))) :=
    (dec.computableInPolyTime.comp (.snd _ _)).of_enc_eq fun _ => rfl
  have harg := hg.prod ((ComputableInPolyTime.snd encUnary _).comp hs)
  have hsec := (ComputableInPolyTime.fst encUnary (encFinite (MultiComTail m))).comp hs
  have h1 := (ComputableInPolyTime.of_finite (encIn := encProd enc (encFinite (MultiComTail m)))
    (encOut := encBits) fun x => (fcomMultiPartyPort m).reply (f x).1).comp harg
  have h2 := (ComputableInPolyTime.of_finite (encIn := encProd enc (encFinite (MultiComTail m)))
    (encOut := encFinite (MultiComTail m)) fun x => (f x).2).comp harg
  exact h1.prod ((hsec.prod h2).of_enc_eq fun _ => rfl)

private theorem multiCom_preserve {m : ℕ} [Finite (MultiComTail m)]
    [Nonempty (MultiComTail m)] {α : Type} (j : Fin m)
    (step : StateT CommitmentState ProbComp α) (f : CommitmentState → α × CommitmentState)
    (hf : ∀ cs, step.run cs = pure (f cs)) (s : MultiSessionState 2 (Fin m) CommitmentState)
    {res : α × MultiSessionState 2 (Fin m) CommitmentState}
    (hres : res ∈ (lazySessionStep (pure .idle) step j s.sessions
      fun ss => { s with sessions := ss }).eval.support) :
    let codec : WordCodec (MultiSessionState 2 (Fin m) CommitmentState) := .ofDecoder
      ((Decoder.pair Decoder.unary (Decoder.finite (MultiComTail m))).mapEquiv (multiComEquiv m))
    (codec.enc res.2).length ≤ (codec.enc s).length + Nat.card (MultiComTail m) := by
  rw [multiCom_lazyStep_eval j step f hf s, PMF.mem_support_pure_iff] at hres
  have hlt : (encFinite (MultiComTail m) (s.corrupted,
      Function.update s.sessions j (some (f ((s.sessions j).getD .idle)).2))).length <
      Nat.card (MultiComTail m) := length_encFinite_lt _
  rw [show res.2 = _ from congrArg Prod.snd hres]
  change (encProd encUnary (encFinite (MultiComTail m)) _).length ≤
    (encProd encUnary (encFinite (MultiComTail m)) _).length + _
  rw [length_encProd, length_encProd]
  dsimp only [multiComEquiv, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  omega

/-- Library infrastructure (no cited result): for every fixed `m ≥ 1`, `fcom.multiSession (Fin m)`
is uniform strict PPT over `fcomMultiPartyPort m` and `fcomMultiBackPort m` in this library's word
model (yielding `(fcom.multiSession (Fin m)).toProtocol.IsPPT` via
`IdealFunctionality.IsPPT.toProtocol`). -/
theorem fcom_multiSession_isPPT (m : ℕ) [NeZero m] :
    (fcom.multiSession (Fin m)).IsPPT (fcomMultiPartyPort m) (fcomMultiBackPort m) := by
  have : Finite CommitmentState := finite_commitmentState
  have : Finite CommitmentInput := finite_commitmentInput
  have : Finite CommitmentBackdoor := finite_commitmentBackdoor
  have : Finite (SubSessionInput (Fin m) CommitmentInput) :=
    Finite.of_equiv (Fin m × CommitmentInput)
      ⟨fun p => ⟨p.1, p.2⟩, fun r => (r.ssid, r.input), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have : Finite (SubSessionBackdoor (Fin m) CommitmentBackdoor) :=
    Finite.of_equiv (Fin m × CommitmentBackdoor)
      ⟨fun p => ⟨p.1, p.2⟩, fun r => (r.ssid, r.query), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have : Nonempty (MultiComTail m) := ⟨(∅, fun _ => none)⟩
  let dec := (Decoder.pair Decoder.unary (Decoder.finite (MultiComTail m))).mapEquiv
    (multiComEquiv m)
  refine ⟨{
    stateCodec := .ofDecoder dec
    init := (show ComputableInPolyTime
        (fun p : ℕ × Finset (Fin 2) => (WordCodec.ofDecoder dec).enc ⟨p.1, p.2, fun _ => none⟩)
        (encProd encUnary (encFinite (Finset (Fin 2)))) encBits from
      ((ComputableInPolyTime.fst encUnary _).prod
        ((ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2)))
          (encOut := encFinite (MultiComTail m)) fun C => (C, fun _ => none)).comp
          (.snd _ _))).of_enc_eq fun _ => rfl).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.multiSession, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_map]
      rfl
    onInput := (multiCom_step_ppt
      (fun x : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) × MultiComTail m =>
        let r := ((x.2.2 x.1.2.ssid).getD .idle).stepInput 0 x.1.1 x.1.2.input
        (r.1, (x.2.1, Function.update x.2.2 x.1.2.ssid (some r.2))))
      (fun p => (fcomMultiPartyPort m).queryDecoder.decode p.1)
      ((fcomMultiPartyPort m).queryDecoder.computableInPolyTime.comp (.fst _ _))).isPPTOn.congr
      fun p => by
        simp only [IdealFunctionality.wordStep, IdealFunctionality.multiSession, fcom, fcomVal,
          StateT.run, ProbComp.eval_map, ProbComp.eval_pure,
          multiCom_lazyStep_eval _ _ _ (fun _ => rfl), PMF.pure_map]
        rfl
    onBackdoor := (multiCom_step_ppt
      (fun x : SubSessionBackdoor (Fin m) CommitmentBackdoor × MultiComTail m =>
        let r := ((x.2.2 x.1.ssid).getD .idle).stepBackdoor x.1.query
        (r.1, (x.2.1, Function.update x.2.2 x.1.ssid (some r.2))))
      (fun p => (fcomMultiBackPort m).queryDecoder.decode p.1)
      ((fcomMultiBackPort m).queryDecoder.computableInPolyTime.comp (.fst _ _))).isPPTOn.congr
      fun p => by
        simp only [IdealFunctionality.wordStep, IdealFunctionality.multiSession, fcom, fcomVal,
          StateT.run, ProbComp.eval_map, ProbComp.eval_pure,
          multiCom_lazyStep_eval _ _ _ (fun _ => rfl), PMF.pure_map]
        rfl
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card (MultiComTail m)
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ s _ hres => multiCom_preserve _ _ _ (fun _ => rfl) s hres
    preserve_onBackdoor := fun _ s _ hres => multiCom_preserve _ _ _ (fun _ => rfl) s hres }⟩

/-! ### 3. Minimal-hypothesis length bounds for `jucCRSSim` and `jucCRSProtocol` -/

private theorem length_jucCRSRealNetPort_reply_of_fits {m : ℕ} [NeZero m]
    (F : PrimeOrderGroupFamily) (desc : F.Desc) {r : JucCRSRoutedR}
    (h : CRSCommitReplyFits (F.elemLenBound desc) (encNat (F.order desc)).length r) :
    ((jucCRSRealNetPort m).reply r).length ≤ 6 * F.elemLenBound desc + 9 :=
  (length_crsCommitRealNetPort_reply_le h).trans (by
    have := length_encNat_order_le_elemLenBound_succ F desc
    omega)

/-- Every activation of `jucCRSSim F d m` makes at most two queries to `fcomMultiIdealNetPort m`,
each of fixed constant encoded length plus one `≤ 2 * m + 9`, so `jucCRSSim F d m` satisfies
`AdversaryRequestCostBounded` unconditionally for every group family `F` and schedule `d`. -/
theorem adversaryRequestCostBounded_jucCRSSim (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) [NeZero m] :
    AdversaryRequestCostBounded (fcomMultiIdealNetPort m) (jucCRSRealNetPort m)
      (jucCRSSim F d m) := by
  let qCost : JucIdealNetQ m → ℕ := fun q => ((fcomMultiIdealNetPort m).query q).length + 1
  have hqLen (q : JucIdealNetQ m) : qCost q ≤ 2 * m + 9 := by
    rcases q with ⟨i, ⟨j, inp⟩⟩ | ⟨j, bd⟩
    · have hi := i.isLt
      have hj := j.isLt
      have hinp : ((valComInputPort Decoder.bool).query inp).length ≤ 2 := by
        rcases inp with (_ | _) | _ | _ <;> decide
      change (false :: encProd (encFinEnum (Fin 2))
        (encProd (encFinEnum (Fin m)) (valComInputPort Decoder.bool).query) (i, (j, inp))).length +
          1 ≤ _
      enc_len [encFinEnum_fin_apply]
    · have hj := j.isLt
      have hbd : (fcomBackPort.query bd).length ≤ 2 := by cases bd <;> decide
      change (true :: encProd (encFinEnum (Fin m)) fcomBackPort.query (j, bd)).length + 1 ≤ _
      enc_len [encFinEnum_fin_apply]
  have hq1 (q : JucIdealNetQ m) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) qCost)
        (queryNet (NetR := JucIdealNetR) q) (2 * m + 9) :=
    (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) qCost) (Sum.inr q)).mono
      (hqLen q)
  refine ⟨fun _ _ => 2 * (2 * m + 9), PolyBounded.const _, fun p req s => ?_⟩
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) qCost) _ _
  rcases (jucCRSRealNetPort m).queryDecoder.decode req with
      _ | ⟨j, _ | _ | c | o⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [jucCRSSim, jucCRSSimWith, StateT.run] <;>
    repeat' first
      | exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | (refine ProbOracleComp.isCostBounded_sample_bind (cost := qCost) fun _ => ?_)
      | (refine ((hq1 _).bind (m := 2 * m + 9) fun _ => ?_).mono (by omega))
      | (refine ((hq1 _).bind (m := 0) fun _ => ?_).mono (by omega))
      | split

/-- Ideal-side `Computational.ExecCap` for `(fcom.multiSession (Fin m)).toProtocol` paired with
`jucCRSSim F d m` whenever `κ ↦ F.elemLenBound (d κ)` is `PolynomiallyBounded`, unconditionally in
the corruption set `C` and environment `Z` (no `Z.IsPPT`, `ComputableInPolyTime d`, or DDH;
`#10521`). -/
theorem execCap_fcomMultiSession_jucCRSSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR) :
    Computational.ExecCap (fcomMultiPartyPort m) (fcomMultiBackPort m) (jucCRSRealNetPort m)
      (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z :=
  ⟨Computational.ReplyCap.of_global Z C
      ((jucCRSSim_isReplyBounded F m hB).liftRight
        (iL := WordInterface.net (fcomMultiPartyPort m))),
    protocolCap_fcomMultiSession m (jucCRSSim F d m) C Z⟩

/-- Ideal-side `Computational.ExecCap` for `(fcom.multiSession (Fin m)).toProtocol` paired with
`compSim (jucCRSSim F d m) A` from `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` and
`Computational.AdversaryCap` on `A` alone (no `A.IsPPT`, `SteadyAdversaryAdmissible`,
`AdversaryRequestCostBounded`, `Z.IsPPT`, `ComputableInPolyTime d`, or DDH; `#10521`). -/
theorem execCap_fcomMultiSession_compSim_jucCRSSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR)
    (hcapA : Computational.AdversaryCap (fcomMultiPartyPort m) (jucCRSRealNetPort m) control
      A C Z) :
    Computational.ExecCap (fcomMultiPartyPort m) (fcomMultiBackPort m) control
      (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A) C Z :=
  ⟨Computational.adversaryCap_compSim (jucCRSSim_isReplyBounded F m hB) hcapA,
    protocolCap_fcomMultiSession m (compSim (jucCRSSim F d m) A) C Z⟩

/-- Cost-based specialization of `execCap_fcomMultiSession_compSim_jucCRSSim` for a strict-PPT
adversary `A` and an environment with a polynomial-time computable unary `WordInterface.requestCost`
bound (no `SteadyAdversaryAdmissible`, `AdversaryRequestCostBounded`, `Z.IsPPT`,
`ComputableInPolyTime d`, or DDH; `#10521`). -/
theorem execCap_fcomMultiSession_compSim_jucCRSSim_of_cost (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (hA : A.IsPPT (jucCRSRealNetPort m) control) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (fcomMultiPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (fcomMultiPartyPort m) (fcomMultiBackPort m) control
      (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A) C Z :=
  execCap_fcomMultiSession_compSim_jucCRSSim F m hB control C Z
    ((hA.liftAdversary (party := fcomMultiPartyPort m)).replyCapOn_of_cost C Z hCost)

private theorem mem_support_closeEval_of_support {α : Type}
    {p : ProbOracleComp OracleSpec.empty α} {x : α} (hx : x ∈ OracleComp.support p) :
    x ∈ (Machine.closeEval p).support := by
  induction p using OracleComp.induction with
  | pure _ =>
    exact Machine.mem_support_closeEval_pure.mpr (OracleComp.eq_of_mem_supportWith_pure hx)
  | query_bind q cont ih =>
    rcases q with k | e
    · obtain ⟨a, _, ha⟩ := OracleComp.mem_supportWith_freeMBind_iff.mp hx
      refine Machine.mem_support_closeEval_bind.mpr ⟨a, ?_, ih a ha⟩
      exact show (ProbComp.unifFin k).eval a ≠ 0 by simp
    · exact e.elim

private theorem fixedCRSMachine_channel_fits (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) (cq : CRSCommitNetQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) {r : JucCRSRoutedR}
    {s' : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState}
    (hm : (r, s') ∈ (Machine.closeEval
      (((fixedCRSMachine F desc crs κ C).handle (.inr (.inr (.inl cq)))).run st)).support) :
    CRSCommitReplyFits (F.elemLenBound desc) (encNat (F.order desc)).length r := by
  cases cq <;> dsimp only [fixedCRSMachine, fixedCRSMachineWith, StateT.run] at hm <;>
    repeat' split at hm
  all_goals
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hm)
    first
      | trivial
      | exact ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩
      | exact length_encNat_mono (Nat.mod_lt _ (F.prime_order desc).pos).le

/-- Single-step reply-length and reachable-state invariant preservation for `jucCRSProtocol`. -/
private theorem jucCRSProtocol_step_fits (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2)) (x s t : ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m)
    (slots : JucCRSState m)
    (hslots : ∀ j : Fin m, fixedCRSInv F (d κ) (crsOfExponents F (d κ) x s t)
      ((slots j).toPair, crsOfExponents F (d κ) x s t))
    (y : JucCRSExecSpec m q × (JucCRSState m × CRSTriple))
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle q).run
      ((slots, crsOfExponents F (d κ) x s t) :
        (corruptRouter C (jucCRSProtocol F d m κ C)).State))).support) :
    ((WordInterface.exec (fcomMultiPartyPort m) (jucCRSRealNetPort m)).reply q y.1).length ≤
        6 * F.elemLenBound (d κ) + 9 ∧
      y.2.2 = crsOfExponents F (d κ) x s t ∧
      ∀ j : Fin m, fixedCRSInv F (d κ) (crsOfExponents F (d κ) x s t)
        ((y.2.1 j).toPair, crsOfExponents F (d κ) x s t) := by
  let crs₀ := crsOfExponents F (d κ) x s t
  let H := jucCRSHybrid F d m
  have hupd (j : Fin m) (s' : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
      (hs' : fixedCRSInv F (d κ) crs₀ (s', crs₀)) (k : Fin m) :
      fixedCRSInv F (d κ) crs₀ ((Function.update slots j (JucCRSSlot.ofPair s') k).toPair, crs₀) :=
    if hk : k = j then by
      simpa only [hk, Function.update_self, JucCRSSlot.toPair, JucCRSSlot.ofPair, Prod.mk.eta]
        using hs'
    else by simpa only [Function.update_of_ne hk] using hslots k
  have hlift {R S : Type} (j : Fin m) (w : R → S) {p} {z : S × (JucCRSState m × CRSTriple)}
      (hz : z ∈ ((evalFcrs (crsSample F d) κ C ((fun a : R × (crsCommitHybridAt F (d κ) κ C).State
        => (a.1, Function.update slots j (JucCRSSlot.ofPair a.2))) <$> p) crs₀).map
        fun ((r, st'), crs') => (w r, (st', crs'))).support) :
      ∃ r s' crs', ((r, s'), crs') ∈ (evalFcrs (crsSample F d) κ C p crs₀).support ∧
        z = (w r, (Function.update slots j (JucCRSSlot.ofPair s'), crs')) := by
    rw [evalFcrs_map, PMF.map_comp, PMF.mem_support_map_iff] at hz
    obtain ⟨⟨⟨r, s'⟩, crs'⟩, hm, rfl⟩ := hz
    exact ⟨r, s', crs', hm, rfl⟩
  rcases q with ⟨i, req⟩ | (⟨i, req⟩ | ⟨j, cq⟩ | sq)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C (jucCRSProtocol F d m κ C) hi req] at hy
      exact Machine.mem_support_closeEval_pure.mp hy ▸
        ⟨(length_fcomPartyPort_reply_le none).trans (by omega), rfl, hslots⟩
    · obtain ⟨r, s', _, hm, rfl⟩ := hlift req.ssid id
        (closeEval_corruptRouter_compose_fcrs_inl_of_notMem H (crsSample F d) κ hi req slots crs₀ ▸
          hy)
      have hs' := (fixedCRS_step_party_notMem F d κ C x s t hi req.input _ (hslots _)).1 _ _ _ hm
      exact ⟨(length_fcomPartyPort_reply_le r).trans (by omega), hs'.1, hupd _ s' ⟨rfl, hs'.2⟩⟩
  · have hstep : Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inr (.inl (i, req)))).run ((slots, crs₀) : _)) = PMF.pure (.inl none, (slots, crs₀)) := by
      by_cases hi : i ∈ C
      · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi, jucCRSProtocol, compose, Machine.comp,
          hybridWrap, jucCRSHybrid, jucCRSHybridAt, crsCommitHybridAt, hi, ↓reduceIte, StateT.run,
          JucCRSSlot.toPair, JucCRSSlot.ofPair, Function.update_eq_self]
      · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    cases (PMF.mem_support_pure_iff _ _).mp (hstep ▸ hy)
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), rfl, hslots⟩
  · obtain ⟨r, s', _, hm, rfl⟩ := hlift j (Sum.inr ∘ Sum.inl)
      (closeEval_corruptRouter_compose_fcrs_net H (crsSample F d) κ C ⟨j, cq⟩ slots crs₀ ▸ hy)
    have hch := fixedCRS_step_channel F d κ C crs₀ (clampCRS_crsOfExponents _ _ x s t) cq _
      (hslots j)
    exact ⟨length_jucCRSRealNetPort_reply_of_fits F (d κ) (fixedCRSMachine_channel_fits F (d κ)
        crs₀ κ C cq _ (hch.2 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hm, rfl⟩)),
      (hch.1 _ _ _ hm).1, hupd j s' ⟨rfl, (hch.1 _ _ _ hm).2⟩⟩
  · cases (PMF.mem_support_pure_iff _ _).mp
      (closeEval_corruptRouter_compose_fcrs_sub H (crsSample F d) κ C sq slots crs₀ ▸ hy)
    refine ⟨length_jucCRSRealNetPort_reply_of_fits F (d κ) ?_, rfl, hslots⟩
    have hb := F.length_encode_le_elemLenBound (d κ)
    rcases sq with ⟨i, ⟨⟩⟩ | ⟨⟩
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, CRSCommitReplyFits]
      exact ⟨hb _, hb _, hb _⟩
    · exact ⟨hb _, hb _, hb _⟩

/-- Real-side `Computational.ProtocolCap` for `jucCRSProtocol F d m` whenever
`κ ↦ F.elemLenBound (d κ)` is `PolynomiallyBounded`, unconditionally across all adversaries `A`,
corruption sets `C`, and environments `Z` (no `A.IsPPT`, `Z.IsPPT`, `AdversaryCap`,
`ComputableInPolyTime d`, or DDH; `#10521`). -/
theorem protocolCap_jucCRSProtocol (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR) :
    Computational.ProtocolCap (fcomMultiPartyPort m) (jucCRSProtocolNetPort m)
      (jucCRSProtocol F d m) A C Z := by
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hB
  refine ⟨fun e => 6 * (c * (e.secParam + 1) ^ k) + 9, by fun_prop, fun e _ o sO s0 hs0 => ?_⟩
  have hinit : (corruptRouter C (jucCRSProtocol F d m e.secParam C)).init.eval =
      (crsSample F d e.secParam).eval.map fun crs =>
        ((JucCRSState.empty m, crs) : (corruptRouter C (jucCRSProtocol F d m e.secParam C)).State)
      := by uc_norm [corruptRouter, jucCRSProtocol, compose, Machine.comp, hybridWrap, jucCRSHybrid,
        jucCRSHybridAt, fcrs, IdealFunctionality.toProtocol, PMF.map]
  obtain ⟨_, hcrs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hinit ▸ hs0)
  obtain ⟨x, s, t, rfl⟩ := mem_support_crsSample hcrs
  refine RepliesFitOn.of_inv (corruptRouter C (jucCRSProtocol F d m e.secParam C))
    WordInterface.empty (WordInterface.exec (fcomMultiPartyPort m) (jucCRSRealNetPort m))
    e.replyBound (6 * (c * (e.secParam + 1) ^ k) + 9)
    (fun st => st.2 = crsOfExponents F (d e.secParam) x s t ∧ ∀ j : Fin m, fixedCRSInv F
      (d e.secParam) (crsOfExponents F (d e.secParam) x s t)
      ((st.1 j).toPair, crsOfExponents F (d e.secParam) x s t))
    (fun q ⟨slots, _⟩ y ⟨hcrs', hslots⟩ hy => by
      subst hcrs'
      have h := jucCRSProtocol_step_fits F d m e.secParam C x s t q slots hslots y
        (mem_support_closeEval_of_support (ProbOracleComp.support_lowerWith_subset _ _ _ hy))
      exact ⟨h.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hck e.secParam)) 9), h.2⟩)
    o (absorbAdversary C A Z e.secParam e.aux)
    (JucCRSState.empty m, crsOfExponents F (d e.secParam) x s t)
    ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩ sO

/-- Real-side `Computational.ExecCap` for `jucCRSProtocol F d m` from
`PolynomiallyBounded fun κ => F.elemLenBound (d κ)` and `Computational.AdversaryCap` on `A` (no
`A.IsPPT`, `SteadyAdversaryAdmissible`, `Z.IsPPT`, `ComputableInPolyTime d`, or DDH; `#10521`). -/
theorem execCap_jucCRSProtocol (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR)
    (hcapA : Computational.AdversaryCap (fcomMultiPartyPort m) (jucCRSRealNetPort m) control
      A C Z) :
    Computational.ExecCap (fcomMultiPartyPort m) (jucCRSProtocolNetPort m) control
      (jucCRSProtocol F d m) A C Z :=
  ⟨hcapA, protocolCap_jucCRSProtocol F m hB A C Z⟩

/-- Cost-based specialization of `execCap_jucCRSProtocol` for a strict-PPT adversary `A` and an
environment with a polynomial-time computable unary `WordInterface.requestCost` bound (no
`SteadyAdversaryAdmissible`, `AdversaryRequestCostBounded`, `Z.IsPPT`, `ComputableInPolyTime d`,
or DDH; `#10521`). -/
theorem execCap_jucCRSProtocol_of_cost (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (hA : A.IsPPT (jucCRSRealNetPort m) control) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (fcomMultiPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (fcomMultiPartyPort m) (jucCRSProtocolNetPort m) control
      (jucCRSProtocol F d m) A C Z :=
  execCap_jucCRSProtocol F m hB control C Z
    ((hA.liftAdversary (party := fcomMultiPartyPort m)).replyCapOn_of_cost C Z hCost)

/-- Whenever `κ ↦ F.elemLenBound (d κ)` is `PolynomiallyBounded`, `Computational.Profile.execCut`
around `jucCRSProtocol F d m` admits the exact same tests as `jucCRSSource m control`. -/
theorem tests_profileExecCut_jucCRSProtocol_iff (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR) :
    (Computational.Profile.execCut (fcomMultiPartyPort m) (jucCRSProtocolNetPort m) control
        (jucCRSProtocol F d m)).Tests (fcomMultiPartyPort m) control A C Z ↔
      (jucCRSSource m control).Tests (fcomMultiPartyPort m) control A C Z := by
  simp only [Computational.Profile.tests_execCut_iff, Computational.ExecCap, jucCRSSource,
    Computational.Profile.tests_withAdversaryCap_iff, Computational.Profile.tests_all_iff,
    protocolCap_jucCRSProtocol F m hB A C Z, and_true]
  rfl

/-! ### 4. `Profile.execCut`-hardened witnesses and `EmulatesOn` under DDH -/

/-- `Computational.Profile.execCut`-hardened dummy-adversary witness for `jucCRSProtocol F d m`
realizing `(fcom.multiSession (Fin m)).toProtocol` under DDH (`#10521`, `#1212`, `#8377`, `#5293`;
static-corruption, fixed-`m`, single-committer, pull-based word-port UC, not ITM UC
[Canetti2020]). Keeps the full source profile `jucCRSSource m (jucCRSRealNetPort m)` (all
strict-PPT environments by `jucCRSSource_tests_dummy`). -/
theorem jucCRSDummyWitness_execCut_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness (fcomMultiPartyPort m) (jucCRSRealNetPort m)
      (jucCRSSource m (jucCRSRealNetPort m)) (jucCRSExecCutTarget m (jucCRSRealNetPort m))
      (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) (jucCRSSim F d m) :=
  let hB := polynomiallyBounded_elemLenBound F hd
  (jucCRSDummyWitness_of_ddh F m hd hddh).mono id (fun _ _ hZ => hZ)
    fun C Z hZ _ => ⟨hZ.1, execCap_fcomMultiSession_jucCRSSim F m hB C Z⟩

/-- `Computational.Profile.execCut`-hardened witness for any `jucCRSSource`-eligible (i.e.,
arbitrary strict-PPT, no `SteadyAdversaryAdmissible`) adversary `A`, pairing `A` with
`compSim (jucCRSSim F d m) A` into `jucCRSExecCutTarget m control` under DDH (`#10521`, `#1212`,
`#8377`, `#5293`; not `BoundedEmulation` or ITM UC [Canetti2020]). -/
theorem jucCRSWitness_execCut_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
    (hA : (jucCRSSource m control).Eligible control A) :
    Computational.Witness (fcomMultiPartyPort m) control
      (jucCRSSource m control) (jucCRSExecCutTarget m control)
      (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol A
      (compSim (jucCRSSim F d m) A) :=
  let hB := polynomiallyBounded_elemLenBound F hd
  (jucCRSWitness_of_ddh F m hd control hddh A hA).mono id (fun _ _ hZ => hZ)
    fun C Z hZ _ => ⟨hZ.1, execCap_fcomMultiSession_compSim_jucCRSSim F m hB control C Z hZ.2.2⟩

/-- `Computational.Profile.execCut`-hardened `Computational.EmulatesOn` of
`(fcom.multiSession (Fin m)).toProtocol` by `jucCRSProtocol F d m` under DDH, directly from
`jucCRSSource m control` (arbitrary strict-PPT adversaries, `AdversaryCap` environments, all four
static corruption sets `C ⊆ Fin 2`; `#10521`, `#1212`, `#8377`, `#5293`; not `BoundedEmulation` or
ITM UC [Canetti2020]). -/
theorem jucCRS_emulatesOn_execCut_admissible_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn (fcomMultiPartyPort m) control
      (jucCRSSource m control) (jucCRSExecCutTarget m control)
      (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol :=
  fun A hA => ⟨compSim (jucCRSSim F d m) A, jucCRSWitness_execCut_of_ddh F m hd control hddh A hA⟩

/-- `Computational.Profile.execCut`-hardened `Computational.EmulatesOn` from the
adversary-independent (on `tester`) request-cost source profile `jucCRSExecCutSource m control` to
`jucCRSExecCutTarget m control` under DDH (`#10521`, `#1212`, `#8377`, `#5293`; same model boundary
as `jucCRS_emulatesOn_execCut_admissible_of_ddh`). -/
theorem jucCRS_emulatesOn_execCut_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn (fcomMultiPartyPort m) control
      (jucCRSExecCutSource m control) (jucCRSExecCutTarget m control)
      (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol :=
  (jucCRS_emulatesOn_execCut_admissible_of_ddh F m hd control hddh).mono (fun _ hA => hA)
    (fun _ hS => hS)
    (fun _ hA C _ hZ => jucCRSSource_tests_of_execCutSource m control hA.1 C hZ)
    (fun _ _ _ _ _ _ _ hT => hT)

/-- `Computational.EmulatesOn` on matched `Computational.Profile.execCut` profiles for both
`jucCRSProtocol F d m` and `(fcom.multiSession (Fin m)).toProtocol` under DDH (`#10521`, `#1212`,
`#8377`, `#5293`; `Protocol.IsPPT` for `jucCRSProtocol` is left outside this module, so this is
not `Computational.BoundedEmulation` or ITM UC [Canetti2020]). -/
theorem jucCRS_emulatesOn_profileExecCut_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn (fcomMultiPartyPort m) control
      (Computational.Profile.execCut (fcomMultiPartyPort m) (jucCRSProtocolNetPort m) control
        (jucCRSProtocol F d m))
      (jucCRSExecCutTarget m control)
      (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol :=
  let hB := polynomiallyBounded_elemLenBound F hd
  (jucCRS_emulatesOn_execCut_admissible_of_ddh F m hd control hddh).mono (fun _ hA => hA)
    (fun _ hS => hS)
    (fun _ _ C _ hZ => (tests_profileExecCut_jucCRSProtocol_iff F m hB control _ C _).mp hZ)
    (fun _ _ _ _ _ _ _ hT => hT)

/-! ### 5. Closed uniform strict-PPT ideal execution output laws -/

/-- For any strict-PPT ideal adversary `S`, strict-PPT environment `Z`, and static corruption set
`C` satisfying `Computational.AdversaryCap`, the output law (`ProbComp.eval`) of the untruncated
ideal execution of `(fcom.multiSession (Fin m)).toProtocol` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)` (`#10521`). -/
theorem isPPT_ideal_exec_fcomMultiSession (m : ℕ) [NeZero m] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {S : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) AdvQ AdvR}
    (hS : S.IsPPT (fcomMultiIdealNetPort m) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR}
    (hZ : Z.IsPPT (fcomMultiPartyPort m) control)
    (hcapS : Computational.AdversaryCap (fcomMultiPartyPort m) (fcomMultiIdealNetPort m) control
      S C Z) :
    IsPPT encBool (fun κ z => exec (fcom.multiSession (Fin m)).toProtocol S C Z κ z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (fcomMultiInputPort m))
    (fcom_multiSession_isPPT m).toProtocol hS hZ C hcapS
    (protocolCap_fcomMultiSession m S C Z)

/-- Closed uniform strict-PPT output law for the untruncated ideal execution of
`(fcom.multiSession (Fin m)).toProtocol` with `jucCRSSim F d m` and any strict-PPT environment `Z`
(no DDH or `AdversaryCap` hypothesis; `#10521`). -/
theorem isPPT_ideal_exec_jucCRS_dummy (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR}
    (hZ : Z.IsPPT (fcomMultiPartyPort m) (jucCRSRealNetPort m)) :
    IsPPT encBool (fun κ z => exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z)
      :=
  isPPT_ideal_exec_fcomMultiSession m (jucCRSRealNetPort m) (jucCRSSim_isPPT F m hd) C hZ
    (execCap_fcomMultiSession_jucCRSSim F m (polynomiallyBounded_elemLenBound F hd) C Z).1

/-- Closed uniform strict-PPT output law for the untruncated ideal execution of
`(fcom.multiSession (Fin m)).toProtocol` with `compSim (jucCRSSim F d m) A`, for any strict-PPT
adversary `A` and strict-PPT environment `Z` satisfying `Computational.AdversaryCap` — with no DDH,
`SteadyAdversaryAdmissible`, or `AdversaryRequestCostBounded` hypothesis (`#10521`). Proved by
absorbing `A` into `Z` via `exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable` and
applying `isPPT_ideal_exec_jucCRS_dummy`. -/
theorem isPPT_ideal_exec_jucCRS_compSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (hA : A.IsPPT (jucCRSRealNetPort m) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR}
    (hZ : Z.IsPPT (fcomMultiPartyPort m) control)
    (hcapA : Computational.AdversaryCap (fcomMultiPartyPort m) (jucCRSRealNetPort m) control
      A C Z) :
    IsPPT encBool (fun κ z => exec (fcom.multiSession (Fin m)).toProtocol
      (compSim (jucCRSSim F d m) A) C Z κ z) :=
  (isPPT_ideal_exec_jucCRS_dummy F m hd C (hZ.absorbAdversary_of_reachable hA C hcapA)).congr
    fun κ z => by rw [exec_compSim]

/-- Cost-based specialization of `isPPT_ideal_exec_jucCRS_compSim` for any strict-PPT adversary `A`
and `jucCRSExecCutSource`-admitted test `(C, Z)` (no DDH, `SteadyAdversaryAdmissible`, or
`AdversaryRequestCostBounded` hypothesis; `#10521`). -/
theorem isPPT_ideal_exec_jucCRS_of_cost (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (m : ℕ) [NeZero m] (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR}
    (hA : A.IsPPT (jucCRSRealNetPort m) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR}
    (hZ : (jucCRSExecCutSource m control).Tests (fcomMultiPartyPort m) control A C Z) :
    IsPPT encBool (fun κ z => exec (fcom.multiSession (Fin m)).toProtocol
      (compSim (jucCRSSim F d m) A) C Z κ z) :=
  isPPT_ideal_exec_jucCRS_compSim F m hd control hA C hZ.1
    (jucCRSSource_tests_of_execCutSource m control hA C hZ).2.2

end Cslib.Crypto.Protocols.UC.JointStateCRS
