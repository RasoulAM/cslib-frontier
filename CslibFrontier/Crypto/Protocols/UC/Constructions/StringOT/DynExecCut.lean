/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.Negligible

/-!
# Execution-Capped UC Emulation for Dynamic Multi-Session String OT over Bit OT

`StringOT.DynWordRealize` emulates both the word-state dynamic multi-session fixed-length string-OT
ideal endpoint `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` and the
function-state multi-session ideal functionality `((fotFixedLen len).multiSession SID).toProtocol`
by `dynStringOTWordProtocol SID len` directly over nested dynamic-SID 1-out-of-2 bit OT
(`fot Bool`), using the source profile `dynStringOTSource` (`dynComposeSource`). That source profile
couples environment admission to the adversary (via `Computational.AdversaryCap`) and requires
separate polynomial call budgets (`Adversary.PolyBounded` and `Environment.PolyBounded`), and
`DynWordRealize` exposes only existential `EmulatesOn` statements into
`Computational.Profile.execCut` without designated witnesses or closed-execution PPT laws
(`#10521`, `#1212`).

This module introduces the adversary- and simulator-independent source profile
`dynStringOTExecCutSource`, pairs it with the `Computational.Profile.execCut` targets
`dynStringOTExecCutTarget` and `dynStringOTMultiExecCutTarget`, proves premise-minimal
`Computational.ExecCap` under `Cslib.PolynomiallyBounded len` alone, supplies designated dummy and
general-adversary `Computational.Witness` and `Computational.EmulatesOn` theorems for both ideal
endpoints, and certifies uniform closed strict-PPT output laws (`IsPPT encBool`) for the
untruncated executions across all four static corruption sets.

## Where the caps come from

* **Ideal `ProtocolCap` (under `Cslib.PolynomiallyBounded len` alone).** Reuses
  `protocolCap_composeDynWord_fotFixedLen` and `protocolCap_multiSession_fotFixedLen` from
  `StringOT.DynWordRealize`, which discharge `Computational.ProtocolCap` via `RepliesFitOn.of_inv`
  from the reachable-state `FixedLenOTWf` invariant under `Cslib.PolynomiallyBounded len` alone (no
  `ComputableInPolyTime len`, `AdversaryRequestCostBounded`, or environment cost premise).
  Conversely, `Cslib.PolynomiallyBounded len` is sharp because a constant-cost interactive run
  delivers a `len κ`-bit string.
* **`AdversaryCap` and `dynStringOTExecCutSource`.** Because strict-PPT certificates bound replies
  only relative to request and state lengths, an environment feeding replies back as queries can
  double reply lengths per round (violating `AdversaryCap`). `dynStringOTExecCutSource` therefore
  requires a polynomial-time computable unary bound on the environment's total
  `WordInterface.requestCost` (strictly a condition on `Z`, with no `Environment.PolyBounded`) and
  retains only `AdversaryRequestCostBounded` on adversaries (neither `SteadyAdversaryAdmissible`
  nor `Adversary.PolyBounded`). `Machine.IsPPTFamily.replyCapOn_of_cost` then discharges
  `AdversaryCap` for every strict-PPT adversary or simulator.
* **Real `ExecCap` (under `Cslib.PolynomiallyBounded len` alone).**
  `dynStringOTWordProtocol_isReplyBounded` gives global reply bounds on the real protocol, so
  `execCap_dynStringOTWordProtocol_of_cost` requires only `Cslib.PolynomiallyBounded len`,
  `Adversary.IsPPT`, and the environment cost bound (no `ComputableInPolyTime len` or
  `AdversaryRequestCostBounded A`).
* **Asymptotic closeness without `PolyBounded`.** `AdversaryCap` yields `Environment.IsPPT` for
  `absorbAdversary C A Z` via `Environment.IsPPT.absorbAdversary_of_reachable`, and
  `Computational.exists_polyRuntimeSchedule` feeds it into `dynStringOTWord_concreteWitness_runtime`
  and `dynStringOTWord_multiSession_concreteWitness_runtime` against `dummyAdversary`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's pull-based, fixed-two-party, depth-1
dynamic-SID (nested once over `stringOTWordProtocol`'s inner `ℕ`-indexed `fot Bool` sessions),
static-corruption (`C : Finset (Fin 2)`), uniform strict-PPT word-port UC model with zero
computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. Remaining restrictions:

* **Inline authenticated `0 → 1` channel (`#1212`) and `Unit` outer network port:** inherited from
  `stringOTHybrid` and `dynStringOTForward`; ciphertext delivery is modeled inline on `StringOTNetQ`
  rather than factored over `fauth`, and the outer network port is `Unit` rather than `Empty`.
* **Adversaries (`#5293`):** `dynStringOTExecCutSource` restricts general adversaries to
  `AdversaryRequestCostBounded` (strictly weaker than `SteadyAdversaryAdmissible` and
  `dynStringOTSource`); `execCap_dynStringOTWordProtocol_of_cost` and
  `isPPT_real_exec_dynStringOTWord_execCut` require only `Adversary.IsPPT`.
* **Environments (`#10521`):** `dynStringOTExecCutSource` requires a uniform polynomial-time
  computable unary bound on `Z`'s total `WordInterface.requestCost` over all oracle replies,
  excluding iterative reply-feedback environments.
* **Length schedule `len`:** all three `execCap_*_of_cost` theorems require only
  `Cslib.PolynomiallyBounded len`. The witnesses, `EmulatesOn`, and closed-execution `IsPPT`
  theorems require `ComputableInPolyTime len encUnary encUnary`.
* **Closed ideal execution laws:** `isPPT_ideal_exec_dynStringOTWord_execCut`,
  `isPPT_real_exec_dynStringOTWord_execCut`, and `isPPT_multiIdeal_exec_dynStringOTWord_execCut` all
  cover all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`; for
  `((fotFixedLen len).multiSession SID)` (whose state `SID → Option FixedLenOTState` carries no
  `WordCodec` for infinite `SID`), `isPPT_multiIdeal_exec_dynStringOTWord_execCut` transfers
  `IsPPT encBool` from `isPPT_ideal_exec_dynStringOTWord_execCut` along
  `eval_exec_dynStringOTWordSim_eq`.
* **Auxiliary input:** `Computational.Close` quantifies over uniform strict-PPT samplers
  (`IsPPTOn encUnary encBits`) rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynStringOTExecCutSource`: adversary- and simulator-independent source
  profile requiring `AdversaryRequestCostBounded` on adversaries and a polynomial-time unary
  `WordInterface.requestCost` bound on environments.
* `Cslib.Crypto.Protocols.UC.dynStringOTExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.dynStringOTMultiExecCutTarget`: `Computational.Profile.execCut`
  targets for the word-state and `IdealFunctionality.multiSession` ideal endpoints.

## Main results

* `Cslib.Crypto.Protocols.UC.dynStringOTExecCutSource_eligible_dummy`: `dummyAdversary` eligibility.
* `Cslib.Crypto.Protocols.UC.execCap_dynStringOTIdeal_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_dynStringOTMultiIdeal_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_dynStringOTWordProtocol_of_cost`: ideal- and real-side
  `Computational.ExecCap` under `Cslib.PolynomiallyBounded len` alone.
* `Cslib.Crypto.Protocols.UC.dynStringOTWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_emulatesOn_execCut_admissible`: `Profile.execCut`
  witnesses and `Computational.EmulatesOn` for the word-state ideal endpoint.
* `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_emulatesOn_execCut_admissible`:
  `Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `((fotFixedLen len).multiSession SID)`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_dynStringOTWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_dynStringOTWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_multiIdeal_exec_dynStringOTWord_execCut`: uniform closed
  strict-PPT output laws for the untruncated executions across all four static corruption sets.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC realization and dynamic multi-session composition context, adapted here to this library's
  pull-based strict-PPT word-port framework.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], Section 3:
  multi-session extension `IdealFunctionality.multiSession`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped profiles -/

section Profiles

variable {SID : Type} {encSID : SID ↪ List Bool}

/-- Library definition (no cited definition): execution-capped source profile for
`dynStringOTWordProtocol SID len` over control port `control` (`#1212`, `#5293`, `#10521`). Uses
`dynStringOTRoutedNetPort dSID`, restricts adversaries to `AdversaryRequestCostBounded` (requiring
neither `SteadyAdversaryAdmissible.steady` nor `Adversary.PolyBounded`), and restricts environments
to those whose total `WordInterface.requestCost` on
`WordInterface.exec (dynStringOTPartyPort dSID) control` is bounded by a polynomial-time computable
unary function of `(1^κ, z)`, independently of the adversary, simulator, protocol, or corruption
set. -/
@[expose] noncomputable def dynStringOTExecCutSource {AdvQ AdvR : Type}
    (dSID : Decoder encSID) (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR where
  network := dynStringOTRoutedNetPort dSID
  adversary A := AdversaryRequestCostBounded (dynStringOTRoutedNetPort dSID) control A
  tester _ _ Z := ∃ B : ℕ × List Bool → ℕ,
    ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut` target for the
strict-PPT word-state ideal endpoint
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` at control port `control`
(`#1212`, `#10521`). -/
@[expose] noncomputable def dynStringOTExecCutTarget [DecidableEq SID] (dSID : Decoder encSID)
    (len : ℕ → ℕ) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR :=
  Computational.Profile.execCut (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)
    control (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)

/-- Library definition (no cited definition): `Computational.Profile.execCut` target for
`((fotFixedLen len).multiSession SID).toProtocol` at control port `control` (`#1212`, `#10521`). -/
@[expose] def dynStringOTMultiExecCutTarget [DecidableEq SID] (dSID : Decoder encSID)
    (len : ℕ → ℕ) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR :=
  Computational.Profile.execCut (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID)
    control ((fotFixedLen len).multiSession SID).toProtocol

/-- `dummyAdversary` is unconditionally eligible under `dynStringOTExecCutSource` at control port
`dynStringOTRoutedNetPort dSID`. -/
theorem dynStringOTExecCutSource_eligible_dummy (dSID : Decoder encSID) :
    let outer := dynStringOTRoutedNetPort dSID
    (dynStringOTExecCutSource dSID outer).Eligible outer (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _, (steadyAdversaryAdmissible_dummy 2 _).requestCostBounded⟩

end Profiles

/-! ### 2. Premise-minimal ideal and real `Computational.ExecCap` -/

section ExecutionCaps

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
simulator `S` carries full `Computational.ExecCap` against the word-state ideal endpoint
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` whenever `len` is
polynomially bounded (no `ComputableInPolyTime len` or `AdversaryRequestCostBounded S` assumption
is required, `#10521`). -/
theorem execCap_dynStringOTIdeal_of_cost (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)) control)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID) control
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) S C Z :=
  ⟨(hS.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hcost,
    protocolCap_composeDynWord_fotFixedLen dSID hlen S C Z⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
simulator `S` carries full `Computational.ExecCap` against
`((fotFixedLen len).multiSession SID).toProtocol` whenever `len` is polynomially bounded (no
`ComputableInPolyTime len` or `AdversaryRequestCostBounded S` assumption is required, `#10521`). -/
theorem execCap_dynStringOTMultiIdeal_of_cost (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR}
    (hS : S.IsPPT (dynStringOTMultiIdealNetPort dSID) control)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID) control
      ((fotFixedLen len).multiSession SID).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hcost,
    protocolCap_multiSession_fotFixedLen dSID hlen S C Z⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
adversary `A` carries full `Computational.ExecCap` against the real protocol
`dynStringOTWordProtocol SID len` whenever `len` is polynomially bounded (no
`ComputableInPolyTime len` or `AdversaryRequestCostBounded A` assumption is required, `#10521`). -/
theorem execCap_dynStringOTWordProtocol_of_cost (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (dynStringOTPartyPort dSID) (dynStringOTRealNetPort dSID) control
      (dynStringOTWordProtocol SID len) A C Z :=
  ⟨(hA.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hcost,
    Computational.ReplyCap.of_global (absorbAdversary C A Z) C
      (dynStringOTWordProtocol_isReplyBounded dSID hlen).routeCorrupt⟩

end ExecutionCaps

/-! ### 3. Emulation into the execution-capped targets -/

section Emulation

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

omit [DecidableEq SID] in
private theorem dummy_runtimeAdversary (dSID : Decoder encSID) (len : ℕ → ℕ) :
    let outer := dynStringOTRoutedNetPort dSID
    let cap := dynStringOTReplyCap len
    (dynStringOTRuntimeSource dSID outer (fun _ => 1) cap cap).adversary
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _,
    (steadyAdversaryAdmissible_dummy 2 _).requestCostBounded,
    fun κ C' => by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C',
    Machine.repliesWithin_id _ _⟩

private theorem close_of_runtime_dummy (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {NQ NR : Type}
    (F : Protocol 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR)
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
    (hbound : ∀ (κ : ℕ) (b : Computational.RuntimeBudget) (C : Finset (Fin 2))
        (Z' : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
          (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
          (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
        (draw : Computational.Sampler),
      (dynStringOTRuntimeSource dSID (dynStringOTRoutedNetPort dSID) (fun _ => 1)
        (dynStringOTReplyCap len) (dynStringOTReplyCap len)).tester κ b
          (dummyAdversary 2 _ _) C Z' draw →
      Game.advantage
        (Computational.sampled (exec (dynStringOTWordProtocol SID len)
          (dummyAdversary 2 _ _) C Z') draw κ)
        (Computational.sampled (exec F (compSim S (dummyAdversary 2 _ _)) C Z') draw κ) ≤
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) 1) 1 + 1 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (dynStringOTPartyPort dSID) control)
    (hcapA : Computational.AdversaryCap (dynStringOTPartyPort dSID) (dynStringOTRoutedNetPort dSID)
      control A C Z) :
    Computational.Close (exec (dynStringOTWordProtocol SID len) A C Z)
      (exec F (compSim S A) C Z) := by
  intro draw hdraw
  have hZ' := hZ.absorbAdversary_of_reachable hA C hcapA
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ' hdraw
    (dynStringOTReplyCap len) (dynStringOTReplyCap_polynomiallyBounded hlen.polynomiallyBounded)
  have _ := hpoly.env_poly.steps_poly
  have hle : ∀ κ, Game.advantage
      (Computational.sampled (exec (dynStringOTWordProtocol SID len) A C Z) draw κ)
      (Computational.sampled (exec F (compSim S A) C Z) draw κ) ≤
      ((ucAbsorbBound (ucAbsorbBound (2 * (budget κ).env.steps) 1) 1 + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := fun κ => by
    have hL : Computational.sampled (exec (dynStringOTWordProtocol SID len) A C Z) draw κ =
        Computational.sampled (exec (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _) C
          (absorbAdversary C A Z)) draw κ :=
      congrArg (PMF.bind _) (funext fun z => by rw [exec_eq_exec_dummy])
    have hR : Computational.sampled (exec F (compSim S A) C Z) draw κ =
        Computational.sampled (exec F (compSim S (dummyAdversary 2 _ _)) C
          (absorbAdversary C A Z)) draw κ :=
      congrArg (PMF.bind _) (funext fun z => by
        rw [exec_compSim, exec_compSim, absorbAdversary_dummy])
    rw [hL, hR]
    exact hbound κ (budget κ) C (absorbAdversary C A Z) draw ⟨trivial, hcap κ, hrun κ⟩
  negligible [ucAbsorbBound] using hle

omit [DecidableEq SID] in
private theorem close_of_compSim_dummy {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {P : Protocol 2 In Out NQ₁ NR₁} {F : Protocol 2 In Out NQ₂ NR₂}
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁) (RoutedNetQ 2 In NQ₂)
      (RoutedNetR Out NR₂)} {C : Finset (Fin 2)}
    {Z : Environment 2 In Out (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    (h : Computational.Close (exec P (dummyAdversary 2 _ _) C Z)
      (exec F (compSim S (dummyAdversary 2 _ _)) C Z)) :
    Computational.Close (exec P (dummyAdversary 2 _ _) C Z) (exec F S C Z) :=
  fun draw hdraw => by
    simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using h draw hdraw

/-- Intermediate step of `#1212` (same restrictions as `dynStringOTWord_execCut_dummy_witness`, plus
`AdversaryRequestCostBounded` `#5293` and the environment `requestCost` bound `#10521`):
`compSim (dynHybridSimWord (stringOTSimWord len)) A` simulates every
`dynStringOTExecCutSource`-eligible adversary `A` across all four static corruption sets and
carries full `Computational.ExecCap` into `dynStringOTExecCutTarget`. -/
theorem dynStringOTWord_execCut_admissible_witness (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) :
    Computational.Witness (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
      A (compSim (dynHybridSimWord (stringOTSimWord len)) A) where
  eligible := ⟨isPPT_compSim_dynHybridSimWord dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) (stringOTSimWord_isPPT hlen)
    (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded) hA.1 hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTIdeal_of_cost dSID hlen.polynomiallyBounded
    (isPPT_compSim_dynHybridSimWord dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (stringOTSimWord_isPPT hlen)
      (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded) hA.1 hA.2) C Z hZ.2⟩
  close C Z hZ :=
    have wC := dynStringOTWord_concreteWitness_runtime dSID hlen (dynStringOTRoutedNetPort dSID)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (dummy_runtimeAdversary dSID len)
    close_of_runtime_dummy dSID hlen _ _ wC.bound control hA.1 C hZ.1
      ((hA.1.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hZ.2)

/-- Intermediate step of `#1212` (not `Computational.BoundedEmulation`, `Computational.Realizes`, or
ITM UC [Canetti2020]; pull-based depth-1 dynamic-SID word-port model over nested `fot Bool` with
inline authenticated ciphertext channel and `Unit` outer network port):
`dynHybridSimWord (stringOTSimWord len)` simulates `dummyAdversary` against
`dynStringOTWordProtocol SID len` and carries full `Computational.ExecCap` into
`dynStringOTExecCutTarget` (`#10521`). -/
theorem dynStringOTWord_execCut_dummy_witness (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := dynStringOTRoutedNetPort dSID
    Computational.Witness (dynStringOTPartyPort dSID) outer
      (dynStringOTExecCutSource dSID outer)
      (dynStringOTExecCutTarget dSID len outer)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSimWord (stringOTSimWord len)) where
  eligible := ⟨(stringOTSimWord_isPPT hlen).dynHybridSimWord dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit), trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTIdeal_of_cost dSID hlen.polynomiallyBounded
    ((stringOTSimWord_isPPT hlen).dynHybridSimWord dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)) C Z hZ.2⟩
  close C Z hZ := close_of_compSim_dummy
    ((dynStringOTWord_execCut_admissible_witness dSID hlen _
      (dynStringOTExecCutSource_eligible_dummy dSID)).close C Z hZ)

/-- Intermediate step of `#1212` (neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]; restricted to `AdversaryRequestCostBounded`
`#5293` and environments with polynomial-time unary `requestCost` `#10521`): uniform strict-PPT
emulation of `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` by
`dynStringOTWordProtocol SID len` directly over nested dynamic-SID `fot Bool` into
`dynStringOTExecCutTarget`, for every static corruption set `C : Finset (Fin 2)` and every control
port. -/
theorem dynStringOTWord_emulatesOn_execCut_admissible (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) :=
  fun _ hA => ⟨_, dynStringOTWord_execCut_admissible_witness dSID hlen control hA⟩

/-- Intermediate step of `#1212` (same restrictions as `dynStringOTWord_execCut_admissible_witness`,
targeting the function-state `IdealFunctionality.multiSession`):
`compSim (dynStringOTWordSim SID len) A` simulates every `dynStringOTExecCutSource`-eligible
adversary `A` across all four static corruption sets and carries full `Computational.ExecCap` into
`dynStringOTMultiExecCutTarget` (`#10521`). -/
theorem dynStringOTWord_multiSession_execCut_admissible_witness (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) :
    Computational.Witness (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTMultiExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol
      A (compSim (dynStringOTWordSim SID len) A) where
  eligible := ⟨isPPT_compSim_dynStringOTWordSim dSID hlen hA.1 hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTMultiIdeal_of_cost dSID hlen.polynomiallyBounded
    (isPPT_compSim_dynStringOTWordSim dSID hlen hA.1 hA.2) C Z hZ.2⟩
  close C Z hZ :=
    have wC := dynStringOTWord_multiSession_concreteWitness_runtime dSID hlen
      (dynStringOTRoutedNetPort dSID) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (dummy_runtimeAdversary dSID len)
    close_of_runtime_dummy dSID hlen _ _ wC.bound control hA.1 C hZ.1
      ((hA.1.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hZ.2)

/-- Intermediate step of `#1212` (same restrictions as `dynStringOTWord_execCut_dummy_witness`,
targeting the function-state `IdealFunctionality.multiSession`): `dynStringOTWordSim SID len`
simulates `dummyAdversary` against `dynStringOTWordProtocol SID len` and carries full
`Computational.ExecCap` into `dynStringOTMultiExecCutTarget` (`#10521`). -/
theorem dynStringOTWord_multiSession_execCut_dummy_witness (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := dynStringOTRoutedNetPort dSID
    Computational.Witness (dynStringOTPartyPort dSID) outer
      (dynStringOTExecCutSource dSID outer)
      (dynStringOTMultiExecCutTarget dSID len outer)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol
      (dummyAdversary 2 _ _) (dynStringOTWordSim SID len) where
  eligible := ⟨dynStringOTWordSim_isPPT dSID hlen, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTMultiIdeal_of_cost dSID hlen.polynomiallyBounded
    (dynStringOTWordSim_isPPT dSID hlen) C Z hZ.2⟩
  close C Z hZ := close_of_compSim_dummy
    ((dynStringOTWord_multiSession_execCut_admissible_witness dSID hlen _
      (dynStringOTExecCutSource_eligible_dummy dSID)).close C Z hZ)

/-- Intermediate step of `#1212` (neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]; restricted to `AdversaryRequestCostBounded`
`#5293` and environments with polynomial-time unary `requestCost` `#10521`): uniform strict-PPT
emulation of `((fotFixedLen len).multiSession SID).toProtocol` by `dynStringOTWordProtocol SID len`
into `dynStringOTMultiExecCutTarget`, for every static corruption set `C : Finset (Fin 2)` and every
control port. -/
theorem dynStringOTWord_multiSession_emulatesOn_execCut_admissible (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTMultiExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol :=
  fun _ hA => ⟨_, dynStringOTWord_multiSession_execCut_admissible_witness dSID hlen control hA⟩

end Emulation

/-! ### 4. Strict-PPT output laws of the untruncated executions -/

section ClosedExecPPT

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

/-- Under `dynStringOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated ideal execution of
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` with
`compSim (dynHybridSimWord (stringOTSimWord len)) A` across all four static corruption sets
(`#1212`, `#5293`, `#10521`). -/
theorem isPPT_ideal_exec_dynStringOTWord_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
        (compSim (dynHybridSimWord (stringOTSimWord len)) A) C Z κ z) :=
  (dynStringOTWord_execCut_admissible_witness dSID hlen control hA).isPPT_ideal_exec rfl
    (fun h => ((Computational.Profile.tests_execCut_iff (dynStringOTPartyPort dSID)
      (dynStringOTIdealNetPort dSID) control _ _ C Z).mp h).2)
    (WordPort.computable_partyIndex (subSessionInputPort dSID fotBitsIn))
    (composeDynWord_fotFixedLen_isPPT dSID hlen) hZ

/-- For any strict-PPT adversary `A` (no `AdversaryRequestCostBounded` premise needed) and any
`dynStringOTExecCutSource`-admitted environment `Z`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`dynStringOTWordProtocol SID len` with `A` across all four static corruption sets (`#1212`,
`#10521`). -/
theorem isPPT_real_exec_dynStringOTWord_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z) :
    IsPPT encBool (fun κ z => exec (dynStringOTWordProtocol SID len) A C Z κ z) :=
  have hcaps := execCap_dynStringOTWordProtocol_of_cost dSID hlen.polynomiallyBounded hA C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (subSessionInputPort dSID fotBitsIn))
    (dynStringOTWordProtocol_isPPT dSID hlen) hA hZ.1 C hcaps.1 hcaps.2

/-- Under `dynStringOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated ideal execution of
`((fotFixedLen len).multiSession SID).toProtocol` with `compSim (dynStringOTWordSim SID len) A`
across all four static corruption sets `C : Finset (Fin 2)` (including `C = {1}`), transferred
from `isPPT_ideal_exec_dynStringOTWord_execCut` along exact execution equality (`#1212`, `#5293`,
`#10521`). -/
theorem isPPT_multiIdeal_exec_dynStringOTWord_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec ((fotFixedLen len).multiSession SID).toProtocol
        (compSim (dynStringOTWordSim SID len) A) C Z κ z) :=
  (isPPT_ideal_exec_dynStringOTWord_execCut dSID hlen control hA C hZ).congr fun κ z => by
    rw [exec_compSim, exec_compSim, exec_composeDynWord, eval_exec_dynStringOTWordSim_eq]

end ClosedExecPPT

end Cslib.Crypto.Protocols.UC

end
