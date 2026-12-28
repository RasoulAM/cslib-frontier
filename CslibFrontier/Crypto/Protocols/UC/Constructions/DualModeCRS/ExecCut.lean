/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped UC mode-switching for the dual-mode DDH CRS

`CslibFrontier/Crypto/Protocols/UC/Constructions/DualModeCRS/Concrete.lean` proves bidirectional
asymptotic mode-switching between `dualModeDDHCRSProtocol` and `dualModeMessyCRSProtocol` into the
uncapped target profile `dualModeCRSTarget`, which imposes no `Computational.ExecCap` on the
untruncated target execution (`#10521`). On an unbounded control port, `dualModeCRSTarget` therefore
admits strict-PPT adversary–environment pairs whose replies grow exponentially (such as an
echo-doubling adversary paired with a reply-feedback environment) and does not supply the
target-side `Computational.ExecCap` premise of `Computational.Witness.isPPT_ideal_exec`.

This standalone leaf module hardens both mode-switching directions with
`Computational.Profile.execCut`, establishes exact pointwise reachable reply bounds and
minimal-hypothesis `Computational.ProtocolCap` / `Computational.ExecCap` laws, obtains
bidirectional `Computational.BoundedEmulation`, and certifies uniform closed strict-PPT output laws
for both untruncated executions without DDH (`#10521`, `#8377`, `#5293`; all definitions and
theorems are original to this library).

## Proof structure

* **Pointwise reachable reply bounds.** Because `fcrs` stores an arbitrary `CRSTriple` as its
  state, neither `dualModeDDHCRSProtocol` nor `dualModeMessyCRSProtocol` is globally
  `Machine.IsReplyBounded` across unreachable states. Every initial triple in the support of
  `dualModeDDHSample` or `dualModeMessySample` has the canonical form `crsOfExponents`, so
  `clampCRS_crsOfExponents`, `length_clampCRS_le`, and `length_encCRSTriple` bound its encoding by
  `5 * F.elemLenBound (d κ) + 2` bits. Applying `fcrs_repliesFitOn` gives `RepliesFitOn` at the
  exact cap `dualModeCRSReplyCap F (d κ) = 5 * F.elemLenBound (d κ) + 4` for every schedule `d`
  with no growth or computability assumption (`dualModeDDHCRSProtocol_repliesFitOn`,
  `dualModeMessyCRSProtocol_repliesFitOn`).
* **Polynomial protocol and execution caps.** Whenever `fun κ => F.elemLenBound (d κ)` is
  `PolynomiallyBounded` (bounded by `c * (κ + 1) ^ k`, without requiring `d` to be computable),
  widening via `RepliesFitOn.mono_cap` to the polynomial-time computable unary cap
  `5 * (c * (κ + 1) ^ k) + 4` yields `Computational.ProtocolCap` for both modes and for every
  adversary, corruption set, and environment. Thus `Computational.ExecCap` collapses to
  `Computational.AdversaryCap` on both modes (`execCap_dualModeDDHCRSProtocol_iff`,
  `execCap_dualModeMessyCRSProtocol_iff`).
* **Identity-simulator lifting.** Both modes share the same `fcrs` word ports, so the simulator is
  `S = A` itself (no `compSim` wrapper; instantiating `A := dummyAdversary` yields the
  dummy-adversary witness directly). Hence `Computational.AdversaryCap` passes unchanged from
  `dualModeCRSSource` to either `Computational.Profile.execCut` target, and the explicit-simulator
  `Computational.Witness` and `Computational.EmulatesOn` theorems (from both
  `PrimeOrderGroupFamily.DDH` and `PrimeOrderGroupFamily.WithinDDHControl`) require only
  `PolynomiallyBounded` on `fun κ => F.elemLenBound (d κ)`, not
  `ComputableInPolyTime d encUnary F.encDesc`.
* **Strict-PPT executions and `Computational.BoundedEmulation`.** When
  `ComputableInPolyTime d encUnary F.encDesc` holds, `polynomiallyBounded_elemLenBound` derives the
  length bound and `dualModeDDHFcrs_isPPT` / `dualModeMessyFcrs_isPPT` certify both protocols,
  giving bidirectional `Computational.BoundedEmulation` (under DDH) and closed `IsPPT encBool`
  output laws for both untruncated executions (without DDH) via `isPPT_exec_of_reachable`. Neither
  `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded` appears as a hypothesis anywhere.

## Model boundary

Every result holds in this library's fixed-party (`n ≥ 1`, `[NeZero n]`), single-session,
static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port UC model over a
local (non-global) `fcrs` with eager initialization, approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`, `1 / 2 ^ κ` error per draw), and deterministic setup
`fun k => PMF.pure (d k)`. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
samplers rather than non-uniform advice. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Source profiles (`#10521`).** The `Computational.Witness`, primary `Computational.EmulatesOn`,
  and closed output-law theorems keep the weaker source profile `dualModeCRSSource` (strict PPT plus
  `Computational.AdversaryCap`, which admits every strict-PPT environment against `dummyAdversary`
  via `dualModeCRSSource_tests_dummy` and matches both `Computational.Profile.execCut` targets on
  admitted tests when `fun κ => F.elemLenBound (d κ)` is `PolynomiallyBounded`).
  `dualModeCRSExecCutSource` replaces `Computational.AdversaryCap` with an adversary-, simulator-,
  protocol-, group-family-, schedule-, and corruption-set-independent polynomial-time computable
  unary bound on total `WordInterface.requestCost` over all reply sequences (written inline,
  definitionally equal to `HasPolyRequestCost`, so `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete`
  stays a private import). That condition excludes reply-feedback environments even against
  constant-reply adversaries; removing such conditions in general remains open in `#10521`.
* **No positive runtime-budget witness.** As in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DualModeCRS/Concrete.lean`, pre-adversary
  `Computational.RuntimeBudget`-to-`ControlProfile` lifting for interactive oracle-PTM UC
  environments remains open (`#11047`). `dualModeCRSRuntimeTarget` is used there only in the
  negative separation `dualModeZero_runtime_separation`, which carries over directly to the stronger
  `Computational.Profile.execCut` targets, so no duplicate runtime-budget target wrapper or
  constructed-distinguisher-premise `Computational.ConcreteWitness` is introduced here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dualModeCRSExecCutSource`: adversary-independent
  `WordInterface.requestCost`-bounded source profile for dual-mode `fcrs`.
* `Cslib.Crypto.Protocols.UC.dualModeDDHCRSExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyCRSExecCutTarget`: `Computational.Profile.execCut`
  target profiles for `dualModeDDHCRSProtocol` and `dualModeMessyCRSProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.dualModeCRSExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSSource_tests_of_execCutSource`: dummy-adversary eligibility
  and inclusion into `dualModeCRSSource`.
* `Cslib.Crypto.Protocols.UC.dualModeDDHCRSProtocol_repliesFitOn`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyCRSProtocol_repliesFitOn`: exact pointwise reachable reply
  bounds at `dualModeCRSReplyCap F (d κ)` for arbitrary schedules `d`.
* `Cslib.Crypto.Protocols.UC.protocolCap_dualModeDDHCRSProtocol`,
  `Cslib.Crypto.Protocols.UC.protocolCap_dualModeMessyCRSProtocol`,
  `Cslib.Crypto.Protocols.UC.execCap_dualModeDDHCRSProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_dualModeMessyCRSProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_dualModeDDHCRSProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_dualModeMessyCRSProtocol_of_cost`: reachable protocol and
  execution caps assuming only `PolynomiallyBounded` on `fun κ => F.elemLenBound (d κ)`.
* `Cslib.Crypto.Protocols.UC.dualModeCRS_execCut_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_execCut_witness_dualModeDDH_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_emulatesOn_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_emulatesOn_execCutSource_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_emulatesOn_dualModeDDH_execCutSource_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_emulatesOn_execCut_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddhControlWithin`:
  bidirectional execution-capped witnesses (`S = A`) and `Computational.EmulatesOn` under
  `PrimeOrderGroupFamily.DDH` and `PrimeOrderGroupFamily.WithinDDHControl` (requiring only
  `PolynomiallyBounded` on `fun κ => F.elemLenBound (d κ)`).
* `Cslib.Crypto.Protocols.UC.boundedEmulation_dualModeCRS_of_ddh`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_dualModeMessy_dualModeDDH_of_ddh`: bidirectional
  `Computational.BoundedEmulation` for polynomial-time computable schedules `d` under
  `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.UC.isPPT_exec_dualModeDDHCRS_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_exec_dualModeMessyCRS_execCut`: uniform closed strict-PPT output
  laws for both untruncated executions (serving as both real and ideal laws across the two
  mode-switching directions), without DDH.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local ideal
  common reference string functionality.
* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: dual-mode DDH CRS concept.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped source and target profiles -/

/-- Library definition (no cited definition): source profile for dual-mode `fcrs` over `control`
admitting every strict-PPT adversary and every environment whose total `WordInterface.requestCost`
is bounded by a polynomial-time computable unary function of `(1^κ, z)` across all reply sequences
(`#10521`). The tester is stated inline (definitionally equal to `HasPolyRequestCost`) so
`CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import, and does not mention the
adversary, simulator, protocol, group family, schedule, or corruption set. -/
@[expose] def dualModeCRSExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR where
  network := dualModeCRSRoutedNetPort n
  adversary _ := True
  tester _ _ Z := ∃ B : ℕ × List Bool → ℕ,
    ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (crsPartyPort n crsTripleDecoder) control).requestCost
        (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut` target profile for
`dualModeDDHCRSProtocol F d n` over `control` (`#10521`). Unlike `dualModeCRSTarget`, every
admitted test must satisfy `Computational.ExecCap` on the untruncated DDH-mode `fcrs` execution. -/
@[expose] noncomputable def dualModeDDHCRSExecCutTarget (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR :=
  Computational.Profile.execCut (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)
    control (dualModeDDHCRSProtocol F d n)

/-- Library definition (no cited definition): `Computational.Profile.execCut` target profile for
`dualModeMessyCRSProtocol F d n` over `control` (`#10521`). Unlike `dualModeCRSTarget`, every
admitted test must satisfy `Computational.ExecCap` on the untruncated messy-mode `fcrs`
execution. -/
@[expose] noncomputable def dualModeMessyCRSExecCutTarget (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (n : ℕ) [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR :=
  Computational.Profile.execCut (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)
    control (dualModeMessyCRSProtocol F d n)

/-- The dummy adversary is eligible under `dualModeCRSExecCutSource`. -/
theorem dualModeCRSExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (dualModeCRSExecCutSource n (dualModeCRSRoutedNetPort n)).Eligible (dualModeCRSRoutedNetPort n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) :=
  ⟨Adversary.isPPT_dummyAdversary n (dualModeCRSRoutedNetPort n), trivial⟩

/-- For every strict-PPT adversary `A`, every test of `dualModeCRSExecCutSource` is a test of
`dualModeCRSSource`: the polynomial `WordInterface.requestCost` bound on `Z` yields
`Computational.AdversaryCap` (with no `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded`
premise). -/
theorem dualModeCRSSource_tests_of_execCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple AdvQ AdvR}
    (hZ : (dualModeCRSExecCutSource n control).Tests (crsPartyPort n crsTripleDecoder) control
      A C Z) :
    (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z :=
  ⟨hZ.1, trivial,
    (hA.liftAdversary (party := crsPartyPort n crsTripleDecoder)).replyCapOn_of_cost C Z hZ.2⟩

/-! ### 2. Pointwise reachable reply bounds, `ProtocolCap`, and `ExecCap` -/

private theorem length_encCRSTriple_crsOfExponents_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) :
    (encCRSTriple (crsOfExponents F desc x s t)).length ≤ 5 * F.elemLenBound desc + 2 := by
  obtain ⟨hh, hu, hv⟩ := clampCRS_crsOfExponents F desc x s t ▸
    length_clampCRS_le (F.elemLenBound desc) (crsOfExponents F desc x s t)
  rw [length_encCRSTriple]
  omega

/-- Every reachable run of `corruptRouter C (dualModeDDHCRSProtocol F d n κ C)` fits its encoded
replies within `dualModeCRSReplyCap F (d κ) = 5 * F.elemLenBound (d κ) + 4` bits, for every
group-description schedule `d` (no growth, computability, or DDH hypothesis). -/
theorem dualModeDDHCRSProtocol_repliesFitOn (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] (κ : ℕ) (C : Finset (Fin n)) (b : ℕ) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp
      (protocolSpec n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) α)
    {crs : CRSTriple}
    (hcrs : crs ∈ (corruptRouter C (dualModeDDHCRSProtocol F d n κ C)).init.eval.support)
    (s : State) :
    RepliesFitOn (corruptRouter C (dualModeDDHCRSProtocol F d n κ C)) WordInterface.empty
      (WordInterface.protocol (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n))
      b (dualModeCRSReplyCap F (d κ)) oracle prog crs s :=
  fcrs_repliesFitOn crsTripleDecoder (dualModeDDHSample F d) κ C (fun _ h => by
    supp_cases h [dualModeDDHSample] with ⟨_, -, _, -, rfl⟩
    exact length_encCRSTriple_crsOfExponents_le F (d κ) _ _ _) b oracle prog hcrs s

/-- Every reachable run of `corruptRouter C (dualModeMessyCRSProtocol F d n κ C)` fits its encoded
replies within `dualModeCRSReplyCap F (d κ) = 5 * F.elemLenBound (d κ) + 4` bits, for every
group-description schedule `d` (no growth, computability, or DDH hypothesis). -/
theorem dualModeMessyCRSProtocol_repliesFitOn (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] (κ : ℕ) (C : Finset (Fin n)) (b : ℕ) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp
      (protocolSpec n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) α)
    {crs : CRSTriple}
    (hcrs : crs ∈ (corruptRouter C (dualModeMessyCRSProtocol F d n κ C)).init.eval.support)
    (s : State) :
    RepliesFitOn (corruptRouter C (dualModeMessyCRSProtocol F d n κ C)) WordInterface.empty
      (WordInterface.protocol (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n))
      b (dualModeCRSReplyCap F (d κ)) oracle prog crs s :=
  fcrs_repliesFitOn crsTripleDecoder (dualModeMessySample F d) κ C (fun _ h => by
    supp_cases h [dualModeMessySample] with ⟨_, -, _, -, _, -, rfl⟩
    exact length_encCRSTriple_crsOfExponents_le F (d κ) _ _ _) b oracle prog hcrs s

private theorem protocolCap_of_repliesFitOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    {n : ℕ} [NeZero n] {π : Protocol n Unit CRSTriple Unit CRSTriple}
    (hfit : ∀ (κ : ℕ) (C : Finset (Fin n)) (b : ℕ) {State : Type}
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (prog : ProbOracleComp
        (protocolSpec n Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple)) Bool)
      {s₀ : (corruptRouter C (π κ C)).State},
      s₀ ∈ (corruptRouter C (π κ C)).init.eval.support → ∀ s : State,
      RepliesFitOn (corruptRouter C (π κ C)) WordInterface.empty
        (WordInterface.protocol (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n))
        b (dualModeCRSReplyCap F (d κ)) oracle prog s₀ s)
    {AdvQ AdvR : Type} (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR) :
    Computational.ProtocolCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)
      π A C Z := by
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hB
  refine ⟨fun e => 5 * (c * (e.secParam + 1) ^ k) + 4, by fun_prop, fun e _ oracle sO s₀ hs₀ => ?_⟩
  exact (hfit e.secParam C e.replyBound oracle
    (absorbAdversary C A Z e.secParam e.aux) hs₀ sO).mono_cap
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (hck e.secParam)) 4)

/-- Reachable `Computational.ProtocolCap` for `dualModeDDHCRSProtocol F d n` whenever
`fun κ => F.elemLenBound (d κ)` is `PolynomiallyBounded`, for every adversary, corruption set, and
environment (no computability of `d`, efficiency, request-cost, steadiness, or DDH hypothesis;
`#10521`). -/
theorem protocolCap_dualModeDDHCRSProtocol (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) {n : ℕ} [NeZero n]
    {AdvQ AdvR : Type} (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR) :
    Computational.ProtocolCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)
      (dualModeDDHCRSProtocol F d n) A C Z :=
  protocolCap_of_repliesFitOn F hB (fun κ C b _ oracle prog _ hs₀ s =>
    dualModeDDHCRSProtocol_repliesFitOn F d κ C b oracle prog hs₀ s) A C Z

/-- Reachable `Computational.ProtocolCap` for `dualModeMessyCRSProtocol F d n` whenever
`fun κ => F.elemLenBound (d κ)` is `PolynomiallyBounded`, for every adversary, corruption set, and
environment (no computability of `d`, efficiency, request-cost, steadiness, or DDH hypothesis;
`#10521`). -/
theorem protocolCap_dualModeMessyCRSProtocol (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) {n : ℕ} [NeZero n]
    {AdvQ AdvR : Type} (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR) :
    Computational.ProtocolCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)
      (dualModeMessyCRSProtocol F d n) A C Z :=
  protocolCap_of_repliesFitOn F hB (fun κ C b _ oracle prog _ hs₀ s =>
    dualModeMessyCRSProtocol_repliesFitOn F d κ C b oracle prog hs₀ s) A C Z

section Caps

variable (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} {n : ℕ} [NeZero n] {AdvQ AdvR : Type}

/-- `Computational.ExecCap` for `dualModeDDHCRSProtocol F d n` reduces to
`Computational.AdversaryCap` alone whenever `fun κ => F.elemLenBound (d κ)` is
`PolynomiallyBounded` (no computability of `d`, efficiency, or DDH hypothesis; `#10521`). -/
theorem execCap_dualModeDDHCRSProtocol_iff
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple AdvQ AdvR) :
    Computational.ExecCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder) control
        (dualModeDDHCRSProtocol F d n) A C Z ↔
      Computational.AdversaryCap (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
        control A C Z :=
  ⟨And.left, fun h => ⟨h, protocolCap_dualModeDDHCRSProtocol F hB A C Z⟩⟩

/-- `Computational.ExecCap` for `dualModeMessyCRSProtocol F d n` reduces to
`Computational.AdversaryCap` alone whenever `fun κ => F.elemLenBound (d κ)` is
`PolynomiallyBounded` (no computability of `d`, efficiency, or DDH hypothesis; `#10521`). -/
theorem execCap_dualModeMessyCRSProtocol_iff
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple AdvQ AdvR) :
    Computational.ExecCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder) control
        (dualModeMessyCRSProtocol F d n) A C Z ↔
      Computational.AdversaryCap (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
        control A C Z :=
  ⟨And.left, fun h => ⟨h, protocolCap_dualModeMessyCRSProtocol F hB A C Z⟩⟩

/-- `Computational.ExecCap` for `dualModeDDHCRSProtocol F d n` for every strict-PPT adversary and
every environment with a polynomial-time computable unary `WordInterface.requestCost` bound
(definitionally equal to `HasPolyRequestCost`), whenever `fun κ => F.elemLenBound (d κ)` is
`PolynomiallyBounded` (no computability of `d`, `Environment.IsPPT`, `SteadyAdversaryAdmissible`,
`AdversaryRequestCostBounded`, or DDH hypothesis; `#10521`). -/
theorem execCap_dualModeDDHCRSProtocol_of_cost
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple AdvQ AdvR}
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (crsPartyPort n crsTripleDecoder) control).requestCost
          (Z κ z) (B (κ, z))) :
    Computational.ExecCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder) control
      (dualModeDDHCRSProtocol F d n) A C Z :=
  (execCap_dualModeDDHCRSProtocol_iff F hB control A C Z).mpr
    ((hA.liftAdversary (party := crsPartyPort n crsTripleDecoder)).replyCapOn_of_cost C Z hCost)

/-- `Computational.ExecCap` for `dualModeMessyCRSProtocol F d n` for every strict-PPT adversary and
every environment with a polynomial-time computable unary `WordInterface.requestCost` bound
(definitionally equal to `HasPolyRequestCost`), whenever `fun κ => F.elemLenBound (d κ)` is
`PolynomiallyBounded` (no computability of `d`, `Environment.IsPPT`, `SteadyAdversaryAdmissible`,
`AdversaryRequestCostBounded`, or DDH hypothesis; `#10521`). -/
theorem execCap_dualModeMessyCRSProtocol_of_cost
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple AdvQ AdvR}
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (crsPartyPort n crsTripleDecoder) control).requestCost
          (Z κ z) (B (κ, z))) :
    Computational.ExecCap (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder) control
      (dualModeMessyCRSProtocol F d n) A C Z :=
  (execCap_dualModeMessyCRSProtocol_iff F hB control A C Z).mpr
    ((hA.liftAdversary (party := crsPartyPort n crsTripleDecoder)).replyCapOn_of_cost C Z hCost)

end Caps

/-! ### 3. Bidirectional execution-capped emulation and `BoundedEmulation` -/

private theorem close_dualModeCRS_of_ddh (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k)))
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple AdvQ AdvR}
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z) :
    Computational.Close (exec (dualModeDDHCRSProtocol F d n) A C Z)
      (exec (dualModeMessyCRSProtocol F d n) A C Z) := by
  intro draw hdraw
  have hZ' := hZ.1.absorbAdversary_of_reachable hA C hZ.2.2
  have hε := hDDH _ (isPPT_dualModeCRSDistinguisher F C hZ' hdraw)
  negligible using fun κ => advantage_dualModeCRS_le F d A C Z draw κ

section Emulation

variable (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} {n : ℕ} [NeZero n] {AdvQ AdvR : Type}

/-- Under `F.DDH` and `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d`
needed), the identity simulator `S = A` witnesses emulation of `dualModeMessyCRSProtocol F d n` by
`dualModeDDHCRSProtocol F d n` from `dualModeCRSSource` into `dualModeMessyCRSExecCutTarget` for
every strict-PPT adversary `A` (including `dummyAdversary` directly via
`Adversary.isPPT_dummyAdversary`), every control port, and every static corruption set (`#10521`,
`#8377`, `#5293`; local single-session pull-based word-port UC, not ITM UC [Canetti2020]). -/
theorem dualModeCRS_execCut_witness_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k)))
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) :
    Computational.Witness (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeMessyCRSExecCutTarget F d n control)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) A A where
  eligible := ⟨hA, trivial⟩
  carry C Z hZ := ⟨hZ.1, hZ.2.2, protocolCap_dualModeMessyCRSProtocol F hB A C Z⟩
  close C _ hZ := close_dualModeCRS_of_ddh F d control hDDH hA C hZ

/-- Symmetric execution-capped witness (`dualModeMessyCRSProtocol F d n` emulating
`dualModeDDHCRSProtocol F d n` with `S = A`) from `dualModeCRSSource` into
`dualModeDDHCRSExecCutTarget` under `F.DDH` and `PolynomiallyBounded fun κ => F.elemLenBound (d κ)`
(no computability of `d` needed; `#10521`, `#8377`, `#5293`; local single-session pull-based
word-port UC, not ITM UC [Canetti2020]). -/
theorem dualModeMessy_execCut_witness_dualModeDDH_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k)))
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) :
    Computational.Witness (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeDDHCRSExecCutTarget F d n control)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) A A where
  eligible := ⟨hA, trivial⟩
  carry C Z hZ := ⟨hZ.1, hZ.2.2, protocolCap_dualModeDDHCRSProtocol F hB A C Z⟩
  close C _ hZ draw hdraw := by
    simpa only [Game.advantage_comm] using
      close_dualModeCRS_of_ddh F d control hDDH hA C hZ draw hdraw

/-- Execution-capped lift of `dualModeCRS_emulatesOn_of_ddh`: under `F.DDH` and
`PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d` needed),
`dualModeDDHCRSProtocol F d n` emulates `dualModeMessyCRSProtocol F d n` from `dualModeCRSSource`
into `dualModeMessyCRSExecCutTarget` across all strict-PPT adversaries and static corruption sets
(`#10521`, `#8377`, `#5293`; not ITM UC [Canetti2020]). -/
theorem dualModeCRS_emulatesOn_execCut_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeMessyCRSExecCutTarget F d n control)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) :=
  fun A hA => ⟨A, dualModeCRS_execCut_witness_of_ddh F hB control hDDH hA.1⟩

/-- Symmetric execution-capped lift of `dualModeMessy_emulatesOn_dualModeDDH_of_ddh`: under `F.DDH`
and `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d` needed),
`dualModeMessyCRSProtocol F d n` emulates `dualModeDDHCRSProtocol F d n` from `dualModeCRSSource`
into `dualModeDDHCRSExecCutTarget` across all strict-PPT adversaries and static corruption sets
(`#10521`, `#8377`, `#5293`; not ITM UC [Canetti2020]). -/
theorem dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeDDHCRSExecCutTarget F d n control)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) :=
  fun A hA => ⟨A, dualModeMessy_execCut_witness_dualModeDDH_of_ddh F hB control hDDH hA.1⟩

/-- Under `F.DDH` and `PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d`
needed), `dualModeDDHCRSProtocol F d n` emulates `dualModeMessyCRSProtocol F d n` from the
adversary-independent request-cost-bounded source `dualModeCRSExecCutSource` into
`dualModeMessyCRSExecCutTarget` (`#10521`, `#8377`, `#5293`; not ITM UC [Canetti2020]). -/
theorem dualModeCRS_emulatesOn_execCutSource_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSExecCutSource n control) (dualModeMessyCRSExecCutTarget F d n control)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) :=
  (dualModeCRS_emulatesOn_execCut_of_ddh F hB control hDDH).mono (fun _ hA => hA) (fun _ hS => hS)
    (fun _ hA C _ hZ => dualModeCRSSource_tests_of_execCutSource n control hA.1 C hZ)
    (fun _ _ _ _ _ _ _ hT => hT)

/-- Symmetric execution-capped emulation from the adversary-independent request-cost-bounded source
`dualModeCRSExecCutSource` into `dualModeDDHCRSExecCutTarget` under `F.DDH` and
`PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d` needed; `#10521`,
`#8377`, `#5293`; not ITM UC [Canetti2020]). -/
theorem dualModeMessy_emulatesOn_dualModeDDH_execCutSource_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSExecCutSource n control) (dualModeDDHCRSExecCutTarget F d n control)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) :=
  (dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddh F hB control hDDH).mono (fun _ hA => hA)
    (fun _ hS => hS)
    (fun _ hA C _ hZ => dualModeCRSSource_tests_of_execCutSource n control hA.1 C hZ)
    (fun _ _ _ _ _ _ _ hT => hT)

/-- Execution-capped lift of `dualModeCRS_emulatesOn_of_ddhControlWithin`: from finite-control DDH
with error negligible on polynomial `ControlProfile`s and
`PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d` needed),
`dualModeDDHCRSProtocol F d n` emulates `dualModeMessyCRSProtocol F d n` from `dualModeCRSSource`
into `dualModeMessyCRSExecCutTarget` (`#10521`, `#8377`, `#5293`; not ITM UC [Canetti2020]). -/
theorem dualModeCRS_emulatesOn_execCut_of_ddhControlWithin
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeMessyCRSExecCutTarget F d n control)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) :=
  dualModeCRS_emulatesOn_execCut_of_ddh F hB control
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)

/-- Symmetric execution-capped lift of `dualModeMessy_emulatesOn_dualModeDDH_of_ddhControlWithin`:
from finite-control DDH with error negligible on polynomial `ControlProfile`s and
`PolynomiallyBounded fun κ => F.elemLenBound (d κ)` (no computability of `d` needed),
`dualModeMessyCRSProtocol F d n` emulates `dualModeDDHCRSProtocol F d n` from `dualModeCRSSource`
into `dualModeDDHCRSExecCutTarget` (`#10521`, `#8377`, `#5293`; not ITM UC [Canetti2020]). -/
theorem dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddhControlWithin
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ)) (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeDDHCRSExecCutTarget F d n control)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) :=
  dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddh F hB control
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)

private theorem boundedEmulation_of_emulatesOn {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {π₁ π₂ : Protocol n Unit CRSTriple Unit CRSTriple}
    (h₁ : π₁.IsPPT (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder))
    (h₂ : π₂.IsPPT (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder))
    (hEm : Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control)
      (Computational.Profile.execCut (crsPartyPort n crsTripleDecoder)
        (crsBackPort crsTripleDecoder) control π₂) π₁ π₂) :
    Computational.BoundedEmulation (crsPartyPort n crsTripleDecoder) control
      (crsBackPort crsTripleDecoder) (crsBackPort crsTripleDecoder) π₁ π₂ where
  routing := WordPort.computable_partyIndex (crsIOPort crsTripleDecoder)
  real := h₁
  ideal := h₂
  emulates := hEm.mono (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ hZ => ⟨hZ.1, trivial, hZ.2.1⟩) (fun _ _ _ _ _ _ _ hT => hT)

/-- Under `F.DDH` and polynomial-time computable group descriptions `d`,
`dualModeDDHCRSProtocol F d n` and `dualModeMessyCRSProtocol F d n` satisfy
`Computational.BoundedEmulation` for every control port: both protocols are uniform strict PPT, and
emulation holds between the matched `Computational.Profile.execCut` profiles for every strict-PPT
adversary and static corruption set (`#10521`, `#8377`, `#5293`; local single-session pull-based
word-port UC, not ITM UC [Canetti2020]). -/
theorem boundedEmulation_dualModeCRS_of_ddh
    (hd : ComputableInPolyTime d encUnary F.encDesc) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.BoundedEmulation (crsPartyPort n crsTripleDecoder) control
      (crsBackPort crsTripleDecoder) (crsBackPort crsTripleDecoder)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) :=
  boundedEmulation_of_emulatesOn control (dualModeDDHFcrs_isPPT F hd).toProtocol
    (dualModeMessyFcrs_isPPT F hd).toProtocol
    (dualModeCRS_emulatesOn_execCut_of_ddh F (polynomiallyBounded_elemLenBound F hd) control hDDH)

/-- Symmetric `Computational.BoundedEmulation` of `dualModeDDHCRSProtocol F d n` by
`dualModeMessyCRSProtocol F d n` under `F.DDH` and polynomial-time computable group descriptions
`d` (`#10521`, `#8377`, `#5293`; local single-session pull-based word-port UC, not ITM UC
[Canetti2020]). -/
theorem boundedEmulation_dualModeMessy_dualModeDDH_of_ddh
    (hd : ComputableInPolyTime d encUnary F.encDesc) (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.BoundedEmulation (crsPartyPort n crsTripleDecoder) control
      (crsBackPort crsTripleDecoder) (crsBackPort crsTripleDecoder)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) :=
  boundedEmulation_of_emulatesOn control (dualModeMessyFcrs_isPPT F hd).toProtocol
    (dualModeDDHFcrs_isPPT F hd).toProtocol
    (dualModeMessy_emulatesOn_dualModeDDH_execCut_of_ddh F
      (polynomiallyBounded_elemLenBound F hd) control hDDH)

end Emulation

/-! ### 4. Closed uniform strict-PPT output laws of the untruncated executions -/

section Laws

variable (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} {n : ℕ} [NeZero n] {AdvQ AdvR : Type}

/-- The output law (`ProbComp.eval`) of the untruncated execution of `dualModeDDHCRSProtocol F d n`
is realized by one uniform closed strict-PPT machine in `(1^κ, z)`, for every polynomial-time
computable schedule `d`, every strict-PPT adversary `A`, and every test of `dualModeCRSSource`,
without DDH, `SteadyAdversaryAdmissible`, or `AdversaryRequestCostBounded` (`#10521`). Serves as
the real-side law for DDH-to-messy and the ideal-side law for messy-to-DDH mode-switching. -/
theorem isPPT_exec_dualModeDDHCRS_execCut
    (hd : ComputableInPolyTime d encUnary F.encDesc) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple AdvQ AdvR}
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z) :
    IsPPT encBool (exec (dualModeDDHCRSProtocol F d n) A C Z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (crsIOPort crsTripleDecoder))
    (dualModeDDHFcrs_isPPT F hd).toProtocol hA hZ.1 C hZ.2.2
    (protocolCap_dualModeDDHCRSProtocol F (polynomiallyBounded_elemLenBound F hd) A C Z)

/-- The output law (`ProbComp.eval`) of the untruncated execution of
`dualModeMessyCRSProtocol F d n` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)`, for every polynomial-time computable schedule `d`, every strict-PPT adversary `A`, and
every test of `dualModeCRSSource`, without DDH, `SteadyAdversaryAdmissible`, or
`AdversaryRequestCostBounded` (`#10521`). Serves as the ideal-side law for DDH-to-messy and the
real-side law for messy-to-DDH mode-switching. -/
theorem isPPT_exec_dualModeMessyCRS_execCut
    (hd : ComputableInPolyTime d encUnary F.encDesc) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control) (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple AdvQ AdvR}
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z) :
    IsPPT encBool (exec (dualModeMessyCRSProtocol F d n) A C Z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (crsIOPort crsTripleDecoder))
    (dualModeMessyFcrs_isPPT F hd).toProtocol hA hZ.1 C hZ.2.2
    (protocolCap_dualModeMessyCRSProtocol F (polynomiallyBounded_elemLenBound F hd) A C Z)

end Laws

end Cslib.Crypto.Protocols.UC
