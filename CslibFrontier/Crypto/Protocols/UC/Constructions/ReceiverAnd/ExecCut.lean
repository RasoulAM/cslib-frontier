/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Protocol
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Realization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Certificates
import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped target hardening and computational realization for receiver-output AND

Original results (not cited theorems) advancing `#10521` and `#1212` for the receiver-output
Boolean AND construction `Cslib.Crypto.Protocols.UC.ReceiverAnd.inOT` over ideal bit OT `fot Bool`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd/Certificates.lean`).

`ReceiverAnd.strictSimulation` certifies `compSim simulator A` and exact execution equality for
every strict-PPT adversary `A`, without certifying the honest protocol or `functionality`, and
without placing a `Computational.ExecCap` on the untruncated execution. On unbounded control ports,
an uncapped `Computational.Profile.all` target admits environment–adversary echo-doubling loops
whose replies grow exponentially and does not supply the premise of
`Computational.Witness.isPPT_ideal_exec` (`#10521`).

Because every party and network query, reply, and state type of `inOT`,
`compose inOT (fot Bool).toProtocol`, `functionality`, and `simulator` is finite, every statement
below holds for **arbitrary** polynomial-time-decodable `WordPort` presentations (matching
`CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd/Certificates.lean`), with
polynomial-time party-index extraction discharged automatically from finiteness of
`Fin 2 × SFEInput Bool` and `Fin 2 × OTInput Bool`:

* **Uniform strict-PPT certificates:** `functionality_isPPT`, `inOT_isPPT`, `compose_inOT_isPPT`
  (for any strict-PPT bit-OT protocol `π`), and `compose_inOT_fot_isPPT` (for any unrouted network
  port, not restricted to a `WordPort.sum` decomposition).
* **Unconditional protocol reply caps and `ExecCap`:** `simulator`, `inOT`,
  `compose inOT (fot Bool).toProtocol`, and `functionality.toProtocol` are globally
  `Machine.IsReplyBounded`, so `Computational.ProtocolCap` holds unconditionally across all control
  ports, adversaries, static corruption sets `C : Finset (Fin 2)`, and environments (with neither
  `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`). Over any finite-reply control port
  (`Finite R`), `Computational.ExecCap` holds unconditionally; over arbitrary control ports, it
  holds for every strict-PPT adversary/simulator and `HasPolyRequestCost` environment (still with
  neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`).
* **Zero-error `Profile.execCut` emulation, `BoundedEmulation`, `Computational.Realizes`, and
  closed output laws:** `execCutSource` enforces only `Adversary.IsPPT` and
  `Computational.AdversaryCap` (via `Computational.Profile.withAdversaryCap`, built on
  `Computational.Profile.andTester`). `Computational.adversaryCap_compSim` carries `AdversaryCap`
  through `compSim simulator A`, giving zero-error `Computational.RuntimeBudget` `ConcreteWitness`
  and `ConcreteEmulates`, asymptotic `Witness` (including a direct `dummyAdversary` witness) and
  `EmulatesOn` into `execCutTarget`, full `Computational.BoundedEmulation`, unrestricted
  `Computational.Realizes`, and uniform closed strict-PPT output laws (`IsPPT encBool`) for both
  untruncated ideal and real executions.
* **Composition transfer for bit-OT realizations (`realizes_of_realizes_fot` analogs):**
  substituting any strict-PPT protocol `π` realizing `fot Bool` from a
  `Computational.Profile.execCut` source preserves `compose inOT π` strict PPT, gives
  steadiness-free `execCap_compose_inOT_of_cost` and `isPPT_real_exec_compose_inOT_of_cost` (via
  `Computational.execCap_of_cost` and `isPPT_exec_of_cost`), transfers dummy and general emulation
  from any child target profile `pf` with `pf.network = WordPort.sum otParty back` (including both
  `Computational.Profile.execCut` and uncapped `Computational.Profile.all`) into `execCutTarget`
  over `composedExecCutSource` (`execCut_dummy_witness_of_fot`,
  `execCut_emulatesOn_admissible_of_fot`), and yields full `Computational.BoundedEmulation` for an
  arbitrary child target profile `pf` whenever the child dummy simulator is globally
  `Machine.IsReplyBounded` with a polynomially bounded-state `PPTCertificate`
  (`boundedEmulation_of_fot_of_boundedState`).

## Scope and model boundary

Every statement holds in this library's two-party (`Fin 2`), single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model with adversary-scheduled
delivery and explicit abort, using a local (simulator-interposed) ideal `fot Bool` hybrid (or a
substituted bit-OT protocol `π`) and zero computational hardness assumptions. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed, and `Computational.Close` quantifies over
uniform strict-PPT auxiliary-input samplers rather than non-uniform advice.

* **Uncapped `Computational.Realizes` vs. `Profile.execCut`:** `computationallyRealizes_receiverAnd`
  proves `Computational.Realizes`, which wraps uncapped `Computational.Profile.all` and therefore
  does not enforce `Computational.ExecCap` on unbounded control ports; use
  `boundedEmulation_receiverAnd` and `execCut_emulatesOn` for execution-capped targets (`#10521`).
* **Composition-transfer restrictions (`#5293`, `#10521`):** `execCut_emulatesOn_admissible_of_fot`
  applies to every strict-PPT bit-OT realization from `Profile.execCut` into any child target
  profile `pf` with `pf.network = WordPort.sum otParty back` (no child target `ExecCap` or extra
  simulator restriction), so `composedExecCutSource` restricts outer adversaries to
  `SteadyAdversaryAdmissible` (`#5293`) and environments to `HasPolyRequestCost` (`#10521`). It is
  paired with `execCut_dummy_witness_of_fot` and `composedExecCutSource_eligible_dummy`. When the
  child dummy simulator is globally reply-bounded and polynomially bounded-state,
  `boundedEmulation_of_fot_of_boundedState` drops both restrictions (and accepts an arbitrary child
  target profile `pf`) to give full `Computational.BoundedEmulation`.
* **Fixed gate:** `ReceiverAnd` computes a single two-party Boolean AND gate (not a growing circuit
  family); `WordPort` parameters are fixed outside each `PPTCertificate`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.ProtocolNetQ`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.ProtocolNetR`: unrouted network types of
  `compose inOT (fot Bool).toProtocol`.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCutTarget`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCutSource`: `Computational.Profile.execCut` ideal
  target and protocol-independent `AdversaryCap` source profiles.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCutRuntimeTarget`: `Computational.RuntimeBudget`
  concrete profile wrappers.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.composedExecCutSource`: source profile for substituting an
  arbitrary strict-PPT bit-OT realization `π` (from a `Profile.execCut` source) into `inOT`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.composedExecCutSource_eligible_dummy`: dummy-adversary
  eligibility under `execCutSource` and `composedExecCutSource`.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.exists_pure_compose_inOT_fot_handle`: every activation of
  `compose inOT (fot Bool).toProtocol` reduces to a single `pure` value for every `κ`.

## Main results

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCutSource_tests_dummy`: unconditional strict-PPT test
  admission against the dummy adversary under `execCutSource`.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.functionality_isPPT`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.inOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.compose_inOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.compose_inOT_fot_isPPT`: uniform strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.simulator_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.inOT_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.compose_inOT_fot_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.functionality_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.protocolCap_compose_inOT_fot`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.protocolCap_functionality`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCap_compose_inOT_fot_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCap_functionality_of_finiteControl`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCap_compose_inOT_fot_of_cost`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCap_functionality_of_cost`: global reply bounds,
  unconditional `ProtocolCap`, and `ExecCap` theorems.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_witness`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.boundedEmulation_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.computationallyRealizes_receiverAnd`: zero-error concrete
  and asymptotic emulation, `BoundedEmulation`, and `Computational.Realizes`.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.isPPT_ideal_exec_execCut`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.isPPT_real_exec_execCut`: closed strict-PPT output laws.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCap_compose_inOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.isPPT_real_exec_compose_inOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.close_compose_inOT_execCut_dummy_of_fot`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_dummy_witness_of_fot`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.execCut_emulatesOn_admissible_of_fot`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.boundedEmulation_of_fot_of_boundedState`: execution caps,
  closed output law, and `Profile.execCut` composition transfer for substituted bit-OT protocols.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  Sections 23.5.3 (pp. 1043–1044) and 23.5.7 (p. 1056), for the underlying SFE and OT context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4, for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Unrouted network types and execution-capped profiles -/

/-- Unrouted network commands of `compose inOT (fot Bool).toProtocol`. -/
abbrev ProtocolNetQ := Unit ⊕ RoutedNetQ 2 (OTInput Bool) OTBackdoor

/-- Unrouted network replies of `compose inOT (fot Bool).toProtocol`. -/
abbrev ProtocolNetR := Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply

/-- `Computational.Profile.execCut`-hardened ideal target profile for `functionality.toProtocol`
over arbitrary word ports `party`, `back`, and `ctl` (`#10521`). -/
@[expose] def execCutTarget {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R) :
    Computational.Profile 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply Q R :=
  Computational.Profile.execCut party back ctl functionality.toProtocol

/-- Protocol- and simulator-independent execution-capped source profile for
`compose inOT (fot Bool).toProtocol` over arbitrary word ports `party`, `realNet`, and `ctl`
(`#10521`). Adversaries satisfy plain `Adversary.IsPPT` (neither `SteadyAdversaryAdmissible` nor
`AdversaryRequestCostBounded`), and testers carry `Computational.AdversaryCap`. -/
@[expose] def execCutSource {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (ctl : WordPort Q R) :
    Computational.Profile 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R :=
  (Computational.Profile.all (WordPort.sum party realNet)).withAdversaryCap party ctl

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `execCutSource`. -/
@[expose] def execCutRuntimeSource {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput Bool) (SFEOutput Bool)
      ProtocolNetQ ProtocolNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party ctl (execCutSource party realNet ctl) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget` ideal target profile wrapping `execCutTarget`. -/
@[expose] def execCutRuntimeTarget {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput Bool) (SFEOutput Bool)
      OTBackdoor OTBackdoorReply Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party ctl (execCutTarget party back ctl) (fun _ => 0)

/-- Admissible execution-capped source profile for `compose inOT π` when substituting an arbitrary
strict-PPT bit-OT protocol `π` whose simulator need not be globally reply-bounded or bounded-state
(`#5293`, `#10521`). Restricts adversaries to `SteadyAdversaryAdmissible` and conjoins
`HasPolyRequestCost` on testers via `Computational.Profile.andTester`. -/
@[expose] def composedExecCutSource {NQ NR Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) (ctl : WordPort Q R) :
    Computational.Profile 2 (SFEInput Bool) (SFEOutput Bool)
      (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ) (Unit ⊕ RoutedNetR (OTOutput Bool) NR) Q R :=
  let outer := Computational.outerNetPort party raw otParty subNet
  ({ Computational.Profile.all outer with
      adversary := SteadyAdversaryAdmissible outer ctl }).andTester
    fun _ _ Z => HasPolyRequestCost party ctl Z

/-- The dummy adversary is eligible under `execCutSource` at the routed network port
`WordPort.sum party realNet`. -/
theorem execCutSource_eligible_dummy
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) :
    (execCutSource party realNet (WordPort.sum party realNet)).Eligible
      (WordPort.sum party realNet) (dummyAdversary 2 NetQ NetR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (WordPort.sum party realNet), trivial⟩

/-- Every strict-PPT environment is admitted by `execCutSource` against the dummy adversary across
every static corruption set `C : Finset (Fin 2)`. -/
theorem execCutSource_tests_dummy
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR}
    (hZ : Z.IsPPT party (WordPort.sum party realNet)) :
    (execCutSource party realNet (WordPort.sum party realNet)).Tests
      party (WordPort.sum party realNet) (dummyAdversary 2 NetQ NetR) C Z :=
  ⟨hZ, trivial, Computational.adversaryCap_dummy party (WordPort.sum party realNet) C Z⟩

/-- The dummy adversary is eligible under `composedExecCutSource` at
`Computational.outerNetPort party raw otParty subNet`. -/
theorem composedExecCutSource_eligible_dummy {NQ NR : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) :
    let outer := Computational.outerNetPort party raw otParty subNet
    (composedExecCutSource party raw otParty subNet outer).Eligible outer
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩

/-! ### 2. Finiteness, routing, and uniform strict-PPT certificates -/

private theorem finite_sfeInputBool : Finite (SFEInput Bool) :=
  Finite.of_injective (fun x : SFEInput Bool => match x with
    | .input b => some b
    | .query => none) fun a b h => by cases a <;> cases b <;> simp_all

private theorem finite_sfeOutputBool : Finite (SFEOutput Bool) :=
  Finite.of_injective (fun x : SFEOutput Bool => match x with
    | .output b => some b
    | .aborted => none) fun a b h => by cases a <;> cases b <;> simp_all

private theorem finite_sfeStateBool : Finite (SFEState 2 Bool) :=
  Finite.of_injective (fun s : SFEState 2 Bool => (s.inputs, s.delivered, s.aborted))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      cases h
      rfl

attribute [local instance] finite_sfeInputBool finite_sfeOutputBool finite_sfeStateBool
  finite_otInputBool finite_otOutputBool finite_otBackdoor finite_otBackdoorReply finite_otBoolState

private theorem inOT_handle_cases (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput Bool) ⊕ Unit) (s : Option Bool) :
    (∃ r, ((inOT κ C).handle q).run s = pure (r, s)) ∨
      ∃ (otq : Fin 2 × OTInput Bool)
        (f : Option (OTOutput Bool) → protocolSpec 2 (SFEInput Bool) (SFEOutput Bool) Unit Unit q)
        (s' : Option Bool),
        ((inOT κ C).handle q).run s =
          (ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool)) otq >>=
            fun o => pure (f o, s')) := by
  rcases q with ⟨i, x⟩ | ⟨⟩
  · fin_cases i <;> cases x
    · exact .inr ⟨(0, .send ⟨false, _⟩), fun _ => none, s, rfl⟩
    · exact .inl ⟨none, rfl⟩
    · exact .inr ⟨(1, .choose _), fun _ => none, s.or (some _), rfl⟩
    · exact .inr ⟨(1, .query), _, s, rfl⟩
  · exact .inl ⟨(), rfl⟩

private def finiteProtocolCert {ιI : Type} {I : ιI → Type} {State NQ NR : Type}
    [Finite State] [Finite NQ] (iI : WordInterface I)
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (net : WordPort NQ NR) (initial : State)
    (step : Finset (Fin 2) → (q : (Fin 2 × SFEInput Bool) ⊕ NQ) → State →
      ProbOracleComp I (protocolSpec 2 (SFEInput Bool) (SFEOutput Bool) NQ NR q × State))
    {enc : State ↪ List Bool} (dec : Decoder enc) (capacity : ℕ)
    (fits : ∀ s, (enc s).length ≤ capacity)
    (lower : ∀ C q s, IsOraclePPTOn (Operation := iI.Channel) encUnary (encProd encBits encBits)
      (fun limit => (fun r => ((WordInterface.protocol party net).reply q r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith iI limit (step C q s))) :
    PPTCertificate (n := 2) (fun _ C => { State := State, init := pure initial, handle := step C })
      iI (WordInterface.protocol party net) where
  codec _ _ := WordCodec.ofDecoder dec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (enc initial)).isPPTOn
  normalize := WordCodec.computable_normalize_ofDecoder dec
  handle := by
    let exported := WordInterface.protocol party net
    let Call := PPTParam 2 × (exported.Channel × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam 2) (encFinite exported.Channel) encBits
    have _ := dec.computableInPolyTime
    have _ := exported.computable_fixedDecodeQuery
    let tag : Call → Finset (Fin 2) × ((Fin 2 × SFEInput Bool) ⊕ NQ) × State :=
      fun x => (x.1.corrupted, exported.decodeQuery x.2.1.1 x.2.1.2, dec.decode x.2.2)
    have hcases := IsOraclePPTOn.finite_cases (input := encCall)
      (tagEncoding := encProd (encFinite (Finset (Fin 2))) (encProd (encFinite _) enc))
      (tag := tag)
      (branch := fun ⟨C, q, s⟩ (x : Call) =>
        (fun r => (exported.reply q r.1, enc r.2)) <$>
          ProbOracleComp.lowerWith iI x.1.replyBound (step C q s))
      (by polytime [encCall, encHandlerCall, tag])
      (fun ⟨C, q, s⟩ => (lower C q s).preprocess (input := encCall)
        (prepare := fun x => x.1.replyBound) (by polytime [encCall, encHandlerCall]))
    exact hcases.of_eq fun _ => rfl
  growth _ _ := capacity
  growth_poly := PolyBounded.const capacity
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (fits v.2).trans (Nat.le_add_left _ _)

/-- `ReceiverAnd.functionality` is uniform strict PPT over every pair of polynomial-time-decodable
party and backdoor word ports (`#10521`). -/
theorem functionality_isPPT
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) :
    functionality.IsPPT party back := by
  let _ : Nonempty (SFEState 2 Bool) := ⟨{}⟩
  let decS : Decoder (encFinite (SFEState 2 Bool)) := Decoder.finite (SFEState 2 Bool)
  let andFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => x 0 && x 1
  let inFn : (Fin 2 × SFEInput Bool) × SFEState 2 Bool →
      Option (SFEOutput Bool) × SFEState 2 Bool
    | ((i, .input b), s) => SFEState.input andFn i (.input b) s
    | ((0, .query), s) => (none, s)
    | ((1, .query), s) => SFEState.input andFn 1 .query s
  let bkFn : OTBackdoor × SFEState 2 Bool → OTBackdoorReply × SFEState 2 Bool
    | (.query, s) =>
      (.status ⟨(s.inputs 0).isSome, (s.inputs 1).isSome, s.delivered 1, s.aborted⟩, s)
    | (.deliver, s) => (.ack, (SFEState.backdoor (.deliver 1) s).2)
    | (.abort, s) =>
      if s.delivered 1 then (.ack, s) else (.ack, (SFEState.backdoor .abort s).2)
  refine ⟨{
    stateCodec := WordCodec.ofDecoder decS
    init := (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin 2))))
      (encOut := encBits) (encFinite (SFEState 2 Bool) {})).isPPTOn.congr fun _ => rfl
    onInput := IdealFunctionality.wordStep_isPPTOn decS inFn
      (fun q => functionality.onInput q.1 q.2)
      (fun ⟨i, x⟩ s => by fin_cases i <;> cases x <;> rfl)
      (ComputableInPolyTime.of_finite inFn)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decS bkFn functionality.onBackdoor
      (fun b s => by
        cases b with
        | query | deliver => rfl
        | abort =>
          dsimp only [functionality, Gate.ideal, Gate.abort, Gate.Receiver, bkFn, StateT.run]
          simp only [Fin.mk_one]
          split_ifs <;> rfl)
      (ComputableInPolyTime.of_finite bkFn)
    normalize := decS.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card (SFEState 2 Bool)
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ res _ =>
      (Nat.le_of_lt (length_encFinite_lt (α := SFEState 2 Bool) res.2)).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ res _ =>
      (Nat.le_of_lt (length_encFinite_lt (α := SFEState 2 Bool) res.2)).trans
        (Nat.le_add_left _ _) }⟩

private def inOTCertificate
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool))) :
    PPTCertificate inOT (WordInterface.net otParty) (WordInterface.protocol party raw) :=
  finiteProtocolCert (WordInterface.net otParty) party raw (none : Option Bool)
    (fun C q => (inOT 0 C).handle q) (Decoder.option Decoder.bool) 2
    (fun s => by rcases s with _ | (_ | _) <;> decide)
    (fun C q s => by
      let exported := WordInterface.protocol party raw
      let encS := encOption encBool
      rcases inOT_handle_cases 0 C q s with ⟨r, hr⟩ | ⟨otq, f, s', hf⟩
      · refine (ComputableInPolyTime.const (encIn := encUnary)
          (encOut := encProd encBits encBits) (exported.reply q r, encS s)).isOraclePPTOn.of_eq
          fun _ => ?_
        dsimp only [StateT.run] at hr
        rw [hr]
        rfl
      · refine ((otParty.isOraclePPTOn_netCall (ComputableInPolyTime.const otq)
          ComputableInPolyTime.id').map
          (ComputableInPolyTime.of_finite (encIn := otParty.reply)
            (encOut := encProd encBits encBits)
            fun o => (exported.reply q (f o), encS s'))).of_eq fun _ => ?_
        dsimp only [StateT.run] at hf
        rw [hf]
        simp only [ProbOracleComp.lowerWith, WordInterface.net, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]
        rfl)

/-- The honest hybrid protocol `inOT` is uniform strict PPT over arbitrary party, raw-network, and
bit-OT party word ports. -/
theorem inOT_isPPT
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool))) :
    inOT.IsPPT party raw otParty :=
  ⟨inOTCertificate party raw otParty⟩

private theorem inOT_handle_cost
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    {cQ : ℕ} (hcQ : ∀ q : Fin 2 × OTInput Bool, (otParty.query q).length + 1 ≤ cQ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × SFEInput Bool) ⊕ Unit) (s : Option Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun otq => (otParty.query otq).length + 1)
      (((inOT κ C).handle q).run s) cQ := by
  rcases inOT_handle_cases κ C q s with ⟨r, hr⟩ | ⟨otq, f, s', hf⟩
  · rw [hr]
    exact .pure _ cQ
  · rw [hf]
    exact ((OracleComp.IsCostBounded.query (Sum.inr otq)).bind fun _ => .pure _ 0).mono
      (by simpa only [Nat.add_zero, Sum.elim_inr] using hcQ otq)

/-- Composing `inOT` with any uniform strict-PPT bit-OT protocol `π` yields a uniform strict-PPT
protocol over `(party, WordPort.sum raw (WordPort.sum otParty subNet))`, for arbitrary word ports
(`#10521`, `#1212`). -/
theorem compose_inOT_isPPT {NQ NR : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    (hπ : π.IsPPT otParty subNet) :
    (compose inOT π).IsPPT party (WordPort.sum raw (WordPort.sum otParty subNet)) := by
  obtain ⟨cQ, hcQ⟩ := (Set.finite_range fun q => (otParty.query q).length + 1).bddAbove
  let subRouted := WordPort.sum otParty subNet
  let netPort := WordPort.sum raw subRouted
  let budget (_ : PPTParam 2) (w : List Bool) : ℕ :=
    cQ + (netPort.query (netPort.queryDecoder.decode w)).length + 1
  have hbudget : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := netPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [budget]
  refine ((inOTCertificate party raw otParty).hybridWrap
      (nq := subRouted)).isPPT_comp_of_steady_cost
    (hπ.corruptRouter (WordPort.computable_partyIndex_of_finite otParty))
    (fun _ _ _ => le_rfl) budget hbudget fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact (isCostBounded_liftParty subRouted
      (inOT_handle_cost otParty (fun q => hcQ ⟨q, rfl⟩) p.secParam p.corrupted
        (.inl (party.queryDecoder.decode w)) s)).mono
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1))
  · change OracleComp.IsCostBounded _ (((hybridWrap (inOT p.secParam p.corrupted)).handle
      (.inr (netPort.queryDecoder.decode w))).run s) (budget p w)
    cases hq : netPort.queryDecoder.decode w with
    | inl u =>
      rw [hybridWrap_handle_inr_inl (inOT p.secParam p.corrupted) u s]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((isCostBounded_liftParty subRouted
          (inOT_handle_cost otParty (fun q => hcQ ⟨q, rfl⟩) p.secParam p.corrupted (.inr u) s)).mono
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1)))
    | inr sq =>
      rw [hybridWrap_handle_inr_inr (inOT p.secParam p.corrupted) sq s]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0).mono ?_)
      rw [Nat.zero_add]
      dsimp only [budget]
      rw [hq]
      exact Nat.add_le_add_right ((Nat.le_succ _).trans (Nat.le_add_left _ _)) 1

private theorem exists_pure_fot_routed (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) OTBackdoor) (s : OTState Bool) :
    ∃ v, ((corruptRouter C ((fot Bool).toProtocol κ C)).handle q).run s = pure v := by
  have hIn (i : Fin 2) (x : OTInput Bool) : ∃ v, (fot Bool).onInput i x s = pure v := by
    fin_cases i <;> cases x <;> dsimp only [fot] <;> split_ifs <;> exact ⟨_, rfl⟩
  have hBk (b : OTBackdoor) : ∃ v, (fot Bool).onBackdoor b s = pure v := by
    cases b <;> dsimp only [fot] <;> (try split_ifs) <;> exact ⟨_, rfl⟩
  have hmap {α β : Type} (g : α → β) {p : ProbComp (α × OTState Bool)} {r : α} {s' : OTState Bool}
      (hp : p = pure (r, s')) :
      (fun x : α × OTState Bool => (g x.1, x.2)) <$>
        ProbOracleComp.sample (spec := OracleSpec.empty) p = pure (g r, s') := by
    rw [hp, ProbOracleComp.sample_pure, map_pure]
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | b)
  · by_cases hi : i ∈ C <;> simp only [corruptRouter, hi, ↓reduceIte]
    · exact ⟨(none, s), rfl⟩
    · obtain ⟨v, hv⟩ := hIn i x
      exact ⟨v, (congrArg (ProbOracleComp.sample (spec := OracleSpec.empty)) hv).trans
        (ProbOracleComp.sample_pure v)⟩
  · by_cases hi : i ∈ C <;> simp only [corruptRouter, routeNet, hi, ↓reduceIte]
    · obtain ⟨⟨r, s'⟩, hv⟩ := hIn i x
      exact ⟨(.inl r, s'), (StateT.run_map _ _ _).trans (hmap Sum.inl hv)⟩
    · exact ⟨(.inl none, s), rfl⟩
  · obtain ⟨⟨r, s'⟩, hv⟩ := hBk b
    exact ⟨(.inr r, s'), (StateT.run_map _ _ _).trans (hmap Sum.inr hv)⟩

/-- Every activation of `compose inOT (fot Bool).toProtocol κ C` is deterministic and reduces to a
single `pure` result with no oracle or sampling calls. -/
theorem exists_pure_compose_inOT_fot_handle (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput Bool) ⊕ ProtocolNetQ) (s : Option Bool × OTState Bool) :
    ∃ v, ((compose inOT (fot Bool).toProtocol κ C).handle q).run s = pure v := by
  rcases s with ⟨s₁, s₂⟩
  let K := corruptRouter C ((fot Bool).toProtocol κ C)
  let sK : K.State := s₂
  change ∃ v, Equiv.prodAssoc _ _ _ <$>
    K.runFrom (((hybridWrap (inOT κ C)).handle q).run s₁) sK = pure v
  rcases q with ⟨i, x⟩ | (⟨⟩ | sq)
  · rw [hybridWrap_handle_inl (inOT κ C) (i, x) s₁]
    rcases inOT_handle_cases κ C (.inl (i, x)) s₁ with ⟨r, hr⟩ | ⟨⟨j, y⟩, f, s₁', hf⟩
    · rw [hr]
      exact ⟨(r, (s₁, s₂)), rfl⟩
    · obtain ⟨⟨o, s₂'⟩, hK⟩ := exists_pure_fot_routed κ C (.inl (j, y)) s₂
      have hK' : (K.handle (.inl (j, y))).run sK = pure (o, s₂') := hK
      have hrun : K.runFrom (ProbOracleComp.query (.inl (j, y)) >>= fun o => pure (f o, s₁')) sK =
          pure ((f o, s₁'), s₂') := by
        rw [Machine.runFrom_bind, Machine.runFrom_query, hK']
        rfl
      rw [hf]
      exact ⟨(f o, (s₁', s₂')),
        (congrArg (Equiv.prodAssoc _ _ _ <$> ·) hrun).trans (map_pure _ _)⟩
  · exact ⟨(.inl (), (s₁, s₂)), rfl⟩
  · obtain ⟨⟨r, s₂'⟩, hK⟩ := exists_pure_fot_routed κ C (.inr sq) s₂
    have hK' : (K.handle (.inr sq)).run sK = pure (r, s₂') := hK
    have hrun : K.runFrom ((fun u => (Sum.inr (α := Unit) u, s₁)) <$>
        ProbOracleComp.query (.inr sq)) sK = pure ((Sum.inr r, s₁), s₂') := by
      rw [Machine.runFrom_map, Machine.runFrom_query, hK']
      rfl
    rw [hybridWrap_handle_inr_inr (inOT κ C) sq s₁]
    exact ⟨(.inr r, (s₁, s₂')),
      (congrArg (Equiv.prodAssoc _ _ _ <$> ·) hrun).trans (map_pure _ _)⟩

/-- The OT-hybrid protocol `compose inOT (fot Bool).toProtocol` is uniform strict PPT over
arbitrary polynomial-time-decodable party and unrouted network word ports (not restricted to a
`WordPort.sum` decomposition of `realNet`). -/
theorem compose_inOT_fot_isPPT
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) :
    (compose inOT (fot Bool).toProtocol).IsPPT party realNet := by
  let _ : Nonempty (Option Bool × OTState Bool) := ⟨(none, {})⟩
  let decS := Decoder.finite (Option Bool × OTState Bool)
  refine ⟨finiteProtocolCert WordInterface.empty party realNet
    ((none, {}) : Option Bool × OTState Bool)
    (fun C q => (compose inOT (fot Bool).toProtocol 0 C).handle q) decS
    (Nat.card (Option Bool × OTState Bool))
    (fun s => Nat.le_of_lt (length_encFinite_lt s))
    (fun C q s => ?_)⟩
  let Out := protocolSpec 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR q ×
    (Option Bool × OTState Bool)
  obtain ⟨v, hv⟩ := exists_pure_compose_inOT_fot_handle 0 C q s
  let encOut (r : Out) : List Bool × List Bool :=
    ((WordInterface.protocol party realNet).reply q r.1, encFinite (Option Bool × OTState Bool) r.2)
  exact (ComputableInPolyTime.const (encIn := encUnary) (encOut := encProd encBits encBits)
    (encOut v)).isOraclePPTOn.of_eq fun lim =>
      (congrArg (fun p : ProbOracleComp OracleSpec.empty Out =>
        encOut <$> ProbOracleComp.lowerWith WordInterface.empty lim p) hv).symm

/-! ### 3. Global reply bounds, unconditional `ProtocolCap`, and `ExecCap` -/

/-- `ReceiverAnd.simulator` is globally reply-bounded (by a constant) over arbitrary ideal and real
network word ports. -/
theorem simulator_isReplyBounded
    (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply))
    (real : WordPort NetQ NetR) :
    Machine.IsReplyBounded simulator (WordInterface.net ideal) (WordInterface.net real) := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun r : NetR => (real.reply r).length).bddAbove
  exact ⟨fun _ => b, PolyBounded.const b, fun _ _ _ x _ => hb ⟨x.1, rfl⟩⟩

/-- `ReceiverAnd.inOT` is globally reply-bounded (by a constant) over arbitrary word ports. -/
theorem inOT_isReplyBounded
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool))) :
    Machine.IsReplyBounded inOT (WordInterface.net otParty) (WordInterface.protocol party raw) :=
  Machine.isReplyBounded_protocol_of_finite inOT (WordInterface.net otParty) party raw

/-- `compose inOT (fot Bool).toProtocol` is globally reply-bounded (by a constant) over arbitrary
party and unrouted network word ports. -/
theorem compose_inOT_fot_isReplyBounded
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) :
    Machine.IsReplyBounded (compose inOT (fot Bool).toProtocol) WordInterface.empty
      (WordInterface.protocol party realNet) :=
  Machine.isReplyBounded_protocol_of_finite _ WordInterface.empty party realNet

/-- `ReceiverAnd.functionality.toProtocol` is globally reply-bounded (by a constant) over arbitrary
party and backdoor word ports. -/
theorem functionality_isReplyBounded
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) :
    Machine.IsReplyBounded functionality.toProtocol WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ WordInterface.empty party back

/-- `compose inOT (fot Bool).toProtocol` satisfies `Computational.ProtocolCap` unconditionally
across all word ports, adversaries, static corruption sets `C`, and environments `Z`. -/
theorem protocolCap_compose_inOT_fot {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) :
    Computational.ProtocolCap party realNet (compose inOT (fot Bool).toProtocol) A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    (compose_inOT_fot_isReplyBounded party realNet).routeCorrupt

/-- `ReceiverAnd.functionality.toProtocol` satisfies `Computational.ProtocolCap` unconditionally
across all word ports, simulators, static corruption sets `C`, and environments `Z`. -/
theorem protocolCap_functionality {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply)
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) :
    Computational.ProtocolCap party back functionality.toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (functionality_isReplyBounded party back).routeCorrupt

/-- Over any finite-reply control port (`Finite R`, including `WordPort.sum party realNet`),
`compose inOT (fot Bool).toProtocol` satisfies `Computational.ExecCap` unconditionally across all
adversaries, static corruption sets `C`, and environments `Z`. -/
theorem execCap_compose_inOT_fot_of_finiteControl {Q R : Type} [Finite R]
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (ctl : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) :
    Computational.ExecCap party realNet ctl (compose inOT (fot Bool).toProtocol) A C Z :=
  ⟨Computational.ReplyCap.of_global Z C (Machine.isReplyBounded_protocol_of_finite _ _ party ctl),
    protocolCap_compose_inOT_fot party realNet A C Z⟩

/-- Over any finite-reply control port (`Finite R`), `ReceiverAnd.functionality.toProtocol`
satisfies `Computational.ExecCap` unconditionally across all simulators, static corruption sets
`C`, and environments `Z`. -/
theorem execCap_functionality_of_finiteControl {Q R : Type} [Finite R]
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R)
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) :
    Computational.ExecCap party back ctl functionality.toProtocol S C Z :=
  ⟨Computational.ReplyCap.of_global Z C (Machine.isReplyBounded_protocol_of_finite _ _ party ctl),
    protocolCap_functionality party back S C Z⟩

/-- Over an arbitrary control port `ctl`, `compose inOT (fot Bool).toProtocol` satisfies
`Computational.ExecCap` for every strict-PPT adversary `A` and `HasPolyRequestCost` environment `Z`,
requiring neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded` (`#10521`). -/
theorem execCap_compose_inOT_fot_of_cost {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R}
    (hA : A.IsPPT (WordPort.sum party realNet) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : HasPolyRequestCost party ctl Z) :
    Computational.ExecCap party realNet ctl (compose inOT (fot Bool).toProtocol) A C Z :=
  ⟨(hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hZ,
    protocolCap_compose_inOT_fot party realNet A C Z⟩

/-- Over an arbitrary control port `ctl`, `ReceiverAnd.functionality.toProtocol` satisfies
`Computational.ExecCap` for every strict-PPT simulator `S` and `HasPolyRequestCost` environment `Z`,
requiring neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded` (`#10521`). -/
theorem execCap_functionality_of_cost {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R)
    {S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT (WordPort.sum party back) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : HasPolyRequestCost party ctl Z) :
    Computational.ExecCap party back ctl functionality.toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := party)).replyCapOn_of_cost C Z hZ,
    protocolCap_functionality party back S C Z⟩

/-! ### 4. Zero-error `Profile.execCut` emulation, `BoundedEmulation`, and `Realizes` -/

/-- Exact zero-error `Computational.RuntimeBudget` witness for `compose inOT (fot Bool).toProtocol`
from `execCutRuntimeSource` into `execCutRuntimeTarget`, pairing any strict-PPT adversary `A` with
`compSim simulator A` across arbitrary word ports and all static corruption sets (`#10521`). -/
theorem execCut_concreteWitness {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R}
    (hA : (execCutSource party realNet ctl).Eligible ctl A) :
    Computational.ConcreteWitness (execCutRuntimeSource party realNet ctl)
      (execCutRuntimeTarget party back ctl)
      (compose inOT (fot Bool).toProtocol) functionality.toProtocol
      A (compSim simulator A) (fun _ b => b) (fun _ _ => 0) :=
  let hsim := strictSimulation (WordPort.sum party back) (WordPort.sum party realNet) ctl hA.1
  Computational.ConcreteWitness.of_eval_eq ⟨hsim.1, trivial⟩
    (fun _ _ C Z _ h =>
      ⟨⟨Computational.adversaryCap_compSim
          (simulator_isReplyBounded (WordPort.sum party back) (WordPort.sum party realNet)) h.1.2,
        protocolCap_functionality party back _ C Z⟩, h.2⟩)
    (fun C Z κ z => congrArg ProbComp.eval (hsim.2 C Z κ z))

/-- Exact zero-error `Computational.RuntimeBudget` concrete emulation of `functionality.toProtocol`
by `compose inOT (fot Bool).toProtocol` from `execCutRuntimeSource` into `execCutRuntimeTarget`
across arbitrary word ports and all static corruption sets (`#10521`). -/
theorem execCut_concreteEmulates {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R) :
    Computational.ConcreteEmulates (execCutRuntimeSource party realNet ctl)
      (execCutRuntimeTarget party back ctl)
      (compose inOT (fot Bool).toProtocol) functionality.toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim simulator _, execCut_concreteWitness party realNet back ctl hA⟩

/-- `Computational.Profile.execCut`-hardened dummy-adversary witness pairing `dummyAdversary`
directly with `simulator` across every static corruption set `C : Finset (Fin 2)` and arbitrary
word ports (`#10521`). -/
theorem execCut_dummy_witness
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) :
    let routed := WordPort.sum party realNet
    Computational.Witness party routed
      (execCutSource party realNet routed) (execCutTarget party back routed)
      (compose inOT (fot Bool).toProtocol) functionality.toProtocol
      (dummyAdversary 2 NetQ NetR) simulator where
  eligible := ⟨⟨simulatorCertificate (WordPort.sum party back) (WordPort.sum party realNet)⟩,
    trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_functionality_of_finiteControl party back (WordPort.sum party realNet)
      simulator C Z⟩
  close C Z _ :=
    Computational.Close.of_eval_eq fun κ z => congrArg ProbComp.eval (exec_inOT_eq C Z κ z)

/-- `Computational.Profile.execCut`-hardened asymptotic witness pairing any strict-PPT adversary `A`
with `compSim simulator A` across arbitrary word ports and all static corruption sets (`#10521`),
derived from `execCut_concreteWitness`. -/
theorem execCut_witness {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R}
    (hA : (execCutSource party realNet ctl).Eligible ctl A) :
    Computational.Witness party ctl
      (execCutSource party realNet ctl) (execCutTarget party back ctl)
      (compose inOT (fot Bool).toProtocol) functionality.toProtocol
      A (compSim simulator A) :=
  (execCut_concreteWitness party realNet back ctl hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- `Computational.Profile.execCut`-hardened asymptotic UC emulation of `functionality.toProtocol`
by `compose inOT (fot Bool).toProtocol` from `execCutSource` into `execCutTarget` across arbitrary
word ports and all static corruption sets (`#10521`), derived from `execCut_concreteEmulates`. -/
theorem execCut_emulatesOn {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R) :
    Computational.EmulatesOn party ctl
      (execCutSource party realNet ctl) (execCutTarget party back ctl)
      (compose inOT (fot Bool).toProtocol) functionality.toProtocol :=
  (execCut_concreteEmulates party realNet back ctl).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Full `Computational.BoundedEmulation` of `functionality.toProtocol` by
`compose inOT (fot Bool).toProtocol` over arbitrary word ports and all static corruption sets
`C : Finset (Fin 2)` in the two-party, single-session, pull-based word-port model over local ideal
`fot Bool`, with zero computational hardness assumptions (`#10521`, `#1212`; not ITM UC
[Canetti2020]). -/
theorem boundedEmulation_receiverAnd {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R) :
    Computational.BoundedEmulation party ctl realNet back
      (compose inOT (fot Bool).toProtocol) functionality.toProtocol where
  routing := WordPort.computable_partyIndex_of_finite party
  real := compose_inOT_fot_isPPT party realNet
  ideal := (functionality_isPPT party back).toProtocol
  emulates := (execCut_emulatesOn party realNet back ctl).mono (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ h => ⟨h.1, trivial, h.2.1⟩) (fun _ _ _ _ _ _ _ h => h)

/-- Unrestricted `Computational.Realizes` of `functionality` by `compose inOT (fot Bool).toProtocol`
over arbitrary word ports and all static corruption sets `C : Finset (Fin 2)` in the two-party,
single-session, pull-based word-port model over local ideal `fot Bool` with uniform strict-PPT
auxiliary-input samplers and zero hardness assumptions (not ITM UC [Canetti2020]). Note that
`Computational.Realizes` uses uncapped `Computational.Profile.all` and does not enforce
`Computational.ExecCap` on unbounded control ports; see `boundedEmulation_receiverAnd` and
`execCut_emulatesOn` for the `Profile.execCut`-hardened statements (`#10521`). -/
theorem computationallyRealizes_receiverAnd {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR)
    (back : WordPort OTBackdoor OTBackdoorReply) (ctl : WordPort Q R) :
    Computational.Realizes (compose inOT (fot Bool).toProtocol) functionality
      party ctl realNet back where
  honest := compose_inOT_fot_isPPT party realNet
  simulate A hA :=
    let hsim := strictSimulation (party.sum back) (party.sum realNet) ctl hA
    ⟨compSim simulator A, hsim.1, fun C Z _ =>
      Computational.Close.of_eval_eq fun κ z => congrArg ProbComp.eval (hsim.2 C Z κ z)⟩

/-- Under `execCutSource` and any static corruption set `C : Finset (Fin 2)`, one uniform closed
strict-PPT machine realizes the untruncated ideal execution output law of
`functionality.toProtocol` with `compSim simulator A` (`#10521`). -/
theorem isPPT_ideal_exec_execCut {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R}
    (hA : (execCutSource party realNet ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : (execCutSource party realNet ctl).Tests party ctl A C Z) :
    IsPPT encBool fun κ z => exec functionality.toProtocol (compSim simulator A) C Z κ z :=
  (execCut_witness party realNet fotBoolBackPort ctl hA).isPPT_ideal_exec rfl
    (fun ht =>
      ((Computational.Profile.tests_execCut_iff party fotBoolBackPort ctl
        functionality.toProtocol _ C Z).mp ht).2)
    (WordPort.computable_partyIndex_of_finite party)
    (functionality_isPPT party fotBoolBackPort).toProtocol hZ

/-- Under `execCutSource` and any static corruption set `C : Finset (Fin 2)`, one uniform closed
strict-PPT machine realizes the untruncated real execution output law of
`compose inOT (fot Bool).toProtocol` with `A` (`#10521`). -/
theorem isPPT_real_exec_execCut {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R}
    (hA : (execCutSource party realNet ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : (execCutSource party realNet ctl).Tests party ctl A C Z) :
    IsPPT encBool fun κ z => exec (compose inOT (fot Bool).toProtocol) A C Z κ z :=
  (isPPT_ideal_exec_execCut party realNet ctl hA C hZ).congr fun κ z =>
    congrArg ProbComp.eval
      ((strictSimulation (WordPort.sum party fotBoolBackPort) (WordPort.sum party realNet)
        ctl hA.1).2 C Z κ z).symm

/-! ### 5. `Profile.execCut` composition transfer for substituted bit-OT protocols -/

/-- For any strict-PPT bit-OT protocol `π`, `compose inOT π` satisfies `Computational.ExecCap`
against every strict-PPT `AdversaryRequestCostBounded` adversary `A` and `HasPolyRequestCost`
environment `Z` (without `SteadyAdversaryAdmissible`), via `Computational.execCap_of_cost`. -/
theorem execCap_compose_inOT_of_cost {NQ NR Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    (hπ : π.IsPPT otParty subNet)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
      (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ) (Unit ⊕ RoutedNetR (OTOutput Bool) NR) Q R}
    (hA : A.IsPPT (Computational.outerNetPort party raw otParty subNet) ctl)
    (hAcost : AdversaryRequestCostBounded
      (Computational.outerNetPort party raw otParty subNet) ctl A)
    (C : Finset (Fin 2)) {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : HasPolyRequestCost party ctl Z) :
    Computational.ExecCap party (WordPort.sum raw (WordPort.sum otParty subNet)) ctl
      (compose inOT π) A C Z :=
  Computational.execCap_of_cost party (WordPort.sum raw (WordPort.sum otParty subNet)) ctl
    (WordPort.computable_partyIndex_of_finite party)
    (compose_inOT_isPPT party raw otParty subNet hπ) hA hAcost C Z hZ

/-- For any strict-PPT bit-OT protocol `π`, the untruncated real execution of `compose inOT π` with
any strict-PPT `AdversaryRequestCostBounded` adversary `A` and strict-PPT `HasPolyRequestCost`
environment `Z` is uniform strict PPT in `(1^κ, z)` (without `SteadyAdversaryAdmissible`), via
`isPPT_exec_of_cost`. -/
theorem isPPT_real_exec_compose_inOT_of_cost {NQ NR Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    (hπ : π.IsPPT otParty subNet)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
      (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ) (Unit ⊕ RoutedNetR (OTOutput Bool) NR) Q R}
    (hA : A.IsPPT (Computational.outerNetPort party raw otParty subNet) ctl)
    (hAcost : AdversaryRequestCostBounded
      (Computational.outerNetPort party raw otParty subNet) ctl A)
    (C : Finset (Fin 2)) {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : Z.IsPPT party ctl) (hZcost : HasPolyRequestCost party ctl Z) :
    IsPPT encBool fun κ z => exec (compose inOT π) A C Z κ z :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex_of_finite party)
    (compose_inOT_isPPT party raw otParty subNet hπ) hA hAcost C hZ hZcost

private theorem routed_inOT_handle_cases {NQ NR : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) {cR : ℕ}
    (hcR : ∀ r : Option (OTOutput Bool), (otParty.reply r).length ≤ cR)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput Bool) ⊕
      RoutedNetQ 2 (SFEInput Bool) (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ))
    (s : Option Bool) :
    let iSub := WordInterface.exec otParty (WordPort.sum otParty subNet)
    let iOut := WordInterface.exec party (Computational.outerNetPort party raw otParty subNet)
    let P := routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) NQ)
      (NR := RoutedNetR (OTOutput Bool) NR) (inOT κ C))
    (∃ r, (P.handle q).run s = pure (r, s)) ∨
      ∃ (q' : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) NQ)
        (f : execSpec 2 (OTInput Bool) (OTOutput Bool)
          (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR) q' →
          execSpec 2 (SFEInput Bool) (SFEOutput Bool)
            (RoutedNetQ 2 (SFEInput Bool) (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ))
            (RoutedNetR (SFEOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) NR)) q)
        (s' : Option Bool),
        (P.handle q).run s = (ProbOracleComp.query q' >>= fun u => pure (f u, s')) ∧
        ∀ u, (iSub.reply q' u).length ≤ max (iOut.reply q (f u)).length cR := by
  intro iSub iOut P
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | sq))
  · by_cases hi : i ∈ C <;> simp only [P, routeCorrupt, hi, ↓reduceIte]
    · exact .inl ⟨none, rfl⟩
    · rw [hybridWrap_handle_inl (inOT κ C) (i, x) s]
      rcases inOT_handle_cases κ C (.inl (i, x)) s with ⟨r, hr⟩ | ⟨otq, f, s', hf⟩
      · exact .inl ⟨r, hr ▸ rfl⟩
      · exact .inr ⟨.inl otq, f, s', hf ▸ rfl, fun u => (hcR u).trans (le_max_right _ _)⟩
  · by_cases hi : i ∈ C <;> simp only [P, routeCorrupt, routeNet, hi, ↓reduceIte]
    · rcases inOT_handle_cases κ C (.inl (i, x)) s with ⟨r, hr⟩ | ⟨otq, f, s', hf⟩
      · refine .inl ⟨.inl r, (StateT.run_map _ _ _).trans ?_⟩
        rw [hybridWrap_handle_inl (inOT κ C) (i, x) s, hr]
        rfl
      · refine .inr ⟨.inl otq, fun o => .inl (f o), s', (StateT.run_map _ _ _).trans ?_,
          fun u => (hcR u).trans (le_max_right _ _)⟩
        rw [hybridWrap_handle_inl (inOT κ C) (i, x) s, hf]
        rfl
    · exact .inl ⟨.inl none, rfl⟩
  · exact .inl ⟨.inr (.inl ()), rfl⟩
  · exact .inr ⟨.inr sq, fun u => .inr (.inr u), s, rfl, fun u =>
      (Nat.le_add_right ((WordPort.sum otParty subNet).reply u).length 2).trans (le_max_left _ _)⟩

private theorem repliesFitOn_runFrom_inOT {NQ NR α σ : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) {cR b L : ℕ}
    (hcR : ∀ r : Option (OTOutput Bool), (otParty.reply r).length ≤ cR)
    (κ : ℕ) (C : Finset (Fin 2))
    (K : Machine OracleSpec.empty
      (execSpec 2 (OTInput Bool) (OTOutput Bool)
        (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)))
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    {prog : ProbOracleComp (execSpec 2 (SFEInput Bool) (SFEOutput Bool)
      (RoutedNetQ 2 (SFEInput Bool) (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ))
      (RoutedNetR (SFEOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) NR))) α}
    {st : Option Bool × K.State} {sO : σ}
    (hfit : RepliesFitOn
      (routeCorrupt C ((hybridWrap (inOT κ C)).comp K)) WordInterface.empty
      (WordInterface.exec party (Computational.outerNetPort party raw otParty subNet))
      b L o prog st sO) :
    RepliesFitOn K WordInterface.empty
      (WordInterface.exec otParty (WordPort.sum otParty subNet))
      b (max L cR) o
      (Prod.fst <$> (routeCorrupt C (hybridWrap (inOT κ C))).runFrom prog st.1) st.2 sO := by
  let P := routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) NQ)
    (NR := RoutedNetR (OTOutput Bool) NR) (inOT κ C))
  let M := routeCorrupt C ((hybridWrap (inOT κ C)).comp K)
  refine RepliesFitOn.rec (m := M)
    (motive := fun prog st sO _ =>
      let sp : P.State × K.State := st
      RepliesFitOn K WordInterface.empty (WordInterface.exec otParty (WordPort.sum otParty subNet))
        b (max L cR) o (Prod.fst <$> P.runFrom prog sp.1) sp.2 sO)
    (fun a st sO => .pure a (show P.State × K.State from st).2 sO)
    (fun _ ih => .coin ih) ?_ hfit
  intro q cont st sO fits _ ih
  let sP : P.State := (show P.State × K.State from st).1
  let sK : K.State := (show P.State × K.State from st).2
  let supp {β : Type} (p : ProbOracleComp OracleSpec.empty β) :=
    (ProbOracleComp.runWith o (ProbOracleComp.lowerWith WordInterface.empty b p) sO).support
  have hrc : (M.handle q).run st = Equiv.prodAssoc _ _ _ <$> K.runFrom ((P.handle q).run sP) sK :=
    routeCorrupt_comp_handle C (hybridWrap (inOT κ C)) K q (sP, sK)
  have hrun : P.runFrom (PFunctor.FreeM.liftBind (Sum.inr q) cont) sP =
      (P.handle q).run sP >>= fun y => P.runFrom (cont y.1) y.2 :=
    (Machine.runFrom_bind P (ProbOracleComp.query q) cont sP).trans
      (congrArg (· >>= _) (Machine.runFrom_query P q sP))
  change RepliesFitOn K _ _ b (max L cR) o
    (Prod.fst <$> P.runFrom (PFunctor.FreeM.liftBind (Sum.inr q) cont) sP) sK sO
  rw [hrun]
  rcases routed_inOT_handle_cases party raw otParty subNet hcR κ C q sP with
    ⟨r, hr⟩ | ⟨q', f, sP', hf, hrep⟩
  · have hr' : (P.handle q).run sP = pure (r, sP) := hr
    rw [hr', pure_bind]
    refine ih ((r, st), sO) ?_
    rw [hrc, hr', Machine.runFrom_pure, map_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · let sP'' : P.State := sP'
    have hf' : (P.handle q).run sP = (ProbOracleComp.query q' >>= fun u => pure (f u, sP'')) := hf
    rw [hf', bind_assoc, map_bind]
    simp only [pure_bind]
    have hcomp : (M.handle q).run st =
        (fun x => (f x.1, (show M.State from (sP'', x.2)))) <$> (K.handle q').run sK := by
      rw [hrc, hf', Machine.runFrom_bind, Machine.runFrom_query]
      simp only [Machine.runFrom_pure, bind_pure_comp, Functor.map_map]
      rfl
    have hmem : ∀ x ∈ supp ((K.handle q').run sK),
        ((f x.1.1, (show M.State from (sP'', x.1.2))), x.2) ∈ supp ((M.handle q).run st) :=
      fun x hx => by
        simp only [supp, hcomp, ProbOracleComp.lowerWith_map, ProbOracleComp.runWith_map,
          PMF.mem_support_map_iff]
        exact ⟨x, hx, rfl⟩
    exact .query (fun x hx => (hrep x.1.1).trans (max_le_max_right cR (fits _ (hmem x hx))))
      fun x hx => ih _ (hmem x hx)

private theorem execCut_tests_innerTester {NQ NR Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
      (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ) (Unit ⊕ RoutedNetR (OTOutput Bool) NR) Q R}
    (hA : A.IsPPT (Computational.outerNetPort party raw otParty subNet) ctl)
    (C : Finset (Fin 2)) {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R}
    (hZ : Z.IsPPT party ctl)
    (hcap : Computational.ExecCap party (WordPort.sum raw (WordPort.sum otParty subNet)) ctl
      (compose inOT π) A C Z) :
    (Computational.Profile.execCut otParty subNet (WordPort.sum otParty subNet) π).Tests
      otParty (WordPort.sum otParty subNet) (dummyAdversary 2 _ _) C
      (Computational.innerTester inOT C A Z) := by
  refine ⟨Computational.innerTester_ppt_of_cuts (inOT_isPPT party raw otParty)
      (WordPort.computable_partyIndex_of_finite party) hA hZ hcap.1
      (Computational.ReplyCap.of_global _ C
        (inOT_isReplyBounded party raw otParty).hybridWrap.routeCorrupt),
    Computational.adversaryCap_dummy otParty (WordPort.sum otParty subNet) C _, ?_⟩
  dsimp only [Computational.ProtocolCap]
  rw [absorbAdversary_dummy]
  obtain ⟨cR, hcR⟩ := (Set.finite_range fun r => (otParty.reply r).length).bddAbove
  obtain ⟨cap, hcapP, hreach⟩ := hcap.2
  refine ⟨fun e => max (cap e) cR, by realize_ppt, fun e _ o sO sK hsK => ?_⟩
  let sK' : (π e.secParam C).State := sK
  have hinit : ((none : Option Bool), sK') ∈
      (corruptRouter C (compose inOT π e.secParam C)).init.eval.support := by
    change ((none : Option Bool), sK') ∈
      ((π e.secParam C).init >>= fun sD => pure ((none : Option Bool), sD)).eval.support
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨sK', hsK, ?_⟩
    rw [ProbComp.eval_pure, PMF.support_pure]
    exact Set.mem_singleton_self _
  exact repliesFitOn_runFrom_inOT party raw otParty subNet (fun r => hcR ⟨r, rfl⟩) e.secParam C
    (corruptRouter C (π e.secParam C)) o (hreach e _ o sO (none, sK) hinit)

/-- Dummy-adversary `Computational.Close` composition transfer for `compose inOT π` from any
`Computational.Profile.execCut`-source witness `child` for `fot Bool` into an arbitrary child target
profile `pf` (only `child.close` is used, so neither a backdoor word port nor a `pf.network`
equality is required). -/
theorem close_compose_inOT_execCut_dummy_of_fot {NQ NR : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {pf : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    {S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    (hπ : π.IsPPT otParty subNet)
    (child : Computational.Witness otParty (WordPort.sum otParty subNet)
      (Computational.Profile.execCut otParty subNet (WordPort.sum otParty subNet) π) pf
      π (fot Bool).toProtocol (dummyAdversary 2 _ _) S)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool)
      (RoutedNetQ 2 (SFEInput Bool) (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ))
      (RoutedNetR (SFEOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) NR)))
    (hZ : (composedExecCutSource party raw otParty subNet
        (Computational.outerNetPort party raw otParty subNet)).Tests party
      (Computational.outerNetPort party raw otParty subNet) (dummyAdversary 2 _ _) C Z) :
    Computational.Close
      (exec (compose inOT π) (dummyAdversary 2 _ _) C Z)
      (exec functionality.toProtocol (compSim simulator (hybridSim S)) C Z) := by
  let outer := Computational.outerNetPort party raw otParty subNet
  obtain ⟨hDppt, hDsteady⟩ := composedExecCutSource_eligible_dummy party raw otParty subNet
  obtain ⟨hZppt, _, hZcost⟩ := hZ
  have hT := execCut_tests_innerTester party raw otParty subNet outer hDppt C hZppt
    (execCap_compose_inOT_of_cost party raw otParty subNet outer hπ hDppt
      hDsteady.requestCostBounded C hZcost)
  rw [Computational.innerTester, absorbAdversary_dummy] at hT
  have hc := child.close C (absorbHybrid C inOT Z) hT
  refine (Computational.Close.of_eval_eq fun κ z =>
      congrArg ProbComp.eval (exec_compose_dummy inOT π C Z κ z)).trans
    (hc.trans (Computational.Close.of_eval_eq fun κ z => ?_))
  have hsimEq : exec (compose inOT (fot Bool).toProtocol) (hybridSim S) C Z κ z =
      exec functionality.toProtocol (compSim simulator (hybridSim S)) C Z κ z :=
    (exec_eq_exec_dummy _ (hybridSim S) C Z κ z).trans
      ((exec_inOT_eq C (absorbAdversary C (hybridSim S) Z) κ z).trans
        (exec_compSim _ simulator (hybridSim S) C Z κ z).symm)
  exact (eval_exec_compose_hybridSim inOT (fot Bool).toProtocol S C Z κ z).symm.trans
    (congrArg ProbComp.eval hsimEq)

/-- Designated dummy-adversary `Profile.execCut` composition transfer for `ReceiverAnd` (`#10521`,
`#1212`; two-party, single-session, static-corruption, pull-based word-port model, not ITM UC
[Canetti2020]; testers restricted to `HasPolyRequestCost` via `composedExecCutSource`). Given any
strict-PPT bit-OT protocol `π` and a dummy-adversary witness `S` for `fot Bool` from
`Computational.Profile.execCut` into any child target profile `pf` with
`pf.network = WordPort.sum otParty back` (matching `Computational.Witness.isPPT_ideal_exec`, so both
`Profile.execCut` and uncapped `Profile.all` callers pass `rfl` with no child target `ExecCap`),
`compSim simulator (hybridSim S)` simulates `dummyAdversary` for `compose inOT π` into
`execCutTarget`, with no reply-bound or bounded-state assumption on `S`. -/
theorem execCut_dummy_witness_of_fot {NQ NR : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply) (subNet : WordPort NQ NR)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {pf : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    {S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    (hπ : π.IsPPT otParty subNet)
    (child : Computational.Witness otParty (WordPort.sum otParty subNet)
      (Computational.Profile.execCut otParty subNet (WordPort.sum otParty subNet) π) pf
      π (fot Bool).toProtocol (dummyAdversary 2 _ _) S)
    (hpf : pf.network = WordPort.sum otParty back) :
    let outer := Computational.outerNetPort party raw otParty subNet
    Computational.Witness party outer
      (composedExecCutSource party raw otParty subNet outer)
      (execCutTarget party back outer)
      (compose inOT π) functionality.toProtocol
      (dummyAdversary 2 _ _) (compSim simulator (hybridSim S)) := by
  intro outer
  let midNet := WordPort.sum raw (WordPort.sum otParty back)
  have hS : S.IsPPT (WordPort.sum otParty back) (WordPort.sum otParty subNet) :=
    hpf ▸ child.eligible.1
  have hHS : (hybridSim (In := SFEInput Bool) (Out := SFEOutput Bool) (NetQ := Unit) (NetR := Unit)
      S).IsPPT (WordPort.sum party midNet) outer :=
    hS.hybridSim party raw
  have hsim := strictSimulation (WordPort.sum party back) (WordPort.sum party midNet) outer hHS
  exact ⟨⟨hsim.1, trivial⟩,
    fun C Z ⟨hZppt, _, hZcost⟩ =>
      ⟨hZppt, execCap_functionality_of_cost party back outer hsim.1 C hZcost⟩,
    close_compose_inOT_execCut_dummy_of_fot party raw otParty subNet hπ child⟩

/-- General `Profile.execCut` composition transfer for `ReceiverAnd` (computational analog of
`realizes_of_realizes_fot`, `#10521`, `#1212`; two-party, single-session, static-corruption,
pull-based word-port model, not ITM UC [Canetti2020]). Substituting any strict-PPT bit-OT protocol
`π` that emulates `(fot Bool).toProtocol` from `Computational.Profile.execCut` into any child target
profile `pf` with `pf.network = WordPort.sum otParty back` (matching
`Computational.Witness.isPPT_ideal_exec`, so both `Computational.BoundedEmulation.emulates` and
uncapped `Computational.Profile.all` callers pass `rfl` with no child target `ExecCap`) preserves
emulation of `functionality.toProtocol` into `execCutTarget`, over `composedExecCutSource`
(restricting outer adversaries to `SteadyAdversaryAdmissible`, `#5293`, and environments to
`HasPolyRequestCost`, `#10521`, with no extra hypothesis on `π`'s simulator). -/
theorem execCut_emulatesOn_admissible_of_fot {NQ NR Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply)
    (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {pf : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    (hπ : π.IsPPT otParty subNet)
    (hem : Computational.EmulatesOn otParty (WordPort.sum otParty subNet)
      (Computational.Profile.execCut otParty subNet (WordPort.sum otParty subNet) π) pf
      π (fot Bool).toProtocol)
    (hpf : pf.network = WordPort.sum otParty back) :
    Computational.EmulatesOn party ctl
      (composedExecCutSource party raw otParty subNet ctl)
      (execCutTarget party back ctl)
      (compose inOT π) functionality.toProtocol := by
  let subRouted := WordPort.sum otParty subNet
  let midNet := WordPort.sum raw (WordPort.sum otParty back)
  have hS : ∀ {S}, pf.Eligible subRouted S → S.IsPPT (WordPort.sum otParty back) subRouted :=
    fun h => hpf ▸ h.1
  refine (Computational.oneChild_of_emulates inOT π (fot Bool).toProtocol
    party ctl otParty subRouted
    (composedExecCutSource party raw otParty subNet ctl)
    (execCutSource party midNet ctl)
    (Computational.Profile.execCut otParty subNet subRouted π) pf
    hem ⟨Adversary.isPPT_dummyAdversary 2 subRouted, trivial⟩
    (fun _ w _ hA => ⟨hA.2.isPPT_compSim ((hS w.eligible).hybridSim party raw), trivial⟩)
    (fun _ hA C _ hZ => execCut_tests_innerTester party raw otParty subNet ctl hA.1 C hZ.1
      (execCap_compose_inOT_of_cost party raw otParty subNet ctl hπ hA.1
        hA.2.requestCostBounded C hZ.2.2))
    (fun _ w _ hA C Z hZ _ =>
      let hSim := hA.2.isPPT_compSim ((hS w.eligible).hybridSim party raw)
      ⟨hZ.1, trivial, (hSim.liftAdversary (party := party)).replyCapOn_of_cost C Z hZ.2.2⟩)).trans
    (execCut_emulatesOn party midNet back ctl)

/-- Full `Computational.BoundedEmulation` composition transfer for `ReceiverAnd` (`#10521`, `#1212`;
two-party, single-session, static-corruption, pull-based word-port model, not ITM UC [Canetti2020]).
Whenever a strict-PPT bit-OT protocol `π` admits a dummy-adversary witness `S` for `fot Bool` from
`Computational.Profile.execCut` into an arbitrary child target profile `pf` (neither `child.carry`
nor `child.eligible` is used, since `certS` certifies `S` directly), and `S` is globally
`Machine.IsReplyBounded` with a polynomially bounded-state `PPTCertificate`, `compose inOT π`
achieves full `Computational.BoundedEmulation` of `functionality.toProtocol` between matched
`Computational.Profile.execCut` profiles, with neither `SteadyAdversaryAdmissible`,
`AdversaryRequestCostBounded`, nor `HasPolyRequestCost`. -/
theorem boundedEmulation_of_fot_of_boundedState {NQ NR Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (back : WordPort OTBackdoor OTBackdoorReply)
    (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {pf : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    {S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    (hπ : π.IsPPT otParty subNet)
    (child : Computational.Witness otParty (WordPort.sum otParty subNet)
      (Computational.Profile.execCut otParty subNet (WordPort.sum otParty subNet) π) pf
      π (fot Bool).toProtocol (dummyAdversary 2 _ _) S)
    (certS : PPTCertificate S (WordInterface.net (WordPort.sum otParty back))
      (WordInterface.net (WordPort.sum otParty subNet)))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum otParty back))
      (WordInterface.net (WordPort.sum otParty subNet)))
    (B : PPTParam 2 → ℕ) (hB : PolyBounded (fun p => (encPPTParam 2 p).length) B)
    (hstate : ∀ (p : PPTParam 2) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.sum otParty back)) p.replyBound
        (((S p.secParam p.corrupted).handle q).run s)) →
      ((certS.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((certS.codec p.secParam p.corrupted).enc s).length) :
    Computational.BoundedEmulation party ctl
      (WordPort.sum raw (WordPort.sum otParty subNet)) back
      (compose inOT π) functionality.toProtocol where
  routing := WordPort.computable_partyIndex_of_finite party
  real := compose_inOT_isPPT party raw otParty subNet hπ
  ideal := (functionality_isPPT party back).toProtocol
  emulates := by
    let subRouted := WordPort.sum otParty subNet
    let midNet := WordPort.sum raw (WordPort.sum otParty back)
    let c₀ := ((WordPort.sum otParty back).reply (.inl none)).length
    let shift (p : PPTParam 2) : PPTParam 2 := ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩
    have hshift : ComputableInPolyTime shift (encPPTParam 2) (encPPTParam 2) := by
      unfold shift
      realize_ppt
    intro A hA
    obtain ⟨certA⟩ := hA.1
    have hSim : (compSim (hybridSim S) A).IsPPT (WordPort.sum party midNet) ctl :=
      certA.isPPT_comp_of_replyBounded_boundedState
        (certS.hybridSim party raw otParty subNet back) (hSR.hybridSim party raw)
        (fun p => B (shift p)) (hB.comp hshift.polyBounded_length) fun p q s y hy => by
          rcases q with _ | (_ | qs)
          · dsimp only [UC.hybridSim, hybridSimMachine, StateT.run, StateT.lift] at hy
            supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
              ProbOracleComp.simulate_pure] with ⟨_, _, rfl⟩
            exact le_max_right _ _
          · dsimp only [UC.hybridSim, hybridSimMachine, StateT.run, StateT.lift] at hy
            supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
              ProbOracleComp.simulate_pure] with ⟨_, _, rfl⟩
            exact le_max_right _ _
          · dsimp only [UC.hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hy
            supp_cases hy [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure,
              ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
              ProbOracleComp.simulate_pure] with ⟨z, hz, rfl⟩
            exact hstate (shift p) qs s z
              (support_lowerWith_liftSubNet party raw otParty back p.replyBound _ hz)
    have hstep1 := Computational.oneChildWitness inOT π (fot Bool).toProtocol S
      party ctl otParty subRouted
      (Computational.Profile.execCut party (WordPort.sum raw subRouted) ctl (compose inOT π))
      (execCutSource party midNet ctl)
      (Computational.Profile.execCut otParty subNet subRouted π) pf
      child A ⟨hSim, trivial⟩
      (fun C _ hZ => execCut_tests_innerTester party raw otParty subNet ctl hA.1 C hZ.1 hZ.2)
      (fun _ _ hZ _ =>
        ⟨hZ.1, trivial, Computational.adversaryCap_compSim (hSR.hybridSim party raw) hZ.2.1⟩)
    exact ⟨compSim simulator (compSim (hybridSim S) A),
      hstep1.trans (execCut_witness party midNet back ctl ⟨hSim, trivial⟩)⟩

end Cslib.Crypto.Protocols.UC.ReceiverAnd

end
