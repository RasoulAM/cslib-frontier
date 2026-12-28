/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Simulator
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Realization
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation

/-!
# Uniform Circuit-Family UC Realization for `fAuthGMWWord`-Hybrid Malicious GMW

Original library construction and realization (no cited external theorem endpoint; intermediate
step toward #1212, also supporting #5285 and #10521). Assembles the four-hop exact zero-error
execution equality linking the uniform `n`-party circuit-family malicious GMW protocol
`maliciousGMWCircuitFamilyProtocol` (over the word-state ideal functionality `fAuthGMWWord`) to
the uniform circuit-family ideal SFE functionality `fsfeCircuitFamily` via the straight-line
simulator `maliciousGMWCircuitFamilySim`, for a `κ`-indexed family of De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` over `κ`-independent
`List Bool` party ports.

## Four-hop exact execution bridge

At each fixed security parameter `κ`, `eval_exec_maliciousGMWCircuitFamily_compSim_eq` chains four
exact zero-error distributional equalities with zero re-proving of the fixed-circuit simulation
invariant:

1. **Hop 1** (`eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW`): replaces `fAuthGMWWord`
   with `fAuthGMW` at capacity schedule `gmwCircuitFamilyCap`.
2. **Hop 2** (`eval_exec_maliciousGMWCircuitFamily_fAuthGMW_eq_typed`, combined with Hop 1 in
   `eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed`): adapts the `List Bool` party and
   corrupted-party ports to the fixed-width `maliciousGMWAuthProtocol` at `(wIn κ, wOut κ, C κ)`
   via `gmwToTypedAdv` and `sfePartyToTypedEnv`, short-circuiting wrong-length inputs as no-ops.
3. **Hop 3** (`exec_maliciousGMWAuth_eq` in
   `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/Simulation.lean`):
   replaces `maliciousGMWAuthProtocol` with `fsfe` and `maliciousGMWAuthSim` after reducing to
   `dummyAdversary` via `exec_eq_exec_dummy` and lifting back via `exec_compSim`.
4. **Hop 4** (`eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed`): lifts the typed ideal
   execution back to `fsfeCircuitFamily` and `compSim` of `maliciousGMWCircuitFamilySim`.

Because `maliciousGMWCircuitFamilySim` is chosen once for `(n, wIn, wOut, C)` before any control
port, adversary, corruption set, environment, or auxiliary-input sampler, every emulation theorem
below has a pre-environment (and pre-corruption-set) simulator quantifier. Pairing the four-hop
equality with the uniform strict-PPT certificates `maliciousGMWCircuitFamilyProtocol_isPPT`,
`maliciousGMWCircuitFamilySim_isPPT`, and `isPPT_compSim_maliciousGMWCircuitFamilySim` (in sibling
modules `HybridPPT.lean` and `SimPPT.lean`) yields:

* call-bounded statistical `RealizesWithin` (overhead
  `Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)`, error `0`) and `Realizes` for all
  `n : ℕ` (including `n = 0`) and arbitrary (even non-uniform) circuit families;
* unrestricted baseline `Computational.ConcreteWitness`, `Computational.ConcreteEmulates` (over
  `Computational.ConcreteProfile.ofRuntime` with identity budget map and error `0`),
  `Computational.Witness`, `Computational.EmulatesOn`, and `Computational.Realizes` (including
  direct `dummyAdversary` witnesses pairing `dummyAdversary` with `maliciousGMWCircuitFamilySim`,
  and unrestricted strict-PPT adversaries with no steadiness restriction); and
* execution-capped (`Computational.Profile.execCut`) concrete and asymptotic emulation, full
  `Computational.BoundedEmulation`, `Computational.ExecCap` discharge and carry lemmas under pure
  `PolynomiallyBounded` output width, and uniform closed strict-PPT output-law certificates for
  both the untruncated ideal and real executions.

## Model boundary and minimal premises

* **Hybrid model (#1212).** `maliciousGMWCircuitFamilyProtocol` runs over the ideal hybrid
  functionality `fAuthGMWWord` (its `fAuthGMW`-composed counterpart shares the same `ProbComp.eval`
  law via `eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW`, transferring `EmulatesOn` via
  `Computational.emulatesOn_congr_exec`). Realizing `fAuthGMWWord` from oblivious transfer and
  composing that realization with `maliciousGMWCircuitFamilyHybrid` remain open under #1212. No
  computational hardness assumption is used.
* **UC model and auxiliary input.** All results hold in this library's single-session,
  static-corruption (all corruption sets: empty, partial including dishonest majority, and full),
  pull-based UC model with selective per-party delivery, explicit abort (already-delivered outputs
  persist after abort), and non-locking rejection of wrong-length inputs. No equivalence with
  interactive Turing machine UC ([Canetti2020]) is claimed. `Computational.Close` quantifies over
  uniform strict-PPT auxiliary-input samplers rather than non-uniform advice, although the
  underlying four-hop `ProbComp.eval` equalities hold pointwise for every auxiliary word and
  arbitrary (unbounded) adversaries and environments.
* **Fixed party count and growing-circuit uniformity (#1212, #5285).** The four-hop equalities and
  call-bounded `RealizesWithin` / `Realizes` hold for every `n : ℕ` (including `n = 0`) with no
  uniformity hypotheses. Word-port profiles and strict-PPT theorems fix a constant party count
  `n ≥ 1` (`[NeZero n]`, intrinsically required for a total `WordPort` over `Fin n × _`); they are
  uniform in `κ` across growing `(wIn κ, wOut κ, C κ)` (and in the activation parameters, or
  `(1^κ, z)` for closed executions), not uniform in a growing party count `n`.
* **Minimal premises.** Strict-PPT realization theorems assume only unary-to-unary computability of
  `wIn` (`ComputableInPolyTime` from `encUnary` to `encUnary`) and polynomial-time computability of
  `κ ↦ (C κ).code` into `Boolean.encCode`, matching `maliciousGMWCircuitFamilyProtocol_isPPT` and
  `maliciousGMWCircuitFamilySim_isPPT`: the hybrid enumerates all `n * wIn κ` input and barrier
  wires on input submission and the simulator initializes and normalizes a dense `DenseAuthState` of
  capacity `gmwCircuitFamilyCap` (at least `2 * (n * wIn κ) + 2`) in time polynomial in `κ`. No
  separate hypothesis on `wOut` or `gmwCircuitFamilyCap` is taken; `PolynomiallyBounded` for `wOut`
  is derived via `polynomiallyBounded_gmwCircuitFamily_wOut`, and the weaker binary-width premise of
  `fsfeCircuitFamily_isPPT` is discharged via `ComputableInPolyTime.unary_to_binary`. Every
  standalone `Computational.ExecCap` lemma assumes only `PolynomiallyBounded wOut` (no
  computability or polynomial bound on `wIn` or `C`).
* **Uncapped vs. execution-capped targets (#10521).** `maliciousGMWCircuitFamilyTarget`,
  `maliciousGMWCircuitFamilyRuntimeTarget`, and `Computational.Realizes` use `Profile.all` without
  `Computational.ExecCap`, so those predicates alone do not exclude self-echoing simulators on
  untruncated `exec` (though the designated simulator `maliciousGMWCircuitFamilySim` has constant
  global reply bound `3 * n + 14`). `maliciousGMWCircuitFamilyExecCutSource`,
  `maliciousGMWCircuitFamilyExecCutTarget`, and `maliciousGMWCircuitFamily_boundedEmulation`
  enforce matched `Computational.Profile.execCut` caps on both links, ruling out self-echoing
  simulators and yielding strict-PPT untruncated closed executions. Because `fsfeCircuitFamily`
  lacks global `Machine.IsReplyBounded` whenever `wOut` is unbounded
  (`fsfeCircuitFamily_isReplyBounded_iff`), ideal `Computational.ProtocolCap` is discharged via the
  reachable bound `fsfeCircuitFamily_replyCap`. Because real `Computational.ProtocolCap` holds
  unconditionally for `PolynomiallyBounded wOut` (`maliciousGMWCircuitFamilyProtocol_replyCap`),
  source `Computational.ExecCap` reduces strictly to caller-relative `Computational.AdversaryCap`
  (strictly weaker than the global `Machine.IsReplyBounded` source restriction of
  `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/Realize.lean`): it
  admits every globally reply-bounded adversary (including `dummyAdversary`) against all
  environments, and every strict-PPT adversary against all `HasPolyRequestCost` environments.
* **Concrete runtime-budget scope (#5285, #11047).** `Computational.ConcreteProfile.ofRuntime`
  bounds only the environment and auxiliary-input sampler (with reply-cap floor `0` and identity
  budget map), not the adversary or simulator. Because the distinguishing error is identically `0`
  (independent of the adversary, environment, and reply cap), `ofRuntime` is exact here, while the
  adversary and simulator are certified separately via uniform `Adversary.IsPPT` (and the
  simulator's constant `n + 2` per-activation ideal-query budget is tracked by `RealizesWithin`).
* **Import and finite-domain boundary (#5285).** This module uses no `import all`,
  `ComputableInPolyTime.of_finite`, `Decoder.finite`, `encFinite`, or `IsOraclePPTOn.finite_cases`,
  and does not import (directly or transitively)
  `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/Certificates.lean`,
  `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/SimStep.lean`, or
  `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/Realize.lean` (the
  latter stays in place for existing fixed-circuit `BitString`-port callers under #1212). Transitive
  dependencies inherit no `Decoder.finite` calls; inherited `of_finite`, `finite_cases`, and
  `encFinite` uses are limited to constant-size, fixed-machine, and fixed-`n` domains independent of
  `κ`, `wIn`, `wOut`, wire IDs, wire tables, and circuits (Turing-machine/PTM Boolean, tag,
  control, and tape-symbol primitives, circuit-evaluation gate-step dispatch, `AuthGMWOutput` key
  decoding, channel tags, `encPPTParam` corruption sets, `WordPort.computable_partyIndex`, fixed-`n`
  corruption-set membership/nonemptiness and `Fin n` routing/indexing, and the fixed-`n`
  `AuthGMWBackR` status tuple in `fAuthGMWWord_isPPT` and `maliciousGMWCircuitFamilySim_isPPT`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyTarget`: unrestricted baseline strict-PPT
  profiles (`Computational.Profile.all`) over `gmwCircuitFamilyRealNetPort` and
  `sfeFamilyIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyRuntimeTarget`: `Computational.RuntimeBudget`
  concrete profiles (`Computational.ConcreteProfile.ofRuntime`, reply-cap floor `0`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyCallTarget`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyExecCutCallTarget`: the uncapped and
  execution-capped targets with a trivial call index, for call-indexed concrete emulation.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyExecCutSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyExecCutTarget`: matched
  `Computational.Profile.execCut` profiles for `maliciousGMWCircuitFamilyProtocol` and
  `fsfeCircuitFamily`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWCircuitFamily_compSim_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWCircuitFamily_eq`: exact zero-error four-hop
  `ProbComp.eval` equalities for general adversaries (via `compSim`) and `dummyAdversary` (all
  `n : ℕ`, including `n = 0`, no uniformity premises).
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_realizesWithin`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_realizes`: zero-error call-bounded
  statistical `RealizesWithin` and `Realizes` (all `n : ℕ`, no uniformity premises).
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_concreteEmulates`: zero-error concrete
  `RuntimeBudget` witnesses (dummy and general adversary) and `Computational.ConcreteEmulates` with
  identity budget map.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_computationallyRealizes`: unrestricted
  uniform strict-PPT witnesses, `Computational.EmulatesOn`, and `Computational.Realizes`.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWCircuitFamilyProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWCircuitFamilyProtocol_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWCircuitFamilyProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fsfeCircuitFamily_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fsfeCircuitFamily_compSim`: real- and ideal-side
  `Computational.ExecCap` characterization, discharge, and `compSim` carry lemmas under pure
  `PolynomiallyBounded` output width.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamily_boundedEmulation`: execution-capped concrete
  and asymptotic emulation and full `Computational.BoundedEmulation`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWCircuitFamily`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWCircuitFamily`: uniform closed strict-PPT
  output-law certificates for the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization framework
  context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Four-hop exact execution equality and call-bounded statistical realization -/

/-- **Four-hop exact zero-error execution equality (general adversary):** for every party count
`n : ℕ` (including `n = 0`), arbitrary (possibly non-uniform) circuit family `C`, arbitrary
(possibly unbounded) adversary `A`, static corruption set `Cset`, environment `Z`, security
parameter `κ`, and auxiliary input `z` (including wrong-length inputs), executing
`maliciousGMWCircuitFamilyProtocol` (over `fAuthGMWWord`) with `A` has the exact same
`ProbComp.eval` output distribution as executing `fsfeCircuitFamily` with
`compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`. -/
theorem eval_exec_maliciousGMWCircuitFamily_compSim_eq (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) Cset Z κ z).eval := by
  rw [eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed,
    exec_eq_exec_dummy (maliciousGMWAuthProtocol _ _ _ _),
    exec_maliciousGMWAuth_eq,
    ← exec_compSim (fsfe _).toProtocol,
    ← eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed]

/-- **Four-hop exact zero-error execution equality (dummy adversary):** for every party count
`n : ℕ` (including `n = 0`), arbitrary (possibly non-uniform) circuit family `C`, static corruption
set `Cset`, environment `Z`, security parameter `κ`, and auxiliary input `z`, executing
`maliciousGMWCircuitFamilyProtocol` with `dummyAdversary` has the exact same `ProbComp.eval` output
distribution as executing `fsfeCircuitFamily` directly with
`maliciousGMWCircuitFamilySim n wIn wOut C`. -/
theorem eval_exec_maliciousGMWCircuitFamily_eq (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
        (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySim n wIn wOut C) Cset Z κ z).eval := by
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C
      (dummyAdversary n _ _) Cset Z κ z

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; call-bounded statistical model with
unbounded local computation, static corruption, pull-based, not ITM UC [Canetti2020]): concrete
zero-error `RealizesWithin` of `fsfeCircuitFamily n wIn wOut C` by
`maliciousGMWCircuitFamilyProtocol n wIn wOut C` with explicit simulator call-overhead polynomial
`Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)`, for every `n : ℕ` (including `n = 0`)
and arbitrary (possibly non-uniform) circuit family `C`. -/
theorem maliciousGMWCircuitFamily_realizesWithin (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    RealizesWithin (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C)
      (Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)) (fun _ _ _ => 0) := by
  have hpoly : Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2) =
      compSimPoly (Polynomial.C (n + 2)) := by
    rw [compSimPoly, show n + 3 = (n + 2) + 1 by omega, Polynomial.C_add, Polynomial.C_1]
  have hdummy : EmulatesDummyWithin (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol (Polynomial.C (n + 2)) (fun _ _ => 0) :=
    ⟨maliciousGMWCircuitFamilySim n wIn wOut C,
      maliciousGMWCircuitFamilySim_polyBounded n wIn wOut C,
      fun Cset Z _ _ κ z => by
        rw [advantage, eval_exec_maliciousGMWCircuitFamily_eq, Game.advantage_self]⟩
  rw [hpoly]
  exact hdummy.emulatesWithin

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; call-bounded statistical model with
unbounded local computation, static corruption, pull-based, not ITM UC [Canetti2020]): asymptotic
call-bounded statistical `Realizes` of `fsfeCircuitFamily n wIn wOut C` by
`maliciousGMWCircuitFamilyProtocol n wIn wOut C`, for every `n : ℕ` (including `n = 0`) and
arbitrary (possibly non-uniform) circuit family `C`. -/
theorem maliciousGMWCircuitFamily_realizes (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Realizes (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C) :=
  (maliciousGMWCircuitFamily_realizesWithin n wIn wOut C).emulates fun _ _ => negligible_zero

/-! ### Unrestricted strict-PPT profiles, concrete and asymptotic emulation, and realization -/

/-- Library definition (no cited definition): unrestricted uniform strict-PPT real-world profile for
`maliciousGMWCircuitFamilyProtocol` over `gmwCircuitFamilyRealNetPort n` (`[NeZero n]`). -/
@[expose] def maliciousGMWCircuitFamilySource (n : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR :=
  Computational.Profile.all (gmwCircuitFamilyRealNetPort n)

/-- Library definition (no cited definition): unrestricted uniform strict-PPT ideal-world profile
for `fsfeCircuitFamily` over `sfeFamilyIdealNetPort n` (`[NeZero n]`), carrying no
`Computational.ExecCap` bound (#10521). -/
@[expose] def maliciousGMWCircuitFamilyTarget (n : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.all (sfeFamilyIdealNetPort n)

/-- Library definition (no cited definition): concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMWCircuitFamilySource` over control port `ctl` with reply-cap floor `0` (#11047,
#1212). -/
@[expose] def maliciousGMWCircuitFamilyRuntimeSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (maliciousGMWCircuitFamilySource n AdvQ AdvR) (fun _ => 0)

/-- Library definition (no cited definition): concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMWCircuitFamilyTarget` over control port `ctl` with reply-cap floor `0`, carrying no
`Computational.ExecCap` bound (#10521, #11047, #1212). -/
@[expose] def maliciousGMWCircuitFamilyRuntimeTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) (fun _ => 0)

/-- Library definition (no cited definition): `maliciousGMWCircuitFamilyTarget n AdvQ AdvR` over
control port `ctl`, with a trivial call index `ℕ` and no `Computational.ExecCap` bound (#10521). -/
@[expose] def maliciousGMWCircuitFamilyCallTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyTarget n AdvQ AdvR).Eligible ctl
  tester _ _ _ _ _ _ := True

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
target without `Computational.ExecCap`, #10521; `RuntimeBudget` bounds only `(Z, draw)`, #11047;
static-corruption, single-session, pull-based word-port model, not ITM UC [Canetti2020]):
designated `Computational.ConcreteWitness` pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilySim n wIn wOut C`, with identity budget map and exact error `0`. -/
theorem maliciousGMWCircuitFamily_dummy_concreteWitness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyRuntimeSource n (gmwCircuitFamilyRealNetPort n))
      (maliciousGMWCircuitFamilyRuntimeTarget n (gmwCircuitFamilyRealNetPort n))
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySim n wIn wOut C)
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨maliciousGMWCircuitFamilySim_isPPT n C hwIn hC, trivial⟩
    (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
    (eval_exec_maliciousGMWCircuitFamily_eq n wIn wOut C)

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
target without `Computational.ExecCap`, #10521; `RuntimeBudget` bounds only `(Z, draw)`, #11047;
static-corruption, single-session, pull-based word-port model, not ITM UC [Canetti2020]):
designated `Computational.ConcreteWitness` pairing any strict-PPT adversary `A` with the
pre-environment simulator `compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`, with identity
budget map and exact error `0`. -/
theorem maliciousGMWCircuitFamily_concreteWitness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilySource n AdvQ AdvR).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyRuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A)
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC ctl hA.1, trivial⟩
    (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
    (eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C A)

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
target without `Computational.ExecCap`, #10521; `RuntimeBudget` bounds only `(Z, draw)`, #11047;
static-corruption, single-session, pull-based word-port model, not ITM UC [Canetti2020]):
`Computational.ConcreteEmulates` of `(fsfeCircuitFamily n wIn wOut C).toProtocol` by
`maliciousGMWCircuitFamilyProtocol n wIn wOut C` over any control port `ctl` with unrestricted
strict-PPT adversaries, identity budget map, and exact error `0`. -/
theorem maliciousGMWCircuitFamily_concreteEmulates (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyRuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A,
    maliciousGMWCircuitFamily_concreteWitness n C hwIn hC ctl hA⟩

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
target without `Computational.ExecCap`, #10521; static-corruption, single-session, pull-based
word-port model with uniform strict-PPT auxiliary-input samplers, not ITM UC [Canetti2020]):
designated uniform strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilySim n wIn wOut C`. -/
theorem maliciousGMWCircuitFamily_dummy_witness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n)
      (maliciousGMWCircuitFamilySource n (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
      (maliciousGMWCircuitFamilyTarget n (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySim n wIn wOut C) :=
  (maliciousGMWCircuitFamily_dummy_concreteWitness n C hwIn hC).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
target without `Computational.ExecCap`, #10521; static-corruption, single-session, pull-based
word-port model with uniform strict-PPT auxiliary-input samplers, not ITM UC [Canetti2020]):
designated uniform strict-PPT `Computational.Witness` pairing any strict-PPT adversary `A` with
the pre-environment simulator `compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`. -/
theorem maliciousGMWCircuitFamily_witness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilySource n AdvQ AdvR).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilySource n AdvQ AdvR)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) :=
  (maliciousGMWCircuitFamily_concreteWitness n C hwIn hC ctl hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
target without `Computational.ExecCap`, #10521; static-corruption, single-session, pull-based
word-port model with uniform strict-PPT auxiliary-input samplers, not ITM UC [Canetti2020]):
uniform strict-PPT `Computational.EmulatesOn` of `(fsfeCircuitFamily n wIn wOut C).toProtocol` by
`maliciousGMWCircuitFamilyProtocol n wIn wOut C` over any control port `ctl` with unrestricted
baseline profiles and zero hardness assumption. -/
theorem maliciousGMWCircuitFamily_emulatesOn (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilySource n AdvQ AdvR)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (maliciousGMWCircuitFamily_concreteEmulates n C hwIn hC ctl).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285; uncapped
`Computational.Realizes` without `Computational.ExecCap`, #10521 — see
`maliciousGMWCircuitFamily_boundedEmulation` for the execution-capped form; static-corruption,
single-session, pull-based word-port model with uniform strict-PPT auxiliary-input samplers, not
ITM UC [Canetti2020]): `maliciousGMWCircuitFamilyProtocol n wIn wOut C` is uniform strict PPT and
computationally realizes `fsfeCircuitFamily n wIn wOut C` over any control port `ctl`, choosing
one strict-PPT simulator per strict-PPT adversary before the corruption set, environment, and
auxiliary-input sampler. -/
theorem maliciousGMWCircuitFamily_computationallyRealizes (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Realizes (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C) (sfeFamilyPartyPort n) ctl
      (gmwAuthComposeNetPort n) (sfeBackPort n) :=
  Computational.Realizes.iff_emulatesOn.mpr
    ⟨maliciousGMWCircuitFamilyProtocol_isPPT n C hwIn hC,
      maliciousGMWCircuitFamily_emulatesOn n C hwIn hC ctl⟩

/-! ### Execution-capped profiles, `BoundedEmulation`, and strict-PPT closed executions -/

/-- Library definition (no cited definition): canonical `Computational.Profile.execCut` real-world
profile for `maliciousGMWCircuitFamilyProtocol n wIn wOut C` over control port `ctl` (#10521).
Admits every strict-PPT adversary and every strict-PPT environment carrying
`Computational.ExecCap` (equivalent to `Computational.AdversaryCap` whenever `wOut` is
`PolynomiallyBounded`, by `execCap_maliciousGMWCircuitFamilyProtocol_iff`). -/
@[expose] def maliciousGMWCircuitFamilyExecCutSource (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR :=
  Computational.Profile.execCut (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n) ctl
    (maliciousGMWCircuitFamilyProtocol n wIn wOut C)

/-- Library definition (no cited definition): canonical `Computational.Profile.execCut` ideal-world
target profile for `fsfeCircuitFamily n wIn wOut C` over control port `ctl` (#10521). -/
@[expose] def maliciousGMWCircuitFamilyExecCutTarget (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
    (fsfeCircuitFamily n wIn wOut C).toProtocol

/-- Library definition (no cited definition): `maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C`
over control port `ctl`, with a trivial call index `ℕ`. Every admitted test is strict PPT and
carries `Computational.ExecCap` on the untruncated ideal execution (#10521). -/
@[expose] def maliciousGMWCircuitFamilyExecCutCallTarget (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl).Eligible ctl
  tester _ _ S Cset Z _ := (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl).Tests
    (sfeFamilyPartyPort n) ctl S Cset Z

/-- Whenever `wOut` is `PolynomiallyBounded` (with no computability or bound on `wIn` or `C`),
real-side `Computational.ExecCap` for `maliciousGMWCircuitFamilyProtocol` reduces to
`Computational.AdversaryCap` alone, since `Computational.ProtocolCap` holds unconditionally via
`maliciousGMWCircuitFamilyProtocol_replyCap` (#10521). -/
theorem execCap_maliciousGMWCircuitFamilyProtocol_iff (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :
    Computational.ExecCap (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n) ctl
        (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z ↔
      Computational.AdversaryCap (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n) ctl
        A Cset Z :=
  ⟨And.left, fun h => ⟨h, maliciousGMWCircuitFamilyProtocol_replyCap n C hwOut Cset _⟩⟩

/-- Every globally reply-bounded adversary `A` (in particular `dummyAdversary` via
`Machine.isReplyBounded_id`) satisfies real-side `Computational.ExecCap` against
`maliciousGMWCircuitFamilyProtocol` for every corruption set and every environment whenever `wOut`
is `PolynomiallyBounded` (no computability premise on `wIn`, `C`, `A`, or `Z`; #10521). -/
theorem execCap_maliciousGMWCircuitFamilyProtocol_of_replyBounded (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hAR : Machine.IsReplyBounded A (WordInterface.net (gmwCircuitFamilyRealNetPort n))
      (WordInterface.net ctl))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :
    Computational.ExecCap (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n) ctl
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z :=
  (execCap_maliciousGMWCircuitFamilyProtocol_iff n C hwOut A Cset Z).mpr
    (Computational.ReplyCap.of_global Z Cset
      (hAR.liftRight (iL := WordInterface.net (sfeFamilyPartyPort n))))

/-- Every strict-PPT adversary `A` (even without a global `Machine.IsReplyBounded` bound) satisfies
real-side `Computational.ExecCap` against `maliciousGMWCircuitFamilyProtocol` on every environment
with `HasPolyRequestCost`, whenever `wOut` is `PolynomiallyBounded` (no computability premise on
`wIn` or `C`; #10521). -/
theorem execCap_maliciousGMWCircuitFamilyProtocol_of_cost (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : A.IsPPT (gmwCircuitFamilyRealNetPort n) ctl) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n) ctl
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z :=
  (execCap_maliciousGMWCircuitFamilyProtocol_iff n C hwOut A Cset Z).mpr
    ((hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcost)

/-- Every strict-PPT simulator `S` satisfies ideal-side `Computational.ExecCap` against
`fsfeCircuitFamily n wIn wOut C` on every environment with `HasPolyRequestCost`, whenever `wOut`
is `PolynomiallyBounded` (using the reachable bound `fsfeCircuitFamily_replyCap`; no computability
premise on `wIn` or `C`; #10521). -/
theorem execCap_fsfeCircuitFamily_of_cost (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeCircuitFamily n wIn wOut C).toProtocol S Cset Z :=
  ⟨(hS.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcost,
    fsfeCircuitFamily_replyCap n C hwOut Cset _⟩

/-- Composing any adversary `A` with `maliciousGMWCircuitFamilySim` carries
`Computational.AdversaryCap` into full ideal-side `Computational.ExecCap` against
`fsfeCircuitFamily` whenever `wOut` is `PolynomiallyBounded`, via
`maliciousGMWCircuitFamilySim_isReplyBounded` and `fsfeCircuitFamily_replyCap` (no computability
premise on `wIn`, `C`, `A`, or `Z`; #10521). -/
theorem execCap_fsfeCircuitFamily_compSim (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hcapA : Computational.AdversaryCap (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n) ctl
      A Cset Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) Cset Z :=
  ⟨Computational.adversaryCap_compSim
      (maliciousGMWCircuitFamilySim_isReplyBounded n wIn wOut C) hcapA,
    fsfeCircuitFamily_replyCap n C hwOut Cset _⟩

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285;
`RuntimeBudget` bounds only `(Z, draw)`, #11047; static-corruption, single-session, pull-based
word-port model, not ITM UC [Canetti2020]): execution-capped `Computational.ConcreteWitness`
(#10521) between matched `Computational.ConcreteProfile.ofRuntime` lifts of
`maliciousGMWCircuitFamilyExecCutSource` and `maliciousGMWCircuitFamilyExecCutTarget` (reply-cap
floor `0`), pairing any strict-PPT adversary `A` with
`compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`, identity budget map, and exact error `0`.
-/
theorem maliciousGMWCircuitFamily_execCut_concreteWitness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A)
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC ctl hA.1, trivial⟩
    (fun _ _ _ _ _ ⟨⟨hcapA, _⟩, hrest⟩ =>
      ⟨execCap_fsfeCircuitFamily_compSim n C
        (polynomiallyBounded_gmwCircuitFamily_wOut n hC) hcapA, hrest⟩)
    (eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C A)

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285;
`RuntimeBudget` bounds only `(Z, draw)`, #11047; static-corruption, single-session, pull-based
word-port model, not ITM UC [Canetti2020]): execution-capped `Computational.ConcreteEmulates`
(#10521) between matched `Computational.ConcreteProfile.ofRuntime` lifts of
`maliciousGMWCircuitFamilyExecCutSource` and `maliciousGMWCircuitFamilyExecCutTarget` (reply-cap
floor `0`), with identity budget map and exact error `0`. -/
theorem maliciousGMWCircuitFamily_execCut_concreteEmulates (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) (fun _ => 0))
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A,
    maliciousGMWCircuitFamily_execCut_concreteWitness n C hwIn hC ctl hA⟩

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285;
static-corruption, single-session, pull-based word-port model with uniform strict-PPT
auxiliary-input samplers, not ITM UC [Canetti2020]): designated execution-capped
`Computational.Witness` (#10521) pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilySim n wIn wOut C`, carrying **every** strict-PPT environment from the
unrestricted `maliciousGMWCircuitFamilySource` into `maliciousGMWCircuitFamilyExecCutTarget`
(restricts to `maliciousGMWCircuitFamilyExecCutSource` via `Computational.Witness.mono`). -/
theorem maliciousGMWCircuitFamily_execCut_dummy_witness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n)
      (maliciousGMWCircuitFamilySource n (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C (gmwCircuitFamilyRealNetPort n))
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySim n wIn wOut C) :=
  (maliciousGMWCircuitFamily_dummy_witness n C hwIn hC).mono id (fun _ _ h => h)
    fun Cset Z _ hZ =>
      ⟨hZ.1,
        Computational.ReplyCap.of_global Z Cset
          ((maliciousGMWCircuitFamilySim_isReplyBounded n wIn wOut C).liftRight
            (iL := WordInterface.net (sfeFamilyPartyPort n))),
        fsfeCircuitFamily_replyCap n C (polynomiallyBounded_gmwCircuitFamily_wOut n hC) Cset _⟩

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285;
static-corruption, single-session, pull-based word-port model with uniform strict-PPT
auxiliary-input samplers, not ITM UC [Canetti2020]): execution-capped `Computational.Witness`
(#10521) between matched `maliciousGMWCircuitFamilyExecCutSource` and
`maliciousGMWCircuitFamilyExecCutTarget`, pairing any strict-PPT adversary `A` with
`compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`. -/
theorem maliciousGMWCircuitFamily_execCut_witness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) :=
  (maliciousGMWCircuitFamily_execCut_concreteWitness n C hwIn hC ctl hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285;
static-corruption, single-session, pull-based word-port model with uniform strict-PPT
auxiliary-input samplers, not ITM UC [Canetti2020]): execution-capped `Computational.EmulatesOn`
(#10521) from `maliciousGMWCircuitFamilyExecCutSource` to
`maliciousGMWCircuitFamilyExecCutTarget` over any control port `ctl`. -/
theorem maliciousGMWCircuitFamily_emulatesOn_execCut (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (maliciousGMWCircuitFamily_execCut_concreteEmulates n C hwIn hC ctl).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward #1212 (over ideal `fAuthGMWWord`; fixed `n ≥ 1`, #5285;
static-corruption, single-session, pull-based word-port model with uniform strict-PPT
auxiliary-input samplers, not ITM UC [Canetti2020]): full execution-bounded computational UC
emulation (`Computational.BoundedEmulation`, #10521) of
`(fsfeCircuitFamily n wIn wOut C).toProtocol` by `maliciousGMWCircuitFamilyProtocol n wIn wOut C`
over any control port `ctl`, bundling polynomial-time party-index routing, uniform `Protocol.IsPPT`
of both the real protocol and `fsfeCircuitFamily`, and matched `Computational.Profile.execCut`
emulation (ruling out self-echoing simulators and yielding strict-PPT untruncated executions via
`Computational.BoundedEmulation.exists_efficient_exec`). -/
theorem maliciousGMWCircuitFamily_boundedEmulation (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.BoundedEmulation (sfeFamilyPartyPort n) ctl
      (gmwAuthComposeNetPort n) (sfeBackPort n)
      (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol where
  routing := WordPort.computable_partyIndex sfeFamilyInputPort
  real := maliciousGMWCircuitFamilyProtocol_isPPT n C hwIn hC
  ideal := (fsfeCircuitFamily_isPPT n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
  emulates := maliciousGMWCircuitFamily_emulatesOn_execCut n C hwIn hC ctl

/-- Under `maliciousGMWCircuitFamilyExecCutSource`, the output law (`ProbComp.eval`) of the
untruncated ideal execution of `fsfeCircuitFamily n wIn wOut C` with the designated simulator
`compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)` for fixed `(n, wIn, wOut, C, ctl, A, Cset, Z)` (#1212, #5285,
#10521; static-corruption, pull-based word-port model, not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamily (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Tests
      (sfeFamilyPartyPort n) ctl A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMWCircuitFamily_execCut_witness n C hwIn hC ctl hA).isPPT_ideal_exec rfl
    (fun h => h.2) (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
    hZ

/-- Under `maliciousGMWCircuitFamilyExecCutSource`, the output law (`ProbComp.eval`) of the
untruncated real execution of `maliciousGMWCircuitFamilyProtocol n wIn wOut C` (over
`fAuthGMWWord`) with `A` is realized by one uniform closed strict-PPT machine in `(1^κ, z)` for
fixed `(n, wIn, wOut, C, ctl, A, Cset, Z)` (#1212, #5285, #10521; static-corruption, pull-based
word-port model, not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_maliciousGMWCircuitFamily (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Tests
      (sfeFamilyPartyPort n) ctl A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      A Cset Z κ z) :=
  let ⟨hZppt, hcapA, hcapP⟩ := hZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMWCircuitFamilyProtocol_isPPT n C hwIn hC) hA.1 hZppt Cset hcapA hcapP

end Cslib.Crypto.Protocols.UC

end
