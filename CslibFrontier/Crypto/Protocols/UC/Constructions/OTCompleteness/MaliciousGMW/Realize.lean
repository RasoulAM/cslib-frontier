/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

/-!
# Fixed-Circuit Uniform Strict-PPT Word-Port UC Realization for `fAuthGMW`-Hybrid Malicious GMW

Pairs the exact zero-error execution theorem (`exec_maliciousGMWAuth_eq` in `Simulation.lean`)
with the uniform strict-PPT certificates (`Certificates.lean`) to establish computational word-port
UC realization (`Computational.Witness`, `Computational.EmulatesOn`) of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by both:
* the original `fAuthGMW`-hybrid protocol `maliciousGMWAuthProtocol n wIn wOut C`; and
* the capacity-matched finite-state equivalent `maliciousGMWAuthBoundedProtocol n wIn wOut C`
  (with `Protocol.IsPPT` certificate `maliciousGMWAuthBoundedProtocol_isPPT_of_fixedFinite`),

in this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`), pull-based, uniform
strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) at fixed
`(n, wIn, wOut, C)`, for arbitrary control word ports `ctl : WordPort AdvQ AdvR`.

Also provides the `ExecCap`-hardened target profile `maliciousGMWAuthExecCutTarget` (via
`Computational.Profile.execCut`) together with uniform strict-PPT closed-execution laws for both
the ideal and real worlds (`isPPT_ideal_exec_maliciousGMWAuth`, `isPPT_real_exec_maliciousGMWAuth`).

## Model boundary

Security holds in Frontier's static-corruption, pull-based, uniform strict-PPT word model over
fixed `(n, wIn, wOut, C)`: uniformity is in `(κ, replyBound, Cset, req, state)` (and
`(1^κ, z)` for closed executions), not uniformly or `poly(n, wIn, wOut, |C|)` across growing
circuit families (remaining open under `#1212` / `#5285`). While the state codecs in
`MaliciousGMW.SimStep` and `MaliciousGMW.Certificates` are computable polynomial-length binary
codecs and `fsfe` evaluates `C` via `evalCircuitOutputs`, the hybrid and simulator handlers
still use fixed-instance finite-case witnesses (`*_of_fixedFinite`). Because `fAuthGMW`
stores uncountable `ℕ`-indexed wire tables (`AuthGMWState`) and cannot carry a `WordCodec`,
`maliciousGMWAuthProtocol` itself has no `Protocol.IsPPT` certificate; instead, `Protocol.IsPPT` is
proved for `maliciousGMWAuthBoundedProtocol` and transferred via `exec_maliciousGMWAuthBounded_eq`.
No equivalence with interactive Turing machine UC ([Canetti2020]) is claimed, and `fAuthGMW`
itself remains an ideal hybrid functionality (its OT-hybrid realization is tracked separately under
`#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthTarget`: unrestricted baseline strict-PPT profiles
  (`Computational.Profile.all`) over `gmwAuthRealNetPort n wIn wOut` and
  `gmwAuthIdealNetPort n wIn wOut`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordCallTarget`: `maliciousGMWAuthTarget` with a trivial
  call index `ℕ` and no `Computational.ExecCap` bound, for call-indexed concrete emulation.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget`: globally reply-bounded adversary
  source and `ExecCap`-capped target profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_maliciousGMWAuthBounded_eq`: exact `ProbComp Bool` equality
  between `maliciousGMWAuthBoundedProtocol` and `maliciousGMWAuthProtocol` for all adversaries,
  corruption sets, environments, security parameters, and auxiliary inputs.
* `Cslib.Crypto.Protocols.UC.eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq`: exact ideal-side
  composition shared by every protocol that answers the authenticated-GMW calls of
  `maliciousGMWAuthHybrid`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_absorbHybrid_maliciousGMWAuthHybrid`: the matching call
  budget of the absorbed environment.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_emulatesOn`: uniform strict-PPT realization of
  `fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWAuthProtocol n wIn wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBounded_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBounded_emulatesOn`: uniform strict-PPT realization
  of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWAuthBoundedProtocol n wIn
  wOut C`.
* `Cslib.Crypto.Protocols.UC.execCap_fsfe_circuitFunctionality_of_cost`: ideal-side
  `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)` for every
  strict-PPT simulator and every environment with a polynomial-time unary request-cost bound.
* `Cslib.Crypto.Protocols.UC.execCap_sfeProtocol_of_cost`: real-side `Computational.ExecCap` for
  every strict-PPT protocol over `sfePartyPort n wIn wOut` under the same request-cost bound.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWAuth`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWAuth`: `ExecCap`-hardened realization and
  strict-PPT closed-execution output-law (`ProbComp.eval`) certificates stated for
  `maliciousGMWAuthProtocol` (transferring to `maliciousGMWAuthBoundedProtocol` via
  `exec_maliciousGMWAuthBounded_eq`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization.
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

open Cslib.Circuits Turing.MultiTapeTM Cslib.Probability

/-! ### Exact coupling between `maliciousGMWAuthBoundedProtocol` and `maliciousGMWAuthProtocol` -/

private theorem fAuthGMW_handle_map_state {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWBackQ n)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) :
    (((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset).handle q).run b.toAuthState =
      Prod.map _root_.id BoundedAuthState.toAuthState <$>
        (((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol κ Cset).handle q).run b := by
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fAuthGMW, fAuthGMWBounded, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · exact congrArg pure (Prod.ext rfl (BoundedAuthState.toAuthState_stepInput i x b).symm)
  · exact congrArg pure (Prod.ext rfl (BoundedAuthState.toAuthState_stepBackdoor bq b).symm)

/-- `maliciousGMWAuthBoundedProtocol` and `maliciousGMWAuthProtocol` define the exact same `UC.exec`
probabilistic computation for every adversary, corruption set, environment, security parameter, and
auxiliary input. -/
theorem exec_maliciousGMWAuthBounded_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthBoundedProtocol n wIn wOut C) A Cset Z κ z =
      exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z :=
  exec_eq_of_protocol_map_state (maliciousGMWAuthBoundedProtocol n wIn wOut C)
    (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z
    (Prod.map _root_.id BoundedAuthState.toAuthState)
    (by simp [maliciousGMWAuthProtocol, maliciousGMWAuthBoundedProtocol, compose, hybridWrap,
      hybridWrapWith, maliciousGMWAuthHybrid, fAuthGMW, fAuthGMWBounded,
      IdealFunctionality.toProtocol, corruptRouter, Machine.comp, gmwCap,
      BoundedAuthState.toAuthState_init])
    (Machine.comp_handle_map_state
      (hybridWrap (maliciousGMWAuthHybrid n wIn wOut C κ Cset))
      (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset))
      (corruptRouter Cset ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol κ Cset))
      BoundedAuthState.toAuthState
      (handle_corruptRouter_map_state Cset
        ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)
        ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol κ Cset)
        BoundedAuthState.toAuthState
        (fAuthGMW_handle_map_state C κ Cset)))

/-- Exact distributional equality between `exec (maliciousGMWAuthProtocol ...)` with any adversary
`A` and `exec (fsfe ...).toProtocol` with `compSim (maliciousGMWAuthSim ...) A`. -/
private theorem eval_exec_maliciousGMWAuth_compSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z,
    exec_compSim (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (maliciousGMWAuthSim n wIn wOut C) A Cset Z κ z,
    exec_maliciousGMWAuth_eq]

/-- Exact ideal-side composition for any simulator `S` of an authenticated-GMW protocol against
`fAuthGMWWord n (gmwCap n wIn wOut C)`: running `hybridSim S` on top of
`maliciousGMWAuthSim n wIn wOut C` against `fsfe (MPC.circuitFunctionality n wIn wOut C)` has the
output law of running `S` with `maliciousGMWAuthHybrid n wIn wOut C` absorbed into the environment.
Together with `exec_compose_dummy` it reduces the advantage of a composite protocol
`compose (maliciousGMWAuthHybrid n wIn wOut C) π` to the advantage of `π`, with no added error. -/
theorem eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {NQ NR : Type}
    (S : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim S)) Cset Z κ z).eval =
      (exec (fAuthGMWWord n (gmwCap n wIn wOut C)).toProtocol S Cset
        (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) Z) κ z).eval := by
  rw [← eval_exec_maliciousGMWAuth_compSim_eq, maliciousGMWAuthProtocol,
    eval_exec_compose_hybridSim, ← eval_exec_fAuthGMWWord_eq]

/-- Absorbing `maliciousGMWAuthHybrid n wIn wOut C` into an environment that makes at most `q` calls
at `(κ, z)` gives an environment making at most `ucAbsorbBound q (gmwHybridBudget n wIn wOut C)`
calls there. -/
theorem isQueryBounded_absorbHybrid_maliciousGMWAuthHybrid (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {NQ NR : Type} (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)))
    {κ q : ℕ} {z : List Bool} (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    OracleComp.IsQueryBounded (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) Z κ z)
      (ucAbsorbBound q (gmwHybridBudget n wIn wOut C)) := by
  have h := absorbHybrid_polyBounded Cset (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (Z := fun _ _ => Z κ z) (pZ := Polynomial.C q) (fun _ _ => by rwa [Polynomial.eval_C]) κ z
  rwa [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_C] at h

/-! ### Unrestricted strict-PPT profiles, witnesses, and emulation -/

/-- Unrestricted uniform strict-PPT real-world profile for `maliciousGMWAuthProtocol` over
`gmwAuthRealNetPort n wIn wOut` (`[NeZero n]`). -/
@[expose] def maliciousGMWAuthSource (n wIn wOut : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR :=
  Computational.Profile.all (gmwAuthRealNetPort n wIn wOut)

/-- Unrestricted uniform strict-PPT ideal-world profile for `fsfe` over
`gmwAuthIdealNetPort n wIn wOut` (`[NeZero n]`). -/
@[expose] def maliciousGMWAuthTarget (n wIn wOut : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.all (gmwAuthIdealNetPort n wIn wOut)

/-- `maliciousGMWAuthTarget n wIn wOut Q R` over control port `control`, with a trivial call index
and no `Computational.ExecCap` bound (`#10521`). -/
@[expose] def maliciousGMWWordCallTarget (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R ℕ where
  adversary := (maliciousGMWAuthTarget n wIn wOut Q R).Eligible control
  tester _ _ _ _ _ _ := True

/-- Intermediate step toward `#1212` (not uniform across growing circuit families, `#5285`):
uniform strict-PPT `Computational.Witness` for the `fAuthGMW`-hybrid protocol
`maliciousGMWAuthProtocol n wIn wOut C` realizing
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` at fixed `(n, wIn, wOut, C)` (`#1212`;
static-corruption, fixed-rank, pull-based word model, unrestricted baseline profiles, not ITM UC
[Canetti2020]). -/
theorem maliciousGMWAuth_witness (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthSource n wIn wOut AdvQ AdvR).Eligible ctl A) :
    Computational.Witness (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) :=
  ⟨⟨isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_maliciousGMWAuth_compSim_eq n wIn wOut C A Cset Z)⟩

/-- Intermediate step toward `#1212` (not uniform across growing circuit families, `#5285`):
uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`) of
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` by the ideal `fAuthGMW`-hybrid
protocol `maliciousGMWAuthProtocol n wIn wOut C` at fixed `(n, wIn, wOut, C)` over arbitrary
control word port `ctl : WordPort AdvQ AdvR` with zero hardness assumption and unrestricted baseline
profiles (`#1212`; static-corruption, fixed-rank, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem maliciousGMWAuth_emulatesOn (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) _,
    maliciousGMWAuth_witness n wIn wOut C ctl hA⟩

/-- Intermediate step toward `#1212` (not uniform across growing circuit families, `#5285`):
uniform strict-PPT `Computational.Witness` for the `fAuthGMWBounded`-hybrid protocol
`maliciousGMWAuthBoundedProtocol n wIn wOut C` (the finite-state variant certified
`Protocol.IsPPT` by `maliciousGMWAuthBoundedProtocol_isPPT_of_fixedFinite`) realizing
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` at fixed `(n, wIn, wOut, C)` (`#1212`;
static-corruption, fixed-rank, pull-based word model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthBounded_witness (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthSource n wIn wOut AdvQ AdvR).Eligible ctl A) :
    Computational.Witness (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) :=
  ⟨⟨isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun Cset Z _ => Computational.Close.of_eval_eq fun κ z =>
      (congrArg ProbComp.eval (exec_maliciousGMWAuthBounded_eq n wIn wOut C A Cset Z κ z)).trans
        (eval_exec_maliciousGMWAuth_compSim_eq n wIn wOut C A Cset Z κ z)⟩

/-- Intermediate step toward `#1212` (not uniform across growing circuit families, `#5285`):
uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`) of
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` by the `Protocol.IsPPT`-certified
`fAuthGMWBounded`-hybrid protocol `maliciousGMWAuthBoundedProtocol n wIn wOut C` at fixed
`(n, wIn, wOut, C)` (`#1212`; static-corruption, fixed-rank, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem maliciousGMWAuthBounded_emulatesOn (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthSource n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthTarget n wIn wOut AdvQ AdvR)
      (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) _,
    maliciousGMWAuthBounded_witness n wIn wOut C ctl hA⟩

/-! ### `ExecCap`-hardened target profile and strict-PPT closed execution laws -/

/-- Real-world profile over `gmwAuthRealNetPort n wIn wOut` and control port `ctl` restricting the
source adversary to a *global* (state- and request-independent) `Machine.IsReplyBounded` bound on
`A` (stronger than `Profile.execCut` / `Profile.withAdversaryCap`'s caller-relative
`AdversaryCap`). -/
@[expose] def maliciousGMWAuthExecCutSource (n wIn wOut : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR where
  network := gmwAuthRealNetPort n wIn wOut
  adversary A :=
    Machine.IsReplyBounded A (WordInterface.net (gmwAuthRealNetPort n wIn wOut))
      (WordInterface.net ctl)
  tester _ _ _ := True

/-- `ExecCap`-hardened ideal-world target profile for `fsfe (MPC.circuitFunctionality n wIn wOut C)`
built via `Computational.Profile.execCut`. -/
@[expose] def maliciousGMWAuthExecCutTarget (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.execCut (sfePartyPort n wIn wOut) (sfeBackPort n) ctl
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol

/-- For an environment of polynomially bounded unary-computable `WordInterface.requestCost`, every
strict-PPT simulator `S` carries the full `Computational.ExecCap` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` at fixed `(n, wIn, wOut, C)` (`#10521`, `#5285`). -/
theorem execCap_fsfe_circuitFunctionality_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R}
    (hS : S.IsPPT (gmwAuthIdealNetPort n wIn wOut) control) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (sfeBackPort n) control
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol S Cset Z :=
  ⟨(hS.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost,
    Computational.ReplyCap.of_global _ Cset
      (fsfe_circuitFunctionality_isReplyBounded n wIn wOut C).routeCorrupt⟩

/-- For an environment of polynomially bounded unary-computable `WordInterface.requestCost`, the
untruncated execution of every strict-PPT protocol `π` over `sfePartyPort n wIn wOut` with every
strict-PPT, `AdversaryRequestCostBounded` adversary carries the full `Computational.ExecCap`
(`#10521`). Neither `SteadyAdversaryAdmissible` nor a call bound is required. -/
theorem execCap_sfeProtocol_of_cost (n wIn wOut : ℕ) [NeZero n] {NQ NR Q R : Type}
    {net : WordPort NQ NR} {control : WordPort Q R}
    {π : Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) NQ NR}
    (hπ : π.IsPPT (sfePartyPort n wIn wOut) net)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) NQ NR Q R}
    (hA : A.IsPPT ((sfePartyPort n wIn wOut).sum net) control)
    (hcostA : AdversaryRequestCostBounded ((sfePartyPort n wIn wOut).sum net) control A)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) net control π A Cset Z :=
  ⟨(hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost,
    (hπ.corruptRouter (WordPort.computable_partyIndex (sfeInputPort wIn wOut))).replyCapOn_of_cost
      Cset _ (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
        ((sfePartyPort n wIn wOut).sum net) control hcostA Cset Z hcost)⟩

/-- Intermediate step toward `#1212` (not uniform across growing circuit families, `#5285`):
`ExecCap`-hardened `Computational.Witness` for the `fAuthGMW`-hybrid protocol
`maliciousGMWAuthProtocol n wIn wOut C` realizing
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` at fixed `(n, wIn, wOut, C)` in the
static-corruption, fixed-rank, pull-based word model (not ITM UC [Canetti2020]). Every globally
reply-bounded strict-PPT `ExecAdversary` yields `ExecCap` for
`compSim (maliciousGMWAuthSim n wIn wOut C) A` against `fsfe` automatically via
`maliciousGMWAuthSim_isReplyBounded` and `fsfe_circuitFunctionality_isReplyBounded`. -/
theorem maliciousGMWAuth_execCut_witness (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Eligible ctl A) :
    Computational.Witness (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthExecCutSource n wIn wOut ctl)
      (maliciousGMWAuthExecCutTarget n wIn wOut C ctl)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) := by
  refine ⟨⟨isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C ctl hA.1, trivial⟩,
    fun Cset Z hZ => ?_,
    fun Cset Z _ => Computational.Close.of_eval_eq
      (eval_exec_maliciousGMWAuth_compSim_eq n wIn wOut C A Cset Z)⟩
  rw [maliciousGMWAuthExecCutTarget, Computational.Profile.tests_execCut_iff]
  refine ⟨hZ.1, ?_⟩
  have hSimR :
      Machine.IsReplyBounded (compSim (maliciousGMWAuthSim n wIn wOut C) A)
        (WordInterface.net (gmwAuthIdealNetPort n wIn wOut)) (WordInterface.net ctl) :=
    Machine.IsReplyBounded.comp hA.2 (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
  exact ⟨Computational.ReplyCap.of_global Z Cset
      (Machine.IsReplyBounded.liftRight (iL := WordInterface.net (sfePartyPort n wIn wOut))
        hSimR),
    Computational.ReplyCap.of_global
      (absorbAdversary Cset (compSim (maliciousGMWAuthSim n wIn wOut C) A) Z) Cset
      (fsfe_circuitFunctionality_isReplyBounded n wIn wOut C).routeCorrupt⟩

/-- Intermediate step toward `#1212` (not uniform across growing circuit families, `#5285`):
`ExecCap`-hardened `Computational.EmulatesOn` for the `fAuthGMW`-hybrid protocol
`maliciousGMWAuthProtocol n wIn wOut C` from `maliciousGMWAuthExecCutSource` (which restricts the
source adversary to global `Machine.IsReplyBounded`) at fixed `(n, wIn, wOut, C)` in the
static-corruption, fixed-rank, pull-based word model (not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuth_emulatesOn_execCut (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) ctl
      (maliciousGMWAuthExecCutSource n wIn wOut ctl)
      (maliciousGMWAuthExecCutTarget n wIn wOut C ctl)
      (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨compSim (maliciousGMWAuthSim n wIn wOut C) _,
    maliciousGMWAuth_execCut_witness n wIn wOut C ctl hA⟩

/-- Under `maliciousGMWAuthExecCutSource`, the output law (`ProbComp.eval`) of the untruncated ideal
execution against `fsfe` is realized by one uniform closed strict-PPT machine in `(1^κ, z)` for
fixed `(n, wIn, wOut, C, ctl, A, Cset, Z)` via `Witness.isPPT_ideal_exec` (`#1212`,
static-corruption, pull-based word model; not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_maliciousGMWAuth (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR}
    (hZ : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Tests (sfePartyPort n wIn wOut) ctl
      A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMWAuth_execCut_witness n wIn wOut C ctl hA).isPPT_ideal_exec rfl
    (fun h => (Computational.Profile.tests_execCut_iff (sfePartyPort n wIn wOut) (sfeBackPort n)
      ctl (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol _ Cset Z).mp h |>.2)
    (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hZ

/-- Under `maliciousGMWAuthExecCutSource`, the output law (`ProbComp.eval`) of the untruncated real
execution of `maliciousGMWAuthProtocol` (equivalently `maliciousGMWAuthBoundedProtocol`) is realized
by one uniform closed strict-PPT machine in `(1^κ, z)` for fixed
`(n, wIn, wOut, C, ctl, A, Cset, Z)` (`#1212`, static-corruption, pull-based word model; not ITM UC
[Canetti2020]). -/
theorem isPPT_real_exec_maliciousGMWAuth (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    (hA : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR}
    (hZ : (maliciousGMWAuthExecCutSource n wIn wOut ctl).Tests (sfePartyPort n wIn wOut) ctl
      A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ z) := by
  have hBounded : IsPPT encBool (fun κ z =>
      exec (maliciousGMWAuthBoundedProtocol n wIn wOut C) A Cset Z κ z) :=
    isPPT_exec (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
      (maliciousGMWAuthBoundedProtocol_isPPT_of_fixedFinite n wIn wOut C)
      (maliciousGMWAuthBoundedProtocol_isReplyBounded n wIn wOut C) hA.1 hA.2 hZ.1 Cset
  exact hBounded.congr fun κ z =>
    congrArg ProbComp.eval (exec_maliciousGMWAuthBounded_eq n wIn wOut C A Cset Z κ z)

end Cslib.Crypto.Protocols.UC

end
