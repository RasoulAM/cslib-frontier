/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulator
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Realization
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# UC Realization of Multi-Round Reactive Polynomial-Time SFE over `fAuthGMWWord`

Original library realization (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) combining the exact zero-error simulation of `ReactiveSFE.Simulation` with the uniform
strict-PPT certificates of `ReactiveSFE.Functionality`, `ReactiveSFE.Hybrid`, and
`ReactiveSFE.SimPPT`, and compiling arbitrary deterministic polynomial-time transition functions
`F : ℕ × List Bool → List Bool` via `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily` (no
duplicate circuit compiler, zero computational hardness assumptions).

Every theorem is stated directly against `fReactiveSFE n cfg F` under the pointwise circuit
correctness premise `hCeval`; `reactiveSFECircuitFamily_eval_eq` specializes all of them to
`fReactiveSFECircuitFamily n cfg C` immediately.

## Model boundary

* **Hybrid model (`#1212`).** `reactiveSFEProtocol` runs over the ideal reactive ABB `fAuthGMWWord`;
  see `ReactiveSFE.OfBitOT` for the end-to-end composition over ideal pairwise `fot Bool`.
* **UC model, party count, and uniformity (`#5285`).** Single-session, static corruption (all
  `Cset`, including `∅`, dishonest majority, and `Finset.univ`), deterministic transitions,
  corruption-gated abort (`Finset.Nonempty`), pull-based word-port UC; no equivalence with ITM UC
  [Canetti2020] is claimed. Call-bounded `RealizesWithin` / `Realizes` and
  `exists_reactiveSFECircuitFamily` hold for all `n : ℕ` (including `n = 0`). Word-port results fix
  a constant `n ≥ 1` (`[NeZero n]`) and are uniform in `κ` across growing `(maxRounds, wState, wIn,
  wOut, C)`. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers.
* **Execution caps (`#10521`).** The execution-capped witness, emulation, and
  `reactiveSFE_boundedEmulation` theorems use matched `Computational.Profile.execCut` profiles
  (excluding self-echoing simulators), while `reactiveSFE_computationallyRealizes` and
  `reactiveSFECallTarget` use uncapped `Computational.Profile.all`.
  `Computational.ConcreteProfile.ofRuntime` bounds only `(Z, draw)` (floor `0`, error `0`).
  Standalone `Computational.ExecCap` lemmas assume only `PolynomiallyBounded cfg.wOut`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFECallTarget`: uncapped ideal-world `ConcreteProfile` with
  trivial call index `ℕ` (shared with the bit-OT realization module).

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveSFECircuitFamily_eval_eq`: discharges the circuit-correctness
  premise for `fReactiveSFECircuitFamily`.
* `Cslib.Crypto.Protocols.UC.reactiveSFE_realizesWithin`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_realizes`: zero-error call-bounded statistical realization
  (overhead `Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)`, all `n`).
* `Cslib.Crypto.Protocols.UC.execCap_reactiveSFEProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_fReactiveSFE_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fReactiveSFE_compSim`: `ExecCap` characterization, discharge,
  and `compSim` carry under `PolynomiallyBounded cfg.wOut`.
* `Cslib.Crypto.Protocols.UC.reactiveSFE_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_boundedEmulation`,
  `Cslib.Crypto.Protocols.UC.reactiveSFE_computationallyRealizes`: concrete and asymptotic UC
  emulation, `BoundedEmulation`, and uncapped `Computational.Realizes`.
* `Cslib.Crypto.Protocols.UC.isPPT_real_exec_reactiveSFE`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_reactiveSFE`,
  `Cslib.Crypto.Protocols.UC.advantage_reactiveSFECompose_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_fReactiveSFE_compSim_of_cost`: uniform closed
  strict-PPT output laws and shared composition helpers for concrete `fAuthGMWWord` realizations.
* `Cslib.Crypto.Protocols.UC.exists_reactiveSFECircuitFamily`,
  `Cslib.Crypto.Protocols.UC.exists_reactiveSFE_boundedEmulation`: uniform compilation and
  `fAuthGMWWord`-hybrid realization for every deterministic polynomial-time transition `F`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: multi-party secure evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Circuit-family specialization and call-bounded statistical realization -/

/-- `C κ` computes the padded output bits of `evalCircuitOutputs (C κ).code`, discharging the
circuit-correctness premise for `fReactiveSFECircuitFamily n cfg C`. -/
theorem reactiveSFECircuitFamily_eval_eq {n : ℕ} {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ)
    (x : Fin (cfg.wState κ + n * cfg.wIn κ) → Bool)
    (j : Fin (cfg.wState κ + n * cfg.wOut κ)) :
    (C κ).eval Boolean.interpretation x j =
      (Cslib.Complexity.evalCircuitOutputs (C κ).code (List.ofFn x)).getD j.val false := by
  rw [Cslib.Complexity.evalCircuitOutputs_code, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left j.isLt, Option.getD_some]

/-- Zero-error call-bounded statistical `RealizesWithin` of `fReactiveSFE n cfg F` by
`reactiveSFEProtocol n cfg C` with simulator overhead
`Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)` (all `n : ℕ`, including `n = 0`, no
uniformity premise; over ideal `fAuthGMWWord`, not ITM UC [Canetti2020]). -/
theorem reactiveSFE_realizesWithin (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    RealizesWithin (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F)
      (Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)) (fun _ _ _ => 0) := by
  have hpoly : Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2) =
      compSimPoly (Polynomial.C (n + 2)) := by
    rw [compSimPoly, show n + 3 = (n + 2) + 1 by omega, Polynomial.C_add, Polynomial.C_1]
  have hdummy : EmulatesDummyWithin (reactiveSFEProtocol n cfg C)
      (fReactiveSFE n cfg F).toProtocol (Polynomial.C (n + 2)) (fun _ _ => 0) :=
    ⟨reactiveSFESim n cfg C, reactiveSFESim_polyBounded n cfg C, fun Cset Z _ _ κ z => by
      rw [advantage, eval_exec_reactiveSFE_eq n cfg C κ (hCeval κ), Game.advantage_self]⟩
  rw [hpoly]
  exact hdummy.emulatesWithin

/-- Asymptotic call-bounded statistical `Realizes` of `fReactiveSFE n cfg F` by
`reactiveSFEProtocol n cfg C` (all `n : ℕ`, including `n = 0`, no uniformity premise). -/
theorem reactiveSFE_realizes (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    Realizes (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F) :=
  (reactiveSFE_realizesWithin n cfg C hCeval).emulates fun _ _ => negligible_zero

/-! ### Execution caps and call-indexed target profile -/

/-- Uncapped ideal-world `Computational.ConcreteProfile` over `reactiveSFEIdealNetPort n` with
trivial call index `ℕ` and no `Computational.ExecCap` bound (`#10521`). -/
@[expose] def reactiveSFECallTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ where
  adversary := (Computational.Profile.all (reactiveSFEIdealNetPort n)).Eligible ctl
  tester _ _ _ _ _ _ := True

/-- Real-side `Computational.ExecCap` for `reactiveSFEProtocol` reduces to
`Computational.AdversaryCap` whenever `cfg.wOut` is `PolynomiallyBounded` (`#10521`). -/
theorem execCap_reactiveSFEProtocol_iff (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (hwOut : PolynomiallyBounded cfg.wOut)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) :
    Computational.ExecCap (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
        (reactiveSFEProtocol n cfg C) A Cset Z ↔
      Computational.AdversaryCap (reactiveSFEPartyPort n) (reactiveSFERealNetPort n) ctl
        A Cset Z :=
  ⟨And.left, fun h => ⟨h, reactiveSFEProtocol_replyCap n C hwOut Cset _⟩⟩

/-- Every strict-PPT simulator `S` satisfies ideal-side `Computational.ExecCap` against
`fReactiveSFE n cfg F` on every `HasPolyRequestCost` environment whenever `cfg.wOut` is
`PolynomiallyBounded` (`#10521`). -/
theorem execCap_fReactiveSFE_of_cost (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (hwOut : PolynomiallyBounded cfg.wOut)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) ctl) (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcost : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol S Cset Z :=
  ⟨(hS.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcost,
    fReactiveSFE_replyCap n cfg F hwOut Cset _⟩

/-- Composing any adversary `A` with `reactiveSFESim` carries `Computational.AdversaryCap` into
ideal-side `Computational.ExecCap` against `fReactiveSFE n cfg F` whenever `cfg.wOut` is
`PolynomiallyBounded` (`#10521`). -/
theorem execCap_fReactiveSFE_compSim (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    (hwOut : PolynomiallyBounded cfg.wOut) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    {Cset : Finset (Fin n)}
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcapA : Computational.AdversaryCap (reactiveSFEPartyPort n) (reactiveSFERealNetPort n) ctl
      A Cset Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol (compSim (reactiveSFESim n cfg C) A) Cset Z :=
  ⟨Computational.adversaryCap_compSim (reactiveSFESim_isReplyBounded n cfg C) hcapA,
    fReactiveSFE_replyCap n cfg F hwOut Cset _⟩

/-! ### Concrete and asymptotic computational emulation over `fAuthGMWWord` -/

section Emulation

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}

/-- Execution-capped zero-error `Computational.ConcreteWitness` over `ConcreteProfile.ofRuntime`
(reply-cap floor `0`, identity budget map; bounds only `(Z, draw)`, `#10521`, over ideal
`fAuthGMWWord`, not ITM UC [Canetti2020]). -/
theorem reactiveSFE_execCut_concreteWitness
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
      (reactiveSFEProtocol n cfg C)).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
          (reactiveSFEProtocol n cfg C)) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
          (fReactiveSFE n cfg F).toProtocol) (fun _ => 0))
      (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESim n cfg C) A) (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_reactiveSFESim n C hR hwS hwI hC ctl hA.1, trivial⟩
    (fun _ _ _ _ _ ⟨⟨hcapA, _⟩, hrest⟩ =>
      ⟨execCap_fReactiveSFE_compSim n C F
        (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hcapA, hrest⟩)
    (fun Cset Z κ => eval_exec_reactiveSFE_compSim_eq n cfg C κ (hCeval κ) A Cset Z)

/-- Execution-capped zero-error `Computational.ConcreteEmulates` over `ConcreteProfile.ofRuntime`
(over ideal `fAuthGMWWord`, fixed `n ≥ 1`, not ITM UC [Canetti2020]). -/
theorem reactiveSFE_execCut_concreteEmulates
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
          (reactiveSFEProtocol n cfg C)) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
          (fReactiveSFE n cfg F).toProtocol) (fun _ => 0))
      (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, reactiveSFE_execCut_concreteWitness n C hR hwS hwI hC hCeval ctl hA⟩

/-- Designated `Computational.Witness` pairing `dummyAdversary` directly with `reactiveSFESim`,
carrying every strict-PPT environment from `Profile.all` into `Profile.execCut` of `fReactiveSFE`
(`#10521`). -/
theorem reactiveSFE_execCut_dummy_witness
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFERealNetPort n)
      (Computational.Profile.all (reactiveSFERealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFERealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESim n cfg C) where
  eligible := ⟨reactiveSFESim_isPPT n C hR hwS hwI hC, trivial⟩
  carry Cset Z hZ :=
    ⟨hZ.1, Computational.ReplyCap.of_global Z Cset
      ((reactiveSFESim_isReplyBounded n cfg C).liftRight
        (iL := WordInterface.net (reactiveSFEPartyPort n))),
      fReactiveSFE_replyCap n cfg F
        (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded Cset _⟩
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_reactiveSFE_eq n cfg C κ (hCeval κ) Cset Z

/-- Execution-capped `Computational.Witness` between matched `Profile.execCut` profiles, pairing
any strict-PPT adversary `A` with `compSim (reactiveSFESim n cfg C) A` (`#10521`). -/
theorem reactiveSFE_execCut_witness
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
      (reactiveSFEProtocol n cfg C)).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
        (reactiveSFEProtocol n cfg C))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESim n cfg C) A) :=
  (reactiveSFE_execCut_concreteWitness n C hR hwS hwI hC hCeval ctl hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Execution-capped `Computational.EmulatesOn` between matched `Profile.execCut` profiles over
ideal `fAuthGMWWord` (fixed `n ≥ 1`, unrestricted strict-PPT adversaries, `#10521`). -/
theorem reactiveSFE_emulatesOn_execCut
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
        (reactiveSFEProtocol n cfg C))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFE_execCut_witness n C hR hwS hwI hC hCeval ctl hA⟩

/-- Full `Computational.BoundedEmulation` of `fReactiveSFE n cfg F` by `reactiveSFEProtocol n cfg C`
over ideal `fAuthGMWWord`, given strict PPT of the ideal functionality (discharged by
`fReactiveSFE_isPPT` or `fReactiveSFECircuitFamily_isPPT`; `#1212`, `#5285`, `#10521`). -/
theorem reactiveSFE_boundedEmulation
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    (hIdeal : (fReactiveSFE n cfg F).IsPPT (reactiveSFEPartyPort n) (reactiveSFEBackPort n))
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.BoundedEmulation (reactiveSFEPartyPort n) ctl
      (gmwAuthComposeNetPort n) (reactiveSFEBackPort n)
      (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol where
  routing := WordPort.computable_partyIndex reactiveSFEInputPort
  real := reactiveSFEProtocol_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS hwI hC
  ideal := hIdeal.toProtocol
  emulates := reactiveSFE_emulatesOn_execCut n C hR hwS hwI hC hCeval ctl

/-- Uncapped `Computational.Realizes` of `fReactiveSFE n cfg F` by `reactiveSFEProtocol n cfg C`
over ideal `fAuthGMWWord` (see `reactiveSFE_boundedEmulation` for the `ExecCap`-guarded form,
`#10521`; fixed `n ≥ 1`, not ITM UC [Canetti2020]). -/
theorem reactiveSFE_computationallyRealizes
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Realizes (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F)
      (reactiveSFEPartyPort n) ctl (gmwAuthComposeNetPort n) (reactiveSFEBackPort n) :=
  Computational.Realizes.iff_emulatesOn.mpr
    ⟨reactiveSFEProtocol_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS hwI hC,
      fun A hA => ⟨compSim (reactiveSFESim n cfg C) A,
        ⟨isPPT_compSim_reactiveSFESim n C hR hwS hwI hC ctl hA.1, trivial⟩,
        fun _ _ hZ => ⟨hZ.1, trivial⟩,
        fun Cset Z _ => Computational.Close.of_eval_eq fun κ =>
          eval_exec_reactiveSFE_compSim_eq n cfg C κ (hCeval κ) A Cset Z⟩⟩

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveSFEProtocol n cfg C` under `Profile.execCut` (requires only binary-output
`cfg.maxRounds`; `#10521`). -/
theorem isPPT_real_exec_reactiveSFE
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
      (reactiveSFEProtocol n cfg C)).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
      (reactiveSFEProtocol n cfg C)).Tests (reactiveSFEPartyPort n) ctl A Cset Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocol n cfg C) A Cset Z κ z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocol_isPPT n C hR hwS hwI hC) hA.1 hZ.1 Cset hZ.2.1 hZ.2.2

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim (reactiveSFESim n cfg C) A` under `Profile.execCut`,
transported from `isPPT_real_exec_reactiveSFE` via exact execution equality (hence requiring only
binary-output `cfg.maxRounds` and no separate `F` computability hypothesis; `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFE
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
      (reactiveSFEProtocol n cfg C)).Eligible ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
      (reactiveSFEProtocol n cfg C)).Tests (reactiveSFEPartyPort n) ctl A Cset Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESim n cfg C) A) Cset Z κ z) :=
  (isPPT_real_exec_reactiveSFE n C hR hwS hwI hC ctl hA Cset hZ).congr fun κ =>
    eval_exec_reactiveSFE_compSim_eq n cfg C κ (hCeval κ) A Cset Z

/-- Exact advantage reduction (all `n : ℕ`, including `n = 0`, arbitrary circuit family and `Z`):
the dummy-adversary advantage of `compose (reactiveSFEHybrid n cfg C) π` against `fReactiveSFE`
equals that of `π` against `fAuthGMWWord` at `reactiveSFECap n cfg C` with `reactiveSFEHybrid`
absorbed. -/
theorem advantage_reactiveSFECompose_dummy_eq (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} {NQ NR : Type}
    (π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR)
    (S : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)))
    (z : List Bool) :
    advantage (compose (reactiveSFEHybrid n cfg C) π) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (compSim (reactiveSFESim n cfg C) (hybridSim S)) Cset Z κ z =
      advantage π (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol (dummyAdversary n _ _)
        (compSim S (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z := by
  rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage,
    ← eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval]
  rfl

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim S A`, requiring only `S.IsPPT`, `A.IsPPT`, and
`AdversaryRequestCostBounded` (no steadiness, no call bound, no separate `F` computability premise;
`#10521`). -/
theorem isPPT_ideal_exec_fReactiveSFE_compSim_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {NQ NR AdvQ AdvR : Type}
    {realNet : WordPort (RoutedNetQ n ReactiveSFEInput NQ) (RoutedNetR (SFEOutput (List Bool)) NR)}
    {ctl : WordPort AdvQ AdvR}
    {S : Adversary n (RoutedNetQ n ReactiveSFEInput NQ) (RoutedNetR (SFEOutput (List Bool)) NR)
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) realNet)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    (hA : A.IsPPT realNet ctl)
    (hcostA : AdversaryRequestCostBounded realNet ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol (compSim S A) Cset Z κ z) := by
  have hcaps := execCap_fReactiveSFE_of_cost n cfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n) realNet ctl hcostA Cset Z hcostZ)
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveSFECircuitFamily_isPPT n C hR hwS
      (ComputableInPolyTime.unary_to_binary.comp hwI) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2).congr fun κ z => ?_
  rw [← exec_compSim]
  exact eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE (C := C) κ (hCeval κ) _ Cset Z z

end Emulation

/-! ### Compilation of arbitrary polynomial-time transitions -/

/-- Every deterministic polynomial-time transition `F` with unary-computable `wState`, `wIn`, and
`wOut` compiles (via `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`) to a uniform
De Morgan `ReactiveSFECircuitFamily` computing its padded output bits, for every `n : ℕ` (including
`n = 0`, with no assumption on `cfg.maxRounds`). -/
theorem exists_reactiveSFECircuitFamily (n : ℕ) {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      ∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false :=
  Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    (ComputableInPolyTime.unary_add' hwS (ComputableInPolyTime.unary_mul' (.const n) hwI))
    (ComputableInPolyTime.unary_add' hwS (ComputableInPolyTime.unary_mul' (.const n) hwO)) hF

/-- **Multi-round reactive polynomial-time `n`-party SFE over ideal `fAuthGMWWord`** (`#1212`,
`#5285`, `#10521`; fixed `n ≥ 1`, static corruption, single session, corruption-gated abort,
pull-based word ports, zero hardness assumptions, not ITM UC [Canetti2020]): for every
polynomial-time transition `F` with unary-computable `maxRounds`, `wState`, `wIn`, and `wOut`,
there exists a uniform transition-circuit family `C` (chosen before `ctl`, `A`, `Cset`, `Z`, and
`draw`) such that `reactiveSFEProtocol n cfg C` achieves exact zero-error simulation,
`Computational.BoundedEmulation`, `Computational.Realizes`, and uniform closed strict-PPT real and
ideal execution output laws against `fReactiveSFE n cfg F`. -/
theorem exists_reactiveSFE_boundedEmulation (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
          (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
        (Cset : Finset (Fin n))
        (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec (reactiveSFEProtocol n cfg C) A Cset Z κ z).eval =
          (exec (fReactiveSFE n cfg F).toProtocol
            (compSim (reactiveSFESim n cfg C) A) Cset Z κ z).eval) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.BoundedEmulation (reactiveSFEPartyPort n) ctl
          (gmwAuthComposeNetPort n) (reactiveSFEBackPort n)
          (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F).toProtocol ∧
        Computational.Realizes (reactiveSFEProtocol n cfg C) (fReactiveSFE n cfg F)
          (reactiveSFEPartyPort n) ctl (gmwAuthComposeNetPort n) (reactiveSFEBackPort n) ∧
        ∀ A, (Computational.Profile.execCut (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) ctl
            (reactiveSFEProtocol n cfg C)).Eligible ctl A →
          ∀ Cset Z, (Computational.Profile.execCut (reactiveSFEPartyPort n)
              (gmwAuthComposeNetPort n) ctl (reactiveSFEProtocol n cfg C)).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z => exec (reactiveSFEProtocol n cfg C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
              (compSim (reactiveSFESim n cfg C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hRB := ComputableInPolyTime.unary_to_binary.comp hR
  have hIdeal := fReactiveSFE_isPPT n hRB hwS
    (ComputableInPolyTime.unary_to_binary.comp hwI) hwO hF
  exact ⟨C, hcode, fun A Cset Z κ => eval_exec_reactiveSFE_compSim_eq n cfg C κ (hCeval κ) A Cset Z,
    fun ctl => ⟨reactiveSFE_boundedEmulation n C hR hwS hwI hcode hCeval hIdeal ctl,
      reactiveSFE_computationallyRealizes n C hR hwS hwI hcode hCeval ctl,
      fun _ hA Cset _ hZ =>
        ⟨isPPT_real_exec_reactiveSFE n C hRB hwS hwI hcode ctl hA Cset hZ,
          isPPT_ideal_exec_reactiveSFE n C hRB hwS hwI hcode hCeval ctl hA Cset hZ⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end
