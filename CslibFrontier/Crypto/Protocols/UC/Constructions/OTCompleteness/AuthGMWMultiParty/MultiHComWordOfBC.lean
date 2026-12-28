/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.ProtocolPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.SimPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayExec

/-!
# Strict-PPT Emulation Steps for Multi-Party Commitment over Explicit Broadcast

Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]: `multiHComHybridWordOfBC` still retains `C.Nonempty`-gated synchronous
abort via `MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, keeps ideal
`fMultiBCWord` and pairwise `fHCom2Word` hybrid slots, restricts general adversaries to
`SteadyAdversaryAdmissible` (`#5293`), and targets the uncapped profile `multiHComTarget` without
`Computational.ExecCap` (`#10521`); `#1212`, `#5293`, and `#10521` remain open).

This module proves concrete `Computational.RuntimeBudget`-indexed (`Computational.ConcreteEmulates`)
and asymptotic (`Computational.EmulatesOn`) uniform strict-PPT emulation steps for
`multiHComWordProtocolOfBC n cap` targeting `(fMultiHComWord n cap).toProtocol`, with the same
statistical error `multiHComErr n cap C κ` as `multiHComWordProtocol n cap`, while running the
consistency check over an explicit `fMultiBCWord` subroutine slot instead of the shared transcript
`MultiHComHybridWordState.pub`.

Each party keeps its own view of the broadcast transcript. All four broadcast phases (`ackMask`,
`challenge`, `response`, `pubVer`) are one-bit payloads sent and polled through slot `0`, in
sessions indexed injectively on rounds `< κ + 1` by phase, round, and broadcaster
(`MultiHComBCKey.bcSid_injOn`).

The statistical analysis is reused rather than repeated: `eval_exec_multiHComWordProtocolOfBC_eq`
shows that the dummy adversary against `multiHComWordProtocolOfBC n cap` has the exact same output
distribution as the relay `multiHComBCRelay n cap` against `multiHComWordProtocol n cap`, and
`advantage_multiHComWord_compSim_le` applies to that relay.

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint and not an
unqualified UC realization) in this library's constant-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with zero computational hardness assumptions.
Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor equivalence with
interactive Turing machine UC [Canetti2020] is proved. The `_of_syncAbort` suffix marks the witness
and emulation theorems that retain the embedded synchronous-abort step.

* **Synchronous abort remains (`#1212`).** `MultiHComNetQ.abort` still marks the sender aborted for
  all honest parties at once (`MultiHComHybridWordState.setAbortAll`) when `C.Nonempty` (no-op when
  `C = ∅`), matching the `canAbort`-gated `abort` of `fMultiHCom`. Only the shared broadcast
  transcript `MultiHComHybridWordState.pub` is replaced; abort is not derived from `fMultiBCWord`.
* **Hybrid model (`#1212`).** Slot `0` (`fMultiBCWord`) and slots `e.succ` (pairwise
  `fHCom2Word (multiHComPairCap n cap)`) remain ideal functionalities, including their
  sender-identity guards (authenticated broadcast and authenticated pairwise links).
* **Adversary class (`#5293`).** `multiHComOfBCSource` restricts general adversaries to
  `SteadyAdversaryAdmissible`; `multiHComOfBCDummyWitness_of_syncAbort` pairs `dummyAdversary`
  directly with `multiHComSimWordOfBC n cap` without a `SteadyAdversaryAdmissible` premise.
  Strict-PPT environments carry no extra restriction (`tester := True`).
* **Uncapped target (`#10521`).** `multiHComTarget` and `multiHComRuntimeTarget` (from
  `MultiHComWordRealize`) impose no `Computational.ExecCap` on the untruncated ideal execution;
  `multiHComOfBCRuntimeSource` uses reply-cap floor `0` and bounds only `(Z, draw)`.
* **Party count, capacity, and auxiliary input.** `advantage_multiHComWordOfBC_compSim_le` holds for
  every `n : ℕ` (including `n = 0`), every `cap : ℕ → ℕ`, every (possibly unbounded) `A` and `Z`,
  and every `z : List Bool`, with error `multiHComErr n cap C κ` (which vanishes when `C = ∅`,
  `C = Finset.univ`, `(Finset.univ \ C).card ≤ 1`, or `n ≤ 2`). Profiles, witnesses, and emulation
  theorems require a constant `n : ℕ` with `[NeZero n]` (not a function of `κ`, because no total
  `WordPort` exists at `n = 0`) and `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary
  `encNat`). The concrete theorems need no `PolynomiallyBounded cap`; the asymptotic theorems add
  `PolynomiallyBounded cap` and quantify over uniform strict-PPT auxiliary-input samplers rather
  than non-uniform advice.
* **Computability and endpoint efficiency.** `multiHComWordProtocolOfBC`, `multiHComBCRelay`, and
  `multiHComSimWordOfBC` are computable; `multiHComOfBCSource` and `multiHComOfBCRuntimeSource` are
  `noncomputable` (inheriting from `multiHComBCRealNetPort`). Both endpoints are separately
  certified uniform strict PPT under `ComputableInPolyTime cap encUnary encNat`
  (`multiHComWordProtocolOfBC_isPPT`, re-exported via `ProtocolPPT`, and `fMultiHComWord_isPPT`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComOfBCSource`,
  `Cslib.Crypto.Protocols.UC.multiHComOfBCRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed source profiles over `multiHComBCRealNetPort n`. Targets are
  `multiHComTarget` and `multiHComRuntimeTarget` from `MultiHComWordRealize`.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComOfBCSource_eligible_dummy`: `dummyAdversary` is eligible for
  `multiHComOfBCSource`.
* `Cslib.Crypto.Protocols.UC.advantage_multiHComWordOfBC_compSim_le`: pointwise distinguishing
  advantage at most `multiHComErr n cap C κ`, for every adversary, environment, and auxiliary input.
* `Cslib.Crypto.Protocols.UC.multiHComOfBC_concreteWitness_of_syncAbort`,
  `Cslib.Crypto.Protocols.UC.multiHComOfBC_concreteEmulates_of_syncAbort`:
  `Computational.RuntimeBudget`-indexed concrete witness and emulation step with error
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.multiHComOfBCDummyWitness_of_syncAbort`,
  `Cslib.Crypto.Protocols.UC.multiHComOfBCWitness_of_syncAbort`,
  `Cslib.Crypto.Protocols.UC.multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort`:
  asymptotic uniform strict-PPT `Computational.Witness` and `Computational.EmulatesOn` steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source profiles -/

/-- Library construction (intermediate step of `#1212`): real-world computational UC profile over
`multiHComBCRealNetPort n` for `multiHComWordProtocolOfBC n cap`, restricting adversaries to
`SteadyAdversaryAdmissible` (`#5293`) and imposing no extra tester predicate beyond strict PPT. -/
@[expose] noncomputable def multiHComOfBCSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R where
  network := multiHComBCRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiHComBCRealNetPort n) control A
  tester _ _ _ := True

/-- `Computational.RuntimeBudget`-indexed form of `multiHComOfBCSource` with reply-cap floor `0`
(`#1212`, `#5293`, `#10521`). -/
@[expose] noncomputable def multiHComOfBCRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfBCSource n control) (fun _ => 0)

/-- The dummy adversary is eligible for `multiHComOfBCSource` over `multiHComBCRealNetPort n`. -/
theorem multiHComOfBCSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiHComOfBCSource n (multiHComBCRealNetPort n)).Eligible (multiHComBCRealNetPort n)
      (dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiHComBCRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiHComBCRealNetPort n)⟩

/-! ### Concrete statistical simulation -/

private theorem advantage_multiHComWordOfBC_dummy_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCRealQ n) (MultiHComBCRealR n)) (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n)) (multiHComSimWordOfBC n cap)
      C Z κ z ≤ multiHComErr n cap C κ := by
  have h := advantage_multiHComWord_compSim_le cap (multiHComBCRelay n cap) C Z κ z
  dsimp only [advantage] at h ⊢
  rw [eval_exec_multiHComWordProtocolOfBC_eq]
  exact h

private theorem sampled_advantage_le_global {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, advantage (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      A S C Z κ z ≤ multiHComErr n cap C κ) :
    Game.advantage
      (Computational.sampled (exec (multiHComWordProtocolOfBC n cap) A C Z) draw κ)
      (Computational.sampled (exec (fMultiHComWord n cap).toProtocol S C Z) draw κ) ≤
      ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (h z).trans (multiHComErr_le_global n cap C κ)

/-- Intermediate step of `#1212` (retains `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll` and ideal `fMultiBCWord` plus pairwise
`fHCom2Word (multiHComPairCap n cap)` hybrids; pull-based word-port model, not ITM UC
[Canetti2020], and neither `Computational.Realizes` nor `Computational.BoundedEmulation`; `#1212`
remains open): for every `n : ℕ` (including `n = 0`), capacity schedule `cap`, adversary `A`, static
corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`,
`multiHComWordProtocolOfBC n cap` under `A` is within `multiHComErr n cap C κ` of
`(fMultiHComWord n cap).toProtocol` under `compSim (multiHComSimWordOfBC n cap) A`. No runtime or
hardness premise is needed. -/
theorem advantage_multiHComWordOfBC_compSim_le {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComSimWordOfBC n cap) A) C Z κ z ≤ multiHComErr n cap C κ := by
  have h := advantage_multiHComWordOfBC_dummy_le cap C (absorbAdversary C A Z) κ z
  dsimp only [advantage] at h ⊢
  rw [exec_eq_exec_dummy (multiHComWordProtocolOfBC n cap) A, exec_compSim]
  exact h

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains `C.Nonempty`-gated synchronous
abort `MultiHComHybridWordState.setAbortAll` over ideal explicit `fMultiBCWord` and pairwise
`fHCom2Word (multiHComPairCap n cap)` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, pull-based word-port model;
`#1212` remains open): `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing
an eligible adversary `A` with `compSim (multiHComSimWordOfBC n cap) A` for
`multiHComWordProtocolOfBC n cap` targeting `(fMultiHComWord n cap).toProtocol`, with identity
budget map and statistical error `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. Only
`ComputableInPolyTime cap encUnary encNat` is assumed (`cap` need not be polynomially bounded). -/
theorem multiHComOfBC_concreteWitness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : (multiHComOfBCSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfBCRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComSimWordOfBC n cap) A) (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_multiHComSimWordOfBC n hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ :=
    sampled_advantage_le_global cap C Z draw κ (advantage_multiHComWordOfBC_compSim_le cap A C Z κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains `C.Nonempty`-gated synchronous
abort `MultiHComHybridWordState.setAbortAll` over ideal explicit `fMultiBCWord` and pairwise
`fHCom2Word (multiHComPairCap n cap)` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, pull-based word-port model;
`#1212` remains open): `Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` step
for `multiHComWordProtocolOfBC n cap` targeting `(fMultiHComWord n cap).toProtocol` over any control
port `control`, with identity budget map and error
`((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. `cap` need not be polynomially bounded. -/
theorem multiHComOfBC_concreteEmulates_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfBCRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨compSim (multiHComSimWordOfBC n cap) _,
    multiHComOfBC_concreteWitness_of_syncAbort n hcap control hA⟩

/-! ### Asymptotic emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains `C.Nonempty`-gated synchronous
abort `MultiHComHybridWordState.setAbortAll` over ideal explicit `fMultiBCWord` and pairwise
`fHCom2Word (multiHComPairCap n cap)` hybrids, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`multiHComSimWordOfBC n cap` over `multiHComBCRealNetPort n`. No `SteadyAdversaryAdmissible`
premise is required. -/
theorem multiHComOfBCDummyWitness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComBCRealNetPort n)
      (multiHComOfBCSource n (multiHComBCRealNetPort n))
      (multiHComTarget n (MultiHComBCRealQ n) (MultiHComBCRealR n))
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n))
      (multiHComSimWordOfBC n cap) where
  eligible := ⟨multiHComSimWordOfBC_isPPT n hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_multiHCom_global_err n hcapPoly) fun κ =>
    sampled_advantage_le_global cap C Z draw κ (advantage_multiHComWordOfBC_dummy_le cap C Z κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains `C.Nonempty`-gated synchronous
abort `MultiHComHybridWordState.setAbortAll` over ideal explicit `fMultiBCWord` and pairwise
`fHCom2Word (multiHComPairCap n cap)` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.Witness` pairing any `multiHComOfBCSource`-eligible adversary `A` with
`compSim (multiHComSimWordOfBC n cap) A` over any control port `control`. -/
theorem multiHComOfBCWitness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : (multiHComOfBCSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfBCSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWordOfBC n cap) A) :=
  (multiHComOfBC_concreteWitness_of_syncAbort n hcap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_multiHCom_global_err n hcapPoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains `C.Nonempty`-gated synchronous
abort `MultiHComHybridWordState.setAbortAll` over ideal explicit `fMultiBCWord` and pairwise
`fHCom2Word (multiHComPairCap n cap)` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.EmulatesOn` step for `multiHComWordProtocolOfBC n cap` targeting
`(fMultiHComWord n cap).toProtocol` over `multiHComOfBCSource n control` and
`multiHComTarget n Q R`, for every constant `n ≥ 1` and every polynomially bounded, polynomial-time
computable (`encUnary` to binary `encNat`) `cap`, with no computational hardness assumption. -/
theorem multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfBCSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol :=
  (multiHComOfBC_concreteEmulates_of_syncAbort n hcap control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_multiHCom_global_err n hcapPoly

end Cslib.Crypto.Protocols.UC

end
