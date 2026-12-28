/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.ProtocolPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.SimPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayExec
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.SimOne

/-!
# Strict-PPT Emulation Steps for `n`-Party Authenticated GMW over Explicit Broadcast

Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]: `authGMWHybridWordOfBC` still retains the monolithic synchronous
`AuthGMWNetQ.finalizeWire` barrier — including direct `i ∈ C` branching and implicit relay of the
input owner's `mpGMWPairLinIn` check — and the `Finset.Nonempty`-gated synchronous
`AuthGMWNetQ.abort` barrier, keeps ideal `fMultiBCWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrid slots, restricts general adversaries to `SteadyAdversaryAdmissible` (`#5293`),
and targets the uncapped profile `authGMWWordTarget` without `Computational.ExecCap` (`#10521`);
`#1212`, `#5293`, and `#10521` remain open).

This module proves concrete `Computational.RuntimeBudget`-indexed (`Computational.ConcreteEmulates`)
and asymptotic (`Computational.EmulatesOn`) uniform strict-PPT emulation steps for
`authGMWWordProtocolOfBC n cap` targeting `(fAuthGMWWord n cap).toProtocol`, with the same
statistical error as `authGMWWordProtocol n cap` (`cap κ * (C.card * (n - C.card) * (κ + 5)) *
2⁻¹ ^ (κ + 1)` pointwise, and `authGMWWordErr n cap κ` uniformly in `C`), while routing all three
broadcast message kinds (`syncChallenge`, `syncResponse`, `openReady`) through an explicit slot-`0`
`fMultiBCWord` subroutine instead of the shared transcript `AuthGMWWordState.HybridState.pub`.

The statistical analysis of `AuthGMWWordRealize` is reused without repetition:
* For `n ≠ 1` (including `n = 0` and all `n ≥ 2`), `eval_exec_authGMWWordProtocolOfBC_eq` shows that
  `dummyAdversary` against `authGMWWordProtocolOfBC n cap` matches `authGMWBCRelay n cap` against
  `authGMWWordProtocol n cap` exactly (probing pairwise `HComMulBackdoor.queryMul` on opening-pad
  slots to detect honest `startOpen`), and `advantage_authGMWWord_compSim_le` applies directly.
* For `n = 1` (`pairCount 1 = 0`), no relay against `authGMWWordProtocol 1 cap` can observe honest
  `startOpen` when `C = ∅` and `cap κ ≥ 1`; `authGMWSimWordOfBC 1 cap` instead reads
  `AuthGMWBackQ.queryWire` and `AuthGMWBackQ.queryOpen` through `AuthGMWBCRelay.peekSim` and
  `eval_exec_authGMWWordProtocolOfBC_one_eq` gives exact zero-error simulation for all `C`.

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint and not an
unqualified UC realization) in this library's constant-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with zero computational hardness assumptions.
Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor equivalence with
interactive Turing machine UC [Canetti2020] is proved. Following `AuthGMWWordRealize` and the other
`AuthGMW*` modules, the `_of_syncBarrier` suffix marks the retained synchronous barriers (stronger
than abort alone):

* **Synchronous barriers remain (`#1212`).** Only the shared transcript
  `AuthGMWWordState.HybridState.pub` is replaced by slot-`0` `fMultiBCWord`.
  `AuthGMWNetQ.finalizeWire` still checks all honest parties in one activation (branching directly
  on `i ∈ C` and implicitly relaying the input owner's `mpGMWPairLinIn` check) and updates every
  honest party's `ready` flag via `AuthGMWWordState.HybridState.setReadyAll`. `AuthGMWNetQ.abort`
  remains a `Finset.Nonempty`-gated synchronous abort across all honest parties via
  `AuthGMWWordState.HybridState.setAbortAll` (a no-op when `C = ∅`), not derived from
  `fMultiBCWord`.
* **Hybrid model (`#1212`).** Slot `0` (`fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap`),
  slot `1` (`fMultiHComWord n (authGMWMultiCap n cap)`), and slots `e + 2` (pairwise-embedded
  `fHComMulWord (authGMWPairCap cap)`) remain ideal functionalities.
* **Adversary class (`#5293`).** `authGMWOfBCSource` restricts general adversaries to
  `SteadyAdversaryAdmissible`; `authGMWWordOfBCDummyWitness_of_syncBarrier` pairs `dummyAdversary`
  directly with `authGMWSimWordOfBC n cap` without a `SteadyAdversaryAdmissible` premise.
  Strict-PPT environments carry no extra restriction (`tester := True`).
* **Uncapped target (`#10521`).** `authGMWWordTarget` and `authGMWWordRuntimeTarget` (reused from
  `AuthGMWWordRealize`) impose no `Computational.ExecCap` on the untruncated ideal execution;
  `authGMWOfBCRuntimeSource` uses reply-cap floor `0` and bounds only `(Z, draw)`.
* **Party count, capacity, and auxiliary input.** `advantage_authGMWWordOfBC_compSim_le` holds for
  every `n : ℕ` (including `n = 0` and `n = 1`), every `cap : ℕ → ℕ`, every (possibly unbounded)
  `A` and `Z`, and every `z : List Bool`; its bound vanishes when `C = ∅` or `C = Finset.univ`
  (hence for all `n ≤ 1`). Profiles, witnesses, and emulation theorems require a constant `n : ℕ`
  with `[NeZero n]` (not a function of `κ`, because no total `WordPort` exists at `n = 0`) and
  `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary `encNat`). The concrete theorems
  need no `PolynomiallyBounded cap` (so `cap κ = 2 ^ κ` is admitted); the asymptotic theorems add
  `PolynomiallyBounded cap` and quantify over uniform strict-PPT auxiliary-input samplers rather
  than non-uniform advice.
* **Computability and endpoint efficiency.** `authGMWWordProtocolOfBC`, `authGMWBCRelay`, and
  `authGMWSimWordOfBC` are computable; `authGMWOfBCSource` and `authGMWOfBCRuntimeSource` are
  `noncomputable` (inheriting from `authGMWBCRealNetPort`). Both endpoints are separately certified
  uniform strict PPT under `ComputableInPolyTime cap encUnary encNat`
  (`authGMWWordProtocolOfBC_isPPT`, re-exported via `ProtocolPPT`, and `fAuthGMWWord_isPPT`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWOfBCSource`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBCRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed source profiles over `authGMWBCRealNetPort n`. Targets are
  `authGMWWordTarget` and `authGMWWordRuntimeTarget` from `AuthGMWWordRealize`.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWOfBCSource_eligible_dummy`: `dummyAdversary` is eligible for
  `authGMWOfBCSource`.
* `Cslib.Crypto.Protocols.UC.advantage_authGMWWordOfBC_compSim_le`: pointwise distinguishing
  advantage bound for every `n : ℕ`, adversary, environment, and auxiliary input.
* `Cslib.Crypto.Protocols.UC.authGMWWordOfBC_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBC_concreteEmulates_of_syncBarrier`:
  `Computational.RuntimeBudget`-indexed concrete witness and emulation step with error
  `authGMWWordErr n cap κ`.
* `Cslib.Crypto.Protocols.UC.authGMWWordOfBCDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBCWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBC_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`:
  asymptotic uniform strict-PPT `Computational.Witness` and `Computational.EmulatesOn` steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 (pp. 708-728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead authenticates shares via
  committed homomorphic correlations).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source profiles -/

/-- Library construction (intermediate step of `#1212`): real-world computational UC profile over
`authGMWBCRealNetPort n` for `authGMWWordProtocolOfBC n cap`, restricting adversaries to
`SteadyAdversaryAdmissible` (`#5293`) and imposing no extra tester predicate beyond strict PPT. -/
@[expose] noncomputable def authGMWOfBCSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R where
  network := authGMWBCRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWBCRealNetPort n) control A
  tester _ _ _ := True

/-- `Computational.RuntimeBudget`-indexed form of `authGMWOfBCSource` with reply-cap floor `0`
(`#1212`, `#5293`, `#10521`). -/
@[expose] noncomputable def authGMWOfBCRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
    (authGMWOfBCSource n control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `authGMWOfBCSource` over `authGMWBCRealNetPort n`. -/
theorem authGMWOfBCSource_eligible_dummy (n : ℕ) [NeZero n] :
    (authGMWOfBCSource n (authGMWBCRealNetPort n)).Eligible (authGMWBCRealNetPort n)
      (dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWBCRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWBCRealNetPort n)⟩

/-! ### Pointwise statistical simulation -/

private theorem advantage_authGMWWordOfBC_dummy_le (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n)) (authGMWSimWordOfBC n cap)
      C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  match n with
  | 1 =>
    dsimp only [advantage]
    rw [eval_exec_authGMWWordProtocolOfBC_one_eq cap C Z κ z, Game.advantage_self]
    exact zero_le
  | 0 =>
    dsimp only [advantage, authGMWSimWordOfBC]
    rw [eval_exec_authGMWWordProtocolOfBC_eq cap C Z κ z (fun h => by cases h)]
    exact advantage_authGMWWord_compSim_le 0 cap (authGMWBCRelay 0 cap) C Z κ z
  | m + 2 =>
    dsimp only [advantage, authGMWSimWordOfBC]
    rw [eval_exec_authGMWWordProtocolOfBC_eq cap C Z κ z (fun h => by omega)]
    exact advantage_authGMWWord_compSim_le (m + 2) cap (authGMWBCRelay (m + 2) cap) C Z κ z

/-- Intermediate step of `#1212` (retains monolithic synchronous `finalizeWire` with direct `i ∈ C`
branching and implicit input-owner `mpGMWPairLinIn` relay, `Finset.Nonempty`-gated synchronous
`abort`, and ideal `fMultiBCWord`, `fMultiHComWord`, and pairwise `fHComMulWord` hybrids; pull-based
word-port model, not ITM UC [Canetti2020], and neither `Computational.Realizes` nor
`Computational.BoundedEmulation`; `#1212` remains open): for every `n : ℕ` (including `n = 0` and
`n = 1`), capacity schedule `cap`, adversary `A`, static corruption set `C`, environment `Z`,
security parameter `κ`, and auxiliary input `z`, `authGMWWordProtocolOfBC n cap` under `A` is within
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` of `(fAuthGMWWord n cap).toProtocol`
under `compSim (authGMWSimWordOfBC n cap) A`. No runtime or hardness premise is needed. -/
theorem advantage_authGMWWordOfBC_compSim_le (n : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWSimWordOfBC n cap) A) C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage_compSim]
  exact advantage_authGMWWordOfBC_dummy_le n cap C (absorbAdversary C A Z) κ z

/-! ### Concrete `RuntimeBudget`-indexed emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`finalizeWire` and `Finset.Nonempty`-gated `abort` barriers over ideal explicit `fMultiBCWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, pull-based word-port model;
`#1212` remains open): `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing
an eligible adversary `A` with `compSim (authGMWSimWordOfBC n cap) A` for
`authGMWWordProtocolOfBC n cap` targeting `(fAuthGMWWord n cap).toProtocol`, with identity budget
map and statistical error `authGMWWordErr n cap κ`. `PolynomiallyBounded cap` is not required. -/
theorem authGMWWordOfBC_concreteWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : (authGMWOfBCSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfBCRuntimeSource n control) (authGMWWordRuntimeTarget n control)
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWSimWordOfBC n cap) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) where
  eligible := ⟨isPPT_compSim_authGMWSimWordOfBC n hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_authGMWWordOfBC_compSim_le n cap A C Z κ z).trans
      (corruptErr_le_authGMWWordErr cap C κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`finalizeWire` and `Finset.Nonempty`-gated `abort` barriers over ideal explicit `fMultiBCWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, pull-based word-port model;
`#1212` remains open): `Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` step
for `authGMWWordProtocolOfBC n cap` targeting `(fAuthGMWWord n cap).toProtocol` over any control
port `control`, with identity budget map and statistical error `authGMWWordErr n cap κ`.
`PolynomiallyBounded cap` is not required. -/
theorem authGMWWordOfBC_concreteEmulates_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfBCRuntimeSource n control) (authGMWWordRuntimeTarget n control)
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) :=
  fun _ hA => ⟨_, authGMWWordOfBC_concreteWitness_of_syncBarrier n hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`finalizeWire` and `Finset.Nonempty`-gated `abort` barriers over ideal explicit `fMultiBCWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` hybrids, and leaves `authGMWWordTarget` uncapped
without `Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`authGMWSimWordOfBC n cap` over `authGMWBCRealNetPort n`. No `SteadyAdversaryAdmissible` premise is
required. -/
theorem authGMWWordOfBCDummyWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWBCRealNetPort n)
      (authGMWOfBCSource n (authGMWBCRealNetPort n))
      (authGMWWordTarget n (AuthGMWBCRealQ n) (AuthGMWBCRealR n))
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n))
      (authGMWSimWordOfBC n cap) where
  eligible := ⟨authGMWSimWordOfBC_isPPT n hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_authGMWWordErr n hpoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_authGMWWordOfBC_dummy_le n cap C Z κ z).trans
        (corruptErr_le_authGMWWordErr cap C κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`finalizeWire` and `Finset.Nonempty`-gated `abort` barriers over ideal explicit `fMultiBCWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.Witness` pairing any `authGMWOfBCSource`-eligible adversary `A` with
`compSim (authGMWSimWordOfBC n cap) A` over any control port `control`. -/
theorem authGMWWordOfBCWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : (authGMWOfBCSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfBCSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWSimWordOfBC n cap) A) :=
  (authGMWWordOfBC_concreteWitness_of_syncBarrier n hcap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_authGMWWordErr n hpoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`finalizeWire` and `Finset.Nonempty`-gated `abort` barriers over ideal explicit `fMultiBCWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` hybrids, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.EmulatesOn` step for `authGMWWordProtocolOfBC n cap` targeting
`(fAuthGMWWord n cap).toProtocol` over `authGMWOfBCSource n control` and `authGMWWordTarget n Q R`,
for every constant `n ≥ 1` and every polynomially bounded, polynomial-time computable (`encUnary`
to binary `encNat`) `cap`, with no computational hardness assumption. -/
theorem authGMWWordOfBC_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfBCSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBC n cap) (fAuthGMWWord n cap).toProtocol :=
  (authGMWWordOfBC_concreteEmulates_of_syncBarrier n hcap control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_authGMWWordErr n hpoly

end Cslib.Crypto.Protocols.UC

end
