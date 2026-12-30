/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Compose
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.PolyTime

/-!
# Multi-Round Reactive SFE over Explicit-Broadcast Multiparty Malicious GMW

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) composing `reactiveSFEHybrid` with `authGMWWordProtocolOfBC` (slot-`0` explicit local
broadcast `fMultiBCWord`, slot-`1` `fMultiHComWord`, and pairwise `fHComMulWord`) via
`ReactiveSFE.Compose` to obtain profile-restricted `Computational.EmulatesOn` for fixed `n ≥ 1`
with zero computational hardness assumptions relative to those local ideal subroutines while
retaining the monolithic synchronous `AuthGMWNetQ.finalizeWire` and `AuthGMWNetQ.abort` barriers.
Both `reactiveSFEProtocolOfBC` and `reactiveSFESimOfBC` are computable.

## Model boundary

Intermediate step toward `#1212` (neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`) in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model with zero computational
hardness assumptions relative to the local ideal subroutines; no equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and local hybrids (`#1212`).** The `_of_syncBarrier` suffix marks the
  retained monolithic `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching and implicit
  `mpGMWPairLinIn` relay) and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers inherited from
  `authGMWHybridWordOfBC`. Shared `AuthGMWWordState.HybridState.pub` is replaced by local slot-`0`
  `fMultiBCWord`; all ideal subroutines (`fMultiBCWord`, `fMultiHComWord`, `fHComMulWord`) are
  local (non-global).
* **Profiles and tight hypotheses (`#5293`, `#10521`).** Pointwise advantage and exact simulation
  (`Cset = ∅ ∨ Cset = Finset.univ`, hence all `n ≤ 1`) hold for all `n : ℕ` at a single `κ`.
  Protocol `IsPPT`, real-side `ExecCap`, and closed real `IsPPT` require only unary-to-binary
  `cfg.maxRounds` and no steadiness on the adversary (`Adversary.IsPPT` and
  `AdversaryRequestCostBounded`, alongside `[NeZero n]`, environment `IsPPT`/`HasPolyRequestCost`,
  and polynomial-time parameter/circuit hypotheses); closed ideal `IsPPT` likewise requires no
  steadiness on the adversary and no separate `F` computability premise. Source profiles restrict
  general adversaries to `SteadyAdversaryAdmissible` (`dummyAdversary` eligible), uncapped targets
  carry no `ExecCap`, and `Profile.execCut` pairs with `HasPolyRequestCost` environments.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `ReactiveSFEOfBCNetQ`, `ReactiveSFEOfBCNetR`, `reactiveSFEOfBCNetPort`,
  `reactiveSFEOfBCRealNetPort`, `reactiveSFEProtocolOfBC`, `reactiveSFESimOfBC`,
  `reactiveSFEOfBCSource`, `reactiveSFEOfBCRuntimeSource`, `reactiveSFEOfBCExecCutSource`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `reactiveSFEOfBCSource_eligible_dummy`, `advantage_reactiveSFEOfBC_dummy_le`,
  `advantage_reactiveSFEOfBC_compSim_le`, `eval_exec_reactiveSFEOfBC_eq_of_empty_or_univ`,
  `eval_exec_reactiveSFEOfBC_eq_of_le_one`.
* `reactiveSFEProtocolOfBC_isPPT`, `reactiveSFESimOfBC_isPPT`, `isPPT_compSim_reactiveSFESimOfBC`,
  `reactiveSFEOfBC_dummy_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfBC_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfBC_concreteEmulates_of_syncBarrier`, `reactiveSFEOfBC_emulatesOn_of_syncBarrier`,
  `reactiveSFEOfBC_execCut_dummy_witness_of_syncBarrier`,
  `reactiveSFEOfBC_execCut_witness_of_syncBarrier`,
  `reactiveSFEOfBC_emulatesOn_execCut_of_syncBarrier`,
  `execCap_reactiveSFEProtocolOfBC_of_cost`, `isPPT_real_exec_reactiveSFEOfBC_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfBC_of_cost`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Sections 7.5.2.3–7.5.4: multi-party Boolean-circuit evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Raw network query type of `reactiveSFEProtocolOfBC`. -/
abbrev ReactiveSFEOfBCNetQ (n : ℕ) : Type := ReactiveSFEComposeNetQ n (AuthGMWBCCompNetQ n)

/-- Raw network reply type of `reactiveSFEProtocolOfBC`. -/
abbrev ReactiveSFEOfBCNetR (n : ℕ) : Type := ReactiveSFEComposeNetR (AuthGMWBCCompNetR n)

/-- Raw network word port of `reactiveSFEProtocolOfBC`. -/
noncomputable abbrev reactiveSFEOfBCNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) :=
  reactiveSFEComposeNetPort n (authGMWBCCompNetPort n)

/-- Routed real-world network word port of `reactiveSFEProtocolOfBC`. -/
noncomputable abbrev reactiveSFEOfBCRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n)) :=
  reactiveSFEComposeRealNetPort n (authGMWBCCompNetPort n)

/-- Uncapped asymptotic source profile of `reactiveSFEProtocolOfBC` (`#5293`). -/
noncomputable abbrev reactiveSFEOfBCSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeSteadySource n (authGMWBCCompNetPort n) ctl

/-- `RuntimeBudget`-indexed source profile of `reactiveSFEProtocolOfBC` (`#5293`, `#10521`). -/
noncomputable abbrev reactiveSFEOfBCRuntimeSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeRuntimeSource n (authGMWBCCompNetPort n) ctl

/-- Execution-cut source profile of `reactiveSFEProtocolOfBC` (`HasPolyRequestCost`, `#10521`). -/
noncomputable abbrev reactiveSFEOfBCExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeExecCutSource n (authGMWBCCompNetPort n) ctl

/-- Computable multi-round reactive `n`-party SFE protocol over explicit local broadcast
`fMultiBCWord`, `fMultiHComWord`, and pairwise `fHComMulWord` (retains `authGMWHybridWordOfBC`
synchronous barriers; `#1212`). -/
@[expose] def reactiveSFEProtocolOfBC (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) :=
  compose (reactiveSFEHybrid n cfg C) (authGMWWordProtocolOfBC n (reactiveSFECap n cfg C))

/-- Computable straight-line dummy-adversary simulator for `reactiveSFEProtocolOfBC` against
`fReactiveSFE` (`#1212`). -/
@[expose] def reactiveSFESimOfBC (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C) (hybridSim (authGMWSimWordOfBC n (reactiveSFECap n cfg C)))

/-- `dummyAdversary` is eligible in `reactiveSFEOfBCSource` (and `reactiveSFEOfBCExecCutSource`). -/
theorem reactiveSFEOfBCSource_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveSFEOfBCSource n (reactiveSFEOfBCRealNetPort n)).Eligible
      (reactiveSFEOfBCRealNetPort n) (dummyAdversary n _ _) :=
  reactiveSFEComposeSteadySource_eligible_dummy n (authGMWBCCompNetPort n)

/-- Pointwise dummy-adversary advantage bound for `reactiveSFEProtocolOfBC` at a single `κ`
(all `n : ℕ`; vanishes at `Cset = ∅`, `Cset = Finset.univ`, and all `n ≤ 1`; `#1212`). -/
theorem advantage_reactiveSFEOfBC_dummy_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))) (z : List Bool) :
    advantage (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfBC n cfg C) Cset Z κ z ≤
      (reactiveSFECap n cfg C κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [reactiveSFEProtocolOfBC, reactiveSFESimOfBC,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval]
  exact advantage_authGMWWordOfBC_compSim_le n (reactiveSFECap n cfg C)
    (dummyAdversary n _ _) Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z

/-- Pointwise general-adversary advantage bound for `reactiveSFEProtocolOfBC` at a single `κ`
(all `n : ℕ`; vanishes at `Cset = ∅`, `Cset = Finset.univ`, and all `n ≤ 1`; `#1212`). -/
theorem advantage_reactiveSFEOfBC_compSim_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z ≤
      (reactiveSFECap n cfg C κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim ..).trans_le (advantage_reactiveSFEOfBC_dummy_le n cfg C κ hCeval Cset _ z)

/-- Exact zero-error `ProbComp.eval` simulation for `reactiveSFEProtocolOfBC` whenever
`Cset = ∅` or `Cset = Finset.univ` (all `n : ℕ`, arbitrary adversary and environment). -/
theorem eval_exec_reactiveSFEOfBC_eq_of_empty_or_univ (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z).eval := by
  have hle := advantage_reactiveSFEOfBC_compSim_le n cfg C κ hCeval A Cset Z z
  rcases hCset with rfl | rfl
  · simp only [Finset.card_empty, zero_mul, Nat.cast_zero, mul_zero] at hle
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)
  · simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_zero, zero_mul,
      Nat.cast_zero] at hle
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)

/-- Exact zero-error `ProbComp.eval` simulation for `reactiveSFEProtocolOfBC` for every `n ≤ 1`
and every `Cset`, adversary, environment, and auxiliary word. -/
theorem eval_exec_reactiveSFEOfBC_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z).eval :=
  eval_exec_reactiveSFEOfBC_eq_of_empty_or_univ n cfg C κ hCeval A
    (corruptSet_empty_or_univ_of_le_one hn Cset) Z z

section BinaryBC

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFEProtocolOfBC` is uniform strict PPT (requires only binary `cfg.maxRounds`). -/
theorem reactiveSFEProtocolOfBC_isPPT :
    (reactiveSFEProtocolOfBC n cfg C).IsPPT (reactiveSFEPartyPort n) (reactiveSFEOfBCNetPort n) :=
  reactiveSFEHybrid_isPPT_compose n C hR hwS hwI hC
    (authGMWWordProtocolOfBC_isPPT n (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfBC` (no steadiness, binary
`cfg.maxRounds`; `#10521`). -/
theorem execCap_reactiveSFEProtocolOfBC_of_cost
    (hA : A.IsPPT (reactiveSFEOfBCRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEOfBCNetPort n) ctl
      (reactiveSFEProtocolOfBC n cfg C) A Cset Z :=
  execCap_reactiveSFECompose_of_cost n C hR hwS hwI hC
    (authGMWWordProtocolOfBC_isPPT n (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))
    hA hcostA Cset hZ

/-- Uniform closed strict-PPT real output law of `reactiveSFEProtocolOfBC` (no steadiness, binary
`cfg.maxRounds`; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfBC_of_cost
    (hA : A.IsPPT (reactiveSFEOfBCRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfBC n cfg C) A Cset Z κ z) :=
  isPPT_real_exec_reactiveSFECompose_of_cost n C hR hwS hwI hC
    (authGMWWordProtocolOfBC_isPPT n (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))
    hA hcostA Cset hZ hcostZ

end BinaryBC

section UnaryBC

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFESimOfBC` is uniform strict PPT. -/
theorem reactiveSFESimOfBC_isPPT :
    (reactiveSFESimOfBC n cfg C).IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEOfBCRealNetPort n) :=
  reactiveSFEComposeSim_isPPT n C hR hwS hwI hC
    (authGMWSimWordOfBC_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n (by polytime) hwS hwI hC))

/-- Every `SteadyAdversaryAdmissible` adversary composes with `reactiveSFESimOfBC` to a strict-PPT
simulator over `reactiveSFEIdealNetPort n`. -/
theorem isPPT_compSim_reactiveSFESimOfBC
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfBCRealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfBC n cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfBC_isPPT n C hR hwS hwI hC)

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; uncapped `#10521`): `RuntimeBudget` dummy-adversary concrete witness. -/
theorem reactiveSFEOfBC_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness
      (reactiveSFEOfBCRuntimeSource n (reactiveSFEOfBCRealNetPort n))
      (reactiveSFERuntimeTarget n (reactiveSFEOfBCRealNetPort n))
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfBC n cfg C) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  reactiveSFECompose_concreteWitness n (reactiveSFESimOfBC_isPPT n C hR hwS hwI hC)
    fun κ Cset Z z => (advantage_reactiveSFEOfBC_dummy_le n cfg C κ (hCeval κ) Cset Z z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Intermediate synchronous-barrier `#1212` step (`SteadyAdversaryAdmissible` `#5293`, uncapped
`#10521`): `RuntimeBudget` concrete witness for any eligible adversary `A`. -/
theorem reactiveSFEOfBC_concreteWitness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfBCSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfBCRuntimeSource n ctl) (reactiveSFERuntimeTarget n ctl)
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBC n cfg C) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  reactiveSFECompose_concreteWitness n (isPPT_compSim_reactiveSFESimOfBC n C hR hwS hwI hC hA.2)
    fun κ Cset Z z => (advantage_reactiveSFEOfBC_compSim_le n cfg C κ (hCeval κ) A Cset Z z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; uncapped `#10521`, not ITM UC [Canetti2020]): `RuntimeBudget`
`ConcreteEmulates`. -/
theorem reactiveSFEOfBC_concreteEmulates_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfBCRuntimeSource n ctl) (reactiveSFERuntimeTarget n ctl)
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  fun _ hA => ⟨_, reactiveSFEOfBC_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; uncapped `#10521`, not ITM UC [Canetti2020]): asymptotic `EmulatesOn`. -/
theorem reactiveSFEOfBC_emulatesOn_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBCSource n ctl) (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  (reactiveSFEOfBC_concreteEmulates_of_syncBarrier n C hR hwS hwI hC hCeval
    ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n
        (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded

/-- Intermediate synchronous-barrier `#1212` step (`HasPolyRequestCost` `#10521`): `dummyAdversary`
witness for `reactiveSFEProtocolOfBC` into `Profile.execCut` of `fReactiveSFE`. -/
theorem reactiveSFEOfBC_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfBCRealNetPort n)
      (reactiveSFEOfBCExecCutSource n (reactiveSFEOfBCRealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfBCRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfBC n cfg C) :=
  reactiveSFECompose_execCut_witness_of_runtime n
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFEOfBC_dummy_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval)
    (negligible_authGMWWordErr n
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded)

/-- Intermediate synchronous-barrier `#1212` step (`SteadyAdversaryAdmissible` `#5293`,
`HasPolyRequestCost` `#10521`): eligible-adversary witness into `Profile.execCut`. -/
theorem reactiveSFEOfBC_execCut_witness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfBCExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBCExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfBC n cfg C) A) :=
  reactiveSFECompose_execCut_witness_of_runtime n
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFEOfBC_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA)
    (negligible_authGMWWordErr n
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded)

/-- Intermediate synchronous-barrier `#1212` step (explicit `fMultiBCWord`, `fMultiHComWord`,
pairwise `fHComMulWord`; `HasPolyRequestCost` `#10521`, not ITM UC [Canetti2020]): `EmulatesOn`
into `Profile.execCut` of `fReactiveSFE`. -/
theorem reactiveSFEOfBC_emulatesOn_execCut_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfBCExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfBC_execCut_witness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Uniform closed strict-PPT ideal output law of `fReactiveSFE n cfg F` with
`compSim (reactiveSFESimOfBC n cfg C) A` (no steadiness, no separate `F` computability premise;
`#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfBC_of_cost
    (hA : A.IsPPT (reactiveSFEOfBCRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfBCRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost n C (by polytime) hwS hwI hC hCeval
    (reactiveSFESimOfBC_isPPT n C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

end UnaryBC

end Cslib.Crypto.Protocols.UC

end
