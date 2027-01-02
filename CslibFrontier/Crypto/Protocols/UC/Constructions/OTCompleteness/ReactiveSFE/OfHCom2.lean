/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Compose
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.PolyTime

/-!
# Multi-Round Reactive SFE over Pairwise `(fHCom2Word, fHComMulWord)` Malicious GMW

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) composing `reactiveSFEHybrid` with `authGMWWordProtocolOfHCom2` (slot-`0`
`multiHComWordProtocol` over local pairwise `fHCom2Word` and pairwise `fHComMulWord` tail slots) via
`ReactiveSFE.Compose` to obtain profile-restricted `Computational.EmulatesOn` for fixed `n ≥ 1`
with zero computational hardness assumptions relative to those local ideal subroutines while
retaining monolithic synchronous `finalizeWire`/`abort` barriers and implicit authenticated
broadcast transcripts. Both `reactiveSFEProtocolOfHCom2` and `reactiveSFESimOfHCom2` are computable.

## Model boundary

Intermediate step toward `#1212` (neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`) in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model with zero computational
hardness assumptions relative to the local ideal subroutines; no equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and implicit broadcast (`#1212`).** The `_of_syncBarrier` suffix marks the
  inherited monolithic `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching and implicit
  `mpGMWPairLinIn` relay), `Finset.Nonempty`-gated `AuthGMWNetQ.abort` and `MultiHComNetQ.abort`
  barriers, and implicit non-equivocating authenticated broadcast transcripts
  (`AuthGMWWordState.HybridState.pub` and `MultiHComHybridWordState.pub`). All ideal subroutines
  (`fHCom2Word`, `fHComMulWord`) are local (non-global).
* **Profiles and tight hypotheses (`#5293`, `#10521`).** Sharp pointwise advantage
  (`multiHComErr + ...`) and exact simulation (`Cset = ∅ ∨ Cset = Finset.univ`, hence all `n ≤ 1`)
  hold for all `n : ℕ` (including `n = 0`) at a single `κ`; `negligible_reactiveSFEOfHCom2Err` holds
  for all `n : ℕ` under `PolynomiallyBounded (reactiveSFECap n cfg C)` (negligibility is not claimed
  for super-polynomial circuit families). Protocol `IsPPT`, real-side `ExecCap`, and closed real
  `IsPPT` require only unary-to-binary `cfg.maxRounds` and no steadiness on the adversary
  (`Adversary.IsPPT` and `AdversaryRequestCostBounded`, alongside `[NeZero n]`, environment
  `IsPPT`/`HasPolyRequestCost`, and polynomial-time parameter/circuit hypotheses); closed ideal
  `IsPPT` likewise requires no steadiness on the adversary and no separate `F` computability
  premise. Source profiles restrict general adversaries to `SteadyAdversaryAdmissible`
  (`dummyAdversary` eligible), uncapped targets carry no `ExecCap`, and `Profile.execCut` pairs
  with `HasPolyRequestCost` environments.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `ReactiveSFEOfHCom2NetQ`, `ReactiveSFEOfHCom2NetR`, `reactiveSFEOfHCom2NetPort`,
  `reactiveSFEOfHCom2RealNetPort`, `reactiveSFEProtocolOfHCom2`, `reactiveSFESimOfHCom2`,
  `reactiveSFEOfHCom2Err`, `reactiveSFEOfHCom2Source`, `reactiveSFEOfHCom2RuntimeSource`,
  `reactiveSFEOfHCom2ExecCutSource`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `reactiveSFEOfHCom2Source_eligible_dummy`, `advantage_reactiveSFEOfHCom2_dummy_le`,
  `advantage_reactiveSFEOfHCom2_compSim_le`, `eval_exec_reactiveSFEOfHCom2_eq_of_empty_or_univ`,
  `eval_exec_reactiveSFEOfHCom2_eq_of_le_one`, `negligible_reactiveSFEOfHCom2Err`.
* `reactiveSFEProtocolOfHCom2_isPPT`, `reactiveSFESimOfHCom2_isPPT`,
  `isPPT_compSim_reactiveSFESimOfHCom2`, `reactiveSFEOfHCom2_dummy_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfHCom2_concreteWitness_of_syncBarrier`,
  `reactiveSFEOfHCom2_concreteEmulates_of_syncBarrier`,
  `reactiveSFEOfHCom2_emulatesOn_of_syncBarrier`,
  `reactiveSFEOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `reactiveSFEOfHCom2_execCut_witness_of_syncBarrier`,
  `reactiveSFEOfHCom2_emulatesOn_execCut_of_syncBarrier`,
  `execCap_reactiveSFEProtocolOfHCom2_of_cost`, `isPPT_real_exec_reactiveSFEOfHCom2_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfHCom2_of_cost`.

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

/-- Raw network query type of `reactiveSFEProtocolOfHCom2`. -/
abbrev ReactiveSFEOfHCom2NetQ (n : ℕ) : Type := ReactiveSFEComposeNetQ n (AuthGMWOfHCom2CompNetQ n)

/-- Raw network reply type of `reactiveSFEProtocolOfHCom2`. -/
abbrev ReactiveSFEOfHCom2NetR (n : ℕ) : Type := ReactiveSFEComposeNetR (AuthGMWOfHCom2CompNetR n)

/-- Raw network word port of `reactiveSFEProtocolOfHCom2`. -/
noncomputable abbrev reactiveSFEOfHCom2NetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) :=
  reactiveSFEComposeNetPort n (authGMWOfHCom2CompNetPort n)

/-- Routed real-world network word port of `reactiveSFEProtocolOfHCom2`. -/
noncomputable abbrev reactiveSFEOfHCom2RealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2NetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2NetR n)) :=
  reactiveSFEComposeRealNetPort n (authGMWOfHCom2CompNetPort n)

/-- Uncapped asymptotic source profile of `reactiveSFEProtocolOfHCom2` (`#5293`). -/
noncomputable abbrev reactiveSFEOfHCom2Source (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeSteadySource n (authGMWOfHCom2CompNetPort n) ctl

/-- `RuntimeBudget`-indexed source profile of `reactiveSFEProtocolOfHCom2` (`#5293`, `#10521`). -/
noncomputable abbrev reactiveSFEOfHCom2RuntimeSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeRuntimeSource n (authGMWOfHCom2CompNetPort n) ctl

/-- Execution-cut source profile of `reactiveSFEProtocolOfHCom2` (`HasPolyRequestCost`,
`#10521`). -/
noncomputable abbrev reactiveSFEOfHCom2ExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeExecCutSource n (authGMWOfHCom2CompNetPort n) ctl

/-- Computable multi-round reactive `n`-party SFE protocol over local pairwise `(fHCom2Word,
fHComMulWord)` (inherits synchronous barriers and implicit broadcast transcripts; `#1212`). -/
@[expose] def reactiveSFEProtocolOfHCom2 (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) :=
  compose (reactiveSFEHybrid n cfg C) (authGMWWordProtocolOfHCom2 n (reactiveSFECap n cfg C))

/-- Computable straight-line dummy-adversary simulator for `reactiveSFEProtocolOfHCom2` against
`fReactiveSFE` (`#1212`). -/
@[expose] def reactiveSFESimOfHCom2 (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2NetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2NetR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C) (hybridSim (authGMWSimWordOfHCom2 n (reactiveSFECap n cfg C)))

/-- Corruption-set-independent statistical error bound for `reactiveSFEProtocolOfHCom2` against
`fReactiveSFE` (all `n : ℕ`). -/
@[expose] noncomputable def reactiveSFEOfHCom2Err (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) : ℝ≥0 :=
  ((n * authGMWMultiCap n (reactiveSFECap n cfg C) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
    authGMWWordErr n (reactiveSFECap n cfg C) κ

/-- `dummyAdversary` is eligible in `reactiveSFEOfHCom2Source` (and
`reactiveSFEOfHCom2ExecCutSource`). -/
theorem reactiveSFEOfHCom2Source_eligible_dummy (n : ℕ) [NeZero n] :
    (reactiveSFEOfHCom2Source n (reactiveSFEOfHCom2RealNetPort n)).Eligible
      (reactiveSFEOfHCom2RealNetPort n) (dummyAdversary n _ _) :=
  reactiveSFEComposeSteadySource_eligible_dummy n (authGMWOfHCom2CompNetPort n)

/-- Sharp pointwise dummy-adversary advantage bound for `reactiveSFEProtocolOfHCom2` at a single
`κ` (all `n : ℕ`; vanishes at `Cset = ∅`, `Cset = Finset.univ`, and all `n ≤ 1`; `#1212`). -/
theorem advantage_reactiveSFEOfHCom2_dummy_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfHCom2NetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfHCom2NetR n))) (z : List Bool) :
    advantage (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfHCom2 n cfg C) Cset Z κ z ≤
      multiHComErr n (authGMWMultiCap n (reactiveSFECap n cfg C)) Cset κ +
        (reactiveSFECap n cfg C κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [reactiveSFEProtocolOfHCom2, reactiveSFESimOfHCom2,
    advantage_reactiveSFECompose_dummy_eq n cfg C _ _ κ hCeval, advantage_compSim_dummy]
  exact (advantage_triangle (authGMWWordProtocolOfHCom2 n (reactiveSFECap n cfg C))
      (authGMWWordProtocol n (reactiveSFECap n cfg C))
      (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol (dummyAdversary n _ _)
      (authGMWWordSimOfHCom2 n (reactiveSFECap n cfg C))
      (authGMWSimWordOfHCom2 n (reactiveSFECap n cfg C)) Cset _ κ z).trans
    (add_le_add (advantage_authGMWWordOfHCom2_slot0_le n _ Cset _ κ z)
      (advantage_authGMWWord_compSim_le n _ _ Cset _ κ z))

/-- Sharp pointwise general-adversary advantage bound for `reactiveSFEProtocolOfHCom2` at a single
`κ` (all `n : ℕ`; vanishes at `Cset = ∅`, `Cset = Finset.univ`, and all `n ≤ 1`; `#1212`). -/
theorem advantage_reactiveSFEOfHCom2_compSim_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfHCom2 n cfg C) A) Cset Z κ z ≤
      multiHComErr n (authGMWMultiCap n (reactiveSFECap n cfg C)) Cset κ +
        (reactiveSFECap n cfg C κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim ..).trans_le (advantage_reactiveSFEOfHCom2_dummy_le n cfg C κ hCeval Cset _ z)

/-- Exact zero-error `ProbComp.eval` simulation for `reactiveSFEProtocolOfHCom2` whenever
`Cset = ∅` or `Cset = Finset.univ` (all `n : ℕ`, arbitrary adversary and environment). -/
theorem eval_exec_reactiveSFEOfHCom2_eq_of_empty_or_univ (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfHCom2 n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfHCom2 n cfg C) A) Cset Z κ z).eval := by
  have hle := advantage_reactiveSFEOfHCom2_compSim_le n cfg C κ hCeval A Cset Z z
  rcases hCset with rfl | rfl
  · simp only [multiHComErr_empty, Finset.card_empty, zero_mul, Nat.cast_zero, mul_zero,
      add_zero] at hle
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)
  · simp only [multiHComErr_univ, Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_zero,
      zero_mul, Nat.cast_zero, add_zero] at hle
    exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)

/-- Exact zero-error `ProbComp.eval` simulation for `reactiveSFEProtocolOfHCom2` for every `n ≤ 1`
and every `Cset`, adversary, environment, and auxiliary word. -/
theorem eval_exec_reactiveSFEOfHCom2_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfHCom2 n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfHCom2 n cfg C) A) Cset Z κ z).eval :=
  eval_exec_reactiveSFEOfHCom2_eq_of_empty_or_univ n cfg C κ hCeval A
    (corruptSet_empty_or_univ_of_le_one hn Cset) Z z

/-- `reactiveSFEOfHCom2Err n cfg C` is negligible for every `n : ℕ` (including `n = 0`) whenever
`reactiveSFECap n cfg C` is `PolynomiallyBounded`. -/
theorem negligible_reactiveSFEOfHCom2Err (n : ℕ) {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) :
    Negligible (reactiveSFEOfHCom2Err n cfg C) :=
  (negligible_authGMWOfHCom2_err n hcap).add (negligible_authGMWWordErr n hcap)

section BinaryHCom2

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFEProtocolOfHCom2` is uniform strict PPT (requires only binary `cfg.maxRounds`). -/
theorem reactiveSFEProtocolOfHCom2_isPPT :
    (reactiveSFEProtocolOfHCom2 n cfg C).IsPPT
      (reactiveSFEPartyPort n) (reactiveSFEOfHCom2NetPort n) :=
  reactiveSFEHybrid_isPPT_compose n C hR hwS hwI hC
    (authGMWWordProtocolOfHCom2_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfHCom2` (no steadiness, binary
`cfg.maxRounds`; `#10521`). -/
theorem execCap_reactiveSFEProtocolOfHCom2_of_cost
    (hA : A.IsPPT (reactiveSFEOfHCom2RealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2RealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEOfHCom2NetPort n) ctl
      (reactiveSFEProtocolOfHCom2 n cfg C) A Cset Z :=
  execCap_reactiveSFECompose_of_cost n C hR hwS hwI hC
    (authGMWWordProtocolOfHCom2_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))
    hA hcostA Cset hZ

/-- Uniform closed strict-PPT real output law of `reactiveSFEProtocolOfHCom2` (no steadiness,
binary `cfg.maxRounds`; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfHCom2_of_cost
    (hA : A.IsPPT (reactiveSFEOfHCom2RealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2RealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfHCom2 n cfg C) A Cset Z κ z) :=
  isPPT_real_exec_reactiveSFECompose_of_cost n C hR hwS hwI hC
    (authGMWWordProtocolOfHCom2_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n hR hwS hwI hC))
    hA hcostA Cset hZ hcostZ

end BinaryHCom2

section UnaryHCom2

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveSFEOfHCom2NetQ n) (ReactiveSFEOfHCom2NetR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFESimOfHCom2` is uniform strict PPT. -/
theorem reactiveSFESimOfHCom2_isPPT :
    (reactiveSFESimOfHCom2 n cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfHCom2RealNetPort n) :=
  reactiveSFEComposeSim_isPPT n C hR hwS hwI hC
    (authGMWSimWordOfHCom2_isPPT n
      (computableInPolyTime_reactiveSFECap_binary n (by polytime) hwS hwI hC))

/-- Every `SteadyAdversaryAdmissible` adversary composes with `reactiveSFESimOfHCom2` to a
strict-PPT simulator over `reactiveSFEIdealNetPort n`. -/
theorem isPPT_compSim_reactiveSFESimOfHCom2
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfHCom2RealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfHCom2 n cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfHCom2_isPPT n C hR hwS hwI hC)

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; uncapped `#10521`): `RuntimeBudget` dummy-adversary concrete witness. -/
theorem reactiveSFEOfHCom2_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness
      (reactiveSFEOfHCom2RuntimeSource n (reactiveSFEOfHCom2RealNetPort n))
      (reactiveSFERuntimeTarget n (reactiveSFEOfHCom2RealNetPort n))
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfHCom2 n cfg C) (fun _ b => b)
      (fun κ _ => reactiveSFEOfHCom2Err n cfg C κ) :=
  reactiveSFECompose_concreteWitness n (reactiveSFESimOfHCom2_isPPT n C hR hwS hwI hC)
    fun κ Cset Z z => (advantage_reactiveSFEOfHCom2_dummy_le n cfg C κ (hCeval κ) Cset Z z).trans
      (add_le_add (multiHComErr_le_global n _ Cset κ) (corruptErr_le_authGMWWordErr _ Cset κ))

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, uncapped `#10521`): `RuntimeBudget` concrete witness for any eligible adversary `A`. -/
theorem reactiveSFEOfHCom2_concreteWitness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfHCom2Source n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveSFEOfHCom2RuntimeSource n ctl) (reactiveSFERuntimeTarget n ctl)
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfHCom2 n cfg C) A) (fun _ b => b)
      (fun κ _ => reactiveSFEOfHCom2Err n cfg C κ) :=
  reactiveSFECompose_concreteWitness n (isPPT_compSim_reactiveSFESimOfHCom2 n C hR hwS hwI hC hA.2)
    fun κ Cset Z z => (advantage_reactiveSFEOfHCom2_compSim_le n cfg C κ (hCeval κ) A Cset Z
      z).trans (add_le_add (multiHComErr_le_global n _ Cset κ)
        (corruptErr_le_authGMWWordErr _ Cset κ))

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; uncapped `#10521`, not ITM UC [Canetti2020]): `RuntimeBudget` `ConcreteEmulates`. -/
theorem reactiveSFEOfHCom2_concreteEmulates_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveSFEOfHCom2RuntimeSource n ctl) (reactiveSFERuntimeTarget n ctl)
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol (fun _ b => b)
      (fun κ _ => reactiveSFEOfHCom2Err n cfg C κ) :=
  fun _ hA => ⟨_, reactiveSFEOfHCom2_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; uncapped `#10521`, not ITM UC [Canetti2020]): asymptotic `EmulatesOn`. -/
theorem reactiveSFEOfHCom2_emulatesOn_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfHCom2Source n ctl) (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  (reactiveSFEOfHCom2_concreteEmulates_of_syncBarrier n C hR hwS hwI hC hCeval
    ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_reactiveSFEOfHCom2Err n C
        (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`HasPolyRequestCost`
`#10521`): `dummyAdversary` witness into `Profile.execCut` of `fReactiveSFE`. -/
theorem reactiveSFEOfHCom2_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfHCom2RealNetPort n)
      (reactiveSFEOfHCom2ExecCutSource n (reactiveSFEOfHCom2RealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfHCom2RealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfHCom2 n cfg C) :=
  reactiveSFECompose_execCut_witness_of_runtime n
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFEOfHCom2_dummy_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval)
    (negligible_reactiveSFEOfHCom2Err n C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (`SteadyAdversaryAdmissible`
`#5293`, `HasPolyRequestCost` `#10521`): eligible-adversary witness into `Profile.execCut`. -/
theorem reactiveSFEOfHCom2_execCut_witness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFEOfHCom2ExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfHCom2ExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfHCom2 n cfg C) A) :=
  reactiveSFECompose_execCut_witness_of_runtime n
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded
    (reactiveSFEOfHCom2_concreteWitness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA)
    (negligible_reactiveSFEOfHCom2Err n C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded)

/-- Intermediate synchronous-barrier / implicit-broadcast `#1212` step (pairwise `fHCom2Word`,
`fHComMulWord`; `HasPolyRequestCost` `#10521`, not ITM UC [Canetti2020]): `EmulatesOn` into
`Profile.execCut` of `fReactiveSFE`. -/
theorem reactiveSFEOfHCom2_emulatesOn_execCut_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfHCom2ExecCutSource n ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfHCom2 n cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfHCom2_execCut_witness_of_syncBarrier n C hR hwS hwI hC hCeval ctl hA⟩

/-- Uniform closed strict-PPT ideal output law of `fReactiveSFE n cfg F` with
`compSim (reactiveSFESimOfHCom2 n cfg C) A` (no steadiness, no separate `F` computability premise;
`#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfHCom2_of_cost
    (hA : A.IsPPT (reactiveSFEOfHCom2RealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEOfHCom2RealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfHCom2 n cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost n C (by polytime) hwS hwI hC hCeval
    (reactiveSFESimOfHCom2_isPPT n C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

end UnaryHCom2

end Cslib.Crypto.Protocols.UC

end
