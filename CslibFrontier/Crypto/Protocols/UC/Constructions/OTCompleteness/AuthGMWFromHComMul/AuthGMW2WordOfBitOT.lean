/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordRealize

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-party authenticated GMW over bit oblivious transfer alone

Intermediate step toward `#1212`. The word-state two-party authenticated-GMW hybrid
`authGMW2HybridWord cap` calls the committed-multiplication functionality
`fHComMulWord (authGMW2MulCap cap)`. This module replaces that call by
`hComMulWordProtocolOfBitOT (authGMW2MulCap cap)`, whose sole ideal subroutine is 1-out-of-2 bit OT
`fot Bool` (including the party-swapped `(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT inside
`hCom2BitOTWordProtocol`; no OT reversal), and proves that the composite
`authGMW2WordProtocolOfBitOT cap` emulates `fAuthGMWWord 2 cap` and `fAuthGMW 2 cap`.

The straight-line simulator `authGMW2WordSimOfBitOT cap` lifts
`hComMulWordSimOfBitOT (authGMW2MulCap cap)` past the outer network via `hybridSim` and composes it
on top of `authGMW2SimWord cap`. Because `hComMulWordSimOfBitOT` is `SteadyAdversaryAdmissible`,
`SteadyAdversaryAdmissible.hybridSim` and `isPPT_compSim_authGMW2SimWord` yield its strict-PPT
certificate directly. The protocol's strict-PPT certificate comes from
`authGMW2HybridWord_isPPT_compose` and `hComMulWordProtocolOfBitOT_isPPT`.

## Call budgets

When `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C` (i.e., `C ∈ {∅, {0}, {0, 1}}`), the inner string-OT
session is simulated exactly and no call bound is needed. When `C = {1}`, transferring through
`eval_exec_compose_authGMW2HybridWord_eq` and absorbing `authGMW2Hybrid cap` (call budget `4` by
`authGMW2Hybrid_polyBounded`) maps `q` combined environment-and-adversary calls to
`ucAbsorbBound q 4` calls entering `hComMulWordProtocolOfBitOT`. Because `Environment.IsPPT` does
not bound that count in an untruncated execution (`#10521`), `C = {1}` carries an explicit
polynomial call-bound condition.

## Model boundary

Every result is an intermediate step toward `#1212`, not a registered textbook endpoint and not
unrestricted `Computational.Realizes`. The model is this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and `PPT.lean`), with no computational
hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barrier.** `authGMW2HybridWord` keeps a monolithic `AGMWNetQ.finalizeWire`
  activation that reads both honest parties' uncommunicated wire-command lists, skips the check for
  corrupted parties, and marks the honest ready logs in one step; its `AGMWNetQ.abort` command is
  gated on the corruption set being nonempty. Replacing `fHComMulWord` below that hybrid does not
  remove the barrier. Emulation and witness theorems that inherit it carry the suffix
  `_of_syncBarrier`.
* **Hybrid functionalities.** The only remaining ideal subroutine is `fot Bool` (across nested
  dynamic-SID sessions, plus `(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT). Authenticated
  channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modelled inline, and
  the challenge deliveries of the committed-AND and committed-multiplication layers accept
  adversary-supplied bit lists (`#1212`).
* **Adversaries.** `authGMW2OfBitOTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (`#5293`); `dummyAdversary` satisfies the restriction
  unconditionally. The pointwise bounds hold for arbitrary, possibly unbounded, adversaries and
  environments.
* **Environments.** Unrestricted beyond strict PPT for every corruption set except `{1}`, where the
  interaction `absorbAdversary C A Z` must make polynomially many calls (`#10521`).
* **Uncapped target.** `authGMW2Target` is `Computational.Profile.all`, without a
  `Computational.ExecCap` bound (`#10521`).
* **Error and capacity.** Because `authGMW2MulCap cap κ = 6 * cap κ + 1 ≥ 1`, the bound remains
  strictly positive even at `cap = fun _ => 0`. The strict-PPT and emulation theorems require `cap`
  to be computable in polynomial time from unary `κ` to unary `cap κ`, inherited from
  `hCom2BitOTWordProtocol_isPPT`. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocolOfBitOT`: the composed bit-OT-hybrid protocol.
* `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTRealNetPort`: its unrouted and routed network ports.
* `Cslib.Crypto.Protocols.UC.authGMW2WordSimOfBitOT`: the composed straight-line simulator.
* `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTErr`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTOTErr`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTTotalErr`: call-independent, call-indexed string-OT,
  and combined statistical errors.
* `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTCallSource`,
  `Cslib.Crypto.Protocols.UC.authGMW2CallTarget`: asymptotic and call-indexed profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.authGMW2WordSimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMW2WordSimOfBitOT`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfBitOT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff`: pointwise
  distinguishing advantage bounds.
* `Cslib.Crypto.Protocols.UC.negligible_authGMW2OfBitOTTotalErr`: negligibility of the combined
  error for polynomially bounded capacity and call schedules.
* `Cslib.Crypto.Protocols.UC.authGMW2OfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOTWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOT_emulatesOn_fAuthGMWWord_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfBitOT_emulatesOn_of_syncBarrier`: concrete and asymptotic
  emulation for all four static corruption sets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and error bounds -/

/-- Network queries of `authGMW2WordProtocolOfBitOT`: outer scheduling commands beside the routed
network queries of `hComMulWordProtocolOfBitOT`. -/
abbrev AuthGMW2OfBitOTNetQ : Type := AGMWNetQ ⊕ HComMulOfBitOTRealQ

/-- Network replies of `authGMW2WordProtocolOfBitOT`. -/
abbrev AuthGMW2OfBitOTNetR : Type := AGMWNetR ⊕ HComMulOfBitOTRealR

/-- Unrouted network port of `authGMW2WordProtocolOfBitOT`. -/
abbrev authGMW2OfBitOTCompNetPort :
    WordPort AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR :=
  WordPort.sum agmwNetPort hComMulOfBitOTRealNetPort

/-- Statically routed real-world network port of `authGMW2WordProtocolOfBitOT`. -/
abbrev authGMW2OfBitOTRealNetPort :
    WordPort (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR) :=
  WordPort.sum (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort

/-- Two-party authenticated-GMW word-state protocol over ideal `fot Bool` alone (including
`(fot Bool).embedPair 1 0 _`): `authGMW2HybridWord cap` with its `fHComMulWord` calls answered by
`hComMulWordProtocolOfBitOT`. -/
@[expose] def authGMW2WordProtocolOfBitOT (cap : ℕ → ℕ) :
    Protocol 2 (AuthGMWInput 2) AuthGMWOutput AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR :=
  compose (authGMW2HybridWord cap) (hComMulWordProtocolOfBitOT (authGMW2MulCap cap))

/-- Straight-line dummy-adversary simulator for `authGMW2WordProtocolOfBitOT cap`: the bit-OT
multiplication simulator, lifted past the outer network, runs on top of `authGMW2SimWord cap`. -/
@[expose] def authGMW2WordSimOfBitOT (cap : ℕ → ℕ) :
    Adversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)
      (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) :=
  compSim (authGMW2SimWord cap) (hybridSim (hComMulWordSimOfBitOT (authGMW2MulCap cap)))

/-- Call-independent statistical error of `authGMW2WordProtocolOfBitOT cap`. -/
@[expose] def authGMW2OfBitOTErr (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  hComMulOfBitOTErr (authGMW2MulCap cap) κ

/-- Call-indexed string-OT statistical error of `authGMW2WordProtocolOfBitOT` when `q` calls enter
the composition, after absorbing `authGMW2Hybrid` (budget `4`). -/
@[expose] def authGMW2OfBitOTOTErr (κ q : ℕ) : ℝ≥0 :=
  hComMulBitOTOTErr κ (ucAbsorbBound q 4)

/-- Total statistical error of `authGMW2WordProtocolOfBitOT cap` when `q` calls enter the
composition. -/
@[expose] def authGMW2OfBitOTTotalErr (cap : ℕ → ℕ) (κ q : ℕ) : ℝ≥0 :=
  authGMW2OfBitOTErr cap κ + authGMW2OfBitOTOTErr κ q

/-! ### Source and target profiles -/

/-- Real-world profile for `authGMW2WordProtocolOfBitOT cap` over control port `control`:
adversaries are `SteadyAdversaryAdmissible` (`#5293`), and environments are unrestricted beyond
strict PPT except at `C = {1}`, where `absorbAdversary C A Z` must make polynomially many calls
(`#10521`). -/
@[expose] def authGMW2OfBitOTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R where
  network := authGMW2OfBitOTRealNetPort
  adversary A := SteadyAdversaryAdmissible authGMW2OfBitOTRealNetPort control A
  tester A C Z := ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
    ∃ pZ, (absorbAdversary C A Z).PolyBounded pZ

/-- `authGMW2OfBitOTSource control` indexed by the number of calls made by the environment and
adversary together at `C = {1}`. -/
@[expose] def authGMW2OfBitOTCallSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R ℕ where
  adversary := (authGMW2OfBitOTSource control).Eligible control
  tester κ q A C Z draw := ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q

/-- `authGMW2Target Q R` over control port `control`, with a trivial call index. -/
@[expose] def authGMW2CallTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (AuthGMWInput 2) AuthGMWOutput
      (AuthGMWBackQ 2) (AuthGMWBackR 2) Q R ℕ where
  adversary := (authGMW2Target Q R).Eligible control
  tester _ _ _ _ _ _ := True

/-- `dummyAdversary` is eligible for `authGMW2OfBitOTSource` at the routed real-network port. -/
theorem authGMW2OfBitOTSource_eligible_dummy :
    (authGMW2OfBitOTSource authGMW2OfBitOTRealNetPort).Eligible authGMW2OfBitOTRealNetPort
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 authGMW2OfBitOTRealNetPort,
    steadyAdversaryAdmissible_dummy 2 authGMW2OfBitOTRealNetPort⟩

/-! ### Strict-PPT certificates -/

private theorem computable_authGMW2MulCap_unary {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (authGMW2MulCap cap) encUnary encUnary := by
  change ComputableInPolyTime (fun κ => 6 * cap κ + 1) encUnary encUnary
  realize_ppt

/-- `authGMW2WordProtocolOfBitOT cap` is uniform strict PPT over `(authGMWPartyPort 2,
authGMW2OfBitOTCompNetPort)` whenever `cap` is computable in polynomial time from unary `κ` to
unary `cap κ`. -/
theorem authGMW2WordProtocolOfBitOT_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMW2WordProtocolOfBitOT cap).IsPPT (authGMWPartyPort 2) authGMW2OfBitOTCompNetPort :=
  authGMW2HybridWord_isPPT_compose (ComputableInPolyTime.unary_to_binary.comp hcap)
    (hComMulWordProtocolOfBitOT_isPPT (computable_authGMW2MulCap_unary hcap))

/-- `authGMW2WordSimOfBitOT cap` is uniform strict PPT over `(authGMWIdealNetPort 2,
authGMW2OfBitOTRealNetPort)` whenever `cap` is computable in polynomial time from unary `κ` to
unary `cap κ`. -/
theorem authGMW2WordSimOfBitOT_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMW2WordSimOfBitOT cap).IsPPT (authGMWIdealNetPort 2) authGMW2OfBitOTRealNetPort :=
  isPPT_compSim_authGMW2SimWord (ComputableInPolyTime.unary_to_binary.comp hcap)
    ((steadyAdversaryAdmissible_hComMulWordSimOfBitOT
      (computable_authGMW2MulCap_unary hcap)).hybridSim (authGMWPartyPort 2) agmwNetPort)

/-- Every `SteadyAdversaryAdmissible` adversary attacking `authGMW2OfBitOTRealNetPort` compiles via
`authGMW2WordSimOfBitOT cap` to a uniform strict-PPT adversary against `authGMWIdealNetPort 2`. -/
theorem isPPT_compSim_authGMW2WordSimOfBitOT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : SteadyAdversaryAdmissible authGMW2OfBitOTRealNetPort control A) :
    (compSim (authGMW2WordSimOfBitOT cap) A).IsPPT (authGMWIdealNetPort 2) control :=
  hA.isPPT_compSim (authGMW2WordSimOfBitOT_isPPT hcap)

/-! ### Pointwise statistical simulation bounds -/

private theorem advantage_authGMW2WordProtocolOfBitOT_dummy_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT cap) C Z κ z =
      advantage (hComMulWordProtocolOfBitOT (authGMW2MulCap cap))
        (fHComMulWord (authGMW2MulCap cap)).toProtocol (dummyAdversary 2 _ _)
        (hComMulWordSimOfBitOT (authGMW2MulCap cap)) C
        (absorbHybrid C (authGMW2Hybrid cap) Z) κ z := by
  have hreal : (exec (authGMW2WordProtocolOfBitOT cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (hComMulWordProtocolOfBitOT (authGMW2MulCap cap)) (dummyAdversary 2 _ _) C
        (absorbHybrid C (authGMW2Hybrid cap) Z) κ z).eval := by
    rw [authGMW2WordProtocolOfBitOT, eval_exec_compose_authGMW2HybridWord_eq, exec_compose_dummy]
  have hideal : (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfBitOT cap) C Z κ z).eval =
      (exec (fHComMulWord (authGMW2MulCap cap)).toProtocol
        (hComMulWordSimOfBitOT (authGMW2MulCap cap)) C
        (absorbHybrid C (authGMW2Hybrid cap) Z) κ z).eval := by
    rw [authGMW2WordSimOfBitOT, exec_compSim, ← eval_exec_authGMW2Word_dummy_eq,
      ← exec_eq_exec_dummy]
    change (exec (compose (authGMW2HybridWord cap) (fHComMulWord (authGMW2MulCap cap)).toProtocol)
      _ C Z κ z).eval = _
    rw [eval_exec_compose_authGMW2HybridWord_eq]
    exact eval_exec_compose_hybridSim _ _ _ C Z κ z
  rw [advantage, advantage, hreal, hideal]

/-- Pointwise distinguishing advantage at most `authGMW2OfBitOTTotalErr cap κ q` between
`authGMW2WordProtocolOfBitOT cap` with `dummyAdversary` and `fAuthGMWWord 2 cap` with
`authGMW2WordSimOfBitOT cap`, for every environment making at most `q` calls. -/
theorem advantage_authGMW2WordProtocolOfBitOT_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)) (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT cap) C Z κ z ≤
      authGMW2OfBitOTTotalErr cap κ q := by
  rw [advantage_authGMW2WordProtocolOfBitOT_dummy_eq]
  have hq' : OracleComp.IsQueryBounded (absorbHybrid C (authGMW2Hybrid cap) Z κ z)
      (ucAbsorbBound q 4) := by
    have h := absorbHybrid_polyBounded C (authGMW2Hybrid_polyBounded cap)
      (Z := fun _ _ => Z κ z) (pZ := Polynomial.C q) (fun _ _ => by rwa [Polynomial.eval_C]) κ z
    rwa [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_ofNat] at h
  exact advantage_hComMulWordProtocolOfBitOT_dummy_le (authGMW2MulCap cap) C _ κ _ z hq'

/-- Pointwise distinguishing advantage at most `authGMW2OfBitOTTotalErr cap κ q` for an arbitrary,
possibly unbounded, adversary `A` and environment that together make at most `q` calls. -/
theorem advantage_authGMW2WordProtocolOfBitOT_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z ≤ authGMW2OfBitOTTotalErr cap κ q := by
  rw [advantage_compSim]
  exact advantage_authGMW2WordProtocolOfBitOT_dummy_le cap C _ κ q z hq

/-- Unless `C = {1}`, the pointwise bound drops the string-OT term and requires no call bound. -/
theorem advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z ≤ authGMW2OfBitOTErr cap κ := by
  rw [advantage_compSim, advantage_authGMW2WordProtocolOfBitOT_dummy_eq, ← advantage_compSim_dummy]
  exact advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact (authGMW2MulCap cap)
    (dummyAdversary 2 _ _) hC _ κ z

/-- When both parties are honest or both are corrupted (`C = ∅` or `C = {0, 1}`), only the
committed-AND soundness term `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` remains, without a call
bound. -/
theorem advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z ≤
      (mulExtCap (authGMW2MulCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage_compSim, advantage_authGMW2WordProtocolOfBitOT_dummy_eq, ← advantage_compSim_dummy]
  exact advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff (authGMW2MulCap cap)
    (dummyAdversary 2 _ _) hC _ κ z

/-! ### Concrete and asymptotic emulation -/

/-- `authGMW2OfBitOTTotalErr` is negligible for polynomially bounded capacity and call schedules. -/
theorem negligible_authGMW2OfBitOTTotalErr {cap q : ℕ → ℕ} (hcapPoly : PolynomiallyBounded cap)
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => authGMW2OfBitOTTotalErr cap κ (q κ)) :=
  negligible_hComMulOfBitOTTotalErr (authGMW2MulCap_polynomiallyBounded hcapPoly)
    (by unfold ucAbsorbBound; fun_prop)

/-- Intermediate step toward `#1212` under the module's model boundary (synchronous barrier, ideal
`fot Bool` alone with inline authenticated channels, `SteadyAdversaryAdmissible` adversaries, call
bound at `C = {1}`, uncapped target; not ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteWitness` pairing any eligible adversary `A` with
`compSim (authGMW2WordSimOfBitOT cap) A`. -/
theorem authGMW2OfBitOT_concreteWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2OfBitOTSource control).Eligible control A) :
    Computational.ConcreteWitness (authGMW2OfBitOTCallSource control) (authGMW2CallTarget control)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfBitOT cap) A) (fun _ q => q)
      (authGMW2OfBitOTTotalErr cap) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfBitOT hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact cap A hC Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_authGMW2WordProtocolOfBitOT_compSim_le cap A C Z κ q z (hq z hz)

/-- Intermediate step toward `#1212` under the module's model boundary (synchronous barrier, ideal
`fot Bool` alone with inline authenticated channels, `SteadyAdversaryAdmissible` adversaries, call
bound at `C = {1}`, uncapped target; not ITM UC [Canetti2020]): `authGMW2WordProtocolOfBitOT cap`
concretely emulates `fAuthGMWWord 2 cap` with error `authGMW2OfBitOTTotalErr cap κ q`. -/
theorem authGMW2OfBitOT_concreteEmulates_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (authGMW2OfBitOTCallSource control) (authGMW2CallTarget control)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol (fun _ q => q)
      (authGMW2OfBitOTTotalErr cap) :=
  fun _ hA => ⟨_, authGMW2OfBitOT_concreteWitness_of_syncBarrier hcap control hA⟩

/-- Intermediate step toward `#1212` under the module's model boundary (synchronous barrier, ideal
`fot Bool` alone with inline authenticated channels, `SteadyAdversaryAdmissible` adversaries,
polynomial call bound at `C = {1}`, uncapped target; not ITM UC [Canetti2020]): asymptotic
strict-PPT witness pairing any eligible adversary `A` with
`compSim (authGMW2WordSimOfBitOT cap) A` for every static corruption set. -/
theorem authGMW2OfBitOTWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2OfBitOTSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control (authGMW2OfBitOTSource control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2WordSimOfBitOT cap) A) := by
  have w := authGMW2OfBitOT_concreteWitness_of_syncBarrier hcap control hA
  have hcapPoly : PolynomiallyBounded cap := hcap.polynomiallyBounded
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_authGMW2OfBitOTTotalErr hcapPoly (.const 0)) fun κ =>
      w.bound κ 0 C Z draw (.inl hC)
  · exact negligible_of_le (negligible_authGMW2OfBitOTTotalErr hcapPoly (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) C Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate step toward `#1212` under the module's model boundary (synchronous barrier, ideal
`fot Bool` alone with inline authenticated channels, polynomial call bound at `C = {1}`, uncapped
target; not ITM UC [Canetti2020]): against `dummyAdversary`, `authGMW2WordSimOfBitOT cap` itself is
an asymptotic strict-PPT witness for every static corruption set. -/
theorem authGMW2OfBitOTDummyWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfBitOTRealNetPort
      (authGMW2OfBitOTSource authGMW2OfBitOTRealNetPort) (authGMW2Target _ _)
      (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT cap) :=
  have w := authGMW2OfBitOTWitness_of_syncBarrier hcap authGMW2OfBitOTRealNetPort
    authGMW2OfBitOTSource_eligible_dummy
  ⟨⟨authGMW2WordSimOfBitOT_isPPT hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ =>
    (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate step toward `#1212` under the module's model boundary (synchronous barrier, ideal
`fot Bool` alone with inline authenticated channels, `SteadyAdversaryAdmissible` adversaries,
polynomial call bound at `C = {1}`, uncapped target; not unrestricted `Computational.Realizes` and
not ITM UC [Canetti2020]): `authGMW2WordProtocolOfBitOT cap` emulates `fAuthGMWWord 2 cap` for
every static corruption set. -/
theorem authGMW2OfBitOT_emulatesOn_fAuthGMWWord_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfBitOTSource control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA => ⟨_, authGMW2OfBitOTWitness_of_syncBarrier hcap control hA⟩

/-- Intermediate step toward `#1212` with the same model boundary as
`authGMW2OfBitOT_emulatesOn_fAuthGMWWord_of_syncBarrier` (not ITM UC [Canetti2020]), stated for the
abstract functionality `fAuthGMW 2 cap` through `eval_exec_fAuthGMWWord_eq`. -/
theorem authGMW2OfBitOT_emulatesOn_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfBitOTSource control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfBitOT cap) (fAuthGMW 2 cap).toProtocol :=
  fun A hA =>
    let w := authGMW2OfBitOTWitness_of_syncBarrier hcap control hA
    ⟨compSim (authGMW2WordSimOfBitOT cap) A, w.eligible, w.carry, fun C Z hZ =>
      (w.close C Z hZ).trans
        (Computational.Close.of_eval_eq fun κ z => eval_exec_fAuthGMWWord_eq 2 cap _ C Z κ z)⟩

end Cslib.Crypto.Protocols.UC

end

end
