/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHComAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Compose
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Broadcast-Free Two-Party Multi-Round Reactive Polynomial-Time SFE over Malicious GMW Hybrids

Original library composition (synchronous-barrier intermediate step) composing
`reactiveSFEHybrid 2 cfg C` with all three broadcast-free two-party authenticated-GMW word-state
protocols targeting `fAuthGMWWord 2 (reactiveSFECap 2 cfg C)`:

* **`reactiveSFE2ProtocolOfBitOT`**, over `authGMW2WordProtocolOfBitOT`, whose **only** ideal
  subroutine is local 1-out-of-2 bit OT `fot Bool` (including `(fot Bool).embedPair 1 0 _` for
  `1 → 0` bit OT; no OT reversal, broadcast hybrid, or shared broadcast transcript, unlike
  `ReactiveSFE.OfBitOT` which retains implicit broadcast via `multiHComHybridWord` even at `n = 2`);
* **`reactiveSFE2ProtocolOfHCom2`**, computable over local ideal `fHCom2Word` and `fMulOTWord`;
* **`reactiveSFE2ProtocolOfHComAnd`**, computable over local ideal `fHComAndWord` and `fMulOTWord`,
  with exact zero-error `ProbComp.eval` equality at equal-corruption sets `∅` and `{0, 1}`.

Every theorem targets `fReactiveSFE 2 cfg F` under pointwise `hCeval` (specializing to
`fReactiveSFECircuitFamily 2 cfg C` via `reactiveSFECircuitFamily_eval_eq`);
`exists_reactiveSFE2_emulatesOn_of_syncBarrier` compiles deterministic polynomial-time `F` once via
`exists_reactiveSFECircuitFamily 2` across all four static corruption sets (`∅`, `{0}`, `{1}`,
`{0, 1}`).

## Model boundary

Synchronous-barrier intermediate step (neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`) in this library's fixed `n = 2`, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with zero hardness
assumptions relative to the local ideal subroutines. No equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

* **Synchronous barriers & inline channels.** `_of_syncBarrier` marks stand-ins inherited from
  `authGMW2HybridWord`: monolithic `AGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
  `AGMWNetQ.abort` (no-op at `Cset = ∅`). No `fMultiBCWord`, `fMultiHComWord`, or broadcast
  transcript appears. Point-to-point authenticated channels are inline, and committed-AND /
  committed-multiplication layers accept adversary-supplied challenge bit lists.
* **Tight hypotheses.** Pointwise bounds and `OfHComAnd` exactness hold at a single `κ` for
  arbitrary `C`, `A`, `Z`. Negligibility needs `PolynomiallyBounded` capacity (and `q` for
  `OfBitOT`). `OfHCom2`/`OfHComAnd` protocol `IsPPT`, real `ExecCap`, and closed real `IsPPT` need
  only binary `cfg.maxRounds` (e.g. `2 ^ κ`) and no steadiness (`OfBitOT` inherits unary
  `cfg.maxRounds`). Closed ideal `IsPPT` needs neither steadiness nor a separate computability
  premise on `F`.
* **Profiles & computability.** Source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` (`dummyAdversary` has direct `Profile.execCut` witnesses).
  `Profile.execCut` targets pair with `HasPolyRequestCost` environments (discharging `OfBitOT`'s
  `Cset = {1}` call bound with no call predicate); `reactiveSFECallTarget` is uncapped.
  `ConcreteProfile.ofRuntime` bounds `(Z, draw)` with floor `0`; `Computational.Close` quantifies
  over uniform strict-PPT samplers. `OfHCom2`/`OfHComAnd` protocols/simulators are computable.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert, *All-or-Nothing Disclosure of
  Secrets*][BrassardCrepeauRobert1987]; [R. Canetti, *UC*][Canetti2020];
* [O. Goldreich, *Foundations of Cryptography, Vol. 2*][Goldreich2004]; [O. Goldreich, S. Micali,
  A. Wigderson, *How to Play any Mental Game*][GoldreichMicaliWigderson1987].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### Shared execution-cut runtime-witness builder -/

private theorem reactiveSFE2_execCut_concreteWitness_of_le {NQ NR AdvQ AdvR : Type}
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool} {net : WordPort NQ NR}
    {ctl : WordPort AdvQ AdvR} {π : Protocol 2 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ 2 NQ) (ReactiveSFEComposeNetR NR)}
    {A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ 2 NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    {S' : Adversary 2 AdvQ AdvR (ReactiveSFEIdealQ 2) (ReactiveSFEIdealR 2)}
    (hwOut : PolynomiallyBounded cfg.wOut) (hS' : S'.IsPPT (reactiveSFEIdealNetPort 2) ctl)
    {ε : ℕ → ℝ≥0}
    (hadv : ∀ κ Cset Z z, advantage π (fReactiveSFE 2 cfg F).toProtocol A S' Cset Z κ z ≤ ε κ) :
    ConcreteWitness
      (ConcreteProfile.ofRuntime (reactiveSFEPartyPort 2) ctl
        (reactiveSFEComposeExecCutSource 2 net ctl) (fun _ => 0))
      (ConcreteProfile.ofRuntime (reactiveSFEPartyPort 2) ctl
        (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ctl
          (fReactiveSFE 2 cfg F).toProtocol) (fun _ => 0))
      π (fReactiveSFE 2 cfg F).toProtocol A S' (fun _ b => b) (fun κ _ => ε κ) where
  eligible := ⟨hS', trivial⟩
  carry _ _ Cset _ _ h := ⟨execCap_fReactiveSFE_of_cost 2 cfg F hwOut hS' Cset h.1, h.2⟩
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    hadv κ Cset Z z

/-! ### Endpoint 1: broadcast-free two-party reactive SFE over local ideal bit OT -/

/-- Raw network query type of `reactiveSFE2ProtocolOfBitOT`. -/
abbrev ReactiveSFE2OfBitOTNetQ : Type := ReactiveSFEComposeNetQ 2 AuthGMW2OfBitOTNetQ

/-- Raw network reply type of `reactiveSFE2ProtocolOfBitOT`. -/
abbrev ReactiveSFE2OfBitOTNetR : Type := ReactiveSFEComposeNetR AuthGMW2OfBitOTNetR

/-- Raw network word port of `reactiveSFE2ProtocolOfBitOT`. -/
noncomputable abbrev reactiveSFE2OfBitOTNetPort :=
  reactiveSFEComposeNetPort 2 authGMW2OfBitOTCompNetPort

/-- Routed real-world network word port of `reactiveSFE2ProtocolOfBitOT`. -/
noncomputable abbrev reactiveSFE2OfBitOTRealNetPort :=
  reactiveSFEComposeRealNetPort 2 authGMW2OfBitOTCompNetPort

/-- Broadcast-free two-party reactive SFE protocol over local ideal `fot Bool` alone (including
`(fot Bool).embedPair 1 0 _`; inherits synchronous `finalizeWire`/`abort` barriers). -/
@[expose] noncomputable def reactiveSFE2ProtocolOfBitOT (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) :
    Protocol 2 ReactiveSFEInput (SFEOutput (List Bool))
      ReactiveSFE2OfBitOTNetQ ReactiveSFE2OfBitOTNetR :=
  compose (reactiveSFEHybrid 2 cfg C) (authGMW2WordProtocolOfBitOT (reactiveSFECap 2 cfg C))

/-- Straight-line dummy-adversary simulator for `reactiveSFE2ProtocolOfBitOT`. -/
@[expose] noncomputable def reactiveSFE2SimOfBitOT (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) :
    Adversary 2 (RoutedNetQ 2 ReactiveSFEInput ReactiveSFE2OfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfBitOTNetR)
      (ReactiveSFEIdealQ 2) (ReactiveSFEIdealR 2) :=
  compSim (reactiveSFESim 2 cfg C) (hybridSim (authGMW2WordSimOfBitOT (reactiveSFECap 2 cfg C)))

/-- External-call-indexed statistical error of `reactiveSFE2ProtocolOfBitOT` (`q` external calls;
private coins uncharged). -/
@[expose] noncomputable def reactiveSFE2OfBitOTErr (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) (κ q : ℕ) : ℝ≥0 :=
  authGMW2OfBitOTTotalErr (reactiveSFECap 2 cfg C) κ
    (ucAbsorbBound q (reactiveSFEHybridBudget 2 cfg C κ))

/-- Execution-cut source profile of `reactiveSFE2ProtocolOfBitOT` (`HasPolyRequestCost`). -/
noncomputable abbrev reactiveSFE2OfBitOTExecCutSource {Q R : Type} (ctl : WordPort Q R) :=
  reactiveSFEComposeExecCutSource 2 authGMW2OfBitOTCompNetPort ctl

/-- External-call-indexed concrete source profile of `reactiveSFE2ProtocolOfBitOT` (`Cset ≠ {1}`
or `q` external calls on `(draw κ).eval.support`, private coins uncharged). -/
@[expose] noncomputable def reactiveSFE2OfBitOTCallSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    ConcreteProfile 2 ReactiveSFEInput (SFEOutput (List Bool))
      ReactiveSFE2OfBitOTNetQ ReactiveSFE2OfBitOTNetR AdvQ AdvR ℕ where
  adversary := (reactiveSFE2OfBitOTExecCutSource ctl).Eligible ctl
  tester κ q A Cset Z draw := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `dummyAdversary` is eligible in `reactiveSFE2OfBitOTExecCutSource` and `CallSource`. -/
theorem reactiveSFE2OfBitOTExecCutSource_eligible_dummy :
    (reactiveSFE2OfBitOTExecCutSource reactiveSFE2OfBitOTRealNetPort).Eligible
      reactiveSFE2OfBitOTRealNetPort (dummyAdversary 2 _ _) :=
  reactiveSFEComposeSteadySource_eligible_dummy 2 authGMW2OfBitOTCompNetPort

section BitOT
variable {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily 2 cfg)
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type}

section Pointwise
variable (A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    ReactiveSFE2OfBitOTNetQ ReactiveSFE2OfBitOTNetR AdvQ AdvR)
  (Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)

/-- External-call-indexed pointwise advantage bound for `reactiveSFE2ProtocolOfBitOT` at single
`κ` (private coins uncharged via coin fixing; broadcast-free synchronous-barrier step). -/
theorem advantage_reactiveSFE2OfBitOT_compSim_le (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin 2)) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol A
        (compSim (reactiveSFE2SimOfBitOT cfg C) A) Cset Z κ z ≤
      reactiveSFE2OfBitOTErr cfg C κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le
    (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol
    (dummyAdversary 2 _ _) (reactiveSFE2SimOfBitOT cfg C) Cset (absorbAdversary Cset A Z) hq
  refine hle.trans ?_
  rw [reactiveSFE2ProtocolOfBitOT, reactiveSFE2SimOfBitOT,
    advantage_reactiveSFECompose_dummy_eq 2 cfg C _ _ κ hCeval, advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_dummy_le _ Cset _ κ _ z
    (Machine.isQueryBounded_link (isBounded_routeCorrupt Cset
      (isBounded_hybridWrap (isBounded_reactiveSFEHybrid 2 cfg C κ Cset))) hprog)

/-- Call-free pointwise advantage bound for `reactiveSFE2ProtocolOfBitOT` whenever `Cset ≠ {1}`. -/
theorem advantage_reactiveSFE2OfBitOT_compSim_le_of_exact (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin 2)} (hCset : (0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) (z : List Bool) :
    advantage (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol A
        (compSim (reactiveSFE2SimOfBitOT cfg C) A) Cset Z κ z ≤
      authGMW2OfBitOTErr (reactiveSFECap 2 cfg C) κ := by
  rw [reactiveSFE2ProtocolOfBitOT, reactiveSFE2SimOfBitOT,
    advantage_reactiveSFECompose_compSim_eq 2 cfg C _ _ κ hCeval, ← advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact _ (dummyAdversary 2 _ _) hCset
    _ κ z

/-- Equal-corruption (`∅` or `{0, 1}`) bound for `reactiveSFE2ProtocolOfBitOT` (no call bound). -/
theorem advantage_reactiveSFE2OfBitOT_compSim_le_of_iff (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin 2)} (hCset : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) (z : List Bool) :
    advantage (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol A
        (compSim (reactiveSFE2SimOfBitOT cfg C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (reactiveSFECap 2 cfg C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [reactiveSFE2ProtocolOfBitOT, reactiveSFE2SimOfBitOT,
    advantage_reactiveSFECompose_compSim_eq 2 cfg C _ _ κ hCeval, ← advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff _ (dummyAdversary 2 _ _) hCset _ κ z
end Pointwise

/-- `reactiveSFE2OfBitOTErr cfg C κ (q κ)` is negligible for polynomial capacity and call count. -/
theorem negligible_reactiveSFE2OfBitOTErr {q : ℕ → ℕ}
    (hcap : PolynomiallyBounded (reactiveSFECap 2 cfg C)) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveSFE2OfBitOTErr cfg C κ (q κ)) := by
  have hb := polynomiallyBounded_reactiveSFEHybridBudget 2 C hcap
  refine negligible_authGMW2OfBitOTTotalErr hcap ?_
  unfold ucAbsorbBound
  fun_prop

variable {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    ReactiveSFE2OfBitOTNetQ ReactiveSFE2OfBitOTNetR AdvQ AdvR}
  {Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
include hR hwS hwI hC

/-- `reactiveSFE2ProtocolOfBitOT` is uniform strict PPT. -/
theorem reactiveSFE2ProtocolOfBitOT_isPPT :
    (reactiveSFE2ProtocolOfBitOT cfg C).IsPPT (reactiveSFEPartyPort 2) reactiveSFE2OfBitOTNetPort :=
  reactiveSFEHybrid_isPPT_compose 2 C (by polytime) hwS hwI hC
    (authGMW2WordProtocolOfBitOT_isPPT (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC))

/-- `reactiveSFE2SimOfBitOT` is uniform strict PPT. -/
theorem reactiveSFE2SimOfBitOT_isPPT :
    (reactiveSFE2SimOfBitOT cfg C).IsPPT
      (reactiveSFEIdealNetPort 2) reactiveSFE2OfBitOTRealNetPort :=
  reactiveSFEComposeSim_isPPT 2 C hR hwS hwI hC
    (authGMW2WordSimOfBitOT_isPPT (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC))

/-- Real-side `ExecCap` of `reactiveSFE2ProtocolOfBitOT` (no steadiness needed). -/
theorem execCap_reactiveSFE2ProtocolOfBitOT_of_cost
    (hA : A.IsPPT reactiveSFE2OfBitOTRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    ExecCap (reactiveSFEPartyPort 2) reactiveSFE2OfBitOTNetPort ctl
      (reactiveSFE2ProtocolOfBitOT cfg C) A Cset Z :=
  execCap_reactiveSFECompose_of_cost 2 C (by polytime) hwS hwI hC
    (authGMW2WordProtocolOfBitOT_isPPT (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC))
    hA hcostA Cset hZ

/-- Uniform closed strict-PPT real output law of `reactiveSFE2ProtocolOfBitOT` (no steadiness). -/
theorem isPPT_real_exec_reactiveSFE2OfBitOT_of_cost
    (hA : A.IsPPT reactiveSFE2OfBitOTRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : Z.IsPPT (reactiveSFEPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFE2ProtocolOfBitOT cfg C) A Cset Z κ z) :=
  isPPT_real_exec_reactiveSFECompose_of_cost 2 C (by polytime) hwS hwI hC
    (authGMW2WordProtocolOfBitOT_isPPT (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC))
    hA hcostA Cset hZ hcostZ

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Intermediate broadcast-free synchronous-barrier step (`fot Bool` alone, uncapped
`reactiveSFECallTarget`, not ITM UC [Canetti2020]): call-indexed `ConcreteWitness`. -/
theorem reactiveSFE2OfBitOT_concreteWitness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFE2OfBitOTExecCutSource ctl).Eligible ctl A) :
    ConcreteWitness (reactiveSFE2OfBitOTCallSource ctl) (reactiveSFECallTarget 2 ctl)
      (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol
      A (compSim (reactiveSFE2SimOfBitOT cfg C) A) (fun _ q => q) (reactiveSFE2OfBitOTErr cfg C)
    where
  eligible := ⟨hA.2.isPPT_compSim (reactiveSFE2SimOfBitOT_isPPT C hR hwS hwI hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_reactiveSFE2OfBitOT_compSim_le_of_exact C A Z κ (hCeval κ)
        hCset z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveSFE2OfBitOT_compSim_le C A Z κ q (hCeval κ) Cset z (hq z hz)

/-- Intermediate broadcast-free synchronous-barrier step (`fot Bool` alone, uncapped
`reactiveSFECallTarget`, not ITM UC [Canetti2020]): call-indexed `ConcreteEmulates`. -/
theorem reactiveSFE2OfBitOT_concreteEmulates_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    ConcreteEmulates (reactiveSFE2OfBitOTCallSource ctl) (reactiveSFECallTarget 2 ctl)
      (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol
      (fun _ q => q) (reactiveSFE2OfBitOTErr cfg C) :=
  fun _ hA => ⟨_, reactiveSFE2OfBitOT_concreteWitness_of_syncBarrier C hR hwS hwI hC hCeval ctl hA⟩

private theorem close_reactiveSFE2OfBitOT_of_cost
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    Close (exec (reactiveSFE2ProtocolOfBitOT cfg C) A Cset Z)
      (exec (fReactiveSFE 2 cfg F).toProtocol (compSim (reactiveSFE2SimOfBitOT cfg C) A) Cset Z) :=
  by
  have hcap := (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC).polynomiallyBounded
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort 2) reactiveSFE2OfBitOTRealNetPort
      ctl hcostA Cset Z hcostZ) hdraw
  exact negligible_of_le (negligible_reactiveSFE2OfBitOTErr C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_reactiveSFE2OfBitOT_compSim_le C A Z κ (q κ) (hCeval κ) Cset z (hcalls κ z hz)

/-- Intermediate broadcast-free synchronous-barrier step (`fot Bool` alone,
`HasPolyRequestCost`): direct `dummyAdversary` witness into `Profile.execCut`. -/
theorem reactiveSFE2OfBitOT_execCut_dummy_witness_of_syncBarrier :
    Witness (reactiveSFEPartyPort 2) reactiveSFE2OfBitOTRealNetPort
      (reactiveSFE2OfBitOTExecCutSource reactiveSFE2OfBitOTRealNetPort)
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2)
        reactiveSFE2OfBitOTRealNetPort (fReactiveSFE 2 cfg F).toProtocol)
      (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol
      (dummyAdversary 2 _ _) (reactiveSFE2SimOfBitOT cfg C) :=
  reactiveSFECompose_execCut_witness 2
    (computable_reactiveSFE_wOut_of_code 2 hwS hC).polynomiallyBounded
    (reactiveSFE2SimOfBitOT_isPPT C hR hwS hwI hC) fun Cset _ _ hcostZ =>
      (close_reactiveSFE2OfBitOT_of_cost C hR hwS hwI hC hCeval
        reactiveSFE2OfBitOTExecCutSource_eligible_dummy.2.requestCostBounded Cset hcostZ).trans
        (Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate broadcast-free synchronous-barrier step (sole ideal subroutine local `fot Bool`,
inline channels, `HasPolyRequestCost`, not ITM UC): `Profile.execCut`. -/
theorem reactiveSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    EmulatesOn (reactiveSFEPartyPort 2) ctl (reactiveSFE2OfBitOTExecCutSource ctl)
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ctl
        (fReactiveSFE 2 cfg F).toProtocol)
      (reactiveSFE2ProtocolOfBitOT cfg C) (fReactiveSFE 2 cfg F).toProtocol := fun _ hA =>
  ⟨_, reactiveSFECompose_execCut_witness 2
    (computable_reactiveSFE_wOut_of_code 2 hwS hC).polynomiallyBounded
    (hA.2.isPPT_compSim (reactiveSFE2SimOfBitOT_isPPT C hR hwS hwI hC)) fun Cset _ _ hcostZ =>
      close_reactiveSFE2OfBitOT_of_cost C hR hwS hwI hC hCeval hA.2.requestCostBounded Cset hcostZ⟩

/-- Uniform closed strict-PPT ideal output law for `reactiveSFE2SimOfBitOT` (no steadiness). -/
theorem isPPT_ideal_exec_reactiveSFE2OfBitOT_of_cost
    (hA : A.IsPPT reactiveSFE2OfBitOTRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : Z.IsPPT (reactiveSFEPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE 2 cfg F).toProtocol
      (compSim (reactiveSFE2SimOfBitOT cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost 2 C (by polytime) hwS hwI hC hCeval
    (reactiveSFE2SimOfBitOT_isPPT C hR hwS hwI hC) hA hcostA Cset hZ hcostZ
end BitOT

/-! ### Endpoint 2: broadcast-free two-party reactive SFE over `(fHCom2Word, fMulOTWord)` -/

/-- Raw network query type of `reactiveSFE2ProtocolOfHCom2`. -/
abbrev ReactiveSFE2OfHCom2NetQ : Type := ReactiveSFEComposeNetQ 2 AuthGMW2OfHCom2NetQ

/-- Raw network reply type of `reactiveSFE2ProtocolOfHCom2`. -/
abbrev ReactiveSFE2OfHCom2NetR : Type := ReactiveSFEComposeNetR AuthGMW2OfHCom2NetR

/-- Raw network word port of `reactiveSFE2ProtocolOfHCom2`. -/
noncomputable abbrev reactiveSFE2OfHCom2NetPort :=
  reactiveSFEComposeNetPort 2 authGMW2OfHCom2CompNetPort

/-- Routed real-world network word port of `reactiveSFE2ProtocolOfHCom2`. -/
noncomputable abbrev reactiveSFE2OfHCom2RealNetPort :=
  reactiveSFEComposeRealNetPort 2 authGMW2OfHCom2CompNetPort

private noncomputable abbrev reactiveSFE2OfHCom2Source {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeSteadySource 2 authGMW2OfHCom2CompNetPort ctl

/-- Execution-cut source profile of `reactiveSFE2ProtocolOfHCom2` (`HasPolyRequestCost`). -/
noncomputable abbrev reactiveSFE2OfHCom2ExecCutSource {Q R : Type} (ctl : WordPort Q R) :=
  reactiveSFEComposeExecCutSource 2 authGMW2OfHCom2CompNetPort ctl

/-- Computable broadcast-free two-party reactive SFE protocol over local ideal `fHCom2Word` and
`fMulOTWord` (inherits synchronous `finalizeWire`/`abort` barriers). -/
@[expose] def reactiveSFE2ProtocolOfHCom2 (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) :
    Protocol 2 ReactiveSFEInput (SFEOutput (List Bool))
      ReactiveSFE2OfHCom2NetQ ReactiveSFE2OfHCom2NetR :=
  compose (reactiveSFEHybrid 2 cfg C) (authGMW2WordProtocolOfHCom2 (reactiveSFECap 2 cfg C))

/-- Computable straight-line dummy-adversary simulator for `reactiveSFE2ProtocolOfHCom2`. -/
@[expose] def reactiveSFE2SimOfHCom2 (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) :
    Adversary 2 (RoutedNetQ 2 ReactiveSFEInput ReactiveSFE2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfHCom2NetR)
      (ReactiveSFEIdealQ 2) (ReactiveSFEIdealR 2) :=
  compSim (reactiveSFESim 2 cfg C) (hybridSim (authGMW2WordSimOfHCom2 (reactiveSFECap 2 cfg C)))

/-- Call-independent statistical error of `reactiveSFE2ProtocolOfHCom2` against `fReactiveSFE 2`. -/
@[expose] noncomputable def reactiveSFE2OfHCom2Err (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) (κ : ℕ) : ℝ≥0 :=
  hComMulOfHCom2Err (authGMW2MulCap (reactiveSFECap 2 cfg C)) κ

section HCom2
variable {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily 2 cfg)
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type}

section Pointwise
variable (A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    ReactiveSFE2OfHCom2NetQ ReactiveSFE2OfHCom2NetR AdvQ AdvR)
  (Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)

/-- Call-independent pointwise advantage bound for `reactiveSFE2ProtocolOfHCom2` at single `κ`. -/
theorem advantage_reactiveSFE2OfHCom2_compSim_le (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin 2)) (z : List Bool) :
    advantage (reactiveSFE2ProtocolOfHCom2 cfg C) (fReactiveSFE 2 cfg F).toProtocol A
        (compSim (reactiveSFE2SimOfHCom2 cfg C) A) Cset Z κ z ≤
      reactiveSFE2OfHCom2Err cfg C κ := by
  rw [reactiveSFE2ProtocolOfHCom2, reactiveSFE2SimOfHCom2,
    advantage_reactiveSFECompose_compSim_eq 2 cfg C _ _ κ hCeval]
  exact advantage_authGMW2WordProtocolOfHCom2_dummy_le _ Cset _ κ z

/-- Equal-corruption (`∅` or `{0, 1}`) bound for `reactiveSFE2ProtocolOfHCom2`. -/
theorem advantage_reactiveSFE2OfHCom2_compSim_le_of_iff (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin 2)} (hCset : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) (z : List Bool) :
    advantage (reactiveSFE2ProtocolOfHCom2 cfg C) (fReactiveSFE 2 cfg F).toProtocol A
        (compSim (reactiveSFE2SimOfHCom2 cfg C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (reactiveSFECap 2 cfg C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [reactiveSFE2ProtocolOfHCom2, reactiveSFE2SimOfHCom2,
    advantage_reactiveSFECompose_compSim_eq 2 cfg C _ _ κ hCeval]
  exact advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff _ hCset _ κ z
end Pointwise

/-- `reactiveSFE2OfHCom2Err cfg C` is negligible for polynomially bounded capacity. -/
theorem negligible_reactiveSFE2OfHCom2Err (hcap : PolynomiallyBounded (reactiveSFECap 2 cfg C)) :
    Negligible (reactiveSFE2OfHCom2Err cfg C) :=
  negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded hcap)

variable {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    ReactiveSFE2OfHCom2NetQ ReactiveSFE2OfHCom2NetR AdvQ AdvR}
  {Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

section Binary
variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
include hR hwS hwI hC

/-- `reactiveSFE2ProtocolOfHCom2` is uniform strict PPT (requires only binary `cfg.maxRounds`). -/
theorem reactiveSFE2ProtocolOfHCom2_isPPT :
    (reactiveSFE2ProtocolOfHCom2 cfg C).IsPPT (reactiveSFEPartyPort 2) reactiveSFE2OfHCom2NetPort :=
  reactiveSFEHybrid_isPPT_compose 2 C hR hwS hwI hC
    (authGMW2WordProtocolOfHCom2_isPPT (computableInPolyTime_reactiveSFECap_binary 2 hR hwS hwI hC))

/-- Real-side `ExecCap` of `reactiveSFE2ProtocolOfHCom2` (no steadiness, binary `maxRounds`). -/
theorem execCap_reactiveSFE2ProtocolOfHCom2_of_cost
    (hA : A.IsPPT reactiveSFE2OfHCom2RealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    ExecCap (reactiveSFEPartyPort 2) reactiveSFE2OfHCom2NetPort ctl
      (reactiveSFE2ProtocolOfHCom2 cfg C) A Cset Z :=
  execCap_reactiveSFECompose_of_cost 2 C hR hwS hwI hC
    (authGMW2WordProtocolOfHCom2_isPPT (computableInPolyTime_reactiveSFECap_binary 2 hR hwS hwI hC))
    hA hcostA Cset hZ

/-- Closed strict-PPT real output law of `reactiveSFE2ProtocolOfHCom2` (binary `maxRounds`). -/
theorem isPPT_real_exec_reactiveSFE2OfHCom2_of_cost
    (hA : A.IsPPT reactiveSFE2OfHCom2RealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : Z.IsPPT (reactiveSFEPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFE2ProtocolOfHCom2 cfg C) A Cset Z κ z) :=
  isPPT_real_exec_reactiveSFECompose_of_cost 2 C hR hwS hwI hC
    (authGMW2WordProtocolOfHCom2_isPPT (computableInPolyTime_reactiveSFECap_binary 2 hR hwS hwI hC))
    hA hcostA Cset hZ hcostZ
end Binary

variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
include hR hwS hwI hC

/-- `reactiveSFE2SimOfHCom2` is uniform strict PPT. -/
theorem reactiveSFE2SimOfHCom2_isPPT :
    (reactiveSFE2SimOfHCom2 cfg C).IsPPT
      (reactiveSFEIdealNetPort 2) reactiveSFE2OfHCom2RealNetPort :=
  reactiveSFEComposeSim_isPPT 2 C hR hwS hwI hC
    (authGMW2WordSimOfHCom2_isPPT
      (computableInPolyTime_reactiveSFECap_binary 2 (by polytime) hwS hwI hC))

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Intermediate broadcast-free synchronous-barrier step (`fHCom2Word`/`fMulOTWord`,
`HasPolyRequestCost`): direct `dummyAdversary` witness into `Profile.execCut`. -/
theorem reactiveSFE2OfHCom2_execCut_dummy_witness_of_syncBarrier :
    Witness (reactiveSFEPartyPort 2) reactiveSFE2OfHCom2RealNetPort
      (reactiveSFE2OfHCom2ExecCutSource reactiveSFE2OfHCom2RealNetPort)
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2)
        reactiveSFE2OfHCom2RealNetPort (fReactiveSFE 2 cfg F).toProtocol)
      (reactiveSFE2ProtocolOfHCom2 cfg C) (fReactiveSFE 2 cfg F).toProtocol
      (dummyAdversary 2 _ _) (reactiveSFE2SimOfHCom2 cfg C) :=
  (reactiveSFE2_execCut_concreteWitness_of_le
    (computable_reactiveSFE_wOut_of_code 2 hwS hC).polynomiallyBounded
    (reactiveSFE2SimOfHCom2_isPPT C hwS hwI hC hR) fun κ Cset Z z => by
      simpa only [advantage, exec_compSim, absorbAdversary_dummy] using
        advantage_reactiveSFE2OfHCom2_compSim_le C (dummyAdversary 2 _ _) Z κ (hCeval κ) Cset z
  ).toWitness_runtime (.const 0) fun _ _ => negligible_reactiveSFE2OfHCom2Err C
    (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC).polynomiallyBounded

/-- Intermediate broadcast-free synchronous-barrier step (`fHCom2Word`/`fMulOTWord`,
`HasPolyRequestCost`, not ITM UC): `RuntimeBudget` `ConcreteWitness` into `execCut`. -/
theorem reactiveSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFE2OfHCom2ExecCutSource ctl).Eligible ctl A) :
    ConcreteWitness
      (ConcreteProfile.ofRuntime (reactiveSFEPartyPort 2) ctl
        (reactiveSFE2OfHCom2ExecCutSource ctl) (fun _ => 0))
      (ConcreteProfile.ofRuntime (reactiveSFEPartyPort 2) ctl (Profile.execCut
        (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ctl (fReactiveSFE 2 cfg F).toProtocol)
        (fun _ => 0))
      (reactiveSFE2ProtocolOfHCom2 cfg C) (fReactiveSFE 2 cfg F).toProtocol
      A (compSim (reactiveSFE2SimOfHCom2 cfg C) A)
      (fun _ b => b) (fun κ _ => reactiveSFE2OfHCom2Err cfg C κ) :=
  reactiveSFE2_execCut_concreteWitness_of_le
    (computable_reactiveSFE_wOut_of_code 2 hwS hC).polynomiallyBounded
    (hA.2.isPPT_compSim (reactiveSFE2SimOfHCom2_isPPT C hwS hwI hC hR)) fun κ Cset Z z =>
      advantage_reactiveSFE2OfHCom2_compSim_le C A Z κ (hCeval κ) Cset z

/-- Intermediate broadcast-free synchronous-barrier step (`fHCom2Word`/`fMulOTWord`,
`HasPolyRequestCost`, not ITM UC): asymptotic `EmulatesOn` into `Profile.execCut`. -/
theorem reactiveSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    EmulatesOn (reactiveSFEPartyPort 2) ctl (reactiveSFE2OfHCom2ExecCutSource ctl)
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ctl
        (fReactiveSFE 2 cfg F).toProtocol)
      (reactiveSFE2ProtocolOfHCom2 cfg C) (fReactiveSFE 2 cfg F).toProtocol := fun _ hA =>
  ⟨_, (reactiveSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier C hwS hwI hC hR hCeval ctl
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_reactiveSFE2OfHCom2Err C
      (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC).polynomiallyBounded⟩

/-- Uniform closed strict-PPT ideal output law for `reactiveSFE2SimOfHCom2` (no steadiness). -/
theorem isPPT_ideal_exec_reactiveSFE2OfHCom2_of_cost
    (hA : A.IsPPT reactiveSFE2OfHCom2RealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfHCom2RealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : Z.IsPPT (reactiveSFEPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE 2 cfg F).toProtocol
      (compSim (reactiveSFE2SimOfHCom2 cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost 2 C (by polytime) hwS hwI hC hCeval
    (reactiveSFE2SimOfHCom2_isPPT C hwS hwI hC hR) hA hcostA Cset hZ hcostZ
end HCom2

/-! ### Endpoint 3: broadcast-free two-party reactive SFE over `(fHComAndWord, fMulOTWord)` -/

/-- Raw network query type of `reactiveSFE2ProtocolOfHComAnd`. -/
abbrev ReactiveSFE2OfHComAndNetQ : Type := ReactiveSFEComposeNetQ 2 AuthGMW2OfHComAndNetQ

/-- Raw network reply type of `reactiveSFE2ProtocolOfHComAnd`. -/
abbrev ReactiveSFE2OfHComAndNetR : Type := ReactiveSFEComposeNetR AuthGMW2OfHComAndNetR

/-- Raw network word port of `reactiveSFE2ProtocolOfHComAnd`. -/
noncomputable abbrev reactiveSFE2OfHComAndNetPort :=
  reactiveSFEComposeNetPort 2 authGMW2OfHComAndCompNetPort

/-- Routed real-world network word port of `reactiveSFE2ProtocolOfHComAnd`. -/
noncomputable abbrev reactiveSFE2OfHComAndRealNetPort :=
  reactiveSFEComposeRealNetPort 2 authGMW2OfHComAndCompNetPort

private noncomputable abbrev reactiveSFE2OfHComAndSource {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :=
  reactiveSFEComposeSteadySource 2 authGMW2OfHComAndCompNetPort ctl

/-- Execution-cut source profile of `reactiveSFE2ProtocolOfHComAnd` (`HasPolyRequestCost`). -/
noncomputable abbrev reactiveSFE2OfHComAndExecCutSource {Q R : Type} (ctl : WordPort Q R) :=
  reactiveSFEComposeExecCutSource 2 authGMW2OfHComAndCompNetPort ctl

/-- Computable broadcast-free two-party reactive SFE protocol over local ideal `fHComAndWord` and
`fMulOTWord` (inherits synchronous `finalizeWire`/`abort` barriers). -/
@[expose] def reactiveSFE2ProtocolOfHComAnd (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) :
    Protocol 2 ReactiveSFEInput (SFEOutput (List Bool))
      ReactiveSFE2OfHComAndNetQ ReactiveSFE2OfHComAndNetR :=
  compose (reactiveSFEHybrid 2 cfg C) (authGMW2WordProtocolOfHComAnd (reactiveSFECap 2 cfg C))

/-- Computable straight-line dummy-adversary simulator for `reactiveSFE2ProtocolOfHComAnd`. -/
@[expose] def reactiveSFE2SimOfHComAnd (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) :
    Adversary 2 (RoutedNetQ 2 ReactiveSFEInput ReactiveSFE2OfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfHComAndNetR)
      (ReactiveSFEIdealQ 2) (ReactiveSFEIdealR 2) :=
  compSim (reactiveSFESim 2 cfg C) (hybridSim (authGMW2WordSimOfHComAnd (reactiveSFECap 2 cfg C)))

/-- Call-independent statistical error of `reactiveSFE2ProtocolOfHComAnd` for `fReactiveSFE 2`. -/
@[expose] noncomputable def reactiveSFE2OfHComAndErr (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 2 cfg) (κ : ℕ) : ℝ≥0 :=
  (authGMW2MulCap (reactiveSFECap 2 cfg C) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)

section HComAnd
variable {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily 2 cfg)
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type}

section Pointwise
variable (A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    ReactiveSFE2OfHComAndNetQ ReactiveSFE2OfHComAndNetR AdvQ AdvR)
  (Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)

/-- Exact zero-error `ProbComp.eval` simulation for `reactiveSFE2ProtocolOfHComAnd` whenever both
parties share corruption status (`∅` or `{0, 1}`), for arbitrary adversary and environment. -/
theorem eval_exec_reactiveSFE2OfHComAnd_compSim_eq (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin 2)} (hCset : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) (z : List Bool) :
    (exec (reactiveSFE2ProtocolOfHComAnd cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE 2 cfg F).toProtocol
        (compSim (reactiveSFE2SimOfHComAnd cfg C) A) Cset Z κ z).eval := by
  have h := advantage_reactiveSFECompose_compSim_eq 2 cfg C
    (authGMW2WordProtocolOfHComAnd (reactiveSFECap 2 cfg C))
    (authGMW2WordSimOfHComAnd (reactiveSFECap 2 cfg C)) κ hCeval A Cset Z z
  rw [advantage, advantage, eval_exec_authGMW2WordProtocolOfHComAnd_eq _ hCset,
    Game.advantage_self] at h
  exact Game.advantage_eq_zero_iff.mp h

/-- Call-independent pointwise advantage bound for `reactiveSFE2ProtocolOfHComAnd` at single `κ`. -/
theorem advantage_reactiveSFE2OfHComAnd_compSim_le (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin 2)) (z : List Bool) :
    advantage (reactiveSFE2ProtocolOfHComAnd cfg C) (fReactiveSFE 2 cfg F).toProtocol A
        (compSim (reactiveSFE2SimOfHComAnd cfg C) A) Cset Z κ z ≤
      reactiveSFE2OfHComAndErr cfg C κ := by
  rw [reactiveSFE2ProtocolOfHComAnd, reactiveSFE2SimOfHComAnd,
    advantage_reactiveSFECompose_compSim_eq 2 cfg C _ _ κ hCeval]
  exact advantage_authGMW2WordProtocolOfHComAnd_dummy_le _ Cset _ κ z
end Pointwise

/-- `reactiveSFE2OfHComAndErr cfg C` is negligible for polynomially bounded capacity. -/
theorem negligible_reactiveSFE2OfHComAndErr (hcap : PolynomiallyBounded (reactiveSFECap 2 cfg C)) :
    Negligible (reactiveSFE2OfHComAndErr cfg C) :=
  negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded hcap)

variable {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
    ReactiveSFE2OfHComAndNetQ ReactiveSFE2OfHComAndNetR AdvQ AdvR}
  {Z : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

section Binary
variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
include hR hwS hwI hC

/-- `reactiveSFE2ProtocolOfHComAnd` is uniform strict PPT (requires only binary `maxRounds`). -/
theorem reactiveSFE2ProtocolOfHComAnd_isPPT :
    (reactiveSFE2ProtocolOfHComAnd cfg C).IsPPT
      (reactiveSFEPartyPort 2) reactiveSFE2OfHComAndNetPort :=
  reactiveSFEHybrid_isPPT_compose 2 C hR hwS hwI hC
    (authGMW2WordProtocolOfHComAnd_isPPT
      (computableInPolyTime_reactiveSFECap_binary 2 hR hwS hwI hC))

/-- Real-side `ExecCap` of `reactiveSFE2ProtocolOfHComAnd` (no steadiness, binary `maxRounds`). -/
theorem execCap_reactiveSFE2ProtocolOfHComAnd_of_cost
    (hA : A.IsPPT reactiveSFE2OfHComAndRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    ExecCap (reactiveSFEPartyPort 2) reactiveSFE2OfHComAndNetPort ctl
      (reactiveSFE2ProtocolOfHComAnd cfg C) A Cset Z :=
  execCap_reactiveSFECompose_of_cost 2 C hR hwS hwI hC
    (authGMW2WordProtocolOfHComAnd_isPPT
      (computableInPolyTime_reactiveSFECap_binary 2 hR hwS hwI hC)) hA hcostA Cset hZ

/-- Closed strict-PPT real output law of `reactiveSFE2ProtocolOfHComAnd` (binary `maxRounds`). -/
theorem isPPT_real_exec_reactiveSFE2OfHComAnd_of_cost
    (hA : A.IsPPT reactiveSFE2OfHComAndRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : Z.IsPPT (reactiveSFEPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFE2ProtocolOfHComAnd cfg C) A Cset Z κ z) :=
  isPPT_real_exec_reactiveSFECompose_of_cost 2 C hR hwS hwI hC
    (authGMW2WordProtocolOfHComAnd_isPPT
      (computableInPolyTime_reactiveSFECap_binary 2 hR hwS hwI hC)) hA hcostA Cset hZ hcostZ
end Binary

variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
include hR hwS hwI hC

/-- `reactiveSFE2SimOfHComAnd` is uniform strict PPT. -/
theorem reactiveSFE2SimOfHComAnd_isPPT :
    (reactiveSFE2SimOfHComAnd cfg C).IsPPT
      (reactiveSFEIdealNetPort 2) reactiveSFE2OfHComAndRealNetPort :=
  reactiveSFEComposeSim_isPPT 2 C hR hwS hwI hC
    (authGMW2WordSimOfHComAnd_isPPT
      (computableInPolyTime_reactiveSFECap_binary 2 (by polytime) hwS hwI hC))

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Intermediate broadcast-free synchronous-barrier step (`fHComAndWord`/`fMulOTWord`,
`HasPolyRequestCost`): direct `dummyAdversary` witness into `Profile.execCut`. -/
theorem reactiveSFE2OfHComAnd_execCut_dummy_witness_of_syncBarrier :
    Witness (reactiveSFEPartyPort 2) reactiveSFE2OfHComAndRealNetPort
      (reactiveSFE2OfHComAndExecCutSource reactiveSFE2OfHComAndRealNetPort)
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2)
        reactiveSFE2OfHComAndRealNetPort (fReactiveSFE 2 cfg F).toProtocol)
      (reactiveSFE2ProtocolOfHComAnd cfg C) (fReactiveSFE 2 cfg F).toProtocol
      (dummyAdversary 2 _ _) (reactiveSFE2SimOfHComAnd cfg C) :=
  (reactiveSFE2_execCut_concreteWitness_of_le
    (computable_reactiveSFE_wOut_of_code 2 hwS hC).polynomiallyBounded
    (reactiveSFE2SimOfHComAnd_isPPT C hwS hwI hC hR) fun κ Cset Z z => by
      simpa only [advantage, exec_compSim, absorbAdversary_dummy] using
        advantage_reactiveSFE2OfHComAnd_compSim_le C (dummyAdversary 2 _ _) Z κ (hCeval κ) Cset z
  ).toWitness_runtime (.const 0) fun _ _ => negligible_reactiveSFE2OfHComAndErr C
    (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC).polynomiallyBounded

/-- Intermediate broadcast-free synchronous-barrier step (`fHComAndWord`/`fMulOTWord`,
`HasPolyRequestCost`, not ITM UC): `RuntimeBudget` `ConcreteWitness` into `execCut`. -/
theorem reactiveSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier (ctl : WordPort AdvQ AdvR)
    (hA : (reactiveSFE2OfHComAndExecCutSource ctl).Eligible ctl A) :
    ConcreteWitness
      (ConcreteProfile.ofRuntime (reactiveSFEPartyPort 2) ctl
        (reactiveSFE2OfHComAndExecCutSource ctl) (fun _ => 0))
      (ConcreteProfile.ofRuntime (reactiveSFEPartyPort 2) ctl (Profile.execCut
        (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ctl (fReactiveSFE 2 cfg F).toProtocol)
        (fun _ => 0))
      (reactiveSFE2ProtocolOfHComAnd cfg C) (fReactiveSFE 2 cfg F).toProtocol
      A (compSim (reactiveSFE2SimOfHComAnd cfg C) A)
      (fun _ b => b) (fun κ _ => reactiveSFE2OfHComAndErr cfg C κ) :=
  reactiveSFE2_execCut_concreteWitness_of_le
    (computable_reactiveSFE_wOut_of_code 2 hwS hC).polynomiallyBounded
    (hA.2.isPPT_compSim (reactiveSFE2SimOfHComAnd_isPPT C hwS hwI hC hR)) fun κ Cset Z z =>
      advantage_reactiveSFE2OfHComAnd_compSim_le C A Z κ (hCeval κ) Cset z

/-- Intermediate broadcast-free synchronous-barrier step (`fHComAndWord`/`fMulOTWord`,
`HasPolyRequestCost`, not ITM UC): asymptotic `EmulatesOn` into `Profile.execCut`. -/
theorem reactiveSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier (ctl : WordPort AdvQ AdvR) :
    EmulatesOn (reactiveSFEPartyPort 2) ctl (reactiveSFE2OfHComAndExecCutSource ctl)
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) ctl
        (fReactiveSFE 2 cfg F).toProtocol)
      (reactiveSFE2ProtocolOfHComAnd cfg C) (fReactiveSFE 2 cfg F).toProtocol := fun _ hA =>
  ⟨_, (reactiveSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier C hwS hwI hC hR hCeval ctl
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_reactiveSFE2OfHComAndErr C
      (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hC).polynomiallyBounded⟩

/-- Uniform closed strict-PPT ideal output law for `reactiveSFE2SimOfHComAnd` (no steadiness). -/
theorem isPPT_ideal_exec_reactiveSFE2OfHComAnd_of_cost
    (hA : A.IsPPT reactiveSFE2OfHComAndRealNetPort ctl)
    (hcostA : AdversaryRequestCostBounded reactiveSFE2OfHComAndRealNetPort ctl A)
    (Cset : Finset (Fin 2)) (hZ : Z.IsPPT (reactiveSFEPartyPort 2) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort 2) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE 2 cfg F).toProtocol
      (compSim (reactiveSFE2SimOfHComAnd cfg C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fReactiveSFE_compSim_of_cost 2 C (by polytime) hwS hwI hC hCeval
    (reactiveSFE2SimOfHComAnd_isPPT C hwS hwI hC hR) hA hcostA Cset hZ hcostZ
end HComAnd

/-! ### Single outermost compilation across all three broadcast-free two-party hybrids -/

/-- **Synchronous-barrier intermediate step: broadcast-free two-party multi-round reactive
polynomial-time SFE over malicious GMW hybrids** (no broadcast hybrid or shared broadcast
transcript, monolithic `finalizeWire` and `Nonempty`-gated `abort`, inline authenticated channels,
adversary-supplied challenge bit lists, deterministic `F`, fixed `n = 2`, static corruption,
single session, `SteadyAdversaryAdmissible`, `HasPolyRequestCost` for `Profile.execCut`, zero
hardness assumptions relative to local `fot Bool`, `(fHCom2Word, fMulOTWord)`,
`(fHComAndWord, fMulOTWord)`; neither `Realizes` nor `BoundedEmulation` nor ITM UC [Canetti2020]).
Compiles `F` once via `exists_reactiveSFECircuitFamily 2` across all three protocols. -/
theorem exists_reactiveSFE2_emulatesOn_of_syncBarrier {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily 2 cfg,
      let ideal := (fReactiveSFE 2 cfg F).toProtocol
      let πOT := reactiveSFE2ProtocolOfBitOT cfg C
      let πH2 := reactiveSFE2ProtocolOfHCom2 cfg C
      let πHA := reactiveSFE2ProtocolOfHComAnd cfg C
      let pP := reactiveSFEPartyPort 2
      let pB := reactiveSFEBackPort 2
      let nOT := reactiveSFE2OfBitOTRealNetPort
      let nH2 := reactiveSFE2OfHCom2RealNetPort
      let nHA := reactiveSFE2OfHComAndRealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      (πOT.IsPPT pP reactiveSFE2OfBitOTNetPort ∧ πH2.IsPPT pP reactiveSFE2OfHCom2NetPort ∧
        πHA.IsPPT pP reactiveSFE2OfHComAndNetPort) ∧
      ((∀ q, PolynomiallyBounded q → Negligible fun κ => reactiveSFE2OfBitOTErr cfg C κ (q κ)) ∧
        Negligible (reactiveSFE2OfHCom2Err cfg C) ∧
        Negligible (reactiveSFE2OfHComAndErr cfg C)) ∧
      (∀ {AdvQ AdvR} (A : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
          ReactiveSFE2OfHComAndNetQ ReactiveSFE2OfHComAndNetR AdvQ AdvR)
        {Cset : Finset (Fin 2)}, ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ Z κ z, (exec πHA A Cset Z κ z).eval =
          (exec ideal (compSim (reactiveSFE2SimOfHComAnd cfg C) A) Cset Z κ z).eval) ∧
      (Witness pP nOT (reactiveSFE2OfBitOTExecCutSource nOT) (Profile.execCut pP pB nOT ideal)
          πOT ideal (dummyAdversary 2 _ _) (reactiveSFE2SimOfBitOT cfg C) ∧
        Witness pP nH2 (reactiveSFE2OfHCom2ExecCutSource nH2) (Profile.execCut pP pB nH2 ideal)
          πH2 ideal (dummyAdversary 2 _ _) (reactiveSFE2SimOfHCom2 cfg C) ∧
        Witness pP nHA (reactiveSFE2OfHComAndExecCutSource nHA) (Profile.execCut pP pB nHA ideal)
          πHA ideal (dummyAdversary 2 _ _) (reactiveSFE2SimOfHComAnd cfg C)) ∧
      ∀ {AdvQ AdvR} (ctl : WordPort AdvQ AdvR),
        let tgt := Profile.execCut pP pB ctl ideal
        (ConcreteEmulates (reactiveSFE2OfBitOTCallSource ctl) (reactiveSFECallTarget 2 ctl)
            πOT ideal (fun _ q => q) (reactiveSFE2OfBitOTErr cfg C) ∧
          EmulatesOn pP ctl (reactiveSFE2OfBitOTExecCutSource ctl) tgt πOT ideal) ∧
        (ConcreteEmulates
            (ConcreteProfile.ofRuntime pP ctl (reactiveSFE2OfHCom2ExecCutSource ctl) (fun _ => 0))
            (ConcreteProfile.ofRuntime pP ctl tgt (fun _ => 0))
            πH2 ideal (fun _ b => b) (fun κ _ => reactiveSFE2OfHCom2Err cfg C κ) ∧
          EmulatesOn pP ctl (reactiveSFE2OfHCom2ExecCutSource ctl) tgt πH2 ideal) ∧
        (ConcreteEmulates
            (ConcreteProfile.ofRuntime pP ctl (reactiveSFE2OfHComAndExecCutSource ctl) (fun _ => 0))
            (ConcreteProfile.ofRuntime pP ctl tgt (fun _ => 0))
            πHA ideal (fun _ b => b) (fun κ _ => reactiveSFE2OfHComAndErr cfg C κ) ∧
          EmulatesOn pP ctl (reactiveSFE2OfHComAndExecCutSource ctl) tgt πHA ideal) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily 2 hwS hwI hwO hF
  have hRB : ComputableInPolyTime cfg.maxRounds encUnary encNat := by polytime
  have hcap := (computableInPolyTime_reactiveSFECap_unary 2 hR hwS hwI hcode).polynomiallyBounded
  exact ⟨C, hcode, hCeval,
    ⟨reactiveSFE2ProtocolOfBitOT_isPPT C hR hwS hwI hcode,
      reactiveSFE2ProtocolOfHCom2_isPPT C hwS hwI hcode hRB,
      reactiveSFE2ProtocolOfHComAnd_isPPT C hwS hwI hcode hRB⟩,
    ⟨fun _ hq => negligible_reactiveSFE2OfBitOTErr C hcap hq,
      negligible_reactiveSFE2OfHCom2Err C hcap, negligible_reactiveSFE2OfHComAndErr C hcap⟩,
    fun A _ hCset Z κ z => eval_exec_reactiveSFE2OfHComAnd_compSim_eq C A Z κ (hCeval κ) hCset z,
    ⟨reactiveSFE2OfBitOT_execCut_dummy_witness_of_syncBarrier C hR hwS hwI hcode hCeval,
      reactiveSFE2OfHCom2_execCut_dummy_witness_of_syncBarrier C hwS hwI hcode hR hCeval,
      reactiveSFE2OfHComAnd_execCut_dummy_witness_of_syncBarrier C hwS hwI hcode hR hCeval⟩,
    fun ctl =>
      ⟨⟨reactiveSFE2OfBitOT_concreteEmulates_of_syncBarrier C hR hwS hwI hcode hCeval ctl,
          reactiveSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier C hR hwS hwI hcode hCeval ctl⟩,
        ⟨fun _ hA => ⟨_, reactiveSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier C hwS hwI hcode
            hR hCeval ctl hA⟩,
          reactiveSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier C hwS hwI hcode hR hCeval ctl⟩,
        ⟨fun _ hA => ⟨_, reactiveSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier C hwS hwI
            hcode hR hCeval ctl hA⟩,
          reactiveSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier C hwS hwI hcode hR hCeval
            ctl⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end

/-! ### Checked non-vacuity, boundary, and profile-separation witnesses -/

namespace Cslib.Crypto.Protocols.UC

section BoundaryWitnesses
open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

private def r2GrowCfg : ReactiveSFEParams := ⟨(· + 1), (· + 1), (· + 1), (· + 1)⟩

private def r2GrowF : ℕ × List Bool → List Bool := fun p => p.2.map (!·)

private def r2ScaleEnv {Q R : Type} (q : Q) :
    Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) Q R := fun κ _ => do
  let _ ← queryParty (AdvQ := Q) (AdvR := R) (0 : Fin 2) (.input 0 (List.replicate (κ + 1) true))
  let _ ← queryAdv (n := 2) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (AdvR := R) q
  pure true

private theorem comp_r2PartyInput0 {γ : Type} {encIn : γ ↪ List Bool} {v : γ → List Bool}
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => (reactiveSFEPartyPort 2).query ((0 : Fin 2), .input 0 (v x)))
      encIn encBits :=
  (show ComputableInPolyTime (fun x => ((0 : Fin 2), (0, some (v x)))) encIn
    (encProd (encFinEnum (Fin 2)) (encProd encNat (encOption encBits))) by polytime).encoding_comp

private theorem r2ScaleEnv_isPPT {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    (r2ScaleEnv (R := R) q).IsPPT (reactiveSFEPartyPort 2) ctl := by
  let iE := WordInterface.exec (reactiveSFEPartyPort 2) ctl
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hq0 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (comp_r2PartyInput0 (show ComputableInPolyTime
      (fun e : EnvParam => List.replicate (e.secParam + 1) true) encEnvParam encBits by
        realize_ppt)) hlim
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q)) hlim
  exact (hq0.seq (hq1.map (.const true))).congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [r2ScaleEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem r2ScaleEnv_cost {Q R : Type} (ctl : WordPort Q R) (q : Q) :
    HasPolyRequestCost (reactiveSFEPartyPort 2) ctl (r2ScaleEnv (R := R) q) := by
  have _ := comp_r2PartyInput0 (show ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1) true) (encProd encUnary encBits) encBits by realize_ppt)
  exact ⟨fun p => (((reactiveSFEPartyPort 2).query
      ((0 : Fin 2), .input 0 (List.replicate (p.1 + 1) true))).length + 1) +
      (((ctl.query q).length + 1) + 0),
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- 1. Call-source sharpness at `Cset = {1}` vs `{0}` for `reactiveSFE2OfBitOTCallSource`.
private example :
    let pOT := reactiveSFE2OfBitOTRealNetPort
    let Zot := r2ScaleEnv (R := RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfBitOTNetR)
      (.inr (.inl ()))
    let d : ℕ → ProbComp (List Bool) := fun _ => pure []
    (reactiveSFE2OfBitOTCallSource pOT).tester 0 0 (dummyAdversary 2 _ _) {0} Zot d ∧
      ¬ (reactiveSFE2OfBitOTCallSource pOT).tester 0 0 (dummyAdversary 2 _ _) {1} Zot d ∧
      (reactiveSFE2OfBitOTCallSource pOT).tester 0 2 (dummyAdversary 2 _ _) {1} Zot d := by
  intro pOT Zot d
  refine ⟨.inl (by decide), ?_, .inr fun _ _ => (absorbAdversary_dummy (C := {1}) (Z := Zot)).symm ▸
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0)⟩
  rintro (hd | hq)
  · exact absurd hd (by decide)
  · have h0 := hq [] (by simp [d])
    rw [absorbAdversary_dummy] at h0
    have hq0 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
    simp only [Sum.elim_inr] at hq0
    omega

-- 2. Scaling non-vacuity at `Cset = {1}` + `OfHComAnd` exactness at `{0, 1}`.
private example (Zha : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) Unit Unit)
    (Aha : ExecAdversary 2 ReactiveSFEInput (SFEOutput (List Bool))
      ReactiveSFE2OfHComAndNetQ ReactiveSFE2OfHComAndNetR Unit Unit) :
    let pOT := reactiveSFE2OfBitOTRealNetPort
    let Zot := r2ScaleEnv (R := RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfBitOTNetR)
      (.inr (.inl ()))
    ∃ C : ReactiveSFECircuitFamily 2 r2GrowCfg,
      (Profile.execCut (reactiveSFEPartyPort 2) (reactiveSFEBackPort 2) pOT
          (fReactiveSFE 2 r2GrowCfg r2GrowF).toProtocol).Tests
        (reactiveSFEPartyPort 2) pOT (reactiveSFE2SimOfBitOT r2GrowCfg C) {1} Zot ∧
      IsPPT encBool (fun κ z => exec (reactiveSFE2ProtocolOfBitOT r2GrowCfg C)
        (dummyAdversary 2 _ _) {1} Zot κ z) ∧
      IsPPT encBool (fun κ z => exec (fReactiveSFE 2 r2GrowCfg r2GrowF).toProtocol
        (compSim (reactiveSFE2SimOfBitOT r2GrowCfg C) (dummyAdversary 2 _ _)) {1} Zot κ z) ∧
      ∀ κ z, (exec (reactiveSFE2ProtocolOfHComAnd r2GrowCfg C) Aha Finset.univ Zha κ z).eval =
        (exec (fReactiveSFE 2 r2GrowCfg r2GrowF).toProtocol
          (compSim (reactiveSFE2SimOfHComAnd r2GrowCfg C) Aha) Finset.univ Zha κ z).eval := by
  intro pOT Zot
  have h1 : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  obtain ⟨C, hcode, hCeval, _, _, hexact, ⟨hwOT, _, _⟩, _⟩ :=
    exists_reactiveSFE2_emulatesOn_of_syncBarrier (cfg := r2GrowCfg) (F := r2GrowF)
      h1 h1 h1 h1 (by realize_ppt [r2GrowF])
  have hZ := r2ScaleEnv_isPPT pOT (.inr (.inl ()))
  have hZc := r2ScaleEnv_cost pOT (.inr (.inl ()))
  have hde := reactiveSFE2OfBitOTExecCutSource_eligible_dummy
  exact ⟨C, hwOT.carry {1} Zot ⟨hZ, hZc⟩,
    isPPT_real_exec_reactiveSFE2OfBitOT_of_cost C h1 h1 h1 hcode hde.1
      hde.2.requestCostBounded {1} hZ hZc,
    isPPT_ideal_exec_reactiveSFE2OfBitOT_of_cost C h1 h1 h1 hcode hCeval hde.1
      hde.2.requestCostBounded {1} hZ hZc, fun κ z => hexact Aha (by decide) Zha κ z⟩

-- 3. Super-polynomial `maxRounds κ = 2 ^ κ` tightness on non-empty 3-wire circuits.
private example :
    let expCfg : ReactiveSFEParams := ⟨fun κ => 2 ^ κ, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let Cid : ReactiveSFECircuitFamily 2 expCfg := fun _ => Circuit.wiring Boolean.signature id
    (reactiveSFE2ProtocolOfHCom2 expCfg Cid).IsPPT
        (reactiveSFEPartyPort 2) reactiveSFE2OfHCom2NetPort ∧
      (reactiveSFE2ProtocolOfHComAnd expCfg Cid).IsPPT
        (reactiveSFEPartyPort 2) reactiveSFE2OfHComAndNetPort := by
  intro expCfg Cid
  have hR : ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encNat := by realize_ppt
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  have hC : ComputableInPolyTime (fun _ : ℕ => (Circuit.wiring Boolean.signature
      (id : Fin 3 → Fin 3)).code) encUnary Boolean.encCode := .const _
  exact ⟨reactiveSFE2ProtocolOfHCom2_isPPT Cid h1 h1 hC hR,
    reactiveSFE2ProtocolOfHComAnd_isPPT Cid h1 h1 hC hR⟩

-- 4. Echo-doubling separation: uncapped `OfHCom2`/`OfHComAnd` accept `(dynDoublingAdv,
-- dynFeedbackEnv)`, while all three `ExecCutSource`s and `Profile.execCut` reject it.
private example (C : ReactiveSFECircuitFamily 2 r2GrowCfg) (Cset : Finset (Fin 2)) :
    let Z := dynFeedbackEnv 2 ReactiveSFEInput (SFEOutput (List Bool))
    let pP := reactiveSFEPartyPort 2
    let A1 := dynDoublingAdv 2 _ (RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfBitOTNetR)
    let A2 := dynDoublingAdv 2 _ (RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfHCom2NetR)
    let A3 := dynDoublingAdv 2 _ (RoutedNetR (SFEOutput (List Bool)) ReactiveSFE2OfHComAndNetR)
    (reactiveSFE2OfHCom2Source dynEchoBitsPort).Tests pP dynEchoBitsPort A2 Cset Z ∧
      (reactiveSFE2OfHComAndSource dynEchoBitsPort).Tests pP dynEchoBitsPort A3 Cset Z ∧
      ¬ (reactiveSFE2OfBitOTExecCutSource dynEchoBitsPort).Tests pP dynEchoBitsPort A1 Cset Z ∧
      ¬ (reactiveSFE2OfHCom2ExecCutSource dynEchoBitsPort).Tests pP dynEchoBitsPort A2 Cset Z ∧
      ¬ (reactiveSFE2OfHComAndExecCutSource dynEchoBitsPort).Tests pP dynEchoBitsPort A3 Cset Z ∧
      ¬ (Profile.execCut pP (reactiveSFEBackPort 2) dynEchoBitsPort
          (fReactiveSFE 2 r2GrowCfg r2GrowF).toProtocol).Tests pP dynEchoBitsPort
        (compSim (reactiveSFE2SimOfBitOT r2GrowCfg C) A1) Cset Z := by
  intro Z pP A1 A2 A3
  have hZ := dynFeedbackEnv_isPPT pP
  have hno {NQ NR : Type} (net : WordPort NQ NR) : ¬ HasPolyRequestCost pP dynEchoBitsPort Z :=
    fun hc => not_adversaryCap_dynFeedbackEnv pP net Cset (fun _ _ _ => ⟨_, rfl⟩)
      ((dynDoublingAdv_isPPT 2 net).liftAdversary.replyCapOn_of_cost Cset Z hc)
  exact ⟨⟨hZ, trivial⟩, ⟨hZ, trivial⟩, fun ⟨_, hc⟩ => hno reactiveSFE2OfBitOTRealNetPort hc,
    fun ⟨_, hc⟩ => hno reactiveSFE2OfHCom2RealNetPort hc,
    fun ⟨_, hc⟩ => hno reactiveSFE2OfHComAndRealNetPort hc,
    fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv pP (reactiveSFEIdealNetPort 2)
      (T := compSim (reactiveSFE2SimOfBitOT r2GrowCfg C) A1) Cset
      (fun _ _ ⟨⟨⟩, s⟩ => ⟨(PUnit.unit, s), rfl⟩) hc⟩
end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC
