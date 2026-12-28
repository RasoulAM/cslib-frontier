/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutBridge
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutProtocolBridge
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped `Profile.execCut` Hardening for `hComMulWordProtocolOfHCom2OT`

Hardens the emulation target of `hComMulWordProtocolOfHCom2OT` (`fHComMulWord` realized over
ideal `(fHCom2Word, fot Bool)` in `HComMulWordOfHCom2OT`)
from uncapped `hComMulTarget` into a `Computational.Profile.execCut` target, certifying uniform
strict-PPT output laws (`IsPPT encBool`) for both untruncated closed executions (#1212, #10521).

## Scope and model boundary

* **Model:** Two-party, static-corruption, pull-based, uniform strict-PPT word-port UC over
  `(fHCom2Word, fot Bool)` with no computational hardness assumption and no claimed equivalence to
  interactive Turing machine UC [Canetti2020].
* **Adversary restriction (#5293):** `hComMulOfHCom2OTExecCutSource` restricts general adversaries
  to `SteadyAdversaryAdmissible` and environments to `Environment.IsPPT` with a uniform
  polynomial-time computable bound on total per-run `WordInterface.requestCost`
  (`HasPolyRequestCost`), independent of adversary, simulator, protocol, and corruption set `C`.
* **Cap independence on `fHComMulWord` and `hComMulWordProtocolOfHCom2OT`:** Because
  `eval_exec_fHComMulWord_eq` equates the exact execution traces of `fHComMulWord cap` and
  `fHComMul cap`, and the encoded reply lengths of both `fHComMul cap` and
  `hComMulWordProtocolOfHCom2OT cap` along any cost-bounded trace satisfy `cap`-independent bounds
  (`repliesFitOn_of_fHComMulWord_empty` and
  `exists_repliesFitOn_of_hComMulWordProtocolOfHCom2OT_empty`),
  `execCap_fHComMulWord_of_cost` and `execCap_hComMulWordProtocolOfHCom2OT_of_cost` hold for every
  capacity schedule `cap : ℕ → ℕ` without any computability or growth hypothesis on `cap`, and
  require only `AdversaryRequestCostBounded`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2OTExecCutSource`: simulator-independent source profile
  combining `SteadyAdversaryAdmissible` adversaries with `HasPolyRequestCost` environments.
* `Cslib.Crypto.Protocols.UC.hComMulExecCutTarget`: `Computational.Profile.execCut`-hardened
  ideal target profile for `(fHComMulWord cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.hComMulExecCutCallTarget`: `hComMulExecCutTarget` with a trivial call
  index `ℕ`, for call-indexed concrete emulation into the execution-capped target.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_fHComMulWord_of_cost`: ideal-side `Computational.ExecCap`
  for any `Adversary.IsPPT` and `AdversaryRequestCostBounded` simulator over arbitrary
  `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.execCap_hComMulWordProtocolOfHCom2OT_of_cost`: real-side
  `Computational.ExecCap` for any `Adversary.IsPPT` and `AdversaryRequestCostBounded` adversary
  over arbitrary `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2OT_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2OT_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2OT_emulatesOn_execCut_admissible`:
  `Profile.execCut` emulation witnesses and theorem across all four static corruption sets
  `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_hComMulWordOfHCom2OT_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_hComMulWordOfHCom2OT_execCut`: uniform closed
  strict-PPT output-law certificates (`IsPPT encBool`) for both untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4–5.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing Turing.MultiTapeTM

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): `hComMulOfHCom2OTSource control` restricted to
environments whose total `WordInterface.requestCost` is bounded by a polynomial-time computable
function of `(1^κ, z)` regardless of oracle replies (#10521, #5293). Depending only on `Z`, this
source profile excludes feedback amplification against echo-doubling adversaries without referencing
adversaries, simulators, protocols, or corruption sets. -/
noncomputable def hComMulOfHCom2OTExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R :=
  { hComMulOfHCom2OTSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fHComMulWord cap).toProtocol` at control port `control` (#10521). Excludes
simulators violating ideal-side `ExecCap` and supplies the target-side reply caps required by
`Computational.Witness.isPPT_ideal_exec`. -/
def hComMulExecCutTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR Q R :=
  Computational.Profile.execCut hcomMulPartyPort hcomMulBackPort control
    (fHComMulWord cap).toProtocol

/-- Library definition (no cited definition): `hComMulExecCutTarget cap control` with a trivial call
index `ℕ`, for call-indexed concrete emulation into the execution-capped target. Every admitted test
is strict PPT and carries `Computational.ExecCap` on the untruncated ideal execution (#10521). -/
def hComMulExecCutCallTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      Q R ℕ where
  adversary := (hComMulExecCutTarget cap control).Eligible control
  tester _ _ S C Z _ := (hComMulExecCutTarget cap control).Tests hcomMulPartyPort control S C Z

/-! ### 2. `cap`-independent `fHComMulWord` reply bounds and `ExecCap` -/

private theorem protocolCap_fHComMulWord (cap : ℕ → ℕ) {Q R : Type}
    {S : ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR Q R}
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort hcomMulIdealNetPort).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap hcomMulPartyPort hcomMulBackPort
      (fHComMulWord cap).toProtocol S C Z := by
  obtain ⟨B, hB, hZ⟩ := hcost
  refine ⟨fun e => 64 * B (e.secParam, e.aux) + 258, by realize_ppt,
    fun e State oracle sO s₀ hs₀ => ?_⟩
  exact repliesFitOn_of_fHComMulWord_empty (absorbAdversary C S Z e.secParam e.aux)
    hs₀ (hZ e.secParam e.aux) sO

/-- For an `AdversaryRequestCostBounded` strict-PPT simulator `S` and an environment `Z` of
polynomially bounded request cost, the untruncated ideal execution of
`(fHComMulWord cap).toProtocol` carries the full `Computational.ExecCap` for an arbitrary
`cap : ℕ → ℕ` (no computability or growth hypothesis on `cap`, and no
`SteadyAdversaryAdmissible` requirement on `S`). -/
theorem execCap_fHComMulWord_of_cost (cap : ℕ → ℕ) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR Q R}
    (hS : S.IsPPT hcomMulIdealNetPort control)
    (hScost : AdversaryRequestCostBounded hcomMulIdealNetPort control S)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomMulPartyPort hcomMulBackPort control
      (fHComMulWord cap).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost,
    protocolCap_fHComMulWord cap C Z
      (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hcomMulIdealNetPort control
        hScost C Z hcost)⟩

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment `Z` of
polynomially bounded request cost, the untruncated real execution of
`hComMulWordProtocolOfHCom2OT cap` carries the full `Computational.ExecCap` for an arbitrary
`cap : ℕ → ℕ` (no computability or growth hypothesis on `cap`, and requiring only
`AdversaryRequestCostBounded`, not `SteadyAdversaryAdmissible`) (#10521). -/
theorem execCap_hComMulWordProtocolOfHCom2OT_of_cost (cap : ℕ → ℕ) {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : A.IsPPT hComMulOfHCom2OTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComMulOfHCom2OTRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomMulPartyPort hComMulOfHCom2OTCompNetPort control
      (hComMulWordProtocolOfHCom2OT cap) A C Z := by
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary hcomMulPartyPort
    hComMulOfHCom2OTRealNetPort control hAcost C Z hcost
  obtain ⟨c₁, d₁, hfit⟩ := exists_repliesFitOn_of_hComMulWordProtocolOfHCom2OT_empty cap
  refine ⟨(hA.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost,
    fun e => 4 * B (e.secParam, e.aux) + 2 * e.secParam +
      c₁ * (4 * e.secParam + 26) ^ d₁ + 56,
    by realize_ppt, fun e State oracle sO s₀ hs₀ => ?_⟩
  exact hfit (absorbAdversary C A Z e.secParam e.aux) hs₀ (hZ e.secParam e.aux) sO

/-! ### 3. Cost-bounded OT hybrid closeness -/

private theorem close_hComMulWordOfHCom2OT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : HasPolyRequestCost hcomMulPartyPort control Z) :
    Computational.Close
      (exec (hComMulWordProtocolOfHCom2OT cap) A C Z)
      (exec (fHComMulWord cap).toProtocol (compSim (hComMulWordSimOfHCom2OT cap) A) C Z) := by
  intro draw hdraw
  obtain ⟨rc, hrcP, hZabs, hFits⟩ :=
    exists_polyReplyCap_hComMulWordOfHCom2OT hcap control hA C Z hZ hcost hdraw
  obtain ⟨rb, hrbP, hrcLe, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZabs hdraw rc hrcP
  let q : ℕ → ℕ := fun κ => 2 * (rb κ).env.steps
  have hqP : PolynomiallyBounded q := by
    have hsteps := hrbP.env_poly.steps_poly
    fun_prop
  refine negligible_of_le (negligible_hComMulOfHCom2OTErr hcapPoly hqP) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C
  · exact (advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact cap A hC Z κ z).trans
      (le_add_of_nonneg_right zero_le)
  · obtain ⟨Zq, hZq, hEq⟩ :=
      exec_eq_queryBounded_of_withinEnv (hrun κ).1 (hrcLe κ) ((hrun κ).2.2 z hz)
    have hEq1 : (exec (hComMulWordProtocolOfHCom2OT cap) (dummyAdversary 2 _ _) C
        (absorbAdversary C A Z) κ z).eval =
        (exec (hComMulWordProtocolOfHCom2OT cap) (dummyAdversary 2 _ _) C
          (fun _ _ => Zq) κ z).eval := by
      rw [exec_dummyAdversary, exec_dummyAdversary]
      exact hEq _ (hFits κ z hz).1
    have hEq2 : (exec (hComMulWordProtocolOfHCom2 cap) hComMulWordSlotSimOfOT C
        (absorbAdversary C A Z) κ z).eval =
        (exec (hComMulWordProtocolOfHCom2 cap) hComMulWordSlotSimOfOT C
          (fun _ _ => Zq) κ z).eval :=
      hEq _ (hFits κ z hz).2
    change advantage (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) C Z κ z ≤ _
    rw [advantage_compSim, add_comm]
    refine (advantage_triangle _ (hComMulWordProtocolOfHCom2 cap) _ _ hComMulWordSlotSimOfOT _
      C _ κ z).trans (add_le_add ?_
        (advantage_hComMulWordProtocolOfHCom2_compSim_le cap hComMulWordSlotSimOfOT C _ κ z))
    dsimp only [advantage]
    rw [hEq1, hEq2]
    exact advantage_hComMulWordProtocolOfHCom2OT_slotSim_le cap C (fun _ _ => Zq) κ (q κ) z hZq

/-! ### 4. Execution-capped witnesses and emulation -/

private theorem execCap_fHComMulWord_compSim_of_cost (cap : ℕ → ℕ)
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hcost : HasPolyRequestCost hcomMulPartyPort control Z) :
    Computational.ExecCap hcomMulPartyPort hcomMulBackPort control (fHComMulWord cap).toProtocol
      (compSim (hComMulWordSimOfHCom2OT cap) A) C Z := by
  refine ⟨((isPPT_compSim_hComMulWordSimOfHCom2OT hcap hA.2).liftAdversary
      (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost, ?_⟩
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (hComMulWordSimOfHCom2OT cap) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fHComMulWord cap C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hcomMulIdealNetPort
      hComMulOfHCom2OTRealNetPort
      (steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT hcap).requestCostBounded
      C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfHCom2OTRealNetPort control
        hA.2.requestCostBounded C Z hcost))

/-- Intermediate step of `#1212` (two-party, static-corruption, pull-based word-port UC over
ideal `(fHCom2Word, fot Bool)` with inline authenticated channels, restricting adversaries to
`SteadyAdversaryAdmissible` `#5293` and environments to `HasPolyRequestCost` `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]):
concrete `Computational.Witness` for `hComMulWordProtocolOfHCom2OT cap` realizing
`(fHComMulWord cap).toProtocol` from `hComMulOfHCom2OTExecCutSource control` into
`hComMulExecCutTarget cap control` for every `hComMulOfHCom2OTExecCutSource`-eligible adversary
`A`. -/
theorem hComMulWordOfHCom2OT_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTExecCutSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control
      (hComMulOfHCom2OTExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) where
  eligible := ⟨isPPT_compSim_hComMulWordSimOfHCom2OT hcap hA.2, trivial⟩
  carry C Z hTests :=
    ⟨hTests.1, execCap_fHComMulWord_compSim_of_cost cap hcap control hA C Z hTests.2⟩
  close C Z hTests :=
    close_hComMulWordOfHCom2OT_of_cost hcap hcapPoly control hA C Z hTests.1 hTests.2

/-- Intermediate step of `#1212` (same model boundary over ideal `(fHCom2Word, fot Bool)` with
`HasPolyRequestCost` `#10521` and `SteadyAdversaryAdmissible` `#5293`; not ITM UC
[Canetti2020]): dummy-adversary specialization of
`hComMulWordOfHCom2OT_execCut_admissible_witness`, certifying `hComMulWordSimOfHCom2OT cap`
into `hComMulExecCutTarget`. -/
theorem hComMulWordOfHCom2OT_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomMulPartyPort hComMulOfHCom2OTRealNetPort
      (hComMulOfHCom2OTExecCutSource hComMulOfHCom2OTRealNetPort)
      (hComMulExecCutTarget cap hComMulOfHCom2OTRealNetPort)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR)
      (hComMulWordSimOfHCom2OT cap) where
  eligible := ⟨hComMulWordSimOfHCom2OT_isPPT hcap, trivial⟩
  carry C Z hTests :=
    ⟨hTests.1, execCap_fHComMulWord_of_cost cap (hComMulWordSimOfHCom2OT_isPPT hcap)
      (steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT hcap).requestCostBounded C Z hTests.2⟩
  close C Z hTests :=
    (close_hComMulWordOfHCom2OT_of_cost hcap hcapPoly hComMulOfHCom2OTRealNetPort
      hComMulOfHCom2OTSource_eligible_dummy C Z hTests.1 hTests.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate step of `#1212` (two-party, static-corruption, pull-based word-port UC over
ideal `(fHCom2Word, fot Bool)`, restricted to `SteadyAdversaryAdmissible` `#5293` adversaries and
`HasPolyRequestCost` `#10521` environments; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fHComMulWord cap).toProtocol` by `hComMulWordProtocolOfHCom2OT cap` from
`hComMulOfHCom2OTExecCutSource control` into `hComMulExecCutTarget cap control` across all static
corruption sets `C : Finset (Fin 2)`. -/
theorem hComMulWordOfHCom2OT_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulOfHCom2OTExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol :=
  fun _ hA => ⟨_, hComMulWordOfHCom2OT_execCut_admissible_witness hcap hcapPoly control hA⟩

/-! ### 5. Uniform strict-PPT closed execution laws -/

/-- Untruncated closed ideal execution `exec (fHComMulWord cap).toProtocol S C Z` is uniformly
strict-PPT (`IsPPT encBool`) for every `hComMulOfHCom2OTExecCutSource`-admitted `(A, C, Z)`
and arbitrary `ComputableInPolyTime` capacity schedule `cap`, without requiring `PolynomiallyBounded
cap` (#10521). -/
theorem isPPT_ideal_exec_hComMulWordOfHCom2OT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hTests : (hComMulOfHCom2OTExecCutSource control).Tests hcomMulPartyPort control A C Z) :
    IsPPT encBool fun κ z =>
      exec (fHComMulWord cap).toProtocol (compSim (hComMulWordSimOfHCom2OT cap) A) C Z κ z :=
  let hCap := execCap_fHComMulWord_compSim_of_cost cap hcap control hA C Z hTests.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (fHComMulWord_isPPT hcap).toProtocol
    (isPPT_compSim_hComMulWordSimOfHCom2OT hcap hA.2) hTests.1 C hCap.1 hCap.2

/-- Untruncated closed real execution `exec (hComMulWordProtocolOfHCom2OT cap) A C Z` is uniformly
strict-PPT (`IsPPT encBool`) for every `hComMulOfHCom2OTExecCutSource`-admitted `(A, C, Z)`
and arbitrary `ComputableInPolyTime` capacity schedule `cap`, without requiring `PolynomiallyBounded
cap` (#10521). -/
theorem isPPT_real_exec_hComMulWordOfHCom2OT_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hTests : (hComMulOfHCom2OTExecCutSource control).Tests hcomMulPartyPort control A C Z) :
    IsPPT encBool fun κ z => exec (hComMulWordProtocolOfHCom2OT cap) A C Z κ z :=
  let hCap := execCap_hComMulWordProtocolOfHCom2OT_of_cost cap hA.1 hA.2.requestCostBounded
    C Z hTests.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomMulIn)
    (hComMulWordProtocolOfHCom2OT_isPPT hcap) hA.1 hTests.1 C hCap.1 hCap.2

end Cslib.Crypto.Protocols.UC
