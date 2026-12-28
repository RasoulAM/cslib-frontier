/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutProtocolBridge
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Tactic.EncLen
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
  `execCap_fHComMulWord_of_cost` (publicly re-exported from `HComMulWordExecCut`) and
  `exists_repliesFitOn_of_hComMulWordProtocolOfHCom2OT_empty` establish `cap`-independent reply
  bounds along any cost-bounded trace, `execCap_hComMulWordProtocolOfHCom2OT_of_cost` holds for
  every capacity schedule `cap : ℕ → ℕ` without any computability or growth hypothesis on `cap`,
  and requires only `AdversaryRequestCostBounded`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2OTExecCutSource`: simulator-independent source profile
  combining `SteadyAdversaryAdmissible` adversaries with `HasPolyRequestCost` environments (paired
  with `hComMulExecCutTarget` and `hComMulExecCutCallTarget`, publicly re-exported from
  `HComMulWordExecCut`).

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_hComMulWordProtocolOfHCom2OT_of_cost`: real-side
  `Computational.ExecCap` for any `Adversary.IsPPT` and `AdversaryRequestCostBounded` adversary
  over arbitrary `cap : ℕ → ℕ` (paired with ideal-side `execCap_fHComMulWord_of_cost`, publicly
  re-exported from `HComMulWordExecCut`).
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

/-! ### 2. `cap`-independent `hComMulWordProtocolOfHCom2OT` `ExecCap` -/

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

private theorem cap_eval_le_of_poly {cap : EnvParam → ℕ} {c d κ rc₀ auxLen : ℕ}
    (hcd : ∀ x, (encUnary (cap x)).length ≤ c * ((encEnvParam x).length + 1) ^ d)
    {z : List Bool} (hz : z.length ≤ auxLen) :
    cap ⟨κ, rc₀, z⟩ ≤ c * (4 * κ + 4 * rc₀ + 2 * auxLen + 17) ^ d := by
  have hle : (encEnvParam ⟨κ, rc₀, z⟩).length + 1 ≤ 4 * κ + 4 * rc₀ + 2 * auxLen + 17 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  have hcap : cap ⟨κ, rc₀, z⟩ ≤ c * ((encEnvParam ⟨κ, rc₀, z⟩).length + 1) ^ d := by
    simpa only [encUnary_apply, List.length_replicate] using hcd ⟨κ, rc₀, z⟩
  exact hcap.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle d))

private theorem exists_polyReplyCap_hComMulWordOfHCom2OT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ rc : ℕ → ℕ, PolynomiallyBounded rc ∧
      (absorbAdversary C A Z).IsPPT hcomMulPartyPort hComMulOfHCom2OTRealNetPort ∧
      ∀ κ z, z ∈ (draw κ).eval.support →
        (∀ s ∈ (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).init.eval.support,
          RunFits (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort)
            (fun q st => Machine.closeEval
              (((corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).handle q).run st))
            (rc κ) (absorbAdversary C A Z κ z) s) ∧
        (∀ s ∈ (execMachine (hComMulWordProtocolOfHCom2 cap)
            hComMulWordSlotSimOfOT κ C).init.eval.support,
          RunFits (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort)
            (fun q st => Machine.closeEval
              (((execMachine (hComMulWordProtocolOfHCom2 cap)
                hComMulWordSlotSimOfOT κ C).handle q).run st))
            (rc κ) (absorbAdversary C A Z κ z) s) := by
  let Zabs := absorbAdversary C A Z
  have hcostAbs := hasPolyRequestCost_absorbAdversary hcomMulPartyPort
    hComMulOfHCom2OTRealNetPort control hA.2.requestCostBounded C Z hcost
  have hZabs : Zabs.IsPPT hcomMulPartyPort hComMulOfHCom2OTRealNetPort :=
    hZ.absorbAdversary_of_reachable hA.1 C
      ((hA.1.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost)
  obtain ⟨rb₀, hrb₀, _, hrun₀⟩ := Computational.exists_polyRuntimeSchedule hZabs hdraw (fun _ => 0)
    (.const 0)
  obtain ⟨cap₁, hcap₁P, hfit₁⟩ := ((hComMulWordProtocolOfHCom2OT_isPPT hcap).corruptRouter
    (WordPort.computable_partyIndex hcomMulIn)).replyCapOn_of_cost C Zabs hcostAbs
  have hS₀adm := steadyAdversaryAdmissible_hComMulWordSlotSimOfOT
  obtain ⟨certS₀, _⟩ := hS₀adm.steady
  have hS₀ppt : hComMulWordSlotSimOfOT.IsPPT
      hComMulOfHCom2RealNetPort hComMulOfHCom2OTRealNetPort := ⟨certS₀⟩
  obtain ⟨capS₀, hcapS₀P, hfitS₀⟩ :=
    (hS₀ppt.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Zabs hcostAbs
  have hcostAbs2 := hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfHCom2RealNetPort
    hComMulOfHCom2OTRealNetPort hS₀adm.requestCostBounded C Zabs hcostAbs
  obtain ⟨cap₂, hcap₂P, hfit₂⟩ := ((hComMulWordProtocolOfHCom2_isPPT hcap).corruptRouter
    (WordPort.computable_partyIndex hcomMulIn)).replyCapOn_of_cost C _ hcostAbs2
  obtain ⟨c₂, d₂, hcd₂⟩ := hcap₂P.polyBounded_length.exists_le
  let L₂ : ℕ → ℕ := fun κ => c₂ * (4 * κ + 4 * 0 + 2 * (rb₀ κ).auxLen + 17) ^ d₂
  obtain ⟨c₁, d₁, hcd₁⟩ := hcap₁P.polyBounded_length.exists_le
  obtain ⟨cS₀, dS₀, hcdS₀⟩ := hcapS₀P.polyBounded_length.exists_le
  let rc : ℕ → ℕ := fun κ =>
    max (c₁ * (4 * κ + 4 * 0 + 2 * (rb₀ κ).auxLen + 17) ^ d₁)
      (cS₀ * (4 * κ + 4 * L₂ κ + 2 * (rb₀ κ).auxLen + 17) ^ dS₀)
  have hrcP : PolynomiallyBounded rc := by
    have haux := hrb₀.auxLen_poly
    fun_prop
  refine ⟨rc, hrcP, hZabs, fun κ z hz => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · exact RunFits.of_repliesFitOn_empty
      ((hfit₁ ⟨κ, 0, z⟩ _ (fun _ _ => pure (default, ())) () s hs).mono_cap
        ((cap_eval_le_of_poly hcd₁ ((hrun₀ κ).2.2 z hz)).trans (le_max_left _ _)))
  · have hz₀ : z.length ≤ (rb₀ κ).auxLen := (hrun₀ κ).2.2 z hz
    obtain ⟨hsA, hsP⟩ := mem_support_execMachine_init hs
    have hfit2_rf := RunFits.of_sample_bind (RunFits.of_repliesFitOn_empty
      ((hfit₂ ⟨κ, 0, z⟩ _ (fun _ _ => pure (default, ())) () s.2 hsP).mono_cap
        (cap_eval_le_of_poly hcd₂ hz₀))) s.1 hsA
    rw [← bind_pure_comp] at hfit2_rf
    exact RunFits.of_comp_reachable
      ((hfitS₀ ⟨κ, L₂ κ, z⟩ _ _ s.2 s.1 hsA).mono_cap
        ((cap_eval_le_of_poly hcdS₀ hz₀).trans (le_max_right _ _)))
      (RunFits.of_bind hfit2_rf).1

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
    ⟨hTests.1, execCap_fHComMulWord_of_cost cap (isPPT_compSim_hComMulWordSimOfHCom2OT hcap hA.2)
      ((steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT hcap).requestCostBounded.compSim
        hA.2.requestCostBounded) C Z hTests.2⟩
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
  let hCap := execCap_fHComMulWord_of_cost cap (isPPT_compSim_hComMulWordSimOfHCom2OT hcap hA.2)
    ((steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT hcap).requestCostBounded.compSim
      hA.2.requestCostBounded) C Z hTests.2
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
