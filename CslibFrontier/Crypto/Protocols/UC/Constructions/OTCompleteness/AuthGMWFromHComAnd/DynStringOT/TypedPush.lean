/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.DynStringOT.Budgets
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Push-Semantics (`UC.TypedPush`) Lift of Dynamic Multi-Session String OT

This module lifts the dynamic multi-session fixed-length string OT protocol
`dynStringOTProtocol SID len` (`DynStringOT`) into the statically typed three-role
pull-to-push embedding `UC.TypedPush.ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`). All definitions and theorems are original library infrastructure (no cited
quantitative theorem, zero hardness assumptions). Network, hybrid, and simulator aliases and tight
simulator and reachable-run budgets live in `DynStringOT.Budgets` and are publicly re-exported here.

## Summary

1. **Tight budgets and completion (from `DynStringOT.Budgets` and shared modules):**
   reuses uniform total-call budget `2` for `stringOTProtocol len` (`StringOT.Protocol`) and
   `dynStringOTProtocol SID len` (`DynStringOT`), `4` external queries for `stringOTSim len`
   (`StringOT.Concrete`), generic `0`-init composition and zero-overhead absorption cost bounds for
   `dynMultiSessionHybrid` (`DynStringOT`), and re-exports `8` total calls and `4` external queries
   for `dynStringOTHybSim SID len` (`tA * 4` composed with `A`), reachable-run sampling budgets,
   and zero timeout probability at `ucPullBridgeFuel bZ tA` (real) and
   `ucPullBridgeFuel bZ (tA * 4)` (hybrid ideal).
2. **Concrete and asymptotic hybrid-hop lift (`dynStringOTProtocol` vs. `dynFixedLenOTHybrid`):**
   exact `PMF (Option Bool)` equality when `0 ∈ C ∨ 1 ∉ C` (covering `∅`, `{0}`, `{0, 1}`) from
   external-query bounds on `Z` and `A` alone (no separate absorbed-query bound), concrete sampled
   `Game.advantage` and pointwise `CloseTo` (TV distance on `PMF (Option Bool)`, including `none`)
   bounded by `(qAbs + 1) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all `C` (including `C = {1}`) under an
   external-query bound `ProbOracleComp.IsQueryBounded` on `absorbAdversary C A Z κ z`, concrete
   `Game.IndistinguishableWithin` on `ucTypedPushGame`, and unconditional `Computational.Close`
   (with no `IsPPT` or hardness premise).
3. **End-to-end multi-session lifts (`(fotFixedLen len).multiSession SID`):**
   * `realizesWithin_dynStringOT_of_fot`: concrete call-bounded `RealizesWithin` for
     `dynStringOTProtocol SID len` realizing `(fotFixedLen len).multiSession SID` for every `len`,
     chaining the `8`-bounded `dynStringOTHybSim SID len` with
     `realizesWithin_dynMultiSession_of_pure` (simulator overhead
     `(compSimPoly 1).comp (Polynomial.X + compSimPoly 8)` and error
     `((absorbPoly pZ pA).eval κ + 1) • (2 : ℝ≥0)⁻¹ ^ (κ + 1)`).
   * `dynStringOT_typedPush_of_emulatesWithin` and `dynStringOT_typedPush_of_emulates`:
     `len`-unconditional `ucTypedPushSystem` lifts via `TypedPush.typedPush_of_emulatesWithin` and
     `TypedPush.typedPush_of_emulates`.
4. **Honest completeness and sharp fuel threshold:**
   * `dynStringOTHonestEnv` (`bZ = stringOTCount len κ + 5` calls) achieves probability-`1`
     delivery in `UC.TypedPush` (via `SSP.eval_run_parFinLazy_tagDynSessionProg`) with exact
     threshold `4 * N + 14 < 4 * N + 15 ≤ ucPullBridgeFuel (N + 5) 1 = 4 * N + 21`
     (`dynStringOT_typedPush_honest_threshold`): every `fuel ≤ 4 * N + 14` times out with
     `PMF.pure none` and advantage `1`, while every `fuel ≥ 4 * N + 15` outputs
     `PMF.pure (some true)` and advantage `0` against a sufficiently fueled hybrid-ideal run.

## Scope and model boundary

* **Embedded pull-bridge `UC.TypedPush`, not native push or ITM UC:** quantifies strictly over
  `ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native
  `PushComponent` or `EnvComponent` machines; no equivalence with [Canetti2020] ITM UC (in
  particular Theorem 22) is claimed.
* **Statistical call-bounded model (no `WordPort`, `IsPPT`, `Profile.execCut`, or `EmulatesOn`):**
  `DynStringOT.lean` is purely statistical and call-bounded (computationally unbounded local
  computation and `noncomputable` simulator `stringOTSim`), so no `WordPort`, strict-PPT,
  `Computational.Profile.execCut`, or `Computational.EmulatesOn` certificate is established here.
  (A separate word-state computational formalization of dynamic multi-session string OT lives in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynWordRealize.lean` and is not lifted
  by this module.)
* **Fixed two parties, depth-1 dynamic SIDs, static corruption, inline authenticated channel:**
  inherits `stringOTHybrid`'s inline `0 → 1` ciphertext channel (`readCipher` / `deliverCipher`),
  static corruption `C : Finset (Fin 2)` shared across all sessions, and explicit external-query
  and scheduler-fuel budgets (`ucPullBridgeFuel`).
* **End-to-end `F.multiSession SID` simulator:** because `dynMultiSessionSim` is private in
  `DynStringOT.lean`, the end-to-end theorems targeting `(fotFixedLen len).multiSession SID` reuse
  `realizesWithin_dynMultiSession_of_pure` and `realizes_dynStringOT_of_fot` directly (yielding
  existential polynomial-call-bounded simulators via `typedPush_of_emulatesWithin` and
  `typedPush_of_emulates`), while the hybrid-hop theorems targeting `dynFixedLenOTHybrid SID len`
  use the explicit simulator `compSim (dynStringOTHybSim SID len) A`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DynStringOTExecSpec`,
  `Cslib.Crypto.Protocols.UC.dynStringOTDeliverSubLoop`,
  `Cslib.Crypto.Protocols.UC.dynStringOTHonestEnv`: honest completeness environment inside a
  chosen outer session `sid : SID`.

## Main results

* `eval_run_dynStringOT_hyb_typedPush_of_not_corruptReceiver`,
  `advantage_dynStringOT_hyb_typedPush_le`, `closeTo_run_dynStringOT_hyb_typedPush_le`,
  `dynStringOT_hyb_typedPush_indistinguishableWithin`, `dynStringOT_hyb_typedPush_close`:
  hybrid-hop `UC.TypedPush` security.
* `realizesWithin_dynStringOT_of_fot`, `dynStringOT_typedPush_of_emulatesWithin`,
  `dynStringOT_typedPush_of_emulates`: end-to-end multi-session lifts.
* `isQueryBounded_dynStringOTHonestEnv`, `hasMinDummySteps_dynStringOTHonestEnv`,
  `eval_exec_dynStringOTHonestEnv`, `eval_run_dynStringOT_typedPush_honest_complete`,
  `dynStringOT_typedPush_honest_threshold`: honest completeness and sharp fuel threshold.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and multi-session
  composition (background context only).
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]: multi-session
  extension `IdealFunctionality.multiSession` (background context only).
* [G. Brassard, C. Crépeau, J.-M. Robert, *All-or-Nothing Disclosure of
  Secrets*][BrassardCrepeauRobert1987] and [C. Crépeau, *Equivalence between Two Flavours of
  Oblivious Transfers*][Crepeau1988]: bit-OT-to-string-OT background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Crypto Cslib.Probability
open TypedPush (ucTypedPushSystem ucTypedPushGame ucPullBridgeFuel HasMinDummySteps pushProbeEnv)
open scoped NNReal

/-! ### 1. Concrete and asymptotic hybrid-hop `UC.TypedPush` lift -/

section HybridLift

private theorem advantage_dynStringOT_hyb_le (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {qAbs : ℕ}
    (habs : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) qAbs) :
    advantage (dynStringOTProtocol SID len) (dynFixedLenOTHybrid SID len)
      A (compSim (dynStringOTHybSim SID len) A) C Z κ z ≤
      if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C then 0
      else ((qAbs + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  have hd := isCostBounded_absorbDynHybrid_dynMultiSession SID (C := C)
    (absorbAdversary C A Z) κ z 0 habs
  have hrew : advantage (dynStringOTProtocol SID len) (dynFixedLenOTHybrid SID len)
      A (compSim (dynStringOTHybSim SID len) A) C Z κ z =
      advantage (dynStringOTProtocol SID len) (dynFixedLenOTHybrid SID len)
        (dummyAdversary 2 _ _) (dynStringOTHybSim SID len) C (absorbAdversary C A Z) κ z := by
    simp only [advantage, exec_eq_exec_dummy _ A, exec_compSim]
  rw [hrew]
  refine (advantage_composeDyn_le_sum_of_costBounded
    (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
    (stringOTProtocol len) (fotFixedLen len).toProtocol (stringOTSim len)
    C (absorbAdversary C A Z) κ z hd).trans ?_
  split_ifs with hC
  · refine (Finset.sum_le_sum fun _ _ => ?_).trans_eq Finset.sum_const_zero
    simp only [advantage, eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC,
      Game.advantage_self, le_rfl]
  · refine (Finset.sum_le_sum fun _ _ => advantage_stringOT_dummy_le len C _ κ z).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact `PMF (Option Bool)` equality and zero timeout for `dynStringOTProtocol SID len` against
`dynFixedLenOTHybrid SID len` with `compSim (dynStringOTHybSim SID len) A` whenever
`0 ∈ C ∨ 1 ∉ C` (covering `∅`, `{0}`, and `{0, 1}`), given external-query bounds on `Z` and `A`
and matching fuel thresholds. -/
theorem eval_run_dynStringOT_hyb_typedPush_of_not_corruptReceiver
    (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 4) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ) z fuel₁).eval =
      (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
        (compSim (dynStringOTHybSim SID len) A) C Z κ) z fuel₂).eval ∧
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
      z fuel₁).eval none = 0 ∧
    (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
      (compSim (dynStringOTHybSim SID len) A) C Z κ) z fuel₂).eval none = 0 := by
  have hS := isExtQueryBounded_compSim_dynStringOTHybSim SID len hA
  have habs : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) (max tA 1 * bZ) :=
    Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ
  refine ⟨?_, TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ hS hfuel₂⟩
  rw [TypedPush.eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ _ C Z κ z hZ hS hfuel₂]
  have hle := advantage_dynStringOT_hyb_le SID len A C Z κ z habs
  simp only [hC, ↓reduceIte] at hle
  rw [Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)]

/-- Concrete sampled `UC.TypedPush` advantage bound for `dynStringOTProtocol SID len` vs.
`dynFixedLenOTHybrid SID len` with `compSim (dynStringOTHybSim SID len) A`: `0` when
`0 ∈ C ∨ 1 ∉ C`, and at most `(qAbs + 1) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all `C`. -/
theorem advantage_dynStringOT_hyb_typedPush_le (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (draw : Computational.Sampler) (κ : ℕ)
    {bZ fuel₁ fuel₂ : List Bool → ℕ} {tA qAbs : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (habs : ∀ z ∈ (draw κ).eval.support,
      ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) qAbs)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (tA * 4) ≤ fuel₂ z) :
    Game.advantage
      (Computational.sampled (fun k z => TypedPush.exec
        (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z k) z (fuel₁ z)) draw κ)
      (Computational.sampled (fun k z => TypedPush.exec
        (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
          (compSim (dynStringOTHybSim SID len) A) C Z k) z (fuel₂ z)) draw κ) ≤
      if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C then 0
      else ((qAbs + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  have hS := isExtQueryBounded_compSim_dynStringOTHybSim SID len hA
  have hR : Computational.sampled (fun k z => TypedPush.exec
      (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z k) z (fuel₁ z)) draw κ =
      (draw κ).eval.bind fun z => (exec (dynStringOTProtocol SID len) A C Z κ z).eval :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      TypedPush.eval_exec_ucTypedPushSystem _ A C Z κ z (hZ z hz) hA (hfuel₁ z hz)
  have hI : Computational.sampled (fun k z => TypedPush.exec
      (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
        (compSim (dynStringOTHybSim SID len) A) C Z k) z (fuel₂ z)) draw κ =
      (draw κ).eval.bind fun z =>
        (exec (dynFixedLenOTHybrid SID len) (compSim (dynStringOTHybSim SID len) A) C Z κ z).eval :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      TypedPush.eval_exec_ucTypedPushSystem _ _ C Z κ z (hZ z hz) hS (hfuel₂ z hz)
  rw [hR, hI]
  exact Game.advantage_bind_le_of_support _ _ _ fun z hz =>
    advantage_dynStringOT_hyb_le SID len A C Z κ z (habs z hz)

/-- Pointwise total-variation-distance (`CloseTo`) bound on `PMF (Option Bool)` (timeouts included)
for `dynStringOTProtocol SID len` vs. `dynFixedLenOTHybrid SID len` with
`compSim (dynStringOTHybSim SID len) A`. -/
theorem closeTo_run_dynStringOT_hyb_typedPush_le (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA qAbs fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (habs : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) qAbs)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 4) ≤ fuel₂) :
    CloseTo
      (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ) z fuel₁).eval
      (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
        (compSim (dynStringOTHybSim SID len) A) C Z κ) z fuel₂).eval
      (if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C then 0
        else ((qAbs + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have hS := isExtQueryBounded_compSim_dynStringOTHybSim SID len hA
  rw [TypedPush.eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ _ C Z κ z hZ hS hfuel₂]
  have hcl := CloseTo.map (Game.closeTo_iff_advantage_le.mpr
    (advantage_dynStringOT_hyb_le SID len A C Z κ z habs)) some
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C
  · simpa only [hC, ↓reduceIte, ENNReal.coe_zero] using hcl
  · simpa only [hC, ↓reduceIte, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat, ENNReal.coe_natCast] using hcl

/-- Concrete `Game.IndistinguishableWithin` on `ucTypedPushGame` for `dynStringOTProtocol SID len`
vs. `dynFixedLenOTHybrid SID len` with `compSim (dynStringOTHybSim SID len) A` over arbitrary
`{Resource : Type*}` and `Within`. -/
theorem dynStringOT_hyb_typedPush_indistinguishableWithin (SID : Type) [DecidableEq SID]
    (len : ℕ → ℕ) {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    {Within : ℕ → Resource →
      UCTest 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R → Prop}
    {qAbs : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ProbOracleComp.IsQueryBounded (absorbAdversary test.corrupted A test.env κ test.aux)
          (qAbs κ r) ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * 4) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (dynStringOTProtocol SID len) A fuel₁)
      (ucTypedPushGame (dynFixedLenOTHybrid SID len) (compSim (dynStringOTHybSim SID len) A) fuel₂)
      Within
      (fun κ r => ((qAbs κ r + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  TypedPush.ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      obtain ⟨_, _, _, _, habs, _, _⟩ := hsuff κ r test hw
      refine (advantage_dynStringOT_hyb_le SID len A test.corrupted test.env κ test.aux habs).trans
        ?_
      split_ifs
      · exact zero_le
      · exact le_rfl)
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, _, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, _, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, tA * 4, hZ, isExtQueryBounded_compSim_dynStringOTHybSim SID len hA, hf₂⟩)

/-- Unconditional `Computational.Close` (no `IsPPT` or hardness premise) between the embedded
`ucTypedPushSystem` executions of `dynStringOTProtocol SID len` and `dynFixedLenOTHybrid SID len`
with `compSim (dynStringOTHybSim SID len) A`, for any polynomially call-bounded `Z` and `A`
and any shared fuel meeting `ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 4)`. -/
theorem dynStringOT_hyb_typedPush_close (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    {pA pZ : Polynomial ℕ} (hA : A.PolyBounded pA)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (hZ : Z.PolyBounded pZ) {fuel : ℕ → List Bool → ℕ}
    (hfuel : ∀ κ z, ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 4) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
        z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
        (compSim (dynStringOTHybSim SID len) A) C Z κ) z (fuel κ z)) := by
  have hneg : Negligible fun κ =>
      ((absorbPoly pZ pA).eval κ + 1 : ℕ) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
    have hbase : Negligible fun κ => (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
      simpa only [one_div, inv_pow] using
        Crypto.negligible_inv_two_pow_of_le (fun κ => Nat.le_succ κ)
    exact hbase.polynomiallyBounded_mul (by fun_prop)
  have hpull : Computational.Close
      (exec (dynStringOTProtocol SID len) A C Z)
      (exec (dynFixedLenOTHybrid SID len) (compSim (dynStringOTHybSim SID len) A) C Z) := by
    intro draw _
    refine negligible_of_le hneg fun κ => ?_
    refine Game.advantage_bind_le_of_support _ _ _ fun z _ => ?_
    refine (advantage_dynStringOT_hyb_le SID len A C Z κ z
      ((absorbAdversary_polyBounded C hA hZ κ z).of_le fun q => by cases q <;> simp)).trans ?_
    split_ifs
    · exact zero_le
    · exact le_rfl
  exact TypedPush.typedPush_of_close hpull
    (fun κ z => (hZ κ z).of_le fun q => by cases q <;> simp)
    (fun κ => (hA κ C).isExtQueryBounded)
    (fun κ => isExtQueryBounded_compSim_dynStringOTHybSim SID len
      (hA κ C).isExtQueryBounded)
    (fun κ z => le_trans (by dsimp only [ucPullBridgeFuel]; nlinarith) (hfuel κ z)) hfuel

end HybridLift

/-! ### 2. End-to-end multi-session `UC.TypedPush` lifts -/

section MultiSessionLift

/-- Concrete unconditional `RealizesWithin` for `dynStringOTProtocol SID len` realizing
`(fotFixedLen len).multiSession SID`, chaining the `8`-bounded hybrid-hop simulator
`dynStringOTHybSim SID len` with `realizesWithin_dynMultiSession_of_pure`. -/
theorem realizesWithin_dynStringOT_of_fot (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :
    RealizesWithin (dynStringOTProtocol SID len) ((fotFixedLen len).multiSession SID)
      ((compSimPoly 1).comp (Polynomial.X + compSimPoly 8))
      (fun pA pZ κ =>
        ((absorbPoly pZ pA).eval κ + 1) • (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have hHop : EmulatesDummyWithin (dynStringOTProtocol SID len) (dynFixedLenOTHybrid SID len) 8
      (fun pZ κ => (pZ.eval κ + 1) • (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
    refine ⟨dynStringOTHybSim SID len, fun κ C => by
        simpa only [Polynomial.eval_ofNat] using isBounded_dynStringOTHybSim SID len κ C,
      fun C Z pZ hZ κ z => ?_⟩
    have habs : ProbOracleComp.IsQueryBounded
        (absorbAdversary C (dummyAdversary 2 _ _) Z κ z) (pZ.eval κ) := by
      rw [absorbAdversary_dummy]
      exact (hZ κ z).of_le fun q => by cases q <;> simp
    have hle := advantage_dynStringOT_hyb_le SID len (dummyAdversary 2 _ _) C Z κ z habs
    simp only [advantage, exec_compSim, absorbAdversary_dummy] at hle
    refine hle.trans ?_
    dsimp only
    rw [nsmul_eq_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  have hMS := realizesWithin_dynMultiSession_of_pure (SID := SID) (fotFixedLen len)
    (fun κ _ => { msgLen := len κ }) fotFixedLenInput fotFixedLenBackdoor
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  simpa only [add_zero] using hHop.emulatesWithin.trans hMS

/-- Concrete end-to-end embedded `UC.TypedPush` lift of `realizesWithin_dynStringOT_of_fot`
directly against `(fotFixedLen len).multiSession SID`. -/
theorem dynStringOT_typedPush_of_emulatesWithin (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
        (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        SimPolyBound ((compSimPoly 1).comp (Polynomial.X + compSimPoly 8)) pA pS ∧
        ∀ (C : Finset (Fin 2))
          (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
            AdvQ AdvR)
          {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
            Game.advantage
              (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
                z fuel).eval
              (TypedPush.exec (ucTypedPushSystem ((fotFixedLen len).multiSession SID).toProtocol
                S C Z κ) z fuel).eval ≤
              ((absorbPoly pZ pA).eval κ + 1) • (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  TypedPush.typedPush_of_emulatesWithin (realizesWithin_dynStringOT_of_fot SID len) A hA

/-- Unconditional asymptotic embedded `UC.TypedPush` lift of `realizes_dynStringOT_of_fot` directly
against `(fotFixedLen len).multiSession SID`, for every length schedule `len : ℕ → ℕ`. -/
theorem dynStringOT_typedPush_of_emulates (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
        (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin 2))
            (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
              AdvQ AdvR),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
              Game.advantage
                (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
                  z fuel).eval
                (TypedPush.exec (ucTypedPushSystem ((fotFixedLen len).multiSession SID).toProtocol
                  S C Z κ) z fuel).eval ≤ ν κ :=
  TypedPush.typedPush_of_emulates (realizes_dynStringOT_of_fot SID len) A hA

end MultiSessionLift

/-! ### 3. Honest completeness and sharp fuel thresholds -/

section CompletenessAndSharpness

/-- Execution oracle specification for `dynStringOTProtocol SID len` against `dummyAdversary`. -/
abbrev DynStringOTExecSpec (SID : Type) :=
  execSpec 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
    (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
    (RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)

/-- Deliver inner dynamic `fot Bool` sessions `0, …, k - 1` inside outer session `sid`. -/
@[expose] def dynStringOTDeliverSubLoop (SID : Type) (sid : SID) :
    ℕ → ProbOracleComp (DynStringOTExecSpec SID) Unit
  | 0 => pure ()
  | k + 1 => do
    dynStringOTDeliverSubLoop SID sid k
    let _ ← queryAdv (n := 2) (In := SubSessionInput SID (OTInput (List Bool)))
      (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (AdvR := RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)
      (.inr (.sub sid (.inr (.sub k (.inr .deliver)))))
    return ()

/-- Honest-execution completeness environment for `dynStringOTProtocol SID len` inside outer
session `sid`: sender `0` submits `msgs`, receiver `1` submits `b`, the adversary delivers all
`stringOTCount len κ` inner bit-OT sessions, leaks via `readCipher`, delivers via `deliverCipher`,
and receiver `1` checks that its output equals `some (.delivered (msgs.select b))`. -/
@[expose] def dynStringOTHonestEnv (SID : Type) (len : ℕ → ℕ) (sid : SID)
    (msgs : OTMessages (List Bool)) (b : Bool) :
    Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR) :=
  fun κ _ => do
    let _ ← queryParty (n := 2) (In := SubSessionInput SID (OTInput (List Bool)))
      (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (AdvR := RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)
      0 ⟨sid, .send msgs⟩
    let _ ← queryParty (n := 2) (In := SubSessionInput SID (OTInput (List Bool)))
      (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (AdvR := RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)
      1 ⟨sid, .choose b⟩
    dynStringOTDeliverSubLoop SID sid (stringOTCount len κ)
    let _ ← queryAdv (n := 2) (In := SubSessionInput SID (OTInput (List Bool)))
      (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (AdvR := RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)
      (.inr (.sub sid (.inr (.outer .readCipher))))
    let _ ← queryAdv (n := 2) (In := SubSessionInput SID (OTInput (List Bool)))
      (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (AdvR := RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)
      (.inr (.sub sid (.inr (.outer .deliverCipher))))
    let out ← queryParty (n := 2) (In := SubSessionInput SID (OTInput (List Bool)))
      (Out := OTOutput (List Bool))
      (AdvQ := RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID))
      (AdvR := RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)
      1 ⟨sid, .query⟩
    return decide (out = some (.delivered (msgs.select b)))

private theorem isQueryBounded_dynDeliverLoop (SID : Type) (sid : SID) (k : ℕ) :
    OracleComp.IsQueryBounded (dynStringOTDeliverSubLoop SID sid k) k := by
  induction k with
  | zero => exact .pure _ 0
  | succ k ih =>
    exact ih.bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- Exact total-call (and external-query) budget `stringOTCount len κ + 5` for
`dynStringOTHonestEnv`. -/
theorem isQueryBounded_dynStringOTHonestEnv (SID : Type) (len : ℕ → ℕ) (sid : SID)
    (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (dynStringOTHonestEnv SID len sid msgs b κ z)
      (stringOTCount len κ + 5) :=
  let hq {q : (Fin 2 × SubSessionInput SID (OTInput (List Bool))) ⊕ _} {m : ℕ}
      {k : DynStringOTExecSpec SID q → ProbOracleComp (DynStringOTExecSpec SID) Bool}
      (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
      OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (m + 1) := by
    rw [Nat.add_comm]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hk
  hq fun _ => hq fun _ =>
    ((isQueryBounded_dynDeliverLoop SID sid (stringOTCount len κ)).bind fun _ =>
      hq fun _ => hq fun _ => hq fun _ => .pure _ 0).mono (by omega)

private theorem isCostBounded_dynHonestEnv (SID : Type) (len : ℕ → ℕ) (sid : SID)
    (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
      (dynStringOTHonestEnv SID len sid msgs b κ z) (4 * stringOTCount len κ + 14) := by
  let cost : ℕ ⊕ ((Fin 2 × SubSessionInput SID (OTInput (List Bool))) ⊕
      RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTFullNetQ SID)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1)))
  have hq {α : Type} {q : (Fin 2 × SubSessionInput SID (OTInput (List Bool))) ⊕ _} {m : ℕ}
      {k : DynStringOTExecSpec SID q → ProbOracleComp (DynStringOTExecSpec SID) α}
      (hk : ∀ r, OracleComp.IsCostBounded cost (k r) m) :
      OracleComp.IsCostBounded cost (ProbOracleComp.query q >>= k) (cost (Sum.inr q) + m) :=
    (OracleComp.IsCostBounded.query (cost := cost) (Sum.inr q)).bind hk
  have hloop (k : ℕ) :
      OracleComp.IsCostBounded cost (dynStringOTDeliverSubLoop SID sid k) (4 * k) := by
    induction k with
    | zero => exact .pure _ 0
    | succ k ih =>
      exact (ih.bind (m := 4) fun _ => hq fun _ => .pure _ 0).mono (by omega)
  exact (hq fun _ => hq fun _ =>
    (hloop (stringOTCount len κ)).bind (m := 10) fun _ =>
      hq fun _ => hq fun _ => hq fun _ => .pure _ 0).mono (by
        dsimp only [cost, Sum.elim_inr, Sum.elim_inl]
        omega)

/-- Exact `HasMinDummySteps` lower bound `4 * stringOTCount len κ + 14` for
`dynStringOTHonestEnv` under `UC.dummyAdversary`. -/
theorem hasMinDummySteps_dynStringOTHonestEnv (SID : Type) (len : ℕ → ℕ) (sid : SID)
    (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool) :
    HasMinDummySteps (dynStringOTHonestEnv SID len sid msgs b κ z)
      (4 * stringOTCount len κ + 14) := by
  have hloop : ∀ (k r : ℕ) (cont : Unit → ProbOracleComp (DynStringOTExecSpec SID) Bool),
      HasMinDummySteps (cont ()) r →
      HasMinDummySteps (dynStringOTDeliverSubLoop SID sid k >>= cont) (4 * k + r) := by
    intro k
    induction k with
    | zero => exact fun r cont hc => by simpa [dynStringOTDeliverSubLoop] using hc
    | succ k ih =>
      intro r cont hc
      simp only [dynStringOTDeliverSubLoop, bind_assoc, queryAdv]
      rw [show 4 * (k + 1) + r = 4 * k + (r + 4) by omega]
      exact ih (r + 4) _ fun _ => by
        change HasMinDummySteps (cont ()) (r + 4 - 4)
        simpa only [Nat.add_sub_cancel] using hc
  dsimp only [dynStringOTHonestEnv, queryParty, queryAdv]
  intro _ _
  have htail : HasMinDummySteps
      (ProbOracleComp.query (spec := DynStringOTExecSpec SID)
          (.inr (.inr (.sub sid (.inr (.outer .readCipher))))) >>= fun _ =>
        ProbOracleComp.query (spec := DynStringOTExecSpec SID)
          (.inr (.inr (.sub sid (.inr (.outer .deliverCipher))))) >>= fun _ =>
        ProbOracleComp.query (spec := DynStringOTExecSpec SID) (.inl (1, ⟨sid, .query⟩)) >>=
          fun out => pure (decide (out = some (OTOutput.delivered (msgs.select b))))) 10 :=
    fun _ _ _ => rfl
  change HasMinDummySteps (dynStringOTDeliverSubLoop SID sid (stringOTCount len κ) >>= _)
    (4 * stringOTCount len κ + 14 - 2 - 2)
  rw [show 4 * stringOTCount len κ + 14 - 2 - 2 = 4 * stringOTCount len κ + 10 by omega]
  exact hloop (stringOTCount len κ) 10 _ htail

private theorem absorb_dynStringOTHonestEnv (SID : Type) (len : ℕ → ℕ)
    (sid : SID) (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool) :
    absorbDynHybrid ∅ (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
      (dynStringOTHonestEnv SID len sid msgs b) κ z =
      OracleComp.interpret (SSP.tagDynSessionHandler SID
        (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
          (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) sid)
        (stringOTHonestEnv len msgs b κ z) := by
  let M := routeCorrupt ∅ (dynHybridWrap (NQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (NR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)) κ ∅))
  let s₀ : M.State := ()
  have hloop (k : ℕ) : M.runFrom (dynStringOTDeliverSubLoop SID sid k) s₀ =
      (fun a => (a, s₀)) <$> OracleComp.interpret (SSP.tagDynSessionHandler SID _ sid)
        (stringOTDeliverSubLoop k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [dynStringOTDeliverSubLoop, stringOTDeliverSubLoop, OracleComp.interpret_bind,
        show M.runFrom _ s₀ = _ from Machine.runFrom_bind M _ _ s₀, ih, bind_map_left, map_bind]
      refine bind_congr fun _ => ?_
      rw [show M.runFrom _ s₀ = _ from Machine.runFrom_bind M _ _ s₀, Machine.runFrom_query]
      uc_norm [M, s₀, routeCorrupt, routeNet, dynHybridWrap, hybridWrapWith, dynMultiSessionHybrid,
        SSP.tagDynSessionHandler, StateT.run, OracleComp.interpret_bind,
        OracleComp.interpret_query]
  have hparty i x : (M.handle (Sum.inl (i, ⟨sid, x⟩))).run s₀ = (fun a => (a, s₀)) <$>
      ProbOracleComp.query (spec := SSP.dynSessionSpec SID _) (sid, Sum.inl (i, x)) := by
    uc_norm [M, s₀, routeCorrupt, dynHybridWrap, hybridWrapWith, dynMultiSessionHybrid, StateT.run]
  have hnet (nq : StringOTNetQ) :
      (M.handle (Sum.inr (Sum.inr (DynNetQ.sub sid (Sum.inr (DynNetQ.outer nq)))))).run s₀ =
        (fun a => (Sum.inr (Sum.inr a), s₀)) <$> ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID _) (sid, Sum.inr (Sum.inr (DynNetQ.outer nq))) := by
    uc_norm [M, s₀, routeCorrupt, routeNet, dynHybridWrap, hybridWrapWith, dynMultiSessionHybrid,
      StateT.run]
  rw [show absorbDynHybrid ∅ _ _ κ z =
    ProbOracleComp.sample (pure s₀) >>= fun s => Prod.fst <$> M.runFrom _ s from rfl,
    ProbOracleComp.sample_pure, pure_bind]
  simp only [dynStringOTHonestEnv, stringOTHonestEnv, queryParty, queryAdv, Machine.runFrom_bind,
    Machine.runFrom_query, hparty, hnet, hloop, bind_map_left, map_bind, OracleComp.interpret_bind,
    OracleComp.interpret_pure, Machine.runFrom_pure, map_pure]
  rfl

/-- Pull-model honest-run completeness of `dynStringOTProtocol SID len` in outer session `sid`,
reusing `eval_exec_stringOTHonestEnv`. -/
theorem eval_exec_dynStringOTHonestEnv (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (sid : SID) (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool)
    (hm₀ : msgs.m₀.length = len κ) (hm₁ : msgs.m₁.length = len κ) :
    (exec (dynStringOTProtocol SID len) (dummyAdversary 2 _ _) ∅
      (dynStringOTHonestEnv SID len sid msgs b) κ z).eval = PMF.pure true := by
  rw [exec_composeDyn_dummy, absorb_dynStringOTHonestEnv, dynSessionRouter,
    SSP.eval_run_parFinLazy_tagDynSessionProg]
  simpa only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id] using eval_exec_stringOTHonestEnv len msgs b κ z hm₀ hm₁

/-- Honest-run completeness in `UC.TypedPush`: at any `fuel ≥ 4 * stringOTCount len κ + 15`
(and hence at `ucPullBridgeFuel (stringOTCount len κ + 5) 1 = 4 * stringOTCount len κ + 21`),
`dynStringOTProtocol SID len` delivers `msgs.select b` with probability `1`. -/
theorem eval_run_dynStringOT_typedPush_honest_complete (SID : Type) [DecidableEq SID]
    (len : ℕ → ℕ) (sid : SID) (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool)
    (hm₀ : msgs.m₀.length = len κ) (hm₁ : msgs.m₁.length = len κ)
    {fuel : ℕ} (hfuel : 4 * stringOTCount len κ + 15 ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) (dummyAdversary 2 _ _) ∅
      (dynStringOTHonestEnv SID len sid msgs b) κ) z fuel).eval = PMF.pure (some true) := by
  rw [TypedPush.eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ _ κ z
    (isCostBounded_dynHonestEnv SID len sid msgs b κ z)
    (Machine.isExtQueryBounded_id _) hfuel,
    eval_exec_dynStringOTHonestEnv SID len sid msgs b κ z hm₀ hm₁, PMF.pure_map]

/-- **Sharp scheduler-fuel threshold on `dynStringOTHonestEnv` (`C = ∅`):** letting
`N := stringOTCount len κ`, `dynStringOTHonestEnv` (`bZ = N + 5`) has exact threshold
`4 * N + 14 < 4 * N + 15 ≤ ucPullBridgeFuel (N + 5) 1 = 4 * N + 21`: every `fuel ≤ 4 * N + 14`
times out (`PMF.pure none`, advantage `1` vs. a sufficiently fueled `dynFixedLenOTHybrid` run with
`dynStringOTHybSim SID len`), while every `fuel ≥ 4 * N + 15` outputs `PMF.pure (some true)`
with advantage `0`. -/
theorem dynStringOT_typedPush_honest_threshold (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (sid : SID) (msgs : OTMessages (List Bool)) (b : Bool) (κ : ℕ) (z : List Bool)
    (hm₀ : msgs.m₀.length = len κ) (hm₁ : msgs.m₁.length = len κ) :
    (∀ fuel, fuel ≤ 4 * stringOTCount len κ + 14 →
      (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) (dummyAdversary 2 _ _) ∅
        (dynStringOTHonestEnv SID len sid msgs b) κ) z fuel).eval = PMF.pure none) ∧
    (∀ fuel, 4 * stringOTCount len κ + 15 ≤ fuel →
      (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) (dummyAdversary 2 _ _) ∅
        (dynStringOTHonestEnv SID len sid msgs b) κ) z fuel).eval = PMF.pure (some true)) ∧
    (∀ fuel fuel₂, fuel ≤ 4 * stringOTCount len κ + 14 →
      ucPullBridgeFuel (stringOTCount len κ + 5) 4 ≤ fuel₂ →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol SID len) (dummyAdversary 2 _ _) ∅
          (dynStringOTHonestEnv SID len sid msgs b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
          (dynStringOTHybSim SID len) ∅ (dynStringOTHonestEnv SID len sid msgs b) κ) z
          fuel₂).eval = 1) ∧
    (∀ fuel fuel₂, 4 * stringOTCount len κ + 15 ≤ fuel →
      ucPullBridgeFuel (stringOTCount len κ + 5) 4 ≤ fuel₂ →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol SID len) (dummyAdversary 2 _ _) ∅
          (dynStringOTHonestEnv SID len sid msgs b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
          (dynStringOTHybSim SID len) ∅ (dynStringOTHonestEnv SID len sid msgs b) κ) z
          fuel₂).eval = 0) := by
  have hle fuel (hf : fuel ≤ 4 * stringOTCount len κ + 14) :=
    TypedPush.eval_run_ucTypedPushSystem_dummy_eq_none (dynStringOTProtocol SID len) ∅
      (dynStringOTHonestEnv SID len sid msgs b) κ z
      (hasMinDummySteps_dynStringOTHonestEnv SID len sid msgs b κ z) hf
  have hge fuel (hf : 4 * stringOTCount len κ + 15 ≤ fuel) :=
    eval_run_dynStringOT_typedPush_honest_complete SID len sid msgs b κ z hm₀ hm₁ hf
  have hideal fuel₂ (hf₂ : ucPullBridgeFuel (stringOTCount len κ + 5) 4 ≤ fuel₂) :
      (TypedPush.exec (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
        (dynStringOTHybSim SID len) ∅ (dynStringOTHonestEnv SID len sid msgs b) κ) z
        fuel₂).eval = PMF.pure true := by
    have hZ : ProbOracleComp.IsQueryBounded (dynStringOTHonestEnv SID len sid msgs b κ z)
        (stringOTCount len κ + 5) :=
      (isQueryBounded_dynStringOTHonestEnv SID len sid msgs b κ z).of_le fun q => by
        cases q <;> simp
    have hS := isExtQueryBounded_dynStringOTHybSim SID len κ ∅
    have habs : ProbOracleComp.IsQueryBounded
        (absorbAdversary ∅ (dummyAdversary 2 _ _) (dynStringOTHonestEnv SID len sid msgs b) κ z)
        (stringOTCount len κ + 5) := by
      simpa only [absorbAdversary_dummy] using hZ
    have hEq := advantage_dynStringOT_hyb_le SID len (dummyAdversary 2 _ _) ∅
      (dynStringOTHonestEnv SID len sid msgs b) κ z habs
    simp only [advantage, Finset.notMem_empty, not_false_eq_true, or_true, ↓reduceIte,
      exec_dummyAdversary, exec_compSim, absorbAdversary_dummy] at hEq
    have hpull := Game.advantage_eq_zero_iff.mp (le_antisymm hEq zero_le)
    rw [TypedPush.eval_exec_ucTypedPushSystem _ _ ∅ _ κ z hZ hS hf₂, ← hpull,
      ← exec_dummyAdversary, eval_exec_dynStringOTHonestEnv SID len sid msgs b κ z hm₀ hm₁]
  refine ⟨hle, hge, fun fuel fuel₂ hf hf₂ => ?_, fun fuel fuel₂ hf hf₂ => ?_⟩
  · rw [TypedPush.eval_exec, hle fuel hf, PMF.pure_map, Option.getD_none, hideal fuel₂ hf₂,
      Game.advantage_comm, Game.advantage_pure_false, Game.succProbability]
    simp
  · rw [TypedPush.eval_exec, hge fuel hf, PMF.pure_map, hideal fuel₂ hf₂]
    exact Game.advantage_self _

end CompletenessAndSharpness

/-! ### 4. Inline non-vacuity and boundary witnesses -/

section Examples

-- Concrete `SID := ℕ, len := fun _ => 1, κ := 0` (`N = 11`, `bZ = 16`, threshold `58 < 59 <= 65`):
-- uniform budget `2`, timeout and advantage `1` at `58`, completion and advantage `0` at `59`.
private example :
    (dynStringOTProtocol ℕ (fun _ => 1) 0 ∅).IsBounded 2 ∧
      ucPullBridgeFuel (stringOTCount (fun _ => 1) 0 + 5) 1 = 65 ∧
      (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
        (dummyAdversary 2 _ _) ∅ (dynStringOTHonestEnv ℕ (fun _ => 1) 0 ⟨[false], [true]⟩ true)
        0) [] 58).eval = PMF.pure none ∧
      (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
        (dummyAdversary 2 _ _) ∅ (dynStringOTHonestEnv ℕ (fun _ => 1) 0 ⟨[false], [true]⟩ true)
        0) [] 59).eval = PMF.pure (some true) ∧
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
          (dummyAdversary 2 _ _) ∅ (dynStringOTHonestEnv ℕ (fun _ => 1) 0 ⟨[false], [true]⟩ true)
          0) [] 58).eval
        (TypedPush.exec (ucTypedPushSystem (dynFixedLenOTHybrid ℕ (fun _ => 1))
          (dynStringOTHybSim ℕ (fun _ => 1)) ∅
          (dynStringOTHonestEnv ℕ (fun _ => 1) 0 ⟨[false], [true]⟩ true) 0) []
          (ucPullBridgeFuel 16 4)).eval = 1 ∧
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
          (dummyAdversary 2 _ _) ∅ (dynStringOTHonestEnv ℕ (fun _ => 1) 0 ⟨[false], [true]⟩ true)
          0) [] 59).eval
        (TypedPush.exec (ucTypedPushSystem (dynFixedLenOTHybrid ℕ (fun _ => 1))
          (dynStringOTHybSim ℕ (fun _ => 1)) ∅
          (dynStringOTHonestEnv ℕ (fun _ => 1) 0 ⟨[false], [true]⟩ true) 0) []
          (ucPullBridgeFuel 16 4)).eval = 0 := by
  obtain ⟨hle, hge, ha1, ha0⟩ := dynStringOT_typedPush_honest_threshold ℕ (fun _ => 1) 0
    ⟨[false], [true]⟩ true 0 [] rfl rfl
  exact ⟨isBounded_dynStringOTProtocol ℕ (fun _ => 1) 0 ∅, by decide, hle 58 (by decide),
    hge 59 (by decide), ha1 58 _ (by decide) (by decide), ha0 59 _ (by decide) (by decide)⟩

-- Concrete `C = {0}` exact-`0` equality and `C = {1}` non-vacuous `CloseTo` bound `1 / 4` at
-- `κ = 2` on `pushProbeEnv` (`bZ = 1`, `qAbs = 1`, real fuel `5`, ideal fuel `11`).
private example :
    let q : RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTFullNetQ ℕ) :=
      .inr (.sub 0 (.inr (.outer .readCipher)))
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
      (dummyAdversary 2 _ _) {0} (pushProbeEnv q) 2) [] 5).eval =
      (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid ℕ (fun _ => 1))
        (compSim (dynStringOTHybSim ℕ (fun _ => 1)) (dummyAdversary 2 _ _)) {0}
        (pushProbeEnv q) 2) [] 11).eval ∧
    CloseTo
      (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
        (dummyAdversary 2 _ _) {1} (pushProbeEnv q) 2) [] 5).eval
      (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid ℕ (fun _ => 1))
        (compSim (dynStringOTHybSim ℕ (fun _ => 1)) (dummyAdversary 2 _ _)) {1}
        (pushProbeEnv q) 2) [] 11).eval ((1 : ℝ≥0) / 4) := by
  intro q
  let Z : Environment 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTFullNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR) := pushProbeEnv q
  have hZe : ProbOracleComp.IsQueryBounded (Z 2 []) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query (Sum.inr q))
  have habs :
      ProbOracleComp.IsQueryBounded (absorbAdversary {1} (dummyAdversary 2 _ _) Z 2 []) 1 := by
    simpa only [absorbAdversary_dummy] using hZe
  refine ⟨(eval_run_dynStringOT_hyb_typedPush_of_not_corruptReceiver ℕ (fun _ => 1)
    (dummyAdversary 2 _ _) (Or.inl (by decide)) Z 2 [] hZe
    (Machine.isExtQueryBounded_id _) (fuel₁ := 5) (fuel₂ := 11)
    (by decide) (by decide)).1, ?_⟩
  have hcl := closeTo_run_dynStringOT_hyb_typedPush_le ℕ (fun _ => 1) (dummyAdversary 2 _ _) {1}
    Z 2 [] hZe (Machine.isExtQueryBounded_id _) habs (fuel₁ := 5) (fuel₂ := 11)
    (by decide) (by decide)
  have hnum : (((1 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (2 + 1) : ℝ≥0) = (1 : ℝ≥0) / 4 := by
    norm_num
  have hval : (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) ∨
        (1 : Fin 2) ∉ ({1} : Finset (Fin 2))
      then (0 : ENNReal)
      else ((((1 + 1 : ℕ) : ℝ≥0) : ENNReal)) * (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) ^ (2 + 1)) =
      ((1 : ℝ≥0) : ENNReal) / 4 := by
    rw [ite_eq_right (by decide)]
    have hcoe := congrArg (fun x : ℝ≥0 => (x : ENNReal)) hnum
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using hcoe
  rw [hval] at hcl
  exact hcl

-- Closed refutation one step below `ucPullBridgeFuel 1 1 = 5` at error `1 / 2`.
private example
    (Sim : ExecAdversary 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor ℕ OTBackdoor) OTBackdoorReply
      (RoutedNetQ 2 (SubSessionInput ℕ (OTInput (List Bool))) (DynStringOTFullNetQ ℕ))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTFullNetR)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (dynStringOTProtocol ℕ (fun _ => 1)) (dummyAdversary 2 _ _) fun _ _ => 4)
        (ucGame ((fotFixedLen (fun _ => 1)).multiSession ℕ).toProtocol Sim)
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  TypedPush.not_ucTypedPushGame_indistinguishableWithin_four
    (dynStringOTProtocol ℕ (fun _ => 1)) _ Sim
    (κ := 0) (r := 1) (C := ∅) (q := .inr (.sub 0 (.inr (.outer .readCipher)))) (z := [])
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _))
    (by norm_num)

-- Non-vacuity of the end-to-end `dynStringOT_typedPush_of_emulatesWithin` and
-- `dynStringOT_typedPush_of_emulates` lifts against `dummyAdversary`.
private example :
    (∃ (S : ExecAdversary 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (SubSessionBackdoor ℕ OTBackdoor) OTBackdoorReply _ _) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        SimPolyBound ((compSimPoly 1).comp (Polynomial.X + compSimPoly 8)) 1 pS ∧
        ∀ (C : Finset (Fin 2)) (Z : Environment 2 _ _ _ _) {pZ : Polynomial ℕ},
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
            Game.advantage
              (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
                (dummyAdversary 2 _ _) C Z κ) z fuel).eval
              (TypedPush.exec (ucTypedPushSystem
                ((fotFixedLen (fun _ => 1)).multiSession ℕ).toProtocol S C Z κ) z fuel).eval ≤
              ((absorbPoly pZ 1).eval κ + 1) • (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
    (∃ (S : ExecAdversary 2 (SubSessionInput ℕ (OTInput (List Bool))) (OTOutput (List Bool))
        (SubSessionBackdoor ℕ OTBackdoor) OTBackdoorReply _ _) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin 2)) (Z : Environment 2 _ _ _ _),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
              Game.advantage
                (TypedPush.exec (ucTypedPushSystem (dynStringOTProtocol ℕ (fun _ => 1))
                  (dummyAdversary 2 _ _) C Z κ) z fuel).eval
                (TypedPush.exec (ucTypedPushSystem
                  ((fotFixedLen (fun _ => 1)).multiSession ℕ).toProtocol S C Z κ)
                  z fuel).eval ≤ ν κ) :=
  ⟨by simpa only [Polynomial.eval_one] using
      dynStringOT_typedPush_of_emulatesWithin ℕ (fun _ => 1)
        (dummyAdversary 2 _ _) (dummyAdversary_polyBounded 2 _ _),
    by simpa only [Polynomial.eval_one] using
      dynStringOT_typedPush_of_emulates ℕ (fun _ => 1)
        (dummyAdversary 2 _ _) (dummyAdversary_polyBounded 2 _ _)⟩

end Examples

end Cslib.Crypto.Protocols.UC
