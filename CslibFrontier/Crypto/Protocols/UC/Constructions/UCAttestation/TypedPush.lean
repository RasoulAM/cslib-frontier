/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Bind

/-!
# Push-Semantics (`UC.TypedPush`) Realization of UC Platform Quote-Signing

Lifts the two-party (`Fin 2`), single-session, static-corruption, pull-based UC platform
quote-signing protocol `piPlatQuote S H` (realizing `fplatQuote.toProtocol` via
`compSim (attestSim S H) A` over an idealized plaintext storage ledger) into the three-role
pull-to-push embedding `UC.TypedPush.ucTypedPushSystem`. Original library results (no cited
quantitative theorem; background: [Canetti2020], [BonehShoup2023], Pass–Shi–Tramèr
EUROCRYPT 2017).

## Model and scope

* **Embedded pull bridge (not ITM UC or native push):** quantifies strictly over `ucProtoComp`,
  `ucAdvComp`, and `ucEnvComp` in `ucTypedPushSystem`; native `PushComponent`/`EnvComponent`,
  adaptive corruptions, multi-session execution, and [Canetti2020] ITM UC are out of scope.
* **Inherited `fplatQuote` / `piPlatQuote` boundary (not global `G_att`):** (1) `prog` is a
  non-executing write-once tag with caller-supplied `(inp, out)`; (2) `fplatQuote` is a local
  two-party `IdealFunctionality` (party `0` platform, party `1` verifier) with explicit
  `keyGen`/`tickKeyGen`/`pollParams` provisioning and verifier-supplied `(pk, hk)` on `verify`;
  (3) `0 ∈ C` routes party `0`'s I/O via `corruptRouter` and exposes `some keys.sk` on
  `AttestNetQ.getSecretKey`, while `(pk, hk, sk)` are sampled honestly at `init` (no rogue keys or
  coin exposure) and party `0`'s I/O still runs `AttestSlots.onHost true`; (4)
  `sealState`/`unsealState` remain an idealized, plaintext, in-memory, epoch-bound ledger shared
  verbatim by both worlds (no cryptographic AEAD/MAC sealed storage).
* **Explicit fuel and query budgets:** `attestSim S H` makes at most `2` external queries per
  activation (`attestSim_isExtQueryBounded_two`, tight by `not_isExtQueryBounded_one_attestSim`),
  so `compSim (attestSim S H) A` makes at most `2 * tA` (`isExtQueryBounded_compSim_attestSim`).
  Real/ideal runs take separate `ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (2 * tA)`
  thresholds via `ProbOracleComp.IsQueryBounded` on `Z` and `Machine.IsExtQueryBounded` on `A`
  (private coins cost zero scheduler steps). Under `attestExecCutSource`, explicit `bZ` avoids
  paying encoded request lengths from `HasPolyRequestCost` (via `OracleComp.IsCostBounded.of_le`),
  and explicit `tA` supplies the uniform bound that per-word `AdversaryRequestCostBounded` lacks.
* **Direct library entry points (not re-wrapped):** use
  `TypedPush.isQueryBounded_run_ucTypedPushSystem` with `piPlatQuote_isBounded_of_bounded` for real
  sampling budgets; `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero` (with
  `isExtQueryBounded_compSim_attestSim`) for zero-timeout completion;
  `Computational.Close.of_eval_eq`, `CloseTo.refl`, or `Game.advantage_self` on
  `eval_exec_piPlatQuote_typedPush_eq_of_mem` for `0 ∈ C` closeness; and
  `Game.closeTo_iff_advantage_le` to convert sampled `Game.advantage` bounds to `CloseTo`.
* **Assumptions and `IsPPT` scope:** budgets, `0 ∈ C` equality, honest completeness, cap-free
  `CloseTo`, explicit-reduction bounds, closed `IsPPT` laws, and separations are unconditional.
  `piPlatQuote_typedPush_indistinguishableWithin_of_transfer` is a conditional transfer step
  assuming caller-supplied reduction admissibility (not a self-contained concrete reduction).
  Asymptotic `Computational.Close` lifts assume `WordSignatureScheme.EUFCMA` and
  `CollisionResistant` (polytime `H`). Closed `IsPPT` laws transfer via `IsPPT.congr` (output law
  only, no polytime `fuelR`/`fuelI`, not a TM compilation of the `TypedPush` scheduler).
* **Fuel-sharpness boundary:** `attestGetSecretKeyEnv bZ` attains `ucPullBridgeFuel bZ 1 = 4*bZ+1`
  (real) and `ucPullBridgeFuel bZ 0 = 2*bZ+1` (ideal) for all `bZ`. For `bZ = 2`,
  `attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))` flips at `rFuel` (real) and `rFuel + 2` (ideal),
  with `rFuel = 9 = ucPullBridgeFuel 2 1` (`0 ∈ C`) or `7` (`0 ∉ C`), so the ideal factor `2`
  cannot drop to `1`. From idle `fplatQuote`, `ucPullBridgeFuel bZ 2` (`13` at `bZ = 2`) is
  sufficient, not attained, since arming a pending slot takes a one-hop party input.

## Main definitions

* `attestGetSecretKeyEnv`: `bZ`-query `.getSecretKey` environment for exact real-side sharpness.
* `attestKeyGenTickEnv`: two-query `keyGen` then `.tickKeyGen` environment for ideal-side sharpness.

## Main results

* `piPlatQuote_isBounded_of_bounded`, `isQueryBounded_run_fplatQuote_compSim_typedPush`: tight
  `max (qKG + κ) qSign` protocol call budget and simplified ideal reachable-run sampling budget.
* `eval_exec_piPlatQuote_typedPush_eq_of_mem`, `eval_exec_piPlatQuote_typedPush_honest_complete`:
  exact corrupted-platform (`0 ∈ C`) equality and single-session honest-run completeness.
* `closeTo_exec_piPlatQuote_typedPush_of_notMem`, `advantage_piPlatQuote_typedPush_le_quoteForge`,
  `advantage_piPlatQuote_typedPush_le_eufCma_add_collision`,
  `piPlatQuote_typedPush_indistinguishableWithin_of_transfer`: cap-free pointwise `CloseTo`, sampled
  reduction bounds, and conditional transfer step.
* `close_piPlatQuote_typedPush_of_protocolCap`, `piPlatQuote_typedPush_execCut`,
  `isPPT_real_exec_piPlatQuote_typedPush_execCut`, `isPPT_ideal_exec_piPlatQuote_typedPush_execCut`:
  asymptotic `Computational.Close`, `Profile.execCut` witness, and steadiness-free `IsPPT` lifts.
* `piPlatQuote_typedPush_real_fuel_sharpness`, `piPlatQuote_typedPush_ideal_fuel_sharpness`,
  `not_indistinguishableWithin_piPlatQuote_of_fuel_lt`,
  `advantage_piPlatQuote_typedPush_acceptAllSig_eq_one`: single-step real/ideal fuel sharpness,
  sampled under-fueled refutation, and broken-verifier separation for every ideal fuel.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 3.2, and 4.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.11,
  8.1, and 13.1.
* Background: R. Pass, E. Shi, F. Tramèr, *Formal Abstractions for Attested Execution Secure
  Processors*, EUROCRYPT 2017.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.TypedPush hiding exec run
open scoped NNReal

private abbrev AttestRoutedQ : Type := RoutedNetQ 2 AttestInput AttestNetQ
private abbrev AttestRoutedR : Type := RoutedNetR AttestOutput AttestNetR
private abbrev AttestDummyEnv := Environment 2 AttestInput AttestOutput AttestRoutedQ AttestRoutedR
private abbrev attestDummy :
    ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AttestRoutedQ AttestRoutedR :=
  dummyAdversary 2 AttestRoutedQ AttestRoutedR

/-! ### Budgets, exact transfers, concrete bounds, and asymptotic lifts -/

section Lifts

variable (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)

private theorem close_typedPush_of_close {Q R : Type}
    {A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R}
    {C : Finset (Fin 2)} {Z : Environment 2 AttestInput AttestOutput Q R}
    (hclose : Computational.Close (UC.exec (piPlatQuote S H) A C Z)
      (UC.exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z))
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol
        (compSim (attestSim S H) A) C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem (piPlatQuote S H) A C Z κ z (hZq κ z) (hAq κ) (hfuelR κ z)).trans
    (hclose.trans (Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z
        (hZq κ z) (isExtQueryBounded_compSim_attestSim S H A κ (tA κ) C (hAq κ))
        (hfuelI κ z)).symm))

/-- Tight total-call budget `max (qKG + κ) qSign` for `piPlatQuote S H κ C`, improving on
`Machine.IsBounded.comp`'s `2 * max (qKG + κ) qSign + 1` (only `.tickAttest` when registered calls
`S.sign`). Pass to `TypedPush.isQueryBounded_run_ucTypedPushSystem` for real-run budgets. -/
theorem piPlatQuote_isBounded_of_bounded {κ qKG qSign : ℕ} (C : Finset (Fin 2))
    (hKG : (S.keyGen κ).IsQueryBounded qKG)
    (hSign : ∀ sk msg, (S.sign sk msg).IsQueryBounded qSign) :
    (piPlatQuote S H κ C).IsBounded (max (qKG + κ) qSign) := by
  have hbits : (BitString.sampleList κ).IsQueryBounded κ := by
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ
  have hres : (attestResource S H κ C).init.IsQueryBounded (qKG + κ) :=
    (hKG.bind fun _ => hbits.bind_pure).bind_pure
  refine ⟨(hres.bind fun _ => (OracleComp.IsCostBounded.pure _ 0).bind_pure).mono (le_max_left _ _),
    fun q ⟨sH, keys, reg⟩ => ?_⟩
  rcases q with ⟨_, _⟩ | (_ | _ | _ | _ | _)
  all_goals dsimp only [piPlatQuote, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, attestHybrid, StateT.run]
  case' inr.tickKeyGen => cases sH.keyGenPending
  case' inr.tickAttest => cases sH.pendingAttest <;> cases reg
  case' inr.tickVerify => cases sH.pendingVerify
  all_goals
    uc_norm [attestResource, attestSign, StateT.run, Bool.false_eq_true, ↓reduceIte]
    first
    | exact OracleComp.IsCostBounded.pure _ _
    | exact (Machine.isQueryBounded_sample (hSign keys.sk _)).bind_pure.mono (le_max_right _ _)

/-- Single-session honest-execution completeness in `ucTypedPushSystem` (`C = ∅`) for both real and
ideal (`compSim (attestSim S H) D`) runs at the sufficient `15`-query thresholds (`61`, `91`). -/
theorem eval_exec_piPlatQuote_typedPush_honest_complete
    (eid prog inp out payload₁ payload₂ : List Bool) (κ : ℕ) (z : List Bool) {fuelR fuelI : ℕ}
    (hfuelR : ucPullBridgeFuel 15 1 ≤ fuelR) (hfuelI : ucPullBridgeFuel 15 2 ≤ fuelI) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)
    let Z := attestHonestEnv eid prog inp out payload₁ payload₂
    (TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) D ∅ Z κ) z fuelR).eval = PMF.pure true ∧
      (TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) D) ∅ Z κ)
        z fuelI).eval = PMF.pure true := by
  intro D Z
  have hZ : ProbOracleComp.IsQueryBounded (Z κ z) 15 :=
    (attestHonestEnv_withinCalls ∅ eid prog inp out payload₁ payload₂ κ z).of_le
      fun q => by cases q <;> simp
  have hD : (D κ ∅).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  refine ⟨(eval_exec_ucTypedPushSystem (piPlatQuote S H) D ∅ Z κ z hZ hD hfuelR).trans
      (eval_exec_piPlatQuote_honest_complete S H eid prog inp out payload₁ payload₂ κ z), ?_⟩
  rw [eval_exec_ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) D) ∅ Z κ z hZ
        (isExtQueryBounded_compSim_attestSim S H D κ 1 ∅ hD) hfuelI,
    exec_compSim, absorbAdversary_dummy]
  exact eval_exec_fplatQuote_honest_complete S H eid prog inp out payload₁ payload₂ κ z

section WithAdv

variable {Q R : Type} (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R)

/-- Simplified ideal reachable-run sampling-call budget at any `fuel : ℕ` (including partial fuel),
combining `fplatQuoteWith_isBounded` (`0` calls) with `attestSim_isBounded_of_bounded`. -/
theorem isQueryBounded_run_fplatQuote_compSim_typedPush
    (C : Finset (Fin 2)) (Z : Environment 2 AttestInput AttestOutput Q R)
    {κ qKG qSign tA tZ : ℕ} {z : List Bool} (hKG : (S.keyGen κ).IsQueryBounded qKG)
    (hSign : ∀ sk msg, (S.sign sk msg).IsQueryBounded qSign)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ)
      z fuel).IsQueryBounded (ucCompSimBound (max (qKG + κ) (qSign + 2)) tA +
        fuel * max tZ (ucCompSimBound (max (qKG + κ) (qSign + 2)) tA)) := by
  have hS : (compSim (attestSim S H) A κ C).IsBounded (ucCompSimBound _ tA) :=
    hA.comp (attestSim_isBounded_of_bounded S H C hKG hSign)
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (fplatQuoteWith_isBounded true κ C) hS hZ fuel

/-- Exact `PMF Bool` equality under static platform corruption (`0 ∈ C`), with no cryptographic,
PPT, or reply-cap premises and separate real/ideal fuels. Apply `Computational.Close.of_eval_eq`,
`CloseTo.refl`, or `Game.advantage_self` directly for `Close`, `CloseTo · · 0`, or advantage `0`. -/
theorem eval_exec_piPlatQuote_typedPush_eq_of_mem {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 AttestInput AttestOutput Q R) (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ)
        z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (piPlatQuote S H) A C Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z hZ
      (isExtQueryBounded_compSim_attestSim S H A κ tA C hA) hfuelI]
  exact eval_exec_piPlatQuote_of_mem S H A h0 Z κ z

/-- Cap-free pointwise honest-platform (`0 ∉ C`) `CloseTo` bound in `ucTypedPushSystem`, lifting
`closeTo_exec_piPlatQuote_of_notMem` without `RepliesFitOn`, caps, or signature-length bounds. -/
theorem closeTo_exec_piPlatQuote_typedPush_of_notMem {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 AttestInput AttestOutput Q R) (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ (2 * tA) ≤ fuelI) :
    CloseTo (TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z κ) z fuelR).eval
      (TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ)
        z fuelI).eval
      (Game.succProbability ((attestKeyGen S κ).eval.bind fun keys =>
        (ProbOracleComp.runWith (fun q l => (attestQuoteOracle S H keys.hk keys.sk q l).eval)
          ((attestForgeMachine S H keys.pk keys.hk).runFrom
            ((routeCorrupt C (attestHybrid.toMachine κ C)).link (absorbAdversary C A Z κ z))
            ({} : AttestForgeState)) []).map fun ((_, forge), log) =>
          let cand := forge.latch.getD ({ eid := [], prog := [], inp := [], out := [] }, [])
          !log.any (fun raw => decQuoteClaim.decode raw == cand.1) &&
            attestVerify S H keys.hk keys.pk cand.1 cand.2)) := by
  rw [eval_exec_ucTypedPushSystem (piPlatQuote S H) A C Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z hZ
      (isExtQueryBounded_compSim_attestSim S H A κ tA C hA) hfuelI,
    Game.coe_succProbability_ennreal]
  exact closeTo_exec_piPlatQuote_of_notMem S H A h0 Z κ z

/-- Sampled honest-platform (`0 ∉ C`) advantage bound reducing to `attestCutForger` in
`quoteForgeGame S H` under `RepliesFitOn` (no signature-length bound); query and fuel bounds are
required only on `(draw κ).eval.support`. -/
theorem advantage_piPlatQuote_typedPush_le_quoteForge {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 AttestInput AttestOutput Q R) (draw : Computational.Sampler)
    (cap : EnvParam → ℕ)
    (hfit : ∀ (e : EnvParam) (St : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) (sO : St),
      ∀ s0 ∈ (corruptRouter C (piPlatQuote S H e.secParam C)).init.eval.support,
      RepliesFitOn (corruptRouter C (piPlatQuote S H e.secParam C)) WordInterface.empty
        (WordInterface.exec attestPartyPort attestRealNetPort) e.replyBound (cap e) oracle
        (absorbAdversary C A Z e.secParam e.aux) s0 sO)
    (κ : ℕ) {bZ fuelR fuelI : List Bool → ℕ} {tA : ℕ} (hA : (A κ C).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuelR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (2 * tA) ≤ fuelI z) :
    Game.advantage
      (Computational.sampled (fun k z =>
        TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z k) z (fuelR z)) draw κ)
      (Computational.sampled (fun k z => TypedPush.exec
        (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z k) z (fuelI z))
        draw κ) ≤
      Game.succProbability (quoteForgeGame S H
        (attestCutForger S H C (absorbAdversary C A Z) draw cap cap) κ).eval := by
  dsimp only [Computational.sampled]
  rw [PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_ucTypedPushSystem (piPlatQuote S H) A C Z κ z (hZ z hz) hA (hfuelR z hz),
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      eval_exec_ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z
        (hZ z hz) (isExtQueryBounded_compSim_attestSim S H A κ tA C hA) (hfuelI z hz)]
  exact advantage_piPlatQuote_le_quoteForge S H A h0 Z draw cap hfit κ

/-- Sampled concrete advantage bound for any `C : Finset (Fin 2)`: `0` when `0 ∈ C`, else at most
`S.eufCmaGame` plus `collisionGame` success of `quoteSigForger` and `quoteCollisionFinder` on
`attestCutForger` (`hfit`, `hbound` guarded by `0 ∉ C`; query/fuel bounds only on
`(draw κ).eval.support`). Apply `Game.closeTo_iff_advantage_le` for `CloseTo`. -/
theorem advantage_piPlatQuote_typedPush_le_eufCma_add_collision (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput Q R) (draw : Computational.Sampler)
    (cap : EnvParam → ℕ) {bound : ℕ → ℕ → ℕ}
    (hfit : (0 : Fin 2) ∉ C → ∀ (e : EnvParam) (St : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) (sO : St),
      ∀ s0 ∈ (corruptRouter C (piPlatQuote S H e.secParam C)).init.eval.support,
      RepliesFitOn (corruptRouter C (piPlatQuote S H e.secParam C)) WordInterface.empty
        (WordInterface.exec attestPartyPort attestRealNetPort) e.replyBound (cap e) oracle
        (absorbAdversary C A Z e.secParam e.aux) s0 sO)
    (κ : ℕ) (hbound : (0 : Fin 2) ∉ C → ∀ keys ∈ (S.keyGen κ).eval.support,
      ∀ msg sig, sig ∈ (S.sign keys.2 msg).eval.support → sig.length ≤ bound κ msg.length)
    {bZ fuelR fuelI : List Bool → ℕ} {tA : ℕ} (hA : (A κ C).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuelR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (2 * tA) ≤ fuelI z) :
    let forger := attestCutForger S H C (absorbAdversary C A Z) draw cap cap
    Game.advantage
      (Computational.sampled (fun k z =>
        TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z k) z (fuelR z)) draw κ)
      (Computational.sampled (fun k z => TypedPush.exec
        (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z k) z (fuelI z))
        draw κ) ≤
      if (0 : Fin 2) ∈ C then 0
      else Game.succProbability (ProbComp.eval (S.eufCmaGame (quoteSigForger H bound forger) κ)) +
        Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
          (quoteCollisionFinder S H forger) κ)) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, Computational.sampled]
    rw [PMF.bind_congr_on_support _ _ _ fun z hz =>
      eval_exec_piPlatQuote_typedPush_eq_of_mem S H A h0 Z κ z
        (hZ z hz) hA (hfuelR z hz) (hfuelI z hz), Game.advantage_self]
  · simp only [h0, ↓reduceIte]
    exact (advantage_piPlatQuote_typedPush_le_quoteForge S H A h0 Z draw cap (hfit h0) κ
      hA hZ hfuelR hfuelI).trans (succProbability_quoteForgeGame_le S H _ κ (hbound h0))

/-- **Conditional transfer step, assuming caller-supplied reduction admissibility.** Not a
self-contained concrete reduction: `htransferSig` and `htransferCR` directly assume `quoteSigForger`
and `quoteCollisionFinder` on `attestCutForger` satisfy `WithinSig`/`WithinCR` (no resource/runtime
bound proved here). Guards `hbound`, `hfit`, `htransferSig`, `htransferCR` by `0 ∉ C`, and checks
query/fuel bounds only on supported auxiliary inputs. -/
theorem piPlatQuote_typedPush_indistinguishableWithin_of_transfer (tA : ℕ → ℕ) (C : Finset (Fin 2))
    (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) (fuelR fuelI : ℕ → List Bool → ℕ)
    (cap : EnvParam → ℕ) {bound : ℕ → ℕ → ℕ} {Resource ResSig ResCR : Type*}
    (Within : ℕ → Resource →
      Environment 2 AttestInput AttestOutput Q R × Computational.Sampler → Prop)
    (WithinSig : ℕ → ResSig → Forger → Prop) (WithinCR : ℕ → ResCR → CollisionFinder → Prop)
    (mapSig : ℕ → Resource → ResSig) (mapCR : ℕ → Resource → ResCR)
    (εSig : ℕ → ResSig → ℝ≥0) (εCR : ℕ → ResCR → ℝ≥0)
    (hSig : Game.SuccWithin (fun F κ => (S.eufCmaGame F κ).eval) WithinSig εSig)
    (hCR : Game.SuccWithin (fun B κ => (collisionGame H (fun _ _ => true) B κ).eval) WithinCR εCR)
    (hfuel : ∀ κ r tester, Within κ r tester → ∀ z ∈ (tester.2 κ).eval.support,
      ∃ bZ, ProbOracleComp.IsQueryBounded (tester.1 κ z) bZ ∧
        ucPullBridgeFuel bZ (tA κ) ≤ fuelR κ z ∧ ucPullBridgeFuel bZ (2 * tA κ) ≤ fuelI κ z)
    (hbound : (0 : Fin 2) ∉ C → ∀ κ, ∀ keys ∈ (S.keyGen κ).eval.support,
      ∀ msg sig, sig ∈ (S.sign keys.2 msg).eval.support → sig.length ≤ bound κ msg.length)
    (hfit : ∀ κ r tester, (0 : Fin 2) ∉ C → Within κ r tester → ∀ (e : EnvParam) (St : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) (sO : St),
      ∀ s0 ∈ (corruptRouter C (piPlatQuote S H e.secParam C)).init.eval.support,
      RepliesFitOn (corruptRouter C (piPlatQuote S H e.secParam C)) WordInterface.empty
        (WordInterface.exec attestPartyPort attestRealNetPort) e.replyBound (cap e) oracle
        (absorbAdversary C A tester.1 e.secParam e.aux) s0 sO)
    (htransferSig : ∀ κ r t, (0 : Fin 2) ∉ C → Within κ r t → WithinSig κ (mapSig κ r)
      (quoteSigForger H bound (attestCutForger S H C (absorbAdversary C A t.1) t.2 cap cap)))
    (htransferCR : ∀ κ r t, (0 : Fin 2) ∉ C → Within κ r t → WithinCR κ (mapCR κ r)
      (quoteCollisionFinder S H (attestCutForger S H C (absorbAdversary C A t.1) t.2 cap cap))) :
    Game.IndistinguishableWithin
      (fun t κ => Computational.sampled (fun k z =>
        TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C t.1 k) z (fuelR k z)) t.2 κ)
      (fun t κ => Computational.sampled (fun k z => TypedPush.exec
        (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C t.1 k) z (fuelI k z))
        t.2 κ)
      Within (fun κ r => if (0 : Fin 2) ∈ C then 0 else εSig κ (mapSig κ r) + εCR κ (mapCR κ r)) :=
  fun κ r ⟨Z, draw⟩ ht => by
    classical
    let bZ (z : List Bool) :=
      if hz : z ∈ (draw κ).eval.support then (hfuel κ r (Z, draw) ht z hz).choose else 0
    have hspec (z) (hz : z ∈ (draw κ).eval.support) :
        ProbOracleComp.IsQueryBounded (Z κ z) (bZ z) ∧ ucPullBridgeFuel (bZ z) (tA κ) ≤ fuelR κ z ∧
          ucPullBridgeFuel (bZ z) (2 * tA κ) ≤ fuelI κ z := by
      simpa only [bZ, hz, ↓reduceDIte] using (hfuel κ r (Z, draw) ht z hz).choose_spec
    have hbase := advantage_piPlatQuote_typedPush_le_eufCma_add_collision S H A C Z draw cap
      (fun h0 => hfit κ r (Z, draw) h0 ht) κ (fun h0 => hbound h0 κ) (hA κ)
      (fun z hz => (hspec z hz).1)
      (fun z hz => match hspec z hz with | ⟨_, hfR, _⟩ => hfR)
      (fun z hz => match hspec z hz with | ⟨_, _, hfI⟩ => hfI)
    by_cases h0 : (0 : Fin 2) ∈ C
    · simpa only [h0, ↓reduceIte, Computational.sampled] using hbase
    · simp only [h0, ↓reduceIte, Computational.sampled] at hbase ⊢
      exact hbase.trans (add_le_add (hSig κ _ _ (htransferSig κ r (Z, draw) h0 ht))
        (hCR κ _ _ (htransferCR κ r (Z, draw) h0 ht)))

end WithAdv

/-- Lift `platQuote_close` to `Computational.Close` on `ucTypedPushSystem` with separate real/ideal
fuels, without `SteadyAdversaryAdmissible`, `AdversaryRequestCostBounded`, or `HasPolyRequestCost`.
For `0 ∈ C`, use `Computational.Close.of_eval_eq` on `eval_exec_piPlatQuote_typedPush_eq_of_mem`. -/
theorem close_piPlatQuote_typedPush_of_protocolCap (hS : S.EUFCMA) (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) {Q R : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AttestInput AttestOutput Q R)
    (hZ : (absorbAdversary C A Z).IsPPT attestPartyPort attestRealNetPort)
    (hfit : Computational.ProtocolCap attestPartyPort attestNetPort (piPlatQuote S H) A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol
        (compSim (attestSim S H) A) C Z κ) z (fuelI κ z)) :=
  close_typedPush_of_close S H (platQuote_close S hS H hCR hH A C Z hZ hfit) hAq hZq hfuelR hfuelI

/-- Lift `piPlatQuote_execCut_witness` into `ucTypedPushSystem`: preserves `attestExecCutTarget`
(`Profile.execCut`) simulator eligibility and tester admission, and gives `Computational.Close`
with separate real/ideal fuels (fixing the simulator and `2 * tA κ` budget before `Z`). -/
theorem piPlatQuote_typedPush_execCut (hS : S.EUFCMA) (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R}
    (hA : (attestExecCutSource control).Eligible control A) :
    (attestExecCutTarget control).Eligible control (compSim (attestSim S H) A) ∧
      ∀ (C : Finset (Fin 2)) {tA : ℕ → ℕ}, (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
        ∀ (Z : Environment 2 AttestInput AttestOutput Q R),
          (attestExecCutSource control).Tests attestPartyPort control A C Z →
          (attestExecCutTarget control).Tests attestPartyPort control
              (compSim (attestSim S H) A) C Z ∧
            ∀ {bZ fuelR fuelI : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuelI κ z) →
              Computational.Close
                (fun κ z => TypedPush.exec
                  (ucTypedPushSystem (piPlatQuote S H) A C Z κ) z (fuelR κ z))
                (fun κ z => TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol
                  (compSim (attestSim S H) A) C Z κ) z (fuelI κ z)) := by
  have hw := piPlatQuote_execCut_witness S hS H hCR hH control hA
  exact ⟨hw.eligible, fun C _ hAq Z hZ => ⟨hw.carry C Z hZ, fun hZq hfuelR hfuelI =>
    close_typedPush_of_close S H (hw.close C Z hZ) hAq hZq hfuelR hfuelI⟩⟩

section ExecCutPPT

variable (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
    (encProd encBits encBits) encBits) {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R}
  (hAPPT : A.IsPPT attestRealNetPort control)
  (hACost : AdversaryRequestCostBounded attestRealNetPort control A)
  (C : Finset (Fin 2)) {Z : Environment 2 AttestInput AttestOutput Q R}
  (hZ : (attestExecCutSource control).Tests attestPartyPort control A C Z)
  {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
  (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))

include hH hAPPT hACost hZ hAq hZq

/-- Closed steadiness-free `IsPPT encBool` output law for fueled real `ucTypedPushSystem` runs of
`piPlatQuote S H` (no `EUFCMA`, `CollisionResistant`, or steadiness; real-side fuel only).
Transferred distributionally via `IsPPT.congr`, not a TM compilation of the scheduler. -/
theorem isPPT_real_exec_piPlatQuote_typedPush_execCut {fuelR : ℕ → List Bool → ℕ}
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z) :
    IsPPT encBool (fun κ z =>
      TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) A C Z κ) z (fuelR κ z)) :=
  (isPPT_real_exec_piPlatQuote_execCut S H hH control hAPPT hACost C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (piPlatQuote S H) A C Z κ z (hZq κ z) (hAq κ) (hfuelR κ z)).symm

/-- Closed steadiness-free `IsPPT encBool` output law for fueled ideal `ucTypedPushSystem` runs
(no `EUFCMA`, `CollisionResistant`, or steadiness; ideal-side fuel only). Transferred
distributionally via `IsPPT.congr`, not a TM compilation of the scheduler. -/
theorem isPPT_ideal_exec_piPlatQuote_typedPush_execCut {fuelI : ℕ → List Bool → ℕ}
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ) z (fuelI κ z)) :=
  (isPPT_ideal_exec_piPlatQuote_execCut S H hH control hAPPT hACost C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) A) C Z κ z
      (hZq κ z) (isExtQueryBounded_compSim_attestSim S H A κ (tA κ) C (hAq κ)) (hfuelI κ z)).symm

end ExecCutPPT

end Lifts

/-! ### Exact single-step fuel-timeout sharpness and separations -/

/-- `bZ`-query environment issuing `bZ` consecutive `.getSecretKey` queries on the routed network
port and then deciding `true`. -/
@[expose] def attestGetSecretKeyEnv : ℕ → Environment 2 AttestInput AttestOutput
    (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)
  | 0 => fun _ _ => pure true
  | bZ + 1 => fun κ z => queryAdv (.inr .getSecretKey) >>= fun _ => attestGetSecretKeyEnv bZ κ z

/-- Two-query environment invoking platform `keyGen` (via adversary port `.inl (0, .keyGen)` when
`viaAdv = true`, or directly on party `0` when `false`), then `.tickKeyGen`, and deciding `true`. -/
@[expose] def attestKeyGenTickEnv : Bool → Environment 2 AttestInput AttestOutput
    (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)
  | true => fun _ _ =>
    queryAdv (.inl (0, .keyGen)) >>= fun _ => queryAdv (.inr .tickKeyGen) >>= fun _ => pure true
  | false => fun _ _ =>
    queryParty (0 : Fin 2) .keyGen >>= fun _ => queryAdv (.inr .tickKeyGen) >>= fun _ => pure true

private abbrev mkSt {NetQ NetR : Type} (π : Protocol 2 AttestInput AttestOutput NetQ NetR)
    (A : ExecAdversary 2 AttestInput AttestOutput NetQ NetR AttestRoutedQ AttestRoutedR)
    (C : Finset (Fin 2)) (Z : AttestDummyEnv) (κ : ℕ)
    (sE : Option (UCEnvCont 2 AttestInput AttestOutput AttestRoutedQ AttestRoutedR))
    (sA : UCAdvState 2 AttestInput AttestOutput NetQ NetR AttestRoutedR (A κ C).State)
    (sP : (π κ C).State) : SystemState (ucTypedPushSystem π A C Z κ) where
  env := sE
  node i := PushRole.casesOn i sA sP

section Generic

variable {Node : Type} [DecidableEq Node] {eSig : PortSig} {nSig : Node → PortSig}

private def DecidesAt (Sys : TypedSystem eSig nSig) (k : ℕ)
    (ts : SchedulerState eSig nSig) (st : SystemState Sys) : Prop :=
  (fun x => x.1.output) <$> runFrom Sys k ts st = pure none ∧
    (fun x => x.1.output) <$> runFrom Sys (k + 1) ts st = pure (some true)

private theorem decidesAt_zero {Sys : TypedSystem eSig nSig} {ts : SchedulerState eSig nSig}
    {d : EnvDelivery eSig} {st : SystemState Sys} {e'} (ho : ts.output = none)
    (ht : ts.token = .env d) (h : Sys.env.handle d st.env = pure (.decide true, e')) :
    DecidesAt Sys 0 ts st := by
  refine ⟨by rw [runFrom_zero, map_pure, ho], ?_⟩
  rw [runFrom_succ_env_of_pure Sys 0 ho ht h, runFrom_zero, map_pure]
  rfl

private theorem decidesAt_node {Sys : TypedSystem eSig nSig} {k : ℕ} {ts : SchedulerState eSig nSig}
    {i : Node} {inp out} {st st' : SystemState Sys} {s'} (ho : ts.output = none)
    (ht : ts.token = .node i inp) (hh : ts.halted = ∅)
    (h : (Sys.comp i).handle inp (st.node i) = pure (out, s')) (hu : st.updateNode i s' = st')
    (hn : DecidesAt Sys k (ts.stepNode Sys.wiring i out) st') : DecidesAt Sys (k + 1) ts st := by
  have hnh : i ∉ ts.halted := by simp [hh]
  exact ⟨by simpa only [runFrom_succ_node_of_pure Sys k ho ht hnh h, hu] using hn.1,
    by simpa only [runFrom_succ_node_of_pure Sys (k + 1) ho ht hnh h, hu] using hn.2⟩

private theorem eval_run_of_decidesAt [FinEnum Node] (Sys : TypedSystem eSig nSig) (z : List Bool)
    (k : ℕ) {α : Type} (μ : PMF α) (f : α → SystemState Sys)
    (hinit : (initSystem Sys).eval = μ.map f)
    (hdec : ∀ a, DecidesAt Sys k (SchedulerState.initial z) (f a)) :
    (∀ m < k + 1, (TypedPush.run Sys z m).eval = PMF.pure none) ∧
      (∀ m ≥ k + 1, (TypedPush.run Sys z m).eval = PMF.pure (some true)) := by
  have hconst (m : ℕ) (o : Option Bool)
      (hm : ∀ a, (fun x => x.1.output) <$> runFrom Sys m (.initial z) (f a) = pure o) :
      (TypedPush.run Sys z m).eval = PMF.pure o := by
    rw [eval_run, hinit, PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    rw [← ProbComp.eval_map, hm a, ProbComp.eval_pure]
  have hk := hconst k none fun a => (hdec a).1
  have hk1 := hconst (k + 1) (some true) fun a => (hdec a).2
  refine ⟨fun m hm => ?_, fun m hm =>
    (eval_run_eq_of_none_eq_zero Sys z (by simp [hk1]) hm).trans hk1⟩
  have hge : 1 ≤ (TypedPush.run Sys z m).eval none := by
    simpa only [hk, PMF.pure_apply, ↓reduceIte] using
      eval_run_none_antitone Sys z (Nat.lt_succ_iff.mp hm)
  have h1 := le_antisymm (PMF.coe_le_one _ none) hge
  have hs := (PMF.apply_eq_one_iff _ none).mp h1
  ext o
  by_cases ho : o = none
  · simp [ho, h1]
  · rw [PMF.pure_apply, ite_eq_right ho, PMF.apply_eq_zero_iff, hs, Set.mem_singleton_iff]
    exact ho

private theorem eval_exec_of_run_pure [FinEnum Node] {Sys : TypedSystem eSig nSig} {z : List Bool}
    {m : ℕ} {o : Option Bool} (h : (TypedPush.run Sys z m).eval = PMF.pure o) :
    (TypedPush.exec Sys z m).eval = PMF.pure (o.getD false) := by
  rw [eval_exec, h, PMF.pure_map]

end Generic

section StepRules

variable {NetQ NetR : Type} {π : Protocol 2 AttestInput AttestOutput NetQ NetR}
  {A : ExecAdversary 2 AttestInput AttestOutput NetQ NetR
    (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)}
  {C : Finset (Fin 2)} {κ k : ℕ}
  {Z : Environment 2 AttestInput AttestOutput
    (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)}
  {ts : SchedulerState (ucEnvSig 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))
    (ucNodeSig 2 AttestInput AttestOutput NetQ NetR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))}

private theorem decidesAt_env {d out sE sE' sA sP} (ho : ts.output = none)
    (ht : ts.token = ActiveToken.env d)
    (h : (ucTypedPushSystem π A C Z κ).env.handle d sE = pure (out, sE'))
    (hn : DecidesAt (ucTypedPushSystem π A C Z κ) k
      (ts.stepEnv (ucTypedPushSystem π A C Z κ).wiring out) (mkSt π A C Z κ sE' sA sP)) :
    DecidesAt (ucTypedPushSystem π A C Z κ) (k + 1) ts (mkSt π A C Z κ sE sA sP) := by
  have h' : (ucTypedPushSystem π A C Z κ).env.handle d (mkSt π A C Z κ sE sA sP).env =
      pure (out, sE') := h
  exact ⟨by simpa only [runFrom_succ_env_of_pure _ k ho ht h'] using hn.1,
    by simpa only [runFrom_succ_env_of_pure _ (k + 1) ho ht h'] using hn.2⟩

private theorem decidesAt_adv {inp out sE sA sA' sP} (ho : ts.output = none)
    (ht : ts.token = ActiveToken.node .adv inp) (hh : ts.halted = ∅)
    (h : ((ucTypedPushSystem π A C Z κ).comp .adv).handle inp sA = pure (out, sA'))
    (hn : DecidesAt (ucTypedPushSystem π A C Z κ) k
      (ts.stepNode (ucTypedPushSystem π A C Z κ).wiring .adv out) (mkSt π A C Z κ sE sA' sP)) :
    DecidesAt (ucTypedPushSystem π A C Z κ) (k + 1) ts (mkSt π A C Z κ sE sA sP) :=
  decidesAt_node (st' := mkSt π A C Z κ sE sA' sP) ho ht hh h
    (congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
      (funext fun | .adv => rfl | .proto => rfl)) hn

private theorem decidesAt_proto {inp out sE sA sP sP'} (ho : ts.output = none)
    (ht : ts.token = ActiveToken.node .proto inp) (hh : ts.halted = ∅)
    (h : ((ucTypedPushSystem π A C Z κ).comp .proto).handle inp sP = pure (out, sP'))
    (hn : DecidesAt (ucTypedPushSystem π A C Z κ) k
      (ts.stepNode (ucTypedPushSystem π A C Z κ).wiring .proto out) (mkSt π A C Z κ sE sA sP')) :
    DecidesAt (ucTypedPushSystem π A C Z κ) (k + 1) ts (mkSt π A C Z κ sE sA sP) :=
  decidesAt_node (st' := mkSt π A C Z κ sE sA sP') ho ht hh h
    (congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
      (funext fun | .adv => rfl | .proto => rfl)) hn

private theorem decidesAt_oneHop {d q rq rr oA sE sE' sA sA₁ sA₂ sP sP'}
    (ho : ts.output = none) (hh : ts.halted = ∅) (ht : ts.token = ActiveToken.env d)
    (he : (ucTypedPushSystem π A C Z κ).env.handle d sE = pure (.emit .advQuery q, sE'))
    (ha1 : ((ucTypedPushSystem π A C Z κ).comp .adv).handle ⟨.advQuery, q⟩ sA =
      pure (.emit .netQuery rq, sA₁))
    (hp : ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.netQuery, rq⟩ sP =
      pure (.emit .netReply rr, sP'))
    (ha2 : ((ucTypedPushSystem π A C Z κ).comp .adv).handle ⟨.netReply, rr⟩ sA₁ = pure (oA, sA₂))
    (hn : let w := (ucTypedPushSystem π A C Z κ).wiring
      DecidesAt (ucTypedPushSystem π A C Z κ) k
        ((((ts.stepEnv w (.emit .advQuery q)).stepNode w PushRole.adv
          (.emit .netQuery rq)).stepNode w PushRole.proto (.emit .netReply rr)).stepNode w
          PushRole.adv oA) (mkSt π A C Z κ sE' sA₂ sP')) :
    DecidesAt (ucTypedPushSystem π A C Z κ) (k + 4) ts (mkSt π A C Z κ sE sA sP) :=
  decidesAt_env ho ht he (decidesAt_adv ho rfl hh ha1
    (decidesAt_proto ho rfl hh hp (decidesAt_adv ho rfl hh ha2 hn)))

private theorem decidesAt_keyGen_prefix (z : List Bool) (sA : (A κ C).State)
    (sA₁ : UCAdvState 2 AttestInput AttestOutput NetQ NetR AttestRoutedR (A κ C).State)
    (sP sP' : (π κ C).State)
    (ha1 : (ucAdvComp A κ C).handle ⟨.advQuery, .inl (0, .keyGen)⟩ (.idle sA) =
      pure (.emit .netQuery (.inl (0, .keyGen)), sA₁))
    (ha2 : (ucAdvComp A κ C).handle ⟨.netReply, .inl none⟩ sA₁ =
      pure (.emit .advReply (.inl none), .idle sA))
    (hp : ((π κ C).handle (.inl (0, .keyGen))).run sP = pure (none, sP'))
    (htail : ∀ ts' d sE, ts'.output = none → ts'.halted = ∅ → ts'.token = ActiveToken.env d →
      (ucEnvComp (attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))) κ).handle d sE =
        pure (.emit .advQuery (.inr .tickKeyGen),
          some ⟨.inr (.inr .tickKeyGen), fun _ => pure true⟩) →
      DecidesAt (ucTypedPushSystem π A C (attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))) κ) k ts'
        (mkSt _ _ _ _ _ sE (.idle sA) sP')) :
    DecidesAt (ucTypedPushSystem π A C (attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))) κ)
      ((if (0 : Fin 2) ∈ C then 4 else 2) + k) (.initial z)
      (mkSt _ _ _ _ _ none (.idle sA) sP) := by
  dsimp only [StateT.run] at hp
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [decide_eq_true h0] at htail ⊢
    simp only [h0, ↓reduceIte, Nat.add_comm 4 k]
    refine decidesAt_oneHop (sP' := sP') rfl rfl rfl rfl ha1 ?_ ha2 ?_
    · simp only [ucTypedPushSystem, execSystem, ucProtoComp,
        corruptRouter_handle_inr_inl_of_mem _ _ h0, Functor.map, StateT.map, StateT.run, hp]
      rfl
    · exact htail _ _ _ rfl rfl rfl rfl
  · rw [decide_eq_false h0] at htail ⊢
    simp only [h0, ↓reduceIte, Nat.add_comm 2 k]
    refine decidesAt_env rfl rfl rfl (decidesAt_proto (inp := ⟨.partyQuery, (0, .keyGen)⟩)
      (out := .emit .partyReply none) (sP' := sP') rfl rfl rfl ?_ ?_)
    · simp only [ucTypedPushSystem, execSystem, ucProtoComp,
        corruptRouter_handle_inl_of_notMem _ _ h0, StateT.run, hp]
      rfl
    · exact htail _ _ _ rfl rfl rfl rfl

end StepRules

private theorem isQueryBounded_attestGetSecretKeyEnv (bZ κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (attestGetSecretKeyEnv bZ κ z) bZ := by
  induction bZ with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ _ ih => exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by omega)

section Separations

variable (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))

private theorem eval_init_real (Z : AttestDummyEnv) (κ : ℕ) :
    (initSystem (ucTypedPushSystem (piPlatQuote S H) attestDummy C Z κ)).eval =
      (attestKeyGen S κ).eval.map fun keys =>
        mkSt _ _ _ _ _ none (.idle PUnit.unit) ({}, (keys, false)) := by
  rw [eval_init_ucTypedPushSystem]
  uc_norm [attestDummy, dummyAdversary, Machine.id, piPlatQuote, HybridFunctionality.close,
    HybridFunctionality.toMachine, Machine.comp, attestHybrid, attestResource]

private theorem eval_init_ideal (Z : AttestDummyEnv) (κ : ℕ) :
    (initSystem (ucTypedPushSystem fplatQuote.toProtocol
        (compSim (attestSim S H) attestDummy) C Z κ)).eval =
      (attestKeyGen S κ).eval.map fun keys =>
        mkSt fplatQuote.toProtocol _ _ _ _ none (.idle (PUnit.unit, keys))
          { platformCorrupt := decide ((0 : Fin 2) ∈ C) } := by
  rw [eval_init_ucTypedPushSystem]
  uc_norm [compSim, attestDummy, dummyAdversary, Machine.id, Machine.comp, attestSim,
    fplatQuote, fplatQuoteWith, IdealFunctionality.toProtocol]

private theorem decidesAt_getSecretKey_real (bZ₀ κ : ℕ) (z : List Bool) (keys : AttestKeys) :
    ∀ (k : ℕ) {ts d sE}, ts.output = none → ts.halted = ∅ → ts.token = .env d →
      (ucTypedPushSystem (piPlatQuote S H) attestDummy C
          (attestGetSecretKeyEnv bZ₀) κ).env.handle d sE =
        ucEnvAction <$> UC.advance (attestGetSecretKeyEnv k κ z) →
      DecidesAt (ucTypedPushSystem (piPlatQuote S H) attestDummy C
          (attestGetSecretKeyEnv bZ₀) κ) (4 * k) ts
        (mkSt _ _ _ _ _ sE (.idle PUnit.unit) ({}, (keys, false)))
  | 0, _, _, _, ho, _, ht, he => decidesAt_zero ho ht he
  | k + 1, _, _, _, ho, hh, ht, he =>
    decidesAt_oneHop (k := 4 * k) ho hh ht he rfl rfl rfl
      (decidesAt_getSecretKey_real bZ₀ κ z keys k ho hh rfl rfl)

private theorem decidesAt_getSecretKey_ideal (bZ₀ κ : ℕ) (z : List Bool) (keys : AttestKeys) :
    ∀ (k : ℕ) {ts d sE}, ts.output = none → ts.halted = ∅ → ts.token = .env d →
      (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) attestDummy) C
          (attestGetSecretKeyEnv bZ₀) κ).env.handle d sE =
        ucEnvAction <$> UC.advance (attestGetSecretKeyEnv k κ z) →
      DecidesAt (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) attestDummy) C
          (attestGetSecretKeyEnv bZ₀) κ) (2 * k) ts
        (mkSt _ _ _ _ _ sE (.idle (PUnit.unit, keys))
          { platformCorrupt := decide ((0 : Fin 2) ∈ C) })
  | 0, _, _, _, ho, _, ht, he => decidesAt_zero ho ht he
  | k + 1, _, _, _, ho, hh, ht, he =>
    decidesAt_env (k := 2 * k + 1) ho ht he (decidesAt_adv ho rfl hh rfl
      (decidesAt_getSecretKey_ideal bZ₀ κ z keys k ho hh rfl rfl))

/-- **Exact real-side `ucPullBridgeFuel bZ 1` sharpness (all `S, H, C, bZ, κ, z`):** on
`attestGetSecretKeyEnv bZ`, real (`dummyAdversary`) flips from `none` to `some true` at
`ucPullBridgeFuel bZ 1` (`4 * bZ + 1`) and ideal (`compSim (attestSim S H) D`) flips at
`ucPullBridgeFuel bZ 0` (`2 * bZ + 1`), giving advantage `1` whenever
`fuelR < ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 0 ≤ fuelI` (e.g. equal `4 * bZ`,
`1 ≤ bZ`). -/
theorem piPlatQuote_typedPush_real_fuel_sharpness (bZ κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)
    let SR := ucTypedPushSystem (piPlatQuote S H) D C (attestGetSecretKeyEnv bZ) κ
    let SI := ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) D) C
      (attestGetSecretKeyEnv bZ) κ
    ProbOracleComp.IsQueryBounded (attestGetSecretKeyEnv bZ κ z) bZ ∧
      (∀ fuelR < ucPullBridgeFuel bZ 1, (TypedPush.run SR z fuelR).eval = PMF.pure none) ∧
      (∀ fuelR ≥ ucPullBridgeFuel bZ 1, (TypedPush.run SR z fuelR).eval = PMF.pure (some true)) ∧
      (∀ fuelI < ucPullBridgeFuel bZ 0, (TypedPush.run SI z fuelI).eval = PMF.pure none) ∧
      (∀ fuelI ≥ ucPullBridgeFuel bZ 0, (TypedPush.run SI z fuelI).eval = PMF.pure (some true)) ∧
      (∀ fuelR fuelI, fuelR < ucPullBridgeFuel bZ 1 → ucPullBridgeFuel bZ 0 ≤ fuelI →
        Game.advantage (TypedPush.exec SR z fuelR).eval (TypedPush.exec SI z fuelI).eval = 1) := by
  intro D SR SI
  have hf1 : 4 * bZ + 1 = ucPullBridgeFuel bZ 1 := show 4 * bZ + 1 = 2 * bZ * (1 + 1) + 1 by omega
  have hf0 : 2 * bZ + 1 = ucPullBridgeFuel bZ 0 := show 2 * bZ + 1 = 2 * bZ * (0 + 1) + 1 by omega
  obtain ⟨hRlt, hRge⟩ := eval_run_of_decidesAt SR z (4 * bZ) _ _ (eval_init_real S H C _ κ)
    fun keys => decidesAt_getSecretKey_real S H C bZ κ z keys bZ rfl rfl rfl rfl
  obtain ⟨hIlt, hIge⟩ := eval_run_of_decidesAt SI z (2 * bZ) _ _ (eval_init_ideal S H C _ κ)
    fun keys => decidesAt_getSecretKey_ideal S H C bZ κ z keys bZ rfl rfl rfl rfl
  rw [hf1] at hRlt hRge
  rw [hf0] at hIlt hIge
  refine ⟨(isQueryBounded_attestGetSecretKeyEnv bZ κ z).of_le fun q => by cases q <;> simp,
    hRlt, hRge, hIlt, hIge, fun fuelR fuelI hR hI => ?_⟩
  rw [eval_exec_of_run_pure (hRlt fuelR hR), eval_exec_of_run_pure (hIge fuelI hI)]
  exact Game.advantage_pure_of_ne (by decide : false ≠ true)

/-- **Exact single-step ideal-side two-hop fuel sharpness:** on
`attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))` (`bZ = 2`), real flips at
`rFuel := if 0 ∈ C then 9 else 7` and ideal (`compSim (attestSim S H) D`) flips at `rFuel + 2`
(`.pollKeyGen` + `.deliverKeyGen`), giving advantage `1` for `rFuel ≤ fuelR`, `fuelI < rFuel + 2`.
When `0 ∈ C`, `rFuel = 9 = ucPullBridgeFuel 2 1`, so equal fuels `9, 10` fail and ideal factor `2`
cannot drop to `1` (`ucPullBridgeFuel 2 2 = 13` is sufficient, not attained from idle). -/
theorem piPlatQuote_typedPush_ideal_fuel_sharpness (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)
    let Z := attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C))
    let SR := ucTypedPushSystem (piPlatQuote S H) D C Z κ
    let SI := ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) D) C Z κ
    let rFuel := if (0 : Fin 2) ∈ C then 9 else 7
    ProbOracleComp.IsQueryBounded (Z κ z) 2 ∧
      (∀ fuelR < rFuel, (TypedPush.run SR z fuelR).eval = PMF.pure none) ∧
      (∀ fuelR ≥ rFuel, (TypedPush.run SR z fuelR).eval = PMF.pure (some true)) ∧
      (∀ fuelI < rFuel + 2, (TypedPush.run SI z fuelI).eval = PMF.pure none) ∧
      (∀ fuelI ≥ rFuel + 2, (TypedPush.run SI z fuelI).eval = PMF.pure (some true)) ∧
      (∀ fuelR fuelI, rFuel ≤ fuelR → fuelI < rFuel + 2 →
        Game.advantage (TypedPush.exec SR z fuelR).eval (TypedPush.exec SI z fuelI).eval = 1) := by
  intro D Z SR SI rFuel
  have hQ : ProbOracleComp.IsQueryBounded (Z κ z) 2 := by
    dsimp only [Z]
    cases decide ((0 : Fin 2) ∈ C) <;>
      exact ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun _ => OracleComp.IsCostBounded.pure _ 0
  let p0 := if (0 : Fin 2) ∈ C then 4 else 2
  obtain ⟨hRlt, hRge⟩ := eval_run_of_decidesAt SR z (p0 + 4) _ _ (eval_init_real S H C Z κ)
    fun keys => decidesAt_keyGen_prefix (π := piPlatQuote S H) (A := attestDummy) (k := 4)
      z PUnit.unit _ ({}, (keys, false)) ({ keyGenPending := true }, (keys, false)) rfl rfl rfl
      fun _ _ _ ho hh ht he =>
        decidesAt_oneHop (k := 0) ho hh ht he rfl rfl rfl (decidesAt_zero ho rfl rfl)
  obtain ⟨hIlt, hIge⟩ := eval_run_of_decidesAt SI z (p0 + 6) _ _ (eval_init_ideal S H C Z κ)
    fun keys => decidesAt_keyGen_prefix (π := fplatQuote.toProtocol)
      (A := compSim (attestSim S H) attestDummy) (k := 6) z (PUnit.unit, keys) _
      { platformCorrupt := decide ((0 : Fin 2) ∈ C) }
      { platformCorrupt := decide ((0 : Fin 2) ∈ C), keyGenPending := true } rfl rfl rfl
      fun _ _ _ ho hh ht he => decidesAt_oneHop (k := 2) ho hh ht he rfl rfl rfl
        (decidesAt_proto ho rfl hh rfl (decidesAt_adv ho rfl hh rfl (decidesAt_zero ho rfl rfl)))
  have hkR : p0 + 4 + 1 = rFuel := by by_cases h : (0 : Fin 2) ∈ C <;> simp [p0, rFuel, h]
  have hkI : p0 + 6 + 1 = rFuel + 2 := by omega
  rw [hkR] at hRlt hRge
  rw [hkI] at hIlt hIge
  refine ⟨hQ, hRlt, hRge, hIlt, hIge, fun fuelR fuelI hR hI => ?_⟩
  rw [eval_exec_of_run_pure (hRge fuelR hR), eval_exec_of_run_pure (hIlt fuelI hI)]
  exact Game.advantage_pure_of_ne (by decide : true ≠ false)

/-- Sampled `Game.IndistinguishableWithin` refutation for any fixed sampler `draw` and any
`ε κ q < 1` whenever, across `(draw κ).eval.support`, either the real side is below
`ucPullBridgeFuel bZ 1` with ideal at least `ucPullBridgeFuel bZ 0` (`bZ ≤ q`), or `2 ≤ q` and the
ideal side is below `rFuel + 2` with real at least `rFuel` (`9` for `0 ∈ C`, `7` for `0 ∉ C`). -/
theorem not_indistinguishableWithin_piPlatQuote_of_fuel_lt (fuelR fuelI : ℕ → List Bool → ℕ)
    (draw : Computational.Sampler) (ε : ℕ → ℕ → ℝ≥0) {κ q : ℕ} (hε : ε κ q < 1)
    (hunder : (∃ bZ ≤ q, ∀ z ∈ (draw κ).eval.support,
        fuelR κ z < ucPullBridgeFuel bZ 1 ∧ ucPullBridgeFuel bZ 0 ≤ fuelI κ z) ∨
      (2 ≤ q ∧ ∀ z ∈ (draw κ).eval.support, (if (0 : Fin 2) ∈ C then 9 else 7) ≤ fuelR κ z ∧
        fuelI κ z < (if (0 : Fin 2) ∈ C then 9 else 7) + 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR)
    ¬ Game.IndistinguishableWithin
      (fun (t : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
          (RoutedNetR AttestOutput AttestNetR) × Computational.Sampler) k =>
        Computational.sampled (fun k' z =>
          TypedPush.exec (ucTypedPushSystem (piPlatQuote S H) D C t.1 k') z (fuelR k' z)) t.2 k)
      (fun t k => Computational.sampled (fun k' z => TypedPush.exec
        (ucTypedPushSystem fplatQuote.toProtocol (compSim (attestSim S H) D) C t.1 k') z
        (fuelI k' z)) t.2 k)
      (fun k b t => t.2 = draw ∧
        ∀ z ∈ (t.2 k).eval.support, ProbOracleComp.IsQueryBounded (t.1 k z) b) ε := by
  intro D
  have hc (r : Computational.Run) (b : Bool)
      (hb : ∀ z ∈ (draw κ).eval.support, (r κ z).eval = PMF.pure b) :
      Computational.sampled r draw κ = PMF.pure b :=
    (PMF.bind_congr_on_support _ _ _ hb).trans (PMF.bind_const _ _)
  rcases hunder with ⟨bZ, hbZ, hf⟩ | ⟨hq, hf⟩
  · refine Game.IndistinguishableWithin.not_of_lt κ q (attestGetSecretKeyEnv bZ, draw)
      ⟨rfl, fun z _ => (piPlatQuote_typedPush_real_fuel_sharpness S H C bZ κ z).1.mono hbZ⟩ ?_
    dsimp only
    rw [hc _ false fun z hz => match piPlatQuote_typedPush_real_fuel_sharpness S H C bZ κ z with
          | ⟨_, hR, _⟩ => eval_exec_of_run_pure (hR _ (hf z hz).1),
      hc _ true fun z hz => match piPlatQuote_typedPush_real_fuel_sharpness S H C bZ κ z with
          | ⟨_, _, _, _, hI, _⟩ => eval_exec_of_run_pure (hI _ (hf z hz).2),
      Game.advantage_pure_of_ne (by decide : false ≠ true)]
    exact hε
  · refine Game.IndistinguishableWithin.not_of_lt κ q
      (attestKeyGenTickEnv (decide ((0 : Fin 2) ∈ C)), draw)
      ⟨rfl, fun z _ => (piPlatQuote_typedPush_ideal_fuel_sharpness S H C κ z).1.mono hq⟩ ?_
    dsimp only
    rw [hc _ true fun z hz => match piPlatQuote_typedPush_ideal_fuel_sharpness S H C κ z with
          | ⟨_, _, hR, _⟩ => eval_exec_of_run_pure (hR _ (hf z hz).1),
      hc _ false fun z hz => match piPlatQuote_typedPush_ideal_fuel_sharpness S H C κ z with
          | ⟨_, _, _, hI, _⟩ => eval_exec_of_run_pure (hI _ (hf z hz).2),
      Game.advantage_pure_of_ne (by decide : true ≠ false)]
    exact hε

end Separations

/-- **Broken-verifier separation:** for every `tS`-external-query-bounded `Sim`, every
`fuelR ≥ ucPullBridgeFuel 6 1` (`25`, sufficient, not claimed minimal), and **every** `fuelI : ℕ`
(including `0` and `fuelI < ucPullBridgeFuel 6 tS`, since timeouts map to `false`),
`forgeQuoteEnv claim quote` gives advantage `1` on `piPlatQuote acceptAllSig H` (`0 ∉ C, 1 ∉ C`). -/
theorem advantage_piPlatQuote_typedPush_acceptAllSig_eq_one
    (H : List Bool → List Bool → List Bool) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Sim : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))
    (claim : QuoteClaim) (quote : List Bool) (κ : ℕ) (z : List Bool) {tS fuelR : ℕ}
    (hSim : (Sim κ C).IsExtQueryBounded tS) (hfuelR : ucPullBridgeFuel 6 1 ≤ fuelR) (fuelI : ℕ) :
    Game.advantage
      (TypedPush.exec (ucTypedPushSystem (piPlatQuote acceptAllSig H)
        (dummyAdversary 2 (RoutedNetQ 2 AttestInput AttestNetQ)
          (RoutedNetR AttestOutput AttestNetR)) C (forgeQuoteEnv claim quote) κ) z fuelR).eval
      (TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol
        Sim C (forgeQuoteEnv claim quote) κ) z fuelI).eval = 1 := by
  let Z := forgeQuoteEnv claim quote
  have hZ : ProbOracleComp.IsQueryBounded (Z κ z) 6 :=
    (forgeQuoteEnv_withinCalls C claim quote κ z).of_le fun q => by cases q <;> simp
  have hR : (TypedPush.exec (ucTypedPushSystem (piPlatQuote acceptAllSig H)
      attestDummy C Z κ) z fuelR).eval = PMF.pure true :=
    (eval_exec_ucTypedPushSystem (piPlatQuote acceptAllSig H) attestDummy C Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuelR).trans (Game.succProbability_eq_one_iff.mp
        (succProbability_piPlatQuote_acceptAllSig_eq_one H h0 h1 claim quote κ z))
  let SI := ucTypedPushSystem fplatQuote.toProtocol Sim C Z κ
  have hIF : (TypedPush.exec SI z (max fuelI (ucPullBridgeFuel 6 tS))).eval = PMF.pure false :=
    (eval_exec_ucTypedPushSystem fplatQuote.toProtocol Sim C Z κ z hZ hSim
      (le_max_right _ _)).trans (Game.succProbability_eq_zero_iff.mp
        (succProbability_fplatQuote_forgeQuoteEnv_eq_zero Sim C claim quote κ z))
  have hI0 : (TypedPush.exec SI z fuelI).eval true = 0 := by
    change typedPushGame SI z fuelI true = 0
    rw [eval_typedPushGame_true]
    refine le_antisymm ((eval_run_some_mono SI z
      (le_max_left fuelI (ucPullBridgeFuel 6 tS)) true).trans ?_) zero_le
    rw [← eval_typedPushGame_true, typedPushGame, hIF]
    simp
  have hI : (TypedPush.exec SI z fuelI).eval = PMF.pure false :=
    Game.succProbability_eq_zero_iff.mp (by simp [Game.succProbability, hI0])
  change Game.advantage _ (TypedPush.exec SI z fuelI).eval = 1
  rw [hR, hI]
  exact Game.advantage_pure_of_ne (by decide : true ≠ false)

/-! ### Closed inline non-vacuity and separation witnesses -/

/-- Closed witness (all `κ`, `z`): budgets, zero timeout, `C = {0}` equality (fuels `5`, `7`), and
`C = ∅` real/ideal honest completeness (fuels `61`, `91`) on `acceptAllSig` and identity hash. -/
private example (κ : ℕ) (z : List Bool) :
    let H : List Bool → List Bool → List Bool := fun _ m => m
    let P := piPlatQuote acceptAllSig H
    let sim := compSim (attestSim acceptAllSig H) attestDummy
    let Z := attestGetSecretKeyEnv 1
    let SR := ucTypedPushSystem P attestDummy {0} Z κ
    let SI := ucTypedPushSystem fplatQuote.toProtocol sim {0} Z κ
    let ZH := attestHonestEnv z (List.replicate κ true) z [] [false] [true]
    let b := ucCompSimBound (max κ 2) 1
    (TypedPush.run SR z 5).IsQueryBounded (1 + κ + 5 * max 1 (max 1 κ)) ∧
      (TypedPush.run SI z 7).IsQueryBounded (b + 7 * max 1 b) ∧
      (TypedPush.run SI z 7).eval none = 0 ∧
      (TypedPush.exec SR z 5).eval = (TypedPush.exec SI z 7).eval ∧
      (TypedPush.exec (ucTypedPushSystem P attestDummy ∅ ZH κ) z 61).eval = PMF.pure true ∧
      (TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol sim ∅ ZH κ) z 91).eval =
        PMF.pure true := by
  intro H P sim Z SR SI ZH b
  have h0 : (acceptAllSig.keyGen κ).IsQueryBounded 0 := .pure _ 0
  have hs : ∀ sk msg, (acceptAllSig.sign sk msg).IsQueryBounded 0 := fun _ _ => .pure _ 0
  have hZ := isQueryBounded_attestGetSecretKeyEnv 1 κ z
  have hZe : ProbOracleComp.IsQueryBounded (Z κ z) 1 := hZ.of_le fun q => by cases q <;> simp
  have hDe : (attestDummy κ {0}).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  refine ⟨?_, ?_,
    eval_run_ucTypedPushSystem_none_eq_zero fplatQuote.toProtocol sim {0} _ κ z hZe
      (isExtQueryBounded_compSim_attestSim acceptAllSig H attestDummy κ 1 {0} hDe) (by decide),
    eval_exec_piPlatQuote_typedPush_eq_of_mem acceptAllSig H attestDummy
      (Finset.mem_singleton_self 0) _ κ z hZe hDe (by decide) (by decide),
    eval_exec_piPlatQuote_typedPush_honest_complete acceptAllSig H
      z (List.replicate κ true) z [] [false] [true] κ z (by decide) (by decide)⟩
  · simpa only [Nat.zero_add, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
      (piPlatQuote_isBounded_of_bounded acceptAllSig H {0} h0 hs) (Machine.isBounded_id _) hZ 5
  · simpa only [Nat.zero_add] using isQueryBounded_run_fplatQuote_compSim_typedPush
      acceptAllSig H attestDummy {0} _ h0 hs (Machine.isBounded_id _) hZ 7

/-- Closed `attestExecCutSource` non-vacuity and `IsPPT` output-law witness (`C = ∅`,
`acceptAllSig`, identity hash, `dummyAdversary`, `attestGetSecretKeyEnv 1`, fuels `5`, `7`). -/
private example :
    let H : List Bool → List Bool → List Bool := fun _ m => m
    let Z := attestGetSecretKeyEnv 1
    (attestExecCutSource attestRealNetPort).Eligible attestRealNetPort attestDummy ∧
      (attestExecCutSource attestRealNetPort).Tests attestPartyPort attestRealNetPort
        attestDummy ∅ Z ∧
      IsPPT encBool (fun κ z =>
        TypedPush.exec (ucTypedPushSystem (piPlatQuote acceptAllSig H) attestDummy ∅ Z κ) z 5) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol
        (compSim (attestSim acceptAllSig H) attestDummy) ∅ Z κ) z 7) := by
  intro H Z
  have hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits := .snd encBits encBits
  have hA : (attestExecCutSource attestRealNetPort).Eligible attestRealNetPort attestDummy :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  have hZppt : Z.IsPPT attestPartyPort attestRealNetPort := by
    refine Eq.mp (congrArg (IsOraclePPTOn encEnvParam encBool) (funext fun _ => ?_))
      ((IsOraclePPTOn.query_take (Sum.inr () : Unit ⊕ Unit)
        (.const (attestRealNetPort.query (.inr .getSecretKey))) (.const 0)).map (.const true))
    simp [Z, attestGetSecretKeyEnv, queryAdv, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
      WordInterface.exec, WordInterface.sum, WordInterface.net, map_eq_bind_pure_comp]
  have hZc : HasPolyRequestCost attestPartyPort attestRealNetPort Z :=
    ⟨fun _ => (attestRealNetPort.query (.inr .getSecretKey)).length + 1, .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query
        (Sum.inr (Sum.inr (Sum.inr AttestNetQ.getSecretKey)))).bind_pure⟩
  have hZq (κ z) : ProbOracleComp.IsQueryBounded (Z κ z) 1 :=
    (isQueryBounded_attestGetSecretKeyEnv 1 κ z).of_le fun q => by cases q <;> simp
  have hAq (κ) : (attestDummy κ ∅).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  exact ⟨hA, ⟨hZppt, hZc⟩,
    isPPT_real_exec_piPlatQuote_typedPush_execCut acceptAllSig H hH _ hA.1 hA.2.requestCostBounded
      ∅ ⟨hZppt, hZc⟩ hAq hZq (fun _ _ => by decide),
    isPPT_ideal_exec_piPlatQuote_typedPush_execCut acceptAllSig H hH _ hA.1 hA.2.requestCostBounded
      ∅ ⟨hZppt, hZc⟩ hAq hZq (fun _ _ => by decide)⟩

/-- Closed separation witness (all `κ`, `fuelI`, `z`) with uniform `BitString.sampleList`
(non-constant for `κ ≥ 1`): refutes error `1 / 2` at equal fuels `4` (`C = {0}`), `9` (`C = {0}`),
and `8` (`C = ∅`), and gives advantage `1` for `acceptAllSig` at `fuelR = 25`, any `fuelI`. -/
private example (κ fuelI : ℕ) (z : List Bool) :
    let H : List Bool → List Bool → List Bool := fun _ m => m
    let P := piPlatQuote acceptAllSig H
    let sim := compSim (attestSim acceptAllSig H) attestDummy
    let rG (C : Finset (Fin 2)) (f : ℕ) (t : AttestDummyEnv × Computational.Sampler) (k : ℕ) :=
      Computational.sampled (fun k' w =>
        TypedPush.exec (ucTypedPushSystem P attestDummy C t.1 k') w f) t.2 k
    let iG (C : Finset (Fin 2)) (f : ℕ) (t : AttestDummyEnv × Computational.Sampler) (k : ℕ) :=
      Computational.sampled (fun k' w =>
        TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol sim C t.1 k') w f) t.2 k
    let W (k b : ℕ) (t : AttestDummyEnv × Computational.Sampler) :=
      t.2 = BitString.sampleList ∧
        ∀ w ∈ (t.2 k).eval.support, ProbOracleComp.IsQueryBounded (t.1 k w) b
    let cl : QuoteClaim := { eid := List.replicate κ false, prog := [], inp := z, out := [] }
    ¬ Game.IndistinguishableWithin (rG {0} 4) (iG {0} 4) W (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (rG {0} 9) (iG {0} 9) W (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (rG ∅ 8) (iG ∅ 8) W (fun _ _ => 1 / 2) ∧
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem P attestDummy ∅ (forgeQuoteEnv cl z) κ) z 25).eval
        (TypedPush.exec (ucTypedPushSystem fplatQuote.toProtocol sim ∅
          (forgeQuoteEnv cl z) κ) z fuelI).eval = 1 :=
  ⟨not_indistinguishableWithin_piPlatQuote_of_fuel_lt acceptAllSig _ {0} _ _ BitString.sampleList _
      (κ := κ) (q := 1) (by norm_num) (.inl ⟨1, le_rfl, fun _ _ => by decide⟩),
    not_indistinguishableWithin_piPlatQuote_of_fuel_lt acceptAllSig _ {0} _ _ BitString.sampleList _
      (κ := κ) (q := 2) (by norm_num) (.inr ⟨le_rfl, fun _ _ => by decide⟩),
    not_indistinguishableWithin_piPlatQuote_of_fuel_lt acceptAllSig _ ∅ _ _ BitString.sampleList _
      (κ := κ) (q := 2) (by norm_num) (.inr ⟨le_rfl, fun _ _ => by decide⟩),
    advantage_piPlatQuote_typedPush_acceptAllSig_eq_one _ (C := ∅) (by decide) (by decide) _ _ z κ z
      (isExtQueryBounded_compSim_attestSim acceptAllSig _ attestDummy κ 1 ∅
        (Machine.isExtQueryBounded_id _)) (by decide) fuelI⟩

end Cslib.Crypto.Protocols.UC.Attestation
