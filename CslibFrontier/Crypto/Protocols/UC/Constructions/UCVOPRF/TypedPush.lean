/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Push-Semantics (`UC.TypedPush`) Realization of Verifiable `2HashDH` UC VOPRF

Lifts verifiable `2HashDH` UC VOPRF (`voprfRealSampled` and exact `voprfReal` realizing `fvoprf`
with `voprfSimSampled` and `voprfSim`) into the three-role pull-to-push bridge `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`). Original library infrastructure (no cited theorem claimed); pull-model proofs and
bridges are reused directly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.voprfPushError`: exact-sampling concrete error of `voprfReal`
  vs `(fvoprf, compSim (voprfSim F outBits) A)` at static corruption set `C` (`0` for `{0, 1}`,
  `q / M` for `{0}`, and `voprfGapCDHRed` / `voprfOMGapDHRed` success probability plus
  `2 * q / 2 ^ κ + (q * (q + 1) / 2) / M` for `∅` / `{1}`); add `(6 * q + 1) / 2 ^ κ` for sampled.
* `Cslib.Crypto.Protocols.UC.TypedPush.voprfDHError`: supremum over admitted honest-server tests of
  the explicit `voprfGapCDHRed` (`C = ∅`) and `voprfOMGapDHRed` (`C = {1}`) success probabilities.
* `Cslib.Crypto.Protocols.UC.TypedPush.voprfProbeEnv`: `pushProbeEnv (.inr (.inl .publishPK))`,
  the one-query routed-`publishPK` environment witnessing both fuel-timeout sharpness separations.

## Main results

* **Budgets, boundary, completion:** `isQueryBounded_run_voprfReal_typedPush`,
  `isQueryBounded_run_fvoprf_voprfSim_typedPush`, `not_isBounded_voprfRealSampled`,
  `eval_run_fvoprf_voprfSimSampled_typedPush_none_eq_zero`,
  `eval_run_fvoprf_voprfSim_typedPush_none_eq_zero`.
* **Concrete security and correctness:** `closeTo_run_voprf_typedPush`,
  `closeTo_run_voprfSampled_typedPush`, `closeTo_run_voprfSampled_dummy_typedPush`,
  `voprfSampled_typedPush_indistinguishableWithin`,
  `voprfSampled_typedPush_corrupt_indistinguishableWithin`,
  `voprf_typedPush_prePublishPK_dummy_indistinguishableWithin`,
  `voprf_typedPush_honestTest_eq_pure_true`.
* **Asymptotic and `Profile.execCut`:**
  `close_voprfSampled_typedPush_of_gapCDH_oneMoreGapDH_of_cost`,
  `voprfSampled_typedPush_execCut_of_gapCDH_oneMoreGapDH`,
  `voprfSampled_typedPush_execCut_of_gapCDH`, `voprfSampled_typedPush_execCut_of_oneMoreGapDH`,
  `voprfSampled_typedPush_dummy_execCut_of_gapCDH_oneMoreGapDH`.
* **Fuel-timeout sharpness:** `voprfSampled_typedPush_real_fuel_sharpness`,
  `voprfSampled_typedPush_ideal_fuel_sharpness`,
  `not_voprfSampled_typedPush_indistinguishableWithin_lowFuel`.

## Interface lemmas

`voprfProbeEnv_isQueryBounded`.

## Scope and model boundary

* **Embedded pull components only:** `ucTypedPushSystem` (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`),
  not arbitrary native `PushComponent` adversaries or `EnvComponent` environments.
* **Inherited VOPRF model:** fixed two-party (`Fin 2`), single-session, single-pending-slot, static
  corruption `C`, local (simulator-programmable, non-global) `fro`, implicit trusted setup `gen`,
  shared write-once `pubKey`, implicit authenticated single-in-flight honest-sender channels, and
  RFC 9497 mode `0x01` deviations of `UCVOPRF.Protocol`.
* **Sampling budgets:** total-call budgets cover exact `voprfReal` and `voprfSim` (one `unifSpec`
  call per `ProbComp.uniform` or `dyadicSample`). Fair-coin `voprfRealSampled` fails state-uniform
  `Machine.IsBounded` (`not_isBounded_voprfRealSampled`) because `voprfROSampled` stores `secParam`
  in `RandomOracleState`, and both sampled machines flip `κ + (encNat (F.order d)).length` coins on
  caller-supplied `d : F.Desc`; fair-coin total-call budgets need a `κ`-fixed, descriptor-clamped
  proxy. Completion and security count only external queries for every `F`.
* **Fuel, reductions, ITM boundary:** general asymptotic lifts take explicit query-uniform `tA κ`
  (`AdversaryRequestCostBounded` may grow with request length) and `bZ κ z`; the dummy lift fixes
  `tA = 1` and derives polynomial-time `B` from `HasPolyRequestCost`. Concrete bounds expose
  `voprfGapCDHRed` and `voprfOMGapDHRed` without hardness or admissibility premises; only
  `voprfGapCDHRedCut` and `voprfOMGapDHRedCut` carry `IsOraclePPTOn`. `Protocol.IsPPT` for
  `voprfRealSampled`/`fvoprf` and `Computational.BoundedEmulation` are not proved here.
  Fuel sharpness is proved at `bZ = 1` for `dummyAdversary` and `voprfSimSampled` (`0 ∉ C` on the
  ideal side). No ITM UC [Canetti2020] equivalence is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions (OPRFs)
  Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], RFC 9497, §§2.2.1–2.2.2, 3.1,
  3.3.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC.OPRF Cslib.Crypto.Protocols.UC.VOPRF
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem voprfSimSampled_isExtQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (voprfSimSampled F outBits κ C).IsExtQueryBounded 2 :=
  voprfSimSampledHandle_isQueryBounded F outBits κ C

/-! ### Sampling-call budgets and zero-timeout completion -/

section BudgetsAndCompletion

variable (F : DecodablePrimeOrderGroupFamily) {gen : ℕ → ProbComp F.Desc} (outBits : ℕ → ℕ)
  {AdvQ AdvR : Type}
  (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
  (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
  (κ : ℕ) (z : List Bool)

/-- Reachable-run `unifSpec`-call budget for exact `voprfReal` in `ucTypedPushSystem`. -/
theorem isQueryBounded_run_voprfReal_typedPush {qGen tA tZ : ℕ}
    (hgen : (gen κ).IsQueryBounded qGen) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (voprfReal F gen outBits) A C Z κ) z fuel).IsQueryBounded
      (tA + max (qGen + 1) 2 + fuel * max tZ (max tA (max (qGen + 1) 2))) :=
  isQueryBounded_run_ucTypedPushSystem (voprfReal_isBounded F outBits C hgen) hA hZ fuel

/-- Reachable-run `unifSpec`-call budget for `fvoprf` with `compSim (voprfSim F outBits) A`
(`voprfSim` uses at most `5` calls per activation, `fvoprf` at most `max qGen 1`). -/
theorem isQueryBounded_run_fvoprf_voprfSim_typedPush {qGen tA tZ : ℕ}
    (hgen : (gen κ).IsQueryBounded qGen) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol
        (compSim (voprfSim F outBits) A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound 5 tA + max qGen 1 +
        fuel * max tZ (max (ucCompSimBound 5 tA) (max qGen 1))) :=
  isQueryBounded_run_ucTypedPushSystem (fvoprf_isBounded κ C hgen)
    (hA.comp (by simpa only [Polynomial.eval_C] using voprfSim_polyBounded F outBits κ C)) hZ fuel

variable (gen) {A C Z κ z} {bZ tA fuel : ℕ}
  (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
include hZ hA

/-- Zero timeout probability for `(fvoprf, compSim (voprfSimSampled F outBits) A)` at
`ucPullBridgeFuel bZ (tA * 2)`, independent of private fair-coin draws and group orders. -/
theorem eval_run_fvoprf_voprfSimSampled_typedPush_none_eq_zero
    (hfuel : ucPullBridgeFuel bZ (tA * 2) ≤ fuel) :
    (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol
      (compSim (voprfSimSampled F outBits) A) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (hA.comp (voprfSimSampled_isExtQueryBounded F outBits κ C)) hfuel

/-- Zero timeout probability for `(fvoprf, compSim (voprfSim F outBits) A)` at `tA * 2` fuel. -/
theorem eval_run_fvoprf_voprfSim_typedPush_none_eq_zero
    (hfuel : ucPullBridgeFuel bZ (tA * 2) ≤ fuel) :
    (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol
      (compSim (voprfSim F outBits) A) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (hA.comp (voprfSim_isExtQueryBounded_two F outBits κ C)) hfuel

end BudgetsAndCompletion

private theorem le_of_isQueryBounded_sampleList :
    ∀ n m, (Cslib.BitString.sampleList n).IsQueryBounded m → n ≤ m
  | 0, _, _ => Nat.zero_le _
  | n + 1, m, hm => by
    rw [Cslib.BitString.sampleList, ProbComp.uniform, ProbComp.unifFin,
      PFunctor.FreeM.map_eq_map, bind_map_left] at hm
    simp only [bind_pure_comp, OracleComp.query] at hm
    obtain ⟨h1, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hm
    have hrec := le_of_isQueryBounded_sampleList n (m - 1)
      ((OracleComp.isCostBounded_map_iff _ _ _).mp (hc 0))
    omega

private theorem isQueryBounded_backdoor_of_compose {n B : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type} {C : Finset (Fin n)}
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (hb : ((hybridWrap M).comp (corruptRouter C P)).IsBounded B)
    (sH : M.State) (sR : P.State) (q : NQ) :
    (Machine.closeProgram ((P.handle (.inr q)).run sR)).IsQueryBounded B := by
  let Q {α} (p : ProbOracleComp OracleSpec.empty α) := (Machine.closeProgram p).IsQueryBounded B
  have hmap {α β} (f : α → β) {p : ProbOracleComp OracleSpec.empty α} (h : Q (f <$> p)) : Q p :=
    (OracleComp.isCostBounded_map_iff f _ B).mp (Machine.closeProgram_map f p ▸ h)
  have h1 : Q ((corruptRouter C P).runFrom
      (((hybridWrap (NR := RoutedNetR SubOut NR) M).handle (.inr (.inr (.inr q)))).run sH) sR) :=
    hmap (Equiv.prodAssoc _ _ _)
      (Machine.isQueryBounded_closeProgram (hb.2 (.inr (.inr (.inr q))) (sH, sR)))
  have h2 := (congrArg (fun p => Q ((corruptRouter C P).runFrom p sR))
    (hybridWrap_handle_inr_inr (NR := RoutedNetR SubOut NR) M (.inr q) sH)).mp h1
  have h3 := hmap _ ((congrArg Q (Machine.runFrom_map (corruptRouter C P) _ _ sR)).mp h2)
  have h4 : Q (((Sum.inr : NR → RoutedNetR SubOut NR) <$> P.handle (.inr q)).run sR) :=
    (congrArg Q (Machine.runFrom_query (corruptRouter C P) (.inr (.inr q)) sR)).mp h3
  rw [StateT.run_map] at h4
  exact hmap _ h4

/-- `voprfRealSampled` is never state-uniformly `Machine.IsBounded B`: a `RandomOracleState` with
`secParam = B + 1` (unreachable when `κ ≠ B + 1`) makes a fresh `hashGroup` backdoor query flip
`B + 1 + (encNat (F.order d)).length > B` fair coins. -/
theorem not_isBounded_voprfRealSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (B : ℕ) :
    ¬ (voprfRealSampled F gen outBits κ C).IsBounded B := by
  intro hb
  obtain ⟨d, _⟩ := (gen κ).eval.support_nonempty
  let sR : RandomOracleState (VOPRFROQuery F) VOPRFROValue := { secParam := B + 1, cache := [] }
  have hro : (Machine.closeProgram (ProbOracleComp.sample
      (evalRandomOracle (voprfROSampleDyadic F outBits) (.hashGroup d []) sR))).IsQueryBounded B :=
    isQueryBounded_backdoor_of_compose (voprfHybridSampled F gen κ C)
      ((voprfROSampled F outBits).toProtocol κ C) hb
      ({ desc := d, key := 0 } : VOPRFProtoState F) sR (.hashGroup d [])
  rw [Machine.closeProgram_sample] at hro
  simp only [evalRandomOracle, StateT.run, sR, Cslib.memoize_nil, voprfROSampleDyadic,
    sampleUnitElemSampled, bind_assoc, pure_bind] at hro
  rw [bind_pure_comp] at hro
  simp only [PrimeOrderGroupFamily.sampleNonzeroExp, ProbComp.sampleModNat,
    ProbComp.sampleBinaryNat, OracleComp.isCostBounded_map_iff] at hro
  exact absurd (le_of_isQueryBounded_sampleList _ B hro) (by omega)

/-! ### Concrete security and honest-run correctness -/

private theorem closeTo_run_of_advantage {n : ℕ} {In Out N₁ R₁ N₂ R₂ AdvQ AdvR : Type}
    {π : Protocol n In Out N₁ R₁} {φ : Protocol n In Out N₂ R₂}
    {A : ExecAdversary n In Out N₁ R₁ AdvQ AdvR} {S : ExecAdversary n In Out N₂ R₂ AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR} {κ bZ tA tS fuel₁ fuel₂ : ℕ}
    {z : List Bool} {ε : ℝ≥0} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hS : (S κ C).IsExtQueryBounded tS)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tS ≤ fuel₂)
    (hadv : UC.advantage π φ A S C Z κ z ≤ ε) :
    CloseTo (run (ucTypedPushSystem π A C Z κ) z fuel₁).eval
      (run (ucTypedPushSystem φ S C Z κ) z fuel₂).eval ε := by
  rw [eval_run_ucTypedPushSystem π A C Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem φ S C Z κ z hZ hS hfuel₂]
  exact (Game.closeTo_iff_advantage_le.mpr hadv).map some

section ConcreteSecurity

variable (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)

section GeneralAdv

variable {AdvQ AdvR : Type}
  (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)

/-- Exact-sampling concrete error of `voprfReal` vs `(fvoprf, compSim (voprfSim F outBits) A)` at
corruption set `C`, order lower bound `M`, and absorbed query bound `q` (`0` for `{0, 1}`, `q / M`
for `{0}`, and `voprfGapCDHRed` / `voprfOMGapDHRed` plus `2 * q / 2 ^ κ + (q * (q + 1) / 2) / M`
for `∅` / `{1}`). Adding `(6 * q + 1) / 2 ^ κ` gives the fair-coin bound. -/
@[expose] noncomputable def voprfPushError (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (M q : ℕ) : ℝ≥0 :=
  if (0 : Fin 2) ∈ C then if (1 : Fin 2) ∈ C then 0 else (q : ℝ≥0) / (M : ℝ≥0)
  else if C = ∅ then
    Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
      (voprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
      (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0)
  else
    F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
      (voprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
      (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0)

/-- Supremum over honest-server (`0 ∉ test.corrupted`) tests admitted by `Within` at `(κ, r)` of the
`voprfGapCDHRed` (`C = ∅`) and `voprfOMGapDHRed` (`C = {1}`) success probabilities (`0` if none). -/
@[expose] noncomputable def voprfDHError {Res : Type*}
    (Within : ℕ → Res → UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop)
    (κ : ℕ) (r : Res) : ℝ≥0 :=
  ⨆ test : {test // Within κ r test ∧ (0 : Fin 2) ∉ test.corrupted},
    if test.val.corrupted = ∅ then
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRed F outBits A test.val.env (fun _ => pure test.val.aux)) κ)
    else
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (voprfOMGapDHRed F outBits A test.val.env (fun _ => pure test.val.aux)) κ

section Pointwise

variable (C : Finset (Fin 2))
  (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
  (κ : ℕ) (z : List Bool) {M bZ tA fuel₁ fuel₂ : ℕ}
  (hM : 0 < M) (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
  (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
  (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 2) ≤ fuel₂)
include hM hgen hZ hA hfuel₁ hfuel₂

/-- **Exact-sampling total-variation push bound** across every static corruption set `C` (timeouts
included, `0` at `C = {0, 1}`), with no hardness or reduction-admissibility premises. -/
theorem closeTo_run_voprf_typedPush :
    CloseTo (run (ucTypedPushSystem (voprfReal F gen outBits) A C Z κ) z fuel₁).eval
      (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol
        (compSim (voprfSim F outBits) A) C Z κ) z fuel₂).eval
      (voprfPushError F gen outBits A C Z κ z M (max tA 1 * bZ)) :=
  closeTo_run_of_advantage hZ hA (hA.comp (voprfSim_isExtQueryBounded_two F outBits κ C))
    hfuel₁ hfuel₂ (advantage_voprf_all_corruptions F gen outBits A C Z κ z hM hgen
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ))

/-- **Fair-coin total-variation push bound** across every static corruption set `C` (timeouts
included), adding `(6 * q + 1) / 2 ^ κ` (`q = max tA 1 * bZ`) to `voprfPushError`, with no hardness
or reduction-admissibility premises. -/
theorem closeTo_run_voprfSampled_typedPush :
    CloseTo (run (ucTypedPushSystem (voprfRealSampled F gen outBits) A C Z κ) z fuel₁).eval
      (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol
        (compSim (voprfSimSampled F outBits) A) C Z κ) z fuel₂).eval
      (voprfPushError F gen outBits A C Z κ z M (max tA 1 * bZ) +
        (6 * (max tA 1 * bZ : ℕ) + 1) / 2 ^ κ : ℝ≥0) :=
  closeTo_run_of_advantage hZ hA (hA.comp (voprfSimSampled_isExtQueryBounded F outBits κ C))
    hfuel₁ hfuel₂ <| (advantage_voprfSampled_all_corruptions F gen outBits A C Z κ z hM hgen
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)).trans_eq (by
        unfold voprfPushError
        split_ifs <;> ring)

end Pointwise

section Within

variable {Res : Type*} {M : ℕ → ℕ}
  {Within : ℕ → Res → UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop}
  {bZ : ℕ → Res → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
  (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d)
  (hZ : ∀ κ r test, Within κ r test → ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
  (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ test.aux)
  (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ * 2) ≤ fuel₂ κ test.aux)
include hM hgen hZ hfuel₁ hfuel₂

private theorem voprfSampled_typedPush_of_error {ε : ℕ → Res → ℝ≥0}
    (hA : ∀ κ r test, Within κ r test → (A κ test.corrupted).IsExtQueryBounded (tA κ))
    (herr : ∀ κ r test, Within κ r test →
      voprfPushError F gen outBits A test.corrupted test.env κ test.aux (M κ)
        (max (tA κ) 1 * bZ κ r) + (6 * (max (tA κ) 1 * bZ κ r : ℕ) + 1 : ℝ≥0) / 2 ^ κ ≤ ε κ r) :
    Game.IndistinguishableWithin (ucTypedPushGame (voprfRealSampled F gen outBits) A fuel₁)
      (ucTypedPushGame (fvoprf gen outBits).toProtocol
        (compSim (voprfSimSampled F outBits) A) fuel₂) Within ε :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => (advantage_voprfSampled_all_corruptions F gen outBits A test.corrupted
      test.env κ test.aux (hM κ) (hgen κ) (Machine.isExtQueryBounded_link
        (Machine.isExtQueryBounded_liftRight _ (hA κ r test hw)) (hZ κ r test hw))).trans <|
      (le_of_eq (by
        unfold voprfPushError
        split_ifs <;> ring)).trans (herr κ r test hw))
    (fun κ r test hw => ⟨_, _, hZ κ r test hw, hA κ r test hw, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨_, _, hZ κ r test hw,
      (hA κ r test hw).comp (voprfSimSampled_isExtQueryBounded F outBits κ _), hfuel₂ κ r test hw⟩)

/-- **Concrete fair-coin push realization across all static corruption sets:** within
`voprfDHError + (8 * q + 1) / 2 ^ κ + (q * (q + 1) / 2) / M κ` (`q = max (tA κ) 1 * bZ κ r`), with
no hardness or reduction-admissibility premises. -/
theorem voprfSampled_typedPush_indistinguishableWithin
    (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ)) :
    Game.IndistinguishableWithin (ucTypedPushGame (voprfRealSampled F gen outBits) A fuel₁)
      (ucTypedPushGame (fvoprf gen outBits).toProtocol
        (compSim (voprfSimSampled F outBits) A) fuel₂) Within
      (fun κ r => let q := max (tA κ) 1 * bZ κ r
        voprfDHError F gen outBits A Within κ r + (8 * q + 1 : ℝ≥0) / 2 ^ κ +
          ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M κ : ℝ≥0)) := by
  refine voprfSampled_typedPush_of_error F gen outBits A hM hgen hZ hfuel₁ hfuel₂
    (fun κ _ test _ => hA κ test.corrupted) fun κ r test hw => ?_
  set q := max (tA κ) 1 * bZ κ r
  have h68 : (6 * q + 1 : ℝ≥0) / 2 ^ κ ≤ (8 * q + 1 : ℝ≥0) / 2 ^ κ := by
    gcongr
    norm_num
  have hqq : (q : ℝ≥0) / (M κ : ℝ≥0) ≤ ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M κ : ℝ≥0) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr
      (by cases q <;> nlinarith))) zero_le
  unfold voprfPushError
  split_ifs with h0 _ hE
  · exact (zero_add _).le.trans ((h68.trans le_add_self).trans le_self_add)
  · exact (add_comm _ _).le.trans ((add_le_add h68 hqq).trans (add_le_add_left le_add_self _))
  all_goals
    rw [show ∀ x : ℝ≥0, x + (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M κ : ℝ≥0) +
        (6 * q + 1 : ℝ≥0) / 2 ^ κ = x + (8 * q + 1 : ℝ≥0) / 2 ^ κ +
        ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M κ : ℝ≥0) from fun _ => by ring]
    refine add_le_add_left (add_le_add_left (le_ciSup_of_le ⟨1, ?_⟩ ⟨test, hw, h0⟩ ?_) _) _
    · rintro _ ⟨_, rfl⟩
      dsimp only
      split_ifs <;> exact Game.succProbability_le_one _
    · simp only [hE, ↓reduceIte, le_rfl]

/-- **Unconditional fair-coin push realization for a corrupted server (`0 ∈ C`):** error
`(6 * q + 1) / 2 ^ κ` for `C = {0, 1}` and `(6 * q + 1) / 2 ^ κ + q / M κ` for `C = {0}`
(`q = max (tA κ) 1 * bZ κ r`), with no DH assumptions. -/
theorem voprfSampled_typedPush_corrupt_indistinguishableWithin {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (hC : ∀ κ r test, Within κ r test → test.corrupted = C)
    (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) :
    Game.IndistinguishableWithin (ucTypedPushGame (voprfRealSampled F gen outBits) A fuel₁)
      (ucTypedPushGame (fvoprf gen outBits).toProtocol
        (compSim (voprfSimSampled F outBits) A) fuel₂) Within
      (fun κ r => let q := max (tA κ) 1 * bZ κ r
        if (1 : Fin 2) ∈ C then (6 * q + 1 : ℝ≥0) / 2 ^ κ
        else (6 * q + 1 : ℝ≥0) / 2 ^ κ + (q : ℝ≥0) / (M κ : ℝ≥0)) :=
  voprfSampled_typedPush_of_error F gen outBits A hM hgen hZ hfuel₁ hfuel₂
    (fun κ r test hw => hC κ r test hw ▸ hA κ) fun κ r test hw => by
      simp only [voprfPushError, hC κ r test hw, h0, ↓reduceIte]
      split_ifs <;> exact le_of_eq (by ring)

end Within

end GeneralAdv

/-- **Dummy-adversary fair-coin total-variation push bound** against bare `voprfSimSampled` at fuels
`ucPullBridgeFuel bZ 1` and `ucPullBridgeFuel bZ 2`. -/
theorem closeTo_run_voprfSampled_dummy_typedPush (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
    (κ : ℕ) (z : List Bool) {M bZ fuel₁ fuel₂ : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ 2 ≤ fuel₂) :
    CloseTo (run (ucTypedPushSystem (voprfRealSampled F gen outBits)
        (dummyAdversary 2 _ _) C Z κ) z fuel₁).eval
      (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol
        (voprfSimSampled F outBits) C Z κ) z fuel₂).eval
      (voprfPushError F gen outBits (dummyAdversary 2 _ _) C Z κ z M bZ +
        (6 * bZ + 1) / 2 ^ κ : ℝ≥0) :=
  closeTo_run_of_advantage hZ (Machine.isExtQueryBounded_id _)
    (voprfSimSampled_isExtQueryBounded F outBits κ C) hfuel₁ hfuel₂ <|
    (advantage_voprfSampled_dummy_all_corruptions F gen outBits C Z κ z hM hgen hZ).trans_eq (by
      unfold voprfPushError
      split_ifs <;> ring)

/-- **Unconditional pre-`publishPK` dummy push realization for exact `voprfReal`** across all four
static corruption sets (`bZ κ r / M κ`, `0 < M κ ≤ F.order d - 1`), external-query bounds only. -/
theorem voprf_typedPush_prePublishPK_dummy_indistinguishableWithin {Res : Type*} {M : ℕ → ℕ}
    (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d - 1)
    {Within : ℕ → Res → UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) → Prop}
    {bZ : ℕ → Res → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hpre : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted ∨
      ProbOracleComp.QueriesSatisfy IsPrePublishPKQuery (test.env κ test.aux))
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 2 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (voprfReal F gen outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fvoprf gen outBits).toProtocol (voprfSim F outBits) fuel₂)
      Within (fun κ r => (bZ κ r : ℝ≥0) / (M κ : ℝ≥0)) :=
  ucTypedPushGame_indistinguishableWithin
    ((voprf_prePublishPK_dummy_indistinguishableWithin F gen outBits hM hgen).of_within bZ
      fun κ r test hw => by
        by_cases h0 : (0 : Fin 2) ∈ test.corrupted
        · exact Or.inl ⟨h0, isCostBounded_voprfChalCost_of_isQueryBounded (hZ κ r test hw)⟩
        · refine Or.inr ⟨h0, by
            simpa only [absorbAdversary_dummy] using (hpre κ r test hw).resolve_left h0,
            (hZ κ r test hw).of_le fun q => ?_⟩
          rcases q with _ | (_ | (_ | (_ | (⟨_, roQ⟩ | roQ)))) <;> try exact Nat.zero_le _
          all_goals cases roQ <;> simp [voprfHashOutCost])
    (fun κ r test hw => ⟨_, 1, hZ κ r test hw, Machine.isExtQueryBounded_id _, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨_, 2, hZ κ r test hw, voprfSim_isExtQueryBounded_two F outBits κ _,
      hfuel₂ κ r test hw⟩)

/-- **Honest-run correctness in `UC.TypedPush`:** on `voprfHonestTest F x` (`C = ∅`), `voprfReal`
(`fuel₁ ≥ 37`) and `(fvoprf, voprfSim)` (`fuel₂ ≥ 55`) both output `true` with probability `1`. -/
theorem voprf_typedPush_honestTest_eq_pure_true (x : List Bool) (κ : ℕ)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hfuel₁ : ucPullBridgeFuel 9 1 ≤ fuel₁ κ []) (hfuel₂ : ucPullBridgeFuel 9 2 ≤ fuel₂ κ []) :
    ucTypedPushGame (voprfReal F gen outBits) (dummyAdversary 2 _ _) fuel₁
        (voprfHonestTest F x) κ = PMF.pure true ∧
      ucTypedPushGame (fvoprf gen outBits).toProtocol (voprfSim F outBits) fuel₂
        (voprfHonestTest F x) κ = PMF.pure true := by
  have hZ : ProbOracleComp.IsQueryBounded ((voprfHonestTest F x).env κ []) 9 :=
    (voprfHonestTest_ucWithinCalls F x κ).of_le fun q => by cases q <;> simp
  exact ⟨(ucTypedPushGame_eq_ucGame _ (dummyAdversary 2 _ _) fuel₁ hZ
      (Machine.isExtQueryBounded_id _) hfuel₁).trans
      (ucDummyGame_voprfReal_honestTest_eq_pure_true F gen outBits x κ),
    (ucTypedPushGame_eq_ucGame _ (voprfSim F outBits) fuel₂ hZ
      (voprfSim_isExtQueryBounded_two F outBits κ ∅) hfuel₂).trans
      (ucGame_fvoprf_voprfSim_honestTest_eq_pure_true F gen outBits x κ)⟩

end ConcreteSecurity

/-! ### Asymptotic and execution-capped (`Profile.execCut`) push realizations -/

section ExecCut

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
  {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}
  (hgen : IsPPTOn encUnary F.encDesc gen) (hout : ComputableInPolyTime out encUnary encUnary)
  {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (VOPRFRealNetQ F) (VOPRFRealNetR F) Q R}
include hgen hout

/-- Conditional sampled push-closeness step without steadiness: lifts
`close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost` for strict-PPT request-cost-bounded (possibly
non-steady) `A` and `Z`, with explicit `bZ` and `tA`. Per-corruption premises: `{0, 1}`
unconditional, `{0}` negligible expected inverse group order, `∅` `GapCDH`, and `{1}`
`DecodablePrimeOrderGroupFamily.OneMoreGapDH` (novel to this library); not a cited result. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem close_voprfSampled_typedPush_of_gapCDH_oneMoreGapDH_of_cost
    {Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) Q R}
    (hA : A.IsPPT (voprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (voprfRealNetPort F dd) control A) (C : Finset (Fin 2))
    (hInv : C = {0} → Negligible fun κ => (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hGap : C = ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hOM : C = {1} → F.OneMoreGapDH (fun κ => (gen κ).eval))
    (hZ : Z.IsPPT (voprfPartyPort F dd) control)
    (hz : HasPolyRequestCost (voprfPartyPort F dd) control Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hqZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hqA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) :
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem (voprfRealSampled F gen out) A C Z κ) z (fuel κ z))
      (fun κ z => exec (ucTypedPushSystem (fvoprf gen out).toProtocol
        (compSim (voprfSimSampled F out) A) C Z κ) z (fuel κ z)) :=
  typedPush_of_close (close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost F dd hgen hout hA ha C
      hInv hGap hOM hZ hz)
    hqZ hqA (fun κ => (hqA κ).comp (voprfSimSampled_isExtQueryBounded F out κ C))
    (fun κ z => (ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel

section Steady

variable (scope : Finset (Fin 2) → Prop)
  (ha : SteadyAdversaryAdmissible (voprfRealNetPort F dd) control A)
include ha

/-- Conditional execution-capped push-realization step with exact per-corruption premises: carries
every `voprfExecCutSource` test into `Computational.Profile.execCut` under
`compSim (voprfSimSampled F out) A` with closeness at `ucPullBridgeFuel (bZ κ z) (tA κ * 2)`.
Per-corruption premises: `{0, 1}` unconditional, negligible expected inverse group order when
`scope {0}`, `GapCDH` when `scope ∅`, and `DecodablePrimeOrderGroupFamily.OneMoreGapDH` (novel to
this library) when `scope {1}`; not a cited result. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem voprfSampled_typedPush_execCut_of_gapCDH_oneMoreGapDH
    (hInv : scope {0} → Negligible fun κ => (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hGap : scope ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hOM : scope {1} → F.OneMoreGapDH (fun κ => (gen κ).eval)) :
    let tgt := Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
      (fvoprf gen out).toProtocol
    let S := compSim (voprfSimSampled F out) A
    tgt.Eligible control S ∧ ∀ C Z,
      (voprfExecCutSource F dd control scope).Tests (voprfPartyPort F dd) control A C Z →
      tgt.Tests (voprfPartyPort F dd) control S C Z ∧ ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
      (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) →
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (voprfRealSampled F gen out) A C Z κ) z (fuel κ z))
        (fun κ z => exec (ucTypedPushSystem (fvoprf gen out).toProtocol S C Z κ) z (fuel κ z)) := by
  have hw := voprfSampled_execCut_witness_of_gapCDH_of_oneMoreGapDH F dd hgen hout control scope
    hInv hGap hOM ha
  exact ⟨hw.eligible, fun C Z hT => ⟨hw.carry C Z hT, fun hqZ hqA hfuel =>
    typedPush_of_close (hw.close C Z hT) hqZ hqA
      (fun κ => (hqA κ).comp (voprfSimSampled_isExtQueryBounded F out κ C))
      (fun κ z => (ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel⟩⟩

/-- **Execution-capped push realization under `GapCDH`** for any corruption policy excluding `{1}`
(`∅`, `{0}`, `{0, 1}`), deriving negligible expected inverse group order from `GapCDH.cdh`. -/
theorem voprfSampled_typedPush_execCut_of_gapCDH (hscope : ¬ scope {1})
    (hGap : F.GapCDH (fun κ => (gen κ).eval)) :
    let tgt := Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
      (fvoprf gen out).toProtocol
    let S := compSim (voprfSimSampled F out) A
    tgt.Eligible control S ∧ ∀ C Z,
      (voprfExecCutSource F dd control scope).Tests (voprfPartyPort F dd) control A C Z →
      tgt.Tests (voprfPartyPort F dd) control S C Z ∧ ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
      (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) →
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (voprfRealSampled F gen out) A C Z κ) z (fuel κ z))
        (fun κ z => exec (ucTypedPushSystem (fvoprf gen out).toProtocol S C Z κ) z (fuel κ z)) :=
  voprfSampled_typedPush_execCut_of_gapCDH_oneMoreGapDH F dd hgen hout control scope ha
    (fun _ => hGap.cdh.negligible_expected_inv_order) (fun _ => hGap) (fun h => (hscope h).elim)

/-- Conditional execution-capped push-realization step under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH` (novel to this library) for any static corruption
policy `scope` (including `fun _ => True`), deriving `GapCDH` and negligible expected inverse
group order from `OneMoreGapDH`; not a cited result. -/
theorem voprfSampled_typedPush_execCut_of_oneMoreGapDH
    (hOM : F.OneMoreGapDH (fun κ => (gen κ).eval)) :
    let tgt := Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
      (fvoprf gen out).toProtocol
    let S := compSim (voprfSimSampled F out) A
    tgt.Eligible control S ∧ ∀ C Z,
      (voprfExecCutSource F dd control scope).Tests (voprfPartyPort F dd) control A C Z →
      tgt.Tests (voprfPartyPort F dd) control S C Z ∧ ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
      (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 2) ≤ fuel κ z) →
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (voprfRealSampled F gen out) A C Z κ) z (fuel κ z))
        (fun κ z => exec (ucTypedPushSystem (fvoprf gen out).toProtocol S C Z κ) z (fuel κ z)) :=
  voprfSampled_typedPush_execCut_of_gapCDH_oneMoreGapDH F dd hgen hout control scope ha
    (fun _ => hOM.negligible_expected_inv_order) (fun _ => hOM.gapCDH) (fun _ => hOM)

end Steady

/-- Conditional dummy-adversary execution-capped push-realization step against bare
`voprfSimSampled`: derives a polynomial-time computable query bound `B` directly from
`HasPolyRequestCost` (`tA = 1`). Per-corruption premises: `{0, 1}` unconditional, `{0}` negligible
expected inverse group order, `∅` `GapCDH`, and `{1}`
`DecodablePrimeOrderGroupFamily.OneMoreGapDH` (novel to this library); not a cited result. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem voprfSampled_typedPush_dummy_execCut_of_gapCDH_oneMoreGapDH (C : Finset (Fin 2))
    (hInv : C = {0} → Negligible fun κ => (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hGap : C = ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hOM : C = {1} → F.OneMoreGapDH (fun κ => (gen κ).eval))
    {Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))}
    (hZ : Z.IsPPT (voprfPartyPort F dd) (voprfRealNetPort F dd))
    (hz : HasPolyRequestCost (voprfPartyPort F dd) (voprfRealNetPort F dd) Z) :
    let tgt := Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd)
      (voprfRealNetPort F dd) (fvoprf gen out).toProtocol
    tgt.Eligible (voprfRealNetPort F dd) (voprfSimSampled F out) ∧
      tgt.Tests (voprfPartyPort F dd) (voprfRealNetPort F dd) (voprfSimSampled F out) C Z ∧
      ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ {fuel : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (B (κ, z)) 2 ≤ fuel κ z) →
          UC.Computational.Close
            (fun κ z => exec (ucTypedPushSystem (voprfRealSampled F gen out)
              (dummyAdversary 2 _ _) C Z κ) z (fuel κ z))
            (fun κ z => exec (ucTypedPushSystem (fvoprf gen out).toProtocol
              (voprfSimSampled F out) C Z κ) z (fuel κ z)) := by
  have hS := isPPT_voprfSimSampled F dd hout
  obtain ⟨B, hB, hb⟩ := hz
  have hqZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (B (κ, z)) := fun κ z =>
    (hb κ z).of_le fun q => by cases q <;> simp [WordInterface.requestCost]
  have hcl := close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost F dd hgen hout
    (Adversary.isPPT_dummyAdversary 2 (voprfRealNetPort F dd))
    (steadyAdversaryAdmissible_dummy 2 (voprfRealNetPort F dd)).requestCostBounded
    C hInv hGap hOM hZ ⟨B, hB, hb⟩
  have hcl' := hcl.trans (UC.Computational.Close.of_eval_eq fun κ z => by
    rw [exec_compSim, absorbAdversary_dummy])
  exact ⟨⟨hS, trivial⟩,
    ⟨hZ, (hS.liftAdversary (party := voprfPartyPort F dd)).replyCapOn_of_cost C Z ⟨B, hB, hb⟩,
      protocolCap_fvoprf_voprfSimSampled F dd hgen hout C hB.polyBounded hqZ⟩,
    B, hB, fun hfuel => typedPush_of_close hcl' hqZ (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => voprfSimSampled_isExtQueryBounded F out κ C)
      (fun κ z => (ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel⟩

end ExecCut

/-! ### Exact fuel-timeout sharpness separations -/

/-- Minimal one-query environment sending one routed `publishPK` query and deciding `true`,
specializing `pushProbeEnv`. -/
@[expose] def voprfProbeEnv (F : DecodablePrimeOrderGroupFamily) :
    Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
  pushProbeEnv (.inr (.inl .publishPK))

/-- `voprfProbeEnv F` makes at most one total call. -/
theorem voprfProbeEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (voprfProbeEnv F κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem voprfProbeEnv_isExtQueryBounded (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (z : List Bool) : ProbOracleComp.IsQueryBounded (voprfProbeEnv F κ z) 1 :=
  (voprfProbeEnv_isQueryBounded F κ z).of_le fun q => by cases q <;> simp

private theorem eval_runFrom_proto_two_eq_none {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : SystemState (ucTypedPushSystem π A C Z κ)) (rq : RoutedNetQ n In NetQ)
    (ho : ts.output = none) (ht : ts.token = .node .proto ⟨.netQuery, rq⟩) (hh : ts.halted = ∅) :
    (runFrom (ucTypedPushSystem π A C Z κ) 2 ts st).eval.map (fun x => x.1.output) =
      PMF.pure none := by
  let S := ucTypedPushSystem π A C Z κ
  rw [runFrom_succ_node S 1 ho ht (by simp [hh])]
  obtain ⟨p, hp⟩ : ∃ p : ProbComp (RoutedNetR Out NetR × (S.comp .proto).State),
      (S.comp .proto).handle ⟨.netQuery, rq⟩ (st.node .proto) =
        p >>= fun y => pure (.emit .netReply y.1, y.2) := ⟨_, rfl⟩
  rw [hp, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  drop_uniform with y
  rw [pure_bind]
  dsimp only
  rw [runFrom_succ_node S 0 (ts := SchedulerState.stepNode S.wiring .proto ts (.emit .netReply y.1))
    (i := .adv) (input := ⟨.netReply, y.1⟩) ho rfl (show PushRole.adv ∉ ts.halted by simp [hh])]
  simp only [runFrom_zero, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  drop_uniform with o
  cases o.1 <;> exact congrArg PMF.pure ho

private theorem eval_run_voprfSimSampled_probe_six (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem (fvoprf gen outBits).toProtocol (voprfSimSampled F outBits) C
      (voprfProbeEnv F) κ) z 6).eval = PMF.pure none := by
  let S := ucTypedPushSystem (fvoprf gen outBits).toProtocol (voprfSimSampled F outBits) C
    (voprfProbeEnv F) κ
  let q : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) := .inr (.inl .publishPK)
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans (PMF.bind_const _ (PMF.pure none))
  rw [eval_init_ucTypedPushSystem] at hst
  supp_cases hst with ⟨sA, hsA, sP, hsP, rfl⟩
  have hsA' : sA = ({ secParam := κ } : VOPRFSimState F) :=
    (PMF.mem_support_pure_iff (α := VOPRFSimState F) _ _).mp hsA
  subst hsA'
  supp_cases hsP [IdealFunctionality.toProtocol, fvoprf] with ⟨d, _, rfl⟩
  let s₀ : VOPRFState F.Desc (List Bool) :=
    { secParam := κ, param := d,
      serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) }
  rw [runFrom_succ_env_of_pure S 5 (d := .start z) (out := .emit .advQuery q) rfl rfl rfl,
    runFrom_succ_node_of_pure S 4 (i := .adv) (input := ⟨.advQuery, q⟩)
      (out := .emit .netQuery (.inr .status)) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node_of_pure S 3 (i := .proto) (input := ⟨.netQuery, .inr .status⟩)
      (out := .emit .netReply (.inr (.status s₀.toStatus))) (s' := s₀) rfl rfl
      (Finset.notMem_empty _) rfl,
    runFrom_succ_node S 2 (i := .adv) (input := ⟨.netReply, .inr (.status s₀.toStatus)⟩)
      rfl rfl (Finset.notMem_empty _)]
  rw [ProbComp.eval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure none) fun o ho => ?_).trans
    (PMF.bind_const _ _)
  have ho' : o ∈ (ucAdvAction <$> UC.advance (do
      let c₀ ← voprfSimInitCoreSampled F κ C s₀.toStatus { secParam := κ }
      if F.encDesc c₀.desc == F.encDesc s₀.toStatus.param then
        let c₁ ← voprfSimSyncBlindedSampled F κ C s₀.toStatus c₀
        let (r, c₂) ← (do
          let (r, c') ← voprfSimHandleNetSampled F κ C s₀.toStatus .publishPK c₁
          pure (Sum.inr (Sum.inl r), c'))
        pure (r, ({ secParam := κ, core := some c₂ } : VOPRFSimState F))
      else pure (Sum.inr (Sum.inl .ack), { secParam := κ }))).eval.support := ho
  simp only [voprfSimInitCoreSampled, h0, ↓reduceIte, VOPRFState.toStatus, s₀, Option.isSome_none,
    bind_assoc, pure_bind, beq_self_eq_true, voprfSimSyncBlindedSampled, Bool.false_eq_true,
    ite_self, voprfSimHandleNetSampled, voprfSimHandleNet, not_false_eq_true, Option.isNone_none,
    and_self, queryNet, ProbOracleComp.query, UC.advance_sample_bind, map_bind,
    ProbComp.eval_bind] at ho'
  obtain ⟨_, _, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho'
  have hk' : o = (.emit .netQuery _, UCAdvState.waiting _) := (PMF.mem_support_pure_iff _ _).mp hk
  subst hk'
  exact eval_runFrom_proto_two_eq_none _ _ C _ κ _ _ _ rfl rfl rfl

private theorem eval_exec_eq_pure_false_of_none_eq_one {Node : Type} [DecidableEq Node]
    [FinEnum Node] {eSig : PortSig} {nSig : Node → PortSig} (S : TypedSystem eSig nSig)
    (z : List Bool) {f f₀ : ℕ} (hf : f ≤ f₀) (h : (run S z f₀).eval none = 1) :
    (exec S z f).eval = PMF.pure false := by
  have hs := (PMF.apply_eq_one_iff _ none).mp
    (le_antisymm (PMF.coe_le_one _ _) (h ▸ eval_run_none_antitone S z hf))
  rw [eval_exec, ← PMF.bind_pure_comp]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r hr => ?_).trans
    (PMF.bind_const _ _)
  exact Set.mem_singleton_iff.mp (hs ▸ hr) ▸ rfl

section Sharpness

variable (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)

/-- **Exact real-side fuel sharpness (`4` vs `5 = ucPullBridgeFuel 1 1`):** for every `C`,
`voprfProbeEnv F` with `dummyAdversary` on `voprfRealSampled` times out with probability `1` at
fuel `4` and `0` at fuel `5`, giving advantage `1` against `(fvoprf, voprfSimSampled)` at `≥ 7`. -/
theorem voprfSampled_typedPush_real_fuel_sharpness (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    {fuel₂ : ℕ} (hfuel₂ : ucPullBridgeFuel 1 2 ≤ fuel₂) :
    let R := ucTypedPushSystem (voprfRealSampled F gen outBits) (dummyAdversary 2 _ _) C
      (voprfProbeEnv F) κ
    let I := ucTypedPushSystem (fvoprf gen outBits).toProtocol (voprfSimSampled F outBits) C
      (voprfProbeEnv F) κ
    (run R z 4).eval none = 1 ∧ (run R z 5).eval none = 0 ∧
      Game.advantage (exec R z 4).eval (exec I z fuel₂).eval = 1 := by
  have hZ := voprfProbeEnv_isExtQueryBounded F κ z
  have h4 := eval_run_typedPush_pushProbeEnv_four (voprfRealSampled F gen outBits) C
    (.inr (.inl .publishPK)) κ z
  refine ⟨by simp [voprfProbeEnv, h4], eval_run_ucTypedPushSystem_none_eq_zero _
    (dummyAdversary 2 _ _) C _ κ z hZ (Machine.isExtQueryBounded_id _) (by decide), ?_⟩
  rw [eval_exec_eq_pure_false_of_none_eq_one _ z le_rfl (by simp [voprfProbeEnv, h4]),
    eval_exec_ucTypedPushSystem _ (voprfSimSampled F outBits) C _ κ z hZ
      (voprfSimSampled_isExtQueryBounded F outBits κ C) hfuel₂, voprfProbeEnv,
    eval_exec_pushProbeEnv]
  simp [Game.advantage, Game.succProbability]

/-- **Exact ideal-side (and shared-fuel) sharpness (`6` vs `7 = ucPullBridgeFuel 1 2`):** for
`0 ∉ C`, `voprfSimSampled` issues `status` and `registerKey` on `publishPK`, timing out with
probability `1` at fuel `6` and `0` at `7` (advantage `1` for any `fuel₁ ≥ 5`, incl. `6`). -/
theorem voprfSampled_typedPush_ideal_fuel_sharpness {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (κ : ℕ) (z : List Bool) {fuel₁ : ℕ} (hfuel₁ : ucPullBridgeFuel 1 1 ≤ fuel₁) :
    let R := ucTypedPushSystem (voprfRealSampled F gen outBits) (dummyAdversary 2 _ _) C
      (voprfProbeEnv F) κ
    let I := ucTypedPushSystem (fvoprf gen outBits).toProtocol (voprfSimSampled F outBits) C
      (voprfProbeEnv F) κ
    (run I z 6).eval none = 1 ∧ (run I z 7).eval none = 0 ∧
      Game.advantage (exec R z fuel₁).eval (exec I z 6).eval = 1 := by
  have hZ := voprfProbeEnv_isExtQueryBounded F κ z
  have h6 := eval_run_voprfSimSampled_probe_six F gen outBits h0 κ z
  refine ⟨by simp [h6], eval_run_ucTypedPushSystem_none_eq_zero _ (voprfSimSampled F outBits) C _
    κ z hZ (voprfSimSampled_isExtQueryBounded F outBits κ C) (by decide), ?_⟩
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) C _ κ z hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_exec_eq_pure_false_of_none_eq_one _ z le_rfl (by simp [h6]), voprfProbeEnv,
    eval_exec_pushProbeEnv]
  simp [Game.advantage, Game.succProbability]

/-- Under-fueling one side below its `bZ = 1` threshold while the other meets its own (including
shared fuel `5` or `6`) refutes every one-call bound `ε κ 1 < 1`, regardless of DH hardness. -/
theorem not_voprfSampled_typedPush_indistinguishableWithin_lowFuel {fuel₁ fuel₂ : ℕ}
    (hfuel : (fuel₁ ≤ 4 ∧ ucPullBridgeFuel 1 2 ≤ fuel₂) ∨
      (ucPullBridgeFuel 1 1 ≤ fuel₁ ∧ fuel₂ ≤ 6))
    {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ} (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (voprfRealSampled F gen outBits) (dummyAdversary 2 _ _) fun _ _ => fuel₁)
      (ucTypedPushGame (fvoprf gen outBits).toProtocol (voprfSimSampled F outBits) fun _ _ => fuel₂)
      ucWithinCalls ε := by
  intro h
  have hle := h κ 1 ⟨∅, voprfProbeEnv F, []⟩ (voprfProbeEnv_isQueryBounded F κ [])
  have hZ := voprfProbeEnv_isExtQueryBounded F κ []
  have hadv : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    simp [Game.advantage, Game.succProbability]
  simp only [ucTypedPushGame, typedPushGame] at hle
  rcases hfuel with ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩
  · have h4 := (voprfSampled_typedPush_real_fuel_sharpness F gen outBits ∅ κ [] hf₂).1
    rw [eval_exec_eq_pure_false_of_none_eq_one _ [] hf₁ h4,
      eval_exec_ucTypedPushSystem _ (voprfSimSampled F outBits) ∅ _ κ [] hZ
        (voprfSimSampled_isExtQueryBounded F outBits κ ∅) hf₂,
      voprfProbeEnv, eval_exec_pushProbeEnv, hadv] at hle
    exact hε.not_ge hle
  · have h6 := (voprfSampled_typedPush_ideal_fuel_sharpness F gen outBits
      (Finset.notMem_empty 0) κ [] hf₁).1
    rw [eval_exec_eq_pure_false_of_none_eq_one _ [] hf₂ h6,
      eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) ∅ _ κ [] hZ
        (Machine.isExtQueryBounded_id _) hf₁, voprfProbeEnv, eval_exec_pushProbeEnv,
      Game.advantage_comm, hadv] at hle
    exact hε.not_ge hle

end Sharpness

/-! ### Closed inline non-vacuity and boundary witnesses -/

section Witnesses

private abbrev exG := schnorrDecodableGroups
private noncomputable def exD23 : exG.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private noncomputable def exD47 : exG.Desc :=
  ⟨47, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private noncomputable def exPick (b : Bool) : exG.Desc := if b then exD23 else exD47
private theorem exPick_pt : ComputableInPolyTime exPick encBool exG.encDesc := by
  realize_ppt [exPick]

/-- Two-descriptor Schnorr subfamily (orders `11` and `23`, `Decoder.bool`), used strictly for the
unconditional `{0, 1}` `execCut` witness below (never paired with asymptotic hardness). -/
private noncomputable def exPair : DecodablePrimeOrderGroupFamily where
  Desc := Bool
  encDesc := encBool
  order b := exG.order (exPick b)
  prime_order b := exG.prime_order (exPick b)
  Carrier b := exG.Carrier (exPick b)
  addCommGroup b := exG.addCommGroup (exPick b)
  module b := exG.module (exPick b)
  generator b := exG.generator (exPick b)
  card_carrier b := exG.card_carrier (exPick b)
  generator_ne_zero b := exG.generator_ne_zero (exPick b)
  encode b := exG.encode (exPick b)
  encode_injective b := exG.encode_injective (exPick b)
  add p := exG.add (exPick p.1, p.2)
  add_encode b := exG.add_encode (exPick b)
  smul p := exG.smul (exPick p.1, p.2)
  smul_encode b := exG.smul_encode (exPick b)
  computableInPolyTime_order := exG.computableInPolyTime_order.comp exPick_pt
  computableInPolyTime_generator := exG.computableInPolyTime_generator.comp exPick_pt
  computableInPolyTime_add :=
    exG.computableInPolyTime_add.comp ((exPick_pt.comp (.fst encBool _)).prod (.snd encBool _))
  computableInPolyTime_smul :=
    exG.computableInPolyTime_smul.comp ((exPick_pt.comp (.fst encBool _)).prod (.snd encBool _))
  decode b := exG.decode (exPick b)
  decode_encode b := exG.decode_encode (exPick b)
  encode_eq_of_decode_eq_some h := exG.encode_eq_of_decode_eq_some h
  computableInPolyTime_isElem :=
    exG.computableInPolyTime_isElem.comp ((exPick_pt.comp (.fst encBool _)).prod (.snd encBool _))

private noncomputable abbrev exGen : ℕ → ProbComp exG.Desc := fun _ => pure exD23
private abbrev exOut : ℕ → ℕ := fun _ => 8

-- Closed Schnorr (23, 11, 2) witness: exact-sampling run budget, honest-run correctness at 37,
-- exact zero error at C = {0, 1}, and nontrivial fair-coin bound 7 / 256 at κ = 8.
private example :
    (run (ucTypedPushSystem (voprfReal exG exGen exOut) (dummyAdversary 2 _ _) ∅
        (voprfHonestTest exG []).env 8) [] 37).IsQueryBounded 336 ∧
      ucTypedPushGame (voprfReal exG exGen exOut) (dummyAdversary 2 _ _) (fun _ _ => 37)
        (voprfHonestTest exG []) 8 = PMF.pure true ∧
      CloseTo (run (ucTypedPushSystem (voprfReal exG exGen exOut) (dummyAdversary 2 _ _) {0, 1}
          (voprfProbeEnv exG) 8) [] 5).eval
        (run (ucTypedPushSystem (fvoprf exGen exOut).toProtocol
          (compSim (voprfSim exG exOut) (dummyAdversary 2 _ _)) {0, 1}
          (voprfProbeEnv exG) 8) [] 7).eval 0 ∧
      CloseTo (run (ucTypedPushSystem (voprfRealSampled exG exGen exOut) (dummyAdversary 2 _ _)
          {0, 1} (voprfProbeEnv exG) 8) [] 5).eval
        (run (ucTypedPushSystem (fvoprf exGen exOut).toProtocol (voprfSimSampled exG exOut) {0, 1}
          (voprfProbeEnv exG) 8) [] 7).eval (7 / 256 : ℝ≥0) := by
  have hgen : ∀ d ∈ (exGen 8).eval.support, 11 ≤ exG.order d := fun d hd =>
    (show d = exD23 by simpa [exGen] using hd) ▸ le_rfl
  have hZ := voprfProbeEnv_isExtQueryBounded exG 8 []
  refine ⟨isQueryBounded_run_voprfReal_typedPush exG (gen := exGen) exOut (dummyAdversary 2 _ _) ∅
      _ 8 [] (qGen := 0) (tA := 1) (.pure _ 0) (Machine.isBounded_id _)
      (voprfHonestTest_ucWithinCalls exG [] 8) 37,
    (voprf_typedPush_honestTest_eq_pure_true exG exGen exOut [] 8 (fuel₂ := fun _ _ => 55)
      (by decide) (by decide)).1, ?_, ?_⟩
  · simpa [voprfPushError] using closeTo_run_voprf_typedPush exG exGen exOut (dummyAdversary 2 _ _)
      {0, 1} (voprfProbeEnv exG) 8 [] (by omega) hgen hZ (Machine.isExtQueryBounded_id _)
      (fuel₁ := 5) (fuel₂ := 7) (by decide) (by decide)
  · have hc := closeTo_run_voprfSampled_dummy_typedPush exG exGen exOut {0, 1} (voprfProbeEnv exG)
      8 [] (by omega) hgen hZ (fuel₁ := 5) (fuel₂ := 7) (by decide) (by decide)
    exact (by norm_num [voprfPushError] :
      voprfPushError exG exGen exOut (dummyAdversary 2 _ _) {0, 1} (voprfProbeEnv exG) 8 [] 11 1 +
        (6 * (1 : ℕ) + 1) / 2 ^ 8 = (7 / 256 : ℝ≥0)) ▸ hc

-- Closed Schnorr (23, 11, 2) boundary witness: voprfRealSampled fails state-uniform IsBounded,
-- real fuel 4 times out at C = {0, 1}, ideal fuel 6 times out at C = ∅, shared fuel 6 refutes 1/2.
private example :
    ¬ (voprfRealSampled exG exGen exOut 8 {0, 1}).IsBounded 100 ∧
      (run (ucTypedPushSystem (voprfRealSampled exG exGen exOut) (dummyAdversary 2 _ _) {0, 1}
        (voprfProbeEnv exG) 8) [] 4).eval none = 1 ∧
      (run (ucTypedPushSystem (fvoprf exGen exOut).toProtocol (voprfSimSampled exG exOut) ∅
        (voprfProbeEnv exG) 8) [] 6).eval none = 1 ∧
      ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (voprfRealSampled exG exGen exOut) (dummyAdversary 2 _ _) fun _ _ => 6)
        (ucTypedPushGame (fvoprf exGen exOut).toProtocol (voprfSimSampled exG exOut) fun _ _ => 6)
        ucWithinCalls (fun _ _ => 1 / 2) :=
  ⟨not_isBounded_voprfRealSampled exG exGen exOut 8 {0, 1} 100,
    (voprfSampled_typedPush_real_fuel_sharpness exG exGen exOut {0, 1} 8 [] (fuel₂ := 7)
      (by decide)).1,
    (voprfSampled_typedPush_ideal_fuel_sharpness exG exGen exOut (Finset.notMem_empty 0) 8 []
      (fuel₁ := 6) (by decide)).1,
    not_voprfSampled_typedPush_indistinguishableWithin_lowFuel exG exGen exOut
      (Or.inr ⟨by decide, le_rfl⟩) (κ := 8) (by norm_num)⟩

private noncomputable abbrev exRP := voprfRealNetPort exPair Decoder.bool
private noncomputable abbrev exPP := voprfPartyPort exPair Decoder.bool

-- Closed unconditional {0, 1} execCut witness on exPair (orders 11 and 23, no DH premise, fuel 7).
private example :
    let gen : ℕ → ProbComp exPair.Desc := fun _ => pure true
    let out : ℕ → ℕ := fun κ => κ + 2
    (Computational.Profile.execCut exPP (voprfBackPort exPair Decoder.bool) exRP
        (fvoprf gen out).toProtocol).Tests exPP exRP (voprfSimSampled exPair out) {0, 1}
        (voprfProbeEnv exPair) ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (voprfRealSampled exPair gen out)
          (dummyAdversary 2 _ _) {0, 1} (voprfProbeEnv exPair) κ) z 7)
        (fun κ z => exec (ucTypedPushSystem (fvoprf gen out).toProtocol
          (compSim (voprfSimSampled exPair out) (dummyAdversary 2 _ _)) {0, 1}
          (voprfProbeEnv exPair) κ) z 7) := by
  intro gen out
  let q₀ : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ exPair) := .inr (.inl .publishPK)
  have hgen : IsPPTOn encUnary exPair.encDesc gen :=
    (.const true : ComputableInPolyTime ..).isPPTOn
  have hout : ComputableInPolyTime out encUnary encUnary := by realize_ppt [out]
  have hZp : (voprfProbeEnv exPair).IsPPT exPP exRP :=
    (((WordInterface.exec exPP exRP).isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ => .inr q₀) (limit := EnvParam.replyBound) (.const (Sum.inr ()))
      (.const ((WordInterface.exec exPP exRP).request (.inr q₀))) (by fun_prop)).map
      (f := fun _ => true) (.const true)).of_eq fun _ => by
        simp only [voprfProbeEnv, pushProbeEnv, queryAdv, ProbOracleComp.lowerWith_map,
          Functor.map_map, q₀]
  have hZc : HasPolyRequestCost exPP exRP (voprfProbeEnv exPair) :=
    ⟨fun _ => (exRP.query q₀).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  obtain ⟨_, hT, _⟩ := voprfSampled_typedPush_dummy_execCut_of_gapCDH_oneMoreGapDH exPair
    Decoder.bool hgen hout {0, 1} (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) hZp hZc
  obtain ⟨_, hcl⟩ := (voprfSampled_typedPush_execCut_of_gapCDH_oneMoreGapDH exPair Decoder.bool hgen
    hout exRP (· = {0, 1}) (steadyAdversaryAdmissible_dummy 2 exRP) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))).2 {0, 1} _ ⟨hZp, rfl, hZc⟩
  exact ⟨hT, hcl (voprfProbeEnv_isExtQueryBounded _) (fun _ => Machine.isExtQueryBounded_id _)
    (fun _ _ => by decide)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush

end
