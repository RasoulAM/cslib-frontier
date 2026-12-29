/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.GapCDHReduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.OneMoreGapDHReduction
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Budgets, Bounds, Correctness, and Separations for Verifiable `2HashDH` UC VOPRF

Original local-model concrete budgets, bounds, end-to-end correctness, and sharp separations (no
cited theorem is claimed; `#8377`, `#10521`) for verifiable `2HashDH` `voprfReal` against `fvoprf`
with simulator `voprfSim`. This complements
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security` (`voprfBadGame`,
`voprfBadDummyGame`, until-bad transfers, both-corrupt zero-error simulation, and corrupted-server
`qChal / M` DLEQ soundness),
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerReduction`, and
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling` (fair-coin dyadic bounds and
`voprfSimSampledHandle_isQueryBounded`), mirroring the remaining concrete layer of
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Concrete` without duplication.

## Model and scope

Results live in the two-party, single-session, static-corruption, pull-based, local programmable-RO
UC port model with unbounded local computation (`#6043`, `#11047`), inheriting the setup, channel,
and RFC 9497 mode `0x01` deviations of
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Protocol`. Unlike `UCOPRF`, `voprfReal`
exposes `pk = k • g` on `publishPK`, so the honest-server statistical bound holds strictly before
`publishPK` (keeping `committedKey = none`, so `deliverToServer` and `deliverToClient` are no-ops
for both `C = ∅` and `C = {1}`), and a `5`-query unbounded test breaks `voprfReal` right after
`publishPK` without calling `deliverToServer`. The conditional Gap-DH transfer helper takes
caller-supplied DH resource predicates and assumes reduction membership explicitly
(`#5285`); it is not a standalone computational security theorem (see
`negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH` for the asymptotic oracle-PPT
bound). Since `not_voprf_indistinguishableWithin_ucWithinCalls` refutes unrestricted `ucWithinCalls`
at `qZ ≥ 5`, nontrivial instantiations must restrict to a computational class, not
`ucWithinCalls` alone, and must avoid asymptotic `IsPPT` or unbounded-control halting time.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.IsPrePublishPKQuery`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHashOutCost`,
  `Cslib.Crypto.Protocols.UC.VOPRF.WithinPrePublishPK`: pre-`publishPK` predicate, `H₂` cost, and
  honest-server (`0 ∉ C`) resource-predicate modifier.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestTest`: `9`-query honest-run agreement test (`C = ∅`).
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfGuessOnceTest`: `2`-query pre-`publishPK` `H₂` guess.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfForgeOnceTest`: `6`-query corrupted-server DLEQ forgery.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfDLogBreakTest`: `5`-query unbounded post-`publishPK` test.

## Main results

* **Budgets:** `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybrid_isBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfReal_isBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybrid_isExtQueryBounded_two`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_isExtQueryBounded_one_voprfHybrid`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSim_isExtQueryBounded_two`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_isExtQueryBounded_one_voprfSim`.
* **Composition and Gap-DH transfer:**
  `Cslib.Crypto.Protocols.UC.VOPRF.compose_voprf_corruptServer_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_indistinguishableWithin_of_gapDH_of_reduction_within`.
* **Pre-publication:** `Cslib.Crypto.Protocols.UC.VOPRF.voprfBadGame_prePublishPK_succWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_prePublishPK_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_prePublishPK_ucWithinCalls_dummy_indistinguishableWithin`.
* **Honest-run correctness:** `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestTest_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.VOPRF.ucDummyGame_voprfReal_honestTest_eq_pure_true`,
  `Cslib.Crypto.Protocols.UC.VOPRF.ucGame_fvoprf_voprfSim_honestTest_eq_pure_true`.
* **Separations:** `Cslib.Crypto.Protocols.UC.VOPRF.voprfGuessOnceTest_withinPrePublishPK`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_voprfBadDummyGame_guessOnce_ge`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_voprfBadDummyGame_guessOnce_eq`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfForgeOnceTest_chalCost`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_forgeOnce_ge`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_forgeOnce_eq`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfDLogBreakTest_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.VOPRF.ucDummyGame_voprfReal_dlogBreak_eq_pure_true`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_fvoprf_dlogBreak_le`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_voprf_indistinguishableWithin_ucWithinCalls`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023],
  Theorem 4.7, Sections 11.6.3, 19.5.2, 20.3.3.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], RFC 9497,
  Sections 2.2.1–2.2.2, 3.1, 3.3.2.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986] (locator not verified).
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF Probability
open OracleComp (IsCostBounded QueriesSatisfy isCostBounded_map_iff)
open ProbOracleComp (isCostBounded_sample_bind isCostBounded_query_bind runWith_bind runWith_query
  runWith_pure)
open Probability.PMF (bind_apply_le_on_support le_bind_apply_on_support
  bind_apply_le_add_on_support uniformOfFintype_bind_pure_apply_true_le
  uniformOfFintype_bind_decide_eq_apply_true)
open scoped ENNReal NNReal

/-! ### Query predicates and `H₂` cost -/

/-- Query predicate excluding `.publishPK` on `VOPRFExecSpec F`. When `0 ∉ C`, this keeps
`committedKey = none`, so `.deliverToServer` and `.deliverToClient` remain no-ops. -/
@[expose] def IsPrePublishPKQuery {F : DecodablePrimeOrderGroupFamily} :
    (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → Prop
  | .inr (.inr (.inl .publishPK)) => False
  | _ => True

/-- Query cost assigning `1` to every `H₂` (`.hashOut`) query (via a corrupted party or the RO
backdoor, matching `voprfChalCost`) and `0` to all other execution queries. -/
@[expose] def voprfHashOutCost (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → ℕ
  | .inr (.inr (.inr (.inl (_, .hashOut _ _)))) | .inr (.inr (.inr (.inr (.hashOut _ _)))) => 1
  | _ => 0

/-- Restrict `Within` to honest-server (`0 ∉ test.corrupted`, covering `C = ∅` and `C = {1}`) tests
whose absorbed execution never invokes `.publishPK`. -/
@[expose] def WithinPrePublishPK (F : DecodablePrimeOrderGroupFamily) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR) {Resource : Type*}
    (Within : ℕ → Resource → UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop)
    (κ : ℕ) (r : Resource)
    (test : UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR) : Prop :=
  (0 : Fin 2) ∉ test.corrupted ∧ ProbOracleComp.QueriesSatisfy IsPrePublishPKQuery
    (absorbAdversary test.corrupted A test.env κ test.aux) ∧ Within κ r test

/-! ### Tight concrete query and call budgets -/

section Budgets

variable (F : DecodablePrimeOrderGroupFamily)

private theorem voprfHybridHandle_isQueryBounded (C : Finset (Fin 2))
    (q : (Fin 2 × VOPRFInput) ⊕ VOPRFNetQ) (s : VOPRFProtoState F) :
    OracleComp.IsQueryBounded (voprfHybridHandle F C q s) 2 := by
  have h := (voprfHybrid_polyBounded F (gen := fun _ => pure s.desc) (pGen := 0)
    (fun _ => .pure _ _) 0 C).2 q s
  simpa only [voprfHybrid, StateT.run, zero_add, Polynomial.eval_C] using h

private theorem voprfHybrid_init_isQueryBounded {gen : ℕ → ProbComp F.Desc} {κ qGen : ℕ}
    (C : Finset (Fin 2)) (hgen : (gen κ).IsQueryBounded qGen) :
    (voprfHybrid F gen κ C).init.IsQueryBounded (qGen + 1) := hgen.bind fun d => by
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · exact .pure _ 1
    · exact (ProbComp.isQueryBounded_uniform (ZMod (F.order d))ˣ).bind_pure

/-- Pointwise total-call budget `max (qGen + 1) 2` for `voprfHybrid F gen κ C` (tightening
`voprfHybrid_polyBounded` without requiring a global polynomial). -/
theorem voprfHybrid_isBounded {gen : ℕ → ProbComp F.Desc} {κ qGen : ℕ} (C : Finset (Fin 2))
    (hgen : (gen κ).IsQueryBounded qGen) : (voprfHybrid F gen κ C).IsBounded (max (qGen + 1) 2) :=
  ⟨(voprfHybrid_init_isQueryBounded F C hgen).mono (le_max_left _ _),
   fun q s => (voprfHybridHandle_isQueryBounded F C q s).mono (le_max_right _ _)⟩

/-- Tight pointwise total-call budget `max (qGen + 1) 2` for `voprfReal F gen outBits κ C`
(initialization of `voprfRO` is pure and each activation takes at most `1` call, tightening
`voprfReal_polyBounded`'s `2 * pGen + 7`). -/
theorem voprfReal_isBounded {gen : ℕ → ProbComp F.Desc} (outBits : ℕ → ℕ) {κ qGen : ℕ}
    (C : Finset (Fin 2)) (hgen : (gen κ).IsQueryBounded qGen) :
    (voprfReal F gen outBits κ C).IsBounded (max (qGen + 1) 2) := by
  have hRO : (corruptRouter C ((voprfRO F outBits).toProtocol κ C)).IsBounded 1 :=
    isBounded_routeCorrupt C (by simpa using voprfRO_polyBounded F outBits κ C)
  refine ⟨?_, fun q ⟨(sH : VOPRFProtoState F), sR⟩ => ?_⟩
  · dsimp only [voprfReal, compose, Machine.comp, hybridWrap, hybridWrapWith, corruptRouter,
      IdealFunctionality.toProtocol, voprfRO, fro]
    exact ((voprfHybrid_init_isQueryBounded F C hgen).bind_zero_right fun _ =>
      (IsCostBounded.pure _ 0).bind_pure).mono (le_max_left _ _)
  · refine ((isCostBounded_map_iff _ _ _).mpr (IsCostBounded.run_interpret (cost := fun _ => 1)
      (fun req s' => ?_) ?_ sR)).mono (le_max_right _ _)
    · rcases req with k | j
      · exact (isCostBounded_map_iff _ _ _).mpr
          (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_unifFin k))
      · exact hRO.2 j s'
    · rcases q with p | (oq | sq)
      · exact isQueryBounded_liftParty (voprfHybridHandle_isQueryBounded F C (.inl p) sH)
      · exact isQueryBounded_liftParty (voprfHybridHandle_isQueryBounded F C (.inr oq) sH).bind_pure
      · exact (hybridWrap_handle_inr_inr (voprfHybrid F gen κ C) sq sH).symm ▸
          (isCostBounded_map_iff _ _ _).mpr
            ((IsCostBounded.query (cost := fun _ => 1) _).mono (by omega))

/-- Every activation of `voprfHybrid F gen κ C` makes at most `2` external `voprfRO` queries,
independently of `gen`. -/
theorem voprfHybrid_isExtQueryBounded_two (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (C : Finset (Fin 2)) :
    (voprfHybrid F gen κ C).IsExtQueryBounded 2 :=
  fun q s => (voprfHybridHandle_isQueryBounded F C q s).of_le fun r => by cases r <;> simp

/-- Tightness of `voprfHybrid_isExtQueryBounded_two`: whenever at least one party is honest,
`voprfHybrid F gen κ C` cannot be bounded by `1` external `voprfRO` query (`serverEval` when
`0 ∉ C`; `deliverToClient` on a matching challenge reply when `0 ∈ C` and `1 ∉ C`). -/
theorem not_isExtQueryBounded_one_voprfHybrid (gen : ℕ → ProbComp F.Desc) (κ : ℕ)
    {C : Finset (Fin 2)} (hC : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C)) :
    ¬ (voprfHybrid F gen κ C).IsExtQueryBounded 1 := by
  intro hb
  obtain ⟨d, _⟩ := (gen κ).eval.support_nonempty
  by_cases h0 : (0 : Fin 2) ∈ C
  · have h1 : (1 : Fin 2) ∉ C := fun h => hC ⟨h0, h⟩
    let g := F.encode d (F.generator d)
    have hg0 := (F.encode_injective d).ne (F.generator_ne_zero d)
    let resp : VOPRFServerResp := ⟨g, ⟨0, 0⟩⟩
    let s : VOPRFProtoState F :=
      { desc := d, key := 0, pubKey := some g
        clientPending := some ⟨[], UnitScalar.ofUnit (1 : (ZMod (F.order d))ˣ), g⟩ }
    have hall : allowVDeliverToClient F C d none resp = true := by
      simp [allowVDeliverToClient, h0, h1, resp, g, bne_iff_ne.mpr hg0, (F.prime_order d).pos]
    have hq := hb (.inr (.deliverToClient resp)) s
    simp only [voprfHybrid, StateT.run, voprfHybridHandle, s, hall, ↓reduceIte, callVRO,
      ProbOracleComp.query] at hq
    have hc := (IsCostBounded.liftBind_iff.mp hq).2 (some (.chal 0))
    dsimp only [Pure.pure, PFunctor.FreeM.bind, Sum.elim_inr, Nat.sub_self] at hc
    simp only [resp, beq_self_eq_true, ↓reduceIte] at hc
    exact Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hc).1
  · have hq := hb (.inl (0, .serverEval [])) { desc := d, key := 1 }
    simp only [voprfHybrid, StateT.run, voprfHybridHandle, h0, ↓reduceIte, callVRO,
      ProbOracleComp.query] at hq
    have hc := (IsCostBounded.liftBind_iff.mp hq).2 none
    dsimp only [Pure.pure, PFunctor.FreeM.bind, Sum.elim_inr, Nat.sub_self] at hc
    exact Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hc).1

private theorem voprfSimEnsureHChal_isExtQueryBounded (tr : DLEQTranscript) (c : VOPRFSimCore F) :
    (voprfSimEnsureHChal F tr c).IsQueryBounded 0 := by
  unfold voprfSimEnsureHChal
  cases c.hChalCache.lookup tr <;>
    first | exact .pure _ 0 | exact isCostBounded_sample_bind fun _ => .pure _ 0

private theorem voprfSimHandleRO_isExtQueryBounded (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : VOPRFStatus F.Desc (List Bool)) (roQ : VOPRFROQuery F) (c : VOPRFSimCore F) :
    (voprfSimHandleRO F outBits κ C st roQ c).IsQueryBounded 1 := by
  have hh1 : ∀ x, (voprfSimEnsureH1 F x c).IsQueryBounded 0 := fun x => by
    unfold voprfSimEnsureH1
    cases c.h1Trapdoor.lookup x <;>
      first | exact .pure _ 0 | exact isCostBounded_sample_bind fun _ => .pure _ 0
  have hh2 : ∀ x u c', (voprfSimSampleH2 F outBits κ x u c').IsQueryBounded 0 :=
    fun _ _ _ => isCostBounded_sample_bind fun _ => .pure _ 0
  cases roQ with
  | hashGroup d x =>
    simp only [voprfSimHandleRO_hashGroup]
    split_ifs <;> try exact (hh1 x).bind_pure.mono (Nat.zero_le 1)
    cases c.roOther.lookup (.hashGroup d x) <;>
      first | exact .pure _ 1 | exact isCostBounded_sample_bind fun _ => .pure _ 1
  | hashChal d tr =>
    simp only [voprfSimHandleRO_hashChal]
    split_ifs <;> try exact (voprfSimEnsureHChal_isExtQueryBounded F tr c).bind_pure.mono (by omega)
    cases c.roOther.lookup (.hashChal d tr) <;>
      first | exact .pure _ 1 | exact isCostBounded_sample_bind fun _ => .pure _ 1
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some _ => exact (voprfSimHandleRO_hashOut_of_some F outBits κ C st hlk).symm ▸ .pure _ 1
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · cases hu : F.isElem (c.desc, u)
        · exact (voprfSimHandleRO_hashOut_corruptServer_notElem F outBits κ h01 st hlk hu).symm ▸
            (hh2 x u c).mono (Nat.zero_le 1)
        · rw [voprfSimHandleRO_hashOut_corruptServer F outBits κ h01 st hlk hu]
          exact (hh1 x).bind_zero_left fun (_, c₁) => isCostBounded_query_bind (n := 0) fun r => by
            rcases r with _ | (_ | (_ | _)) <;> first | exact .pure _ 0 | exact hh2 x u c₁
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · rw [voprfSimHandleRO_hashOut_corruptClient F outBits κ h10 st hlk]
          refine (hh1 x).bind_zero_left fun (_, c₁) => ?_
          dsimp only
          split_ifs <;> try exact (hh2 x u c₁).mono (Nat.zero_le 1)
          exact isCostBounded_query_bind (n := 0) fun r => by
            rcases r with (_ | (_ | _)) | _ <;> first | exact .pure _ 0 | exact hh2 x u c₁
        · exact (voprfSimHandleRO_hashOut_fresh F outBits κ h01 h10 st hlk).symm ▸
            (hh2 x u c).mono (Nat.zero_le 1)

/-- Every activation of `voprfSim F outBits κ C` makes at most `2` external queries to `fvoprf`
(tightening `voprfSim_polyBounded`'s `5` total calls when private coin draws are uncharged). -/
theorem voprfSim_isExtQueryBounded_two (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (voprfSim F outBits κ C).IsExtQueryBounded 2 := by
  intro q (s : VOPRFSimState F)
  have hwc : ∀ {α : Type} (fb : α)
      (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F)),
      (∀ st c, (k st c).IsQueryBounded 1) → (voprfSimWithCore F C fb k s).IsQueryBounded 2 :=
    fun fb k hk => by
      rw [voprfSimWithCore_eq]
      refine (isCostBounded_query_bind (n := 0) fun r => by
        rcases r with _ | (_ | _) <;> exact .pure _ 0).bind (m := 1) fun opt => ?_
      cases opt <;> try exact .pure _ 1
      refine IsCostBounded.bind_zero_left (by
        unfold voprfSimInitCore
        cases s.core <;> dsimp only <;> try exact .pure _ 0
        split_ifs <;> first | exact .pure _ 0 | exact isCostBounded_sample_bind fun _ => .pure _ 0)
        fun c₀ => IsCostBounded.bind_zero_left (by
          unfold voprfSimSyncBlinded
          split_ifs <;> try exact .pure _ 0
          cases c₀.simBlinded <;>
            first | exact .pure _ 0 | exact isCostBounded_sample_bind fun _ => .pure _ 0)
          fun c₁ => (hk _ c₁).bind_pure
  rcases q with _ | (netQ | (⟨_, roQ⟩ | roQ))
  · exact .pure _ 2
  · refine hwc _ _ fun st c => .bind_pure ?_
    cases netQ <;> dsimp only [voprfSimHandleNet] <;> try exact .pure _ 1
    · split_ifs <;> first | exact .bind_pure (.query _) | exact .pure _ 1
    · split_ifs <;> first | exact .bind_pure (.query _) | exact .pure _ 1
    · cases st.committedKey <;> dsimp only <;> try exact .pure _ 1
      split_ifs <;> try exact .pure _ 1
      exact isCostBounded_sample_bind fun _ =>
        (voprfSimEnsureHChal_isExtQueryBounded F _ c).bind_pure.mono (Nat.zero_le 1)
    · cases st.committedKey <;> cases c.simBlinded <;> dsimp only <;> try exact .pure _ 1
      split_ifs <;> try exact .pure _ 1
      all_goals
        refine (voprfSimEnsureHChal_isExtQueryBounded F _ c).bind_zero_left fun _ => ?_
        split_ifs <;> first | exact .bind_pure (.query _) | exact .pure _ 1
  · dsimp only [voprfSim, StateT.run, voprfSimHandle]
    split_ifs <;> try exact .pure _ 2
    exact hwc _ _ fun st c => (voprfSimHandleRO_isExtQueryBounded F outBits _ C st roQ c).bind_pure
  · exact hwc _ _ fun st c => (voprfSimHandleRO_isExtQueryBounded F outBits _ C st roQ c).bind_pure

/-- Tightness of `voprfSim_isExtQueryBounded_two`: for every `C` and descriptor `d`,
`voprfSim F outBits κ C` issues `2` external queries on `publishPK` (`0 ∉ C`) or
`registerPK (F.encode d (F.generator d))` (`0 ∈ C`). -/
theorem not_isExtQueryBounded_one_voprfSim (outBits : ℕ → ℕ) (d : F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) : ¬ (voprfSim F outBits κ C).IsExtQueryBounded 1 := by
  intro hb
  let nq : VOPRFNetQ :=
    if (0 : Fin 2) ∈ C then .registerPK (F.encode d (F.generator d)) else .publishPK
  have hq := hb (.inr (.inl nq)) { secParam := κ, core := some { desc := d } }
  simp only [voprfSim, StateT.run, voprfSimHandle, voprfSimWithCore_eq, voprfSimQueryStatus,
    queryNet, ProbOracleComp.query, bind_assoc] at hq
  have hc := (OracleComp.IsCostBounded.liftBind_iff.mp hq).2 (.inr (.status ⟨d, none, 0, false⟩))
  dsimp only [Pure.pure, Bind.bind, PFunctor.FreeM.bind, Sum.elim_inr, Nat.sub_self] at hc
  have hg0 := (F.encode_injective d).ne (F.generator_ne_zero d)
  by_cases h0 : (0 : Fin 2) ∈ C <;>
    simp only [nq, h0, ↓reduceIte, voprfSimInitCore, voprfSimSyncBlinded, Bool.false_eq_true,
      ite_self, voprfSimHandleNet, Option.isNone_none, F.isElem_encode, ne_eq, hg0,
      not_false_eq_true, and_self, queryNet, ProbOracleComp.query, Pure.pure,
      PFunctor.FreeM.bind] at hc <;>
    exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp hc).1

end Budgets

/-! ### Zero-blowup composition and conditional Gap-DH `Game.IndistinguishableWithin` transfers -/

section Transfers

/-- Single-session `UC.compose` with `voprfReal` under a corrupted server (`0 ∈ C`) achieves
`qZ / M κ` against any `qZ`-external-query environment with **no** call-budget assumption on `ρ` and
zero `ρ`-dependent blowup: `ρ` invokes only the party port (`voprfChalCost = 0`). -/
theorem compose_voprf_corruptServer_dummy_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {In Out NetQ NetR : Type}
    (ρ : HybridProtocol 2 In Out NetQ NetR VOPRFInput (VOPRFOutput F.Desc (List Bool)))
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.IndistinguishableWithin (ucDummyGame (UC.compose ρ (voprfReal F gen outBits)))
      (ucGame (UC.compose ρ (fvoprf gen outBits).toProtocol) (hybridSim (voprfSim F outBits)))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ (test.env κ test.aux).IsQueryBounded qZ)
      (fun κ qZ => (qZ : ℝ≥0) / (M κ : ℝ≥0)) := by
  have hlift : ∀ {α : Type}
      (p : ProbOracleComp (partySpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))) α),
      IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
        (liftParty (NetQ := RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
          (NetR := RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) p) 0 :=
    fun p => (IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl) p).interpret
      fun
        | .inl k => .query (Sum.inl k)
        | .inr ⟨i, x⟩ => .query (Sum.inr (Sum.inl (i, x)))
  refine compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ qZ => qZ)
    (fun κ qZ test ⟨h0, hZ⟩ => ⟨h0, ?_⟩)
    (voprf_corruptServer_dummy_indistinguishableWithin F gen outBits hM hgen)
  dsimp only [ucAbsorbHybridTest, absorbHybrid, Machine.link]
  refine isCostBounded_sample_bind fun s₀ => (isCostBounded_map_iff _ _ _).mpr ?_
  refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1)
    (cost' := voprfChalCost F) (fun q (s : (ρ κ test.corrupted).State) => ?_) hZ s₀
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (oq | sq))
  · dsimp only [routeCorrupt, hybridWrap, hybridWrapWith]
    split_ifs <;> first | exact .pure _ 1 | exact (hlift _).mono (Nat.zero_le 1)
  · dsimp only [routeCorrupt, routeNet]
    split_ifs <;> try exact .pure _ 1
    exact ((hlift _).mono (Nat.zero_le 1)).bind_pure
  · exact ((hlift _).mono (Nat.zero_le 1)).bind_pure
  · refine IsCostBounded.bind_pure ?_
    change IsCostBounded _ (((hybridWrap (ρ κ test.corrupted)).handle (.inr (.inr sq))).run s) 1
    rw [hybridWrap_handle_inr_inr]
    refine (isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isCostBounded_query (voprfChalCost F) (.inr sq)).mono ?_)
    rcases sq with _ | (nq | (⟨_, roQ⟩ | roQ)) <;> try exact Nat.zero_le 1
    · cases nq <;> simp [voprfChalCost]
    · cases roQ <;> simp [voprfChalCost]
    · cases roQ <;> simp [voprfChalCost]

/-- **Conditional algebraic transfer helper (`#5285`, not a standalone computational security
theorem):** assumes caller-supplied reduction admissibility (`WithinGap`/`WithinOM` on
`voprfGapCDHRed` and `voprfOMGapDHRed`) to lift `Game.SuccWithin` on `gapCDHWordGame` and
`oneMoreGapDHGame` to `Game.IndistinguishableWithin` for `voprfReal` across all `C ⊆ Fin 2`;
`C = {0, 1}` uses `0` error without `hQ`, and `C = {0}` uses `q ≤ q * (q + 1) / 2`. -/
theorem voprf_indistinguishableWithin_of_gapDH_of_reduction_within {UCRes GapRes OMRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d)
    {WithinUC : ℕ → UCRes → UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop}
    {WithinGap : ℕ → GapRes → F.GapCDHAdversary → Prop}
    {WithinOM : ℕ → OMRes → F.OneMoreGapDHAdversary → Prop}
    {εGap : ℕ → GapRes → ℝ≥0} {εOM : ℕ → OMRes → ℝ≥0}
    (qOf : ℕ → UCRes → ℕ) (mapGap : ℕ → UCRes → GapRes) (mapOM : ℕ → UCRes → OMRes)
    (hQ : ∀ κ r test, WithinUC κ r test →
      ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) →
      (absorbAdversary test.corrupted A test.env κ test.aux).IsQueryBounded (qOf κ r))
    (hGap : Game.SuccWithin (F.gapCDHWordGame fun n => (gen n).eval) WithinGap εGap)
    (hOM : Game.SuccWithin (F.oneMoreGapDHGame fun n => (gen n).eval) WithinOM εOM)
    (hMapGap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinGap κ (mapGap κ r) (voprfGapCDHRed F outBits A test.env (fun _ => pure test.aux)))
    (hMapOM : ∀ κ r test, WithinUC κ r test → test.corrupted = {1} →
      WithinOM κ (mapOM κ r) (voprfOMGapDHRed F outBits A test.env (fun _ => pure test.aux))) :
    Game.IndistinguishableWithin (ucGame (voprfReal F gen outBits) A)
      (ucGame (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A))
      WithinUC (fun κ r => max (εGap κ (mapGap κ r)) (εOM κ (mapOM κ r)) +
        (2 * qOf κ r : ℝ≥0) / 2 ^ κ + ((qOf κ r * (qOf κ r + 1) / 2 : ℕ) : ℝ≥0) / (M κ : ℝ≥0)) := by
  intro κ r test hw
  by_cases h01 : (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted
  · exact (voprf_bothCorrupt_indistinguishableWithin F gen outBits A (fun _ _ _ => True)
      κ r test ⟨h01.1, h01.2, trivial⟩).trans zero_le
  · refine (advantage_voprf_all_corruptions F gen outBits A test.corrupted test.env κ test.aux
      (hM κ) (hgen κ) (hQ κ r test hw h01)).trans ?_
    split_ifs with h0 h1 hE
    · exact zero_le
    · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr
        (by cases qOf κ r <;> nlinarith))) zero_le).trans le_add_self
    · exact add_le_add (add_le_add ((hGap κ _ _ (hMapGap κ r test hw hE)).trans
        (le_max_left _ _)) le_rfl) le_rfl
    · by_cases h1 : (1 : Fin 2) ∈ test.corrupted
      · have hC1 : test.corrupted = {1} := Finset.ext fun i => by fin_cases i <;> simp [h0, h1]
        exact add_le_add (add_le_add ((hOM κ _ _ (hMapOM κ r test hw hC1)).trans
          (le_max_right _ _)) le_rfl) le_rfl
      · exact (hE (Finset.eq_empty_iff_forall_notMem.mpr fun i => by
          fin_cases i <;> assumption)).elim

end Transfers

/-! ### Honest-server pre-`publishPK` statistical bound (`0 ∉ C`, `qH2 / M κ`) -/

section PrePublishPK

variable {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
  {d : F.Desc}

private theorem voprfHit_subsingleton (u : List Bool) (t : (ZMod (F.order d))ˣ) :
    {k : (ZMod (F.order d))ˣ |
      u = F.encode d (((k : ZMod (F.order d)) * t) • F.generator d)}.Subsingleton :=
  fun _ hk₁ _ hk₂ => Units.ext (t.isUnit.mul_left_inj.mp
    (F.smul_generator_injective d (F.encode_injective d (hk₁.symm.trans hk₂))))

variable {s : VOPRFUnifiedState F d} {m : ℕ} {α : Type} {P : ProbOracleComp (VOPRFExecSpec F) α}
  {g : (ZMod (F.order d))ˣ → VOPRFROValue × (VOPRFUnifiedState F d × Bool) → PMF Bool}

private theorem voprfBad_ro_prePublish_le (h0 : (0 : Fin 2) ∉ C) (roQ : VOPRFROQuery F)
    (hck : s.committedKey = none) (ih : ∀ v s', s'.committedKey = none →
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k => g k (v, (s', false))) true ≤
        (m : ℝ≥0∞) * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      (voprfUnifiedROStep F outBits κ C d k false roQ s).bind (g k)) true ≤
      ((m + match roQ with | .hashOut _ _ => 1 | _ => 0 : ℕ) : ℝ≥0∞) *
        ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  cases roQ with
  | hashGroup _ _ | hashChal _ _ =>
    simp only [voprfUnifiedROStep, stepVHChalFlagged_of_notMem F h0, add_zero]
    split_ifs <;> simp only [PMF.map_comp, PMF.bind_map, Function.comp_def] <;>
      rw [PMF.bind_comm] <;> exact bind_apply_le_on_support _ fun _ _ => ih _ _ hck
  | hashOut x u =>
    cases h2 : s.h2 (x, u) with
    | some _ =>
      simp only [voprfUnifiedROStep, h2, PMF.pure_bind]
      exact (ih _ _ hck).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast m.le_succ) zero_le)
    | none =>
      simp only [voprfUnifiedROStep, h2, h0, false_and, not_false_eq_true, ↓reduceIte,
        PMF.bind_bind]
      rw [PMF.bind_comm]
      refine bind_apply_le_on_support _ fun ⟨t, h1'⟩ _ => ?_
      let hit (k : (ZMod (F.order d))ˣ) :=
        decide (u = F.encode d (((k : ZMod (F.order d)) * t) • F.generator d))
      let miss (k : (ZMod (F.order d))ˣ) := (dyadicSample outBits κ).eval.bind fun y =>
        g k (.digest y, ({ s with h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, false))
      refine (bind_apply_le_add_on_support _ (g₁ := miss) (g₂ := fun k => PMF.pure (hit k)) true
        fun k _ => ?_).trans ?_
      · by_cases heq : u = F.encode d (((k : ZMod (F.order d)) * t) • F.generator d)
        · simp only [hit, heq, decide_true, PMF.pure_apply, ↓reduceIte]
          exact (PMF.coe_le_one _ _).trans le_add_self
        · simp [hit, miss, heq, beq_false_of_ne heq, PMF.bind_map, Function.comp_def]
      · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        refine add_le_add ?_ (by
          simpa only [Fintype.card_units, ZMod.card] using
            uniformOfFintype_bind_pure_apply_true_le (E := hit) fun _ ha _ hb =>
              voprfHit_subsingleton u t (of_decide_eq_true ha) (of_decide_eq_true hb))
        dsimp only [miss]
        rw [PMF.bind_comm]
        exact bind_apply_le_on_support _ fun _ _ => ih _ _ hck

private theorem avg_voprfBad_prePublishPK_le (h0 : (0 : Fin 2) ∉ C)
    (hsat : ProbOracleComp.QueriesSatisfy IsPrePublishPKQuery P)
    (hcost : IsCostBounded (Sum.elim (fun _ => 0) (voprfHashOutCost F)) P m)
    (hck : s.committedKey = none) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        P (s, false)).map fun p => p.2.2) true ≤ (m : ℝ≥0∞) * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  induction hcost generalizing s with
  | pure _ _ => simp [runWith_pure, PMF.pure_map, PMF.bind_const]
  | liftBind q cont m _ ih =>
    obtain ⟨hq, hsat'⟩ := QueriesSatisfy.liftBind_iff.mp hsat
    rcases q with len | q₀
    · simp only [Sum.elim_inl, add_zero, ← ProbOracleComp.sample_unifFin,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      rw [PMF.bind_comm]
      exact bind_apply_le_on_support _ fun x _ => ih x (hsat' x) hck
    · simp only [Sum.elim_inr, runWith_bind, runWith_query, OracleComp.withBadFlag_false,
        show OracleComp.query (Sum.inr q₀) = ProbOracleComp.query q₀ from rfl, PMF.map_bind]
      rcases q₀ with ⟨i, x⟩ | (_ | (netQ | (⟨i, roQ⟩ | roQ)))
      · simp only [voprfUnifiedStep, voprfHashOutCost, add_zero]
        rw [PMF.bind_comm]
        refine bind_apply_le_on_support _ fun ⟨_, _, _⟩ hm => ?_
        cases x <;> cases hp : s.pending <;> supp_cases hm [hp] <;> exact ih _ (hsat' _) hck
      · simp only [voprfUnifiedStep, voprfHashOutCost, add_zero, PMF.pure_bind]
        exact ih _ (hsat' _) hck
      · cases netQ <;> try exact hq.elim
        all_goals
          simp only [voprfUnifiedStep, voprfHashOutCost, add_zero, h0, hck, false_and, ↓reduceIte,
            PMF.pure_bind]
          exact ih _ (hsat' _) hck
      · by_cases hi : i ∈ C <;> simp only [voprfUnifiedStep, hi, ↓reduceIte, PMF.bind_map,
          PMF.pure_bind, Function.comp_def]
        · cases roQ <;> exact voprfBad_ro_prePublish_le h0 _ hck fun _ _ h' => ih _ (hsat' _) h'
        · exact (ih _ (hsat' _) hck).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le)
      · simp only [voprfUnifiedStep, PMF.bind_map, Function.comp_def]
        cases roQ <;> exact voprfBad_ro_prePublish_le h0 _ hck fun _ _ h' => ih _ (hsat' _) h'

end PrePublishPK

section PrePublishPKPublic

variable (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
  {AdvQ AdvR : Type} (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR) {M : ℕ → ℕ}

/-- **Concrete pre-`publishPK` honest-server statistical bound (`0 ∉ C`, `qH2 / M κ`):** holds for
both `C = ∅` and `C = {1}` with zero DH hardness assumptions. -/
theorem voprfBadGame_prePublishPK_succWithin
    (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d - 1) :
    Game.SuccWithin (voprfBadGame F gen outBits A)
      (WithinPrePublishPK F A fun κ qH2 test => IsCostBounded
        (Sum.elim (fun _ => 0) (voprfHashOutCost F))
        (absorbAdversary test.corrupted A test.env κ test.aux) qH2)
      (fun κ qH2 => (qH2 : ℝ≥0) / (M κ : ℝ≥0)) := fun κ qH2 test ⟨h0, hsat, hcost⟩ => by
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (hM κ).ne'), ENNReal.coe_natCast, ENNReal.coe_natCast,
    div_eq_mul_inv]
  exact bind_apply_le_on_support (gen κ).eval fun d hd =>
    (avg_voprfBad_prePublishPK_le h0 hsat hcost rfl).trans
      (mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hgen κ d hd))) zero_le)

/-- **Concrete pre-`publishPK` dummy UC security across all four static corruption sets
(`q / M κ`):** combines `voprf_corruptServer_dummy_indistinguishableWithin` (`0 ∈ C`) and
`voprfBadGame_prePublishPK_succWithin` (`0 ∉ C`, no `.publishPK`). -/
theorem voprf_prePublishPK_dummy_indistinguishableWithin
    (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d - 1) :
    Game.IndistinguishableWithin (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits))
      (fun κ q test => ((0 : Fin 2) ∈ test.corrupted ∧
          IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F)) (test.env κ test.aux) q) ∨
        WithinPrePublishPK F (dummyAdversary 2 _ _)
          (fun κ q' t => IsCostBounded (Sum.elim (fun _ => 0) (voprfHashOutCost F))
            (t.env κ t.aux) q') κ q test) (fun κ q => (q : ℝ≥0) / (M κ : ℝ≥0)) := by
  rintro κ q test (hcs | hpre)
  · exact voprf_corruptServer_dummy_indistinguishableWithin F gen outBits hM
      (fun κ' d hd => (hgen κ' d hd).trans (Nat.sub_le _ _)) κ q test hcs
  · exact voprf_dummy_indistinguishableWithin_of_badDummy F gen outBits
      (fun κ' q' t' ⟨_, hw'⟩ => voprfBadGame_prePublishPK_succWithin F gen outBits
        (dummyAdversary 2 _ _) hM hgen κ' q' t'
        (by simpa only [WithinPrePublishPK, absorbAdversary_dummy] using hw')) κ q test hpre

/-- **Concrete pre-`publishPK` dummy UC security under `ucWithinCalls` (`qZ / M κ`)** across all
four static corruption sets whenever `0 < M κ ≤ F.order d - 1` on `(gen κ).eval.support`. -/
theorem voprf_prePublishPK_ucWithinCalls_dummy_indistinguishableWithin
    (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d - 1) :
    Game.IndistinguishableWithin (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits))
      (fun κ qZ test => ((0 : Fin 2) ∈ test.corrupted ∨
        ProbOracleComp.QueriesSatisfy IsPrePublishPKQuery (test.env κ test.aux)) ∧
        ucWithinCalls κ qZ test) (fun κ qZ => (qZ : ℝ≥0) / (M κ : ℝ≥0)) := by
  refine (voprf_prePublishPK_dummy_indistinguishableWithin F gen outBits hM hgen).of_within
    (fun _ qZ => qZ) fun κ qZ test ⟨hC, hZ⟩ => ?_
  by_cases h0 : (0 : Fin 2) ∈ test.corrupted
  · exact Or.inl ⟨h0, isCostBounded_voprfChalCost_of_isQueryBounded
      (hZ.of_le fun q => by cases q <;> simp)⟩
  · refine Or.inr ⟨h0, by simpa only [absorbAdversary_dummy] using hC.resolve_left h0,
      hZ.of_le fun q => ?_⟩
    rcases q with _ | (_ | (_ | (_ | (⟨_, roQ⟩ | roQ)))) <;> try exact Nat.zero_le 1
    · cases roQ <;> simp [voprfHashOutCost]
    · cases roQ <;> simp [voprfHashOutCost]

end PrePublishPKPublic

/-! ### End-to-end honest-run correctness and sharp concrete separations -/

section Tests

variable (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
  (test : UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))

private theorem ucDummyGame_voprfReal_eq_unflagged (κ : ℕ) :
    ucDummyGame (voprfReal F gen outBits) test κ =
      (gen κ).eval.bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
        (ProbOracleComp.runWith (voprfUnifiedUnflagged F outBits κ test.corrupted d k true)
          (test.env κ test.aux) (voprfInitUnifiedState F d)).map Prod.fst := by
  simp only [ucDummyGame, ucGame, eval_exec_voprfReal_eq_realFn, absorbAdversary_dummy,
    eval_voprfRealFn_eq_unified]
  exact congrArg _ (funext fun d => congrArg _ (funext fun k =>
    (PMF.map_comp (Prod.map id Prod.fst) _ Prod.fst).symm.trans (congrArg (PMF.map Prod.fst)
      (ProbOracleComp.runWith_withBadFlag_map_fst _ _ (fun _ _ => rfl) _ _ false))))

private theorem ucGame_voprfSim_eq_unflagged (κ : ℕ) :
    ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits) test κ =
      (gen κ).eval.bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
        (ProbOracleComp.runWith (voprfUnifiedUnflagged F outBits κ test.corrupted d k false)
          (test.env κ test.aux) (voprfInitUnifiedState F d)).map Prod.fst := by
  have hid := eval_exec_voprfIdeal_eq_idealFn F gen outBits (dummyAdversary 2 _ _)
    test.corrupted test.env κ test.aux
  simp only [exec_compSim, absorbAdversary_dummy, eval_voprfIdealFn_eq_unified] at hid
  exact hid.trans (congrArg _ (funext fun d => congrArg _ (funext fun k =>
    (PMF.map_comp (Prod.map id Prod.fst) _ Prod.fst).symm.trans (congrArg (PMF.map Prod.fst)
      (ProbOracleComp.runWith_withBadFlag_map_fst _ _ (fun _ _ => rfl) _ _ false)))))

/-- Explicit `9`-query honest-world (`C = ∅`) UC test running one full verifiable `2HashDH`
evaluation of `x` and checking that the client's polled digest equals `serverEval x`. -/
@[expose] def voprfHonestTest (x : List Bool) :
    UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
  { corrupted := ∅, env := fun _ _ => do
      let _ ← queryAdv (.inr (.inl .publishPK))
      let _ ← queryParty 0 .allow
      let _ ← queryParty 1 (.eval x)
      let .inr (.inl (.blinded (some a))) ← queryAdv (.inr (.inl .readBlinded)) | return false
      let _ ← queryAdv (.inr (.inl (.deliverToServer a)))
      let .inr (.inl (.response (some resp))) ← queryAdv (.inr (.inl .readResponse)) | return false
      let _ ← queryAdv (.inr (.inl (.deliverToClient resp)))
      let some (.value yC) ← queryParty 1 .poll | return false
      let some (.value yS) ← queryParty 0 (.serverEval x) | return false
      return decide (yC = yS)
    aux := [] }

/-- `voprfHonestTest` satisfies `ucWithinCalls κ 9`. -/
theorem voprfHonestTest_ucWithinCalls (x : List Bool) (κ : ℕ) :
    ucWithinCalls κ 9 (voprfHonestTest F x) := by
  dsimp only [ucWithinCalls, voprfHonestTest, queryAdv, queryParty, ProbOracleComp.query]
  refine .liftBind _ _ 8 fun _ => .liftBind _ _ 7 fun _ => .liftBind _ _ 6 fun _ =>
    .liftBind _ _ 5 fun rB => ?_
  rcases rB with _ | ((_ | (_ | _) | _ | _) | _) <;> try exact .pure false 5
  refine .liftBind _ _ 4 fun _ => .liftBind _ _ 3 fun rR => ?_
  rcases rR with _ | ((_ | _ | (_ | _) | _) | _) <;> try exact .pure false 3
  refine .liftBind _ _ 2 fun _ => .liftBind _ _ 1 fun rC => ?_
  rcases rC with _ | (_ | _) <;> try exact .pure false 1
  refine .liftBind _ _ 0 fun rS => ?_
  rcases rS with _ | (_ | _) <;> exact .pure _ 0

private theorem runWith_voprfHonestTest_unflagged (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (isReal : Bool) (x : List Bool) : (ProbOracleComp.runWith
      (voprfUnifiedUnflagged F outBits κ (voprfHonestTest F x).corrupted d k isReal)
      ((voprfHonestTest F x).env κ (voprfHonestTest F x).aux)
      (voprfInitUnifiedState F d)).map Prod.fst = PMF.pure true := by
  classical
  simp only [voprfHonestTest, queryAdv, queryParty, runWith_bind, runWith_query,
    voprfUnifiedUnflagged, voprfUnifiedStep, voprfInitUnifiedState, Finset.notMem_empty,
    not_false_eq_true, Option.isNone_none, Option.map_some, Nat.zero_add, and_self, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, PMF.pure_map, PMF.pure_bind, PMF.map_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
  refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.bind _) (funext fun rSim => ?_)).trans (PMF.bind_const _ _)
  have hbEq : F.smul (d, (k : ZMod (F.order d)).val, F.encode d (rSim • F.generator d)) =
      F.encode d ((k * rSim) • F.generator d) := by
    simp only [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, mul_smul]
  have hS : allowVDeliverToServer F ∅ d 0 1 none (some (F.encode d (rSim • F.generator d)))
      (F.encode d (rSim • F.generator d)) = true := by
    simp [allowVDeliverToServer, bne_iff_ne.mpr (encode_unit_smul_generator_ne_zero F d rSim)]
  simp only [hS, ↓reduceIte, stepVHChalFn, RandomOracle.answer, PMF.map_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq, runWith_bind, runWith_query,
    voprfUnifiedUnflagged, voprfUnifiedStep]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.bind _) (funext fun cz => ?_)).trans (PMF.bind_const _ _)
  have hC : ∀ w, w = F.encode d ((k * rSim) • F.generator d) →
      allowVDeliverToClient F ∅ d (some ⟨w, ⟨cz.val, dleqRespond F d r cz k⟩⟩)
        ⟨w, ⟨cz.val, dleqRespond F d r cz k⟩⟩ = true := fun _ hw => by
    simp [allowVDeliverToClient, hw, bne_iff_ne.mpr
      (encode_unit_smul_generator_ne_zero F d (k * rSim)), ZMod.val_lt, dleqRespond]
  have htr := dleqVerifyTranscript_eq_commitTranscript F d (k : ZMod (F.order d)) r cz
    (F.isElem_encode d (rSim • F.generator d))
  simp only [hC _ hbEq, ↓reduceIte, htr, stepVHChalFlagged, Function.update_self, PMF.pure_bind,
    beq_self_eq_true, Finset.notMem_empty, stepTableFn, RandomOracle.answer, PMF.map_comp,
    PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq, Option.map_some, PMF.map_bind,
    PMF.bind_bind, PMF.pure_map, runWith_bind, runWith_query, runWith_pure, voprfUnifiedUnflagged,
    voprfUnifiedStep, Fin.one_eq_zero_iff, Nat.reduceEqDiff, decide_true, PMF.bind_const]

/-- **End-to-end UC honest-run correctness of `voprfReal`:** `voprfHonestTest F x` returns `true`
with probability `1` against the full composed real protocol (with `gen κ` and lazy `voprfRO`). -/
theorem ucDummyGame_voprfReal_honestTest_eq_pure_true (x : List Bool) (κ : ℕ) :
    ucDummyGame (voprfReal F gen outBits) (voprfHonestTest F x) κ = PMF.pure true := by
  simp only [ucDummyGame_voprfReal_eq_unflagged, runWith_voprfHonestTest_unflagged, PMF.bind_const]

/-- **End-to-end UC honest-run correctness of `(fvoprf, voprfSim)`:** `voprfHonestTest F x` also
returns `true` with probability `1` in the ideal execution. -/
theorem ucGame_fvoprf_voprfSim_honestTest_eq_pure_true (x : List Bool) (κ : ℕ) :
    ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits) (voprfHonestTest F x) κ =
      PMF.pure true := by
  simp only [ucGame_voprfSim_eq_unflagged, runWith_voprfHonestTest_unflagged, PMF.bind_const]

/-- Explicit `2`-query (`1` `.readParams` + `1` backdoor `.hashOut`) honest-world test guessing that
`k` maps `H₁(d, x)` to `F.generator d` before `.publishPK` (mirroring `OPRF.oprfGuessOnceTest`). -/
@[expose] def voprfGuessOnceTest (x : List Bool) :
    UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
  { corrupted := ∅, env := fun _ _ => do
      let .inr (.inl (.params d _)) ← queryAdv (.inr (.inl .readParams)) | return false
      let _ ← queryAdv (.inr (.inr (.inr (.hashOut x (F.encode d (F.generator d))))))
      return false
    aux := [] }

/-- `voprfGuessOnceTest` satisfies `WithinPrePublishPK` with `voprfHashOutCost` budget `1`. -/
theorem voprfGuessOnceTest_withinPrePublishPK (x : List Bool) (κ : ℕ) :
    WithinPrePublishPK F (dummyAdversary 2 _ _) (fun κ q t =>
      IsCostBounded (Sum.elim (fun _ => 0) (voprfHashOutCost F)) (t.env κ t.aux) q)
      κ 1 (voprfGuessOnceTest F x) := by
  dsimp only [WithinPrePublishPK, voprfGuessOnceTest]
  rw [absorbAdversary_dummy]
  refine ⟨Finset.notMem_empty 0, QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun r => ?_⟩,
    isCostBounded_query_bind (n := 1) fun r => ?_⟩
  · rcases r with _ | ((⟨_, _⟩ | _ | _ | _) | _) <;> try exact .pure false
    exact QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun _ => .pure false⟩
  · rcases r with _ | ((⟨_, _⟩ | _ | _ | _) | _) <;> try exact .pure false 1
    exact isCostBounded_query_bind (n := 0) fun _ => .pure false 0

private theorem voprfBadDummyGame_guessOnce_inner_eq (κ : ℕ) (d : F.Desc) (x : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ ∅ d k false))
        ((voprfGuessOnceTest F x).env κ []) (voprfInitUnifiedState F d, false)).map
        fun (_, (_, bad)) => bad) true = ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [voprfGuessOnceTest, queryAdv, runWith_bind, runWith_query,
    OracleComp.withBadFlag_false, voprfUnifiedStep, voprfUnifiedROStep, voprfInitUnifiedState,
    Finset.notMem_empty, false_and, not_false_eq_true, Bool.false_eq_true, ↓reduceIte,
    PMF.pure_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_of_forall _ fun ⟨t, _⟩ => ?_
  have hinv : F.encode d (F.generator d) =
      F.encode d ((((t⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * t) • F.generator d) := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine (congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _)
    (a₂ := fun k => PMF.pure (decide (t⁻¹ = k))) (funext fun k => ?_))).trans ?_
  · by_cases hk : t⁻¹ = k
    · subst hk
      simp only [← hinv, beq_self_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def,
        runWith_pure, PMF.pure_map, PMF.bind_const, decide_true]
    · have hne := fun h => hk (voprfHit_subsingleton _ t h hinv).symm
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, PMF.bind_map,
        Function.comp_def, runWith_pure, PMF.pure_map, PMF.bind_const, hk, decide_false]
  · simpa only [Fintype.card_units, ZMod.card] using uniformOfFintype_bind_decide_eq_apply_true t⁻¹

/-- **Lower bound at `qH2 = 1`:** if `F.order d - 1 ≤ M` on `(gen κ).eval.support`,
`voprfGuessOnceTest` wins `voprfBadDummyGame` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_voprfBadDummyGame_guessOnce_ge (x : List Bool) {κ M : ℕ}
    (hgen : ∀ d ∈ (gen κ).eval.support, F.order d - 1 ≤ M) : (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (voprfBadDummyGame F gen outBits (voprfGuessOnceTest F x) κ) := by
  obtain ⟨d₀, hd₀⟩ := (gen κ).eval.support_nonempty
  have hM0 : M ≠ 0 := ((Nat.sub_pos_of_lt (F.prime_order d₀).one_lt).trans_le (hgen d₀ hd₀)).ne'
  refine ENNReal.le_toNNReal_of_coe_le ?_ (PMF.apply_ne_top _ _)
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM0), ENNReal.coe_natCast]
  simp only [voprfBadDummyGame, voprfBadGame, absorbAdversary_dummy]
  exact le_bind_apply_on_support (gen κ).eval fun d hd =>
    (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hgen d hd))).trans_eq
      (voprfBadDummyGame_guessOnce_inner_eq F outBits κ d x).symm

/-- **Exact `1 / M` sharpness at `qH2 = 1`:** if `F.order d - 1 = M` on `(gen κ).eval.support`,
`voprfGuessOnceTest` matches `voprfBadGame_prePublishPK_succWithin` at `qH2 = 1` with equality. -/
theorem succProbability_voprfBadDummyGame_guessOnce_eq (x : List Bool) {κ M : ℕ}
    (hgen : ∀ d ∈ (gen κ).eval.support, F.order d - 1 = M) :
    Game.succProbability (voprfBadDummyGame F gen outBits (voprfGuessOnceTest F x) κ) =
      (M : ℝ≥0)⁻¹ := by
  obtain ⟨d₀, hd₀⟩ := (gen κ).eval.support_nonempty
  have hM0 : M ≠ 0 := (hgen d₀ hd₀ ▸ Nat.sub_pos_of_lt (F.prime_order d₀).one_lt).ne'
  refine le_antisymm ?_
    (succProbability_voprfBadDummyGame_guessOnce_ge F gen outBits x fun d hd => (hgen d hd).le)
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM0), ENNReal.coe_natCast]
  simp only [voprfBadDummyGame, voprfBadGame, absorbAdversary_dummy]
  exact bind_apply_le_on_support (gen κ).eval fun d hd =>
    (voprfBadDummyGame_guessOnce_inner_eq F outBits κ d x).le.trans_eq (by rw [hgen d hd])

/-- Explicit `6`-query corrupted-server (`C = {0}`, `qChal = 1`) test: registers `pk = g`, starts
client `eval x`, injects the doubled response `a + a` with guessed proof `(0, 0)`, and checks
whether client `poll` returns `some _`. -/
@[expose] def voprfForgeOnceTest (x : List Bool) :
    UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
  { corrupted := {0}, env := fun _ _ => do
      let .inr (.inl (.params d _)) ← queryAdv (.inr (.inl .readParams)) | return false
      let _ ← queryAdv (.inr (.inl (.registerPK (F.encode d (F.generator d)))))
      let _ ← queryParty 1 (.eval x)
      let .inr (.inl (.blinded (some a))) ← queryAdv (.inr (.inl .readBlinded)) | return false
      let _ ← queryAdv (.inr (.inl (.deliverToClient ⟨F.add (d, a, a), ⟨0, 0⟩⟩)))
      return (← queryParty 1 .poll).isSome
    aux := [] }

/-- `voprfForgeOnceTest` has `voprfChalCost` budget `1`. -/
theorem voprfForgeOnceTest_chalCost (x : List Bool) (κ : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
      ((voprfForgeOnceTest F x).env κ []) 1 := by
  dsimp only [voprfForgeOnceTest, queryAdv, queryParty]
  refine isCostBounded_query_bind (n := 1) fun rP => ?_
  rcases rP with _ | ((⟨_, _⟩ | _ | _ | _) | _) <;> try exact .pure false 1
  refine isCostBounded_query_bind (n := 1) fun _ => isCostBounded_query_bind (n := 1) fun _ =>
    isCostBounded_query_bind (n := 1) fun rB => ?_
  rcases rB with _ | ((_ | (_ | _) | _ | _) | _) <;> try exact .pure false 1
  exact isCostBounded_query_bind (n := 0) fun _ =>
    isCostBounded_query_bind (n := 0) fun _ => .pure _ 0

private theorem runWith_voprfForgeOnce_unflagged (κ : ℕ) (d : F.Desc) (hd : 3 ≤ F.order d)
    (k : (ZMod (F.order d))ˣ) (isReal : Bool) (x : List Bool) : (ProbOracleComp.runWith
      (voprfUnifiedUnflagged F outBits κ (voprfForgeOnceTest F x).corrupted d k isReal)
      ((voprfForgeOnceTest F x).env κ (voprfForgeOnceTest F x).aux)
      (voprfInitUnifiedState F d)).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cz =>
        PMF.pure (isReal && decide (0 = cz)) := by
  have hg0 := (F.encode_injective d).ne (F.generator_ne_zero d)
  have h20 : (2 : ZMod (F.order d)) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using h))
    omega
  have h21 : (2 : ZMod (F.order d)) ≠ 1 := fun h =>
    one_ne_zero (by linear_combination h : (1 : ZMod (F.order d)) = 0)
  simp only [voprfForgeOnceTest, queryAdv, queryParty, runWith_bind, runWith_query,
    voprfUnifiedUnflagged, voprfUnifiedStep, voprfInitUnifiedState, Finset.mem_singleton,
    Option.isNone_none, Option.map_some, F.isElem_encode, ne_eq, hg0, not_false_eq_true, and_self,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, PMF.pure_map, PMF.pure_bind, PMF.map_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
  refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.bind _) (funext fun rSim => ?_)).trans (PMF.bind_const _ _)
  have hbEq : F.add (d, F.encode d (rSim • F.generator d), F.encode d (rSim • F.generator d)) =
      F.encode d (((2 : ZMod (F.order d)) * rSim) • F.generator d) := by
    rw [F.add_encode, Units.smul_def, ← two_smul (ZMod (F.order d)), smul_smul]
  have hb0 : F.encode d (((2 : ZMod (F.order d)) * rSim) • F.generator d) ≠ F.encode d 0 :=
    fun h => mul_ne_zero h20 rSim.ne_zero
      (F.smul_generator_injective d ((F.encode_injective d h).trans (zero_smul _ _).symm))
  have hunb : F.encode d (rSim⁻¹ • ((2 : ZMod (F.order d)) * rSim) • F.generator d) ≠
      F.encode d (F.generator d) := by
    rw [Units.smul_def, smul_smul, mul_left_comm, Units.inv_mul, mul_one]
    exact fun h => h21 (F.smul_generator_injective d
      ((F.encode_injective d h).trans (one_smul _ _).symm))
  have hall : allowVDeliverToClient F {0} d none
      ⟨F.encode d (((2 : ZMod (F.order d)) * rSim) • F.generator d), ⟨0, 0⟩⟩ = true := by
    simp [allowVDeliverToClient, bne_iff_ne.mpr hb0, (F.prime_order d).pos]
  simp only [hbEq, hall, ↓reduceIte, stepVHChalFlagged, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun cz => ?_)
  by_cases hcz : cz = 0
  · subst hcz
    cases isReal <;> simp [hunb, PMF.bind_map, Function.comp_def, runWith_pure]
  · simp [Ne.symm hcz, beq_false_of_ne (mt (ZMod.val_eq_zero cz).mp hcz), runWith_pure]

/-- **Corrupted-server lower bound at `qChal = 1` (against `voprfSim`):** whenever
`3 ≤ F.order d ≤ M` on `(gen κ).eval.support`, `voprfForgeOnceTest` distinguishes `voprfReal` from
`(fvoprf, voprfSim)` with advantage at least `(M : ℝ≥0)⁻¹`. -/
theorem advantage_voprf_forgeOnce_ge (x : List Bool) {κ M : ℕ}
    (hgen : ∀ d ∈ (gen κ).eval.support, 3 ≤ F.order d ∧ F.order d ≤ M) : (M : ℝ≥0)⁻¹ ≤
      Game.advantage (ucDummyGame (voprfReal F gen outBits) (voprfForgeOnceTest F x) κ)
        (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits)
          (voprfForgeOnceTest F x) κ) := by
  obtain ⟨d₀, hd₀⟩ := (gen κ).eval.support_nonempty
  have hM0 : M ≠ 0 := ((by omega : 0 < 3).trans_le ((hgen d₀ hd₀).1.trans (hgen d₀ hd₀).2)).ne'
  have hideal : ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits)
      (voprfForgeOnceTest F x) κ = PMF.pure false := by
    rw [ucGame_voprfSim_eq_unflagged]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun d hd => ?_).trans (PMF.bind_const _ _)
    simp [runWith_voprfForgeOnce_unflagged F outBits κ d (hgen d hd).1 _ false x]
  rw [hideal, Game.advantage_pure_false]
  refine ENNReal.le_toNNReal_of_coe_le ?_ (PMF.apply_ne_top _ _)
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM0), ENNReal.coe_natCast,
    ucDummyGame_voprfReal_eq_unflagged]
  refine le_bind_apply_on_support (gen κ).eval fun d hd => le_bind_apply_on_support _ fun k _ => ?_
  rw [runWith_voprfForgeOnce_unflagged F outBits κ d (hgen d hd).1 k true x]
  simp only [Bool.true_and, uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hgen d hd).2)

/-- **Exact `1 / M` corrupted-server sharpness at `qChal = 1` (against `voprfSim`):** whenever
`3 ≤ M` and `F.order d = M` on `(gen κ).eval.support`, `voprfForgeOnceTest` matches
`voprf_corruptServer_dummy_indistinguishableWithin` at `qChal = 1` with equality. -/
theorem advantage_voprf_forgeOnce_eq (x : List Bool) {κ M : ℕ} (hM : 3 ≤ M)
    (hgen : ∀ d ∈ (gen κ).eval.support, F.order d = M) :
    Game.advantage (ucDummyGame (voprfReal F gen outBits) (voprfForgeOnceTest F x) κ)
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits)
        (voprfForgeOnceTest F x) κ) = (M : ℝ≥0)⁻¹ := by
  refine le_antisymm ?_ (advantage_voprf_forgeOnce_ge F gen outBits x fun d hd =>
    ⟨(hgen d hd).symm ▸ hM, (hgen d hd).le⟩)
  have hup := advantage_voprf_corruptServer_le F gen outBits (dummyAdversary 2 _ _)
    (C := (voprfForgeOnceTest F x).corrupted) (Finset.mem_singleton_self 0)
    (voprfForgeOnceTest F x).env κ (voprfForgeOnceTest F x).aux (by omega : 0 < M)
    (fun d hd => (hgen d hd).ge) (by
      rw [absorbAdversary_dummy]
      exact voprfForgeOnceTest_chalCost F x κ)
  simpa only [advantage, ucDummyGame, ucGame, exec_compSim, absorbAdversary_dummy, Nat.cast_one,
    one_div] using hup

/-- Explicit `5`-query unbounded-local-computation honest-world (`C = ∅`) test distinguishing
`voprfReal` from `fvoprf` (for **every** simulator `S`) after `.publishPK`, without ever calling
`.deliverToServer`. `noncomputable` via `dlogCarrier`; not an efficient (PPT) algorithm. -/
@[expose] noncomputable def voprfDLogBreakTest (x : List Bool) :
    UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
  { corrupted := ∅, env := fun _ _ => do
      let guess : Option ℕ ← (do
        let _ ← queryAdv (.inr (.inl .publishPK))
        let .inr (.inl (.params d (some pk))) ← queryAdv (.inr (.inl .readParams)) | return none
        let some PK := F.decode d pk | return none
        let .inr (.inr (.inr (.groupElem h))) ←
          queryAdv (.inr (.inr (.inr (.hashGroup d x)))) | return none
        let u := F.smul (d, (dlogCarrier F d PK).val, h)
        let .inr (.inr (.inr (.digest y₁))) ←
          queryAdv (.inr (.inr (.inr (.hashOut x u)))) | return none
        return some y₁)
      let some y₁ := guess | return false
      let some (.value y₂) ← queryParty 0 (.serverEval x) | return false
      return decide (y₁ = y₂)
    aux := [] }

/-- `voprfDLogBreakTest` satisfies `ucWithinCalls κ 5`. -/
theorem voprfDLogBreakTest_ucWithinCalls (x : List Bool) (κ : ℕ) :
    ucWithinCalls κ 5 (voprfDLogBreakTest F x) := by
  dsimp only [ucWithinCalls, voprfDLogBreakTest, queryAdv, queryParty, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.bind (n := 4) (m := 1) ?_ fun g => ?_
  · refine .liftBind _ _ 3 fun _ => .liftBind _ _ 2 fun rP => ?_
    rcases rP with _ | ((⟨d, _ | pk⟩ | _ | _ | _) | _) <;> try exact .pure none 2
    dsimp only
    cases F.decode d pk <;> try exact .pure none 2
    refine .liftBind _ _ 1 fun rH => ?_
    rcases rH with _ | (_ | (_ | (_ | _ | _))) <;> try exact .pure none 1
    refine .liftBind _ _ 0 fun rY => ?_
    rcases rY with _ | (_ | (_ | (_ | _ | _))) <;> exact .pure _ 0
  · cases g <;> try exact .pure false 1
    refine .liftBind _ _ 0 fun rS => ?_
    rcases rS with _ | (_ | _) <;> exact .pure _ 0

/-- Against `voprfReal`, `voprfDLogBreakTest` outputs `true` with probability `1`. -/
theorem ucDummyGame_voprfReal_dlogBreak_eq_pure_true (x : List Bool) (κ : ℕ) :
    ucDummyGame (voprfReal F gen outBits) (voprfDLogBreakTest F x) κ = PMF.pure true := by
  classical
  rw [ucDummyGame_voprfReal_eq_unflagged]
  refine (congrArg (PMF.bind _) (funext fun d => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
  simp only [voprfDLogBreakTest, queryAdv, queryParty, bind_assoc, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, voprfUnifiedUnflagged, voprfUnifiedStep, voprfUnifiedROStep,
    voprfInitUnifiedState, Finset.notMem_empty, not_false_eq_true, Option.isNone_none, and_self,
    ↓reduceIte, F.decode_encode, dlogCarrier_smul_generator, beq_self_eq_true, PMF.pure_map,
    PMF.pure_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, Prod.map_apply,
    id_eq, stepH1Fn, RandomOracle.answer]
  refine (congrArg (PMF.bind _) (funext fun t => ?_)).trans (PMF.bind_const _ _)
  have hu : F.smul (d, (k : ZMod (F.order d)).val, F.encode d (t • F.generator d)) =
      F.encode d (((k : ZMod (F.order d)) * t) • F.generator d) := by
    rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, mul_smul]
  simp only [hu, false_and, ↓reduceIte, Function.update_self, PMF.pure_bind, beq_self_eq_true,
    stepTableFn, RandomOracle.answer, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq,
    runWith_bind, runWith_query, runWith_pure, voprfUnifiedUnflagged, voprfUnifiedStep,
    Finset.notMem_empty, PMF.map_bind, PMF.bind_bind, PMF.pure_map, decide_true, PMF.bind_const]

variable (S : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
  (VOPRFBackQ (List Bool)) (VOPRFBackR F.Desc (List Bool))
  (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
  (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))

/-- Against `fvoprf` with **any** (even unbounded) simulator `S`, `voprfDLogBreakTest` succeeds with
probability at most `((2 : ℝ≥0) ^ outBits κ)⁻¹`: its first four queries are adversary-only at
`C = ∅`, leaving `fvoprf`'s PRF table empty when `serverEval x` samples a fresh digest. -/
theorem succProbability_fvoprf_dlogBreak_le (x : List Bool) (κ : ℕ) :
    Game.succProbability (ucGame (fvoprf gen outBits).toProtocol S (voprfDLogBreakTest F x) κ) ≤
      ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  let inv : VOPRFState F.Desc (List Bool) → Prop := fun s =>
    s.secParam = κ ∧ s.serverCorrupt = false ∧ s.pending = none ∧ s.table = []
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  change Machine.closeEval ((execMachine (fvoprf gen outBits).toProtocol S κ ∅).link
    ((voprfDLogBreakTest F x).env κ [])) true ≤ _
  dsimp only [Machine.link, voprfDLogBreakTest]
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  refine bind_apply_le_on_support _ fun st₀ hst₀ => ?_
  have hinv₀ : inv st₀.2 := by
    have hF := (mem_support_execMachine_init hst₀).2
    generalize st₀.2 = sF at hF ⊢
    supp_cases hF [IdealFunctionality.toProtocol, fvoprf, ProbComp.eval_bind, ProbComp.eval_pure]
    simp [inv]
  rw [Machine.runFrom_bind, Machine.closeEval_map, Machine.closeEval_bind, PMF.map_bind]
  refine bind_apply_le_on_support _ fun ⟨g, st₁⟩ hg => ?_
  have hinv₁ : inv st₁.2 := by
    refine execMachine_ideal_invariant_of_mem_support_runFrom (fvoprf gen outBits) S κ ∅
      (Sum.elim (fun _ => False) (fun _ => True)) inv (fun _ _ _ h => h.elim)
      (fun _ _ _ h => (Finset.notMem_empty _ h).elim) (fun bq s ⟨hκ, hsc, hp, ht⟩ ⟨_, _⟩ hr => ?_)
      _ ?_ hinv₀ hg
    · cases bq <;> simp only [fvoprf, StateT.run, fvoprfOnBackdoor, hsc, hp, Bool.false_eq_true,
        ↓reduceIte] at hr <;> (try split_ifs at hr) <;> simp only [ProbComp.eval_pure] at hr <;>
        rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr) with ⟨-, rfl⟩ <;>
        simp [inv, hκ, hsc, hp, ht]
    · dsimp only [queryAdv, ProbOracleComp.query]
      refine QueriesSatisfy.bind (.query trivial) fun _ =>
        QueriesSatisfy.bind (.query trivial) fun rP => ?_
      rcases rP with _ | ((⟨d, _ | pk⟩ | _ | _ | _) | _) <;> try exact .pure none
      dsimp only
      cases F.decode d pk <;> try exact .pure none
      refine QueriesSatisfy.bind (.query trivial) fun rH => ?_
      rcases rH with _ | (_ | (_ | (_ | _ | _))) <;> try exact .pure none
      refine QueriesSatisfy.bind (.query trivial) fun rY => ?_
      rcases rY with _ | (_ | (_ | (_ | _ | _))) <;> exact .pure _
  cases g with
  | none => simp [Machine.runFrom_pure, Machine.closeEval_pure]
  | some y₁ =>
    rcases hinv₁ with ⟨hκ, _, _, ht⟩
    dsimp only [queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_ideal_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0),
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind]
    refine (Probability.PMF.bind_apply_mono_on_support _
      (g := fun a => PMF.pure (match a.1 with | some (.value y₂) => decide (y₁ = y₂) | _ => false))
      true fun ⟨r, _⟩ _ => by
        rcases r with _ | (_ | _) <;> simp [Machine.runFrom_pure, Machine.closeEval_pure]).trans ?_
    rw [PMF.bind_map]
    simp only [Function.comp_def, fvoprf, StateT.run, fvoprfOnInput, ↓reduceIte, VOPRF.evalTable,
      evalRandomOracleOn, evalRandomOracle, memoize, ht, List.lookup_nil, hκ, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Probability.PMF.bind_pure_decide_eq_apply_true]
    exact eval_dyadicSample_le outBits κ y₁

/-- **Concrete `5`-query statistical UC impossibility separation:** for every (even unbounded)
simulator `S`, unrestricted `ucWithinCalls` indistinguishability fails at every `qZ ≥ 5` whenever
`ε κ qZ < 1 - ((2 : ℝ≥0) ^ outBits κ)⁻¹`. -/
theorem not_voprf_indistinguishableWithin_ucWithinCalls {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ}
    (hq : 5 ≤ qZ) (hε : ε κ qZ < 1 - ((2 : ℝ≥0) ^ outBits κ)⁻¹) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol S) ucWithinCalls ε :=
  Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le
    (ucDummyGame_voprfReal_dlogBreak_eq_pure_true F gen outBits [] κ)
    ((Game.coe_succProbability_ennreal _).symm.le.trans
      (ENNReal.coe_le_coe.mpr (succProbability_fvoprf_dlogBreak_le F gen outBits S [] κ)))
    ((voprfDLogBreakTest_ucWithinCalls F [] κ).mono hq) hε

end Tests

/-! ### Inline boundary, non-vacuity, and separation witnesses -/

/-- Pre-`publishPK` `1 / 10` sharpness vs `1 / 11` refutation on Schnorr group `(23, 11, 2)`. -/
private example :
    let F := schnorrDecodableGroups
    let d23 : F.Desc := ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let gen : ℕ → ProbComp F.Desc := fun _ => pure d23
    Game.succProbability (voprfBadDummyGame F gen (fun _ => 8) (voprfGuessOnceTest F []) 0) =
        (10 : ℝ≥0)⁻¹ ∧ ¬ Game.SuccWithin (voprfBadDummyGame F gen (fun _ => 8))
        (WithinPrePublishPK F (dummyAdversary 2 _ _) fun κ q t =>
          IsCostBounded (Sum.elim (fun _ => 0) (voprfHashOutCost F)) (t.env κ t.aux) q)
        (fun _ q => (q : ℝ≥0) / 11) := by
  intro F d23 gen
  have heq := succProbability_voprfBadDummyGame_guessOnce_eq F gen (fun _ => 8) [] (κ := 0)
    (M := 10) fun d hd => (show d = d23 by simpa [gen] using hd) ▸ rfl
  refine ⟨heq, Game.SuccWithin.not_of_lt 0 1 _ (voprfGuessOnceTest_withinPrePublishPK F [] 0) ?_⟩
  rw [heq]
  norm_num

/-- Corrupted-server `voprfForgeOnceTest` boundary: refutes `q / 12` on `(23, 11, 2)` (exact
`1 / 11`), while `allowVDeliverToClient` rejects `g + g = 0` on order-`2` `(5, 2, 4)`. -/
private example :
    let F := schnorrDecodableGroups
    let d23 : F.Desc := ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let d5 : F.Desc := ⟨5, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let g5 := F.encode d5 (F.generator d5)
    ¬ Game.IndistinguishableWithin (ucDummyGame (voprfReal F (fun _ => pure d23) (fun _ => 8)))
        (ucGame (fvoprf (fun _ => pure d23) (fun _ => 8)).toProtocol (voprfSim F (fun _ => 8)))
        (fun κ q t => (0 : Fin 2) ∈ t.corrupted ∧
          IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F)) (t.env κ t.aux) q)
        (fun _ q => (q : ℝ≥0) / 12) ∧
      allowVDeliverToClient F {0} d5 none ⟨F.add (d5, g5, g5), ⟨0, 0⟩⟩ = false := by
  intro F d23 d5 g5
  have heq := advantage_voprf_forgeOnce_eq F (fun _ => pure d23) (fun _ => 8) [] (κ := 0) (M := 11)
    (by omega) fun d hd => (show d = d23 by simpa using hd) ▸ rfl
  refine ⟨Game.IndistinguishableWithin.not_of_lt 0 1 _
    ⟨Finset.mem_singleton_self 0, voprfForgeOnceTest_chalCost _ [] 0⟩ ?_, ?_⟩
  · rw [heq]
    norm_num
  · have h2 : (2 : ZMod (F.order d5)) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff 2 (F.order d5)).mpr dvd_rfl
    have hzero : F.generator d5 + F.generator d5 = 0 := by
      rw [← two_smul (ZMod (F.order d5)), h2, zero_smul]
    simp [g5, allowVDeliverToClient, F.add_encode, hzero]

/-- Post-`publishPK` separation on `(23, 11, 2)`: `voprfDLogBreakTest` avoids `deliverToServer` yet
refutes `ε = 1 / 2` at `qZ = 5`, `outBits = 8`. -/
private example :
    let F := schnorrDecodableGroups
    let d23 : F.Desc := ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let noDeliv : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → Prop
      | .inr (.inr (.inl (.deliverToServer _))) => False
      | _ => True
    ¬ Game.IndistinguishableWithin (ucDummyGame (voprfReal F (fun _ => pure d23) (fun _ => 8)))
      (ucGame (fvoprf (fun _ => pure d23) (fun _ => 8)).toProtocol (voprfSim F (fun _ => 8)))
      (fun κ qZ t => t.corrupted = ∅ ∧
        ProbOracleComp.QueriesSatisfy noDeliv (t.env κ t.aux) ∧ ucWithinCalls κ qZ t)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro F d23 noDeliv
  have hnd : ProbOracleComp.QueriesSatisfy noDeliv ((voprfDLogBreakTest F []).env 0 []) := by
    dsimp only [voprfDLogBreakTest, queryAdv, queryParty, ProbOracleComp.query]
    refine QueriesSatisfy.bind ?_ fun g => ?_
    · refine QueriesSatisfy.bind (.query trivial) fun _ =>
        QueriesSatisfy.bind (.query trivial) fun rP => ?_
      rcases rP with _ | ((⟨d, _ | pk⟩ | _ | _ | _) | _) <;> try exact .pure none
      dsimp only
      cases F.decode d pk <;> try exact .pure none
      refine QueriesSatisfy.bind (.query trivial) fun rH => ?_
      rcases rH with _ | (_ | (_ | (_ | _ | _))) <;> try exact .pure none
      refine QueriesSatisfy.bind (.query trivial) fun rY => ?_
      rcases rY with _ | (_ | (_ | (_ | _ | _))) <;> exact .pure _
    · cases g <;> try exact .pure false
      refine QueriesSatisfy.bind (.query trivial) fun rS => ?_
      rcases rS with _ | (_ | _) <;> exact .pure _
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le
    (ucDummyGame_voprfReal_dlogBreak_eq_pure_true _ _ _ [] 0)
    ((Game.coe_succProbability_ennreal _).symm.le.trans
      (ENNReal.coe_le_coe.mpr (succProbability_fvoprf_dlogBreak_le _ _ _ _ [] 0)))
    ⟨rfl, hnd, voprfDLogBreakTest_ucWithinCalls _ [] 0⟩ (lt_tsub_iff_right.mpr (by norm_num))

/-- Boundary for `not_isExtQueryBounded_one_voprfHybrid` on `(23, 11, 2)`: `voprfHybrid` drops to
`0` external queries at `C = {0, 1}`, unlike `C = ∅` or `voprfSim` at `C = {0, 1}`. -/
private example :
    let F := schnorrDecodableGroups
    let d23 : F.Desc := ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    (voprfHybrid F (fun _ => pure d23) 0 {0, 1}).IsExtQueryBounded 0 ∧
      ¬ (voprfHybrid F (fun _ => pure d23) 0 ∅).IsExtQueryBounded 1 ∧
      ¬ (voprfSim F (fun _ => 8) 0 {0, 1}).IsExtQueryBounded 1 := by
  intro F d23
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  refine ⟨fun q s => ?_, not_isExtQueryBounded_one_voprfHybrid _ _ 0 (by decide),
    not_isExtQueryBounded_one_voprfSim _ _ d23 0 {0, 1}⟩
  rcases q with ⟨i, _⟩ | nq
  · simp only [voprfHybrid, StateT.run, voprfHybridHandle, h0, h1, ↓reduceIte, ite_self]
    exact .pure _ 0
  · cases nq <;> dsimp only [voprfHybrid, StateT.run, voprfHybridHandle] <;> try exact .pure _ 0
    · split_ifs <;> exact .pure _ 0
    · cases s.pubKey <;> simp only [allowVDeliverToServer, h0] <;> exact .pure _ 0
    · cases s.pubKey <;> cases s.clientPending <;> simp only [allowVDeliverToClient, h1] <;>
        exact .pure _ 0

/-- Instantiation witness for `voprf_indistinguishableWithin_of_gapDH_of_reduction_within` on
`(47, 23, 2)`: discharges `hMapGap`/`hMapOM` via `isQueryBounded_voprfGapCDHRed` and
`isQueryBounded_voprfOMGapDHRed`, refuting joint `1 / 4` query-only hardness at `κ = 8, q = 5`. -/
private example :
    let F := schnorrDecodableGroups
    let d47 : F.Desc := ⟨47, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let gen : ℕ → ProbComp F.Desc := fun _ => pure d47
    let wGap : ℕ → ℕ → F.GapCDHAdversary → Prop :=
      fun κ q B => ∀ inp, inp.secParam = κ → (B inp).IsQueryBounded q
    let wOM : ℕ → ℕ → F.OneMoreGapDHAdversary → Prop :=
      fun κ q B => ∀ inp, inp.secParam = κ → (B inp).IsQueryBounded q
    ¬ (Game.SuccWithin (F.gapCDHWordGame fun n => (gen n).eval) wGap (fun _ _ => 1 / 4) ∧
      Game.SuccWithin (F.oneMoreGapDHGame fun n => (gen n).eval) wOM (fun _ _ => 1 / 4)) := by
  intro F d47 gen wGap wOM ⟨hGap, hOM⟩
  have hInd := voprf_indistinguishableWithin_of_gapDH_of_reduction_within F gen (fun _ => 8)
    (dummyAdversary 2 _ _) (M := fun _ => 23) (fun _ => by omega)
    (fun _ d hd => (show d = d47 by simpa [gen] using hd) ▸ le_rfl)
    (WithinUC := fun κ q t => ∀ z, (t.env κ z).IsQueryBounded q)
    (fun _ q => q) (fun _ q => q) (fun _ q => max 1 (2 * q))
    (fun _ _ t ht _ => by simpa only [absorbAdversary_dummy] using ht t.aux) hGap hOM
    (fun _ q t ht _ inp hi => isQueryBounded_voprfGapCDHRed F _ _ t.env _ inp q fun z => by
      simpa only [absorbAdversary_dummy, hi] using ht z)
    (fun _ q t ht _ inp hi => isQueryBounded_voprfOMGapDHRed F _ _ t.env _ inp q fun z => by
      simpa only [absorbAdversary_dummy, hi] using ht z)
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le
    (ucDummyGame_voprfReal_dlogBreak_eq_pure_true F gen (fun _ => 8) [] 8)
    ((Game.coe_succProbability_ennreal _).symm.le.trans
      (ENNReal.coe_le_coe.mpr (succProbability_fvoprf_dlogBreak_le F gen _ _ [] 8)))
    (fun _ => (voprfDLogBreakTest_ucWithinCalls F [] 8).of_le fun q => by cases q <;> simp)
    (lt_tsub_iff_right.mpr (by norm_num)) hInd

end Cslib.Crypto.Protocols.UC.VOPRF

end
