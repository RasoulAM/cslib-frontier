/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Separation for Nested Domain-Separated HMAC

This module gives zero-RO-query table-lookup preprocessing adversaries breaking unsalted
(`Salt = Unit`) nested domain-separated HMAC in both the PRF game (`q = 2, T = 0`) and the EUF-CMA
game (`q = 1, T = 0`) whenever `|Tag -> Tag| <= 2 ^ S`, proves a concrete numerical separation
witness on `K = Tag = BitString 5`, `M = Bool`, `S = 160`, `T = 0` (`>= 1 / 2` unsalted vs
`< 1 / 4` salted with `Salt = BitString 32`), and records closed non-vacuity examples.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHMAC.unsaltedHmacPrfAdversary`: zero-RO-query, two-query PRF
  preprocessing adversary against unsalted HMAC.
* `Cslib.Crypto.AIROM.SaltedHMAC.unsaltedHmacMacAdversary`: zero-RO-query, one-signing-query
  EUF-CMA preprocessing adversary against unsalted HMAC.

## Main results

* `Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_unsaltedHmacPrfAdversary`,
  `Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_unsaltedHmacMacAdversary`: zero-RO-query bounds.
* `Cslib.Crypto.AIROM.SaltedHMAC.advantage_unsaltedHmacPrfAdversary_ge`: unsalted PRF advantage
  lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag|`.
* `Cslib.Crypto.AIROM.SaltedHMAC.succProbability_unsaltedHmacMacAdversary_ge`: unsalted EUF-CMA
  forgery probability lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`.
* `Cslib.Crypto.AIROM.SaltedHMAC.salted_vs_unsalted_hmac_separation`: concrete separation witness
  (`>= 1 / 2` unsalted vs `< 1 / 4` salted for both PRF and EUF-CMA).
-/

namespace Cslib.Crypto.AIROM.SaltedHMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Table-Lookup Adversaries -/

section Attacks

variable {K M Tag : Type}

private noncomputable def hmacTable [Nonempty Tag] (m0 m1 : M)
    (H : Unit × Bool × K × (Tag ⊕ M) → Tag) : Tag → Tag :=
  open scoped Classical in
  Function.extend (fun k : K => saltedHmacEval H () k m0) (fun k => saltedHmacEval H () k m1)
    fun _ => Classical.choice ‹Nonempty Tag›

/-- Zero-RO-query, two-query preprocessing PRF distinguisher against unsalted (`Salt = Unit`)
HMAC: queries `m0` and `m1` and checks whether the second tag matches the precomputed table. -/
public noncomputable def unsaltedHmacPrfAdversary [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Bool × K × (Tag ⊕ M)) Tag S
      (Unit × Option (Option Tag × Tag)) ((M × Option Tag) ⊕ Bool) where
  preprocess H := tableEmb hS (hmacTable m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, none))
    | some (none, t0) => pure (Sum.inl (m1, some t0))
    | some (some t0, t1) =>
      pure (Sum.inr (decide (t1 = Function.invFun (tableEmb hS) σ t0)))

/-- Zero-RO-query, one-signing-query preprocessing EUF-CMA adversary against unsalted
(`Salt = Unit`) HMAC: requests a tag on `m0` and forges `m1` via the precomputed lookup table. -/
public noncomputable def unsaltedHmacMacAdversary [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Bool × K × (Tag ⊕ M)) Tag S
      (Unit × Option (Unit × Tag)) ((M × Unit) ⊕ (M × Tag)) where
  preprocess H := tableEmb hS (hmacTable m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, ()))
    | some (_, t0) => pure (Sum.inr (m1, Function.invFun (tableEmb hS) σ t0))

/-- `unsaltedHmacPrfAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHmacPrfAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedHmacPrfAdversary (K := K) m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedHmacPrfAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedHmacMacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHmacMacAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedHmacMacAdversary (K := K) m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedHmacMacAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Expected Hit Count of `k |-> HMAC_H((), k, m0)` -/

private def domainEquiv :
    ((K × M) ⊕ (K × Tag)) ⊕ ((K × Tag) ⊕ (K × M)) ≃ (Unit × Bool × K × (Tag ⊕ M)) where
  toFun
    | Sum.inl (Sum.inl (k, m)) => ((), false, k, Sum.inr m)
    | Sum.inl (Sum.inr (k, t)) => ((), true, k, Sum.inl t)
    | Sum.inr (Sum.inl (k, t)) => ((), false, k, Sum.inl t)
    | Sum.inr (Sum.inr (k, m)) => ((), true, k, Sum.inr m)
  invFun
    | (_, false, k, Sum.inr m) => Sum.inl (Sum.inl (k, m))
    | (_, true, k, Sum.inl t) => Sum.inl (Sum.inr (k, t))
    | (_, false, k, Sum.inl t) => Sum.inr (Sum.inl (k, t))
    | (_, true, k, Sum.inr m) => Sum.inr (Sum.inr (k, m))
  left_inv := by rintro ((⟨k, m⟩ | ⟨k, t⟩) | (⟨k, t⟩ | ⟨k, m⟩)) <;> rfl
  right_inv := by
    rintro ⟨⟨⟩, b, k, x⟩
    cases b <;> cases x <;> rfl

private theorem bind_uniform_hmac_hit_eq
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] (m0 : M) (t : Tag) :
    (uniformOracle (Unit × Bool × K × (Tag ⊕ M)) Tag).bind
      (fun H => PMF.pure (decide (∃ k : K, saltedHmacEval H () k m0 = t))) =
      (PMF.uniformOfFintype (K × M → Tag)).bind fun fIn =>
        (PMF.uniformOfFintype (K × Tag → Tag)).bind fun fOut =>
          PMF.pure (decide (∃ k : K, fOut (k, fIn (k, m0)) = t)) := by
  let eAll : (((K × M → Tag) × (K × Tag → Tag)) × ((K × Tag) ⊕ (K × M) → Tag)) ≃
      (Unit × Bool × K × (Tag ⊕ M) → Tag) :=
    ((Equiv.prodCongr (Equiv.sumArrowEquivProdArrow (K × M) (K × Tag) Tag).symm
        (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow ((K × M) ⊕ (K × Tag)) ((K × Tag) ⊕ (K × M)) Tag).symm).trans
      (Equiv.arrowCongr (domainEquiv (K := K) (M := M) (Tag := Tag)) (Equiv.refl Tag))
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv eAll, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun fIn => congrArg _ (funext fun fOut => ?_))
  have heval : ∀ fRest k, saltedHmacEval (eAll ((fIn, fOut), fRest)) () k m0 =
      fOut (k, fIn (k, m0)) := fun _ _ => rfl
  simp_rw [heval]
  exact PMF.bind_const _ _

private theorem prob_hit_hmac_tag_eq
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] (m0 : M) (t : Tag) :
    ∑ H : Unit × Bool × K × (Tag ⊕ M) → Tag,
      (uniformOracle (Unit × Bool × K × (Tag ⊕ M)) Tag H).toReal *
        (if ∃ k : K, saltedHmacEval H () k m0 = t then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K := by
  let inEmb (fIn : K × M → Tag) : Fin (Fintype.card K) ↪ (K × Tag) :=
    ⟨fun i => ((Fintype.equivFin K).symm i, fIn ((Fintype.equivFin K).symm i, m0)),
      fun i j h => by simpa using (Prod.mk.inj h).1⟩
  have hinner (fIn : K × M → Tag) :
      ((PMF.uniformOfFintype (K × Tag → Tag)).bind fun fOut =>
          PMF.pure (decide (∃ k : K, fOut (k, fIn (k, m0)) = t))) true =
        1 - (1 - (Fintype.card Tag : ℝ≥0∞)⁻¹) ^ Fintype.card K := by
    have hset : {fOut : K × Tag → Tag | ∃ k : K, fOut (k, fIn (k, m0)) = t} =
        (fun fOut i => fOut (inEmb fIn i)) ⁻¹' {v | ∃ i, v i ∈ ({t} : Set Tag)} := by
      ext fOut
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, inEmb]
      exact ⟨fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, by
          change fOut ((Fintype.equivFin K).symm (Fintype.equivFin K k),
            fIn ((Fintype.equivFin K).symm (Fintype.equivFin K k), m0)) = t
          simpa using hk⟩,
        fun ⟨i, hi⟩ => ⟨(Fintype.equivFin K).symm i, hi⟩⟩
    have hp := Probability.PMF.toOuterMeasure_iid_exists
      (PMF.uniformOfFintype Tag) ({t} : Set Tag) (Fintype.card K)
    rw [Probability.PMF.iid_uniformOfFintype,
      ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (inEmb fIn),
      PMF.toOuterMeasure_map_apply, ← hset, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply] at hp
    rw [PMF.bind_apply, ← hp, PMF.toOuterMeasure_apply]
    exact tsum_congr fun fOut => by
      by_cases h : ∃ k : K, fOut (k, fIn (k, m0)) = t <;> simp [h]
  rw [show ∑ H : Unit × Bool × K × (Tag ⊕ M) → Tag,
        (uniformOracle (Unit × Bool × K × (Tag ⊕ M)) Tag H).toReal *
          (if ∃ k : K, saltedHmacEval H () k m0 = t then (1 : ℝ) else 0) =
        (((uniformOracle (Unit × Bool × K × (Tag ⊕ M)) Tag).bind
          fun H => PMF.pure (decide (∃ k : K, saltedHmacEval H () k m0 = t))) true).toReal by
      rw [Probability.PMF.bind_apply_toReal]
      exact Finset.sum_congr rfl fun H _ => by
        by_cases h : ∃ k : K, saltedHmacEval H () k m0 = t <;> simp [h],
    bind_uniform_hmac_hit_eq, PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_div]
  have hle : (Fintype.card Tag : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := Tag))
  ennreal_to_real

private theorem expected_hmac_table_hits_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] (m0 m1 : M) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      ∑ H : Unit × Bool × K × (Tag ⊕ M) → Tag,
        (uniformOracle (Unit × Bool × K × (Tag ⊕ M)) Tag H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if saltedHmacEval H () k m1 = hmacTable m0 m1 H (saltedHmacEval H () k m0)
            then (1 : ℝ) else 0) := by
  classical
  have hexp : (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      ∑ H : Unit × Bool × K × (Tag ⊕ M) → Tag,
        (uniformOracle (Unit × Bool × K × (Tag ⊕ M)) Tag H).toReal *
          ((Finset.univ.image fun k : K => saltedHmacEval H () k m0).card : ℝ) := by
    simp_rw [show ∀ H : Unit × Bool × K × (Tag ⊕ M) → Tag,
      ((Finset.univ.image fun k : K => saltedHmacEval H () k m0).card : ℝ) =
        ∑ t : Tag, if ∃ k : K, saltedHmacEval H () k m0 = t then (1 : ℝ) else 0
      from fun _ => by simp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [prob_hit_hmac_tag_eq m0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ((Fintype.card Tag : ℝ) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K)) by ring, hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => saltedHmacEval H () k m0)
        (fun k _ => saltedHmacEval H () k m1) (fun _ => Classical.choice ‹Nonempty Tag›))
      (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedHmacPrf_rand_eq
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (Game.succProbability
      (saltedHmacRandGame (Salt := Unit) 2 (unsaltedHmacPrfAdversary (K := K) m0 m1 hS)) : ℝ) =
      1 / (Fintype.card Tag : ℝ) := by
  set A := unsaltedHmacPrfAdversary (K := K) m0 m1 hS
  have hrun (H : Unit × Bool × K × (Tag ⊕ M) → Tag) :
      ProbComp.eval ((saltedHmacRandExp 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true = (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    have hrf : (PMF.uniformOfFintype (M → Tag)).bind
        (fun rf => PMF.pure (decide (rf m1 = hmacTable m0 m1 H (rf m0)))) true =
        (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.bind_uniformOfFintype_pi_pair hne
        (fun x₀ x₁ => PMF.pure (decide (x₁ = hmacTable m0 m1 H x₀))), PMF.bind_apply]
      trans ∑' x₀ : Tag, (PMF.uniformOfFintype Tag) x₀ * (Fintype.card Tag : ℝ≥0∞)⁻¹
      · exact tsum_congr fun x₀ => congrArg (_ * ·) (by simpa only [eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (hmacTable m0 m1 H x₀))
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    convert hrf using 1
    simp only [saltedHmacRandExp, saltedHmacRandLoop, hmacLoop, A, unsaltedHmacPrfAdversary,
      run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, Fintype.sum_unique,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
  rw [Game.coe_succProbability, saltedHmacRandGame, airomGame, PMF.bind_apply]
  simp_rw [hrun]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- **Unsalted HMAC PRF Break.** Whenever `m0 != m1` and `|Tag -> Tag| <= 2 ^ S`, the zero-RO-query,
two-query `unsaltedHmacPrfAdversary` distinguishes unsalted HMAC from a random function with
advantage at least `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag|`. -/
public theorem advantage_unsaltedHmacPrfAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) - 1 / (Fintype.card Tag : ℝ) ≤
      (Game.advantage
        (saltedHmacRealGame (Salt := Unit) 2 (unsaltedHmacPrfAdversary (K := K) m0 m1 hS))
        (saltedHmacRandGame (Salt := Unit) 2 (unsaltedHmacPrfAdversary (K := K) m0 m1 hS)) :
        ℝ) := by
  set A := unsaltedHmacPrfAdversary (K := K) m0 m1 hS
  have hreal_ge : ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedHmacRealGame (Salt := Unit) 2 A) : ℝ) := by
    refine (expected_hmac_table_hits_ge m0 m1).trans_eq ?_
    rw [Game.coe_succProbability, saltedHmacRealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
    simp only [saltedHmacRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [saltedHmacRealLoop, hmacLoop, A, unsaltedHmacPrfAdversary, run_bind, run_query,
      run_pure, pure_bind]
    change (if saltedHmacEval H () k m1 = hmacTable m0 m1 H (saltedHmacEval H () k m0)
        then (1 : ℝ) else 0) =
      Pr[pure (decide (saltedHmacEval H () k m1 =
        Function.invFun (tableEmb hS) (tableEmb hS (hmacTable m0 m1 H))
          (saltedHmacEval H () k m0)))]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    by_cases h : saltedHmacEval H () k m1 = hmacTable m0 m1 H (saltedHmacEval H () k m0) <;>
      simp [h, ProbComp.eval_pure]
  have hrand_eq := unsaltedHmacPrf_rand_eq (K := K) hne hS
  rw [Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability (saltedHmacRealGame (Salt := Unit) 2 A) : ℝ) -
    (Game.succProbability (saltedHmacRandGame (Salt := Unit) 2 A) : ℝ))]

/-- **Unsalted HMAC EUF-CMA Break.** Whenever `m0 != m1` and `|Tag -> Tag| <= 2 ^ S`, the
zero-RO-query, one-signing-query `unsaltedHmacMacAdversary` forges with probability at least
`(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`. -/
public theorem succProbability_unsaltedHmacMacAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability
        (saltedHmacMacGame (Salt := Unit) 1 (unsaltedHmacMacAdversary (K := K) m0 m1 hS)) : ℝ) := by
  let A := unsaltedHmacMacAdversary (K := K) m0 m1 hS
  refine (expected_hmac_table_hits_ge m0 m1).trans_eq ?_
  rw [Game.coe_succProbability, saltedHmacMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
  unfold saltedHmacMacExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [saltedHmacMacLoop, unsaltedHmacMacAdversary, run_bind, run_query, run_pure,
    pure_bind]
  change (if saltedHmacEval H () k m1 = hmacTable m0 m1 H (saltedHmacEval H () k m0)
      then (1 : ℝ) else 0) =
    Pr[pure (decide (m1 ∉ [m0] ∧
      saltedHmacEval H () k m1 =
        Function.invFun (tableEmb hS) (tableEmb hS (hmacTable m0 m1 H))
          (saltedHmacEval H () k m0)))]
  rw [Function.leftInverse_invFun (tableEmb hS).injective]
  by_cases h : saltedHmacEval H () k m1 = hmacTable m0 m1 H (saltedHmacEval H () k m0) <;>
    simp [h, hne.symm, ProbComp.eval_pure]

end Attacks

/-! ### Concrete Separation Witness and Non-Vacuity Examples -/

private theorem one_sub_pow_le_two_fifths :
    ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ 2 / 5 := by
  have h1 : (1 - 1 / (32 : ℝ)) ≤ Real.exp (-(1 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  have h2 : ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ (Real.exp (-(1 / 32 : ℝ))) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) h1 32
  have h3 : (Real.exp (-(1 / 32 : ℝ))) ^ 32 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    norm_num
  have h4 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  exact (h2.trans_eq h3).trans ((inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith))

/-- **Salted vs. Unsalted HMAC Separation Witness.** On `K = Tag = BitString 5`, `M = Bool`,
`S = 160`, and `T = 0`: unsalted (`Salt = Unit`) HMAC is broken with PRF advantage `>= 1 / 2`
(`q = 2`) and EUF-CMA forgery probability `>= 1 / 2` (`q = 1`), whereas every `(160, 0)`-`AI-ROM`
adversary against salted HMAC with `Salt = BitString 32` achieves strictly below `1 / 4` in both. -/
public theorem salted_vs_unsalted_hmac_separation :
    (∃ (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedHmacPrfAdversary (K := BitString 5) false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedHmacRealGame (Salt := Unit) 2
          (unsaltedHmacPrfAdversary (K := BitString 5) false true hS))
        (saltedHmacRandGame (Salt := Unit) 2
          (unsaltedHmacPrfAdversary (K := BitString 5) false true hS)) : ℝ) ∧
      (unsaltedHmacMacAdversary (K := BitString 5) false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedHmacMacGame (Salt := Unit) 1
          (unsaltedHmacMacAdversary (K := BitString 5) false true hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 32 × Bool × BitString 5 × (BitString 5 ⊕ Bool)) (BitString 5)
        160 (BitString 32 × Option (State × BitString 5)) ((Bool × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHmacRealGame 2 A) (saltedHmacRandGame 2 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 32 × Bool × BitString 5 × (BitString 5 ⊕ Bool)) (BitString 5)
        160 (BitString 32 × Option (State × BitString 5)) ((Bool × State) ⊕ (Bool × BitString 5))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedHmacMacGame 1 A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by simp [BitString]
  have hcard : Fintype.card (BitString 5) = 32 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  refine ⟨⟨hS, isQueryBounded_unsaltedHmacPrfAdversary _ _ hS, ?_,
      isQueryBounded_unsaltedHmacMacAdversary _ _ hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedHmacPrfAdversary_ge (K := BitString 5) Bool.false_ne_true hS
    rw [hcard] at h
    linarith [one_sub_pow_le_two_fifths]
  · have h := succProbability_unsaltedHmacMacAdversary_ge (K := BitString 5) Bool.false_ne_true hS
    rw [hcard] at h
    linarith [one_sub_pow_le_two_fifths]
  · intro State A hA
    have h := airom_saltedHmacPRF_le (q := 2) (P := 32768) A hA (by norm_num)
      (slack := 5) (by norm_num)
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((160 : ℝ) + 5) * (4 : ℝ) / (32768 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    rw [show Nat.choose 2 2 = 1 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, hSalt, hcard, h2pow] at h
    linarith
  · intro State A hA
    have h := airom_saltedHmacMac_le_two (q := 1) (P := 1024) A hA
      (slack := 5) (by norm_num) (by norm_num)
    rw [show Nat.choose 2 2 = 1 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, hSalt, hcard, h2pow] at h
    linarith

private example :
    let O : BitFixingOracle (BitString 8 × Bool × BitString 8 × (BitString 8 ⊕ Bool))
        (BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B (c : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : BitString 8 × Bool × BitString 8 × (BitString 8 ⊕ Bool) =>
          BitString 8) ((Bool × Unit) ⊕ Bool) :=
      match c.2 with
      | none => pure (Sum.inl (false, ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedHmacRealExp 2) B)
      (bfromGame O (saltedHmacRandExp 2) B) : ℝ) ≤ 4 / 65536 + 1 / 256 := by
  intro O B
  refine (bfrom_saltedHmacPRF_le (T := 0) O B fun c => by
    dsimp only [B]
    cases c.2 <;> exact .pure _ 0).trans_eq ?_
  simp [BitString]
  norm_num

private example :
    let O : BitFixingOracle (BitString 8 × Bool × BitString 8 × (BitString 8 ⊕ Bool))
        (BitString 8) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B (c : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : BitString 8 × Bool × BitString 8 × (BitString 8 ⊕ Bool) =>
          BitString 8) ((Bool × Unit) ⊕ (Bool × BitString 8)) :=
      match c.2 with
      | none => pure (Sum.inr (false, fun _ => false))
      | some _ => pure (Sum.inr (false, fun _ => false))
    (Game.succProbability (bfromGame O (saltedHmacMacExp 0) B) : ℝ) ≤ 1 / 256 := by
  intro O B
  refine (bfrom_saltedHmacMac_le (T := 0) O B fun c => by
    dsimp only [B]
    cases c.2 <;> exact .pure _ 0).trans_eq ?_
  simp [BitString]

private theorem negligible_bitString_two_pow :
    Negligible (fun n => ((2 ^ n : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (((2 ^ n : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0)) : ℝ) ≤
      ((1 : ℕ) : ℝ) / (2 : ℝ) ^ n := .of_forall fun n => by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_one]
    exact le_of_eq (by field_simp)
  have hp : PolynomiallyBounded (fun _ : ℕ => 1) := .const 1
  negligible eventually hle

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (BitString n × Bool × BitString n × (BitString n ⊕ Bool))
      (BitString n) (2 ^ n) (BitString n × Option (State n × BitString n))
      ((Bool × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage (saltedHmacRealGame n (A n))
      (saltedHmacRandGame n (A n))) :=
  negligible_airom_saltedHmacPRF .id .id negligible_bitString_two_pow
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (BitString n × Bool × BitString n × (BitString n ⊕ Bool))
      (BitString n) (2 ^ n) (BitString n × Option (State n × BitString n))
      ((Bool × State n) ⊕ (Bool × BitString n)))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedHmacMacGame n (A n))) :=
  negligible_airom_saltedHmacMac .id .id negligible_bitString_two_pow
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

end Cslib.Crypto.AIROM.SaltedHMAC
