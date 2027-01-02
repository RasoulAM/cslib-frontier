/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Probability.HashFamily
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.HashFamily.MultiplyShift
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Separation for Salted Carter-Wegman-Shoup MAC

This module gives zero-RO-query table-lookup preprocessing adversaries breaking unsalted
(`Salt = Unit`) Carter-Wegman-Shoup MAC in both the PRF game (`q = 2, T = 0`) and the EUF-CMA game
(`q = 1, T = 0`) whenever `|Tag -> Tag| <= 2 ^ S`, proves a concrete numerical separation witness
using the `1 / 37`-AXU (`IsDeltaUniversalHash`) polynomial hash family `k * coeffPolyHash k x` over
`ZMod 37` (weakened to `IsUniversalHash`, which is all the security proofs require, via
`IsDeltaUniversalHash.isUniversalHash`) on `K = Tag = BitString 5`, `S = 160`, `T = 0` (`>= 1 / 2`
unsalted vs `< 1 / 4` salted with `Salt = BitString 32`), and records closed non-vacuity examples
including `T = 1` (`RHS < 1`), `S = 0` pure-ROM examples, and asymptotic `Negligible` examples
using `multiplyShift`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedCWMAC.unsaltedCwmacPrfAdversary`: zero-RO-query, two-query PRF
  preprocessing adversary against unsalted Carter-Wegman-Shoup MAC.
* `Cslib.Crypto.AIROM.SaltedCWMAC.unsaltedCwmacMacAdversary`: zero-RO-query, one-signing-query
  EUF-CMA preprocessing adversary against unsalted Carter-Wegman-Shoup MAC.
* `Cslib.Crypto.AIROM.SaltedCWMAC.cwmacAxuHash`: concrete `1 / 37`-AXU hash family
  `k * coeffPolyHash k x` over `ZMod 37`.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_unsaltedCwmacPrfAdversary`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_unsaltedCwmacMacAdversary`: zero-RO-query bounds.
* `Cslib.Crypto.AIROM.SaltedCWMAC.advantage_unsaltedCwmacPrfAdversary_ge`: unsalted PRF advantage
  lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag|`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.succProbability_unsaltedCwmacMacAdversary_ge`: unsalted EUF-CMA
  forgery probability lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.isDeltaUniversalHash_cwmacAxuHash`: `cwmacAxuHash` is
  `1 / 37`-almost-Delta-universal (`1 / 37`-AXU).
* `Cslib.Crypto.AIROM.SaltedCWMAC.salted_vs_unsalted_cwmac_separation`: concrete separation
  witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted for both PRF and EUF-CMA).
-/

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Table-Lookup Adversaries -/

section Attacks

variable {K KH M Digest Tag : Type}

private noncomputable def cwmacTable [Nonempty Tag] (h : KH → M → Digest) (m0 m1 : M)
    (H : CwmacDomain Unit K Digest → CwmacRange KH Tag) : Tag → Tag :=
  open scoped Classical in
  Function.extend (fun k : K => saltedCwmacEval h H () k m0)
    (fun k => saltedCwmacEval h H () k m1) fun _ => Classical.choice ‹Nonempty Tag›

/-- Zero-RO-query, two-query preprocessing PRF distinguisher against unsalted (`Salt = Unit`)
Carter-Wegman-Shoup MAC: queries `m0` and `m1` and checks the precomputed tag table. -/
public noncomputable def unsaltedCwmacPrfAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    AIROMAdversary (CwmacDomain Unit K Digest) (CwmacRange KH Tag) S
      (Unit × Option (Option Tag × Tag)) ((M × Option Tag) ⊕ Bool) where
  preprocess H := tableEmb hS (cwmacTable h m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, none))
    | some (none, t0) => pure (Sum.inl (m1, some t0))
    | some (some t0, t1) =>
      pure (Sum.inr (decide (t1 = Function.invFun (tableEmb hS) σ t0)))

/-- Zero-RO-query, one-signing-query preprocessing EUF-CMA adversary against unsalted
(`Salt = Unit`) Carter-Wegman-Shoup MAC: requests a tag on `m0` and forges `m1` from the table. -/
public noncomputable def unsaltedCwmacMacAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    AIROMAdversary (CwmacDomain Unit K Digest) (CwmacRange KH Tag) S
      (Unit × Option (Unit × Tag)) ((M × Unit) ⊕ (M × Tag)) where
  preprocess H := tableEmb hS (cwmacTable h m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, ()))
    | some (_, t0) => pure (Sum.inr (m1, Function.invFun (tableEmb hS) σ t0))

/-- `unsaltedCwmacPrfAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCwmacPrfAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedCwmacPrfAdversary (K := K) h m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedCwmacPrfAdversary]
    match c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some (none, _) => exact OracleComp.IsCostBounded.pure _ 0
    | some (some _, _) => exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedCwmacMacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCwmacMacAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (m0 m1 : M) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedCwmacMacAdversary (K := K) h m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedCwmacMacAdversary]
    match c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some _ => exact OracleComp.IsCostBounded.pure _ 0

/-! ### Expected Hit Count of `k |-> MAC_h^H((), k, m0)` -/

private def cwmacUnitEquiv (K KH Digest Tag : Type) :
    (((K → KH) × (K → Tag) × (K × Digest → KH)) × (K × Digest → Tag)) ≃
      (CwmacDomain Unit K Digest → CwmacRange KH Tag) where
  toFun
    | ⟨⟨fIn, gIn, gOut⟩, fOut⟩, ((), Sum.inl k) => (fIn k, gIn k)
    | ⟨⟨_, _, gOut⟩, fOut⟩, ((), Sum.inr (k, d)) => (gOut (k, d), fOut (k, d))
  invFun H :=
    (((fun k => (H ((), Sum.inl k)).1), (fun k => (H ((), Sum.inl k)).2),
      (fun p => (H ((), Sum.inr p)).1)), fun p => (H ((), Sum.inr p)).2)
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  right_inv H := funext fun x => by
    rcases x with ⟨⟨⟩, k | ⟨k, d⟩⟩
    · rfl
    · rfl

private theorem expected_cwmac_table_hits_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype Digest] [DecidableEq Digest] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (m0 m1 : M) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      ∑ H : CwmacDomain Unit K Digest → CwmacRange KH Tag,
        (uniformOracle (CwmacDomain Unit K Digest) (CwmacRange KH Tag) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if saltedCwmacEval h H () k m1 = cwmacTable h m0 m1 H (saltedCwmacEval h H () k m0)
            then (1 : ℝ) else 0) := by
  classical
  have hexp : (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      ∑ H : CwmacDomain Unit K Digest → CwmacRange KH Tag,
        (uniformOracle (CwmacDomain Unit K Digest) (CwmacRange KH Tag) H).toReal *
          ((Finset.univ.image fun k : K => saltedCwmacEval h H () k m0).card : ℝ) :=
    (AdaptivePRF.expected_image_card_of_equiv_prod (cwmacUnitEquiv K KH Digest Tag)
      (fun H k => saltedCwmacEval h H () k m0) (fun fRest k => h (fRest.1 k) m0)
      fun _ _ _ => rfl).symm
  rw [show ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ((Fintype.card Tag : ℝ) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K)) by ring, hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => saltedCwmacEval h H () k m0)
        (fun k _ => saltedCwmacEval h H () k m1) (fun _ => Classical.choice ‹Nonempty Tag›))
      (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedCwmacPrf_rand_eq
    [Fintype K] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype Digest] [DecidableEq Digest] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) {m0 m1 : M} (hne : m0 ≠ m1)
    {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (Game.succProbability
      (saltedCwmacRandGame (Salt := Unit) 2 (unsaltedCwmacPrfAdversary (K := K) h m0 m1 hS)) : ℝ) =
      1 / (Fintype.card Tag : ℝ) := by
  set A := unsaltedCwmacPrfAdversary (K := K) h m0 m1 hS
  have hrun (H : CwmacDomain Unit K Digest → CwmacRange KH Tag) :
      ProbComp.eval ((saltedCwmacRandExp 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true = (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    have hrf : (PMF.uniformOfFintype (M → Tag)).bind
        (fun rf => PMF.pure (decide (rf m1 = cwmacTable h m0 m1 H (rf m0)))) true =
        (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.bind_uniformOfFintype_pi_pair hne
        (fun x₀ x₁ => PMF.pure (decide (x₁ = cwmacTable h m0 m1 H x₀))), PMF.bind_apply]
      trans ∑' x₀ : Tag, (PMF.uniformOfFintype Tag) x₀ * (Fintype.card Tag : ℝ≥0∞)⁻¹
      · exact tsum_congr fun x₀ => congrArg (_ * ·) (by simpa only [eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (cwmacTable h m0 m1 H x₀))
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    convert hrf using 1
    simp only [saltedCwmacRandExp, AdaptivePRF.saltedPrfRandExperiment, AdaptivePRF.saltedPrfLoop,
      A, unsaltedCwmacPrfAdversary, run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, Fintype.sum_unique,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
  rw [Game.coe_succProbability, saltedCwmacRandGame, airomGame, PMF.bind_apply]
  simp_rw [hrun]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- **Unsalted Carter-Wegman-Shoup MAC PRF Break.** Whenever `m0 != m1` and `|Tag -> Tag| <= 2 ^ S`,
the zero-RO-query, two-query `unsaltedCwmacPrfAdversary` distinguishes unsalted MAC from a random
function with advantage at least `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag|`. -/
public theorem advantage_unsaltedCwmacPrfAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype Digest] [DecidableEq Digest] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) {m0 m1 : M} (hne : m0 ≠ m1)
    {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) - 1 / (Fintype.card Tag : ℝ) ≤
      (Game.advantage
        (saltedCwmacRealGame (Salt := Unit) h 2 (unsaltedCwmacPrfAdversary (K := K) h m0 m1 hS))
        (saltedCwmacRandGame (Salt := Unit) 2 (unsaltedCwmacPrfAdversary (K := K) h m0 m1 hS)) :
        ℝ) := by
  set A := unsaltedCwmacPrfAdversary (K := K) h m0 m1 hS
  have hreal_ge : ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedCwmacRealGame (Salt := Unit) h 2 A) : ℝ) := by
    refine (expected_cwmac_table_hits_ge h m0 m1).trans_eq ?_
    rw [Game.coe_succProbability, saltedCwmacRealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
    simp only [saltedCwmacRealExp, AdaptivePRF.saltedPrfRealExperiment, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [AdaptivePRF.saltedPrfLoop, cwmacQueryM, A, unsaltedCwmacPrfAdversary, run_bind,
      run_query, run_pure, pure_bind]
    change (if saltedCwmacEval h H () k m1 = cwmacTable h m0 m1 H (saltedCwmacEval h H () k m0)
        then (1 : ℝ) else 0) =
      Pr[pure (decide (saltedCwmacEval h H () k m1 =
        Function.invFun (tableEmb hS) (tableEmb hS (cwmacTable h m0 m1 H))
          (saltedCwmacEval h H () k m0)))]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    by_cases hx : saltedCwmacEval h H () k m1 =
        cwmacTable h m0 m1 H (saltedCwmacEval h H () k m0)
    · simp [hx, ProbComp.eval_pure]
    · simp [hx, ProbComp.eval_pure]
  have hrand_eq := unsaltedCwmacPrf_rand_eq (K := K) h hne hS
  rw [Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability (saltedCwmacRealGame (Salt := Unit) h 2 A) : ℝ) -
    (Game.succProbability (saltedCwmacRandGame (Salt := Unit) 2 A) : ℝ))]

/-- **Unsalted Carter-Wegman-Shoup MAC EUF-CMA Break.** Whenever `m0 != m1` and
`|Tag -> Tag| <= 2 ^ S`, the zero-RO-query, one-signing-query `unsaltedCwmacMacAdversary` forges
with probability at least `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`. -/
public theorem succProbability_unsaltedCwmacMacAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype Digest] [DecidableEq Digest] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) {m0 m1 : M} (hne : m0 ≠ m1)
    {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability
        (saltedCwmacMacGame (Salt := Unit) h 1 (unsaltedCwmacMacAdversary (K := K) h m0 m1 hS)) :
        ℝ) := by
  let A := unsaltedCwmacMacAdversary (K := K) h m0 m1 hS
  refine (expected_cwmac_table_hits_ge h m0 m1).trans_eq ?_
  rw [Game.coe_succProbability, saltedCwmacMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
  unfold saltedCwmacMacExp AdaptivePRF.saltedMacExperiment
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [AdaptivePRF.saltedMacLoop, cwmacQueryM, unsaltedCwmacMacAdversary, run_bind, run_query,
    run_pure, pure_bind]
  change (if saltedCwmacEval h H () k m1 = cwmacTable h m0 m1 H (saltedCwmacEval h H () k m0)
      then (1 : ℝ) else 0) =
    Pr[pure (decide (m1 ∉ [m0] ∧
      saltedCwmacEval h H () k m1 =
        Function.invFun (tableEmb hS) (tableEmb hS (cwmacTable h m0 m1 H))
          (saltedCwmacEval h H () k m0)))]
  rw [Function.leftInverse_invFun (tableEmb hS).injective]
  by_cases hx : saltedCwmacEval h H () k m1 =
      cwmacTable h m0 m1 H (saltedCwmacEval h H () k m0)
  · simp [hx, hne.symm, ProbComp.eval_pure]
  · simp [hx, hne.symm, ProbComp.eval_pure]

end Attacks

/-! ### Concrete `1 / 37`-AXU Hash Family Witness and Separation -/

/-- Concrete `1 / 37`-AXU (`1 / 37`-Delta-universal) hash family `k * coeffPolyHash k x` over
`ZMod 37`, reusing `Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash`. Passed to the
general security bounds (which require only almost-universality, `IsUniversalHash`) via
`IsDeltaUniversalHash.isUniversalHash`. -/
public def cwmacAxuHash (k : ZMod 37) (x : Fin 1 → ZMod 37) : ZMod 37 :=
  k * @Cslib.Probability.coeffPolyHash (ZMod 37) (@ZMod.instField 37 ⟨by decide⟩) k 1 x

/-- `cwmacAxuHash` is `1 / 37`-almost-Delta-universal (`1 / 37`-AXU). -/
public theorem isDeltaUniversalHash_cwmacAxuHash :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 37)) cwmacAxuHash
      (1 / 37 : ℝ≥0) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h := Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash (F := ZMod 37) 1
  intro x y hxy d
  have hxy' := h x y hxy d
  rw [ZMod.card, Nat.cast_one, Nat.cast_ofNat] at hxy'
  have heq : (1 : ℝ≥0∞) / 37 = ((1 / 37 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (37 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [heq] at hxy'
  have hfun : (fun k (z : Fin 1 → ZMod 37) => k * Cslib.Probability.coeffPolyHash k z) =
      cwmacAxuHash := by
    funext k z
    rw [cwmacAxuHash]
  rwa [hfun] at hxy'

/-- **Salted vs. Unsalted Carter-Wegman-Shoup MAC Separation Witness.** Instantiated with the
`1 / 37`-AXU witness `cwmacAxuHash` over `ZMod 37` (weakened to `1 / 37`-almost-universal via
`IsDeltaUniversalHash.isUniversalHash`), `K = Tag = BitString 5`, `S = 160`, and `T = 0`: unsalted
(`Salt = Unit`) MAC is broken with PRF advantage `>= 1 / 2` (`q = 2`) and EUF-CMA forgery
probability `>= 1 / 2` (`q = 1`), whereas every `(160, 0)`-`AI-ROM` adversary against salted MAC
with `Salt = BitString 32` achieves strictly below `1 / 4` in both. -/
public theorem salted_vs_unsalted_cwmac_separation :
    let m0 : Fin 1 → ZMod 37 := fun _ => 0
    let m1 : Fin 1 → ZMod 37 := fun _ => 1
    (∃ (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedCwmacPrfAdversary (K := BitString 5) cwmacAxuHash m0 m1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedCwmacRealGame (Salt := Unit) cwmacAxuHash 2
          (unsaltedCwmacPrfAdversary (K := BitString 5) cwmacAxuHash m0 m1 hS))
        (saltedCwmacRandGame (Salt := Unit) 2
          (unsaltedCwmacPrfAdversary (K := BitString 5) cwmacAxuHash m0 m1 hS)) : ℝ) ∧
      (unsaltedCwmacMacAdversary (K := BitString 5) cwmacAxuHash m0 m1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedCwmacMacGame (Salt := Unit) cwmacAxuHash 1
          (unsaltedCwmacMacAdversary (K := BitString 5) cwmacAxuHash m0 m1 hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (CwmacDomain (BitString 32) (BitString 5) (ZMod 37))
        (CwmacRange (ZMod 37) (BitString 5)) 160
        (BitString 32 × Option (State × BitString 5)) (((Fin 1 → ZMod 37) × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCwmacRealGame cwmacAxuHash 2 A)
        (saltedCwmacRandGame 2 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (CwmacDomain (BitString 32) (BitString 5) (ZMod 37))
        (CwmacRange (ZMod 37) (BitString 5)) 160
        (BitString 32 × Option (State × BitString 5))
        (((Fin 1 → ZMod 37) × State) ⊕ ((Fin 1 → ZMod 37) × BitString 5))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedCwmacMacGame cwmacAxuHash 1 A) : ℝ) < 1 / 4) := by
  intro m0 m1
  have hne : m0 ≠ m1 := fun heq => by
    have h01 : (0 : ZMod 37) = 1 := congrFun heq 0
    exact (by decide : (0 : ZMod 37) ≠ 1) h01
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by simp [BitString]
  have hcard : Fintype.card (BitString 5) = 32 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hpow32 : ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ 2 / 5 := by
    simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_two_fifths (n := 32) (by norm_num)
  have hh := isDeltaUniversalHash_cwmacAxuHash.isUniversalHash
  refine ⟨⟨hS, isQueryBounded_unsaltedCwmacPrfAdversary _ _ _ hS, ?_,
      isQueryBounded_unsaltedCwmacMacAdversary _ _ _ hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedCwmacPrfAdversary_ge (K := BitString 5) cwmacAxuHash hne hS
    rw [hcard] at h
    linarith
  · have h := succProbability_unsaltedCwmacMacAdversary_ge (K := BitString 5) cwmacAxuHash hne hS
    rw [hcard] at h
    linarith
  · intro State A hA
    have h := airom_saltedCwmacPRF_le (q := 2) (P := 32768) cwmacAxuHash hh A hA (by norm_num)
      (slack := 5) (by norm_num)
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((160 : ℝ) + 5) * (4 : ℝ) / (32768 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show Nat.choose 2 2 = 1 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, hSalt, hcard, h2pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
    linarith
  · intro State A hA
    have h := airom_saltedCwmacMac_le_two (q := 1) (P := 1024) cwmacAxuHash hh A hA
      (slack := 5) (by norm_num)
    rw [show Nat.choose 2 2 = 1 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, hSalt, hcard, h2pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
    linarith

/-! ### Closed Non-Vacuity Examples (Including `T = 1` and `S = 0` Pure-ROM) -/

private example {State : Type}
    (O : BitFixingOracle (CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
      (CwmacRange (ZMod 37) (BitString 10)) 1024)
    (B : BitString 10 × Option (State × BitString 10) →
      ProbOracleComp (fun _ : CwmacDomain (BitString 10) (BitString 10) (ZMod 37) =>
        CwmacRange (ZMod 37) (BitString 10)) (((Fin 1 → ZMod 37) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded 1) :
    (Game.advantage (bfromGame O (saltedCwmacRealExp cwmacAxuHash 1) B)
      (bfromGame O (saltedCwmacRandExp 1) B) : ℝ) < 1 := by
  have hb := bfrom_saltedCwmacPRF_le (q := 1) cwmacAxuHash
    isDeltaUniversalHash_cwmacAxuHash.isUniversalHash O B hB
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  rw [show Nat.choose 1 2 = 0 by decide] at hb
  simp only [h10, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at hb
  linarith

private example {State : Type}
    (O : BitFixingOracle (CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
      (CwmacRange (ZMod 37) (BitString 10)) 1024)
    (B : BitString 10 × Option (State × BitString 10) →
      ProbOracleComp (fun _ : CwmacDomain (BitString 10) (BitString 10) (ZMod 37) =>
        CwmacRange (ZMod 37) (BitString 10))
        (((Fin 1 → ZMod 37) × State) ⊕ ((Fin 1 → ZMod 37) × BitString 10)))
    (hB : ∀ c, (B c).IsQueryBounded 1) :
    (Game.succProbability (bfromGame O (saltedCwmacMacExp cwmacAxuHash 1) B) : ℝ) < 1 := by
  have hb := bfrom_saltedCwmacMac_le (q := 1) cwmacAxuHash
    isDeltaUniversalHash_cwmacAxuHash.isUniversalHash O B hB
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  rw [show Nat.choose 2 2 = 1 by decide] at hb
  simp only [h10, Nat.cast_ofNat, Nat.cast_one, one_mul,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hb
  linarith

private example {State : Type}
    (A : AIROMAdversary (CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
      (CwmacRange (ZMod 37) (BitString 10)) 1
      (BitString 10 × Option (State × BitString 10)) (((Fin 1 → ZMod 37) × State) ⊕ Bool))
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (saltedCwmacRealGame cwmacAxuHash 1 A)
      (saltedCwmacRandGame 1 A) : ℝ) < 1 := by
  have hb := airom_saltedCwmacPRF_le (q := 1) (P := 1024) cwmacAxuHash
    isDeltaUniversalHash_cwmacAxuHash.isUniversalHash A hA (by norm_num) (slack := 4) (by norm_num)
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((1 : ℝ) + 4) * (4 : ℝ) / (1024 : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [show Nat.choose 1 2 = 0 by decide] at hb
  simp only [h10, h2pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one] at hb
  linarith

private example {State : Type}
    (A : AIROMAdversary (CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
      (CwmacRange (ZMod 37) (BitString 10)) 1
      (BitString 10 × Option (State × BitString 10))
      (((Fin 1 → ZMod 37) × State) ⊕ ((Fin 1 → ZMod 37) × BitString 10)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedCwmacMacGame cwmacAxuHash 1 A) : ℝ) < 1 := by
  have hb := airom_saltedCwmacMac_le_two (q := 1) (P := 1024) cwmacAxuHash
    isDeltaUniversalHash_cwmacAxuHash.isUniversalHash A hA (slack := 4) (by norm_num)
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [show Nat.choose 2 2 = 1 by decide] at hb
  simp only [h10, h2pow, Nat.cast_ofNat, Nat.cast_one, one_mul,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hb
  linarith

private example {State : Type}
    (A : AIROMAdversary (CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
      (CwmacRange (ZMod 37) (BitString 10)) 0
      (BitString 10 × Option (State × BitString 10)) (((Fin 1 → ZMod 37) × State) ⊕ Bool))
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (saltedCwmacRealGame cwmacAxuHash 1 A)
      (saltedCwmacRandGame 1 A) : ℝ) < 1 := by
  have hb := airom_saltedCwmacPRF_le_pure (q := 1) cwmacAxuHash
    isDeltaUniversalHash_cwmacAxuHash.isUniversalHash A hA
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  rw [show Nat.choose 1 2 = 0 by decide] at hb
  simp only [h10, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at hb
  linarith

private example {State : Type}
    (A : AIROMAdversary (CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
      (CwmacRange (ZMod 37) (BitString 10)) 0
      (BitString 10 × Option (State × BitString 10))
      (((Fin 1 → ZMod 37) × State) ⊕ ((Fin 1 → ZMod 37) × BitString 10)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedCwmacMacGame cwmacAxuHash 1 A) : ℝ) < 1 := by
  have hb := airom_saltedCwmacMac_le_pure (q := 1) cwmacAxuHash
    isDeltaUniversalHash_cwmacAxuHash.isUniversalHash A hA
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  rw [show Nat.choose 2 2 = 1 by decide] at hb
  simp only [h10, Nat.cast_ofNat, Nat.cast_one, one_mul,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hb
  linarith

private def cwmacMulShift (n : ℕ) (b : Fin (2 ^ n)) (x : Fin (2 ^ (n + 1))) : Fin (2 ^ (n + 1)) :=
  ⟨Cslib.Probability.multiplyShift (n + 1) (n + 1) b x,
    Cslib.Probability.multiplyShift_lt le_rfl b x⟩

private theorem isUniversalHash_cwmacMulShift (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin (2 ^ n))) (cwmacMulShift n)
      ((((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  have h := Cslib.Probability.isUniversalHash_multiplyShift (w := n + 1) (M := n + 1)
    (Nat.succ_pos n) le_rfl
  intro x y hxy
  have hset : {b : Fin (2 ^ n) | cwmacMulShift n b x = cwmacMulShift n b y} =
      {b : Fin (2 ^ n) |
        Cslib.Probability.multiplyShift (n + 1) (n + 1) b x =
        Cslib.Probability.multiplyShift (n + 1) (n + 1) b y} :=
    Set.ext fun _ => by simp [cwmacMulShift, Fin.ext_iff]
  have hbound : ((2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) = (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [pow_succ', ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl (ENNReal.natCast_ne_top 2)), mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero (ENNReal.ofNat_ne_top), mul_one,
      ENNReal.coe_inv (by positivity : (2 ^ n : ℝ≥0) ≠ 0), ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hset]
  exact (h x y hxy).trans_eq hbound

private theorem negligible_inv_card_bitString :
    Negligible (fun n => (Fintype.card (BitString n) : ℝ≥0)⁻¹) := by
  have heq : (fun n => (Fintype.card (BitString n) : ℝ≥0)⁻¹) = fun n => (2 ^ n : ℝ≥0)⁻¹ :=
    funext fun n => by simp [BitString]
  rw [heq]
  negligible

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary
      (CwmacDomain (BitString n) (BitString n) (Fin (2 ^ (n + 1))))
      (CwmacRange (Fin (2 ^ n)) (BitString n)) (2 ^ n)
      (BitString n × Option (State n × BitString n)) ((Fin (2 ^ (n + 1)) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage (saltedCwmacRealGame (cwmacMulShift n) n (A n))
      (saltedCwmacRandGame n (A n))) :=
  negligible_airom_saltedCwmacPRF (ε := fun n => (2 ^ n : ℝ≥0)⁻¹) cwmacMulShift .id .id
    negligible_bitString_two_pow negligible_inv_card_bitString
    (.of_forall isUniversalHash_cwmacMulShift) (by negligible) A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary
      (CwmacDomain (BitString n) (BitString n) (Fin (2 ^ (n + 1))))
      (CwmacRange (Fin (2 ^ n)) (BitString n)) (2 ^ n)
      (BitString n × Option (State n × BitString n))
      ((Fin (2 ^ (n + 1)) × State n) ⊕ (Fin (2 ^ (n + 1)) × BitString n)))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedCwmacMacGame (cwmacMulShift n) n (A n))) :=
  negligible_airom_saltedCwmacMac (ε := fun n => (2 ^ n : ℝ≥0)⁻¹) cwmacMulShift .id .id
    negligible_bitString_two_pow negligible_inv_card_bitString negligible_inv_card_bitString
    (.of_forall isUniversalHash_cwmacMulShift) (by negligible) A (.of_forall hA)

end Cslib.Crypto.AIROM.SaltedCWMAC
