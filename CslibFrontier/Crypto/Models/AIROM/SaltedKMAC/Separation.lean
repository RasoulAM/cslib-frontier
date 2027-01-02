/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Separation for Keyed Sponge / KMAC

This module gives zero-RO-query table-lookup preprocessing adversaries breaking unsalted
(`Salt = Unit`) keyed sponge / KMAC on `L ≥ 1` in both the PRF game (`q = 2, T = 0`) and the
EUF-CMA game (`q = 1, T = 0`) whenever `|Tag → Tag| ≤ 2 ^ S`, proves a concrete numerical separation
witness on `K = Ch = Tag = BitString 6`, `Block = Unit`, `L = 1`, `S = 384`, `T = 0` (`≥ 1 / 2`
unsalted vs `< 1 / 4` salted with `Salt = BitString 32`), and records closed non-vacuity and
boundary examples (including `T ≥ 1` strictly below `1`, `L = 0`, `q = 0`, `P = 0`, and `S = 0`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKMAC.emptyMsg`: the empty `0`-block message in `KmacMsg Block L`.
* `Cslib.Crypto.AIROM.SaltedKMAC.oneBlockMsg`: a `1`-block message in `KmacMsg Block L` for `L ≥ 1`.
* `Cslib.Crypto.AIROM.SaltedKMAC.unsaltedKmacPrfAdversary`: zero-RO-query, two-query PRF
  preprocessing adversary against unsalted KMAC.
* `Cslib.Crypto.AIROM.SaltedKMAC.unsaltedKmacMacAdversary`: zero-RO-query, one-signing-query
  EUF-CMA preprocessing adversary against unsalted KMAC.

## Main results

* `Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_unsaltedKmacPrfAdversary`,
  `Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_unsaltedKmacMacAdversary`: zero-RO-query bounds.
* `Cslib.Crypto.AIROM.SaltedKMAC.advantage_unsaltedKmacPrfAdversary_ge`: unsalted PRF advantage
  lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag|`.
* `Cslib.Crypto.AIROM.SaltedKMAC.succProbability_unsaltedKmacMacAdversary_ge`: unsalted EUF-CMA
  forgery probability lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`.
* `Cslib.Crypto.AIROM.SaltedKMAC.salted_vs_unsalted_kmac_separation`: concrete separation witness
  (`≥ 1 / 2` unsalted vs `< 1 / 4` salted for both PRF and EUF-CMA).
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Table-Lookup Adversaries -/

section Attacks

variable {K Ch Block Tag : Type} {L : ℕ}

/-- The empty (`0`-block) message in `KmacMsg Block L`. -/
@[expose] public def emptyMsg : KmacMsg Block L :=
  ⟨⟨0, Nat.zero_lt_succ L⟩, Fin.elim0⟩

/-- A single-block message `[b]` in `KmacMsg Block L` when `1 ≤ L`. -/
@[expose] public def oneBlockMsg (hL : 1 ≤ L) (b : Block) : KmacMsg Block L :=
  ⟨⟨1, Nat.succ_lt_succ hL⟩, fun _ => b⟩

private theorem emptyMsg_ne_oneBlockMsg (hL : 1 ≤ L) (b : Block) :
    (emptyMsg : KmacMsg Block L) ≠ oneBlockMsg hL b := by
  intro h
  have := congrArg (fun m => m.1.val) h
  simp [emptyMsg, oneBlockMsg] at this

private noncomputable def kmacTable [Nonempty Tag] (m1 : KmacMsg Block L)
    (H : Unit × K × KmacInput Ch Block → Ch × Tag) : Tag → Tag :=
  open scoped Classical in
  Function.extend (fun k : K => kmacEval H () k []) (fun k => kmacEval H () k m1.blocks)
    fun _ => Classical.choice ‹Nonempty Tag›

/-- Zero-RO-query, two-query preprocessing PRF distinguisher against unsalted (`Salt = Unit`)
KMAC: queries `emptyMsg` and `m1` and checks whether the second tag matches the stored table. -/
public noncomputable def unsaltedKmacPrfAdversary [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m1 : KmacMsg Block L) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    AIROMAdversary (Unit × K × KmacInput Ch Block) (Ch × Tag) S
      (Unit × Option (Option Tag × Tag)) ((KmacMsg Block L × Option Tag) ⊕ Bool) where
  preprocess H := tableEmb hS (kmacTable m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (emptyMsg, none))
    | some (none, t0) => pure (Sum.inl (m1, some t0))
    | some (some t0, t1) =>
      pure (Sum.inr (decide (t1 = Function.invFun (tableEmb hS) σ t0)))

/-- Zero-RO-query, one-signing-query preprocessing EUF-CMA adversary against unsalted
(`Salt = Unit`) KMAC: requests a tag on `emptyMsg` and forges `m1` via the stored lookup table. -/
public noncomputable def unsaltedKmacMacAdversary [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m1 : KmacMsg Block L) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    AIROMAdversary (Unit × K × KmacInput Ch Block) (Ch × Tag) S
      (Unit × Option (Unit × Tag)) ((KmacMsg Block L × Unit) ⊕ (KmacMsg Block L × Tag)) where
  preprocess H := tableEmb hS (kmacTable m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (emptyMsg, ()))
    | some (_, t0) => pure (Sum.inr (m1, Function.invFun (tableEmb hS) σ t0))

/-- `unsaltedKmacPrfAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKmacPrfAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m1 : KmacMsg Block L) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedKmacPrfAdversary (K := K) (Ch := Ch) m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKmacPrfAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedKmacMacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKmacMacAdversary
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m1 : KmacMsg Block L) {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedKmacMacAdversary (K := K) (Ch := Ch) m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKmacMacAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Expected Hit Count of `k ↦ kmacEval H () k []` -/

section UnsaltedHits

private local instance {K Ch Block Tag : Type}
    [Fintype K] [DecidableEq K] [Fintype Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block] [Fintype Tag] :
    Fintype (Unit × K × KmacInput Ch Block → Ch × Tag) :=
  Pi.instFintype

private theorem expected_kmac_table_hits_ge
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (m1 : KmacMsg Block L) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      ∑ H : Unit × K × KmacInput Ch Block → Ch × Tag,
        (uniformOracle (Unit × K × KmacInput Ch Block) (Ch × Tag) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if kmacEval H () k m1.blocks = kmacTable m1 H (kmacEval H () k [])
            then (1 : ℝ) else 0) := by
  classical
  let eAll : (Unit × K × KmacInput Ch Block → Ch × Tag) ≃
      ((K → Ch) × (K × Ch → Tag)) ×
        ((K → Tag) × (K × Ch → Ch) × (K × (Ch × Block) → Ch × Tag)) :=
    { toFun := fun H =>
        ((fun k => (H ((), k, .inl (.inl ()))).1, fun p => (H ((), p.1, .inr p.2)).2),
         (fun k => (H ((), k, .inl (.inl ()))).2, fun p => (H ((), p.1, .inr p.2)).1,
          fun p => H ((), p.1, .inl (.inr p.2))))
      invFun := fun ⟨⟨fInit, fSq⟩, ⟨g1, g2, g3⟩⟩ => fun
        | (_, k, .inl (.inl ())) => (fInit k, g1 k)
        | (_, k, .inr s) => (g2 (k, s), fSq (k, s))
        | (_, k, .inl (.inr (s, b))) => g3 (k, s, b)
      left_inv := fun H => funext fun ⟨⟨⟩, _, q⟩ => by rcases q with (⟨⟩ | ⟨_, _⟩) | _ <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
  have hmap : (uniformOracle (Unit × K × KmacInput Ch Block) (Ch × Tag)).map
      (fun H => (fun k => (H ((), k, .inl (.inl ()))).1, fun p => (H ((), p.1, .inr p.2)).2)) =
      (uniformOracle K Ch).bind fun fInit =>
        (uniformOracle (K × Ch) Tag).map fun fSq => (fInit, fSq) := by
    change (uniformOracle (Unit × K × KmacInput Ch Block) (Ch × Tag)).map (Prod.fst ∘ eAll) = _
    rw [← PMF.map_comp, uniformOracle, Probability.PMF.uniformOfFintype_map_equiv,
      Probability.PMF.uniformOfFintype_prod_map_fst, ← Probability.PMF.uniformOfFintype_prod]
    rfl
  let imgCard : (K → Ch) × (K × Ch → Tag) → ℝ := fun ⟨fInit, fSq⟩ =>
    ((Finset.univ.image fun k : K => fSq (k, fInit k)).card : ℝ)
  have hexp : ∑ H : Unit × K × KmacInput Ch Block → Ch × Tag,
        (uniformOracle (Unit × K × KmacInput Ch Block) (Ch × Tag) H).toReal *
          ((Finset.univ.image fun k : K => kmacEval H () k []).card : ℝ) =
      (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) := by
    calc _ = ∑ p : (K → Ch) × (K × Ch → Tag),
              (((uniformOracle (Unit × K × KmacInput Ch Block) (Ch × Tag)).map
                (fun H => (fun k => (H ((), k, .inl (.inl ()))).1,
                  fun p => (H ((), p.1, .inr p.2)).2))) p).toReal * imgCard p := by
            simpa only [kmacEval, absorbList, List.foldl_nil, imgCard] using
              (Probability.PMF.sum_map_mul
                (uniformOracle (Unit × K × KmacInput Ch Block) (Ch × Tag))
                (fun H => (fun k => (H ((), k, .inl (.inl ()))).1,
                  fun p => (H ((), p.1, .inr p.2)).2)) imgCard).symm
      _ = ∑ fInit : K → Ch, (uniformOracle K Ch fInit).toReal *
            ∑ fSq : K × Ch → Tag, (uniformOracle (K × Ch) Tag fSq).toReal *
              ((Finset.univ.image fun k : K => fSq (k, fInit k)).card : ℝ) := by
            rw [hmap, Probability.PMF.sum_bind_mul]
            exact Finset.sum_congr rfl fun fInit _ => congrArg (_ * ·)
              (Probability.PMF.sum_map_mul (uniformOracle (K × Ch) Tag) (fInit, ·) imgCard)
      _ = ∑ fInit : K → Ch, (uniformOracle K Ch fInit).toReal *
            ((Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K)) :=
            Finset.sum_congr rfl fun fInit _ => congrArg (_ * ·) <|
              expected_image_card_uniformOracle
                ⟨fun k : K => (k, fInit k), fun _ _ h => (Prod.mk.inj h).1⟩
      _ = _ := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle K Ch), one_mul]
  rw [show ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ((Fintype.card Tag : ℝ) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K)) by ring, ← hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => kmacEval H () k [])
        (fun k _ => kmacEval H () k m1.blocks) (fun _ => Classical.choice ‹Nonempty Tag›))
      (by positivity)) ENNReal.toReal_nonneg

end UnsaltedHits

private theorem unsaltedKmacPrf_rand_eq
    [Fintype K] [DecidableEq K] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {m1 : KmacMsg Block L} (hne : emptyMsg ≠ m1) {S : ℕ}
    (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (Game.succProbability (saltedKmacRandGame (Salt := Unit) L 2
      (unsaltedKmacPrfAdversary (K := K) (Ch := Ch) m1 hS)) : ℝ) =
      1 / (Fintype.card Tag : ℝ) := by
  set A := unsaltedKmacPrfAdversary (K := K) (Ch := Ch) m1 hS
  have hrun (H : Unit × K × KmacInput Ch Block → Ch × Tag) :
      ProbComp.eval ((saltedKmacRandExp L 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true = (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    have hrf : (PMF.uniformOfFintype (KmacMsg Block L → Tag)).bind
        (fun rf => PMF.pure (decide (rf m1 = kmacTable m1 H (rf emptyMsg)))) true =
        (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
      rw [Probability.PMF.bind_uniformOfFintype_pi_pair hne
        (fun x₀ x₁ => PMF.pure (decide (x₁ = kmacTable m1 H x₀))), PMF.bind_apply]
      trans ∑' x₀ : Tag, (PMF.uniformOfFintype Tag) x₀ * (Fintype.card Tag : ℝ≥0∞)⁻¹
      · exact tsum_congr fun x₀ => congrArg (_ * ·) (by simpa only [eq_comm] using
          Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (kmacTable m1 H x₀))
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    convert hrf using 1
    simp only [saltedKmacRandExp, saltedKmacRandLoop, kmacLoop, A, unsaltedKmacPrfAdversary,
      run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, Fintype.sum_unique,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
  rw [Game.coe_succProbability, saltedKmacRandGame, airomGame, PMF.bind_apply]
  simp_rw [hrun]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- **Unsalted KMAC PRF Break.** Whenever `emptyMsg ≠ m1` and `|Tag → Tag| ≤ 2 ^ S`, the
zero-RO-query, two-query `unsaltedKmacPrfAdversary` distinguishes unsalted KMAC from a random
function with advantage at least `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag|`. -/
public theorem advantage_unsaltedKmacPrfAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {m1 : KmacMsg Block L} (hne : emptyMsg ≠ m1) {S : ℕ}
    (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) - 1 / (Fintype.card Tag : ℝ) ≤
      (Game.advantage
        (saltedKmacRealGame (Salt := Unit) L 2
          (unsaltedKmacPrfAdversary (K := K) (Ch := Ch) m1 hS))
        (saltedKmacRandGame (Salt := Unit) L 2
          (unsaltedKmacPrfAdversary (K := K) (Ch := Ch) m1 hS)) : ℝ) := by
  let _ : Fintype (Unit × K × KmacInput Ch Block → Ch × Tag) := Pi.instFintype
  set A := unsaltedKmacPrfAdversary (K := K) (Ch := Ch) m1 hS
  have hreal_ge : ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedKmacRealGame (Salt := Unit) L 2 A) : ℝ) := by
    refine (expected_kmac_table_hits_ge (K := K) (Ch := Ch) (Tag := Tag) m1).trans_eq ?_
    rw [Game.coe_succProbability, saltedKmacRealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
    simp only [saltedKmacRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, ← Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [saltedKmacRealLoop, kmacLoop, A, unsaltedKmacPrfAdversary, run_bind, run_kmacEvalM,
      run_pure, pure_bind]
    change (if kmacEval H () k m1.blocks = kmacTable m1 H (kmacEval H () k [])
        then (1 : ℝ) else 0) =
      Pr[pure (decide (kmacEval H () k m1.blocks =
        Function.invFun (tableEmb hS) (tableEmb hS (kmacTable m1 H)) (kmacEval H () k [])))]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    by_cases h : kmacEval H () k m1.blocks = kmacTable m1 H (kmacEval H () k []) <;>
      simp [h, ProbComp.eval_pure]
  have hrand_eq := unsaltedKmacPrf_rand_eq (K := K) (Ch := Ch) hne hS
  rw [Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability (saltedKmacRealGame (Salt := Unit) L 2 A) : ℝ) -
    (Game.succProbability (saltedKmacRandGame (Salt := Unit) L 2 A) : ℝ))]

/-- **Unsalted KMAC EUF-CMA Break.** Whenever `emptyMsg ≠ m1` and `|Tag → Tag| ≤ 2 ^ S`, the
zero-RO-query, one-signing-query `unsaltedKmacMacAdversary` forges with probability at least
`(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`. -/
public theorem succProbability_unsaltedKmacMacAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {m1 : KmacMsg Block L} (hne : emptyMsg ≠ m1) {S : ℕ}
    (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedKmacMacGame (Salt := Unit) L 1
        (unsaltedKmacMacAdversary (K := K) (Ch := Ch) m1 hS)) : ℝ) := by
  let _ : Fintype (Unit × K × KmacInput Ch Block → Ch × Tag) := Pi.instFintype
  let A := unsaltedKmacMacAdversary (K := K) (Ch := Ch) m1 hS
  refine (expected_kmac_table_hits_ge (K := K) (Ch := Ch) (Tag := Tag) m1).trans_eq ?_
  rw [Game.coe_succProbability, saltedKmacMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
  unfold saltedKmacMacExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [saltedKmacMacLoop, unsaltedKmacMacAdversary, run_bind, run_kmacEvalM, run_pure,
    pure_bind]
  change (if kmacEval H () k m1.blocks = kmacTable m1 H (kmacEval H () k [])
      then (1 : ℝ) else 0) =
    Pr[pure (decide (m1 ∉ [emptyMsg] ∧
      kmacEval H () k m1.blocks =
        Function.invFun (tableEmb hS) (tableEmb hS (kmacTable m1 H)) (kmacEval H () k [])))]
  rw [Function.leftInverse_invFun (tableEmb hS).injective]
  by_cases h : kmacEval H () k m1.blocks = kmacTable m1 H (kmacEval H () k []) <;>
    simp [h, hne.symm, ProbComp.eval_pure]

end Attacks

/-! ### Concrete Separation Witness and Non-Vacuity Examples -/

/-- **Salted vs. Unsalted KMAC Separation Witness.** On `K = Ch = Tag = BitString 6`,
`Block = Unit`, `L = 1`, `S = 384`, and `T = 0`: unsalted (`Salt = Unit`) KMAC is broken with
PRF advantage `≥ 1 / 2` (`q = 2`) and EUF-CMA forgery probability `≥ 1 / 2` (`q = 1`), whereas
every `(384, 0)`-`AI-ROM` adversary against salted KMAC with `Salt = BitString 32` achieves
strictly below `1 / 4` in both. -/
public theorem salted_vs_unsalted_kmac_separation :
    let m1 : KmacMsg Unit 1 := oneBlockMsg le_rfl ()
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedKmacPrfAdversary (K := BitString 6) (Ch := BitString 6) m1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedKmacRealGame (Salt := Unit) 1 2
          (unsaltedKmacPrfAdversary (K := BitString 6) (Ch := BitString 6) m1 hS))
        (saltedKmacRandGame (Salt := Unit) 1 2
          (unsaltedKmacPrfAdversary (K := BitString 6) (Ch := BitString 6) m1 hS)) : ℝ) ∧
      (unsaltedKmacMacAdversary (K := BitString 6) (Ch := BitString 6) m1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedKmacMacGame (Salt := Unit) 1 1
        (unsaltedKmacMacAdversary (K := BitString 6) (Ch := BitString 6) m1 hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 32 × BitString 6 × KmacInput (BitString 6) Unit)
        (BitString 6 × BitString 6) 384
        (BitString 32 × Option (State × BitString 6))
        ((KmacMsg Unit 1 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKmacRealGame 1 2 A) (saltedKmacRandGame 1 2 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 32 × BitString 6 × KmacInput (BitString 6) Unit)
        (BitString 6 × BitString 6) 384
        (BitString 32 × Option (State × BitString 6))
        ((KmacMsg Unit 1 × State) ⊕ (KmacMsg Unit 1 × BitString 6))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedKmacMacGame 1 1 A) : ℝ) < 1 / 4) := by
  intro m1
  have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
    rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
      show 6 * 2 ^ 6 = 384 by norm_num]
  have hcard : Fintype.card (BitString 6) = 64 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg zero_le_two]; norm_num
  have hne : (emptyMsg : KmacMsg Unit 1) ≠ m1 := emptyMsg_ne_oneBlockMsg le_rfl ()
  refine ⟨⟨hS, isQueryBounded_unsaltedKmacPrfAdversary m1 hS, ?_,
      isQueryBounded_unsaltedKmacMacAdversary m1 hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedKmacPrfAdversary_ge (K := BitString 6) (Ch := BitString 6) hne hS
    rw [hcard] at h
    have h64 : (1 - 1 / (64 : ℝ)) ^ 64 ≤ 2 / 5 := by
      simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_two_fifths (n := 64) (by norm_num)
    linarith
  · have h := succProbability_unsaltedKmacMacAdversary_ge (K := BitString 6) (Ch := BitString 6)
      hne hS
    rw [hcard] at h
    have h64 : (1 - 1 / (64 : ℝ)) ^ 64 ≤ 2 / 5 := by
      simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_two_fifths (n := 64) (by norm_num)
    linarith
  · intro State A hA
    have h := airom_saltedKmacPRF_le (L := 1) (q := 2) (P := 65536) A hA (by norm_num)
      (slack := 5) (by norm_num)
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((384 : ℝ) + 5) * (6 : ℝ) / (65536 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [show Nat.choose 3 2 = 3 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero, hSalt, hcard,
      h2pow] at h
    linarith
  · intro State A hA
    have h := airom_saltedKmacMac_le_two (L := 1) (q := 1) (P := 4096) A hA
      (slack := 5) (by norm_num) (by norm_num)
    rw [show Nat.choose 3 2 = 3 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero, hSalt, hcard,
      h2pow] at h
    linarith

section NonVacuityExamples

private noncomputable local instance : DecidableEq (BitString 8) := Classical.decEq _

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × KmacInput (BitString 8) Bool)
        (BitString 8 × BitString 8) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) }
    let B (_ : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × KmacInput (BitString 8) Bool =>
          BitString 8 × BitString 8) ((KmacMsg Bool 0 × Unit) ⊕ Bool) :=
      pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedKmacRealExp 0 0) B)
      (bfromGame O (saltedKmacRandExp 0 0) B) : ℝ) ≤ 0 := by
  intro O B
  refine (bfrom_saltedKmacPRF_le (L := 0) (q := 0) (T := 0) O B fun _ => .pure _ 0).trans_eq ?_
  simp

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × KmacInput (BitString 8) Bool)
        (BitString 8 × BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) }
    let B (_ : BitString 8 × Option (Unit × BitString 8)) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × KmacInput (BitString 8) Bool =>
          BitString 8 × BitString 8) ((KmacMsg Bool 2 × Unit) ⊕ Bool) :=
      ProbOracleComp.query (fun _ => false, fun _ => false, Sum.inr (fun _ => false)) >>=
        fun _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedKmacRealExp 2 2) B)
      (bfromGame O (saltedKmacRandExp 2 2) B) : ℝ) < 1 := by
  intro O B
  have h := bfrom_saltedKmacPRF_le (L := 2) (q := 2) (T := 1) O B fun _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  rw [show Nat.choose 5 2 = 10 by decide,
    show Fintype.card (BitString 8) = 256 by simp [BitString]] at h
  exact lt_of_le_of_lt h (by norm_num)

private example :
    let A : AIROMAdversary (BitString 8 × BitString 8 × KmacInput (BitString 8) Bool)
        (BitString 8 × BitString 8) 0 (BitString 8 × Option (Unit × BitString 8))
        ((KmacMsg Bool 1 × Unit) ⊕ (KmacMsg Bool 1 × BitString 8)) :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ =>
          ProbOracleComp.query (fun _ => false, fun _ => false, Sum.inr (fun _ => false)) >>=
            fun _ => pure (Sum.inr (emptyMsg, fun _ => false)) }
    (Game.succProbability (saltedKmacMacGame 1 1 A) : ℝ) < 1 := by
  intro A
  have h := airom_saltedKmacMac_zero_le (L := 1) (q := 1) (T := 1) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
  rw [show Nat.choose 3 2 = 3 by decide,
    show Fintype.card (BitString 8) = 256 by simp [BitString]] at h
  exact lt_of_le_of_lt h (by norm_num)

end NonVacuityExamples

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (BitString n × BitString n × KmacInput (BitString n) Bool)
      (BitString n × BitString n) (2 ^ n) (BitString n × Option (State n × BitString n))
      ((KmacMsg Bool n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage (saltedKmacRealGame n n (A n))
      (saltedKmacRandGame n n (A n))) :=
  negligible_airom_saltedKmacPRF .id .id .id negligible_bitString_two_pow
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

private example {State : ℕ → Type}
    (A : ∀ n, AIROMAdversary (BitString n × BitString n × KmacInput (BitString n) Bool)
      (BitString n × BitString n) (2 ^ n) (BitString n × Option (State n × BitString n))
      ((KmacMsg Bool n × State n) ⊕ (KmacMsg Bool n × BitString n)))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedKmacMacGame n n (A n))) :=
  negligible_airom_saltedKmacMac .id .id .id negligible_bitString_two_pow
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [BitString]) A hA

end Cslib.Crypto.AIROM.SaltedKMAC
