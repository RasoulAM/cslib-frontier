/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.IntCtxt
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAE
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Attacks, Salted-vs-Unsalted Separation, and Sharpness for Salted SIV

This module proves that salting is necessary against large preprocessing advice in the `AI-ROM`,
for both authenticity (INT-CTXT) and encryption-only deterministic `IND$-CPA` confidentiality
(`qd = 0`, which also separates nonce-free DAE since `saltedSivMraeRealGame qe 0` is a special
case of `saltedSivMraeRealGame qe qd`), and records a zero-query sharpness witness matching the
`1 / 2 ^ ivLen` term of `bfrom_saltedSivIntCtxt_le` with equality.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSIV.unsaltedSivForgeryAdversary`: zero-RO-query, one-encryption-query
  preprocessing adversary forging a fresh ciphertext against unsalted (`Salt = Unit`) SIV.
* `Cslib.Crypto.AIROM.SaltedSIV.unsaltedSivDaeAdversary`: zero-RO-query, two-encryption-query
  preprocessing distinguisher breaking encryption-only deterministic `IND$-CPA` (`qd = 0`) of
  unsalted SIV.
* `Cslib.Crypto.AIROM.SaltedSIV.blindSivForgeryAdversary`: zero-query blind forgery adversary
  achieving exact success probability `1 / 2 ^ ivLen`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSIV.unsaltedSivForgeryAdversary_isQueryBounded`,
  `Cslib.Crypto.AIROM.SaltedSIV.unsaltedSivDaeAdversary_isQueryBounded`: zero online RO queries.
* `Cslib.Crypto.AIROM.SaltedSIV.succProbability_unsaltedSivForgeryAdversary_ge`: unsalted forgery
  probability at least `(2 ^ ivLen / |K|) * (1 - (1 - 1 / 2 ^ ivLen) ^ |K|)`.
* `Cslib.Crypto.AIROM.SaltedSIV.advantage_unsaltedSivDaeAdversary_ge`: unsalted `IND$-CPA`
  (`qd = 0`) advantage at least
  `(2 ^ ivLen / |K|) * (1 - (1 - 1 / 2 ^ ivLen) ^ |K|) - 1 / (2 ^ ivLen * 2 ^ msgLen)`.
* `Cslib.Crypto.AIROM.SaltedSIV.salted_vs_unsalted_siv_separation`: concrete separation on
  `K = BitString 3`, `AD = Unit`, `ivLen = msgLen = 3`, `S = 48`, `T = 0` (`>= 1/2` unsalted
  INT-CTXT and encryption-only `IND$-CPA` vs `< 1/2` with `Salt = BitString 52`).
* `Cslib.Crypto.AIROM.SaltedSIV.succProbability_blindSivForgeryAdversary_eq`: exact sharpness
  witness `= 1 / 2 ^ ivLen` matching `bfrom_saltedSivIntCtxt_le` at `P = q = T = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Lookup-Table Adversaries -/

private noncomputable def unsaltedSivEmb {ivLen msgLen S : ℕ}
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    (BitString ivLen → SivCiphertext ivLen msgLen) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString] using hS))

private noncomputable def unsaltedSivTable {K AD : Type} {ivLen msgLen : ℕ}
    (ad0 : AD) (m0 m1 : BitString msgLen)
    (H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
    BitString ivLen → SivCiphertext ivLen msgLen :=
  open scoped Classical in
  Function.extend (fun k : K => sivH0 H () k ad0 m0) (fun k => sivEnc H () k ad0 m1)
    fun _ => (fun _ => false, fun _ => false)

/-- Zero-RO-query, one-encryption-query preprocessing adversary against unsalted (`Salt = Unit`)
SIV: stores a table mapping each IV `sivH0 H () k ad0 m0` to `sivEnc H () k ad0 m1` for a chosen
preimage key `k`, queries encryption of `(ad0, m0)`, and outputs `(ad0, table ct0.1)` as forgery. -/
public noncomputable def unsaltedSivForgeryAdversary {K AD : Type} {ivLen msgLen S : ℕ}
    (ad0 : AD) (m0 m1 : BitString msgLen)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    AIROMAdversary (SivDomain Unit K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Unit × Option (Unit × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen Unit) where
  preprocess H := unsaltedSivEmb hS (unsaltedSivTable ad0 m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (.enc ad0 m0 ())
    | some (_, ct0) => pure (.forge ad0 (Function.invFun (unsaltedSivEmb hS) σ ct0.1))

/-- Zero-RO-query, two-encryption-query preprocessing distinguisher against unsalted (`Salt = Unit`)
SIV encryption-only deterministic `IND$-CPA` (`qd = 0`): queries `(ad0, m0)` then `(ad0, m1)`,
and accepts iff the second ciphertext equals `table ct0.1`. -/
public noncomputable def unsaltedSivDaeAdversary {K AD : Type} {ivLen msgLen S : ℕ}
    (ad0 : AD) (m0 m1 : BitString msgLen)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    AIROMAdversary (SivDomain Unit K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Unit × Option (Option (BitString ivLen) × SivMraeReply ivLen msgLen))
      (SivMraeAction AD ivLen msgLen (Option (BitString ivLen))) where
  preprocess H := unsaltedSivEmb hS (unsaltedSivTable ad0 m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (.query (.enc ad0 m0) none)
    | some (none, .enc ct0) => pure (.query (.enc ad0 m1) (some ct0.1))
    | some (some iv0, .enc ct1) =>
        pure (.done (decide (Function.invFun (unsaltedSivEmb hS) σ iv0 = ct1)))
    | _ => pure (.done false)

/-- `unsaltedSivForgeryAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedSivForgeryAdversary_isQueryBounded {K AD : Type}
    {ivLen msgLen S : ℕ} (ad0 : AD) (m0 m1 : BitString msgLen)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    (unsaltedSivForgeryAdversary (K := K) ad0 m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedSivForgeryAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedSivDaeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedSivDaeAdversary_isQueryBounded {K AD : Type}
    {ivLen msgLen S : ℕ} (ad0 : AD) (m0 m1 : BitString msgLen)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    (unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedSivDaeAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Expected Image Size of `k |-> sivH0 H () k ad0 m0` -/

private theorem prob_hit_iv_eq {K AD : Type} {ivLen msgLen : ℕ}
    [Fintype K] [Fintype AD]
    (ad0 : AD) (m0 : BitString msgLen) (iv : BitString ivLen) :
    open scoped Classical in
    ∑ H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen,
        (uniformOracle (SivDomain Unit K AD ivLen msgLen) (SivCiphertext ivLen msgLen) H).toReal *
          (if ∃ k : K, sivH0 H () k ad0 m0 = iv then (1 : ℝ) else 0) =
      1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K := by
  classical
  let e : Fin (Fintype.card K) ↪ SivDomain Unit K AD ivLen msgLen :=
    ⟨fun i => ((), (Fintype.equivFin K).symm i, Sum.inl (ad0, m0)),
      fun i j hij => by simpa using hij⟩
  let E : Set (SivCiphertext ivLen msgLen) := {r | r.1 = iv}
  have hE : (PMF.uniformOfFintype (SivCiphertext ivLen msgLen)).toOuterMeasure E =
      ((2 : ℝ≥0∞) ^ ivLen)⁻¹ := by
    have hpre : E = Prod.fst ⁻¹' {iv} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_prod_map_fst,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, BitString.card]
    push_cast
    rfl
  have hset : {H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen |
        ∃ k : K, sivH0 H () k ad0 m0 = iv} =
      (fun H i => H (e i)) ⁻¹' {v | ∃ i, v i ∈ E} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, sivH0]
    refine ⟨fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, ?_⟩,
      fun ⟨i, hi⟩ => ⟨(Fintype.equivFin K).symm i, hi⟩⟩
    change (H ((), (Fintype.equivFin K).symm (Fintype.equivFin K k), Sum.inl (ad0, m0))).1 = iv
    simpa only [Equiv.symm_apply_apply] using hk
  have hsum : ∑ H, (uniformOracle _ _ H).toReal *
        (if ∃ k : K, sivH0 H () k ad0 m0 = iv then (1 : ℝ) else 0) =
      Pr[uniformOracle (SivDomain Unit K AD ivLen msgLen) (SivCiphertext ivLen msgLen),
        {H | ∃ k : K, sivH0 H () k ad0 m0 = iv}] := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by
      by_cases h : ∃ k : K, sivH0 H () k ad0 m0 = iv <;> simp [h]
  have hprob := Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype (SivCiphertext ivLen msgLen)) E (Fintype.card K)
  rw [Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding e, PMF.toOuterMeasure_map_apply,
    ← hset, hE] at hprob
  have hle : ((2 : ℝ≥0∞) ^ ivLen)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  rw [hsum, one_div]
  unfold uniformOracle
  ennreal_to_real using hprob

private theorem expected_iv_image_card_eq {K AD : Type} {ivLen msgLen : ℕ}
    [Fintype K] [Fintype AD]
    (ad0 : AD) (m0 : BitString msgLen) :
    open scoped Classical in
    ∑ H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen,
        (uniformOracle (SivDomain Unit K AD ivLen msgLen) (SivCiphertext ivLen msgLen) H).toReal *
          ((Finset.univ.image fun k : K => sivH0 H () k ad0 m0).card : ℝ) =
      (2 : ℝ) ^ ivLen * (1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K) := by
  classical
  have hind (H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
      ((Finset.univ.image fun k : K => sivH0 H () k ad0 m0).card : ℝ) =
        ∑ iv : BitString ivLen, if ∃ k : K, sivH0 H () k ad0 m0 = iv then (1 : ℝ) else 0 := by
    simp
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prob_hit_iv_eq ad0 m0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat]

private theorem image_card_le_sum_table_hits {K AD : Type} {ivLen msgLen : ℕ}
    [Fintype K] (ad0 : AD) (m0 m1 : BitString msgLen)
    (H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
    ((Finset.univ.image fun k : K => sivH0 H () k ad0 m0).card : ℝ) ≤
      ∑ k : K, if unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1
        then (1 : ℝ) else 0 := by
  classical
  simpa only [unsaltedSivTable, eq_comm] using
    image_card_le_sum_extend (fun k : K => sivH0 H () k ad0 m0)
      (fun k' _ => sivEnc H () k' ad0 m1) (fun _ => (fun _ => false, fun _ => false))

/-! ### Unsalted INT-CTXT and DAE Lower Bounds -/

/-- **Unsalted SIV INT-CTXT Break.** Whenever `m0 != m1` and `|IV -> (IV x M)| <= 2 ^ S`, the
zero-RO-query, one-encryption-query `unsaltedSivForgeryAdversary` forges against unsalted
(`Salt = Unit`) SIV with probability at least
`(2 ^ ivLen / |K|) * (1 - (1 - 1 / 2 ^ ivLen) ^ |K|)`. -/
public theorem succProbability_unsaltedSivForgeryAdversary_ge {K AD : Type} {ivLen msgLen S : ℕ}
    [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (ad0 : AD) {m0 m1 : BitString msgLen} (hne : m0 ≠ m1)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    ((2 : ℝ) ^ ivLen / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K) ≤
      (Game.succProbability (saltedSivIntCtxtGame (Salt := Unit) 1
        (unsaltedSivForgeryAdversary (K := K) ad0 m0 m1 hS)) : ℝ) := by
  classical
  have hwin_ge (H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        (if unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1
          then (1 : ℝ) else 0) ≤
      Pr[(saltedSivIntCtxtExp 1 ((unsaltedSivForgeryAdversary (K := K) ad0 m0 m1 hS).online
        ((unsaltedSivForgeryAdversary (K := K) ad0 m0 m1 hS).preprocess H))).run
        fun x => pure (H x)] := by
    have hrun_unit (k : K) :
        (if unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1
          then (1 : ℝ) else 0) ≤
        Pr[(saltedSivIntCtxtLoop () k ((unsaltedSivForgeryAdversary (K := K) ad0 m0 m1 hS).online
          ((unsaltedSivForgeryAdversary (K := K) ad0 m0 m1 hS).preprocess H)) 1 [] none).run
          fun x => pure (H x)] := by
      unfold saltedSivIntCtxtLoop unsaltedSivForgeryAdversary
      simp only [run_bind, run_sivEncM, pure_bind]
      unfold saltedSivIntCtxtLoop
      simp only [run_bind, run_sivDecM, run_pure, pure_bind]
      rw [Function.leftInverse_invFun (unsaltedSivEmb hS).injective _]
      by_cases h : unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1
      · have hne_ct : sivEnc H () k ad0 m1 ≠ sivEnc H () k ad0 m0 :=
          fun heq => hne (sivEnc_injective_msg H () k ad0 heq).symm
        change _ ≤ Pr[(pure (decide ((ad0, unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0)) ∉
          [(ad0, sivEnc H () k ad0 m0)] ∧
          (sivDec H () k ad0 (unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0))).isSome)) :
          ProbComp Bool)]
        simp [h, hne_ct, sivDec_sivEnc]
      · simp only [h, ↓reduceIte]
        exact ENNReal.toReal_nonneg
    unfold saltedSivIntCtxtExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hrun_unit k) (by positivity)
  rw [Game.coe_succProbability, saltedSivIntCtxtGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hcard := (expected_iv_image_card_eq (K := K) (AD := AD) (ivLen := ivLen) ad0 m0).symm
  rw [show ((2 : ℝ) ^ ivLen / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H, (uniformOracle _ _ H).toReal *
        ((Finset.univ.image fun k : K => sivH0 H () k ad0 m0).card : ℝ) by
      rw [div_mul_eq_mul_div, div_eq_inv_mul, hcard], Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => le_trans ?_
    (mul_le_mul_of_nonneg_left (hwin_ge H) ENNReal.toReal_nonneg)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (image_card_le_sum_table_hits ad0 m0 m1 H) (by positivity))
    ENNReal.toReal_nonneg

private theorem succProbability_unsaltedSivDae_real_ge {K AD : Type} {ivLen msgLen S : ℕ}
    [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (ad0 : AD) {m0 m1 : BitString msgLen} (hne : m0 ≠ m1)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    ((2 : ℝ) ^ ivLen / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K) ≤
      (Game.succProbability (saltedSivMraeRealGame (Salt := Unit) 2 0
        (unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS)) : ℝ) := by
  classical
  let A := unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS
  have hwin (H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
      Pr[(saltedSivMraeRealExp 2 0 (A.online (A.preprocess H))).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1
            then (1 : ℝ) else 0 := by
    have hrun (k : K) :
        Pr[(saltedSivMraeRealLoop () k (A.online (A.preprocess H)) 2 0 [] [] none).run
          fun x => pure (H x)] =
        if unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1
          then (1 : ℝ) else 0 := by
      simp only [saltedSivMraeRealLoop, A, unsaltedSivDaeAdversary, run_bind, run_sivEncM,
        pure_bind, List.not_mem_nil, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and, or_false,
        hne.symm, run_pure]
      rw [Function.leftInverse_invFun (unsaltedSivEmb hS).injective]
      change Pr[(pure (decide (unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) =
        sivEnc H () k ad0 m1)) : ProbComp Bool)] = _
      by_cases h : unsaltedSivTable ad0 m0 m1 H (sivH0 H () k ad0 m0) = sivEnc H () k ad0 m1 <;>
        simp [h]
    simp only [saltedSivMraeRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, hrun, ← Finset.mul_sum]
  rw [Game.coe_succProbability, saltedSivMraeRealGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  have hcard := (expected_iv_image_card_eq (K := K) (AD := AD) (ivLen := ivLen) ad0 m0).symm
  rw [show ((2 : ℝ) ^ ivLen / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H, (uniformOracle _ _ H).toReal *
        ((Finset.univ.image fun k : K => sivH0 H () k ad0 m0).card : ℝ) by
      rw [div_mul_eq_mul_div, div_eq_inv_mul, hcard], Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [hwin H, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (image_card_le_sum_table_hits ad0 m0 m1 H)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    ENNReal.toReal_nonneg

private theorem succProbability_unsaltedSivDae_ideal_eq {K AD : Type} {ivLen msgLen S : ℕ}
    [Fintype K] [Fintype AD] [DecidableEq AD]
    (ad0 : AD) {m0 m1 : BitString msgLen} (hne : m0 ≠ m1)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    (Game.succProbability (saltedSivMraeIdealGame (Salt := Unit) 2 0
      (unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS)) : ℝ) =
      1 / ((2 : ℝ) ^ ivLen * (2 : ℝ) ^ msgLen) := by
  classical
  let A := unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS
  have hrun (H : SivDomain Unit K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
      Pr[(saltedSivMraeIdealExp 2 0 (A.online (A.preprocess H))).run fun x => pure (H x)] =
        1 / ((2 : ℝ) ^ ivLen * (2 : ℝ) ^ msgLen) := by
    simp only [saltedSivMraeIdealExp, saltedSivMraeIdealLoop, A, unsaltedSivDaeAdversary,
      run_bind, run_sample, pure_bind, List.not_mem_nil, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
      true_and, or_false, hne.symm, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, run_pure,
      ProbComp.probability_pure, decide_eq_true_eq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (show (Fintype.card (SivCiphertext ivLen msgLen) : ℝ) ≠ 0 by
        exact_mod_cast Fintype.card_ne_zero), one_mul]
    simp [BitString, Fintype.card_prod]
  rw [Game.coe_succProbability, saltedSivMraeIdealGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_congr rfl fun H _ => congrArg _ (hrun H)).trans ?_
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted SIV Encryption-Only `IND$-CPA` Break (`qd = 0`).** Whenever `m0 != m1` and
`|IV -> (IV x M)| <= 2 ^ S`, the zero-RO-query, two-encryption-query `unsaltedSivDaeAdversary`
achieves real-vs-ideal advantage at least
`(2 ^ ivLen / |K|) * (1 - (1 - 1 / 2 ^ ivLen) ^ |K|) - 1 / (2 ^ ivLen * 2 ^ msgLen)`. -/
public theorem advantage_unsaltedSivDaeAdversary_ge {K AD : Type} {ivLen msgLen S : ℕ}
    [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (ad0 : AD) {m0 m1 : BitString msgLen} (hne : m0 ≠ m1)
    (hS : Fintype.card (BitString ivLen → SivCiphertext ivLen msgLen) ≤ 2 ^ S) :
    ((2 : ℝ) ^ ivLen / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 : ℝ) ^ ivLen) ^ Fintype.card K) -
        1 / ((2 : ℝ) ^ ivLen * (2 : ℝ) ^ msgLen) ≤
      (Game.advantage (saltedSivMraeRealGame (Salt := Unit) 2 0
        (unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS))
        (saltedSivMraeIdealGame (Salt := Unit) 2 0
          (unsaltedSivDaeAdversary (K := K) ad0 m0 m1 hS)) : ℝ) := by
  have hreal := succProbability_unsaltedSivDae_real_ge (K := K) ad0 hne hS
  have hideal := succProbability_unsaltedSivDae_ideal_eq (K := K) ad0 hne hS
  rw [Game.coe_advantage]
  exact le_trans (by linarith) (le_abs_self _)

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted SIV Separation Witness.** On `K = BitString 3`, `AD = Unit`,
`ivLen = msgLen = 3`, `S = 48`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) SIV construction suffers both a `>= 1/2` INT-CTXT forgery (`q = 1`) and a `>= 1/2`
encryption-only `IND$-CPA` distinguishing advantage (`qe = 2, qd = 0`), whereas with
`Salt = BitString 52` every `(48, 0)`-`AI-ROM` adversary achieves strictly less than `1/2` in both
games. -/
public theorem salted_vs_unsalted_siv_separation :
    (∃ (hS : Fintype.card (BitString 3 → SivCiphertext 3 3) ≤ 2 ^ 48),
      let A1 := unsaltedSivForgeryAdversary (K := BitString 3) (AD := Unit) ()
        (fun _ => false) (fun _ => true) hS
      let A2 := unsaltedSivDaeAdversary (K := BitString 3) (AD := Unit) ()
        (fun _ => false) (fun _ => true) hS
      A1.IsQueryBounded 0 ∧ A2.IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedSivIntCtxtGame (Salt := Unit) 1 A1) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage (saltedSivMraeRealGame (Salt := Unit) 2 0 A2)
        (saltedSivMraeIdealGame (Salt := Unit) 2 0 A2) : ℝ)) ∧
    (∀ {State : Type} (A : AIROMAdversary (SivDomain (BitString 52) (BitString 3) Unit 3 3)
        (SivCiphertext 3 3) 48 (BitString 52 × Option (State × SivCiphertext 3 3))
        (SivIntCtxtAction Unit 3 3 State)), A.IsQueryBounded 0 →
      (Game.succProbability (saltedSivIntCtxtGame 1 A) : ℝ) < 1 / 2) ∧
    (∀ {State : Type} (A : AIROMAdversary (SivDomain (BitString 52) (BitString 3) Unit 3 3)
        (SivCiphertext 3 3) 48 (BitString 52 × Option (State × SivMraeReply 3 3))
        (SivMraeAction Unit 3 3 State)), A.IsQueryBounded 0 →
      (Game.advantage (saltedSivMraeRealGame 2 0 A) (saltedSivMraeIdealGame 2 0 A) : ℝ) <
        1 / 2) := by
  have hne : (fun _ : Fin 3 => false) ≠ (fun _ : Fin 3 => true) := fun h =>
    Bool.false_ne_true (congrFun h 0)
  have hS : Fintype.card (BitString 3 → SivCiphertext 3 3) ≤ 2 ^ 48 := by simp [BitString]
  have hK3 : Fintype.card (BitString 3) = 8 := by simp [BitString]
  have hSalt52 : Fintype.card (BitString 52) = 2 ^ 52 := by simp [BitString]
  have h2neg4 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  refine ⟨⟨hS, unsaltedSivForgeryAdversary_isQueryBounded _ _ _ hS,
      unsaltedSivDaeAdversary_isQueryBounded _ _ _ hS, ?_, ?_⟩, ?_, ?_⟩
  · have h := succProbability_unsaltedSivForgeryAdversary_ge (K := BitString 3) () hne hS
    rw [hK3] at h
    exact le_trans (by norm_num) h
  · have h := advantage_unsaltedSivDaeAdversary_ge (K := BitString 3) () hne hS
    rw [hK3] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have h := airom_saltedSivIntCtxt_le_two (q := 1) (T := 0) (P := 208) A hA 4 (by norm_num)
    rw [hSalt52, hK3, h2neg4] at h
    exact lt_of_le_of_lt h (by norm_num)
  · intro State A hA
    have h := airom_saltedSivMrae_le (qe := 2) (qd := 0) (T := 0) (P := 2 ^ 52) A hA
      (Nat.two_pow_pos 52) (slack := 4) (by norm_num)
    simp only [add_zero, Nat.cast_zero, zero_div] at h
    have hlog := Real.log_two_lt_one.le
    have hnum : 2 * Real.log 2 * ((48 : ℝ) + 4) * (((2 + 1) * (0 + 2) : ℕ) : ℝ) ≤ 624 := by
      norm_num
      linarith
    have hfrac : 2 * Real.log 2 * ((48 : ℝ) + 4) * (((2 + 1) * (0 + 2) : ℕ) : ℝ) / (2 : ℝ) ^ 52 ≤
        624 / (2 : ℝ) ^ 52 := div_le_div_of_nonneg_right hnum (by positivity)
    rw [hSalt52, hK3, h2neg4] at h
    have hlt : (2 : ℝ) ^ 52 / ((2 : ℝ) ^ 52 * 8) + (((2 + 1) * 0 : ℕ) : ℝ) / 8 +
        (2 : ℝ) * ((2 : ℝ) - 1) / (2 * (2 : ℝ) ^ 3) + 1 / 16 + 624 / (2 : ℝ) ^ 52 < 1 / 2 := by
      norm_num
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_zero] at h hfrac
    linarith

/-! ### Exact Zero-Query Sharpness Witness -/

/-- Zero-query blind forgery adversary outputting a fixed candidate `(ad0, ct0)`. -/
@[expose] public noncomputable def blindSivForgeryAdversary {Salt K AD : Type}
    {ivLen msgLen S : ℕ} (ad0 : AD) (ct0 : SivCiphertext ivLen msgLen) :
    AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (Unit × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen Unit) where
  preprocess _ := fun _ => false
  online _ _ := pure (.forge ad0 ct0)

private theorem blindSiv_dec_prob_eq {Salt K AD : Type} {ivLen msgLen : ℕ}
    [Fintype Salt] [Fintype K] [Fintype AD]
    (a : Salt) (k : K) (ad0 : AD) (ct0 : SivCiphertext ivLen msgLen) :
    open scoped Classical in
    ∑ H, (uniformOracle (SivDomain Salt K AD ivLen msgLen)
        (SivCiphertext ivLen msgLen) H).toReal *
      (if (sivDec H a k ad0 ct0).isSome then (1 : ℝ) else 0) =
    1 / (2 : ℝ) ^ ivLen := by
  classical
  let O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  let O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  have hsplit : ∑ H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen,
        (uniformOracle _ _ H).toReal * (if (sivDec H a k ad0 ct0).isSome then (1 : ℝ) else 0) =
      ∑ f0 : AD × BitString msgLen → BitString ivLen, (O0.toPMF f0).toReal *
        ∑ f1 : BitString ivLen → BitString msgLen, (O1.toPMF f1).toReal *
          (if (sivDecPair f0 f1 ad0 ct0).isSome then (1 : ℝ) else 0) := by
    simp only [O0, O1, toPMF_emptyOracle]
    rw [← sum_uniformOracle_sivSplit (g := fun f0 f1 =>
      if (sivDecPair f0 f1 ad0 ct0).isSome then (1 : ℝ) else 0)]
    let emb : ((AD × BitString msgLen) ⊕ BitString ivLen) ↪ SivDomain Salt K AD ivLen msgLen :=
      ⟨fun y => (a, k, y), fun _ _ h => by simpa using h⟩
    have hlhs := (Probability.PMF.sum_map_mul
      (uniformOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen))
      (fun H y => H (emb y))
      (fun f => if (sivDecPair (fun x => (f (.inl x)).1) (fun iv => (f (.inr iv)).2)
        ad0 ct0).isSome then (1 : ℝ) else 0)).symm
    unfold uniformOracle at hlhs
    rw [Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb] at hlhs
    refine (Finset.sum_congr rfl fun H _ => ?_).trans hlhs
    simp only [sivDec, sivDecPair, sivH0, sivH1]
    congr 2
  have hval (f1 : BitString ivLen → BitString msgLen) :
      ∑ f0 : AD × BitString msgLen → BitString ivLen, (O0.toPMF f0).toReal *
        (if f0 (ad0, ct0.2 + f1 ct0.1) = ct0.1 then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ ivLen := by
    have hcyl := O0.toPMF_cylinder_toReal (J := {(ad0, ct0.2 + f1 ct0.1)})
      (by simp [O0]) (fun _ => ct0.1)
    simp only [Finset.card_singleton, pow_one, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat] at hcyl
    rw [← hcyl, Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun f0 _ => by
      by_cases h : f0 (ad0, ct0.2 + f1 ct0.1) = ct0.1 <;> simp [h]
  have hdec_eq (f0 : AD × BitString msgLen → BitString ivLen)
      (f1 : BitString ivLen → BitString msgLen) :
      (sivDecPair f0 f1 ad0 ct0).isSome = decide (f0 (ad0, ct0.2 + f1 ct0.1) = ct0.1) := by
    simp only [sivDecPair]
    split_ifs with h <;> simp [h]
  rw [hsplit]
  simp_rw [hdec_eq, decide_eq_true_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (O0.toPMF _).toReal (O1.toPMF _).toReal, ← Finset.mul_sum, hval,
    ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Sharpness Witness for `bfrom_saltedSivIntCtxt_le`.** With zero encryption queries, zero
advice, and zero online RO queries, `blindSivForgeryAdversary` succeeds with probability exactly
`1 / 2 ^ ivLen`, matching `bfrom_saltedSivIntCtxt_le` at `P = q = T = 0` with equality. -/
public theorem succProbability_blindSivForgeryAdversary_eq {Salt K AD : Type}
    {ivLen msgLen : ℕ} [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (ad0 : AD) (ct0 : SivCiphertext ivLen msgLen) :
    (Game.succProbability (saltedSivIntCtxtGame 0
      (blindSivForgeryAdversary (Salt := Salt) (K := K) (S := 0) ad0 ct0)) : ℝ) =
      1 / (2 : ℝ) ^ ivLen := by
  classical
  rw [Game.coe_succProbability, saltedSivIntCtxtGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hrun (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) :
      Pr[(saltedSivIntCtxtExp 0 ((blindSivForgeryAdversary (Salt := Salt) (K := K) (S := 0)
        ad0 ct0).online ((blindSivForgeryAdversary (Salt := Salt) (K := K) (S := 0)
        ad0 ct0).preprocess H))).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if (sivDec H a k ad0 ct0).isSome then (1 : ℝ) else 0 := by
    unfold saltedSivIntCtxtExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ =>
      congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) ?_
    rw [← Finset.mul_sum]
    refine congrArg ((Fintype.card K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [saltedSivIntCtxtLoop]
    dsimp only [blindSivForgeryAdversary]
    simp only [run_bind, run_pure, pure_bind, run_sivDecM, List.not_mem_nil,
      not_false_eq_true, true_and]
    cases (sivDec H a k ad0 ct0).isSome <;> simp
  simp_rw [hrun, Finset.mul_sum]
  rw [Finset.sum_comm]
  have heq :
      ∑ a : Salt, ∑ H, ∑ k : K, (uniformOracle _ _ H).toReal *
        ((Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card K : ℝ)⁻¹ *
          if (sivDec H a k ad0 ct0).isSome then (1 : ℝ) else 0)) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (uniformOracle _ _ H).toReal *
          (if (sivDec H a k ad0 ct0).isSome then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun H _ => by ring
  refine heq.trans ?_
  simp_rw [blindSiv_dec_prob_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (show (Fintype.card K : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero),
    inv_mul_cancel_left₀ (show (Fintype.card Salt : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]

/-! ### Non-Vacuity Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) } :
        BitFixingOracle (SivDomain (BitString 4) (BitString 4) Unit 4 4) (SivCiphertext 4 4) 0)
      (saltedSivIntCtxtExp (State := Unit) 0)
      fun _ => pure (.forge () (fun _ => false, fun _ => false))) : ℝ) ≤ 1 / 16 := by
  have h := (bfrom_saltedSivIntCtxt_le
    (Salt := BitString 4) (K := BitString 4) (AD := Unit) (State := Unit)
    (ivLen := 4) (msgLen := 4) (P := 0) (q := 0) (T := 0)
    { fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) }
    (fun _ => pure (.forge () (fun _ => false, fun _ => false)))
    (fun _ => .pure _ 0)).trans_eq (show _ = (1 / 16 : ℝ) by norm_num)
  refine le_trans (le_of_eq ?_) h
  congr 1
  congr 1
  congr 1

private example :
    (Game.advantage
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) } :
          BitFixingOracle (SivDomain (BitString 4) (BitString 4) Unit 4 4) (SivCiphertext 4 4) 0)
        (saltedSivMraeRealExp (State := Unit) 2 1) fun _ => pure (.done false))
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) } :
          BitFixingOracle (SivDomain (BitString 4) (BitString 4) Unit 4 4) (SivCiphertext 4 4) 0)
        (saltedSivMraeIdealExp (State := Unit) 2 1) fun _ => pure (.done false)) : ℝ) ≤ 1 / 8 := by
  have h := (bfrom_saltedSivMrae_le
    (Salt := BitString 4) (K := BitString 4) (AD := Unit) (State := Unit)
    (ivLen := 4) (msgLen := 4) (P := 0) (qe := 2) (qd := 1) (T := 0)
    { fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) }
    (fun _ => pure (.done false)) (fun _ => .pure _ 0)).trans_eq (show _ = (1 / 8 : ℝ) by norm_num)
  refine le_trans (le_of_eq ?_) h
  congr 1
  congr 1
  · congr 1
  · congr 1

private example :
    (Game.succProbability (saltedSivIntCtxtGame 0
      (blindSivForgeryAdversary (Salt := BitString 4) (K := BitString 4) (ivLen := 4)
        (msgLen := 4) (S := 0) () (fun _ => false, fun _ => false))) : ℝ) = 1 / 16 :=
  (succProbability_blindSivForgeryAdversary_eq _ _).trans (by norm_num)

private example
    (A : ∀ n, AIROMAdversary (SivDomain (BitString n) (BitString n) Unit n n)
      (SivCiphertext n n) (n ^ 2)
      (BitString n × Option (Unit × SivCiphertext n n))
      (SivIntCtxtAction Unit n n Unit))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedSivIntCtxtGame n (A n))) :=
  negligible_airom_saltedSivIntCtxt PolynomiallyBounded.id PolynomiallyBounded.id
    (by
      filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hsq : n ^ 2 ≤ 2 ^ n := by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          rw [pow_succ' 2 k]
          nlinarith
      simpa [BitString] using Nat.mul_le_mul_right (2 ^ n) hsq)
    (Filter.Eventually.of_forall fun n => by simp [BitString])
    (Filter.Eventually.of_forall fun _ => le_rfl) A (Filter.Eventually.of_forall hA)

private example
    (A : ∀ n, AIROMAdversary (SivDomain (BitString n) (BitString n) Unit n n)
      (SivCiphertext n n) (n ^ 2)
      (BitString n × Option (Unit × SivMraeReply n n))
      (SivMraeAction Unit n n Unit))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage (saltedSivMraeRealGame n n (A n))
      (saltedSivMraeIdealGame n n (A n))) :=
  negligible_airom_saltedSivMrae
    (show PolynomiallyBounded (fun n => n ^ 2) by
      simpa only [sq] using PolynomiallyBounded.id.mul PolynomiallyBounded.id)
    PolynomiallyBounded.id PolynomiallyBounded.id PolynomiallyBounded.id
    (Filter.Eventually.of_forall fun n => by simp [BitString, ← pow_add, two_mul])
    (Filter.Eventually.of_forall fun n => by simp [BitString])
    (Filter.Eventually.of_forall fun _ => le_rfl) A (Filter.Eventually.of_forall hA)

end Cslib.Crypto.AIROM.SaltedSIV
