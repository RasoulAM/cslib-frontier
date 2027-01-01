/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGCM.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedGCM.IntCtxt
public import CslibFrontier.Crypto.Models.AIROM.SaltedGCM.IndCpa
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle GCM-Style AEAD in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the nonce-based, domain-separated, salted random-oracle CTR +
Δ-universal (`AXU`) hash AEAD scheme (GCM-style) and the `BF-ROM`, `AI-ROM`, and asymptotic
`INT-CTXT` and `IND$-CPA` security bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedGCM.{Defs,IntCtxt,IndCpa}`.

It also proves that salting is necessary against large preprocessing advice via zero-RO-query
table-lookup adversaries breaking both `INT-CTXT` and `IND$-CPA` of the unsalted (`Salt = Unit`)
scheme, together with a concrete `T = 1` separation witness instantiated directly on
`Cslib.Crypto.ghashBits (Cslib.BinaryField.equivBits (by decide : 6 ≠ 0))` and non-vacuity
witnesses including boundary cases (`P = 0, T = 0, q = 0`) and `T = 1`.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedGCMIntCtxtAdversary`: zero-RO-query, two-query preprocessing
  `INT-CTXT` adversary against the unsalted (`Salt = Unit`) scheme.
* `Cslib.Crypto.AIROM.unsaltedGCMCpaAdversary`: zero-RO-query, one-query preprocessing
  `IND$-CPA` adversary against the unsalted (`Salt = Unit`) scheme.

## Main results

* `Cslib.Crypto.AIROM.succProbability_unsaltedGCM_intCtxt_ge`: unsalted `INT-CTXT` table break.
* `Cslib.Crypto.AIROM.advantage_unsaltedGCM_indCpa_ge`: unsalted `IND$-CPA` table break.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_gcm_separation`: concrete separation witness using
  `ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0))` on `K = BitString 6`, `N = BitString 3`,
  `AD = BitString 6`, `mLen = 6`, `S = 384`, `T = 1` (`>= 1/2` unsalted vs `< 1/4` salted with
  `Salt = BitString 30` for both `INT-CTXT` and `IND$-CPA`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Fixed-Advice Separation Witness -/

private theorem unsaltedGCM_card_le {mLen S : ℕ} (hS : mLen * 2 ^ mLen ≤ S) :
    Fintype.card (BitString mLen → BitString mLen) ≤ 2 ^ S := by
  have heq : Fintype.card (BitString mLen → BitString mLen) = 2 ^ (mLen * 2 ^ mLen) := by
    rw [Fintype.card_fun, BitString.card, ← pow_mul]
  rw [heq]
  exact Nat.pow_le_pow_right two_pos hS

private noncomputable def unsaltedGCMEmb {mLen S : ℕ} (hS : mLen * 2 ^ mLen ≤ S) :
    (BitString mLen → BitString mLen) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [BitString.card]
    exact unsaltedGCM_card_le hS))

private noncomputable def unsaltedGCMTable {K N AD : Type} {mLen : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (delta : BitString mLen)
    (H : SaltedGCMDomain Unit K N → BitString mLen) : BitString mLen → BitString mLen :=
  open scoped Classical in
  fun c =>
    Function.extend (fun k : K => H ((), k, .inr (false, iv0)))
      (fun k => hash (H ((), k, .inl ())) (ad0, c + delta) + H ((), k, .inr (true, iv0)))
      (fun _ => 0) c

/-- Zero-RO-query, two-query (`enc`, then `dec`) preprocessing adversary against the unsalted
(`Salt = Unit`) GCM-style scheme. -/
public noncomputable def unsaltedGCMIntCtxtAdversary {K N AD : Type} {mLen S : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S) :
    SaltedGCMAdversary Unit K N AD Bool mLen S where
  preprocess H := unsaltedGCMEmb hS (unsaltedGCMTable hash iv0 ad0 (fun _ => true) H)
  online σ c :=
    match c.2 with
    | none => pure (.inl (.enc iv0 ad0 0 false))
    | some (b, r) =>
      if b then pure (.inr (r.elim (fun _ => false) Option.isSome))
      else r.elim
        (fun o => o.elim (pure (.inr false)) fun ct =>
          pure (.inl (.dec
            ⟨iv0, ad0, ct.body + (fun _ => true),
              Function.invFun (unsaltedGCMEmb hS) σ ct.body⟩ true)))
        (fun _ => pure (.inr false))

/-- `unsaltedGCMIntCtxtAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedGCMIntCtxtAdversary_isQueryBounded {K N AD : Type} {mLen S : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S) :
    (unsaltedGCMIntCtxtAdversary (K := K) hash iv0 ad0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedGCMIntCtxtAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨b, r⟩
      cases b with
      | false =>
        cases r with
        | inl o => cases o <;> exact OracleComp.IsCostBounded.pure _ 0
        | inr _ => exact OracleComp.IsCostBounded.pure _ 0
      | true => cases r <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Zero-RO-query, one-query (`enc`) preprocessing `IND$-CPA` adversary against the unsalted
(`Salt = Unit`) GCM-style scheme. -/
public noncomputable def unsaltedGCMCpaAdversary {K N AD : Type} {mLen S : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S) :
    SaltedGCMCpaAdversary Unit K N AD Bool mLen S where
  preprocess H := unsaltedGCMEmb hS (unsaltedGCMTable hash iv0 ad0 0 H)
  online σ c := match c.2 with
    | none => pure (.inl (iv0, ad0, 0, false))
    | some (false, some ct) =>
      pure (.inr (decide (ct.tag = Function.invFun (unsaltedGCMEmb hS) σ ct.body)))
    | _ => pure (.inr false)

/-- `unsaltedGCMCpaAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedGCMCpaAdversary_isQueryBounded {K N AD : Type} {mLen S : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S) :
    (unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedGCMCpaAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨b, o⟩
      cases b <;> cases o <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedGCM_avg_table_hit_ge {K N AD : Type} {mLen : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [DecidableEq N]
    [Fintype (SaltedGCMDomain Unit K N → BitString mLen)]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (delta : BitString mLen) :
    ((2 ^ mLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ mLen : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedGCMDomain Unit K N → BitString mLen,
        (uniformOracle (SaltedGCMDomain Unit K N) (BitString mLen) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0)) + delta) +
                H ((), k, .inr (true, iv0)) =
                unsaltedGCMTable hash iv0 ad0 delta H (H ((), k, .inr (false, iv0)))
            then (1 : ℝ) else 0) := by
  classical
  let e : K ↪ SaltedGCMDomain Unit K N :=
    ⟨fun k => ((), k, .inr (false, iv0)), fun _ _ h => by simpa using h⟩
  have hexp : ∑ H : SaltedGCMDomain Unit K N → BitString mLen,
      (uniformOracle (SaltedGCMDomain Unit K N) (BitString mLen) H).toReal *
        ((Finset.univ.image fun k : K => H ((), k, .inr (false, iv0))).card : ℝ) =
      (2 ^ mLen : ℝ) * (1 - (1 - 1 / (2 ^ mLen : ℝ)) ^ Fintype.card K) := by
    have h := expected_image_card_uniformOracle (R := BitString mLen) e
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at h
    convert h
  have hswap : ∑ H : SaltedGCMDomain Unit K N → BitString mLen,
      (uniformOracle (SaltedGCMDomain Unit K N) (BitString mLen) H).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0)) + delta) +
              H ((), k, .inr (true, iv0)) =
              unsaltedGCMTable hash iv0 ad0 delta H (H ((), k, .inr (false, iv0)))
          then (1 : ℝ) else 0) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : SaltedGCMDomain Unit K N → BitString mLen,
        (uniformOracle (SaltedGCMDomain Unit K N) (BitString mLen) H).toReal * ∑ k : K,
          if hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0)) + delta) +
              H ((), k, .inr (true, iv0)) =
              unsaltedGCMTable hash iv0 ad0 delta H (H ((), k, .inr (false, iv0)))
          then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show ((2 ^ mLen : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 ^ mLen : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H,
        (uniformOracle (SaltedGCMDomain Unit K N) (BitString mLen) H).toReal *
          ((Finset.univ.image fun k : K => H ((), k, .inr (false, iv0))).card : ℝ) by
        rw [hexp]
        ring, hswap]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => H ((), k, .inr (false, iv0)))
        (fun k c => hash (H ((), k, .inl ())) (ad0, c + delta) + H ((), k, .inr (true, iv0)))
        (fun _ => 0)) ENNReal.toReal_nonneg) (by positivity)

/-- **Unsalted GCM-Style Fixed-Advice Break (`INT-CTXT`).** -/
public theorem succProbability_unsaltedGCM_intCtxt_ge {K N AD : Type} {mLen S : ℕ}
    (hm : 0 < mLen) [Fintype K] [Nonempty K] [Fintype N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S) :
    ((2 ^ mLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ mLen : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedGCMIntCtxtGame (Salt := Unit) hash 2
        (unsaltedGCMIntCtxtAdversary (K := K) hash iv0 ad0 hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedGCMDomain Unit K N) := inferInstance
  let : Fintype (SaltedGCMDomain Unit K N → BitString mLen) := Pi.instFintype
  have hne : (fun _ : Fin mLen => true : BitString mLen) ≠ 0 :=
    fun h => Bool.noConfusion (congrFun h ⟨0, hm⟩)
  have hwin (H : SaltedGCMDomain Unit K N → BitString mLen) :
      Pr[(saltedGCMIntCtxtExp hash 2 ((unsaltedGCMIntCtxtAdversary (K := K) hash iv0 ad0 hS).online
        ((unsaltedGCMIntCtxtAdversary (K := K) hash iv0 ad0 hS).preprocess H))).run
        fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0)) + (fun _ => true)) +
              H ((), k, .inr (true, iv0)) =
              unsaltedGCMTable hash iv0 ad0 (fun _ => true) H (H ((), k, .inr (false, iv0)))
          then (1 : ℝ) else 0 := by
    unfold saltedGCMIntCtxtExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hbody_ne : H ((), k, .inr (false, iv0)) + (fun _ => true) ≠
        H ((), k, .inr (false, iv0)) := fun h => hne (by
      simpa [add_comm, add_assoc, BitString.add_self] using
        congrArg (· + H ((), k, .inr (false, iv0))) h)
    have hinv := Function.leftInverse_invFun (unsaltedGCMEmb hS).injective
      (unsaltedGCMTable hash iv0 ad0 (fun _ => true) H)
    rw [saltedGCMIntCtxtLoop]
    simp only [unsaltedGCMIntCtxtAdversary, run_bind, run_query, pure_bind, List.map_nil,
      List.not_mem_nil, ↓reduceIte, zero_add]
    rw [saltedGCMIntCtxtLoop]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_some, Sum.elim_inl, run_bind, run_query,
      pure_bind, hinv, List.mem_singleton, SaltedGCMCiphertext.mk.injEq, hbody_ne, false_and,
      and_false, not_false_eq_true, true_and, Bool.false_or]
    rw [saltedGCMIntCtxtLoop]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply]
    by_cases heq : hash (H ((), k, .inl ()))
        (ad0, H ((), k, .inr (false, iv0)) + (fun _ => true)) + H ((), k, .inr (true, iv0)) =
        unsaltedGCMTable hash iv0 ad0 (fun _ => true) H (H ((), k, .inr (false, iv0)))
    · simp only [heq.symm, decide_true, ↓reduceIte, ENNReal.toReal_one]
    · simp only [heq, Ne.symm heq, decide_false, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero]
  rw [Game.coe_succProbability, saltedGCMIntCtxtGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [hwin]
  exact unsaltedGCM_avg_table_hit_ge hash iv0 ad0 (fun _ => true)

private theorem unsaltedGCMCpa_real_prob {K N AD : Type} {mLen S : ℕ}
    [Fintype K] [Nonempty K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S)
    (H : SaltedGCMDomain Unit K N → BitString mLen) :
    Pr[(saltedGCMCpaRealExp hash 1 ((unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).online
      ((unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).preprocess H))).run
      fun x => pure (H x)] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0)) + 0) +
            H ((), k, .inr (true, iv0)) =
            unsaltedGCMTable hash iv0 ad0 0 H (H ((), k, .inr (false, iv0)))
        then (1 : ℝ) else 0 := by
  classical
  unfold saltedGCMCpaRealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [saltedGCMCpaRealLoop]
  simp only [unsaltedGCMCpaAdversary, run_bind, run_query, pure_bind, List.not_mem_nil, ↓reduceIte,
    zero_add]
  have hinv := Function.leftInverse_invFun (unsaltedGCMEmb hS).injective
    (unsaltedGCMTable hash iv0 ad0 0 H)
  rw [saltedGCMCpaRealLoop]
  simp only [pure_bind, run_pure, ProbComp.eval_pure, PMF.pure_apply, hinv, add_zero]
  by_cases heq : hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0))) +
      H ((), k, .inr (true, iv0)) =
      unsaltedGCMTable hash iv0 ad0 0 H (H ((), k, .inr (false, iv0)))
  · simp only [heq, decide_true, ↓reduceIte, ENNReal.toReal_one]
  · simp only [heq, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]

private theorem unsaltedGCMCpa_ideal_prob {K N AD : Type} {mLen S : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S)
    (H : SaltedGCMDomain Unit K N → BitString mLen) :
    Pr[(saltedGCMCpaIdealExp 1 ((unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).online
      ((unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).preprocess H))).run
      fun x => pure (H x)] = 1 / (2 ^ mLen : ℝ) := by
  have hcardR : (Fintype.card (BitString mLen) : ℝ) = (2 ^ mLen : ℝ) := by simp [BitString]
  have hinv := Function.leftInverse_invFun (unsaltedGCMEmb hS).injective
    (unsaltedGCMTable hash iv0 ad0 0 H)
  unfold saltedGCMCpaIdealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [saltedGCMCpaIdealLoop]
  simp only [unsaltedGCMCpaAdversary, run_bind, pure_bind, run_sample, List.not_mem_nil,
    ↓reduceIte, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcardR]
  have hinner (c : BitString mLen) :
      (∑ t : BitString mLen,
        Pr[(saltedGCMCpaIdealLoop () ((unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).online
          ((unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS).preprocess H)) 0 [iv0]
          (some (false, some ⟨iv0, ad0, c, t⟩))).run fun x => pure (H x)]) = 1 := by
    rw [Finset.sum_eq_single (unsaltedGCMTable hash iv0 ad0 0 H c)]
    · simp [saltedGCMCpaIdealLoop, unsaltedGCMCpaAdversary, hinv]
    · intro t _ hne
      simp [saltedGCMCpaIdealLoop, unsaltedGCMCpaAdversary, hinv, decide_eq_false hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [unsaltedGCMCpaAdversary] at hinner
  rw [Finset.sum_congr rfl fun c _ => congrArg (· / (2 ^ mLen : ℝ)) (hinner c),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR,
    show (2 ^ mLen : ℝ) * (1 / (2 ^ mLen : ℝ)) = 1 by field_simp,
    one_div]

/-- **Unsalted GCM-Style Fixed-Advice Break (`IND$-CPA`).** -/
public theorem advantage_unsaltedGCM_indCpa_ge {K N AD : Type} {mLen S : ℕ}
    [Fintype K] [Nonempty K] [Fintype N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (iv0 : N) (ad0 : AD) (hS : mLen * 2 ^ mLen ≤ S) :
    ((2 ^ mLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ mLen : ℝ)) ^ Fintype.card K) - 1 / (2 ^ mLen : ℝ) ≤
      (Game.advantage
        (saltedGCMCpaRealGame (Salt := Unit) hash 1
          (unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS))
        (saltedGCMCpaIdealGame (Salt := Unit) 1
          (unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS)) : ℝ) := by
  classical
  let dr : DecidableEq (SaltedGCMDomain Unit K N) := inferInstance
  let : Fintype (SaltedGCMDomain Unit K N → BitString mLen) := Pi.instFintype
  have hre : (Game.succProbability (saltedGCMCpaRealGame (Salt := Unit) hash 1
      (unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS)) : ℝ) =
      ∑ H, (uniformOracle (SaltedGCMDomain Unit K N) (BitString mLen) H).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if hash (H ((), k, .inl ())) (ad0, H ((), k, .inr (false, iv0)) + 0) +
              H ((), k, .inr (true, iv0)) =
              unsaltedGCMTable hash iv0 ad0 0 H (H ((), k, .inr (false, iv0)))
          then (1 : ℝ) else 0) := by
    rw [saltedGCMCpaRealGame, airomGame_congr_decEq _ dr, airomGame, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun H _ =>
      congrArg (_ * ·) (unsaltedGCMCpa_real_prob hash iv0 ad0 hS H)
  have hie : (Game.succProbability (saltedGCMCpaIdealGame (Salt := Unit) 1
      (unsaltedGCMCpaAdversary (K := K) hash iv0 ad0 hS)) : ℝ) = 1 / (2 ^ mLen : ℝ) := by
    rw [saltedGCMCpaIdealGame, airomGame_congr_decEq _ dr, airomGame, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal]
    exact (Finset.sum_congr rfl fun H _ =>
      congrArg (_ * ·) (unsaltedGCMCpa_ideal_prob hash iv0 ad0 hS H)).trans
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [Game.coe_advantage, hre, hie]
  exact (sub_le_sub_right (unsaltedGCM_avg_table_hit_ge hash iv0 ad0 0) _).trans (le_abs_self _)

private theorem isDeltaUniversalHash_ghashBits_two6 :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 6))
      (fun kh (x : BitString 6 × BitString 6) =>
        ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2])
      (1 / 32 : ℝ≥0) := by
  have h := isDeltaUniversalHash_ghashBits (ℓ := 2)
    (BinaryField.equivBits (by decide : 6 ≠ 0))
    (fun x : BitString 6 × BitString 6 => [x.1, x.2])
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h)
    (fun _ _ _ => rfl) (fun _ => le_rfl)
  exact h.mono (le_of_eq (by
    rw [show (1 / 32 : ℝ≥0) = (2 : ℝ≥0) / (2 : ℝ≥0) ^ 6 by norm_num,
      ENNReal.coe_div (by norm_num), ENNReal.coe_pow, ENNReal.coe_ofNat, Nat.cast_ofNat]))

/-- **Salted vs. Unsalted GCM-Style Separation Witness.** Using
`ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0))` on two-block inputs with `K = BitString 6`,
`N = BitString 3`, `AD = BitString 6`, `mLen = 6`, `S = 384`, and `T = 1`: unsalted (`Salt = Unit`)
GCM-style AEAD is broken with `INT-CTXT` (`q = 2`) probability and `IND$-CPA` (`q = 1`) advantage at
least `1 / 2`, whereas every `(384, 1)`-`AI-ROM` adversary against the salted scheme with
`Salt = BitString 30` achieves both strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_gcm_separation :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    (∃ (hS : 6 * 2 ^ 6 ≤ 384),
      (unsaltedGCMIntCtxtAdversary (K := BitString 6) (N := BitString 3) gh 0 0 hS).IsQueryBounded
        1 ∧
      (unsaltedGCMCpaAdversary (K := BitString 6) (N := BitString 3) gh 0 0 hS).IsQueryBounded 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedGCMIntCtxtGame (Salt := Unit) gh 2
        (unsaltedGCMIntCtxtAdversary (K := BitString 6) (N := BitString 3) gh 0 0 hS)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedGCMCpaRealGame (Salt := Unit) gh 1
          (unsaltedGCMCpaAdversary (K := BitString 6) (N := BitString 3) gh 0 0 hS))
        (saltedGCMCpaIdealGame (Salt := Unit) 1
          (unsaltedGCMCpaAdversary (K := BitString 6) (N := BitString 3) gh 0 0 hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A₁ : SaltedGCMAdversary (BitString 30) (BitString 6) (BitString 3) (BitString 6)
        State 6 384)
      (A₂ : SaltedGCMCpaAdversary (BitString 30) (BitString 6) (BitString 3) (BitString 6)
        State 6 384),
      A₁.IsQueryBounded 1 → A₂.IsQueryBounded 1 →
      (Game.succProbability (saltedGCMIntCtxtGame gh 2 A₁) : ℝ) < 1 / 4 ∧
      (Game.advantage (saltedGCMCpaRealGame gh 1 A₂)
        (saltedGCMCpaIdealGame 1 A₂) : ℝ) < 1 / 4) := by
  intro gh
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := by rw [BitString.card]
  have hK : Fintype.card (BitString 6) = 64 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have hexp_le : (1 - (1 / 2 ^ 6 : ℝ)) ^ 64 ≤ 2 / 5 := by
    have h1 : 1 - (1 / 2 ^ 6 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 64 : ℝ)), show (1 / 2 ^ 6 : ℝ) = 1 / 64 by norm_num]
    exact ((pow_le_pow_left₀ (by norm_num) h1 64).trans_eq (by
      rw [← Real.exp_natCast_mul, show ((64 : ℕ) : ℝ) * -(1 / 64 : ℝ) = -1 by norm_num])).trans
      (by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9])
  constructor
  · have hS : 6 * 2 ^ 6 ≤ 384 := by norm_num
    refine ⟨hS,
      AIROMAdversary.isQueryBounded_of_forall fun σ c =>
        ((unsaltedGCMIntCtxtAdversary_isQueryBounded (K := BitString 6) gh 0 0 hS).online_bounded
          σ c).mono (Nat.zero_le 1),
      AIROMAdversary.isQueryBounded_of_forall fun σ c =>
        ((unsaltedGCMCpaAdversary_isQueryBounded (K := BitString 6) gh 0 0 hS).online_bounded
          σ c).mono (Nat.zero_le 1),
      (by linarith [show (2 ^ 6 / 64 : ℝ) = 1 by norm_num] :
          (1 / 2 : ℝ) ≤ (2 ^ 6 / 64 : ℝ) * (1 - (1 - 1 / 2 ^ 6) ^ 64)).trans
        (by
          simpa only [hK, Nat.cast_ofNat, one_div] using
            succProbability_unsaltedGCM_intCtxt_ge (K := BitString 6) (N := BitString 3)
              (mLen := 6) (by norm_num) gh 0 0 hS),
      (by linarith [show (2 ^ 6 / 64 : ℝ) = 1 by norm_num,
        show (1 / 2 ^ 6 : ℝ) = 1 / 64 by norm_num] :
          (1 / 2 : ℝ) ≤ (2 ^ 6 / 64 : ℝ) * (1 - (1 - 1 / 2 ^ 6) ^ 64) - 1 / 2 ^ 6).trans
        (by
          simpa only [hK, Nat.cast_ofNat, one_div] using
            advantage_unsaltedGCM_indCpa_ge (K := BitString 6) (N := BitString 3)
              (mLen := 6) gh 0 0 hS)⟩
  · intro State A₁ A₂ hA₁ hA₂
    have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by norm_num
    constructor
    · have hb := airom_saltedGCM_intCtxt_le isDeltaUniversalHash_ghashBits_two6
        (q := 2) (T := 1) (P := 3136) (slack := 8) A₁ hA₁ (by norm_num)
      have hexp : Real.exp (Real.log 2 * ((384 : ℝ) + 8) * ((2 * (1 + 3) : ℕ) : ℝ) / 3136) ≤ 2 :=
        (Real.exp_le_exp.mpr (le_of_eq (by ring_nf))).trans_eq (Real.exp_log two_pos)
      rw [hSalt, hK, h2pow,
        show max ((1 / 32 : ℝ≥0) : ℝ) (1 / (2 ^ 6 : ℝ)) = 1 / 32 by norm_num] at hb
      have hmul := mul_le_mul_of_nonneg_right hexp
        (by positivity : 0 ≤ ((3136 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((64 : ℕ) : ℝ)) +
          ((2 * 1 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (1 / 32))
      norm_num [Nat.cast_pow, h2_30] at hb hmul ⊢
      linarith
    · have hb := airom_saltedGCM_indCpa_le gh
        (q := 1) (T := 1) (P := 2 ^ 20) (slack := 8) A₂ hA₂ (by norm_num) (by norm_num)
      rw [hSalt, hK, h2pow] at hb
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos two_pos] : Real.log 2 ≤ 1)
        (by positivity : (0 : ℝ) ≤ 2 * ((384 : ℝ) + 8) * 8 / (2 ^ 20 : ℝ))
      linarith [show ((2 ^ 20 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((64 : ℕ) : ℝ)) +
        (((1 + 1) * 1 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) +
        2 * 1 * (384 + 8) * 8 / (2 ^ 20 : ℝ) + 1 / 256 < 1 / 4 by
          norm_num [Nat.cast_pow, h2_30],
        show 2 * Real.log 2 * ((384 : ℝ) + 8) * (((1 + 1) * (1 + 3) : ℕ) : ℝ) /
          ((2 ^ 20 : ℕ) : ℝ) ≤ 2 * 1 * (384 + 8) * 8 / (2 ^ 20 : ℝ) by cast_linarith]

/-! ### Non-vacuity witnesses (boundaries and `T = 1`) -/

private example :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    let O0 : BitFixingOracle
        (SaltedGCMDomain (BitString 4) (BitString 4) (BitString 4)) (BitString 6) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => 0 }
    (Game.succProbability (bfromGame O0
      (saltedGCMIntCtxtExp (State := Unit) gh 0) fun _ => pure (.inr false)) : ℝ) <
      1 := by
  intro gh O0
  have hb := bfrom_saltedGCM_intCtxt_le isDeltaUniversalHash_ghashBits_two6
    (State := Unit) (q := 0) (T := 0) O0 (fun _ => pure (.inr false)) (fun _ => .pure _ 0)
  exact hb.trans_lt (by norm_num)

private example :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    let O0 : BitFixingOracle
        (SaltedGCMDomain (BitString 4) (BitString 4) (BitString 4)) (BitString 6) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => 0 }
    (Game.advantage
      (bfromGame O0 (saltedGCMCpaRealExp (State := Unit) gh 0)
        fun _ => pure (.inr true))
      (bfromGame O0 (saltedGCMCpaIdealExp (AD := BitString 6) (State := Unit) 0)
        fun _ => pure (.inr true)) : ℝ) <
      1 := by
  intro gh O0
  have hb := bfrom_saltedGCM_indCpa_le gh
    (State := Unit) (q := 0) (T := 0) O0 (fun _ => pure (.inr true)) (fun _ => .pure _ 0)
  exact hb.trans_lt (by norm_num)

private example :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    let A0 : SaltedGCMAdversary (BitString 4) (BitString 4) (BitString 4) (BitString 6) Unit 6 0 :=
      { preprocess := fun _ => fun _ => false, online := fun _ _ => pure (.inr false) }
    (Game.succProbability (saltedGCMIntCtxtGame gh 0 A0) : ℝ) < 1 := by
  intro gh A0
  have hb := rom_saltedGCM_intCtxt_le isDeltaUniversalHash_ghashBits_two6 (q := 0) (T := 0)
    A0 (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0)
  exact hb.trans_lt (by norm_num)

private example :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    let A0 : SaltedGCMCpaAdversary (BitString 4) (BitString 4) (BitString 4) (BitString 6)
        Unit 6 0 :=
      { preprocess := fun _ => fun _ => false, online := fun _ _ => pure (.inr true) }
    (Game.advantage (saltedGCMCpaRealGame gh 0 A0)
      (saltedGCMCpaIdealGame 0 A0) : ℝ) < 1 := by
  intro gh A0
  have hb := rom_saltedGCM_indCpa_le gh (q := 0) (T := 0)
    A0 (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0)
  exact hb.trans_lt (by norm_num)

private example :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    let O : BitFixingOracle
        (SaltedGCMDomain (BitString 10) (BitString 4) (BitString 4)) (BitString 6) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => 0 }
    let B : SaltedGCMOnline (BitString 10) (BitString 4) (BitString 4) (BitString 6) Unit 6 :=
      fun c => ProbOracleComp.query (c.1, 0, Sum.inl ()) >>= fun _ => pure (.inr false)
    (Game.succProbability (bfromGame O (saltedGCMIntCtxtExp gh 1) B) : ℝ) < 1 := by
  intro gh O B
  have h10 : Fintype.card (BitString 10) = 1024 := by norm_num [BitString.card]
  have h4 : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c =>
    (IsQueryBounded.query (c.1, 0, Sum.inl ())).bind fun _ => .pure _ 0
  have hb := bfrom_saltedGCM_intCtxt_le isDeltaUniversalHash_ghashBits_two6 O B hB (q := 1)
  rw [h10, h4] at hb
  exact hb.trans_lt (by norm_num)

private example :
    let gh : BitString 6 → BitString 6 × BitString 6 → BitString 6 :=
      fun kh x => ghashBits (BinaryField.equivBits (by decide : 6 ≠ 0)) kh [x.1, x.2]
    let A : SaltedGCMCpaAdversary (BitString 10) (BitString 4) (BitString 4) (BitString 6)
        Unit 6 1 :=
      { preprocess := fun _ => 0
        online := fun _ c =>
          ProbOracleComp.query (c.1, 0, Sum.inl ()) >>= fun _ => pure (.inr true) }
    (Game.advantage (saltedGCMCpaRealGame gh 1 A)
      (saltedGCMCpaIdealGame 1 A) : ℝ) < 1 := by
  intro gh A
  have h10 : Fintype.card (BitString 10) = 1024 := by norm_num [BitString.card]
  have h4 : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c =>
    (IsQueryBounded.query (c.1, 0, Sum.inl ())).bind fun _ => .pure _ 0
  have hb := airom_saltedGCM_indCpa_le gh (P := 1000) (q := 1) (T := 1)
    (slack := 4) A hA (by norm_num) (by norm_num)
  rw [h10, h4] at hb
  have hterm : 2 * Real.log 2 * ((1 : ℝ) + 4) * (((1 + 1) * (1 + 3) : ℕ) : ℝ) / 1000 ≤
      2 * 1 * 5 * 8 / 1000 := by
    have hmul := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * 5 * 8 / 1000)
    cast_linarith
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [h2pow] at hb
  linarith [show (1000 : ℝ) / (1024 * 16) + 2 / 16 + 2 * 1 * 5 * 8 / 1000 + 1 / 16 < 1 by norm_num]

end Cslib.Crypto.AIROM
