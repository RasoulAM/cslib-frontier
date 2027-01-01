/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.UfCma
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Domain-Separated CBC-MAC in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the domain-separated salted CBC-MAC (EMAC) construction, the
inner-chain pairwise collision bound, and the concrete `BF-ROM`, concrete and balanced square-root
`AI-ROM`, and asymptotic `Negligible` PRF and UF-CMA security theorems from
`CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.{Defs,Collision,Security,UfCma}`. It also provides
a zero-online-RO-query preprocessing table attack against the unsalted (`Salt = Unit`) variant and
a concrete salted-versus-unsalted separation witness on genuinely multi-block messages (`L = 2`).

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedCBCMACTableAdversary`: zero-RO-query, one-signing-query
  preprocessing adversary against unsalted (`Salt = Unit`) CBC-MAC.
* `Cslib.Crypto.AIROM.unsaltedCBCMACPrfAdversary`: zero-RO-query, two-query PRF distinguisher
  against unsalted (`Salt = Unit`) CBC-MAC.

## Main results

* `Cslib.Crypto.AIROM.succProbability_unsaltedCBCMAC_ufCma_ge`: lower bound on the unsalted
  zero-RO-query table attack probability.
* `Cslib.Crypto.AIROM.advantage_unsaltedCBCMAC_prf_ge`: lower bound on the unsalted zero-RO-query
  PRF distinguishing advantage.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_cbcmac_separation`: concrete separation on `m = 8`,
  `L = 2`, `K = BitString 3`, `S = 2048`, `T = 0` (`>= 1/2` unsalted vs `< 1/4` salted with
  `Salt = BitString 30` for both UF-CMA and PRF).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Fixed-Advice Separation Witness -/

private theorem unsaltedCBCMAC_card_le {m S : ℕ} (hS : m * 2 ^ m ≤ S) :
    Fintype.card (BitString m → BitString m) ≤ 2 ^ S := by
  have heq : Fintype.card (BitString m → BitString m) = 2 ^ (m * 2 ^ m) := by
    rw [Fintype.card_fun, BitString.card, ← pow_mul]
  rw [heq]
  exact Nat.pow_le_pow_right two_pos hS

private noncomputable def unsaltedCBCMACEmb {m S : ℕ} (hS : m * 2 ^ m ≤ S) :
    (BitString m → BitString m) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [BitString.card]
    exact unsaltedCBCMAC_card_le hS))

private noncomputable def unsaltedCBCMACTable {K : Type} {L m : ℕ}
    (msg0 msg1 : BoundedMsg L m) (H : SaltedCBCMACDomain Unit K m → BitString m) :
    BitString m → BitString m :=
  open scoped Classical in
  Function.extend (fun k : K => saltedCBCMACKeyed () k H msg0.val)
    (fun k => saltedCBCMACKeyed () k H msg1.val) (fun _ => 0)

/-- Zero-RO-query, one-signing-query preprocessing adversary against the unsalted (`Salt = Unit`)
domain-separated CBC-MAC. -/
public noncomputable def unsaltedCBCMACTableAdversary {K : Type} {L m S : ℕ}
    (msg0 msg1 : BoundedMsg L m) (hS : m * 2 ^ m ≤ S) :
    SaltedCBCMACUfAdversary Unit K Unit L m S where
  preprocess H := unsaltedCBCMACEmb hS (unsaltedCBCMACTable msg0 msg1 H)
  online σ c :=
    match c.2 with
    | none => pure (.inl (msg0, ()))
    | some (_, t0) => pure (.inr (msg1, Function.invFun (unsaltedCBCMACEmb hS) σ t0))

/-- Zero-RO-query, two-query PRF distinguisher against the unsalted (`Salt = Unit`)
domain-separated CBC-MAC. -/
public noncomputable def unsaltedCBCMACPrfAdversary {K : Type} {L m S : ℕ}
    (msg0 msg1 : BoundedMsg L m) (hS : m * 2 ^ m ≤ S) :
    SaltedCBCMACPrfAdversary Unit K (Option (BitString m)) L m S where
  preprocess H := unsaltedCBCMACEmb hS (unsaltedCBCMACTable msg0 msg1 H)
  online σ c :=
    match c.2 with
    | none => pure (.inl (msg0, none))
    | some (none, t0) =>
      pure (.inl (msg1, some (Function.invFun (unsaltedCBCMACEmb hS) σ t0)))
    | some (some pred, t1) => pure (.inr (decide (t1 = pred)))

/-- `unsaltedCBCMACTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedCBCMACTableAdversary_isQueryBounded {K : Type} {L m S : ℕ}
    (msg0 msg1 : BoundedMsg L m) (hS : m * 2 ^ m ≤ S) :
    (unsaltedCBCMACTableAdversary (K := K) msg0 msg1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedCBCMACTableAdversary]
    cases c.2 <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedCBCMACPrfAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedCBCMACPrfAdversary_isQueryBounded {K : Type} {L m S : ℕ}
    (msg0 msg1 : BoundedMsg L m) (hS : m * 2 ^ m ≤ S) :
    (unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    rcases c with ⟨_, _ | ⟨_ | _, _⟩⟩ <;>
      exact OracleComp.IsCostBounded.pure _ 0

private def splitDomainEquiv (K : Type) (m : ℕ) :
    (K × BitString m → BitString m) × (K × BitString m → BitString m) ≃
      (SaltedCBCMACDomain Unit K m → BitString m) where
  toFun p := fun (_, k, b, x) => if b then p.2 (k, x) else p.1 (k, x)
  invFun H := (fun (k, x) => H ((), k, false, x), fun (k, x) => H ((), k, true, x))
  left_inv p := by ext ⟨k, x⟩ <;> simp
  right_inv H := by
    funext ⟨u, k, b, x⟩
    cases u
    cases b <;> simp

private theorem unsaltedCBCMAC_expected_image_card_inner {K : Type} {L m : ℕ}
    [Fintype K] [DecidableEq K] (msg0 : BoundedMsg L m)
    (f0 : K × BitString m → BitString m) :
    ∑ f1 : K × BitString m → BitString m,
      (Fintype.card (K × BitString m → BitString m) : ℝ)⁻¹ *
        ((Finset.univ.image fun k : K =>
          saltedCBCMACKeyed () k (splitDomainEquiv K m (f0, f1)) msg0.val).card : ℝ) =
      (2 ^ m : ℝ) * (1 - (1 - 1 / (2 ^ m : ℝ)) ^ Fintype.card K) := by
  have hchain_eq (f1 : K × BitString m → BitString m) (k : K) :
      saltedCBCMACKeyed () k (splitDomainEquiv K m (f0, f1)) msg0.val =
        f1 (k, saltedCBCChain (fun x => f0 (k, x.2)) 0 msg0.val) := by
    have hch : ∀ (c : BitString m) (ms : List (BitString m)),
        saltedCBCChain (fun x => splitDomainEquiv K m (f0, f1) ((), k, x)) c ms =
          saltedCBCChain (fun x => f0 (k, x.2)) c ms := fun c ms => by
      induction ms generalizing c with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [saltedCBCChain, splitDomainEquiv, Bool.false_eq_true, ↓reduceIte]
        exact ih (f0 (k, c + y))
    simp only [saltedCBCMACKeyed, saltedCBCMAC]
    rw [hch 0 msg0.val]
    simp [splitDomainEquiv]
  let e : K ↪ K × BitString m :=
    ⟨fun k => (k, saltedCBCChain (fun x => f0 (k, x.2)) 0 msg0.val),
      fun _ _ h => (Prod.mk.inj h).1⟩
  have h := expected_image_card_uniformOracle (R := BitString m) e
  simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
  convert h using 1
  exact Finset.sum_congr rfl fun f1 _ => by
    simp_rw [hchain_eq f1]
    rfl

private theorem unsaltedCBCMAC_expected_image_card {K : Type} {L m : ℕ}
    [Fintype K] [DecidableEq K] (msg0 : BoundedMsg L m) :
    ∑ H : SaltedCBCMACDomain Unit K m → BitString m,
        (uniformOracle (SaltedCBCMACDomain Unit K m) (BitString m) H).toReal *
          ((Finset.univ.image fun k : K => saltedCBCMACKeyed () k H msg0.val).card : ℝ) =
      (2 ^ m : ℝ) * (1 - (1 - 1 / (2 ^ m : ℝ)) ^ Fintype.card K) := by
  have hcard_eq : (Fintype.card (SaltedCBCMACDomain Unit K m → BitString m) : ℝ) =
      (Fintype.card (K × BitString m → BitString m) : ℝ) *
        (Fintype.card (K × BitString m → BitString m) : ℝ) := by
    rw [← Nat.cast_mul, ← Fintype.card_prod]
    exact_mod_cast (Fintype.card_congr (splitDomainEquiv K m)).symm
  rw [← Fintype.sum_equiv (splitDomainEquiv K m) _ _ fun _ => rfl]
  simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard_eq, mul_inv,
    mul_assoc]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun f0 _ => by
    rw [← Finset.mul_sum, unsaltedCBCMAC_expected_image_card_inner msg0 f0]]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

private theorem unsaltedCBCMAC_avg_hit_ge {K : Type} {L m : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq K] (msg0 msg1 : BoundedMsg L m) :
    ((2 ^ m : ℝ) / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 ^ m : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedCBCMACDomain Unit K m → BitString m,
        (uniformOracle (SaltedCBCMACDomain Unit K m) (BitString m) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if saltedCBCMACKeyed () k H msg1.val =
                unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val)
            then (1 : ℝ) else 0) := by
  have hlhs : ((2 ^ m : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (2 ^ m : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : SaltedCBCMACDomain Unit K m → BitString m,
        (uniformOracle (SaltedCBCMACDomain Unit K m) (BitString m) H).toReal *
          ((Finset.univ.image fun k : K => saltedCBCMACKeyed () k H msg0.val).card : ℝ) := by
    rw [unsaltedCBCMAC_expected_image_card msg0]
    ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun k : K => saltedCBCMACKeyed () k H msg0.val)
      (fun k _ => saltedCBCMACKeyed () k H msg1.val) (fun _ => 0))
    (by positivity)) ENNReal.toReal_nonneg

/-- **Unsalted CBC-MAC Fixed-Advice Break (UF-CMA).** -/
public theorem succProbability_unsaltedCBCMAC_ufCma_ge {K : Type} {L m S : ℕ}
    [Fintype K] [Nonempty K]
    {msg0 msg1 : BoundedMsg L m} (hne : msg0 ≠ msg1) (hS : m * 2 ^ m ≤ S) :
    ((2 ^ m : ℝ) / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 ^ m : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedCBCMACUfCmaGame (Salt := Unit) 1
        (unsaltedCBCMACTableAdversary (K := K) msg0 msg1 hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedCBCMACDomain Unit K m) := inferInstance
  have hwin (H : SaltedCBCMACDomain Unit K m → BitString m) :
      Pr[(saltedCBCMACUfCmaExp 1 ((unsaltedCBCMACTableAdversary (K := K) msg0 msg1 hS).online
        ((unsaltedCBCMACTableAdversary (K := K) msg0 msg1 hS).preprocess H))).run
        fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if saltedCBCMACKeyed () k H msg1.val =
              unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val)
          then (1 : ℝ) else 0 := by
    have hrun (k : K) :
        Pr[(saltedCBCMACUfCmaLoop () k
          ((unsaltedCBCMACTableAdversary (K := K) msg0 msg1 hS).online
            ((unsaltedCBCMACTableAdversary (K := K) msg0 msg1 hS).preprocess H)) 1 [] none).run
          fun x => pure (H x)] =
          if saltedCBCMACKeyed () k H msg1.val =
              unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val)
          then (1 : ℝ) else 0 := by
      unfold saltedCBCMACUfCmaLoop unsaltedCBCMACTableAdversary
      dsimp only
      simp only [run_bind]
      unfold saltedCBCMACUfCmaLoop
      rw [Function.leftInverse_invFun (unsaltedCBCMACEmb hS).injective
        (unsaltedCBCMACTable msg0 msg1 H)]
      by_cases h : saltedCBCMACKeyed () k H msg1.val =
          unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val) <;>
        simp [h, hne.symm, run_bind, saltedCBCMACQuery_run]
    unfold saltedCBCMACUfCmaExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun,
      ← Finset.mul_sum]
  rw [Game.coe_succProbability, saltedCBCMACUfCmaGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [hwin]
  exact unsaltedCBCMAC_avg_hit_ge msg0 msg1

private theorem unsaltedCBCMACPrf_real_win {K : Type} {L m S : ℕ}
    [Fintype K] [Nonempty K] {msg0 msg1 : BoundedMsg L m}
    (hne : msg0 ≠ msg1) (hS : m * 2 ^ m ≤ S)
    (H : SaltedCBCMACDomain Unit K m → BitString m) :
    Pr[(saltedCBCMACPrfRealExp 2 ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).online
      ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).preprocess H))).run
      fun x => pure (H x)] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if saltedCBCMACKeyed () k H msg1.val =
            unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val)
        then (1 : ℝ) else 0 := by
  classical
  have hrun (k : K) :
      Pr[(saltedCBCMACPrfRealLoop () k
        ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).online
          ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).preprocess H)) 2 [] none).run
        fun x => pure (H x)] =
        if saltedCBCMACKeyed () k H msg1.val =
            unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val)
        then (1 : ℝ) else 0 := by
    have hlk : ([(msg0, saltedCBCMACKeyed () k H msg0.val)].lookup msg1) = none := by
      simp [List.lookup_cons, show (msg1 == msg0) = false from beq_false_of_ne hne.symm]
    rw [saltedCBCMACPrfRealLoop]
    simp only [unsaltedCBCMACPrfAdversary, run_bind, pure_bind, List.lookup_nil,
      saltedCBCMACQuery_run]
    rw [saltedCBCMACPrfRealLoop]
    simp only [hlk, run_bind, pure_bind, saltedCBCMACQuery_run, saltedCBCMACPrfRealLoop]
    rw [Function.leftInverse_invFun (unsaltedCBCMACEmb hS).injective
      (unsaltedCBCMACTable msg0 msg1 H)]
    by_cases h : saltedCBCMACKeyed () k H msg1.val =
        unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val) <;> simp [h]
  unfold saltedCBCMACPrfRealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun,
    ← Finset.mul_sum]

private theorem unsaltedCBCMACPrf_ideal_win {K : Type} {L m S : ℕ}
    {msg0 msg1 : BoundedMsg L m}
    (hne : msg0 ≠ msg1) (hS : m * 2 ^ m ≤ S)
    (H : SaltedCBCMACDomain Unit K m → BitString m) :
    Pr[(saltedCBCMACPrfIdealExp 2 ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).online
      ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).preprocess H))).run
      fun x => pure (H x)] = 1 / (2 ^ m : ℝ) := by
  classical
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by simp [BitString]
  unfold saltedCBCMACPrfIdealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [saltedCBCMACPrfIdealLoop]
  simp only [unsaltedCBCMACPrfAdversary, run_bind, run_sample, pure_bind, List.lookup_nil,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard]
  have hinner (t0 : BitString m) :
      Pr[(saltedCBCMACPrfIdealLoop ()
        ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).online
          ((unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS).preprocess H))
        1 [(msg0, t0)] (some (none, t0))).run fun x => pure (H x)] = 1 / (2 ^ m : ℝ) := by
    have hlk : ([(msg0, t0)].lookup msg1) = none := by
      simp [List.lookup_cons, show (msg1 == msg0) = false from beq_false_of_ne hne.symm]
    rw [saltedCBCMACPrfIdealLoop]
    simp only [unsaltedCBCMACPrfAdversary, hlk, run_bind, run_sample, pure_bind,
      saltedCBCMACPrfIdealLoop, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard]
    simp [apply_ite ENNReal.toReal, one_div]
  dsimp only [unsaltedCBCMACPrfAdversary] at hinner
  rw [Finset.sum_congr rfl fun t0 _ => hinner t0, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  field_simp [(by positivity : (0 : ℝ) < 2 ^ m).ne']

/-- **Unsalted CBC-MAC Fixed-Advice Break (PRF).** -/
public theorem advantage_unsaltedCBCMAC_prf_ge {K : Type} {L m S : ℕ}
    [Fintype K] [Nonempty K]
    {msg0 msg1 : BoundedMsg L m} (hne : msg0 ≠ msg1) (hS : m * 2 ^ m ≤ S) :
    ((2 ^ m : ℝ) / (Fintype.card K : ℝ)) * (1 - (1 - 1 / (2 ^ m : ℝ)) ^ Fintype.card K) -
        1 / (2 ^ m : ℝ) ≤
      (Game.advantage
        (saltedCBCMACPrfRealGame (Salt := Unit) 2
          (unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS))
        (saltedCBCMACPrfIdealGame (Salt := Unit) 2
          (unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedCBCMACDomain Unit K m) := inferInstance
  have hreal_eq : (Game.succProbability (saltedCBCMACPrfRealGame (Salt := Unit) 2
      (unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS)) : ℝ) =
      ∑ H : SaltedCBCMACDomain Unit K m → BitString m,
        (uniformOracle (SaltedCBCMACDomain Unit K m) (BitString m) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if saltedCBCMACKeyed () k H msg1.val =
                unsaltedCBCMACTable msg0 msg1 H (saltedCBCMACKeyed () k H msg0.val)
            then (1 : ℝ) else 0) := by
    rw [Game.coe_succProbability, saltedCBCMACPrfRealGame, airomGame_congr_decEq _ d, airomGame,
      Probability.PMF.bind_apply_toReal]
    simp_rw [unsaltedCBCMACPrf_real_win hne hS]
  have hideal_eq : (Game.succProbability (saltedCBCMACPrfIdealGame (Salt := Unit) 2
      (unsaltedCBCMACPrfAdversary (K := K) msg0 msg1 hS)) : ℝ) = 1 / (2 ^ m : ℝ) := by
    rw [Game.coe_succProbability, saltedCBCMACPrfIdealGame, airomGame_congr_decEq _ d, airomGame,
      Probability.PMF.bind_apply_toReal]
    simp_rw [unsaltedCBCMACPrf_ideal_win hne hS, ← Finset.sum_mul,
      Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage, hreal_eq, hideal_eq]
  exact (sub_le_sub_right (unsaltedCBCMAC_avg_hit_ge msg0 msg1) _).trans (le_abs_self _)

private theorem salted_cbcmac_prf_sep_lt {State : Type}
    (A : SaltedCBCMACPrfAdversary (BitString 30) (BitString 3) State 2 8 2048)
    (hA : A.IsQueryBounded 0) :
    (Game.advantage (saltedCBCMACPrfRealGame 2 A) (saltedCBCMACPrfIdealGame 2 A) : ℝ) < 1 / 4 := by
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := by rw [BitString.card]
  have hK : Fintype.card (BitString 3) = 8 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have h2_20 : (2 : ℝ) ^ 20 = 1024 ^ 2 := by
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by
    rw [show (30 : ℕ) = 10 * 3 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hb := airom_saltedCBCMAC_prf_le (q := 2) (T := 0) (P := 2 ^ 20) (slack := 8)
    A hA (by norm_num) (by norm_num)
  rw [hSalt, hK, h2pow] at hb
  have hterm : 2 * Real.log 2 * ((2048 : ℝ) + 8) * (((2 + 1) * 0 + 2 * (2 + 1) : ℕ) : ℝ) /
      ((2 ^ 20 : ℕ) : ℝ) ≤ 2 * 1 * (2048 + 8) * 6 / (2 ^ 20 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog2
      (by positivity : (0 : ℝ) ≤ 2 * ((2048 : ℝ) + 8) * 6 / (2 ^ 20 : ℝ))
    cast_linarith
  have hnum : ((2 ^ 20 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
      (((2 + 1) * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) +
      (((2 : ℕ).choose 2 : ℕ) : ℝ) * (3 * (2 : ℝ) ^ 2) / (2 ^ 8 : ℝ) +
      2 * 1 * (2048 + 8) * 6 / (2 ^ 20 : ℝ) + 1 / 256 < 1 / 4 := by
    norm_num [Nat.cast_pow, h2_20, h2_30]
  linarith

/-- **Salted vs. Unsalted Multi-Block CBC-MAC Separation Witness.** On `m = 8`, `L = 2` (two-block
messages `[0, 0]` vs. `[1, 0]`), `K = BitString 3`, `S = 2048`, and `T = 0`: unsalted
(`Salt = Unit`) CBC-MAC suffers both UF-CMA forgery probability and PRF distinguishing advantage
at least `1 / 2`, whereas every `(2048, 0)`-`AI-ROM` adversary against salted CBC-MAC with
`Salt = BitString 30` achieves both strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_cbcmac_separation :
    (∃ (msg0 msg1 : BoundedMsg 2 8) (hS : 8 * 2 ^ 8 ≤ 2048),
      msg0 ≠ msg1 ∧
      (unsaltedCBCMACTableAdversary (K := BitString 3) msg0 msg1 hS).IsQueryBounded 0 ∧
      (unsaltedCBCMACPrfAdversary (K := BitString 3) msg0 msg1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedCBCMACUfCmaGame (Salt := Unit) 1
        (unsaltedCBCMACTableAdversary (K := BitString 3) msg0 msg1 hS)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedCBCMACPrfRealGame (Salt := Unit) 2
          (unsaltedCBCMACPrfAdversary (K := BitString 3) msg0 msg1 hS))
        (saltedCBCMACPrfIdealGame (Salt := Unit) 2
          (unsaltedCBCMACPrfAdversary (K := BitString 3) msg0 msg1 hS)) : ℝ)) ∧
    (∀ {State : Type} (A : SaltedCBCMACUfAdversary (BitString 30) (BitString 3) State 2 8 2048),
      A.IsQueryBounded 0 → (Game.succProbability (saltedCBCMACUfCmaGame 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type} (A : SaltedCBCMACPrfAdversary (BitString 30) (BitString 3) State 2 8 2048),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCBCMACPrfRealGame 2 A)
        (saltedCBCMACPrfIdealGame 2 A) : ℝ) < 1 / 4) := by
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := by rw [BitString.card]
  have hK : Fintype.card (BitString 3) = 8 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by
    rw [show (30 : ℕ) = 10 * 3 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  refine ⟨?_, ?_, fun A hA => salted_cbcmac_prf_sep_lt A hA⟩
  · let msg0 : BoundedMsg 2 8 := ⟨[fun _ => false, fun _ => false], by simp⟩
    let msg1 : BoundedMsg 2 8 := ⟨[fun _ => true, fun _ => false], by simp⟩
    have hne : msg0 ≠ msg1 := fun h => by
      have := congrArg (fun x => x.val.head?.map (fun w => w ⟨0, by norm_num⟩)) h
      simp [msg0, msg1] at this
    have hS : 8 * 2 ^ 8 ≤ 2048 := by norm_num
    have hnum_uf : (1 / 2 : ℝ) ≤ (2 ^ 8 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 8) ^ 8) := by norm_num
    have hnum_prf : (1 / 2 : ℝ) ≤
        (2 ^ 8 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 8) ^ 8) - 1 / 2 ^ 8 := by norm_num
    exact ⟨msg0, msg1, hS, hne,
      unsaltedCBCMACTableAdversary_isQueryBounded msg0 msg1 hS,
      unsaltedCBCMACPrfAdversary_isQueryBounded msg0 msg1 hS,
      hnum_uf.trans (by
        simpa [hK] using succProbability_unsaltedCBCMAC_ufCma_ge (K := BitString 3) hne hS),
      hnum_prf.trans (by
        simpa [hK] using advantage_unsaltedCBCMAC_prf_ge (K := BitString 3) hne hS)⟩
  · intro State A hA
    have hb := airom_saltedCBCMAC_ufCma_le_two (q := 1) (T := 0) (P := 12336) (slack := 8)
      A hA (by norm_num) (by norm_num)
    rw [hSalt, hK, h2pow] at hb
    refine lt_of_le_of_lt hb ?_
    norm_num [Nat.cast_pow, h2_30]

/-! ### Non-vacuity witnesses -/

private example :
    letI : DecidableEq (BitString 12) := inferInstance
    letI : DecidableEq (BitString 6) := inferInstance
    let O : BitFixingOracle (SaltedCBCMACDomain (BitString 12) (BitString 6) 10)
        (BitString 10) 4 :=
      { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ => 0 }
    (Game.advantage
      (bfromGame O (saltedCBCMACPrfRealExp (L := 3) (m := 10) (State := Unit) 2)
        fun _ => pure (.inr true))
      (bfromGame O (saltedCBCMACPrfIdealExp (L := 3) (m := 10) (State := Unit) 2)
        fun _ => pure (.inr true)) : ℝ) ≤ 1 / 8 := by
  have h12 : Fintype.card (BitString 12) = 4096 := by norm_num [BitString.card]
  have h6 : Fintype.card (BitString 6) = 64 := by norm_num [BitString.card]
  let O : BitFixingOracle (SaltedCBCMACDomain (BitString 12) (BitString 6) 10)
      (BitString 10) 4 :=
    { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ => 0 }
  have hb := bfrom_saltedCBCMAC_prf_le (State := Unit) (L := 3) (m := 10) (P := 4) (q := 2) (T := 1)
    O (fun _ => pure (.inr true)) (fun _ => .pure _ 1)
  rw [h12, h6] at hb
  exact hb.trans (by norm_num)

private example :
    letI : DecidableEq (BitString 12) := inferInstance
    letI : DecidableEq (BitString 6) := inferInstance
    let O : BitFixingOracle (SaltedCBCMACDomain (BitString 12) (BitString 6) 10)
        (BitString 10) 4 :=
      { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ => 0 }
    let m0 : BoundedMsg 3 10 := ⟨[0, 0, 0], by simp⟩
    (Game.succProbability (bfromGame O (saltedCBCMACUfCmaExp (State := Unit) 2)
      fun _ => pure (.inr (m0, 0))) : ℝ) ≤ 1 / 4 := by
  have h12 : Fintype.card (BitString 12) = 4096 := by norm_num [BitString.card]
  have h6 : Fintype.card (BitString 6) = 64 := by norm_num [BitString.card]
  let O : BitFixingOracle (SaltedCBCMACDomain (BitString 12) (BitString 6) 10)
      (BitString 10) 4 :=
    { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ => 0 }
  let m0 : BoundedMsg 3 10 := ⟨[0, 0, 0], by simp⟩
  have hb := bfrom_saltedCBCMAC_ufCma_le (State := Unit) (L := 3) (m := 10) (P := 4) (q := 2)
    (T := 1)
    O (fun _ => pure (.inr (m0, 0))) (fun _ => .pure _ 1)
  rw [h12, h6] at hb
  exact hb.trans (by norm_num)

end Cslib.Crypto.AIROM
