/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-Query (`T = 0`) Blind-MAC Bound for Salted Threshold Signatures

Proves the unconditional `T = 0` `BF-ROM` unforgeability bound
`P / |Salt| + 1 / |G0|` for adaptive `q`-partial-signing-query salted threshold signatures via
`ProbOracleComp.eval_run_eq_of_isQueryBounded_zero` and `SaltedSlice.cylinderAcc_blindMacLoop_le`.
Used by `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Reduction` to discharge the `T = 0`
boundary cleanly without any co-CDH term.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdSig.bfrom_saltedThresh_zero_le`: concrete `(P, 0)`-`BF-ROM`
  bound `P / |Salt| + 1 / |G0|`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal ENNReal Probability

section ZeroQueries

variable {F Party G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private noncomputable def blindThreshStep (params : Shamir.Params F Party) (I : Finset Party)
    (g₁ : G₁) (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × M → G₀)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    Option ((State × {p : Party // p ∉ I}) × G₀) →
      ProbComp ((M × (State × {p : Party // p ∉ I})) ⊕ (M × G₀))
  | st =>
    let C := Shamir.Feldman.commit params g₁ r (sk : F)
    let corruptShares : I → F := fun i => Shamir.share params r (sk : F) i.val
    let reply := st.map fun ((s, signer), y) => (s, Shamir.share params r (sk : F) signer.val • y)
    (B ⟨C, corruptShares, a, reply⟩).run (fun x => pure (H0 x)) >>= fun
      | .forge m sig => pure (.inr (m, (sk : F)⁻¹ • sig.elem))
      | .sign signer m st' => pure (.inl (m, (st', signer)))

private theorem pair_eq_iff_inv_smul {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔ (sk : F)⁻¹ • σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff]
  exact ⟨fun heq => by rw [heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul],
    fun heq => by rw [← heq, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]⟩

private theorem prob_threshLoop_zero_le_blindMac [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₀] [DecidableEq Gₜ] (params : Shamir.Params F Party) (I : Finset Party)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × M → G₀) (h : M → G₀)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (log : List M) (st : Option ((State × {p : Party // p ∉ I}) × G₀)),
      Pr[(saltedThreshLoop params I pair g₁ (sk : F) r a B rem log
          (st.map fun ((s, signer), y) => (s, Shamir.share params r (sk : F) signer.val • y))).run
          fun x => pure (plantSlice a H0 h x)] ≤
        Pr[(blindMacLoop (blindThreshStep params I g₁ sk r a H0 B) rem log st).run
          fun m => pure (h m)]
  | rem, log, st => by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [saltedThreshLoop, blindMacLoop, blindThreshStep, run_bind, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      eval_run_eq_of_isQueryBounded_zero (hB _) (plantSlice a H0 h) H0, PMF.bind_bind,
      PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m sig =>
      simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
        plantSlice, ↓reduceIte, Shamir.Feldman.commit_zero, pair_eq_iff_inv_smul hpair sk]
      by_cases hwin : m ∉ log ∧ sig.salt = a ∧ (sk : F)⁻¹ • sig.elem = h m
      · rw [decide_eq_true hwin, decide_eq_true ⟨hwin.1, hwin.2.2.symm⟩]
      · rw [decide_eq_false hwin]
        simp
    | sign signer m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
      | succ rem' =>
        simp only [run_bind, run_query, pure_bind, ProbComp.eval_pure, PMF.pure_bind, plantSlice,
          ↓reduceIte]
        have ih := prob_threshLoop_zero_le_blindMac params I hpair sk r a H0 h hB rem' (m :: log)
          (some ((st', signer), h m))
        exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ih

private theorem bfrom_saltedThresh_zero_salt_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G₀] [DecidableEq Gₜ] {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) (sk : Fˣ) (r : Shamir.Randomness params) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H : Salt × M → G₀, (O.toPMF H).toReal *
        Pr[(saltedThreshLoop params I pair g₁ (sk : F) r a B q [] none).run
          fun x => pure (H x)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hterm (a : Salt) : ∑ H : Salt × M → G₀, (O.toPMF H).toReal *
        Pr[(saltedThreshLoop params I pair g₁ (sk : F) r a B q [] none).run
          fun x => pure (H x)] ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card G₀ : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : ∑ H : Salt × M → G₀, (O.toPMF H).toReal *
          Pr[(saltedThreshLoop params I pair g₁ (sk : F) r a B q [] none).run
            fun x => pure (H x)] ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      linarith [show (0 : ℝ) ≤ 1 / (Fintype.card G₀ : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      have hres := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (O.toPMF_bind_bind_extend (e := fun m : M => (a, m))
          (fun _ _ h => by simpa using h)
          (fun m hm => ha (Finset.mem_image.mpr ⟨(a, m), hm, rfl⟩))
          fun H => ProbComp.eval
            ((saltedThreshLoop params I pair g₁ (sk : F) r a B q [] none).run
              fun x => pure (H x))).symm
      simp_rw [extend_eq_plantSlice, Probability.PMF.bind_apply_toReal] at hres
      rw [hres]
      refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal,
          one_mul])
      refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (prob_threshLoop_zero_le_blindMac params I hpair sk r a H0 h hB q [] none)
        ENNReal.toReal_nonneg).trans ?_
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        List.toFinset_nil, Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le (blindThreshStep params I g₁ sk r a H0 B) q [] none (fun _ => 0)
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

/-- **Zero-Query (`T = 0`) BF-ROM Salted Threshold Signature Bound.** Any `0`-RO-query adaptive
`q`-partial-signing-query adversary forges with probability at most `P / |Salt| + 1 / |G0|`
against any `P`-bit-fixing oracle `O` (with no co-CDH term). -/
public theorem bfrom_saltedThresh_zero_le [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [DecidableEq Gₜ] {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedThreshExp params I pair g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  have hsplit : (Game.succProbability (bfromGame O (saltedThreshExp params I pair g₁ q) B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ *
        ∑ r : Shamir.Randomness params, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ H : Salt × M → G₀, (O.toPMF H).toReal *
            Pr[(saltedThreshLoop params I pair g₁ (sk : F) r a B q [] none).run
              fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedThreshExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sk _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by
        ring))
  have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
  have hRne : (Fintype.card (Shamir.Randomness params) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Shamir.Randomness params)
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
      bfrom_saltedThresh_zero_salt_le params I hpair O hB sk r) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hRne,
        one_mul])) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]

end ZeroQueries

end Cslib.Crypto.AIROM.SaltedThresholdSig
