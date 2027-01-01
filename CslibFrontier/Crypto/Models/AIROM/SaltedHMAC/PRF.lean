/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.Composition
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Nested Domain-Separated HMAC

This module proves adaptive `q`-query PRF distinguishing bounds for single-key salted nested
domain-separated HMAC `H(a, true, k, Sum.inl (H(a, false, k, Sum.inr m)))` in both `(P, T)`-
`BF-ROM` and `(S, T)`-`AI-ROM`, together with a balanced square-root bound and an asymptotic
`Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedHMAC.bfrom_saltedHmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |Tag|` for all `P, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le_sqrt`: balanced square-root `AI-ROM` bound
  valid for all `S, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedHMAC.negligible_airom_saltedHmacPRF`: asymptotic `Negligible` PRF
  security for polynomially bounded `(q, T)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `2 ^ n <= |Tag n|`.
-/

namespace Cslib.Crypto.AIROM.SaltedHMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key-Hit Decoupling and `BF-ROM` PRF Bound -/

section BFROM

variable {Salt K M Tag State : Type}

private def hmacEmb (a : Salt) (k : K) : M ⊕ Tag → Salt × Bool × K × (Tag ⊕ M)
  | Sum.inl m => (a, false, k, Sum.inr m)
  | Sum.inr t => (a, true, k, Sum.inl t)

private theorem hmacEmb_injective (a : Salt) (k : K) :
    Function.Injective (hmacEmb (M := M) (Tag := Tag) a k) := by
  rintro (m₁ | t₁) (m₂ | t₂) h <;> cases h <;> rfl

private theorem eval_realLoop_extend_eq_pure (a : Salt) (k : K)
    (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (f : M ⊕ Tag → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      let H := Function.extend (hmacEmb a k) f H₀
      ProbComp.eval ((saltedHmacRealLoop a k B r st).run fun x => pure (H x)) =
        ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B r st).run
          fun x => pure (H x))
  | 0, _ => by
    rw [saltedHmacRealLoop, hmacLoop, hmacLoop, AdaptivePRF.saltedPrfLoop,
      AdaptivePRF.saltedPrfLoop]
  | r' + 1, st => by
    have hf := (hmacEmb_injective (M := M) (Tag := Tag) a k).extend_apply f H₀
    simp only [Sum.forall, hmacEmb] at hf
    dsimp only
    rw [saltedHmacRealLoop, hmacLoop, hmacLoop, AdaptivePRF.saltedPrfLoop,
      AdaptivePRF.saltedPrfLoop]
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      simpa [saltedHmacRealLoop, saltedHmacEvalM, hmacLoop, run_bind, run_query, run_pure,
        hf.1, hf.2] using
        eval_realLoop_extend_eq_pure a k H₀ f B r' (some (p.2, f (Sum.inr (f (Sum.inl p.1)))))

private theorem adv_hmac_extend_pw_le [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (f : M ⊕ Tag → Tag)
    (prog : ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool) :
    let bad (x : Salt × Bool × K × (Tag ⊕ M)) (_ : Tag) : Bool := decide (x.1 = a ∧ x.2.2.1 = k)
    (Game.advantage
      (ProbComp.eval (prog.run fun x => pure (Function.extend (hmacEmb a k) f H₀ x)))
      (ProbComp.eval (prog.run fun x => pure (H₀ x))) : ℝ≥0∞) ≤
      ((ProbComp.eval (prog.runLog fun x => pure (H₀ x))).map
        fun z => z.2.any fun p => bad p.1 p.2) true := by
  intro bad
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (H₀ x))
    (fun x => PMF.pure (Function.extend (hmacEmb a k) f H₀ x)) bad fun x _ hx => by
      rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => by
        cases y <;> subst hy <;> simp [hmacEmb, bad] at hx]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun x => PMF.pure (H₀ x)) = fun x => ProbComp.eval (pure (H₀ x)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (H₀ x)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem avg_adv_hmac_extend_le [Fintype K] [Nonempty K] {q T : ℕ}
    (a : Salt) (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (f : M ⊕ Tag → Tag)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ k : K, (PMF.uniformOfFintype K) k *
      (Game.advantage
        (ProbComp.eval ((saltedHmacRealLoop a k B q none).run
          fun x => pure (Function.extend (hmacEmb a k) f H₀ x)))
        (ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none).run
          fun x => pure (H₀ x))) : ℝ≥0∞)) ≤
      (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  classical
  let prog := hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none
  have hq : prog.IsQueryBounded ((q + 1) * T) := by
    simpa using isQueryBounded_hmacLoop (cf := 0) a (fun _ => .pure _ 0) hB q none
  refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (eval_realLoop_extend_eq_pure a k H₀ f B q none ▸
      adv_hmac_extend_pw_le a k H₀ f prog) zero_le).trans ?_
  rw [← (tsum_fintype _ : (∑' k : K, _) = _), ← PMF.bind_apply]
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le
    (ProbComp.eval (prog.runLog fun x => pure (H₀ x))) _ _ fun z hz =>
    (MeasureTheory.measure_mono fun k hk => by
      obtain ⟨p, hp, ha, hk'⟩ : ∃ p ∈ z.2, p.1.1 = a ∧ p.1.2.2.1 = k := by simpa using hk
      exact List.mem_filterMap.mpr ⟨p, hp, by simp [ha, hk']⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le
      (z.2.filterMap fun p => if p.1.1 = a then some p.1.2.2.1 else none)).trans
      (mul_le_mul_left (Nat.cast_le.mpr
        ((List.length_filterMap_le ..).trans (hq.length_runLog_le _ z hz))) _))).trans_eq
    (by simp [div_eq_mul_inv])

private theorem avg_decouple_salt_le {P q T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    Game.advantage
      ((PMF.uniformOfFintype K).bind fun k => O.toPMF.bind fun H =>
        ProbComp.eval ((saltedHmacRealLoop a k B q none).run fun x => pure (H x)))
      (O.toPMF.bind fun H₀ => (uniformOracle (M ⊕ Tag) Tag).bind fun f =>
        ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none).run
          fun x => pure (H₀ x))) ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1).card : ℝ≥0) / Fintype.card K +
        (((q + 1) * T : ℕ) : ℝ≥0) / Fintype.card K := by
  let μ := O.toPMF.bind fun H₀ => (uniformOracle (M ⊕ Tag) Tag).map fun f => (H₀, f)
  let g0 (p : (Salt × Bool × K × (Tag ⊕ M) → Tag) × (M ⊕ Tag → Tag)) (k : K) : Game :=
    ProbComp.eval ((saltedHmacRealLoop a k B q none).run fun x =>
      pure (Function.extend (hmacEmb a k) p.2 p.1 x))
  let g1p (p : (Salt × Bool × K × (Tag ⊕ M) → Tag) × (M ⊕ Tag → Tag)) : Game :=
    ProbComp.eval ((hmacLoop a (fun m => pure (p.2 (Sum.inr (p.2 (Sum.inl m))))) B q none).run
      fun x => pure (p.1 x))
  simp only [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_natCast,
    ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K : ℝ≥0) ≠ 0)]
  rw [← PMF.bind_const (PMF.uniformOfFintype K) (O.toPMF.bind _)]
  refine ((Game.coe_advantage_bind_le_tsum _ _ _).trans_eq (tsum_fintype _)).trans ?_
  rw [← Finset.sum_sdiff (Finset.subset_univ
    ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1)), add_comm]
  refine add_le_add ((Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)) zero_le).trans_eq
      (by simp [PMF.uniformOfFintype_apply, div_eq_mul_inv])) ?_
  refine (Finset.sum_le_sum (g := fun k => (PMF.uniformOfFintype K) k *
      ∑ p, μ p * (Game.advantage (g0 p k) (g1p p) : ℝ≥0∞)) fun k hk =>
    mul_le_mul_of_nonneg_left (by
      rw [← O.toPMF_bind_bind_extend (e := hmacEmb a k) (hmacEmb_injective a k) fun r hr =>
        (Finset.mem_sdiff.mp hk).2 <| by
          cases r <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hr, rfl⟩, rfl⟩,
        show O.toPMF.bind (fun H₀ => (uniformOracle (M ⊕ Tag) Tag).bind fun f => g0 (H₀, f) k) =
          μ.bind fun p => g0 p k by simp [μ, pmf_norm],
        show O.toPMF.bind (fun H₀ => (uniformOracle (M ⊕ Tag) Tag).bind fun f => g1p (H₀, f)) =
          μ.bind g1p by simp [μ, pmf_norm]]
      exact (Game.coe_advantage_bind_le_tsum μ _ _).trans_eq (tsum_fintype _)) zero_le).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le).trans ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun p _ => by
    simp_rw [mul_left_comm ((PMF.uniformOfFintype K) _) (μ p), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (avg_adv_hmac_extend_le a p.1 p.2 hB) zero_le).trans_eq
    (by rw [← Finset.sum_mul, (tsum_fintype μ).symm.trans μ.tsum_coe, one_mul])

/-- **BF-ROM Salted Nested HMAC PRF Bound.** Holds unconditionally for all `P, q, T : Nat`
(including `P = 0`, `q = 0`, and `T = 0`). -/
public theorem bfrom_saltedHmacPRF_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {P q T : ℕ} (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedHmacRealExp q) B)
      (bfromGame O (saltedHmacRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) := by
  let gHyb : Game := (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H₀ =>
    (uniformOracle (M ⊕ Tag) Tag).bind fun f =>
      ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none).run
        fun x => pure (H₀ x))
  refine (NNReal.coe_le_coe.mpr (Game.advantage_triangle _ gHyb _)).trans ?_
  rw [NNReal.coe_add]
  refine add_le_add ?_ ?_
  · rw [show bfromGame O (saltedHmacRealExp q) B = (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype K).bind fun k => O.toPMF.bind fun H =>
          ProbComp.eval ((saltedHmacRealLoop a k B q none).run fun x => pure (H x)) by
      simp only [saltedHmacRealExp, AdaptivePRF.saltedPrfRealExperiment, saltedHmacRealLoop,
        hmacLoop, bfromGame, evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      exact (PMF.bind_comm ..).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..))]
    refine (NNReal.coe_le_coe.mpr ((Game.advantage_bind_uniformOfFintype_le_avg _ _).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
        avg_decouple_salt_le (q := q) O a B hB) zero_le))).trans ?_
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, add_div, div_div, mul_comm (Fintype.card K : ℝ),
      mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := Salt))]
    gcongr
    exact_mod_cast ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le
  · rw [show bfromGame O (saltedHmacRandExp q) B = (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H₀ => (uniformOracle M Tag).bind fun rf =>
          ProbComp.eval ((saltedHmacRandLoop a rf B q none).run fun x => pure (H₀ x)) by
      simp only [saltedHmacRandExp, AdaptivePRF.saltedPrfRandExperiment, saltedHmacRandLoop,
        hmacLoop, bfromGame, evalAgainstOracle, uniformOracle, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      exact PMF.bind_comm ..]
    refine Game.advantage_bind_le (PMF.uniformOfFintype Salt) _ _ fun a =>
      Game.advantage_bind_le O.toPMF _ _ fun H₀ => ?_
    rw [AdaptivePRF.uniformOracle_sum_split]
    have hspec := AdaptivePRF.compilePrfLoop_spec H₀ a B q none
    simp_rw [Sum.elim_inl, Sum.elim_inr, saltedHmacRandLoop, hmacLoop, hspec.2]
    simpa only [id_eq] using
      advantage_compose_twoUniversal_le (uniformOracle M Tag) id
        isTwoUniversal_uniformOracle_id _ hspec.1

end BFROM

/-! ### `AI-ROM` and Asymptotic PRF Bounds -/

section AIROM

variable {Salt K M Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- **AI-ROM Salted Nested HMAC PRF Bound.** Valid for all `P >= 1` and `slack > 0`. -/
public theorem airom_saltedHmacPRF_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHmacRealGame q A) (saltedHmacRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedHmacRealExp q) (saltedHmacRandExp q)
    (fun _ hB => isQueryBounded_saltedHmacRealExp hB)
    (fun _ hB => (isQueryBounded_saltedHmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedHmacPRF_le O (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` Salted Nested HMAC PRF Bound.** Valid for all `S, q, T : Nat`
and `slack > 0`. -/
public theorem airom_saltedHmacPRF_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedHmacRealGame q A) (saltedHmacRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedHmacRealGame q A) (saltedHmacRandGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedHmacPRF_le (q := q) (P := P) A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

end AIROM

/-- **Asymptotic `AI-ROM` Salted Nested HMAC PRF Security.** Accepts canonical `n`-bit parameters
`Salt n = K n = Tag n = BitString n` with `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedHmacPRF
    {Salt K M Tag State : ℕ → Type} {S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)] [∀ n, DecidableEq (Tag n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hTag : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Tag n))
    (A : ∀ n, AIROMAdversary (Salt n × Bool × K n × (Tag n ⊕ M n)) (Tag n) (S n)
      (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedHmacRealGame (q n) (A n))
      (saltedHmacRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + 2 * q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add ((PolynomiallyBounded.const 2).mul hq)
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedHmacRealGame (q n) (A n))
        (saltedHmacRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hTag] with n hKn hTn
    exact AdaptivePRF.airom_prf_asymp_step Fintype.card_pos hKn hTn
      (airom_saltedHmacPRF_le_sqrt (q := q n) (A n) (hA n)
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedHMAC
