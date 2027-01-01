/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Nested Domain-Separated HMAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for single-key salted nested domain-separated HMAC in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM` via a PRF-to-MAC reduction from `bfrom_saltedHmacPRF_le`, together with an
asymptotic `Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedHMAC.bfrom_saltedHmacMac_le`: unconditional `(P, T)`-`BF-ROM` EUF-CMA
  bound `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 / |Tag| + 1 / |Tag|`.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacMac_le_two`: multiplicative-factor-2 `AI-ROM`
  bound when `(S + slack) * ((q + 1) * (T + 2)) <= P`.
* `Cslib.Crypto.AIROM.SaltedHMAC.negligible_airom_saltedHmacMac`: asymptotic `Negligible` EUF-CMA
  security for polynomially bounded `(q, T)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `2 ^ n <= |Tag n|`.
-/

namespace Cslib.Crypto.AIROM.SaltedHMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### PRF-to-MAC Reduction -/

section Reduction

variable {Salt K M Tag State : Type}

private abbrev MacPrfState (M Tag State : Type) : Type :=
  (ℕ × List M × State) ⊕ (List M × M × Tag)

private noncomputable def macLoopWith [DecidableEq M] [DecidableEq Tag] (a : Salt)
    (f : M → ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    ℕ → List M → Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, t) =>
      let t' ← f m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        macLoopWith a f B r' (m :: log) (some (st', t))

private noncomputable def macToPrfAdv [DecidableEq M] [DecidableEq Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    Salt × Option (MacPrfState M Tag State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
        ((M × MacPrfState M Tag State) ⊕ Bool)
  | (_, some (Sum.inr (log, m, t), t')) => pure (Sum.inr (decide (m ∉ log ∧ t' = t)))
  | (a, none) => do
    match ← B (a, none) with
    | Sum.inr (m, t) => return Sum.inl (m, Sum.inr ([], m, t))
    | Sum.inl (m, st') =>
      match q with
      | 0 => return Sum.inr false
      | q' + 1 => return Sum.inl (m, Sum.inl (q', [m], st'))
  | (a, some (Sum.inl (r, log, st), t0)) => do
    match ← B (a, some (st, t0)) with
    | Sum.inr (m, t) => return Sum.inl (m, Sum.inr (log, m, t))
    | Sum.inl (m, st') =>
      match r with
      | 0 => return Sum.inr false
      | r' + 1 => return Sum.inl (m, Sum.inl (r', m :: log, st'))

private theorem isQueryBounded_macToPrfAdv [DecidableEq M] [DecidableEq Tag] {T : ℕ} (q : ℕ)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (macToPrfAdv q B c).IsQueryBounded T := by
  rintro ⟨a, _ | ⟨⟨r, log, st⟩ | ⟨log, m, t⟩, t0⟩⟩
  · refine ((hB (a, none)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases q <;> exact .pure _ 0
  · refine ((hB (a, some (st, t0))).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases r <;> exact .pure _ 0
  · exact .pure _ T

private theorem hmacLoop_macToPrfAdv_aux [DecidableEq M] [DecidableEq Tag] (q : ℕ) (a : Salt)
    (f : M → ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : State) (t0 : Tag),
      hmacLoop a f (macToPrfAdv q B) (r + 1) (some (Sum.inl (r, log, st), t0)) =
        macLoopWith a f B r log (some (st, t0))
  | 0, log, st, t0 => by
    unfold hmacLoop macToPrfAdv macLoopWith
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inl _ => simp
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [hmacLoop]
      simp
  | r' + 1, log, st, t0 => by
    unfold hmacLoop macToPrfAdv macLoopWith
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inl p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t => ?_)
      exact hmacLoop_macToPrfAdv_aux q a f B r' (p.1 :: log) p.2 t
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [hmacLoop]
      simp

private theorem hmacLoop_macToPrfAdv_init [DecidableEq M] [DecidableEq Tag] (q : ℕ) (a : Salt)
    (f : M → ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    hmacLoop a f (macToPrfAdv q B) (q + 1) none = macLoopWith a f B q [] none := by
  unfold hmacLoop macToPrfAdv macLoopWith
  simp only [bind_assoc]
  refine congrArg (B (a, none) >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr p =>
    simp only [pure_bind]
    refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
    rw [hmacLoop]
    simp
  | inl p =>
    cases q with
    | zero => simp
    | succ q' =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t => ?_)
      exact hmacLoop_macToPrfAdv_aux (q' + 1) a f B q' [p.1] p.2 t

private theorem saltedHmacMacLoop_eq_macLoopWith [DecidableEq M] [DecidableEq Tag]
    (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      saltedHmacMacLoop a k B r log st =
        macLoopWith a (fun m => do
          let tin ← ProbOracleComp.query (a, false, k, Sum.inr m)
          ProbOracleComp.query (a, true, k, Sum.inl tin)) B r log st
  | r, log, st => by
    unfold saltedHmacMacLoop macLoopWith
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr p => simp
    | inl p =>
      cases r with
      | zero => rfl
      | succ r' =>
        simp only [bind_assoc]
        exact congrArg (_ >>= ·) (funext fun tin =>
          congrArg (_ >>= ·) (funext fun t =>
            saltedHmacMacLoop_eq_macLoopWith a k B r' (p.1 :: log) (some (p.2, t))))

/-! ### Ideal Random-Function MAC Forgery Bound (`<= 1 / |Tag|`) -/

private theorem eval_macLoopWith_rf_eq_blind [DecidableEq M] [DecidableEq Tag]
    (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (a : Salt) (rf : M → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      ProbComp.eval ((macLoopWith a (fun m => pure (rf m)) B r log st).run fun x => pure (H₀ x)) =
        ProbComp.eval ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x)) r log st).run
          fun m => pure (rf m))
  | 0, log, st => by
    unfold macLoopWith blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp <;> rfl
  | r' + 1, log, st => by
    unfold macLoopWith blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr p => rfl
    | inl p =>
      simp only [pure_bind]
      exact eval_macLoopWith_rf_eq_blind H₀ a rf B r' (p.1 :: log) (some (p.2, rf p.1))

end Reduction

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K M Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- **BF-ROM Salted Nested HMAC EUF-CMA Bound.** Derived via PRF-to-MAC reduction from
`bfrom_saltedHmacPRF_le`. Holds unconditionally for all `P, q, T : Nat` (including `P = 0`,
`q = 0`, and `T = 0`). -/
public theorem bfrom_saltedHmacMac_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedHmacMacExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) / (Fintype.card Tag : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  have hreal_eq : bfromGame O (saltedHmacMacExp q) B =
      bfromGame O (saltedHmacRealExp (q + 1)) (macToPrfAdv q B) := by
    simp only [bfromGame, evalAgainstOracle, saltedHmacMacExp, saltedHmacRealExp,
      saltedHmacRealLoop, saltedHmacMacLoop_eq_macLoopWith, hmacLoop_macToPrfAdv_init]
  have hrand_le : (Game.succProbability
      (bfromGame O (saltedHmacRandExp (q + 1)) (macToPrfAdv q B)) : ℝ) ≤
      1 / (Fintype.card Tag : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine Probability.PMF.sum_mul_le O.toPMF _ (1 / (Fintype.card Tag : ℝ)) fun H₀ => ?_
    simp only [saltedHmacRandExp, saltedHmacRandLoop, hmacLoop_macToPrfAdv_init, run_bind,
      run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ => 1 / (Fintype.card Tag : ℝ)) fun a _ => ?_)
        (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)).trans_eq ?_
    · simp_rw [eval_macLoopWith_rf_eq_blind H₀ a _ B q [] none]
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, List.toFinset_nil,
        Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le (fun s => (B (a, s)).run fun x => pure (H₀ x)) q [] none
          (fun _ => Classical.choice ‹Nonempty Tag›)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)), one_mul]
  have hprf := bfrom_saltedHmacPRF_le (q := q + 1) O (macToPrfAdv q B)
    (isQueryBounded_macToPrfAdv q hB)
  rw [Game.coe_advantage] at hprf
  rw [hreal_eq]
  linarith [(le_abs_self _).trans hprf, hrand_le]

/-- **AI-ROM Salted Nested HMAC EUF-CMA Bound.** Valid for all `P >= 1` and `slack > 0`. -/
public theorem airom_saltedHmacMac_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedHmacMacGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (Fintype.card Tag : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedHmacMacExp q) (fun _ hB => isQueryBounded_saltedHmacMacExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedHmacMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Nested HMAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 2) <= P`.** -/
public theorem airom_saltedHmacMac_le_two {S q T P : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHmacMacGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (Fintype.card Tag : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + 2) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hexp_le :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
      _ = 2 := Real.exp_log two_pos
  exact (airom_saltedHmacMac_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

end MainBounds

private theorem mac_negl_step {Salt K M Tag State : Type} {S q T n : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (hKn : 2 ^ n ≤ Fintype.card K) (hTn : 2 ^ n ≤ Fintype.card Tag)
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedHmacMacGame q A) : ℝ) ≤
      (2 * ((q + 1) * (T + 2)) : ℕ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      (2 * ((q + 1) * (T + 2) * (n + 1) + (q + 2) * T + (q + 1) * (q + 1) + 1) : ℕ) /
        (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P : ℕ := (S + (n + 1)) * ((q + 1) * (T + 2))
  have hb := airom_saltedHmacMac_le_two A hA (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (P := P) (by
      dsimp only [P]
      push_cast
      rfl)
  have hSK_ge : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((q + 1) * (T + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (((q + 1) * (T + 2) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [show (P : ℝ) = (((q + 1) * (T + 2) : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      dsimp only [P]
      push_cast
      ring, mul_div_assoc, add_div, mul_add, mul_div_assoc]
    gcongr
  have ht2 : (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hKn
  have hch : (q + 1).choose 2 ≤ (q + 1) * (q + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : ((q + 1).choose 2 : ℝ) / (Fintype.card Tag : ℝ) ≤
      (((q + 1) * (q + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hTn))
  have ht4 : 1 / (Fintype.card Tag : ℝ) ≤ 1 / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hTn
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  push_cast at hb ht1 ht2 ht3 ⊢
  linarith [ht1, ht2, ht3, ht4, show (2 : ℝ) * (((q : ℝ) + 1) * ((T : ℝ) + 2) *
      ((n : ℝ) + 1) + ((q : ℝ) + 2) * (T : ℝ) + ((q : ℝ) + 1) * ((q : ℝ) + 1) + 1) /
      (2 : ℝ) ^ n = 2 * (((q : ℝ) + 1) * ((T : ℝ) + 2) * ((n : ℝ) + 1) / (2 : ℝ) ^ n +
        ((q : ℝ) + 2) * (T : ℝ) / (2 : ℝ) ^ n +
        ((q : ℝ) + 1) * ((q : ℝ) + 1) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) by ring]

/-- **Asymptotic `AI-ROM` Salted Nested HMAC EUF-CMA Security.** Accepts canonical `n`-bit
parameters `Salt n = K n = Tag n = BitString n` with `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedHmacMac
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
      (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ (M n × Tag n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedHmacMacGame (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2))
  let p2 : ℕ → ℕ := fun n =>
    2 * ((q n + 1) * (T n + 2) * (n + 1) + (q n + 2) * T n + (q n + 1) * (q n + 1) + 1)
  have hp1 : PolynomiallyBounded p1 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 2)))
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      (((((hq.add (.const 1)).mul (hT.add (.const 2))).mul
          (PolynomiallyBounded.id.add (.const 1))).add ((hq.add (.const 2)).mul hT)).add
        (((hq.add (.const 1)).mul (hq.add (.const 1))).add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedHmacMacGame (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hTag] with n hKn hTn
    exact mac_negl_step hKn hTn (A n) (hA n)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedHMAC
