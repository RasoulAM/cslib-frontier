/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Defs
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Hybrid
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Binary-Tree GGM Puncturable PRF: `BF-ROM` and `AI-ROM` Security Bounds

This module proves selective punctured pseudorandomness for the depth-`d` salted binary-tree GGM
PPRF in both the bit-fixing random oracle model (`BF-ROM`) and the auxiliary-input random oracle
model (`AI-ROM`), summing the two-sided hybrid chain from
`CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Hybrid`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedPprf_le`: concrete `(P, T)`-`BF-ROM` advantage upper bound
  `2 * d * (P / (|Salt| * |K|) + T / |K|) + d * (d - 1) / |K|`.
* `Cslib.Crypto.AIROM.airom_saltedPprf_le`: concrete `(S, T)`-`AI-ROM` linear presampling bound
  for any `P >= 1` and `slack > 0`.
* `Cslib.Crypto.AIROM.airom_saltedPprf_le_sqrt`: balanced square-root `(S, T)`-`AI-ROM` bound
  obtained by optimizing `P`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedPprf`: asymptotic `Negligible` corollary for
  polynomially bounded `(d, T)` under `S n * 2 ^ n <= |Salt n| * |K n|` and `2 ^ n <= |K n|`
  (with no separate salt-size hypothesis).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private theorem sum_range_sub_succ (d : ℕ) :
    ((∑ i ∈ Finset.range d, (d - (i + 1) : ℕ) : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) / 2 := by
  have heval : ∑ i ∈ Finset.range d, (d - (i + 1) : ℕ) = d * (d - 1) / 2 := by
    have hrev := Finset.sum_range_reflect (fun k : ℕ => k) d
    simp only [Finset.sum_range_id] at hrev
    exact (Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi
      omega).trans hrev
  have hev : 2 ∣ d * (d - 1) := by
    cases d with
    | zero => simp
    | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  rw [heval]
  have hmul : (d * (d - 1) / 2) * 2 = d * (d - 1) := Nat.div_mul_cancel hev
  have hmulR : ((d * (d - 1) / 2 : ℕ) : ℝ) * 2 = ((d * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast hmul
  linarith

private theorem bfrom_pprfHybrid_chain_le {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {d P T : ℕ} (O : BitFixingOracle (Salt × K × Bool) K P)
    (useRealY : Bool) (xstar : Fin d → Bool)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar 0 B))
      (evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar d B)) : ℝ) ≤
      (d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (T : ℝ) / (Fintype.card K : ℝ)) +
        ((d * (d - 1) : ℕ) : ℝ) / (2 * (Fintype.card K : ℝ)) := by
  have hsum := NNReal.coe_le_coe.mpr (Game.advantage_hybrid_le_sum
    (fun i => evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar i B)) d)
  rw [NNReal.coe_sum] at hsum
  refine (hsum.trans (Finset.sum_le_sum fun i hi =>
    eval_pprfHybridExp_step_le O useRealY xstar (Finset.mem_range.mp hi) B hB)).trans_eq ?_
  simp_rw [Nat.cast_add, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, ← Nat.cast_sum, sum_range_sub_succ]
  ring

private theorem game_eq_of_toReal_eq {g₁ g₂ : Game} (h : Pr[g₁] = Pr[g₂]) : g₁ = g₂ := by
  ext b
  have hs₁ := Probability.PMF.sum_toReal g₁
  have hs₂ := Probability.PMF.sum_toReal g₂
  simp only [Fintype.sum_bool] at hs₁ hs₂
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  cases b
  · linarith
  · exact h

/-- **BF-ROM Salted GGM PPRF Security Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x Bool -> K`, every `T`-query distinguisher for the depth-`d` salted binary-tree GGM
PPRF has selective punctured pseudorandomness advantage at most
`2 * d * (P / (|Salt| * |K|) + T / |K|) + d * (d - 1) / |K|`. -/
public theorem bfrom_saltedPprf_le {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {d P T : ℕ} (O : BitFixingOracle (Salt × K × Bool) K P)
    (xstar : Fin d → Bool)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedPprfRealExp xstar) B)
      (bfromGame O (saltedPprfIdealExp xstar) B) : ℝ) ≤
      (2 * d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (T : ℝ) / (Fintype.card K : ℝ)) +
        ((d * (d - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let gReal (i : ℕ) : Game := evalAgainstOracle O.toPMF (pprfHybridExp true xstar i B)
  let gIdeal (i : ℕ) : Game := evalAgainstOracle O.toPMF (pprfHybridExp false xstar i B)
  have h0R : bfromGame O (saltedPprfRealExp xstar) B = gReal 0 := by
    simp only [gReal, bfromGame, evalAgainstOracle]
    congr 1
    funext H
    exact game_eq_of_toReal_eq (prob_pprfHybridExp_zero H true xstar B).symm
  have h0I : bfromGame O (saltedPprfIdealExp xstar) B = gIdeal 0 := by
    simp only [gIdeal, bfromGame, evalAgainstOracle]
    congr 1
    funext H
    exact game_eq_of_toReal_eq (prob_pprfHybridExp_zero H false xstar B).symm
  have hMid : gReal d = gIdeal d := by
    simp only [gReal, gIdeal, evalAgainstOracle]
    congr 1
    funext H
    exact game_eq_of_toReal_eq (prob_pprfHybridExp_self H xstar B)
  have htri : (Game.advantage (gReal 0) (gIdeal 0) : ℝ) ≤
      (Game.advantage (gReal 0) (gReal d) : ℝ) +
        (Game.advantage (gIdeal 0) (gIdeal d) : ℝ) := by
    rw [hMid, Game.advantage_comm (gIdeal 0) (gIdeal d)]
    exact_mod_cast Game.advantage_triangle (gReal 0) (gIdeal d) (gIdeal 0)
  rw [h0R, h0I]
  exact (htri.trans (add_le_add
    (bfrom_pprfHybrid_chain_le O true xstar B hB)
    (bfrom_pprfHybrid_chain_le O false xstar B hB))).trans_eq (by ring)

/-- **AI-ROM Salted GGM PPRF Security Bound (linear presampling form).** Every `(S, T)`-`AI-ROM`
adversary has selective punctured pseudorandomness advantage at most
`2 * d * (P / (|Salt| * |K|) + T / |K|) + d * (d - 1) / |K| +
  2 * log 2 * (S + slack) * (T + 2 * d) / P + 2 ^ (-slack)` for every `P >= 1` and `slack > 0`. -/
public theorem airom_saltedPprf_le {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {d S T P : ℕ} (xstar : Fin d → Bool)
    (A : AIROMAdversary (Salt × K × Bool) K S (Salt × PuncturedPPRFKey K d × K) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPprfRealGame xstar A) (saltedPprfIdealGame xstar A) : ℝ) ≤
      (2 * d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (T : ℝ) / (Fintype.card K : ℝ)) +
        ((d * (d - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * d : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedPprfRealExp xstar) (saltedPprfIdealExp xstar)
    (fun _ hB => isQueryBounded_saltedPprfRealExp xstar hB)
    (fun _ hB => isQueryBounded_saltedPprfIdealExp xstar hB)
    A hA hP hslack fun O σ => bfrom_saltedPprf_le O xstar (A.online σ) (hA.online_bounded σ)

private theorem airom_saltedPprf_depth_zero_eq {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {S : ℕ} (xstar : Fin 0 → Bool)
    (A : AIROMAdversary (Salt × K × Bool) K S (Salt × PuncturedPPRFKey K 0 × K) Bool) :
    Game.advantage (saltedPprfRealGame xstar A) (saltedPprfIdealGame xstar A) = 0 := by
  have hreq (H : Salt × K × Bool → K) :
      Pr[(saltedPprfRealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] =
        Pr[(saltedPprfIdealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] := by
    simpa [prob_pprfHybridExp_zero] using
      prob_pprfHybridExp_self H xstar (A.online (A.preprocess H))
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    saltedPprfRealGame, saltedPprfIdealGame, airomGame, airomGame,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have heq : ∑ H : Salt × K × Bool → K,
      (uniformOracle (Salt × K × Bool) K H).toReal *
        Pr[(saltedPprfRealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] =
      ∑ H : Salt × K × Bool → K,
      (uniformOracle (Salt × K × Bool) K H).toReal *
        Pr[(saltedPprfIdealExp xstar (A.online (A.preprocess H))).run fun q => pure (H q)] :=
    Finset.sum_congr rfl fun H _ => by rw [hreq H]
  simp [heq]

private theorem balanced_sqrt_pair_le {d N Aterm : ℝ} (hd : 0 < d) (hN : 0 < N) (hA : 0 < Aterm) :
    let sM := Real.sqrt (N * Aterm / d)
    let P := Nat.ceil sM
    1 ≤ P ∧
    (2 * d) * ((P : ℝ) / N) + 2 * Real.log 2 * Aterm / (P : ℝ) ≤
      4 * Real.sqrt (d * Aterm / N) + (2 * d) / N := by
  intro sM P
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (div_pos (mul_pos hN hA) hd)
  have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have : sM ≤ 0 := by simpa [P, h0] using Nat.le_ceil sM
    linarith
  have hP_ge : sM ≤ (P : ℝ) := Nat.le_ceil sM
  have hP_le : (P : ℝ) ≤ sM + 1 := (Nat.ceil_lt_add_one hsM_pos.le).le
  have hsq : Real.sqrt (d * Aterm / N) = d * sM / N := by
    rw [show d * Aterm / N = d ^ 2 * (N * Aterm / d) / N ^ 2 by field_simp [hd.ne', hN.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hd.le, Real.sqrt_sq hN.le]
  have hsq' : Aterm / sM = Real.sqrt (d * Aterm / N) := by
    rw [hsq]
    have hsM_sq : sM * sM = N * Aterm / d := Real.mul_self_sqrt (by positivity)
    field_simp [hsM_pos.ne', hN.ne']
    rw [sq, hsM_sq, div_mul_cancel₀ _ hd.ne', mul_comm]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have ht1 : (2 * d) * ((P : ℝ) / N) ≤ 2 * Real.sqrt (d * Aterm / N) + (2 * d) / N := by
    rw [hsq]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP_le hN.le)
      (by positivity)).trans_eq (by ring)
  have ht2 : 2 * Real.log 2 * Aterm / (P : ℝ) ≤ 2 * Real.sqrt (d * Aterm / N) := by
    rw [← hsq']
    calc 2 * Real.log 2 * Aterm / (P : ℝ)
        ≤ (2 * Aterm) / sM :=
          div_le_div₀ (by positivity) (by nlinarith) hsM_pos hP_ge
      _ = 2 * (Aterm / sM) := by ring
  exact ⟨hP, by linarith⟩

/-- **AI-ROM Salted GGM PPRF Security Bound (balanced square-root form).** Choosing
`P = ceil(sqrt(|Salt| * |K| * (S + slack) * (T + 2 * d) / d))` balances the bit-fixing and
presampling terms. -/
public theorem airom_saltedPprf_le_sqrt {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {d S T : ℕ} (xstar : Fin d → Bool)
    (A : AIROMAdversary (Salt × K × Bool) K S (Salt × PuncturedPPRFKey K d × K) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPprfRealGame xstar A) (saltedPprfIdealGame xstar A) : ℝ) ≤
      4 * Real.sqrt ((d : ℝ) * ((S : ℝ) + slack) * ((T + 2 * d : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (2 * d : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (2 * d : ℝ) * (T : ℝ) / (Fintype.card K : ℝ) +
        ((d * (d - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hd : d = 0
  · subst hd
    rw [airom_saltedPprf_depth_zero_eq xstar A]
    simp only [NNReal.coe_zero, Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero,
      zero_add, add_zero]
    positivity
  · have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    set N : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    set Q : ℝ := ((T + 2 * d : ℕ) : ℝ)
    set Aterm : ℝ := ((S : ℝ) + slack) * Q
    have hQ_pos : 0 < Q := Nat.cast_pos.mpr (Nat.add_pos_right T (by omega : 0 < 2 * d))
    obtain ⟨hP, hpair⟩ := balanced_sqrt_pair_le hd_pos (by positivity : 0 < N)
      (mul_pos (by positivity : 0 < (S : ℝ) + slack) hQ_pos)
    have hb := airom_saltedPprf_le xstar A hA hP hslack
    refine hb.trans ?_
    have hmul : (2 * d : ℝ) * (T : ℝ) / (Fintype.card K : ℝ) =
        (2 * d : ℝ) * ((T : ℝ) / (Fintype.card K : ℝ)) := by ring
    have hassoc2 : 2 * Real.log 2 * ((S : ℝ) + slack) * Q =
        2 * Real.log 2 * Aterm := by
      dsimp [Aterm]
      ring
    rw [mul_add (2 * (d : ℝ)), mul_assoc (d : ℝ), hassoc2]
    dsimp [N, Q, Aterm] at hpair ⊢
    linarith

private theorem saltedPprf_sl_mul_le {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] {n S : ℕ}
    (hSK : S * 2 ^ n ≤ Fintype.card Salt * Fintype.card K)
    (hK : 2 ^ n ≤ Fintype.card K) :
    (S + (n + 1)) * 2 ^ n ≤ (n + 2) * (Fintype.card Salt * Fintype.card K) := by
  by_cases hS : S = 0
  · have hK_le : 2 ^ n ≤ Fintype.card Salt * Fintype.card K :=
      hK.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt)))
    rw [hS, zero_add]
    nlinarith
  · have hS1 : 1 ≤ S := Nat.pos_of_ne_zero hS
    have hsl_le : S + (n + 1) ≤ (n + 2) * S := by nlinarith
    exact (Nat.mul_le_mul_right _ hsl_le).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hSK)

private theorem saltedPprf_negl_step_le {Salt K : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {n d S T : ℕ}
    (hSK : S * 2 ^ n ≤ Fintype.card Salt * Fintype.card K)
    (hK : 2 ^ n ≤ Fintype.card K) :
    let Q := T + 2 * d + 1
    let sl := S + (n + 1)
    let P := sl * Q * 2 ^ (n / 2)
    (2 * d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (T : ℝ) / (Fintype.card K : ℝ)) +
      ((d * (d - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T + 2 * d : ℕ) : ℝ) / (P : ℝ) ≤
      ((2 * d * (n + 2) * Q + 2 * d * T + d * d + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
  intro Q sl P
  have hSK_nat : sl * 2 ^ n ≤ (n + 2) * (Fintype.card Salt * Fintype.card K) :=
    saltedPprf_sl_mul_le hSK hK
  have h2m : 2 ^ (n / 2) * 2 ^ (n / 2) ≤ 2 ^ n :=
    (pow_add 2 _ _).symm ▸ Nat.pow_le_pow_right two_pos (by omega)
  have hdiv (a : ℝ) (c : ℕ) (ha : 0 ≤ a) (hc : 2 ^ n ≤ c) : a / c ≤ a / (2 : ℝ) ^ (n / 2) :=
    (div_le_div_of_nonneg_left ha (by positivity) (by exact_mod_cast hc)).trans
      (div_le_div_of_nonneg_left ha (by positivity)
        (pow_le_pow_right₀ one_le_two (Nat.div_le_self n 2)))
  have ht1 : (2 * d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) ≤
      ((2 * d * (n + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
    have hp : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
        (((n + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast ((Nat.mul_le_mul_left Q (Nat.mul_le_mul_left sl h2m)).trans
        (Nat.mul_le_mul_left Q hSK_nat)).trans_eq' (by
          dsimp [P]
          ring) |>.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by
      push_cast
      ring)
  have ht2 := hdiv ((2 * d : ℝ) * (T : ℝ)) _ (by positivity) hK
  have ht3 : ((d * (d - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      ((d * d : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) :=
    (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_left d (Nat.sub_le d 1))
      (Nat.cast_nonneg _)).trans (hdiv _ _ (Nat.cast_nonneg _) hK)
  have ht4' : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T : ℝ) + 2 * (d : ℝ)) / (P : ℝ) ≤
      2 / (2 : ℝ) ^ (n / 2) := by
    have hpos : (0 : ℝ) < (sl : ℝ) * (Q : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.add_pos_right S (Nat.succ_pos n)) (Nat.succ_pos _)
    have hle1 : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T : ℝ) + 2 * (d : ℝ)) ≤
        2 * (sl : ℝ) * (Q : ℝ) := by
      have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hQle : (T : ℝ) + 2 * (d : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_succ (T + 2 * d)
      rw [show (S : ℝ) + ((n + 1 : ℕ) : ℝ) = (sl : ℝ) by simp [sl]]
      have h1 : Real.log 2 * ((T : ℝ) + 2 * (d : ℝ)) ≤ 1 * (Q : ℝ) :=
        mul_le_mul hlog hQle (by positivity) zero_le_one
      nlinarith [Nat.cast_nonneg (α := ℝ) sl]
    rw [show (P : ℝ) = (sl : ℝ) * (Q : ℝ) * (2 : ℝ) ^ (n / 2) by simp [P]]
    exact (div_le_div_of_nonneg_right hle1 (by positivity)).trans_eq
      (by field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne'])
  have h1 : (2 * d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (T : ℝ) / (Fintype.card K : ℝ)) =
      (2 * d : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      (2 * d : ℝ) * (T : ℝ) / (Fintype.card K : ℝ) := by ring
  rw [h1]
  push_cast at ht1 ht2 ht3 ht4' ⊢
  simp only [add_div]
  linarith

/-- **Asymptotic `AI-ROM` Salted GGM PPRF Security.** For polynomially bounded depth `d` and
online random-oracle query budget `T`, and any advice schedule `S` eventually satisfying
`S n * 2 ^ n <= |Salt n| * |K n|` together with `2 ^ n <= |K n|`, every `(S n, T n)`-`AI-ROM`
adversary family has negligible selective punctured pseudorandomness advantage. -/
public theorem negligible_airom_saltedPprf
    {Salt K : ℕ → Type} {d S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    (hd : PolynomiallyBounded d) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop,
      S n * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (xstar : ∀ n, Fin (d n) → Bool)
    (A : ∀ n, AIROMAdversary (Salt n × K n × Bool) (K n) (S n)
      (Salt n × PuncturedPPRFKey (K n) (d n) × K n) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedPprfRealGame (xstar n) (A n))
        (saltedPprfIdealGame (xstar n) (A n))) := by
  let poly : ℕ → ℕ := fun n =>
    2 * d n * (n + 2) * (T n + 2 * d n + 1) + 2 * d n * T n + d n * d n + 2
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedPprfRealGame (xstar n) (A n))
        (saltedPprfIdealGame (xstar n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ (n / 2) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSK, hK, hA] with n hSKn hKn hAn
    set P : ℕ := (S n + (n + 1)) * (T n + 2 * d n + 1) * 2 ^ (n / 2)
    have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
      (Nat.succ_pos _)) (Nat.pow_pos two_pos)
    have hb := airom_saltedPprf_le (xstar n) (A n) hAn hP_pos
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    exact hb.trans (add_le_add (saltedPprf_negl_step_le hSKn hKn) le_rfl)
  negligible eventually hle

end Cslib.Crypto.AIROM
