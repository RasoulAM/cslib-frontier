/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.PRF
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Nested Domain-Separated HMAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for single-key salted nested domain-separated HMAC in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM` via the generic PRF-to-MAC reduction
`Cslib.Crypto.AIROM.AdaptivePRF.bfrom_mac_of_prf_le` applied to `bfrom_saltedHmacPRF_le`, together
with an asymptotic `Negligible` corollary.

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

open Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K M Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- **BF-ROM Salted Nested HMAC EUF-CMA Bound.** Derived via `AdaptivePRF.bfrom_mac_of_prf_le` from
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
        1 / (Fintype.card Tag : ℝ) :=
  AdaptivePRF.bfrom_mac_of_prf_le O saltedHmacEvalM B hB fun B' hB' =>
    bfrom_saltedHmacPRF_le (q := q + 1) O B' hB'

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
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHmacMacGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (Fintype.card Tag : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  AdaptivePRF.airom_search_le_two_of_le (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    (by positivity) (by positivity) hregime fun hP hslack' =>
      airom_saltedHmacMac_le A hA hP hslack'

end MainBounds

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
    exact AdaptivePRF.airom_mac_negl_step Fintype.card_pos hKn hTn
      (airom_saltedHmacMac_le_two (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ))
        (P := (S n + (n + 1)) * ((q n + 1) * (T n + 2))) (by
          push_cast
          rfl))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedHMAC
