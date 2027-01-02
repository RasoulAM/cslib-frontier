/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.PRF
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Random-Oracle PMAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for bounded-length salted random-oracle PMAC in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM` via the generic PRF-to-MAC reduction
`Cslib.Crypto.AIROM.AdaptivePRF.bfrom_mac_of_prf_le` applied to `bfrom_saltedPmacPRF_le`, together
with an asymptotic `Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.bfrom_saltedPmacMac_le`: unconditional `(P, T)`-`BF-ROM` EUF-CMA
  bound `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 / 2 ^ m + 1 / 2 ^ m` for all
  `P, q, T, m, L : Nat`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacMac_le_two`: multiplicative-factor-2 `AI-ROM`
  bound when `(S + slack) * ((q + 1) * (T + L + 1)) <= P` (also handling `P = 0` when `S = 0`
  and `slack <= 0`).
* `Cslib.Crypto.AIROM.SaltedPMAC.negligible_airom_saltedPmacMac`: asymptotic `Negligible` EUF-CMA
  security for polynomially bounded `(q, T, L)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `n <= m n`.
-/

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K State : Type} {m L : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]

/-- **BF-ROM Salted RO PMAC EUF-CMA Bound.** Derived via `AdaptivePRF.bfrom_mac_of_prf_le` from
`bfrom_saltedPmacPRF_le`. Holds unconditionally for all `P, q, T, m, L : Nat`
(including `P = 0`, `q = 0`, `T = 0`, `m = 0`, and `L = 0`). -/
public theorem bfrom_saltedPmacMac_le {P q T : ℕ}
    (O : BitFixingOracle (PMACDomain Salt K m L) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.succProbability (bfromGame O (saltedPmacMacExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m +
        1 / (2 : ℝ) ^ m := by
  classical
  change (Game.succProbability
    (bfromGame O (AdaptivePRF.saltedMacExperiment saltedPmacEvalM q) B) : ℝ) ≤ _
  have h := AdaptivePRF.bfrom_mac_of_prf_le O saltedPmacEvalM B hB fun B' hB' =>
    bfrom_saltedPmacPRF_le (q := q + 1) O B' hB'
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **AI-ROM Salted RO PMAC EUF-CMA Bound.** Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedPmacMac_le {S q T P : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPmacMacGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m +
            1 / (2 : ℝ) ^ m) +
        (2 : ℝ) ^ (-slack) :=
  open scoped Classical in
  airom_to_bfrom_search_of_le (saltedPmacMacExp q) (fun _ hB => isQueryBounded_saltedPmacMacExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedPmacMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted RO PMAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + L + 1) <= P`.** Holds for arbitrary `slack : Real` and handles
`P = 0` when `S = 0` and `slack <= 0`. -/
public theorem airom_saltedPmacMac_le_two {S q T P : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPmacMacGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m +
            1 / (2 : ℝ) ^ m) +
        (2 : ℝ) ^ (-slack) :=
  AdaptivePRF.airom_search_le_two_of_le (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    (by positivity) (by positivity) hregime fun hP hslack =>
      airom_saltedPmacMac_le A hA hP hslack

end MainBounds

/-- **Asymptotic `AI-ROM` Salted RO PMAC EUF-CMA Security.** Requires no separate lower bound on
`|Salt n|` beyond `Nonempty (Salt n)`; accepts `S n = 0` with `Salt n = Unit` as well as canonical
`Salt n = K n = BitString n`, `m n = n`, `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedPmacMac
    {Salt K State : ℕ → Type} {m L S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (PMACDomain (Salt n) (K n) (m n) (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n)))
      ((PMACMsg (m n) (L n) × State n) ⊕ (PMACMsg (m n) (L n) × BitString (m n))))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedPmacMacGame (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + L n + 1))
  let p2 : ℕ → ℕ := fun n =>
    2 * ((q n + 1) * (T n + L n + 1) * (n + 1) + (q n + 2) * T n + (q n + 1) * (q n + 1) + 1)
  have hp1 : PolynomiallyBounded p1 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul ((hT.add hL).add (.const 1)))
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      (((((hq.add (.const 1)).mul ((hT.add hL).add (.const 1))).mul
          (PolynomiallyBounded.id.add (.const 1))).add ((hq.add (.const 2)).mul hT)).add
        (((hq.add (.const 1)).mul (hq.add (.const 1))).add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedPmacMacGame (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hm, hA] with n hKn hmn hAn
    have hb := airom_saltedPmacMac_le_two (A n) hAn ((n + 1 : ℕ) : ℝ)
      (P := (S n + (n + 1)) * ((q n + 1) * (T n + L n + 1))) (by
        push_cast
        rfl)
    exact AdaptivePRF.airom_mac_negl_step (Tcard := 2 ^ m n) Fintype.card_pos hKn
      (Nat.pow_le_pow_right (by norm_num) hmn) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hb)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedPMAC
