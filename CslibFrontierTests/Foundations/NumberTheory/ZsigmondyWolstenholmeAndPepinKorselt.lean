/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt
import Mathlib.Tactic.NormNum

/-!
# Witness and Non-Vacuity Tests for `ZsigmondyWolstenholmeAndPepinKorselt`

Ordinary-`import` `module`-client checks (strictly zero-`Real` via `assert_not_exists Real`)
exercising every public definition, instance, and theorem of
`CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt`:

1. Lifting-the-Exponent (odd prime sub/add, `p = 2` odd/even), Zsigmondy–Bang sub/add `iff`
   (both positive witnesses and all exceptional regimes), and `p ≡ 1 [MOD n]` infinitude;
2. Wolstenholme harmonic & binomial, Babbage, Ljunggren & Glaisher (including the `p ∣ a` regime),
   and Morley `mod p³` supercongruences;
3. Pocklington–Lehmer, Proth, Pépin Fermat `iff` + `F_1..F_5`, Korselt Carmichael `iff` + `561`,
   computable scoped `DecidablePred (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ))`, and
   Sylvester–Frobenius mirror duality & exact gap count.
-/

assert_not_exists Real

namespace CslibFrontierTests.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt

open Cslib.NumberTheory.ZsigmondyAndWolstenholme
open scoped Cslib.NumberTheory.ZsigmondyAndWolstenholme

/-! ### 1. LTE, Zsigmondy–Bang, and `p ≡ 1 [MOD n]` concrete instantiations -/

-- Odd-prime subtraction LTE: v_3(4^9 - 1^9) = v_3(3) + v_3(9)
example :
    padicValInt 3 ((4 : ℤ) ^ 9 - (1 : ℤ) ^ 9) =
      padicValInt 3 ((4 : ℤ) - 1) + multiplicity 3 9 :=
  lte_odd_prime_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- Odd-prime addition LTE: v_3(5^9 + 1^9) = v_3(6) + v_3(9)
example :
    padicValInt 3 ((5 : ℤ) ^ 9 + (1 : ℤ) ^ 9) =
      padicValInt 3 ((5 : ℤ) + 1) + multiplicity 3 9 :=
  lte_odd_prime_add (by decide) (by decide) ⟨4, by norm_num⟩ (by decide) (by decide) (by decide)

-- p = 2 odd-exponent LTE: v_2(5^3 - 1^3) = v_2(4)
example :
    padicValInt 2 ((5 : ℤ) ^ 3 - (1 : ℤ) ^ 3) = padicValInt 2 ((5 : ℤ) - 1) :=
  lte_two_odd ⟨1, by norm_num⟩ (by decide) (by decide) (by decide)

-- p = 2 even-exponent LTE: v_2(5^4 - 3^4) = v_2(2) + v_2(8) + v_2(4) - 1
example :
    padicValInt 2 ((5 : ℤ) ^ 4 - (3 : ℤ) ^ 4) =
      padicValInt 2 ((5 : ℤ) - 3) + padicValInt 2 ((5 : ℤ) + 3) + multiplicity 2 4 - 1 :=
  lte_two_even (by decide) ⟨2, by norm_num⟩ (by decide) (by decide) (by decide) (by decide)

-- Zsigmondy subtraction: positive instance (2, 1, 5) and both exceptional families
example : ∃ p : ℕ, IsPrimitivePrimeDivisor 2 1 5 p :=
  (zsigmondy_sub_iff (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨by decide, fun ⟨hn2, _⟩ => by omega⟩

example : ¬ ∃ p : ℕ, IsPrimitivePrimeDivisor 2 1 6 p := fun h =>
  ((zsigmondy_sub_iff (by decide) (by decide) (by decide) (by decide)).mp h).left rfl

example : ¬ ∃ p : ℕ, IsPrimitivePrimeDivisor 3 1 2 p := fun h =>
  ((zsigmondy_sub_iff (by decide) (by decide) (by decide) (by decide)).mp h).right
    ⟨rfl, 2, by norm_num⟩

-- Zsigmondy addition: positive instance (2, 1, 5) and unique exception (2, 1, 3)
example : ∃ p : ℕ, IsAddPrimitivePrimeDivisor 2 1 5 p :=
  (zsigmondy_add_iff (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

example : ¬ ∃ p : ℕ, IsAddPrimitivePrimeDivisor 2 1 3 p := fun h =>
  ((zsigmondy_add_iff (by decide) (by decide) (by decide) (by decide)).mp h) rfl

-- Infinitude of primes ≡ 1 [MOD 12] above 100
example : ∃ p : ℕ, 100 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD 12] :=
  exists_prime_ge_and_modEq_one (by decide) 100

/-! ### 2. Wolstenholme, Babbage, Ljunggren, Glaisher, and Morley instantiations -/

-- Wolstenholme harmonic congruences at p = 5
example :
    ((5 ^ 2 : ℤ) ∣
      ∑ k ∈ Finset.Icc (1 : ℕ) (5 - 1), ∏ j ∈ (Finset.Icc (1 : ℕ) (5 - 1)).erase k, (j : ℤ)) ∧
    ((5 : ℤ) ∣
      ∑ k ∈ Finset.Icc (1 : ℕ) (5 - 1),
        (∏ j ∈ (Finset.Icc (1 : ℕ) (5 - 1)).erase k, (j : ℤ)) ^ 2) :=
  wolstenholme_harmonic_numerator (p := 5) (by decide) (by decide)

-- Babbage (p = 3), Wolstenholme (p = 5), and ground p = 3 cube-failure boundary check
example :
    3 ^ 2 ∣ (2 * 3 - 1).choose (3 - 1) - 1 ∧
    5 ^ 3 ∣ (2 * 5 - 1).choose (5 - 1) - 1 ∧
    (2 * 5).choose 5 ≡ 2 [MOD 5 ^ 3] := by
  have h := babbage_and_wolstenholme_binomial
  exact ⟨h.left 3 (by decide) (by decide), (h.right 5 (by decide) (by decide)).left,
    (h.right 5 (by decide) (by decide)).right⟩

example : ¬ (3 ^ 3 ∣ (2 * 3 - 1).choose (3 - 1) - 1) := by decide

-- Ljunggren at p = 5 including p ∣ a (a = 5, b = 2)
example : (5 * 5).choose (2 * 5) ≡ (5 : ℕ).choose 2 [MOD 5 ^ 3] :=
  ljunggren_choose_mod_prime_cube (by decide) (by decide) 5 2

-- Glaisher at p = 5 including p ∣ a (a = 5, b = 2)
example : (5 * 5 - 1).choose (2 * 5 - 1) ≡ (5 - 1).choose (2 - 1) [MOD 5 ^ 3] :=
  glaisher_choose_pred_mod_prime_cube (by decide) (by decide) (by decide) (by decide)

-- Morley at p = 5 and p = 7
example :
    (-1 : ℤ) ^ ((5 - 1) / 2) * ((5 - 1).choose ((5 - 1) / 2) : ℤ) ≡
      (4 : ℤ) ^ (5 - 1) [ZMOD (5 : ℤ) ^ 3] :=
  morley_congruence (by decide) (by decide)

example :
    (-1 : ℤ) ^ ((7 - 1) / 2) * ((7 - 1).choose ((7 - 1) / 2) : ℤ) ≡
      (4 : ℤ) ^ (7 - 1) [ZMOD (7 : ℤ) ^ 3] :=
  morley_congruence (by decide) (by decide)

/-! ### 3. Pocklington, Proth, Pépin, Korselt, and Sylvester–Frobenius instantiations -/

-- Pocklington certifying 13 is prime with F = 4 (13 < 16)
example : (13 : ℕ).Prime := by
  refine pocklington_primality (n := 13) (F := 4) (by decide) (by decide) (by decide) ?_
  intro q hq hq4
  have hq2 : q = 2 := by
    have hle := Nat.le_of_dvd (by decide) hq4
    have hge := hq.two_le
    have hne3 : q ≠ 3 := fun h => by subst h; norm_num at hq4
    have hne4 : q ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hq
    omega
  subst hq2
  exact ⟨(2 : ZMod 13), by decide, by decide⟩

-- Proth certifying 3 * 2^2 + 1 = 13 is prime via witness a = 2
example : (3 * 2 ^ 2 + 1).Prime :=
  proth_primality (k := 3) (m := 2) (by decide) (by decide) (by decide)
    ⟨(2 : ZMod (3 * 2 ^ 2 + 1)), by decide⟩

-- Pépin Fermat test at m = 2 (F_2 = 17) and small Fermat / Euler F_5 theorem
example : (3 : ZMod (fermatNum 2)) ^ (2 ^ (2 ^ 2 - 1)) = -1 :=
  (pepin_fermat_prime_iff (by decide)).mp fermatNum_small_and_euler_five.right.left

example : 641 ∣ fermatNum 5 ∧ ¬ (fermatNum 5).Prime :=
  fermatNum_small_and_euler_five.right.right.right.right

-- Korselt and Carmichael structure & minimality
example : 3 ∣ 561 → 3 - 1 ∣ 561 - 1 := fun h =>
  ((korselt_carmichael_iff (n := 561)).mp
    carmichael_structure_and_witnesses.right.left).right.right.right 3 (by decide) h

example : ¬ IsCarmichael 15 :=
  carmichael_structure_and_witnesses.right.right.right.right 15 (by decide)

-- Computable scoped DecidablePred instance on AddSubmonoid.closure {a, b} (incl. a = 0)
example : 23 ∉ AddSubmonoid.closure ({5, 7} : Set ℕ) := by decide

example : 24 ∈ AddSubmonoid.closure ({5, 7} : Set ℕ) := by decide

example : 14 ∈ AddSubmonoid.closure ({0, 7} : Set ℕ) := by decide

example : 15 ∉ AddSubmonoid.closure ({0, 7} : Set ℕ) := by decide

-- Sylvester–Frobenius mirror duality & exact gap count for (5, 7)
example :
    (10 ∈ AddSubmonoid.closure ({5, 7} : Set ℕ) ↔
      13 ∉ AddSubmonoid.closure ({5, 7} : Set ℕ)) ∧
    ((Finset.range 35).filter (fun m => m ∉ AddSubmonoid.closure ({5, 7} : Set ℕ))).card = 12 := by
  have h := sylvester_frobenius_coin_theorem (a := 5) (b := 7) (by decide) (by decide) (by decide)
  exact ⟨by simpa using h.left 10 (by decide), by simpa using h.right⟩

end CslibFrontierTests.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt
