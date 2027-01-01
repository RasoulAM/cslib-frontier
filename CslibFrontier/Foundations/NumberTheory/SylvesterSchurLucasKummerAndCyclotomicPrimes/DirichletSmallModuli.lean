/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Elementary Quadratic and Small-Moduli Dirichlet Progressions

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of infinitude of primes in
arithmetic progressions modulo `m ∈ {1, 2, 3, 4, 6, 8, 12}`:

* `exists_prime_gt_quadratic_progressions`: infinitude of primes in the six residue classes
  `3 [MOD 4]`, `2 [MOD 3]`, `5 [MOD 6]`, `3 [MOD 8]`, `5 [MOD 8]`, and `7 [MOD 8]`.
* `dirichlet_small_moduli`: complete elementary Dirichlet theorem for every coprime residue class
  modulo `m ∈ {1, 2, 3, 4, 6, 8, 12}`, reusing
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one` for
  `a ≡ 1 [MOD m]`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.exists_prime_gt_quadratic_progressions`:
  elementary infinitude of primes in six quadratic residue classes.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.dirichlet_small_moduli`: complete elementary
  Dirichlet progressions for all coprime classes modulo `m ∈ {1, 2, 3, 4, 6, 8, 12}`.

## Implementation notes

The quadratic supplements (`(-3 / q) = 1`, `(±2 / q) = 1`, `(3 / q) = 1`) are proved purely
algebraically inside `QuadZMod q = QuadraticAlgebra (ZMod q) (-1) 0` (adjoining `i` with
`i ^ 2 = -1`) via Frobenius on explicit roots of unity of orders `3`, `8`, and `12`
(`quadAlg_frob_or_eq`), avoiding any appeal to `Real`, `Complex`, or `L`-functions.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

private abbrev QuadZMod (q : ℕ) := QuadraticAlgebra (ZMod q) (-1) 0

/-! ### Algebraic quadratic supplements in `QuadraticAlgebra (ZMod q) (-1) 0` -/

private theorem quadAlg_charP (q : ℕ) : CharP (QuadZMod q) q := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have hre : (n : ZMod q) = 0 := congrArg QuadraticAlgebra.re h
    exact (ZMod.natCast_eq_zero_iff n q).mp hre
  · intro h
    ext
    · exact (ZMod.natCast_eq_zero_iff n q).mpr h
    · rfl

private theorem quadAlg_pow_re {q : ℕ} (hq : q.Prime) (c : ZMod q) :
    (⟨c, 0⟩ : QuadZMod q) ^ q = ⟨c, 0⟩ := by
  have : Fact q.Prime := ⟨hq⟩
  have hC : (⟨c, 0⟩ : QuadZMod q) = algebraMap (ZMod q) (QuadZMod q) c := rfl
  rw [hC, ← map_pow, ZMod.pow_card]

private theorem quadAlg_pow_mod {q d : ℕ} {z : QuadZMod q} (hz : z ^ d = 1) (n : ℕ) :
    z ^ n = z ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

private theorem quadAlg_mk_mul {q : ℕ} (a b c d : ZMod q) :
    (⟨a, b⟩ : QuadZMod q) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c⟩ := by
  ext
  · simp [sub_eq_add_neg]
  · simp

private theorem quadAlg_neg_mk {q : ℕ} (a b : ZMod q) :
    -(⟨a, b⟩ : QuadZMod q) = ⟨-a, -b⟩ := by
  ext <;> simp

private theorem quadAlg_pow_i {q k : ℕ} {z : QuadZMod q} (hz : z ^ k = ⟨0, 1⟩) :
    z ^ (2 * k) = -1 ∧ z ^ (4 * k) = 1 := by
  have h2 : z ^ (2 * k) = -1 := by
    calc
      z ^ (2 * k) = (z ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      _ = (⟨0, 1⟩ : QuadZMod q) * ⟨0, 1⟩ := by rw [hz, sq]
      _ = ⟨-1, 0⟩ := by
          rw [quadAlg_mk_mul]
          simp
      _ = -1 := by
          ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  refine ⟨h2, ?_⟩
  calc
    z ^ (4 * k) = (z ^ (2 * k)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    _ = (-1 : QuadZMod q) ^ 2 := by rw [h2]
    _ = 1 := neg_one_sq

private theorem not_dvd_of_coprime_dvd {a d m : ℕ} (hcop : Nat.Coprime a m) (hd : d ∣ m)
    (hd1 : 1 < d) : ¬ d ∣ a := fun hda => by
  have h1 := Nat.dvd_gcd hda hd
  rw [hcop] at h1
  have := Nat.le_of_dvd (by decide) h1
  omega

private theorem zmod_natCast_ne_zero_of_lt {q a : ℕ} (ha : 0 < a) (hlt : a < q) :
    (a : ZMod q) ≠ 0 := fun h0 => by
  have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a q).mp h0)
  omega

private theorem zmod_four_ne_zero {q : ℕ} (hq : q.Prime) (h2ne : (2 : ZMod q) ≠ 0) :
    (4 : ZMod q) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h4 : (4 : ZMod q) = 2 * 2 := by ring
  rw [h4]
  exact mul_ne_zero h2ne h2ne

private theorem orderOf_dvd_sub_one_of_pow {q n : ℕ} (hq : q.Prime) {x : ZMod q}
    (hx0 : x ≠ 0) (hn : 0 < n) (hpow : x ^ n = 1)
    (hmin : ∀ d, 0 < d → d < n → d ∣ n → x ^ d ≠ 1) : n ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hle : orderOf x ≤ n := Nat.le_of_dvd hn hdvd
  have hord : orderOf x = n := by
    by_contra hne
    exact hmin (orderOf x) hpos (lt_of_le_of_ne hle hne) hdvd (pow_orderOf_eq_one x)
  exact hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)

private theorem quadAlg_frob_sum {q d : ℕ} (hq : q.Prime) (ζ : QuadZMod q) (x : ZMod q)
    (hsum : ζ + ζ ^ d = ⟨x, 0⟩) : ζ ^ q + ζ ^ (d * q) = ⟨x, 0⟩ := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (QuadZMod q) q := quadAlg_charP q
  calc
    ζ ^ q + ζ ^ (d * q) = ζ ^ q + (ζ ^ d) ^ q := by rw [pow_mul]
    _ = (ζ + ζ ^ d) ^ q := (add_pow_char q ζ (ζ ^ d)).symm
    _ = (⟨x, 0⟩ : QuadZMod q) ^ q := by rw [hsum]
    _ = ⟨x, 0⟩ := quadAlg_pow_re hq x

private theorem quadAlg_frob_or_eq {q k d m : ℕ} (hq : q.Prime) (h2ne : (2 : ZMod q) ≠ 0)
    {ζ : QuadZMod q} {y : ZMod q} (hy : y ≠ 0) (hsum : ζ + ζ ^ d = ⟨y, 0⟩) (hk : ζ ^ k = -1)
    (hm : ζ ^ m = 1)
    (hcases : q % m = 1 ∨ q % m = d ∨ q % m = k + 1 ∨ q % m = (k + d) % m)
    (hd1 : d * (k + 1) % m = (k + d) % m) (hd2 : d * ((k + d) % m) % m = k + 1) :
    q % m = 1 ∨ q % m = d := by
  have : Fact q.Prime := ⟨hq⟩
  have hneg : ζ ^ (k + 1) + ζ ^ ((k + d) % m) = -⟨y, 0⟩ := by
    rw [← quadAlg_pow_mod hm (k + d), pow_succ, pow_add, ← mul_add, hk, hsum, neg_one_mul]
  have hfrob := quadAlg_frob_sum hq ζ y hsum
  rw [quadAlg_pow_mod hm q, quadAlg_pow_mod hm (d * q)] at hfrob
  rcases hcases with h1 | hd | h3 | h4
  · exact Or.inl h1
  · exact Or.inr hd
  · exfalso
    rw [Nat.mul_mod, h3, Nat.mod_mul_mod, hd1, hneg] at hfrob
    have hre : -y = y := congrArg QuadraticAlgebra.re hfrob
    exact mul_ne_zero h2ne hy (by linear_combination -hre)
  · exfalso
    rw [Nat.mul_mod, h4, Nat.mod_mul_mod, hd2, add_comm, hneg] at hfrob
    have hre : -y = y := congrArg QuadraticAlgebra.re hfrob
    exact mul_ne_zero h2ne hy (by linear_combination -hre)

private theorem prime_mod_three_of_sq_neg_three {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) {x : ZMod q}
    (hx : x ^ 2 = -3) : q % 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by decide) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (by decide) hq3
  let ω : ZMod q := (x - 1) * (2 : ZMod q)⁻¹
  have h2ω : 2 * ω = x - 1 := by
    dsimp only [ω]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    apply mul_left_cancel₀ (zmod_four_ne_zero hq h2ne)
    rw [mul_zero]
    calc
      (4 : ZMod q) * (ω ^ 2 + ω + 1) = (2 * ω) ^ 2 + 2 * (2 * ω) + 4 := by ring
      _ = (x - 1) ^ 2 + 2 * (x - 1) + 4 := by rw [h2ω]
      _ = x ^ 2 + 3 := by ring
      _ = 0 := by
          rw [hx]
          ring
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hquad
  have hne1 : ω ≠ 1 := fun h1 => by
    rw [h1] at hquad
    exact h3ne (by linear_combination hquad)
  have hne0 : ω ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at h3
    exact zero_ne_one h3
  have hdvd3 : 3 ∣ q - 1 :=
    orderOf_dvd_sub_one_of_pow hq hne0 (by decide) h3 fun d hd0 hd3 hdvd hwd => by
      have hd1 : d = 1 := by
        have : d ≠ 2 := fun h2 => by
          rw [h2] at hdvd
          exact absurd hdvd (by decide)
        omega
      subst hd1
      rw [pow_one] at hwd
      exact hne1 hwd
  omega

private theorem prime_mod_eight_of_sq_two_sign {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (pos : Bool)
    {x : ZMod q} (hx : x ^ 2 = cond pos 2 (-2)) :
    q % 8 = 1 ∨ q % 8 = cond pos 7 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt (by decide) (lt_of_le_of_ne hq.two_le hq2.symm)
  let ε : ZMod q := cond pos 1 (-1)
  have hε_sq : ε ^ 2 = 1 := by cases pos <;> simp [ε]
  have hε_ne : ε ≠ 0 := by cases pos <;> simp [ε]
  have hx2 : x ^ 2 = 2 * ε := by cases pos <;> simpa [ε] using hx
  have hxne : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hx2
    exact mul_ne_zero h2ne hε_ne hx2.symm
  let c : ZMod q := x * (2 : ZMod q)⁻¹
  have hc2 : 2 * c = x := by
    dsimp only [c]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hcsq : 2 * c ^ 2 = ε := by
    apply mul_left_cancel₀ h2ne
    calc
      2 * (2 * c ^ 2) = (2 * c) ^ 2 := by ring
      _ = x ^ 2 := by rw [hc2]
      _ = 2 * ε := hx2
  let ζ : QuadZMod q := ⟨ε * c, c⟩
  have hζ2 : ζ ^ 2 = ⟨0, 1⟩ := by
    rw [sq, quadAlg_mk_mul]
    ext
    · dsimp only
      linear_combination c ^ 2 * hε_sq
    · dsimp only
      linear_combination ε * hcsq + hε_sq
  obtain ⟨hζ4, hζ8⟩ := quadAlg_pow_i hζ2
  have hsum : ζ + ζ ^ (cond pos 7 3) = ⟨ε * x, 0⟩ := by
    have hpow : ζ ^ (cond pos 7 3) = ⟨ε * c, -c⟩ := by
      cases pos
      · calc
          ζ ^ 3 = ζ ^ 2 * ζ := by ring
          _ = (⟨0, 1⟩ : QuadZMod q) * ⟨ε * c, c⟩ := by rw [hζ2]
          _ = ⟨ε * c, -c⟩ := by
              rw [quadAlg_mk_mul]
              simp [ε]
      · calc
          ζ ^ 7 = ζ ^ 4 * (ζ ^ 2 * ζ) := by ring
          _ = -((⟨0, 1⟩ : QuadZMod q) * ⟨ε * c, c⟩) := by rw [hζ4, hζ2, neg_one_mul]
          _ = -⟨-c, ε * c⟩ := by
              rw [quadAlg_mk_mul]
              simp
          _ = ⟨ε * c, -c⟩ := by
              rw [quadAlg_neg_mk]
              simp [ε]
    rw [hpow]
    ext
    · simp only [ζ, QuadraticAlgebra.re_add]
      linear_combination ε * hc2
    · simp [ζ]
  have hqodd : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    omega
  cases pos <;>
    refine quadAlg_frob_or_eq hq h2ne (mul_ne_zero hε_ne hxne) hsum hζ4 hζ8 ?_
      (by decide) (by decide)
  all_goals
    dsimp only [cond]
    omega

private theorem prime_mod_twelve_of_sq_three {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) {x : ZMod q}
    (hx : x ^ 2 = 3) : q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by decide) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (by decide) hq3
  have hxne : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hx
    exact h3ne hx.symm
  let c : ZMod q := x * (2 : ZMod q)⁻¹
  let h : ZMod q := (2 : ZMod q)⁻¹
  have hc2 : 2 * c = x := by
    dsimp only [c]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  have hh2 : 2 * h = 1 := mul_inv_cancel₀ h2ne
  have h4ne : (4 : ZMod q) ≠ 0 := zmod_four_ne_zero hq h2ne
  have hsq : c ^ 2 + h ^ 2 = 1 := by
    apply mul_left_cancel₀ h4ne
    calc
      4 * (c ^ 2 + h ^ 2) = (2 * c) ^ 2 + (2 * h) ^ 2 := by ring
      _ = x ^ 2 + 1 ^ 2 := by rw [hc2, hh2]
      _ = 4 * 1 := by
          rw [hx]
          ring
  have hdiff : c ^ 2 - h ^ 2 = h := by
    apply mul_left_cancel₀ h4ne
    calc
      4 * (c ^ 2 - h ^ 2) = (2 * c) ^ 2 - (2 * h) ^ 2 := by ring
      _ = x ^ 2 - 1 ^ 2 := by rw [hc2, hh2]
      _ = 2 * (2 * h) := by
          rw [hx, hh2]
          ring
      _ = 4 * h := by ring
  let η : QuadZMod q := ⟨c, h⟩
  have hη2 : η ^ 2 = ⟨h, c⟩ := by
    rw [sq, quadAlg_mk_mul]
    ext
    · simp only
      linear_combination hdiff
    · simp only
      linear_combination c * hh2
  have hη3 : η ^ 3 = ⟨0, 1⟩ := by
    calc
      η ^ 3 = η ^ 2 * η := by ring
      _ = (⟨h, c⟩ : QuadZMod q) * ⟨c, h⟩ := by rw [hη2]
      _ = ⟨0, 1⟩ := by
          rw [quadAlg_mk_mul]
          ext
          · simp [mul_comm]
          · simp only
            linear_combination hsq
  obtain ⟨hη6, hη12⟩ := quadAlg_pow_i hη3
  have hsum : η + η ^ 11 = ⟨x, 0⟩ := by
    have hη11 : η ^ 11 = ⟨c, -h⟩ := by
      calc
        η ^ 11 = η ^ 6 * (η ^ 3 * η ^ 2) := by ring
        _ = -((⟨0, 1⟩ : QuadZMod q) * ⟨h, c⟩) := by rw [hη6, hη3, hη2, neg_one_mul]
        _ = -⟨-c, h⟩ := by
            rw [quadAlg_mk_mul]
            simp
        _ = ⟨c, -h⟩ := by
            rw [quadAlg_neg_mk]
            simp
    rw [hη11]
    ext
    · simp only [η, QuadraticAlgebra.re_add]
      linear_combination hc2
    · simp [η]
  have hq2 : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    omega
  have hq3' : q % 3 ≠ 0 :=
    mt Nat.dvd_of_mod_eq_zero ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).not.mpr (by omega))
  have hcases : q % 12 = 1 ∨ q % 12 = 11 ∨ q % 12 = 7 ∨ q % 12 = 5 := by
    clear c h hc2 hh2 h4ne hsq hdiff η hη2 hη3 hη6 hη12 hsum hx hxne h2ne h3ne
    omega
  exact quadAlg_frob_or_eq hq h2ne hxne hsum hη6 hη12 hcases (by decide) (by decide)

/-! ### Euclid-style prime extraction and small-moduli progressions -/

private theorem exists_prime_dvd_mod_ne_one {M m : ℕ} (hm : 2 ≤ m) (hM : 1 ≤ M) (hmod : M % m ≠ 1)
    (hcop : Nat.Coprime M m) : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % m ≠ 1 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    have hne1 : M ≠ 1 := fun h1 => by
      subst h1
      exact hmod (Nat.mod_eq_of_lt hm)
    set p := M.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpdvd : p ∣ M := Nat.minFac_dvd M
    by_cases hp1 : p % m = 1
    · obtain ⟨k, hk⟩ := hpdvd
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hk
        omega
      have hk_lt : k < M := hk ▸ lt_mul_of_one_lt_left hk_pos hp.one_lt
      have hk_cop : Nat.Coprime k m := (Nat.coprime_mul_iff_left.mp (hk ▸ hcop)).right
      have hk_mod : k % m ≠ 1 := fun hk1 =>
        hmod (by rw [hk, Nat.mul_mod, hp1, hk1, mul_one, Nat.mod_eq_of_lt hm])
      obtain ⟨q, hq, hqdvd, hqmod⟩ := ih k hk_lt hk_pos hk_mod hk_cop
      exact ⟨q, hq, hqdvd.trans ⟨p, by rw [hk, mul_comm]⟩, hqmod⟩
    · exact ⟨p, hp, hpdvd, hp1⟩

private theorem exists_prime_gt_mod_linear {m N : ℕ} (hm : 2 ≤ m) (hM_mod : (m - 1) % m ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % m ≠ 1 ∧ Nat.Coprime p m := by
  set F := (max N m).factorial
  have hF_pos : 1 ≤ F := Nat.factorial_pos _
  set M := m * F - 1
  have h2le : 2 ≤ m * F := le_trans hm (Nat.le_mul_of_pos_right m hF_pos)
  have hM_mod' : M % m = m - 1 := by
    have h1 : M = m * (F - 1) + (m - 1) := by
      have : m * F = m * (F - 1) + m := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hF_pos]
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsub_one : 1 = m * F - M := by omega
  have hM_cop : Nat.Coprime M m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd4 : Nat.gcd M m ∣ 1 := by
      rw [hsub_one]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M m) F) (Nat.gcd_dvd_left M m)
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd4)
      (Nat.gcd_pos_of_pos_right M (by omega))
  have hM_ne1 : M % m ≠ 1 := by
    rw [hM_mod']
    intro h1
    apply hM_mod
    rw [Nat.mod_eq_of_lt (by omega), h1]
  obtain ⟨p, hp, hpdvd, hpmod⟩ := exists_prime_dvd_mod_ne_one hm (by omega) hM_ne1 hM_cop
  have hp_gt : N < p := by
    by_contra hle
    have hpF : p ∣ F := (Nat.Prime.dvd_factorial hp).mpr (by omega)
    apply hp.not_dvd_one
    rw [hsub_one]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hpF m) hpdvd
  exact ⟨p, hp, hp_gt, hpmod, hM_cop.coprime_dvd_left hpdvd⟩

private theorem not_dvd_prod_primes_Icc {p lo hi : ℕ} (hp : p.Prime) (hlt : p < lo) :
    ¬ p ∣ ∏ q ∈ (Finset.Icc lo hi).filter Nat.Prime, q := by
  intro hd
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hd
  have hq' := Finset.mem_filter.mp hq
  have hqI := Finset.mem_Icc.mp hq'.left
  have := (Nat.prime_dvd_prime_iff_eq hp hq'.right).mp hpq
  omega

private theorem exists_prime_gt_of_four_mul_sq_sub_one {a k : ℕ} (ha : 2 ≤ a)
    (hdich : ∀ {p : ℕ}, p.Prime → k < p → ∀ {x : ZMod p}, x ^ 2 = (a : ZMod p) →
      p % (4 * a) = 1 ∨ p % (4 * a) = 4 * a - 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 4 * a - 1 [MOD 4 * a] := by
  set F := (max N k).factorial
  have hF_pos : 1 ≤ F := Nat.factorial_pos _
  have hsq : 1 ≤ F ^ 2 := Nat.one_le_pow 2 F hF_pos
  have h4a_le : 4 * a ≤ 4 * a * F ^ 2 := Nat.le_mul_of_pos_right _ hsq
  set M := 4 * a * F ^ 2 - 1
  have hM_mod : M % (4 * a) = 4 * a - 1 := by
    have h1 : M = 4 * a * (F ^ 2 - 1) + (4 * a - 1) := by
      have : 4 * a * F ^ 2 = 4 * a * (F ^ 2 - 1) + 4 * a := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hsq]
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsub_one : 1 = 4 * a * F ^ 2 - M := by omega
  have hM_cop : Nat.Coprime M (4 * a) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd M (4 * a) ∣ 1 := by
      rw [hsub_one]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M (4 * a)) (F ^ 2))
        (Nat.gcd_dvd_left M (4 * a))
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd1)
      (Nat.gcd_pos_of_pos_right M (by omega))
  obtain ⟨p, hp, hpd, hpmod⟩ := exists_prime_dvd_mod_ne_one (by omega : 2 ≤ 4 * a) (by omega)
    (by omega) hM_cop
  have hp_gt : max N k < p := by
    by_contra hle
    have hpF : p ∣ F := (Nat.Prime.dvd_factorial hp).mpr (by omega)
    have hpm : p ∣ 4 * a * F ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpF (by decide)) (4 * a)
    apply hp.not_dvd_one
    rw [hsub_one]
    exact Nat.dvd_sub hpm hpd
  have hx : ((2 * a * F : ℕ) : ZMod p) ^ 2 = (a : ZMod p) := by
    have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpd
    have hcast : ((M : ℕ) : ZMod p) = 4 * (a : ZMod p) * (F : ZMod p) ^ 2 - 1 := by
      simp only [M, Nat.cast_sub (by omega : 1 ≤ 4 * a * F ^ 2), Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at h0
    push_cast
    linear_combination (a : ZMod p) * h0
  rcases hdich hp (lt_of_le_of_lt (le_max_right N k) hp_gt) hx with h1 | hlast
  · exact absurd h1 hpmod
  · exact ⟨p, hp, lt_of_le_of_lt (le_max_left N k) hp_gt,
      by rw [Nat.ModEq, hlast, Nat.mod_eq_of_lt (by omega)]⟩

private theorem exists_prime_gt_mod_eight_classes (N : ℕ) :
    (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 3 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 7 [MOD 8]) := by
  set K := max N 3
  set Podd := ∏ q ∈ (Finset.Icc 3 K).filter Nat.Prime, q
  have hPodd_odd : Podd % 2 = 1 := by
    have hnot2 : ¬ 2 ∣ Podd := not_dvd_prod_primes_Icc Nat.prime_two (by decide)
    omega
  have hPodd_sq : Podd ^ 2 % 8 = 1 := by
    have h1 : Podd % 8 = 1 ∨ Podd % 8 = 3 ∨ Podd % 8 = 5 ∨ Podd % 8 = 7 := by omega
    rcases h1 with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
  have hgt_of_dvd : ∀ {M : ℕ} (c : ℕ), c = 2 ∨ c = 4 → M = Podd ^ 2 + c →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ M → N < p := by
    intro M c hc hM p hp hp2 hpd
    by_contra hle
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hpP : p ∣ Podd :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp⟩)
    have hpc : p ∣ c := by
      have hsub : c = M - Podd ^ 2 := by omega
      rw [hsub]
      exact Nat.dvd_sub hpd (dvd_pow hpP (by decide))
    rcases hc with rfl | rfl
    · have := Nat.le_of_dvd (by decide) hpc
      omega
    · have h2p : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hpc)
      have := Nat.le_of_dvd (by decide) h2p
      omega
  have hPodd_pick : ∀ (c : ℕ), c = 2 ∨ c = 4 →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≠ 2 ∧ p % 8 ≠ 1 ∧ ((Podd : ZMod p)) ^ 2 = -(c : ZMod p) := by
    intro c hc
    set M := Podd ^ 2 + c
    have hM_cop : Nat.Coprime M 8 :=
      Nat.Coprime.pow_right 3 (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rcases hc with rfl | rfl <;> omega)).symm
    obtain ⟨p, hp, hpd, hpmod⟩ := exists_prime_dvd_mod_ne_one (by decide : 2 ≤ 8)
      (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega) hM_cop
    have hp2 : p ≠ 2 := fun h2 => by
      subst h2
      rcases hc with rfl | rfl <;> omega
    have hx : ((Podd : ZMod p)) ^ 2 = -(c : ZMod p) := by
      have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpd
      simp only [M, Nat.cast_add, Nat.cast_pow] at h0
      linear_combination h0
    exact ⟨p, hp, hgt_of_dvd c hc rfl p hp hp2 hpd, hp2, hpmod, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `3 [MOD 8]` via `Podd ^ 2 + 2`.
    obtain ⟨p, hp, hgt, hp2, hpmod, hx⟩ := hPodd_pick 2 (Or.inl rfl)
    rcases prime_mod_eight_of_sq_two_sign hp hp2 false
        (by simpa only [Nat.cast_ofNat, Bool.cond_false] using hx) with h1 | h3
    · exact absurd h1 hpmod
    · exact ⟨p, hp, hgt, by simpa only [Nat.ModEq, Bool.cond_false] using h3⟩
  · -- `5 [MOD 8]` via `Podd ^ 2 + 4`.
    obtain ⟨p, hp, hgt, hp2, hpmod, hx⟩ := hPodd_pick 4 (Or.inr rfl)
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 :=
      zmod_natCast_ne_zero_of_lt (by decide) (lt_of_le_of_ne hp.two_le hp2.symm)
    have hx1 : ((Podd : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 = -1 := by
      apply mul_left_cancel₀ (zmod_four_ne_zero hp h2ne)
      calc
        4 * ((Podd : ZMod p) * (2 : ZMod p)⁻¹) ^ 2
          = (Podd : ZMod p) ^ 2 * (2 * (2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = (Podd : ZMod p) ^ 2 := by rw [mul_inv_cancel₀ h2ne, one_pow, mul_one]
        _ = 4 * (-1) := by
            rw [mul_neg_one]
            simpa only [Nat.cast_ofNat] using hx
    have hp4ne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hx1
    have hpodd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have hp5 : p % 8 = 5 := by
      clear K Podd hPodd_odd hPodd_sq hgt_of_dvd hPodd_pick hx hx1 h2ne
      omega
    exact ⟨p, hp, hgt, by rw [Nat.ModEq, hp5]⟩
  · -- `7 [MOD 8]` via `8 * F ^ 2 - 1`.
    exact exists_prime_gt_of_four_mul_sq_sub_one (a := 2) (k := 3) le_rfl
      (fun {_} hp hp3 {_} hx => by
        simpa only [Bool.cond_true] using
          prime_mod_eight_of_sq_two_sign hp (by omega) true
            (by simpa only [Nat.cast_ofNat, Bool.cond_true] using hx)) N

private theorem exists_prime_gt_mod_twelve_classes (N : ℕ) :
    (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 12]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 7 [MOD 12]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 11 [MOD 12]) := by
  set K := max N 5
  set P5 := ∏ q ∈ (Finset.Icc 5 K).filter Nat.Prime, q
  have hP5_not2 : ¬ 2 ∣ P5 := not_dvd_prod_primes_Icc Nat.prime_two (by decide)
  have hP5_not3 : ¬ 3 ∣ P5 := not_dvd_prod_primes_Icc Nat.prime_three (by decide)
  have hP5_sq : P5 ^ 2 % 12 = 1 := by
    have h1 : P5 % 12 = 1 ∨ P5 % 12 = 5 ∨ P5 % 12 = 7 ∨ P5 % 12 = 11 := by omega
    rcases h1 with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
  have hcop12 : ∀ M : ℕ, ¬ 2 ∣ M → ¬ 3 ∣ M → Nat.Coprime M 12 := fun M h2 h3 =>
    Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm)
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hgt_P5 : ∀ {M : ℕ} (c : ℕ), c = 1 ∨ c = 3 → M = 4 * P5 ^ 2 + c →
      ∀ p : ℕ, p.Prime → 3 < p → p ∣ M → N < p := by
    intro M c hc hM p hp hp3 hpd
    by_contra hle
    have hp5 : 5 ≤ p := by
      have : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
      omega
    have hpP : p ∣ P5 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, by omega⟩, hp⟩)
    have hpc : p ∣ c := by
      have hsub : c = M - 4 * P5 ^ 2 := by omega
      rw [hsub]
      exact Nat.dvd_sub hpd (dvd_mul_of_dvd_right (dvd_pow hpP (by decide)) 4)
    rcases hc with rfl | rfl
    · exact hp.not_dvd_one hpc
    · have := Nat.le_of_dvd (by decide) hpc
      omega
  have hP5_pick : ∀ (c : ℕ), c = 1 ∨ c = 3 →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ 3 < p ∧ p % 12 ≠ 1 ∧
        ((2 * P5 : ℕ) : ZMod p) ^ 2 = -(c : ZMod p) := by
    intro c hc
    set M := 4 * P5 ^ 2 + c
    have hM_mod : M % 12 = 4 + c := by
      rw [Nat.add_mod, Nat.mul_mod, hP5_sq]
      rcases hc with rfl | rfl <;> decide
    obtain ⟨p, hp, hpd, hpmod⟩ :=
      exists_prime_dvd_mod_ne_one (by decide : 2 ≤ 12) (by omega)
        (by rcases hc with rfl | rfl <;> omega)
        (hcop12 M (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega))
    have hp3 : 3 < p := by
      have hne2 : p ≠ 2 := fun h2 => by
        subst h2
        rcases hc with rfl | rfl <;> omega
      have hne3 : p ≠ 3 := fun h3 => by
        subst h3
        rcases hc with rfl | rfl <;> omega
      have := hp.two_le
      omega
    have hx : ((2 * P5 : ℕ) : ZMod p) ^ 2 = -(c : ZMod p) := by
      have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpd
      simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
      push_cast
      linear_combination h0
    exact ⟨p, hp, hgt_P5 c hc rfl p hp hp3 hpd, hp3, hpmod, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `5 [MOD 12]` via `4 * P5 ^ 2 + 1`.
    obtain ⟨p, hp, hgt, hp3, hpmod, hx⟩ := hP5_pick 1 (Or.inl rfl)
    have : Fact p.Prime := ⟨hp⟩
    have hp4ne3 : p % 4 ≠ 3 :=
      ZMod.mod_four_ne_three_of_sq_eq_neg_one (by simpa only [Nat.cast_one] using hx)
    have hpodd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have hpm3 : p % 3 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.mpr (by omega))
    have hp5 : p % 12 = 5 := by
      clear K P5 hP5_not2 hP5_not3 hP5_sq hcop12 hgt_P5 hP5_pick hx
      omega
    exact ⟨p, hp, hgt, by rw [Nat.ModEq, hp5]⟩
  · -- `7 [MOD 12]` via `4 * P5 ^ 2 + 3`.
    obtain ⟨p, hp, hgt, hp3, hpmod, hx⟩ := hP5_pick 3 (Or.inr rfl)
    have hpm3 := prime_mod_three_of_sq_neg_three hp hp3 (by simpa only [Nat.cast_ofNat] using hx)
    have hpm2 : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have hp7 : p % 12 = 7 := by
      clear K P5 hP5_not2 hP5_not3 hP5_sq hcop12 hgt_P5 hP5_pick hx
      omega
    exact ⟨p, hp, hgt, by rw [Nat.ModEq, hp7]⟩
  · -- `11 [MOD 12]` via `12 * F ^ 2 - 1`.
    exact exists_prime_gt_of_four_mul_sq_sub_one (a := 3) (k := 5) (by decide)
      (fun {_} hp hp5 {_} hx => prime_mod_twelve_of_sq_three hp (by omega)
        (by simpa only [Nat.cast_ofNat] using hx)) N

/-- Elementary infinitude of primes in the six progressions `3 [MOD 4]`, `2 [MOD 3]`, `5 [MOD 6]`,
`3 [MOD 8]`, `5 [MOD 8]`, and `7 [MOD 8]` (zero `Real`, zero `Complex`). -/
theorem exists_prime_gt_quadratic_progressions (N : ℕ) :
    (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 3 [MOD 4]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 2 [MOD 3]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 6]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 3 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 5 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 7 [MOD 8]) := by
  obtain ⟨h83, h85, h87⟩ := exists_prime_gt_mod_eight_classes N
  refine ⟨?_, ?_, ?_, h83, h85, h87⟩
  · obtain ⟨p, hp, hgt, hmod, hcop⟩ :=
      exists_prime_gt_mod_linear (m := 4) (N := N) (by decide) (by decide)
    have hp2 : p % 2 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop (by decide) (by decide))
    refine ⟨p, hp, hgt, ?_⟩
    rw [Nat.ModEq]
    omega
  · obtain ⟨p, hp, hgt, hmod, hcop⟩ :=
      exists_prime_gt_mod_linear (m := 3) (N := N) (by decide) (by decide)
    have hp3 : p % 3 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop dvd_rfl (by decide))
    refine ⟨p, hp, hgt, ?_⟩
    rw [Nat.ModEq]
    omega
  · obtain ⟨p, hp, hgt, hmod, hcop⟩ :=
      exists_prime_gt_mod_linear (m := 6) (N := N) (by decide) (by decide)
    have hp2 : p % 2 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop (by decide) (by decide))
    have hp3 : p % 3 ≠ 0 :=
      mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop (by decide) (by decide))
    refine ⟨p, hp, hgt, ?_⟩
    rw [Nat.ModEq]
    omega

/-- Complete elementary Dirichlet theorem for every small modulus `m ∈ {1, 2, 3, 4, 6, 8, 12}` and
every coprime residue `a` (`Nat.Coprime a m`), proved with zero `Real`, zero `Complex`, and zero
`L`-functions (reusing `ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one` for
`a ≡ 1 [MOD m]`). -/
theorem dirichlet_small_moduli {m a : ℕ}
    (hm : m ∈ ({1, 2, 3, 4, 6, 8, 12} : Finset ℕ)) (hcop : Nat.Coprime a m) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ a [MOD m] := by
  have hmod1 : ∀ {k : ℕ}, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD k] := by
    intro k hk
    obtain ⟨p, hge, hp, hmod⟩ :=
      Cslib.NumberTheory.ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one hk (N + 1)
    exact ⟨p, hp, by omega, hmod⟩
  have hlift : ∀ {k r : ℕ}, a % k = r → (∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ r [MOD k]) →
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ a [MOD k] := by
    rintro k r ha ⟨p, hp, hgt, hmod⟩
    refine ⟨p, hp, hgt, ?_⟩
    rw [Nat.ModEq] at hmod ⊢
    rw [hmod, ← ha, Nat.mod_mod]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨p, hp, hgt, _⟩ := hmod1 (k := 1) le_rfl
    exact ⟨p, hp, hgt, Nat.modEq_one⟩
  · have hm_pos : 1 ≤ m := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases ha1 : a % m = 1
    · exact hlift ha1 (hmod1 hm_pos)
    · have hndvd : ∀ d : ℕ, d ∣ m → 1 < d → a % d ≠ 0 := fun d hd hd1 =>
        mt Nat.dvd_of_mod_eq_zero (not_dvd_of_coprime_dvd hcop hd hd1)
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hm1
      · have := hndvd 2 dvd_rfl (by decide)
        clear hmod1 hlift hcop hm1 hm_pos hndvd
        omega
      · have := hndvd 3 dvd_rfl (by decide)
        have ha : a % 3 = 2 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd
          omega
        exact hlift ha (exists_prime_gt_quadratic_progressions N).2.1
      · have := hndvd 2 (by decide) (by decide)
        have ha : a % 4 = 3 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd
          omega
        exact hlift ha (exists_prime_gt_quadratic_progressions N).1
      · have := hndvd 2 (by decide) (by decide)
        have := hndvd 3 (by decide) (by decide)
        have ha : a % 6 = 5 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd
          omega
        exact hlift ha (exists_prime_gt_quadratic_progressions N).2.2.1
      · have := hndvd 2 (by decide) (by decide)
        have hcases : a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd
          omega
        obtain ⟨_, _, _, h83, h85, h87⟩ := exists_prime_gt_quadratic_progressions N
        rcases hcases with h | h | h
        · exact hlift h h83
        · exact hlift h h85
        · exact hlift h h87
      · have := hndvd 2 (by decide) (by decide)
        have := hndvd 3 (by decide) (by decide)
        have hcases : a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 := by
          clear hmod1 hlift hcop hm1 hm_pos hndvd
          omega
        obtain ⟨h125, h127, h1211⟩ := exists_prime_gt_mod_twelve_classes N
        rcases hcases with h | h | h
        · exact hlift h h125
        · exact hlift h h127
        · exact hlift h h1211

end Cslib.NumberTheory.SylvesterSchurAndKummer
