/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials below `2 ^ Nat.nthRoot r n`

A polynomial in `n` is eventually at most `2 ^ Nat.nthRoot r n` for every `r > 0`, so a circuit or
a machine of size `2 ^ (n ^ (1 / r))` absorbs any polynomial overhead. For any `0 < r₁ < r₂`,
`Nat.nthRoot r₂ n` grows strictly slower than `Nat.nthRoot r₁ n` by a super-constant factor, which
absorbs any subexponential factor `2 ^ (K * Nat.nthRoot r₂ n)` together with a polynomial factor as
well. The module is separate so that the few clients that need it do not widen the import fan-out of
a hub such as `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`.

## Main results

* `Nat.nthRoot_le_self`: for `0 < r`, `Nat.nthRoot r n ≤ n`.
* `Nat.mul_pow_succ_le_two_pow`: `C * (n + 1) ^ K ≤ 2 ^ (C.size + K * (log₂ (n + 1) + 1))`.
* `Nat.eventually_mul_pow_mul_two_pow_nthRoot_le`: for `0 < r₁ < r₂`, a polynomial times
  `2 ^ (K₂ * Nat.nthRoot r₂ n)` is eventually at most `2 ^ Nat.nthRoot r₁ n`.
* `Nat.eventually_mul_pow_le_two_pow_nthRoot`: for `0 < r`, every polynomial is eventually at
  most `2 ^ Nat.nthRoot r n`.
* `Nat.eventually_two_pow_log_pow_le_two_pow_nthRoot`: for `0 < r`, if `V` is polynomially
  bounded and `S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n`, then
  `2 ^ (c₀ * (log₂ (V + S) + 1) ^ k₀)` is eventually at most `2 ^ Nat.nthRoot r n`.
* `Nat.eventually_poly_two_pow_nthRoot_le_two_pow`: for `d_p < r`, stretched-exponential
  domination `K * (2 ^ Nat.nthRoot r (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n`.
* `Nat.nthRoot_add_one_pow_le`: `(Nat.nthRoot a m + 1) ^ a ≤ 2 ^ a * m` for `0 < m`.
* `Cslib.ForMathlib.Nat.eventually_mul_add_pow_le`: affine exponent-shift bound
  `(c * m + a) ^ d ≤ κ` whenever `m ^ (d + 1) ≤ κ` for sufficiently large `κ`.
-/

public section

open Filter

/-- For `r > 0`, `Nat.nthRoot r n ≤ n`. -/
theorem Nat.nthRoot_le_self {r : ℕ} (hr : 0 < r) (n : ℕ) : Nat.nthRoot r n ≤ n :=
  (Nat.le_self_pow hr.ne' _).trans (Nat.pow_nthRoot_le (Or.inl hr.ne'))

/-- **A polynomial below a power of two**:
`C * (n + 1) ^ K ≤ 2 ^ (C.size + K * (log₂ (n + 1) + 1))`, since `C < 2 ^ C.size` and
`n + 1 ≤ 2 ^ (log₂ (n + 1) + 1)`. -/
theorem Nat.mul_pow_succ_le_two_pow (C K n : ℕ) :
    C * (n + 1) ^ K ≤ 2 ^ (C.size + K * (Nat.log 2 (n + 1) + 1)) := by
  have hC : C ≤ 2 ^ C.size := (Nat.lt_size_self C).le
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le
  calc C * (n + 1) ^ K
      ≤ 2 ^ C.size * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ K :=
        Nat.mul_le_mul hC (Nat.pow_le_pow_left hn K)
    _ = 2 ^ (C.size + K * (Nat.log 2 (n + 1) + 1)) := by
        rw [← pow_mul, pow_add, mul_comm (Nat.log 2 (n + 1) + 1) K]

/-- **A growth lemma for roots of order `r₂ > r₁ > 0`.** A polynomial times
`2 ^ (K₂ * Nat.nthRoot r₂ n)` is eventually at most `2 ^ Nat.nthRoot r₁ n`: since `r₁ + 1 ≤ r₂`,
`Nat.nthRoot r₂ n` grows strictly slower than `Nat.nthRoot r₁ n` by a super-constant factor,
absorbing any linear exponent and polynomial factor. -/
theorem Nat.eventually_mul_pow_mul_two_pow_nthRoot_le {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (C K₁ K₂ : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C * (n + 1) ^ K₁ * 2 ^ (K₂ * Nat.nthRoot r₂ n) ≤ 2 ^ Nat.nthRoot r₁ n := by
  have hr₂ : r₂ ≠ 0 := by omega
  set M := C.size + r₂ * K₁ + (r₂ * K₁ + K₂) + 1
  filter_upwards [eventually_ge_atTop ((M ^ r₁ + 1) ^ r₂)] with n hn
  set a := Nat.nthRoot r₂ n
  have haM : M ^ r₁ + 1 ≤ a := (Nat.le_nthRoot_iff hr₂).2 hn
  have ha1 : 1 ≤ a := by omega
  have han : a ^ r₂ ≤ n := Nat.pow_nthRoot_le_iff.2 (Or.inl hr₂)
  have hlt : n < (a + 1) ^ r₂ := Nat.lt_pow_nthRoot_add_one hr₂ n
  have hlog : Nat.log 2 (n + 1) < r₂ * (a + 1) := by
    apply Nat.log_lt_of_lt_pow (by omega)
    calc n + 1 ≤ (a + 1) ^ r₂ := hlt
      _ < (2 ^ (a + 1)) ^ r₂ := Nat.pow_lt_pow_left Nat.lt_two_pow_self hr₂
      _ = 2 ^ (r₂ * (a + 1)) := by rw [← pow_mul, mul_comm]
  have h1 : K₁ * (Nat.log 2 (n + 1) + 1) ≤ K₁ * (r₂ * (a + 1)) := Nat.mul_le_mul_left _ hlog
  have hexp : C.size + K₁ * (Nat.log 2 (n + 1) + 1) + K₂ * a ≤ M * a := by
    have hmul : C.size + r₂ * K₁ ≤ (C.size + r₂ * K₁) * a := Nat.le_mul_of_pos_right _ ha1
    have hrew : C.size + K₁ * (r₂ * (a + 1)) + K₂ * a =
        (r₂ * K₁ + K₂) * a + (C.size + r₂ * K₁) := by ring
    have hM : M * a = (C.size + r₂ * K₁) * a + (r₂ * K₁ + K₂) * a + a := by dsimp only [M]; ring
    linarith
  have hroot : M * a ≤ Nat.nthRoot r₁ n := by
    refine (Nat.le_nthRoot_iff hr₁.ne').2 ?_
    calc (M * a) ^ r₁ = M ^ r₁ * a ^ r₁ := mul_pow M a r₁
      _ ≤ a * a ^ r₁ := Nat.mul_le_mul_right _ (by omega)
      _ = a ^ (r₁ + 1) := by rw [pow_succ']
      _ ≤ a ^ r₂ := Nat.pow_le_pow_right ha1 (Nat.succ_le_of_lt hr)
      _ ≤ n := han
  calc C * (n + 1) ^ K₁ * 2 ^ (K₂ * a)
      ≤ 2 ^ (C.size + K₁ * (Nat.log 2 (n + 1) + 1)) * 2 ^ (K₂ * a) :=
        Nat.mul_le_mul_right _ (Nat.mul_pow_succ_le_two_pow C K₁ n)
    _ = 2 ^ (C.size + K₁ * (Nat.log 2 (n + 1) + 1) + K₂ * a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Nat.nthRoot r₁ n := Nat.pow_le_pow_right (by norm_num) (hexp.trans hroot)

/-- Every polynomial is eventually at most `2 ^ Nat.nthRoot r n`, for `0 < r`. -/
theorem Nat.eventually_mul_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ k ≤ 2 ^ Nat.nthRoot r n :=
  (Nat.eventually_mul_pow_mul_two_pow_nthRoot_le hr (Nat.lt_succ_self r) C k 0).mono fun n h => by
    simpa using h

/-- **A quasi-polynomial in a polynomial plus a root-exponential fits below `2 ^ Nat.nthRoot r n`**:
for `0 < r`, if `V ≤ a * (n + 1) ^ k` and `S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n`, then
`2 ^ (c₀ * (log₂ (V + S) + 1) ^ k₀)` is eventually at most `2 ^ Nat.nthRoot r n`. -/
theorem Nat.eventually_two_pow_log_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r)
    (c₀ k₀ a c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ V S : ℕ, V ≤ a * (n + 1) ^ k →
      S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n →
      2 ^ (c₀ * (Nat.log 2 (V + S) + 1) ^ k₀) ≤ 2 ^ Nat.nthRoot r n := by
  have hR : 0 < (k₀ + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
  filter_upwards [Nat.eventually_mul_pow_le_two_pow_nthRoot hR 1 k,
    eventually_ge_atTop ((a + c + 1 + c₀ * 2 ^ k₀) ^ ((k₀ + 1) * r))] with n hpoly hn V S hV hS
  have htn : Nat.nthRoot ((k₀ + 1) * r) n ^ ((k₀ + 1) * r) ≤ n :=
    Nat.pow_nthRoot_le_iff.2 (Or.inl hR.ne')
  have hMt : a + c + 1 + c₀ * 2 ^ k₀ ≤ Nat.nthRoot ((k₀ + 1) * r) n :=
    (Nat.le_nthRoot_iff hR.ne').2 hn
  generalize Nat.nthRoot ((k₀ + 1) * r) n = t at hpoly hS htn hMt
  have hsum : V + S ≤ 2 ^ (a + c + t) := by
    rw [pow_add]
    calc V + S ≤ a * 2 ^ t + c * 2 ^ t :=
          Nat.add_le_add (hV.trans (Nat.mul_le_mul_left _ (by simpa using hpoly))) hS
      _ = (a + c) * 2 ^ t := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ (a + c) * 2 ^ t := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hlog : Nat.log 2 (V + S) + 1 ≤ 2 * t := by
    have := (Nat.log_mono_right (b := 2) hsum).trans (Nat.log_pow (by norm_num) _).le
    omega
  have hexp : c₀ * (Nat.log 2 (V + S) + 1) ^ k₀ ≤ t ^ (k₀ + 1) :=
    calc c₀ * (Nat.log 2 (V + S) + 1) ^ k₀ ≤ c₀ * (2 * t) ^ k₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
      _ = c₀ * 2 ^ k₀ * t ^ k₀ := by rw [mul_pow, mul_assoc]
      _ ≤ t * t ^ k₀ := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ (k₀ + 1) := by rw [pow_succ']
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.le_nthRoot_iff hr.ne').2 ?_)
  calc (c₀ * (Nat.log 2 (V + S) + 1) ^ k₀) ^ r
      ≤ (t ^ (k₀ + 1)) ^ r := Nat.pow_le_pow_left hexp r
    _ = t ^ ((k₀ + 1) * r) := by rw [← pow_mul]
    _ ≤ n := htn

/-- **Stretched-exponential domination by `2 ^ n`**: for any `d_p < r` and `C_p, K, d_o`,
`K * (2 ^ Nat.nthRoot r (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n` for all
sufficiently large `n`. -/
theorem Nat.eventually_poly_two_pow_nthRoot_le_two_pow {d_p r : ℕ} (hr : d_p < r)
    (C_p K d_o : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      K * (2 ^ Nat.nthRoot r (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n := by
  let D : ℕ := max d_o 1
  filter_upwards [eventually_ge_atTop
    (max (2 * (K.size + d_o) + 2) ((2 * D) ^ r * C_p * 2 ^ d_p + 1))] with n hn
  have hB : 2 * (K.size + d_o) + 2 ≤ n := (le_max_left _ _).trans hn
  have hC : (2 * D) ^ r * C_p * 2 ^ d_p + 1 ≤ n := (le_max_right _ _).trans hn
  set a := Nat.nthRoot r (C_p * (n + 1) ^ d_p)
  have hpow_le : (2 * D * a) ^ r ≤ n ^ r := by
    have ha : a ^ r ≤ C_p * (n + 1) ^ d_p :=
      Nat.pow_nthRoot_le (n := r) (a := C_p * (n + 1) ^ d_p) (Or.inl (by omega))
    have h2n : (n + 1) ^ d_p ≤ 2 ^ d_p * n ^ d_p := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d_p
    calc (2 * D * a) ^ r = (2 * D) ^ r * a ^ r := mul_pow _ _ _
      _ ≤ (2 * D) ^ r * (C_p * (2 ^ d_p * n ^ d_p)) :=
          Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left C_p h2n))
      _ = ((2 * D) ^ r * C_p * 2 ^ d_p) * n ^ d_p := by ring
      _ ≤ n * n ^ d_p := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (d_p + 1) := by rw [pow_succ']
      _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr
  have h2Da : 2 * D * a ≤ n := (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp hpow_le
  have h1 : K * (2 ^ a + 1) ^ d_o ≤ 2 ^ (K.size + d_o * (a + 1)) := by
    rw [pow_add]
    refine Nat.mul_le_mul (Nat.lt_size_self K).le ?_
    calc (2 ^ a + 1) ^ d_o ≤ (2 ^ (a + 1)) ^ d_o :=
          Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega) d_o
      _ = 2 ^ (d_o * (a + 1)) := by rw [← pow_mul, mul_comm]
  refine h1.trans (Nat.pow_le_pow_right two_pos ?_)
  have hdD : 2 * (d_o * a) ≤ n := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 (le_max_left d_o 1))).trans h2Da
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Upper power bound `(Nat.nthRoot a m + 1) ^ a ≤ 2 ^ a * m` for `0 < m`. -/
theorem Nat.nthRoot_add_one_pow_le {a m : ℕ} (hm : 0 < m) :
    (Nat.nthRoot a m + 1) ^ a ≤ 2 ^ a * m := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Nat.succ_le_of_lt hm
  have h1 : 1 ≤ Nat.nthRoot a m := (Nat.le_nthRoot_iff ha).2 (by simpa using Nat.succ_le_of_lt hm)
  calc (Nat.nthRoot a m + 1) ^ a
      ≤ (2 * Nat.nthRoot a m) ^ a := Nat.pow_le_pow_left (by omega) a
    _ = 2 ^ a * (Nat.nthRoot a m) ^ a := mul_pow _ _ _
    _ ≤ 2 ^ a * m := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le (.inl ha))

/-- For any reciprocal exponent `d`, multiplicative factor `c`, and additive shift `a`, eventually
every `m` with `m ^ (d + 1) ≤ κ` satisfies `(c * m + a) ^ d ≤ κ`. -/
theorem Cslib.ForMathlib.Nat.eventually_mul_add_pow_le (d c a : ℕ) :
    ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ (d + 1) ≤ κ → (c * m + a) ^ d ≤ κ := by
  let B := (c + a) ^ d
  let K := (c * B + a) ^ d
  refine eventually_atTop.mpr ⟨K, fun κ hκ m hm => ?_⟩
  rcases lt_or_ge m B with hsmall | hbig
  · exact (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.mul_le_mul_left c hsmall.le) a) d).trans hκ
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact (Nat.pow_le_pow_left (by omega : c * 0 + a ≤ c * B + a) d).trans hκ
    · have hstep : c * m + a ≤ (c + a) * m := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right a hmpos) (c * m)
      calc (c * m + a) ^ d ≤ ((c + a) * m) ^ d := Nat.pow_le_pow_left hstep d
        _ = B * m ^ d := Nat.mul_pow (c + a) m d
        _ ≤ m * m ^ d := Nat.mul_le_mul_right (m ^ d) hbig
        _ = m ^ (d + 1) := by rw [pow_succ']
        _ ≤ κ := hm
