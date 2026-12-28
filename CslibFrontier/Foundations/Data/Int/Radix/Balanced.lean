/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Balanced base-`b` decomposition of integers

`Cslib.Radix.intDecomp b d x` splits an integer `x` into `d` limbs in base `b`, least significant
first. Each limb below the top one is the centered residue `ZMod.valMinAbs` of the running quotient
modulo `b`, which for `b ≠ 0` lies in `(-b / 2, b / 2]`; the top limb stores the quotient that
remains. For `1 ≤ d` the weighted sum of the limbs is therefore always `x`, and for `2 ≤ b` the
top limb of a decomposition into `d + 1` limbs is `0` exactly when `x` is a weighted sum of `d`
balanced digits.

## Main definitions

* `Cslib.Radix.intDecomp`: balanced base-`b` decomposition of an integer into `d` limbs.
* `Cslib.Radix.intDecompLimbBound`: a bound on every limb of the decomposition of an integer of
  absolute value at most `M`.

## Main results

* `Cslib.Radix.intDecomp_recomp`: for `1 ≤ d`, `∑ ℓ, b ^ ℓ * intDecomp b d x ℓ = x`.
* `Cslib.Radix.intDecomp_zero`, `Cslib.Radix.intDecomp_one_base`: non-top limbs vanish for `x = 0`
  (for any base `B`) and for base `1`.
* `Cslib.Radix.intDecomp_abs_le`: every limb is at most `intDecompLimbBound b d M` in absolute
  value when `|x| ≤ M` and `1 ≤ b`.
* `Cslib.Radix.intDecomp_castSucc_mem_Ioc`, `Cslib.Radix.abs_intDecomp_castSucc_le`: for
  `b ≠ 0`, twice a limb below the top one lies in `(-b, b]`, so its absolute value is at most
  `b / 2`.
* `Cslib.Radix.intDecomp_castSucc_eq_ediv`, `Cslib.Radix.signedCarry_eq_zero_of_lt`: closed-form
  carry quotient formula (for any even `B`, including `B = 0`) and carry vanishing bound (for
  `4 ≤ B`).
* `Cslib.Radix.intDecomp_last_eq_zero_iff`: for `2 ≤ b`, the top limb of `intDecomp b (d + 1) x`
  is `0` if and only if
  `-((b - 1) / 2) * (b ^ d - 1) ≤ (b - 1) * x ≤ (b / 2) * (b ^ d - 1)`.
-/

public section

namespace Cslib.Radix

private theorem dvd_sub_valMinAbs (b : ℕ) (x : ℤ) :
    (b : ℤ) ∣ x - (x : ZMod b).valMinAbs :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp
    (by simp only [Int.cast_sub, ZMod.coe_valMinAbs, sub_self])

/-- Balanced base-`b` decomposition of an integer `x` into `d` limbs using `ZMod.valMinAbs`,
storing the remaining quotient in the top limb so reconstruction holds unconditionally for all
`d ≥ 1`. -/
@[expose] def intDecomp (b : ℕ) : (d : ℕ) → ℤ → Fin d → ℤ
  | 0, _ => Fin.elim0
  | 1, x => fun _ => x
  | d + 2, x =>
    let r := (x : ZMod b).valMinAbs
    Fin.cons r (intDecomp b (d + 1) ((x - r) / (b : ℤ)))

/-- Unconditional reconstruction for `intDecomp` whenever `1 ≤ d` (including `b = 0`, where
`ZMod 0 = ℤ` and `valMinAbs` is the identity). -/
theorem intDecomp_recomp (b : ℕ) : ∀ (d : ℕ) (_ : 1 ≤ d) (x : ℤ),
    (∑ ℓ : Fin d, (b : ℤ) ^ ℓ.val * intDecomp b d x ℓ) = x
  | 0, hd, _ => by omega
  | 1, _, x => by simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, intDecomp]
  | d + 2, _, x => by
    rw [Fin.sum_univ_succ]
    set r := (x : ZMod b).valMinAbs
    have htail : (∑ i : Fin (d + 1), (b : ℤ) ^ i.succ.val * intDecomp b (d + 2) x i.succ) =
        (b : ℤ) * ∑ i : Fin (d + 1),
          (b : ℤ) ^ i.val * intDecomp b (d + 1) ((x - r) / (b : ℤ)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [intDecomp, Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc, r]
    rw [htail, intDecomp_recomp b (d + 1) (Nat.succ_pos d) _]
    simp only [Fin.val_zero, pow_zero, one_mul, intDecomp, Fin.cons_zero]
    have hmul : (b : ℤ) * ((x - r) / (b : ℤ)) = x - r :=
      Int.mul_ediv_cancel' (dvd_sub_valMinAbs b x)
    change r + (b : ℤ) * ((x - r) / (b : ℤ)) = x
    linarith

/-- Per-limb `ℓ_∞` upper bound for `intDecomp b d x` given `|x| ≤ M`. -/
@[expose] def intDecompLimbBound (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, M => M
  | d + 2, M => max (b / 2) (intDecompLimbBound b (d + 1) ((M + b / 2) / b))

/-- Every limb of `intDecomp b d x` has absolute value at most `intDecompLimbBound b d M` when
`1 ≤ b`. -/
theorem intDecomp_abs_le {b : ℕ} (hb : 1 ≤ b) : ∀ (d M : ℕ) {x : ℤ}, |x| ≤ (M : ℤ) →
    ∀ ℓ : Fin d, |intDecomp b d x ℓ| ≤ (intDecompLimbBound b d M : ℤ)
  | 0, _, _, _, ℓ => ℓ.elim0
  | 1, _, _, hx, _ => by simpa only [intDecomp, intDecompLimbBound] using hx
  | d + 2, M, x, hx, ℓ => by
    have : NeZero b := ⟨by omega⟩
    have hr_le : |(x : ZMod b).valMinAbs| ≤ ((b / 2 : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (x : ZMod b)
    refine Fin.cases ?_ (fun i => ?_) ℓ
    · simp only [intDecomp, Fin.cons_zero, intDecompLimbBound, Nat.cast_max]
      exact hr_le.trans (le_max_left _ _)
    · simp only [intDecomp, Fin.cons_succ, intDecompLimbBound, Nat.cast_max]
      set r := (x : ZMod b).valMinAbs
      have hmul : (b : ℤ) * ((x - r) / (b : ℤ)) = x - r :=
        Int.mul_ediv_cancel' (dvd_sub_valMinAbs b x)
      have habs_mul : (b : ℤ) * |(x - r) / (b : ℤ)| ≤ ((M + b / 2 : ℕ) : ℤ) := by
        calc (b : ℤ) * |(x - r) / (b : ℤ)|
            = |(b : ℤ) * ((x - r) / (b : ℤ))| := by rw [abs_mul, Int.abs_natCast]
          _ = |x - r| := by rw [hmul]
          _ ≤ |x| + |r| := abs_sub x r
          _ ≤ (M : ℤ) + ((b / 2 : ℕ) : ℤ) := add_le_add hx hr_le
          _ = ((M + b / 2 : ℕ) : ℤ) := by push_cast; rfl
      have hq_le : |(x - r) / (b : ℤ)| ≤ (((M + b / 2) / b : ℕ) : ℤ) := by
        rw [show (((M + b / 2) / b : ℕ) : ℤ) = ((M + b / 2 : ℕ) : ℤ) / (b : ℤ) by norm_cast]
        exact (Int.le_ediv_iff_mul_le (by exact_mod_cast (show 0 < b by omega))).mpr
          (by rwa [mul_comm])
      exact (intDecomp_abs_le hb (d + 1) ((M + b / 2) / b) hq_le i).trans (le_max_right _ _)

/-- For `b ≠ 0`, twice a limb of `intDecomp b (d + 1) x` below the top one lies in `(-b, b]`: the
limb is a centered residue modulo `b`, and a tie is resolved to `b / 2`, not to `-(b / 2)`. -/
theorem intDecomp_castSucc_mem_Ioc (b : ℕ) [NeZero b] :
    ∀ (d : ℕ) (x : ℤ) (j : Fin d), intDecomp b (d + 1) x j.castSucc * 2 ∈ Set.Ioc (-(b : ℤ)) b
  | 0, _, j => j.elim0
  | d + 1, x, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [intDecomp, Fin.castSucc_zero, Fin.cons_zero] using
        ZMod.valMinAbs_mem_Ioc (x : ZMod b)
    · simpa only [intDecomp, Fin.castSucc_succ, Fin.cons_succ] using
        intDecomp_castSucc_mem_Ioc b d _ i

/-- For `b ≠ 0`, every limb of `intDecomp b (d + 1) x` below the top one has absolute value at
most `b / 2`. -/
theorem abs_intDecomp_castSucc_le (b : ℕ) [NeZero b] (d : ℕ) (x : ℤ) (j : Fin d) :
    |intDecomp b (d + 1) x j.castSucc| ≤ (b / 2 : ℕ) := by
  have h := Set.mem_Ioc.mp (intDecomp_castSucc_mem_Ioc b d x j)
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- For `2 ≤ b`, the top limb of `intDecomp b (d + 1) x` is `0` if and only if `x` lies in the
range of sums of `d` balanced base-`b` digits:
`-((b - 1) / 2) * (b ^ d - 1) ≤ (b - 1) * x ≤ (b / 2) * (b ^ d - 1)`. -/
theorem intDecomp_last_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) (d : ℕ) (x : ℤ) :
    intDecomp b (d + 1) x (Fin.last d) = 0 ↔
      -((((b - 1) / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1)) ≤ ((b : ℤ) - 1) * x ∧
        ((b : ℤ) - 1) * x ≤ ((b / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1) := by
  have : NeZero b := ⟨by omega⟩
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have hgeom : ∑ j : Fin d, (b : ℤ) ^ j.val * ((b : ℤ) - 1) = (b : ℤ) ^ d - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (b : ℤ) ^ j * ((b : ℤ) - 1)), ← Finset.sum_mul,
      geom_sum_mul]
  have hdig (j : Fin d) : -(((b - 1) / 2 : ℕ) : ℤ) ≤ intDecomp b (d + 1) x j.castSucc ∧
      intDecomp b (d + 1) x j.castSucc ≤ ((b / 2 : ℕ) : ℤ) := by
    have h := Set.mem_Ioc.mp (intDecomp_castSucc_mem_Ioc b d x j)
    constructor <;> omega
  have hw (j : Fin d) : (0 : ℤ) ≤ (b : ℤ) ^ j.val * ((b : ℤ) - 1) :=
    mul_nonneg (by positivity) hb1.le
  have hlo : -((((b - 1) / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1)) ≤
      ((b : ℤ) - 1) * ∑ j : Fin d, (b : ℤ) ^ j.val * intDecomp b (d + 1) x j.castSucc := by
    rw [← hgeom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by
      linarith [mul_le_mul_of_nonneg_left (hdig j).1 (hw j)]
  have hhi : ((b : ℤ) - 1) * ∑ j : Fin d, (b : ℤ) ^ j.val * intDecomp b (d + 1) x j.castSucc ≤
      ((b / 2 : ℕ) : ℤ) * ((b : ℤ) ^ d - 1) := by
    rw [← hgeom, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      linarith [mul_le_mul_of_nonneg_left (hdig j).2 (hw j)]
  have hrec := intDecomp_recomp b (d + 1) d.succ_pos x
  rw [Fin.sum_univ_castSucc] at hrec
  simp only [Fin.val_castSucc, Fin.val_last] at hrec
  constructor
  · intro h0
    rw [h0, mul_zero, add_zero] at hrec
    exact hrec ▸ ⟨hlo, hhi⟩
  · rintro ⟨h1, h2⟩
    have hP : (0 : ℤ) < ((b : ℤ) - 1) * (b : ℤ) ^ d := mul_pos hb1 (by positivity)
    have hsplit : (((b / 2 : ℕ) : ℤ) + (((b - 1) / 2 : ℕ) : ℤ)) * ((b : ℤ) ^ d - 1) =
        ((b : ℤ) - 1) * ((b : ℤ) ^ d - 1) := by
      rw [show ((b / 2 : ℕ) : ℤ) + (((b - 1) / 2 : ℕ) : ℤ) = (b : ℤ) - 1 by omega]
    have hx : ((b : ℤ) - 1) * x =
        ((b : ℤ) - 1) * ∑ j : Fin d, (b : ℤ) ^ j.val * intDecomp b (d + 1) x j.castSucc +
          ((b : ℤ) - 1) * (b : ℤ) ^ d * intDecomp b (d + 1) x (Fin.last d) := by
      linear_combination (1 - (b : ℤ)) * hrec
    have hlt : intDecomp b (d + 1) x (Fin.last d) < 1 :=
      lt_of_mul_lt_mul_left (by linarith) hP.le
    have hgt : -1 < intDecomp b (d + 1) x (Fin.last d) :=
      lt_of_mul_lt_mul_left (by linarith) hP.le
    omega

/-- Every non-top limb of `intDecomp B (ℓ + 1) 0` is `0` for every base `B : ℕ`. -/
theorem intDecomp_zero (B : ℕ) :
    ∀ {ℓ : ℕ} (j : Fin ℓ), intDecomp B (ℓ + 1) 0 j.castSucc = 0
  | 0, j => j.elim0
  | _ + 1, j => Fin.cases (by simp [intDecomp])
      (fun i => by simpa [intDecomp, Fin.castSucc_succ] using intDecomp_zero B i) j

/-- Every non-top limb of `intDecomp 1 (ℓ + 1) x` is `0`. -/
theorem intDecomp_one_base :
    ∀ {ℓ : ℕ} (x : ℤ) (j : Fin ℓ), intDecomp 1 (ℓ + 1) x j.castSucc = 0
  | 0, _, j => j.elim0
  | _ + 1, x, j => Fin.cases
      (by simp [intDecomp, Subsingleton.elim (x : ZMod 1) 0])
      (fun i => by simpa [intDecomp, Fin.castSucc_succ] using intDecomp_one_base _ i) j

private theorem geom_step_eq {B : ℕ} (hB : 2 ≤ B) (r : ℕ) :
    1 + B * ((B ^ r - 1) / (B - 1)) = (B ^ (r + 1) - 1) / (B - 1) := by
  have hd (n : ℕ) : B - 1 ∣ B ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow B 1 n
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < B - 1)
  rw [Nat.mul_div_cancel' (hd (r + 1)), mul_add, mul_one, ← mul_assoc, mul_comm (B - 1) B,
    mul_assoc, Nat.mul_div_cancel' (hd r)]
  zify [Nat.one_le_pow r B (by omega), Nat.one_le_pow (r + 1) B (by omega), show 1 ≤ B by omega]
  rw [pow_succ']
  linear_combination

private theorem valMinAbs_step_eq_ediv_add {B : ℕ} (heven : 2 ∣ B) (x : ℤ) :
    (x - (x : ZMod B).valMinAbs) / (B : ℤ) = (x + ((B / 2 - 1 : ℕ) : ℤ)) / (B : ℤ) := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [Nat.cast_zero, Int.ediv_zero]
  have hB : 2 ≤ B := by
    obtain ⟨m, rfl⟩ := heven
    omega
  have : NeZero B := ⟨hB0⟩
  have hBpos : (0 : ℤ) < B := by omega
  have hnn := Int.emod_nonneg x hBpos.ne'
  have hlt := Int.emod_lt_of_pos x hBpos
  have hx := Int.mul_ediv_add_emod x (B : ℤ)
  have hB2 : 2 * (B / 2) = B := by omega
  have hhm : ((B / 2 - 1 : ℕ) : ℤ) = (B / 2 : ℕ) - 1 := by omega
  have hBpos' : (B : ℤ) ≠ 0 := hBpos.ne'
  by_cases h : x % (B : ℤ) ≤ (B / 2 : ℕ)
  · have hv : (x : ZMod B).valMinAbs = x % (B : ℤ) :=
      (ZMod.valMinAbs_spec (x : ZMod B) (x % (B : ℤ))).mpr ⟨by simp, by omega, by omega⟩
    have hz : (x % (B : ℤ) + ((B / 2 - 1 : ℕ) : ℤ)) / (B : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hv, show x - x % B = B * (x / B) by linarith,
      show x + (B / 2 - 1 : ℕ) = B * (x / B) + (x % B + (B / 2 - 1 : ℕ)) by linarith,
      Int.mul_ediv_cancel_left _ hBpos', Int.mul_add_ediv_left _ _ hBpos', hz, add_zero]
  · have hv : (x : ZMod B).valMinAbs = x % (B : ℤ) - B :=
      (ZMod.valMinAbs_spec (x : ZMod B) (x % (B : ℤ) - B)).mpr
        ⟨by
          rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
          simp, by omega, by omega⟩
    have hz : (x % (B : ℤ) + ((B / 2 - 1 : ℕ) : ℤ) - B) / (B : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hv, show x - (x % B - B) = B * (x / B + 1) by linarith,
      show x + (B / 2 - 1 : ℕ) = B * (x / B + 1) + (x % B + (B / 2 - 1 : ℕ) - B) by linarith,
      Int.mul_ediv_cancel_left _ hBpos', Int.mul_add_ediv_left _ _ hBpos', hz, add_zero]

/-- Closed-form formula for any non-top limb of `intDecomp B (ℓ + 1) x` for any even `B : ℕ`
(including `B = 0`). -/
theorem intDecomp_castSucc_eq_ediv {B : ℕ} (heven : 2 ∣ B) :
    ∀ {ℓ : ℕ} (x : ℤ) (j : Fin ℓ),
      intDecomp B (ℓ + 1) x j.castSucc =
        (((x + ((B / 2 - 1 : ℕ) : ℤ) * (((B ^ j.val - 1) / (B - 1) : ℕ) : ℤ)) /
          ((B ^ j.val : ℕ) : ℤ)) : ZMod B).valMinAbs
  | 0, _, j => j.elim0
  | _ + 1, x, j => Fin.cases (by simp [intDecomp]) (fun i => by
      by_cases hB0 : B = 0
      · subst hB0
        simp only [intDecomp, Fin.castSucc_succ, Fin.cons_succ, Nat.cast_zero, Int.ediv_zero,
          intDecomp_zero, Fin.val_succ, zero_pow (Nat.succ_ne_zero _), Int.cast_zero,
          ZMod.valMinAbs_zero]
      have hB : 2 ≤ B := by
        obtain ⟨m, rfl⟩ := heven
        omega
      have hBpos : (0 : ℤ) < B := by omega
      simp only [intDecomp, Fin.castSucc_succ, Fin.cons_succ]
      rw [intDecomp_castSucc_eq_ediv heven _ i, valMinAbs_step_eq_ediv_add heven x,
        ← Int.add_mul_ediv_right _ _ hBpos.ne',
        show x + ((B / 2 - 1 : ℕ) : ℤ) +
          ((B / 2 - 1 : ℕ) : ℤ) * (((B ^ i.val - 1) / (B - 1) : ℕ) : ℤ) * (B : ℤ) =
          x + ((B / 2 - 1 : ℕ) : ℤ) * (((B ^ (i.val + 1) - 1) / (B - 1) : ℕ) : ℤ) by
          rw [← geom_step_eq hB i.val]
          push_cast
          linear_combination,
        Int.ediv_ediv_of_nonneg hBpos.le]
      simp only [Fin.val_succ, pow_succ', Nat.cast_mul]) j

/-- For `4 ≤ B`, the closed-form balanced base-`B` carry quotient at limb `r > k` vanishes
whenever `|y| ≤ B ^ k`. -/
theorem signedCarry_eq_zero_of_lt {B : ℕ} (hB4 : 4 ≤ B) :
    ∀ k (y : ℤ), |y| ≤ ((B : ℕ) : ℤ) ^ k → ∀ r, k < r →
      (y + ((B / 2 - 1 : ℕ) : ℤ) * (((B ^ r - 1) / (B - 1) : ℕ) : ℤ)) /
        ((B ^ r : ℕ) : ℤ) = 0
  | 0, y, hy, r, hr => by
    set g := (B ^ r - 1) / (B - 1)
    have hmul : (B - 1) * g = B ^ r - 1 :=
      Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow B 1 r)
    have hpr : B ≤ B ^ r := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ B) hr
    have h1 : 2 * ((B / 2 - 1) * g) ≤ (B - 2) * g := by
      simpa [mul_assoc] using Nat.mul_le_mul_right g (show 2 * (B / 2 - 1) ≤ B - 2 by omega)
    have h2 : 1 ≤ g := Nat.div_pos (by omega) (by omega)
    have hsub : (B - 2) * g + g = B ^ r - 1 := by
      rw [← add_one_mul, show B - 2 + 1 = B - 1 by omega, hmul]
    have h3 : (1 : ℤ) ≤ ((B / 2 - 1 : ℕ) : ℤ) * (g : ℤ) := by
      exact_mod_cast Nat.mul_le_mul (show 1 ≤ B / 2 - 1 by omega) h2
    have hltZ : ((B / 2 - 1 : ℕ) : ℤ) * (g : ℤ) + 1 < ((B ^ r : ℕ) : ℤ) := by
      exact_mod_cast (by omega : (B / 2 - 1) * g + 1 < B ^ r)
    have ⟨_, _⟩ := abs_le.mp (pow_zero (B : ℤ) ▸ hy)
    exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
  | _ + 1, _, _, 0, hr => by omega
  | k + 1, y, hy, r' + 1, hr => by
    have hBpos : (0 : ℤ) < B := by omega
    have ⟨h1, h2⟩ := abs_le.mp (pow_succ' (B : ℤ) k ▸ hy)
    have hhalf : ((B / 2 - 1 : ℕ) : ℤ) < (B : ℤ) := by omega
    have hy' : |(y + ((B / 2 - 1 : ℕ) : ℤ)) / (B : ℤ)| ≤ (B : ℤ) ^ k := abs_le.mpr
      ⟨(Int.le_ediv_iff_mul_le hBpos).mpr (by linarith),
       Int.lt_add_one_iff.mp <| (Int.ediv_lt_iff_lt_mul hBpos).mpr
         (by linarith [add_mul ((B : ℤ) ^ k) 1 (B : ℤ),
           mul_comm (B : ℤ) ((B : ℤ) ^ k), one_mul (B : ℤ)])⟩
    have heq :
        (y + ((B / 2 - 1 : ℕ) : ℤ) * (((B ^ (r' + 1) - 1) / (B - 1) : ℕ) : ℤ)) /
          ((B ^ (r' + 1) : ℕ) : ℤ) =
        ((y + ((B / 2 - 1 : ℕ) : ℤ)) / (B : ℤ) +
          ((B / 2 - 1 : ℕ) : ℤ) * (((B ^ r' - 1) / (B - 1) : ℕ) : ℤ)) /
          ((B ^ r' : ℕ) : ℤ) := by
      rw [← Int.add_mul_ediv_right _ _ hBpos.ne', Int.ediv_ediv_of_nonneg hBpos.le,
        ← geom_step_eq (by omega) r', pow_succ', Nat.cast_mul]
      congr 1
      push_cast
      linear_combination
    exact heq ▸ signedCarry_eq_zero_of_lt hB4 k _ hy' r' (by omega)

end Cslib.Radix
