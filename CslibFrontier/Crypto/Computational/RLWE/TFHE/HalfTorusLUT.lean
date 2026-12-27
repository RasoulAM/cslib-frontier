/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negacyclic Half-Torus Bucket Lookup Tables for TFHE

Provides a generic computable negacyclic half-torus lookup table construction for TFHE programmable
bootstrapping (`TFHE.pbs`) that partitions `[0, d)` of `ZMod (2 * d)` into `total` half-open
buckets without requiring `total ∣ d` or `Odd q` (background:
[ChillottiGamaGeorgievaIzabachene2016], [ChillottiLigierOrfilaTap2021]):

1. **`halfTorusBucketLUT` and `isNegacyclicLUT_halfTorusBucketLUT`:** maps bucket `idx < total` on
   `[0, d)` to `f idx`, negates on `[d, 2 * d)`, and guards `d = 0` and out-of-range buckets to `0`,
   satisfying `IsNegacyclicLUT d q` unconditionally.
2. **`halfTorusBucketLUT_eq`:** half-bucket decoding lemma showing any integer `μ_ms` strictly
   within `d / (2 * total)` of the midpoint of bucket `idx < total` evaluates `halfTorusBucketLUT`
   to `f idx` (deriving `0 < d` from the strict window hypothesis).
3. **`halfTorusBucket_dist_le`:** worst-case rational rescaling bound for a centered bucket encoding
   `idx * ⌊q / (2 * total)⌋ + ⌊q / (4 * total)⌋ + e`, accounting for both input error `e` and both
   integer-division truncation remainders `q % (2 * total)` and `q % (4 * total)`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions) and all theorems are
  deterministic algebraic bounds over `ZMod (2 * d)`, `ZMod q`, and `ℚ`. No probabilistic noise
  distribution, security reduction, or asymptotic runtime claim is proved.
* No divisibility `total ∣ d` or odd-modulus `Odd q` assumption is required; `d = 0` and
  `idx ≥ total` guard cleanly to `0`.
* Witness `W1` checks exact decoding and distance bounds at even `q = 2 ^ 10` (`q % 6 = 4 ≠ 0`),
  `d = 16` (`3 ∤ 16`), `total = 3`, and nonzero error `e = 1`. Witness `W2` checks `d = 0, q = 0,
  total = 0` on `isNegacyclicLUT_halfTorusBucketLUT` and `halfTorusBucketLUT`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.halfTorusBucketLUT`: generic negacyclic half-torus bucket lookup table.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_halfTorusBucketLUT`: unconditional negacyclicity of
  `halfTorusBucketLUT` for all `d`, `q`, `total`, and `f`.
* `Cslib.Crypto.RLWE.TFHE.halfTorusBucketLUT_eq`: half-bucket exact evaluation lemma without
  requiring `total ∣ d` or `Odd q`.
* `Cslib.Crypto.RLWE.TFHE.halfTorusBucket_dist_le`: rational rescaling and truncation error bound
  for centered half-torus bucket encodings.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap, *Improved Programmable Bootstrapping with
  Larger Precision and Efficient Arithmetic Circuits for TFHE*][ChillottiLigierOrfilaTap2021],
  ASIACRYPT 2021, LNCS 13092, pp. 670–699.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

/-- Generic negacyclic half-torus bucket lookup table on `ZMod (2 * d)`: partitions `[0, d)` into
`total` half-open buckets mapping bucket `idx < total` to `f idx`, negates on `[d, 2 * d)`, and
returns `0` when `d = 0` or `idx ≥ total`. -/
@[expose] def halfTorusBucketLUT (d q total : ℕ) (f : ℕ → ZMod q) (x : ZMod (2 * d)) : ZMod q :=
  if d = 0 then 0
  else
    let raw := if x.val < d then x.val else x.val - d
    let idx := raw * total / d
    let val : ZMod q := if idx < total then f idx else 0
    if x.val < d then val else -val

/-- `halfTorusBucketLUT` satisfies `IsNegacyclicLUT d q` for all `d`, `q`, `total`, and `f`
(including `d = 0`). -/
theorem isNegacyclicLUT_halfTorusBucketLUT (d q total : ℕ) (f : ℕ → ZMod q) :
    IsNegacyclicLUT d q (halfTorusBucketLUT d q total f) := by
  intro x
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [halfTorusBucketLUT]
  · have : NeZero (2 * d) := ⟨by omega⟩
    have hx : x.val < 2 * d := ZMod.val_lt x
    by_cases hlt : x.val < d
    · have hv : (x + (d : ZMod (2 * d))).val = x.val + d := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d),
          Nat.mod_eq_of_lt (by omega : x.val + d < 2 * d)]
      simp [halfTorusBucketLUT, hd.ne', hv, hlt, show ¬ x.val + d < d by omega]
    · have hv : (x + (d : ZMod (2 * d))).val = x.val - d := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d),
          show x.val + d = (x.val - d) + 2 * d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - d < 2 * d)]
      simp [halfTorusBucketLUT, hd.ne', hv, hlt, show x.val - d < d by omega]

/-- Half-bucket decoding lemma: any integer `μ_ms` strictly within `d / (2 * total)` of the
midpoint of bucket `idx < total` evaluates `halfTorusBucketLUT` to `f idx` (deriving `0 < d` from
`hwin`, without requiring `total ∣ d` or `Odd q`). -/
theorem halfTorusBucketLUT_eq (d q total : ℕ) (f : ℕ → ZMod q) (idx : ℕ) (μ_ms : ℤ)
    (hidx : idx < total)
    (hwin : |(μ_ms : ℚ) - (idx : ℚ) * (d : ℚ) / (total : ℚ) - (d : ℚ) / (2 * (total : ℚ))| <
      (d : ℚ) / (2 * (total : ℚ))) :
    halfTorusBucketLUT d q total f (μ_ms : ZMod (2 * d)) = f idx := by
  have hrat := abs_lt.mp hwin
  have hd_pos : 0 < d := by
    by_contra hd0
    simp only [Nat.eq_zero_of_not_pos hd0, Nat.cast_zero, zero_div, mul_zero, sub_zero] at hrat
    exact absurd (hrat.1.trans hrat.2) (lt_irrefl _)
  have htot_q : (0 : ℚ) < (total : ℚ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hidx)
  have hlo_q : (idx : ℚ) * (d : ℚ) < (μ_ms : ℚ) * (total : ℚ) := by
    have h1 := mul_lt_mul_of_pos_right hrat.1 htot_q
    field_simp at h1
    linarith
  have hhi_q : (μ_ms : ℚ) * (total : ℚ) < ((idx + 1 : ℕ) : ℚ) * (d : ℚ) := by
    have h2 := mul_lt_mul_of_pos_right hrat.2 htot_q
    field_simp at h2
    cast_linarith [h2]
  have hlo : idx * d < μ_ms * total := by exact_mod_cast hlo_q
  have hhi : μ_ms * total < (idx + 1) * d := by exact_mod_cast hhi_q
  have hμ_pos : 0 < μ_ms := by nlinarith
  have hμ_lt : μ_ms < d := by nlinarith
  have hval_eq : (μ_ms : ZMod (2 * d)).val = μ_ms.toNat := by
    have hnat : (μ_ms.toNat : ZMod (2 * d)) = (μ_ms : ZMod (2 * d)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hμ_pos.le]
    rw [← hnat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : μ_ms.toNat < 2 * d)]
  have hμ_lt_d : μ_ms.toNat < d := by omega
  have hdiv_eq : μ_ms.toNat * total / d = idx :=
    Nat.div_eq_of_lt_le
      (by zify; rw [Int.toNat_of_nonneg hμ_pos.le]; linarith)
      (by zify; rw [Int.toNat_of_nonneg hμ_pos.le]; linarith)
  simp only [halfTorusBucketLUT, hd_pos.ne', ↓reduceIte, hval_eq, hμ_lt_d, hdiv_eq, hidx]

/-- Rational rescaling and truncation error bound for a centered bucket encoding
`idx * ⌊q / (2 * total)⌋ + ⌊q / (4 * total)⌋ + e`: its distance under `(2 * d) / q` from the
midpoint of bucket `idx < total` is at most `(2 * d) / q * (B_e + total)`. -/
theorem halfTorusBucket_dist_le {total d q : ℕ} [NeZero q] (idx : ℕ) (hidx : idx < total)
    (e : ℤ) (B_e : ℕ) (he : |e| ≤ B_e) :
    let P_tot := 2 * total
    let μ_q : ℤ := (idx : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) + e
    |(2 * d : ℚ) / q * (μ_q : ℚ) - (idx : ℚ) * (d : ℚ) / total - (d : ℚ) / (2 * total)| ≤
      (2 * d : ℚ) / q * ((B_e + total : ℕ) : ℚ) := by
  intro P_tot μ_q
  have htot : 0 < total := Nat.zero_lt_of_lt hidx
  have hP_val : (P_tot : ℚ) = 2 * (total : ℚ) := by simp [P_tot]
  have htot_q : (0 : ℚ) < total := Nat.cast_pos.mpr htot
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hP_pos : (0 : ℚ) < P_tot := by positivity
  have he_q : |(e : ℚ)| ≤ B_e := by exact_mod_cast he
  set t1 : ℚ := (P_tot : ℚ) / q * ((idx : ℤ) * (q / P_tot : ℕ) + e) - idx
  set t2 : ℚ := ((2 * P_tot : ℕ) : ℚ) / q * ((1 : ℤ) * (q / (2 * P_tot) : ℕ)) - 1
  have h1 : |t1| ≤ (P_tot : ℚ) / q * |(e : ℚ)| + idx * (q % P_tot : ℕ) / q :=
    abs_scaled_div_sub_le (q := q) (p := P_tot) idx e
  have h2 : |t2| ≤ ((q % (2 * P_tot) : ℕ) : ℚ) / q := by
    simpa [t2] using abs_scaled_div_sub_le (q := q) (p := 2 * P_tot) 1 0
  have hsplit : (2 * d : ℚ) / q * (μ_q : ℚ) - (idx : ℚ) * (d : ℚ) / total -
      (d : ℚ) / (2 * total) = (d : ℚ) / total * t1 + (d : ℚ) / (2 * total) * t2 := by
    simp only [μ_q, t1, t2, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, hP_val]
    field_simp
    ring
  rw [hsplit]
  have hd1 : (0 : ℚ) ≤ (d : ℚ) / total := by positivity
  have hd2 : (0 : ℚ) ≤ (d : ℚ) / (2 * total) := by positivity
  have htri : |(d : ℚ) / total * t1 + (d : ℚ) / (2 * total) * t2| ≤
      (d : ℚ) / total * |t1| + (d : ℚ) / (2 * total) * |t2| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg hd2]
  have hmod1 : (idx : ℚ) * ((q % P_tot : ℕ) : ℚ) / P_tot ≤ idx := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.mod_lt q (by omega)).le) hP_pos.le)
  have hmod2 : ((q % (2 * P_tot) : ℕ) : ℚ) / (2 * P_tot) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (Nat.mod_lt q (by omega)).le) (by positivity)
  have hidx1 : (idx : ℚ) + 1 ≤ total := by cast_linarith [hidx]
  have hfact : (d : ℚ) / total * ((P_tot : ℚ) / q * |(e : ℚ)| + idx * (q % P_tot : ℕ) / q) +
      (d : ℚ) / (2 * total) * ((q % (2 * P_tot) : ℕ) / q) =
      (2 * d : ℚ) / q * (|(e : ℚ)| + idx * ((q % P_tot : ℕ) : ℚ) / P_tot +
        ((q % (2 * P_tot) : ℕ) : ℚ) / (2 * P_tot)) := by
    rw [hP_val]
    field_simp
  rw [Nat.cast_add]
  exact htri.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 hd1)
    (mul_le_mul_of_nonneg_left h2 hd2)).trans (hfact.le.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))

/-! ### Non-Vacuous Active and Boundary Witnesses -/

-- Witness W1: even `q = 2 ^ 10` (`q % 6 = 4 ≠ 0`), `d = 16` (`3 ∤ 16`), `total = 3`, `idx = 2`,
-- nonzero error `e = 1`.
private example :
    let q := 2 ^ 10
    let f : ℕ → ZMod q := fun k => (7 * k + 3 : ZMod q)
    let μ_q : ℤ := (2 : ℤ) * (q / 6 : ℕ) + (q / 12 : ℕ) + 1
    IsNegacyclicLUT 16 q (halfTorusBucketLUT 16 q 3 f) ∧
      halfTorusBucketLUT 16 q 3 f ((13 : ℤ) : ZMod 32) = 17 ∧
      |(2 * 16 : ℚ) / q * (μ_q : ℚ) - (2 : ℚ) * 16 / 3 - 16 / (2 * 3)| ≤
        (2 * 16 : ℚ) / q * ((1 + 3 : ℕ) : ℚ) := by
  refine ⟨isNegacyclicLUT_halfTorusBucketLUT 16 (2 ^ 10) 3 _, ?_, ?_⟩
  · rw [halfTorusBucketLUT_eq 16 (2 ^ 10) 3 (fun k => (7 * k + 3 : ZMod (2 ^ 10))) 2 13
      (by decide) (by norm_num)]
    norm_num
  · exact halfTorusBucket_dist_le (total := 3) (d := 16) (q := 2 ^ 10) 2 (by decide) 1 1
      (by norm_num)

-- Witness W2: degenerate `d = 0, q = 0, total = 0`.
private example :
    IsNegacyclicLUT 0 0 (halfTorusBucketLUT 0 0 0 (fun _ => 5)) ∧
      halfTorusBucketLUT 0 0 0 (fun _ => 5) 42 = 0 :=
  ⟨isNegacyclicLUT_halfTorusBucketLUT 0 0 0 _, rfl⟩

end Cslib.Crypto.RLWE.TFHE
