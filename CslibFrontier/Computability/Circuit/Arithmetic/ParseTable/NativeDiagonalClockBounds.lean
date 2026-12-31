/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cost bounds for the diagonal schedule

## Main definitions

`diagonalPositionCost` bounds fixed work per position. `diagonalIssueCost` collects
the width-dependent coefficients of the record and position terms. `diagonalWork` is the work
that the common clock multiplier `1000 * (wc + 1) ^ 4` scales. `diagonalRecordCharge` is the
number of payload bits of the records.

## Main results

`diagonal_record_charge` cancels the low-bit factors and accounts for rounding.
`diagonal_issue_bound` bounds the total work directly by the polynomial times the
reservation budget. A comparison with an external clock can then be applied separately.
Both comparisons are arithmetic. The real powers give decay when the corresponding
exponents are positive, in particular when `ε > 0` and `δ > 0`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Real

/-- The part of the per-position charge independent of the variable-length records.
The public word width bounds both the directory digits and the binary clock length. -/
@[expose] def diagonalPositionCost (deg Kcard C_adm C_tpp gUnit iUnit gBits fGrowth w : ℕ) : ℕ :=
  w + 1 + (deg + 1) * (2 * (w + 1) + 1) + Kcard * (w + 1) + 1 +
    (C_tpp * (w + 1 + fGrowth + 11) + C_adm + w + 1) +
    2 * (gUnit + iUnit) * (w + 1 + fGrowth + gBits + 10) + deg * (2 * (w + 1)) + 1

/-- A polynomial in the word width covers the fixed coefficients of both savings. -/
@[expose] def diagonalIssueCost (deg Kcard C_adm C_T C_tpp hdrBound gUnit iUnit gBits fGrowth
    energy w : ℕ) : ℕ :=
  1000 * (w + 1) ^ 4 * (1 + 8 * (w + 6) ^ 4 * (257 * deg + energy) +
    32 * (w + 6) * ((600 * C_T + 4 * hdrBound + 2000) * (w + 6) + 3 * C_T +
      diagonalPositionCost deg Kcard C_adm C_tpp gUnit iUnit gBits fGrowth w))

/-- The work of the diagonal verifier that its clock scales by `1000 * (wc + 1) ^ 4`: for each of
the `J` jobs, a base of `base` bits, a halo of `halo` rows, `wc + 1` lane bits, `deg + 1`
directory words of `qDir + 1` bits and `Kcard` claim words of `digits + 1` bits; for each of the
`volume` positions, `tpp + adm + wc + 1` steps; and `G` guess bits, `Rc` payload bits and the
`qDir`-bit directory words of the `E` arcs. -/
@[expose] def diagonalWork (J E G Rc deg qDir base halo wc Kcard digits volume tpp adm : ℕ) : ℕ :=
  J * (base + halo + (wc + 1) + (deg + 1) * (qDir + 1) + Kcard * (digits + 1) + 1) +
    volume * (tpp + adm + wc + 1) + G + Rc + E * qDir + 1

/-- The payload bits of the records at `h` lanes, input width `W`, degree `deg`, depth `depth` and
an extent constant `C_en`: `⌈h * 2 ^ h * (deg * W + C_en) / 2 ^ depth⌉₊`. -/
@[expose] noncomputable def diagonalRecordCharge (h W deg depth : ℕ) (C_en : ℝ) : ℕ :=
  ⌈(((h * 2 ^ h : ℕ) : ℝ) * ((deg : ℝ) * W + C_en)) / (2 : ℝ) ^ depth⌉₊

/-- The low bits in the width cancel the low bits in the number of positions.
The resulting bound has a depth-dependent factor and one rounding word. -/
theorem diagonal_record_charge
    {deg n wc U low depth h W0 Rc : ℕ}
    {δ C_en : ℝ} (hn : (0 : ℝ) < n)
    (hh_wc : h ≤ wc + 6)
    (hW0_cube : W0 ≤ 257 * 2 ^ low * (wc + 6) ^ 3)
    (h2h_real : ((2 ^ h : ℕ) : ℝ) ≤ 4 * (U : ℝ) / ((2 ^ low : ℕ) : ℝ))
    (hdepth : (1 / 2 : ℝ) * (n : ℝ) ^ δ ≤ (2 : ℝ) ^ depth)
    (hRc : Rc ≤ diagonalRecordCharge h W0 deg depth C_en) :
    (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
      ((8 * (wc + 6) ^ 4 * (257 * deg + ⌈C_en⌉₊) : ℕ) : ℝ) := by
  have hW : (W0 : ℝ) ≤ 257 * (((2 ^ low : ℕ) : ℝ) * ((wc + 6 : ℕ) : ℝ) ^ 3) := by
    rw [← mul_assoc]
    exact_mod_cast hW0_cube
  have hscale : (1 : ℝ) ≤ ((2 ^ low : ℕ) : ℝ) * ((wc + 6 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (show 1 ≤ 2 ^ low * (wc + 6) ^ 3 from Nat.mul_pos
      (Nat.two_pow_pos _) (Nat.pow_pos (by omega)))
  have hTW : (deg : ℝ) * W0 + C_en ≤
      (257 * (deg : ℝ) + ⌈C_en⌉₊) * (((2 ^ low : ℕ) : ℝ) * ((wc + 6 : ℕ) : ℝ) ^ 3) := by
    rw [add_mul, mul_comm 257, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
      ((Nat.le_ceil C_en).trans (le_mul_of_one_le_right (by positivity) hscale))
  have hnum : (((h * 2 ^ h : ℕ) : ℝ) * ((deg : ℝ) * W0 + C_en)) ≤
      4 * ((wc + 6 : ℕ) : ℝ) ^ 4 * (257 * (deg : ℝ) + ⌈C_en⌉₊) * (U : ℝ) := by
    rw [Nat.cast_mul]
    have hh : (h : ℝ) ≤ ((wc + 6 : ℕ) : ℝ) := by exact_mod_cast hh_wc
    refine (mul_le_mul_of_nonneg_left hTW (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hh h2h_real (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    field_simp
  have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hdepth
  refine (Nat.cast_le.mpr (hRc.trans (Nat.ceil_mono hdiv))).trans ?_
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans_eq ?_
  rw [Real.rpow_neg hn.le]
  push_cast
  ring

/-- The ratio of the position saving to the cost of each local record saves
another `7 / 400` of the local clock exponent. -/
private theorem position_charge {h wc U m n : ℕ} {ε : ℝ}
    (hn : (0 : ℝ) < n) (hm : (0 : ℝ) < m) (hw : h ≤ wc + 6)
    (hpos : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ))
    (hsave : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ)) :
    ((max h 1 * 2 ^ h : ℕ) : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) ≤
      (U : ℝ) * (n : ℝ) ^ (-(7 * ε / 400)) * ((32 * (wc + 6) : ℕ) : ℝ) := by
  have hw' : (↑(max h 1) : ℝ) ≤ ((wc + 6 : ℕ) : ℝ) := by exact_mod_cast max_le hw (by omega)
  rw [Nat.cast_mul, Real.rpow_neg hn.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hw' hpos (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [show (1 / 20 : ℝ) = 13 / 400 + 7 / 400 by norm_num, Real.rpow_add hm]
  refine le_trans (b := 16 * U * (↑(wc + 6 : ℕ) : ℝ) /
    ((1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400))) ?_ ?_
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) hsave)
    exact le_of_eq (by field_simp)
  · exact le_of_eq (by push_cast; ring)

/-- Count the non-record terms using one charge per position. -/
private theorem position_work (base halo adm Kcard : ℕ)
    {wc m h J E G qDir tpp deg C_tpp gUnit iUnit gBits fGrowth : ℕ}
    (hd : m.log2 ≤ wc) (hq : qDir ≤ 2 * (m.log2 + 1))
    (hJ : J ≤ h * 2 ^ h) (hE : E ≤ (h * 2 ^ h) * deg)
    (hG : G ≤ (h * 2 ^ h) * (2 * (gUnit + iUnit) * (m.log2 + 1 + fGrowth + gBits + 10)))
    (ht : tpp ≤ C_tpp * (m.log2 + 1 + fGrowth + 11)) :
    J * (base + halo + (wc + 1) + (deg + 1) * (qDir + 1) + Kcard * (m.log2 + 1) + 1) +
      h * 2 ^ h * (tpp + adm + wc + 1) + G + E * qDir + 2 ≤
    max h 1 * 2 ^ h * (base + halo +
      diagonalPositionCost deg Kcard adm C_tpp gUnit iUnit gBits fGrowth wc) := by
  let H := max h 1 * 2 ^ h
  by_cases hz : h = 0
  · simp only [hz, Nat.zero_mul, nonpos_iff_eq_zero] at hJ hE hG
    simp only [hz, hJ, hE, hG, diagonalPositionCost, Nat.zero_mul, pow_zero, Nat.mul_one,
      max_eq_right (Nat.zero_le 1), Nat.one_mul]
    omega
  have h₁ : 2 ≤ H := (Nat.le_self_pow hz 2).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hH : h * 2 ^ h ≤ H := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hq' : qDir ≤ 2 * (wc + 1) := by omega
  calc
    _ ≤ H * (base + halo + (wc + 1) + (deg + 1) * (2 * (wc + 1) + 1) + Kcard * (wc + 1) + 1) +
        H * (C_tpp * (wc + 1 + fGrowth + 11) + adm + wc + 1) +
        H * (2 * (gUnit + iUnit) * (wc + 1 + fGrowth + gBits + 10)) +
        H * deg * (2 * (wc + 1)) + H := by
      refine add_le_add (add_le_add (add_le_add (add_le_add
        (Nat.mul_le_mul (hJ.trans hH) ?_) (Nat.mul_le_mul hH ?_))
        (hG.trans ?_)) (Nat.mul_le_mul hE hq' |>.trans ?_)) h₁ <;> gcongr
      exact ht.trans (by gcongr)
    _ = _ := by unfold H diagonalPositionCost; ring

/-- Both charges fit the same issue estimate. Its polynomial is fixed before the
reservation exponent is selected. -/
theorem diagonal_issue_bound {wc m h J E G qDir base halo tpp adm deg Kcard C_tpp
    gUnit iUnit gBits fGrowth C_T hdrBound n U Rc : ℕ} {ε δ : ℝ} {energy : ℕ}
    (hn : (0 : ℝ) < n)
    (hw : h ≤ wc + 6) (hd : m.log2 ≤ wc) (hq : qDir ≤ 2 * (m.log2 + 1))
    (hpos : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ))
    (hsave : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ))
    (hhalo : (halo : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hbase : (base : ℝ) ≤ (600 * (C_T : ℝ) + 4 * (hdrBound : ℝ) + 2000) *
      ((wc + 6 : ℕ) : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hJ : J ≤ h * 2 ^ h) (hE : E ≤ (h * 2 ^ h) * deg)
    (hG : G ≤ (h * 2 ^ h) * (2 * (gUnit + iUnit) * (m.log2 + 1 + fGrowth + gBits + 10)))
    (ht : tpp ≤ C_tpp * (m.log2 + 1 + fGrowth + 11))
    (hRc : (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
      ((8 * (wc + 6) ^ 4 * (257 * deg + energy) : ℕ) : ℝ)) :
    ((1000 * (wc + 1) ^ 4 *
      diagonalWork J E G Rc deg qDir base halo wc Kcard m.log2 (h * 2 ^ h) tpp adm : ℕ) : ℝ) ≤
      ((U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400)))) *
        diagonalIssueCost deg Kcard adm C_T C_tpp hdrBound gUnit iUnit gBits fGrowth energy wc := by
  have hm : (1 : ℝ) ≤ m := by
    by_contra! h
    norm_num [Nat.lt_one_iff.mp (show m < 1 by exact_mod_cast h)] at hpos
    exact (not_lt.mpr hpos) (by positivity)
  let budget := (U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400)))
  have hd₁ : (U : ℝ) * (n : ℝ) ^ (-δ) ≤ budget :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hd₂ : (U : ℝ) * (n : ℝ) ^ (-(7 * ε / 400)) ≤ budget :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  let p := diagonalPositionCost deg Kcard adm C_tpp gUnit iUnit gBits fGrowth wc
  let q := (600 * C_T + 4 * hdrBound + 2000) * (wc + 6) + 3 * C_T + p
  have hq' : ((base + halo + p : ℕ) : ℝ) ≤ (m : ℝ) ^ (13 / 400 : ℝ) * (q : ℝ) := by
    have hp := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) p)
      (Real.one_le_rpow hm (by norm_num : (0 : ℝ) ≤ 13 / 400))
    simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add] at hbase ⊢
    linarith only [hbase, hhalo, hp]
  have hrest := position_work base halo adm Kcard hd hq hJ hE hG ht
  have hcharge := position_charge hn (zero_lt_one.trans_le hm) hw hpos hsave
  have hrest' : ((max h 1 * 2 ^ h * (base + halo + p) : ℕ) : ℝ) ≤
      budget * ((32 * (wc + 6) * q : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul (32 * _), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hq' (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcharge.trans (by gcongr)) (by positivity)
  rw [diagonalWork, diagonalIssueCost, Nat.cast_mul, Nat.cast_mul (1000 * _), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.cast_add (1 + _), Nat.cast_add 1, Nat.cast_one, mul_add budget]
  have hcost := (Nat.cast_le (α := ℝ)).mpr hrest |>.trans hrest'
  have hrec := hRc.trans (add_le_add_right (mul_le_mul_of_nonneg_right hd₁ (by positivity)) _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcost ⊢
  linarith only [hrec, hcost, show 0 ≤ budget by positivity]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
