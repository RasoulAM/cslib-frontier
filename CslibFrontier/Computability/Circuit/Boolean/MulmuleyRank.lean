/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant
import CslibFrontier.Computability.Circuit.Boolean.WordConstant
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PrincipalMinorRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Mulmuley's `NC²` circuits for symmetric GF(2) matrix rank

Given the `m * m` entry bits of a symmetric `m × m` matrix `A` over `ZMod 2`,
`Cslib.Circuits.Boolean.mulmuleyRankCircuit m t` decides `t ≤ A.rank` over the fan-in-two
De Morgan basis in depth `O(log² m)` and size `O(m ^ 16)`.

The construction combines Mulmuley's (1987) weighted principal-minor rank characterization
(`Cslib.ForMathlib.Matrix.le_rank_iff_exists_principalMinorSum_ne_zero`) with the Kronecker
determinant identity (`Cslib.ForMathlib.Matrix.det_one_add_diag_pow_mul`) and Berkowitz's
parallel determinant circuit (`Cslib.Circuits.Boolean.Berkowitz.berkCore`): lifting `A` to a
`{0, 1}` integer matrix, forming `1 + diag(2 ^ ((m² + 1 + i) * B)) · A` over `ZMod (2 ^ W)`
with `B = Berkowitz.detWordWidth m 0 + m`, adding the fixed block offset `2 ^ (B - 1)` per block
via `carryLookaheadAdd` and `wordConstCircuit`, and OR-ing the parity bits of blocks
`j ≥ t * (m² + 1)` via `Formula.orList`.

## Main definitions

* `Cslib.Circuits.Boolean.mulmuleyRankCircuit m t`: Mulmuley's `NC²` De Morgan circuit deciding
  `t ≤ A.rank` for symmetric `m × m` matrices over `ZMod 2`.

## Main results

* `Cslib.Circuits.Boolean.eval_mulmuleyRankCircuit`: exact evaluation `decide (t ≤ A.rank)` on
  symmetric matrices over `ZMod 2`.
* `Cslib.Circuits.Boolean.depth_mulmuleyRankCircuit_le`: `O(log² m)` depth bound
  `270 * (Nat.clog 2 m + 1) ^ 2`.
* `Cslib.Circuits.Boolean.size_mulmuleyRankCircuit_le`: polynomial size bound
  `13000000 * m ^ 16 + 1`.

## References

* K. Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary
  field*, Combinatorica 7(1):101-104, 1987
* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Matrix BitString Cslib.ForMathlib.Matrix

/-! ### Shifted base-`2 ^ B` parity extraction -/

private theorem val_equivFin_blocksEquiv_symm {L B : ℕ} (g : Fin L → BitString B) :
    (BitString.equivFin (L * B) (BitString.blocksEquiv.symm g) : ℕ) =
      ∑ r : Fin L, (BitString.equivFin B (g r) : ℕ) * 2 ^ (r.val * B) := by
  rw [BitString.val_equivFin_eq_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [BitString.val_equivFin_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, finProdFinEquiv_apply_val,
    pow_add, mul_assoc, mul_comm B]

private theorem block_zero_of_shiftedBaseSum {L B : ℕ} (hB : 2 ≤ B) (a : Fin L → ℤ)
    (ha : ∀ j, |a j| < (2 ^ (B - 1) : ℤ)) (v : BitString (L * B))
    (hmod : ((BitString.equivFin (L * B) v : ℕ) : ZMod (2 ^ (L * B))) =
      ∑ r : Fin L, ((a r + (2 ^ (B - 1) : ℤ) : ℤ) : ZMod (2 ^ (L * B))) * 2 ^ (r.val * B))
    (j : Fin L) :
    v (finProdFinEquiv (j, ⟨0, by omega⟩)) = true ↔ (a j : ZMod 2) ≠ 0 := by
  let f (r : Fin L) : ℕ := (a r + (2 ^ (B - 1) : ℤ)).toNat
  have hf (r : Fin L) : (f r : ℤ) = a r + (2 ^ (B - 1) : ℤ) :=
    Int.toNat_of_nonneg (by linarith [neg_abs_le (a r), ha r])
  have hlt (r : Fin L) : f r < 2 ^ B := Int.ofNat_lt.mp <| by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_add_cancel (by omega : 1 ≤ B), pow_succ, hf r]
    linarith [le_abs_self (a r), ha r]
  let w := BitString.blocksEquiv.symm fun r => (BitString.equivFin B).symm ⟨f r, hlt r⟩
  have hvw : v = w := (BitString.equivFin (L * B)).injective <| Fin.ext <| by
    have hz := hmod.trans <| show _ = ((BitString.equivFin (L * B) w : ℕ) : ZMod (2 ^ (L * B))) by
      rw [val_equivFin_blocksEquiv_symm, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [Nat.cast_mul, Equiv.apply_symm_apply,
        Nat.cast_pow, Nat.cast_ofNat, Fin.val_mk, ← Int.cast_natCast (f r), hf r]
    simpa [ZMod.val_natCast_of_lt (BitString.equivFin _ _).isLt] using congrArg ZMod.val hz
  simp only [hvw, w, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [← BitString.testBit_equivFin ((BitString.equivFin B).symm ⟨f j, hlt j⟩),
    Equiv.apply_symm_apply, Nat.testBit_zero, decide_eq_true_eq, ← Nat.odd_iff,
    ← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff,
    ← Int.cast_natCast (f j), hf j]
  simp [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : B - 1 ≠ 0)]

/-! ### Mulmuley's `NC²` circuit for symmetric GF(2) matrix rank -/

/-- Block bit-width `B = Berkowitz.detWordWidth m 0 + m` separating principal-minor sums. -/
private abbrev blkBits (m : ℕ) : ℕ := Berkowitz.detWordWidth m 0 + m

/-- Strict upper bound `D = m * m + 1` on index sums `∑ i ∈ S, i.val`. -/
private abbrev degBound (m : ℕ) : ℕ := m * m + 1

/-- Total word width `W = (m + 1) * D * B` for the Kronecker Berkowitz determinant. -/
private abbrev wordW (m : ℕ) : ℕ := (m + 1) * degBound m * blkBits m

/-- Integer lift of a `ZMod 2` matrix to `{0, 1}` entries. -/
private def liftMatInt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => ((bitEquiv (A i j)).toNat : ℤ)

/-- Kronecker-scaled integer matrix `1 + diag((2 ^ B) ^ (D + i)) · liftMatInt A`. -/
private abbrev scaledMatInt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Matrix (Fin m) (Fin m) ℤ :=
  1 + Matrix.diagonal (fun i : Fin m => ((2 : ℤ) ^ blkBits m) ^ (degBound m + i.val)) *
    liftMatInt A

/-- Sum of integer principal minors of `liftMatInt A` having Kronecker weight `j`. -/
private abbrev minorSumInt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (j : Fin ((m + 1) * degBound m)) : ℤ :=
  ∑ S : Finset (Fin m) with ∑ i ∈ S, (degBound m + i.val) = j.val,
    ((liftMatInt A).submatrix (Subtype.val : S → Fin m) Subtype.val).det

/-- Constant offset bitstring placing `2 ^ (B - 1)` in every `B`-bit block. -/
private def mulmuleyOffsetBits (m : ℕ) : BitString (wordW m) :=
  BitString.blocksEquiv.symm fun _ => (BitString.equivFin (blkBits m)).symm
    ⟨2 ^ (blkBits m - 1),
      Nat.pow_lt_pow_right one_lt_two (by
        have := Berkowitz.two_le_detWordWidth m 0
        dsimp only [blkBits]
        omega)⟩

/-- Wiring embedding `m * m` Boolean entries into `m * m` `W`-bit words for
`1 + diag(2 ^ ((D + i) * B)) · A`. -/
private def scaledMatWireSel (m : ℕ) : Fin (m * m * wordW m) → Fin (m * m + 2) := fun idx =>
  let ijl := finProdFinEquiv.symm idx
  let ij := finProdFinEquiv.symm ijl.1
  if ijl.2.val = (degBound m + ij.1.val) * blkBits m then Fin.castAdd 2 ijl.1
  else if ij.1 = ij.2 ∧ ijl.2.val = 0 then Fin.natAdd (m * m) 1
  else Fin.natAdd (m * m) 0

private def scaledMatCircuit (m : ℕ) : Circuit signature (m * m) (m * m * wordW m) :=
  (Circuit.wiring signature (scaledMatWireSel m)).comp
    ((Circuit.id signature (m * m)).append (wordConstCircuit (m * m) ![false, true]))

private theorem eval_scaledMatCircuit {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (bits : BitString (m * m))
    (hbits : ∀ u v : Fin m, bits (finProdFinEquiv (u, v)) = bitEquiv (A u v)) (u v : Fin m) :
    ((BitString.equivFin (wordW m) (BitString.block ((scaledMatCircuit m).eval interpretation bits)
        (finProdFinEquiv (u, v))) : ℕ) : ZMod (2 ^ wordW m)) =
      ((scaledMatInt A u v : ℤ) : ZMod (2 ^ wordW m)) := by
  have hB : 2 ≤ blkBits m := (Berkowitz.two_le_detWordWidth m 0).trans (Nat.le_add_right _ _)
  have hpos : 0 < (degBound m + u.val) * blkBits m := Nat.mul_pos (by positivity) (by omega)
  have hlt : (degBound m + u.val) * blkBits m < wordW m :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith [u.isLt, Nat.le_mul_self m]) (by omega)
  have hblk (l : Fin (wordW m)) : BitString.block ((scaledMatCircuit m).eval interpretation bits)
      (finProdFinEquiv (u, v)) l = if l.val = (degBound m + u.val) * blkBits m then bitEquiv (A u v)
      else if u = v ∧ l.val = 0 then true else false := by
    simp only [BitString.block_apply, scaledMatCircuit, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, scaledMatWireSel, Equiv.symm_apply_apply, Circuit.eval_append,
      Circuit.id, Function.comp_id, eval_wordConstCircuit]
    split_ifs <;> simp [Fin.append_left, Fin.append_right, hbits]
  rw [BitString.val_equivFin_eq_sum,
    ← Finset.sum_subset (s₁ := {⟨(degBound m + u.val) * blkBits m, hlt⟩, ⟨0, hpos.trans hlt⟩})
      (subset_univ _) fun l _ hl => by simp_all [Fin.ext_iff],
    Finset.sum_pair (Fin.ne_of_val_ne hpos.ne'), hblk, hblk, ite_eq_left rfl, ite_eq_right hpos.ne]
  by_cases huv : u = v <;>
    simp [scaledMatInt, liftMatInt, Matrix.diagonal_mul, ← pow_mul, mul_comm, add_comm, huv]

/-- Target output bit indices (bit `0` of block `j`) for all `t * D ≤ j < (m + 1) * D`. -/
private def targetParityBits (m t : ℕ) : List (Fin (wordW m)) :=
  ((List.finRange ((m + 1) * degBound m)).filter fun j =>
    decide (t * degBound m ≤ j.val)).map fun j =>
      finProdFinEquiv (j, ⟨0, lt_of_lt_of_le (by decide)
        (Nat.le_trans (Berkowitz.two_le_detWordWidth m 0) (Nat.le_add_right _ _))⟩)

private theorem length_targetParityBits_le (m t : ℕ) :
    (targetParityBits m t).length ≤ (m + 1) * degBound m := by
  dsimp only [targetParityBits]
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Offset-addition stage shifting signed base-`2 ^ B` digits into `[1, 2 ^ B)`. -/
private def mulmuleyAddStage (m : ℕ) : Circuit signature (wordW m) (wordW m) :=
  (carryLookaheadAdd (wordW m)).comp
    ((Circuit.id signature (wordW m)).append (wordConstCircuit (wordW m) (mulmuleyOffsetBits m)))

/-- Balanced OR stage testing whether any target parity bit (`t * D ≤ j`) is set. -/
private def mulmuleyOrStage (m t : ℕ) : Circuit signature (wordW m) 1 :=
  (Formula.orList ((targetParityBits m t).map Formula.input)).toCircuit

/-- **Mulmuley's `NC²` circuit for symmetric GF(2) matrix rank**, following Mulmuley (1987) and
[Berkowitz1984]: given the `m * m` entry bits of a symmetric `m × m` matrix `A` over `ZMod 2`,
decides `t ≤ A.rank` in depth `O(log² m)` and size `O(m ^ 16)`. -/
def mulmuleyRankCircuit (m t : ℕ) : Circuit signature (m * m) 1 :=
  if m = 0 then
    Circuit.oneGate (Op.const (decide (t = 0))) Fin.elim0
  else
    ((mulmuleyOrStage m t).comp (mulmuleyAddStage m)).comp
      ((Berkowitz.berkCore m (wordW m)).comp (scaledMatCircuit m))

private theorem abs_minorSum_lift_lt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (j : Fin ((m + 1) * degBound m)) :
    |minorSumInt A j| < (2 ^ (blkBits m - 1) : ℤ) := by
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)).trans_lt <|
    (Finset.sum_lt_sum_of_nonempty univ_nonempty fun S _ =>
      det_piecewise_one_eq_submatrix_det (liftMatInt A) S ▸
        Berkowitz.abs_det_lt_two_pow_detWordWidth (b := 0) fun u v => by
          simp only [of_apply, Finset.piecewise, apply_ite (fun r : Fin m → ℤ => r v),
            row_apply, liftMatInt, Matrix.one_apply]
          split_ifs <;> cases bitEquiv (A u v) <;> decide).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [add_comm m, ← Nat.sub_add_comm (Nat.le_of_succ_le (Berkowitz.two_le_detWordWidth m 0))]

/-- **Correctness of `mulmuleyRankCircuit`**: on the entry bits of any symmetric `m × m` matrix `A`
over `ZMod 2`, `mulmuleyRankCircuit m t` outputs `decide (t ≤ A.rank)`. -/
theorem eval_mulmuleyRankCircuit {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : Aᵀ = A)
    (t : ℕ) (bits : BitString (m * m))
    (hbits : ∀ u v : Fin m, bits (finProdFinEquiv (u, v)) = bitEquiv (A u v)) :
    (mulmuleyRankCircuit m t).eval interpretation bits 0 = decide (t ≤ A.rank) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hrank : A.rank = 0 := Nat.le_zero.mp (by simpa using rank_le_card_width A)
    rw [mulmuleyRankCircuit, ite_eq_left rfl, Circuit.eval_oneGate, hrank]
    exact show decide (t = 0) = true ↔ t ≤ 0 by simp
  have hB2 : 2 ≤ blkBits m := (Berkowitz.two_le_detWordWidth m 0).trans (Nat.le_add_right _ _)
  let addOut := (mulmuleyAddStage m).eval interpretation ((Berkowitz.berkCore m (wordW m)).eval
    interpretation ((scaledMatCircuit m).eval interpretation bits))
  have hmod : ((BitString.equivFin (wordW m) addOut : ℕ) : ZMod (2 ^ wordW m)) =
      ∑ j, ((minorSumInt A j + (2 ^ (blkBits m - 1) : ℤ) : ℤ) : ZMod (2 ^ wordW m)) *
        2 ^ (j.val * blkBits m) := by
    simp only [addOut, mulmuleyAddStage, Circuit.eval_comp, Circuit.eval_append, Circuit.id,
      Circuit.eval_wiring, Function.comp_id, eval_wordConstCircuit, val_eval_carryLookaheadAdd,
      ZMod.natCast_mod, Nat.cast_add, mulmuleyOffsetBits, val_equivFin_blocksEquiv_symm]
    rw [Berkowitz.eval_berkCore_eq_toeplitz (Nat.mul_pos (by positivity) (by omega)) _
        ((Int.castRingHom _).mapMatrix (scaledMatInt A)) (eval_scaledMatCircuit A bits hbits),
      Berkowitz.berkowitz_prod_eq_charpoly, ← mul_assoc, ← mul_pow]
    simp only [Equiv.apply_symm_apply, mul_neg, mul_one, neg_neg, one_pow, one_mul]
    have hw : ∑ i : Fin m, (degBound m + i.val) < (m + 1) * degBound m :=
      (Finset.sum_le_card_nsmul _ _ (degBound m + m) fun i _ =>
        Nat.add_le_add_left i.isLt.le _).trans_lt (by simp [degBound]; nlinarith)
    rw [← RingHom.map_det,
      det_one_add_diag_pow_mul (L := (m + 1) * degBound m) ((2 : ℤ) ^ blkBits m)
        (fun i : Fin m => degBound m + i.val) hw (liftMatInt A)]
    simp [add_mul, Finset.sum_add_distrib, ← pow_mul, mul_comm (blkBits m)]
  simp only [mulmuleyRankCircuit, ite_eq_right hm0, Circuit.eval_comp, mulmuleyOrStage,
    Formula.eval_toCircuit, Formula.eval_orList, List.any_eq_true, List.mem_map, targetParityBits,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, exists_exists_and_eq_and,
    Formula.eval_input]
  rw [le_rank_iff_exists_principalMinorSum_ne_zero hA]
  refine exists_congr fun j => and_congr_right fun _ =>
    (block_zero_of_shiftedBaseSum hB2 _ (abs_minorSum_lift_lt A) _ hmod j).trans <|
      iff_of_eq <| congrArg (· ≠ 0) <| (Int.cast_sum _ _).trans <| Finset.sum_congr rfl fun S _ =>
        (RingHom.map_det (Int.castRingHom (ZMod 2)) _).trans <| congrArg det <|
          Matrix.ext fun x y =>
            (by decide : ∀ z : ZMod 2, (((bitEquiv z).toNat : ℤ) : ZMod 2) = z) _

private theorem wordW_le {m : ℕ} (hm : 1 ≤ m) : wordW m ≤ 20 * m ^ 5 := by
  have hB : blkBits m ≤ 5 * m ^ 2 := by
    have := Nat.size_le_self (m + 1)
    dsimp [blkBits, Berkowitz.detWordWidth]
    nlinarith
  have hD : degBound m ≤ 2 * m ^ 2 := by
    dsimp [degBound]
    nlinarith
  have h1 := Nat.mul_le_mul (show m + 1 ≤ 2 * m by omega) hD
  have h2 := Nat.mul_le_mul h1 hB
  dsimp [wordW]
  nlinarith

/-- **Quadratic-logarithmic depth bound for `mulmuleyRankCircuit`**:
`(mulmuleyRankCircuit m t).depth ≤ 270 * (Nat.clog 2 m + 1) ^ 2`. -/
theorem depth_mulmuleyRankCircuit_le (m t : ℕ) :
    (mulmuleyRankCircuit m t).depth ≤ 270 * (Nat.clog 2 m + 1) ^ 2 := by
  dsimp only [mulmuleyRankCircuit]
  by_cases hm0 : m = 0
  · subst hm0
    simp [Circuit.depth_oneGate]
  · rw [ite_eq_right hm0]
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set n := Nat.clog 2 m
    have hm_le : m ≤ 2 ^ n := Nat.le_pow_clog one_lt_two m
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    set W := wordW m
    have hW_le : W ≤ 2 ^ (5 * n + 5) :=
      ((wordW_le hm).trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hm_le 5))).trans <| by
        rw [pow_add, mul_comm 5 n, pow_mul]
        norm_num
        omega
    have hsz_m : Nat.size m ≤ n + 1 :=
      Nat.size_le.mpr (hm_le.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n)))
    have hsz_W : Nat.size W ≤ 5 * n + 6 :=
      Nat.size_le.mpr (hW_le.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))
    have hclog_W1 : Nat.clog 2 (W + 1) ≤ 5 * n + 6 := Nat.clog_le_of_le_pow <| by
      rw [pow_succ]
      linarith [Nat.one_le_two_pow (n := 5 * n + 5)]
    have hclog_mW : Nat.clog 2 ((m + 1) * W) ≤ 6 * n + 6 := Nat.clog_le_of_le_pow <|
      (Nat.mul_le_mul (show m + 1 ≤ 2 ^ (n + 1) by rw [pow_succ]; linarith) hW_le).trans_eq <| by
        rw [← pow_add]
        ring_nf
    have hcl_or : Nat.clog 2 (targetParityBits m t).length ≤ 3 * n + 2 :=
      Nat.clog_le_of_le_pow <| (length_targetParityBits_le m t).trans <|
        (Nat.mul_le_mul (show m + 1 ≤ 2 * 2 ^ n by omega)
          (show degBound m ≤ 2 * (2 ^ n) ^ 2 by
            have : m * m ≤ (2 ^ n) ^ 2 := sq (2 ^ n) ▸ Nat.mul_le_mul hm_le hm_le
            nlinarith)).trans <| by
          rw [pow_add, mul_comm 3 n, pow_mul]
          norm_num
          nlinarith
    have hd_or : (mulmuleyOrStage m t).depth ≤ 3 * n + 3 := by
      have h := Formula.depthWith_orList_le (cost := 1) (d := 1)
        (l := (targetParityBits m t).map Formula.input) (by simp) (fun _ => le_rfl)
      simp only [Formula.depthWith_one, Pi.one_apply, one_mul, List.length_map] at h
      exact (Formula.depth_toCircuit_le _).trans (by omega)
    have hd_add : (mulmuleyAddStage m).depth ≤ 10 * n + 21 := by
      circuit_bound [mulmuleyAddStage, Circuit.id]
    have hd_berk : (Berkowitz.berkCore m W).depth ≤ 230 * (n + 1) ^ 2 := by
      have := Berkowitz.depth_berkCore_le m W
      have := Nat.mul_le_mul (show Nat.size m + Nat.clog 2 m + 1 ≤ 2 * n + 2 by omega)
        (show 12 * Nat.clog 2 ((m + 1) * W) + 2 * Nat.size W + 8 ≤ 82 * n + 92 by omega)
      nlinarith
    have hd_sc : (scaledMatCircuit m).depth ≤ 1 := by
      circuit_bound [scaledMatCircuit, Circuit.id]
    have := Circuit.depth_comp_le ((mulmuleyOrStage m t).comp (mulmuleyAddStage m))
      ((Berkowitz.berkCore m W).comp (scaledMatCircuit m))
    have := Circuit.depth_comp_le (mulmuleyOrStage m t) (mulmuleyAddStage m)
    have := Circuit.depth_comp_le (Berkowitz.berkCore m W) (scaledMatCircuit m)
    nlinarith

/-- **Polynomial size bound for `mulmuleyRankCircuit`**:
`(mulmuleyRankCircuit m t).size ≤ 13000000 * m ^ 16 + 1`. -/
theorem size_mulmuleyRankCircuit_le (m t : ℕ) :
    (mulmuleyRankCircuit m t).size ≤ 13000000 * m ^ 16 + 1 := by
  dsimp only [mulmuleyRankCircuit]
  by_cases hm0 : m = 0
  · rw [ite_eq_left hm0, Circuit.size_oneGate]
    omega
  · rw [ite_eq_right hm0]
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set W := wordW m
    have hB2 : 2 ≤ blkBits m := (Berkowitz.two_le_detWordWidth m 0).trans (Nat.le_add_right _ _)
    have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m)
      (by dsimp [degBound]; omega)) (by omega)
    have hW_le : W ≤ 20 * m ^ 5 := wordW_le hm
    have hberk : (Berkowitz.berkCore m W).size ≤ 12800000 * m ^ 16 := by
      have hm1 : (m + 1) ^ 6 ≤ 64 * m ^ 6 :=
        (Nat.pow_le_pow_left (show m + 1 ≤ 2 * m by omega) 6).trans_eq (by rw [mul_pow]; norm_num)
      have hW2 : W ^ 2 ≤ 400 * m ^ 10 :=
        (Nat.pow_le_pow_left hW_le 2).trans_eq (by rw [mul_pow, ← pow_mul]; norm_num)
      exact (Berkowitz.size_berkCore_le hm hW1).trans
        ((Nat.mul_le_mul (Nat.mul_le_mul_left 500 hm1) hW2).trans_eq (by ring))
    have hadd : (carryLookaheadAdd W).size ≤ 10000 * m ^ 10 := by
      have hW' : W + 1 ≤ 21 * m ^ 5 := by
        have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 _ hm
        omega
      have h1 := (size_carryLookaheadAdd_le W).trans
        (Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hW' 2))
      have h2 : 21 * (21 * m ^ 5) ^ 2 = 9261 * m ^ 10 := by ring
      omega
    have hor : (mulmuleyOrStage m t).size ≤ 4 * m ^ 3 + 1 := by
      dsimp only [mulmuleyOrStage]
      rw [Formula.size_toCircuit]
      have hlen : (targetParityBits m t).length ≤ 4 * m ^ 3 :=
        (length_targetParityBits_le m t).trans <|
          (Nat.mul_le_mul (show m + 1 ≤ 2 * m by omega)
            (show degBound m ≤ 2 * m ^ 2 by dsimp [degBound]; nlinarith)).trans_eq (by ring)
      by_cases hl : (targetParityBits m t).map (Formula.input (σ := signature)) = []
      · simp [hl]
      · have hs := Formula.size_orList_add_one hl
        have hsum : (((targetParityBits m t).map (Formula.input (σ := signature))).map
            Formula.size).sum = 0 := by
          simp [List.map_map, Function.comp_def]
        rw [hsum, zero_add, List.length_map] at hs
        omega
    have hpow10 : m ^ 10 ≤ m ^ 16 := Nat.pow_le_pow_right hm (by decide)
    have hpow3 : m ^ 3 ≤ m ^ 16 := Nat.pow_le_pow_right hm (by decide)
    have hpow1 : 1 ≤ m ^ 16 := Nat.one_le_pow 16 _ hm
    simp only [Circuit.size_comp, mulmuleyAddStage, Circuit.size_append, Circuit.id,
      Circuit.size_wiring, scaledMatCircuit, size_wordConstCircuit]
    change (Berkowitz.berkCore m (wordW m)).size ≤ 12800000 * m ^ 16 at hberk
    change (carryLookaheadAdd (wordW m)).size ≤ 10000 * m ^ 10 at hadd
    omega

/-! ### Concrete regression witness -/

-- Nilpotent symmetric matrix witness over `ZMod 2`: `![![1, 1], ![1, 1]]` satisfies `A * A = 0`
-- and `A.rank = 1`, so `mulmuleyRankCircuit 2 1` outputs `true` and `mulmuleyRankCircuit 2 2`
-- outputs `false`.
private example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 1]]
    A * A = 0 ∧
    (mulmuleyRankCircuit 2 1).eval interpretation (fun _ => true) 0 = true ∧
    (mulmuleyRankCircuit 2 2).eval interpretation (fun _ => true) 0 = false := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 1]]
  have hsym : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hbits : ∀ u v : Fin 2, (fun _ => true) (finProdFinEquiv (u, v)) = bitEquiv (A u v) :=
    fun u v => by fin_cases u <;> fin_cases v <;> rfl
  have hge : 1 ≤ A.rank := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := congrFun (congrFun (Matrix.rank_eq_zero_iff.mp h0) 0) 0
    simp [A] at h
  have hle : A.rank ≤ 1 := by
    let B : Matrix (Fin 2) (Fin 1) (ZMod 2) := ![![1], ![1]]
    let C : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
    have hfac : A = B * C := by ext i j; fin_cases i <;> fin_cases j <;> decide
    exact hfac ▸ (Matrix.rank_mul_le_left B C).trans
      ((rank_le_card_width B).trans_eq (Fintype.card_fin 1))
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ?_, ?_⟩
  · rw [eval_mulmuleyRankCircuit A hsym 1 _ hbits, decide_eq_true_eq]
    exact hge
  · rw [eval_mulmuleyRankCircuit A hsym 2 _ hbits, decide_eq_false_iff_not]
    omega

end Cslib.Circuits.Boolean
