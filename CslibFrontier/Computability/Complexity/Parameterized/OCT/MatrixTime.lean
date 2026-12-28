/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Determinant
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyBounds
import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Tactic.PolyTime

/-!
# Exact matrix computation for OCT

The rank computations in the cut cover and the polynomial minors in shadow selection
use matrices with dimensions that depend on the instance. Entry procedures receive
the instance followed by two unary coordinates. Only in-bounds entries matter.

The determinant algorithm evaluates the truncated entries at a single large integer.
The entry procedure bounds their encoded lengths, hence their coefficient norms.
A radix chosen from the resulting determinant bound separates the signed coefficients.
Decoding uses the exact output length, so even a zero determinant keeps its padding.

## Main results

* `Cslib.Complexity.OCT.computableInPolyTime_det` computes the fixed-width coefficient list.
* `Cslib.Complexity.OCT.computableInPolyTime_matrixRank` computes the rank over the rationals.
-/

public section

namespace Cslib.Complexity.OCT

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.LinearAlgebra Cslib.Circuits.Rational Polynomial

variable {α : Type} {enc : α ↪ List Bool} {m n : α → ℕ}

/-- Compute the rational rank of a rectangular integer matrix in unary, using a
polynomial-time procedure for its signed binary entries in any two enumerations. -/
theorem computableInPolyTime_matrixRank {U V : α → Type}
    (A : (x : α) → Matrix (U x) (V x) ℤ)
    (rows : ∀ x, Fin (m x) ≃ U x) (cols : ∀ x, Fin (n x) ≃ V x)
    (hm : ComputableInPolyTime m enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    {cell : α → ℕ → ℕ → ℤ}
    (hc : ComputableInPolyTime (fun p : TableIndex α => cell p.ctx p.row p.col)
      (encTableIndex enc) encIntBin)
    (ha : ∀ x (i : Fin (m x)) (j : Fin (n x)), cell x i j = A x (rows x i) (cols x j)) :
    ComputableInPolyTime (fun x => ((A x).map (Int.cast : ℤ → ℚ)).rank) enc encUnary := by
  let T (x : α) := RowTable.tabulate (m x) (n x) (cell x)
  have hrat : ComputableInPolyTime (fun x => (T x).map (Int.cast : ℤ → ℚ)) enc RatTable.enc := by
    exact RatTable.enc_mk_polyTime hm hn
      (rat_intCast.map.map.comp (computableInPolyTime_tabulateTable hm hn hc))
  apply (ratRank_computableInPolyTime.comp hrat).of_enc_eq
  intro x
  rw [Function.comp_apply, ratRank_eq, RowTable.toMatrix_map _ (by simp)]
  have he : (T x).toMatrix.map (Int.cast : ℤ → ℚ) =
      ((A x).map (Int.cast : ℤ → ℚ)).submatrix (rows x) (cols x) := by
    ext i j
    unfold T
    rw [RowTable.toMatrix_tabulate]
    exact congrArg (Int.cast : ℤ → ℚ) (ha x i j)
  rw [he]
  exact congrArg encUnary (Matrix.rank_submatrix _ (rows x) (cols x)).symm

private lemma digit {n : ℕ} {B : ℤ} (hB : 0 < B) {v : ℕ → ℤ}
    (hv : ∀ j < n, 0 ≤ v j ∧ v j < B) {i : ℕ} (hi : i < n) :
    (∑ j ∈ Finset.range n, v j * B ^ j) / B ^ i % B = v i := by
  let x (j : Fin n) := (v j).toNat
  have hx (j : Fin n) : x j < B.toNat := by
    have := hv j j.isLt
    unfold x
    omega
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.ofDigits_ofFn_div_mod x hx ⟨i, hi⟩)
  rw [Nat.ofDigits_ofFn_eq_sum, Int.natCast_emod, Int.natCast_ediv, Nat.cast_pow,
    Int.toNat_of_nonneg hB.le, Nat.cast_sum] at h
  have hv' (j : Fin n) : (x j : ℤ) = v j := Int.toNat_of_nonneg (hv j j.isLt).1
  simp only [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hB.le, hv'] at h
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

-- Shift each signed coefficient by s. The radix 2s then keeps each digit independent.
private def unpack (L : ℕ) (s z : ℤ) : List ℤ :=
  let B := 2 * s
  let w := z + ((List.range L).map fun i => s * B ^ i).sum
  (List.range L).map fun i => w / B ^ i % B - s

private lemma unpack_eval {p : Polynomial ℤ} {d b : ℕ} (h : Minors.Small p d b) :
    let s := (2 : ℤ) ^ b + 1
    unpack (d + 1) s (p.eval (2 * s)) = p.coeffsBelow (d + 1) := by
  intro s
  let B := 2 * s
  have hb : 0 < B := by
    unfold B s
    positivity
  have hv (j : ℕ) (_ : j < d + 1) : 0 ≤ p.coeff j + s ∧ p.coeff j + s < B := by
    have := abs_le.mp (h.2 j)
    unfold B s
    omega
  unfold unpack coeffsBelow
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le h.1), List.sum_map_range_eq_sum_range,
    ← Finset.sum_add_distrib, ← add_mul]
  apply List.map_congr_left
  intro i hi
  rw [digit hb hv (List.mem_range.mp hi), add_sub_cancel_right]

private lemma unpack_poly {L : α → ℕ} {s z : α → ℤ}
    (hL : ComputableInPolyTime L enc encUnary) (hs : ComputableInPolyTime s enc encIntBin)
    (hz : ComputableInPolyTime z enc encIntBin) :
    ComputableInPolyTime (fun x => unpack (L x) (s x) (z x)) enc (encList encIntBin) := by
  unfold unpack
  polytime

private lemma eval_poly {f : α → List ℤ} {B : α → ℤ}
    (hf : ComputableInPolyTime f enc (encList encIntBin))
    (hB : ComputableInPolyTime B enc encIntBin) :
    ComputableInPolyTime (fun x => (ofCoeffList (f x)).eval (B x)) enc encIntBin := by
  simp_rw [eval_ofCoeffList, fun x => evalCoeffList_eq_sum_range (B x) (f x) le_rfl,
    ← List.sum_map_range_eq_sum_range]
  polytime

open ForMathlib.Polynomial.CoeffList

private lemma packed_det {n d b : ℕ} {U : Type} (ρ : Fin n ≃ U) (A : Matrix U U (List ℤ))
    (g : ℕ → ℕ → List ℤ) (ha : ∀ i j : Fin n, g i j = truncJet (d + 1) (A (ρ i) (ρ j)))
    (hb : ∀ i j : Fin n, (ofCoeffList (g i j)).coeffNorm1 ≤ 2 ^ b) :
    let s := (2 : ℤ) ^ (n * (b + n)) + 1
    let T := tabulateTable n n fun i j => (ofCoeffList (g i j)).eval (2 * s)
    unpack (n * d + 1) s (detRows T) = Determinant.det ρ d A := by
  classical
  let _ := Fintype.ofEquiv _ ρ
  intro s T
  let M := (A.map (truncJet (d + 1))).map ofCoeffList
  have hM (i j : U) : (M i j).natDegree ≤ d := by
    have h := degree_ofCoeffList_lt (truncJet (d + 1) (A i j))
    rw [length_truncJet] at h
    by_cases hz : M i j = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr h)
  have hN (i j : U) : (M i j).coeffNorm1 ≤ 2 ^ b := by
    obtain ⟨i, rfl⟩ := ρ.surjective i
    obtain ⟨j, rfl⟩ := ρ.surjective j
    specialize hb i j
    rw [ha] at hb
    exact hb
  have h := Minors.Small.det M hM hN
  dsimp only at h
  rw [← Fintype.card_congr ρ, Fintype.card_fin] at h
  have ht : detRows T = M.det.eval (2 * s) := by
    let E := evalRingHom (2 * s)
    rw [detRows_eq_det_of_rowEntry ((E.mapMatrix M).submatrix ρ ρ)
      (length_tabulateTable ..), Matrix.det_submatrix_equiv_self, ← RingHom.map_det]
    · rfl
    intro i j
    rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, ha]
    rfl
  have hm := Determinant.rep_det (M := M) (A := A.map (truncJet (d + 1))) ρ
    (fun _ _ => rfl) hM
  rw [Determinant.det_truncJet] at hm
  rw [ht, unpack_eval h, ← hm, ← Determinant.length_det ρ d A,
    ForMathlib.Polynomial.coeffsBelow_ofCoeffList]

/-- Compute the exact list returned by the polynomial determinant, using a single
integer determinant at a radix derived from the encoded entry lengths. The result
includes all trailing zeros. Higher coefficients of each input are ignored. -/
theorem computableInPolyTime_det {U : α → Type} (A : (x : α) → Matrix (U x) (U x) (List ℤ))
    (ρ : ∀ x, Fin (n x) ≃ U x) (hn : ComputableInPolyTime n enc encUnary)
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) {cell : α → ℕ → ℕ → List ℤ}
    (hc : ComputableInPolyTime (fun p : TableIndex α => cell p.ctx p.row p.col)
      (encTableIndex enc) (encList encIntBin))
    (ha : ∀ x (i j : Fin (n x)), cell x i j = A x (ρ x i) (ρ x j)) :
    ComputableInPolyTime (fun x => Determinant.det (ρ x) (d x) (A x)) enc (encList encIntBin) := by
  let g (x : α) (i j : ℕ) := truncZJet (d x + 1) (cell x i j)
  have hg : ComputableInPolyTime (fun p : TableIndex α => g p.ctx p.row p.col)
      (encTableIndex enc) (encList encIntBin) :=
    computableInPolyTime_truncZJet (unary_add' (hd.comp' (encTableIndex_ctx_polyTime enc id'))
      (const 1)) hc
  obtain ⟨c, r, h⟩ := hg.polyBounded_length.exists_le
  let b (x : α) := 2 * (c * (2 * (enc x).length + 3 * n x + 3) ^ r)
  have hb : ComputableInPolyTime b enc encUnary := by
    have := encoding_length enc
    unfold b
    polytime
  have hnrm (x : α) (i j : Fin (n x)) : (ofCoeffList (g x i j)).coeffNorm1 ≤ 2 ^ b x := by
    rw [coeffNorm1_ofCoeffList]
    refine (polyNorm1_le_two_pow_encList (g x i j)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 2 ((h ⟨x, i, j⟩).trans (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left ?_ r)))))
    simp only [encTableIndex_apply, encTableIndexFields, Encoding.length_encProd,
      encUnary_apply, List.length_replicate]
    omega
  let s (x : α) := (2 : ℤ) ^ (n x * (b x + n x)) + 1
  have hs : ComputableInPolyTime s enc encIntBin := by
    unfold s
    polytime
  -- One tabulation at the common radix suffices for all the coefficients.
  have he := eval_poly hg ((intBin_mul' (const 2) hs).comp' (encTableIndex_ctx_polyTime enc id'))
  have ht := detRows_polytime.comp' (computableInPolyTime_tabulateTable hn hn
    (g := fun x i j => (ofCoeffList (g x i j)).eval (2 * s x)) he)
  apply (unpack_poly (unary_add' (unary_mul' hn hd) (const 1)) hs ht).of_enc_eq
  intro x
  exact congrArg (encList encIntBin) (packed_det (d := d x) (ρ x) (A x) (g x)
    (fun i j => by unfold g; rw [ha]; rfl) (hnrm x)).symm

end Cslib.Complexity.OCT
