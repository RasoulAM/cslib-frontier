/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.ENat.Greatest

/-!
# Parity-check codes and binary linear codes

A *parity-check code* over a commutative ring `R` is the kernel
`Cslib.Code.parityCheckCode H = LinearMap.ker H.mulVecLin` of a parity-check matrix
`H : Matrix κ ι R` [MacWilliams and Sloane, Chapter 1][MacWilliamsSloane1977]. Over any finite
commutative ring (including `Bool` and `ZMod 2`), its cardinality is at least `|R| ^ (|ι| - |κ|)`
and its rate is at least `1 - |κ| / |ι|` (`pow_sub_le_card_parityCheckCode`,
`one_sub_card_div_card_le_rate_parityCheckCode`); over a field `F`, its dimension satisfies
`H.rank + finrank F (parityCheckCode H) = |ι|` (`finrank_parityCheckCode_add_rank`).

Shortening `parityCheckCode H` along an embedding `emb : κ' ↪ ι` yields
`parityCheckCode (H.submatrix id emb)` (`shortenLinear_parityCheckCode`). For binary parity-check
matrices `H : Matrix κ ι Bool`, the computable ring isomorphism `Cslib.BitString.bitEquiv`
transfers dimension, cardinality `2 ^ dim`, and rate from `ZMod 2`
(`card_parityCheckCode_bool_eq_two_pow_finrank`, `rate_parityCheckCode_bool`).

## Main definitions

* `Cslib.Code.grsParityCheck`: the GRS parity-check matrix with prescribed column weights.
* `Cslib.Code.parityCheckCode`: the kernel of `H.mulVecLin`.
* `Cslib.Code.syndrome`: the matrix-vector product `H *ᵥ x`.

## Main results

* `Cslib.Code.mem_parityCheckCode`, `Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct`:
  membership characterizations.
* `Cslib.Code.pow_sub_le_card_parityCheckCode`,
  `Cslib.Code.one_sub_card_div_card_le_rate_parityCheckCode`,
  `Cslib.Code.finrank_parityCheckCode_add_rank`: rate and dimension bounds.
* `Cslib.Code.lt_minDist_parityCheckCode_iff`: minimum distance from nonzero kernel words.
* `Cslib.Code.le_minDist_parityCheckCode_iff_linearIndepOn`,
  `Cslib.Code.minDist_parityCheckCode_eq_iff_isGreatest`,
  `Cslib.Code.minDist_parityCheckCode_le_iff_exists_dependent_columns`: minimum distance from
  independent or dependent sets of columns, over any commutative ring.
* `Cslib.Code.shortenLinear_parityCheckCode`: shortening drops columns not in the retained image.
* `Cslib.Code.submoduleZModIso_parityCheckCode`,
  `Cslib.Code.finrank_parityCheckCode_bool_add_rank`,
  `Cslib.Code.orthogonal_parityCheckCode`,
  `Cslib.Code.orthogonal_parityCheckCode_bool`,
  `Cslib.Code.mem_parityCheckCode_zmodTwo_iff`,
  `Cslib.Code.card_parityCheckCode_bool_eq_two_pow_finrank`,
  `Cslib.Code.rate_parityCheckCode_bool`: dual row-space and binary `Bool` ↔ `ZMod 2` bridges.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §2.3 and §6.1][Roth2006]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

open Matrix

/-- The parity-check matrix of [Roth2006], §6.1, pp. 183–184. Rows start at exponent zero.
The multipliers are parity-check weights. -/
@[expose] def grsParityCheck {ι R : Type*} [Monoid R] (loc v : ι → R) (r : ℕ) :
    Matrix (Fin r) ι R :=
  Matrix.of fun j i => v i * loc i ^ j.val

section CommRing

variable {κ ι R : Type*} [Fintype ι] [CommRing R]

/-- The parity-check code of `H : Matrix κ ι R`: the submodule of words `x` satisfying
`H *ᵥ x = 0`. -/
@[expose]
def parityCheckCode (H : Matrix κ ι R) : Submodule R (ι → R) :=
  LinearMap.ker H.mulVecLin

/-- The syndrome of `x` under parity-check matrix `H`. -/
def syndrome (H : Matrix κ ι R) (x : ι → R) : κ → R :=
  H *ᵥ x

/-- The syndrome of `x` under `H` is `H *ᵥ x`. -/
@[simp]
theorem syndrome_eq (H : Matrix κ ι R) (x : ι → R) : syndrome H x = H *ᵥ x := by
  rfl

/-- A word lies in `parityCheckCode H` iff its syndrome vanishes. -/
@[simp]
theorem mem_parityCheckCode {H : Matrix κ ι R} {x : ι → R} :
    x ∈ parityCheckCode H ↔ H *ᵥ x = 0 :=
  LinearMap.mem_ker

instance instDecidableMemParityCheckCode [Fintype κ] [DecidableEq R] (H : Matrix κ ι R) :
    DecidablePred (· ∈ parityCheckCode H) :=
  fun x => decidable_of_iff (H *ᵥ x = 0) mem_parityCheckCode.symm

/-- A word lies in `parityCheckCode H` iff it is orthogonal to every row of `H`. -/
theorem mem_parityCheckCode_iff_forall_dotProduct {H : Matrix κ ι R} {x : ι → R} :
    x ∈ parityCheckCode H ↔ ∀ i, H i ⬝ᵥ x = 0 := by
  simp [mem_parityCheckCode, funext_iff, Matrix.mulVec]

/-- Over a finite commutative ring `R`, `|R| ^ |ι| ≤ |parityCheckCode H| * |R| ^ |κ|`. -/
theorem pow_card_le_card_parityCheckCode [Fintype κ] [Fintype R] (H : Matrix κ ι R) :
    Fintype.card R ^ Fintype.card ι ≤
      Nat.card (parityCheckCode H) * Fintype.card R ^ Fintype.card κ :=
  card_pow_le_card_ker_mul H.mulVecLin

/-- Over a finite commutative ring `R`, `|R| ^ (|ι| - |κ|) ≤ |parityCheckCode H|`. -/
theorem pow_sub_le_card_parityCheckCode [Fintype κ] [Fintype R] (H : Matrix κ ι R) :
    Fintype.card R ^ (Fintype.card ι - Fintype.card κ) ≤ Nat.card (parityCheckCode H) :=
  pow_sub_le_card_ker H.mulVecLin

/-- Over a finite nontrivial commutative ring `R`, `rate (parityCheckCode H) ≥ 1 - |κ| / |ι|`. -/
theorem one_sub_card_div_card_le_rate_parityCheckCode [Fintype κ] [Fintype R] [Nontrivial R]
    (hι : 0 < Fintype.card ι) (H : Matrix κ ι R) :
    1 - (Fintype.card κ : ℝ) / Fintype.card ι ≤ rate (parityCheckCode H : Set (ι → R)) :=
  one_sub_card_div_card_le_rate_ker hι H.mulVecLin

/-- The minimum distance of `parityCheckCode H` exceeds `r` iff every nonzero word in the kernel of
`H` has Hamming weight more than `r`. -/
theorem lt_minDist_parityCheckCode_iff [DecidableEq R] (H : Matrix κ ι R) {r : ℕ} :
    (r : ℕ∞) < minDist (parityCheckCode H : Set (ι → R)) ↔
      ∀ x : ι → R, x ≠ 0 → H *ᵥ x = 0 → r < hammingNorm x := by
  rw [← ENat.natCast_add_one_le_iff, le_minDist_iff_hammingNorm]
  simp only [ENat.natCast_add_one_le_iff, Nat.cast_lt, mem_parityCheckCode]
  exact forall_congr' fun _ => forall_comm

/-- Multiplying `H` by the zero-extension of `z` along `emb` equals multiplying the
column-restricted matrix `H.submatrix id emb` by `z`. -/
theorem mulVec_extend {κ' : Type*} [Fintype κ'] (H : Matrix κ ι R)
    (emb : κ' ↪ ι) (z : κ' → R) :
    H *ᵥ extend emb z = H.submatrix id emb *ᵥ z := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, extend_eq_sum, Finset.mul_sum, Matrix.submatrix_apply,
    id_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (emb j)]
  · simp
  · intro i' _ hi'
    simp [Ne.symm hi']
  · simp

/-- Shortening `parityCheckCode H` along `emb` gives `parityCheckCode (H.submatrix id emb)`. -/
theorem shortenLinear_parityCheckCode {κ' : Type*} [Fintype κ']
    (H : Matrix κ ι R) (emb : κ' ↪ ι) :
    shortenLinear (parityCheckCode H) emb = parityCheckCode (H.submatrix id emb) := by
  ext z
  simp [mem_parityCheckCode, mulVec_extend]

end CommRing

section Columns

open Finset

variable {κ ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]

/-- The minimum distance of `parityCheckCode H` is at least `d` iff every set of fewer than `d`
columns of `H` is linearly independent, over any commutative ring. -/
theorem le_minDist_parityCheckCode_iff_linearIndepOn (H : Matrix κ ι R) {d : ℕ} :
    (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (ι → R)) ↔
      ∀ S : Finset ι, #S < d → LinearIndepOn R H.col (S : Set ι) := by
  classical
  have hsum (x : ι → R) (S : Finset ι) (hx : ∀ i ∉ S, x i = 0) :
      ∑ i ∈ S, x i • H.col i = H *ᵥ x := by
    rw [mulVec_eq_sum, ← sum_subset (subset_univ S) fun i _ hi => by simp [hx i hi]]
    simp [Matrix.col, op_smul_eq_smul]
  rw [le_minDist_iff_hammingNorm]
  simp only [mem_parityCheckCode, Nat.cast_le]
  constructor
  · intro h S hS
    rw [linearIndepOn_finset_iff]
    intro f hf
    let x : ι → R := fun i => if i ∈ S then f i else 0
    have hxS (i : ι) (hi : i ∉ S) : x i = 0 := ite_eq_right hi
    have hx : H *ᵥ x = 0 := by
      rw [← hsum x S hxS, ← hf]
      exact sum_congr rfl fun i hi => by rw [show x i = f i from ite_eq_left hi]
    have hw : hammingNorm x ≤ #S :=
      card_le_card fun i hi => by_contra fun hiS => (mem_filter.mp hi).2 (hxS i hiS)
    have hx0 : x = 0 := by_contra fun h0 => (h x hx h0).not_gt (hw.trans_lt hS)
    exact fun i hi => (ite_eq_left hi).symm.trans (congrFun hx0 i)
  · intro h x hx hx0
    by_contra! hw
    let S : Finset ι := {i | x i ≠ 0}
    have hxS (i : ι) (hi : i ∉ S) : x i = 0 := by simpa [S] using hi
    have hz := linearIndepOn_finset_iff.mp (h S hw) x ((hsum x S hxS).trans hx)
    exact hx0 (funext fun i => by_contra fun hi => hi (hz i (by simpa [S] using hi)))

/-- The minimum distance through a parity-check matrix, [Roth2006], Theorem 2.2, p. 31, and
Problem 2.20(2), p. 43: it is the largest `d` such that every set of fewer than `d` columns is
linearly independent. The source assumes a nonzero code. Here a zero code has distance `⊤`, and
then no largest `d` exists. -/
theorem minDist_parityCheckCode_eq_iff_isGreatest (H : Matrix κ ι R) {d : ℕ} :
    minDist (parityCheckCode H : Set (ι → R)) = d ↔
      IsGreatest {e : ℕ | ∀ S : Finset ι, #S < e → LinearIndepOn R H.col (S : Set ι)} d := by
  simp only [← le_minDist_parityCheckCode_iff_linearIndepOn]
  exact Cslib.ForMathlib.ENat.isGreatest_setOf_natCast_le_iff.symm

/-- When `s` does not exceed the block length, a parity-check code has minimum
distance at most `s` exactly when some `s` columns are linearly dependent.
A smaller dependent set can be enlarged to size `s`. -/
theorem minDist_parityCheckCode_le_iff_exists_dependent_columns (H : Matrix κ ι R) {s : ℕ}
    (hs : s ≤ Fintype.card ι) :
    minDist (parityCheckCode H : Set (ι → R)) ≤ (s : ℕ∞) ↔
      ∃ S : Finset ι, #S = s ∧ ¬ LinearIndepOn R H.col (S : Set ι) := by
  rw [← not_lt, ← ENat.natCast_add_one_le_iff, ← Nat.cast_add_one,
    le_minDist_parityCheckCode_iff_linearIndepOn]
  push Not
  constructor
  · rintro ⟨S, hS, hdep⟩
    obtain ⟨T, hST, hT⟩ := exists_superset_card_eq (Nat.le_of_lt_succ hS) hs
    exact ⟨T, hT, fun hT' => hdep (LinearIndepOn.mono hT' (coe_subset.mpr hST))⟩
  · rintro ⟨S, hS, hdep⟩
    exact ⟨S, hS.trans_lt (Nat.lt_succ_self s), hdep⟩

end Columns

section Field

variable {κ ι F : Type*} [Fintype ι] [Field F]

/-- Over a field `F`, rank-nullity for `H : Matrix κ ι F`:
`H.rank + dim F (parityCheckCode H) = |ι|`. -/
theorem finrank_parityCheckCode_add_rank (H : Matrix κ ι F) :
    Matrix.rank H + Module.finrank F (parityCheckCode H) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at h

/-- Over a field `F` with finitely many checks `κ`,
`|ι| ≤ dim F (parityCheckCode H) + |κ|`. -/
theorem card_le_finrank_parityCheckCode_add [Fintype κ] (H : Matrix κ ι F) :
    Fintype.card ι ≤ Module.finrank F (parityCheckCode H) + Fintype.card κ := by
  have h1 := finrank_parityCheckCode_add_rank H
  have h2 := Matrix.rank_le_card_height H
  omega

/-- Over a field `F`, the dual code `orthogonal (parityCheckCode H)` is the row space of `H`. -/
theorem orthogonal_parityCheckCode [Fintype κ] (H : Matrix κ ι F) :
    Cslib.BitString.orthogonal (parityCheckCode H) = LinearMap.range H.transpose.mulVecLin :=
  Cslib.BitString.orthogonal_ker_mulVecLin H

end Field

section Binary

open Cslib.BitString

variable {κ ι : Type*} [Fintype ι]

/-- `submoduleZModIso` maps a Boolean parity-check code `parityCheckCode H` to
`parityCheckCode (H.map bitEquiv.symm)`. -/
theorem submoduleZModIso_parityCheckCode (H : Matrix κ ι Bool) :
    submoduleZModIso ι (parityCheckCode H) = parityCheckCode (H.map bitEquiv.symm) := by
  rw [parityCheckCode, parityCheckCode, submoduleZModIso_ker, linearMapZModEquiv_mulVecLin]

/-- Rank-nullity for a Boolean parity-check matrix `H : Matrix κ ι Bool`:
`rank (H.map bitEquiv.symm) + dim Bool (parityCheckCode H) = |ι|`. -/
theorem finrank_parityCheckCode_bool_add_rank (H : Matrix κ ι Bool) :
    (H.map bitEquiv.symm).rank + Module.finrank Bool (parityCheckCode H) = Fintype.card ι := by
  rw [← finrank_submoduleZModIso, submoduleZModIso_parityCheckCode]
  exact finrank_parityCheckCode_add_rank (H.map bitEquiv.symm)

/-- Over `Bool`, the dual code `orthogonal (parityCheckCode H)` is the row space of `H`. -/
theorem orthogonal_parityCheckCode_bool [Fintype κ] (H : Matrix κ ι Bool) :
    orthogonal (parityCheckCode H) = LinearMap.range H.transpose.mulVecLin :=
  orthogonal_ker_mulVecLin_bool H

/-- Membership in a Boolean parity-check code `parityCheckCode H` is equivalent to membership in the
corresponding `ZMod 2` parity-check code under `bitEquiv.symm`. -/
theorem mem_parityCheckCode_zmodTwo_iff (H : Matrix κ ι Bool) (x : ι → Bool) :
    (fun i => bitEquiv.symm (x i)) ∈ parityCheckCode (H.map bitEquiv.symm) ↔
      x ∈ parityCheckCode H := by
  rw [← submoduleZModIso_parityCheckCode]
  exact toZModSpace_mem_submoduleZModIso (x := x)

/-- A binary parity-check code `parityCheckCode H` (`Bool`) has cardinality `2 ^ dim` matching its
`ZMod 2` partner. -/
theorem card_parityCheckCode_bool_eq_two_pow_finrank (H : Matrix κ ι Bool) :
    Nat.card (parityCheckCode H) =
      2 ^ Module.finrank (ZMod 2) (parityCheckCode (H.map bitEquiv.symm)) := by
  rw [natCard_submodule_bool, ← finrank_submoduleZModIso, submoduleZModIso_parityCheckCode]

/-- The rate of a binary parity-check code `parityCheckCode H` equals its `ZMod 2` dimension
divided by `|ι|` (for `|ι| > 0`). -/
theorem rate_parityCheckCode_bool (hι : 0 < Fintype.card ι) (H : Matrix κ ι Bool) :
    rate (parityCheckCode H : Set (ι → Bool)) =
      Module.finrank (ZMod 2) (parityCheckCode (H.map bitEquiv.symm)) / Fintype.card ι := by
  have h1 : (Fintype.card Bool : ℝ) = 2 := by norm_num
  have hcard : Nat.card (parityCheckCode H : Set (ι → Bool)) = Nat.card (parityCheckCode H) := rfl
  have hι' : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [rate, h1, hcard, card_parityCheckCode_bool_eq_two_pow_finrank]
  push_cast
  rw [div_left_inj₀ hι', Real.logb_two_pow]

end Binary

end Cslib.Code
