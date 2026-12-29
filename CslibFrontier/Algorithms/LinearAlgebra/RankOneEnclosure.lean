/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.DescriptorCertificate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Linear systems whose matrix moves by rank-one terms: an enclosure of the solutions

Consider the systems `F(δ) z = r` with `F(δ) = F_c + Σ_k δ_k a_k b_kᵀ` and `|δ_k| ≤ ρ_k`: every
parameter moves the matrix along one rank-one direction, as a component value does in the
equations of a linear circuit. This module bounds a reading `hᵀ z` of the solution over the whole
box of parameters from data at the centre `δ = 0`, without visiting the corners of the box.

Let `Y` be a left inverse of `F_c`, and put `S k l = b_kᵀ Y a_l` and `M k l = |S k l| ρ_l`.
A solution satisfies `z = Y r - Σ_k δ_k (b_kᵀ z) Y a_k`, so the numbers `q_k = b_kᵀ z` solve
`q = w - S Δ q` with `w_k = b_kᵀ Y r` and `Δ` the diagonal matrix of `δ`. If `|w| + M t ≤ t`,
then `|q| - t ≤ M (|q| - t)`, and a vector below its image under `M` is nonpositive as soon as
some positive vector `v` has `M v < v`. With `r = 0` and `t = 0` this gives `z = 0`, which is
uniqueness; a square matrix with trivial kernel is invertible, which is existence.

The first-order part `Σ_k |hᵀ Y a_k| ρ_k |b_kᵀ Y r|` of the bound on a reading is the exact worst
case of the linearised problem; the rest is of second order in the radii. The argument is
elementary and self-contained; it is the comparison argument behind enclosures of the solutions of
linear systems with interval coefficients, written for rank-one parameter dependence. No
particular source is followed.

## Main definitions

* `Cslib.LinearAlgebra.rankOnePerturb`: the matrix `F_c + Σ_k δ_k a_k b_kᵀ`.
* `Cslib.LinearAlgebra.IsRankOneContraction`: a left inverse `Y` of the centre and a positive
  vector `v` with `M v < v`.
* `Cslib.LinearAlgebra.RankOneBox`: rational data `F_c`, `a_k`, `b_k`, `ρ_k`, and
  `Cslib.LinearAlgebra.RankOneBox.matrix`, the real matrix of an instance.
* `Cslib.LinearAlgebra.RankOneCert`: an untrusted certificate, the rows of `Y` and the vectors
  `v` and `t`; `Cslib.LinearAlgebra.RankOneCert.checkBox` and
  `Cslib.LinearAlgebra.RankOneCert.check` decide the conditions by exact arithmetic.

## Main results

For every `δ` in the box:

* `Cslib.LinearAlgebra.IsRankOneContraction.existsUnique`: `F(δ) z = r` has exactly one solution,
  for every `r`.
* `Cslib.LinearAlgebra.IsRankOneContraction.abs_dotProduct_le`: if
  `|b_kᵀ Y r| + (M t) k ≤ t k` for all `k`, the solution has `|b_kᵀ z| ≤ t k`.
* `Cslib.LinearAlgebra.IsRankOneContraction.abs_dotProduct_sub_le`: then, for every `h`,
  `|hᵀ z - hᵀ Y r| ≤ Σ_k |hᵀ Y a_k| ρ_k t_k`. The right-hand side `r` is arbitrary, so a caller
  with a family of right-hand sides needs one `t` that satisfies the condition for all of them.
* `Cslib.LinearAlgebra.RankOneCert.isRankOneContraction_of_checkBox`: an accepted `checkBox` gives
  `IsRankOneContraction` for the real data.
* `Cslib.LinearAlgebra.RankOneCert.existsUnique_of_checkBox`,
  `Cslib.LinearAlgebra.RankOneCert.abs_dotProduct_sub_le_of_checkBox`: the same two statements for
  an accepted box, any real right-hand side and the computed matrix `M` and spread
  (`Cslib.LinearAlgebra.RankOneCert.gain`, `Cslib.LinearAlgebra.RankOneCert.spread`); this is the
  form for a caller whose right-hand sides range over a family.
* `Cslib.LinearAlgebra.RankOneCert.sound`: an accepted `check` gives, for every instance, exactly
  one solution, with its reading in the stated interval.

## Implementation notes

The inverse `Y` is part of the certificate because the centre itself is in the box: its
invertibility has to be shown, and vectors `X`, `z_c` with `F_c X = A` and `F_c z_c = r` do not
show it. With `Y` they are `Y A` and `Y r`.

The check computes `F_c Y` and compares it with the identity; for square matrices that is
`Y F_c = 1`. Each row of `F_c Y` is a combination of the rows of `Y` with the entries of a row of
`F_c`, and `Y a_k`, `Y r` are combinations of the columns of `Y`
(`Cslib.LinearAlgebra.rowsMulRowwise`, `Cslib.LinearAlgebra.rowsMulVecNZ`), so the cost is that of
the nonzero entries of `F_c`, `a_k` and `r`, which are few for the equations of a circuit.

Both checks reject data whose lists do not have the stated shapes, and negative radii, which
would make the box empty. A rejected certificate says nothing about the system: the enclosure has
slack, so a bound that holds can be rejected.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-! ### The statement over the reals -/

section Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The matrix `F_c + Σ_k δ_k a_k b_kᵀ`. -/
def rankOnePerturb (Fc : Matrix ι ι ℝ) (a b : κ → ι → ℝ) (δ : κ → ℝ) : Matrix ι ι ℝ :=
  Fc + ∑ k, δ k • vecMulVec (a k) (b k)

/-- The product of `F_c + Σ_k δ_k a_k b_kᵀ` with a vector. -/
theorem rankOnePerturb_mulVec (Fc : Matrix ι ι ℝ) (a b : κ → ι → ℝ) (δ : κ → ℝ) (z : ι → ℝ) :
    rankOnePerturb Fc a b δ *ᵥ z = Fc *ᵥ z + ∑ k, (δ k * b k ⬝ᵥ z) • a k := by
  rw [rankOnePerturb, add_mulVec, sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

omit [Fintype ι] in
/-- The entries of `F_c + Σ_k δ_k a_k b_kᵀ`. -/
theorem rankOnePerturb_apply (Fc : Matrix ι ι ℝ) (a b : κ → ι → ℝ) (δ : κ → ℝ) (i j : ι) :
    rankOnePerturb Fc a b δ i j = Fc i j + ∑ k, δ k * (a k i * b k j) := by
  simp [rankOnePerturb, Matrix.sum_apply, vecMulVec_apply]

/-- A vector that is below its image under a nonnegative matrix is nonpositive, if the matrix
maps some positive vector strictly below itself. -/
private theorem nonpos_of_le_sum_mul {M : κ → κ → ℝ} (hM : ∀ k l, 0 ≤ M k l) {v : κ → ℝ}
    (hv : ∀ k, 0 < v k) (hMv : ∀ k, ∑ l, M k l * v l < v k) {u : κ → ℝ}
    (hu : ∀ k, u k ≤ ∑ l, M k l * u l) (k : κ) : u k ≤ 0 := by
  by_contra hk
  -- at an index `j` where `u / v` is largest, `u j ≤ (M u) j ≤ (u j / v j) (M v) j < u j`
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun l => u l / v l)
    ⟨k, Finset.mem_univ k⟩
  have hc : 0 < u j / v j := (div_pos (not_le.1 hk) (hv k)).trans_le (hj k (Finset.mem_univ k))
  have h₁ : ∑ l, M j l * u l ≤ u j / v j * ∑ l, M j l * v l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    calc M j l * u l ≤ M j l * (u j / v j * v l) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv l)).1 (hj l (Finset.mem_univ l))) (hM j l)
      _ = u j / v j * (M j l * v l) := by ring
  have h₂ : u j / v j * ∑ l, M j l * v l < u j / v j * v j := mul_lt_mul_of_pos_left (hMv j) hc
  have h₃ : u j / v j * v j = u j := div_mul_cancel₀ _ (hv j).ne'
  linarith [hu j]

variable [DecidableEq ι]

/-- A left inverse `Y` of the centre expresses a solution through its products `b_kᵀ z`. -/
private theorem eq_sub_sum_of_mulVec_eq {Fc Y : Matrix ι ι ℝ} (hY : Y * Fc = 1)
    {a b : κ → ι → ℝ} {δ : κ → ℝ} {r z : ι → ℝ} (hz : rankOnePerturb Fc a b δ *ᵥ z = r) :
    z = Y *ᵥ r - ∑ k, (δ k * b k ⬝ᵥ z) • Y *ᵥ a k := by
  rw [← hz, rankOnePerturb_mulVec, mulVec_add, mulVec_mulVec, hY, one_mulVec, mulVec_sum]
  simp only [mulVec_smul, add_sub_cancel_right]

/-- The same for a reading `cᵀ z`. -/
private theorem dotProduct_eq_sub_sum {Fc Y : Matrix ι ι ℝ} (hY : Y * Fc = 1) {a b : κ → ι → ℝ}
    {δ : κ → ℝ} {r z : ι → ℝ} (hz : rankOnePerturb Fc a b δ *ᵥ z = r) (c : ι → ℝ) :
    c ⬝ᵥ z = c ⬝ᵥ Y *ᵥ r - ∑ k, c ⬝ᵥ Y *ᵥ a k * (δ k * b k ⬝ᵥ z) := by
  conv_lhs => rw [eq_sub_sum_of_mulVec_eq hY hz]
  rw [dotProduct_sub, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- The data of an enclosure for the matrices `F_c + Σ_k δ_k a_k b_kᵀ` with `|δ_k| ≤ ρ_k`: a left
inverse `Y` of the centre `F_c`, and a positive vector `v` that the nonnegative matrix
`|b_kᵀ Y a_l| ρ_l` maps strictly below itself. -/
structure IsRankOneContraction (Fc Y : Matrix ι ι ℝ) (a b : κ → ι → ℝ) (ρ v : κ → ℝ) : Prop where
  /-- `Y` is a left inverse of the centre. -/
  leftInv : Y * Fc = 1
  /-- The vector `v` is positive. -/
  pos : ∀ k, 0 < v k
  /-- The matrix `|b_kᵀ Y a_l| ρ_l` maps `v` strictly below itself. -/
  lt : ∀ k, ∑ l, |b k ⬝ᵥ Y *ᵥ a l| * ρ l * v l < v k

namespace IsRankOneContraction

variable {Fc Y : Matrix ι ι ℝ} {a b : κ → ι → ℝ} {ρ v δ t : κ → ℝ} {r z : ι → ℝ}

/-- **The products `b_kᵀ z` of a solution are bounded over the box**, by any vector `t` with
`|b_kᵀ Y r| + Σ_l |b_kᵀ Y a_l| ρ_l t_l ≤ t_k`. -/
theorem abs_dotProduct_le (H : IsRankOneContraction Fc Y a b ρ v) (hδ : ∀ k, |δ k| ≤ ρ k)
    (hz : rankOnePerturb Fc a b δ *ᵥ z = r)
    (ht : ∀ k, |b k ⬝ᵥ Y *ᵥ r| + ∑ l, |b k ⬝ᵥ Y *ᵥ a l| * ρ l * t l ≤ t k) (k : κ) :
    |b k ⬝ᵥ z| ≤ t k := by
  have hu (k : κ) : |b k ⬝ᵥ z| - t k ≤ ∑ l, |b k ⬝ᵥ Y *ᵥ a l| * ρ l * (|b l ⬝ᵥ z| - t l) := by
    have h₁ : |b k ⬝ᵥ z| ≤ |b k ⬝ᵥ Y *ᵥ r| + ∑ l, |b k ⬝ᵥ Y *ᵥ a l| * ρ l * |b l ⬝ᵥ z| := by
      rw [dotProduct_eq_sub_sum H.leftInv hz (b k)]
      refine (abs_sub _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ => ?_)) _)
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hδ l) (abs_nonneg _))
        (abs_nonneg _)
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [ht k]
  have := nonpos_of_le_sum_mul (M := fun k l => |b k ⬝ᵥ Y *ᵥ a l| * ρ l)
    (fun k l => mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hδ l))) H.pos H.lt hu k
  linarith

/-- **Every matrix of the box is invertible**: the system has exactly one solution for every
right-hand side. -/
theorem existsUnique (H : IsRankOneContraction Fc Y a b ρ v) (hδ : ∀ k, |δ k| ≤ ρ k)
    (r : ι → ℝ) : ∃! z, rankOnePerturb Fc a b δ *ᵥ z = r := by
  have ker (y : ι → ℝ) (hy : rankOnePerturb Fc a b δ *ᵥ y = 0) : y = 0 := by
    have hb (k : κ) : b k ⬝ᵥ y = 0 :=
      abs_nonpos_iff.1 (H.abs_dotProduct_le hδ hy (t := 0) (fun k => by simp) k)
    rw [eq_sub_sum_of_mulVec_eq H.leftInv hy]
    simp [hb]
  have inj : Function.Injective (rankOnePerturb Fc a b δ).mulVec := fun x y hxy =>
    sub_eq_zero.1 (ker _ (by rw [mulVec_sub, hxy, sub_self]))
  obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 (mulVec_injective_iff_isUnit.1 inj) r
  exact ⟨z, hz, fun y hy => inj (hy.trans hz.symm)⟩

/-- **The enclosure of a reading**: over the box, `hᵀ z` stays within
`Σ_k |hᵀ Y a_k| ρ_k t_k` of its value `hᵀ Y r` at the centre. -/
theorem abs_dotProduct_sub_le (H : IsRankOneContraction Fc Y a b ρ v) (hδ : ∀ k, |δ k| ≤ ρ k)
    (hz : rankOnePerturb Fc a b δ *ᵥ z = r)
    (ht : ∀ k, |b k ⬝ᵥ Y *ᵥ r| + ∑ l, |b k ⬝ᵥ Y *ᵥ a l| * ρ l * t l ≤ t k) (h : ι → ℝ) :
    |h ⬝ᵥ z - h ⬝ᵥ Y *ᵥ r| ≤ ∑ k, |h ⬝ᵥ Y *ᵥ a k| * ρ k * t k := by
  rw [dotProduct_eq_sub_sum H.leftInv hz h, sub_sub_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hδ k) (H.abs_dotProduct_le hδ hz ht k)
    (abs_nonneg _) ((abs_nonneg _).trans (hδ k))) (abs_nonneg _)

end IsRankOneContraction

end Real

/-! ### The exact check -/

/-- A family of linear systems: the matrix is `F_c + Σ_k δ_k a_k b_kᵀ`, and the parameter `δ_k`
ranges over `|δ_k| ≤ ρ_k`. The lists `a`, `b` and `radius` have one entry per parameter. The
numbers `n` of unknowns and `m` of parameters are arguments of the functions below. -/
structure RankOneBox where
  /-- The rows of the centre `F_c`. -/
  center : List (List ℚ)
  /-- The vectors `a_k`. -/
  a : List (List ℚ)
  /-- The vectors `b_k`. -/
  b : List (List ℚ)
  /-- The radii `ρ_k`. -/
  radius : List ℚ

namespace RankOneBox

variable (B : RankOneBox) (n m : ℕ)

/-- Whether `B` has `n` unknowns and `m` parameters, with lists of these lengths, and no radius
is negative. -/
@[expose] def wellFormed : Bool :=
  B.center.length == n && B.center.all (·.length == n) &&
    B.a.length == m && B.a.all (·.length == n) &&
    B.b.length == m && B.b.all (·.length == n) &&
    B.radius.length == m && B.radius.all fun ρ => decide (0 ≤ ρ)

/-- The vector `a_k` over the reals. -/
abbrev aVec (k : ℕ) : Fin n → ℝ := realOfList n (B.a.getD k [])

/-- The vector `b_k` over the reals. -/
abbrev bVec (k : ℕ) : Fin n → ℝ := realOfList n (B.b.getD k [])

variable {m}

/-- The real matrix `F_c + Σ_k δ_k a_k b_kᵀ` of the instance `δ`. -/
noncomputable def matrix (δ : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  rankOnePerturb (realOfRows n n B.center) (fun k : Fin m => B.aVec n k)
    (fun k : Fin m => B.bVec n k) δ

/-- The entries of the matrix of an instance. -/
theorem matrix_apply (δ : Fin m → ℝ) (i j : Fin n) :
    B.matrix n δ i j = (rowsEntry B.center i j : ℝ) +
      ∑ k, δ k * ((B.a.getD k []).getD i 0 * (B.b.getD k []).getD j 0 : ℚ) := by
  simp [matrix, rankOnePerturb_apply, rowsEntry, ofLists_apply, ofList_apply, aVec, bVec,
    realOfList]

end RankOneBox

/-- An untrusted certificate for a `RankOneBox`. Missing entries are `0`. -/
structure RankOneCert where
  /-- The rows of a left inverse `Y` of the centre. -/
  inv : List (List ℚ)
  /-- A positive vector that the matrix `|b_kᵀ Y a_l| ρ_l` maps strictly below itself. -/
  v : List ℚ
  /-- Bounds `t_k` for `|b_kᵀ z|` over the box, for the right-hand side that is checked. -/
  t : List ℚ

namespace RankOneCert

variable (c : RankOneCert) (n m : ℕ) (B : RankOneBox)

/-- The vectors `Y a_l`, one per parameter, each as a combination of the columns of `Y`; the
columns for a zero entry of `a_l` are skipped. -/
@[expose] def columns : List (List ℚ) :=
  List.ofFn fun l : Fin m => rowsMulVecNZ n n c.inv (B.a.getD l [])

/-- The rows of the matrix `M k l = |b_kᵀ Y a_l| ρ_l`. Row `k` of `Bᵀ (Y A)` is a combination of
the rows of `Y A` with the entries of `b_k`; zero entries are skipped. -/
@[expose] def gain : List (List ℚ) :=
  let Ct := ListMatrix.transpose n (c.columns n m B)
  List.ofFn fun k : Fin m =>
    let S := rowsVecMul m ((B.b.getD k []).take n) Ct
    List.ofFn fun l : Fin m => |S.getD l 0| * B.radius.getD l 0

/-- Whether `c` certifies that every matrix of the box `B`, with `n` unknowns and `m` parameters,
is invertible: the lists of `B` have the stated shapes, no radius is negative, `F_c Y = 1`
(computed row by row, at the cost of the nonzero entries of `F_c`), `v > 0` and `M v < v`. -/
@[expose] def checkBox : Bool :=
  let G := c.gain n m B
  B.wellFormed n m && isOneRows n (rowsMulRowwise n n n B.center c.inv) &&
    (List.range m).all fun k =>
      decide (0 < c.v.getD k 0) && decide (rowDot (G.getD k []) c.v < c.v.getD k 0)

/-- The spread `Σ_k |hᵀ Y a_k| ρ_k t_k` of the reading `h` over the box. -/
@[expose] def spread (h : List ℚ) : ℚ :=
  let cols := c.columns n m B
  rowDot (List.ofFn fun k : Fin m =>
    |rowDotNZ (h.take n) (cols.getD k [])| * B.radius.getD k 0) c.t

/-- Whether `c` certifies that for every matrix of the box `B` the solution `z` of `F(δ) z = r`
has its reading `hᵀ z` in `[lo, hi]`: `checkBox`, the condition `|b_kᵀ Y r| + (M t) k ≤ t k`,
and `lo ≤ hᵀ Y r - s` and `hᵀ Y r + s ≤ hi` for the spread `s` of `h`. -/
@[expose] def check (r h : List ℚ) (lo hi : ℚ) : Bool :=
  let G := c.gain n m B
  let zc := rowsMulVecNZ n n c.inv r
  let mid := rowDot (h.take n) zc
  let s := c.spread n m B h
  c.checkBox n m B &&
    ((List.range m).all fun k =>
      decide (|rowDotNZ ((B.b.getD k []).take n) zc| + rowDot (G.getD k []) c.t
        ≤ c.t.getD k 0)) &&
    decide (lo ≤ mid - s) && decide (mid + s ≤ hi)

variable {c n m B}

/-- The computed vector `Y a_l` over the reals. -/
private theorem realOfList_columns (l : Fin m) :
    realOfList n ((c.columns n m B).getD l []) = realOfRows n n c.inv *ᵥ B.aVec n l := by
  rw [realOfRows_mulVecNZ]
  simp [columns, List.getD_eq_getElem?_getD]

/-- A row of the computed matrix `M`, applied to a vector, over the reals. -/
private theorem cast_rowDot_gain (x : List ℚ) (k : Fin m) :
    ((rowDot ((c.gain n m B).getD k []) x : ℚ) : ℝ) =
      ∑ l : Fin m, |B.bVec n k ⬝ᵥ realOfRows n n c.inv *ᵥ B.aVec n l| *
        realOfList m B.radius l * realOfList m x l := by
  have hlen : ((c.gain n m B).getD k []).length ≤ m := by
    simp [gain, List.getD_eq_getElem?_getD]
  rw [rowDot_eq_sum x hlen]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ((c.gain n m B).getD k []).getD l 0 =
      |rowDot ((B.b.getD k []).take n) ((c.columns n m B).getD l [])| * B.radius.getD l 0 := by
    have h := congrFun (ofList_rowsVecMul m n (List.length_take_le n (B.b.getD k []))
      (ListMatrix.transpose n (c.columns n m B))) l
    rw [ofList_apply, ofList_take, ofLists_transpose, vecMul_transpose] at h
    simp only [mulVec, ofLists_apply] at h
    rw [rowDot_take, dotProduct_comm, ← h]
    simp [gain, List.getD_eq_getElem?_getD]
  rw [e]
  push_cast
  rw [cast_rowDot_take, realOfList_columns]
  simp only [realOfList, ofList_apply]

/-- The computed spread over the reals. -/
private theorem cast_spread (h : List ℚ) : ((c.spread n m B h : ℚ) : ℝ) =
    ∑ k : Fin m, |realOfList n h ⬝ᵥ realOfRows n n c.inv *ᵥ B.aVec n k| *
      realOfList m B.radius k * realOfList m c.t k := by
  rw [spread, rowDot_eq_sum (n := m) c.t (by simp)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (List.ofFn fun k : Fin m => |rowDotNZ (h.take n) ((c.columns n m B).getD k [])| *
      B.radius.getD k 0).getD k 0 =
      |rowDot (h.take n) ((c.columns n m B).getD k [])| * B.radius.getD k 0 := by
    simp [List.getD_eq_getElem?_getD, rowDotNZ_eq]
  rw [e]
  push_cast
  rw [cast_rowDot_take, realOfList_columns]
  simp only [realOfList, ofList_apply]

/-- **Soundness of the check of the box.** -/
theorem isRankOneContraction_of_checkBox (h : c.checkBox n m B = true) :
    IsRankOneContraction (realOfRows n n B.center) (realOfRows n n c.inv)
      (fun k : Fin m => B.aVec n k) (fun k : Fin m => B.bVec n k) (realOfList m B.radius)
      (realOfList m c.v) := by
  simp only [checkBox, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · have := realOfRows_eq_one h.1.2
    rwa [realOfRows, ofLists_rowsMulRowwise, map_mul_ratCast, mul_eq_one_comm] at this
  · simpa [realOfList, ofList_apply] using (h.2 k k.is_lt).1
  · rw [← cast_rowDot_gain]
    simpa [realOfList, ofList_apply] using (h.2 k k.is_lt).2

/-- **Every matrix of an accepted box is invertible**: `F(δ) z = r` has exactly one solution, for
every real right-hand side `r`. -/
theorem existsUnique_of_checkBox (h : c.checkBox n m B = true) {δ : Fin m → ℝ}
    (hδ : ∀ k, |δ k| ≤ realOfList m B.radius k) (r : Fin n → ℝ) :
    ∃! z, B.matrix n δ *ᵥ z = r :=
  (isRankOneContraction_of_checkBox h).existsUnique hδ r

/-- **The enclosure of a reading over an accepted box**, for a real right-hand side `r`: if `t`
satisfies `|b_kᵀ Y r| + (M t) k ≤ t k` with the computed matrix `M`, the reading `hᵀ z` of the
solution is within the computed spread of its value `hᵀ Y r` at the centre. A caller with a family
of right-hand sides needs one `t` that satisfies the condition for all of them. -/
theorem abs_dotProduct_sub_le_of_checkBox (hbox : c.checkBox n m B = true) {δ : Fin m → ℝ}
    (hδ : ∀ k, |δ k| ≤ realOfList m B.radius k) {r z : Fin n → ℝ} (hz : B.matrix n δ *ᵥ z = r)
    (ht : ∀ k : Fin m, |B.bVec n k ⬝ᵥ realOfRows n n c.inv *ᵥ r| +
      ((rowDot ((c.gain n m B).getD k []) c.t : ℚ) : ℝ) ≤ (c.t.getD k 0 : ℚ)) (h : List ℚ) :
    |realOfList n h ⬝ᵥ z - realOfList n h ⬝ᵥ realOfRows n n c.inv *ᵥ r| ≤
      (c.spread n m B h : ℚ) := by
  rw [cast_spread]
  refine (isRankOneContraction_of_checkBox hbox).abs_dotProduct_sub_le hδ hz (fun k => ?_) _
  rw [← cast_rowDot_gain]
  simpa [realOfList, ofList_apply] using ht k

/-- **Soundness.** An accepted certificate gives, for every instance `δ` in the box, exactly one
solution of `F(δ) z = r`, and its reading `hᵀ z` is in `[lo, hi]`. -/
theorem sound {r h : List ℚ} {lo hi : ℚ} (hc : c.check n m B r h lo hi = true)
    {δ : Fin m → ℝ} (hδ : ∀ k, |δ k| ≤ realOfList m B.radius k) :
    (∃! z, B.matrix n δ *ᵥ z = realOfList n r) ∧
      ∀ z, B.matrix n δ *ᵥ z = realOfList n r →
        (lo : ℝ) ≤ realOfList n h ⬝ᵥ z ∧ realOfList n h ⬝ᵥ z ≤ hi := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hbox, ht⟩, hlo⟩, hhi⟩ := hc
  refine ⟨existsUnique_of_checkBox hbox hδ _, fun z hz => ?_⟩
  have hb := abs_dotProduct_sub_le_of_checkBox hbox hδ hz (fun k => by
    have := (Rat.cast_le (K := ℝ)).2 (ht k k.is_lt)
    rw [realOfRows_mulVecNZ, ← cast_rowDot_take]
    simpa [rowDotNZ_eq] using this) h
  rw [realOfRows_mulVecNZ, ← cast_rowDot_take, abs_le] at hb
  constructor <;> cast_linarith only [hlo, hhi, hb.1, hb.2]

end RankOneCert

end Cslib.LinearAlgebra
