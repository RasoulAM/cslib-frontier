/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2

/-!
# Positive semidefiniteness of Hermitian matrices over `ℚ(i)`, with witnesses

An exact check of `H ⪰ 0` for a Hermitian matrix `H` with Gaussian-rational entries (`ℚ(i)`,
Mathlib's `QuadraticAlgebra ℚ (-1) 0`), read in `ℂ` through `Cslib.LinearAlgebra.toComplex`, and
the facts that turn `c 1 - Sᴴ S ⪰ 0` and `Sᴴ S - c 1 ⪰ 0` into norm bounds on `S`.

## Norm bounds over `ℂ`

`c 1 - Sᴴ S ⪰ 0` iff `‖S v‖² ≤ c ‖v‖²` for every `v`, and `Sᴴ S - c 1 ⪰ 0` iff
`c ‖v‖² ≤ ‖S v‖²` (`Cslib.LinearAlgebra.posSemidef_smul_one_sub_iff`,
`Cslib.LinearAlgebra.posSemidef_sub_smul_one_iff`); for `c = 1` the first is `‖S v‖ ≤ ‖v‖`
(`Cslib.LinearAlgebra.posSemidef_one_sub_iff`).

## The check

`Cslib.LinearAlgebra.hermVerdict H` runs symmetric elimination without pivoting in the kernel
(`Cslib.LinearAlgebra.ldlSteps`), giving a unit lower triangular matrix `L` and real pivots `d`.
The verdict is

* `pass` when `H = L * diagonal d * Lᴴ` holds exactly and every `d i ≥ 0`; then the image of `H`
  in `ℂ` is positive semidefinite (`Cslib.LinearAlgebra.posSemidef_of_hermVerdict_eq_pass`). Any
  `L` would do for this direction, so the elimination itself is not trusted.
* `fail v` when some pivot `d j` is negative and the vector `v` solving `Lᴴ v = e_j` has
  `Re (vᴴ H v) < 0`, checked exactly; then the image of `H` is not positive semidefinite
  (`Cslib.LinearAlgebra.hermWitnessCheck_of_hermVerdict_eq_fail`,
  `Cslib.LinearAlgebra.re_lt_zero_of_hermWitnessCheck`).
* `undecided` otherwise.

Elimination without pivoting settles every positive definite `H`. A zero pivot is skipped (its
multipliers are set to `0`); this is exact when the column below it is zero too. A zero pivot
above a nonzero column makes the factorization check fail, and the numbers computed after it are
no longer the pivots of Schur complements of `H`, so a negative one need not give a witness. So
the verdict is `fail` when the first negative pivot comes before any such zero pivot, and it can
be `undecided` otherwise; a caller can then supply a vector to
`Cslib.LinearAlgebra.hermWitnessCheck`. Soundness does not depend on this, since every verdict
is checked.

For `2 × 2` matrices the pivots are `H₁₁` and `det H / H₁₁`, so the check agrees with the
criterion "nonnegative diagonal and determinant" whenever `H₁₁ ≠ 0`.

## Main definitions

* `Cslib.LinearAlgebra.ldlSteps`, `Cslib.LinearAlgebra.PointVerdict`,
  `Cslib.LinearAlgebra.hermVerdict`, `Cslib.LinearAlgebra.hermWitnessCheck`.

## Main results

* `Cslib.LinearAlgebra.posSemidef_smul_one_sub_iff`,
  `Cslib.LinearAlgebra.posSemidef_sub_smul_one_iff`, `Cslib.LinearAlgebra.posSemidef_one_sub_iff`.
* `Cslib.LinearAlgebra.posSemidef_of_hermVerdict_eq_pass`,
  `Cslib.LinearAlgebra.hermWitnessCheck_of_hermVerdict_eq_fail`,
  `Cslib.LinearAlgebra.re_lt_zero_of_hermWitnessCheck`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace Cslib.LinearAlgebra

/-! ### Norm bounds over `ℂ` -/

section Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quadratic form of `c 1 - Sᴴ S` is `c ‖v‖² - ‖S v‖²`. -/
theorem star_dotProduct_smul_one_sub_mulVec (c : ℝ) (S : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (((c : ℂ) • 1 - Sᴴ * S) *ᵥ v) =
      ((c * ‖WithLp.toLp 2 v‖ ^ 2 - ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
  have h (w : n → ℂ) : star w ⬝ᵥ w = ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
    simpa using
      Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 w)
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_mulVec, ← star_mulVec, h, h]
  push_cast
  simp [smul_eq_mul]

private theorem isHermitian_smul_one_sub (c : ℝ) (S : Matrix n n ℂ) :
    ((c : ℂ) • 1 - Sᴴ * S).IsHermitian := by
  simp [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]

/-- **Gain at most `√c`.** `c 1 - Sᴴ S ⪰ 0` iff `‖S v‖² ≤ c ‖v‖²` for every vector `v`. -/
theorem posSemidef_smul_one_sub_iff (c : ℝ) (S : Matrix n n ℂ) :
    ((c : ℂ) • 1 - Sᴴ * S).PosSemidef ↔
      ∀ v : n → ℂ, ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [isHermitian_smul_one_sub, true_and, star_dotProduct_smul_one_sub_mulVec,
    Complex.zero_le_real, sub_nonneg]

/-- **Gain at least `√c`.** `Sᴴ S - c 1 ⪰ 0` iff `c ‖v‖² ≤ ‖S v‖²` for every vector `v`. -/
theorem posSemidef_sub_smul_one_iff (c : ℝ) (S : Matrix n n ℂ) :
    (Sᴴ * S - (c : ℂ) • 1).PosSemidef ↔
      ∀ v : n → ℂ, c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 := by
  have hH : (Sᴴ * S - (c : ℂ) • 1).IsHermitian := by
    rw [← neg_sub]
    exact (isHermitian_smul_one_sub c S).neg
  have hq : ∀ v : n → ℂ, star v ⬝ᵥ ((Sᴴ * S - (c : ℂ) • 1) *ᵥ v) =
      ((‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 - c * ‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [← neg_sub, neg_mulVec, dotProduct_neg, star_dotProduct_smul_one_sub_mulVec]
    push_cast
    ring
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [hH, true_and, hq, Complex.zero_le_real, sub_nonneg]

/-- **Contraction.** `1 - Sᴴ S ⪰ 0` iff `‖S v‖ ≤ ‖v‖` for every vector `v`. -/
theorem posSemidef_one_sub_iff (S : Matrix n n ℂ) :
    (1 - Sᴴ * S).PosSemidef ↔ ∀ v : n → ℂ, ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have h := posSemidef_smul_one_sub_iff 1 S
  rw [show ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) = 1 by simp] at h
  simp only [one_mul] at h
  rw [h]
  exact forall_congr' fun v => sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

end Complex

/-! ### The exact check over `ℚ(i)` -/

/-- The Gaussian rationals `ℚ(i)`. -/
local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-- **Symmetric elimination without pivoting** on the rows of a Hermitian matrix: the pivot of
each step and the column of multipliers below it. Row `i` of the remainder is updated to
`R i - l i * R 0`, with `l i = R i 0 / R 0 0` (`0` when the pivot is `0`). -/
def ldlSteps : ℕ → List (List ℚi) → List (ℚi × List ℚi)
  | 0, _ => []
  | _, [] => []
  | k + 1, r0 :: rest =>
    let a := r0.headD 0
    let l := rest.map fun r => if a = 0 then 0 else r.headD 0 / a
    (a, l) :: ldlSteps k (List.zipWith (fun r li => List.zipWith (fun x y => x - li * y)
      r.tail r0.tail) rest l)

variable {n : ℕ}

/-- The rows of a matrix. -/
def hermRows (H : Matrix (Fin n) (Fin n) ℚi) : List (List ℚi) :=
  List.ofFn fun i => List.ofFn fun j => H i j

/-- The elimination steps of `H`. -/
def hermSteps (H : Matrix (Fin n) (Fin n) ℚi) : List (ℚi × List ℚi) :=
  ldlSteps n (hermRows H)

/-- The unit lower triangular factor of the elimination steps `st`. -/
def hermLower (st : List (ℚi × List ℚi)) : Matrix (Fin n) (Fin n) ℚi :=
  Matrix.of fun i j =>
    if i = j then 1 else if j < i then ((st.getD j (0, [])).2).getD (i - j - 1) 0 else 0

/-- The pivots of the elimination steps `st`, as rationals (their real parts). -/
def hermPivots (st : List (ℚi × List ℚi)) : Fin n → ℚ :=
  fun j => (st.getD j (0, [])).1.re

/-- **The factorization check**: `H = L * diagonal d * Lᴴ` exactly, with every `d j ≥ 0`, for
the factors of the elimination of `H`. Compiled execution uses `hermPassCheckImpl`, which runs
`hermSteps H` once, materializes `L` and `d` into flat arrays, and verifies the factorization in
`O(n^3)` operations. -/
def hermPassCheck (H : Matrix (Fin n) (Fin n) ℚi) : Bool :=
  decide (∀ j, 0 ≤ hermPivots (n := n) (hermSteps H) j) &&
    decide (H = hermLower (hermSteps H) * diagonal (fun j => ⟨hermPivots (hermSteps H) j, 0⟩) *
      (hermLower (hermSteps H))ᴴ)

private def ldlEntryLoop (lArr : Array ℚi) (pivArr : Array ℚ) (rowI rowJ : ℕ) :
    (k : ℕ) → (hI : rowI + k ≤ lArr.size) → (hJ : rowJ + k ≤ lArr.size) →
    (hP : k ≤ pivArr.size) → ℚ → ℚ → ℚi
  | 0, _, _, _, accRe, accIm => ⟨accRe, accIm⟩
  | k + 1, hI, hJ, hP, accRe, accIm =>
    let a := lArr[rowI + k]'(by omega)
    let b := lArr[rowJ + k]'(by omega)
    let d := pivArr[k]'(by omega)
    let ar := a.re * d
    let ai := a.im * d
    ldlEntryLoop lArr pivArr rowI rowJ k (by omega) (by omega) (by omega)
      (accRe + (ar * b.re + ai * b.im))
      (accIm + (ai * b.re - ar * b.im))

@[inline] private def ldlEntry (lArr : Array ℚi) (pivArr : Array ℚ)
    (hl : lArr.size = n * n) (hp : pivArr.size = n) (i j : Fin n) : ℚi :=
  ldlEntryLoop lArr pivArr (n * i.val) (n * j.val) (i.val + 1)
    ((Nat.add_le_add_left i.isLt (n * i.val)).trans
      ((Nat.mul_succ n i.val ▸ Nat.mul_le_mul_left n i.isLt).trans_eq hl.symm))
    ((Nat.add_le_add_left i.isLt (n * j.val)).trans
      ((Nat.mul_succ n j.val ▸ Nat.mul_le_mul_left n j.isLt).trans_eq hl.symm))
    (i.isLt.trans_eq hp.symm) 0 0

private def checkPivotsLoop (pivArr : Array ℚ) : (k : ℕ) → k ≤ pivArr.size → Bool
  | 0, _ => true
  | k + 1, hk => decide (0 ≤ pivArr[k]'(by omega)) && checkPivotsLoop pivArr k (by omega)

private def checkRowLoop (H : Matrix (Fin n) (Fin n) ℚi) (lArr : Array ℚi) (pivArr : Array ℚ)
    (hl : lArr.size = n * n) (hp : pivArr.size = n) (i : Fin n) :
    (rem : ℕ) → (hrem : i.val + rem ≤ n) → Bool
  | 0, _ => true
  | rem + 1, hrem =>
    let j : Fin n := ⟨n - (rem + 1), by omega⟩
    let s := ldlEntry lArr pivArr hl hp i j
    let hij := H i j
    (hij.re == s.re && hij.im == s.im &&
      (let hji := H j i; hji.re == s.re && hji.im == -s.im)) &&
      checkRowLoop H lArr pivArr hl hp i rem (by omega)

private def checkUpperLoop (H : Matrix (Fin n) (Fin n) ℚi) (lArr : Array ℚi) (pivArr : Array ℚ)
    (hl : lArr.size = n * n) (hp : pivArr.size = n) :
    (rem : ℕ) → (hrem : rem ≤ n) → Bool
  | 0, _ => true
  | rem + 1, hrem =>
    let i : Fin n := ⟨n - (rem + 1), by omega⟩
    checkRowLoop H lArr pivArr hl hp i (rem + 1) (by dsimp [i]; omega) &&
      checkUpperLoop H lArr pivArr hl hp rem (by omega)

private def hermPivotsArr (n : ℕ) (stArr : Array (ℚi × List ℚi)) : Array ℚ :=
  Array.ofFn fun j : Fin n =>
    if h : j.val < stArr.size then stArr[j.val].1.re else 0

private def hermLowerArr (n : ℕ) (stArr : Array (ℚi × List ℚi)) : Array ℚi :=
  let cols : Array (Array ℚi) := stArr.map fun p => p.2.toArray
  Array.ofFn fun idx : Fin (n * n) =>
    let i := idx.val / n
    let j := idx.val % n
    if i = j then 1
    else if j < i then
      if hj : j < cols.size then
        let col := cols[j]
        if hi : i - j - 1 < col.size then col[i - j - 1] else 0
      else 0
    else 0

private theorem size_hermPivotsArr (n : ℕ) (stArr : Array (ℚi × List ℚi)) :
    (hermPivotsArr n stArr).size = n :=
  Array.size_ofFn

private theorem size_hermLowerArr (n : ℕ) (stArr : Array (ℚi × List ℚi)) :
    (hermLowerArr n stArr).size = n * n :=
  Array.size_ofFn

/-- Compiled `O(n^3)` implementation of `hermPassCheck` that evaluates `hermSteps H` once,
materializes the pivots `d` and unit lower triangular factor `L` into flat `Array`s of sizes `n`
and `n * n`, and verifies `H = L * diagonal d * Lᴴ` entrywise over the upper triangle using
conjugate symmetry. -/
@[no_expose] def hermPassCheckImpl (H : Matrix (Fin n) (Fin n) ℚi) : Bool :=
  let stArr := (hermSteps H).toArray
  let pivArr := hermPivotsArr n stArr
  if checkPivotsLoop pivArr n (size_hermPivotsArr n stArr).ge then
    let lArr := hermLowerArr n stArr
    checkUpperLoop H lArr pivArr (size_hermLowerArr n stArr) (size_hermPivotsArr n stArr) n le_rfl
  else
    false

private theorem getElem_hermPivotsArr (st : List (ℚi × List ℚi)) (j : Fin n) :
    (hermPivotsArr n st.toArray)[j.val]'(by simp [hermPivotsArr]) = hermPivots (n := n) st j := by
  simp only [hermPivotsArr, Array.getElem_ofFn, List.size_toArray, List.getElem_toArray,
    hermPivots, List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem getElem_hermLowerArr (st : List (ℚi × List ℚi)) (r c : Fin n) :
    (hermLowerArr n st.toArray)[n * r.val + c.val]'(by
      rw [hermLowerArr, Array.size_ofFn]
      have h := Nat.mul_le_mul_left n r.isLt
      rw [Nat.mul_succ] at h
      omega) = hermLower (n := n) st r c := by
  have hdiv : (n * r.val + c.val) / n = r.val := by
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt r.isLt), Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (n * r.val + c.val) % n = c.val := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  simp only [hermLowerArr, Array.getElem_ofFn, hdiv, hmod, Array.size_map, List.size_toArray,
    Array.getElem_map, List.getElem_toArray, hermLower, Matrix.of_apply, Fin.ext_iff, Fin.lt_def,
    List.getD_eq_getElem?_getD]
  split_ifs with h1 h2 h3 h4
  · rfl
  · simp [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4]
  · simp [List.getElem?_eq_getElem h3, List.getElem?_eq_none (Nat.le_of_not_lt h4)]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h3)]
  · rfl

private theorem ldlEntryLoop_eq (lArr : Array ℚi) (pivArr : Array ℚ) (rowI rowJ k : ℕ)
    (hI : rowI + k ≤ lArr.size) (hJ : rowJ + k ≤ lArr.size) (hP : k ≤ pivArr.size)
    (accRe accIm : ℚ) :
    ldlEntryLoop lArr pivArr rowI rowJ k hI hJ hP accRe accIm =
      ⟨accRe, accIm⟩ + ∑ m : Fin k,
        lArr[rowI + m.val]'(by omega) * ⟨pivArr[m.val]'(by omega), 0⟩ *
          star (lArr[rowJ + m.val]'(by omega)) := by
  induction k generalizing accRe accIm with
  | zero => simp [ldlEntryLoop]
  | succ k ih =>
    rw [ldlEntryLoop, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star] <;> ring

private theorem checkPivotsLoop_eq_true (pivArr : Array ℚ) (k : ℕ) (hk : k ≤ pivArr.size) :
    checkPivotsLoop pivArr k hk = true ↔
      ∀ j (hj : j < k), 0 ≤ pivArr[j]'(by omega) := by
  induction k with
  | zero =>
    simp [checkPivotsLoop]
  | succ k ih =>
    rw [checkPivotsLoop, Bool.and_eq_true, decide_eq_true_eq, ih]
    refine ⟨fun ⟨hl, hrest⟩ j hj => ?_, fun hall => ⟨hall k (Nat.lt_succ_self k),
      fun j hj => hall j (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hrest j hlt
    · exact hl

private theorem checkRowLoop_eq_true (H : Matrix (Fin n) (Fin n) ℚi) (lArr : Array ℚi)
    (pivArr : Array ℚ) (hl : lArr.size = n * n) (hp : pivArr.size = n)
    (i : Fin n) (rem : ℕ) (hrem : i.val + rem ≤ n) :
    checkRowLoop H lArr pivArr hl hp i rem hrem = true ↔
      ∀ j : Fin n, n - rem ≤ j.val →
        H i j = ldlEntry lArr pivArr hl hp i j ∧ H j i = star (ldlEntry lArr pivArr hl hp i j) := by
  induction rem with
  | zero =>
    simp only [checkRowLoop, Nat.sub_zero, true_iff]
    exact fun j hj => by omega
  | succ rem ih =>
    simp only [checkRowLoop, Bool.and_eq_true, beq_iff_eq, ih]
    refine ⟨fun ⟨⟨⟨hr1, hi1⟩, ⟨hr2, hi2⟩⟩, hrest⟩ j hj => ?_, fun hall => ?_⟩
    · by_cases hEq : j.val = n - (rem + 1)
      · exact (Fin.ext hEq : j = ⟨n - (rem + 1), by omega⟩) ▸
          ⟨QuadraticAlgebra.ext hr1 hi1,
            QuadraticAlgebra.ext (by simpa using hr2) (by simpa using hi2)⟩
      · exact hrest j (by omega)
    · obtain ⟨h1, h2⟩ := hall ⟨n - (rem + 1), by omega⟩ le_rfl
      exact ⟨⟨⟨congrArg QuadraticAlgebra.re h1, congrArg QuadraticAlgebra.im h1⟩,
        ⟨by simpa using congrArg QuadraticAlgebra.re h2,
          by simpa using congrArg QuadraticAlgebra.im h2⟩⟩, fun j hj => hall j (by omega)⟩

private theorem checkUpperLoop_eq_true (H : Matrix (Fin n) (Fin n) ℚi) (lArr : Array ℚi)
    (pivArr : Array ℚ) (hl : lArr.size = n * n) (hp : pivArr.size = n)
    (rem : ℕ) (hrem : rem ≤ n) :
    checkUpperLoop H lArr pivArr hl hp rem hrem = true ↔
      ∀ i j : Fin n, n - rem ≤ i.val → i.val ≤ j.val →
        H i j = ldlEntry lArr pivArr hl hp i j ∧ H j i = star (ldlEntry lArr pivArr hl hp i j) := by
  induction rem with
  | zero =>
    simp only [checkUpperLoop, Nat.sub_zero, true_iff]
    exact fun i _ hi => by omega
  | succ rem ih =>
    rw [checkUpperLoop, Bool.and_eq_true, checkRowLoop_eq_true, ih]
    refine ⟨fun ⟨hrow, hrest⟩ i j hi hij => ?_, fun hall => ⟨fun j hj =>
      hall ⟨n - (rem + 1), by omega⟩ j le_rfl (by simpa using hj),
      fun i j hi hij => hall i j (by omega) hij⟩⟩
    by_cases hEq : i.val = n - (rem + 1)
    · exact (Fin.ext hEq : i = ⟨n - (rem + 1), by omega⟩) ▸ hrow j (by omega)
    · exact hrest i j (by omega) hij

private theorem hermLower_ldl_apply (st : List (ℚi × List ℚi)) (i j : Fin n) :
    (hermLower (n := n) st * diagonal (fun k => (⟨hermPivots (n := n) st k, 0⟩ : ℚi)) *
      (hermLower (n := n) st)ᴴ) i j =
      ∑ m : Fin (i.val + 1),
        hermLower (n := n) st i ⟨m.val, by omega⟩ *
          ⟨hermPivots (n := n) st ⟨m.val, by omega⟩, 0⟩ *
          star (hermLower (n := n) st j ⟨m.val, by omega⟩) := by
  let g : ℕ → ℚi := fun k => if hk : k < n then hermLower (n := n) st i ⟨k, hk⟩ *
    ⟨hermPivots (n := n) st ⟨k, hk⟩, 0⟩ * star (hermLower (n := n) st j ⟨k, hk⟩) else 0
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  trans ∑ k ∈ Finset.range n, g k
  · rw [← Fin.sum_univ_eq_sum_range g n]
    simp [g]
  · rw [← Finset.sum_subset (Finset.range_mono i.isLt), ← Fin.sum_univ_eq_sum_range g (i.val + 1)]
    · exact Finset.sum_congr rfl fun m _ => by simp [g, show m.val < n by omega]
    · intro k hk hnot
      simp only [Finset.mem_range] at hk hnot
      simp only [g, hk, ↓reduceDIte, hermLower, Matrix.of_apply, Fin.ext_iff, Fin.lt_def,
        show i.val ≠ k by omega, show ¬ k < i.val by omega, ↓reduceIte, zero_mul]

/-- Proved compiler replacement of `hermPassCheck` by `hermPassCheckImpl`. -/
@[csimp] theorem hermPassCheck_eq_hermPassCheckImpl :
    @hermPassCheck = @hermPassCheckImpl := by
  funext n H
  dsimp only [hermPassCheck, hermPassCheckImpl]
  set st := hermSteps H
  have hpAll : checkPivotsLoop (hermPivotsArr n st.toArray) n (size_hermPivotsArr n st.toArray).ge =
      decide (∀ j : Fin n, 0 ≤ hermPivots (n := n) st j) := by
    rw [Bool.eq_iff_iff, checkPivotsLoop_eq_true, decide_eq_true_eq]
    exact ⟨fun h j => getElem_hermPivotsArr st j ▸ h j.val j.isLt,
      fun h j hj => (getElem_hermPivotsArr st ⟨j, hj⟩).symm ▸ h ⟨j, hj⟩⟩
  rw [hpAll]
  cases decide (∀ j : Fin n, 0 ≤ hermPivots (n := n) st j)
  · rfl
  · simp only [Bool.true_and, ↓reduceIte]
    set M := hermLower (n := n) st * diagonal (fun k => (⟨hermPivots (n := n) st k, 0⟩ : ℚi)) *
      (hermLower (n := n) st)ᴴ
    have hM_herm (i j : Fin n) : M j i = star (M i j) := by
      have hD : (diagonal (fun k : Fin n => (⟨hermPivots (n := n) st k, 0⟩ : ℚi)))ᴴ =
          diagonal (fun k => ⟨hermPivots (n := n) st k, 0⟩) := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1
        funext k
        ext <;> simp
      have hM : Mᴴ = M := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, mul_assoc]
      nth_rw 1 [← hM]
      rw [Matrix.conjTranspose_apply]
    have hs_eq (i j : Fin n) :
        ldlEntry (hermLowerArr n st.toArray) (hermPivotsArr n st.toArray)
          (size_hermLowerArr n st.toArray) (size_hermPivotsArr n st.toArray) i j = M i j := by
      rw [ldlEntry, ldlEntryLoop_eq, show (⟨0, 0⟩ : ℚi) = 0 from rfl, zero_add]
      dsimp only [M]
      rw [hermLower_ldl_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm : m.val < n := by omega
      simp only [getElem_hermLowerArr st i ⟨m.val, hm⟩, getElem_hermLowerArr st j ⟨m.val, hm⟩,
        getElem_hermPivotsArr st ⟨m.val, hm⟩]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, checkUpperLoop_eq_true]
    refine ⟨fun hEq i j _ _ => ⟨by rw [congrFun (congrFun hEq i) j, hs_eq],
      by rw [congrFun (congrFun hEq j) i, hs_eq, hM_herm]⟩, fun hall => ?_⟩
    refine Matrix.ext fun i j => ?_
    by_cases hij : i.val ≤ j.val
    · have h := (hall i j (by omega) hij).1
      rw [hs_eq i j] at h
      exact h
    · have h := (hall j i (by omega) (by omega)).2
      rw [hs_eq j i, ← hM_herm j i] at h
      exact h

private example : hermPassCheckImpl (n := 0) (Matrix.of fun i _ => i.elim0) = true := by
  decide +kernel

private example : hermPassCheck (n := 0) (Matrix.of fun i _ => i.elim0) = true := by
  decide +kernel

private example : hermPassCheckImpl (!![(0 : ℚi)]) = true := by decide +kernel

private example : hermPassCheckImpl (!![(-1 : ℚi)]) = false := by decide +kernel

private example : hermPassCheckImpl (!![(⟨2, 1⟩ : ℚi)]) = false := by decide +kernel

private example : hermPassCheckImpl
    (!![(⟨2, 0⟩ : ℚi), ⟨1, 1⟩; ⟨1, -1⟩, ⟨2, 0⟩]) = true := by decide +kernel

private example : hermPassCheck
    (!![(⟨2, 0⟩ : ℚi), ⟨1, 1⟩; ⟨1, -1⟩, ⟨2, 0⟩]) = true := by decide +kernel

private example : hermPassCheckImpl
    (!![(⟨1, 0⟩ : ℚi), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩]) = true := by decide +kernel

private example : hermPassCheckImpl
    (!![(0 : ℚi), 1; 1, 0]) = false := by decide +kernel

private example : hermPassCheckImpl
    (!![(⟨2, 0⟩ : ℚi), ⟨1, 1⟩; ⟨1, 1⟩, ⟨2, 0⟩]) = false := by decide +kernel

private example : hermPassCheckImpl
    (!![(4 : ℚi), 1, 1; 1, 4, 1; 1, 1, 4]) = true := by decide +kernel

private example : hermPassCheckImpl
    (!![(1 : ℚi), 0, 0; 0, 1, 0; 0, 0, -1]) = false := by decide +kernel

/-- The vector of the list `v` (missing entries are `0`). -/
def gaussVec (v : List ℚi) : Fin n → ℚi := fun i => v.getD i 0

/-- **The witness check**: `Re (vᴴ H v) < 0`, exactly. -/
def hermWitnessCheck (H : Matrix (Fin n) (Fin n) ℚi) (v : List ℚi) : Bool :=
  decide ((star (gaussVec (n := n) v) ⬝ᵥ (H *ᵥ gaussVec v)).re < 0)

/-- **Back substitution** for `Lᴴ x = e_j` with `L` unit lower triangular: the entries
`x_i, …, x_{n-1}` are computed from `i = n - 1` down to `0`, by
`x_i = [i = j] - Σ_{t > i} star (L t i) x_t`. -/
def hermBackSolve (L : Matrix (Fin n) (Fin n) ℚi) (j : ℕ) : List ℚi :=
  (List.finRange n).reverse.foldl (fun xs (i : Fin n) =>
    ((if (i : ℕ) = j then 1 else 0) -
      ((List.finRange n).filter (fun t => i < t)).foldr
        (fun t s => star (L t i) * xs.getD ((t : ℕ) - i - 1) 0 + s) 0) :: xs) []

/-- The verdict of a check at one point. It differs from `Cslib.LinearAlgebra.GainVerdict`
(`proved | violated ω | inconclusive`), whose failures carry a frequency: here a failure carries
a vector over `ℚ(i)`. -/
inductive PointVerdict where
  /-- The property holds. -/
  | pass
  /-- The property fails, with a checked witness vector. -/
  | fail (v : List ℚi)
  /-- Neither was established. -/
  | undecided
  deriving DecidableEq

/-- Whether a verdict is a failure. -/
def PointVerdict.isFail : PointVerdict → Bool
  | .fail _ => true
  | _ => false

/-- **The verdict on `H ⪰ 0`**: `pass` if the factorization check accepts; otherwise, for the
first negative pivot `d j`, `fail v` with `v` the solution of `Lᴴ v = e_j` if the witness check
accepts it; otherwise `undecided`. -/
def hermVerdict (H : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  if hermPassCheck H then .pass else
    match (List.finRange n).find? (fun j => hermPivots (n := n) (hermSteps H) j < 0) with
    | some j =>
      let v := hermBackSolve (hermLower (n := n) (hermSteps H)) j
      if hermWitnessCheck H v then .fail v else .undecided
    | none => .undecided

/-- **Soundness of `pass`**: the image of `H` in `ℂ` is positive semidefinite. -/
theorem posSemidef_of_hermVerdict_eq_pass {H : Matrix (Fin n) (Fin n) ℚi}
    (h : hermVerdict H = .pass) : (H.map toComplex).PosSemidef := by
  have hc : hermPassCheck H = true := by
    unfold hermVerdict at h
    by_contra hc
    rw [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i j _
      cases hw : hermWitnessCheck H (hermBackSolve (hermLower (n := n) (hermSteps H)) j) <;>
        simp [hw] at h
    · cases h
  simp only [hermPassCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hd, he⟩ := hc
  set L := hermLower (n := n) (hermSteps H)
  set d := hermPivots (n := n) (hermSteps H)
  have hmap : H.map toComplex = L.map toComplex *
      diagonal (fun j => ((d j : ℝ) : ℂ)) * (L.map toComplex)ᴴ := by
    rw [he, conjTranspose_map_toComplex, ← AlgHom.mapMatrix_apply, map_mul, map_mul,
      AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
      diagonal_map (map_zero _)]
    simp
  rw [hmap]
  exact (PosSemidef.diagonal fun j => Complex.zero_le_real.2
    (by exact_mod_cast hd j)).mul_mul_conjTranspose_same _

/-- **Soundness of a witness**: if `Re (vᴴ H v) < 0` over `ℚ(i)`, then the same holds for the
images in `ℂ`, so the image of `H` is not positive semidefinite. -/
theorem re_lt_zero_of_hermWitnessCheck {H : Matrix (Fin n) (Fin n) ℚi} {v : List ℚi}
    (h : hermWitnessCheck H v = true) :
    (star (⇑toComplex ∘ gaussVec (n := n) v) ⬝ᵥ
        (H.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))).re < 0 ∧
      ¬ (H.map toComplex).PosSemidef := by
  simp only [hermWitnessCheck, decide_eq_true_eq] at h
  have e : star ((⇑toComplex ∘ gaussVec (n := n) v)) ⬝ᵥ
      (H.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v)) =
        toComplex (star (gaussVec (n := n) v) ⬝ᵥ (H *ᵥ gaussVec v)) := by
    simp only [dotProduct, mulVec, map_sum, map_mul, Function.comp_apply, Pi.star_apply,
      toComplex_star, Matrix.map_apply]
  have hre : (star ((⇑toComplex ∘ gaussVec (n := n) v)) ⬝ᵥ
      (H.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))).re < 0 := by
    rw [e, toComplex_apply]
    simpa using (show (((star (gaussVec (n := n) v) ⬝ᵥ (H *ᵥ gaussVec v)).re : ℚ) : ℝ) < 0 by
      exact_mod_cast h)
  exact ⟨hre, fun hP => absurd (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg _)).1
    (not_le.2 hre)⟩

/-- **A `fail` verdict carries an accepted witness.** -/
theorem hermWitnessCheck_of_hermVerdict_eq_fail {H : Matrix (Fin n) (Fin n) ℚi} {v : List ℚi}
    (h : hermVerdict H = .fail v) : hermWitnessCheck H v = true := by
  unfold hermVerdict at h
  split_ifs at h
  split at h
  · rename_i j _
    cases hw : hermWitnessCheck H (hermBackSolve (hermLower (n := n) (hermSteps H)) j) <;>
      simp only [hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        PointVerdict.fail.injEq] at h
    subst h
    exact hw
  · cases h

end Cslib.LinearAlgebra
