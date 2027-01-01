/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Module.PID

/-!
# Integer Hermite Row Normal Form and Non-Euclidean PID Smith Normal Form

Strictly zero-`Real` and zero-`Complex` unimodular matrix normal forms over `ℤ` and arbitrary
principal ideal domains.

## Main results

- `HasIntHermitePivots`, `IsIntHermiteRowForm`: row-style integer Hermite normal form predicate
  with named pivot-column invariants.
- `isIntHermiteRowForm_eq_iff_rowSpan_eq`: two integer Hermite row-echelon matrices coincide if
  and only if they generate the same `ℤ`-row lattice.
- `hermite_normal_form_int_existsUnique`: C. Hermite's (1851) strictly unique (`∃!`) integer
  row-echelon normal form under left `GL_m(ℤ)` multiplication.
- `smithDiagMatrix`, `IsSmithFactorSeq`, `IsUnimodularEquiv`: rectangular Smith diagonal form,
  invariant-factor divisibility predicate, and two-sided `GL` equivalence.
- `smith_normal_form_pid`: Smith normal form over arbitrary (not necessarily Euclidean) principal
  ideal domains via Noetherian ascending-chain stabilization and `SL_2(R)` Bézout rotations.

## Implementation notes

- Elementary unimodular row/column builders (`swapUnit`, `shearUnit`, `scaleRowUnit`, `bezoutUnit`,
  `blockExtendUnit`, `clear_col0_below`) are kept `private` to keep the public API focused on the
  normal-form predicates and theorems.
- `HasIntHermitePivots` and `IsSmithFactorSeq` are `Prop`-valued structures with named fields so
  proofs and downstream callers avoid nested projection chains.
- `smith_normal_form_pid` avoids any Euclidean norm by choosing a unimodularly equivalent matrix
  with maximal principal ideal `Ideal.span {S 0 0}` via Noetherianity and eliminating off-pivot
  entries with `SL_2(R)` Bézout rotations.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

open scoped Matrix

universe u

/-! ### Elementary unimodular matrix units over arbitrary `[CommRing R]` -/

section SquareUnits

variable {R : Type u} [CommRing R] {m : ℕ}

private def swapMat (i j : Fin m) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c => if r = Equiv.swap i j c then 1 else 0

private theorem swapMat_mul_self (i j : Fin m) :
    swapMat (R := R) i j * swapMat (R := R) i j = 1 := by
  ext r c
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hc
    exact (hc (Finset.mem_univ _)).elim

private def swapUnit (i j : Fin m) : (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨swapMat i j, swapMat i j, swapMat_mul_self i j, swapMat_mul_self i j⟩

private def shearMat (i j : Fin m) (q : R) : Matrix (Fin m) (Fin m) R :=
  1 + q • Matrix.single i j (1 : R)

private theorem shearMat_mul_neg {i j : Fin m} (hij : i ≠ j) (q : R) :
    shearMat i j q * shearMat i j (-q) = 1 := by
  have hsq : Matrix.single i j (1 : R) * Matrix.single i j (1 : R) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : j = k
    · subst hk
      have hne : ¬ (i = j ∧ j = b) := fun h => hij h.left
      simp [hne]
    · simp [hk]
  rw [shearMat, shearMat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, hsq]
  simp

private def shearUnit {i j : Fin m} (hij : i ≠ j) (q : R) : (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨shearMat i j q, shearMat i j (-q), shearMat_mul_neg hij q,
    by simpa only [neg_neg] using shearMat_mul_neg hij (-q)⟩

private def scaleRowUnit (i : Fin m) (u : Rˣ) : (Matrix (Fin m) (Fin m) R)ˣ where
  val := Matrix.diagonal (Function.update (fun _ => (1 : R)) i u.val)
  inv := Matrix.diagonal (Function.update (fun _ => (1 : R)) i u⁻¹.val)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := R) (n := Fin m)]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := R) (n := Fin m)]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]

private def bezoutMat (i j : Fin m) (a b c d : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r s =>
    if r = i then (if s = i then a else if s = j then b else 0)
    else if r = j then (if s = i then c else if s = j then d else 0)
    else if r = s then 1 else 0

private theorem sum_ite_two_mul {i j : Fin m} (hij : i ≠ j) (a b : R) (f : Fin m → R) :
    ∑ k : Fin m, (if k = i then a else if k = j then b else 0) * f k = a * f i + b * f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero, add_zero]
  · simp [hij.symm]
  · intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
    simp [hki, hkj]

private theorem bezoutMat_mul_inv {i j : Fin m} (hij : i ≠ j) (a b c d : R)
    (hdet : a * d - b * c = 1) :
    bezoutMat i j a b c d * bezoutMat i j d (-b) (-c) a = 1 := by
  ext r s
  simp only [Matrix.mul_apply, bezoutMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, sum_ite_two_mul hij a b]
    by_cases hsr : s = r
    · subst hsr
      simp only [↓reduceIte, hij.symm]
      linear_combination hdet
    · by_cases hsj : s = j
      · subst hsj
        simp only [hsr, ↓reduceIte, Ne.symm hsr]
        ring
      · simp [hsr, hsj, Ne.symm hsr, hij.symm]
  · by_cases hrj : r = j
    · subst hrj
      simp only [hri, ↓reduceIte, sum_ite_two_mul hij c d]
      by_cases hsi : s = i
      · subst hsi
        simp only [↓reduceIte, hij.symm]
        ring
      · by_cases hsr : s = r
        · subst hsr
          simp only [hsi, ↓reduceIte]
          linear_combination hdet
        · simp [hsi, hsr, Ne.symm hsr]
    · simp only [hri, hrj, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [hri, hrj]
      · intro k _ hkr
        simp [Ne.symm hkr]
      · intro h
        exact (h (Finset.mem_univ _)).elim

private def bezoutUnit {i j : Fin m} (hij : i ≠ j) (a b c d : R) (hdet : a * d - b * c = 1) :
    (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨bezoutMat i j a b c d, bezoutMat i j d (-b) (-c) a,
    bezoutMat_mul_inv hij a b c d hdet,
    by
      have hdet' : d * a - (-b) * (-c) = 1 := by linear_combination hdet
      simpa only [neg_neg] using bezoutMat_mul_inv hij d (-b) (-c) a hdet'⟩

private def blockExtendMat (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private theorem blockExtendMat_mul (M N : Matrix (Fin m) (Fin m) R) :
    blockExtendMat M * blockExtendMat N = blockExtendMat (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, blockExtendMat, Matrix.of_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp
  · simp
  · simp

private theorem blockExtendMat_one :
    blockExtendMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  simp only [blockExtendMat, Matrix.of_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_inj]

private def blockExtendUnit (U : (Matrix (Fin m) (Fin m) R)ˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ where
  val := blockExtendMat U.val
  inv := blockExtendMat U⁻¹.val
  val_inv := by rw [blockExtendMat_mul, Units.mul_inv, blockExtendMat_one]
  inv_val := by rw [blockExtendMat_mul, Units.inv_mul, blockExtendMat_one]

end SquareUnits

section RectangularUnits

variable {R : Type u} [CommRing R] {m n : ℕ}

private theorem swapUnit_mul_apply (i j : Fin m) (A : Matrix (Fin m) (Fin n) R)
    (r : Fin m) (c : Fin n) :
    ((swapUnit (R := R) i j).val * A) r c = A (Equiv.swap i j r) c := by
  change (swapMat (R := R) i j * A) r c = A (Equiv.swap i j r) c
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Equiv.swap i j r)]
  · simp
  · intro b _ hb
    have hne : r ≠ Equiv.swap i j b := fun h => hb (by rw [h, Equiv.swap_apply_self])
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem mul_swapUnit_apply (i j : Fin n) (A : Matrix (Fin m) (Fin n) R)
    (r : Fin m) (c : Fin n) :
    (A * (swapUnit (R := R) i j).val) r c = A r (Equiv.swap i j c) := by
  change (A * swapMat (R := R) i j) r c = A r (Equiv.swap i j c)
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem shearUnit_mul_apply {i j : Fin m} (hij : i ≠ j) (q : R)
    (A : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n) :
    ((shearUnit hij q).val * A) r c = if r = i then A i c + q * A j c else A r c := by
  change (((1 : Matrix (Fin m) (Fin m) R) + q • Matrix.single i j (1 : R)) * A) r c = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · simp [hri]
    · intro k _
      have hne : ¬ (i = r ∧ j = k) := fun h => hri h.left.symm
      simp [hne]

private theorem scaleRowUnit_mul_apply (i : Fin m) (u : Rˣ) (A : Matrix (Fin m) (Fin n) R)
    (r : Fin m) (c : Fin n) :
    ((scaleRowUnit i u).val * A) r c = if r = i then u.val * A i c else A r c := by
  change (Matrix.diagonal (Function.update (fun _ => (1 : R)) i u.val) * A) r c = _
  simp only [Matrix.diagonal_mul]
  by_cases hri : r = i
  · subst hri
    simp
  · simp [hri]

private theorem bezoutUnit_mul_apply_left {i j : Fin m} (hij : i ≠ j) (a b c d : R)
    (hdet : a * d - b * c = 1) (A : Matrix (Fin m) (Fin n) R) (s : Fin n) :
    ((bezoutUnit hij a b c d hdet).val * A) i s = a * A i s + b * A j s := by
  change (bezoutMat i j a b c d * A) i s = _
  simp only [bezoutMat, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte, sum_ite_two_mul hij a b]

private theorem mul_bezoutUnit_transpose_apply {i j : Fin n} (hij : i ≠ j) (a b c d : R)
    (hdet : a * d - b * c = 1) (A : Matrix (Fin m) (Fin n) R) (r : Fin m) :
    (A * (bezoutUnit hij a c b d (by linear_combination hdet)).val) r i =
      a * A r i + b * A r j := by
  change (A * bezoutMat i j a c b d) r i = _
  simp only [bezoutMat, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
  have hsum :
      (∑ k : Fin n, A r k *
          (if k = i then a else if k = j then b else if k = i then 1 else 0)) =
        ∑ k : Fin n, (if k = i then a else if k = j then b else 0) * A r k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = i
    · simp [h1, mul_comm]
    · by_cases h2 : k = j
      · simp [h2, mul_comm]
      · simp [h1, h2]
  rw [hsum, sum_ite_two_mul hij a b]

private theorem blockExtendUnit_mul_apply (U : (Matrix (Fin m) (Fin m) R)ˣ)
    (A : Matrix (Fin (m + 1)) (Fin n) R) :
    (∀ j : Fin n, ((blockExtendUnit U).val * A) 0 j = A 0 j) ∧
    (∀ (i : Fin m) (j : Fin n),
      ((blockExtendUnit U).val * A) i.succ j =
        (U.val * Matrix.of (fun (a : Fin m) (b : Fin n) => A a.succ b)) i j) := by
  constructor
  · intro j
    change (blockExtendMat U.val * A) 0 j = A 0 j
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j
    change (blockExtendMat U.val * A) i.succ j = _
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem mul_blockExtendUnit_apply (V : (Matrix (Fin n) (Fin n) R)ˣ)
    (A : Matrix (Fin m) (Fin (n + 1)) R) :
    (∀ i : Fin m, (A * (blockExtendUnit V).val) i 0 = A i 0) ∧
    (∀ (i : Fin m) (j : Fin n),
      (A * (blockExtendUnit V).val) i j.succ =
        (Matrix.of (fun (a : Fin m) (b : Fin n) => A a b.succ) * V.val) i j) := by
  constructor
  · intro i
    change (A * blockExtendMat V.val) i 0 = A i 0
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j
    change (A * blockExtendMat V.val) i j.succ = _
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem clear_col0_below (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (hdvd : ∀ i : Fin m, A 0 0 ∣ A i.succ 0) :
    ∃ U : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ,
      (∀ j : Fin (n + 1), (U.val * A) 0 j = A 0 j) ∧
      ∀ i : Fin m, (U.val * A) i.succ 0 = 0 := by
  choose q hq using hdvd
  let mkL (c : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun r s =>
      Fin.cases (Fin.cases 1 (fun _ => 0) s)
        (fun r' => Fin.cases (c r') (fun s' => if r' = s' then 1 else 0) s) r
  have hmul : ∀ c d : Fin m → R, mkL c * mkL d = mkL (c + d) := by
    intro c d
    ext r s
    simp only [Matrix.mul_apply, mkL, Matrix.of_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;> simp
  have hzero : mkL (0 : Fin m → R) = 1 := by
    ext r s
    simp only [mkL, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
    · simp
    · simp [(Fin.succ_ne_zero _).symm]
    · simp [Fin.succ_ne_zero]
    · simp [Fin.succ_inj]
  let U : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ :=
    ⟨mkL (-q), mkL q,
      by rw [hmul, neg_add_cancel, hzero],
      by rw [hmul, add_neg_cancel, hzero]⟩
  refine ⟨U, ?_, ?_⟩
  · intro j
    change (mkL (-q) * A) 0 j = A 0 j
    simp [mkL, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i
    change (mkL (-q) * A) i.succ 0 = 0
    have hmul' : (mkL (-q) * A) i.succ 0 = -q i * A 0 0 + A i.succ 0 := by
      simp [mkL, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hmul', hq i]
    ring

end RectangularUnits

/-! ### Hermite's (1851) integer row-echelon normal form (`∃!`) -/

section HermiteRowForm

/-- Pivot-column certificate for a row-style integer Hermite normal form matrix: the first `r ≤ m`
rows have strictly increasing pivot columns `piv : Fin r → Fin n` with pivots `1 ≤ H i (piv i)`,
zeros strictly to the left of each pivot, reduced entries `0 ≤ H k (piv i) < H i (piv i)` strictly
above each pivot, and zero bottom rows. -/
structure HasIntHermitePivots {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ)
    (r : ℕ) (hr : r ≤ m) (piv : Fin r → Fin n) : Prop where
  /-- The pivot columns are strictly increasing. -/
  strictMono : StrictMono piv
  /-- Each pivot entry is at least `1`. -/
  pivot_pos : ∀ t : Fin r, 1 ≤ H (Fin.castLE hr t) (piv t)
  /-- Entries strictly to the left of each pivot vanish. -/
  left_zero : ∀ (t : Fin r) (j : Fin n), j < piv t → H (Fin.castLE hr t) j = 0
  /-- Entries strictly above each pivot are nonnegative. -/
  above_nonneg : ∀ (t k : Fin r), k < t → 0 ≤ H (Fin.castLE hr k) (piv t)
  /-- Entries strictly above each pivot are strictly smaller than the pivot. -/
  above_lt : ∀ (t k : Fin r), k < t →
    H (Fin.castLE hr k) (piv t) < H (Fin.castLE hr t) (piv t)
  /-- All rows below the `r` pivot rows are identically zero. -/
  bottom_zero : ∀ (i : Fin m), r ≤ i.val → ∀ j : Fin n, H i j = 0

private theorem HasIntHermitePivots.pivot_nonneg {m n r : ℕ} {hr : r ≤ m}
    {H : Matrix (Fin m) (Fin n) ℤ} {piv : Fin r → Fin n}
    (hpiv : HasIntHermitePivots H r hr piv) (t : Fin r) :
    0 ≤ H (Fin.castLE hr t) (piv t) :=
  le_trans zero_le_one (hpiv.pivot_pos t)

private theorem HasIntHermitePivots.pivot_ne_zero {m n r : ℕ} {hr : r ≤ m}
    {H : Matrix (Fin m) (Fin n) ℤ} {piv : Fin r → Fin n}
    (hpiv : HasIntHermitePivots H r hr piv) (t : Fin r) :
    H (Fin.castLE hr t) (piv t) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one (hpiv.pivot_pos t))

/-- Row-style integer Hermite normal form predicate: `H` admits a valid pivot-column certificate
`HasIntHermitePivots H r hr piv`. -/
@[expose] def IsIntHermiteRowForm {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (r : ℕ) (hr : r ≤ m) (piv : Fin r → Fin n), HasIntHermitePivots H r hr piv

variable {m n : ℕ}

private theorem hermite_rowSpan_unit_mul
    (U : (Matrix (Fin m) (Fin m) ℤ)ˣ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Submodule.span ℤ (Set.range (fun i : Fin m => (U.val * A) i)) =
      Submodule.span ℤ (Set.range (fun i : Fin m => A i)) := by
  have hle : ∀ (P : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ),
      Submodule.span ℤ (Set.range (fun i : Fin m => (P * B) i)) ≤
        Submodule.span ℤ (Set.range (fun i : Fin m => B i)) := by
    intro P B
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have heq : (P * B) i = ∑ k : Fin m, P i k • B k := by
      ext j
      simp [Matrix.mul_apply]
    dsimp only
    rw [heq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine le_antisymm (hle U.val A) ?_
  have hback : A = U⁻¹.val * (U.val * A) := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  calc Submodule.span ℤ (Set.range (fun i : Fin m => A i))
      = Submodule.span ℤ (Set.range (fun i : Fin m => (U⁻¹.val * (U.val * A)) i)) := by
        conv_lhs => rw [hback]
    _ ≤ Submodule.span ℤ (Set.range (fun i : Fin m => (U.val * A) i)) :=
        hle U⁻¹.val (U.val * A)

/-- Given a matrix with a nonzero entry in column `0`, a unimodular left transformation places a
positive entry at `(0, 0)` that divides every entry of column `0`. -/
private theorem hermite_col0_pivot_exists {m' : ℕ} (A : Matrix (Fin (m' + 1)) (Fin (n + 1)) ℤ)
    (hnz : ∃ i : Fin (m' + 1), A i 0 ≠ 0) :
    ∃ (U : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ) (k0 : ℕ),
      0 < k0 ∧ (U.val * A) 0 0 = (k0 : ℤ) ∧
      ∀ i : Fin (m' + 1), (k0 : ℤ) ∣ (U.val * A) i 0 := by
  classical
  rcases hnz with ⟨i_nz, hi_nz⟩
  have hex : ∃ k : ℕ, ∃ (U : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ) (i : Fin (m' + 1)),
      (U.val * A) i 0 ≠ 0 ∧ ((U.val * A) i 0).natAbs = k :=
    ⟨(A i_nz 0).natAbs, 1, i_nz, by simpa using hi_nz, by simp⟩
  let k0 : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨U₁, i₁, hU₁nz, hU₁abs⟩
  have hk0_pos : 0 < k0 := by
    have := Int.natAbs_pos.mpr hU₁nz
    omega
  -- Move the minimal-norm nonzero entry to `(0, 0)` and normalize its sign to `+k0`.
  let U₂ := swapUnit (R := ℤ) 0 i₁ * U₁
  have hU₂_0 : (U₂.val * A) 0 0 = (U₁.val * A) i₁ 0 := by
    dsimp only [U₂]
    rw [Units.val_mul, Matrix.mul_assoc, swapUnit_mul_apply, Equiv.swap_apply_left]
  let sgn : ℤˣ := if 0 ≤ (U₂.val * A) 0 0 then 1 else -1
  let U₃ := scaleRowUnit (R := ℤ) 0 sgn * U₂
  let B := U₃.val * A
  have hB00 : B 0 0 = (k0 : ℤ) := by
    have habs : (U₂.val * A) 0 0 ≠ 0 ∧ ((U₂.val * A) 0 0).natAbs = k0 := by
      rw [hU₂_0]
      exact ⟨hU₁nz, hU₁abs⟩
    have hval : B 0 0 = sgn.val * (U₂.val * A) 0 0 := by
      simp [B, U₃, Matrix.mul_assoc, scaleRowUnit_mul_apply]
    rw [hval]
    by_cases hnn : 0 ≤ (U₂.val * A) 0 0
    · simp only [sgn, hnn, ↓reduceIte, Units.val_one, one_mul]
      omega
    · simp only [sgn, hnn, ↓reduceIte, Units.val_neg, Units.val_one, neg_one_mul]
      omega
  -- By minimality of `k0`, every entry in column `0` is divisible by `k0`.
  refine ⟨U₃, k0, hk0_pos, hB00, ?_⟩
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    change (k0 : ℤ) ∣ B 0 0
    rw [hB00]
  · by_contra hndvd
    let q : ℤ := B i 0 / (k0 : ℤ)
    let U_sh := shearUnit (R := ℤ) hi0 (-q) * U₃
    have hrem : (U_sh.val * A) i 0 = B i 0 % (k0 : ℤ) := by
      simp only [U_sh, Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply, ↓reduceIte]
      change B i 0 + (-q) * B 0 0 = B i 0 % (k0 : ℤ)
      rw [hB00]
      have hdiv := Int.mul_ediv_add_emod (B i 0) (k0 : ℤ)
      dsimp only [q]
      linear_combination -hdiv
    have hrem_ne : (U_sh.val * A) i 0 ≠ 0 := by
      rw [hrem]
      intro hz
      exact hndvd (Int.dvd_of_emod_eq_zero hz)
    have hrem_lt : ((U_sh.val * A) i 0).natAbs < k0 := by
      rw [hrem]
      have h1 := Int.emod_nonneg (B i 0) (by omega : (k0 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (B i 0) (by omega : (0 : ℤ) < (k0 : ℤ))
      omega
    exact Nat.find_min hex hrem_lt ⟨U_sh, i, hrem_ne, rfl⟩

/-- Reduces row `0` modulo each pivot of the lower-right Hermite submatrix `H'` while leaving
entry `(0, 0)` and all rows below row `0` unchanged. -/
private theorem hermite_reduce_row0_above_pivots {m' r' : ℕ} {hr' : r' ≤ m'}
    {D : Matrix (Fin (m' + 1)) (Fin (n + 1)) ℤ} {H' : Matrix (Fin m') (Fin n) ℤ}
    {piv' : Fin r' → Fin n} (hpiv' : HasIntHermitePivots H' r' hr' piv')
    (hDcol0 : ∀ i : Fin m', D i.succ 0 = 0)
    (hDsub : ∀ (i : Fin m') (j : Fin n), D i.succ j.succ = H' i j) :
    ∃ U₅ : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ,
      (U₅.val * D) 0 0 = D 0 0 ∧
      (∀ (i : Fin m') (j : Fin (n + 1)), (U₅.val * D) i.succ j = D i.succ j) ∧
      ∀ t : Fin r', 0 ≤ (U₅.val * D) 0 (piv' t).succ ∧
        (U₅.val * D) 0 (piv' t).succ < H' (Fin.castLE hr' t) (piv' t) := by
  suffices hstep : ∀ s : ℕ, s ≤ r' →
      ∃ U : (Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ)ˣ,
        (U.val * D) 0 0 = D 0 0 ∧
        (∀ (i : Fin m') (j : Fin (n + 1)), (U.val * D) i.succ j = D i.succ j) ∧
        ∀ t : Fin r', t.val < s →
          0 ≤ (U.val * D) 0 (piv' t).succ ∧
          (U.val * D) 0 (piv' t).succ < H' (Fin.castLE hr' t) (piv' t) by
    rcases hstep r' (le_refl r') with ⟨U, h00, hbot, hprev⟩
    exact ⟨U, h00, hbot, fun t => hprev t t.isLt⟩
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨1, by simp, fun _ _ => by simp, fun _ h => by omega⟩
  | succ s ih_s =>
    intro hs
    rcases ih_s (Nat.le_of_succ_le hs) with ⟨U, h00, hbot, hprev⟩
    let t₀ : Fin r' := ⟨s, hs⟩
    let rowIdx : Fin m' := Fin.castLE hr' t₀
    have hne : (0 : Fin (m' + 1)) ≠ rowIdx.succ := (Fin.succ_ne_zero rowIdx).symm
    let pivVal : ℤ := H' rowIdx (piv' t₀)
    have hpiv_pos : 1 ≤ pivVal := hpiv'.pivot_pos t₀
    let q : ℤ := (U.val * D) 0 (piv' t₀).succ / pivVal
    let U' := shearUnit (R := ℤ) hne (-q) * U
    refine ⟨U', ?_, ?_, ?_⟩
    · simp only [U', Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply, ↓reduceIte]
      rw [h00, hbot rowIdx 0, hDcol0 rowIdx, mul_zero, add_zero]
    · intro i j
      simp only [U', Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply,
        Fin.succ_ne_zero, ↓reduceIte]
      exact hbot i j
    · intro t ht
      simp only [U', Units.val_mul, Matrix.mul_assoc, shearUnit_mul_apply, ↓reduceIte]
      rw [hbot rowIdx (piv' t).succ, hDsub rowIdx (piv' t)]
      by_cases hts : t.val < s
      · have hlt_piv : piv' t < piv' t₀ := hpiv'.strictMono (Fin.mk_lt_mk.mpr hts)
        have hz : H' rowIdx (piv' t) = 0 := hpiv'.left_zero t₀ (piv' t) hlt_piv
        rw [hz, mul_zero, add_zero]
        exact hprev t hts
      · have ht_eq : t = t₀ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.not_lt.mp hts))
        rw [ht_eq]
        have heq : (U.val * D) 0 (piv' t₀).succ + (-q) * H' rowIdx (piv' t₀) =
            (U.val * D) 0 (piv' t₀).succ % pivVal := by
          have hdiv := Int.mul_ediv_add_emod ((U.val * D) 0 (piv' t₀).succ) pivVal
          change (U.val * D) 0 (piv' t₀).succ + (-q) * pivVal = _
          dsimp only [q]
          linear_combination -hdiv
        rw [heq]
        exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

private theorem hermite_int_exists (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (H : Matrix (Fin m) (Fin n) ℤ),
      IsIntHermiteRowForm H ∧ ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, U.val * A = H := by
  induction n generalizing m with
  | zero =>
    refine ⟨A, ⟨0, Nat.zero_le m, Fin.elim0, ?_⟩, 1, Matrix.one_mul A⟩
    exact ⟨fun a => Fin.elim0 a, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ _ j => Fin.elim0 j⟩
  | succ n ih =>
    by_cases hcol0 : ∀ i : Fin m, A i 0 = 0
    · -- Column `0` is identically zero: reduce the remaining `n` columns recursively.
      let A' : Matrix (Fin m) (Fin n) ℤ := fun i j => A i j.succ
      rcases ih A' with ⟨H', ⟨r, hr, piv', hpiv'⟩, U, hUA'⟩
      have hcol0' : ∀ i : Fin m, (U.val * A) i 0 = 0 := fun i => by
        simp [Matrix.mul_apply, hcol0]
      have htail : ∀ (i : Fin m) (j : Fin n), (U.val * A) i j.succ = H' i j := fun i j => by
        have h := congrFun (congrFun hUA' i) j
        rw [Matrix.mul_apply] at h ⊢
        exact h
      refine ⟨U.val * A, ⟨r, hr, fun t => (piv' t).succ, ?_⟩, U, rfl⟩
      refine ⟨fun a b hab => Fin.succ_lt_succ_iff.mpr (hpiv'.strictMono hab), ?_, ?_, ?_, ?_, ?_⟩
      · intro t
        rw [htail]
        exact hpiv'.pivot_pos t
      · intro t j hj
        induction j using Fin.cases with
        | zero => exact hcol0' _
        | succ j' =>
          rw [htail]
          exact hpiv'.left_zero t j' (Fin.succ_lt_succ_iff.mp hj)
      · intro t k hk
        rw [htail]
        exact hpiv'.above_nonneg t k hk
      · intro t k hk
        rw [htail, htail]
        exact hpiv'.above_lt t k hk
      · intro i hi j
        induction j using Fin.cases with
        | zero => exact hcol0' i
        | succ j' =>
          rw [htail]
          exact hpiv'.bottom_zero i hi j'
    · -- Column `0` has a nonzero entry: pivot `(0, 0)`, clear below, recurse, then reduce row `0`.
      push Not at hcol0
      cases m with
      | zero =>
        rcases hcol0 with ⟨i_nz, _⟩
        exact Fin.elim0 i_nz
      | succ m' =>
        rcases hermite_col0_pivot_exists A hcol0 with ⟨U₃, k0, hk0_pos, hB00, hB_dvd⟩
        let B := U₃.val * A
        rcases clear_col0_below B (fun i => by
            dsimp only [B]
            rw [hB00]
            exact hB_dvd i.succ) with
          ⟨U₄, hC_row0, hCcol0⟩
        let C := U₄.val * B
        have hC00 : C 0 0 = (k0 : ℤ) := (hC_row0 0).trans hB00
        let Csub : Matrix (Fin m') (Fin n) ℤ := fun i j => C i.succ j.succ
        rcases ih Csub with ⟨H', ⟨r', hr', piv', hpiv'⟩, Usub, hUsub⟩
        let D := (blockExtendUnit Usub).val * C
        have hD00 : D 0 0 = (k0 : ℤ) := by
          dsimp only [D]
          rw [(blockExtendUnit_mul_apply Usub C).left 0]
          exact hC00
        have hDcol0 : ∀ i : Fin m', D i.succ 0 = 0 := fun i => by
          dsimp only [D]
          rw [(blockExtendUnit_mul_apply Usub C).right i 0, Matrix.mul_apply]
          have hcz : ∀ k : Fin m', C k.succ 0 = 0 := fun k => hCcol0 k
          simp [hcz]
        have hDsub : ∀ (i : Fin m') (j : Fin n), D i.succ j.succ = H' i j := fun i j => by
          dsimp only [D]
          rw [(blockExtendUnit_mul_apply Usub C).right i j.succ]
          exact congrFun (congrFun hUsub i) j
        rcases hermite_reduce_row0_above_pivots hpiv' hDcol0 hDsub with
          ⟨U₅, hH00', hHbot, hHred⟩
        have hH00 : (U₅.val * D) 0 0 = (k0 : ℤ) := hH00'.trans hD00
        let H := U₅.val * D
        let Ufinal := U₅ * blockExtendUnit Usub * U₄ * U₃
        have hUfinal : Ufinal.val * A = H := by
          simp only [Ufinal, H, D, C, B, Units.val_mul, Matrix.mul_assoc]
        let piv : Fin (r' + 1) → Fin (n + 1) := Fin.cases 0 (fun t => (piv' t).succ)
        have hmono : StrictMono piv := by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact (lt_irrefl _ hab).elim
            | succ b' => exact Fin.succ_pos (piv' b')
          | succ a' =>
            induction b using Fin.cases with
            | zero => exact (Nat.not_lt_zero _ hab).elim
            | succ b' =>
              exact Fin.succ_lt_succ_iff.mpr (hpiv'.strictMono (Fin.succ_lt_succ_iff.mp hab))
        -- Verify the 6 fields of `HasIntHermitePivots` on the assembled matrix `H`.
        refine ⟨H, ⟨r' + 1, Nat.succ_le_succ hr', piv, ?_⟩, Ufinal, hUfinal⟩
        refine ⟨hmono, ?_, ?_, ?_, ?_, ?_⟩
        · intro t
          induction t using Fin.cases with
          | zero =>
            change 1 ≤ (U₅.val * D) 0 0
            rw [hH00]
            omega
          | succ t' =>
            change 1 ≤ (U₅.val * D) (Fin.castLE hr' t').succ (piv' t').succ
            rw [hHbot, hDsub]
            exact hpiv'.pivot_pos t'
        · intro t j hj
          induction t using Fin.cases with
          | zero => exact (Nat.not_lt_zero j.val hj).elim
          | succ t' =>
            induction j using Fin.cases with
            | zero =>
              change (U₅.val * D) (Fin.castLE hr' t').succ 0 = 0
              rw [hHbot, hDcol0]
            | succ j' =>
              change (U₅.val * D) (Fin.castLE hr' t').succ j'.succ = 0
              rw [hHbot, hDsub]
              exact hpiv'.left_zero t' j' (Fin.succ_lt_succ_iff.mp hj)
        · intro t k hk
          induction t using Fin.cases with
          | zero => exact (Nat.not_lt_zero k.val hk).elim
          | succ t' =>
            induction k using Fin.cases with
            | zero =>
              change 0 ≤ (U₅.val * D) 0 (piv' t').succ
              exact (hHred t').left
            | succ k' =>
              change 0 ≤ (U₅.val * D) (Fin.castLE hr' k').succ (piv' t').succ
              rw [hHbot, hDsub]
              exact hpiv'.above_nonneg t' k' (Fin.succ_lt_succ_iff.mp hk)
        · intro t k hk
          induction t using Fin.cases with
          | zero => exact (Nat.not_lt_zero k.val hk).elim
          | succ t' =>
            induction k using Fin.cases with
            | zero =>
              change (U₅.val * D) 0 (piv' t').succ <
                (U₅.val * D) (Fin.castLE hr' t').succ (piv' t').succ
              rw [hHbot, hDsub]
              exact (hHred t').right
            | succ k' =>
              change (U₅.val * D) (Fin.castLE hr' k').succ (piv' t').succ <
                (U₅.val * D) (Fin.castLE hr' t').succ (piv' t').succ
              rw [hHbot, hDsub, hHbot, hDsub]
              exact hpiv'.above_lt t' k' (Fin.succ_lt_succ_iff.mp hk)
        · intro i hi j
          induction i using Fin.cases with
          | zero =>
            simp only [Fin.val_zero] at hi
            omega
          | succ i' =>
            dsimp only [H]
            rw [hHbot]
            induction j using Fin.cases with
            | zero => exact hDcol0 i'
            | succ j' =>
              rw [hDsub]
              exact hpiv'.bottom_zero i' (Nat.le_of_succ_le_succ hi) j'

private theorem hermite_rowSpan_mem_iff {H : Matrix (Fin m) (Fin n) ℤ}
    {r : ℕ} {hr : r ≤ m}
    (hzero : ∀ (i : Fin m), r ≤ i.val → ∀ j : Fin n, H i j = 0)
    (v : Fin n → ℤ) :
    v ∈ Submodule.span ℤ (Set.range (fun i : Fin m => H i)) ↔
      ∃ α : Fin r → ℤ, v = ∑ t : Fin r, α t • H (Fin.castLE hr t) := by
  constructor
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨fun t => c (Fin.castLE hr t), ?_⟩
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h =>
        Fin.ext (by simpa only [Fin.ext_iff, Fin.val_castLE] using h))]
    · intro i _ hi
      have hge : r ≤ i.val := by
        by_contra hlt
        exact hi (Finset.mem_image.mpr
          ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hzero i hge j, mul_zero]
  · rintro ⟨α, rfl⟩
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hr t, rfl⟩)

/-- Intrinsic row-span characterization of the pivot columns of an integer Hermite matrix:
column `j` is a pivot column iff the row span contains a vector whose first nonzero entry is at
column `j`. -/
private theorem hermite_mem_range_piv_iff {H : Matrix (Fin m) (Fin n) ℤ}
    {r : ℕ} {hr : r ≤ m} {piv : Fin r → Fin n}
    (hpiv : HasIntHermitePivots H r hr piv) (j : Fin n) :
    j ∈ Set.range piv ↔
      ∃ v ∈ Submodule.span ℤ (Set.range (fun i : Fin m => H i)),
        (∀ c : Fin n, c < j → v c = 0) ∧ v j ≠ 0 := by
  classical
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨H (Fin.castLE hr t), Submodule.subset_span ⟨Fin.castLE hr t, rfl⟩,
      hpiv.left_zero t, ?_⟩
    have := hpiv.pivot_pos t
    omega
  · rintro ⟨v, hv, hltz, hvj⟩
    rcases (hermite_rowSpan_mem_iff hpiv.bottom_zero v).mp hv with ⟨α, hv_eq⟩
    rw [hv_eq] at hltz hvj
    have hex_nz : ∃ t : Fin r, α t ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hvj
      simp [hall]
    have hfind : ∃ k : ℕ, ∃ hk : k < r, α ⟨k, hk⟩ ≠ 0 := by
      rcases hex_nz with ⟨t, ht⟩
      exact ⟨t.val, t.isLt, ht⟩
    let k0 : ℕ := Nat.find hfind
    rcases Nat.find_spec hfind with ⟨hk0, hα0⟩
    let t0 : Fin r := ⟨k0, hk0⟩
    have hα_lt : ∀ t : Fin r, t < t0 → α t = 0 := by
      intro t ht
      by_contra hnz
      exact Nat.find_min hfind ht ⟨t.isLt, hnz⟩
    have heval_t0 : (∑ t : Fin r, α t • H (Fin.castLE hr t)) (piv t0) =
        α t0 * H (Fin.castLE hr t0) (piv t0) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t0]
      · intro t _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hα_lt t hlt, zero_mul]
        · rw [hpiv.left_zero t (piv t0) (hpiv.strictMono hgt), mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    have hne_t0 : (∑ t : Fin r, α t • H (Fin.castLE hr t)) (piv t0) ≠ 0 := by
      rw [heval_t0]
      exact mul_ne_zero hα0 (hpiv.pivot_ne_zero t0)
    have hj_le : j ≤ piv t0 := by
      by_contra hgt
      exact hne_t0 (hltz (piv t0) (lt_of_not_ge hgt))
    have hpt0_le : piv t0 ≤ j := by
      by_contra hgt
      have hlt : j < piv t0 := lt_of_not_ge hgt
      apply hvj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t < t0
      · rw [hα_lt t ht, zero_mul]
      · have hle : t0 ≤ t := le_of_not_gt ht
        rw [hpiv.left_zero t j (lt_of_lt_of_le hlt (hpiv.strictMono.monotone hle)), mul_zero]
    exact ⟨t0, le_antisymm hpt0_le hj_le⟩

/-- Two strictly monotone maps from `Fin r₁` and `Fin r₂` into `Fin n` with the same range have
equal domain size and coincide pointwise. -/
private theorem strictMono_fin_eq_of_range_eq {r₁ r₂ : ℕ}
    {piv₁ : Fin r₁ → Fin n} {piv₂ : Fin r₂ → Fin n}
    (hmono₁ : StrictMono piv₁) (hmono₂ : StrictMono piv₂)
    (hrange : Set.range piv₁ = Set.range piv₂) :
    ∃ hr : r₁ = r₂, ∀ t : Fin r₁, piv₁ t = piv₂ (t.cast hr) := by
  have hr_eq : r₁ = r₂ := by
    have hc1 : (Finset.univ.image piv₁).card = r₁ := by
      rw [Finset.card_image_of_injective _ hmono₁.injective, Finset.card_fin]
    have hc2 : (Finset.univ.image piv₂).card = r₂ := by
      rw [Finset.card_image_of_injective _ hmono₂.injective, Finset.card_fin]
    have himg : Finset.univ.image piv₁ = Finset.univ.image piv₂ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hrange j
    rw [himg] at hc1
    omega
  subst hr_eq
  refine ⟨rfl, fun t => ?_⟩
  have hfin : ∀ k : ℕ, (hk : k < r₁) → piv₁ ⟨k, hk⟩ = piv₂ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1mem : piv₁ ⟨k, hk⟩ ∈ Set.range piv₂ := by
        rw [← hrange]
        exact ⟨⟨k, hk⟩, rfl⟩
      rcases h1mem with ⟨s₂, hs₂⟩
      have h2mem : piv₂ ⟨k, hk⟩ ∈ Set.range piv₁ := by
        rw [hrange]
        exact ⟨⟨k, hk⟩, rfl⟩
      rcases h2mem with ⟨s₁, hs₁⟩
      have hs₂_ge : k ≤ s₂.val := by
        by_contra hlt
        have hlt' : s₂.val < k := Nat.lt_of_not_ge hlt
        have heq := ih s₂.val hlt' s₂.isLt
        have : piv₁ ⟨s₂.val, s₂.isLt⟩ = piv₁ ⟨k, hk⟩ := by rw [heq, hs₂]
        exact ne_of_lt hlt' (congrArg Fin.val (hmono₁.injective this))
      have hs₁_ge : k ≤ s₁.val := by
        by_contra hlt
        have hlt' : s₁.val < k := Nat.lt_of_not_ge hlt
        have heq := ih s₁.val hlt' s₁.isLt
        have : piv₂ ⟨s₁.val, s₁.isLt⟩ = piv₂ ⟨k, hk⟩ := by rw [← heq, hs₁]
        exact ne_of_lt hlt' (congrArg Fin.val (hmono₂.injective this))
      have hle1 : piv₂ ⟨k, hk⟩ ≤ piv₁ ⟨k, hk⟩ := by
        rw [← hs₂]
        exact hmono₂.monotone (Fin.mk_le_mk.mpr hs₂_ge)
      have hle2 : piv₁ ⟨k, hk⟩ ≤ piv₂ ⟨k, hk⟩ := by
        rw [← hs₁]
        exact hmono₁.monotone (Fin.mk_le_mk.mpr hs₁_ge)
      exact le_antisymm hle2 hle1
  exact hfin t.val t.isLt

/-- Any vector in the `ℤ`-row span of a Hermite matrix that vanishes strictly to the left of
`piv t` is a `ℤ`-linear combination of rows `s ≥ t`. -/
private theorem hermite_tail_combination {H : Matrix (Fin m) (Fin n) ℤ}
    {r : ℕ} {hr : r ≤ m} {piv : Fin r → Fin n}
    (hpiv : HasIntHermitePivots H r hr piv)
    (t : Fin r) {v : Fin n → ℤ}
    (hv : v ∈ Submodule.span ℤ (Set.range (fun i : Fin m => H i)))
    (hlt : ∀ c : Fin n, c < piv t → v c = 0) :
    ∃ β : Fin r → ℤ, (∀ s : Fin r, s < t → β s = 0) ∧
      v = ∑ s : Fin r, β s • H (Fin.castLE hr s) := by
  rcases (hermite_rowSpan_mem_iff hpiv.bottom_zero v).mp hv with ⟨β, hv_eq⟩
  rw [hv_eq] at hlt
  refine ⟨β, ?_, hv_eq⟩
  intro s hs
  have hzero_lt : ∀ k : ℕ, (hk : k < r) → k < t.val → β ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hkt
      have heval : (∑ u : Fin r, β u • H (Fin.castLE hr u)) (piv ⟨k, hk⟩) = 0 :=
        hlt (piv ⟨k, hk⟩) (hpiv.strictMono (Fin.mk_lt_mk.mpr hkt))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [Finset.sum_eq_single ⟨k, hk⟩] at heval
      · exact (mul_eq_zero.mp heval).resolve_right (hpiv.pivot_ne_zero ⟨k, hk⟩)
      · intro u _ hne
        rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
        · rw [ih u.val hlt_u u.isLt (lt_trans hlt_u hkt), zero_mul]
        · rw [hpiv.left_zero u (piv ⟨k, hk⟩) (hpiv.strictMono hgt_u), mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
  exact hzero_lt s.val s.isLt hs

/-- Equal `ℤ`-row spans force one Hermite matrix's pivot entry to divide the other's at every
shared pivot column. -/
private theorem hermite_pivot_dvd_of_rowSpan_eq {Ha Hb : Matrix (Fin m) (Fin n) ℤ}
    {r : ℕ} {hra hrb : r ≤ m} {piv : Fin r → Fin n}
    (hpa : HasIntHermitePivots Ha r hra piv) (hpb : HasIntHermitePivots Hb r hrb piv)
    (hspan : Submodule.span ℤ (Set.range (fun i : Fin m => Ha i)) =
      Submodule.span ℤ (Set.range (fun i : Fin m => Hb i)))
    (t : Fin r) :
    Hb (Fin.castLE hrb t) (piv t) ∣ Ha (Fin.castLE hra t) (piv t) := by
  have hainb : Ha (Fin.castLE hra t) ∈ Submodule.span ℤ (Set.range (fun i : Fin m => Hb i)) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨Fin.castLE hra t, rfl⟩
  rcases hermite_tail_combination hpb t hainb (hpa.left_zero t) with ⟨β, hβlt, hβeq⟩
  refine ⟨β t, ?_⟩
  have hev := congrFun hβeq (piv t)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
  rw [Finset.sum_eq_single t] at hev
  · rw [mul_comm]
    exact hev
  · intro u _ hne
    rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
    · rw [hβlt u hlt_u, zero_mul]
    · rw [hpb.left_zero u (piv t) (hpb.strictMono hgt_u), mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem hermite_int_unique_of_rowSpan (H₁ H₂ : Matrix (Fin m) (Fin n) ℤ)
    (h₁ : IsIntHermiteRowForm H₁) (h₂ : IsIntHermiteRowForm H₂)
    (hspan : Submodule.span ℤ (Set.range (fun i : Fin m => H₁ i)) =
      Submodule.span ℤ (Set.range (fun i : Fin m => H₂ i))) : H₁ = H₂ := by
  rcases h₁ with ⟨r₁, hr₁, piv₁, hp₁⟩
  rcases h₂ with ⟨r₂, hr₂, piv₂, hp₂⟩
  -- Step 1: Equal row spans determine the same rank `r₁ = r₂` and pivot columns `piv₁ = piv₂`.
  have hrange : Set.range piv₁ = Set.range piv₂ := by
    ext j
    rw [hermite_mem_range_piv_iff hp₁, hermite_mem_range_piv_iff hp₂, hspan]
  rcases strictMono_fin_eq_of_range_eq hp₁.strictMono hp₂.strictMono hrange with ⟨hr_eq, hpiv_pt⟩
  subst hr_eq
  have hpiv_eq : piv₁ = piv₂ := funext hpiv_pt
  subst hpiv_eq
  -- Step 2: Positive mutual divisibility forces equal pivot diagonal entries.
  have hpiv_val_eq : ∀ t : Fin r₁, H₁ (Fin.castLE hr₁ t) (piv₁ t) =
      H₂ (Fin.castLE hr₂ t) (piv₁ t) := fun t =>
    Int.dvd_antisymm
      (hp₁.pivot_nonneg t)
      (hp₂.pivot_nonneg t)
      (hermite_pivot_dvd_of_rowSpan_eq hp₂ hp₁ hspan.symm t)
      (hermite_pivot_dvd_of_rowSpan_eq hp₁ hp₂ hspan t)
  -- Step 3: Upward-reduction bounds force every row difference `H₁ t - H₂ t` to vanish.
  ext i j
  by_cases hi : i.val < r₁
  · let t : Fin r₁ := ⟨i.val, hi⟩
    have hdiff_mem : H₁ (Fin.castLE hr₁ t) - H₂ (Fin.castLE hr₂ t) ∈
        Submodule.span ℤ (Set.range (fun k : Fin m => H₂ k)) :=
      Submodule.sub_mem _
        (hspan ▸ Submodule.subset_span ⟨Fin.castLE hr₁ t, rfl⟩)
        (Submodule.subset_span ⟨Fin.castLE hr₂ t, rfl⟩)
    have hdiff_lt : ∀ c : Fin n, c < piv₁ t →
        (H₁ (Fin.castLE hr₁ t) - H₂ (Fin.castLE hr₂ t)) c = 0 := fun c hc => by
      simp [hp₁.left_zero t c hc, hp₂.left_zero t c hc]
    rcases hermite_tail_combination hp₂ t hdiff_mem hdiff_lt with ⟨β, hβlt, hβeq⟩
    have hβ_zero : ∀ s : Fin r₁, β s = 0 := by
      intro s
      have hall : ∀ k : ℕ, (hk : k < r₁) → β ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          let u : Fin r₁ := ⟨k, hk⟩
          by_cases hut : u < t
          · exact hβlt u hut
          · have hev := congrFun hβeq (piv₁ u)
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
            rw [Finset.sum_eq_single u] at hev
            · by_cases hequ : u = t
              · have hβeq_ut : β ⟨k, hk⟩ = β t := congrArg β hequ
                rw [hequ, hpiv_val_eq t, sub_self] at hev
                rw [hβeq_ut]
                exact (mul_eq_zero.mp hev.symm).resolve_right (hp₂.pivot_ne_zero t)
              · have htu : t < u := lt_of_le_of_ne (le_of_not_gt hut) (Ne.symm hequ)
                have hnn₁ := hp₁.above_nonneg u t htu
                have hlt₁ := hp₁.above_lt u t htu
                have hnn₂ := hp₂.above_nonneg u t htu
                have hlt₂ := hp₂.above_lt u t htu
                rw [hpiv_val_eq u] at hlt₁
                have hpos : 1 ≤ H₂ (Fin.castLE hr₂ u) (piv₁ u) := hp₂.pivot_pos u
                have hlt : |β u| * H₂ (Fin.castLE hr₂ u) (piv₁ u) <
                    1 * H₂ (Fin.castLE hr₂ u) (piv₁ u) := by
                  rw [one_mul]
                  conv_lhs =>
                    rw [← abs_of_nonneg (by omega : 0 ≤ H₂ (Fin.castLE hr₂ u) (piv₁ u)),
                      ← abs_mul, ← hev]
                  rw [abs_lt]
                  omega
                have h1 := abs_lt.mp (lt_of_mul_lt_mul_right hlt (by omega))
                exact show β u = 0 by omega
            · intro w _ hne
              rcases lt_or_gt_of_ne hne with hlt_w | hgt_w
              · rw [ih w.val hlt_w w.isLt, zero_mul]
              · rw [hp₂.left_zero w (piv₁ u) (hp₂.strictMono hgt_w), mul_zero]
            · intro h
              exact (h (Finset.mem_univ _)).elim
      exact hall s.val s.isLt
    have hrowEq : H₁ (Fin.castLE hr₁ t) = H₂ (Fin.castLE hr₂ t) :=
      sub_eq_zero.mp (hβeq.trans (Finset.sum_eq_zero fun s _ => by rw [hβ_zero s, zero_smul]))
    have hi_eq : i = Fin.castLE hr₁ t := Fin.ext rfl
    rw [hi_eq]
    exact congrFun hrowEq j
  · have hge : r₁ ≤ i.val := Nat.le_of_not_lt hi
    rw [hp₁.bottom_zero i hge j, hp₂.bottom_zero i hge j]

/-- Two integer Hermite row-echelon matrices are equal if and only if they generate the same
`ℤ`-row lattice. -/
theorem isIntHermiteRowForm_eq_iff_rowSpan_eq {H₁ H₂ : Matrix (Fin m) (Fin n) ℤ}
    (h₁ : IsIntHermiteRowForm H₁) (h₂ : IsIntHermiteRowForm H₂) :
    H₁ = H₂ ↔
      Submodule.span ℤ (Set.range (fun i : Fin m => H₁ i)) =
        Submodule.span ℤ (Set.range (fun i : Fin m => H₂ i)) :=
  ⟨fun h => h ▸ rfl, hermite_int_unique_of_rowSpan H₁ H₂ h₁ h₂⟩

/-- C. Hermite's (1851) strictly unique integer row-echelon normal form (`∃!`). -/
theorem hermite_normal_form_int_existsUnique (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃! H : Matrix (Fin m) (Fin n) ℤ,
      IsIntHermiteRowForm H ∧ ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, U.val * A = H := by
  rcases hermite_int_exists A with ⟨H, hH, U, hUA⟩
  refine ⟨H, ⟨hH, U, hUA⟩, ?_⟩
  rintro H' ⟨hH', U', hU'A⟩
  refine (isIntHermiteRowForm_eq_iff_rowSpan_eq hH' hH).mpr ?_
  rw [← hU'A, ← hUA, hermite_rowSpan_unit_mul, hermite_rowSpan_unit_mul]

end HermiteRowForm

/-! ### Non-Euclidean PID Smith Normal Form (`smith_normal_form_pid`) -/

section SmithNormalForm

/-- Rectangular Smith diagonal matrix of shape `m × n`, rank `r`, and diagonal `d : Fin r → R`. -/
@[expose] def smithDiagMatrix {R : Type u} [Zero R] (m n r : ℕ) (d : Fin r → R) :
    Matrix (Fin m) (Fin n) R :=
  fun i j => if h : i.val = j.val ∧ i.val < r then d ⟨i.val, h.right⟩ else 0

/-- Valid Smith invariant-factor sequence (`r ≤ min m n`, nonzero, `d_0 ∣ ⋯ ∣ d_{r-1}`). -/
structure IsSmithFactorSeq {R : Type u} [CommRing R] (m n r : ℕ) (d : Fin r → R) : Prop where
  /-- The rank does not exceed either matrix dimension. -/
  rank_le : r ≤ min m n
  /-- Every diagonal Smith factor is nonzero. -/
  ne_zero : ∀ i : Fin r, d i ≠ 0
  /-- Each Smith factor divides all subsequent factors. -/
  dvd_of_le : ∀ (i j : Fin r), i ≤ j → d i ∣ d j

/-- Unimodular two-sided `GL` equivalence over `R`. -/
@[expose] def IsUnimodularEquiv {R : Type u} [CommRing R] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (U : (Matrix (Fin m) (Fin m) R)ˣ) (V : (Matrix (Fin n) (Fin n) R)ˣ),
    U.val * A * V.val = B

variable {R : Type u} [CommRing R]

private theorem isUnimodularEquiv_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    IsUnimodularEquiv A A :=
  ⟨1, 1, by simp⟩

private theorem isUnimodularEquiv_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) R}
    (h₁ : IsUnimodularEquiv A B) (h₂ : IsUnimodularEquiv B C) :
    IsUnimodularEquiv A C := by
  rcases h₁ with ⟨U₁, V₁, h₁⟩
  rcases h₂ with ⟨U₂, V₂, h₂⟩
  refine ⟨U₂ * U₁, V₁ * V₂, ?_⟩
  simp only [Units.val_mul]
  calc U₂.val * U₁.val * A * (V₁.val * V₂.val)
      = U₂.val * (U₁.val * A * V₁.val) * V₂.val := by simp only [Matrix.mul_assoc]
    _ = U₂.val * B * V₂.val := by rw [h₁]
    _ = C := h₂

section PID

variable [IsDomain R] [IsPrincipalIdealRing R]

private theorem pid_bezout_pair {a b : R} (ha : a ≠ 0) :
    ∃ (g u v a' b' : R), g ≠ 0 ∧ u * a + v * b = g ∧ a = a' * g ∧ b = b' * g ∧
      u * a' + v * b' = 1 ∧ Ideal.span {a} ≤ Ideal.span {g} ∧ g ∣ b := by
  let I : Ideal R := Ideal.span ({a, b} : Set R)
  let g : R := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have haI : a ∈ Ideal.span {g} := by
    rw [← hI]
    exact Ideal.subset_span (Set.mem_insert_self a _)
  have hbI : b ∈ Ideal.span {g} := by
    rw [← hI]
    exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton_self b))
  have hg_dvd_a : g ∣ a := Ideal.mem_span_singleton.mp haI
  have hg_dvd_b : g ∣ b := Ideal.mem_span_singleton.mp hbI
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_dvd_iff] at hg_dvd_a
    exact ha hg_dvd_a
  rcases hg_dvd_a with ⟨a', ha'⟩
  rcases hg_dvd_b with ⟨b', hb'⟩
  have hgI : g ∈ Ideal.span ({a, b} : Set R) := by
    change g ∈ I
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton_self g)
  rw [Ideal.mem_span_pair] at hgI
  rcases hgI with ⟨u, v, huv⟩
  have hdet : u * a' + v * b' = 1 := by
    apply mul_right_cancel₀ hg_ne
    calc (u * a' + v * b') * g = u * (g * a') + v * (g * b') := by ring
      _ = u * a + v * b := by rw [← ha', ← hb']
      _ = g := huv
      _ = 1 * g := (one_mul g).symm
  refine ⟨g, u, v, a', b', hg_ne, huv, by rw [ha', mul_comm], by rw [hb', mul_comm], hdet,
    Ideal.span_singleton_le_span_singleton.mpr ⟨a', ha'⟩, ⟨b', hb'⟩⟩

/-- Given a nonzero `(m' + 1) × (n' + 1)` matrix `A` over a PID, produces a unimodularly equivalent
matrix `S₂` with nonzero top-left entry `S₂ 0 0` that clears the rest of row `0` and column `0`
and divides every entry of the lower-right `m' × n'` block. -/
private theorem smith_isolate_top_left {m' n' : ℕ}
    (A : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R) (hA0 : A ≠ 0) :
    ∃ S₂ : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R,
      IsUnimodularEquiv A S₂ ∧
      S₂ 0 0 ≠ 0 ∧
      (∀ i : Fin m', S₂ i.succ 0 = 0) ∧
      (∀ j : Fin n', S₂ 0 j.succ = 0) ∧
      ∀ (i : Fin m') (j : Fin n'), S₂ 0 0 ∣ S₂ i.succ j.succ := by
  classical
  -- Step 1: Choose a unimodularly equivalent matrix achieving a maximal principal entry ideal.
  have hnz : ∃ (i : Fin (m' + 1)) (j : Fin (n' + 1)), A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA0 (Matrix.ext hall)
  let ℐ : Set (Ideal R) := {I | ∃ (T : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R)
      (i : Fin (m' + 1)) (j : Fin (n' + 1)),
    IsUnimodularEquiv A T ∧ T i j ≠ 0 ∧ I = Ideal.span {T i j}}
  have hℐ_ne : ℐ.Nonempty := by
    rcases hnz with ⟨i, j, hij⟩
    exact ⟨Ideal.span {A i j}, A, i, j, isUnimodularEquiv_refl A, hij, rfl⟩
  rcases set_has_maximal_iff_noetherian.mpr inferInstance ℐ hℐ_ne with
    ⟨I₀, ⟨T₀, i₀, j₀, hAT₀, hT₀nz, rfl⟩, hI₀max⟩
  let S := (swapUnit (R := R) 0 i₀).val * T₀ * (swapUnit (R := R) 0 j₀).val
  have hAS : IsUnimodularEquiv A S :=
    isUnimodularEquiv_trans hAT₀ ⟨swapUnit 0 i₀, swapUnit 0 j₀, rfl⟩
  have hS00_eq : S 0 0 = T₀ i₀ j₀ := by
    dsimp only [S]
    rw [mul_swapUnit_apply (R := R), swapUnit_mul_apply (R := R), Equiv.swap_apply_left,
      Equiv.swap_apply_left]
  have hS00_nz : S 0 0 ≠ 0 := by
    rw [hS00_eq]
    exact hT₀nz
  have hSmax : ∀ {T : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R}
      (i : Fin (m' + 1)) (j : Fin (n' + 1)),
      IsUnimodularEquiv A T → T i j ≠ 0 →
      Ideal.span {S 0 0} ≤ Ideal.span {T i j} →
      Ideal.span {S 0 0} = Ideal.span {T i j} := by
    intro T i j hAT hTnz hle
    rw [hS00_eq] at hle ⊢
    by_contra hne
    exact hI₀max (Ideal.span {T i j}) ⟨T, i, j, hAT, hTnz, rfl⟩ (lt_of_le_of_ne hle hne)
  -- Step 2: Maximality via `SL_2(R)` Bézout rotations gives divisibility across column `0` and
  -- clears column `0` below `(0, 0)`.
  have hrow_dvd : ∀ i : Fin (m' + 1), S 0 0 ∣ S i 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact dvd_refl _
    · rcases pid_bezout_pair (a := S 0 0) (b := S i 0) hS00_nz with
        ⟨g, u, v, a', b', hgnz, hlin, _, _, hdet, hle, hgdvd⟩
      have hdet' : u * a' - v * (-b') = 1 := by linear_combination hdet
      let B := bezoutUnit (R := R) (Ne.symm hi) u v (-b') a' hdet'
      let T := B.val * S
      have hAT : IsUnimodularEquiv A T :=
        isUnimodularEquiv_trans hAS ⟨B, 1, by simp [T]⟩
      have hT00 : T 0 0 = g := by
        simp only [T, B, bezoutUnit_mul_apply_left]
        exact hlin
      have heq := hSmax 0 0 hAT (hT00.symm ▸ hgnz) (hT00.symm ▸ hle)
      rw [hT00] at heq
      exact dvd_trans (Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)) hgdvd
  rcases clear_col0_below S (fun i => hrow_dvd i.succ) with ⟨U₁, hS₁row0_eq, hS₁col0⟩
  let S₁ := U₁.val * S
  have hS₁00 : S₁ 0 0 = S 0 0 := hS₁row0_eq 0
  have hAS₁ : IsUnimodularEquiv A S₁ :=
    isUnimodularEquiv_trans hAS ⟨U₁, 1, by simp [S₁]⟩
  -- Step 3: Symmetrically, any equivalent matrix sharing `(0, 0) = S 0 0` has `S 0 0` dividing
  -- its entire first row; use this to clear row `0` and check divisibility of the submatrix.
  have hcol_dvd_of_equiv : ∀ {M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R},
      IsUnimodularEquiv A M → M 0 0 = S 0 0 →
      ∀ j : Fin (n' + 1), S 0 0 ∣ M 0 j := by
    intro M hAM hM00 j
    by_cases hj : j = 0
    · subst hj
      rw [hM00]
    · rcases pid_bezout_pair (a := S 0 0) (b := M 0 j) hS00_nz with
        ⟨g, u, v, a', b', hgnz, hlin, _, _, hdet, hle, hgdvd⟩
      have hdet' : u * a' - v * (-b') = 1 := by linear_combination hdet
      let V := bezoutUnit (R := R) (Ne.symm hj) u (-b') v a' (by linear_combination hdet')
      let T := M * V.val
      have hAT : IsUnimodularEquiv A T :=
        isUnimodularEquiv_trans hAM ⟨1, V, by simp [T]⟩
      have hT00 : T 0 0 = g := by
        have hmul := mul_bezoutUnit_transpose_apply (R := R) (Ne.symm hj) u v (-b') a' hdet' M 0
        simpa only [T, V, hM00, hlin] using hmul
      have heq := hSmax 0 0 hAT (hT00.symm ▸ hgnz) (hT00.symm ▸ hle)
      rw [hT00] at heq
      exact dvd_trans (Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)) hgdvd
  have hS₁row0_dvd : ∀ j : Fin (n' + 1), S 0 0 ∣ S₁ 0 j := hcol_dvd_of_equiv hAS₁ hS₁00
  rcases clear_col0_below S₁ᵀ (fun j => by
      change S₁ 0 0 ∣ S₁ 0 j.succ
      rw [hS₁00]
      exact hS₁row0_dvd j.succ) with ⟨U_row, hU_row0, hU_col0⟩
  let V₁ : (Matrix (Fin (n' + 1)) (Fin (n' + 1)) R)ˣ :=
    ⟨U_row.valᵀ, U_row⁻¹.valᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hSV_apply : ∀ i j, (S₁ * V₁.val) i j = (U_row.val * S₁ᵀ) j i := fun i j => by
    change (S₁ * U_row.valᵀ) i j = _
    rw [← Matrix.transpose_apply (U_row.val * S₁ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  let S₂ := S₁ * V₁.val
  have hS₂00 : S₂ 0 0 = S 0 0 := (hSV_apply 0 0).trans ((hU_row0 0).trans hS₁00)
  have hS₂col0 : ∀ i : Fin m', S₂ i.succ 0 = 0 := fun i =>
    (hSV_apply i.succ 0).trans ((hU_row0 i.succ).trans (hS₁col0 i))
  have hS₂row0 : ∀ j : Fin n', S₂ 0 j.succ = 0 := fun j =>
    (hSV_apply 0 j.succ).trans (hU_col0 j)
  have hAS₂ : IsUnimodularEquiv A S₂ :=
    isUnimodularEquiv_trans hAS₁ ⟨1, V₁, by simp [S₂]⟩
  refine ⟨S₂, hAS₂, hS₂00.symm ▸ hS00_nz, hS₂col0, hS₂row0, ?_⟩
  intro i j
  rw [hS₂00]
  let Uadd := shearUnit (R := R) (Fin.succ_ne_zero i).symm 1
  let M := Uadd.val * S₂
  have hAM : IsUnimodularEquiv A M :=
    isUnimodularEquiv_trans hAS₂ ⟨Uadd, 1, by simp [M]⟩
  have hM00 : M 0 0 = S 0 0 := by
    simp only [M, Uadd, shearUnit_mul_apply, ↓reduceIte]
    rw [hS₂00, hS₂col0 i, mul_zero, add_zero]
  have hM0j : M 0 j.succ = S₂ i.succ j.succ := by
    simp only [M, Uadd, shearUnit_mul_apply, ↓reduceIte, one_mul]
    rw [hS₂row0 j, zero_add]
  rw [← hM0j]
  exact hcol_dvd_of_equiv hAM hM00 j.succ

/-- Smith normal form over arbitrary (not necessarily Euclidean) principal ideal domains, via
Noetherian ascending-chain stabilization and `SL_2(R)` Bézout rotations. -/
theorem smith_normal_form_pid {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ (r : ℕ) (d : Fin r → R),
      IsSmithFactorSeq m n r d ∧ IsUnimodularEquiv A (smithDiagMatrix m n r d) := by
  induction m generalizing n with
  | zero =>
    refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      1, 1, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ m' ih =>
    cases n with
    | zero =>
      refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        1, 1, ?_⟩
      ext _ j
      exact Fin.elim0 j
    | succ n' =>
      by_cases hA0 : A = 0
      · subst hA0
        refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
          1, 1, ?_⟩
        ext i j
        simp [smithDiagMatrix]
      · -- Isolate a maximal-ideal pivot at `(0, 0)` dividing the entire lower-right submatrix.
        rcases smith_isolate_top_left A hA0 with
          ⟨S₂, hAS₂, hS₂00_nz, hS₂col0, hS₂row0, hsub_dvd⟩
        let B : Matrix (Fin m') (Fin n') R := fun i j => S₂ i.succ j.succ
        rcases ih B with ⟨r', d', hd', ⟨Usub, Vsub, hUVB⟩⟩
        let d : Fin (r' + 1) → R := Fin.cases (S₂ 0 0) d'
        have hd_dvd_B : ∀ (i : Fin m') (j : Fin n'),
            S₂ 0 0 ∣ (Usub.val * B * Vsub.val) i j := by
          intro i j
          simp only [Matrix.mul_apply]
          refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
          refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hsub_dvd l k) _
        have hS00_dvd_d' : ∀ k : Fin r', S₂ 0 0 ∣ d' k := by
          intro k
          have hk1 : k.val < m' := lt_of_lt_of_le k.isLt (le_trans hd'.rank_le (min_le_left _ _))
          have hk2 : k.val < n' := lt_of_lt_of_le k.isLt (le_trans hd'.rank_le (min_le_right _ _))
          have hentry := congrFun (congrFun hUVB ⟨k.val, hk1⟩) ⟨k.val, hk2⟩
          have hd_eq : smithDiagMatrix m' n' r' d' ⟨k.val, hk1⟩ ⟨k.val, hk2⟩ = d' k := by
            simp [smithDiagMatrix]
          rw [← hd_eq, ← hentry]
          exact hd_dvd_B ⟨k.val, hk1⟩ ⟨k.val, hk2⟩
        -- Assemble the `(r' + 1)`-rank Smith diagonal matrix via `blockExtendUnit`.
        refine ⟨r' + 1, d, ⟨?_, ?_, ?_⟩, ?_⟩
        · exact le_min
            (Nat.succ_le_succ (le_trans hd'.rank_le (min_le_left _ _)))
            (Nat.succ_le_succ (le_trans hd'.rank_le (min_le_right _ _)))
        · intro k
          exact Fin.cases hS₂00_nz hd'.ne_zero k
        · intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact dvd_refl _
            | succ j' => exact hS00_dvd_d' j'
          | succ i' =>
            induction j using Fin.cases with
            | zero => exact (Nat.not_lt_zero i'.val hij).elim
            | succ j' => exact hd'.dvd_of_le i' j' (Fin.succ_le_succ_iff.mp hij)
        · refine isUnimodularEquiv_trans hAS₂ ⟨blockExtendUnit Usub, blockExtendUnit Vsub, ?_⟩
          ext i j
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero =>
              rw [(mul_blockExtendUnit_apply Vsub _).left 0,
                (blockExtendUnit_mul_apply Usub S₂).left 0]
              simp [smithDiagMatrix, d]
            | succ j' =>
              rw [(mul_blockExtendUnit_apply Vsub _).right 0 j', Matrix.mul_apply]
              have hzero_row : ∀ k : Fin n', ((blockExtendUnit Usub).val * S₂) 0 k.succ = 0 :=
                fun k => by
                  rw [(blockExtendUnit_mul_apply Usub S₂).left k.succ]
                  exact hS₂row0 k
              simp [hzero_row, smithDiagMatrix]
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              rw [(mul_blockExtendUnit_apply Vsub _).left i'.succ,
                (blockExtendUnit_mul_apply Usub S₂).right i' 0]
              have hzero_col : ∀ k : Fin m', S₂ k.succ 0 = 0 := fun k => hS₂col0 k
              simp [Matrix.mul_apply, hzero_col, smithDiagMatrix]
            | succ j' =>
              rw [(mul_blockExtendUnit_apply Vsub _).right i'.succ j']
              have hmul : (Matrix.of (fun (a : Fin (m' + 1)) (b : Fin n') =>
                  ((blockExtendUnit Usub).val * S₂) a b.succ) *
                  Vsub.val) i'.succ j' = (Usub.val * B * Vsub.val) i' j' := by
                rw [Matrix.mul_apply, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Matrix.of_apply]
                rw [(blockExtendUnit_mul_apply Usub S₂).right i' k.succ]
                rfl
              rw [hmul, hUVB]
              simp only [smithDiagMatrix, Fin.val_succ, Nat.add_right_cancel_iff,
                Nat.add_lt_add_iff_right]
              by_cases h : i'.val = j'.val ∧ i'.val < r'
              · simp only [h]
                rfl
              · simp only [h]
                rfl

end PID

end SmithNormalForm

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
