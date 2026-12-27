/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheck

/-!
# Closed-form syndrome decoding for two or three checks

For a normalized GRS check, an error at locator `a` of value `e` adds
`a^j e` to syndrome coordinate `j`. Two checks locate one error or determine
two erased values. Three checks allow one erasure and one error.

* `Cslib.Code.grsSyndrome_one_error`
* `Cslib.Code.grsSyndrome_two_erasures`
* `Cslib.Code.grsSyndrome_one_error_one_erasure`

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 5.12–5.13, pp. 171–172][Roth2006]
-/

public section

namespace Cslib.Code

open Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {α : ι → F}

/-- In a normalized two-check GRS code, the first syndrome is the error
value, and the ratio of the second to the first gives its locator. -/
theorem grsSyndrome_one_error {x : ι → F}
    (hx : x ∈ parityCheckCode (grsParityCheck α 1 2)) (i : ι) {e : F} (he : e ≠ 0) :
    let S := grsParityCheck α 1 2 *ᵥ (x + Pi.single i e)
    S 1 / S 0 = α i ∧ S 0 = e := by
  dsimp only
  rw [Matrix.mulVec_add, mem_parityCheckCode.mp hx, zero_add, Matrix.mulVec_single]
  change (1 * α i ^ (1 : ℕ) * e) / (1 * α i ^ (0 : ℕ) * e) = α i ∧
    1 * α i ^ (0 : ℕ) * e = e
  simp only [pow_zero, pow_one, one_mul, mul_div_cancel_right₀ _ he, and_self]

private theorem grsSyndrome_two_changes {x : ι → F} {r : ℕ}
    (hx : x ∈ parityCheckCode (grsParityCheck α 1 r)) (i j : ι) (e f : F) (m : Fin r) :
    (grsParityCheck α 1 r *ᵥ (x + Pi.single i e + Pi.single j f)) m =
      α i ^ (m : ℕ) * e + α j ^ (m : ℕ) * f := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, mem_parityCheckCode.mp hx, zero_add,
    Matrix.mulVec_single, Matrix.mulVec_single]
  change (1 * α i ^ (m : ℕ)) * e + (1 * α j ^ (m : ℕ)) * f = _
  simp only [one_mul]

/-- In a normalized two-check GRS code, substituting zero at the two erasures
gives a syndrome that determines both erased symbols [Roth2006], Problem 5.12(2). -/
theorem grsSyndrome_two_erasures {x : ι → F}
    (hx : x ∈ parityCheckCode (grsParityCheck α 1 2)) {i j : ι} (hij : α i ≠ α j) :
    let y := Function.update (Function.update x i 0) j 0
    let S := grsParityCheck α 1 2 *ᵥ y
    (S 1 - α j * S 0) / (α j - α i) = x i ∧
      (S 1 - α i * S 0) / (α i - α j) = x j := by
  have hij' : i ≠ j := fun he => hij (congrArg α he)
  have hy : Function.update (Function.update x i 0) j 0 =
      x + Pi.single i (-x i) + Pi.single j (-x j) := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [hij']
    · by_cases hj : k = j
      · subst k
        simp [hij']
      · simp [hi, hj]
  dsimp only
  rw [hy, grsSyndrome_two_changes hx, grsSyndrome_two_changes hx]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  constructor
  · apply (div_eq_iff (sub_ne_zero.mpr hij.symm)).2
    ring
  · apply (div_eq_iff (sub_ne_zero.mpr hij)).2
    ring

/-- In a normalized three-check GRS code, substituting zero at the erasure
gives the closed forms for the erroneous locator and error value
[Roth2006], Problem 5.13. -/
theorem grsSyndrome_one_error_one_erasure {x : ι → F}
    (hx : x ∈ parityCheckCode (grsParityCheck α 1 3))
    {i j : ι} (hij : α i ≠ α j) {e : F} (he : e ≠ 0) :
    let y := Function.update x i 0 + Pi.single j e
    let S := grsParityCheck α 1 3 *ᵥ y
    let T := S 1 - α i * S 0
    (S 2 - α i * S 1) / T = α j ∧ T / (α j - α i) = e ∧
      T ^ 2 / (S 2 - 2 * α i * S 1 + α i ^ 2 * S 0) = e := by
  have hy : Function.update x i 0 = x + Pi.single i (-x i) := by
    funext k
    by_cases hi : k = i
    · subst k
      simp
    · simp [hi]
  let S := grsParityCheck α 1 3 *ᵥ (Function.update x i 0 + Pi.single j e)
  let T := S 1 - α i * S 0
  change (S 2 - α i * S 1) / T = α j ∧ T / (α j - α i) = e ∧
    T ^ 2 / (S 2 - 2 * α i * S 1 + α i ^ 2 * S 0) = e
  have hS (m : Fin 3) : S m = α i ^ (m : ℕ) * (-x i) + α j ^ (m : ℕ) * e := by
    simp only [S, hy, grsSyndrome_two_changes hx]
  have hT : T = (α j - α i) * e := by
    dsimp only [T]
    rw [hS 1, hS 0]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
    ring
  have hSq : S 2 - 2 * α i * S 1 + α i ^ 2 * S 0 = (α j - α i) ^ 2 * e := by
    rw [hS 2, hS 1, hS 0]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
    ring
  have hn := sub_ne_zero.mpr hij.symm
  refine ⟨(div_eq_iff (hT.symm ▸ mul_ne_zero hn he)).2 ?_,
    (div_eq_iff hn).2 ?_, (div_eq_iff (hSq.symm ▸ mul_ne_zero (pow_ne_zero _ hn) he)).2 ?_⟩
  · rw [hS 2, hS 1, hT]
    simp only [Fin.val_one, Fin.val_two, pow_one]
    ring
  · rw [hT, mul_comm]
  · rw [hT, hSq]
    ring

end Cslib.Code
