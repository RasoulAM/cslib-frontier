/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ExtendedGeneralizedReedSolomon

/-!
# Changes of projective locators for GRS codes

Homogeneous parity-check rows are the evaluations of the degree-`r-1` monomials
in two variables. An invertible change of the two variables preserves the
span of these checks. Normalizing the new locators induces the corresponding
change of column multipliers.

* `Cslib.Code.parityCheckCode_grsProjectiveParityCheck_mobius` covers locators at
  zero and infinity, including changes that send a finite locator to infinity.
* `Cslib.Code.exists_parityCheckCode_grsParityCheckAtInfinity_eq` moves any chosen locator to
  infinity.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.4, p. 165][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix

variable {F ι : Type*} [Field F]

private def homogeneousChecks (x y v : ι → F) (r : ℕ) : Matrix (Fin r) ι F :=
  Matrix.of fun j i => v i * (x i ^ (j : ℕ) * y i ^ (r - 1 - j))

private theorem mem_homogeneousChecks [Fintype ι] {x y v c : ι → F} {r : ℕ} :
    c ∈ parityCheckCode (homogeneousChecks x y v r) ↔
      ∀ j < r, ∑ i, (c i * v i) * x i ^ j * y i ^ (r - 1 - j) = 0 := by
  rw [mem_parityCheckCode_iff_forall_dotProduct, Fin.forall_iff]
  simp only [homogeneousChecks, dotProduct, Matrix.of_apply]
  exact forall_congr' fun j => forall_congr' fun _ =>
    Eq.congr_left (sum_congr rfl fun i _ => by ring)

private theorem homogeneousChecks_swap [Fintype ι] (x y v : ι → F) (r : ℕ) :
    parityCheckCode (homogeneousChecks y x v r) = parityCheckCode (homogeneousChecks x y v r) := by
  ext c
  simp only [mem_homogeneousChecks]
  constructor <;> intro h j hj <;>
    have h' := h (r - 1 - j) (by omega) <;>
    simp only [show r - 1 - (r - 1 - j) = j by omega] at h' <;>
    simpa only [mul_assoc, mul_comm (_ ^ j) (_ ^ (r - 1 - j))] using h'

private theorem homogeneousChecks_affine_forward [Fintype ι] {x y v c : ι → F} {r : ℕ}
    (h : c ∈ parityCheckCode (homogeneousChecks x y v r)) (a b : F) :
    c ∈ parityCheckCode (homogeneousChecks (fun i => a * x i + b * y i) y v r) := by
  apply mem_homogeneousChecks.mpr
  intro j hj
  simp only [add_pow, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun l hl => ?_
  have hl' : l ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hterm (i : ι) :
      c i * v i * ((a * x i) ^ l * (b * y i) ^ (j - l) * (j.choose l : F)) *
          y i ^ (r - 1 - j) =
        (a ^ l * b ^ (j - l) * (j.choose l : F)) *
          (c i * v i * x i ^ l * y i ^ (r - 1 - l)) := by
    rw [mul_pow, mul_pow, show r - 1 - l = (j - l) + (r - 1 - j) by omega, pow_add]
    ring
  simp_rw [hterm]
  rw [← mul_sum, mem_homogeneousChecks.mp h l (lt_of_le_of_lt hl' hj), mul_zero]

private theorem homogeneousChecks_affine [Fintype ι] (x y v : ι → F) (r : ℕ)
    {a : F} (ha : a ≠ 0) (b : F) :
    parityCheckCode (homogeneousChecks (fun i => a * x i + b * y i) y v r) =
      parityCheckCode (homogeneousChecks x y v r) := by
  ext c
  constructor
  · intro h
    have h' := homogeneousChecks_affine_forward h a⁻¹ (-(a⁻¹ * b))
    have he : (fun i => a⁻¹ * (a * x i + b * y i) + -(a⁻¹ * b) * y i) = x := by
      funext i
      rw [mul_add, ← mul_assoc a⁻¹ a, inv_mul_cancel₀ ha, one_mul, neg_mul,
        ← mul_assoc a⁻¹ b, add_neg_cancel_right]
    rwa [he] at h'
  · intro h
    exact homogeneousChecks_affine_forward h a b

private theorem homogeneousChecks_GL2 [Fintype ι] (x y v : ι → F) (r : ℕ)
    {a b c d : F} (h : a * d ≠ c * b) :
    parityCheckCode (homogeneousChecks (fun i => a * x i + b * y i)
      (fun i => c * x i + d * y i) v r) = parityCheckCode (homogeneousChecks x y v r) := by
  by_cases hc : c = 0
  · subst c
    have ha : a ≠ 0 := fun hz => h (by simp only [hz, zero_mul])
    have hd : d ≠ 0 := fun hz => h (by simp only [hz, mul_zero, zero_mul])
    have hLine : (fun i => a * x i + b * y i) =
        (fun i => a * x i + (b / d) * (d * y i)) := by
      funext i
      rw [← mul_assoc, div_mul_cancel₀ b hd]
    simp only [zero_mul, zero_add]
    rw [hLine, homogeneousChecks_affine x (fun i => d * y i) v r ha (b / d),
      homogeneousChecks_swap (fun i => d * y i) x v r]
    have hScale := homogeneousChecks_affine y x v r hd 0
    simp only [zero_mul, add_zero] at hScale
    rw [hScale, homogeneousChecks_swap]
  · let a' := b - a / c * d
    have ha' : a' ≠ 0 := by
      intro hz
      apply h
      have hb : b = a / c * d := sub_eq_zero.mp hz
      rw [hb, ← mul_assoc, mul_div_cancel₀ _ hc]
    have he :
        (fun i => a * x i + b * y i) =
          (fun i => a' * y i + (a / c) * (c * x i + d * y i)) := by
      funext i
      dsimp only [a']
      rw [mul_add, ← mul_assoc (a / c) c, div_mul_cancel₀ _ hc]
      ring
    rw [he, homogeneousChecks_affine y (fun i => c * x i + d * y i) v r ha' (a / c),
      homogeneousChecks_swap (fun i => c * x i + d * y i) y v r,
      homogeneousChecks_affine x y v r hc d]

/-- Parity-check matrix with finite locators represented by `some` and infinity
by `none`. On the finite locators this is the usual Vandermonde check matrix. -/
def grsProjectiveParityCheck (loc : ι → Option F) (v : ι → F) (r : ℕ) :
    Matrix (Fin r) ι F :=
  Matrix.of fun j i => (loc i).elim
    (if (j : ℕ) + 1 = r then v i else 0) (fun x => v i * x ^ (j : ℕ))

/-- Allowing no infinity coordinates recovers the ordinary GRS checks. -/
theorem grsProjectiveParityCheck_finite (α v : ι → F) (r : ℕ) :
    grsProjectiveParityCheck (some ∘ α) v r = grsParityCheck α v r := by
  ext j i
  simp only [grsProjectiveParityCheck, grsParityCheck, Matrix.of_apply, Function.comp_apply,
    Option.elim_some]

/-- Allowing one infinity coordinate recovers the doubly extended GRS checks. -/
theorem grsProjectiveParityCheck_atInfinity (α : ι → F) (v : Option ι → F) (r : ℕ) :
    grsProjectiveParityCheck (Option.map α) v r = grsParityCheckAtInfinity α v r := by
  ext j i
  cases i <;>
    simp only [grsProjectiveParityCheck, grsParityCheckAtInfinity_apply_infinity,
      grsParityCheckAtInfinity_apply_finite, Matrix.of_apply, Option.map_some, Option.map_none,
      Option.elim_none, Option.elim_some]

variable [DecidableEq F]

private theorem homogeneousChecks_normalize (x y v : ι → F) (r : ℕ) :
    homogeneousChecks x y v r =
      grsProjectiveParityCheck (fun i => if y i = 0 then none else some (x i / y i))
        (fun i => v i * (if y i = 0 then x i else y i) ^ (r - 1)) r := by
  ext j i
  simp only [homogeneousChecks, grsProjectiveParityCheck, Matrix.of_apply]
  have hj : (j : ℕ) + (r - 1 - j) = r - 1 := by omega
  by_cases hy : y i = 0
  · rw [ite_eq_left hy, ite_eq_left hy, Option.elim_none, hy]
    by_cases h : (j : ℕ) + 1 = r
    · simp only [h, ite_true, show r - 1 - (j : ℕ) = 0 by omega, pow_zero, mul_one]
      congr 2
      omega
    · simp only [h, ite_false, zero_pow (show r - 1 - (j : ℕ) ≠ 0 by omega), mul_zero]
  · have hpow : y i ^ (r - 1) = y i ^ (j : ℕ) * y i ^ (r - 1 - j) := by
      rw [← pow_add, hj]
    rw [ite_eq_right hy, ite_eq_right hy, Option.elim_some, div_pow, hpow]
    field_simp

/-- The projective locator map defined by an invertible (2 \times 2) matrix.
At a zero denominator the image is infinity. -/
def grsMobiusLocator (a b c d : F) (z : Option F) : Option F :=
  let x := z.getD 1
  let y := z.elim 0 (fun _ => 1)
  if c * x + d * y = 0 then none else some ((a * x + b * y) / (c * x + d * y))

/-- The factor removed when the transformed projective locator is normalized. -/
def grsMobiusScale (a b c d : F) (z : Option F) : F :=
  let x := z.getD 1
  let y := z.elim 0 (fun _ => 1)
  if c * x + d * y = 0 then a * x + b * y else c * x + d * y

/-- An invertible locator transformation always gives a nonzero normalization
factor, including at the pole of the fractional linear map. -/
theorem grsMobiusScale_ne_zero {a b c d : F} (h : a * d ≠ c * b) (z : Option F) :
    grsMobiusScale a b c d z ≠ 0 := by
  let x := z.getD 1
  let y := z.elim 0 (fun _ => (1 : F))
  change (if c * x + d * y = 0 then a * x + b * y else c * x + d * y) ≠ 0
  split_ifs with hy
  · intro hz
    have hx0 : (a * d - c * b) * x = 0 := by linear_combination d * hz - b * hy
    have hy0 : (a * d - c * b) * y = 0 := by linear_combination a * hy - c * hz
    cases z
    · exact one_ne_zero ((mul_eq_zero.mp hx0).resolve_left (sub_ne_zero.mpr h))
    · exact one_ne_zero ((mul_eq_zero.mp hy0).resolve_left (sub_ne_zero.mpr h))
  · assumption

/-- An invertible fractional linear change of projective locators is injective. -/
private theorem grsMobiusLocator_injective {a b c d : F} (h : a * d ≠ c * b) :
    Function.Injective (grsMobiusLocator a b c d) := by
  intro z z' hz
  let x (z : Option F) := z.getD 1
  let y (z : Option F) := z.elim 0 fun _ => (1 : F)
  have hcross : (a * x z + b * y z) * (c * x z' + d * y z') =
      (a * x z' + b * y z') * (c * x z + d * y z) := by
    change (if c * x z + d * y z = 0 then none else some ((a * x z + b * y z) /
      (c * x z + d * y z))) = (if c * x z' + d * y z' = 0 then none else
        some ((a * x z' + b * y z') / (c * x z' + d * y z'))) at hz
    split_ifs at hz with h₁ h₂ h₂
    · rw [h₁, h₂, mul_zero, mul_zero]
    · exact (div_eq_div_iff h₁ h₂).mp (Option.some.inj hz)
  have hxy : x z * y z' = x z' * y z :=
    mul_left_cancel₀ (sub_ne_zero.mpr h) (by linear_combination hcross)
  cases z <;> cases z' <;> simp_all [x, y]

/-- Generalized Reed–Solomon parity checks are invariant under a fractional linear
change of projective locators, with the induced change of column multipliers
[Roth2006], Problem 5.4(3). The inversion in Part 2 is the matrix with
zero diagonal and unit off-diagonal entries. -/
theorem parityCheckCode_grsProjectiveParityCheck_mobius [Fintype ι]
    (loc : ι → Option F) (v : ι → F) (r : ℕ) {a b c d : F} (h : a * d ≠ c * b) :
    parityCheckCode (grsProjectiveParityCheck (fun i => grsMobiusLocator a b c d (loc i))
      (fun i => v i * grsMobiusScale a b c d (loc i) ^ (r - 1)) r) =
      parityCheckCode (grsProjectiveParityCheck loc v r) := by
  let x (i : ι) := (loc i).getD 1
  let y (i : ι) := (loc i).elim 0 (fun _ => (1 : F))
  have hOriginal : homogeneousChecks x y v r = grsProjectiveParityCheck loc v r := by
    ext j i
    simp only [homogeneousChecks, grsProjectiveParityCheck, Matrix.of_apply, x, y]
    cases loc i with
    | none =>
      simp only [Option.getD_none, Option.elim_none, one_pow, one_mul]
      by_cases hj : (j : ℕ) + 1 = r
      · simp only [hj, ite_true, show r - 1 - (j : ℕ) = 0 by omega, pow_zero, mul_one]
      · simp only [hj, ite_false, zero_pow (show r - 1 - (j : ℕ) ≠ 0 by omega), mul_zero]
    | some α =>
      simp only [Option.getD_some, Option.elim_some, one_pow, mul_one]
  rw [← hOriginal]
  rw [← homogeneousChecks_GL2 x y v r h]
  rw [homogeneousChecks_normalize]
  rfl

omit [DecidableEq F] in
/-- Any one locator of a projective GRS code can be moved to infinity: with distinct locators and
nonzero multipliers the checks define a doubly extended GRS code whose last coordinate is the
chosen one and whose other locators are finite and distinct. -/
theorem exists_parityCheckCode_grsParityCheckAtInfinity_eq [Fintype ι]
    {loc : Option ι → Option F} (hloc : Function.Injective loc) {v : Option ι → F}
    (hv : ∀ i, v i ≠ 0) (r : ℕ) :
    ∃ (α : ι → F) (w : Option ι → F), Function.Injective α ∧ (∀ i, w i ≠ 0) ∧
      parityCheckCode (grsParityCheckAtInfinity α w r) =
        parityCheckCode (grsProjectiveParityCheck loc v r) := by
  classical
  obtain ⟨loc', w, hloc', hw, hnone, hCode⟩ :
      ∃ (loc' : Option ι → Option F) (w : Option ι → F),
      Function.Injective loc' ∧ (∀ i, w i ≠ 0) ∧ loc' none = none ∧
        parityCheckCode (grsProjectiveParityCheck loc' w r) =
          parityCheckCode (grsProjectiveParityCheck loc v r) := by
    cases hp : loc none with
    | none => exact ⟨loc, v, hloc, hv, hp, rfl⟩
    | some a =>
      have hdet : (0 : F) * -a ≠ 1 * 1 := by simp
      refine ⟨fun i => grsMobiusLocator 0 1 1 (-a) (loc i),
        fun i => v i * grsMobiusScale 0 1 1 (-a) (loc i) ^ (r - 1),
        (grsMobiusLocator_injective hdet).comp hloc,
        fun i => mul_ne_zero (hv i) (pow_ne_zero _ (grsMobiusScale_ne_zero hdet _)), ?_,
        parityCheckCode_grsProjectiveParityCheck_mobius loc v r hdet⟩
      simp [grsMobiusLocator, hp]
  have hsome (i : ι) : ∃ a, loc' (some i) = some a :=
    Option.ne_none_iff_exists'.mp fun h => Option.some_ne_none i (hloc' (h.trans hnone.symm))
  choose α hα using hsome
  have hmap : loc' = Option.map α := funext fun i => by cases i <;> simp [hnone, hα]
  refine ⟨α, w, fun i j h => Option.some_injective _ (hloc' (by rw [hα, hα, h])), hw, ?_⟩
  rw [← hCode, hmap, grsProjectiveParityCheck_atInfinity]

end Cslib.Code
