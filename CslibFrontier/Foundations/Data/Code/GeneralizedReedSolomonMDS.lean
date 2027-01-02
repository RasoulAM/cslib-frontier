/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.Data.Code.WeightedChecks
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import CslibFrontier.Foundations.Data.Code.RootGenerator
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusPolynomial

/-!
# Generalized Reed–Solomon codes are MDS, and their duals are GRS codes

Roth defines a generalized Reed–Solomon (GRS) code over a field `F` by its canonical
parity-check matrix (5.1), rows `(v_i α_i ^ j)_i` for `j < n - k`, with distinct code locators
`α_i` and nonzero column multipliers `v_i` [Roth2006], §5.1.1. In the library this matrix is
`Cslib.Code.grsParityCheck α v (n - k)`. Here Roth's parity-check code is identified with the
evaluation code `generalizedReedSolomon α (w / v) k`, where `w` are the barycentric weights. From
this follow Propositions 5.1 (GRS codes are MDS) and 5.2 (the dual of a GRS code is a GRS code
on the same locators).

## Main results

* `Cslib.Code.parityCheckCode_grsParityCheck`: Roth's parity-check form (5.1) is an evaluation
  GRS code, with explicit multipliers.
* `Cslib.Code.range_transpose_grsParityCheck`: the rows of `grsParityCheck α u r` span
  `generalizedReedSolomon α u r`, [Roth2006], (5.3).
* `Cslib.Code.finrank_minDist_parityCheckCode_grsParityCheck`: GRS codes are MDS, [Roth2006],
  Proposition 5.1.
* `Cslib.Code.orthogonal_generalizedReedSolomon`: the dual of a GRS code, [Roth2006],
  Proposition 5.2.
* `Cslib.Code.orthogonal_grsParityCheck_primitive`: the dual of a primitive code in Roth's
  parity-check convention, [Roth2006], Example 5.1.
* `Cslib.Code.orthogonal_grsParityCheck_fullField`: normalized full-field GRS duality,
  [Roth2006], Problem 5.1.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.1][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F] {k : ℕ}

/-- The row space of `grsParityCheck α u r`, the matrix with rows `(u i α_i ^ j)_i` for `j < r`,
is `generalizedReedSolomon α u r`: Roth's generator matrix `G_GRS` encodes as in (5.3)
([Roth2006], §5.1.2, p. 150). -/
theorem range_transpose_grsParityCheck (α u : ι → F) (r : ℕ) :
    LinearMap.range (grsParityCheck α u r).transpose.mulVecLin = generalizedReedSolomon α u r := by
  have h : (grsParityCheck α u r).transpose.mulVecLin =
      (LinearMap.pi fun i => u i • LinearMap.proj i).comp (reedSolomonEncode α r) := by
    ext a i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      grsParityCheck, Matrix.of_apply, LinearMap.comp_apply, LinearMap.pi_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, reedSolomonEncode_eval_eq_sum,
      mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h, LinearMap.range_comp, range_reedSolomonEncode, generalizedReedSolomon]

section Locators

variable {N : ℕ} {α v : Fin N → F}

/-- **The parity-check form of a GRS code.** Let the code locators `α` be distinct and the column
multipliers `v` nonzero. The code with Roth's canonical parity-check matrix (5.1) ([Roth2006],
p. 148), rows `(v i α_i ^ j)_i` for `j < n - k`, is the evaluation code
`generalizedReedSolomon α (w / v) k`, where `w i = ∏_{j ≠ i} (α i - α j)⁻¹` are the barycentric
weights (`Lagrange.nodalWeight`). Roth shows in the proof of Proposition 5.2 (p. 149) that some
multipliers work, and (5.3) (p. 150) describes the evaluation form; the explicit multipliers
are derived here. Roth also takes the locators nonzero; that is not needed. The hypothesis
`k ≤ n` is Roth's and guards the truncated subtraction `n - k`. -/
theorem parityCheckCode_grsParityCheck (hk : k ≤ N) (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) :
    parityCheckCode (grsParityCheck α v (N - k)) =
      generalizedReedSolomon α (fun i => Lagrange.nodalWeight univ α i / v i) k := by
  have hw (i : Fin N) : Lagrange.nodalWeight univ α i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)
  have hu (i : Fin N) : Lagrange.nodalWeight univ α i / v i ≠ 0 := div_ne_zero (hw i) (hv i)
  ext c
  have horth := LinearCodeIOPP.mem_reedSolomon_iff_orthog hk hα
    (fun i => c i / (Lagrange.nodalWeight univ α i / v i))
  simp only at horth
  rw [mem_parityCheckCode_grsParityCheck, mem_generalizedReedSolomon_iff_div_mem_reedSolomon hu,
    horth]
  simp only [Fin.forall_iff]
  refine forall_congr' fun m => forall_congr' fun _ => Eq.congr_left (sum_congr rfl fun i _ => ?_)
  rw [show (∏ j ∈ univ.erase i, (α i - α j))⁻¹ = Lagrange.nodalWeight univ α i by
    rw [Lagrange.nodalWeight, prod_inv_distrib]]
  simp only [Pi.mul_apply]
  field_simp [hw i, hv i]

/-- With distinct locators and nonzero multipliers, at least as many check rows as
coordinates force the GRS kernel to be zero. -/
theorem parityCheckCode_grsParityCheck_eq_bot {N r : ℕ} {α v : Fin N → F}
    (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) (hr : N ≤ r) :
    parityCheckCode (grsParityCheck α v r) = ⊥ := by
  have h0 := parityCheckCode_grsParityCheck (k := 0) (Nat.zero_le N) hα hv
  rw [Nat.sub_zero] at h0
  refine eq_bot_iff.2 fun c hc => ?_
  have hc' : c ∈ parityCheckCode (grsParityCheck α v N) :=
    mem_parityCheckCode_grsParityCheck.2 fun j hj =>
      mem_parityCheckCode_grsParityCheck.1 hc j (by omega)
  rw [h0, mem_generalizedReedSolomon] at hc'
  obtain ⟨x, hx, rfl⟩ := hc'
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hx
  have : p = 0 := by
    by_contra h
    exact absurd hp (not_lt.2 (by exact_mod_cast zero_le_degree_iff.2 h))
  funext i
  simp [this]

/-- **GRS codes are MDS** [Roth2006], Proposition 5.1 (p. 148). With distinct code locators,
nonzero column multipliers and `1 ≤ k ≤ n`, the code with Roth's canonical parity-check matrix
(5.1) has dimension `k` and minimum distance `n - k + 1`. -/
theorem finrank_minDist_parityCheckCode_grsParityCheck [DecidableEq F] (hk1 : 1 ≤ k)
    (hk : k ≤ N) (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) :
    Module.finrank F (parityCheckCode (grsParityCheck α v (N - k))) = k ∧
      minDist (parityCheckCode (grsParityCheck α v (N - k)) : Set (Fin N → F)) =
        (N - k + 1 : ℕ) := by
  have hu (i : Fin N) : Lagrange.nodalWeight univ α i / v i ≠ 0 :=
    div_ne_zero (Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)) (hv i)
  rw [parityCheckCode_grsParityCheck hk hα hv, finrank_generalizedReedSolomon hu,
    minDist_generalizedReedSolomon hu, finrank_reedSolomon hα (by simpa using hk),
    minDist_reedSolomon hα hk1 (by simpa using hk), Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- **The dual of a GRS code** [Roth2006], Proposition 5.2 (p. 148, proof p. 149). With distinct
code locators `α`, nonzero column multipliers `v` and `k ≤ n`, the dual of
`generalizedReedSolomon α v k` is the GRS code `generalizedReedSolomon α (w / v) (n - k)` with
the same locators, where `w` are the barycentric weights. Roth states that the dual is a GRS
code on the same locators; here its multipliers are explicit. Roth's GRS code is the
parity-check code (5.1); `Cslib.Code.parityCheckCode_grsParityCheck` converts. -/
theorem orthogonal_generalizedReedSolomon (hk : k ≤ N) (hα : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) :
    Cslib.BitString.orthogonal (generalizedReedSolomon α v k) =
      generalizedReedSolomon α (fun i => Lagrange.nodalWeight univ α i / v i) (N - k) := by
  have hw (i : Fin N) : Lagrange.nodalWeight univ α i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)
  have hgrs : generalizedReedSolomon α v k = parityCheckCode
      (grsParityCheck α (fun i => Lagrange.nodalWeight univ α i / v i) (N - k)) := by
    rw [parityCheckCode_grsParityCheck hk hα fun i => div_ne_zero (hw i) (hv i)]
    congr 1
    funext i
    field_simp [hw i, hv i]
  rw [hgrs, orthogonal_parityCheckCode, range_transpose_grsParityCheck]

private theorem generalizedReedSolomon_neg :
    generalizedReedSolomon α (-v) k = generalizedReedSolomon α v k := by
  unfold generalizedReedSolomon
  rw [show (LinearMap.pi fun i => (-v) i • (LinearMap.proj i : (Fin N → F) →ₗ[F] F)) =
    -(LinearMap.pi fun i => v i • LinearMap.proj i) by
      apply LinearMap.ext
      intro x
      funext i
      simp only [LinearMap.pi_apply, LinearMap.smul_apply, Pi.neg_apply, LinearMap.neg_apply,
        LinearMap.proj_apply, smul_eq_mul, neg_mul],
    Submodule.map_neg]

/-- Unit column multipliers recover the ordinary evaluation code. -/
theorem generalizedReedSolomon_one :
    generalizedReedSolomon α 1 k = reedSolomon α k := by
  ext x
  simp [mem_generalizedReedSolomon]

private theorem orthogonal_reedSolomon_of_nodalWeight (hk : k ≤ N)
    (hα : Function.Injective α) (hw : ∀ i, Lagrange.nodalWeight univ α i = -v i) :
    Cslib.BitString.orthogonal (reedSolomon α k) = generalizedReedSolomon α v (N - k) := by
  rw [← generalizedReedSolomon_one, orthogonal_generalizedReedSolomon (v := 1) hk hα
    (fun _ => one_ne_zero), show (fun i => Lagrange.nodalWeight univ α i / (1 : Fin N → F) i) =
      -v by funext i; simp [hw], generalizedReedSolomon_neg]

-- Converting the target parity checks to evaluation form identifies the dual when its
-- multipliers agree with the original ones up to a common sign.
private theorem orthogonal_grsParityCheck_of_nodalWeight {u : Fin N → F}
    (hα : Function.Injective α) (hu : ∀ i, u i ≠ 0)
    (hWeight : ∀ i, Lagrange.nodalWeight univ α i / u i = -v i) :
    Cslib.BitString.orthogonal (parityCheckCode (grsParityCheck α v (N - k))) =
      parityCheckCode (grsParityCheck α u k) := by
  rw [orthogonal_parityCheckCode]
  by_cases hk : N ≤ k
  · rw [Nat.sub_eq_zero_of_le hk, parityCheckCode_grsParityCheck_eq_bot hα hu hk,
      LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hParity := parityCheckCode_grsParityCheck (Nat.sub_le N k) hα hu
  rw [show N - (N - k) = k by omega, show (fun i => Lagrange.nodalWeight univ α i / u i) =
      -v from funext hWeight] at hParity
  rw [range_transpose_grsParityCheck, hParity]
  exact generalizedReedSolomon_neg.symm

end Locators

section Primitive

variable [Fintype F] {N : ℕ} {α v : Fin N → F}

private theorem nodal_primitive (hN : N = Fintype.card F - 1) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) :
    Lagrange.nodal univ α = (X ^ N - 1 : F[X]) := by
  classical
  have hNpos : 0 < N := by
    have := Fintype.one_lt_card (α := F)
    omega
  have hPower (i : Fin N) : α i ^ N = 1 := by
    rw [hN]
    exact FiniteField.pow_card_sub_one_eq_one _ (hα0 i)
  have hProduct : rootGenerator F (univ.image α) = Lagrange.nodal univ α := by
    rw [rootGenerator_self_eq_prod, Lagrange.nodal, prod_image hα.injOn]
  have hDvd : Lagrange.nodal univ α ∣ (X ^ N - 1 : F[X]) := by
    rw [← hProduct]
    apply rootGenerator_dvd_X_pow_sub_one
    simpa only [forall_mem_image, mem_univ, true_implies] using hPower
  refine (eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic
    (monic_X_pow_sub_one hNpos.ne') hDvd ?_).symm
  rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  exact le_of_eq (by simpa only [C_1] using (natDegree_X_pow_sub_C (n := N) (1 : F)))

private theorem nodalWeight_primitive (hN : N = Fintype.card F - 1) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (i : Fin N) :
    Lagrange.nodalWeight univ α i = -α i := by
  have hNpos : 0 < N := Fin.pos i
  have hCard : N.succ = Fintype.card F := by omega
  have hCast : (N : F) = -1 := by
    have hZero : (N : F) + 1 = 0 := by
      rw [← Nat.cast_succ, hCard, Nat.cast_card_eq_zero]
    exact eq_neg_of_add_eq_zero_left hZero
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i), nodal_primitive hN hα hα0,
    derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow,
    eval_X, hCast]
  apply inv_eq_of_mul_eq_one_right
  rw [neg_one_mul, neg_mul_neg, ← pow_succ, Nat.sub_add_cancel hNpos, hN]
  exact FiniteField.pow_card_sub_one_eq_one _ (hα0 i)

/-- Over all nonzero field elements the dual consists of evaluations of `X * m(X)`
for `deg m < N - k` [GuruswamiRudraSudan2025, Exercise 5.10(3)]. -/
theorem orthogonal_reedSolomon_primitive (hk : k ≤ N) (hN : N = Fintype.card F - 1)
    (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) :
    Cslib.BitString.orthogonal (reedSolomon α k) = generalizedReedSolomon α α (N - k) :=
  orthogonal_reedSolomon_of_nodalWeight hk hα (nodalWeight_primitive hN hα hα0)

/-- The dual of a primitive GRS code in Roth's parity-check convention has multipliers
equal to the locators divided by the original multipliers [Roth2006], Example 5.1.
Roth assumes `k < N`. This statement also covers `k ≥ N`, when the dual is zero. -/
theorem orthogonal_grsParityCheck_primitive (hN : N = Fintype.card F - 1)
    (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    Cslib.BitString.orthogonal (parityCheckCode (grsParityCheck α v (N - k))) =
      parityCheckCode (grsParityCheck α (fun i => α i / v i) k) := by
  refine orthogonal_grsParityCheck_of_nodalWeight hα
    (fun i => div_ne_zero (hα0 i) (hv i)) fun i => ?_
  rw [nodalWeight_primitive hN hα hα0, neg_div, div_div_eq_mul_div]
  field_simp [hα0 i]

-- The normalized length-two code over GF(3) has a narrow-sense dual.
private example :
    let α : Fin 2 → ZMod 3 := ![1, 2]
    Cslib.BitString.orthogonal (parityCheckCode (grsParityCheck α 1 1)) =
      parityCheckCode (grsParityCheck α α 1) := by
  intro α
  have hα : Function.Injective α := by decide
  have hα0 : ∀ i, α i ≠ 0 := by decide
  simpa only [Pi.one_apply, div_one] using
    (orthogonal_grsParityCheck_primitive (α := α) (v := 1) (k := 1)
      (by decide) hα hα0 (fun _ => one_ne_zero))

end Primitive

section FullField

variable [Fintype F] {N : ℕ} {α : Fin N → F}

private theorem nodalWeight_fullField (hN : N = Fintype.card F)
    (hα : Function.Injective α) (i : Fin N) : Lagrange.nodalWeight univ α i = -1 := by
  classical
  have hImage : univ.image α = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injective _ hα, card_univ, card_univ, Fintype.card_fin, hN])
  have hNodal : Lagrange.nodal univ α = (X ^ Fintype.card F - X : F[X]) := by
    rw [Lagrange.nodal, ← prod_image (f := fun a : F => X - C a) hα.injOn, hImage,
      Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod]
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i), hNodal,
    derivative_sub, derivative_X, derivative_X_pow, Nat.cast_card_eq_zero F, C_0,
    zero_mul, zero_sub, eval_neg, eval_one, inv_neg, inv_one]

/-- Evaluating at every element of a finite field interchanges dimensions `k` and
`N - k` under duality [GuruswamiRudraSudan2025, Exercises 5.8 and 5.10(4)]. -/
theorem orthogonal_reedSolomon_fullField (hk : k ≤ N) (hN : N = Fintype.card F)
    (hα : Function.Injective α) :
    Cslib.BitString.orthogonal (reedSolomon α k) = reedSolomon α (N - k) :=
  (orthogonal_reedSolomon_of_nodalWeight (v := 1) hk hα
    (nodalWeight_fullField hN hα)).trans generalizedReedSolomon_one

/-- The dual of a normalized singly extended primitive GRS code is again normalized
and singly extended [Roth2006], Problem 5.1. The locators enumerate the whole field,
including zero. Roth assumes `k < N`; at or above the length, the dual is zero. -/
theorem orthogonal_grsParityCheck_fullField (hN : N = Fintype.card F)
    (hα : Function.Injective α) :
    Cslib.BitString.orthogonal (parityCheckCode (grsParityCheck α 1 (N - k))) =
      parityCheckCode (grsParityCheck α 1 k) := by
  refine orthogonal_grsParityCheck_of_nodalWeight hα (fun _ => one_ne_zero) fun i => ?_
  simp only [Pi.one_apply, div_one, nodalWeight_fullField hN hα]

-- The full-length normalized code over GF(3) interchanges dimensions one and two.
private example :
    let α : Fin 3 → ZMod 3 := ![0, 1, 2]
    Cslib.BitString.orthogonal (parityCheckCode (grsParityCheck α 1 2)) =
      parityCheckCode (grsParityCheck α 1 1) := by
  intro α
  exact orthogonal_grsParityCheck_fullField (α := α) (k := 1) (by decide) (by decide)

end FullField

section Cauchy

open Cslib.ForMathlib.Matrix (scaledCauchy scaledCauchy_apply)

/-- The identity block followed by a scaled Cauchy block generates a GRS code at the
combined row and column locators. Specialize to a finite field and distinct parity locators
for the finite-locator converse of [Roth2006], Problem 5.9(1). The proof also allows repeated
parity locators, arbitrary fields and empty blocks. -/
theorem exists_generalizedReedSolomon_eq_cauchy_systematic {k r : ℕ}
    {x : Fin k → F} {y : Fin r → F} (hx : Function.Injective x)
    (hxy : ∀ i j, x i ≠ y j) (s : Fin k → F) (t : Fin r → F)
    (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) :
    ∃ v : Sum (Fin k) (Fin r) → F, (∀ j, v j ≠ 0) ∧
      LinearMap.range
        (Matrix.fromCols 1 (scaledCauchy x y s t)).transpose.mulVecLin =
        generalizedReedSolomon (Sum.elim x y) v k := by
  classical
  let α := Sum.elim x y
  let e : Fin k ↪ Sum (Fin k) (Fin r) := ⟨Sum.inl, Sum.inl_injective⟩
  let d₁ (i : Fin k) := ∏ j ∈ univ.erase i, (x i - x j)
  let d₂ (j : Fin r) := ∏ i : Fin k, (y j - x i)
  let v := Sum.elim (fun i => s i / d₁ i) (fun j => t j / d₂ j)
  let G : Matrix (Fin k) (Sum (Fin k) (Fin r)) F := Matrix.fromCols 1 (scaledCauchy x y s t)
  have hd₁ (i : Fin k) : d₁ i ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hx h).symm)
  have hd₂ (j : Fin r) : d₂ j ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr (hxy i j).symm
  have hv : ∀ j, v j ≠ 0 := Sum.rec (fun i => div_ne_zero (hs i) (hd₁ i))
    (fun j => div_ne_zero (ht j) (hd₂ j))
  have hRows (i : Fin k) : G i ∈ generalizedReedSolomon α v k := by
    let a (j : Fin k) := (if j = i then 1 else 0) / v (.inl j)
    let p := Lagrange.interpolate univ x a
    let w (j : Sum (Fin k) (Fin r)) := v j * p.eval (α j)
    have hp : p.degree < k := by
      simpa only [card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := univ) a hx.injOn
    have hw : w ∈ generalizedReedSolomon α v k :=
      mem_generalizedReedSolomon.mpr ⟨_, eval_mem_reedSolomon α hp, rfl⟩
    have hRow (j : Fin k) : w (e j) = if j = i then 1 else 0 := by
      change v (.inl j) * p.eval (x j) = _
      rw [Lagrange.eval_interpolate_at_node a hx.injOn (mem_univ j)]
      exact mul_div_cancel₀ _ (hv (.inl j))
    have hEntry (j : Fin r) : w (.inr j) = G i (.inr j) := by
      rw [generalizedReedSolomon_systematic_row_eq_cauchy (α := α) (e := e) (j := .inr j) hx
        (fun i => hv (.inl i)) hw hRow (hxy i j).symm]
      rw [show G i (.inr j) = scaledCauchy x y s t i j from rfl, scaledCauchy_apply]
      change (t j / d₂ j * d₂ j) / ((s i / d₁ i * d₁ i) * (y j - x i)) = _
      rw [div_mul_cancel₀ _ (hd₂ j), div_mul_cancel₀ _ (hd₁ i)]
    have hEq : w = G i := by
      funext j
      cases j with
      | inl j =>
        change w (e j) = G i (.inl j)
        simpa only [G, Matrix.fromCols_apply_inl, Matrix.one_apply, eq_comm] using hRow j
      | inr j => exact hEntry j
    exact hEq ▸ hw
  have hSystematic (u : Fin k → F) (i : Fin k) :
      (G.transpose.mulVecLin u) (.inl i) = u i := by
    change ((Matrix.fromCols 1 (scaledCauchy x y s t)).transpose.mulVecLin u) (.inl i) = u i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_fromCols, Matrix.vecMul_one]
    rfl
  have hInj : Function.Injective G.transpose.mulVecLin := by
    intro u w h
    funext i
    rw [← hSystematic u i, ← hSystematic w i, h]
  refine ⟨v, hv, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [Matrix.range_mulVecLin, Matrix.col_transpose, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hRows i
  · rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_fin_fun,
      finrank_generalizedReedSolomon hv, ← range_reedSolomonEncode]
    simpa only [Module.finrank_fin_fun] using (reedSolomonEncode α k).finrank_range_le

/-- The non-information block of a finite-locator systematic GRS generator is a
scaled Cauchy block. Specialize to a finite field and distinct parity locators for the
finite-locator direction of [Roth2006], Problem 5.9(1). The identity block forces the
information locators to be distinct and their weights to be nonzero. -/
theorem exists_cauchy_block_of_generalizedReedSolomon_systematic {k r : ℕ}
    {x : Fin k → F} {y : Fin r → F}
    (hxy : ∀ i j, x i ≠ y j) {v : Sum (Fin k) (Fin r) → F}
    (hv : ∀ j : Fin r, v (.inr j) ≠ 0) (G : Matrix (Fin k) (Sum (Fin k) (Fin r)) F)
    (hInfo : G.toCols₁ = 1)
    (hCode : LinearMap.range G.transpose.mulVecLin = generalizedReedSolomon (Sum.elim x y) v k) :
    ∃ (s : Fin k → F) (t : Fin r → F), (∀ i, s i ≠ 0) ∧ (∀ j, t j ≠ 0) ∧
      G.toCols₂ = scaledCauchy x y s t := by
  classical
  have hInfoEntry (i j : Fin k) : G i (.inl j) = if j = i then 1 else 0 := by
    simpa only [Matrix.toCols₁_apply, Matrix.one_apply, eq_comm] using congrFun (congrFun hInfo i) j
  let e : Fin k ↪ Sum (Fin k) (Fin r) := ⟨Sum.inl, Sum.inl_injective⟩
  have hRows (i : Fin k) : G i ∈ generalizedReedSolomon (Sum.elim x y) v k := by
    rw [← hCode, Matrix.range_mulVecLin, Matrix.col_transpose]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hvInfo (i : Fin k) : v (.inl i) ≠ 0 := by
    obtain ⟨u, _, he⟩ := mem_generalizedReedSolomon.mp (hRows i)
    intro hz
    have hi := congrFun he (.inl i)
    rw [hz, zero_mul, hInfoEntry i i, ite_eq_left rfl] at hi
    exact zero_ne_one hi
  have hx : Function.Injective x := by
    intro i j hLoc
    by_contra hij
    obtain ⟨u, hu, he⟩ := mem_generalizedReedSolomon.mp (hRows i)
    obtain ⟨p, _, rfl⟩ := mem_reedSolomon.mp hu
    have hi : v (.inl i) * p.eval (x i) = 1 := (congrFun he (.inl i)).trans
      ((hInfoEntry i i).trans (ite_eq_left rfl))
    have hj : v (.inl j) * p.eval (x j) = 0 := (congrFun he (.inl j)).trans
      ((hInfoEntry i j).trans (ite_eq_right (fun h => hij h.symm)))
    rcases mul_eq_zero.mp hj with hvj | hpj
    · exact hvInfo j hvj
    · rw [hLoc, hpj, mul_zero] at hi
      exact zero_ne_one hi
  refine ⟨fun i => v (.inl i) * ∏ j ∈ univ.erase i, (x i - x j),
    fun j => v (.inr j) * ∏ i : Fin k, (y j - x i), ?_, ?_, ?_⟩
  · intro i
    exact mul_ne_zero (hvInfo i) (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hx h).symm))
  · intro j
    exact mul_ne_zero (hv j) (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hxy i j).symm)
  · ext i j
    rw [Matrix.toCols₂_apply, scaledCauchy_apply]
    exact generalizedReedSolomon_systematic_row_eq_cauchy
      (α := Sum.elim x y) (e := e) (j := .inr j) hx hvInfo (hRows i)
      (hInfoEntry i) (hxy i j).symm

-- A one-row systematic matrix with Cauchy block [3] realizes a length-two GRS code.
private example :
    ∃ v : Sum (Fin 1) (Fin 1) → ℚ, (∀ j, v j ≠ 0) ∧
      LinearMap.range
        (Matrix.fromCols 1 (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (3 : ℚ))).transpose.mulVecLin =
        generalizedReedSolomon (Sum.elim (fun _ => 0) (fun _ => 1)) v 1 := by
  have hBlock : scaledCauchy (fun _ : Fin 1 => (0 : ℚ)) (fun _ : Fin 1 => 1)
      (fun _ => 2) (fun _ => 6) = Matrix.of (fun _ _ => 3) := by
    ext i j
    norm_num [scaledCauchy_apply]
  have h := exists_generalizedReedSolomon_eq_cauchy_systematic
    (x := fun _ : Fin 1 => (0 : ℚ)) (y := fun _ : Fin 1 => 1)
    (Function.injective_of_subsingleton _) (fun _ _ => zero_ne_one)
    (fun _ => 2) (fun _ => 6) (fun _ => by decide) (fun _ => by decide)
  rwa [hBlock] at h

end Cauchy

end Cslib.Code
