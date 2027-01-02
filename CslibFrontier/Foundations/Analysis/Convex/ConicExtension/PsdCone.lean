/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/ConicExtension/PsdCone.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.ConicExtension.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real symmetric positive semidefinite cones: self-duality, faces, and niceness

Constructs the Euclidean space `symMatrixSpace r` of `r × r` real symmetric matrices equipped with
the Frobenius inner product `⟪A, B⟫_ℝ = Tr(A * B)` and the proper cone `psdProperCone r` (`S^r_+`)
of real symmetric positive semidefinite matrices, establishing the cone-theoretic properties needed
for PSD extension complexity [GouveiaParriloThomas2013, arXiv:1111.3164v2, Section 2 p. 5 and
Section 4.1 Example 4.2(2) p. 12]; [FioriniMassarPokuttaTiwaryDeWolf2015, arXiv:1111.0837v4,
Section 4, p. 16].

## Main definitions

* `Cslib.ForMathlib.ConicExtension.symMatrixSpace`, `symMatrixToMatrix`, `ofSymMatrix`: the
  Hilbert space of `r × r` real symmetric matrices.
* `Cslib.ForMathlib.ConicExtension.psdProperCone`: the real symmetric PSD proper cone `S^r_+`.
* `Cslib.ForMathlib.ConicExtension.embedTopLeft`, `projTopLeft`: isometric top-left block embedding
  and projection `S^k ⇄ S^r` (`k ≤ r`).
* `Cslib.ForMathlib.ConicExtension.embedBlockDiag`, `projBlockDiag`: block-diagonal embedding and
  projection `S^{r₁} × S^{r₂} ⇄ S^{r₁ + r₂}`.
* `Cslib.ForMathlib.ConicExtension.conjOrthogonalEquiv`: orthogonal congruence `X ↦ Qᵀ * X * Q` as
  a linear isometry equivalence on `symMatrixSpace r`.

## Main results

* `Cslib.ForMathlib.ConicExtension.symMatrixSpace_inner_eq_trace_mul`: Frobenius trace inner
  product identity `⟪A, B⟫_ℝ = Tr(A * B)`.
* `Cslib.ForMathlib.ConicExtension.innerDual_psdProperCone`: self-duality `(S^r_+)* = S^r_+`.
* `Cslib.ForMathlib.ConicExtension.mem_interior_psdProperCone_iff`: `interior S^r_+` consists of
  the positive definite matrices.
* `Cslib.ForMathlib.ConicExtension.exists_isometry_face_psdProperCone`: every face of `S^r_+` is
  orthogonally congruent to `S^k_+` for some `k ≤ r`
  [GouveiaParriloThomas2013, Example 4.2(2), p. 12].
* `Cslib.ForMathlib.ConicExtension.isNiceCone_psdProperCone`: `S^r_+` is a nice cone
  [GouveiaParriloThomas2013, Section 2, paragraph immediately after Corollary 2.6, p. 5]
  (Corollary 2.6 derives cone factorizations from niceness; Example 4.2(2), Section 4.1, p. 12
  supports the face-family classification).

## Attribution

Reuses `IsConeFace`, `IsNiceCone`, and `prodProperCone` from
`CslibFrontier.Foundations.Analysis.Convex.ConicExtension.Basic`, `PosSemidef.trace_mul_nonneg`
from `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, and real spectral
diagonalization from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral` (Samuel Schlesinger).

## References

* [GouveiaParriloThomas2013], Sections 2 and 4.1 (arXiv:1111.3164v2, Definition 2.5,
  Corollary 2.6, and the paragraph immediately after Corollary 2.6 on p. 5; Definition 4.1 and
  Example 4.2(2) on p. 12)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 4 (arXiv:1111.0837v4, p. 16)
-/

public section

open Matrix Set Finset
open scoped InnerProductSpace MatrixOrder Pointwise

namespace Cslib.ForMathlib.ConicExtension

/-! ### 1. Real symmetric matrices and the PSD cone `S^r_+` -/

section BasicCone

/-- The Euclidean space of `r × r` real symmetric matrices, realized as a submodule of
`EuclideanSpace ℝ (Fin r × Fin r)` so its inner product is the Frobenius product `Tr(A * B)`. -/
def symMatrixSpace (r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin r × Fin r)) where
  carrier := {A | ∀ i j, A (i, j) = A (j, i)}
  add_mem' {A B} hA hB i j := by
    simp only [PiLp.add_apply, hA i j, hB i j]
  zero_mem' i j := by
    simp only [PiLp.zero_apply]
  smul_mem' c {A} hA i j := by
    simp only [PiLp.smul_apply, hA i j]

/-- Membership characterization for `symMatrixSpace`. -/
@[simp, scoped grind =]
theorem mem_symMatrixSpace {r : ℕ} {A : EuclideanSpace ℝ (Fin r × Fin r)} :
    A ∈ symMatrixSpace r ↔ ∀ i j, A (i, j) = A (j, i) := by
  rfl

/-- Linear map viewing an element of `symMatrixSpace r` as an `r × r` real matrix. -/
def symMatrixToMatrix (r : ℕ) : symMatrixSpace r →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun A i j := A.val (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entrywise evaluation of `symMatrixToMatrix`. -/
theorem symMatrixToMatrix_apply {r : ℕ} (A : symMatrixSpace r) (i j : Fin r) :
    symMatrixToMatrix r A i j = A.val (i, j) := by
  rfl

/-- Every matrix coming from `symMatrixSpace r` is real symmetric (`IsHermitian`). -/
theorem symMatrixToMatrix_isHermitian {r : ℕ} (A : symMatrixSpace r) :
    (symMatrixToMatrix r A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symMatrixToMatrix_apply]
  exact A.property j i

/-- Construct an element of `symMatrixSpace r` from a real symmetric (`IsHermitian`) matrix. -/
def ofSymMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.IsHermitian) : symMatrixSpace r :=
  ⟨WithLp.toLp 2 fun p => M p.1 p.2, fun i j => by
    change M i j = M j i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hM.eq j) i⟩

/-- `symMatrixToMatrix` inverts `ofSymMatrix`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_ofSymMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.IsHermitian) :
    symMatrixToMatrix r (ofSymMatrix M hM) = M := by
  rfl

/-- Entrywise form of `symMatrixToMatrix_ofSymMatrix`. -/
theorem symMatrixToMatrix_ofSymMatrix_apply {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (hM : M.IsHermitian) (i j : Fin r) :
    symMatrixToMatrix r (ofSymMatrix M hM) i j = M i j := by
  rfl

/-- `ofSymMatrix` inverts `symMatrixToMatrix`. -/
@[simp, scoped grind =]
theorem ofSymMatrix_symMatrixToMatrix {r : ℕ} (A : symMatrixSpace r) :
    ofSymMatrix (symMatrixToMatrix r A) (symMatrixToMatrix_isHermitian A) = A := by
  ext ⟨i, j⟩
  rfl

/-- `symMatrixToMatrix r` is injective. -/
theorem symMatrixToMatrix_injective (r : ℕ) : Function.Injective (symMatrixToMatrix r) :=
  fun _ _ h => by
    ext ⟨i, j⟩
    exact congrFun (congrFun h i) j

/-- The inner product on `symMatrixSpace r` equals the Frobenius trace product `Tr(A * B)`. -/
theorem symMatrixSpace_inner_eq_trace_mul {r : ℕ} (A B : symMatrixSpace r) :
    ⟪A, B⟫_ℝ = (symMatrixToMatrix r A * symMatrixToMatrix r B).trace := by
  change ∑ p : Fin r × Fin r, B.val p * A.val p =
    ∑ i : Fin r, ∑ j : Fin r, A.val (i, j) * B.val (j, i)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, B.property j i]

/-- The **real symmetric positive semidefinite cone** `S^r_+` as a `ProperCone` in
`symMatrixSpace r` [GouveiaParriloThomas2013, Example 4.2(2), p. 12]. -/
def psdProperCone (r : ℕ) : ProperCone ℝ (symMatrixSpace r) where
  carrier := {A : symMatrixSpace r | (symMatrixToMatrix r A).PosSemidef}
  add_mem' {A B} hA hB := by
    change (symMatrixToMatrix r (A + B)).PosSemidef
    rw [map_add]
    exact hA.add hB
  zero_mem' := by
    change (symMatrixToMatrix r 0).PosSemidef
    rw [map_zero]
    exact PosSemidef.zero
  smul_mem' c {A} hA := by
    change (symMatrixToMatrix r (c • A)).PosSemidef
    rw [Nonneg.mk_smul, map_smul]
    exact hA.smul c.val_nonneg
  isClosed' := by
    have heq : {A : symMatrixSpace r | (symMatrixToMatrix r A).PosSemidef} =
        ⋂ x : Fin r → ℝ, {A : symMatrixSpace r | 0 ≤ x ⬝ᵥ symMatrixToMatrix r A *ᵥ x} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec,
        symMatrixToMatrix_isHermitian A, true_and, star_trivial]
    rw [heq]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    let f : symMatrixSpace r →ₗ[ℝ] ℝ :=
      { toFun := fun A => x ⬝ᵥ symMatrixToMatrix r A *ᵥ x
        map_add' := fun A B => by rw [map_add, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A => by
          rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    exact (LinearMap.toContinuousLinearMap f).continuous

/-- Membership in `psdProperCone r` is positive semidefiniteness of the underlying matrix. -/
@[simp, scoped grind =]
theorem mem_psdProperCone {r : ℕ} {A : symMatrixSpace r} :
    A ∈ psdProperCone r ↔ (symMatrixToMatrix r A).PosSemidef := by
  rfl

/-- **Self-duality of `S^r_+`** [FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, p. 16]:
`(S^r_+)* = S^r_+` under the Frobenius trace inner product. -/
theorem innerDual_psdProperCone (r : ℕ) :
    ProperCone.innerDual (psdProperCone r : Set (symMatrixSpace r)) = psdProperCone r := by
  ext B
  rw [ProperCone.mem_innerDual, mem_psdProperCone]
  refine ⟨fun hB => Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨symMatrixToMatrix_isHermitian B, fun x => ?_⟩,
    fun hB A hA => by
      rw [symMatrixSpace_inner_eq_trace_mul]
      exact (mem_psdProperCone.mp hA).trace_mul_nonneg hB⟩
  have hXpsd : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hnn := hB (show ofSymMatrix (Matrix.vecMulVec x x) hXpsd.isHermitian ∈ psdProperCone r
    from hXpsd)
  rw [symMatrixSpace_inner_eq_trace_mul, symMatrixToMatrix_ofSymMatrix] at hnn
  have htr : (Matrix.vecMulVec x x * symMatrixToMatrix r B).trace =
      x ⬝ᵥ symMatrixToMatrix r B *ᵥ x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simpa only [star_trivial, htr] using hnn

private theorem quadratic_abs_le_frobenius_mul_norm_sq {r : ℕ} (M : symMatrixSpace r)
    (x : Fin r → ℝ) :
    |x ⬝ᵥ symMatrixToMatrix r M *ᵥ x| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  have hXpsd : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  let X : symMatrixSpace r := ofSymMatrix (Matrix.vecMulVec x x) hXpsd.isHermitian
  have hinner : ⟪M, X⟫_ℝ = x ⬝ᵥ symMatrixToMatrix r M *ᵥ x := by
    rw [symMatrixSpace_inner_eq_trace_mul, symMatrixToMatrix_ofSymMatrix]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnormX : ‖X‖ = x ⬝ᵥ x := by
    have hsq : ‖X‖ ^ 2 = (x ⬝ᵥ x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, symMatrixSpace_inner_eq_trace_mul,
        symMatrixToMatrix_ofSymMatrix]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    nlinarith [norm_nonneg X]
  rw [← hinner, ← hnormX]
  exact abs_real_inner_le_norm M X

/-- The topological interior of `psdProperCone r` is the set of positive definite matrices. -/
theorem mem_interior_psdProperCone_iff {r : ℕ} {A : symMatrixSpace r} :
    A ∈ interior (psdProperCone r : Set (symMatrixSpace r)) ↔
      (symMatrixToMatrix r A).PosDef := by
  refine ⟨fun hA => Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨symMatrixToMatrix_isHermitian A, fun x hx => ?_⟩, fun hA => ?_⟩
  · let I : symMatrixSpace r := ofSymMatrix 1 Matrix.isHermitian_one
    obtain ⟨t, ht, hAt⟩ := exists_pos_smul_add_mem_of_mem_interior hA (-I)
    have hq := (mem_psdProperCone.mp hAt).dotProduct_mulVec_nonneg x
    simp only [map_add, map_smul, map_neg, I, symMatrixToMatrix_ofSymMatrix, star_trivial,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at hq
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (mul_self_pos.mpr hk)
        (Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ k))
    have : 0 < t * (x ⬝ᵥ x) := mul_pos ht hxx
    simpa only [star_trivial] using (by linarith : 0 < x ⬝ᵥ symMatrixToMatrix r A *ᵥ x)
  · obtain ⟨m, hm, hcoerc⟩ := hA.exists_pos_mul_re_dotProduct_self_le
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨m, hm, fun B hB => ?_⟩)
    rw [SetLike.mem_coe, mem_psdProperCone, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨symMatrixToMatrix_isHermitian B, fun x => ?_⟩
    have hball : ‖B - A‖ < m := by simpa only [Metric.mem_ball, dist_eq_norm] using hB
    have hdiff := (abs_le.mp (quadratic_abs_le_frobenius_mul_norm_sq (B - A) x)).1
    have hA' : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ symMatrixToMatrix r A *ᵥ x := by
      simpa only [RCLike.re_to_real, star_trivial] using hcoerc x
    have hB_eq : x ⬝ᵥ symMatrixToMatrix r B *ᵥ x =
        x ⬝ᵥ symMatrixToMatrix r A *ᵥ x + x ⬝ᵥ symMatrixToMatrix r (B - A) *ᵥ x := by
      rw [map_sub, Matrix.sub_mulVec, dotProduct_sub]
      ring
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hmul : ‖B - A‖ * (x ⬝ᵥ x) ≤ m * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hball.le hnn
    simpa only [star_trivial] using (by linarith : 0 ≤ x ⬝ᵥ symMatrixToMatrix r B *ᵥ x)

end BasicCone

/-! ### 2. Top-left block padding and block-diagonal embeddings -/

section BlockEmbeddings

private theorem sum_ite_lt_fin {k r : ℕ} (h : k ≤ r) (f : Fin k → ℝ) :
    (∑ i : Fin r, if hi : i.val < k then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin k, f i := by
  rw [← (finCongr (Nat.add_sub_of_le h)).sum_comp, Fin.sum_univ_add]
  have h2 : ∑ i : Fin (r - k),
      (if hi : ((finCongr (Nat.add_sub_of_le h)) (Fin.natAdd k i)).val < k then
        f ⟨_, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hi : ¬ ((finCongr (Nat.add_sub_of_le h)) (Fin.natAdd k i)).val < k :=
        Nat.not_lt.mpr (Nat.le_add_right k i.val)
      simp only [hi, ↓reduceDIte]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]

private theorem sum_ite_lt_fin_double {k r : ℕ} (h : k ≤ r) (g : Fin k → Fin k → ℝ) :
    (∑ i : Fin r, ∑ j : Fin r,
        if hi : i.val < k then if hj : j.val < k then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) =
      ∑ i : Fin k, ∑ j : Fin k, g i j := by
  have h1 : (∑ i : Fin r, ∑ j : Fin r,
      if hi : i.val < k then if hj : j.val < k then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) =
      ∑ i : Fin r, if hi : i.val < k then
        ∑ j : Fin r, if hj : j.val < k then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte, Finset.sum_const_zero]
  rw [h1, sum_ite_lt_fin h (fun a => ∑ j : Fin r, if hj : j.val < k then g a ⟨j.val, hj⟩ else 0)]
  exact Finset.sum_congr rfl fun i _ => sum_ite_lt_fin h (g i)

private def topLeftEntry {k r : ℕ} (X : symMatrixSpace k) (i j : Fin r) : ℝ :=
  if hi : i.val < k then if hj : j.val < k then
    symMatrixToMatrix k X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- Zero-padding embedding `S^k ↪ S^r` into the top-left `k × k` block (`k ≤ r`). -/
def embedTopLeft {k r : ℕ} (h : k ≤ r) : symMatrixSpace k →ₗᵢ[ℝ] symMatrixSpace r where
  toFun X := ofSymMatrix (Matrix.of (topLeftEntry X)) (by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, topLeftEntry, star_trivial]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp only [hi, hj, ↓reduceDIte, symMatrixToMatrix_apply]
    exact X.property ⟨j.val, hj⟩ ⟨i.val, hi⟩)
  map_add' X Y := symMatrixToMatrix_injective r <| Matrix.ext fun i j => by
    change topLeftEntry (X + Y) i j = topLeftEntry X i j + topLeftEntry Y i j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp only [topLeftEntry, hi, hj, ↓reduceDIte, map_add, Matrix.add_apply, add_zero]
  map_smul' c X := symMatrixToMatrix_injective r <| Matrix.ext fun i j => by
    change topLeftEntry (c • X) i j = c * topLeftEntry X i j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp only [topLeftEntry, hi, hj, ↓reduceDIte, map_smul, Matrix.smul_apply, smul_eq_mul,
        mul_zero]
  norm_map' X := by
    let Y : symMatrixSpace r := ofSymMatrix (Matrix.of (topLeftEntry X)) (by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, topLeftEntry, star_trivial]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
        simp only [hi, hj, ↓reduceDIte, symMatrixToMatrix_apply]
      exact X.property ⟨j.val, hj⟩ ⟨i.val, hi⟩)
    change ‖Y‖ = ‖X‖
    have hsq : ‖Y‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        symMatrixSpace_inner_eq_trace_mul, symMatrixSpace_inner_eq_trace_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← sum_ite_lt_fin_double h (fun a b =>
        symMatrixToMatrix k X a b * symMatrixToMatrix k X b a)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change topLeftEntry X i j * topLeftEntry X j i = _
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
        simp only [topLeftEntry, hi, hj, ↓reduceDIte, mul_zero]
    nlinarith [norm_nonneg Y, norm_nonneg X]

/-- Top-left `k × k` principal-block projection `S^r → S^k` (`k ≤ r`). -/
def projTopLeft {k r : ℕ} (h : k ≤ r) : symMatrixSpace r →ₗ[ℝ] symMatrixSpace k where
  toFun A := ofSymMatrix ((symMatrixToMatrix r A).submatrix (Fin.castLE h) (Fin.castLE h)) (by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial,
      symMatrixToMatrix_apply]
    exact A.property (Fin.castLE h j) (Fin.castLE h i))
  map_add' _ _ := by
    apply symMatrixToMatrix_injective
    ext i j
    rfl
  map_smul' _ _ := by
    apply symMatrixToMatrix_injective
    ext i j
    rfl

/-- Entrywise evaluation of `embedTopLeft h X`. -/
theorem symMatrixToMatrix_embedTopLeft {k r : ℕ} (h : k ≤ r) (X : symMatrixSpace k)
    (i j : Fin r) :
    symMatrixToMatrix r (embedTopLeft h X) i j =
      if hi : i.val < k then if hj : j.val < k then
        symMatrixToMatrix k X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := by
  rfl

/-- Entrywise evaluation of `projTopLeft h A`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_projTopLeft {k r : ℕ} (h : k ≤ r) (A : symMatrixSpace r) (i j : Fin k) :
    symMatrixToMatrix k (projTopLeft h A) i j =
      symMatrixToMatrix r A (Fin.castLE h i) (Fin.castLE h j) := by
  rfl

/-- `projTopLeft h` is a left inverse to `embedTopLeft h`. -/
@[simp, scoped grind =]
theorem projTopLeft_embedTopLeft {k r : ℕ} (h : k ≤ r) (X : symMatrixSpace k) :
    projTopLeft h (embedTopLeft h X) = X := by
  apply symMatrixToMatrix_injective
  ext i j
  simp only [symMatrixToMatrix_projTopLeft, symMatrixToMatrix_embedTopLeft, Fin.val_castLE,
    i.isLt, j.isLt, ↓reduceDIte, Fin.eta]

/-- `embedTopLeft h` reflects and preserves positive semidefiniteness. -/
theorem embedTopLeft_mem_psdProperCone_iff {k r : ℕ} (h : k ≤ r) (X : symMatrixSpace k) :
    embedTopLeft h X ∈ psdProperCone r ↔ X ∈ psdProperCone k := by
  refine ⟨fun hX => ?_, fun hX => ?_⟩
  · have hsub := (mem_psdProperCone.mp hX).submatrix (Fin.castLE h)
    have heq : (symMatrixToMatrix r (embedTopLeft h X)).submatrix (Fin.castLE h) (Fin.castLE h) =
        symMatrixToMatrix k X := by
      ext i j
      simp only [Matrix.submatrix_apply, symMatrixToMatrix_embedTopLeft, Fin.val_castLE,
        i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    exact mem_psdProperCone.mpr (heq ▸ hsub)
  · rw [mem_psdProperCone, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨symMatrixToMatrix_isHermitian _, fun x => ?_⟩
    have hq : x ⬝ᵥ symMatrixToMatrix r (embedTopLeft h X) *ᵥ x =
        (fun i : Fin k => x (Fin.castLE h i)) ⬝ᵥ
          symMatrixToMatrix k X *ᵥ (fun i : Fin k => x (Fin.castLE h i)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, symMatrixToMatrix_embedTopLeft]
      rw [← sum_ite_lt_fin_double h (fun a b =>
        x (Fin.castLE h a) * (symMatrixToMatrix k X a b * x (Fin.castLE h b)))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
        simp only [hi, hj, ↓reduceDIte, mul_zero, zero_mul, Fin.castLE_mk, Fin.eta]
    simpa only [star_trivial, hq] using
      (mem_psdProperCone.mp hX).dotProduct_mulVec_nonneg (fun i : Fin k => x (Fin.castLE h i))

/-- `projTopLeft h` preserves `psdProperCone`. -/
theorem projTopLeft_mem_psdProperCone {k r : ℕ} (h : k ≤ r) {A : symMatrixSpace r}
    (hA : A ∈ psdProperCone r) : projTopLeft h A ∈ psdProperCone k :=
  mem_psdProperCone.mpr ((mem_psdProperCone.mp hA).submatrix (Fin.castLE h))

private def blockDiagEntry {r₁ r₂ : ℕ}
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) (i j : Fin (r₁ + r₂)) : ℝ :=
  if hi : i.val < r₁ then
    if hj : j.val < r₁ then symMatrixToMatrix r₁ (WithLp.ofLp p).1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else if hj : j.val < r₁ then 0
  else symMatrixToMatrix r₂ (WithLp.ofLp p).2 ⟨i.val - r₁, by omega⟩ ⟨j.val - r₁, by omega⟩

/-- Block-diagonal embedding `S^{r₁} × S^{r₂} ↪ S^{r₁ + r₂}`. -/
def embedBlockDiag (r₁ r₂ : ℕ) :
    WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂) →ₗ[ℝ] symMatrixSpace (r₁ + r₂) where
  toFun p := ofSymMatrix (Matrix.of (blockDiagEntry p)) (by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, blockDiagEntry, star_trivial]
    by_cases hi : i.val < r₁ <;> by_cases hj : j.val < r₁ <;>
      simp only [hi, hj, ↓reduceDIte, symMatrixToMatrix_apply]
    · exact (WithLp.ofLp p).1.property ⟨j.val, hj⟩ ⟨i.val, hi⟩
    · exact (WithLp.ofLp p).2.property ⟨j.val - r₁, by omega⟩ ⟨i.val - r₁, by omega⟩)
  map_add' p q := symMatrixToMatrix_injective (r₁ + r₂) <| Matrix.ext fun i j => by
    change blockDiagEntry (p + q) i j = blockDiagEntry p i j + blockDiagEntry q i j
    by_cases hi : i.val < r₁ <;> by_cases hj : j.val < r₁ <;>
      simp only [blockDiagEntry, hi, hj, ↓reduceDIte, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
        map_add, Matrix.add_apply, add_zero]
  map_smul' c p := symMatrixToMatrix_injective (r₁ + r₂) <| Matrix.ext fun i j => by
    change blockDiagEntry (c • p) i j = c * blockDiagEntry p i j
    by_cases hi : i.val < r₁ <;> by_cases hj : j.val < r₁ <;>
      simp only [blockDiagEntry, hi, hj, ↓reduceDIte, WithLp.ofLp_smul, Prod.smul_fst,
        Prod.smul_snd, map_smul, Matrix.smul_apply, smul_eq_mul, mul_zero]

/-- Block-diagonal projection `S^{r₁ + r₂} → S^{r₁} × S^{r₂}`. -/
def projBlockDiag (r₁ r₂ : ℕ) :
    symMatrixSpace (r₁ + r₂) →ₗ[ℝ] WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂) where
  toFun A := WithLp.toLp 2 (
    ofSymMatrix ((symMatrixToMatrix (r₁ + r₂) A).submatrix (Fin.castAdd r₂) (Fin.castAdd r₂)) (by
      ext i j
      exact A.property (Fin.castAdd r₂ j) (Fin.castAdd r₂ i)),
    ofSymMatrix ((symMatrixToMatrix (r₁ + r₂) A).submatrix (Fin.natAdd r₁) (Fin.natAdd r₁)) (by
      ext i j
      exact A.property (Fin.natAdd r₁ j) (Fin.natAdd r₁ i)))
  map_add' _ _ := (WithLp.equiv 2 _).injective <|
    Prod.ext (symMatrixToMatrix_injective r₁ rfl) (symMatrixToMatrix_injective r₂ rfl)
  map_smul' _ _ := (WithLp.equiv 2 _).injective <|
    Prod.ext (symMatrixToMatrix_injective r₁ rfl) (symMatrixToMatrix_injective r₂ rfl)

/-- Top-left block entry of `embedBlockDiag`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_embedBlockDiag_castAdd_castAdd (r₁ r₂ : ℕ)
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) (i j : Fin r₁) :
    symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p) (Fin.castAdd r₂ i) (Fin.castAdd r₂ j) =
      symMatrixToMatrix r₁ (WithLp.ofLp p).1 i j := by
  change blockDiagEntry p (Fin.castAdd r₂ i) (Fin.castAdd r₂ j) = _
  simp only [blockDiagEntry, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]

/-- Top-right off-diagonal block entry of `embedBlockDiag`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_embedBlockDiag_castAdd_natAdd (r₁ r₂ : ℕ)
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) (i : Fin r₁) (j : Fin r₂) :
    symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p) (Fin.castAdd r₂ i) (Fin.natAdd r₁ j) =
      0 := by
  have hj : ¬ r₁ + j.val < r₁ := by omega
  change blockDiagEntry p (Fin.castAdd r₂ i) (Fin.natAdd r₁ j) = 0
  simp only [blockDiagEntry, Fin.val_castAdd, Fin.val_natAdd, i.isLt, hj, ↓reduceDIte]

/-- Bottom-left off-diagonal block entry of `embedBlockDiag`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_embedBlockDiag_natAdd_castAdd (r₁ r₂ : ℕ)
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) (i : Fin r₂) (j : Fin r₁) :
    symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p) (Fin.natAdd r₁ i) (Fin.castAdd r₂ j) =
      0 := by
  have hi : ¬ r₁ + i.val < r₁ := by omega
  change blockDiagEntry p (Fin.natAdd r₁ i) (Fin.castAdd r₂ j) = 0
  simp only [blockDiagEntry, Fin.val_natAdd, Fin.val_castAdd, hi, j.isLt, ↓reduceDIte]

/-- Bottom-right block entry of `embedBlockDiag`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_embedBlockDiag_natAdd_natAdd (r₁ r₂ : ℕ)
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) (i j : Fin r₂) :
    symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p) (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) =
      symMatrixToMatrix r₂ (WithLp.ofLp p).2 i j := by
  have hi : ¬ r₁ + i.val < r₁ := by omega
  have hj : ¬ r₁ + j.val < r₁ := by omega
  change blockDiagEntry p (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) = _
  simp only [blockDiagEntry, Fin.val_natAdd, hi, hj, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Top-left block evaluation of `projBlockDiag`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_projBlockDiag_fst (r₁ r₂ : ℕ) (A : symMatrixSpace (r₁ + r₂))
    (i j : Fin r₁) :
    symMatrixToMatrix r₁ (projBlockDiag r₁ r₂ A).fst i j =
      symMatrixToMatrix (r₁ + r₂) A (Fin.castAdd r₂ i) (Fin.castAdd r₂ j) := by
  rfl

/-- Bottom-right block evaluation of `projBlockDiag`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_projBlockDiag_snd (r₁ r₂ : ℕ) (A : symMatrixSpace (r₁ + r₂))
    (i j : Fin r₂) :
    symMatrixToMatrix r₂ (projBlockDiag r₁ r₂ A).snd i j =
      symMatrixToMatrix (r₁ + r₂) A (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) := by
  rfl

/-- `projBlockDiag` is a left inverse to `embedBlockDiag`. -/
@[simp, scoped grind =]
theorem projBlockDiag_embedBlockDiag (r₁ r₂ : ℕ)
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) :
    projBlockDiag r₁ r₂ (embedBlockDiag r₁ r₂ p) = p := by
  apply (WithLp.equiv 2 (symMatrixSpace r₁ × symMatrixSpace r₂)).injective
  refine Prod.ext (symMatrixToMatrix_injective r₁ ?_) (symMatrixToMatrix_injective r₂ ?_)
  · ext i j
    exact symMatrixToMatrix_embedBlockDiag_castAdd_castAdd r₁ r₂ p i j
  · ext i j
    exact symMatrixToMatrix_embedBlockDiag_natAdd_natAdd r₁ r₂ p i j

/-- `embedBlockDiag` reflects and preserves positive semidefiniteness. -/
theorem embedBlockDiag_mem_psdProperCone_iff (r₁ r₂ : ℕ)
    (p : WithLp 2 (symMatrixSpace r₁ × symMatrixSpace r₂)) :
    p ∈ prodProperCone (psdProperCone r₁) (psdProperCone r₂) ↔
      embedBlockDiag r₁ r₂ p ∈ psdProperCone (r₁ + r₂) := by
  rw [mem_prodProperCone]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun hp => ?_⟩
  · rw [mem_psdProperCone, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨symMatrixToMatrix_isHermitian _, fun x => ?_⟩
    have hq : x ⬝ᵥ symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p) *ᵥ x =
        (fun i => x (Fin.castAdd r₂ i)) ⬝ᵥ
          symMatrixToMatrix r₁ (WithLp.ofLp p).1 *ᵥ (fun i => x (Fin.castAdd r₂ i)) +
        (fun i => x (Fin.natAdd r₁ i)) ⬝ᵥ
          symMatrixToMatrix r₂ (WithLp.ofLp p).2 *ᵥ (fun i => x (Fin.natAdd r₁ i)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fin.sum_univ_add,
        symMatrixToMatrix_embedBlockDiag_castAdd_castAdd,
        symMatrixToMatrix_embedBlockDiag_castAdd_natAdd,
        symMatrixToMatrix_embedBlockDiag_natAdd_castAdd,
        symMatrixToMatrix_embedBlockDiag_natAdd_natAdd, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
    simpa only [star_trivial, hq] using add_nonneg
      ((mem_psdProperCone.mp h1).dotProduct_mulVec_nonneg (fun i => x (Fin.castAdd r₂ i)))
      ((mem_psdProperCone.mp h2).dotProduct_mulVec_nonneg (fun i => x (Fin.natAdd r₁ i)))
  · have hpsd := mem_psdProperCone.mp hp
    have h1 : symMatrixToMatrix r₁ (WithLp.ofLp p).1 =
        (symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p)).submatrix
          (Fin.castAdd r₂) (Fin.castAdd r₂) := by
      ext i j
      exact (symMatrixToMatrix_embedBlockDiag_castAdd_castAdd r₁ r₂ p i j).symm
    have h2 : symMatrixToMatrix r₂ (WithLp.ofLp p).2 =
        (symMatrixToMatrix (r₁ + r₂) (embedBlockDiag r₁ r₂ p)).submatrix
          (Fin.natAdd r₁) (Fin.natAdd r₁) := by
      ext i j
      exact (symMatrixToMatrix_embedBlockDiag_natAdd_natAdd r₁ r₂ p i j).symm
    exact ⟨mem_psdProperCone.mpr (h1 ▸ hpsd.submatrix (Fin.castAdd r₂)),
      mem_psdProperCone.mpr (h2 ▸ hpsd.submatrix (Fin.natAdd r₁))⟩

end BlockEmbeddings

/-! ### 3. Facial structure and niceness of `S^r_+` ([GouveiaParriloThomas2013, §2 & Ex. 4.2(2)]) -/

section PsdFaces

private theorem conj_isHermitian {r : ℕ} (U : Matrix (Fin r) (Fin r) ℝ) (X : symMatrixSpace r) :
    (Uᵀ * symMatrixToMatrix r X * U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show (symMatrixToMatrix r X)ᵀ = symMatrixToMatrix r X by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (symMatrixToMatrix_isHermitian X).eq,
    Matrix.mul_assoc]

private def conjLin {r : ℕ} (U : Matrix (Fin r) (Fin r) ℝ) :
    symMatrixSpace r →ₗ[ℝ] symMatrixSpace r where
  toFun X := ofSymMatrix (Uᵀ * symMatrixToMatrix r X * U) (conj_isHermitian U X)
  map_add' X Y := symMatrixToMatrix_injective r (by
    simp only [map_add, symMatrixToMatrix_ofSymMatrix, Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := symMatrixToMatrix_injective r (by
    simp only [map_smul, RingHom.id_apply, symMatrixToMatrix_ofSymMatrix, Matrix.mul_smul,
      Matrix.smul_mul])

private theorem conjLin_comp_id {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ} (h : U * Uᵀ = 1)
    (X : symMatrixSpace r) : conjLin Uᵀ (conjLin U X) = X := by
  apply symMatrixToMatrix_injective
  simp only [conjLin, LinearMap.coe_mk, AddHom.coe_mk, symMatrixToMatrix_ofSymMatrix,
    Matrix.transpose_transpose]
  calc U * (Uᵀ * symMatrixToMatrix r X * U) * Uᵀ
      = (U * Uᵀ) * symMatrixToMatrix r X * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = symMatrixToMatrix r X := by rw [h, Matrix.one_mul, Matrix.mul_one]

private theorem conjLin_norm {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQQT : Q * Qᵀ = 1)
    (X : symMatrixSpace r) : ‖conjLin Q X‖ = ‖X‖ := by
  have hsq : ‖conjLin Q X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      symMatrixSpace_inner_eq_trace_mul, symMatrixSpace_inner_eq_trace_mul]
    simp only [conjLin, LinearMap.coe_mk, AddHom.coe_mk, symMatrixToMatrix_ofSymMatrix]
    have hmul : (Qᵀ * symMatrixToMatrix r X * Q) * (Qᵀ * symMatrixToMatrix r X * Q) =
        Qᵀ * (symMatrixToMatrix r X * symMatrixToMatrix r X) * Q := by
      calc _ = Qᵀ * symMatrixToMatrix r X * (Q * Qᵀ) * symMatrixToMatrix r X * Q := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hQQT, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQQT, Matrix.one_mul]
  nlinarith [norm_nonneg (conjLin Q X), norm_nonneg X]

private theorem conjLin_comp_id_right {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQTQ : Qᵀ * Q = 1)
    (X : symMatrixSpace r) : conjLin Q (conjLin Qᵀ X) = X := by
  simpa only [Matrix.transpose_transpose] using
    conjLin_comp_id (U := Qᵀ) (by simpa only [Matrix.transpose_transpose] using hQTQ) X

/-- Orthogonal congruence `X ↦ Qᵀ * X * Q` as a linear isometry equivalence on
`symMatrixSpace r`. -/
def conjOrthogonalEquiv {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ)
    (hQTQ : Qᵀ * Q = 1) :
    symMatrixSpace r ≃ₗᵢ[ℝ] symMatrixSpace r :=
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  { toLinearEquiv :=
      { toLinearMap := conjLin Q
        invFun := conjLin Qᵀ
        left_inv := conjLin_comp_id hQQT
        right_inv := conjLin_comp_id_right hQTQ }
    norm_map' := conjLin_norm hQQT }

/-- Matrix formula for `conjOrthogonalEquiv`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_conjOrthogonalEquiv {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ)
    (hQTQ : Qᵀ * Q = 1) (X : symMatrixSpace r) :
    symMatrixToMatrix r (conjOrthogonalEquiv Q hQTQ X) =
      Qᵀ * symMatrixToMatrix r X * Q := by
  rfl

/-- Matrix formula for `(conjOrthogonalEquiv Q hQTQ).symm`. -/
@[simp, scoped grind =]
theorem symMatrixToMatrix_conjOrthogonalEquiv_symm {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ)
    (hQTQ : Qᵀ * Q = 1) (X : symMatrixSpace r) :
    symMatrixToMatrix r ((conjOrthogonalEquiv Q hQTQ).symm X) =
      Q * symMatrixToMatrix r X * Qᵀ := by
  change symMatrixToMatrix r (conjLin Qᵀ X) = _
  simp only [conjLin, LinearMap.coe_mk, AddHom.coe_mk, symMatrixToMatrix_ofSymMatrix,
    Matrix.transpose_transpose]

/-- Orthogonal congruence preserves and reflects `psdProperCone r`. -/
theorem conjOrthogonalEquiv_mem_psdProperCone_iff {r : ℕ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQTQ : Qᵀ * Q = 1) (X : symMatrixSpace r) :
    conjOrthogonalEquiv Q hQTQ X ∈ psdProperCone r ↔ X ∈ psdProperCone r := by
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (mem_psdProperCone.mp h).conjTranspose_mul_mul_same Qᵀ
    have heq : (Qᵀ)ᴴ * (Qᵀ * symMatrixToMatrix r X * Q) * Qᵀ = symMatrixToMatrix r X := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      calc Q * (Qᵀ * symMatrixToMatrix r X * Q) * Qᵀ
          = (Q * Qᵀ) * symMatrixToMatrix r X * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = symMatrixToMatrix r X := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
    exact mem_psdProperCone.mpr (heq ▸ h1)
  · rw [mem_psdProperCone, symMatrixToMatrix_conjOrthogonalEquiv]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (mem_psdProperCone.mp h).conjTranspose_mul_mul_same Q

private theorem conjOrthogonalEquiv_ker_le {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQTQ : Qᵀ * Q = 1) {X Y : symMatrixSpace r}
    (hXY : LinearMap.ker (symMatrixToMatrix r X).mulVecLin ≤
      LinearMap.ker (symMatrixToMatrix r Y).mulVecLin) :
    LinearMap.ker (symMatrixToMatrix r (conjOrthogonalEquiv Q hQTQ X)).mulVecLin ≤
      LinearMap.ker (symMatrixToMatrix r (conjOrthogonalEquiv Q hQTQ Y)).mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, symMatrixToMatrix_conjOrthogonalEquiv] at hv ⊢
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hv1 : symMatrixToMatrix r X *ᵥ (Q *ᵥ v) = 0 := by
    have h1 := congrArg (Q *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQT,
      Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  have hv2 : symMatrixToMatrix r Y *ᵥ (Q *ᵥ v) = 0 :=
    LinearMap.mem_ker.mp (hXY (LinearMap.mem_ker.mpr hv1))
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv2, Matrix.mulVec_zero]

private theorem posSemidef_add_mulVec_eq_zero_iff {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : Fin r → ℝ) :
    (A + B) *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [Matrix.add_mulVec, h1, h2, add_zero]⟩
  have hq : v ⬝ᵥ A *ᵥ v + v ⬝ᵥ B *ᵥ v = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h, dotProduct_zero]
  have h1 : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ v ⬝ᵥ B *ᵥ v := by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v
  exact ⟨hA.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using (by linarith)),
    hB.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using (by linarith))⟩

private theorem exists_min_ker_in_face {r : ℕ} {F : ProperCone ℝ (symMatrixSpace r)}
    (hF : IsConeFace (psdProperCone r) F) :
    ∃ A₀ ∈ F, ∀ B ∈ F, LinearMap.ker (symMatrixToMatrix r A₀).mulVecLin ≤
      LinearMap.ker (symMatrixToMatrix r B).mulVecLin := by
  have hsub := (isConeFace_iff.mp hF).subset
  let S : Set ℕ :=
    (fun A : F => Module.finrank ℝ (LinearMap.ker (symMatrixToMatrix r A).mulVecLin)) '' Set.univ
  obtain ⟨⟨A₀, hA₀⟩, _, hmin⟩ :=
    Nat.sInf_mem (⟨_, ⟨⟨0, F.zero_mem⟩, Set.mem_univ _, rfl⟩⟩ : S.Nonempty)
  refine ⟨A₀, hA₀, fun B hB => ?_⟩
  have hle : LinearMap.ker (symMatrixToMatrix r (A₀ + B)).mulVecLin ≤
      LinearMap.ker (symMatrixToMatrix r A₀).mulVecLin := fun v hv => by
    have hv' : (symMatrixToMatrix r A₀ + symMatrixToMatrix r B) *ᵥ v = 0 := by
      rw [← LinearMap.map_add]
      exact LinearMap.mem_ker.mp hv
    exact LinearMap.mem_ker.mpr
      ((posSemidef_add_mulVec_eq_zero_iff (hsub hA₀) (hsub hB) v).mp hv').1
  have hfin : Module.finrank ℝ (LinearMap.ker (symMatrixToMatrix r A₀).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (symMatrixToMatrix r (A₀ + B)).mulVecLin) := by
    calc Module.finrank ℝ (LinearMap.ker (symMatrixToMatrix r A₀).mulVecLin)
        = sInf S := hmin
      _ ≤ _ := Nat.sInf_le ⟨⟨A₀ + B, F.add_mem hA₀ hB⟩, Set.mem_univ _, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle hfin
  exact fun v hv => by
    have hv' : (symMatrixToMatrix r A₀ + symMatrixToMatrix r B) *ᵥ v = 0 := by
      rw [← LinearMap.map_add]
      exact LinearMap.mem_ker.mp (heq.symm ▸ hv)
    exact LinearMap.mem_ker.mpr
      ((posSemidef_add_mulVec_eq_zero_iff (hsub hA₀) (hsub hB) v).mp hv').2

/-- **Positive-block orthogonal diagonalization** in `S^r_+`: every `A₀ ∈ psdProperCone r` is
orthogonally congruent to a top-left strictly positive diagonal block `embedTopLeft hk (diag d)`. -/
theorem exists_conjOrthogonal_diagonal_pos {r : ℕ} {A₀ : symMatrixSpace r}
    (hA₀ : A₀ ∈ psdProperCone r) :
    ∃ (k : ℕ) (hk : k ≤ r) (Q : Matrix (Fin r) (Fin r) ℝ) (hQTQ : Qᵀ * Q = 1)
      (d : Fin k → ℝ),
      (∀ i, 0 < d i) ∧
      conjOrthogonalEquiv Q hQTQ A₀ =
        embedTopLeft hk (ofSymMatrix (Matrix.diagonal d) (Matrix.isHermitian_diagonal d)) := by
  classical
  have hH := (mem_psdProperCone.mp hA₀).isHermitian
  let ev := hH.eigenvalues
  let k := Fintype.card {i : Fin r // 0 < ev i}
  have hk : k ≤ r := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin r)
  let ePos : Fin k ≃ {i : Fin r // 0 < ev i} := (Fintype.equivFin _).symm
  let eZero : Fin (r - k) ≃ {i : Fin r // ¬ 0 < ev i} :=
    (finCongr (by rw [Fintype.card_subtype_compl, Fintype.card_fin])).trans
      (Fintype.equivFin _).symm
  let splitFin : Fin r ≃ Fin k ⊕ Fin (r - k) :=
    (finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm
  let π : Fin r ≃ Fin r :=
    splitFin.trans ((ePos.sumCongr eZero).trans (Equiv.sumCompl _))
  let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
  have hUTU := Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_transpose_mul_self hH
  let Q : Matrix (Fin r) (Fin r) ℝ := U.submatrix id π
  have hQTQ : Qᵀ * Q = 1 := Matrix.ext fun i j => by
    simpa only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, π.injective.eq_iff] using congrFun (congrFun hUTU (π i)) (π j)
  refine ⟨k, hk, Q, hQTQ, fun i => ev (ePos i).val, fun i => (ePos i).property,
    symMatrixToMatrix_injective r ?_⟩
  have hQdiag : Qᵀ * symMatrixToMatrix r A₀ * Q = (Matrix.diagonal ev).submatrix π π := by
    have hUdiag : Uᵀ * symMatrixToMatrix r A₀ * U = Matrix.diagonal ev := by
      rw [Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose hH,
        show Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) by
          simp only [Matrix.mul_assoc], hUTU, Matrix.one_mul, Matrix.mul_one]
    exact hUdiag ▸ Matrix.ext fun i j => by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [symMatrixToMatrix_conjOrthogonalEquiv, hQdiag]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, π.injective.eq_iff,
    symMatrixToMatrix_embedTopLeft, symMatrixToMatrix_ofSymMatrix_apply]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
    split_ifs with hij
    · obtain rfl : i = j := Fin.ext hij
      have hsplit : splitFin i = Sum.inl ⟨i.val, hi⟩ := finSumFinEquiv.injective (Fin.ext (by
        simp only [splitFin, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd]))
      simp only [π, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
    · rfl
  · simp only [hi, hj, show i ≠ j from fun h => hj (h ▸ hi), ↓reduceDIte, ↓reduceIte]
  · simp only [hi, show i ≠ j from fun h => hi (h.symm ▸ hj), ↓reduceDIte, ↓reduceIte]
  · simp only [hi, ↓reduceDIte]
    split_ifs with hij
    · have hsplit : splitFin i = Sum.inr ⟨i.val - k, by omega⟩ := finSumFinEquiv.injective
        (Fin.ext (by
          simp only [splitFin, Equiv.trans_apply, Equiv.apply_symm_apply,
            finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          omega))
      exact le_antisymm (not_lt.mp (by
        simpa only [π, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.sumCompl_apply_inr] using (eZero ⟨i.val - k, by omega⟩).property))
        ((mem_psdProperCone.mp hA₀).eigenvalues_nonneg _)
    · rfl

private theorem mulVec_single_one_apply {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (a l : Fin r) :
    (M *ᵥ Pi.single l 1) a = M a l := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Facial classification of `S^r_+`** [GouveiaParriloThomas2013, Example 4.2(2), p. 12]:
every cone face `F` of `psdProperCone r` is orthogonally congruent to `embedTopLeft hk '' S^k_+`
for some `k ≤ r`, witnessing that `(S^r_+)_{r ∈ ℕ}` is a closed cone family. -/
theorem exists_isometry_face_psdProperCone {r : ℕ} {F : ProperCone ℝ (symMatrixSpace r)}
    (hF : IsConeFace (psdProperCone r) F) :
    ∃ (k : ℕ) (hk : k ≤ r) (Φ : symMatrixSpace r ≃ₗᵢ[ℝ] symMatrixSpace r),
      (∀ A, A ∈ psdProperCone r ↔ Φ A ∈ psdProperCone r) ∧
      ∀ A, A ∈ F ↔ ∃ X ∈ psdProperCone k, Φ A = embedTopLeft hk X := by
  have hFext := isConeFace_iff.mp hF
  obtain ⟨A₀, hA₀F, hker⟩ := exists_min_ker_in_face hF
  obtain ⟨k, hk, Q, hQTQ, d, hd_pos, hA₀_diag⟩ :=
    exists_conjOrthogonal_diagonal_pos (hFext.subset hA₀F)
  let Φ := conjOrthogonalEquiv Q hQTQ
  have hΦ_psd (X : symMatrixSpace r) : X ∈ psdProperCone r ↔ Φ X ∈ psdProperCone r :=
    (conjOrthogonalEquiv_mem_psdProperCone_iff hQTQ X).symm
  refine ⟨k, hk, Φ, hΦ_psd, fun A => ⟨fun hAF => ?_, ?_⟩⟩
  · refine ⟨projTopLeft hk (Φ A),
      projTopLeft_mem_psdProperCone hk ((hΦ_psd A).mp (hFext.subset hAF)),
      symMatrixToMatrix_injective r <| Matrix.ext fun i j => ?_⟩
    simp only [symMatrixToMatrix_embedTopLeft, symMatrixToMatrix_projTopLeft]
    have hzero_col (l : Fin r) (hl : ¬ l.val < k) :
        symMatrixToMatrix r (Φ A) *ᵥ Pi.single l 1 = 0 :=
      LinearMap.mem_ker.mp
        (conjOrthogonalEquiv_ker_le hQTQ (hker A hAF) (LinearMap.mem_ker.mpr <| by
          ext a
          change (symMatrixToMatrix r (Φ A₀) *ᵥ Pi.single l 1) a = 0
          rw [mulVec_single_one_apply, hA₀_diag, symMatrixToMatrix_embedTopLeft]
          by_cases ha : a.val < k <;> simp only [ha, hl, ↓reduceDIte]))
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      rfl
    · simp only [hi, hj, ↓reduceDIte]
      simpa only [mulVec_single_one_apply, Pi.zero_apply] using congrFun (hzero_col j hj) i
    · simp only [hi, ↓reduceDIte]
      rw [symMatrixToMatrix_apply, (Φ A).property i j, ← symMatrixToMatrix_apply]
      simpa only [mulVec_single_one_apply, Pi.zero_apply] using congrFun (hzero_col i hi) j
    · simp only [hi, ↓reduceDIte]
      simpa only [mulVec_single_one_apply, Pi.zero_apply] using congrFun (hzero_col j hj) i
  · rintro ⟨X, hXpsd, hΦA⟩
    let D : symMatrixSpace k := ofSymMatrix (Matrix.diagonal d) (Matrix.isHermitian_diagonal d)
    have hD_int : D ∈ interior (psdProperCone k : Set (symMatrixSpace k)) :=
      mem_interior_psdProperCone_iff.mpr (Matrix.posDef_diagonal_iff.mpr hd_pos)
    obtain ⟨t, ht, hDt⟩ := exists_pos_smul_add_mem_of_mem_interior hD_int (-X)
    have hsub_eq : Φ (A₀ - t • A) = embedTopLeft hk (D + t • (-X)) := by
      rw [map_sub, map_smul, hA₀_diag, hΦA, ← map_smul, ← map_sub]
      exact congrArg (embedTopLeft hk) (by rw [smul_neg, sub_eq_add_neg])
    have hA_psd : A ∈ psdProperCone r :=
      (hΦ_psd A).mpr (hΦA ▸ (embedTopLeft_mem_psdProperCone_iff hk X).mpr hXpsd)
    have hsub_psd : A₀ - t • A ∈ psdProperCone r :=
      (hΦ_psd _).mpr (hsub_eq ▸ (embedTopLeft_mem_psdProperCone_iff hk _).mpr hDt)
    have htA : t • A ∈ F := hFext.left_mem_of_mem_openSegment
      ((psdProperCone r).smul_mem hA_psd ht.le) hsub_psd
      (F.smul_mem (r := (1 / 2 : ℝ)) hA₀F (by norm_num))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
      F.smul_mem (r := t⁻¹) htA (inv_nonneg.mpr ht.le)

private theorem projTopLeft_eq_zero_of_orth_embedTopLeft {k r : ℕ} (hk : k ≤ r)
    {M : symMatrixSpace r} (hM : ∀ X ∈ psdProperCone k, ⟪M, embedTopLeft hk X⟫_ℝ = 0) :
    projTopLeft hk M = 0 := by
  apply symMatrixToMatrix_injective
  ext i j
  have hq (u : Fin k → ℝ) : u ⬝ᵥ symMatrixToMatrix k (projTopLeft hk M) *ᵥ u = 0 := by
    have hUpsd : (Matrix.vecMulVec u u).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
    have h0 := hM (ofSymMatrix (Matrix.vecMulVec u u) hUpsd.isHermitian) hUpsd
    rw [symMatrixSpace_inner_eq_trace_mul] at h0
    rw [← h0]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symMatrixToMatrix_embedTopLeft,
      symMatrixToMatrix_ofSymMatrix_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, symMatrixToMatrix_projTopLeft]
    symm
    rw [← sum_ite_lt_fin_double hk (fun a b =>
      u a * (symMatrixToMatrix r M (Fin.castLE hk a) (Fin.castLE hk b) * u b))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
      simp only [ha, hb, ↓reduceDIte, mul_zero, Fin.castLE_mk, Fin.eta]
    ring
  have hpol := hq (Pi.single i 1 + Pi.single j 1)
  have hqi := hq (Pi.single i 1)
  have hqj := hq (Pi.single j 1)
  have hsym := (projTopLeft hk M).property i j
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one_apply,
    single_dotProduct, one_mul, symMatrixToMatrix_apply] at hpol hqi hqj
  simp only [symMatrixToMatrix_apply, ZeroMemClass.coe_zero, PiLp.zero_apply]
  linarith

/-- **Niceness of `S^r_+`**
[GouveiaParriloThomas2013, Section 2, paragraph immediately after Corollary 2.6, p. 5]
(note that Corollary 2.6 itself derives cone factorizations from niceness, while the paragraph
immediately following Corollary 2.6 records that `S^r_+` is nice, and Example 4.2(2) on
Section 4.1, p. 12 classifies the faces of `S^r_+` used in the proof):
`psdProperCone r` is a nice proper cone (`S^r_+ + (span F)ᗮ` is closed for every face `F`). -/
theorem isNiceCone_psdProperCone (r : ℕ) : IsNiceCone (psdProperCone r) := by
  rw [isNiceCone_iff]
  intro F hF
  obtain ⟨k, hk, Φ, hΦ_psd, hΦF⟩ := exists_isometry_face_psdProperCone hF
  rw [innerDual_psdProperCone]
  have himg : Φ '' ((psdProperCone r : Set (symMatrixSpace r)) +
      ((Submodule.span ℝ (F : Set (symMatrixSpace r)))ᗮ : Set (symMatrixSpace r))) =
      {M : symMatrixSpace r | projTopLeft hk M ∈ psdProperCone k} := by
    ext M
    refine ⟨?_, fun hM => ?_⟩
    · rintro ⟨_, ⟨P, hP, N, hN, rfl⟩, rfl⟩
      rw [map_add, Set.mem_ofPred_eq, map_add]
      have hN0 : projTopLeft hk (Φ N) = 0 :=
        projTopLeft_eq_zero_of_orth_embedTopLeft hk fun X hX => by
          have hmem : Φ.symm (embedTopLeft hk X) ∈ F :=
            (hΦF _).mpr ⟨X, hX, Φ.apply_symm_apply _⟩
          have horth := (Submodule.mem_orthogonal _ _).mp hN _ (Submodule.subset_span hmem)
          rwa [real_inner_comm, ← Φ.inner_map_map, Φ.apply_symm_apply] at horth
      rw [hN0, add_zero]
      exact projTopLeft_mem_psdProperCone hk ((hΦ_psd P).mp hP)
    · let P' : symMatrixSpace r := embedTopLeft hk (projTopLeft hk M)
      let N' : symMatrixSpace r := M - P'
      refine ⟨Φ.symm P' + Φ.symm N', ⟨Φ.symm P', (hΦ_psd _).mpr ?_, Φ.symm N', ?_, rfl⟩, ?_⟩
      · rw [Φ.apply_symm_apply]
        exact (embedTopLeft_mem_psdProperCone_iff hk _).mpr hM
      · refine (Submodule.mem_orthogonal _ _).mpr fun A hA => ?_
        refine Submodule.span_induction (fun B hBF => ?_) (by rw [inner_zero_left])
          (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
          (fun c _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hA
        obtain ⟨X, _, hΦB⟩ := (hΦF B).mp hBF
        rw [← Φ.inner_map_map, hΦB, Φ.apply_symm_apply, symMatrixSpace_inner_eq_trace_mul]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          symMatrixToMatrix_embedTopLeft, N', P', map_sub, Matrix.sub_apply]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
          simp only [hi, hj, ↓reduceDIte, zero_mul, symMatrixToMatrix_projTopLeft, Fin.castLE_mk,
            Fin.eta, sub_self, mul_zero]
      · rw [map_add, Φ.apply_symm_apply, Φ.apply_symm_apply, add_sub_cancel]
  have hclosed : IsClosed {M : symMatrixSpace r | projTopLeft hk M ∈ psdProperCone k} :=
    (psdProperCone k).isClosed.preimage
      (LinearMap.toContinuousLinearMap (projTopLeft hk)).continuous
  rw [← himg] at hclosed
  exact (Φ.toHomeomorph.isClosed_image).mp hclosed

end PsdFaces

end Cslib.ForMathlib.ConicExtension
