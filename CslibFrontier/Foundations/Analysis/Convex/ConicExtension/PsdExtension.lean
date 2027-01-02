/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/ConicExtension/PsdExtension.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.ConicExtension.PsdCone
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealPsdRank
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semidefinite extension complexity, PSD Yannakakis, and one-way quantum protocols

Instantiates `CslibFrontier.Foundations.Analysis.Convex.ConicExtension.Basic` at the real
symmetric positive semidefinite cone family `psdProperCone r` (`S^r_+`), formalizing
[GouveiaParriloThomas2013, arXiv:1111.3164v2, Sections 2-5, pp. 6-19] and
[FioriniMassarPokuttaTiwaryDeWolf2015, arXiv:1111.0837v4, Sections 4-5, pp. 15-19].

## Main definitions

* `Cslib.ForMathlib.ConicExtension.HasPsdExtension`, `psdExtensionComplexity`: PSD lifts and
  semidefinite extension complexity in `ℕ∞`.
* `Cslib.ForMathlib.ConicExtension.OneWayQuantumProtocol`, `HasOneWayQuantumProtocol`: real
  one-way quantum communication protocols computing a matrix in expectation
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5 (footnote 7) and Section 5.1, p. 17]
  (the pinned preprint likewise restricts to real entries in Section 5, per footnote 7).

## Main results

* **PSD Yannakakis and cone-rank theorems:** `hasKFactorization_psdProperCone_iff`,
  `psdExtensionComplexity_eq_realPsdRank_slackOperator`
  [GouveiaParriloThomas2013, Section 4.1, Theorem 4.4, p. 13],
  `hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix`,
  `psdExtensionComplexity_eq_realPsdRank_slackMatrix`
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, Corollary 16, p. 16],
  `realPsdRank_slackMatrix_le_psdExtensionComplexity_of_forall_le`,
  `realPsdRank_slackMatrix_eq_of_eq`
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, Lemma 15, pp. 15-16],
  and `psdExtensionComplexity_le_extensionComplexity`.
* **Geometric stability:** linear images, hyperplane sections, exposed faces, affine images,
  products, Minkowski sums, and polar duality (`psdExtensionComplexity_realPolar`)
  [GouveiaParriloThomas2013, Section 2, Propositions 2.8 and 2.9, pp. 6-7].
* **Entrywise-square, 0/1-slack, and orthant-corner bounds:** `realPsdRank_entrywiseSq_le_rank`,
  `realPsdRank_le_rank_of_zero_one` [GouveiaParriloThomas2013, Section 4.1, Proposition 4.8, p. 14],
  `realPsdRank_one_sub_dotProduct_sq_le`
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.3, explicit rank-`(n + 1)` shifted-square
  factorization immediately following Corollary 22, p. 19; PSD rank upper-bound ingredient for
  Theorem 21 and Corollary 22, pp. 18-19],
  `psdExtensionComplexity_le_finrank_add_one_of_zero_one_slack`
  [GouveiaParriloThomas2013, Section 5.1, Remark 5.3(3), p. 19] (sharpening
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.2, Corollary 20, p. 18]),
  `card_add_one_le_realPsdRank_of_orthantBlock`, and
  `card_add_one_le_psdExtensionComplexity_of_orthantCorner`
  [GouveiaParriloThomas2013, Section 5.1, Theorem 5.2 and Remark 5.3(1), p. 19].
* **Quantum communication equivalence:** `OneWayQuantumProtocol.toRealPsdFactorization`,
  `hasOneWayQuantumProtocol_succ_of_factorization`
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Theorem 17, p. 17],
  `HasPsdExtension.hasOneWayQuantumProtocol_slackMatrix_succ`,
  `HasOneWayQuantumProtocol.hasPsdExtension_of_slackMatrix`
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Corollary 18, pp. 17-18], and
  `hasOneWayQuantumProtocol_entrywiseSq_of_rank`
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.2, Theorem 19, p. 18] (dimension bound for
  general density matrices; pure-state message property still open).

## Attribution

Reuses `ConicExtension.Basic`, `ConicExtension.PsdCone`, `RealPsdRank`, `PosSemidefTrace`,
`Spectral`, and `ENat.IInf` (Samuel Schlesinger), together with
`Matrix.fromBlocks_posSemidef_diagonal` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder` (Christian Reitwiessner).

## References

* [GouveiaParriloThomas2013], Sections 2, 3, 4.1, and 5.1 (arXiv:1111.3164v2, Propositions 2.8 and
  2.9 on pp. 6-7, Theorem 3.3 on p. 9, Definition 4.3 & Theorem 4.4 on p. 13, Proposition 4.8 on
  p. 14, Theorem 5.2 & Remark 5.3 on p. 19)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Sections 4 and 5.1-5.3 (arXiv:1111.0837v4, Section 4
  Lemma 15 pp. 15-16 & Corollary 16 p. 16; Section 5 footnote 7 p. 17 restricting to real entries;
  Section 5.1 Theorem 17 p. 17 & Corollary 18 pp. 17-18; Section 5.2 Theorem 19 & Corollary 20
  p. 18; Section 5.3 Theorem 21 pp. 18-19, Corollary 22 p. 19, and the explicit rank-`(n + 1)`
  shifted-square factorization immediately following Corollary 22 on p. 19)
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder` (Christian Reitwiessner)
-/

public section

open Matrix Set Finset
open scoped InnerProductSpace MatrixOrder Pointwise

namespace Cslib.ForMathlib.ConicExtension

open Cslib.ForMathlib (extensionComplexity nonnegRank_slackMatrix_le_extensionComplexity)
open Cslib.ForMathlib.Matrix (RealPsdFactorization HasRealPsdFactorization realPsdRank
  hasRealPsdFactorization_iff realPsdRank_le_iff le_realPsdRank_iff realPsdRank_le_nonnegRank
  realPsdRank_submatrix_le slackMatrix slackMatrix_apply)

/-! ### 1. PSD extensions, PSD extension complexity, and PSD Yannakakis -/

section PsdYannakakis

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `C ⊆ E` admits a **size-`r` PSD extension** (a `psdProperCone r`-lift)
[GouveiaParriloThomas2013, Section 4.1, p. 13];
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, p. 16]. -/
def HasPsdExtension (C : Set E) (r : ℕ) : Prop :=
  HasConicLift C (psdProperCone r)

/-- Characterization of `HasPsdExtension` as a conic lift into `psdProperCone r`. -/
@[scoped grind =]
theorem hasPsdExtension_iff {C : Set E} {r : ℕ} :
    HasPsdExtension C r ↔ HasConicLift C (psdProperCone r) :=
  Iff.rfl

/-- Padding increases the PSD extension size monotonically from `r` to any `r' ≥ r`. -/
theorem HasPsdExtension.mono {C : Set E} {r r' : ℕ} (h : r ≤ r') (hC : HasPsdExtension C r) :
    HasPsdExtension C r' :=
  let ⟨L⟩ := hasConicLift_iff.mp hC
  (L.mapRetract (embedTopLeft h).toLinearMap (projTopLeft h) (projTopLeft_embedTopLeft h)
    (fun X => (embedTopLeft_mem_psdProperCone_iff h X).symm)).hasConicLift

/-- The **semidefinite (PSD) extension complexity** `xc_SDP(C)` of `C ⊆ E`: the least `r : ℕ`
such that `C` admits a `psdProperCone r`-lift, or `⊤` if none exists
[GouveiaParriloThomas2013, Definition 4.3 & Theorem 4.4, p. 13];
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, p. 16]. -/
noncomputable def psdExtensionComplexity (C : Set E) : ℕ∞ :=
  ⨅ r : {r : ℕ // HasPsdExtension C r}, (r.val : ℕ∞)

/-- A size-`r` PSD extension upper-bounds `psdExtensionComplexity C` by `r`. -/
theorem HasPsdExtension.psdExtensionComplexity_le {C : Set E} {r : ℕ}
    (h : HasPsdExtension C r) : psdExtensionComplexity C ≤ r :=
  ENat.iInf_subtype_natCast_le (d := id) h

/-- Lower bounds on `psdExtensionComplexity C` are lower bounds on every PSD extension size. -/
@[scoped grind =]
theorem le_psdExtensionComplexity_iff {C : Set E} {c : ℕ∞} :
    c ≤ psdExtensionComplexity C ↔ ∀ r, HasPsdExtension C r → c ≤ r :=
  ENat.le_iInf_subtype_natCast_iff (d := id)

/-- `psdExtensionComplexity C ≤ r` holds if and only if `C` has a size-`r` PSD extension. -/
@[scoped grind =]
theorem psdExtensionComplexity_le_iff {C : Set E} {r : ℕ} :
    psdExtensionComplexity C ≤ r ↔ HasPsdExtension C r :=
  ⟨fun h =>
      let ⟨_, hs, hsr⟩ := (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).mp h
      hs.mono hsr,
    fun h => h.psdExtensionComplexity_le⟩

/-- `psdProperCone r`-factorizations coincide with size-`r` real symmetric PSD factorizations. -/
theorem hasKFactorization_psdProperCone_iff {m n : Type*} {M : Matrix m n ℝ} {r : ℕ} :
    HasKFactorization M (psdProperCone r) ↔ HasRealPsdFactorization M r := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨F⟩ := hasKFactorization_iff.mp h
    exact (RealPsdFactorization.mk (fun i => symMatrixToMatrix r (F.left i))
      (fun j => symMatrixToMatrix r (F.right j))
      (fun i => mem_psdProperCone.mp (F.left_mem i))
      (fun j => by
        have hmem := F.right_mem j
        rw [innerDual_psdProperCone, mem_psdProperCone] at hmem
        exact hmem)
      (fun i j => by
        rw [← symMatrixSpace_inner_eq_trace_mul, F.inner_eq i j])).hasRealPsdFactorization
  · obtain ⟨F⟩ := hasRealPsdFactorization_iff.mp h
    exact (KFactorization.mk (fun i => ofSymMatrix (F.left i) (F.left_posSemidef i).isHermitian)
      (fun j => ofSymMatrix (F.right j) (F.right_posSemidef j).isHermitian)
      (fun i => mem_psdProperCone.mpr (by
        rw [symMatrixToMatrix_ofSymMatrix]
        exact F.left_posSemidef i))
      (fun j => by
        rw [innerDual_psdProperCone, mem_psdProperCone, symMatrixToMatrix_ofSymMatrix]
        exact F.right_posSemidef j)
      (fun i j => by
        rw [symMatrixSpace_inner_eq_trace_mul, symMatrixToMatrix_ofSymMatrix,
          symMatrixToMatrix_ofSymMatrix, F.trace_mul_eq i j])).hasKFactorization

/-- **Convex-body PSD cone-rank theorem** [GouveiaParriloThomas2013, Theorem 4.4, p. 13]:
for a convex body `C` in a finite-dimensional nontrivial real inner product space,
`psdExtensionComplexity C = realPsdRank (slackOperator C).eval`. -/
theorem psdExtensionComplexity_eq_realPsdRank_slackOperator {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] {C : Set F}
    (hC : IsConvexBody C) :
    psdExtensionComplexity C = realPsdRank (slackOperator C).eval := by
  refine le_antisymm ?_ ?_
  · exact le_realPsdRank_iff.mpr fun r hF =>
      HasPsdExtension.psdExtensionComplexity_le
        ((hasConicLift_iff_hasKFactorization_of_isNiceCone hC (isNiceCone_psdProperCone r)).mpr
          (hasKFactorization_psdProperCone_iff.mpr hF))
  · exact le_psdExtensionComplexity_iff.mpr fun r hL =>
      realPsdRank_le_iff.mpr
        (hasKFactorization_psdProperCone_iff.mp
          ((hasConicLift_iff_hasKFactorization_of_isNiceCone hC
            (isNiceCone_psdProperCone r)).mp hL))

section PolytopePsd

variable {ι μ ν : Type*} [Fintype ι] [Finite ν]

/-- **PSD Yannakakis equivalence** [GouveiaParriloThomas2013, Theorems 3.3 and 4.4, pp. 9, 13];
[FioriniMassarPokuttaTiwaryDeWolf2015, Corollary 16, p. 16]: a nontrivial polytope
`P = {x | A *ᵥ x ≤ b} = conv(range V)` has a size-`r` PSD extension iff its slack matrix admits
a size-`r` real symmetric PSD factorization. -/
theorem hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix {P : Set (ι → ℝ)}
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial)
    {r : ℕ} :
    HasPsdExtension P r ↔ HasRealPsdFactorization (slackMatrix A b V) r :=
  (hasConicLift_iff_hasKFactorization_slackMatrix_of_selfDual hH hV hP_nt
    (isNiceCone_psdProperCone r) (innerDual_psdProperCone r)).trans
    hasKFactorization_psdProperCone_iff

/-- **PSD Yannakakis theorem in `ℕ∞`** [GouveiaParriloThomas2013, Theorems 3.3 and 4.4, pp. 9, 13];
[FioriniMassarPokuttaTiwaryDeWolf2015, Corollary 16, p. 16]: the semidefinite extension complexity
of a nontrivial polytope equals the real PSD rank of its slack matrix. -/
theorem psdExtensionComplexity_eq_realPsdRank_slackMatrix {P : Set (ι → ℝ)}
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial) :
    psdExtensionComplexity P = realPsdRank (slackMatrix A b V) := by
  refine le_antisymm ?_ ?_
  · exact le_realPsdRank_iff.mpr fun r hF =>
      ((hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix hH hV hP_nt).mpr
        hF).psdExtensionComplexity_le
  · exact le_psdExtensionComplexity_iff.mpr fun r hL =>
      ((hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix hH hV hP_nt).mp hL).realPsdRank_le

/-- **Valid-inequality PSD lower bound**: for any family of valid inequalities `A *ᵥ x ≤ b` on a
nontrivial polytope `P = conv(range V)`,
`realPsdRank (slackMatrix A b V) ≤ psdExtensionComplexity P`.
Unlike `psdExtensionComplexity_eq_realPsdRank_slackMatrix`, `(A, b)` need not cut out `P`. -/
theorem realPsdRank_slackMatrix_le_psdExtensionComplexity_of_forall_le {P : Set (ι → ℝ)}
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial) :
    realPsdRank (slackMatrix A b V) ≤ psdExtensionComplexity P := by
  refine le_psdExtensionComplexity_iff.mpr fun r hL => ?_
  obtain ⟨L⟩ := hasConicLift_iff.mp hL
  obtain ⟨F, hF_face, LF, hLF_prop⟩ := L.exists_proper_face_lift hP_nt.nonempty
  have hfacT : HasKFactorization (slackMatrix A b V)ᵀ (psdProperCone r) :=
    hasKFactorization_of_face_isNiceCone (isNiceCone_psdProperCone r) hF_face
      (exists_kFactorization_slackMatrix_of_properConicLift hV hP_nt hA
        hLF_prop.hasProperConicLift)
  obtain ⟨G⟩ := hasKFactorization_iff.mp hfacT
  have hfac : HasKFactorization (slackMatrix A b V) (psdProperCone r) :=
    innerDual_psdProperCone r ▸ G.dual.hasKFactorization
  exact (hasKFactorization_psdProperCone_iff.mp hfac).realPsdRank_le

/-- **Slack-matrix independence of real PSD rank**
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, Lemma 15, pp. 15-16]: any two H/V descriptions
of the same nontrivial polytope `P` yield slack matrices of equal real PSD rank. -/
theorem realPsdRank_slackMatrix_eq_of_eq {μ₁ μ₂ ν₁ ν₂ : Type*} [Finite ν₁] [Finite ν₂]
    {P : Set (ι → ℝ)}
    {A₁ : Matrix μ₁ ι ℝ} {b₁ : μ₁ → ℝ} {V₁ : ν₁ → ι → ℝ}
    {A₂ : Matrix μ₂ ι ℝ} {b₂ : μ₂ → ℝ} {V₂ : ν₂ → ι → ℝ}
    (hH₁ : P = {x | A₁ *ᵥ x ≤ b₁}) (hV₁ : P = convexHull ℝ (Set.range V₁))
    (hH₂ : P = {x | A₂ *ᵥ x ≤ b₂}) (hV₂ : P = convexHull ℝ (Set.range V₂))
    (hP_nt : P.Nontrivial) :
    realPsdRank (slackMatrix A₁ b₁ V₁) = realPsdRank (slackMatrix A₂ b₂ V₂) :=
  (psdExtensionComplexity_eq_realPsdRank_slackMatrix hH₁ hV₁ hP_nt).symm.trans
    (psdExtensionComplexity_eq_realPsdRank_slackMatrix hH₂ hV₂ hP_nt)

/-- **PSD extension complexity is at most LP extension complexity** for every nontrivial polytope
`P = {x | A *ᵥ x ≤ b} = conv(range V)`. The `P.Nontrivial` guard is necessary because `{1}` has
`extensionComplexity {1} = 0` (via `x = 1` with no inequalities) while
`psdExtensionComplexity {1} = 1` (since linear maps out of `S^0_+ = {0}` fix `0`). -/
theorem psdExtensionComplexity_le_extensionComplexity {P : Set (ι → ℝ)}
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial) :
    psdExtensionComplexity P ≤ extensionComplexity P :=
  (psdExtensionComplexity_eq_realPsdRank_slackMatrix hH hV hP_nt).le.trans
    (realPsdRank_le_nonnegRank.trans (nonnegRank_slackMatrix_le_extensionComplexity hH hV hP_nt))

end PolytopePsd

end PsdYannakakis

/-! ### 2. Geometric stability of `psdExtensionComplexity` -/

section Stability

/-- The empty set has PSD extension complexity `0`. -/
@[simp, scoped grind =]
theorem psdExtensionComplexity_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    psdExtensionComplexity (∅ : Set E) = 0 :=
  nonpos_iff_eq_zero.mp (psdExtensionComplexity_le_iff.mpr
    (ConicLift.mk (⊥ : AffineSubspace ℝ (symMatrixSpace 0)) (0 : symMatrixSpace 0 →ₗ[ℝ] E)
      (by simp)).hasConicLift)

/-- The singleton `{0}` has PSD extension complexity `0`. -/
@[simp, scoped grind =]
theorem psdExtensionComplexity_singleton_zero {E : Type*} [AddCommGroup E] [Module ℝ E] :
    psdExtensionComplexity ({0} : Set E) = 0 :=
  nonpos_iff_eq_zero.mp (psdExtensionComplexity_le_iff.mpr
    (ConicLift.mk (AffineSubspace.mk' (0 : symMatrixSpace 0) ⊥) (0 : symMatrixSpace 0 →ₗ[ℝ] E) (by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
        Submodule.mem_bot, vsub_eq_sub, sub_zero, LinearMap.zero_apply, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm,
        fun h => ⟨0, ⟨(psdProperCone 0).zero_mem, rfl⟩, h.symm⟩⟩)).hasConicLift)

/-- Every singleton `{x}` has PSD extension complexity at most `1`. -/
theorem psdExtensionComplexity_singleton_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) : psdExtensionComplexity ({x} : Set E) ≤ 1 := by
  let e1 : symMatrixSpace 1 := ofSymMatrix 1 Matrix.isHermitian_one
  let π : symMatrixSpace 1 →ₗ[ℝ] E :=
    { toFun := fun A => symMatrixToMatrix 1 A 0 0 • x
      map_add' := fun A B => by simp only [map_add, Matrix.add_apply, add_smul]
      map_smul' := fun c A => by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
  have hπe1 : π e1 = x := by
    change symMatrixToMatrix 1 (ofSymMatrix 1 Matrix.isHermitian_one) 0 0 • x = x
    rw [symMatrixToMatrix_ofSymMatrix_apply, Matrix.one_apply_eq, one_smul]
  refine psdExtensionComplexity_le_iff.mpr
    (ConicLift.mk (AffineSubspace.mk' e1 ⊥) π ?_).hasConicLift
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
    Submodule.mem_bot, vsub_eq_sub, sub_eq_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨A, ⟨_, hA⟩, hπ⟩ => by rw [← hπ, hA, hπe1],
    fun hy => ⟨e1, ⟨mem_psdProperCone.mpr (by
      rw [show symMatrixToMatrix 1 e1 = 1 from symMatrixToMatrix_ofSymMatrix _ _]
      exact PosSemidef.one), rfl⟩, hπe1.trans hy.symm⟩⟩

/-- Linear images do not increase PSD extension complexity
[GouveiaParriloThomas2013, Proposition 2.8(1), p. 6]. -/
theorem psdExtensionComplexity_image_linearMap_le {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (C : Set E₁) (f : E₁ →ₗ[ℝ] E₂) :
    psdExtensionComplexity (f '' C) ≤ psdExtensionComplexity C :=
  le_psdExtensionComplexity_iff.mpr fun _ hL =>
    let ⟨L⟩ := hasConicLift_iff.mp hL
    HasPsdExtension.psdExtensionComplexity_le (L.mapLinear f).hasConicLift

/-- Mutual linear images have identical PSD extension complexity. -/
theorem psdExtensionComplexity_eq_of_linearMaps {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {P : Set E₁} {Q : Set E₂} (f : E₂ →ₗ[ℝ] E₁) (g : E₁ →ₗ[ℝ] E₂)
    (hf : f '' Q = P) (hg : g '' P = Q) :
    psdExtensionComplexity P = psdExtensionComplexity Q :=
  le_antisymm (hf ▸ psdExtensionComplexity_image_linearMap_le Q f)
    (hg ▸ psdExtensionComplexity_image_linearMap_le P g)

/-- Intersecting with an affine hyperplane does not increase PSD extension complexity. -/
theorem psdExtensionComplexity_inter_hyperplane_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (g : E →ₗ[ℝ] ℝ) (c : ℝ) :
    psdExtensionComplexity (C ∩ {x : E | g x = c}) ≤ psdExtensionComplexity C :=
  le_psdExtensionComplexity_iff.mpr fun _ hL =>
    let ⟨L⟩ := hasConicLift_iff.mp hL
    HasPsdExtension.psdExtensionComplexity_le (L.interHyperplane g c).hasConicLift

/-- Intersecting `Q ⊆ ι → ℝ` with a hyperplane `{x | c ⬝ᵥ x = δ}` does not increase PSD extension
complexity (PSD analogue of `extensionComplexity_inter_dotProduct_eq_le`). -/
theorem psdExtensionComplexity_inter_dotProduct_eq_le {ι : Type*} [Fintype ι]
    (Q : Set (ι → ℝ)) (c : ι → ℝ) (δ : ℝ) :
    psdExtensionComplexity (Q ∩ {x | c ⬝ᵥ x = δ}) ≤ psdExtensionComplexity Q :=
  psdExtensionComplexity_inter_hyperplane_le Q
    { toFun := fun x => c ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add c _ _
      map_smul' := fun _ _ => by rw [dotProduct_smul, RingHom.id_apply] } δ

/-- Exposed faces do not increase PSD extension complexity
[GouveiaParriloThomas2013, Proposition 2.8(3), p. 6]. -/
theorem psdExtensionComplexity_exposedFace_le {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C F : Set E} (hF : IsExposed ℝ C F) :
    psdExtensionComplexity F ≤ psdExtensionComplexity C :=
  le_psdExtensionComplexity_iff.mpr fun _ hL =>
    let ⟨L⟩ := hasConicLift_iff.mp hL
    HasPsdExtension.psdExtensionComplexity_le (L.exposedFace hF)

/-- Affine images preserve PSD extension complexity on compact nontrivial sets
[GouveiaParriloThomas2013, Section 2, Proposition 2.9, pp. 6-7]. -/
theorem psdExtensionComplexity_image_affine_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {C : Set E₁} (hC_comp : IsCompact C) (hC_nt : C.Nontrivial) (P : E₁ →ₗ[ℝ] E₂) (b : E₂) :
    psdExtensionComplexity ((fun x => P x + b) '' C) ≤ psdExtensionComplexity C :=
  le_psdExtensionComplexity_iff.mpr fun _ hL =>
    HasPsdExtension.psdExtensionComplexity_le (exists_conicLift_affineMap hC_comp hC_nt hL P b)

/-- Cartesian products satisfy `xc_SDP(C₁ × C₂) ≤ xc_SDP(C₁) + xc_SDP(C₂)`
[GouveiaParriloThomas2013, Proposition 2.8(4) and Section 4.1, pp. 6, 13]. -/
theorem psdExtensionComplexity_prod_le {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (C₁ : Set E₁) (C₂ : Set E₂) :
    psdExtensionComplexity (C₁ ×ˢ C₂) ≤ psdExtensionComplexity C₁ + psdExtensionComplexity C₂ := by
  by_cases h1 : psdExtensionComplexity C₁ = ⊤
  · rw [h1, top_add]
    exact le_top
  · by_cases h2 : psdExtensionComplexity C₂ = ⊤
    · rw [h2, add_top]
      exact le_top
    · obtain ⟨r₁, hr₁⟩ := ENat.ne_top_iff_exists.mp h1
      obtain ⟨r₂, hr₂⟩ := ENat.ne_top_iff_exists.mp h2
      obtain ⟨L₁⟩ := hasConicLift_iff.mp (psdExtensionComplexity_le_iff.mp hr₁.symm.le)
      obtain ⟨L₂⟩ := hasConicLift_iff.mp (psdExtensionComplexity_le_iff.mp hr₂.symm.le)
      rw [← hr₁, ← hr₂, ← Nat.cast_add]
      exact HasPsdExtension.psdExtensionComplexity_le ((L₁.prod L₂).mapRetract
        (embedBlockDiag r₁ r₂) (projBlockDiag r₁ r₂) (projBlockDiag_embedBlockDiag r₁ r₂)
        (embedBlockDiag_mem_psdProperCone_iff r₁ r₂)).hasConicLift

/-- Minkowski sums satisfy `xc_SDP(C₁ + C₂) ≤ xc_SDP(C₁) + xc_SDP(C₂)`
[GouveiaParriloThomas2013, Proposition 2.8(5) and Section 4.1, pp. 6, 13]. -/
theorem psdExtensionComplexity_add_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C₁ C₂ : Set E) :
    psdExtensionComplexity (C₁ + C₂) ≤ psdExtensionComplexity C₁ + psdExtensionComplexity C₂ := by
  have heq : (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' (C₁ ×ˢ C₂) = C₁ + C₂ :=
    Set.ext fun _ => ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
      fun ⟨a, ha, b, hb, h⟩ => ⟨(a, b), ⟨ha, hb⟩, h⟩⟩
  exact (heq ▸ psdExtensionComplexity_image_linearMap_le (C₁ ×ˢ C₂)
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)).trans (psdExtensionComplexity_prod_le C₁ C₂)

/-- Polarity preserves PSD extension complexity of convex bodies in finite dimensions
[GouveiaParriloThomas2013, Section 2, Proposition 2.8(2) and the following self-duality remark,
p. 6]: since `S^r_+` is self-dual (`innerDual_psdProperCone`) and nice
(`isNiceCone_psdProperCone`), a convex body `C` and its polar `realPolar C` (`C°`) have the same
PSD extension complexity. -/
theorem psdExtensionComplexity_realPolar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : IsConvexBody C) :
    psdExtensionComplexity (realPolar C) = psdExtensionComplexity C := by
  have hle {D : Set E} (hD : IsConvexBody D) :
      psdExtensionComplexity (realPolar D) ≤ psdExtensionComplexity D :=
    le_psdExtensionComplexity_iff.mpr fun r hL => by
      have hpol := exists_conicLift_realPolar_of_isNiceCone hD (isNiceCone_psdProperCone r) hL
      rw [innerDual_psdProperCone] at hpol
      exact HasPsdExtension.psdExtensionComplexity_le hpol
  refine le_antisymm (hle hC) ?_
  calc psdExtensionComplexity C
      = psdExtensionComplexity (realPolar (realPolar C)) := by rw [hC.realPolar_realPolar]
    _ ≤ psdExtensionComplexity (realPolar C) := hle hC.isConvexBody_realPolar

end Stability

/-! ### 3. Entrywise-square, 0/1-slack, and orthant-corner PSD rank bounds -/

section RankBounds

/-- **Entrywise-square PSD rank bound** [GouveiaParriloThomas2013, Section 4.1, Proposition 4.8,
p. 14]; [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.2, proof of Theorem 19, p. 18]: squaring
every entry of a matrix `N : Matrix m n ℝ` (`[Finite n]`, preventing the infinite-dimensional
`finrank = 0` junk value) gives a matrix of real PSD rank at most `N.rank`. -/
theorem realPsdRank_entrywiseSq_le_rank {m n : Type*} [Finite n] (N : Matrix m n ℝ) :
    realPsdRank (Matrix.of fun i j => (N i j) ^ 2) ≤ (N.rank : ℕ∞) := by
  let S : Submodule ℝ (m → ℝ) := Submodule.span ℝ (Set.range N.col)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range N.col)
  let e : S ≃ₗ[ℝ] (Fin N.rank → ℝ) :=
    (Module.finBasis ℝ S).equivFun.trans (LinearEquiv.funCongrLeft ℝ ℝ (finCongr rfl))
  let v : n → Fin N.rank → ℝ := fun j => e ⟨N.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let u : m → Fin N.rank → ℝ := fun i k => (e.symm (Pi.single k 1) : m → ℝ) i
  refine (RealPsdFactorization.ofInnerSq u v fun i j => ?_).realPsdRank_le
  have hsum : ∑ k : Fin N.rank, v j k • Pi.single k (1 : ℝ) = v j :=
    (pi_eq_sum_univ' (v j)).symm
  have hval : (e.symm (v j) : m → ℝ) i = u i ⬝ᵥ v j := by
    conv_lhs => rw [← hsum, map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, dotProduct, u]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hev : (e.symm (v j) : m → ℝ) i = N i j := by
    simp only [v, LinearEquiv.symm_apply_apply, Matrix.col_apply]
  rw [Matrix.of_apply, ← hev, hval]

/-- **0/1-matrix PSD rank bound** [GouveiaParriloThomas2013, Section 4.1, Proposition 4.8, p. 14]:
every 0/1-valued matrix `M : Matrix m n ℝ` (`[Finite n]`) satisfies `realPsdRank M ≤ M.rank`. -/
theorem realPsdRank_le_rank_of_zero_one {m n : Type*} [Finite n] {M : Matrix m n ℝ}
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    realPsdRank M ≤ (M.rank : ℕ∞) := by
  have heq : M = Matrix.of fun i j => (M i j) ^ 2 := by
    ext i j
    rcases h01 i j with h | h <;> simp only [Matrix.of_apply, h, zero_pow two_ne_zero, one_pow]
  conv_lhs => rw [heq]
  exact realPsdRank_entrywiseSq_le_rank M

/-- **Shifted squared inner-product PSD rank bound**
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.3, explicit rank-`(n + 1)` factorization
immediately following Corollary 22, p. 19; the PSD rank upper-bound ingredient of Theorem 21 and
Corollary 22, pp. 18-19]: for any families `x : m → α → ℝ` and `y : n → α → ℝ` over a finite index
type `α`, the matrix `M i j = (1 - x i ⬝ᵥ y j) ^ 2` has real PSD rank at most `|α| + 1`
(generalizing the `{0, 1}^n` construction on p. 19; the exponential nonnegative-rank lower bound of
Theorem 21 and Corollary 22 is not formalized in this module). -/
theorem realPsdRank_one_sub_dotProduct_sq_le {α m n : Type*} [Fintype α]
    (x : m → α → ℝ) (y : n → α → ℝ) :
    realPsdRank (Matrix.of fun i j => (1 - x i ⬝ᵥ y j) ^ 2) ≤ (Fintype.card α + 1 : ℕ) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let u : m → Fin (Fintype.card α + 1) → ℝ :=
    fun i => Fin.cons 1 fun k => -(x i (e.symm k))
  let v : n → Fin (Fintype.card α + 1) → ℝ :=
    fun j => Fin.cons 1 fun k => y j (e.symm k)
  refine (RealPsdFactorization.ofInnerSq u v fun i j => ?_).realPsdRank_le
  simp only [Matrix.of_apply, dotProduct, Fin.sum_univ_succ, u, v, Fin.cons_zero, Fin.cons_succ,
    mul_one, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [Equiv.sum_comp e.symm (fun a => x i a * y j a)]

/-- **0/1-slack polytope PSD bound** [GouveiaParriloThomas2013, Section 5.1, Remark 5.3(3), p. 19]
(sharpening [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.2, Corollary 20, p. 18] from
`dim(P) + 2` to `dim(P) + 1`, matching the normalization remark immediately above Corollary 20):
every polytope `P = {x | A *ᵥ x ≤ b} = conv(range V)` with a 0/1-valued slack matrix satisfies
`psdExtensionComplexity P ≤ finrank ℝ (vectorSpan ℝ P) + 1` (hence `≤ Fintype.card ι + 1`). -/
theorem psdExtensionComplexity_le_finrank_add_one_of_zero_one_slack {ι μ ν : Type*}
    [Fintype ι] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    (h01 : ∀ i j, slackMatrix A b V i j = 0 ∨ slackMatrix A b V i j = 1) :
    psdExtensionComplexity P ≤ (Module.finrank ℝ (vectorSpan ℝ P) + 1 : ℕ) := by
  rcases P.subsingleton_or_nontrivial with hsub | hnt
  · rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp only [psdExtensionComplexity_empty, zero_le]
    · rw [hsub.eq_singleton_of_mem hx₀]
      exact (psdExtensionComplexity_singleton_le_one x₀).trans
        (Nat.cast_le.mpr (Nat.le_add_left 1 _))
  · obtain ⟨x₀, hx₀⟩ := hnt.nonempty
    let W := vectorSpan ℝ P
    let d := Module.finrank ℝ W
    let e : W ≃ₗ[ℝ] (Fin d → ℝ) :=
      (Module.finBasis ℝ W).equivFun.trans (LinearEquiv.funCongrLeft ℝ ℝ (finCongr rfl))
    let u : μ → Fin (d + 1) → ℝ := fun i =>
      Fin.cons (b i - A i ⬝ᵥ x₀) fun k => -(A i ⬝ᵥ (e.symm (Pi.single k 1) : ι → ℝ))
    let v : ν → Fin (d + 1) → ℝ := fun j =>
      Fin.cons 1 (e ⟨V j - x₀, vsub_mem_vectorSpan ℝ
        (hV ▸ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩) hx₀⟩)
    rw [psdExtensionComplexity_eq_realPsdRank_slackMatrix hH hV hnt]
    refine (RealPsdFactorization.ofInnerSq u v fun i j => ?_).realPsdRank_le
    have hdiff : V j - x₀ =
        ∑ k : Fin d, (e ⟨V j - x₀, vsub_mem_vectorSpan ℝ
          (hV ▸ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩) hx₀⟩ k) •
          (e.symm (Pi.single k 1) : ι → ℝ) := by
      let w : W := ⟨V j - x₀, vsub_mem_vectorSpan ℝ
        (hV ▸ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩) hx₀⟩
      have h1 : ∑ k : Fin d, e w k • Pi.single k (1 : ℝ) = e w := (pi_eq_sum_univ' (e w)).symm
      have h2 := congrArg (fun z => (e.symm z : ι → ℝ)) h1
      simpa only [map_sum, Submodule.coe_sum, map_smul, SetLike.val_smul,
        LinearEquiv.symm_apply_apply] using h2.symm
    have hlin : u i ⬝ᵥ v j = slackMatrix A b V i j := by
      rw [slackMatrix_apply, dotProduct, Fin.sum_univ_succ]
      simp only [u, v, Fin.cons_zero, Fin.cons_succ, mul_one, neg_mul, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
      have hdot : A i ⬝ᵥ (V j - x₀) = ∑ k : Fin d,
          (A i ⬝ᵥ (e.symm (Pi.single k 1) : ι → ℝ)) *
            e ⟨V j - x₀, vsub_mem_vectorSpan ℝ
              (hV ▸ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩) hx₀⟩ k := by
        conv_lhs => rw [hdiff, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
      rw [dotProduct_sub] at hdot
      linarith
    rw [hlin]
    rcases h01 i j with h | h <;> simp only [h, zero_pow two_ne_zero, one_pow]

/-- **Orthant-block PSD rank lower bound**
[GouveiaParriloThomas2013, Section 5.1, proof of Theorem 5.2, p. 19]:
any matrix `M : Matrix (Option ι) (Option ι) ℝ` with `M none none ≠ 0`, `M none (some i) = 0`,
`M (some i) (some i) ≠ 0`, and `M (some i) (some j) = 0` for `i ≠ j` satisfies
`Fintype.card ι + 1 ≤ realPsdRank M`. -/
theorem card_add_one_le_realPsdRank_of_orthantBlock {ι : Type*} [Fintype ι]
    {M : Matrix (Option ι) (Option ι) ℝ}
    (h00 : M none none ≠ 0) (h0i : ∀ i : ι, M none (some i) = 0)
    (hii : ∀ i : ι, M (some i) (some i) ≠ 0) (hij : ∀ i j : ι, i ≠ j → M (some i) (some j) = 0) :
    ((Fintype.card ι + 1 : ℕ) : ℕ∞) ≤ realPsdRank M := by
  refine le_realPsdRank_iff.mpr fun r hF => ?_
  obtain ⟨F⟩ := hasRealPsdFactorization_iff.mp hF
  by_contra hlt
  have hr : r ≤ Fintype.card ι := by
    have : ¬ Fintype.card ι + 1 ≤ r := fun h => hlt (Nat.cast_le.mpr h)
    omega
  have hA0_ne : F.left none ≠ 0 := fun h0 =>
    h00 (by rw [← F.trace_mul_eq none none, h0, Matrix.zero_mul, Matrix.trace_zero])
  have hker_lt : Module.finrank ℝ (LinearMap.ker (F.left none).mulVecLin) < r := by
    have hne : LinearMap.ker (F.left none).mulVecLin ≠ ⊤ := fun htop => hA0_ne <| by
      ext a b
      have hb : F.left none *ᵥ Pi.single b 1 = 0 :=
        LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
      simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply] using
        congrFun hb a
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_lt hne
  have hmul0 (a b : Option ι) (h0 : M a b = 0) : F.left a * F.right b = 0 :=
    ((F.left_posSemidef a).trace_mul_eq_zero_iff (F.right_posSemidef b)).mp
      ((F.trace_mul_eq a b).trans h0)
  have hex (i : ι) : ∃ c : Fin r, (F.left (some i) *ᵥ (F.right (some i)).col c) ≠ 0 := by
    by_contra h
    push Not at h
    have hprod : F.left (some i) * F.right (some i) = 0 := by
      ext a c
      simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply, Pi.zero_apply,
        Matrix.zero_apply] using congrFun (h c) a
    exact hii i (by rw [← F.trace_mul_eq (some i) (some i), hprod, Matrix.trace_zero])
  choose c hc using hex
  let w : ι → LinearMap.ker (F.left none).mulVecLin := fun i =>
    ⟨(F.right (some i)).col (c i), LinearMap.mem_ker.mpr <| by
      ext a
      have h0 := congrFun (congrFun (hmul0 none (some i) (h0i i)) a) (c i)
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
        Matrix.mul_apply, Matrix.zero_apply, Pi.zero_apply] using h0⟩
  have hli : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun g hg j => by
    have hsum : F.left (some j) *ᵥ (∑ i : ι, g i • (w i : Fin r → ℝ)) = 0 := by
      have hv : (∑ i : ι, g i • (w i : Fin r → ℝ)) = 0 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hg
      rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hsum
    have hsingle : g j • (F.left (some j) *ᵥ (w j : Fin r → ℝ)) = 0 := by
      rw [← hsum, Finset.sum_eq_single j (fun i _ hij' => by
        rw [Matrix.mulVec_smul]
        have hz : F.left (some j) *ᵥ (w i : Fin r → ℝ) = 0 := by
          ext a
          have h0 := congrFun (congrFun (hmul0 (some j) (some i) (hij j i hij'.symm)) a) (c i)
          simpa only [w, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
            Matrix.zero_apply, Pi.zero_apply] using h0
        rw [hz, smul_zero]) (fun h => absurd (Finset.mem_univ j) h), Matrix.mulVec_smul]
    exact (smul_eq_zero.mp hsingle).resolve_right (hc j)
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ (LinearMap.ker (F.left none).mulVecLin) :=
    hli.fintype_card_le_finrank
  omega

/-- **Orthant-corner PSD extension complexity lower bound**
[GouveiaParriloThomas2013, Section 5.1, Remark 5.3(1), p. 19]: any polytope
`P = conv(range V) ⊆ ι → ℝ` (`[Nonempty ι]`, necessary since `{0} ⊆ Fin 0 → ℝ` has complexity
`0 < 1`) lying in the nonnegative orthant and containing `0` and all standard basis vectors
`Pi.single i 1` satisfies `Fintype.card ι + 1 ≤ psdExtensionComplexity P`. -/
theorem card_add_one_le_psdExtensionComplexity_of_orthantCorner {ι ν : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Finite ν] {P : Set (ι → ℝ)} {V : ν → ι → ℝ}
    (hV : P = convexHull ℝ (Set.range V)) (h0 : (0 : ι → ℝ) ∈ P)
    (he : ∀ i : ι, Pi.single i (1 : ℝ) ∈ P) (hnn : ∀ x ∈ P, ∀ i : ι, 0 ≤ x i) :
    ((Fintype.card ι + 1 : ℕ) : ℕ∞) ≤ psdExtensionComplexity P := by
  classical
  have i₀ : ι := Classical.arbitrary ι
  have hP_nt : P.Nontrivial := ⟨0, h0, Pi.single i₀ 1, he i₀, fun h => by
    have h01 := congrFun h i₀
    simp only [Pi.zero_apply, Pi.single_eq_same] at h01
    exact zero_ne_one h01⟩
  let A : Matrix (Option ι) ι ℝ := Matrix.of fun row j =>
    match row with
    | none => 0
    | some i => -((Pi.single i (1 : ℝ) : ι → ℝ) j)
  let b : Option ι → ℝ := fun row => match row with | none => 1 | some _ => 0
  let V' : Option ι ⊕ ν → ι → ℝ := Sum.elim (Option.elim' 0 fun i => Pi.single i 1) V
  have hV' : P = convexHull ℝ (Set.range V') := by
    refine Subset.antisymm (hV ▸ convexHull_mono fun _ ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩)
      (convexHull_min ?_ (hV ▸ convex_convexHull ℝ _))
    rintro _ ⟨j, rfl⟩
    rcases j with (_ | i) | j
    · exact h0
    · exact he i
    · exact hV ▸ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩
  have hvalid : ∀ x ∈ P, A *ᵥ x ≤ b := fun x hx row => by
    rcases row with _ | i
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
        zero_le_one]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Left.neg_nonpos_iff]
      exact hnn x hx i
  let S : Matrix (Option ι) (Option ι) ℝ := (slackMatrix A b V').submatrix id Sum.inl
  have hS_eval (r c : Option ι) : S r c = match r, c with
      | none, _ => 1
      | some _, none => 0
      | some i, some j => if i = j then 1 else 0 := by
    rcases r with _ | i <;> rcases c with _ | j <;>
      simp [S, slackMatrix_apply, A, b, V', dotProduct, Pi.single_apply, eq_comm]
  have hS_lb : ((Fintype.card ι + 1 : ℕ) : ℕ∞) ≤ realPsdRank Sᵀ :=
    card_add_one_le_realPsdRank_of_orthantBlock
      (by simp [hS_eval]) (fun i => by simp [hS_eval])
      (fun i => by simp [hS_eval]) (fun i j hij => by simp [hS_eval, hij.symm])
  rw [Cslib.ForMathlib.Matrix.realPsdRank_transpose] at hS_lb
  exact hS_lb.trans ((realPsdRank_submatrix_le _ id Sum.inl).trans
    (realPsdRank_slackMatrix_le_psdExtensionComplexity_of_forall_le hvalid hV' hP_nt))

end RankBounds

/-! ### 4. One-way real quantum protocols ([FioriniMassarPokuttaTiwaryDeWolf2015, §§5.1-5.2]) -/

section QuantumProtocols

variable {m n : Type*}

/-- A **one-way real quantum communication protocol** of message dimension `r` computing a matrix
`M : Matrix m n ℝ` in expectation
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5 (footnote 7) and Section 5.1, p. 17]:
matching the pinned preprint's restriction to real entries (footnote 7, p. 17), on input `i`
Alice sends a real symmetric `r × r` density matrix `state i` (PSD, unit trace), and on input `j`
Bob applies a finite POVM `(effect j k)` with nonnegative real outcomes `(outcome j k)` whose
expected output equals `M i j`. -/
structure OneWayQuantumProtocol (M : Matrix m n ℝ) (r : ℕ) where
  /-- Alice's `r × r` real density matrix for input `i`. -/
  state : m → Matrix (Fin r) (Fin r) ℝ
  /-- Each state is positive semidefinite. -/
  state_posSemidef : ∀ i, (state i).PosSemidef
  /-- Each state has unit trace. -/
  state_trace : ∀ i, (state i).trace = 1
  /-- Number of POVM outcomes for Bob's input `j`. -/
  numOutcomes : n → ℕ
  /-- Real outcome value for Bob's input `j` and outcome index `k`. -/
  outcome : ∀ j, Fin (numOutcomes j) → ℝ
  /-- All outcome values are nonnegative. -/
  outcome_nonneg : ∀ j k, 0 ≤ outcome j k
  /-- Bob's POVM effects for input `j`. -/
  effect : ∀ j, Fin (numOutcomes j) → Matrix (Fin r) (Fin r) ℝ
  /-- Every POVM effect is positive semidefinite. -/
  effect_posSemidef : ∀ j k, (effect j k).PosSemidef
  /-- Bob's POVM effects sum to the identity matrix. -/
  effect_sum_eq_one : ∀ j, ∑ k, effect j k = 1
  /-- Expected measurement output recovers each entry of `M`. -/
  expected_eq : ∀ i j, ∑ k, outcome j k * (state i * effect j k).trace = M i j

/-- `M : Matrix m n ℝ` is computed in expectation by an `r`-dimensional one-way real quantum
protocol. -/
def HasOneWayQuantumProtocol (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  Nonempty (OneWayQuantumProtocol M r)

/-- Characterization of `HasOneWayQuantumProtocol` as nonemptiness of `OneWayQuantumProtocol`. -/
@[scoped grind =]
theorem hasOneWayQuantumProtocol_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasOneWayQuantumProtocol M r ↔ Nonempty (OneWayQuantumProtocol M r) :=
  Iff.rfl

/-- A concrete `OneWayQuantumProtocol` witnesses `HasOneWayQuantumProtocol`. -/
theorem OneWayQuantumProtocol.hasOneWayQuantumProtocol {M : Matrix m n ℝ} {r : ℕ}
    (P : OneWayQuantumProtocol M r) : HasOneWayQuantumProtocol M r :=
  ⟨P⟩

/-- **[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Theorem 17(i), p. 17]**: an
`r`-dimensional one-way real quantum protocol computing `M` in expectation yields a size-`r` real
PSD factorization of `M`. -/
def OneWayQuantumProtocol.toRealPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (P : OneWayQuantumProtocol M r) : RealPsdFactorization M r where
  left := P.state
  right j := ∑ k, P.outcome j k • P.effect j k
  left_posSemidef := P.state_posSemidef
  right_posSemidef j :=
    Finset.sum_induction (p := fun A : Matrix (Fin r) (Fin r) ℝ => A.PosSemidef) _
      (fun _ _ h1 h2 => h1.add h2) PosSemidef.zero
      (fun k _ => (P.effect_posSemidef j k).smul (P.outcome_nonneg j k))
  trace_mul_eq i j := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (P.expected_eq i j)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Left factor of `OneWayQuantumProtocol.toRealPsdFactorization`. -/
@[simp, scoped grind =]
theorem OneWayQuantumProtocol.toRealPsdFactorization_left {M : Matrix m n ℝ} {r : ℕ}
    (P : OneWayQuantumProtocol M r) : P.toRealPsdFactorization.left = P.state := by
  rfl

/-- Right factor of `OneWayQuantumProtocol.toRealPsdFactorization`. -/
@[simp, scoped grind =]
theorem OneWayQuantumProtocol.toRealPsdFactorization_right {M : Matrix m n ℝ} {r : ℕ}
    (P : OneWayQuantumProtocol M r) (j : n) :
    P.toRealPsdFactorization.right j = ∑ k, P.outcome j k • P.effect j k := by
  rfl

/-- Existence of an `r`-dimensional one-way real quantum protocol implies
`HasRealPsdFactorization M r`
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Theorem 17(i), p. 17]. -/
theorem HasOneWayQuantumProtocol.hasRealPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (h : HasOneWayQuantumProtocol M r) : HasRealPsdFactorization M r :=
  let ⟨P⟩ := h
  P.toRealPsdFactorization.hasRealPsdFactorization

private def padScalar {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  (Matrix.fromBlocks X (0 : Matrix (Fin r) (Fin 1) ℝ) 0 (Matrix.of fun _ _ => s)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private theorem padScalar_posSemidef {r : ℕ} {X : Matrix (Fin r) (Fin r) ℝ} (hX : X.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) : (padScalar X s).PosSemidef := by
  have hs_psd : (Matrix.of fun _ _ : Fin 1 => s).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one, star_trivial]
      nlinarith [mul_self_nonneg (v 0)]⟩
    ext i j
    rfl
  exact (Matrix.fromBlocks_posSemidef_diagonal _ _ hX hs_psd).submatrix finSumFinEquiv.symm

private theorem padScalar_trace {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    (padScalar X s).trace = X.trace + s := by
  have htr : (padScalar X s).trace =
      (Matrix.fromBlocks X (0 : Matrix (Fin r) (Fin 1) ℝ) 0 (Matrix.of fun _ _ => s)).trace :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl
  rw [htr, Matrix.trace_fromBlocks]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_one]

private theorem padScalar_mul {r : ℕ} (X Y : Matrix (Fin r) (Fin r) ℝ) (s t : ℝ) :
    padScalar X s * padScalar Y t = padScalar (X * Y) (s * t) := by
  dsimp only [padScalar]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  congr 1
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]

private theorem posSemidef_sub_smul_le_trace {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U.PosSemidef) {c : ℝ} (hc : U.trace ≤ c) :
    (c • (1 : Matrix (Fin r) (Fin r) ℝ) - U).PosSemidef := by
  have hle : U ≤ c • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    hU.isHermitian.le_smul_one_iff_eigenvalues_le.mpr fun k => by
      have htr : U.trace = ∑ l : Fin r, hU.isHermitian.eigenvalues l := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hU.isHermitian.trace_eq_sum_eigenvalues
      exact (Finset.single_le_sum (fun l _ => hU.eigenvalues_nonneg l) (Finset.mem_univ k)).trans
        (htr ▸ hc)
  exact Matrix.le_iff.mp hle

private theorem padScalar_add_eq_one {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    padScalar (1 - X) 1 + padScalar X 0 = 1 := by
  have h1 : (Matrix.of fun _ _ : Fin 1 => (1 : ℝ)) +
      (Matrix.of fun _ _ : Fin 1 => (0 : ℝ)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Subsingleton.elim i j]
  calc padScalar (1 - X) 1 + padScalar X 0
      = (Matrix.fromBlocks (1 - X) (0 : Matrix (Fin r) (Fin 1) ℝ) 0 (Matrix.of fun _ _ => 1) +
          Matrix.fromBlocks X (0 : Matrix (Fin r) (Fin 1) ℝ) 0 (Matrix.of fun _ _ => 0)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    _ = 1 := by
        rw [Matrix.fromBlocks_add, sub_add_cancel, add_zero, add_zero, h1, Matrix.fromBlocks_one,
          Matrix.submatrix_one_equiv]

/-- **[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Theorem 17(ii), p. 17]**: every size-`r`
real PSD factorization of `M : Matrix m n ℝ` (`[Finite m]`, needed because unit-trace states force
bounded columns) yields an `(r + 1)`-dimensional one-way real quantum protocol computing `M` in
expectation. -/
theorem hasOneWayQuantumProtocol_succ_of_factorization [Finite m] {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : HasOneWayQuantumProtocol M (r + 1) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let τ : ℝ := max 1 (∑ i : m, (F.left i).trace)
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htr_le (i : m) : (F.left i).trace ≤ τ :=
    (Finset.single_le_sum (fun i' _ => (F.left_posSemidef i').trace_nonneg)
      (Finset.mem_univ i)).trans (le_max_right _ _)
  let lam : n → ℝ := fun j => max 1 (F.right j).trace
  have hlam_pos (j : n) : 0 < lam j := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨{
    state := fun i => padScalar (τ⁻¹ • F.left i) (1 - τ⁻¹ * (F.left i).trace)
    state_posSemidef := fun i => padScalar_posSemidef ((F.left_posSemidef i).smul (by positivity))
      (sub_nonneg.mpr (by
        rw [inv_mul_le_iff₀ hτ_pos, mul_one]
        exact htr_le i))
    state_trace := fun i => by
      rw [padScalar_trace, Matrix.trace_smul, smul_eq_mul]
      ring
    numOutcomes := fun _ => 2
    outcome := fun j => ![0, τ * lam j]
    outcome_nonneg := fun j k => by
      fin_cases k
      · exact le_rfl
      · exact mul_nonneg hτ_pos.le (hlam_pos j).le
    effect := fun j => ![padScalar (1 - (lam j)⁻¹ • F.right j) 1,
      padScalar ((lam j)⁻¹ • F.right j) 0]
    effect_posSemidef := fun j k => by
      fin_cases k
      · refine padScalar_posSemidef ?_ zero_le_one
        have hdiff := posSemidef_sub_smul_le_trace (F.right_posSemidef j) (le_max_right 1 _)
        have hsc : 1 - (lam j)⁻¹ • F.right j =
            (lam j)⁻¹ • (lam j • (1 : Matrix (Fin r) (Fin r) ℝ) - F.right j) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ (hlam_pos j).ne', one_smul]
        exact hsc ▸ hdiff.smul (inv_nonneg.mpr (hlam_pos j).le)
      · exact padScalar_posSemidef ((F.right_posSemidef j).smul (inv_nonneg.mpr (hlam_pos j).le))
          le_rfl
    effect_sum_eq_one := fun j => by
      rw [Fin.sum_univ_two]
      exact padScalar_add_eq_one ((lam j)⁻¹ • F.right j)
    expected_eq := fun i j => by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, padScalar_mul,
        mul_zero, padScalar_trace, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, F.trace_mul_eq i j]
      have h1 : τ ≠ 0 := hτ_pos.ne'
      have h2 : lam j ≠ 0 := (hlam_pos j).ne'
      field_simp [h1, h2] }⟩

/-- Existence of a size-`r` real PSD factorization implies an `(r + 1)`-dimensional one-way real
quantum protocol [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Theorem 17(ii), p. 17]. -/
theorem hasOneWayQuantumProtocol_succ_of_hasRealPsdFactorization [Finite m] {M : Matrix m n ℝ}
    {r : ℕ} (h : HasRealPsdFactorization M r) : HasOneWayQuantumProtocol M (r + 1) :=
  let ⟨F⟩ := hasRealPsdFactorization_iff.mp h
  hasOneWayQuantumProtocol_succ_of_factorization F

/-- **[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Corollary 18, (i) ⇒ (iii), pp. 17-18]**:
a size-`r` PSD extension of a nontrivial polytope gives an `(r + 1)`-dimensional one-way real
quantum protocol for its slack matrix. -/
theorem HasPsdExtension.hasOneWayQuantumProtocol_slackMatrix_succ {ι μ ν : Type*}
    [Fintype ι] [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ}
    {V : ν → ι → ℝ} (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    (hP_nt : P.Nontrivial) {r : ℕ} (hP : HasPsdExtension P r) :
    HasOneWayQuantumProtocol (slackMatrix A b V) (r + 1) :=
  hasOneWayQuantumProtocol_succ_of_hasRealPsdFactorization
    ((hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix hH hV hP_nt).mp hP)

/-- **[FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.1, Corollary 18, (iii) ⇒ (i), pp. 17-18]**:
an `r`-dimensional one-way real quantum protocol for the slack matrix of a nontrivial polytope
gives a size-`r` PSD extension. -/
theorem HasOneWayQuantumProtocol.hasPsdExtension_of_slackMatrix {ι μ ν : Type*}
    [Fintype ι] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ}
    {V : ν → ι → ℝ} (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    (hP_nt : P.Nontrivial) {r : ℕ}
    (hQ : HasOneWayQuantumProtocol (slackMatrix A b V) r) :
    HasPsdExtension P r :=
  (hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix hH hV hP_nt).mpr
    hQ.hasRealPsdFactorization

/-- **Dimension bound of [FioriniMassarPokuttaTiwaryDeWolf2015, Section 5.2, Theorem 19, p. 18]
(general density matrices; pure-state property still open)**: the entrywise square of a matrix
`N : Matrix m n ℝ` (`[Finite m] [Finite n]`) is computed in expectation by an
`(N.rank + 1)`-dimensional one-way real quantum protocol (`HasOneWayQuantumProtocol`).
Theorem 19 in `arXiv:1111.0837v4` specifies pure-state (rank-1) messages, whereas this theorem
passes through `hasOneWayQuantumProtocol_succ_of_hasRealPsdFactorization` and records the
`(N.rank + 1)` dimension bound for general density matrices with the pure-state property still
open. -/
theorem hasOneWayQuantumProtocol_entrywiseSq_of_rank [Finite m] [Finite n] (N : Matrix m n ℝ) :
    HasOneWayQuantumProtocol (Matrix.of fun i j => (N i j) ^ 2) (N.rank + 1) :=
  hasOneWayQuantumProtocol_succ_of_hasRealPsdFactorization
    (realPsdRank_le_iff.mp (realPsdRank_entrywiseSq_le_rank N))

end QuantumProtocols

/-! ### 5. Concrete boundary and non-vacuity witnesses -/

section BoundaryWitnesses

/-- Boundary witness justifying `P.Nontrivial` in `psdExtensionComplexity_le_extensionComplexity`:
`{1} ⊆ Fin 1 → ℝ` has `extensionComplexity = 0` yet `psdExtensionComplexity = 1`. -/
private example :
    extensionComplexity ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) = 0 ∧
    psdExtensionComplexity ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) = 1 := by
  refine ⟨nonpos_iff_eq_zero.mp ?_, le_antisymm (psdExtensionComplexity_singleton_le_one _) ?_⟩
  · have hEF : IsExtendedFormulation ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ))
        (0 : Matrix (Fin 0) (Fin 1) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ => 1) := fun x => by
      simp only [Set.mem_singleton_iff, Matrix.zero_mulVec, add_zero, le_rfl, Matrix.one_mulVec,
        true_and, exists_const]
    simpa only [Fintype.card_fin, Nat.cast_zero] using
      Cslib.ForMathlib.IsExtendedFormulation.extensionComplexity_le hEF
  · refine le_psdExtensionComplexity_iff.mpr fun r hL => ?_
    obtain ⟨L⟩ := hasConicLift_iff.mp hL
    cases r with
    | zero =>
      obtain ⟨A, _, _, hA⟩ := L.exists_preimage (Set.mem_singleton_iff.mpr rfl)
      have hA0 : A = 0 := Subsingleton.elim A 0
      have h01 : (0 : ℝ) = 1 := by
        simpa only [hA0, map_zero, Pi.zero_apply] using congrFun hA 0
      exact absurd h01 zero_ne_one
    | succ k => exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le k))

/-- Boundary witness justifying `[Nonempty ι]` in
`card_add_one_le_psdExtensionComplexity_of_orthantCorner`: over `Fin 0`, `{0}` satisfies the
orthant-corner assumptions yet has `psdExtensionComplexity = 0 < 0 + 1`. -/
private example :
    psdExtensionComplexity ({0} : Set (Fin 0 → ℝ)) < ((Fintype.card (Fin 0) + 1 : ℕ) : ℕ∞) := by
  simp only [psdExtensionComplexity_singleton_zero, Fintype.card_fin, zero_add, Nat.cast_one]
  exact zero_lt_one

/-- Non-vacuity witness: the unit interval `[0, 1] ⊆ Fin 1 → ℝ` has exact PSD extension
complexity `2` (upper bound by 0/1-slack, lower bound by orthant-corner). -/
private example :
    psdExtensionComplexity ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}) = 2 := by
  let P : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-1], ![1]]
  let b : Fin 2 → ℝ := ![0, 1]
  let V : Fin 2 → Fin 1 → ℝ := ![0, Pi.single 0 1]
  have hH : P = {x | A *ᵥ x ≤ b} := Set.ext fun x => by
    simp only [P, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, A, b, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_mul, one_mul, Left.neg_nonpos_iff]
  have hV : P = convexHull ℝ (Set.range V) := by
    have hrange : Set.range V = {(0 : Fin 1 → ℝ), Pi.single 0 1} := Set.ext fun y =>
      ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp [V, ← hi],
        fun hy => by
          rcases hy with rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
    rw [hrange, convexHull_pair]
    refine Set.ext fun x => ⟨fun ⟨hx0, hx1⟩ => ⟨1 - x 0, x 0, by linarith, hx0, by ring,
      funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp⟩, fun ⟨a, c, ha, hc, hac, hax⟩ => ?_⟩
    rw [← hax]
    simp only [P, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same,
      smul_eq_mul, mul_zero, mul_one, zero_add]
    exact ⟨hc, by linarith⟩
  have h01 : ∀ i j, slackMatrix A b V i j = 0 ∨ slackMatrix A b V i j = 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [slackMatrix_apply, A, b, V, dotProduct, Pi.single_apply]
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  exact le_antisymm
    ((psdExtensionComplexity_le_finrank_add_one_of_zero_one_slack hH hV h01).trans
      (Nat.cast_le.mpr (by omega : Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ 2)))
    (by
      simpa only [Fintype.card_fin, Nat.reduceAdd, Nat.cast_ofNat] using
        card_add_one_le_psdExtensionComplexity_of_orthantCorner hV (by simp [P])
          (fun i => by
            fin_cases i
            simp [P])
          (fun x hx i => by
            fin_cases i
            exact hx.1))

/-- Non-vacuity witness for `HasOneWayQuantumProtocol`: the `1 × 1` identity matrix has a
`1`-dimensional one-way real quantum protocol. -/
private example : HasOneWayQuantumProtocol (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 :=
  ⟨{ state := fun _ => 1
     state_posSemidef := fun _ => PosSemidef.one
     state_trace := fun _ => by simp
     numOutcomes := fun _ => 1
     outcome := fun _ _ => 1
     outcome_nonneg := fun _ _ => zero_le_one
     effect := fun _ _ => 1
     effect_posSemidef := fun _ _ => PosSemidef.one
     effect_sum_eq_one := fun _ => by simp
     expected_eq := fun i j => by
       fin_cases i
       fin_cases j
       simp }⟩

end BoundaryWitnesses

end Cslib.ForMathlib.ConicExtension
