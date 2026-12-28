/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Arithmetic.ABP.IKRandomizedEncoding

/-!
# Boundary Witnesses for Arithmetic Branching Programs and IK Randomized Encodings

Concrete end-to-end checks over `ZMod 2`, `ZMod 5`, and `ZMod 7` covering constant, linear,
degree-2 (`compileQuadratic`), and degree-3 (`ofTerms`, `compileCubic`) arithmetic branching
programs, exact determinant and linear Schur decoding, 0-distance perfect simulation, public-`x`
degree-2 specialization, `ABPCode` serialization, executable `ikEncodeDetWord` /
`ikLinearDecodeWord` computation, and negative perturbation witnesses.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.IKRandomizedEncoding

open Cslib.Circuits.Arithmetic.ABP Cslib.Circuits.Arithmetic.Hierarchy Cslib.ForMathlib.Matrix
open scoped Matrix

/-! ### Constant and linear boundary witnesses (`ZMod 2`, `ZMod 5`) -/

/-- Constant `1` ABP on 2 variables over `ZMod 2`. -/
def constABP2 : MatrixABP (ZMod 2) 2 1 :=
  MatrixABP.ofConst 1

/-- Linear ABP `3 + 2 x₀ + 4 x₁` over `ZMod 5`. -/
def linABP5 : MatrixABP (ZMod 5) 2 1 :=
  MatrixABP.ofAffine ⟨3, ![2, 4]⟩

theorem constABP2_eval : constABP2.eval ![0, 1] = 1 := by
  simp [constABP2]

theorem constABP2_det : (constABP2.ikMatrix ![0, 1]).det = 1 := by
  rw [← constABP2.eval_eq_det_ikMatrix]
  exact constABP2_eval

theorem constABP2_sim : ikEncodeDist constABP2 ![0, 1] = ikSimDist 0 (1 : ZMod 2) := by
  rw [ikEncodeDist_eq_ikSimDist, constABP2_eval]

theorem constABP2_exec :
    ikLinearDecodeWord ⟨2, ikEncodeDetWord ⟨constABP2.toABPCode, [0, 1], [], []⟩⟩ = 1 := by
  decide

theorem linABP5_eval : linABP5.eval ![1, 2] = 3 := by
  rw [linABP5, MatrixABP.eval_ofAffine, AffineLabel.eval]
  decide

theorem linABP5_code_roundtrip : linABP5.toABPCode.toMatrixABP = linABP5 :=
  ABPCode.toMatrixABP_toABPCode linABP5

theorem linABP5_exec :
    ikLinearDecodeWord ⟨5, ikEncodeDetWord ⟨linABP5.toABPCode, [1, 2], [], []⟩⟩ = 3 := by
  decide

/-! ### Degree-2 boundary witnesses over `ZMod 2` and `ZMod 5` -/

/-- Quadratic ABP `1 + x₀ + x₀ x₁` over `ZMod 2`. -/
def quadABP2 : MatrixABP (ZMod 2) 2 3 :=
  MatrixABP.compileQuadratic (1 : ZMod 2) ![1, 0] ![![0, 1], ![0, 0]]

/-- Quadratic ABP `2 + 3 x₀ + x₁ + 4 x₀ x₁ + 2 x₁²` over `ZMod 5`. -/
def quadABP5 : MatrixABP (ZMod 5) 2 3 :=
  MatrixABP.compileQuadratic (2 : ZMod 5) ![3, 1] ![![0, 4], ![0, 2]]

theorem quadABP2_eval_one_one : quadABP2.eval ![1, 1] = 1 := by
  rw [quadABP2, MatrixABP.eval_compileQuadratic]
  decide

theorem quadABP2_eval_one_zero : quadABP2.eval ![1, 0] = 0 := by
  rw [quadABP2, MatrixABP.eval_compileQuadratic]
  decide

theorem quadABP2_exec_one_one :
    ikLinearDecodeWord
      ⟨2, ikEncodeDetWord ⟨quadABP2.toABPCode, [1, 1], [1, 0, 1], [0, 1, 1]⟩⟩ = 1 := by
  decide

theorem quadABP2_exec_one_zero :
    ikLinearDecodeWord
      ⟨2, ikEncodeDetWord ⟨quadABP2.toABPCode, [1, 0], [1, 1, 1], [1, 0, 1]⟩⟩ = 0 := by
  decide

theorem quadABP5_eval : quadABP5.eval ![2, 3] = 3 := by
  rw [quadABP5, MatrixABP.eval_compileQuadratic]
  decide

theorem quadABP5_linear_reconstruct (rL rR : StrictUpperIdx 3 → ZMod 5) :
    linearReconstruct (ikEncodeWith quadABP5 ![2, 3] rL rR) = 3 := by
  rw [linearReconstruct_ikEncodeWith, quadABP5_eval]

theorem quadABP5_sim : ikEncodeDist quadABP5 ![2, 3] = ikSimDist 2 (3 : ZMod 5) := by
  rw [ikEncodeDist_eq_ikSimDist, quadABP5_eval]

theorem quadABP5_row0_sim :
    ikRow0EncodeDist quadABP5 ![2, 3] = ikRow0SimDist 2 (3 : ZMod 5) := by
  rw [ikRow0EncodeDist_eq_ikRow0SimDist, quadABP5_eval]

theorem quadABP5_publicX_decode (rL : Fin 2 → ZMod 5) :
    ikPublicXEncode quadABP5 ![2, 3] 4 rL ⬝ᵥ schurWeight (quadABP5.ikMatrix ![2, 3]) = 2 := by
  rw [ikPublicXEncode_dot_schurWeight, quadABP5_eval]
  decide

theorem quadABP5_publicX_sim :
    ikPublicXEncodeDist quadABP5 ![2, 3] 4 = ikPublicXSimDist quadABP5 ![2, 3] 2 := by
  rw [ikPublicXEncodeDist_eq_ikPublicXSimDist, quadABP5_eval]
  rfl

theorem quadABP5_exec :
    ikLinearDecodeWord
      ⟨5, ikEncodeDetWord ⟨quadABP5.toABPCode, [2, 3], [2, 4, 1], [3, 1, 4]⟩⟩ = 3 := by
  decide

theorem quadABP5_deg3 (i j : Fin 3) : (ikEncPolyMatrix quadABP5 i j).totalDegree ≤ 3 :=
  totalDegree_ikEncPolyMatrix_le_three quadABP5 i j

theorem quadABP5_publicX_deg2 (j : Fin 3) : (ikPublicXPoly quadABP5 j).totalDegree ≤ 2 :=
  totalDegree_ikPublicXPoly_le_two quadABP5 j

theorem quadABP5_publicX_degX (j : Fin 3) :
    (ikPublicXPoly quadABP5 j).weightedTotalDegree
      (Sum.elim (fun _ => 1) (fun _ => 0)) ≤ 1 :=
  degreeX_ikPublicXPoly_le_one quadABP5 j

theorem quadABP5_publicX_degYR (j : Fin 3) :
    (ikPublicXPoly quadABP5 j).weightedTotalDegree
      (Sum.elim (fun _ => 0) (fun _ => 1)) ≤ 1 :=
  degreeYR_ikPublicXPoly_le_one quadABP5 j

/-! ### Degree-3 boundary witnesses over `ZMod 7` -/

/-- Monomial terms for `2 x₀ x₁ x₂ + 5 x₀² + 3` over `ZMod 7`. -/
def cubicTerms7 : List (ZMod 7 × List (Fin 3)) :=
  [(2, [0, 1, 2]), (5, [0, 0]), (3, [])]

/-- Degree-3 ABP computing `2 x₀ x₁ x₂ + 5 x₀² + 3` over `ZMod 7` (dimension `4`). -/
def cubicABP7 : MatrixABP (ZMod 7) 3 (MatrixABP.termsExtra cubicTerms7 + 1) :=
  MatrixABP.ofTerms cubicTerms7

theorem cubicABP7_dim : MatrixABP.termsExtra cubicTerms7 + 1 = 4 := by
  decide

theorem cubicABP7_eval : cubicABP7.eval ![2, 3, 4] = 1 := by
  rw [cubicABP7, MatrixABP.eval_ofTerms]
  decide

theorem cubicABP7_det_and_linear
    (rL rR : StrictUpperIdx (MatrixABP.termsExtra cubicTerms7 + 1) → ZMod 7) :
    (ikEncodeWith cubicABP7 ![2, 3, 4] rL rR).det = 1 ∧
      linearReconstruct (ikEncodeWith cubicABP7 ![2, 3, 4] rL rR) = 1 := by
  rw [det_ikEncodeWith, linearReconstruct_ikEncodeWith, cubicABP7_eval]
  exact ⟨rfl, rfl⟩

theorem cubicABP7_exec :
    ikLinearDecodeWord
      ⟨7, ikEncodeDetWord
        ⟨cubicABP7.toABPCode, [2, 3, 4],
          [1, 2, 3, 4, 5, 6],
          [6, 5, 4, 3, 2, 1]⟩⟩ = 1 := by
  decide

/-- Dense cubic compiler witness `1 + 4 x₀ + x₀ x₁²` over `ZMod 7`. -/
def fullCubicABP7 : MatrixABP (ZMod 7) 2 (2 + 2 * (2 * 2) + 1) :=
  MatrixABP.compileCubic (1 : ZMod 7) ![4, 0] ![![0, 0], ![0, 0]]
    ![![![0, 0], ![0, 1]], ![![0, 0], ![0, 0]]]

theorem fullCubicABP7_eval : fullCubicABP7.eval ![2, 3] = 6 := by
  rw [fullCubicABP7, MatrixABP.eval_compileCubic]
  decide

theorem quadABP5_ppt_privacy :
    Cslib.Probability.CloseTo
      (Cslib.ProbComp.eval
        (ikEncodeProgram ⟨quadABP5.toABPCode, List.ofFn fun i => ((![2, 3] : Fin 2 → ZMod 5) i).val,
          16⟩))
      (Cslib.ProbComp.eval (ikSimProgram ⟨3, 5, (quadABP5.eval ![2, 3]).val, 16⟩))
      (2 / 2 ^ 16) :=
  closeTo_ikEncodeProgram_ikSimProgram quadABP5 ![2, 3] 16

/-! ### Negative and perturbation witnesses -/

/-- Perturbing the top-right `(0, 2)` entry of an encoded `ZMod 5` matrix changes the decoded
value from `3` to `4` (confirming the decoder is sensitive to row `0`). -/
theorem quadABP5_perturbed_row0 :
    let E := ikEncodeDetWord ⟨quadABP5.toABPCode, [2, 3], [2, 4, 1], [3, 1, 4]⟩
    let Ebad := match E with
      | [a, b, c] :: rest => [a, b, (c + 1) % 5] :: rest
      | other => other
    ikLinearDecodeWord ⟨5, Ebad⟩ = 4 := by
  decide

/-- The zero `3 x 3` matrix over `ZMod 5` does not satisfy `IsIKHessenberg` because its
subdiagonal entries are `0 ≠ -1`. -/
theorem zero_not_isIKHessenberg : ¬ IsIKHessenberg (0 : Matrix (Fin 3) (Fin 3) (ZMod 5)) := by
  intro h
  have h0 := h.apply_diag 0
  simp only [Matrix.neg_apply, Matrix.submatrix_apply, Matrix.zero_apply, neg_zero] at h0
  exact absurd h0 (by decide)

end CslibFrontierTests.Computability.Circuit.Arithmetic.IKRandomizedEncoding
