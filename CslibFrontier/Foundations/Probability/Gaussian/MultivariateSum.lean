/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Gaussian convolution)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Sums of independent Gaussian vectors

The characteristic function of the sum factors even for singular covariance matrices.
-/

public section

namespace Cslib.ForMathlib.ProbabilityTheory

open MeasureTheory _root_.ProbabilityTheory Matrix
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding independent Gaussian vectors adds their means and covariance matrices. -/
theorem map_add_multivariateGaussian (a b : EuclideanSpace ℝ ι) {A N : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hn : N.PosSemidef) :
    ((multivariateGaussian a A).prod (multivariateGaussian b N)).map (fun z => z.1 + z.2) =
      multivariateGaussian (a + b) (A + N) := by
  apply Measure.ext_of_charFun
  funext t
  change charFun ((multivariateGaussian a A).conv (multivariateGaussian b N)) t = _
  rw [charFun_conv, charFun_multivariateGaussian ha, charFun_multivariateGaussian hn,
    charFun_multivariateGaussian (ha.add hn), ← Complex.exp_add]
  simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  congr 1
  ring

end Cslib.ForMathlib.ProbabilityTheory
