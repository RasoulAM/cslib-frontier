/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ABP.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.TavenasDepthFour
public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Structure
import CslibFrontier.Computability.Circuit.Arithmetic.Waring.ApolarityAndBorder
import CslibFrontier.Foundations.Algebra.BooleanCubePolarization
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.OfFnPad
import CslibFrontier.Foundations.Data.List.SumWeighted
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GrenetPermanent
import Mathlib.Tactic.Linarith

/-!
# GKKS depth-five powering compilation, Fischer powering, and homogeneous ABP block splitting

Formalizes the depth-five powering layer (`Σ-^[a]-Σ-^[b]-Σ`) and the first two stages of the
Gupta-Kamath-Kayal-Saptharishi depth-three chasm over arbitrary characteristic-zero fields
([GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §§2, 4.1-4.2, printed pp. 5, 7-9):

1. **Layered depth-five powering circuits (`DepthFivePoweringCircuit`)**: a named-field structure
   representing sums of `a`-th powers of weighted sums of `b`-th powers of affine linear forms,
   together with its exact compilation `toPoweringCircuit` into `PoweringCircuit K (Fin n)` of
   product depth at most `2` and exact internal gate count `C.size`.
2. **Fischer's powering identity (`exists_fischer_powering`)**: general `K`-algebra specialization
   of [Fischer1994] with `2 ^ d` powers for `d + 1` factors (matching Fischer's `2 ^ (m - 1)` for
   `m = d + 1`) over every `[Field K] [CharZero K]`, directly reusing
   `Cslib.Circuits.Waring.exists_waring_prod_X_two_pow` (GKKS §4.2 Lemma 4.3, p. 9).
3. **Depth-four to depth-five powering compilation**
   (`exists_depthFivePoweringCircuit_of_homogDepthFour`): GKKS §4.2 Lemma 4.4 (p. 9), compiling any
   `HomogDepthFourCircuit` of size `s₁` and fan-ins `≤ (a, b)` into an equivalent uniform unit-sign
   `DepthFivePoweringCircuit` of size `≤ 5 * s₁ ^ 2 * 2 ^ (a + b)` (with explicit `outerFanIn`,
   `innerFanIn`, and wire bounds).
4. **Homogeneous ABP block splitting to depth-four and depth-five powering**:
   GKKS §4.1 Theorem 4.1 & Corollary 4.2 (p. 8) and §4.2 Corollary 4.5 (p. 9) on `MatrixABP` via
   Neumann expansion `P.poly = ∑ k, (P.adjPolyMatrix ^ k) 0 (Fin.last m)` and matrix-power block
   splitting `A ^ d = A ^ b₀ * ... * A ^ b_{a-1}`.

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthReduction.DepthFivePoweringCircuit`: layered `Σ-^-Σ-^-Σ` circuit.
* `Cslib.Circuits.Arithmetic.DepthReduction.DepthFivePoweringCircuit.toPoweringCircuit`:
  exact embedding into `PoweringCircuit K (Fin n)` of `prodDepth ≤ 2`.
* `Cslib.Circuits.Arithmetic.DepthReduction.DepthFivePoweringCircuit.HasUnitSignWeights`,
  `Cslib.Circuits.Arithmetic.DepthReduction.DepthFivePoweringCircuit.HasUniformDeg`:
  structural predicates needed for bounded-degree splitting fields.
* `Cslib.Circuits.Arithmetic.DepthReduction.IsHomogLinearABP`: homogeneous linear edge predicate on
  `MatrixABP`.

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.DepthFivePoweringCircuit.polynomial_toPoweringCircuit`
  and `prodDepth_toPoweringCircuit_le`: exact evaluation and product-depth-`≤ 2` bridge to
  `PoweringCircuit`.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_fischer_powering`:
  general algebra-element Fischer powering identity ([Fischer1994], GKKS Lemma 4.3).
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_homogDepthFour`:
  GKKS §4.2 Lemma 4.4 compiling `HomogDepthFourCircuit` to `DepthFivePoweringCircuit`.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_of_homogMatrixABP`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_sqrt_of_homogMatrixABP`:
  GKKS §4.1 Theorem 4.1 and Corollary 4.2.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_homogMatrixABP`:
  GKKS §4.2 Corollary 4.5.

## References

* [A. Gupta, P. Kamath, N. Kayal, R. Saptharishi, *Arithmetic Circuits: A Chasm at Depth
  Three*][GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §2 (p. 5), §4.1 Theorem 4.1
  and Corollary 4.2 (p. 8), §4.2 Lemmas 4.3-4.4 and Corollary 4.5 (p. 9).
* [I. Fischer, *Sums of like powers of multivariate linear forms*][Fischer1994].
* [S. Tavenas, *Improved bounds for reduction to depth 4 and depth 3*][Tavenas2015].
* Reuses `exists_waring_prod_X_two_pow` from
  `CslibFrontier/Computability/Circuit/Arithmetic/Waring/ApolarityAndBorder.lean`
  (authors: Swarat Chaudhuri, Samuel Schlesinger), `Matrix.IsStrictUpperTriangular` from
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/StrictUpperTriangular.lean`
  (author: Christian Reitwiessner, re-exported via `MatrixABP`),
  `Cslib.Circuits.Arithmetic.Hierarchy.AffineLabel` from
  `CslibFrontier/Computability/Circuit/Arithmetic/Hierarchy/Classes.lean`
  (authors: OpenAI, Samuel Schlesinger, re-exported via `MatrixABP`),
  `Cslib.ForMathlib.List.prod_ofFn_dite_lt` from `CslibFrontier/Foundations/Data/List/OfFnPad.lean`
  (author: Aviv Bar Natan), `List.foldr_map_max_le_iff` from
  `CslibFrontier/Foundations/Data/List/FoldMax.lean`,
  `Cslib.ForMathlib.List.sum_map_smul_eq_sum_filter` from
  `CslibFrontier/Foundations/Data/List/SumWeighted.lean`, `boolean_cube_polarization` from
  `CslibFrontier/Foundations/Algebra/BooleanCubePolarization.lean`, `HomogDepthFourCircuit` from
  `CslibFrontier/Computability/Circuit/Arithmetic/DepthReduction/TavenasDepthFour.lean`,
  `PoweringCircuit` from
  `CslibFrontier/Computability/Circuit/Arithmetic/PoweringCircuit/Structure.lean`, `MatrixABP`
  from `CslibFrontier/Computability/Circuit/Arithmetic/ABP/Basic.lean`, and
  `eq_det_submatrix_sub_one_of_eq_single_add_vecMul` from
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/GrenetPermanent.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial Cslib.Circuits.Arithmetic.ABP Cslib.ForMathlib.Matrix
open Cslib.ForMathlib.List
open scoped BigOperators Matrix

universe u

/-! ### 1. Layered depth-five powering circuits and `PoweringCircuit` bridge -/

/-- A layered depth-five powering (`Σ-^[a]-Σ-^[b]-Σ`) arithmetic circuit over `K` in `n` variables
([GuptaKamathKayalSaptharishi2013, §2 p. 5 & §4.2 pp. 8-9]). -/
structure DepthFivePoweringCircuit (K : Type u) (n : ℕ) where
  /-- Number of shared bottom affine linear forms and inner powering gates (layers 1-2). -/
  numInner : ℕ
  /-- Constant term of each bottom affine linear form (layer 1). -/
  linearConst : Fin numInner → K
  /-- Variable coefficients of each bottom affine linear form (layer 1). -/
  linearCoeff : Fin numInner → Fin n → K
  /-- Powering exponent of each inner powering gate (layer 2). -/
  innerExp : Fin numInner → ℕ
  /-- Number of middle sum / outer powering pairs (top sum fan-in, layers 3-4). -/
  outerFanIn : ℕ
  /-- Weighted inner-powering children of each middle sum gate (layer 3). -/
  middleTerms : Fin outerFanIn → List (K × Fin numInner)
  /-- Powering exponent of each outer powering gate (layer 4). -/
  outerExp : Fin outerFanIn → ℕ
  /-- Scalar weight of each outer powering gate into the output addition gate (layer 5). -/
  outerCoeff : Fin outerFanIn → K

namespace DepthFivePoweringCircuit

section Basic

variable {K : Type u} {n : ℕ}

/-- Affine linear polynomial computed by bottom gate `j` (layer 1). -/
@[expose] noncomputable def linearPoly [CommSemiring K] (C : DepthFivePoweringCircuit K n)
    (j : Fin C.numInner) : MvPolynomial (Fin n) K :=
  MvPolynomial.C (C.linearConst j) + ∑ v : Fin n, MvPolynomial.C (C.linearCoeff j v) * X v

/-- Polynomial computed by inner powering gate `j` (layer 2). -/
@[expose] noncomputable def innerPowPoly [CommSemiring K] (C : DepthFivePoweringCircuit K n)
    (j : Fin C.numInner) : MvPolynomial (Fin n) K :=
  C.linearPoly j ^ C.innerExp j

/-- Polynomial computed by middle sum gate `i` (layer 3). -/
@[expose] noncomputable def middlePoly [CommSemiring K] (C : DepthFivePoweringCircuit K n)
    (i : Fin C.outerFanIn) : MvPolynomial (Fin n) K :=
  ((C.middleTerms i).map fun t => MvPolynomial.C t.1 * C.innerPowPoly t.2).sum

/-- Polynomial computed by outer powering gate `i` (layer 4). -/
@[expose] noncomputable def outerPowPoly [CommSemiring K] (C : DepthFivePoweringCircuit K n)
    (i : Fin C.outerFanIn) : MvPolynomial (Fin n) K :=
  C.middlePoly i ^ C.outerExp i

/-- Output polynomial computed by the top addition gate (layer 5). -/
@[expose] noncomputable def polynomial [CommSemiring K] (C : DepthFivePoweringCircuit K n) :
    MvPolynomial (Fin n) K :=
  ∑ i : Fin C.outerFanIn, MvPolynomial.C (C.outerCoeff i) * C.outerPowPoly i

/-- Maximum fan-in of middle addition gates (layer 3). -/
@[expose] def innerFanIn (C : DepthFivePoweringCircuit K n) : ℕ :=
  (Finset.univ : Finset (Fin C.outerFanIn)).sup fun i => (C.middleTerms i).length

/-- Maximum powering exponent at the outer powering layer (layer 4). -/
@[expose] def outerDeg (C : DepthFivePoweringCircuit K n) : ℕ :=
  (Finset.univ : Finset (Fin C.outerFanIn)).sup C.outerExp

/-- Maximum powering exponent at the inner powering layer (layer 2). -/
@[expose] def innerDeg (C : DepthFivePoweringCircuit K n) : ℕ :=
  (Finset.univ : Finset (Fin C.numInner)).sup C.innerExp

/-- Total internal gate count (`1 + 2 * outerFanIn + 2 * numInner`), matching
`C.toPoweringCircuit.internalGateCount`. -/
@[expose] def size (C : DepthFivePoweringCircuit K n) : ℕ :=
  1 + 2 * C.outerFanIn + 2 * C.numInner

/-- Every middle-sum wire weight is `1` or `-1` (so splitting fields depend only on `(a, b)`). -/
@[expose] def HasUnitSignWeights [One K] [Neg K] (C : DepthFivePoweringCircuit K n) : Prop :=
  ∀ i : Fin C.outerFanIn, ∀ t ∈ C.middleTerms i, t.1 = 1 ∨ t.1 = -1

/-- Uniform outer powering exponent `a` and uniform inner powering exponent `b`. -/
@[expose] def HasUniformDeg (C : DepthFivePoweringCircuit K n) (a b : ℕ) : Prop :=
  (∀ i : Fin C.outerFanIn, C.outerExp i = a) ∧ (∀ j : Fin C.numInner, C.innerExp j = b)

/-- Upper bound characterization for `innerFanIn`. -/
@[simp, scoped grind =] theorem innerFanIn_le_iff (C : DepthFivePoweringCircuit K n) {m : ℕ} :
    C.innerFanIn ≤ m ↔ ∀ i : Fin C.outerFanIn, (C.middleTerms i).length ≤ m := by
  simp [innerFanIn]

/-- Upper bound characterization for `outerDeg`. -/
@[simp, scoped grind =] theorem outerDeg_le_iff (C : DepthFivePoweringCircuit K n) {a : ℕ} :
    C.outerDeg ≤ a ↔ ∀ i : Fin C.outerFanIn, C.outerExp i ≤ a := by
  simp [outerDeg]

/-- Upper bound characterization for `innerDeg`. -/
@[simp, scoped grind =] theorem innerDeg_le_iff (C : DepthFivePoweringCircuit K n) {b : ℕ} :
    C.innerDeg ≤ b ↔ ∀ j : Fin C.numInner, C.innerExp j ≤ b := by
  simp [innerDeg]

/-- Linear unfolding equation for `size`. -/
@[scoped grind =] theorem size_eq (C : DepthFivePoweringCircuit K n) :
    C.size = 1 + 2 * C.outerFanIn + 2 * C.numInner := rfl

/-- Every middle addition gate has fan-in at most `C.innerFanIn`. -/
theorem length_middleTerms_le_innerFanIn (C : DepthFivePoweringCircuit K n)
    (i : Fin C.outerFanIn) : (C.middleTerms i).length ≤ C.innerFanIn :=
  C.innerFanIn_le_iff.mp le_rfl i

scoped grind_pattern length_middleTerms_le_innerFanIn => C.middleTerms i

/-- Every outer powering gate has exponent at most `C.outerDeg`. -/
theorem outerExp_le_outerDeg (C : DepthFivePoweringCircuit K n) (i : Fin C.outerFanIn) :
    C.outerExp i ≤ C.outerDeg :=
  C.outerDeg_le_iff.mp le_rfl i

scoped grind_pattern outerExp_le_outerDeg => C.outerExp i

/-- Every inner powering gate has exponent at most `C.innerDeg`. -/
theorem innerExp_le_innerDeg (C : DepthFivePoweringCircuit K n) (j : Fin C.numInner) :
    C.innerExp j ≤ C.innerDeg :=
  C.innerDeg_le_iff.mp le_rfl j

scoped grind_pattern innerExp_le_innerDeg => C.innerExp j

/-- `C.size` is always positive. -/
theorem one_le_size (C : DepthFivePoweringCircuit K n) : 1 ≤ C.size := by
  simp only [size]
  omega

scoped grind_pattern one_le_size => C.size

/-- `outerFanIn` is bounded by `size`. -/
theorem outerFanIn_le_size (C : DepthFivePoweringCircuit K n) : C.outerFanIn ≤ C.size := by
  simp only [size]
  omega

scoped grind_pattern outerFanIn_le_size => C.outerFanIn, C.size

/-- `numInner` is bounded by `size`. -/
theorem numInner_le_size (C : DepthFivePoweringCircuit K n) : C.numInner ≤ C.size := by
  simp only [size]
  omega

scoped grind_pattern numInner_le_size => C.numInner, C.size

/-- Uniform degree `(a, b)` implies `outerDeg ≤ a`. -/
theorem HasUniformDeg.outerDeg_le {C : DepthFivePoweringCircuit K n} {a b : ℕ}
    (h : C.HasUniformDeg a b) : C.outerDeg ≤ a :=
  C.outerDeg_le_iff.mpr fun i => (h.1 i).le

/-- Uniform degree `(a, b)` implies `innerDeg ≤ b`. -/
theorem HasUniformDeg.innerDeg_le {C : DepthFivePoweringCircuit K n} {a b : ℕ}
    (h : C.HasUniformDeg a b) : C.innerDeg ≤ b :=
  C.innerDeg_le_iff.mpr fun j => (h.2 j).le

/-! #### Exact compilation to `PoweringCircuit K (Fin n)` -/

/-- Exact topological compilation of `C` into a `PoweringCircuit K (Fin n)` with `n + C.size`
nodes, `C.size` internal gates, and product depth at most `2`. -/
@[expose] def toPoweringCircuit [Zero K] [One K] (C : DepthFivePoweringCircuit K n) :
    PoweringCircuit K (Fin n) where
  numNodes := n + C.size
  gates k :=
    if h0 : k.val < n then
      .var ⟨k.val, h0⟩
    else if h1 : k.val < n + C.numInner then
      let j : Fin C.numInner := ⟨k.val - n, by omega⟩
      .sum (C.linearConst j) (List.ofFn fun v : Fin n =>
        (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_of_not_lt h0)⟩, C.linearCoeff j v))
    else if h2 : k.val < n + 2 * C.numInner then
      let j : Fin C.numInner := ⟨k.val - (n + C.numInner), by omega⟩
      .prodPow 1 [(⟨n + j.val, by omega⟩, C.innerExp j)]
    else if h3 : k.val < n + 2 * C.numInner + C.outerFanIn then
      let i : Fin C.outerFanIn := ⟨k.val - (n + 2 * C.numInner), by omega⟩
      .sum 0 ((C.middleTerms i).map fun t =>
        (⟨n + C.numInner + t.2.val, by
          have := t.2.isLt
          omega⟩, t.1))
    else if h4 : k.val < n + 2 * C.numInner + 2 * C.outerFanIn then
      let i : Fin C.outerFanIn := ⟨k.val - (n + 2 * C.numInner + C.outerFanIn), by omega⟩
      .prodPow 1 [(⟨n + 2 * C.numInner + i.val, by omega⟩, C.outerExp i)]
    else
      .sum 0 (List.ofFn fun i : Fin C.outerFanIn =>
        (⟨n + 2 * C.numInner + C.outerFanIn + i.val, by
          have hi := i.isLt
          have hk := k.isLt
          simp only [size] at hk
          omega⟩, C.outerCoeff i))
  output := ⟨n + 2 * C.numInner + 2 * C.outerFanIn, by
    simp only [size]
    omega⟩

/-- Number of nodes of `C.toPoweringCircuit` equals `n + C.size`. -/
@[simp, scoped grind =] theorem numNodes_toPoweringCircuit [Zero K] [One K]
    (C : DepthFivePoweringCircuit K n) : C.toPoweringCircuit.numNodes = n + C.size := rfl

private theorem gates_toPoweringCircuit_var [Zero K] [One K] (C : DepthFivePoweringCircuit K n)
    (v : Fin n) :
    C.toPoweringCircuit.gates ⟨v.val, by
      have := v.isLt
      simp only [numNodes_toPoweringCircuit, size]
      omega⟩ = .var v := by
  simp only [toPoweringCircuit, v.isLt, ↓reduceDIte, Fin.eta]

private theorem gates_toPoweringCircuit_linear [Zero K] [One K] (C : DepthFivePoweringCircuit K n)
    (j : Fin C.numInner) :
    C.toPoweringCircuit.gates ⟨n + j.val, by
      have := j.isLt
      simp only [numNodes_toPoweringCircuit, size]
      omega⟩ =
      .sum (C.linearConst j) (List.ofFn fun v : Fin n =>
        (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n j.val)⟩, C.linearCoeff j v)) := by
  have := j.isLt
  dsimp only [toPoweringCircuit]
  split_ifs <;> first | omega | simp

private theorem gates_toPoweringCircuit_innerPow [Zero K] [One K]
    (C : DepthFivePoweringCircuit K n) (j : Fin C.numInner) :
    C.toPoweringCircuit.gates ⟨n + C.numInner + j.val, by
      have := j.isLt
      simp only [numNodes_toPoweringCircuit, size]
      omega⟩ =
      .prodPow 1 [(⟨n + j.val, show n + j.val < n + C.numInner + j.val by
        have := j.isLt
        omega⟩, C.innerExp j)] := by
  have := j.isLt
  dsimp only [toPoweringCircuit]
  split_ifs <;> first | omega | simp

private theorem gates_toPoweringCircuit_middle [Zero K] [One K]
    (C : DepthFivePoweringCircuit K n) (i : Fin C.outerFanIn) :
    C.toPoweringCircuit.gates ⟨n + 2 * C.numInner + i.val, by
      have := i.isLt
      simp only [numNodes_toPoweringCircuit, size]
      omega⟩ =
      .sum 0 ((C.middleTerms i).map fun t =>
        (⟨n + C.numInner + t.2.val, show n + C.numInner + t.2.val < n + 2 * C.numInner + i.val by
          have := t.2.isLt
          omega⟩, t.1)) := by
  have := i.isLt
  dsimp only [toPoweringCircuit]
  split_ifs <;> first | omega | simp

private theorem gates_toPoweringCircuit_outerPow [Zero K] [One K]
    (C : DepthFivePoweringCircuit K n) (i : Fin C.outerFanIn) :
    C.toPoweringCircuit.gates ⟨n + 2 * C.numInner + C.outerFanIn + i.val, by
      have := i.isLt
      simp only [numNodes_toPoweringCircuit, size]
      omega⟩ =
      .prodPow 1 [(⟨n + 2 * C.numInner + i.val,
        show n + 2 * C.numInner + i.val < n + 2 * C.numInner + C.outerFanIn + i.val by
          have := i.isLt
          omega⟩, C.outerExp i)] := by
  have := i.isLt
  dsimp only [toPoweringCircuit]
  split_ifs <;> first | omega | simp

private theorem gates_toPoweringCircuit_output [Zero K] [One K]
    (C : DepthFivePoweringCircuit K n) :
    C.toPoweringCircuit.gates C.toPoweringCircuit.output =
      .sum 0 (List.ofFn fun i : Fin C.outerFanIn =>
        (⟨n + 2 * C.numInner + C.outerFanIn + i.val,
          show n + 2 * C.numInner + C.outerFanIn + i.val < n + 2 * C.numInner + 2 * C.outerFanIn by
            have := i.isLt
            omega⟩, C.outerCoeff i)) := by
  dsimp only [toPoweringCircuit]
  split_ifs <;> first | omega | rfl

/-- `C.toPoweringCircuit` computes the exact same formal polynomial as `C`. -/
@[simp, scoped grind =] theorem polynomial_toPoweringCircuit [CommSemiring K]
    (C : DepthFivePoweringCircuit K n) : C.toPoweringCircuit.eval = C.polynomial := by
  have hlin (j : Fin C.numInner) :
      C.toPoweringCircuit.evalNode ⟨n + j.val, by
        have := j.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ = C.linearPoly j := by
    rw [PoweringCircuit.evalNode_sum _ (gates_toPoweringCircuit_linear C j), List.map_ofFn,
      List.sum_ofFn, linearPoly]
    refine congrArg (MvPolynomial.C (C.linearConst j) + ·) (Finset.sum_congr rfl fun v _ => ?_)
    simp only [Function.comp_apply]
    rw [PoweringCircuit.evalNode_var _ (gates_toPoweringCircuit_var C v)]
  have hinner (j : Fin C.numInner) :
      C.toPoweringCircuit.evalNode ⟨n + C.numInner + j.val, by
        have := j.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ = C.innerPowPoly j := by
    rw [PoweringCircuit.evalNode_prodPow _ (gates_toPoweringCircuit_innerPow C j)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, one_mul,
      mul_one, hlin j, innerPowPoly]
  have hmid (i : Fin C.outerFanIn) :
      C.toPoweringCircuit.evalNode ⟨n + 2 * C.numInner + i.val, by
        have := i.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ = C.middlePoly i := by
    rw [PoweringCircuit.evalNode_sum _ (gates_toPoweringCircuit_middle C i), map_zero, zero_add,
      List.map_map, middlePoly]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    exact congrArg (MvPolynomial.C t.1 * ·) (hinner t.2)
  have houter (i : Fin C.outerFanIn) :
      C.toPoweringCircuit.evalNode ⟨n + 2 * C.numInner + C.outerFanIn + i.val, by
        have := i.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ = C.outerPowPoly i := by
    rw [PoweringCircuit.evalNode_prodPow _ (gates_toPoweringCircuit_outerPow C i)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, one_mul,
      mul_one, hmid i, outerPowPoly]
  rw [PoweringCircuit.eval_eq, PoweringCircuit.evalNode_sum _ (gates_toPoweringCircuit_output C),
    map_zero, zero_add, List.map_ofFn, List.sum_ofFn, polynomial]
  exact Finset.sum_congr rfl fun i _ => congrArg (MvPolynomial.C (C.outerCoeff i) * ·) (houter i)

/-- `C.toPoweringCircuit` has exact internal gate count `C.size`. -/
@[simp, scoped grind =] theorem internalGateCount_toPoweringCircuit [Zero K] [One K]
    (C : DepthFivePoweringCircuit K n) :
    C.toPoweringCircuit.internalGateCount = C.size := by
  rw [PoweringCircuit.internalGateCount_eq]
  have hfilt : (Finset.univ.filter fun k : Fin C.toPoweringCircuit.numNodes =>
      (C.toPoweringCircuit.gates k).isInternal) =
      Finset.univ.filter fun k : Fin C.toPoweringCircuit.numNodes => n ≤ k.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [toPoweringCircuit]
    split_ifs <;> simp <;> omega
  rw [hfilt]
  refine Finset.card_bij (fun k hk =>
      (⟨k.val - n, by
        have h1 := (Finset.mem_filter.mp hk).2
        have h2 : k.val < n + C.size := k.isLt
        omega⟩ : Fin C.size))
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.val - n = b.val - n := congrArg Fin.val hab
      exact Fin.ext (by omega))
    (fun r _ => ⟨⟨n + r.val, by
        have := r.isLt
        change n + r.val < n + C.size
        omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right n r.val⟩,
      Fin.ext (Nat.add_sub_cancel_left n r.val)⟩) |>.trans (by simp)

/-- `C.toPoweringCircuit` has product depth at most `2`. -/
theorem prodDepth_toPoweringCircuit_le [Zero K] [One K] (C : DepthFivePoweringCircuit K n) :
    C.toPoweringCircuit.prodDepth ≤ 2 := by
  have hlin (j : Fin C.numInner) :
      C.toPoweringCircuit.nodeProdDepth ⟨n + j.val, by
        have := j.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ ≤ 0 := by
    rw [PoweringCircuit.nodeProdDepth_sum _ (gates_toPoweringCircuit_linear C j)]
    refine (List.foldr_map_max_le_iff _).mpr fun p hp => ?_
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact (PoweringCircuit.nodeProdDepth_var _ (gates_toPoweringCircuit_var C v)).le
  have hinner (j : Fin C.numInner) :
      C.toPoweringCircuit.nodeProdDepth ⟨n + C.numInner + j.val, by
        have := j.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ ≤ 1 := by
    rw [PoweringCircuit.nodeProdDepth_prodPow _ (gates_toPoweringCircuit_innerPow C j)]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
    exact Nat.add_le_add_right (hlin j) 1
  have hmid (i : Fin C.outerFanIn) :
      C.toPoweringCircuit.nodeProdDepth ⟨n + 2 * C.numInner + i.val, by
        have := i.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ ≤ 1 := by
    rw [PoweringCircuit.nodeProdDepth_sum _ (gates_toPoweringCircuit_middle C i)]
    refine (List.foldr_map_max_le_iff _).mpr fun p hp => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact hinner t.2
  have houter (i : Fin C.outerFanIn) :
      C.toPoweringCircuit.nodeProdDepth ⟨n + 2 * C.numInner + C.outerFanIn + i.val, by
        have := i.isLt
        simp only [numNodes_toPoweringCircuit, size]
        omega⟩ ≤ 2 := by
    rw [PoweringCircuit.nodeProdDepth_prodPow _ (gates_toPoweringCircuit_outerPow C i)]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
    exact Nat.add_le_add_right (hmid i) 1
  rw [PoweringCircuit.prodDepth_eq,
    PoweringCircuit.nodeProdDepth_sum _ (gates_toPoweringCircuit_output C)]
  refine (List.foldr_map_max_le_iff _).mpr fun p hp => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact houter i

scoped grind_pattern prodDepth_toPoweringCircuit_le => C.toPoweringCircuit.prodDepth

/-- Explicit upper bound on the total wire count of `C.toPoweringCircuit`. -/
theorem wireCount_toPoweringCircuit_le [Zero K] [One K] (C : DepthFivePoweringCircuit K n) :
    C.toPoweringCircuit.wireCount ≤
      C.numInner * (n + 1) + C.outerFanIn * (C.innerFanIn + 2) := by
  let bound (k : ℕ) : ℕ :=
    if k < n then 0
    else if k < n + C.numInner then n
    else if k < n + 2 * C.numInner then 1
    else if k < n + 2 * C.numInner + C.outerFanIn then C.innerFanIn
    else if k < n + 2 * C.numInner + 2 * C.outerFanIn then 1
    else C.outerFanIn
  have hgate (k : Fin C.toPoweringCircuit.numNodes) :
      (C.toPoweringCircuit.gates k).wireCount ≤ bound k.val := by
    dsimp only [toPoweringCircuit, bound]
    split_ifs with h0 h1 h2 h3 h4
    · simp
    · simp
    · simp
    · simpa using C.length_middleTerms_le_innerFanIn ⟨k.val - (n + 2 * C.numInner), by omega⟩
    · simp
    · simp
  have hconst : ∀ (a b c : ℕ), (∀ x < b, bound (a + x) = c) →
      ∑ x ∈ Finset.range b, bound (a + x) = b * c := fun a b c h => by
    rw [Finset.sum_congr rfl fun x hx => h x (Finset.mem_range.mp hx)]
    simp
  rw [PoweringCircuit.wireCount_eq]
  refine (Finset.sum_le_sum fun k _ => hgate k).trans ?_
  rw [Fin.sum_univ_eq_sum_range bound C.toPoweringCircuit.numNodes, numNodes_toPoweringCircuit,
    show n + C.size =
      ((((n + C.numInner) + C.numInner) + C.outerFanIn) + C.outerFanIn) + 1 by
      simp only [size]
      omega]
  simp only [Finset.sum_range_add, Finset.sum_range_one]
  have h0 : ∑ x ∈ Finset.range n, bound x = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [bound, Finset.mem_range.mp hx]
  have h1 := hconst n C.numInner n fun x hx => by simp [bound, hx]
  have h2 := hconst (n + C.numInner) C.numInner 1 fun x hx => by
    dsimp only [bound]
    split_ifs <;> omega
  have h3 := hconst (n + C.numInner + C.numInner) C.outerFanIn C.innerFanIn fun x hx => by
    dsimp only [bound]
    split_ifs <;> omega
  have h4 := hconst (n + C.numInner + C.numInner + C.outerFanIn) C.outerFanIn 1 fun x hx => by
    dsimp only [bound]
    split_ifs <;> omega
  have h5 : bound (n + C.numInner + C.numInner + C.outerFanIn + C.outerFanIn + 0) =
      C.outerFanIn := by
    dsimp only [bound]
    split_ifs <;> omega
  rw [h0, h1, h2, h3, h4, h5]
  linarith

end Basic

end DepthFivePoweringCircuit

/-! ### 2. Fischer's powering identity (GKKS Lemma 4.3) -/

section Fischer

/-- **Fischer's powering identity in any `K`-algebra** ([Fischer1994],
[GuptaKamathKayalSaptharishi2013, §4.2 Lemma 4.3, p. 9]): over any `[Field K] [CharZero K]`, a
product of `d + 1` elements in a commutative `K`-algebra is a `K`-linear combination of `2 ^ d`
`(d + 1)`-th powers of `K`-linear combinations, with universal coefficients independent of the
elements. Directly specializes `Cslib.Circuits.Waring.exists_waring_prod_X_two_pow`. -/
theorem exists_fischer_powering {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (d : ℕ) :
    ∃ (scale : (Fin d → Bool) → K) (coeff : (Fin d → Bool) → Fin (d + 1) → K),
      ∀ f : Fin (d + 1) → A,
        ∑ ℓ : Fin d → Bool, scale ℓ • (∑ j : Fin (d + 1), coeff ℓ j • f j) ^ (d + 1) =
          ∏ j : Fin (d + 1), f j := by
  obtain ⟨scale, coeff, hsc⟩ := Cslib.Circuits.Waring.exists_waring_prod_X_two_pow K d
  refine ⟨scale, coeff, fun f => ?_⟩
  have h := congrArg (MvPolynomial.aeval f) hsc
  simpa only [map_sum, map_mul, map_pow, map_prod, aeval_C, aeval_X, Algebra.smul_def] using h

/-- Scaled signed polarization over `[Field K] [CharZero K]` reusing
`Cslib.Algebra.boolean_cube_polarization`, absorbing `c / b!` into the `0`-th factor so that every
outer weight lies in `{1, -1}`. -/
private theorem scaled_boolean_cube_polarization {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [Algebra K A] {b : ℕ} (hb : 1 ≤ b) (c : K) (g : Fin b → A) :
    let g' : Fin b → A := fun k => if k.val = 0 then ((b.factorial : K)⁻¹ * c) • g k else g k
    ∑ S : Finset (Fin b), ((-1 : K) ^ (b - S.card)) • (∑ k ∈ S, g' k) ^ b =
      c • ∏ k : Fin b, g k := by
  intro g'
  simp only [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [Cslib.Algebra.boolean_cube_polarization b g',
    ← Finset.mul_prod_erase Finset.univ g' (Finset.mem_univ ⟨0, hb⟩),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ⟨0, hb⟩), Finset.prod_congr rfl fun k
      hk => ite_eq_right fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv),
    ← map_natCast (algebraMap K A)]
  simp only [g', ite_true, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero (R := K).mpr (Nat.factorial_ne_zero b)), one_mul]

end Fischer

/-! ### 3. GKKS Lemma 4.4: `HomogDepthFourCircuit` to `DepthFivePoweringCircuit` -/

section Lemma44

variable {K : Type u} [Field K]

private def combinedBottomWeight {n : ℕ} (D : HomogDepthFourCircuit K n)
    (q : Fin D.numBottomSum) (j : Fin D.numBottomProd) : K :=
  ((D.bottomSumTerms q).filter fun t => decide (t.2 = j)).map Prod.fst |>.sum

private def bottomTermData {n : ℕ} (D : HomogDepthFourCircuit K n) :
    Option (Fin D.numBottomSum × Fin D.numBottomProd) → K × List (Fin n)
  | none => (1, [])
  | some (q, j) => (combinedBottomWeight D q j, D.bottomInputs j)

private def paddedBottomForm {n b : ℕ} (c : K) (L : List (Fin n)) (k : Fin b) :
    K × (Fin n → K) :=
  let scale : K := (b.factorial : K)⁻¹ * c
  let raw : K × (Fin n → K) :=
    if hk : k.val < L.length then (0, fun v => if v = L[k.val] then 1 else 0) else (1, fun _ => 0)
  if k.val = 0 then (scale * raw.1, fun v => scale * raw.2 v) else raw

private theorem sum_paddedBottomForm_pow [CharZero K] {n b : ℕ} (hb : 1 ≤ b)
    (c : K) (L : List (Fin n)) (hL : L.length ≤ b) :
    ∑ S : Finset (Fin b),
      MvPolynomial.C ((-1 : K) ^ (b - S.card)) *
        (MvPolynomial.C (∑ k ∈ S, (paddedBottomForm (b := b) c L k).1) +
          ∑ v : Fin n, MvPolynomial.C (∑ k ∈ S, (paddedBottomForm (b := b) c L k).2 v) * X v) ^ b =
    MvPolynomial.C c * (L.map X).prod := by
  simp_rw [← smul_eq_C_mul]
  conv_rhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn]
  rw [← prod_ofFn_dite_lt hL, List.prod_ofFn, ← scaled_boolean_cube_polarization hb c]
  refine Finset.sum_congr rfl fun S _ => congrArg _ (congrArg (· ^ b) ?_)
  simp_rw [map_sum, Finset.sum_smul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by
    simp only [paddedBottomForm, Function.comp_apply]
    split_ifs <;> simp [Algebra.smul_def, algebraMap_eq, apply_ite MvPolynomial.C, ite_mul,
      Finset.sum_ite_eq']

private def middleIndices {n a : ℕ} (D : HomogDepthFourCircuit K n) (i : Fin D.topFanIn)
    (k : Fin a) : List (Option (Fin D.numBottomSum × Fin D.numBottomProd)) :=
  if hk : k.val < (D.topFactors i).length then
    (List.finRange D.numBottomProd).map fun j => some ((D.topFactors i)[k.val], j)
  else [none]

private noncomputable def depthFourInnerEquiv {n : ℕ} (D : HomogDepthFourCircuit K n) (b : ℕ) :
    Fin ((D.numBottomSum * D.numBottomProd + 1) * 2 ^ b) ≃
      Option (Fin D.numBottomSum × Fin D.numBottomProd) × Finset (Fin b) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_finset])).symm

private noncomputable def depthFourOuterEquiv {n : ℕ} (D : HomogDepthFourCircuit K n) (a : ℕ) :
    Fin (D.topFanIn * 2 ^ a) ≃ Fin D.topFanIn × Finset (Fin a) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_finset])).symm

private noncomputable def depthFiveOfDepthFour {n : ℕ} (D : HomogDepthFourCircuit K n)
    (a b : ℕ) : DepthFivePoweringCircuit K n where
  numInner := (D.numBottomSum * D.numBottomProd + 1) * 2 ^ b
  linearConst := fun idx =>
    let p := depthFourInnerEquiv D b idx
    ∑ k ∈ p.2, (paddedBottomForm (b := b) (bottomTermData D p.1).1 (bottomTermData D p.1).2 k).1
  linearCoeff := fun idx v =>
    let p := depthFourInnerEquiv D b idx
    ∑ k ∈ p.2, (paddedBottomForm (b := b) (bottomTermData D p.1).1 (bottomTermData D p.1).2 k).2 v
  innerExp := fun _ => b
  outerFanIn := D.topFanIn * 2 ^ a
  middleTerms := fun idx =>
    let q := depthFourOuterEquiv D a idx
    (q.2.toList.flatMap (middleIndices D q.1)).flatMap fun p =>
      (Finset.univ : Finset (Finset (Fin b))).toList.map fun S =>
        ((-1 : K) ^ (b - S.card), (depthFourInnerEquiv D b).symm (p, S))
  outerExp := fun _ => a
  outerCoeff := fun idx =>
    let q := depthFourOuterEquiv D a idx
    D.topCoeff q.1 * ((a.factorial : K)⁻¹ * (-1 : K) ^ (a - q.2.card))

private theorem middlePoly_depthFiveOfDepthFour [CharZero K] {n a b : ℕ}
    (D : HomogDepthFourCircuit K n) (hb : 1 ≤ b) (hDb : D.bottomDeg ≤ b)
    (idx : Fin (D.topFanIn * 2 ^ a)) :
    (depthFiveOfDepthFour D a b).middlePoly idx =
      ∑ k ∈ (depthFourOuterEquiv D a idx).2,
        if hk : k.val < (D.topFactors (depthFourOuterEquiv D a idx).1).length then
          D.bottomSumPoly (D.topFactors (depthFourOuterEquiv D a idx).1)[k.val]
        else 1 := by
  simp only [DepthFivePoweringCircuit.middlePoly, depthFiveOfDepthFour, List.flatMap_def,
    List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.map_congr_left fun p _ => by
    simpa [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList,
      DepthFivePoweringCircuit.innerPowPoly, DepthFivePoweringCircuit.linearPoly] using
      sum_paddedBottomForm_pow (K := K) hb (bottomTermData D p).1 (bottomTermData D p).2
        (by cases p <;> simp [bottomTermData, (D.length_bottomInputs_le_bottomDeg _).trans hDb]),
    middleIndices]
  split_ifs with hk
  · simpa only [List.map_map, Function.comp_def, ← Fin.sum_univ_def, bottomTermData,
      combinedBottomWeight, HomogDepthFourCircuit.bottomSumPoly,
      HomogDepthFourCircuit.bottomProdPoly, ← smul_eq_C_mul] using (sum_map_smul_eq_sum_filter
      (D.bottomSumTerms (D.topFactors (depthFourOuterEquiv D a idx).1)[k.val])
      D.bottomProdPoly).symm
  · simp [bottomTermData]

private theorem innerFanIn_depthFiveOfDepthFour {n a b : ℕ} (D : HomogDepthFourCircuit K n) :
    (depthFiveOfDepthFour D a b).innerFanIn ≤ a * D.size * 2 ^ b := by
  refine (depthFiveOfDepthFour D a b).innerFanIn_le_iff.mpr fun idx => ?_
  simpa [depthFiveOfDepthFour, List.length_flatMap, List.map_const', Fintype.card_finset] using
    (Finset.sum_le_card_nsmul _ _ D.size fun k _ => by
      rw [middleIndices]
      split_ifs <;> simp [HomogDepthFourCircuit.size]
      omega).trans (by
      simpa using Nat.mul_le_mul_right D.size
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin a)))

/-- **GKKS Lemma 4.4** ([GuptaKamathKayalSaptharishi2013, §4.2 Lemma 4.4, p. 9]): every
`HomogDepthFourCircuit` of size `s₁` with `topProdFanIn ≤ a` and `bottomDeg ≤ b` over
any `[Field K] [CharZero K]` compiles to an equivalent uniform unit-sign `DepthFivePoweringCircuit`
with explicit bounds: `outerFanIn ≤ s₁ * 2 ^ a`, `numInner ≤ s₁ ^ 2 * 2 ^ b`,
`innerFanIn ≤ a * s₁ * 2 ^ b`, and `size ≤ 5 * s₁ ^ 2 * 2 ^ (a + b)`. -/
theorem exists_depthFivePoweringCircuit_of_homogDepthFour [CharZero K] {n a b : ℕ}
    (D : HomogDepthFourCircuit K n) (hDa : D.topProdFanIn ≤ a) (hDb : D.bottomDeg ≤ b) :
    ∃ C : DepthFivePoweringCircuit K n,
      C.polynomial = D.polynomial ∧
      C.HasUnitSignWeights ∧
      C.HasUniformDeg a b ∧
      C.outerFanIn ≤ D.size * 2 ^ a ∧
      C.numInner ≤ D.size ^ 2 * 2 ^ b ∧
      C.innerFanIn ≤ a * D.size * 2 ^ b ∧
      C.size ≤ 5 * D.size ^ 2 * 2 ^ (a + b) := by
  have hs : 1 ≤ D.size ∧ D.topFanIn ≤ D.size ∧ D.numBottomSum + D.numBottomProd + 1 ≤ D.size := by
    dsimp only [HomogDepthFourCircuit.size]
    omega
  have hsq : D.numBottomSum * D.numBottomProd + 1 ≤ D.size ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hq : D.bottomSumPoly = fun q => MvPolynomial.C ((D.bottomSumTerms q).map Prod.fst).sum :=
      funext fun q => by simp [HomogDepthFourCircuit.bottomSumPoly,
        HomogDepthFourCircuit.bottomProdPoly, fun j => List.eq_nil_of_length_eq_zero
          (Nat.eq_zero_of_le_zero ((D.length_bottomInputs_le_bottomDeg j).trans hDb)),
        map_list_sum, List.map_map, Function.comp_def]
    refine ⟨⟨min a 1, fun _ => 0, fun _ _ => 0, fun _ => 0, 1,
        fun _ => List.ofFn fun j : Fin (min a 1) => (1, j), fun _ => a, fun _ => ∑ i, D.topCoeff i *
          ((D.topFactors i).map fun q => ((D.bottomSumTerms q).map Prod.fst).sum).prod⟩,
      ?_, fun _ _ ht => (List.mem_ofFn.mp ht).elim fun _ h => h ▸ Or.inl rfl,
      ⟨fun _ => rfl, fun _ => rfl⟩, Nat.mul_pos hs.1 Nat.one_le_two_pow,
      (min_le_right a 1).trans (by simpa using Nat.one_le_pow 2 D.size hs.1),
      DepthFivePoweringCircuit.innerFanIn_le_iff _ |>.mpr fun _ => by
        cases a <;> simp [Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hs.1)], by
        simp only [DepthFivePoweringCircuit.size, add_zero]
        linarith [min_le_right a 1, Nat.mul_pos (Nat.pow_pos (n := 2) hs.1)
          (Nat.one_le_two_pow (n := a))]⟩
    cases a <;> simp [HomogDepthFourCircuit.polynomial, HomogDepthFourCircuit.topProdPoly, hq,
      map_list_prod, List.map_map, Function.comp_def, DepthFivePoweringCircuit.polynomial,
      DepthFivePoweringCircuit.outerPowPoly, DepthFivePoweringCircuit.middlePoly,
      DepthFivePoweringCircuit.innerPowPoly]
  · refine ⟨depthFiveOfDepthFour D a b, ?_, fun _ _ ht => (List.mem_flatMap.mp ht).elim fun _ h =>
        (List.mem_map.mp h.2).elim fun S hS => hS.2 ▸ neg_one_pow_eq_or K (b - S.card),
      ⟨fun _ => rfl, fun _ => rfl⟩, Nat.mul_le_mul_right _ hs.2.1, Nat.mul_le_mul_right _ hsq,
      innerFanIn_depthFiveOfDepthFour D, by
        dsimp only [depthFiveOfDepthFour, DepthFivePoweringCircuit.size]
        linarith [Nat.mul_pos (Nat.pow_pos (n := 2) hs.1) (Nat.one_le_two_pow (n := a + b)),
          Nat.mul_le_mul (show D.topFanIn ≤ D.size ^ 2 by nlinarith)
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right a b)),
          Nat.mul_le_mul hsq (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left b a))]⟩
    let e := depthFourOuterEquiv D a
    refine (Fintype.sum_equiv e _ (fun p => MvPolynomial.C ((depthFiveOfDepthFour D a b).outerCoeff
      (e.symm p)) * (depthFiveOfDepthFour D a b).outerPowPoly (e.symm p)) fun _ => by simp).trans ?_
    rw [Fintype.sum_prod_type, HomogDepthFourCircuit.polynomial]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [DepthFivePoweringCircuit.outerPowPoly, middlePoly_depthFiveOfDepthFour D hb hDb]
    simp only [e, depthFiveOfDepthFour, Equiv.apply_symm_apply, map_mul, map_pow, map_neg, map_one,
      mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Cslib.Algebra.boolean_cube_polarization a (fun k : Fin a => if hk :
        k.val < (D.topFactors i).length then D.bottomSumPoly (D.topFactors i)[k.val] else 1),
      ← map_natCast (MvPolynomial.C (R := K)), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)), map_one, one_mul,
      HomogDepthFourCircuit.topProdPoly]
    conv_rhs =>
      rw [← List.ofFn_getElem (xs := D.topFactors i), List.map_ofFn,
        ← prod_ofFn_dite_lt ((D.length_topFactors_le_topProdFanIn i).trans hDa), List.prod_ofFn]
    rfl

end Lemma44

/-! ### 4. Homogeneous `MatrixABP` to depth-four (GKKS Thm 4.1 / Cor 4.2) and depth-five (Cor 4.5)
-/

section HomogeneousABP

/-- A `MatrixABP` is homogeneous-linear if every forward edge carries a homogeneous linear form
(zero constant term). -/
@[expose] def IsHomogLinearABP {R : Type u} [Zero R] {n m : ℕ} (P : MatrixABP R n m) : Prop :=
  ∀ e : StrictUpperIdx (m + 1), (P.edge e).const = 0

/-- Formal polynomial adjacency matrix of a `MatrixABP` is strictly upper triangular. -/
theorem isStrictUpperTriangular_adjPolyMatrix {R : Type u} [CommSemiring R] {n m : ℕ}
    (P : MatrixABP R n m) : P.adjPolyMatrix.IsStrictUpperTriangular := fun _ _ h => by
  simp [MatrixABP.adjPolyMatrix, h]

/-- **Neumann path-sum expansion of `MatrixABP.poly`**: over every commutative ring `R`, the formal
polynomial computed by `P : MatrixABP R n m` equals
`∑ k : Fin (m + 1), (P.adjPolyMatrix ^ k) 0 (Fin.last m)`. -/
theorem matrixABP_poly_eq_sum_adjPolyMatrix_pow {R : Type u} [CommRing R] {n m : ℕ}
    (P : MatrixABP R n m) :
    P.poly = ∑ k : Fin (m + 1), (P.adjPolyMatrix ^ k.val) 0 (Fin.last m) := by
  let A := P.adjPolyMatrix
  have hA : A.IsStrictUpperTriangular := isStrictUpperTriangular_adjPolyMatrix P
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) R) :=
    ∑ k ∈ Finset.range (m + 1), A ^ k
  have hSU : S * (1 - A) = 1 := by
    have hU : IsUnitUpperTriangular (1 - A) := by
      have hsub : (1 - A) - 1 = -A := by abel
      rw [IsUnitUpperTriangular, hsub]
      exact hA.neg
    have hinv : unitUpperInv (1 - A) = S := by
      simp [unitUpperInv, S]
    simpa [hinv] using unitUpperInv_mul hU
  let q : Fin (m + 1) → MvPolynomial (Fin n) R := Pi.single 0 1 ᵥ* S
  have hq : q = Pi.single 0 1 + q ᵥ* A := by
    have hmul : q ᵥ* (1 - A) = Pi.single 0 1 := by
      change (Pi.single 0 1 ᵥ* S) ᵥ* (1 - A) = Pi.single 0 1
      rw [Matrix.vecMul_vecMul, hSU, Matrix.vecMul_one]
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hdet := eq_det_submatrix_sub_one_of_eq_single_add_vecMul A
    (fun _ _ hji => hA (not_lt.mpr hji)) hq
  have hq_last : q (Fin.last m) = ∑ k : Fin (m + 1), (A ^ k.val) 0 (Fin.last m) := by
    simp only [q, Matrix.single_one_vecMul, Matrix.row_apply, S, Matrix.sum_apply]
    exact (Fin.sum_univ_eq_sum_range (fun c => (A ^ c) 0 (Fin.last m)) (m + 1)).symm
  rw [MatrixABP.poly, MatrixABP.ikPolyMatrix, ← hdet, hq_last]

/-- Every entry of `P.adjPolyMatrix ^ k` is homogeneous of degree `k` when `P` is
homogeneous-linear. -/
theorem isHomogeneous_adjPolyMatrix_pow {R : Type u} [CommSemiring R] {n m : ℕ}
    {P : MatrixABP R n m} (hlin : IsHomogLinearABP P) (k : ℕ) (u v : Fin (m + 1)) :
    ((P.adjPolyMatrix ^ k) u v).IsHomogeneous k := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · exact isHomogeneous_one (Fin n) R
    · exact isHomogeneous_zero (Fin n) R 0
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun w _ => ?_
    have h1 : (P.adjPolyMatrix w v).IsHomogeneous 1 := by
      simp only [MatrixABP.adjPolyMatrix]
      split_ifs with hlt
      · simp only [Hierarchy.AffineLabel.polynomial, hlin ⟨w, v, hlt⟩, map_zero, zero_add]
        exact IsHomogeneous.sum _ _ _ fun r _ => isHomogeneous_C_mul_X _ r
      · exact isHomogeneous_zero (Fin n) R 1
    exact (ih u w).mul h1

/-- For any homogeneous-linear `MatrixABP`, the degree-`d` homogeneous component of `P.poly` is
`(P.adjPolyMatrix ^ d) 0 (Fin.last m)` for all `d : ℕ`. -/
theorem homogeneousComponent_matrixABP_poly {R : Type u} [CommRing R] {n m : ℕ}
    {P : MatrixABP R n m} (hlin : IsHomogLinearABP P) (d : ℕ) :
    MvPolynomial.homogeneousComponent d P.poly = (P.adjPolyMatrix ^ d) 0 (Fin.last m) := by
  rw [matrixABP_poly_eq_sum_adjPolyMatrix_pow, map_sum]
  by_cases hd : d < m + 1
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · exact MvPolynomial.homogeneousComponent_eq_self
        (isHomogeneous_adjPolyMatrix_pow hlin d 0 (Fin.last m))
    · intro k _ hk
      have hne : d ≠ k.val := fun hv => hk (Fin.ext hv.symm)
      rw [MvPolynomial.homogeneousComponent_of_mem
        (isHomogeneous_adjPolyMatrix_pow hlin k.val 0 (Fin.last m)), ite_eq_right hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzero : (P.adjPolyMatrix ^ d) 0 (Fin.last m) = 0 := by
      have hnil : P.adjPolyMatrix ^ (m + 1) = 0 :=
        strictUpper_pow_eq_zero (isStrictUpperTriangular_adjPolyMatrix P)
      have hpow : P.adjPolyMatrix ^ d =
          P.adjPolyMatrix ^ (m + 1) * P.adjPolyMatrix ^ (d - (m + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, hnil, zero_mul, Matrix.zero_apply]
    rw [hzero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := k.isLt
    rw [MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_adjPolyMatrix_pow hlin k.val 0 (Fin.last m)), ite_eq_right (by omega)]

/-- Block-product expansion of a matrix power `M ^ (∑ k, b k)` into a sum over `a`
intermediate vertices. -/
private theorem matrix_pow_sum_eq_sum_paths {R : Type*} [CommSemiring R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) :
    ∀ (a : ℕ) (b : Fin (a + 1) → ℕ) (u v : Fin N),
      (M ^ (∑ k : Fin (a + 1), b k)) u v =
        ∑ w : Fin a → Fin N,
          ∏ k : Fin (a + 1),
            (M ^ b k) (if hk0 : k.val = 0 then u else w ⟨k.val - 1, by omega⟩)
              (if hka : k.val < a then w ⟨k.val, hka⟩ else v)
  | 0, b, u, v => by simp
  | a + 1, b, u, v => by
    rw [Fin.sum_univ_castSucc, pow_add, Matrix.mul_apply]
    conv_rhs => rw [← (Fin.snocEquiv (fun _ : Fin (a + 1) => Fin N)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [matrix_pow_sum_eq_sum_paths M a (fun k => b k.castSucc) u z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    conv_rhs => rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Fin.snocEquiv_apply, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.snoc, Fin.castLT]
      split_ifs <;> first | rfl | omega
    · simp [Fin.snocEquiv_apply, Fin.snoc]

/-- Sum of block sizes `if k + 1 < a then t else d - (a - 1) * t` equals `d`. -/
private theorem sum_abpBlockLen {d t : ℕ} (hd0 : d ≠ 0) (ht : 1 ≤ t) :
    let a := (d + t - 1) / t
    let r := d - (a - 1) * t
    (1 ≤ a) ∧ (r ≤ t) ∧
      (∑ k : Fin a, if k.val + 1 < a then t else r) = d := by
  intro a r
  have ha_pos : 1 ≤ a := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have h1 : d + t - 1 < a * t + t := Nat.lt_div_mul_add ht
  have h2 : a * t ≤ d + t - 1 := Nat.div_mul_le_self (d + t - 1) t
  have h3 : (a - 1) * t + t = a * t := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t ha_pos)]
  refine ⟨ha_pos, by omega, ?_⟩
  rw [← (finCongr (show a - 1 + 1 = a by omega)).sum_comp, Fin.sum_univ_castSucc,
    Finset.sum_congr rfl fun k _ => ite_eq_left (Nat.add_lt_of_lt_sub k.isLt),
    ite_eq_right (by simpa [Fin.val_last] using show ¬ (a - 1 + 1 < a) by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private noncomputable def abpBlockCircuit {R : Type u} [CommSemiring R] {n m a t r : ℕ}
    (P : MatrixABP R n m) (hlin : IsHomogLinearABP P) (hr_le : r ≤ t)
    (eMon : Fin (monomialExponentsLe (Fin n) t).card ≃ {α // α ∈ monomialExponentsLe (Fin n) t})
    (eBot : Fin (2 * (m + 1) ^ 2) ≃ Bool × Fin (m + 1) × Fin (m + 1))
    (eTop : Fin ((m + 1) ^ (a - 1)) ≃ (Fin (a - 1) → Fin (m + 1))) :
    HomogDepthFourCircuit R n :=
  let botPoly (q : Fin (2 * (m + 1) ^ 2)) : MvPolynomial (Fin n) R :=
    (P.adjPolyMatrix ^ (if (eBot q).1 then r else t)) (eBot q).2.1 (eBot q).2.2
  { numBottomProd := (monomialExponentsLe (Fin n) t).card
    bottomInputs := fun j => (eMon j).val.toMultiset.toList
    numBottomSum := 2 * (m + 1) ^ 2
    bottomSumTerms := fun q =>
      (botPoly q).support.attach.toList.map fun α =>
        ((botPoly q).coeff α.val, eMon.symm ⟨α.val, mem_monomialExponentsLe.mpr <| by
          rw [Finsupp.degree_eq_weight_one]
          have hhom := isHomogeneous_adjPolyMatrix_pow hlin
            (if (eBot q).1 then r else t) (eBot q).2.1 (eBot q).2.2
          have hdeg_le : (if (eBot q).1 then r else t) ≤ t := by split_ifs <;> omega
          exact (hhom (MvPolynomial.mem_support_iff.mp α.property)).le.trans hdeg_le⟩)
    topFanIn := (m + 1) ^ (a - 1)
    topCoeff := fun _ => 1
    topFactors := fun i =>
      List.ofFn fun k : Fin a =>
        let w := eTop i
        eBot.symm (decide (¬ k.val + 1 < a),
          if hk0 : k.val = 0 then 0 else w ⟨k.val - 1, by omega⟩,
          if hka : k.val < a - 1 then w ⟨k.val, hka⟩ else Fin.last m) }

private theorem bottomSumPoly_abpBlockCircuit {R : Type u} [CommSemiring R] {n m a t r : ℕ}
    (P : MatrixABP R n m) (hlin : IsHomogLinearABP P) (hr_le : r ≤ t)
    (eMon : Fin (monomialExponentsLe (Fin n) t).card ≃ {α // α ∈ monomialExponentsLe (Fin n) t})
    (eBot : Fin (2 * (m + 1) ^ 2) ≃ Bool × Fin (m + 1) × Fin (m + 1))
    (eTop : Fin ((m + 1) ^ (a - 1)) ≃ (Fin (a - 1) → Fin (m + 1)))
    (q : Fin (2 * (m + 1) ^ 2)) :
    (abpBlockCircuit (a := a) (r := r) P hlin hr_le eMon eBot eTop).bottomSumPoly q =
      (P.adjPolyMatrix ^ (if (eBot q).1 then r else t)) (eBot q).2.1 (eBot q).2.2 := by
  set f := (P.adjPolyMatrix ^ (if (eBot q).1 then r else t)) (eBot q).2.1 (eBot q).2.2
  unfold HomogDepthFourCircuit.bottomSumPoly
  simp_rw [show ∀ j, (abpBlockCircuit (a := a) (r := r) P hlin hr_le eMon eBot eTop).bottomProdPoly
      j = MvPolynomial.monomial (eMon j).val 1 from fun j => by
    simp only [HomogDepthFourCircuit.bottomProdPoly, abpBlockCircuit, ← Multiset.prod_coe,
      ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    rw [Finsupp.prod_mapDomain_index pow_zero (fun _ _ _ => pow_add _ _ _)]
    simpa only [map_one, one_mul] using
      (MvPolynomial.monomial_eq (R := R) (s := (eMon j).val) (a := (1 : R))).symm]
  simp only [abpBlockCircuit, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
    ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  conv_rhs => rw [f.as_sum]
  exact (Finset.sum_attach f.support fun α => MvPolynomial.C (f.coeff α) *
    MvPolynomial.monomial α 1).trans (Finset.sum_congr rfl fun α _ => by
      rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one])

/-- **GKKS Theorem 4.1 (matrix-power block splitting)**
([GuptaKamathKayalSaptharishi2013, §4.1 Theorem 4.1, p. 8]): for any homogeneous-linear
`MatrixABP R n m` over `[CommSemiring R]`, degree `d`, and block size `t ≥ 1`, letting
`a = (d + t - 1) / t`, `(P.adjPolyMatrix ^ d) 0 (Fin.last m)` is computed by a homogeneous
depth-four circuit with `topProdFanIn ≤ a`, `bottomDeg ≤ t`, `topFanIn ≤ (m + 1) ^ (a - 1)`,
`numBottomSum ≤ 2 * (m + 1) ^ 2`, and `numBottomProd = (n + t).choose t`. -/
theorem exists_homogDepthFourCircuit_of_matrixABP_pow {R : Type u} [CommSemiring R] {n m d t : ℕ}
    (P : MatrixABP R n m) (hlin : IsHomogLinearABP P) (ht : 1 ≤ t) :
    let a := (d + t - 1) / t
    ∃ D : HomogDepthFourCircuit R n,
      D.polynomial = (P.adjPolyMatrix ^ d) 0 (Fin.last m) ∧
      D.IsHomogeneous d ∧
      D.topProdFanIn ≤ a ∧
      D.bottomDeg ≤ t ∧
      D.topFanIn ≤ (m + 1) ^ (a - 1) ∧
      D.numBottomSum ≤ 2 * (m + 1) ^ 2 ∧
      D.numBottomProd = Nat.choose (n + t) t := by
  classical
  intro a
  let eMon := (Fintype.equivFinOfCardEq (Fintype.card_coe (monomialExponentsLe (Fin n) t))).symm
  have hcard_mon : (monomialExponentsLe (Fin n) t).card = Nat.choose (n + t) t := by
    rw [card_monomialExponentsLe, Fintype.card_fin, Nat.add_comm, Nat.choose_symm_add]
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨⟨(monomialExponentsLe (Fin n) t).card, fun j => (eMon j).val.toMultiset.toList, 0,
        Fin.elim0, 1, fun _ => if (0 : Fin (m + 1)) = Fin.last m then 1 else 0, fun _ => []⟩,
      by simp [HomogDepthFourCircuit.polynomial, HomogDepthFourCircuit.topProdPoly,
        Matrix.one_apply, apply_ite MvPolynomial.C],
      ⟨Fin.elim0, fun q => q.elim0, fun _ => rfl⟩,
      by simp [HomogDepthFourCircuit.topProdFanIn],
      HomogDepthFourCircuit.bottomDeg_le_iff _ |>.mpr fun j => by
        simpa [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.sum,
          Finsupp.degree_apply] using mem_monomialExponentsLe.mp (eMon j).property,
      Nat.one_le_pow _ _ (Nat.succ_pos m), Nat.zero_le _, hcard_mon⟩
  · obtain ⟨ha_pos, hr_le, hsum_bFun⟩ := sum_abpBlockLen hd0 ht
    let r := d - (a - 1) * t
    let eBot : Fin (2 * (m + 1) ^ 2) ≃ Bool × Fin (m + 1) × Fin (m + 1) :=
      (Fintype.equivFinOfCardEq (by simp [sq])).symm
    let eTop : Fin ((m + 1) ^ (a - 1)) ≃ (Fin (a - 1) → Fin (m + 1)) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let D := abpBlockCircuit (a := a) (r := r) P hlin hr_le eMon eBot eTop
    refine ⟨D, ?_, ?_, D.topProdFanIn_le_iff.mpr fun _ => by simp [D, abpBlockCircuit],
      D.bottomDeg_le_iff.mpr fun j => by
        simpa [D, abpBlockCircuit, Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.sum,
          Finsupp.degree_apply] using mem_monomialExponentsLe.mp (eMon j).property,
      le_rfl, le_rfl, hcard_mon⟩
    · have ha_eq : a - 1 + 1 = a := by omega
      have hmat := matrix_pow_sum_eq_sum_paths P.adjPolyMatrix (a - 1)
        (fun k => if k.val + 1 < a then t else r) 0 (Fin.last m)
      rw [show ∑ k : Fin (a - 1 + 1), (if k.val + 1 < a then t else r) = d from
        (Fintype.sum_equiv (finCongr ha_eq) _ _ fun _ => rfl).trans hsum_bFun] at hmat
      rw [hmat, HomogDepthFourCircuit.polynomial]
      refine Fintype.sum_equiv eTop _ _ fun i => ?_
      simp only [D, abpBlockCircuit, map_one, one_mul, HomogDepthFourCircuit.topProdPoly,
        List.map_ofFn, List.prod_ofFn]
      refine Fintype.prod_equiv (finCongr ha_eq.symm) _ _ fun k => ?_
      change (abpBlockCircuit (a := a) (r := r) P hlin hr_le eMon eBot eTop).bottomSumPoly _ = _
      rw [bottomSumPoly_abpBlockCircuit]
      simp only [Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
      by_cases hk : k.val + 1 < a <;> simp [hk]
    · refine ⟨fun q => if (eBot q).1 then r else t, fun q term hterm => ?_, fun i => ?_⟩
      · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hterm
        simp only [D, abpBlockCircuit, Equiv.apply_symm_apply, Multiset.length_toList,
          Finsupp.card_toMultiset, Function.id_def, Finsupp.sum, ← Finsupp.degree_apply,
          Finsupp.degree_eq_weight_one]
        exact isHomogeneous_adjPolyMatrix_pow hlin (if (eBot q).1 then r else t)
          (eBot q).2.1 (eBot q).2.2 (MvPolynomial.mem_support_iff.mp α.property)
      · simp only [D, abpBlockCircuit, List.map_ofFn, List.sum_ofFn]
        exact (Finset.sum_congr rfl fun k _ => by
          by_cases hk : k.val + 1 < a <;> simp [hk, a, r]).trans hsum_bFun

/-- **GKKS Theorem 4.1** ([GuptaKamathKayalSaptharishi2013, §4.1 Theorem 4.1, p. 8]): every
homogeneous-linear `MatrixABP R n m` over `[CommRing R]` whose formal polynomial is homogeneous of
degree `d` compiles, for any block parameter `t ≥ 1`, to an equivalent homogeneous depth-four
circuit with `topProdFanIn ≤ (d + t - 1) / t` and `bottomDeg ≤ t`. -/
theorem exists_homogDepthFourCircuit_of_homogMatrixABP {R : Type u} [CommRing R] {n m d t : ℕ}
    (P : MatrixABP R n m) (hlin : IsHomogLinearABP P) (hdeg : P.poly.IsHomogeneous d)
    (ht : 1 ≤ t) :
    let a := (d + t - 1) / t
    ∃ D : HomogDepthFourCircuit R n,
      D.polynomial = P.poly ∧
      D.IsHomogeneous d ∧
      D.topProdFanIn ≤ a ∧
      D.bottomDeg ≤ t ∧
      D.topFanIn ≤ (m + 1) ^ (a - 1) ∧
      D.numBottomSum ≤ 2 * (m + 1) ^ 2 ∧
      D.numBottomProd = Nat.choose (n + t) t := by
  have heq : (P.adjPolyMatrix ^ d) 0 (Fin.last m) = P.poly := by
    rw [← homogeneousComponent_matrixABP_poly hlin d,
      MvPolynomial.homogeneousComponent_eq_self hdeg]
  simpa only [heq] using exists_homogDepthFourCircuit_of_matrixABP_pow (d := d) P hlin ht

/-- **GKKS Corollary 4.2** ([GuptaKamathKayalSaptharishi2013, §4.1 Corollary 4.2, p. 8]): setting
`t = Nat.sqrt d + 1` in Theorem 4.1 compiles a homogeneous degree-`d` `MatrixABP R n m` into a
homogeneous depth-four circuit with both `topProdFanIn ≤ Nat.sqrt d + 1` and
`bottomDeg ≤ Nat.sqrt d + 1` and size
`≤ 1 + (m + 1) ^ Nat.sqrt d + 2 * (m + 1) ^ 2 + (n + Nat.sqrt d + 1).choose (Nat.sqrt d + 1)`. -/
theorem exists_homogDepthFourCircuit_sqrt_of_homogMatrixABP {R : Type u} [CommRing R] {n m d : ℕ}
    (P : MatrixABP R n m) (hlin : IsHomogLinearABP P) (hdeg : P.poly.IsHomogeneous d) :
    let t := Nat.sqrt d + 1
    ∃ D : HomogDepthFourCircuit R n,
      D.polynomial = P.poly ∧
      D.IsHomogeneous d ∧
      D.topProdFanIn ≤ t ∧
      D.bottomDeg ≤ t ∧
      D.size ≤ 1 + (m + 1) ^ Nat.sqrt d + 2 * (m + 1) ^ 2 + Nat.choose (n + t) t := by
  intro t
  have ht : 1 ≤ t := Nat.succ_pos _
  obtain ⟨D, hpoly, hhom, htop, hbot, htf, hbs, hbp⟩ :=
    exists_homogDepthFourCircuit_of_homogMatrixABP P hlin hdeg ht
  have ha_le : (d + t - 1) / t ≤ t := by
    have hsq : d < t * t := by simpa [t, sq] using Nat.lt_succ_sqrt' d
    exact (Nat.div_le_iff_le_mul_add_pred ht).mpr (by omega)
  have ha_sub : (d + t - 1) / t - 1 ≤ Nat.sqrt d := by omega
  refine ⟨D, hpoly, hhom, htop.trans ha_le, hbot, ?_⟩
  have hpow : (m + 1) ^ ((d + t - 1) / t - 1) ≤ (m + 1) ^ Nat.sqrt d :=
    Nat.pow_le_pow_right (Nat.succ_pos m) ha_sub
  have hsize : D.size = 1 + D.topFanIn + D.numBottomSum + D.numBottomProd := rfl
  omega

/-- **GKKS Corollary 4.5** ([GuptaKamathKayalSaptharishi2013, §4.2 Corollary 4.5, p. 9]): combining
Theorem 4.1 with Lemma 4.4 compiles any homogeneous degree-`d` `MatrixABP K n m` over
`[Field K] [CharZero K]` (with `t ≥ 1` and `a = (d + t - 1) / t`) into an equivalent uniform
unit-sign `DepthFivePoweringCircuit` with explicit fan-in and size bounds. -/
theorem exists_depthFivePoweringCircuit_of_homogMatrixABP {K : Type u} [Field K] [CharZero K]
    {n m d t : ℕ} (P : MatrixABP K n m) (hlin : IsHomogLinearABP P) (hdeg : P.poly.IsHomogeneous d)
    (ht : 1 ≤ t) :
    let a := (d + t - 1) / t
    let s₁ := 1 + (m + 1) ^ (a - 1) + 2 * (m + 1) ^ 2 + Nat.choose (n + t) t
    ∃ C : DepthFivePoweringCircuit K n,
      C.polynomial = P.poly ∧
      C.HasUnitSignWeights ∧
      C.HasUniformDeg a t ∧
      C.outerFanIn ≤ s₁ * 2 ^ a ∧
      C.numInner ≤ s₁ ^ 2 * 2 ^ t ∧
      C.innerFanIn ≤ a * s₁ * 2 ^ t ∧
      C.size ≤ 5 * s₁ ^ 2 * 2 ^ (a + t) := by
  intro a s₁
  obtain ⟨D, hpoly, _, htop, hbot, htf, hbs, hbp⟩ :=
    exists_homogDepthFourCircuit_of_homogMatrixABP P hlin hdeg ht
  have hs_le : D.size ≤ s₁ := by
    change D.topFanIn ≤ (m + 1) ^ (a - 1) at htf
    have : D.size = 1 + D.topFanIn + D.numBottomSum + D.numBottomProd := rfl
    omega
  obtain ⟨C, hCpoly, hunit, hunif, hof, hni, hif, hsz⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D htop hbot
  have hs_sq : D.size ^ 2 ≤ s₁ ^ 2 := Nat.pow_le_pow_left hs_le 2
  refine ⟨C, hCpoly.trans hpoly, hunit, hunif,
    hof.trans (Nat.mul_le_mul_right _ hs_le),
    hni.trans (Nat.mul_le_mul_right _ hs_sq),
    hif.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_le)),
    hsz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hs_sq))⟩

end HomogeneousABP

/-! ### 5. Concrete non-vacuity and boundary witnesses -/

section Witnesses

/-- Degenerate boundary witness: `n = 0`, `a = 0`, `b = 0` (`outerExp = 0`, `innerExp = 0`),
also exercising `exists_depthFivePoweringCircuit_of_homogDepthFour` at `b = 0`. -/
private example :
    ∃ C : DepthFivePoweringCircuit ℚ 0,
      C.polynomial = MvPolynomial.C 5 ∧
      C.HasUnitSignWeights ∧ C.HasUniformDeg 0 0 ∧
      C.toPoweringCircuit.eval = MvPolynomial.C 5 ∧
      C.toPoweringCircuit.prodDepth ≤ 2 := by
  let D : HomogDepthFourCircuit ℚ 0 :=
    { numBottomProd := 1, bottomInputs := fun _ => [], numBottomSum := 1,
      bottomSumTerms := fun _ => [(1, 0)], topFanIn := 1, topCoeff := fun _ => 5,
      topFactors := fun _ => [] }
  have hD : D.polynomial = MvPolynomial.C 5 := by
    simp [D, HomogDepthFourCircuit.polynomial, HomogDepthFourCircuit.topProdPoly]
  obtain ⟨C, hpoly, hunit, hunif, _, _, _, _⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D (a := 0) (b := 0)
      (D.topProdFanIn_le_iff.mpr fun _ => le_rfl)
      (D.bottomDeg_le_iff.mpr fun _ => le_rfl)
  exact ⟨C, hpoly.trans hD, hunit, hunif, C.polynomial_toPoweringCircuit.trans (hpoly.trans hD),
    C.prodDepth_toPoweringCircuit_le⟩

/-- Non-trivial `a = 2, b = 2` witness exercising `toPoweringCircuit` and GKKS Lemma 4.4
(`exists_depthFivePoweringCircuit_of_homogDepthFour`) on `X 0 * X 1` over `ℚ`. -/
private example :
    ∃ C : DepthFivePoweringCircuit ℚ 2,
      C.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ∧
      C.HasUnitSignWeights ∧ C.HasUniformDeg 2 2 ∧
      C.toPoweringCircuit.eval = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ∧
      C.toPoweringCircuit.prodDepth ≤ 2 := by
  let D : HomogDepthFourCircuit ℚ 2 :=
    { numBottomProd := 2
      bottomInputs := fun j => if j = 0 then [0] else [1]
      numBottomSum := 2
      bottomSumTerms := fun q => if q = 0 then [(1, 0)] else [(1, 1)]
      topFanIn := 1
      topCoeff := fun _ => 1
      topFactors := fun _ => [0, 1] }
  have hD : D.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 := by
    simp [D, HomogDepthFourCircuit.polynomial, HomogDepthFourCircuit.topProdPoly,
      HomogDepthFourCircuit.bottomSumPoly, HomogDepthFourCircuit.bottomProdPoly]
  obtain ⟨C, hpoly, hunit, hunif, _, _, _, _⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D (a := 2) (b := 2)
      (D.topProdFanIn_le_iff.mpr fun i => by
        fin_cases i
        decide)
      (D.bottomDeg_le_iff.mpr fun j => by fin_cases j <;> decide)
  exact ⟨C, hpoly.trans hD, hunit, hunif, C.polynomial_toPoweringCircuit.trans (hpoly.trans hD),
    C.prodDepth_toPoweringCircuit_le⟩

/-- Concrete homogeneous-ABP witness exercising GKKS Theorem 4.1 (`a = 2, t = 1`) and
GKKS Corollary 4.5 on a 2-step ABP computing `X 0 * X 1` over `ℚ`. -/
private example :
    (∃ D : HomogDepthFourCircuit ℚ 2,
      D.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ∧
      D.IsHomogeneous 2 ∧ D.topProdFanIn ≤ 2 ∧ D.bottomDeg ≤ 1) ∧
    (∃ C : DepthFivePoweringCircuit ℚ 2,
      C.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ∧
      C.HasUnitSignWeights ∧ C.HasUniformDeg 2 1) := by
  let P : MatrixABP ℚ 2 2 :=
    { edge := fun e =>
        if e.row.val = 0 ∧ e.col.val = 1 then scaleVarLabel 1 0
        else if e.row.val = 1 ∧ e.col.val = 2 then scaleVarLabel 1 1
        else Hierarchy.AffineLabel.ofScalar 0 }
  have hlin : IsHomogLinearABP P := fun e => by
    simp only [P]
    split_ifs <;> rfl
  have hpow : (P.adjPolyMatrix ^ 2) 0 (Fin.last 2) = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp [P, MatrixABP.adjPolyMatrix, scaleVarLabel, Hierarchy.AffineLabel.polynomial,
      Hierarchy.AffineLabel.ofScalar]
  have hpoly : P.poly = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 := by
    rw [matrixABP_poly_eq_sum_adjPolyMatrix_pow, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : (P.adjPolyMatrix ^ 0) 0 (Fin.last 2) = 0 := by simp
    have h1 : (P.adjPolyMatrix ^ 1) 0 (Fin.last 2) = 0 := by
      simp [P, MatrixABP.adjPolyMatrix, Hierarchy.AffineLabel.polynomial,
        Hierarchy.AffineLabel.ofScalar]
    rw [h0, h1, hpow, zero_add, zero_add]
  have hhom : P.poly.IsHomogeneous 2 := by
    rw [hpoly]
    exact (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2))
  obtain ⟨D, hDpoly, hDhom, htop, hbot, _, _, _⟩ :=
    exists_homogDepthFourCircuit_of_homogMatrixABP P hlin hhom (t := 1) le_rfl
  obtain ⟨C, hCpoly, hunit, hunif, _, _, _, _⟩ :=
    exists_depthFivePoweringCircuit_of_homogMatrixABP P hlin hhom (t := 1) le_rfl
  exact ⟨⟨D, hDpoly.trans hpoly, hDhom, htop, hbot⟩,
    ⟨C, hCpoly.trans hpoly, hunit, hunif⟩⟩

end Witnesses

end Cslib.Circuits.Arithmetic.DepthReduction
