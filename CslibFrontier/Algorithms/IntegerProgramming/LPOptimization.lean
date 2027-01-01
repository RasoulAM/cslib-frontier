/-
Copyright (c) 2027 Brandon Weeks, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Matrix.OfLists
import CslibFrontier.Computability.Complexity.Problems.LinearProgramming.Khachiyan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-time LP optimization and exact rational vertex finding

This module upgrades polynomial-time linear-programming feasibility (`LPFeasibility.khachiyan`) to
exact rational linear-programming optimization and vertex finding over integer inequality systems
`A *ᵥ x ≤ b` (`IntLPSystem`), following Korte-Vygen Proposition 4.16 and Schrijver Sections 7.4
and 10.1.

* `pdSystem S c` encodes primal-dual optimality over `d + m` variables `(x, y)`: `A *ᵥ x ≤ b`,
  `0 ≤ y`, `y ᵥ* A = c`, and `y ⬝ᵥ b ≤ c ⬝ᵥ x`, certified by `Matrix.exists_dual_eq_of_bddAbove`
  and `Matrix.dotProduct_le_dotProduct_of_mulVec_le`.
* `lpFeasibleVertex S` and `lpMaxVertex S c` greedily tighten primal rows via
  `LPFeasibility.khachiyan` and solve the tight equality subsystem via
  `Cslib.LinearAlgebra.ratSolve`.
* Every vertex `v` (`S.IsVertex v`) obeys the row-count-independent Cramer bound
  `(v j).num.natAbs, (v j).den ≤ d! * M^d`, and both finders are certified `ComputableInPolyTime`.

## Main definitions

* `IntLPSystem`, `IntLPSystem.enc`, `encOptRatVec`, `encLPMaxInput`: integer LP systems and named
  multi-tape binary encodings.
* `IntLPSystem.Satisfies`, `IntLPSystem.HasBoxBound`, `IntLPSystem.EntryBound`,
  `IntLPSystem.IsVertex`: feasibility, box-boundedness, entry bound, and vertex predicates.
* `pdSystem`, `lpFeasibleVertex`, `lpMaxVertex`: primal-dual feasibility system and exact rational
  vertex finders.

## Main results

* `IntLPSystem.IsVertex.cramer_bound`: row-count-independent bound `d! * M^d` on every vertex.
* `pdSystem_mem_LPFeasibility_iff`: exact characterization of primal-dual feasibility.
* `lpFeasibleVertex_spec`, `lpFeasibleVertex_eq_none_iff`, `lpFeasibleVertex_satisfies`,
  `lpFeasibleVertex_of_eq_some`, `lpFeasibleVertex_cramer_bound`: line-free vertex soundness,
  unconditional infeasibility and feasibility characterizations, and Cramer bound for
  `lpFeasibleVertex`.
* `lpMaxVertex_spec`, `lpMaxVertex_eq_none_iff`, `lpMaxVertex_of_eq_some`,
  `lpMaxVertex_isGreatest`, `lpMaxVertex_cramer_bound`: exact optimality on line-free
  bounded-above systems, unconditional `none` and feasibility/`IsGreatest` characterizations,
  vertex characterization, and Cramer bound for `lpMaxVertex`.
* `computableInPolyTime_pdSystem`, `computableInPolyTime_lpFeasibleVertex`,
  `computableInPolyTime_lpMaxVertex`: multi-tape Turing machine polynomial-time certificates.

## Attribution

Greenfield formalization in `cslib-frontier` (Apache-2.0) building read-only on:

* Brandon Weeks
  (`CslibFrontier/Computability/Complexity/Problems/LinearProgramming/Khachiyan.lean`,
  `CslibFrontier/Algorithms/Ellipsoid/Khachiyan.lean`, Apache-2.0) for `LPFeasibility.khachiyan`,
  `LPFeasibility.khachiyan_iff`, and `LPFeasibility.khachiyan_poly`.
* Samuel Schlesinger
  (`CslibFrontier/Computability/Complexity/Problems/LinearProgramming.lean`,
  `CslibFrontier/Algorithms/LinearAlgebra/BareissElimination.lean`,
  `CslibFrontier/Computability/PolyTime/LinearAlgebra/RationalElimination.lean`,
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/LinearProgramming.lean`,
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Cramer.lean`,
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Vertex.lean`, Apache-2.0) for
  `LinearInequality`, `LPFeasibility`, `Cslib.LinearAlgebra.ratSolve`,
  `Matrix.exists_dual_eq_of_bddAbove`, `Matrix.abs_cramer_le`, `Matrix.IsVertex`,
  `Matrix.exists_tight_add_smul`, and `Cslib.ForMathlib.Matrix.exists_basis_tightRows`.
* Christian Reitwiessner
  (`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Option.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Rat.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Rat.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Fold.lean`,
  Apache-2.0; `Rat.lean` and `Structure.lean` co-authored with Samuel Schlesinger), Erik Demaine
  (with Samuel Schlesinger,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`,
  Apache-2.0, for `growth_poly`), and OpenAI, Karn Seth, and Anton Kovsharov
  (`CslibFrontier/Foundations/Data/Matrix/RowTable.lean`, Apache-2.0).

## References

* [B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2008],
  Section 4.5, Proposition 4.16 and Theorem 4.18
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Sections 7.4 and 10.1
* [O. Regev, *Lattices in Computer Science, Lecture 5: Integer Programming*][Regev2004IP],
  Section 1, Remark 1 (p. 1, polynomial-time LP)
* [D. N. Dadush, *Integer Programming, Lattice Algorithms, and Deterministic Volume
  Estimation*][Dadush2012Thesis], Section 1.1.4 (p. 6) and Section 7.1 (pp. 221-223)
* [H. W. Lenstra Jr., *Integer Programming with a Fixed Number of Variables*][Lenstra1983]
-/

public section

namespace Cslib.Algorithms.IntegerProgramming

open Finset Matrix Cslib.Complexity Cslib.LinearAlgebra
open Mathlib.Tactic.Matrix (ofList ofList_apply)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Nat

/-! ### 1. Integer LP systems, encodings, and core predicates -/

/-- An integer system of linear inequalities `A *ᵥ x ≤ b` in `numVars` variables. Coefficients past
index `numVars - 1` in any row are ignored; missing coefficients default to `0`. -/
@[ext]
structure IntLPSystem where
  /-- Number of variables `d`. -/
  numVars : ℕ
  /-- List of linear inequalities `∑ j < d, a[j] * x[j] ≤ bound`. -/
  rows : List LinearInequality
  deriving DecidableEq

namespace IntLPSystem

/-- Binary encoding of `IntLPSystem`: unary `numVars` paired with framed rows. -/
enc_structure enc : IntLPSystem where
  numVars : encUnary,
  rows : (encList encLinearInequality)

/-- Exact bit-length decomposition of `IntLPSystem.enc S`. -/
@[scoped grind =]
theorem length_enc_eq (S : IntLPSystem) :
    (enc S).length = 2 * S.numVars + 1 + (LPFeasibility.encSystem S.rows).length := by
  rw [enc_apply, length_encProd, encUnary_apply, List.length_replicate]

/-- The variable count `S.numVars` is bounded by the encoded bit-length `(enc S).length`. -/
theorem numVars_le_length_enc (S : IntLPSystem) : S.numVars ≤ (enc S).length := by
  have h := length_enc_eq S
  omega

/-- The row count `S.rows.length` is bounded by the encoded bit-length `(enc S).length`. -/
theorem length_rows_le_length_enc (S : IntLPSystem) : S.rows.length ≤ (enc S).length := by
  have h1 : S.rows.length ≤ (LPFeasibility.encSystem S.rows).length :=
    length_le_length_encList encLinearInequality S.rows
  have h2 := length_enc_eq S
  omega

scoped grind_pattern numVars_le_length_enc => S.numVars
scoped grind_pattern length_rows_le_length_enc => S.rows.length

end IntLPSystem

/-- Binary encoding of an optional rational vector returned by vertex finders: `encSilentOption`
encodes `none` as the empty word and `some v` as `true` followed by framed `encList encRat v`. -/
abbrev encOptRatVec : Option (List ℚ) ↪ List Bool :=
  encSilentOption (encList encRat)

/-- Binary encoding of an LP optimization instance `(S, c)`: `encProd` pairs framed
`IntLPSystem.enc S` with `encList encIntBin c`. -/
abbrev encLPMaxInput : IntLPSystem × List ℤ ↪ List Bool :=
  encProd IntLPSystem.enc (encList encIntBin)

/-- Interpret an integer objective list as a rational vector in `Fin d → ℚ`. -/
@[expose] def objVec (d : ℕ) (c : List ℤ) : Fin d → ℚ :=
  fun j => (c.getD j.val 0 : ℚ)

/-- Projection equation for `objVec`. -/
@[simp, scoped grind =]
theorem objVec_apply (d : ℕ) (c : List ℤ) (j : Fin d) :
    objVec d c j = (c.getD j.val 0 : ℚ) := rfl

/-- `objVec` vanishes on the empty objective list. -/
@[simp, scoped grind =]
theorem objVec_nil (d : ℕ) : objVec d [] = 0 := by
  ext j
  simp [objVec]

namespace IntLPSystem

/-- Integer constraint matrix `A : Matrix (Fin S.rows.length) (Fin S.numVars) ℤ`. -/
def matrix (S : IntLPSystem) : Matrix (Fin S.rows.length) (Fin S.numVars) ℤ :=
  LPFeasibility.matrix S.rows S.numVars

/-- Explicit defining equation for `IntLPSystem.matrix`. -/
theorem matrix_eq (S : IntLPSystem) : S.matrix = LPFeasibility.matrix S.rows S.numVars := by
  simp [matrix]

/-- Entry lookup for `IntLPSystem.matrix`. -/
@[simp, scoped grind =]
theorem matrix_apply (S : IntLPSystem) (i : Fin S.rows.length) (j : Fin S.numVars) :
    S.matrix i j = S.rows[i.val].coeffs.getD j.val 0 := by
  simp [matrix, LPFeasibility.matrix]

/-- Integer right-hand side vector `b : Fin S.rows.length → ℤ`. -/
def rhs (S : IntLPSystem) : Fin S.rows.length → ℤ :=
  LPFeasibility.rhs S.rows

/-- Explicit defining equation for `IntLPSystem.rhs`. -/
theorem rhs_eq (S : IntLPSystem) : S.rhs = LPFeasibility.rhs S.rows := by
  simp [rhs]

/-- Entry lookup for `IntLPSystem.rhs`. -/
@[simp, scoped grind =]
theorem rhs_apply (S : IntLPSystem) (i : Fin S.rows.length) :
    S.rhs i = S.rows[i.val].bound := by
  simp [rhs, LPFeasibility.rhs]

/-- Rational constraint matrix obtained by casting `S.matrix` to `ℚ`. -/
def matrixQ (S : IntLPSystem) : Matrix (Fin S.rows.length) (Fin S.numVars) ℚ :=
  S.matrix.map (Int.cast : ℤ → ℚ)

/-- Explicit defining equation for `IntLPSystem.matrixQ`. -/
theorem matrixQ_eq (S : IntLPSystem) : S.matrixQ = S.matrix.map (Int.cast : ℤ → ℚ) := by
  simp [matrixQ]

/-- Entry lookup for `IntLPSystem.matrixQ`. -/
@[simp, scoped grind =]
theorem matrixQ_apply (S : IntLPSystem) (i : Fin S.rows.length) (j : Fin S.numVars) :
    S.matrixQ i j = (S.rows[i.val].coeffs.getD j.val 0 : ℚ) := by
  simp [matrixQ, matrix_apply]

/-- Rational right-hand side vector obtained by casting `S.rhs` to `ℚ`. -/
def rhsQ (S : IntLPSystem) : Fin S.rows.length → ℚ :=
  fun i => (S.rhs i : ℚ)

/-- Explicit defining equation for `IntLPSystem.rhsQ`. -/
theorem rhsQ_eq (S : IntLPSystem) : S.rhsQ = fun i => (S.rhs i : ℚ) := by
  unfold rhsQ
  rfl

/-- Entry lookup for `IntLPSystem.rhsQ`. -/
@[simp, scoped grind =]
theorem rhsQ_apply (S : IntLPSystem) (i : Fin S.rows.length) :
    S.rhsQ i = (S.rows[i.val].bound : ℚ) := by
  simp [rhsQ, rhs_apply]

/-- Rational feasibility of `x : Fin S.numVars → ℚ` for `S`, meaning `S.matrixQ *ᵥ x ≤ S.rhsQ`. -/
def Satisfies (S : IntLPSystem) (x : Fin S.numVars → ℚ) : Prop :=
  S.matrixQ *ᵥ x ≤ S.rhsQ

/-- Matrix-inequality characterization of `IntLPSystem.Satisfies`. -/
theorem satisfies_iff_mulVec_le (S : IntLPSystem) (x : Fin S.numVars → ℚ) :
    S.Satisfies x ↔ S.matrixQ *ᵥ x ≤ S.rhsQ := by
  simp [Satisfies]

/-- Row-by-row characterization of `IntLPSystem.Satisfies`. -/
theorem satisfies_iff (S : IntLPSystem) (x : Fin S.numVars → ℚ) :
    S.Satisfies x ↔
      ∀ i : Fin S.rows.length,
        ∑ j : Fin S.numVars, (S.rows[i.val].coeffs.getD j.val 0 : ℚ) * x j ≤
          (S.rows[i.val].bound : ℚ) := by
  simp only [Satisfies, Pi.le_def, mulVec, dotProduct, matrixQ_apply, rhsQ_apply]

/-- Every feasible rational point of `S` lies in the `ℓ∞` box `[-D, D]^d`. -/
def HasBoxBound (S : IntLPSystem) (D : ℚ) : Prop :=
  ∀ x : Fin S.numVars → ℚ, S.Satisfies x → ∀ j : Fin S.numVars, |x j| ≤ D

/-- Defining equivalence for `IntLPSystem.HasBoxBound`. -/
theorem hasBoxBound_iff (S : IntLPSystem) (D : ℚ) :
    S.HasBoxBound D ↔
      ∀ x : Fin S.numVars → ℚ, S.Satisfies x → ∀ j : Fin S.numVars, |x j| ≤ D := by
  simp [HasBoxBound]

/-- Uniform entry magnitude bound `M` on the first `S.numVars` coefficients and bounds of `S`. -/
def EntryBound (S : IntLPSystem) (M : ℕ) : Prop :=
  (∀ i : Fin S.rows.length, ∀ j : Fin S.numVars, |S.matrix i j| ≤ (M : ℤ)) ∧
    ∀ i : Fin S.rows.length, |S.rhs i| ≤ (M : ℤ)

/-- Defining equivalence for `IntLPSystem.EntryBound`. -/
theorem entryBound_iff (S : IntLPSystem) (M : ℕ) :
    S.EntryBound M ↔
      (∀ i : Fin S.rows.length, ∀ j : Fin S.numVars, |S.matrix i j| ≤ (M : ℤ)) ∧
        ∀ i : Fin S.rows.length, |S.rhs i| ≤ (M : ℤ) := by
  simp [EntryBound]

/-- `x` is a vertex (basic feasible point) of `S` if `x` is a vertex of the rational polyhedron
`S.matrixQ *ᵥ x ≤ S.rhsQ` (`Matrix.IsVertex S.matrixQ S.rhsQ x`). -/
def IsVertex (S : IntLPSystem) (x : Fin S.numVars → ℚ) : Prop :=
  Matrix.IsVertex S.matrixQ S.rhsQ x

/-- Defining equivalence relating `IntLPSystem.IsVertex` to `Matrix.IsVertex`. -/
theorem isVertex_iff_matrix (S : IntLPSystem) (x : Fin S.numVars → ℚ) :
    S.IsVertex x ↔ Matrix.IsVertex S.matrixQ S.rhsQ x :=
  Iff.rfl

/-- Defining equivalence for `IntLPSystem.IsVertex`. -/
theorem isVertex_iff (S : IntLPSystem) (x : Fin S.numVars → ℚ) :
    S.IsVertex x ↔
      S.Satisfies x ∧
        ∀ u : Fin S.numVars → ℚ,
          (∀ i : Fin S.rows.length, (S.matrixQ *ᵥ x) i = S.rhsQ i → (S.matrixQ *ᵥ u) i = 0) →
            u = 0 := by
  simp [IsVertex, Matrix.isVertex_iff, Satisfies]

/-- Every vertex of `S` satisfies `S`. -/
theorem IsVertex.satisfies {S : IntLPSystem} {x : Fin S.numVars → ℚ} (hx : S.IsVertex x) :
    S.Satisfies x := Matrix.IsVertex.mulVec_le hx

/-- A nonempty box-bounded LP system is line-free (`ker A = 0`). -/
theorem HasBoxBound.mulVec_eq_zero {S : IntLPSystem} {D : ℚ}
    (hB : S.HasBoxBound D) (hP : ∃ x, S.Satisfies x) (u : Fin S.numVars → ℚ)
    (hu : S.matrixQ *ᵥ u = 0) : u = 0 := by
  obtain ⟨x₀, hx₀⟩ := hP
  by_contra hu_ne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
  set t : ℚ := (max D 0 + |x₀ j₀| + 1) / |u j₀|
  have ht_pos : 0 < t := div_pos (by positivity) (abs_pos.mpr hj₀)
  have hsat : S.Satisfies (x₀ + t • u) := by
    change S.matrixQ *ᵥ (x₀ + t • u) ≤ S.rhsQ
    rwa [mulVec_add, mulVec_smul, hu, smul_zero, add_zero]
  have hbd := hB (x₀ + t • u) hsat j₀
  have htri := abs_add_le (x₀ j₀ + t * u j₀) (-x₀ j₀)
  simp only [add_neg_cancel_comm, abs_neg, abs_mul, abs_of_pos ht_pos, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at htri hbd
  linarith [div_mul_cancel₀ (max D 0 + |x₀ j₀| + 1) (abs_ne_zero.mpr hj₀), le_max_left D 0]

/-- Any linear objective is bounded above on a box-bounded LP system. -/
theorem HasBoxBound.bddAbove_dotProduct {S : IntLPSystem} {D : ℚ}
    (hB : S.HasBoxBound D) (c : Fin S.numVars → ℚ) :
    BddAbove ((c ⬝ᵥ ·) '' {x | S.Satisfies x}) := by
  refine ⟨∑ j : Fin S.numVars, |c j| * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun j _ => ?_
  calc c j * x j ≤ |c j * x j| := le_abs_self _
    _ = |c j| * |x j| := abs_mul _ _
    _ ≤ |c j| * max D 0 :=
      mul_le_mul_of_nonneg_left ((hB x hx j).trans (le_max_left D 0)) (abs_nonneg _)

/-! ### 2. Row-count-independent Cramer vertex bound -/

/-- **Row-count-independent Cramer vertex bound.** Every coordinate of a vertex `v` of `S`
satisfies `(v j).num.natAbs ≤ d! * M^d` and `(v j).den ≤ d! * M^d`, depending only on the
dimension `d = S.numVars` and entry bound `M` (not on the number of rows `S.rows.length`). -/
theorem IsVertex.cramer_bound {S : IntLPSystem} {M : ℕ} {v : Fin S.numVars → ℚ}
    (hv : S.IsVertex v) (hM : S.EntryBound M) (j : Fin S.numVars) :
    (v j).num.natAbs ≤ S.numVars.factorial * M ^ S.numVars ∧
      (v j).den ≤ S.numVars.factorial * M ^ S.numVars := by
  obtain ⟨σ, hσT, hσ_li⟩ := Cslib.ForMathlib.Matrix.exists_basis_tightRows hv
  let B : Matrix (Fin S.numVars) (Fin S.numVars) ℤ := S.matrix.submatrix σ id
  let bB : Fin S.numVars → ℤ := S.rhs ∘ σ
  have hB_map : B.map (Int.castRingHom ℚ) = fun a => S.matrixQ (σ a) := by
    ext a c
    simp [B, IntLPSystem.matrixQ_apply, IntLPSystem.matrix_apply]
  have hdetQ : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [hB_map]
    exact isUnit_iff_ne_zero.mp <| (Matrix.isUnit_iff_isUnit_det _).mp <|
      Matrix.linearIndependent_row_iff_isUnit.mp hσ_li
  have hdet : B.det ≠ 0 := fun h0 =>
    hdetQ (((Int.castRingHom ℚ).map_det B).symm.trans (by simp [h0]))
  have hBv : B.map (Int.castRingHom ℚ) *ᵥ v = fun a => (Int.castRingHom ℚ) (bB a) := by
    ext a
    rw [hB_map]
    simpa [bB, Matrix.mulVec, dotProduct, IntLPSystem.rhsQ_apply, IntLPSystem.rhs_apply]
      using Matrix.mem_tightRows.mp (hσT a)
  have hvj : v j = Rat.divInt (Matrix.cramer B bB j) B.det := by
    have hj := congrFun (Matrix.map_cramer_eq_det_smul (Int.castRingHom ℚ) hBv) j
    simp only [Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul] at hj
    rw [Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr hdet), mul_comm, ← hj]
  have hB_le : ∀ a c : Fin S.numVars, |B a c| ≤ (M : ℤ) := fun a c => hM.1 (σ a) c
  have hbB_le : ∀ a : Fin S.numVars, |bB a| ≤ (M : ℤ) := fun a => hM.2 (σ a)
  have hnum : (Matrix.cramer B bB j).natAbs ≤ S.numVars.factorial * M ^ S.numVars :=
    Int.ofNat_le.mp <| by
      simpa only [Fintype.card_fin, Int.natCast_natAbs] using Matrix.abs_cramer_le hB_le hbB_le j
  have hden : B.det.natAbs ≤ S.numVars.factorial * M ^ S.numVars :=
    Int.ofNat_le.mp <| by
      simpa [Fintype.card_fin, nsmul_eq_mul] using
        Matrix.det_le (abv := AbsoluteValue.abs) hB_le
  rw [hvj]
  exact ⟨(Rat.natAbs_num_divInt_le _ _ hdet).trans hnum,
    (Rat.den_divInt_le _ _ hdet).trans hden⟩

end IntLPSystem

/-! ### 3. Normalized rows and the primal-dual feasibility system `pdSystem` -/

/-- Rational dot product of a linear inequality row against `x : Fin d → ℚ`. -/
private def rowEval (d : ℕ) (r : LinearInequality) (x : Fin d → ℚ) : ℚ :=
  ∑ j : Fin d, (r.coeffs.getD j.val 0 : ℚ) * x j

/-- Negate a linear inequality `a · x ≤ b` to `-a · x ≤ -b` (i.e. `a · x ≥ b`). -/
private def negRow (r : LinearInequality) : LinearInequality :=
  ⟨r.coeffs.map Neg.neg, -r.bound⟩

@[local simp, local grind =]
private theorem negRow_coeffs (r : LinearInequality) :
    (negRow r).coeffs = r.coeffs.map Neg.neg := rfl

@[local simp, local grind =]
private theorem negRow_bound (r : LinearInequality) :
    (negRow r).bound = -r.bound := rfl

private theorem rowEval_negRow (d : ℕ) (r : LinearInequality) (x : Fin d → ℚ) :
    rowEval d (negRow r) x = -(rowEval d r x) := by
  simp only [rowEval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [negRow_coeffs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.coeffs[j.val]? <;> simp

private theorem rowEval_add_smul (d : ℕ) (r : LinearInequality) (x : Fin d → ℚ)
    (a : ℚ) (u : Fin d → ℚ) :
    rowEval d r (x + a • u) = rowEval d r x + a * rowEval d r u := by
  simp only [rowEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rowEval_sub (d : ℕ) (r : LinearInequality) (x y : Fin d → ℚ) :
    rowEval d r (x - y) = rowEval d r x - rowEval d r y := by
  simp only [rowEval, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem rowEval_neg (d : ℕ) (r : LinearInequality) (x : Fin d → ℚ) :
    rowEval d r (-x) = -(rowEval d r x) := by
  simp only [rowEval, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Truncate every row of `S` to at most `S.numVars` coefficients so `LPFeasibility.khachiyan`
reads only the `S.numVars` active variables. -/
private def normalizedRows (S : IntLPSystem) : List LinearInequality :=
  S.rows.map fun r => ⟨r.coeffs.take S.numVars, r.bound⟩

@[local simp, local grind =]
private theorem normalizedRows_length (S : IntLPSystem) :
    (normalizedRows S).length = S.rows.length := List.length_map _

private theorem normalizedRows_coeffs_length_le (S : IntLPSystem) {r : LinearInequality}
    (hr : r ∈ normalizedRows S) : r.coeffs.length ≤ S.numVars := by
  obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
  exact List.length_take_le _ _

private theorem normalizedRows_getD_eq (S : IntLPSystem) (i : Fin S.rows.length)
    (j : Fin S.numVars) :
    ((normalizedRows S)[i.val]'(by simp [i.isLt])).coeffs.getD j.val 0 = S.matrix i j := by
  simp only [normalizedRows, List.getElem_map, IntLPSystem.matrix_apply]
  by_cases hj : j.val < S.rows[i.val].coeffs.length
  · have hjt : j.val < (S.rows[i.val].coeffs.take S.numVars).length := by simp [hj, j.isLt]
    rw [List.getD_eq_getElem _ _ hjt, List.getElem_take, List.getD_eq_getElem _ _ hj]
  · have hjt : (S.rows[i.val].coeffs.take S.numVars).length ≤ j.val := by
      have := List.length_take_le' S.numVars S.rows[i.val].coeffs
      omega
    rw [List.getD_eq_default _ _ hjt, List.getD_eq_default _ _ (not_lt.mp hj)]

private theorem rowEval_normalizedRows (S : IntLPSystem) (i : Fin S.rows.length)
    (x : Fin S.numVars → ℚ) :
    rowEval S.numVars ((normalizedRows S)[i.val]'(by simp [i.isLt])) x = (S.matrixQ *ᵥ x) i := by
  simp only [rowEval, mulVec, dotProduct, IntLPSystem.matrixQ_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normalizedRows_getD_eq S i j, IntLPSystem.matrix_apply]

private theorem normalizedRows_bound_eq (S : IntLPSystem) (i : Fin S.rows.length) :
    (((normalizedRows S)[i.val]'(by simp [i.isLt])).bound : ℚ) = S.rhsQ i := by
  simp [normalizedRows, IntLPSystem.rhsQ_apply]

private theorem normalizedRows_eval_eq (S : IntLPSystem) (x : Fin S.numVars → ℚ) :
    (∀ r ∈ normalizedRows S, rowEval S.numVars r x ≤ (r.bound : ℚ)) ↔ S.Satisfies x := by
  rw [IntLPSystem.satisfies_iff_mulVec_le, Pi.le_def, List.forall_mem_iff_getElem]
  constructor
  · intro h i
    rw [← rowEval_normalizedRows S i x, ← normalizedRows_bound_eq S i]
    exact h i.val (by simp [i.isLt])
  · intro h i hi
    have hi' : i < S.rows.length := by simpa [normalizedRows] using hi
    have hsi := h ⟨i, hi'⟩
    rwa [← rowEval_normalizedRows S ⟨i, hi'⟩ x, ← normalizedRows_bound_eq S ⟨i, hi'⟩] at hsi

private theorem mem_LPFeasibility_iff_rowEval {C : List LinearInequality} {n : ℕ}
    (hn : ∀ r ∈ C, r.coeffs.length ≤ n) :
    C ∈ LPFeasibility ↔ ∃ x : Fin n → ℚ, ∀ r ∈ C, rowEval n r x ≤ (r.bound : ℚ) := by
  rw [LPFeasibility.mem_iff_exists_mulVec_le hn]
  refine exists_congr fun x => ?_
  simp only [Pi.le_def, mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
    LPFeasibility.rhs, List.forall_mem_iff_getElem, rowEval]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

private theorem normalizedRows_mem_LPFeasibility_iff (S : IntLPSystem) :
    normalizedRows S ∈ LPFeasibility ↔ ∃ x : Fin S.numVars → ℚ, S.Satisfies x := by
  rw [mem_LPFeasibility_iff_rowEval (fun r hr => normalizedRows_coeffs_length_le S hr)]
  exact exists_congr fun x => normalizedRows_eval_eq S x

private theorem rowEval_addCases_of_length_le {d m : ℕ} (r : LinearInequality)
    (hr : r.coeffs.length ≤ d) (x : Fin d → ℚ) (y : Fin m → ℚ) :
    rowEval (d + m) r (Fin.addCases x y) = rowEval d r x := by
  simp only [rowEval]
  rw [Fin.sum_univ_add]
  have hzero : ∑ i : Fin m,
      (r.coeffs.getD (Fin.natAdd d i).val 0 : ℚ) * Fin.addCases x y (Fin.natAdd d i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fin.val_natAdd, List.getD_eq_default _ _ (Nat.le_trans hr (Nat.le_add_right _ _)),
      Int.cast_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.addCases_left]

/-- Construct the primal-dual feasibility system over `d + m` variables `(x, y)` encoding
`A *ᵥ x ≤ b`, `0 ≤ y`, `y ᵥ* A = c`, and `y ⬝ᵥ b ≤ c ⬝ᵥ x`. -/
def pdSystem (S : IntLPSystem) (c : List ℤ) : List LinearInequality :=
  let d := S.numVars
  let R := normalizedRows S
  let m := R.length
  let dualNonneg := (List.range m).map fun i =>
    ⟨List.replicate (d + i) 0 ++ [-1], 0⟩
  let dualLe := (List.range d).map fun j =>
    ⟨List.replicate d 0 ++ R.map (fun r => r.coeffs.getD j 0), c.getD j 0⟩
  let dualGe := (List.range d).map fun j =>
    ⟨List.replicate d 0 ++ R.map (fun r => -(r.coeffs.getD j 0)), -(c.getD j 0)⟩
  let gapRow : LinearInequality :=
    ⟨((List.range d).map fun j => -(c.getD j 0)) ++ R.map LinearInequality.bound, 0⟩
  R ++ dualNonneg ++ dualLe ++ dualGe ++ [gapRow]

/-- Explicit list-construction equation for `pdSystem`. -/
theorem pdSystem_eq (S : IntLPSystem) (c : List ℤ) :
    pdSystem S c =
      let d := S.numVars
      let R := S.rows.map fun r => ⟨r.coeffs.take d, r.bound⟩
      let m := R.length
      let dualNonneg := (List.range m).map fun i =>
        ⟨List.replicate (d + i) 0 ++ [-1], 0⟩
      let dualLe := (List.range d).map fun j =>
        ⟨List.replicate d 0 ++ R.map (fun r => r.coeffs.getD j 0), c.getD j 0⟩
      let dualGe := (List.range d).map fun j =>
        ⟨List.replicate d 0 ++ R.map (fun r => -(r.coeffs.getD j 0)), -(c.getD j 0)⟩
      let gapRow : LinearInequality :=
        ⟨((List.range d).map fun j => -(c.getD j 0)) ++ R.map LinearInequality.bound, 0⟩
      R ++ dualNonneg ++ dualLe ++ dualGe ++ [gapRow] := by
  unfold pdSystem normalizedRows
  rfl

/-- Exact row count of `pdSystem S c`. -/
@[simp, scoped grind =]
theorem pdSystem_length (S : IntLPSystem) (c : List ℤ) :
    (pdSystem S c).length = 2 * S.rows.length + 2 * S.numVars + 1 := by
  simp only [pdSystem, normalizedRows, List.length_append, List.length_map, List.length_range,
    List.length_singleton]
  omega

private theorem pdSystem_coeffs_length_le (S : IntLPSystem) (c : List ℤ) {r : LinearInequality}
    (hr : r ∈ pdSystem S c) : r.coeffs.length ≤ S.numVars + S.rows.length := by
  simp only [pdSystem, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    normalizedRows_length] at hr
  rcases hr with ((((h1 | ⟨i, hi, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | rfl)
  · exact (normalizedRows_coeffs_length_le S h1).trans (Nat.le_add_right _ _)
  · simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  · simp [normalizedRows]
  · simp [normalizedRows]
  · simp [normalizedRows]

private theorem rowEval_append_addCases {d m : ℕ} (u v : List ℤ) (b : ℤ) (hu : u.length = d)
    (x : Fin d → ℚ) (y : Fin m → ℚ) :
    rowEval (d + m) ⟨u ++ v, b⟩ (Fin.addCases x y) =
      (∑ j : Fin d, (u.getD j.val 0 : ℚ) * x j) + ∑ i : Fin m, (v.getD i.val 0 : ℚ) * y i := by
  simp only [rowEval]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_castAdd, List.getD_append _ _ _ _ (by omega), Fin.addCases_left]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_natAdd, List.getD_append_right _ _ _ _ (by omega), hu, Nat.add_sub_cancel_left,
      Fin.addCases_right]

private theorem rowEval_zeroPrefix {d m : ℕ} (v : List ℤ) (b : ℤ)
    (x : Fin d → ℚ) (y : Fin m → ℚ) :
    rowEval (d + m) ⟨List.replicate d 0 ++ v, b⟩ (Fin.addCases x y) =
      ∑ i : Fin m, (v.getD i.val 0 : ℚ) * y i := by
  rw [rowEval_append_addCases _ _ _ (List.length_replicate ..),
    Finset.sum_eq_zero fun j _ => by simp, zero_add]

private theorem rowEval_dualNonneg {d m : ℕ} (x : Fin d → ℚ) (y : Fin m → ℚ) (i : Fin m) :
    rowEval (d + m) ⟨List.replicate (d + i.val) 0 ++ [-1], 0⟩ (Fin.addCases x y) = -(y i) := by
  rw [List.replicate_add, List.append_assoc, rowEval_zeroPrefix, Finset.sum_eq_single i]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · intro k _ hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : k.val ≠ i.val) with hlt | hgt
    · rw [List.getD_append _ _ _ _ (by simpa using hlt), List.getD_replicate _ hlt]
      simp
    · rw [List.getD_eq_default _ _ (by grind)]
      simp
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem rowEval_gapRow (S : IntLPSystem) (c : List ℤ)
    (x : Fin S.numVars → ℚ) (y : Fin S.rows.length → ℚ) :
    rowEval (S.numVars + S.rows.length)
      ⟨((List.range S.numVars).map fun j => -(c.getD j 0)) ++
        (normalizedRows S).map LinearInequality.bound, 0⟩ (Fin.addCases x y) =
      y ⬝ᵥ S.rhsQ - objVec S.numVars c ⬝ᵥ x := by
  rw [rowEval_append_addCases _ _ _ (by simp), add_comm, sub_eq_add_neg, ← neg_dotProduct,
    dotProduct, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [normalizedRows, i.isLt]), List.getElem_map,
      normalizedRows_bound_eq S i, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [List.getD_eq_getElem?_getD, objVec]

private theorem pdSystem_satisfies_iff (S : IntLPSystem) (c : List ℤ)
    (x : Fin S.numVars → ℚ) (y : Fin S.rows.length → ℚ) :
    (∀ r ∈ pdSystem S c, rowEval (S.numVars + S.rows.length) r (Fin.addCases x y) ≤ (r.bound : ℚ)) ↔
      S.Satisfies x ∧ 0 ≤ y ∧ y ᵥ* S.matrixQ = objVec S.numVars c ∧
        y ⬝ᵥ S.rhsQ ≤ objVec S.numVars c ⬝ᵥ x := by
  have hcol (j : Fin S.numVars) :
      ∑ i : Fin S.rows.length,
        ((((normalizedRows S).map fun r => r.coeffs.getD j.val 0).getD i.val 0 : ℤ) : ℚ) * y i =
        (y ᵥ* S.matrixQ) j := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [normalizedRows, i.isLt]), List.getElem_map,
      normalizedRows_getD_eq S i j, IntLPSystem.matrix_apply, IntLPSystem.matrixQ_apply, mul_comm]
  have hneg (j : Fin S.numVars) :
      ∑ i : Fin S.rows.length,
        ((((normalizedRows S).map fun r => -(r.coeffs.getD j.val 0)).getD i.val 0 : ℤ) : ℚ) * y i =
        -((y ᵥ* S.matrixQ) j) := by
    rw [← hcol j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [normalizedRows, i.isLt]),
      List.getD_eq_getElem _ _ (by simp [normalizedRows, i.isLt]),
      List.getElem_map, List.getElem_map, Int.cast_neg, neg_mul]
  simp only [pdSystem, List.forall_mem_append, List.forall_mem_map, List.mem_range,
    List.mem_singleton, forall_eq, normalizedRows_length]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨(normalizedRows_eval_eq S x).mp fun r hr => ?_, fun i => ?_, funext fun j => ?_,
      by rwa [rowEval_gapRow, Int.cast_zero, sub_nonpos] at h5⟩
    · simpa [rowEval_addCases_of_length_le r (normalizedRows_coeffs_length_le S hr)] using h1 r hr
    · simpa [rowEval_dualNonneg x y i] using h2 i.val i.isLt
    · have a := h3 j.val j.isLt
      have b := h4 j.val j.isLt
      rw [rowEval_zeroPrefix _ _ x y, hcol j] at a
      rw [rowEval_zeroPrefix _ _ x y, hneg j, Int.cast_neg] at b
      rw [objVec_apply]
      exact le_antisymm a (by linarith)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨⟨fun r hr => ?_, fun i hi => ?_⟩, fun j hj => ?_⟩, fun j hj => ?_⟩,
      by rwa [rowEval_gapRow, Int.cast_zero, sub_nonpos]⟩
    · rw [rowEval_addCases_of_length_le r (normalizedRows_coeffs_length_le S hr)]
      exact (normalizedRows_eval_eq S x).mpr h1 r hr
    · simpa [rowEval_dualNonneg x y ⟨i, hi⟩] using (h2 ⟨i, hi⟩ : (0 : ℚ) ≤ y ⟨i, hi⟩)
    · rw [rowEval_zeroPrefix _ _ x y, hcol ⟨j, hj⟩, congrFun h3 ⟨j, hj⟩]
      rfl
    · rw [rowEval_zeroPrefix _ _ x y, hneg ⟨j, hj⟩, congrFun h3 ⟨j, hj⟩, Int.cast_neg]
      simp [objVec]

/-- **Exact characterization of `pdSystem S c` feasibility:** `pdSystem S c ∈ LPFeasibility` iff
there exists a primal-dual pair `(x, y)` satisfying `A *ᵥ x ≤ b`, `0 ≤ y`, `y ᵥ* A = c`, and
`y ⬝ᵥ b ≤ c ⬝ᵥ x` (hence equal objective values by weak duality). -/
theorem pdSystem_mem_LPFeasibility_iff (S : IntLPSystem) (c : List ℤ) :
    pdSystem S c ∈ LPFeasibility ↔
      ∃ (x : Fin S.numVars → ℚ) (y : Fin S.rows.length → ℚ),
        S.Satisfies x ∧ 0 ≤ y ∧ y ᵥ* S.matrixQ = objVec S.numVars c ∧
          y ⬝ᵥ S.rhsQ ≤ objVec S.numVars c ⬝ᵥ x := by
  rw [mem_LPFeasibility_iff_rowEval (fun r hr => pdSystem_coeffs_length_le S c hr)]
  constructor
  · rintro ⟨z, hz⟩
    let x : Fin S.numVars → ℚ := fun j => z (Fin.castAdd S.rows.length j)
    let y : Fin S.rows.length → ℚ := fun i => z (Fin.natAdd S.numVars i)
    have hzeq : (fun k => Fin.addCases x y k) = z := by
      ext k
      refine Fin.addCases (fun j => ?_) (fun i => ?_) k <;> simp [x, y]
    refine ⟨x, y, (pdSystem_satisfies_iff S c x y).mp fun r hr => ?_⟩
    rw [hzeq]
    exact hz r hr
  · rintro ⟨x, y, hxy⟩
    refine ⟨Fin.addCases (motive := fun _ => ℚ) x y, ?_⟩
    exact (pdSystem_satisfies_iff S c x y).mpr hxy

/-! ### 4. Sequential row tightening and executable vertex finders -/

/-- One greedy tightening step: append `negRow r` if the augmented system remains feasible. -/
private def tightenStep (st : List LinearInequality × List LinearInequality)
    (r : LinearInequality) : List LinearInequality × List LinearInequality :=
  let cand := negRow r :: st.1
  if LPFeasibility.khachiyan cand then (cand, r :: st.2) else st

/-- Greedily tighten rows of `rows` against base feasibility system `base`. -/
private def tightenRows (base rows : List LinearInequality) : List LinearInequality :=
  (rows.foldl tightenStep (base, [])).2

/-- Convert tightened integer inequalities to a `d`-column `RatTable`. -/
private def rowsToRatTable (d : ℕ) (rows : List LinearInequality) : RatTable :=
  ⟨rows.length, d, rows.map fun r => (List.range d).map fun j => (r.coeffs.getD j 0 : ℚ)⟩

/-- Solve a tightened equality subsystem `A_E *ᵥ x = b_E` over `ℚ` using `ratSolve`. -/
private def solveTight (d : ℕ) (tight : List LinearInequality) : Option (List ℚ) :=
  (ratSolve ⟨rowsToRatTable d tight, tight.map fun r => (r.bound : ℚ)⟩).solution

/-- Executable exact rational feasible-vertex finder for `S : IntLPSystem`: decides feasibility via
`LPFeasibility.khachiyan`, greedily tightens primal rows, and solves the resulting equality system
via `ratSolve`. -/
def lpFeasibleVertex (S : IntLPSystem) : Option (List ℚ) :=
  let rows := normalizedRows S
  if LPFeasibility.khachiyan rows then
    solveTight S.numVars (tightenRows rows rows)
  else
    none

/-- Executable exact rational optimal-vertex finder maximizing `c ⬝ᵥ x` over `S : IntLPSystem`:
decides primal-dual feasibility via `LPFeasibility.khachiyan (pdSystem S c)`, greedily tightens
primal rows while maintaining optimality, and solves the tight subsystem via `ratSolve`. -/
def lpMaxVertex (S : IntLPSystem) (c : List ℤ) : Option (List ℚ) :=
  let base := pdSystem S c
  if LPFeasibility.khachiyan base then
    solveTight S.numVars (tightenRows base (normalizedRows S))
  else
    none

private theorem lpFeasibility_mono {C₁ C₂ : List LinearInequality}
    (hsub : ∀ r ∈ C₁, r ∈ C₂) (h₂ : C₂ ∈ LPFeasibility) : C₁ ∈ LPFeasibility := by
  obtain ⟨x, hx⟩ := h₂
  exact ⟨x, fun r hr => hx r (hsub r hr)⟩

/-- Loop invariant for `rows.foldl tightenStep (cur, tight)`. -/
private theorem foldl_tightenStep_spec {n : ℕ} (rows cur tight : List LinearInequality)
    (hfeas : cur ∈ LPFeasibility)
    (hcur_len : ∀ r ∈ cur, r.coeffs.length ≤ n)
    (hrows_len : ∀ r ∈ rows, r.coeffs.length ≤ n) :
    let res := rows.foldl tightenStep (cur, tight)
    res.1 ∈ LPFeasibility ∧
      (∀ r ∈ res.1, r.coeffs.length ≤ n) ∧
      (∀ r ∈ cur, r ∈ res.1) ∧
      (∀ r ∈ tight, r ∈ res.2) ∧
      (∀ r ∈ res.2, r ∈ tight ∨ r ∈ rows) ∧
      (∀ r ∈ res.1, r ∈ cur ∨ ∃ t ∈ rows, r = negRow t ∧ t ∈ res.2) ∧
      (∀ r ∈ res.2, r ∈ tight ∨ negRow r ∈ res.1) ∧
      (∀ r ∈ rows, r ∉ res.2 → negRow r :: res.1 ∉ LPFeasibility) := by
  induction rows generalizing cur tight with
  | nil =>
    exact ⟨hfeas, hcur_len, fun _ h => h, fun _ h => h, fun _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons r rs ih =>
    have hr_len : r.coeffs.length ≤ n := hrows_len r (List.mem_cons_self ..)
    have hrs_len : ∀ t ∈ rs, t.coeffs.length ≤ n :=
      fun t ht => hrows_len t (List.mem_cons_of_mem r ht)
    simp only [List.foldl_cons, tightenStep]
    split_ifs with hk
    · have hfeas' : negRow r :: cur ∈ LPFeasibility := (LPFeasibility.khachiyan_iff _).mp hk
      have hlen' : ∀ t ∈ negRow r :: cur, t.coeffs.length ≤ n := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · simpa using hr_len
        · exact hcur_len t ht'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        ih (negRow r :: cur) (r :: tight) hfeas' hlen' hrs_len
      refine ⟨h1, h2, fun t ht => h3 t (List.mem_cons_of_mem _ ht),
        fun t ht => h4 t (List.mem_cons_of_mem _ ht), fun t ht => ?_, fun t ht => ?_,
        fun t ht => ?_, fun t ht hnot => ?_⟩
      · rcases h5 t ht with ht' | ht'
        · exact (List.mem_cons.mp ht').elim (fun h => Or.inr (h ▸ List.mem_cons_self ..)) Or.inl
        · exact Or.inr (List.mem_cons_of_mem r ht')
      · rcases h6 t ht with ht' | ⟨u, hu, rfl, hu2⟩
        · exact (List.mem_cons.mp ht').elim
            (fun h => Or.inr ⟨r, List.mem_cons_self .., h, h4 r (List.mem_cons_self ..)⟩) Or.inl
        · exact Or.inr ⟨u, List.mem_cons_of_mem r hu, rfl, hu2⟩
      · rcases h7 t ht with ht' | hneg
        · exact (List.mem_cons.mp ht').elim
            (fun h => Or.inr (h ▸ h3 _ (List.mem_cons_self ..))) Or.inl
        · exact Or.inr hneg
      · exact (List.mem_cons.mp ht).elim
          (fun h => absurd (h ▸ h4 r (List.mem_cons_self ..)) hnot) (fun ht' => h8 t ht' hnot)
    · have hnotfeas : negRow r :: cur ∉ LPFeasibility :=
        fun h => hk ((LPFeasibility.khachiyan_iff _).mpr h)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih cur tight hfeas hcur_len hrs_len
      refine ⟨h1, h2, h3, h4, fun t ht => (h5 t ht).imp id (List.mem_cons_of_mem r),
        fun t ht => (h6 t ht).imp id fun ⟨u, hu, heq, hu2⟩ =>
          ⟨u, List.mem_cons_of_mem r hu, heq, hu2⟩,
        h7, fun t ht hnot => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · intro hcon
        exact hnotfeas (lpFeasibility_mono (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h3 u hu')) hcon)
      · exact h8 t ht' hnot

/-- Ray-shooting dichotomy at a feasible point `x₀` along direction `w`, wrapping
`Matrix.exists_tight_add_smul`. -/
private theorem exists_ray_step {S : IntLPSystem} {x₀ w : Fin S.numVars → ℚ}
    (hx₀ : S.Satisfies x₀) :
    (∀ t : ℚ, 0 ≤ t → S.Satisfies (x₀ + t • w)) ∨
      ∃ (t : ℚ) (i₁ : Fin S.rows.length), 0 < (S.matrixQ *ᵥ w) i₁ ∧
        S.Satisfies (x₀ + t • w) ∧ (S.matrixQ *ᵥ (x₀ + t • w)) i₁ = S.rhsQ i₁ := by
  by_cases hpos : ∃ i, 0 < (S.matrixQ *ᵥ w) i
  · obtain ⟨i, hi⟩ := hpos
    exact Or.inr (Matrix.exists_tight_add_smul hx₀ hi)
  · push Not at hpos
    refine Or.inl fun t ht i => ?_
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (hpos i), hx₀ i]

/-- First geometric step: if `x₀` maximizes `c ⬝ᵥ x` on `S`, every non-tight row is strictly slack
at `x₀`, and `u` vanishes on all tight rows, then `c ⬝ᵥ u = 0`. -/
private theorem dotProduct_eq_zero_of_tight_ker {S : IntLPSystem} {c x₀ u : Fin S.numVars → ℚ}
    {tight : List LinearInequality} (hx₀ : S.Satisfies x₀)
    (hopt : ∀ x, S.Satisfies x → c ⬝ᵥ x ≤ c ⬝ᵥ x₀)
    (hstrict : ∀ r ∈ normalizedRows S, r ∉ tight → rowEval S.numVars r x₀ < (r.bound : ℚ))
    (hu_tight : ∀ r ∈ tight, rowEval S.numVars r u = 0) :
    c ⬝ᵥ u = 0 := by
  have hle (w : Fin S.numVars → ℚ) (hw : ∀ r ∈ tight, rowEval S.numVars r w = 0) :
      c ⬝ᵥ w ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨ε, hε_pos, hsat⟩ : ∃ ε : ℚ, 0 < ε ∧ S.Satisfies (x₀ + ε • w) := by
      rcases exists_ray_step (w := w) hx₀ with hray | ⟨ε, i₁, hwi₁, hsat, hhit⟩
      · exact ⟨1, one_pos, hray 1 zero_le_one⟩
      · have hnot : (normalizedRows S)[i₁.val]'(by simp [i₁.isLt]) ∉ tight := fun hm => by
          linarith [hw _ hm, rowEval_normalizedRows S i₁ w]
        have hlt := hstrict _ (List.getElem_mem _) hnot
        rw [rowEval_normalizedRows S i₁ x₀, normalizedRows_bound_eq S i₁] at hlt
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hhit
        exact ⟨ε, pos_of_mul_pos_left (by linarith) hwi₁.le, hsat⟩
    have hopt' := hopt (x₀ + ε • w) hsat
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hopt'
    linarith [mul_pos hε_pos hpos]
  have h2 := hle (-u) fun r hr => by rw [rowEval_neg, hu_tight r hr, neg_zero]
  rw [dotProduct_neg] at h2
  linarith [hle u hu_tight]

/-- Unconditional ray-invariance step: if `x₀` maximizes `c ⬝ᵥ x` on `S`, every non-tight row is
strictly slack on the optimal face restricted to `tight`, and `u` vanishes on `tight`, then
`c ⬝ᵥ u = 0` and the entire ray `x₀ + t • u` (`t ≥ 0`) stays feasible in `S`. -/
private theorem ray_satisfies_of_tight_ker {S : IntLPSystem} {c x₀ u : Fin S.numVars → ℚ}
    {tight : List LinearInequality} (hx₀ : S.Satisfies x₀)
    (hopt : ∀ x, S.Satisfies x → c ⬝ᵥ x ≤ c ⬝ᵥ x₀)
    (htight_eq : ∀ r ∈ tight, rowEval S.numVars r x₀ = (r.bound : ℚ))
    (hstrict : ∀ r ∈ normalizedRows S, r ∉ tight → ∀ x, S.Satisfies x → c ⬝ᵥ x = c ⬝ᵥ x₀ →
      (∀ t ∈ tight, rowEval S.numVars t x = (t.bound : ℚ)) →
      rowEval S.numVars r x < (r.bound : ℚ))
    (hu : ∀ t ∈ tight, rowEval S.numVars t u = 0) :
    c ⬝ᵥ u = 0 ∧ ∀ t : ℚ, 0 ≤ t → S.Satisfies (x₀ + t • u) := by
  have hcu : c ⬝ᵥ u = 0 := dotProduct_eq_zero_of_tight_ker hx₀ hopt
    (fun r hr hnot => hstrict r hr hnot x₀ hx₀ rfl htight_eq) hu
  rcases exists_ray_step (w := u) hx₀ with hray | ⟨ε, i₁, hui₁, hx₁_sat, hhit⟩
  · exact ⟨hcu, hray⟩
  · exfalso
    have hnot₁ : (normalizedRows S)[i₁.val]'(by simp [i₁.isLt]) ∉ tight := fun hm => by
      linarith [hu _ hm, rowEval_normalizedRows S i₁ u]
    have hlt := hstrict _ (List.getElem_mem _) hnot₁ (x₀ + ε • u) hx₁_sat
      (by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcu, mul_zero, add_zero])
      (fun t ht => by rw [rowEval_add_smul, htight_eq t ht, hu t ht, mul_zero, add_zero])
    rw [rowEval_normalizedRows S i₁ (x₀ + ε • u), normalizedRows_bound_eq S i₁] at hlt
    linarith

/-- Second geometric step (unified for both `lpFeasibleVertex` and `lpMaxVertex`): on a line-free
system `S` (`ker A = 0`), once every primal row not in `tight` is strictly slack on the optimal
face restricted to `tight`, the tight rows have trivial kernel. -/
private theorem ker_eq_bot_of_tight_optimal {S : IntLPSystem}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    {c x₀ : Fin S.numVars → ℚ} {tight : List LinearInequality}
    (hx₀ : S.Satisfies x₀) (hopt : ∀ x, S.Satisfies x → c ⬝ᵥ x ≤ c ⬝ᵥ x₀)
    (htight_eq : ∀ r ∈ tight, rowEval S.numVars r x₀ = (r.bound : ℚ))
    (hstrict : ∀ r ∈ normalizedRows S, r ∉ tight → ∀ x, S.Satisfies x → c ⬝ᵥ x = c ⬝ᵥ x₀ →
      (∀ t ∈ tight, rowEval S.numVars t x = (t.bound : ℚ)) →
      rowEval S.numVars r x < (r.bound : ℚ)) :
    ∀ u : Fin S.numVars → ℚ, (∀ t ∈ tight, rowEval S.numVars t u = 0) → u = 0 := by
  have hmul_nonpos (w : Fin S.numVars → ℚ)
      (hray : ∀ t : ℚ, 0 ≤ t → S.Satisfies (x₀ + t • w)) (i : Fin S.rows.length) :
      (S.matrixQ *ᵥ w) i ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t : ℚ := (S.rhsQ i - (S.matrixQ *ᵥ x₀) i + 1) / (S.matrixQ *ᵥ w) i
    have hslack : 0 ≤ S.rhsQ i - (S.matrixQ *ᵥ x₀) i := sub_nonneg.mpr (hx₀ i)
    have ht_pos : 0 < t := div_pos (by linarith) hpos
    have hsat := hray t ht_pos.le i
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsat
    linarith [div_mul_cancel₀ (S.rhsQ i - (S.matrixQ *ᵥ x₀) i + 1) hpos.ne']
  intro u hu
  have hpos := (ray_satisfies_of_tight_ker hx₀ hopt htight_eq hstrict hu).2
  have hu_neg : ∀ t ∈ tight, rowEval S.numVars t (-u) = 0 := fun t ht => by
    rw [rowEval_neg, hu t ht, neg_zero]
  have hneg := (ray_satisfies_of_tight_ker hx₀ hopt htight_eq hstrict hu_neg).2
  refine hker u (funext fun i => by
    have hle := hmul_nonpos (-u) hneg i
    rw [mulVec_neg, Pi.neg_apply] at hle
    rw [Pi.zero_apply]
    exact le_antisymm (hmul_nonpos u hpos i) (by linarith))

private theorem rowsToRatTable_entry (d : ℕ) (rows : List LinearInequality)
    {i j : ℕ} (hi : i < rows.length) (hj : j < d) :
    (rowsToRatTable d rows).entry i j = (rows[i].coeffs.getD j 0 : ℚ) := by
  simp only [rowsToRatTable, Cslib.RowTable.entry, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.getElem?_range hj]

/-- Soundness and completeness of `solveTight d tight` in terms of `rowEval`. -/
private theorem solveTight_spec (d : ℕ) (tight : List LinearInequality) :
    (∀ v, solveTight d tight = some v →
      v.length = d ∧ ∀ r ∈ tight, rowEval d r (ofList d v) = (r.bound : ℚ)) ∧
    (solveTight d tight = none ↔
      ¬∃ x : Fin d → ℚ, ∀ r ∈ tight, rowEval d r x = (r.bound : ℚ)) := by
  let sys : LinearSystemInput :=
    ⟨rowsToRatTable d tight, tight.map fun r => (r.bound : ℚ)⟩
  have hspec := ratSolve_spec sys
  have hmul_iff : ∀ x : Fin d → ℚ,
      sys.matrix.toMatrix *ᵥ x = (fun i => sys.rhs.getD i.val 0) ↔
        ∀ r ∈ tight, rowEval d r x = (r.bound : ℚ) := fun x => by
    rw [funext_iff, List.forall_mem_iff_getElem]
    have hrow (i : Fin sys.matrix.numRows) :
        (sys.matrix.toMatrix *ᵥ x) i = rowEval d tight[i.val] x := by
      simp only [mulVec, dotProduct, rowEval]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Cslib.RowTable.toMatrix_apply, rowsToRatTable_entry d tight i.isLt j.isLt]
      rfl
    have hrhs (i : Fin sys.matrix.numRows) : sys.rhs.getD i.val 0 = (tight[i.val].bound : ℚ) := by
      simp only [sys, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]
      rfl
    exact ⟨fun h i hi => by
        have h' := h ⟨i, hi⟩
        rwa [hrow ⟨i, hi⟩, hrhs ⟨i, hi⟩] at h',
      fun h i => by
        rw [hrow i, hrhs i]
        exact h i.val i.isLt⟩
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨hvlen, hvmul⟩ := hspec.1 v hv
    have hveq : (fun j : Fin d => v.getD j.val 0) = ofList d v :=
      funext fun j => (ofList_apply d v j).symm
    exact ⟨hvlen, (hmul_iff (ofList d v)).mp (hveq ▸ hvmul)⟩
  · rw [show solveTight d tight = (ratSolve sys).solution from rfl, hspec.2]
    exact not_congr (exists_congr hmul_iff)

/-- If `x₀` solves the tightened system `tight` and `tight` has trivial kernel, then `solveTight`
returns `some v` representing `x₀` with `v.length = S.numVars`, and `S.IsVertex x₀`. -/
private theorem solveTight_eq_some_of_unique {S : IntLPSystem} {tight : List LinearInequality}
    {x₀ : Fin S.numVars → ℚ}
    (hx₀ : S.Satisfies x₀)
    (htight_sub : ∀ r ∈ tight, r ∈ normalizedRows S)
    (htight_eq : ∀ r ∈ tight, rowEval S.numVars r x₀ = (r.bound : ℚ))
    (hker : ∀ u : Fin S.numVars → ℚ, (∀ r ∈ tight, rowEval S.numVars r u = 0) → u = 0) :
    ∃ v : List ℚ, solveTight S.numVars tight = some v ∧ v.length = S.numVars ∧
      ofList S.numVars v = x₀ ∧ S.IsVertex x₀ := by
  have hspec := solveTight_spec S.numVars tight
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp fun hnone =>
    (hspec.2.mp hnone) ⟨x₀, htight_eq⟩
  obtain ⟨hvlen, hvmul⟩ := hspec.1 v hv
  have hveq : ofList S.numVars v = x₀ := sub_eq_zero.mp <| hker (ofList S.numVars v - x₀)
    fun r hr => by rw [rowEval_sub, hvmul r hr, htight_eq r hr, sub_self]
  have hvis : S.IsVertex x₀ := Matrix.isVertex_iff.mpr ⟨hx₀, fun u hu => hker u fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (htight_sub r hr)
    have hi' : i < S.rows.length := by simpa [normalizedRows] using hi
    have hact : (S.matrixQ *ᵥ x₀) ⟨i, hi'⟩ = S.rhsQ ⟨i, hi'⟩ := by
      rw [← rowEval_normalizedRows S ⟨i, hi'⟩ x₀, ← normalizedRows_bound_eq S ⟨i, hi'⟩]
      exact htight_eq _ hr
    rw [rowEval_normalizedRows S ⟨i, hi'⟩ u]
    exact hu ⟨i, hi'⟩ (Matrix.mem_tightRows.mpr hact)⟩
  exact ⟨v, hv, hvlen, hveq, hvis⟩

/-- Shared tightening-infeasibility helper for both `lpFeasibleVertex_spec` and `lpMaxVertex_spec`:
if row `r` was not tightened, then every point `x` that extends to a solution `z` of the base
system and satisfies all tightened rows as equalities must be strictly slack on `r`. -/
private theorem strict_of_not_tight {S : IntLPSystem} {n : ℕ} (hd : S.numVars ≤ n)
    {base : List LinearInequality} {r : LinearInequality} {x : Fin S.numVars → ℚ}
    {z : Fin n → ℚ} {res : List LinearInequality × List LinearInequality}
    (hr : r ∈ normalizedRows S) (hnot : r ∉ res.2) (hx : S.Satisfies x)
    (hcur_len : ∀ q ∈ res.1, q.coeffs.length ≤ n)
    (hcur_mem : ∀ q ∈ res.1, q ∈ base ∨ ∃ t ∈ normalizedRows S, q = negRow t ∧ t ∈ res.2)
    (hnot_tight : ∀ r' ∈ normalizedRows S, r' ∉ res.2 → negRow r' :: res.1 ∉ LPFeasibility)
    (hbase : ∀ q ∈ base, rowEval n q z ≤ (q.bound : ℚ))
    (hext : ∀ q : LinearInequality, q.coeffs.length ≤ S.numVars →
      rowEval n q z = rowEval S.numVars q x)
    (hxt : ∀ t ∈ res.2, rowEval S.numVars t x = (t.bound : ℚ)) :
    rowEval S.numVars r x < (r.bound : ℚ) := by
  have hle := (normalizedRows_eval_eq S x).mpr hx r hr
  by_contra hge
  push Not at hge
  have heq : rowEval S.numVars r x = (r.bound : ℚ) := le_antisymm hle hge
  have hlen_nr : (negRow r).coeffs.length ≤ S.numVars := by
    simpa using normalizedRows_coeffs_length_le S hr
  refine hnot_tight r hr hnot ((mem_LPFeasibility_iff_rowEval (n := n) fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hlen_nr.trans hd
    · exact hcur_len q hq').mpr ⟨z, fun q hq => ?_⟩)
  rcases List.mem_cons.mp hq with rfl | htail
  · rw [hext _ hlen_nr, rowEval_negRow, negRow_bound, Int.cast_neg, heq]
  · rcases hcur_mem q htail with hb | ⟨t, ht_mem, rfl, ht2⟩
    · exact hbase q hb
    · have hlen_nt : (negRow t).coeffs.length ≤ S.numVars := by
        simpa using normalizedRows_coeffs_length_le S ht_mem
      rw [hext _ hlen_nt, rowEval_negRow, negRow_bound, Int.cast_neg, hxt t ht2]

/-- Tightening witness for feasibility: given `normalizedRows S ∈ LPFeasibility`, there exists a
feasible point `x₀` satisfying all tightened rows as equalities while every untightened row stays
strictly slack on the tightened face. -/
private theorem tighten_feasible_spec {S : IntLPSystem}
    (hfeas : normalizedRows S ∈ LPFeasibility) :
    let tight := tightenRows (normalizedRows S) (normalizedRows S)
    ∃ x₀ : Fin S.numVars → ℚ,
      S.Satisfies x₀ ∧
      (∀ r ∈ tight, r ∈ normalizedRows S) ∧
      (∀ r ∈ tight, rowEval S.numVars r x₀ = (r.bound : ℚ)) ∧
      (∀ r ∈ normalizedRows S, r ∉ tight →
        ∀ x, S.Satisfies x → (∀ t ∈ tight, rowEval S.numVars t x = (t.bound : ℚ)) →
          rowEval S.numVars r x < (r.bound : ℚ)) := by
  have hinv := foldl_tightenStep_spec (n := S.numVars) (normalizedRows S) (normalizedRows S) []
    hfeas (fun r hr => normalizedRows_coeffs_length_le S hr)
    (fun r hr => normalizedRows_coeffs_length_le S hr)
  obtain ⟨hcur_feas, hcur_len, hsub_cur, -, htight_sub, hcur_mem, hneg_in, hnot_tight⟩ := hinv
  set res := (normalizedRows S).foldl tightenStep (normalizedRows S, [])
  obtain ⟨x₀, hx₀_row⟩ := (mem_LPFeasibility_iff_rowEval hcur_len).mp hcur_feas
  have hx₀_sat : S.Satisfies x₀ :=
    (normalizedRows_eval_eq S x₀).mp fun r hr => hx₀_row r (hsub_cur r hr)
  refine ⟨x₀, hx₀_sat, fun r hr => by simpa using htight_sub r hr, fun r hr => ?_,
    fun r hr hnot x hx hxt => strict_of_not_tight le_rfl hr hnot hx hcur_len hcur_mem hnot_tight
      ((normalizedRows_eval_eq S x).mpr hx) (fun _ _ => rfl) hxt⟩
  have hle := hx₀_row r (hsub_cur r (by simpa using htight_sub r hr))
  have hge := hx₀_row (negRow r) (by simpa using hneg_in r hr)
  rw [rowEval_negRow, negRow_bound, Int.cast_neg] at hge
  linarith

/-- Unconditional feasibility and objective preservation of `solveTight S.numVars tight = some v`
for any system (even containing lines). -/
private theorem solveTight_satisfies_of_tight_optimal {S : IntLPSystem}
    {c x₀ : Fin S.numVars → ℚ} {tight : List LinearInequality} {v : List ℚ}
    (hx₀ : S.Satisfies x₀) (hopt : ∀ x, S.Satisfies x → c ⬝ᵥ x ≤ c ⬝ᵥ x₀)
    (htight_eq : ∀ r ∈ tight, rowEval S.numVars r x₀ = (r.bound : ℚ))
    (hstrict : ∀ r ∈ normalizedRows S, r ∉ tight → ∀ x, S.Satisfies x → c ⬝ᵥ x = c ⬝ᵥ x₀ →
      (∀ t ∈ tight, rowEval S.numVars t x = (t.bound : ℚ)) →
      rowEval S.numVars r x < (r.bound : ℚ))
    (hv : solveTight S.numVars tight = some v) :
    v.length = S.numVars ∧ S.Satisfies (ofList S.numVars v) ∧
      c ⬝ᵥ ofList S.numVars v = c ⬝ᵥ x₀ := by
  obtain ⟨hv_len, hw_tight⟩ := (solveTight_spec S.numVars tight).1 v hv
  set w : Fin S.numVars → ℚ := ofList S.numVars v
  have hu_tight : ∀ t ∈ tight, rowEval S.numVars t (w - x₀) = 0 := fun t ht => by
    rw [rowEval_sub, hw_tight t ht, htight_eq t ht, sub_self]
  obtain ⟨hcu, hray⟩ := ray_satisfies_of_tight_ker hx₀ hopt htight_eq hstrict hu_tight
  have hw_sat : S.Satisfies w := by
    have h1 := hray 1 zero_le_one
    rwa [one_smul, add_sub_cancel] at h1
  have hcw : c ⬝ᵥ w = c ⬝ᵥ x₀ := by
    have hsub : c ⬝ᵥ w - c ⬝ᵥ x₀ = 0 := by rwa [← dotProduct_sub]
    linarith
  exact ⟨hv_len, hw_sat, hcw⟩

/-- On a nonempty line-free system `S` (`ker A = 0`), `lpFeasibleVertex S` returns `some v` where
`v` has length `S.numVars` and encodes a vertex of `S`. -/
theorem lpFeasibleVertex_spec {S : IntLPSystem}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    (hP : ∃ x, S.Satisfies x) :
    ∃ v : List ℚ, lpFeasibleVertex S = some v ∧ v.length = S.numVars ∧
      S.IsVertex (ofList S.numVars v) := by
  have hfeas : normalizedRows S ∈ LPFeasibility := (normalizedRows_mem_LPFeasibility_iff S).mpr hP
  have hkh : LPFeasibility.khachiyan (normalizedRows S) = true :=
    (LPFeasibility.khachiyan_iff _).mpr hfeas
  obtain ⟨x₀, hx₀_sat, htight_sub, htight_eq, hstrict⟩ := tighten_feasible_spec hfeas
  have hker' := ker_eq_bot_of_tight_optimal hker (c := 0) hx₀_sat (fun _ _ => by simp) htight_eq
    (fun r hr hnot x hx _ hxt => hstrict r hr hnot x hx hxt)
  obtain ⟨v, hv, hvlen, hveq, hvis⟩ :=
    solveTight_eq_some_of_unique hx₀_sat htight_sub htight_eq hker'
  refine ⟨v, ?_, hvlen, hveq.symm ▸ hvis⟩
  simpa only [lpFeasibleVertex, hkh, ↓reduceIte] using hv

/-- `lpFeasibleVertex S = none` iff `S` is infeasible. -/
theorem lpFeasibleVertex_eq_none_iff (S : IntLPSystem) :
    lpFeasibleVertex S = none ↔ ¬∃ x, S.Satisfies x := by
  constructor
  · intro hnone hP
    have hfeas : normalizedRows S ∈ LPFeasibility :=
      (normalizedRows_mem_LPFeasibility_iff S).mpr hP
    have hkh : LPFeasibility.khachiyan (normalizedRows S) = true :=
      (LPFeasibility.khachiyan_iff _).mpr hfeas
    simp only [lpFeasibleVertex, hkh, ↓reduceIte] at hnone
    obtain ⟨x₀, -, -, htight_eq, -⟩ := tighten_feasible_spec hfeas
    exact ((solveTight_spec S.numVars _).2.mp hnone) ⟨x₀, htight_eq⟩
  · intro hno
    have hkh : LPFeasibility.khachiyan (normalizedRows S) = false := by
      cases hq : LPFeasibility.khachiyan (normalizedRows S)
      · rfl
      · exact absurd ((normalizedRows_mem_LPFeasibility_iff S).mp
          ((LPFeasibility.khachiyan_iff _).mp hq)) hno
    simp [lpFeasibleVertex, hkh]

/-- Unconditional feasibility of `lpFeasibleVertex S = some v` (holds for every `S : IntLPSystem`,
even when `S` contains lines). -/
theorem lpFeasibleVertex_satisfies {S : IntLPSystem} {v : List ℚ}
    (hv : lpFeasibleVertex S = some v) :
    v.length = S.numVars ∧ S.Satisfies (ofList S.numVars v) := by
  have hkh : LPFeasibility.khachiyan (normalizedRows S) = true := by
    cases hq : LPFeasibility.khachiyan (normalizedRows S)
    · simp [lpFeasibleVertex, hq] at hv
    · rfl
  have hfeas : normalizedRows S ∈ LPFeasibility := (LPFeasibility.khachiyan_iff _).mp hkh
  simp only [lpFeasibleVertex, hkh, ↓reduceIte] at hv
  obtain ⟨x₀, hx₀_sat, -, htight_eq, hstrict⟩ := tighten_feasible_spec hfeas
  obtain ⟨hv_len, hw_sat, -⟩ := solveTight_satisfies_of_tight_optimal (c := 0) hx₀_sat
    (fun _ _ => by simp) htight_eq (fun r hr hnot x hx _ hxt => hstrict r hr hnot x hx hxt) hv
  exact ⟨hv_len, hw_sat⟩

/-- Unpacking `lpFeasibleVertex S = some v` on a line-free system yields a vertex of `S`. -/
theorem lpFeasibleVertex_of_eq_some {S : IntLPSystem} {v : List ℚ}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    (hv : lpFeasibleVertex S = some v) :
    v.length = S.numVars ∧ S.IsVertex (ofList S.numVars v) := by
  have hP : ∃ x, S.Satisfies x :=
    not_not.mp <| mt (lpFeasibleVertex_eq_none_iff S).mpr (by simp [hv])
  obtain ⟨v', hv', hlen, hvis⟩ := lpFeasibleVertex_spec hker hP
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  exact ⟨hlen, hvis⟩

/-- Every coordinate of the vertex returned by `lpFeasibleVertex S` on a line-free system satisfies
the row-count-independent Cramer bound `d! * M^d`. -/
theorem lpFeasibleVertex_cramer_bound {S : IntLPSystem} {M : ℕ} {v : List ℚ}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    (hM : S.EntryBound M) (hv : lpFeasibleVertex S = some v)
    (j : Fin S.numVars) :
    (v.getD j.val 0).num.natAbs ≤ S.numVars.factorial * M ^ S.numVars ∧
      (v.getD j.val 0).den ≤ S.numVars.factorial * M ^ S.numVars := by
  simpa only [ofList_apply] using (lpFeasibleVertex_of_eq_some hker hv).2.cramer_bound hM j

/-- Tightening witness for primal-dual maximization: given `pdSystem S c ∈ LPFeasibility`, there
exists an optimal feasible point `x₀` satisfying all tightened rows as equalities while every
untightened row stays strictly slack on the tightened optimal face. -/
private theorem tighten_pdSystem_spec {S : IntLPSystem} {c : List ℤ}
    (hpd_feas : pdSystem S c ∈ LPFeasibility) :
    let tight := tightenRows (pdSystem S c) (normalizedRows S)
    ∃ x₀ : Fin S.numVars → ℚ,
      S.Satisfies x₀ ∧
      (∀ x, S.Satisfies x → objVec S.numVars c ⬝ᵥ x ≤ objVec S.numVars c ⬝ᵥ x₀) ∧
      (∀ r ∈ tight, r ∈ normalizedRows S) ∧
      (∀ r ∈ tight, rowEval S.numVars r x₀ = (r.bound : ℚ)) ∧
      (∀ r ∈ normalizedRows S, r ∉ tight →
        ∀ x, S.Satisfies x → objVec S.numVars c ⬝ᵥ x = objVec S.numVars c ⬝ᵥ x₀ →
          (∀ t ∈ tight, rowEval S.numVars t x = (t.bound : ℚ)) →
          rowEval S.numVars r x < (r.bound : ℚ)) := by
  set n := S.numVars + S.rows.length
  have hinv := foldl_tightenStep_spec (n := n) (normalizedRows S) (pdSystem S c) [] hpd_feas
    (fun r hr => pdSystem_coeffs_length_le S c hr)
    (fun r hr => (normalizedRows_coeffs_length_le S hr).trans (Nat.le_add_right _ _))
  obtain ⟨hcur_feas, hcur_len, hsub_cur, -, htight_sub, hcur_mem, hneg_in, hnot_tight⟩ := hinv
  set res := (normalizedRows S).foldl tightenStep (pdSystem S c, [])
  obtain ⟨z₀, hz₀⟩ := (mem_LPFeasibility_iff_rowEval hcur_len).mp hcur_feas
  let x₀ : Fin S.numVars → ℚ := fun j => z₀ (Fin.castAdd S.rows.length j)
  let y₀ : Fin S.rows.length → ℚ := fun i => z₀ (Fin.natAdd S.numVars i)
  have hz₀_eq : Fin.addCases x₀ y₀ = z₀ := by
    ext k
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k <;> simp [x₀, y₀]
  have hz₀_row : ∀ r ∈ res.1, rowEval n r (Fin.addCases x₀ y₀) ≤ (r.bound : ℚ) :=
    fun r hr => hz₀_eq.symm ▸ hz₀ r hr
  obtain ⟨hx₀_sat, hy₀, hy₀A, hgap₀⟩ :=
    (pdSystem_satisfies_iff S c x₀ y₀).mp fun r hr => hz₀_row r (hsub_cur r hr)
  refine ⟨x₀, hx₀_sat,
    fun x hx => (Matrix.dotProduct_le_dotProduct_of_mulVec_le hx hy₀ hy₀A).trans hgap₀,
    fun r hr => by simpa using htight_sub r hr, fun r hr => ?_,
    fun r hr hnot x hx hcx hxt =>
      strict_of_not_tight (Nat.le_add_right _ _) hr hnot hx hcur_len hcur_mem hnot_tight
        ((pdSystem_satisfies_iff S c x y₀).mpr ⟨hx, hy₀, hy₀A, hcx.symm ▸ hgap₀⟩)
        (fun q hq => rowEval_addCases_of_length_le q hq x y₀) hxt⟩
  have hr_mem : r ∈ normalizedRows S := by simpa using htight_sub r hr
  have hle := (normalizedRows_eval_eq S x₀).mpr hx₀_sat r hr_mem
  have hge := hz₀_row (negRow r) (by simpa using hneg_in r hr)
  have hlen_nr : (negRow r).coeffs.length ≤ S.numVars := by
    simpa using normalizedRows_coeffs_length_le S hr_mem
  rw [rowEval_addCases_of_length_le (negRow r) hlen_nr, rowEval_negRow, negRow_bound,
    Int.cast_neg] at hge
  linarith

private theorem pdSystem_mem_of_bddAbove {S : IntLPSystem} {c : List ℤ}
    (hP : ∃ x, S.Satisfies x)
    (hBdd : BddAbove ((objVec S.numVars c ⬝ᵥ ·) '' {x | S.Satisfies x})) :
    pdSystem S c ∈ LPFeasibility := by
  obtain ⟨x, y, hx, hy, hyA, hval⟩ :=
    Matrix.exists_dual_eq_of_bddAbove S.matrixQ S.rhsQ (objVec S.numVars c) hP hBdd
  exact (pdSystem_mem_LPFeasibility_iff S c).mpr ⟨x, y, hx, hy, hyA, hval.le⟩

/-- On a nonempty line-free system `S` (`ker A = 0`) where `objVec S.numVars c ⬝ᵥ x` is bounded
above on `{x | S.Satisfies x}`, `lpMaxVertex S c` returns `some v` where `v` has length
`S.numVars`, encodes a vertex of `S`, and maximizes `objVec S.numVars c ⬝ᵥ x` over `S`. -/
theorem lpMaxVertex_spec {S : IntLPSystem}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    (hP : ∃ x, S.Satisfies x) (c : List ℤ)
    (hBdd : BddAbove ((objVec S.numVars c ⬝ᵥ ·) '' {x | S.Satisfies x})) :
    ∃ v : List ℚ, lpMaxVertex S c = some v ∧ v.length = S.numVars ∧
      S.IsVertex (ofList S.numVars v) ∧
      ∀ x, S.Satisfies x →
        objVec S.numVars c ⬝ᵥ x ≤ objVec S.numVars c ⬝ᵥ ofList S.numVars v := by
  have hpd_feas : pdSystem S c ∈ LPFeasibility := pdSystem_mem_of_bddAbove hP hBdd
  have hkh : LPFeasibility.khachiyan (pdSystem S c) = true :=
    (LPFeasibility.khachiyan_iff _).mpr hpd_feas
  obtain ⟨x₀, hx₀_sat, hopt₀, htight_sub, htight_eq, hstrict⟩ := tighten_pdSystem_spec hpd_feas
  have hker' := ker_eq_bot_of_tight_optimal hker hx₀_sat hopt₀ htight_eq hstrict
  obtain ⟨v, hv, hvlen, hveq, hvis⟩ :=
    solveTight_eq_some_of_unique hx₀_sat htight_sub htight_eq hker'
  refine ⟨v, ?_, hvlen, hveq.symm ▸ hvis, fun x hx => hveq.symm ▸ hopt₀ x hx⟩
  simpa only [lpMaxVertex, hkh, ↓reduceIte] using hv

/-- `lpMaxVertex S c = none` iff `S` is infeasible or `objVec S.numVars c ⬝ᵥ x` is unbounded above
on `{x | S.Satisfies x}`. -/
theorem lpMaxVertex_eq_none_iff (S : IntLPSystem) (c : List ℤ) :
    lpMaxVertex S c = none ↔
      ¬((∃ x, S.Satisfies x) ∧ BddAbove ((objVec S.numVars c ⬝ᵥ ·) '' {x | S.Satisfies x})) := by
  constructor
  · rintro hnone ⟨hP, hBdd⟩
    have hpd_feas : pdSystem S c ∈ LPFeasibility := pdSystem_mem_of_bddAbove hP hBdd
    have hkh : LPFeasibility.khachiyan (pdSystem S c) = true :=
      (LPFeasibility.khachiyan_iff _).mpr hpd_feas
    simp only [lpMaxVertex, hkh, ↓reduceIte] at hnone
    obtain ⟨x₀, -, -, -, htight_eq, -⟩ := tighten_pdSystem_spec hpd_feas
    exact ((solveTight_spec S.numVars _).2.mp hnone) ⟨x₀, htight_eq⟩
  · intro hnot
    have hkh : LPFeasibility.khachiyan (pdSystem S c) = false := by
      cases hq : LPFeasibility.khachiyan (pdSystem S c)
      · rfl
      · exfalso
        obtain ⟨x, y, hx, hy, hyA, -⟩ :=
          (pdSystem_mem_LPFeasibility_iff S c).mp ((LPFeasibility.khachiyan_iff _).mp hq)
        refine hnot ⟨⟨x, hx⟩, ⟨y ⬝ᵥ S.rhsQ, ?_⟩⟩
        rintro _ ⟨x', hx', rfl⟩
        exact Matrix.dotProduct_le_dotProduct_of_mulVec_le hx' hy hyA
    simp [lpMaxVertex, hkh]

/-- Unpacking `lpMaxVertex S c = some v` on a line-free system yields an optimal vertex of `S`. -/
theorem lpMaxVertex_of_eq_some {S : IntLPSystem} {c : List ℤ} {v : List ℚ}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    (hv : lpMaxVertex S c = some v) :
    v.length = S.numVars ∧ S.IsVertex (ofList S.numVars v) ∧
      ∀ x, S.Satisfies x →
        objVec S.numVars c ⬝ᵥ x ≤ objVec S.numVars c ⬝ᵥ ofList S.numVars v := by
  obtain ⟨hP, hBdd⟩ :=
    not_not.mp <| mt (lpMaxVertex_eq_none_iff S c).mpr (by simp [hv])
  obtain ⟨v', hv', hlen, hvis, hopt⟩ := lpMaxVertex_spec hker hP c hBdd
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  exact ⟨hlen, hvis, hopt⟩

/-- Unconditional feasibility and optimality of `lpMaxVertex S c = some v` (holds for every
`S : IntLPSystem`, even when `S` is unbounded or contains lines). -/
theorem lpMaxVertex_isGreatest {S : IntLPSystem} {c : List ℤ} {v : List ℚ}
    (hv : lpMaxVertex S c = some v) :
    v.length = S.numVars ∧ S.Satisfies (ofList S.numVars v) ∧
      IsGreatest ((objVec S.numVars c ⬝ᵥ ·) '' {x | S.Satisfies x})
        (objVec S.numVars c ⬝ᵥ ofList S.numVars v) := by
  have hkh : LPFeasibility.khachiyan (pdSystem S c) = true := by
    cases hq : LPFeasibility.khachiyan (pdSystem S c)
    · simp [lpMaxVertex, hq] at hv
    · rfl
  have hpd_feas : pdSystem S c ∈ LPFeasibility := (LPFeasibility.khachiyan_iff _).mp hkh
  simp only [lpMaxVertex, hkh, ↓reduceIte] at hv
  obtain ⟨x₀, hx₀_sat, hopt₀, -, htight_eq, hstrict⟩ := tighten_pdSystem_spec hpd_feas
  obtain ⟨hv_len, hw_sat, hcw⟩ :=
    solveTight_satisfies_of_tight_optimal hx₀_sat hopt₀ htight_eq hstrict hv
  exact ⟨hv_len, hw_sat, ⟨⟨ofList S.numVars v, hw_sat, rfl⟩,
    Set.forall_mem_image.mpr fun x hx => hcw.symm ▸ hopt₀ x hx⟩⟩

/-- Every coordinate of the optimal vertex returned by `lpMaxVertex S c` on a line-free system
satisfies the row-count-independent Cramer bound `d! * M^d`. -/
theorem lpMaxVertex_cramer_bound {S : IntLPSystem} {M : ℕ} {c : List ℤ} {v : List ℚ}
    (hker : ∀ u : Fin S.numVars → ℚ, S.matrixQ *ᵥ u = 0 → u = 0)
    (hM : S.EntryBound M) (hv : lpMaxVertex S c = some v)
    (j : Fin S.numVars) :
    (v.getD j.val 0).num.natAbs ≤ S.numVars.factorial * M ^ S.numVars ∧
      (v.getD j.val 0).den ≤ S.numVars.factorial * M ^ S.numVars := by
  simpa only [ofList_apply] using (lpMaxVertex_of_eq_some hker hv).2.1.cramer_bound hM j

/-! ### 5. Multi-tape Turing machine polynomial-time certificates -/

section PolyTime

open scoped IntLPSystem Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput
  Cslib.LinearAlgebra.LinearSolveResult

attribute [local irreducible] encRat encIntBin encNat encUnary encLinearInequality
  IntLPSystem.enc RatTable.enc LinearSystemInput.enc LinearSolveResult.enc

variable {α : Type} {encIn : α ↪ List Bool}

@[local fun_prop]
private theorem negRow_poly {r : α → LinearInequality}
    (hr : ComputableInPolyTime r encIn encLinearInequality) :
    ComputableInPolyTime (fun a => negRow (r a)) encIn encLinearInequality := by
  polytime [negRow]

@[local fun_prop]
private theorem normalizedRows_poly {S : α → IntLPSystem}
    (hS : ComputableInPolyTime S encIn IntLPSystem.enc) :
    ComputableInPolyTime (fun a => normalizedRows (S a)) encIn LPFeasibility.encSystem := by
  polytime [normalizedRows]

/-- Constructing the primal-dual feasibility system `pdSystem S c` is computable in polynomial
time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_pdSystem :
    ComputableInPolyTime (fun p : IntLPSystem × List ℤ => pdSystem p.1 p.2)
      encLPMaxInput LPFeasibility.encSystem := by
  polytime [pdSystem]

@[local fun_prop]
private theorem pdSystem_poly {S : α → IntLPSystem} {c : α → List ℤ}
    (hS : ComputableInPolyTime S encIn IntLPSystem.enc)
    (hc : ComputableInPolyTime c encIn (encList encIntBin)) :
    ComputableInPolyTime (fun a => pdSystem (S a) (c a)) encIn LPFeasibility.encSystem :=
  computableInPolyTime_pdSystem.comp (hS.prod hc)

@[local fun_prop]
private theorem khachiyan_poly' {C : α → List LinearInequality}
    (hC : ComputableInPolyTime C encIn LPFeasibility.encSystem) :
    ComputableInPolyTime (fun a => LPFeasibility.khachiyan (C a)) encIn encBool :=
  LPFeasibility.khachiyan_poly.comp hC

@[local fun_prop]
private theorem tightenStep_poly :
    ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        tightenStep p.1 p.2)
      (encProd (encProd LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      (encProd LPFeasibility.encSystem LPFeasibility.encSystem) := by
  polytime [tightenStep]

private theorem length_encList_map_neg (l : List ℤ) :
    (encList encIntBin (l.map Neg.neg)).length = (encList encIntBin l).length := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_delimit, length_encIntBin,
      Int.natAbs_neg, ih]

private theorem length_encLinearInequality_negRow (r : LinearInequality) :
    (encLinearInequality (negRow r)).length = (encLinearInequality r).length := by
  rw [encLinearInequality_apply, encLinearInequality_apply, length_encProd, length_encProd,
    negRow_coeffs, negRow_bound, length_encList_map_neg, length_encIntBin, length_encIntBin,
    Int.natAbs_neg]

private theorem tightenRows_base_poly :
    ComputableInPolyTime
      (fun p : List LinearInequality × List LinearInequality => tightenRows p.1 p.2)
      (encProd LPFeasibility.encSystem LPFeasibility.encSystem) LPFeasibility.encSystem := by
  refine (foldlWith_of_bounded_growth
    (par := fun _ => false) (list := fun p => p.2) (init := fun p => (p.1, []))
    (step := fun (_ : Bool) st r => tightenStep st r)
    (.const false) (by polytime) (by polytime)
    (tightenStep_poly.comp ((fst (encProd encBool _) encLinearInequality).snd'.prod (snd _ _)))
    (growth := fun p =>
      6 * (encProd LPFeasibility.encSystem LPFeasibility.encSystem p).length + 3)
    (by growth_poly) (fun p st r hr => ?_)).snd'
  have hr_le : (encLinearInequality r).length ≤
      (encProd LPFeasibility.encSystem LPFeasibility.encSystem p).length :=
    (length_le_encList_of_mem encLinearInequality hr).trans (length_le_encProd_right _ _ p)
  have hstep_le : (encProd LPFeasibility.encSystem LPFeasibility.encSystem
      (tightenStep st r)).length ≤
      (encProd LPFeasibility.encSystem LPFeasibility.encSystem st).length +
        6 * (encLinearInequality r).length + 3 := by
    simp only [tightenStep]
    split_ifs
    · simp only [length_encProd, LPFeasibility.encSystem, encList_cons, List.length_append,
        length_delimit, length_encLinearInequality_negRow]
      omega
    · omega
  omega

@[local fun_prop]
private theorem tightenRows_poly {base rows : α → List LinearInequality}
    (hbase : ComputableInPolyTime base encIn LPFeasibility.encSystem)
    (hrows : ComputableInPolyTime rows encIn LPFeasibility.encSystem) :
    ComputableInPolyTime (fun a => tightenRows (base a) (rows a)) encIn LPFeasibility.encSystem :=
  tightenRows_base_poly.comp (hbase.prod hrows)

@[local fun_prop]
private theorem rowsToRatTable_poly {d : α → ℕ} {rows : α → List LinearInequality}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn LPFeasibility.encSystem) :
    ComputableInPolyTime (fun a => rowsToRatTable (d a) (rows a)) encIn RatTable.enc := by
  polytime [rowsToRatTable]

@[local fun_prop]
private theorem solveTight_poly {d : α → ℕ} {rows : α → List LinearInequality}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn LPFeasibility.encSystem) :
    ComputableInPolyTime (fun a => solveTight (d a) (rows a)) encIn encOptRatVec := by
  polytime [solveTight]

/-- `lpFeasibleVertex` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_lpFeasibleVertex :
    ComputableInPolyTime lpFeasibleVertex IntLPSystem.enc encOptRatVec := by
  polytime [lpFeasibleVertex]

/-- `lpMaxVertex` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_lpMaxVertex :
    ComputableInPolyTime (fun p : IntLPSystem × List ℤ => lpMaxVertex p.1 p.2)
      encLPMaxInput encOptRatVec := by
  polytime [lpMaxVertex]

end PolyTime

/-! ### 6. Concrete boundary and rational-vertex witnesses -/

/-- The 1D interval system `x ≤ 3, -x ≤ 0` has `pdSystem` of length `2 * 2 + 2 * 1 + 1 = 7`. -/
private example :
    (pdSystem ⟨1, [⟨[1], 3⟩, ⟨[-1], 0⟩]⟩ [1]).length = 7 := by decide

/-- On the 0-variable feasible system `0 ≤ 2`, `lpFeasibleVertex` returns `some []`. -/
private example : lpFeasibleVertex ⟨0, [⟨[], 2⟩]⟩ = some [] := by
  have hker : ∀ u : Fin 0 → ℚ, (⟨0, [⟨[], 2⟩]⟩ : IntLPSystem).matrixQ *ᵥ u = 0 → u = 0 :=
    fun _ _ => Subsingleton.elim _ _
  have hP : ∃ x, (⟨0, [⟨[], 2⟩]⟩ : IntLPSystem).Satisfies x := by
    refine ⟨Fin.elim0, ?_⟩
    rw [IntLPSystem.satisfies_iff]
    intro i
    fin_cases i
    simp
  obtain ⟨v, hv, hlen, -⟩ := lpFeasibleVertex_spec hker hP
  cases v with
  | nil => exact hv
  | cons _ _ => simp at hlen

/-- On the 0-variable infeasible system `0 ≤ -1`, `lpMaxVertex` returns `none`. -/
private example : lpMaxVertex ⟨0, [⟨[], -1⟩]⟩ [] = none := by
  refine (lpMaxVertex_eq_none_iff _ _).mpr ?_
  rintro ⟨⟨x, hx⟩, -⟩
  have h0 := (IntLPSystem.satisfies_iff _ x).mp hx ⟨0, by simp⟩
  norm_num at h0

/-- On the unbounded line-free 1D ray `x ≤ 3` with objective `x`, `lpMaxVertex_spec` yields the
exact vertex `[3]` directly without box bounds. -/
private example : lpMaxVertex ⟨1, [⟨[1], 3⟩]⟩ [1] = some [3] := by
  let S : IntLPSystem := ⟨1, [⟨[1], 3⟩]⟩
  have hsat (x : Fin 1 → ℚ) : S.Satisfies x ↔ x 0 ≤ 3 := by
    simp [IntLPSystem.satisfies_iff, S]
  have hker : ∀ u : Fin 1 → ℚ, S.matrixQ *ᵥ u = 0 → u = 0 := fun u hu => by
    have h0 := congrFun hu 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, IntLPSystem.matrixQ_apply, S,
      Pi.zero_apply] at h0
    ext j
    fin_cases j
    simpa using h0
  have hBdd : BddAbove ((objVec 1 [1] ⬝ᵥ ·) '' {x | S.Satisfies x}) := ⟨3, by
    rintro _ ⟨x, hx, rfl⟩
    simpa [dotProduct, objVec] using (hsat x).mp hx⟩
  obtain ⟨v, hv, hlen, hvis, hopt⟩ := lpMaxVertex_spec hker ⟨![3], (hsat _).mpr le_rfl⟩ [1] hBdd
  rcases v with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [S] at hlen
  have hle : a ≤ 3 := by simpa [ofList_apply] using (hsat (ofList 1 [a])).mp hvis.satisfies
  have hge : 3 ≤ a := by
    simpa [dotProduct, objVec, ofList_apply] using hopt ![3] ((hsat _).mpr le_rfl)
  rw [hv, show a = 3 by linarith]

/-- On the line-containing 2D half-space `x₀ ≤ 3` (which has no vertices), `lpFeasibleVertex` and
`lpMaxVertex` both return unconditionally feasible outputs attaining the maximum `3`. -/
private example :
    let S : IntLPSystem := ⟨2, [⟨[1, 0], 3⟩]⟩
    (∃ v, lpFeasibleVertex S = some v ∧ v.length = 2 ∧ S.Satisfies (ofList 2 v)) ∧
      (∃ v, lpMaxVertex S [1, 0] = some v ∧ v.length = 2 ∧ S.Satisfies (ofList 2 v) ∧
        objVec 2 [1, 0] ⬝ᵥ ofList 2 v = 3) := by
  intro S
  have hsat (x : Fin 2 → ℚ) : S.Satisfies x ↔ x 0 ≤ 3 := by
    simp [IntLPSystem.satisfies_iff, Fin.sum_univ_two, S]
  have hP : ∃ x, S.Satisfies x := ⟨![3, 0], (hsat _).mpr le_rfl⟩
  have hneF : lpFeasibleVertex S ≠ none := by
    rwa [ne_eq, lpFeasibleVertex_eq_none_iff, not_not]
  obtain ⟨vf, hvf⟩ := Option.ne_none_iff_exists'.mp hneF
  obtain ⟨hvf_len, hvf_sat⟩ := lpFeasibleVertex_satisfies hvf
  have hneM : lpMaxVertex S [1, 0] ≠ none := by
    rw [ne_eq, lpMaxVertex_eq_none_iff, not_not]
    refine ⟨hP, ⟨3, ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa [dotProduct, objVec, S, Fin.sum_univ_two] using (hsat x).mp hx
  obtain ⟨vm, hvm⟩ := Option.ne_none_iff_exists'.mp hneM
  obtain ⟨hvm_len, hvm_sat, hg⟩ := lpMaxVertex_isGreatest hvm
  refine ⟨⟨vf, hvf, hvf_len, hvf_sat⟩, ⟨vm, hvm, hvm_len, hvm_sat, le_antisymm ?_ ?_⟩⟩
  · simpa [dotProduct, objVec, S, Fin.sum_univ_two] using (hsat (ofList 2 vm)).mp hvm_sat
  · have hge := hg.2 ⟨![3, 0], (hsat _).mpr le_rfl, rfl⟩
    simpa [dotProduct, objVec, S, Fin.sum_univ_two] using hge

/-- On the 2D polytope `0 ≤ x, 0 ≤ y, x + 2y ≤ 4, 2x + y ≤ 4` with objective `x + y`,
`lpMaxVertex` returns the exact non-integral rational vertex `[4 / 3, 4 / 3]` attaining maximum
`8 / 3`. -/
private example :
    let S : IntLPSystem :=
      ⟨2, [⟨[-1, 0], 0⟩, ⟨[0, -1], 0⟩, ⟨[1, 2], 4⟩, ⟨[2, 1], 4⟩]⟩
    lpMaxVertex S [1, 1] = some [4 / 3, 4 / 3] := by
  intro S
  have hsat_iff : ∀ x : Fin 2 → ℚ, S.Satisfies x ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 2 * x 1 ≤ 4 ∧ 2 * x 0 + x 1 ≤ 4 := by
    intro x
    rw [IntLPSystem.satisfies_iff]
    change (∀ i : Fin 4, _) ↔ _
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [S, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
      neg_mul, one_mul, zero_mul, add_zero, zero_add, Fin.forall_fin_zero, and_true]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩
  have hB : S.HasBoxBound 4 := (IntLPSystem.hasBoxBound_iff S 4).mpr fun x hx j => by
    obtain ⟨h0, h1, h2, h3⟩ := (hsat_iff x).mp hx
    fin_cases j
    · change |x 0| ≤ 4
      rw [abs_of_nonneg h0]
      linarith
    · change |x 1| ≤ 4
      rw [abs_of_nonneg h1]
      linarith
  have hP : ∃ x, S.Satisfies x := ⟨![0, 0], (hsat_iff _).mpr (by norm_num)⟩
  obtain ⟨v, hv, hlen, hvis, hopt⟩ :=
    lpMaxVertex_spec (hB.mulVec_eq_zero hP) hP [1, 1] (hB.bddAbove_dotProduct _)
  have hlen2 : v.length = 2 := hlen
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = [a, b] := by
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen2
    exact ⟨a, b, rfl⟩
  have hv_sat := (hsat_iff (ofList 2 [a, b])).mp hvis.satisfies
  have hopt_val := hopt ![4 / 3, 4 / 3] ((hsat_iff _).mpr (by norm_num))
  have hv_eval : objVec 2 [1, 1] ⬝ᵥ ofList 2 [a, b] = a + b := by
    simp [dotProduct, Fin.sum_univ_two, objVec, ofList_apply]
  have hc_eval : objVec 2 [1, 1] ⬝ᵥ ![4 / 3, 4 / 3] = 8 / 3 := by
    simp [dotProduct, Fin.sum_univ_two, objVec]
    norm_num
  have hle : (8 / 3 : ℚ) ≤ a + b := by
    change objVec 2 [1, 1] ⬝ᵥ ![4 / 3, 4 / 3] ≤ objVec 2 [1, 1] ⬝ᵥ ofList 2 [a, b] at hopt_val
    linarith
  change 0 ≤ a ∧ 0 ≤ b ∧ a + 2 * b ≤ 4 ∧ 2 * a + b ≤ 4 at hv_sat
  rw [hv, show a = 4 / 3 by linarith, show b = 4 / 3 by linarith]

end Cslib.Algorithms.IntegerProgramming
