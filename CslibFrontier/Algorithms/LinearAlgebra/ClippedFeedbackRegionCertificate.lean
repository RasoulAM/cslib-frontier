/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCertificate
public import CslibFrontier.Foundations.Analysis.ODE.ClippedFeedbackRegion
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# A certificate for a region from which clamps to rails recover

For a rational model `G : Cslib.LinearAlgebra.RatLTI n m m`, least resistances `r` of the clamps and
distances `d` of their rest voltages from the rails, `Cslib.LinearAlgebra.ClipRegionCert.check`
validates, in exact rational arithmetic and in the kernel, inequalities that suffice for
`Cslib.ForMathlib.ClippedFeedback.IsRegionStorage`
(`ClipRegionCert.exists_isRegionStorage_of_check`): a storage `P ≻ 0`, one inequality for each
clamp that keeps the region between the rails as far as the matrix `H` asks for, and the decrease of
the storage. The inequalities are checked in strict form, off zero, so a storage for which one of
them holds with equality has no certificate.

All forms are recomputed from the model as sums of products of linear forms
(`Cslib.LinearAlgebra.FormProduct`) and need an `LDLᵀ` witness each. Everything in the certificate
is untrusted. A rejected certificate says nothing about the system.
-/

public section

open Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib.ClippedFeedback (IsRegionStorage)

namespace Cslib.LinearAlgebra

/-- An untrusted certificate for a region from which clamps to rails recover. Lists with one entry
per clamp read as `0` where entries are missing. -/
structure ClipRegionCert where
  /-- The rows of the matrix `P` of the storage, one per state. -/
  P : List (List ℚ)
  /-- The rows of the matrix `H`, one per clamp. -/
  H : List (List ℚ)
  /-- The factors `q ≥ 0` of the energies of the clamps. -/
  energy : List ℚ
  /-- The factors `t ≥ 0` of the sector conditions. -/
  sector : List ℚ
  /-- The `LDLᵀ` witness of `P ≻ 0`. -/
  storage : LDLCert
  /-- The `LDLᵀ` witnesses of the inequalities for the rails, one per clamp. -/
  rails : List LDLCert
  /-- The `LDLᵀ` witness of the decrease of the storage. -/
  rate : LDLCert

namespace ClipRegionCert

open FormProduct (pairRow formEval_pairRow)

variable {n m : ℕ} (c : ClipRegionCert) (G : RatLTI n m m) (r d : List ℚ)

/-- The products whose sum is `((C z) k + (H z) k) ^ 2 - d k ^ 2 * zᵀ P z`. -/
@[expose] def railProducts (k : Fin m) : List FormProduct :=
  let row := List.ofFn fun j : Fin n => rowsEntry G.C k j + rowsEntry c.H k j
  ⟨row, row⟩ :: List.ofFn fun i : Fin n =>
    ⟨List.ofFn fun j : Fin n => if j = i then -d.getD k 0 ^ 2 else 0,
      List.ofFn fun j : Fin n => rowsEntry c.P i j⟩

/-- The products whose sum is half the left-hand side of the decrease of the storage, in the
variables `(z, w)`. -/
@[expose] def rateProducts : List FormProduct :=
  let CA := rowsMul m n n G.C G.A
  let CB := rowsMul m n m G.C G.B
  (List.ofFn fun i : Fin n => ⟨List.ofFn fun j : Fin n => rowsEntry c.P i j,
      pairRow (fun j : Fin n => rowsEntry G.A i j) fun j : Fin m => rowsEntry G.B i j⟩) ++
  List.ofFn fun k : Fin m =>
    ⟨pairRow (n := n) 0 fun j : Fin m => if j = k then -1 else 0,
      pairRow
        (fun j : Fin n => c.energy.getD k 0 * rowsEntry CA k j -
          c.sector.getD k 0 * rowsEntry c.H k j)
        fun j : Fin m => c.energy.getD k 0 * rowsEntry CB k j +
          if j = k then c.sector.getD k 0 * r.getD k 0 else 0⟩

/-- **The checker**, a sufficient test: the model is well formed, factors and distances are not
negative, `P ≻ 0`, and the recomputed forms are negative off zero. -/
@[expose] def check : Bool :=
  G.check && c.storage.checkPosDef n c.P &&
    ((List.finRange m).all fun k => decide (0 ≤ c.energy.getD k 0) &&
      decide (0 ≤ c.sector.getD k 0) && decide (0 ≤ d.getD k 0) &&
      FormProduct.checkNeg n (c.railProducts G d k) (c.rails.getD k ⟨[], []⟩) []) &&
    FormProduct.checkNeg (n + m) (c.rateProducts G r) c.rate []

/-! ### Soundness -/

variable {c G r d}

/-- The value of the form of `railProducts`. -/
private theorem sum_railProducts (k : Fin m) (z : Fin n → ℝ) :
    ((c.railProducts G d k).map fun p => formEval p.left z * formEval p.right z).sum =
      ((G.toSystem.C *ᵥ z) k + ((ofLists m n c.H).map ((↑) : ℚ → ℝ) *ᵥ z) k) ^ 2 -
        ((d.getD k 0 : ℚ) : ℝ) ^ 2 * (z ⬝ᵥ (ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ z) := by
  simp only [railProducts, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
    Function.comp, formEval_ofFn, Rat.cast_add, add_mul, Finset.sum_add_distrib, sum_rowsEntry]
  have h (i : Fin n) : ∑ j, ((if j = i then -d.getD k 0 ^ 2 else 0 : ℚ) : ℝ) * z j =
      -((d.getD k 0 : ℚ) : ℝ) ^ 2 * z i := by
    simp [apply_ite, ite_mul]
  simp only [h, mul_assoc, ← Finset.mul_sum, dotProduct]
  simp only [RatLTI.toSystem]
  ring

/-- The value of the form of `rateProducts`. -/
private theorem sum_rateProducts (z : Fin n → ℝ) (w : Fin m → ℝ) :
    ((c.rateProducts G r).map fun p => formEval p.left (Fin.append z w) *
        formEval p.right (Fin.append z w)).sum =
      (ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ z ⬝ᵥ (G.toSystem.A *ᵥ z + G.toSystem.B *ᵥ w) -
        ∑ k : Fin m, ((c.energy.getD k 0 : ℚ) *
            (w k * (G.toSystem.C *ᵥ (G.toSystem.A *ᵥ z + G.toSystem.B *ᵥ w)) k) +
          (c.sector.getD k 0 : ℚ) * (w k * ((r.getD k 0 : ℚ) * w k -
            ((ofLists m n c.H).map ((↑) : ℚ → ℝ) *ᵥ z) k))) := by
  have hunit (k : Fin m) (a : ℚ) : ∑ j, ((if j = k then a else 0 : ℚ) : ℝ) * w j = a * w k := by
    simp [apply_ite, ite_mul]
  simp only [rateProducts, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp, formEval_pairRow, formEval_ofFn_append, dotProduct]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun k _ => ?_)
  · simp only [sum_rowsEntry]
    rfl
  · simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, add_mul, sub_mul, mul_assoc, hunit,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rowsEntry_mul,
      sum_rowsEntry, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Rat.cast_neg, Rat.cast_one, RatLTI.toSystem, mulVec_add, Pi.add_apply]
    ring

/-- **Soundness.** An accepted certificate gives a storage for a region. -/
theorem exists_isRegionStorage_of_check (h : c.check G r d = true) :
    ∃ δ, IsRegionStorage G.toSystem.A G.toSystem.B G.toSystem.C
      ((ofLists n n c.P).map ((↑) : ℚ → ℝ)) ((ofLists m n c.H).map ((↑) : ℚ → ℝ))
      (fun k => ((r.getD k 0 : ℚ) : ℝ)) (fun k => ((d.getD k 0 : ℚ) : ℝ))
      (fun k => ((c.energy.getD k 0 : ℚ) : ℝ)) (fun k => ((c.sector.getD k 0 : ℚ) : ℝ)) δ := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hP⟩, hk⟩, hr⟩ := h
  have hpos := c.storage.posDef_of_checkPosDef hP
  obtain ⟨δ, hδ, hle⟩ := FormProduct.exists_mul_sq_norm_le_of_checkNeg hr
  refine ⟨δ, hpos, fun k => Rat.cast_nonneg.2 (hk k).1.1.1, fun k => Rat.cast_nonneg.2
    (hk k).1.1.2, fun k => Rat.cast_nonneg.2 (hk k).1.2, hδ, fun z k => ?_, fun z w => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have := FormProduct.sum_neg_of_checkNeg (hk k).2 hz
      rw [sum_railProducts] at this
      linarith
  · have h := hle (Fin.append z w)
    rw [sum_rateProducts] at h
    have hz : ‖z‖ ≤ ‖Fin.append z w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa using norm_le_pi_norm (Fin.append z w) (Fin.castAdd m i)
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hδ.le
    have h₂ : 0 ≤ δ * ‖z‖ ^ 2 := by positivity
    rw [dotProduct_mulVec z, ← mulVec_transpose, show ((ofLists n n c.P).map ((↑) : ℚ → ℝ))ᵀ = _ by
      simpa using hpos.isHermitian.eq]
    linarith

end ClipRegionCert

end Cslib.LinearAlgebra
