/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCertificate
public import CslibFrontier.Foundations.Analysis.ODE.ClippedFeedbackConvergence
import CslibFrontier.Foundations.Analysis.Normed.Coercive
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# A certificate for linear systems with several clipping feedbacks

For a rational model `G : Cslib.LinearAlgebra.RatLTI n m m` without direct feedthrough and least
conductances `g` of the feedbacks, `Cslib.LinearAlgebra.ClippedFeedbackCert.check` decides, exactly
and in the kernel, the two conditions of
`CslibFrontier.Foundations.Analysis.ODE.ClippedFeedback` and
`CslibFrontier.Foundations.Analysis.ODE.ClippedFeedbackConvergence`:

* a storage `P ≻ 0` with `P B = Cᵀ diag μ` that decreases with conductances `γ ≤ g` in place of the
  feedbacks (`ClippedFeedbackCert.isStorage_of_check`);
* the multiplier inequality, with a symmetric matrix `Q` for the state and one filter per feedback
  (`ClippedFeedbackCert.exists_isMultiplier_of_check`).

Both inequalities are recomputed from the model as sums of products of linear forms
(`Cslib.LinearAlgebra.FormProduct`), and need an `LDLᵀ` witness each. Everything in the certificate
is untrusted. A rejected certificate says nothing about the system.
-/

public section

open Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib.ClippedFeedback (IsStorage IsMultiplier)

namespace Cslib.LinearAlgebra

/-- An untrusted certificate for a linear system with several clipping feedbacks. Every list has one
entry per feedback; missing entries are `0`. -/
structure ClippedFeedbackCert where
  /-- The rows of the storage matrix `P`, one per state. -/
  P : List (List ℚ)
  /-- The `LDLᵀ` witness of `P ≻ 0`. -/
  storage : LDLCert
  /-- The factors `μ` with `P B = Cᵀ diag μ`. -/
  mu : List ℚ
  /-- The conductances `γ` that are used in place of the feedbacks. -/
  gamma : List ℚ
  /-- The `LDLᵀ` witness of the decrease of the storage. -/
  decay : LDLCert
  /-- The rows of the matrix `Q` of the multiplier inequality, one per state, then one per
  filter. -/
  Q : List (List ℚ)
  /-- The small conductances `ε > 0`. -/
  eps : List ℚ
  /-- The rates `σ > 0` of the filters. -/
  sigma : List ℚ
  /-- The factors `l ≥ 0` of `w s`. -/
  sector : List ℚ
  /-- The factors `q ≥ 0` of `w s'`. -/
  popov : List ℚ
  /-- The factors `h ≥ 0` of the filters. -/
  filter : List ℚ
  /-- The `LDLᵀ` witness of the multiplier inequality. -/
  rate : LDLCert

namespace ClippedFeedbackCert


variable {n m : ℕ} (c : ClippedFeedbackCert) (G : RatLTI n m m) (g : List ℚ)

/-- The products whose sum is `xᵀ P (A - B diag γ C) x`, given `P B = Cᵀ diag μ`. -/
@[expose] def decayProducts : List FormProduct :=
  (List.ofFn fun i : Fin n =>
    ⟨List.ofFn fun j : Fin n => rowsEntry c.P i j, List.ofFn fun j : Fin n => rowsEntry G.A i j⟩) ++
  List.ofFn fun k : Fin m =>
    ⟨List.ofFn fun j : Fin n => -(c.mu.getD k 0 * c.gamma.getD k 0) * rowsEntry G.C k j,
      List.ofFn fun j : Fin n => rowsEntry G.C k j⟩

/-- The coefficients of a linear form of the state, the filters and the feedbacks. -/
@[expose] def tripleRow (a : Fin n → ℚ) (b d : Fin m → ℚ) : List ℚ :=
  List.ofFn a ++ List.ofFn b ++ List.ofFn d

/-- The unit vector `r e_k`. -/
@[expose] def unitRow (k : Fin m) (r : ℚ) (j : Fin m) : ℚ := if j = k then r else 0

/-- The products whose sum is the left-hand side of the multiplier inequality, in the variables
`(z, η, u)` of `Cslib.ForMathlib.ClippedFeedback.IsMultiplier`. -/
@[expose] def rateProducts : List FormProduct :=
  let CA := rowsMul m n n G.C G.A
  let CB := rowsMul m n m G.C G.B
  (List.ofFn fun i : Fin n => ⟨List.ofFn fun j : Fin (n + m) => rowsEntry c.Q i j,
      tripleRow (fun j : Fin n => rowsEntry G.A i j) 0 fun j : Fin m => rowsEntry G.B i j⟩) ++
  (List.ofFn fun k : Fin m => ⟨List.ofFn fun j : Fin (n + m) => rowsEntry c.Q (n + k) j,
      tripleRow (fun j : Fin n => -(c.sigma.getD k 0 * c.eps.getD k 0) * rowsEntry G.C k j)
        (unitRow k (-c.sigma.getD k 0)) (unitRow k (c.sigma.getD k 0))⟩) ++
  (List.ofFn fun k : Fin m =>
    ⟨tripleRow (fun j : Fin n => c.eps.getD k 0 * rowsEntry G.C k j) 0 (unitRow k (-1)),
      tripleRow (fun j : Fin n => c.popov.getD k 0 * rowsEntry CA k j +
        c.sector.getD k 0 * rowsEntry G.C k j) 0
        fun j : Fin m => c.popov.getD k 0 * rowsEntry CB k j⟩) ++
  List.ofFn fun k : Fin m =>
    ⟨List.ofFn fun j : Fin n => -c.filter.getD k 0 * rowsEntry G.C k j,
      tripleRow (fun j : Fin n => -c.eps.getD k 0 * rowsEntry G.C k j) (unitRow k (-1))
        (unitRow k 1)⟩

/-- Whether the signs of the factors are right, and `γ ≤ g`. -/
@[expose] def signsOk (m : ℕ) : Bool :=
  (List.finRange m).all fun k => decide (0 ≤ c.mu.getD k 0) &&
    decide (c.gamma.getD k 0 ≤ g.getD k 0) && decide (0 < c.eps.getD k 0) &&
    decide (0 < c.sigma.getD k 0) && decide (0 ≤ c.sector.getD k 0) &&
    decide (0 ≤ c.popov.getD k 0) && decide (0 ≤ c.filter.getD k 0)

/-- **The checker**: the model has no direct feedthrough, the factors have the right signs, `P` and
`Q` are symmetric, `P ≻ 0`, `P B = Cᵀ diag μ`, and the two recomputed forms are negative. -/
@[expose] def check : Bool :=
  G.check && c.signsOk g m && c.storage.checkPosDef n c.P &&
    (rowsMul n n m c.P G.B == List.ofFn fun i : Fin n => List.ofFn fun k : Fin m =>
      rowsEntry G.C k i * c.mu.getD k 0) &&
    ListMatrix.transpose (n + m) c.Q == c.Q &&
    FormProduct.checkNeg n (c.decayProducts G) c.decay [] &&
    FormProduct.checkNeg (n + m + m) (c.rateProducts G) c.rate []

/-! ### The values of the products -/

section Values

variable (z : Fin n → ℝ) (η u : Fin m → ℝ)

private theorem formEval_tripleRow (a : Fin n → ℚ) (b d : Fin m → ℚ) :
    formEval (tripleRow a b d) (Fin.append (Fin.append z η) u) =
      ∑ j, (a j : ℝ) * z j + ∑ j, (b j : ℝ) * η j + ∑ j, (d j : ℝ) * u j := by
  rw [formEval, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [tripleRow, List.getD_eq_getElem?_getD, List.getElem?_append, add_assoc]

private theorem formEval_smul {N : ℕ} (r : List ℚ) (a : ℝ) (ξ : Fin N → ℝ) :
    formEval r (a • ξ) = a * formEval r ξ := by
  simp only [formEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem formEval_ofFn_state (a : Fin n → ℚ) :
    formEval (List.ofFn a) (Fin.append (Fin.append z η) u) = ∑ j, (a j : ℝ) * z j := by
  rw [formEval, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [List.getD_eq_getElem?_getD, add_assoc]

private theorem sum_unitRow (k : Fin m) (r : ℚ) : ∑ j, (unitRow k r j : ℝ) * u j = r * u k := by
  simp [unitRow, apply_ite, ite_mul]

/-- The matrix `Q` for the states and the filters. -/
private noncomputable def multiplier (n m : ℕ) (Q : List (List ℚ)) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  ((ofLists (n + m) (n + m) Q).map ((↑) : ℚ → ℝ)).submatrix finSumFinEquiv finSumFinEquiv

private theorem sum_rowsEntry_multiplier (Q : List (List ℚ)) (i : Fin n ⊕ Fin m) :
    ∑ j : Fin (n + m), (rowsEntry Q (finSumFinEquiv i) j : ℝ) * Fin.append z η j =
      (multiplier n m Q *ᵥ Sum.elim z η) i := by
  rw [sum_rowsEntry]
  simp [multiplier, mulVec, dotProduct, Fin.sum_univ_add]

variable {c G} in
/-- The value of the form of `rateProducts`. -/
private theorem sum_rateProducts {w : Fin m → ℝ}
    (hw : ∀ k, w k = u k - (c.eps.getD k 0 : ℚ) * (G.toSystem.C *ᵥ z) k) :
    ((c.rateProducts G).map fun p => formEval p.left (Fin.append (Fin.append z η) u) *
        formEval p.right (Fin.append (Fin.append z η) u)).sum =
      multiplier n m c.Q *ᵥ Sum.elim z η ⬝ᵥ Sum.elim (G.toSystem.A *ᵥ z + G.toSystem.B *ᵥ u)
          (fun k : Fin m => (c.sigma.getD k 0 : ℚ) * (w k - η k)) -
        ∑ k : Fin m, ((c.popov.getD k 0 : ℚ) *
            (w k * (G.toSystem.C *ᵥ (G.toSystem.A *ᵥ z + G.toSystem.B *ᵥ u)) k) +
          (c.sector.getD k 0 : ℚ) * (w k * (G.toSystem.C *ᵥ z) k) +
          (c.filter.getD k 0 : ℚ) * ((G.toSystem.C *ᵥ z) k * (w k - η k))) := by
  have hQ₁ (i : Fin n) := sum_rowsEntry_multiplier z η c.Q (.inl i)
  have hQ₂ (k : Fin m) := sum_rowsEntry_multiplier z η c.Q (.inr k)
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd] at hQ₁ hQ₂
  simp only [rateProducts, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp, formEval_tripleRow, formEval_ofFn_append, formEval_ofFn_state, sum_unitRow,
    hQ₁, hQ₂, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [add_assoc (_ + _), add_assoc (∑ i : Fin n, _), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun k _ => ?_)
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
      sum_rowsEntry]
    rfl
  · simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Pi.zero_apply,
      Rat.cast_zero, zero_mul, neg_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, sum_rowsEntry_mul, Finset.sum_const_zero, add_zero]
    simp only [sum_rowsEntry, hw, RatLTI.toSystem, mulVec_add, Pi.add_apply]
    ring

end Values

/-! ### Soundness -/

variable {c G g}

private theorem signs (h : c.signsOk g m = true) (k : Fin m) :
    0 ≤ c.mu.getD k 0 ∧ c.gamma.getD k 0 ≤ g.getD k 0 ∧ 0 < c.eps.getD k 0 ∧
      0 < c.sigma.getD k 0 ∧ 0 ≤ c.sector.getD k 0 ∧ 0 ≤ c.popov.getD k 0 ∧
      0 ≤ c.filter.getD k 0 := by
  simp only [signsOk, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc] at h
  exact h k

/-- An accepted certificate gives a storage for the feedbacks. -/
theorem isStorage_of_check (h : c.check G g = true) :
    IsStorage G.toSystem.A G.toSystem.B G.toSystem.C (fun k => ((g.getD k 0 : ℚ) : ℝ))
      ((ofLists n n c.P).map (↑)) (fun k => ((c.mu.getD k 0 : ℚ) : ℝ))
      fun k => ((c.gamma.getD k 0 : ℚ) : ℝ) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hs⟩, hP⟩, hB⟩, -⟩, hd⟩, -⟩ := h
  have hS := signs hs
  have hPB : (ofLists n n c.P).map ((↑) : ℚ → ℝ) * G.toSystem.B =
      G.toSystem.Cᵀ * diagonal fun k : Fin m => ((c.mu.getD k 0 : ℚ) : ℝ) := by
    have := congrArg (fun M => (ofLists n m M).map ((↑) : ℚ → ℝ)) hB
    simp only [ofLists_rowsMul, Matrix.map_mul_ratCast] at this
    refine this.trans ?_
    ext i k
    simp [ofLists_apply, ofList_apply, rowsEntry, RatLTI.toSystem, mul_diagonal,
      List.getD_eq_getElem?_getD]
  refine ⟨c.storage.posDef_of_checkPosDef hP, hPB, fun k => Rat.cast_nonneg.2 (hS k).1,
    fun k => Rat.cast_le.2 (hS k).2.1, fun x hx => ?_⟩
  have h := FormProduct.sum_neg_of_checkNeg hd hx
  simp only [decayProducts, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp, formEval_ofFn, Rat.cast_mul, Rat.cast_neg, mul_assoc, neg_mul,
    Finset.sum_neg_distrib, ← Finset.mul_sum, sum_rowsEntry] at h
  have hγ (w : Fin m → ℝ) : x ⬝ᵥ (ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ (G.toSystem.B *ᵥ w) =
      ∑ k : Fin m, (c.mu.getD k 0 : ℚ) * ((G.toSystem.C *ᵥ x) k * w k) := by
    rw [mulVec_mulVec, hPB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hPs : ((ofLists n n c.P).map ((↑) : ℚ → ℝ))ᵀ = (ofLists n n c.P).map (↑) := by
    simpa using (c.storage.posDef_of_checkPosDef hP).isHermitian.eq
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, hγ,
    dotProduct_mulVec, ← mulVec_transpose, hPs, sub_eq_add_neg]
  refine lt_of_eq_of_lt (congrArg₂ (· + -·) rfl (Finset.sum_congr rfl fun k _ => ?_)) h
  rw [mulVec_diagonal]
  simp only [RatLTI.toSystem]
  ring

/-- An accepted certificate gives the multiplier inequality. -/
theorem exists_isMultiplier_of_check (h : c.check G g = true) :
    ∃ Q ε σ l q h δ, IsMultiplier G.toSystem.A G.toSystem.B G.toSystem.C Q ε σ l q h δ := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hs⟩, -⟩, -⟩, hsymm⟩, -⟩, hr⟩ := h
  have hS := signs hs
  obtain ⟨δ, hδ, hle⟩ := Cslib.ForMathlib.exists_pos_forall_mul_sq_norm_le
    (f := fun ξ : Fin (n + m + m) → ℝ => -((c.rateProducts G).map fun p =>
      formEval p.left ξ * formEval p.right ξ).sum)
    (Continuous.neg (continuous_list_sum _ fun p _ => by unfold formEval; fun_prop))
    (fun a ξ => by
      simp only [formEval_smul, mul_mul_mul_comm a, ← pow_two, List.sum_map_mul_left, mul_neg])
    fun ξ hξ => neg_pos.2 (FormProduct.sum_neg_of_checkNeg hr hξ)
  refine ⟨multiplier n m c.Q, fun k => ((c.eps.getD k 0 : ℚ) : ℝ),
    fun k => ((c.sigma.getD k 0 : ℚ) : ℝ), fun k => ((c.sector.getD k 0 : ℚ) : ℝ),
    fun k => ((c.popov.getD k 0 : ℚ) : ℝ), fun k => ((c.filter.getD k 0 : ℚ) : ℝ), δ, ?_,
    fun k => Rat.cast_pos.2 (hS k).2.2.1, fun k => Rat.cast_pos.2 (hS k).2.2.2.1,
    fun k => Rat.cast_nonneg.2 (hS k).2.2.2.2.1, fun k => Rat.cast_nonneg.2 (hS k).2.2.2.2.2.1,
    fun k => Rat.cast_nonneg.2 (hS k).2.2.2.2.2.2, hδ, ?_⟩
  · rw [IsSymm, multiplier, transpose_submatrix, ← transpose_map, ← ofLists_transpose, hsymm]
  · rintro z _ η u w rfl hw
    have h := hle (Fin.append (Fin.append z η) u)
    rw [sum_rateProducts z η u hw] at h
    have hz : ‖z‖ ≤ ‖Fin.append (Fin.append z η) u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using norm_le_pi_norm (Fin.append (Fin.append z η) u)
          (Fin.castAdd m (Fin.castAdd m i))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hδ.le
    linarith

end ClippedFeedbackCert

end Cslib.LinearAlgebra
