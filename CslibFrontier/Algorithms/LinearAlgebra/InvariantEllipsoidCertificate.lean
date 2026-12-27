/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCertificate
import CslibFrontier.Foundations.Analysis.ODE.InvariantSublevel
import CslibFrontier.Foundations.Analysis.ODE.PositiveReal

/-!
# Kernel-checked output bounds for a linear system with several bounded inputs

A linear system `x' = A x + B w` with `m` inputs, each of which stays in a **sector** of a signal:
input `k` lies between `lo k * σ k` and `hi k * σ k`, where `σ k` is an affine function of `x` and
`w`. This covers two kinds of input with one condition:

* a disturbance in a range: `σ k = 1`;
* a constant but unknown gain, such as the deviation of a component from its value: `w k = h σ k`
  with `lo k ≤ h ≤ hi k`. The gain may multiply an affine signal, so the point at which the system
  rests may depend on it.

The certificate `InvariantEllipsoidCert` proves that an affine output `f` of `x` and `w` stays
positive, **although the sectors are assumed only at the times at which `0 ≤ f`**
(`SectorLoop.IsAdmissible`). It gives an ellipsoid `xᵀ P x ≤ 1`, a rate `α > 0` and multipliers of
the sectors such that, for all `x` and `w`,

* `(P x) ⬝ (A x + B w) + α (xᵀ P x - 1) + Σ τ (w - lo σ) (hi σ - w) < 0`: the ellipsoid is
  invariant, and contains every rest state;
* `1 - xᵀ P x - κ f + Σ τ' (w - lo σ) (hi σ - w) < 0`: the output is positive on it.

Both are quadratic forms in `(x, w, 1)`, which the kernel recomputes from the system and checks with
one `LDLᵀ` factorization each (`FormProduct.checkNeg`). This is the S-procedure. No square root
occurs, since the bound on the output is one of these inequalities, and the ranges are not
combined into corners: the size grows linearly with the number of inputs.

## Main definitions

* `Cslib.LinearAlgebra.SectorLoop`, `Cslib.LinearAlgebra.SectorLoop.IsAdmissible`.
* `Cslib.LinearAlgebra.InvariantEllipsoidCert`, `Cslib.LinearAlgebra.InvariantEllipsoidCert.check`.

## Main results

* `Cslib.LinearAlgebra.InvariantEllipsoidCert.stays`: the invariance and the output bound.
* `Cslib.LinearAlgebra.InvariantEllipsoidCert.le_one_of_rest`: the ellipsoid contains every rest
  state.
* `Cslib.LinearAlgebra.InvariantEllipsoidCert.output_pos`: the output is positive on the ellipsoid.
* `Cslib.LinearAlgebra.InvariantEllipsoidCert.exists_input`,
  `Cslib.LinearAlgebra.InvariantEllipsoidCert.exists_rest`: for given gains, the inputs are an
  affine function of the state, and there is a rest state.
* `Cslib.LinearAlgebra.InvariantEllipsoidCert.isCompact_form_le_one`: the ellipsoid is compact.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- A linear system with `n` states `x` and `m` inputs `w`, each in a sector of a signal, and one
output. Every row lists the coefficients of an affine function of `x` and `w`: those of `x`, those
of `w`, and the constant. -/
structure SectorLoop (n m : ℕ) where
  /-- The rows of the derivative of the state. -/
  state : List (List ℚ)
  /-- The rows of the signals `σ`, one per input. -/
  signals : List (List ℚ)
  /-- The lower limits: input `k` is at least `lo k * σ k`, if `σ k ≥ 0`. -/
  lo : List ℚ
  /-- The upper limits: input `k` is at most `hi k * σ k`, if `σ k ≥ 0`. -/
  hi : List ℚ
  /-- The row of the output. -/
  output : List ℚ

namespace SectorLoop

variable {n m : ℕ} (G : SectorLoop n m)

/-- The value of the affine function with coefficients `r` at the state `x` and the inputs `w`. -/
@[expose] noncomputable def affine (r : List ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) : ℝ :=
  formEval r (Fin.append (Fin.append x w) fun _ : Fin 1 => 1)

/-- The row of the affine function with the coefficients `a j` of the states, `b k` of the inputs
and the constant `e`. -/
@[expose] def affineRow (n m : ℕ) (a b : ℕ → ℚ) (e : ℚ) : List ℚ :=
  (List.ofFn fun j : Fin n => a j) ++ (List.ofFn fun k : Fin m => b k) ++ [e]

theorem affine_affineRow (a b : ℕ → ℚ) (e : ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    affine (affineRow n m a b e) x w =
      ∑ j : Fin n, (a j : ℝ) * x j + ∑ k : Fin m, (b k : ℝ) * w k + e := by
  rw [affine, formEval, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [affineRow, List.getD_eq_getElem?_getD, List.getElem?_append]

/-- Affine functions given by rows, as a continuous linear map and a constant. -/
theorem exists_affine_eq {o : ℕ} (r : Fin o → List ℚ) :
    ∃ (a : Fin o → ℝ) (K : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin o → ℝ)),
      ∀ x w, (fun i => affine (r i) x w) = a + K (x, w) := by
  refine ⟨fun i => affine (r i) (0 : Fin n → ℝ) (0 : Fin m → ℝ), ContinuousLinearMap.pi fun i =>
    (∑ j : Fin n, ((r i).getD j 0 : ℝ) • (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ _ _)) + ∑ k : Fin m, ((r i).getD (n + k) 0 : ℝ) •
        (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _), fun x w => ?_⟩
  funext i
  simp [affine, formEval, Fin.sum_univ_add, add_comm]

/-- **The inputs are in their sectors**: input `k` lies between `lo k * σ k` and `hi k * σ k`, for
the signal `σ k` at the state `x` and the inputs `w`. -/
@[expose] def IsAdmissible (x : Fin n → ℝ) (w : Fin m → ℝ) : Prop :=
  ∀ k : Fin m, 0 ≤ (w k - (G.lo.getD k 0 : ℚ) * affine (G.signals.getD k []) x w) *
    ((G.hi.getD k 0 : ℚ) * affine (G.signals.getD k []) x w - w k)

/-- An input that is a gain between the limits times its signal is in its sector. -/
theorem mul_sub_nonneg_of_gain {lo hi h σ w : ℝ} (hw : w = h * σ) (h₁ : lo ≤ h) (h₂ : h ≤ hi) :
    0 ≤ (w - lo * σ) * (hi * σ - w) := by
  rw [hw, ← sub_mul, ← sub_mul, mul_mul_mul_comm]
  exact mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)) (mul_self_nonneg σ)

/-- The row of `a ξ_i + b (r ξ)` in `N` variables `ξ`, for a row `r`. -/
@[expose] def combRow (N i : ℕ) (a b : ℚ) (r : List ℚ) : List ℚ :=
  List.ofFn fun j : Fin N => (if (j : ℕ) = i then a else 0) + b * r.getD j 0

/-- The products `τ (w - lo σ) (hi σ - w)` of the sectors. -/
@[expose] def sectorProducts (τ : List ℚ) : List FormProduct :=
  List.ofFn fun k : Fin m =>
    ⟨combRow (n + m + 1) (n + k) (τ.getD k 0) (-(τ.getD k 0 * G.lo.getD k 0)) (G.signals.getD k []),
      combRow (n + m + 1) (n + k) (-1) (G.hi.getD k 0) (G.signals.getD k [])⟩

/-- The products whose sum is `(P x) ⬝ (A x + B w) + α (xᵀ P x - 1) + Σ τ (w - lo σ) (hi σ - w)`. -/
@[expose] def decayProducts (P : List (List ℚ)) (α : ℚ) (τ : List ℚ) : List FormProduct :=
  ⟨combRow (n + m + 1) (n + m) (-α) 0 [], combRow (n + m + 1) (n + m) 1 0 []⟩ ::
    (List.ofFn fun i : Fin n => ⟨List.ofFn fun j : Fin n => rowsEntry P i j,
      combRow (n + m + 1) i α 1 (G.state.getD i [])⟩) ++ G.sectorProducts τ

/-- The products whose sum is `1 - κ f - xᵀ P x + Σ τ (w - lo σ) (hi σ - w)`. -/
@[expose] def outputProducts (P : List (List ℚ)) (κ : ℚ) (τ : List ℚ) : List FormProduct :=
  ⟨combRow (n + m + 1) (n + m) 1 (-κ) G.output, combRow (n + m + 1) (n + m) 1 0 []⟩ ::
    (List.ofFn fun i : Fin n => ⟨List.ofFn fun j : Fin n => rowsEntry P i j,
      combRow (n + m + 1) i (-1) 0 []⟩) ++ G.sectorProducts τ

/-- Whether the output is a function of the state alone. -/
@[expose] def isStateOutput : Bool :=
  (List.finRange m).all fun k => G.output.getD (n + k) 0 == 0

variable {G}

/-- Such an output does not depend on the inputs. -/
theorem affine_output_of_isStateOutput (h : G.isStateOutput = true) (x : Fin n → ℝ)
    (w : Fin m → ℝ) : affine G.output x w = affine G.output x (0 : Fin m → ℝ) := by
  simp only [isStateOutput, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  simp only [affine, formEval, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, h, Rat.cast_zero, zero_mul, Pi.zero_apply, mul_zero]

end SectorLoop

/-- **An untrusted certificate that the output of a `SectorLoop` stays positive.** -/
structure InvariantEllipsoidCert where
  /-- The rows of the matrix `P` of the ellipsoid. -/
  P : List (List ℚ)
  /-- The rate `α`. -/
  rate : ℚ
  /-- The multipliers of the sectors in the first inequality; missing entries are `0`. -/
  decayMult : List ℚ
  /-- The `LDLᵀ` witness of the first inequality. -/
  decay : LDLCert
  /-- The factor `κ` of the output. -/
  gain : ℚ
  /-- The multipliers of the sectors in the second inequality; missing entries are `0`. -/
  outputMult : List ℚ
  /-- The `LDLᵀ` witness of the second inequality. -/
  output : LDLCert

namespace InvariantEllipsoidCert

variable {n m : ℕ} (c : InvariantEllipsoidCert) (G : SectorLoop n m)

/-- **The checker**: `P` is symmetric, the rate is positive, the factors are nonnegative, and the
two quadratic forms, which are recomputed, are negative. -/
@[expose] def check : Bool :=
  ListMatrix.transpose n c.P == c.P && decide (0 < c.rate) && decide (0 ≤ c.gain) &&
    c.decayMult.all (0 ≤ ·) && c.outputMult.all (0 ≤ ·) &&
    FormProduct.checkNeg (n + m + 1) (G.decayProducts c.P c.rate c.decayMult) c.decay [] &&
    FormProduct.checkNeg (n + m + 1) (G.outputProducts c.P c.gain c.outputMult) c.output []

/-- The quadratic form of the ellipsoid. -/
@[expose] noncomputable def form (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ ((ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ x)

/-! ### The values of the products -/

section Values

open SectorLoop (combRow)

private theorem formEval_combRow {N : ℕ} (i : Fin N) (a b : ℚ) (r : List ℚ) (ξ : Fin N → ℝ) :
    formEval (combRow N i a b r) ξ = a * ξ i + b * formEval r ξ := by
  have h (j : Fin N) : (((if (j : ℕ) = i then a else 0) + b * r.getD j 0 : ℚ) : ℝ) * ξ j =
      (if j = i then (a : ℝ) * ξ i else 0) + b * (((r.getD j 0 : ℚ) : ℝ) * ξ j) := by
    by_cases hj : j = i
    · subst hj
      push_cast
      simp only [↓reduceIte]
      ring
    · simp [hj, ← Fin.ext_iff, mul_assoc]
  rw [combRow, formEval_ofFn]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, formEval]

/-- The value of a row at `(x, w, e)`: that of the affine function for `e = 1`, and that of its
linear part for `e = 0`. -/
private noncomputable def evalAt (e : ℝ) (r : List ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) : ℝ :=
  formEval r (Fin.append (Fin.append x w) fun _ : Fin 1 => e)

variable (e : ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ)

private theorem evalAt_state (i : Fin n) (a b : ℚ) (r : List ℚ) :
    evalAt e (combRow (n + m + 1) i a b r) x w = a * x i + b * evalAt e r x w := by
  simpa [evalAt] using formEval_combRow (Fin.castAdd 1 (Fin.castAdd m i)) a b r
    (Fin.append (Fin.append x w) fun _ : Fin 1 => e)

private theorem evalAt_input (k : Fin m) (a b : ℚ) (r : List ℚ) :
    evalAt e (combRow (n + m + 1) (n + k) a b r) x w = a * w k + b * evalAt e r x w := by
  simpa [evalAt] using formEval_combRow (Fin.castAdd 1 (Fin.natAdd n k)) a b r
    (Fin.append (Fin.append x w) fun _ : Fin 1 => e)

private theorem evalAt_const (a b : ℚ) (r : List ℚ) :
    evalAt e (combRow (n + m + 1) (n + m) a b r) x w = a * e + b * evalAt e r x w := by
  simpa [evalAt] using formEval_combRow (Fin.natAdd (n + m) (0 : Fin 1)) a b r
    (Fin.append (Fin.append x w) fun _ : Fin 1 => e)

private theorem evalAt_P (P : List (List ℚ)) (i : Fin n) :
    evalAt e (List.ofFn fun j : Fin n => rowsEntry P i j) x w =
      ((ofLists n n P).map ((↑) : ℚ → ℝ) *ᵥ x) i := by
  rw [evalAt, formEval, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [List.getD_eq_getElem?_getD, rowsEntry, mulVec, dotProduct, ofLists_apply, ofList_apply]

/-- The products of the sectors add up to a nonnegative number, if each is nonnegative. -/
private theorem sum_sectorProducts_nonneg {τ : List ℚ} (h : τ.all (0 ≤ ·) = true)
    (hw : ∀ k : Fin m, 0 ≤ (w k - (G.lo.getD k 0 : ℚ) * evalAt e (G.signals.getD k []) x w) *
      ((G.hi.getD k 0 : ℚ) * evalAt e (G.signals.getD k []) x w - w k)) :
    0 ≤ ((G.sectorProducts τ).map fun p => evalAt e p.left x w * evalAt e p.right x w).sum := by
  simp only [SectorLoop.sectorProducts, List.map_ofFn, List.sum_ofFn, Function.comp, evalAt_input]
  refine Finset.sum_nonneg fun k _ => ?_
  have hτ : (0 : ℝ) ≤ (τ.getD k 0 : ℚ) := by
    rw [Rat.cast_nonneg, List.getD_eq_getElem?_getD]
    cases hk : τ[(k : ℕ)]? with
    | none => simp
    | some a => simpa using List.all_eq_true.1 h a (List.mem_of_getElem? hk)
  refine (mul_nonneg hτ (hw k)).trans_eq ?_
  push_cast
  ring

end Values

/-! ### Soundness -/

open SectorLoop (affine)

variable {c G} {x : Fin n → ℝ} {w : Fin m → ℝ}

/-- **The two inequalities**, at a nonzero point `(x, w, e)` in the sectors. -/
private theorem forms_lt (h : c.check G = true) {e : ℝ}
    (hne : Fin.append (Fin.append x w) (fun _ : Fin 1 => e) ≠ 0)
    (hw : ∀ k : Fin m, 0 ≤ (w k - (G.lo.getD k 0 : ℚ) * evalAt e (G.signals.getD k []) x w) *
      ((G.hi.getD k 0 : ℚ) * evalAt e (G.signals.getD k []) x w - w k)) :
    ((ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ x) ⬝ᵥ
        (fun i : Fin n => evalAt e (G.state.getD i []) x w) < c.rate * (e * e - c.form n x) ∧
      (e - c.gain * evalAt e G.output x w) * e < c.form n x := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hd⟩, ho⟩, hD⟩, hO⟩ := h
  have h₁ : ((G.decayProducts c.P c.rate c.decayMult).map fun p =>
    evalAt e p.left x w * evalAt e p.right x w).sum < 0 := FormProduct.sum_neg_of_checkNeg hD hne
  have h₂ : ((G.outputProducts c.P c.gain c.outputMult).map fun p =>
    evalAt e p.left x w * evalAt e p.right x w).sum < 0 := FormProduct.sum_neg_of_checkNeg hO hne
  have hs₁ := sum_sectorProducts_nonneg G e x w hd hw
  have hs₂ := sum_sectorProducts_nonneg G e x w ho hw
  simp only [SectorLoop.decayProducts, List.cons_append, List.map_cons, List.map_append,
    List.sum_cons, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp, evalAt_P,
    evalAt_state, evalAt_const, mul_add, Finset.sum_add_distrib, mul_left_comm _ (c.rate : ℝ),
    ← Finset.mul_sum] at h₁
  simp only [SectorLoop.outputProducts, List.cons_append, List.map_cons, List.map_append,
    List.sum_cons, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp, evalAt_P,
    evalAt_state, evalAt_const] at h₂
  simp only [form, dotProduct, mul_comm (x _)]
  push_cast at h₁ h₂
  simp only [zero_mul, add_zero, one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib]
    at h₁ h₂
  exact ⟨by linarith, by linarith⟩

private theorem append_one_ne_zero (x : Fin n → ℝ) (w : Fin m → ℝ) :
    Fin.append (Fin.append x w) (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => by
  simpa using congrFun h (Fin.natAdd (n + m) 0)

/-- **The output is positive on the ellipsoid**, for all inputs in their sectors. -/
theorem output_pos (h : c.check G = true) (hw : G.IsAdmissible x w) (hx : c.form n x ≤ 1) :
    0 < affine G.output x w := by
  have h₁ := (forms_lt h (append_one_ne_zero x w) hw).2
  rw [mul_one] at h₁
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, hκ⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact lt_of_mul_lt_mul_left (a := (c.gain : ℝ)) (by linarith! only [h₁, hx])
    (Rat.cast_nonneg.2 hκ)

/-- The first inequality, at inputs in their sectors. -/
private theorem dotProduct_state_lt (h : c.check G = true) (hw : G.IsAdmissible x w) :
    ((ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ x) ⬝ᵥ
        (fun i : Fin n => affine (G.state.getD i []) x w) < c.rate * (1 - c.form n x) := by
  have h₁ := (forms_lt h (append_one_ne_zero x w) hw).1
  rw [mul_one] at h₁
  exact h₁

/-- **The ellipsoid contains every rest state** with inputs in their sectors. -/
theorem le_one_of_rest (h : c.check G = true) (hw : G.IsAdmissible x w)
    (hx : ∀ i : Fin n, affine (G.state.getD i []) x w = 0) : c.form n x ≤ 1 := by
  have h₁ := dotProduct_state_lt h hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hα⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [funext hx, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, dotProduct_zero] at h₁
  linarith [lt_of_mul_lt_mul_left ((mul_zero _).trans_lt h₁)
    (Rat.cast_nonneg.2 hα.le)]

/-- **The ellipsoid is invariant and the output stays positive.** Let `x` solve the state equation
on `[a, b]` for some inputs `w`, along which the output is continuous. Let the inputs be in their
sectors **at the times at which the output is nonnegative**. If `x` starts in the ellipsoid, with a
nonnegative output, then it stays in the ellipsoid and the output is positive on `[a, b]`. -/
theorem stays (h : c.check G = true) {x : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x
      (fun i => affine (G.state.getD i []) (x t) (w t)) (Icc a b) t)
    (hc : ContinuousOn (fun t => affine G.output (x t) (w t)) (Icc a b))
    (hw : ∀ t ∈ Icc a b, 0 ≤ affine G.output (x t) (w t) → G.IsAdmissible (x t) (w t))
    (h₀ : c.form n (x a) ≤ 1) (hf₀ : 0 ≤ affine G.output (x a) (w a)) {t : ℝ}
    (ht : t ∈ Icc a b) : c.form n (x t) ≤ 1 ∧ 0 < affine G.output (x t) (w t) := by
  refine Cslib.ForMathlib.le_one_and_pos_of_mem_Icc (α := 2 * c.rate)
    (fun t ht => Matrix.hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt
      (hx t ht)) hc (fun t ht hf => ?_) (fun t ht hf hV => output_pos h (hw t ht hf) hV) h₀ hf₀ ht
  have h₁ := dotProduct_state_lt h (hw t ht hf)
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hPt : ((ofLists n n c.P).map ((↑) : ℚ → ℝ))ᵀ = (ofLists n n c.P).map (↑) := by
    rw [← transpose_map, ← ofLists_transpose, hP]
  rw [dotProduct_mulVec (x t), ← mulVec_transpose, hPt,
    dotProduct_comm (fun i : Fin n => affine (G.state.getD i []) (x t) (w t))]
  simp only [form] at h₁
  linarith

/-! ### The equations of the inputs, for given gains -/

/-- The linear part of the affine function of a row. -/
private noncomputable def linearPart (n m : ℕ) (r : List ℚ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ℝ where
  toFun y := evalAt 0 r y.1 y.2
  map_add' y z := by
    simp [evalAt, formEval, Fin.sum_univ_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp [evalAt, formEval, Fin.sum_univ_add, mul_add, Finset.mul_sum, mul_left_comm]

private theorem affine_eq (r : List ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    affine r x w = linearPart n m r (x, w) + affine r (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
  simp [linearPart, evalAt, affine, formEval, Fin.sum_univ_add]

private theorem affine_eq_add (x : Fin n → ℝ) (w : Fin m → ℝ) (r : List ℚ) :
    affine r x w = linearPart n m r (0, w) + affine r x (0 : Fin m → ℝ) := by
  simp [linearPart, evalAt, affine, formEval, Fin.sum_univ_add, add_left_comm, add_assoc]

/-- At inputs that are gains in their limits times the linear parts of the signals, only `(0, 0)`
has `xᵀ P x ≤ 0`. The limits may be in either order. -/
private theorem form_pos (h : c.check G = true) {g : Fin m → ℝ}
    (hg : ∀ k : Fin m, 0 ≤ (g k - (G.lo.getD k 0 : ℚ)) * ((G.hi.getD k 0 : ℚ) - g k))
    (hw : ∀ k : Fin m, w k = g k * linearPart n m (G.signals.getD k []) (x, w))
    (hne : (x, w) ≠ 0) : 0 < c.form n x ∧ ((ofLists n n c.P).map ((↑) : ℚ → ℝ) *ᵥ x) ⬝ᵥ
      (fun i : Fin n => linearPart n m (G.state.getD i []) (x, w)) < 0 := by
  have h₁ := forms_lt (x := x) (w := w) (e := 0) h (fun h₀ => hne (Prod.ext
    (funext fun i => by simpa using congrFun h₀ (Fin.castAdd 1 (Fin.castAdd m i)))
    (funext fun k => by simpa using congrFun h₀ (Fin.castAdd 1 (Fin.natAdd n k)))))
    fun k => (mul_nonneg (hg k) (mul_self_nonneg (linearPart n m (G.signals.getD k [])
      (x, w)))).trans_eq (by
        rw [hw k, show evalAt 0 (G.signals.getD k []) x w =
          linearPart n m (G.signals.getD k []) (x, w) from rfl]
        ring)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hα⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [mul_zero, mul_zero, zero_sub] at h₁
  exact ⟨h₁.2, h₁.1.trans (mul_neg_of_pos_of_neg (Rat.cast_pos.2 hα) (neg_lt_zero.2 h₁.2))⟩

/-- The linear part of `w k - g k * σ k` as a function of the inputs `w`. -/
private noncomputable def inputMap (G : SectorLoop n m) (g : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.id - LinearMap.pi fun k =>
    g k • (linearPart n m (G.signals.getD k [])).comp (LinearMap.inr ℝ _ _)

private theorem inputMap_injective (h : c.check G = true) {g : Fin m → ℝ}
    (hg : ∀ k : Fin m, 0 ≤ (g k - (G.lo.getD k 0 : ℚ)) * ((G.hi.getD k 0 : ℚ) - g k)) :
    Function.Injective (inputMap G g) := (injective_iff_map_eq_zero _).2 fun w hw => by
  by_contra hne
  have := (form_pos (x := 0) h hg (fun k => sub_eq_zero.1 (congrFun hw k)) (by simpa)).1
  simp [form] at this

/-- **The inputs are determined by the state.** For gains `g` in the limits of an accepted
certificate, the equations `w k = d k + g k * σ k` have exactly one solution `w` for all states `x`
and all `d`, and it is an affine function of them. -/
theorem exists_input (h : c.check G = true) {g : Fin m → ℝ}
    (hg : ∀ k : Fin m, (G.lo.getD k 0 : ℚ) ≤ g k ∧ g k ≤ (G.hi.getD k 0 : ℚ)) :
    ∃ (w₀ : Fin m → ℝ) (K : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ)), ∀ x d w,
      (∀ k : Fin m, w k = d k + g k * affine (G.signals.getD k []) x w) ↔ w = w₀ + K (x, d) := by
  let R : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.snd ℝ _ _ +
    LinearMap.pi fun k => g k • (linearPart n m (G.signals.getD k [])).comp
      ((LinearMap.inl ℝ _ _).comp (LinearMap.fst ℝ _ _))
  let E := LinearEquiv.ofInjectiveEndo (inputMap G g) (inputMap_injective h fun k =>
    mul_nonneg (sub_nonneg.2 (hg k).1) (sub_nonneg.2 (hg k).2))
  refine ⟨E.symm fun k => g k * affine (G.signals.getD k []) (0 : Fin n → ℝ) (0 : Fin m → ℝ),
    LinearMap.toContinuousLinearMap (E.symm.toLinearMap.comp R), fun x d w => ?_⟩
  have hsum : E.symm (fun k => g k * affine (G.signals.getD k []) (0 : Fin n → ℝ)
      (0 : Fin m → ℝ)) + E.symm (R (x, d)) = E.symm ((fun k => g k * affine (G.signals.getD k [])
        (0 : Fin n → ℝ) (0 : Fin m → ℝ)) + R (x, d)) := (map_add _ _ _).symm
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  refine Iff.trans ?_ (Eq.congr_right hsum).symm
  rw [LinearEquiv.eq_symm_apply, funext_iff]
  refine forall_congr' fun k => ?_
  rw [affine_eq_add, affine_eq _ x 0]
  change _ ↔ w k - g k * linearPart n m (G.signals.getD k []) (0, w) =
    g k * _ + (d k + g k * linearPart n m (G.signals.getD k []) (x, 0))
  constructor <;> intro h <;> linarith

/-- **There is a rest state** for all `d` and all gains in the limits of an accepted certificate. -/
theorem exists_rest (h : c.check G = true) {g : Fin m → ℝ}
    (hg : ∀ k : Fin m, (G.lo.getD k 0 : ℚ) ≤ g k ∧ g k ≤ (G.hi.getD k 0 : ℚ)) (d : Fin m → ℝ) :
    ∃ (x : Fin n → ℝ) (w : Fin m → ℝ),
      (∀ k : Fin m, w k = d k + g k * affine (G.signals.getD k []) x w) ∧
        ∀ i : Fin n, affine (G.state.getD i []) x w = 0 := by
  let Φ : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (LinearMap.pi fun i : Fin n => linearPart n m (G.state.getD i [])).prod
      (LinearMap.snd ℝ _ _ - LinearMap.pi fun k => g k • linearPart n m (G.signals.getD k []))
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun y hy => by
    by_contra hne
    have h₁ := (form_pos (x := y.1) (w := y.2) h
      (fun k => mul_nonneg (sub_nonneg.2 (hg k).1) (sub_nonneg.2 (hg k).2))
      (fun k => sub_eq_zero.1 (congrFun (congrArg Prod.snd hy) k)) hne).2
    rw [show (fun i : Fin n => linearPart n m (G.state.getD i []) (y.1, y.2)) = 0 from
      congrArg Prod.fst hy, dotProduct_zero] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hΦ
    (fun i => -affine (G.state.getD i []) (0 : Fin n → ℝ) (0 : Fin m → ℝ),
      fun k => d k + g k * affine (G.signals.getD k []) (0 : Fin n → ℝ) (0 : Fin m → ℝ))
  refine ⟨y.1, y.2, fun k => ?_, fun i => ?_⟩
  · have : y.2 k - g k * linearPart n m (G.signals.getD k []) y = d k + g k * _ :=
      congrFun (congrArg Prod.snd hy) k
    rw [affine_eq]
    linarith
  · have : linearPart n m (G.state.getD i []) y = -_ := congrFun (congrArg Prod.fst hy) i
    rw [affine_eq]
    linarith

/-- **The ellipsoid is compact.** -/
theorem isCompact_form_le_one (h : c.check G = true) :
    IsCompact {x : Fin n → ℝ | c.form n x ≤ 1} := by
  have hpos (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < c.form n x := by
    have hlo (k : Fin m) : 0 ≤ (((G.lo.getD k 0 : ℚ) : ℝ) - (G.lo.getD k 0 : ℚ)) *
        ((G.hi.getD k 0 : ℚ) - (G.lo.getD k 0 : ℚ)) := by rw [sub_self, zero_mul]
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 (inputMap_injective h hlo)
      fun k => (G.lo.getD k 0 : ℚ) * linearPart n m (G.signals.getD k []) (x, 0)
    refine (form_pos (w := w) h hlo (fun k => ?_) (by simp [hx])).1
    have hk : w k - (G.lo.getD k 0 : ℚ) * linearPart n m (G.signals.getD k []) (0, w) = _ :=
      congrFun hw k
    rw [← Prod.fst_add_snd (x, w), map_add, mul_add, ← hk]
    ring
  have hc : Continuous (c.form n) := by
    unfold form
    fun_prop
  -- the least value `δ` on the unit sphere bounds the norm on the ellipsoid
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ x : Fin n → ℝ, ‖x‖ = 1 → δ ≤ c.form n x := by
    rcases (Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, fun x hx => absurd (mem_sphere_zero_iff_norm.2 hx) (he ▸ notMem_empty x)⟩
    · obtain ⟨x, hx, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn he hc.continuousOn
      exact ⟨c.form n x, hpos x (ne_zero_of_mem_unit_sphere ⟨x, hx⟩),
        fun y hy => hmin (mem_sphere_zero_iff_norm.2 hy)⟩
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨1 + 1 / δ, fun x (hx : c.form n x ≤ 1) => ?_⟩)
  by_cases h₀ : x = 0
  · rw [h₀, norm_zero]
    positivity
  have hn := norm_pos_iff.2 h₀
  have h₁ := hle (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) h₀)
  have h₂ : c.form n (‖x‖⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * c.form n x := by
    simp only [form, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  rw [h₂, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h₁
  have h₃ : ‖x‖ ^ 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  nlinarith

/-! ### Outputs that are functions of the state -/

/-- Every state has inputs in their sectors: the lower limits times the signals. -/
private theorem exists_isAdmissible (h : c.check G = true) (x : Fin n → ℝ) :
    ∃ w, G.IsAdmissible x w := by
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 (inputMap_injective h
    (g := fun k => (G.lo.getD k 0 : ℚ)) fun k => by rw [sub_self, zero_mul])
    fun k => (G.lo.getD k 0 : ℚ) * affine (G.signals.getD k []) x (0 : Fin m → ℝ)
  refine ⟨w, fun k => ?_⟩
  have hk : w k - (G.lo.getD k 0 : ℚ) * linearPart n m (G.signals.getD k []) (0, w) = _ :=
    congrFun hw k
  rw [affine_eq_add x w, mul_add, ← hk, add_sub_cancel, sub_self, zero_mul]

/-- **`stays` without assumptions on the output**, if it is a function of the state alone: it is
then continuous, and positive at the start. -/
theorem stays_of_isStateOutput (h : c.check G = true) (hG : G.isStateOutput = true)
    {x : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x
      (fun i => affine (G.state.getD i []) (x t) (w t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, 0 ≤ affine G.output (x t) (w t) → G.IsAdmissible (x t) (w t))
    (h₀ : c.form n (x a) ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    c.form n (x t) ≤ 1 ∧ 0 < affine G.output (x t) (w t) := by
  have hcont : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  obtain ⟨e, K, hK⟩ := SectorLoop.exists_affine_eq (n := n) (m := m) fun _ : Fin 1 => G.output
  refine stays h hx ?_ hw h₀ ?_ ht
  · simp only [SectorLoop.affine_output_of_isStateOutput hG]
    refine ContinuousOn.congr (f := fun t => (e + K (x t, 0)) 0) ?_ fun t _ =>
      congrFun (hK (x t) 0) 0
    fun_prop
  · rw [SectorLoop.affine_output_of_isStateOutput hG]
    obtain ⟨w', hw'⟩ := exists_isAdmissible h (x a)
    exact (SectorLoop.affine_output_of_isStateOutput hG _ w' ▸ output_pos h hw' h₀).le

end InvariantEllipsoidCert

end Cslib.LinearAlgebra
