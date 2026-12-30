/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation.TrapGen

import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.DepthInduction
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic -- shake: keep
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# BGG+14 Deterministic Homomorphic Matrix, Ciphertext, and Trapdoor Evaluation

This module formalizes the deterministic homomorphic evaluation algorithms (`Eval_pk`, `Eval_ct`,
and the simulation trapdoor evaluator `Eval_sim`) of the Boneh-Gentry-Gorbunov-Halevi-Nikolaenko-
Segev-Vaikuntanathan-Vinayagamurthy KP-ABE construction over arbitrary moduli `1 <= q <= 2 ^ w`
for arbitrary De Morgan Boolean circuits `Cslib.Circuits.Circuit Boolean.signature ℓ 1`.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BGG14.flatGadget`, `Cslib.Crypto.AdvancedEnc.BGG14.flatDecomp`:
  flattened `n × (n * w)` binary gadget matrix and `{0, 1}` decomposition right inverse.
* `Cslib.Crypto.AdvancedEnc.BGG14.pkConst`, `pkNot`, `pkAnd`, `pkOr`,
  `ctNot`, `ctAnd`, `ctOr`, `errNot`, `errAnd`, `errOr`, `simNot`, `simAnd`, `simOr`:
  gate-level BGG+14 homomorphic operations over the De Morgan basis.
* `Cslib.Crypto.AdvancedEnc.BGG14.HomWire`, `Cslib.Crypto.AdvancedEnc.BGG14.evalPk`,
  `evalCt`, `evalErr`, `evalSim`:
  typed wire bundle and circuit-level homomorphic matrix, ciphertext, error, and trapdoor
  evaluators.
* `Cslib.Crypto.AdvancedEnc.BGG14.canonModNat`, `flatGadgetEntryInt`, `tableMaxLen`:
  shared canonical residue, gadget-entry, and table-encoding-length helpers reused by the
  construction, sampling, and reduction modules.
* `Cslib.Crypto.AdvancedEnc.BGG14.EvalPkInput`, `EvalCtInput`, `EvalSimInput`,
  `evalPkExec`, `evalCtExec`, `evalSimExec`:
  executable `IntTable`/`List ℕ` evaluators with `enc_structure` polytime framing encodings.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.flatGadget_mul_flatDecomp`,
  `Cslib.Crypto.AdvancedEnc.BGG14.natAbs_flatDecomp_le_one`: right inversion and `{0, 1}` bound.
* `Cslib.Crypto.AdvancedEnc.BGG14.evalCt_eq_evalErr`,
  `Cslib.Crypto.AdvancedEnc.BGG14.evalPk_eq_evalSim`: exact circuit-level homomorphic invariants.
* `Cslib.Crypto.AdvancedEnc.BGG14.natAbs_evalErr_le`,
  `Cslib.Crypto.AdvancedEnc.BGG14.natAbs_evalSim_le`: exact `(n * w + 1) ^ C.depth` norm bounds.
* `Cslib.Crypto.AdvancedEnc.BGG14.decodeModMatrix_evalPkExec`,
  `Cslib.Crypto.AdvancedEnc.BGG14.decodeModVec_evalCtExec`,
  `Cslib.Crypto.AdvancedEnc.BGG14.decodeIntMatrix_evalSimExec`: exact semantic bridges.
* `Cslib.Crypto.AdvancedEnc.BGG14.computableInPolyTime_evalPkExec`,
  `Cslib.Crypto.AdvancedEnc.BGG14.computableInPolyTime_evalCtExec`,
  `Cslib.Crypto.AdvancedEnc.BGG14.computableInPolyTime_evalSimExec`: polynomial-time certificates.

## References

* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan,
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
  (EUROCRYPT 2014; bibliographic background; exact section/lemma locators are not audited here).
* Builds natively on `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Perturbation/GadgetMod.lean`,
  `TrapGen.lean` (Samuel Schlesinger), `Basic.lean` (Karn Seth),
  `CslibFrontier/Computability/Circuit/Boolean/Encoding/PolyTime.lean` (Christian Reitwiessner),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`
  (Samuel Schlesinger, Erik Demaine), `CslibFrontier/Foundations/Data/List/Lookup.lean` and
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger), and
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra
open Cslib.Crypto.LWE.Trapdoor Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable

/-! ### 1. Flat general-modulus binary gadget and `{0, 1}` decomposition -/

/-- Flattened `n × (n * w)` general-modulus binary gadget matrix `G = I_n ⊗ gᵀ` over `ZMod q`. -/
@[expose] def flatGadget (n q w : ℕ) : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  fun i c => gadgetMatrixMod q w i (finProdFinEquiv.symm c)

/-- Flattened `(n * w) × κ` binary `{0, 1}` gadget decomposition `G⁻¹(U)` over `ℤ`. -/
@[expose] def flatDecomp {n κ : ℕ} (q w : ℕ)
    (U : _root_.Matrix (Fin n) (Fin κ) (ZMod q)) : _root_.Matrix (Fin (n * w)) (Fin κ) ℤ :=
  fun c j => gadgetDecompMatrixMod q w U (finProdFinEquiv.symm c) j

/-- Every entry of `flatDecomp q w U` lies in `{0, 1}` (hence has magnitude at most `1`). -/
theorem natAbs_flatDecomp_le_one {n κ : ℕ} (q w : ℕ)
    (U : _root_.Matrix (Fin n) (Fin κ) (ZMod q)) (c : Fin (n * w)) (j : Fin κ) :
    (flatDecomp q w U c j).natAbs ≤ 1 :=
  natAbs_gadgetDecompMod_le_one q w (fun i => U i j) (finProdFinEquiv.symm c)

/-- Exact right-inversion identity `flatGadget n q w * flatDecomp q w U = U` over `ZMod q`
whenever `1 <= q <= 2 ^ w`. -/
@[simp, scoped grind =]
theorem flatGadget_mul_flatDecomp {n κ q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (U : _root_.Matrix (Fin n) (Fin κ) (ZMod q)) :
    flatGadget n q w * (flatDecomp q w U).map (Int.cast : ℤ → ZMod q) = U := by
  ext i j
  have h := congrFun (congrFun (gadgetMatrixMod_mul_gadgetDecompMatrixMod hq hqw U) i) j
  rw [← h]
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.map_apply, flatGadget, flatDecomp]
  exact finProdFinEquiv.symm.sum_comp fun p =>
    gadgetMatrixMod q w i p * (gadgetDecompMatrixMod q w U p j : ZMod q)

/-! ### 2. Gate-level BGG+14 homomorphic operations over the De Morgan basis -/

/-- Public matrix for a constant Boolean wire: `0` for `false` and `-G` for `true`. -/
@[expose] def pkConst (n q w : ℕ) (b : Bool) : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  if b then -flatGadget n q w else 0

/-- Public matrix for a `NOT` gate: `B_not = -G - B`. -/
@[expose] def pkNot (n q w : ℕ) (B : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  -flatGadget n q w - B

/-- Public matrix for an `AND` gate: `B_and = -(B₁ * G⁻¹(B₂))`. -/
@[expose] def pkAnd {n : ℕ} (q w : ℕ)
    (B₁ B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  -(B₁ * (flatDecomp q w B₂).map (Int.cast : ℤ → ZMod q))

/-- Public matrix for an `OR` gate via De Morgan duality: `¬(¬B₁ ∧ ¬B₂)`. -/
@[expose] def pkOr {n : ℕ} (q w : ℕ)
    (B₁ B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  pkNot n q w (pkAnd q w (pkNot n q w B₁) (pkNot n q w B₂))

/-- Ciphertext vector for a `NOT` gate: `c_not = -c`. -/
@[expose] def ctNot {n q w : ℕ} (c : Fin (n * w) → ZMod q) : Fin (n * w) → ZMod q := -c

/-- Ciphertext vector for an `AND` gate: `c_and = v₁ • c₂ - c₁ ᵥ* G⁻¹(B₂)`. -/
@[expose] def ctAnd {n : ℕ} (q w : ℕ)
    (B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ : Bool)
    (c₁ c₂ : Fin (n * w) → ZMod q) : Fin (n * w) → ZMod q :=
  (if v₁ then c₂ else 0) - c₁ ᵥ* (flatDecomp q w B₂).map (Int.cast : ℤ → ZMod q)

/-- Ciphertext vector for an `OR` gate via De Morgan duality. -/
@[expose] def ctOr {n : ℕ} (q w : ℕ)
    (B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ : Bool)
    (c₁ c₂ : Fin (n * w) → ZMod q) : Fin (n * w) → ZMod q :=
  ctNot (ctAnd q w (pkNot n q w B₂) (!v₁) (ctNot c₁) (ctNot c₂))

/-- Integer error vector propagation for a `NOT` gate. -/
@[expose] def errNot {n w : ℕ} (e : Fin (n * w) → ℤ) : Fin (n * w) → ℤ := -e

/-- Integer error vector propagation for an `AND` gate: `e_and = v₁ • e₂ - e₁ ᵥ* G⁻¹(B₂)`. -/
@[expose] def errAnd {n : ℕ} (q w : ℕ)
    (B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ : Bool)
    (e₁ e₂ : Fin (n * w) → ℤ) : Fin (n * w) → ℤ :=
  (if v₁ then e₂ else 0) - e₁ ᵥ* flatDecomp q w B₂

/-- Integer error vector propagation for an `OR` gate via De Morgan duality. -/
@[expose] def errOr {n : ℕ} (q w : ℕ)
    (B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ : Bool)
    (e₁ e₂ : Fin (n * w) → ℤ) : Fin (n * w) → ℤ :=
  errNot (errAnd q w (pkNot n q w B₂) (!v₁) (errNot e₁) (errNot e₂))

/-- Simulation trapdoor matrix propagation for a `NOT` gate: `R_not = -R`. -/
@[expose] def simNot {mA n w : ℕ} (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    _root_.Matrix (Fin mA) (Fin (n * w)) ℤ := -R

/-- Simulation trapdoor matrix propagation for an `AND` gate: `R_and = v₁ • R₂ - R₁ * G⁻¹(B₂)`. -/
@[expose] def simAnd {mA n : ℕ} (q w : ℕ)
    (B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ : Bool)
    (R₁ R₂ : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    _root_.Matrix (Fin mA) (Fin (n * w)) ℤ :=
  (if v₁ then R₂ else 0) - R₁ * flatDecomp q w B₂

/-- Simulation trapdoor matrix propagation for an `OR` gate via De Morgan duality. -/
@[expose] def simOr {mA n : ℕ} (q w : ℕ)
    (B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ : Bool)
    (R₁ R₂ : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    _root_.Matrix (Fin mA) (Fin (n * w)) ℤ :=
  simNot (simAnd q w (pkNot n q w B₂) (!v₁) (simNot R₁) (simNot R₂))

private def boolGadget (n q w : ℕ) (b : Bool) : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  if b then flatGadget n q w else 0

private theorem ctNot_invariant {n q w : ℕ} (s : Fin n → ZMod q)
    (B : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v : Bool)
    (c : Fin (n * w) → ZMod q) (e : Fin (n * w) → ℤ)
    (hc : c = s ᵥ* (B + boolGadget n q w v) + fun j => (e j : ZMod q)) :
    ctNot c = s ᵥ* (pkNot n q w B + boolGadget n q w (!v)) + fun j => (errNot e j : ZMod q) := by
  have hG : pkNot n q w B + boolGadget n q w (!v) = -(B + boolGadget n q w v) := by
    cases v <;> (ext i j; simp [pkNot, boolGadget]; abel)
  rw [ctNot, hc, hG, _root_.Matrix.vecMul_neg]
  ext j; simp only [Pi.neg_apply, Pi.add_apply, errNot, Int.cast_neg]; abel

private theorem ctAnd_invariant {n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (s : Fin n → ZMod q) (B₁ B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (v₁ v₂ : Bool) (c₁ c₂ : Fin (n * w) → ZMod q) (e₁ e₂ : Fin (n * w) → ℤ)
    (hc₁ : c₁ = s ᵥ* (B₁ + boolGadget n q w v₁) + fun j => (e₁ j : ZMod q))
    (hc₂ : c₂ = s ᵥ* (B₂ + boolGadget n q w v₂) + fun j => (e₂ j : ZMod q)) :
    ctAnd q w B₂ v₁ c₁ c₂ =
      s ᵥ* (pkAnd q w B₁ B₂ + boolGadget n q w (v₁ && v₂)) +
        fun j => (errAnd q w B₂ v₁ e₁ e₂ j : ZMod q) := by
  set H := flatDecomp q w B₂
  set Hm := H.map (Int.cast : ℤ → ZMod q)
  have hGH : flatGadget n q w * Hm = B₂ := flatGadget_mul_flatDecomp hq hqw B₂
  have hcast : ∀ j, ((e₁ ᵥ* H) j : ZMod q) = ((fun k => (e₁ k : ZMod q)) ᵥ* Hm) j := fun j => by
    simp [Hm, _root_.Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
  have hmul : c₁ ᵥ* Hm = s ᵥ* (B₁ * Hm + boolGadget n q w v₁ * Hm) +
      (fun j => (e₁ j : ZMod q)) ᵥ* Hm := by
    rw [hc₁, _root_.Matrix.add_vecMul, _root_.Matrix.vecMul_vecMul, _root_.Matrix.add_mul]
  cases v₁ with
  | false =>
    simp only [ctAnd, errAnd, pkAnd, boolGadget, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
      zero_sub, _root_.Matrix.zero_mul, add_zero] at hmul ⊢
    rw [hmul]; ext j
    simp only [Pi.neg_apply, Pi.add_apply, _root_.Matrix.vecMul_neg, Int.cast_neg, hcast j, Hm, H]
    abel
  | true =>
    simp only [ctAnd, errAnd, pkAnd, boolGadget, ↓reduceIte, Bool.true_and, hGH] at hmul ⊢
    rw [hc₂, hmul]
    have hM : B₂ + boolGadget n q w v₂ - (B₁ * Hm + B₂) = -(B₁ * Hm) + boolGadget n q w v₂ := by
      abel
    ext j
    have hv : (s ᵥ* (B₂ + boolGadget n q w v₂) - s ᵥ* (B₁ * Hm + B₂)) j =
        (s ᵥ* (-(B₁ * Hm) + boolGadget n q w v₂)) j := by
      rw [← _root_.Matrix.vecMul_sub, hM]
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, hcast j, Hm, H, boolGadget] at hv ⊢
    linear_combination hv

private theorem ctOr_invariant {n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (s : Fin n → ZMod q) (B₁ B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (v₁ v₂ : Bool) (c₁ c₂ : Fin (n * w) → ZMod q) (e₁ e₂ : Fin (n * w) → ℤ)
    (hc₁ : c₁ = s ᵥ* (B₁ + boolGadget n q w v₁) + fun j => (e₁ j : ZMod q))
    (hc₂ : c₂ = s ᵥ* (B₂ + boolGadget n q w v₂) + fun j => (e₂ j : ZMod q)) :
    ctOr q w B₂ v₁ c₁ c₂ =
      s ᵥ* (pkOr q w B₁ B₂ + boolGadget n q w (v₁ || v₂)) +
        fun j => (errOr q w B₂ v₁ e₁ e₂ j : ZMod q) := by
  have h := ctNot_invariant s _ _ _ _ (ctAnd_invariant hq hqw s _ _ (!v₁) (!v₂) _ _ _ _
    (ctNot_invariant s B₁ v₁ c₁ e₁ hc₁) (ctNot_invariant s B₂ v₂ c₂ e₂ hc₂))
  rwa [show (!(!v₁ && !v₂)) = (v₁ || v₂) by cases v₁ <;> cases v₂ <;> rfl] at h

private theorem simNot_invariant {mA n q w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (B : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v : Bool)
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (hB : B = A * R.map (Int.cast : ℤ → ZMod q) - boolGadget n q w v) :
    pkNot n q w B =
      A * (simNot R).map (Int.cast : ℤ → ZMod q) - boolGadget n q w (!v) := by
  have hmap : (simNot R).map (Int.cast : ℤ → ZMod q) = -(R.map (Int.cast : ℤ → ZMod q)) := by
    ext r j; simp [simNot]
  rw [pkNot, hB, hmap, _root_.Matrix.mul_neg]
  cases v <;> simp [boolGadget] <;> abel

private theorem simAnd_invariant {mA n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (B₁ B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ v₂ : Bool)
    (R₁ R₂ : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (hB₁ : B₁ = A * R₁.map (Int.cast : ℤ → ZMod q) - boolGadget n q w v₁)
    (hB₂ : B₂ = A * R₂.map (Int.cast : ℤ → ZMod q) - boolGadget n q w v₂) :
    pkAnd q w B₁ B₂ =
      A * (simAnd q w B₂ v₁ R₁ R₂).map (Int.cast : ℤ → ZMod q) -
        boolGadget n q w (v₁ && v₂) := by
  set H := flatDecomp q w B₂
  set Hm := H.map (Int.cast : ℤ → ZMod q)
  have hcast : (R₁ * H).map (Int.cast : ℤ → ZMod q) = R₁.map (Int.cast : ℤ → ZMod q) * Hm := by
    ext r j; simp [Hm, _root_.Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  cases v₁ with
  | false =>
    have hmap : (simAnd q w B₂ false R₁ R₂).map (Int.cast : ℤ → ZMod q) =
        -(R₁.map (Int.cast : ℤ → ZMod q) * Hm) := by
      rw [← hcast]; ext r j; simp [simAnd, H]
    simp only [pkAnd, boolGadget, Bool.false_eq_true, ↓reduceIte, Bool.false_and, sub_zero] at hB₁ ⊢
    rw [hB₁, hmap, _root_.Matrix.mul_neg, _root_.Matrix.mul_assoc]
  | true =>
    have hmap : (simAnd q w B₂ true R₁ R₂).map (Int.cast : ℤ → ZMod q) =
        R₂.map (Int.cast : ℤ → ZMod q) - R₁.map (Int.cast : ℤ → ZMod q) * Hm := by
      rw [← hcast]; ext r j; simp [simAnd, H]
    simp only [pkAnd, boolGadget, ↓reduceIte, Bool.true_and] at hB₁ ⊢
    change -(B₁ * Hm) = _
    rw [hB₁, hmap, _root_.Matrix.sub_mul, _root_.Matrix.mul_assoc,
      flatGadget_mul_flatDecomp hq hqw B₂, neg_sub, hB₂, _root_.Matrix.mul_sub]
    unfold boolGadget; abel

private theorem simOr_invariant {mA n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (B₁ B₂ : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (v₁ v₂ : Bool)
    (R₁ R₂ : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (hB₁ : B₁ = A * R₁.map (Int.cast : ℤ → ZMod q) - boolGadget n q w v₁)
    (hB₂ : B₂ = A * R₂.map (Int.cast : ℤ → ZMod q) - boolGadget n q w v₂) :
    pkOr q w B₁ B₂ =
      A * (simOr q w B₂ v₁ R₁ R₂).map (Int.cast : ℤ → ZMod q) -
        boolGadget n q w (v₁ || v₂) := by
  have h := simNot_invariant A _ _ _ (simAnd_invariant hq hqw A _ _ (!v₁) (!v₂) _ _
    (simNot_invariant A B₁ v₁ R₁ hB₁) (simNot_invariant A B₂ v₂ R₂ hB₂))
  rwa [show (!(!v₁ && !v₂)) = (v₁ || v₂) by cases v₁ <;> cases v₂ <;> rfl] at h

private theorem natAbs_sub_dotProduct_binary_le {k B : ℕ} {a : ℤ} {u v : Fin k → ℤ}
    (ha : a.natAbs ≤ B) (hu : ∀ i, (u i).natAbs ≤ B) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (a - u ⬝ᵥ v).natAbs ≤ (k + 1) * B := by
  have hdot : (u ⬝ᵥ v).natAbs ≤ k * B := by
    simpa only [Fintype.card_fin, mul_one] using natAbs_dotProduct_le u v hu hv
  calc (a - u ⬝ᵥ v).natAbs ≤ a.natAbs + (u ⬝ᵥ v).natAbs := Int.natAbs_sub_le _ _
    _ ≤ B + k * B := Nat.add_le_add ha hdot
    _ = (k + 1) * B := by ring

/-! ### 3. Circuit-level homomorphic interpretations, invariants, and depth bounds -/

/-- Typed wire state carrying Boolean value `val`, public matrix `pk`, and a payload. -/
structure HomWire (n q w : ℕ) (Payload : Type) where
  /-- Evaluated Boolean value on the wire. -/
  val : Bool
  /-- Homomorphic public matrix `B` on the wire. -/
  pk : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)
  /-- Wire payload (ciphertext vector, error vector, or simulation trapdoor matrix). -/
  payload : Payload

/-- De Morgan circuit interpretation for BGG+14 public-matrix evaluation `Eval_pk`. -/
@[expose] def pkInterp (n q w : ℕ) :
    Interpretation Boolean.signature (_root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
  | .const b, _ => pkConst n q w b
  | .not, f => pkNot n q w (f 0)
  | .and, f => pkAnd q w (f 0) (f 1)
  | .or, f => pkOr q w (f 0) (f 1)

/-- De Morgan circuit interpretation carrying `(val, pk, c)` for ciphertext evaluation `Eval_ct`. -/
@[expose] def ctInterp (n q w : ℕ) :
    Interpretation Boolean.signature (HomWire n q w (Fin (n * w) → ZMod q))
  | .const b, _ => ⟨b, pkConst n q w b, 0⟩
  | .not, f => ⟨!(f 0).val, pkNot n q w (f 0).pk, ctNot (f 0).payload⟩
  | .and, f => ⟨(f 0).val && (f 1).val, pkAnd q w (f 0).pk (f 1).pk,
      ctAnd q w (f 1).pk (f 0).val (f 0).payload (f 1).payload⟩
  | .or, f => ⟨(f 0).val || (f 1).val, pkOr q w (f 0).pk (f 1).pk,
      ctOr q w (f 1).pk (f 0).val (f 0).payload (f 1).payload⟩

/-- De Morgan circuit interpretation carrying `(val, pk, e)` for error propagation `Eval_err`. -/
@[expose] def errInterp (n q w : ℕ) :
    Interpretation Boolean.signature (HomWire n q w (Fin (n * w) → ℤ))
  | .const b, _ => ⟨b, pkConst n q w b, 0⟩
  | .not, f => ⟨!(f 0).val, pkNot n q w (f 0).pk, errNot (f 0).payload⟩
  | .and, f => ⟨(f 0).val && (f 1).val, pkAnd q w (f 0).pk (f 1).pk,
      errAnd q w (f 1).pk (f 0).val (f 0).payload (f 1).payload⟩
  | .or, f => ⟨(f 0).val || (f 1).val, pkOr q w (f 0).pk (f 1).pk,
      errOr q w (f 1).pk (f 0).val (f 0).payload (f 1).payload⟩

/-- De Morgan circuit interpretation carrying `(val, pk, R)` for trapdoor simulation `Eval_sim`. -/
@[expose] def simInterp (mA n q w : ℕ) :
    Interpretation Boolean.signature (HomWire n q w (_root_.Matrix (Fin mA) (Fin (n * w)) ℤ))
  | .const b, _ => ⟨b, pkConst n q w b, 0⟩
  | .not, f => ⟨!(f 0).val, pkNot n q w (f 0).pk, simNot (f 0).payload⟩
  | .and, f => ⟨(f 0).val && (f 1).val, pkAnd q w (f 0).pk (f 1).pk,
      simAnd q w (f 1).pk (f 0).val (f 0).payload (f 1).payload⟩
  | .or, f => ⟨(f 0).val || (f 1).val, pkOr q w (f 0).pk (f 1).pk,
      simOr q w (f 1).pk (f 0).val (f 0).payload (f 1).payload⟩

/-- Deterministic BGG+14 homomorphic public-matrix evaluator `Eval_pk(B, C)`. -/
@[expose] def evalPk {ℓ n : ℕ} (q w : ℕ)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q) :=
  C.eval (pkInterp n q w) B 0

/-- Deterministic BGG+14 homomorphic ciphertext evaluator `Eval_ct(B, C, x, c)`. -/
@[expose] def evalCt {ℓ n : ℕ} (q w : ℕ)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (c : Fin ℓ → Fin (n * w) → ZMod q) : Fin (n * w) → ZMod q :=
  (C.eval (ctInterp n q w) (fun i => ⟨x i, B i, c i⟩) 0).payload

/-- Deterministic BGG+14 homomorphic integer error evaluator `Eval_err(B, C, x, e)`. -/
@[expose] def evalErr {ℓ n : ℕ} (q w : ℕ)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (e : Fin ℓ → Fin (n * w) → ℤ) : Fin (n * w) → ℤ :=
  (C.eval (errInterp n q w) (fun i => ⟨x i, B i, e i⟩) 0).payload

/-- Deterministic BGG+14 homomorphic simulation trapdoor evaluator `Eval_sim(B, C, x, R)`. -/
@[expose] def evalSim {ℓ mA n : ℕ} (q w : ℕ)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (R : Fin ℓ → _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    _root_.Matrix (Fin mA) (Fin (n * w)) ℤ :=
  (C.eval (simInterp mA n q w) (fun i => ⟨x i, B i, R i⟩) 0).payload

/-- Circuit-level BGG+14 homomorphic ciphertext invariant: if each input wire satisfies
`c i = s ᵥ* (B i + x i • G) + e i`, then homomorphic evaluation yields
`evalCt q w B C x c = s ᵥ* (evalPk q w B C + C(x) • G) + evalErr q w B C x e`. -/
theorem evalCt_eq_evalErr {ℓ n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (s : Fin n → ZMod q)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (c : Fin ℓ → Fin (n * w) → ZMod q) (e : Fin ℓ → Fin (n * w) → ℤ)
    (hc : ∀ i, c i = s ᵥ* (B i + (if x i then flatGadget n q w else 0)) +
      fun j => (e i j : ZMod q)) :
    evalCt q w B C x c =
      s ᵥ* (evalPk q w B C + (if C.eval Boolean.interpretation x 0 then flatGadget n q w else 0)) +
        fun j => (evalErr q w B C x e j : ZMod q) := by
  let R := fun (u : HomWire n q w (Fin (n * w) → ZMod q))
      (v : HomWire n q w (Fin (n * w) → ℤ)) =>
    u.val = v.val ∧ u.pk = v.pk ∧
      u.payload = s ᵥ* (u.pk + boolGadget n q w u.val) + fun j => (v.payload j : ZMod q)
  have hrel := Circuit.eval_rel (ctInterp n q w) (errInterp n q w) R (by
    intro op f g hfg
    cases op with
    | const b =>
      refine ⟨rfl, rfl, ?_⟩
      cases b <;> (ext j; simp [ctInterp, errInterp, pkConst, boolGadget])
    | not =>
      obtain ⟨h1, h2, h3⟩ := hfg 0
      exact ⟨by simp [ctInterp, errInterp, h1], by simp [ctInterp, errInterp, h2],
        ctNot_invariant s (f 0).pk (f 0).val (f 0).payload (g 0).payload h3⟩
    | and =>
      obtain ⟨h1, h2, h3⟩ := hfg 0; obtain ⟨h4, h5, h6⟩ := hfg 1
      refine ⟨by simp [ctInterp, errInterp, h1, h4], by simp [ctInterp, errInterp, h2, h5], ?_⟩
      simpa only [ctInterp, errInterp, h1, h5] using
        ctAnd_invariant hq hqw s (f 0).pk (f 1).pk (f 0).val (f 1).val
          (f 0).payload (f 1).payload (g 0).payload (g 1).payload h3 h6
    | or =>
      obtain ⟨h1, h2, h3⟩ := hfg 0; obtain ⟨h4, h5, h6⟩ := hfg 1
      refine ⟨by simp [ctInterp, errInterp, h1, h4], by simp [ctInterp, errInterp, h2, h5], ?_⟩
      simpa only [ctInterp, errInterp, h1, h5] using
        ctOr_invariant hq hqw s (f 0).pk (f 1).pk (f 0).val (f 1).val
          (f 0).payload (f 1).payload (g 0).payload (g 1).payload h3 h6)
    C (fun i => ⟨x i, B i, c i⟩) (fun i => ⟨x i, B i, e i⟩) (fun i => ⟨rfl, rfl, hc i⟩) 0
  have hval : (C.eval (ctInterp n q w) (fun i => ⟨x i, B i, c i⟩) 0).val =
      C.eval Boolean.interpretation x 0 :=
    Circuit.eval_rel (ctInterp n q w) Boolean.interpretation (fun u b => u.val = b)
      (by intro op f g hfg; cases op <;> simp [ctInterp, Boolean.interpretation, hfg])
      C _ x (fun _ => rfl) 0
  have hpk : (C.eval (ctInterp n q w) (fun i => ⟨x i, B i, c i⟩) 0).pk = evalPk q w B C :=
    Circuit.eval_rel (ctInterp n q w) (pkInterp n q w) (fun u M => u.pk = M)
      (by intro op f g hfg; cases op <;> simp [ctInterp, pkInterp, hfg])
      C _ B (fun _ => rfl) 0
  simpa only [evalCt, evalErr, boolGadget, hval, hpk] using hrel.2.2

/-- Circuit-level BGG+14 simulation trapdoor invariant: if each input public matrix satisfies
`B i = A * R i - x i • G`, then `evalPk q w B C = A * evalSim q w B C x R - C(x) • G`. -/
theorem evalPk_eq_evalSim {ℓ mA n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (R : Fin ℓ → _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (hB : ∀ i, B i = A * (R i).map (Int.cast : ℤ → ZMod q) -
      (if x i then flatGadget n q w else 0)) :
    evalPk q w B C =
      A * (evalSim q w B C x R).map (Int.cast : ℤ → ZMod q) -
        (if C.eval Boolean.interpretation x 0 then flatGadget n q w else 0) := by
  let Rel := fun
      (u : HomWire n q w (_root_.Matrix (Fin mA) (Fin (n * w)) ℤ))
      (v : Bool × _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) =>
    u.val = v.1 ∧ u.pk = v.2 ∧
      v.2 = A * u.payload.map (Int.cast : ℤ → ZMod q) - boolGadget n q w v.1
  let bpInterp : Interpretation Boolean.signature
      (Bool × _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) :=
    fun op f => (Boolean.interpretation op (fun a => (f a).1), pkInterp n q w op (fun a => (f a).2))
  have hrel := Circuit.eval_rel (simInterp mA n q w) bpInterp Rel (by
    intro op f g hfg
    cases op with
    | const b =>
      refine ⟨rfl, rfl, ?_⟩
      cases b <;> (ext i j; simp [simInterp, bpInterp, pkInterp, pkConst, boolGadget,
        Boolean.interpretation])
    | not =>
      obtain ⟨h1, h2, h3⟩ := hfg 0
      exact ⟨by simp [simInterp, bpInterp, Boolean.interpretation, h1],
        by simp [simInterp, bpInterp, pkInterp, h2],
        simNot_invariant A (g 0).2 (g 0).1 (f 0).payload h3⟩
    | and =>
      obtain ⟨h1, h2, h3⟩ := hfg 0; obtain ⟨h4, h5, h6⟩ := hfg 1
      refine ⟨by simp [simInterp, bpInterp, Boolean.interpretation, h1, h4],
        by simp [simInterp, bpInterp, pkInterp, h2, h5], ?_⟩
      simpa only [simInterp, bpInterp, pkInterp, Boolean.interpretation, h1, h5] using
        simAnd_invariant hq hqw A (g 0).2 (g 1).2 (g 0).1 (g 1).1 (f 0).payload (f 1).payload h3 h6
    | or =>
      obtain ⟨h1, h2, h3⟩ := hfg 0; obtain ⟨h4, h5, h6⟩ := hfg 1
      refine ⟨by simp [simInterp, bpInterp, Boolean.interpretation, h1, h4],
        by simp [simInterp, bpInterp, pkInterp, h2, h5], ?_⟩
      simpa only [simInterp, bpInterp, pkInterp, Boolean.interpretation, h1, h5] using
        simOr_invariant hq hqw A (g 0).2 (g 1).2 (g 0).1 (g 1).1 (f 0).payload (f 1).payload h3 h6)
    C (fun i => ⟨x i, B i, R i⟩) (fun i => (x i, B i)) (fun i => ⟨rfl, rfl, hB i⟩) 0
  have hval : (C.eval bpInterp (fun i => (x i, B i)) 0).1 = C.eval Boolean.interpretation x 0 :=
    Circuit.eval_rel bpInterp Boolean.interpretation (fun u b => u.1 = b)
      (by intro op f g hfg; cases op <;> simp [bpInterp, Boolean.interpretation, hfg])
      C _ x (fun _ => rfl) 0
  have hpk : (C.eval bpInterp (fun i => (x i, B i)) 0).2 = evalPk q w B C :=
    Circuit.eval_rel bpInterp (pkInterp n q w) (fun u M => u.2 = M)
      (by intro op f g hfg; cases op <;> simp [bpInterp, pkInterp, hfg])
      C _ B (fun _ => rfl) 0
  simpa only [evalSim, boolGadget, hval, hpk] using hrel.2.2

/-- Exact infinity-norm growth bound for `evalErr`:
`|evalErr q w B C x e j| <= (n * w + 1) ^ C.depth * B_e`. -/
theorem natAbs_evalErr_le {ℓ n q w B_e : ℕ}
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (e : Fin ℓ → Fin (n * w) → ℤ) (he : ∀ i j, (e i j).natAbs ≤ B_e) (j : Fin (n * w)) :
    (evalErr q w B C x e j).natAbs ≤ (n * w + 1) ^ C.depth * B_e := by
  have h := Circuit.eval_depth_bound (errInterp n q w)
    (fun d u => ∀ k, (u.payload k).natAbs ≤ (n * w + 1) ^ d * B_e)
    (fun hle hu k => (hu k).trans (Nat.mul_le_mul_right B_e
      (Nat.pow_le_pow_right (Nat.succ_pos _) hle)))
    (by
      intro op d f hf k
      cases op with
      | const b => simp [errInterp]
      | not =>
        rw [pow_succ', mul_assoc]
        simpa [errInterp, errNot] using (hf 0 k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      | and =>
        rw [pow_succ', mul_assoc]
        exact natAbs_sub_dotProduct_binary_le (by cases (f 0).val <;> simp [hf 1 k]) (hf 0)
          (fun c => natAbs_flatDecomp_le_one q w (f 1).pk c k)
      | or =>
        rw [pow_succ', mul_assoc]
        simp only [errInterp, errOr, errAnd, errNot, Pi.neg_apply, Int.natAbs_neg]
        exact natAbs_sub_dotProduct_binary_le (by cases (f 0).val <;> simp [hf 1 k])
          (fun r => by simpa using hf 0 r)
          (fun c => natAbs_flatDecomp_le_one q w (pkNot n q w (f 1).pk) c k))
    C (fun i => ⟨x i, B i, e i⟩) (fun i k => by simpa using he i k) 0
  exact h j

/-- Exact entrywise growth bound for `evalSim`:
`|evalSim q w B C x R r j| <= (n * w + 1) ^ C.depth * B_R`. -/
theorem natAbs_evalSim_le {ℓ mA n q w B_R : ℕ}
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (R : Fin ℓ → _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (hR : ∀ i r j, (R i r j).natAbs ≤ B_R) (r : Fin mA) (j : Fin (n * w)) :
    (evalSim q w B C x R r j).natAbs ≤ (n * w + 1) ^ C.depth * B_R := by
  have h := Circuit.eval_depth_bound (simInterp mA n q w)
    (fun d u => ∀ r' k, (u.payload r' k).natAbs ≤ (n * w + 1) ^ d * B_R)
    (fun hle hu r' k => (hu r' k).trans (Nat.mul_le_mul_right B_R
      (Nat.pow_le_pow_right (Nat.succ_pos _) hle)))
    (by
      intro op d f hf r' k
      cases op with
      | const b => simp [simInterp]
      | not =>
        rw [pow_succ', mul_assoc]
        simpa [simInterp, simNot] using
          (hf 0 r' k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      | and =>
        rw [pow_succ', mul_assoc]
        exact natAbs_sub_dotProduct_binary_le (by cases (f 0).val <;> simp [hf 1 r' k]) (hf 0 r')
          (fun c => natAbs_flatDecomp_le_one q w (f 1).pk c k)
      | or =>
        rw [pow_succ', mul_assoc]
        simp only [simInterp, simOr, simAnd, simNot, _root_.Matrix.neg_apply, Int.natAbs_neg]
        exact natAbs_sub_dotProduct_binary_le (by cases (f 0).val <;> simp [hf 1 r' k])
          (fun c => by simpa using hf 0 r' c)
          (fun c => natAbs_flatDecomp_le_one q w (pkNot n q w (f 1).pk) c k))
    C (fun i => ⟨x i, B i, R i⟩) (fun i r' k => by simpa using hR i r' k) 0
  exact h r j

/-! ### 4. Shared table helpers and executable `IntTable`/`List ℕ` operations -/

/-- Decode a `List ℕ` into a `ZMod q`-valued vector. -/
@[expose] def decodeModVec {m : ℕ} (q : ℕ) (v : List ℕ) : Fin m → ZMod q :=
  fun j => (v.getD j.val 0 : ZMod q)

/-- Encode a `ZMod q`-valued vector into a `List ℕ` via canonical residues `ZMod.val`. -/
@[expose] def encodeModVec {m q : ℕ} (v : Fin m → ZMod q) : List ℕ :=
  List.ofFn fun j => (v j).val

/-- Decode an `IntTable` into a `ℤ`-valued matrix. -/
@[expose] def decodeIntMatrix {r c : ℕ} (T : IntTable) : _root_.Matrix (Fin r) (Fin c) ℤ :=
  fun i j => T.entry i.val j.val

/-- Round-trip identity `decodeModVec q (encodeModVec v) = v` for `1 <= q`. -/
@[simp, scoped grind =]
theorem decodeModVec_encodeModVec {m q : ℕ} (hq : 1 ≤ q) (v : Fin m → ZMod q) :
    decodeModVec q (encodeModVec v) = v := by
  have : NeZero q := ⟨by omega⟩
  ext j
  rw [decodeModVec, List.getD_eq_getElem _ _ (by simp [encodeModVec] :
    j.val < (encodeModVec v).length)]
  simp [encodeModVec]

/-- Canonical representative of an integer modulo `q` in `{0, ..., q - 1}` (returning `0` when
`q = 0`). -/
@[expose] def canonModNat (q : ℕ) (z : ℤ) : ℕ :=
  if 0 < q then (z % (q : ℤ)).toNat else 0

/-- Entry `(i, c)` of the flattened `n × (n * w)` binary gadget matrix `G` over `ℤ`. -/
@[expose] def flatGadgetEntryInt (w i c : ℕ) : ℤ :=
  if w = 0 then 0 else if i = c / w then ((2 ^ (c % w) : ℕ) : ℤ) else 0

/-- Uniform bit-length upper bound for a well-formed `r × c` `IntTable` whose entries encode in
at most `b` bits. -/
@[expose] def tableMaxLen (r c b : ℕ) : ℕ :=
  2 * r + 1 + (2 * c + 1 + r * (2 * (c * (2 * b + 1)) + 1))

/-- `canonModNat q z` is always at most `q` (including `q = 0`). -/
theorem canonModNat_le (q : ℕ) (z : ℤ) : canonModNat q z ≤ q := by
  unfold canonModNat
  split_ifs with hq
  · have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < (q : ℤ))
    omega
  · omega

/-- `canonModNat q z` always lies in `{0, ..., q - 1}` whenever `1 <= q`. -/
theorem canonModNat_lt {q : ℕ} (hq : 1 ≤ q) (z : ℤ) : canonModNat q z < q := by
  have hpos : 0 < q := by omega
  simp only [canonModNat, hpos, ↓reduceIte]
  have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < q)
  omega

/-- Casting `canonModNat q z` to `ZMod q` equals `(z : ZMod q)` whenever `1 <= q`. -/
theorem cast_canonModNat {q : ℕ} (hq : 1 ≤ q) (z : ℤ) :
    ((canonModNat q z : ℕ) : ZMod q) = (z : ZMod q) := by
  have hpos : 0 < q := by omega
  simp only [canonModNat, hpos, ↓reduceIte]
  rw [← Int.cast_natCast (R := ZMod q), Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)),
    ZMod.intCast_mod]

/-- If `(z : ZMod q) = a` with `1 <= q`, then `canonModNat q z = a.val`. -/
theorem canonModNat_eq_val_of_cast {q : ℕ} (hq : 1 ≤ q) {z : ℤ} {a : ZMod q}
    (h : (z : ZMod q) = a) : canonModNat q z = a.val := by
  have : NeZero q := ⟨by omega⟩
  have h1 : ((canonModNat q z : ℕ) : ZMod q) = a := by rw [cast_canonModNat hq, h]
  rw [← h1, ZMod.val_natCast, Nat.mod_eq_of_lt (canonModNat_lt hq z)]

/-- Casting `flatGadgetEntryInt w i c` to `ZMod q` recovers `flatGadget n q w i c`. -/
theorem cast_flatGadgetEntryInt {n q w : ℕ} (i : Fin n) (c : Fin (n * w)) :
    (flatGadgetEntryInt w i.val c.val : ZMod q) = flatGadget n q w i c := by
  have hw : w ≠ 0 := by intro hw0; subst hw0; exact Fin.elim0 (finProdFinEquiv.symm c).2
  have hdiv : c.val / w = (finProdFinEquiv.symm c).1.val := rfl
  have hmod : c.val % w = (finProdFinEquiv.symm c).2.val := rfl
  simp only [flatGadgetEntryInt, hw, ↓reduceIte, hdiv, hmod, flatGadget, gadgetMatrixMod_apply]
  by_cases hi : i = (finProdFinEquiv.symm c).1
  · subst hi; simp
  · have hne : i.val ≠ (finProdFinEquiv.symm c).1.val := fun h => hi (Fin.ext h)
    simp only [hne, hi, ↓reduceIte, Int.cast_zero]

private def emptyIntTable : IntTable := ⟨0, 0, []⟩
private def canonModInt (q : ℕ) (z : ℤ) : ℤ := (canonModNat q z : ℤ)
private def decompBitInt (q w : ℕ) (T : IntTable) (c j : ℕ) : ℤ :=
  if w = 0 then 0 else ((canonModNat q (T.entry (c / w) j) / 2 ^ (c % w) % 2 : ℕ) : ℤ)
private def normModTable (r c q : ℕ) (T : IntTable) : IntTable :=
  RowTable.tabulate r c fun i j => canonModInt q (T.entry i j)
private def normModVec (m q : ℕ) (v : List ℕ) : List ℕ :=
  (List.range m).map fun j => canonModNat q (v.getD j 0 : ℤ)
private def normIntTable (r c : ℕ) (T : IntTable) : IntTable :=
  RowTable.tabulate r c fun i j => T.entry i j
private def pkConstTable (n q w : ℕ) (b : Bool) : IntTable :=
  RowTable.tabulate n (n * w) fun i c =>
    if b then canonModInt q (-flatGadgetEntryInt w i c) else 0
private def pkNotTable (n q w : ℕ) (T : IntTable) : IntTable :=
  RowTable.tabulate n (n * w) fun i c => canonModInt q (-flatGadgetEntryInt w i c - T.entry i c)
private def pkAndTable (n q w : ℕ) (T₁ T₂ : IntTable) : IntTable :=
  RowTable.tabulate n (n * w) fun i j =>
    canonModInt q (-((List.range (n * w)).map fun c => T₁.entry i c * decompBitInt q w T₂ c j).sum)
private def pkOrTable (n q w : ℕ) (T₁ T₂ : IntTable) : IntTable :=
  pkNotTable n q w (pkAndTable n q w (pkNotTable n q w T₁) (pkNotTable n q w T₂))
private def ctZeroVec (m : ℕ) : List ℕ := (List.range m).map fun _ => 0
private def ctNotVec (n q w : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n * w)).map fun j => canonModNat q (-(c.getD j 0 : ℤ))
private def ctAndVec (n q w : ℕ) (T₂ : IntTable) (v₁ : Bool) (c₁ c₂ : List ℕ) : List ℕ :=
  (List.range (n * w)).map fun j =>
    canonModNat q ((if v₁ then (c₂.getD j 0 : ℤ) else 0) -
      ((List.range (n * w)).map fun k => (c₁.getD k 0 : ℤ) * decompBitInt q w T₂ k j).sum)
private def ctOrVec (n q w : ℕ) (T₂ : IntTable) (v₁ : Bool) (c₁ c₂ : List ℕ) : List ℕ :=
  ctNotVec n q w (ctAndVec n q w (pkNotTable n q w T₂) (!v₁)
    (ctNotVec n q w c₁) (ctNotVec n q w c₂))
private def simZeroTable (mA m : ℕ) : IntTable := RowTable.tabulate mA m fun _ _ => 0
private def simNotTable (mA n w : ℕ) (R : IntTable) : IntTable :=
  RowTable.tabulate mA (n * w) fun r j => -R.entry r j
private def simAndTable (mA n q w : ℕ) (T₂ : IntTable) (v₁ : Bool) (R₁ R₂ : IntTable) :
    IntTable :=
  RowTable.tabulate mA (n * w) fun r j =>
    (if v₁ then R₂.entry r j else 0) -
      ((List.range (n * w)).map fun k => R₁.entry r k * decompBitInt q w T₂ k j).sum
private def simOrTable (mA n q w : ℕ) (T₂ : IntTable) (v₁ : Bool) (R₁ R₂ : IntTable) :
    IntTable :=
  simNotTable mA n w (simAndTable mA n q w (pkNotTable n q w T₂) (!v₁)
    (simNotTable mA n w R₁) (simNotTable mA n w R₂))

private theorem cast_canonModInt {q : ℕ} (hq : 1 ≤ q) (z : ℤ) :
    ((canonModInt q z : ℤ) : ZMod q) = (z : ZMod q) := by
  simpa only [canonModInt, Int.cast_natCast] using cast_canonModNat hq z

private theorem natAbs_entry_tabulate_le {r c B : ℕ} {f : ℕ → ℕ → ℤ}
    (hf : ∀ i < r, ∀ j < c, (f i j).natAbs ≤ B) (i j : ℕ) :
    ((RowTable.tabulate r c f).entry i j).natAbs ≤ B := by
  by_cases hrc : i < r ∧ j < c
  · rw [RowTable.entry_tabulate_of_lt _ hrc.1 hrc.2]; exact hf i hrc.1 j hrc.2
  · have hwf := RowTable.wellFormed_tabulate r c f
    unfold RowTable.entry
    by_cases hi : i < r
    · have hi' : i < (RowTable.tabulate r c f).rows.length := by simpa [hwf.1] using hi
      have hlen : (RowTable.tabulate r c f).rows[i].length = c := by
        simpa using hwf.2 _ (List.getElem_mem hi')
      rw [List.getD_eq_getElem _ [] hi', List.getD_eq_default _ 0 (by omega)]; simp
    · have hr : (RowTable.tabulate r c f).rows.length = r := by simpa using hwf.1
      rw [List.getD_eq_default _ [] (by omega)]; simp

private theorem decompBitInt_eq_flatDecomp {n q w : ℕ} (hq : 1 ≤ q) (T : IntTable)
    (c j : Fin (n * w)) :
    decompBitInt q w T c.val j.val = flatDecomp q w (decodeModMatrix q T) c j := by
  have hw : w ≠ 0 := by intro hw0; subst hw0; exact Fin.elim0 (finProdFinEquiv.symm c).2
  have hdiv : c.val / w = (finProdFinEquiv.symm c).1.val := rfl
  have hmod : c.val % w = (finProdFinEquiv.symm c).2.val := rfl
  have hval : canonModNat q (T.entry (finProdFinEquiv.symm c).1.val j.val) =
      ((decodeModMatrix q T) (finProdFinEquiv.symm c).1 j).val :=
    canonModNat_eq_val_of_cast hq rfl
  simp only [decompBitInt, hw, ↓reduceIte, hdiv, hmod, hval, flatDecomp, gadgetDecompMatrixMod,
    gadgetDecompMod, scalarDecompMod, Nat.toNat_testBit]

private theorem decodeModMatrix_pkConstTable (n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q) (b : Bool) :
    decodeModMatrix (r := n) (c := n * w) q (pkConstTable n q w b) = pkConst n q w b := by
  ext i c
  simp only [decodeModMatrix, pkConstTable, RowTable.entry_tabulate_of_lt _ i.isLt c.isLt, pkConst]
  cases b <;> simp [cast_canonModInt hq, cast_flatGadgetEntryInt]

private theorem decodeModMatrix_pkNotTable (n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q) (T : IntTable) :
    decodeModMatrix (r := n) (c := n * w) q (pkNotTable n q w T) =
      pkNot n q w (decodeModMatrix q T) := by
  ext i c
  simp only [decodeModMatrix, pkNotTable, RowTable.entry_tabulate_of_lt _ i.isLt c.isLt,
    pkNot, _root_.Matrix.sub_apply, _root_.Matrix.neg_apply, cast_canonModInt hq, Int.cast_sub,
    Int.cast_neg, cast_flatGadgetEntryInt]

private theorem decodeModMatrix_pkAndTable (n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q)
    (T₁ T₂ : IntTable) :
    decodeModMatrix (r := n) (c := n * w) q (pkAndTable n q w T₁ T₂) =
      pkAnd (n := n) q w (decodeModMatrix q T₁) (decodeModMatrix q T₂) := by
  ext i j
  simp only [decodeModMatrix, pkAndTable, RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
    pkAnd, _root_.Matrix.neg_apply, _root_.Matrix.mul_apply, _root_.Matrix.map_apply,
    cast_canonModInt hq, Int.cast_neg, List.sum_map_range, Int.cast_sum, Int.cast_mul,
    decompBitInt_eq_flatDecomp hq]

private theorem decodeModVec_ctNotVec (n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q) (c : List ℕ) :
    decodeModVec (m := n * w) q (ctNotVec n q w c) =
      ctNot (n := n) (w := w) (decodeModVec q c) := by
  ext j
  have hj : j.val < (ctNotVec n q w c).length := by simp [ctNotVec]
  simp only [decodeModVec, ctNot, Pi.neg_apply, List.getD_eq_getElem _ _ hj]
  simp [ctNotVec, cast_canonModNat hq]

private theorem decodeModVec_ctAndVec (n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q) (T₂ : IntTable)
    (v₁ : Bool) (c₁ c₂ : List ℕ) :
    decodeModVec (m := n * w) q (ctAndVec n q w T₂ v₁ c₁ c₂) =
      ctAnd (n := n) q w (decodeModMatrix q T₂) v₁ (decodeModVec q c₁) (decodeModVec q c₂) := by
  ext j
  have hj : j.val < (ctAndVec n q w T₂ v₁ c₁ c₂).length := by simp [ctAndVec]
  simp only [decodeModVec, ctAnd, Pi.sub_apply, _root_.Matrix.vecMul, dotProduct,
    _root_.Matrix.map_apply, List.getD_eq_getElem _ _ hj]
  simp only [ctAndVec, List.getElem_map, List.getElem_range, cast_canonModNat hq, Int.cast_sub,
    List.sum_map_range, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    decompBitInt_eq_flatDecomp hq]
  cases v₁ <;> simp [decodeModVec]

private theorem decodeIntMatrix_simNotTable (mA n w : ℕ) (R : IntTable) :
    decodeIntMatrix (r := mA) (c := n * w) (simNotTable mA n w R) =
      simNot (mA := mA) (n := n) (w := w) (decodeIntMatrix R) := by
  ext r j; simp [decodeIntMatrix, simNotTable, simNot]

private theorem decodeIntMatrix_simAndTable (mA n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q) (T₂ : IntTable)
    (v₁ : Bool) (R₁ R₂ : IntTable) :
    decodeIntMatrix (r := mA) (c := n * w) (simAndTable mA n q w T₂ v₁ R₁ R₂) =
      simAnd (mA := mA) (n := n) q w (decodeModMatrix q T₂) v₁
        (decodeIntMatrix R₁) (decodeIntMatrix R₂) := by
  ext r j
  simp only [decodeIntMatrix, simAndTable, simAnd, RowTable.entry_tabulate_of_lt _ r.isLt j.isLt,
    _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, List.sum_map_range,
    decompBitInt_eq_flatDecomp hq]
  cases v₁ <;> simp [decodeIntMatrix]

/-! ### 5. Executable evaluators via `evalCode` and semantic bridges -/

private structure CtWire where
  val : Bool
  pk : IntTable
  ct : List ℕ

private structure SimWire where
  val : Bool
  pk : IntTable
  sim : IntTable

private def pkExecInterp (n q w : ℕ) : Interpretation Boolean.signature IntTable
  | .const b, _ => pkConstTable n q w b
  | .not, f => pkNotTable n q w (f 0)
  | .and, f => pkAndTable n q w (f 0) (f 1)
  | .or, f => pkOrTable n q w (f 0) (f 1)

private def ctExecInterp (n q w : ℕ) : Interpretation Boolean.signature CtWire
  | .const b, _ => ⟨b, pkConstTable n q w b, ctZeroVec (n * w)⟩
  | .not, f => ⟨!(f 0).val, pkNotTable n q w (f 0).pk, ctNotVec n q w (f 0).ct⟩
  | .and, f => ⟨(f 0).val && (f 1).val, pkAndTable n q w (f 0).pk (f 1).pk,
      ctAndVec n q w (f 1).pk (f 0).val (f 0).ct (f 1).ct⟩
  | .or, f => ⟨(f 0).val || (f 1).val, pkOrTable n q w (f 0).pk (f 1).pk,
      ctOrVec n q w (f 1).pk (f 0).val (f 0).ct (f 1).ct⟩

private def simExecInterp (mA n q w : ℕ) : Interpretation Boolean.signature SimWire
  | .const b, _ => ⟨b, pkConstTable n q w b, simZeroTable mA (n * w)⟩
  | .not, f => ⟨!(f 0).val, pkNotTable n q w (f 0).pk, simNotTable mA n w (f 0).sim⟩
  | .and, f => ⟨(f 0).val && (f 1).val, pkAndTable n q w (f 0).pk (f 1).pk,
      simAndTable mA n q w (f 1).pk (f 0).val (f 0).sim (f 1).sim⟩
  | .or, f => ⟨(f 0).val || (f 1).val, pkOrTable n q w (f 0).pk (f 1).pk,
      simOrTable mA n q w (f 1).pk (f 0).val (f 0).sim (f 1).sim⟩

/-- Framing encoding for lists of `IntTable`s. -/
abbrev tableListEnc : List IntTable ↪ List Bool := encList IntTable.enc
/-- Framing encoding for lists of binary-encoded natural vectors. -/
abbrev modVecListEnc : List (List ℕ) ↪ List Bool := encList (encList encNat)
/-- Binary encoding for single-output De Morgan circuits. -/
abbrev boolCircuit1Enc : (Σ ℓ, Circuit Boolean.signature ℓ 1) ↪ List Bool := Boolean.encCircuit 1

/-- Runtime input bundle for `evalPkExec`. -/
structure EvalPkInput where
  /-- Modulus `q` (binary). -/
  modulus : ℕ
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Input public matrices `B_0, ..., B_{ℓ - 1}` as `IntTable`s. -/
  initPks : List IntTable
  /-- De Morgan Boolean circuit `C` with single output wire. -/
  circuit : Σ ℓ, Circuit Boolean.signature ℓ 1

namespace EvalPkInput
/-- Framing encoding of `EvalPkInput`. -/
enc_structure enc : EvalPkInput where
  modulus : encNat, n : encUnary, width : encUnary,
  initPks : tableListEnc, circuit : boolCircuit1Enc
end EvalPkInput

open scoped EvalPkInput

/-- Runtime input bundle for `evalCtExec`. -/
structure EvalCtInput where
  /-- Modulus `q` (binary). -/
  modulus : ℕ
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Input public matrices `B_0, ..., B_{ℓ - 1}` as `IntTable`s. -/
  initPks : List IntTable
  /-- Attribute bit string `x`. -/
  attrs : List Bool
  /-- Input ciphertext vectors `c_0, ..., c_{ℓ - 1}` as canonical residue lists. -/
  initCts : List (List ℕ)
  /-- De Morgan Boolean circuit `C` with single output wire. -/
  circuit : Σ ℓ, Circuit Boolean.signature ℓ 1

namespace EvalCtInput
/-- Framing encoding of `EvalCtInput`. -/
enc_structure enc : EvalCtInput where
  modulus : encNat, n : encUnary, width : encUnary,
  initPks : tableListEnc, attrs : encBits,
  initCts : modVecListEnc, circuit : boolCircuit1Enc
end EvalCtInput

open scoped EvalCtInput

/-- Runtime input bundle for `evalSimExec`. -/
structure EvalSimInput where
  /-- Modulus `q` (binary). -/
  modulus : ℕ
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Row count `mA = mbar + n * w` of the trapdoor matrices `R_i` (unary). -/
  mA : ℕ
  /-- Input public matrices `B_0, ..., B_{ℓ - 1}` as `IntTable`s. -/
  initPks : List IntTable
  /-- Challenge attribute bit string `x^*`. -/
  attrs : List Bool
  /-- Input integer trapdoor matrices `R_0, ..., R_{ℓ - 1}` as `IntTable`s. -/
  initSims : List IntTable
  /-- De Morgan Boolean circuit `C` with single output wire. -/
  circuit : Σ ℓ, Circuit Boolean.signature ℓ 1

namespace EvalSimInput
/-- Framing encoding of `EvalSimInput`. -/
enc_structure enc : EvalSimInput where
  modulus : encNat, n : encUnary, width : encUnary, mA : encUnary,
  initPks : tableListEnc, attrs : encBits,
  initSims : tableListEnc, circuit : boolCircuit1Enc
end EvalSimInput

open scoped EvalSimInput

/-- Executable polynomial-time BGG+14 public-matrix evaluator `Eval_pk`. -/
def evalPkExec (inp : EvalPkInput) : IntTable :=
  let init := (List.range inp.circuit.1).map fun i =>
    normModTable inp.n (inp.n * inp.width) inp.modulus (inp.initPks.getD i emptyIntTable)
  let trace := evalCode (pkExecInterp inp.n inp.modulus inp.width) emptyIntTable init
    inp.circuit.2.code.1
  trace.getD (inp.circuit.2.code.2.getD 0 0) emptyIntTable

/-- Executable polynomial-time BGG+14 ciphertext evaluator `Eval_ct`. -/
def evalCtExec (inp : EvalCtInput) : List ℕ :=
  let d : CtWire := ⟨false, emptyIntTable, []⟩
  let init := (List.range inp.circuit.1).map fun i =>
    ⟨inp.attrs.getD i false,
      normModTable inp.n (inp.n * inp.width) inp.modulus (inp.initPks.getD i emptyIntTable),
      normModVec (inp.n * inp.width) inp.modulus (inp.initCts.getD i [])⟩
  let trace := evalCode (ctExecInterp inp.n inp.modulus inp.width) d init inp.circuit.2.code.1
  (trace.getD (inp.circuit.2.code.2.getD 0 0) d).ct

/-- Executable polynomial-time BGG+14 simulation trapdoor evaluator `Eval_sim`. -/
def evalSimExec (inp : EvalSimInput) : IntTable :=
  let d : SimWire := ⟨false, emptyIntTable, emptyIntTable⟩
  let init := (List.range inp.circuit.1).map fun i =>
    ⟨inp.attrs.getD i false,
      normModTable inp.n (inp.n * inp.width) inp.modulus (inp.initPks.getD i emptyIntTable),
      normIntTable inp.mA (inp.n * inp.width) (inp.initSims.getD i emptyIntTable)⟩
  let trace := evalCode (simExecInterp inp.mA inp.n inp.modulus inp.width) d init
    inp.circuit.2.code.1
  (trace.getD (inp.circuit.2.code.2.getD 0 0) d).sim

private theorem code_output_zero {σ : Signature} {ℓ : ℕ} (C : Circuit σ ℓ 1) :
    C.code.2.getD 0 0 = (C.outputs 0).toNat := by
  simp [Circuit.code, List.getD_eq_getElem?_getD]

private theorem evalPkExec_eq_eval (inp : EvalPkInput) :
    evalPkExec inp = inp.circuit.2.eval (pkExecInterp inp.n inp.modulus inp.width)
      (fun i => normModTable inp.n (inp.n * inp.width) inp.modulus
        (inp.initPks.getD i.val emptyIntTable)) 0 := by
  unfold evalPkExec; rw [List.map_range_eq_ofFn, code_output_zero, ← Circuit.eval_eq_getD]

private theorem evalCtExec_eq_eval (inp : EvalCtInput) :
    evalCtExec inp = (inp.circuit.2.eval (ctExecInterp inp.n inp.modulus inp.width)
      (fun i => ⟨inp.attrs.getD i.val false,
        normModTable inp.n (inp.n * inp.width) inp.modulus (inp.initPks.getD i.val emptyIntTable),
        normModVec (inp.n * inp.width) inp.modulus (inp.initCts.getD i.val [])⟩) 0).ct := by
  unfold evalCtExec; dsimp only
  rw [List.map_range_eq_ofFn, code_output_zero, ← Circuit.eval_eq_getD]

private theorem evalSimExec_eq_eval (inp : EvalSimInput) :
    evalSimExec inp = (inp.circuit.2.eval (simExecInterp inp.mA inp.n inp.modulus inp.width)
      (fun i => ⟨inp.attrs.getD i.val false,
        normModTable inp.n (inp.n * inp.width) inp.modulus (inp.initPks.getD i.val emptyIntTable),
        normIntTable inp.mA (inp.n * inp.width) (inp.initSims.getD i.val emptyIntTable)⟩)
      0).sim := by
  unfold evalSimExec; dsimp only
  rw [List.map_range_eq_ofFn, code_output_zero, ← Circuit.eval_eq_getD]

private structure TableBounded (r c B : ℕ) (T : IntTable) : Prop where
  wf : T.WellFormed
  rows : T.numRows = r
  cols : T.numCols = c
  entry_le : ∀ i j, (T.entry i j).natAbs ≤ B

private theorem tableBounded_tabulate {r c B : ℕ} {f : ℕ → ℕ → ℤ}
    (hf : ∀ i < r, ∀ j < c, (f i j).natAbs ≤ B) :
    TableBounded r c B (RowTable.tabulate r c f) :=
  ⟨RowTable.wellFormed_tabulate r c f, rfl, rfl, natAbs_entry_tabulate_le hf⟩

private theorem TableBounded.length_enc_le {r c B : ℕ} {T : IntTable}
    (h : TableBounded r c B T) :
    (IntTable.enc T).length ≤ tableMaxLen r c (B.size + 1) := by
  have hle := IntTable.length_enc_le h.wf fun i _ j _ => by
    rw [length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le_size (h.entry_le i j)) 1
  rwa [h.rows, h.cols] at hle

private theorem TableBounded.length_enc_le_of_lt {r c B b : ℕ} {T : IntTable}
    (h : TableBounded r c B T) (hb : B < 2 ^ b) :
    (IntTable.enc T).length ≤ tableMaxLen r c (b + 1) :=
  h.length_enc_le.trans (by
    unfold tableMaxLen
    have : B.size ≤ b := Nat.size_le.mpr hb
    gcongr)

private theorem pkExec_tableBounded (n q w : ℕ) (op : Boolean.Op)
    (f : Fin (Boolean.signature.Arity op) → IntTable) :
    TableBounded n (n * w) q (pkExecInterp n q w op f) := by
  cases op with
  | const b =>
    exact tableBounded_tabulate fun _ _ _ _ => by cases b <;> simp [canonModInt, canonModNat_le]
  | not | and | or =>
    exact tableBounded_tabulate fun _ _ _ _ => by simpa [canonModInt] using canonModNat_le q _

private theorem decodeModMatrix_norm_init {ℓ n q w : ℕ} (hq : 1 ≤ q)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (i : Fin ℓ) :
    decodeModMatrix q (normModTable n (n * w) q
      ((List.ofFn fun k => encodeModMatrix (B k)).getD i.val emptyIntTable)) = B i := by
  have : NeZero q := ⟨by omega⟩
  ext r c
  have hi : i.val < (List.ofFn fun k => encodeModMatrix (B k)).length := by simp
  rw [decodeModMatrix, normModTable, RowTable.entry_tabulate_of_lt _ r.isLt c.isLt,
    List.getD_eq_getElem _ _ hi]
  simp [encodeModMatrix, cast_canonModInt hq]

private theorem decodeModMatrix_pkExecInterp (n : ℕ) {q : ℕ} (w : ℕ) (hq : 1 ≤ q)
    (op : Boolean.Op) (f : Fin (Boolean.signature.Arity op) → IntTable)
    (g : Fin (Boolean.signature.Arity op) → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (hfg : ∀ a, decodeModMatrix (r := n) (c := n * w) q (f a) = g a) :
    decodeModMatrix (r := n) (c := n * w) q (pkExecInterp n q w op f) = pkInterp n q w op g := by
  cases op with
  | const b => exact decodeModMatrix_pkConstTable n w hq b
  | not => simpa [pkExecInterp, pkInterp, hfg 0] using decodeModMatrix_pkNotTable n w hq (f 0)
  | and => simpa [pkExecInterp, pkInterp, hfg 0, hfg 1] using
      decodeModMatrix_pkAndTable n w hq (f 0) (f 1)
  | or => simp only [pkExecInterp, pkInterp, pkOrTable, pkOr, decodeModMatrix_pkNotTable n w hq,
      decodeModMatrix_pkAndTable n w hq, hfg 0, hfg 1]

/-- Exact semantic bridge for `evalPkExec`: decoding its output recovers `evalPk q w B C`. -/
theorem decodeModMatrix_evalPkExec {ℓ n q w : ℕ} (hq : 1 ≤ q)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) :
    decodeModMatrix q (evalPkExec ⟨q, n, w, List.ofFn fun i => encodeModMatrix (B i), ⟨ℓ, C⟩⟩) =
      evalPk q w B C := by
  rw [evalPkExec_eq_eval, evalPk]
  exact Circuit.eval_rel (pkExecInterp n q w) (pkInterp n q w)
    (fun T M => decodeModMatrix (r := n) (c := n * w) q T = M)
    (decodeModMatrix_pkExecInterp n w hq) C _ B (decodeModMatrix_norm_init hq B) 0

/-- Exact semantic bridge for `evalCtExec`: decoding its output recovers `evalCt q w B C x c`. -/
theorem decodeModVec_evalCtExec {ℓ n q w : ℕ} (hq : 1 ≤ q)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (c : Fin ℓ → Fin (n * w) → ZMod q) :
    decodeModVec q (evalCtExec ⟨q, n, w, List.ofFn fun i => encodeModMatrix (B i),
      List.ofFn x, List.ofFn fun i => encodeModVec (c i), ⟨ℓ, C⟩⟩) =
      evalCt q w B C x c := by
  have : NeZero q := ⟨by omega⟩
  rw [evalCtExec_eq_eval, evalCt]
  refine (Circuit.eval_rel (ctExecInterp n q w) (ctInterp n q w)
    (fun u v => u.val = v.val ∧ decodeModMatrix (r := n) (c := n * w) q u.pk = v.pk ∧
      decodeModVec (m := n * w) q u.ct = v.payload) (fun op f g hfg => by
      have hpk : decodeModMatrix (r := n) (c := n * w) q (ctExecInterp n q w op f).pk =
          (ctInterp n q w op g).pk := by
        have h1 : (ctExecInterp n q w op f).pk = pkExecInterp n q w op (fun a => (f a).pk) := by
          cases op <;> rfl
        have h2 : (ctInterp n q w op g).pk = pkInterp n q w op (fun a => (g a).pk) := by
          cases op <;> rfl
        rw [h1, h2]; exact decodeModMatrix_pkExecInterp n w hq op _ _ fun a => (hfg a).2.1
      cases op with
      | const b =>
        refine ⟨rfl, hpk, ?_⟩
        ext j
        rw [ctExecInterp, ctInterp, decodeModVec,
          List.getD_eq_getElem _ _ (by simp [ctZeroVec] : j.val < (ctZeroVec (n * w)).length)]
        simp [ctZeroVec]
      | not =>
        exact ⟨by simp [ctExecInterp, ctInterp, (hfg 0).1], hpk,
          by simpa [ctExecInterp, ctInterp, (hfg 0).2.2] using
            decodeModVec_ctNotVec n w hq (f 0).ct⟩
      | and =>
        exact ⟨by simp [ctExecInterp, ctInterp, (hfg 0).1, (hfg 1).1], hpk,
          by simpa [ctExecInterp, ctInterp, (hfg 0).1, (hfg 1).2.1, (hfg 0).2.2, (hfg 1).2.2] using
            decodeModVec_ctAndVec n w hq (f 1).pk (f 0).val (f 0).ct (f 1).ct⟩
      | or =>
        exact ⟨by simp [ctExecInterp, ctInterp, (hfg 0).1, (hfg 1).1], hpk,
          by simp only [ctExecInterp, ctInterp, ctOrVec, ctOr, decodeModVec_ctNotVec n w hq,
            decodeModVec_ctAndVec n w hq, decodeModMatrix_pkNotTable n w hq,
            (hfg 0).1, (hfg 1).2.1, (hfg 0).2.2, (hfg 1).2.2]⟩)
    C _ (fun i => ⟨x i, B i, c i⟩) (fun i =>
      ⟨by rw [List.getD_eq_getElem _ _ (by simp : i.val < (List.ofFn x).length)]; simp,
        decodeModMatrix_norm_init hq B i, by
          ext k
          have hi : i.val < (List.ofFn fun j => encodeModVec (c j)).length := by simp
          have hk : k.val < (List.ofFn fun r : Fin (n * w) => (c i r).val).length := by simp
          rw [decodeModVec, List.getD_eq_getElem _ _ (by simp [normModVec] : k.val < _)]
          simp only [normModVec, List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hi]
          simp only [List.getElem_ofFn, encodeModVec]
          rw [List.getD_eq_getElem _ _ hk]
          simp [cast_canonModNat hq]⟩) 0).2.2

/-- Exact semantic bridge for `evalSimExec`: decoding its output recovers `evalSim q w B C x R`. -/
theorem decodeIntMatrix_evalSimExec {ℓ mA n q w : ℕ} (hq : 1 ≤ q)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (R : Fin ℓ → _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    decodeIntMatrix (evalSimExec ⟨q, n, w, mA, List.ofFn fun i => encodeModMatrix (B i),
      List.ofFn x, List.ofFn fun i => RowTable.ofMatrix (R i), ⟨ℓ, C⟩⟩) =
      evalSim q w B C x R := by
  rw [evalSimExec_eq_eval, evalSim]
  refine (Circuit.eval_rel (simExecInterp mA n q w) (simInterp mA n q w)
    (fun u v => u.val = v.val ∧ decodeModMatrix (r := n) (c := n * w) q u.pk = v.pk ∧
      decodeIntMatrix (r := mA) (c := n * w) u.sim = v.payload) (fun op f g hfg => by
      have hpk : decodeModMatrix (r := n) (c := n * w) q (simExecInterp mA n q w op f).pk =
          (simInterp mA n q w op g).pk := by
        have h1 : (simExecInterp mA n q w op f).pk = pkExecInterp n q w op (fun a => (f a).pk) := by
          cases op <;> rfl
        have h2 : (simInterp mA n q w op g).pk = pkInterp n q w op (fun a => (g a).pk) := by
          cases op <;> rfl
        rw [h1, h2]; exact decodeModMatrix_pkExecInterp n w hq op _ _ fun a => (hfg a).2.1
      cases op with
      | const b =>
        refine ⟨rfl, hpk, ?_⟩
        ext r k; simp [simExecInterp, simInterp, decodeIntMatrix, simZeroTable]
      | not =>
        exact ⟨by simp [simExecInterp, simInterp, (hfg 0).1], hpk,
          by simpa [simExecInterp, simInterp, (hfg 0).2.2] using
            decodeIntMatrix_simNotTable mA n w (f 0).sim⟩
      | and =>
        exact ⟨by simp [simExecInterp, simInterp, (hfg 0).1, (hfg 1).1], hpk,
          by simpa [simExecInterp, simInterp, (hfg 0).1, (hfg 1).2.1,
              (hfg 0).2.2, (hfg 1).2.2] using
            decodeIntMatrix_simAndTable mA n w hq (f 1).pk (f 0).val (f 0).sim (f 1).sim⟩
      | or =>
        exact ⟨by simp [simExecInterp, simInterp, (hfg 0).1, (hfg 1).1], hpk,
          by simp only [simExecInterp, simInterp, simOrTable, simOr,
            decodeIntMatrix_simNotTable mA n w, decodeIntMatrix_simAndTable mA n w hq,
            decodeModMatrix_pkNotTable n w hq, (hfg 0).1, (hfg 1).2.1, (hfg 0).2.2, (hfg 1).2.2]⟩)
    C _ (fun i => ⟨x i, B i, R i⟩) (fun i =>
      ⟨by rw [List.getD_eq_getElem _ _ (by simp : i.val < (List.ofFn x).length)]; simp,
        decodeModMatrix_norm_init hq B i, by
          ext r k
          simp only [decodeIntMatrix, normIntTable, RowTable.entry_tabulate_of_lt _ r.isLt k.isLt,
            List.getD_eq_getElem _ _
              (by simp : i.val < (List.ofFn fun j => RowTable.ofMatrix (R j)).length),
            List.getElem_ofFn, RowTable.entry_ofMatrix_of_lt _ r.isLt k.isLt]⟩) 0).2.2

/-! ### 6. Polynomial-time certificates for `evalPkExec`, `evalCtExec`, `evalSimExec` -/

section PolyTime

open ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool}

private structure PkPar where
  modulus : ℕ
  n : ℕ
  width : ℕ

private enc_structure pkParEnc : PkPar where
  modulus : encNat, n : encUnary, width : encUnary

private abbrev natListEnc : List ℕ ↪ List Bool := encList encNat

private enc_structure ctWireEnc : CtWire where
  val : encBool, pk : IntTable.enc, ct : natListEnc

private structure SimPar where
  modulus : ℕ
  n : ℕ
  width : ℕ
  mA : ℕ

private enc_structure simParEnc : SimPar where
  modulus : encNat, n : encUnary, width : encUnary, mA : encUnary

private enc_structure simWireEnc : SimWire where
  val : encBool, pk : IntTable.enc, sim : IntTable.enc

/-- Polynomial-time certificate for `canonModNat`. -/
@[fun_prop]
theorem computableInPolyTime_canonModNat {q : α → ℕ} {z : α → ℤ}
    (hq : ComputableInPolyTime q e encNat) (hz : ComputableInPolyTime z e encIntBin) :
    ComputableInPolyTime (fun x => canonModNat (q x) (z x)) e encNat := by
  polytime [canonModNat]

@[local fun_prop]
private theorem poly_canonModInt {q : α → ℕ} {z : α → ℤ}
    (hq : ComputableInPolyTime q e encNat) (hz : ComputableInPolyTime z e encIntBin) :
    ComputableInPolyTime (fun x => canonModInt (q x) (z x)) e encIntBin := by
  polytime [canonModInt]

/-- Polynomial-time certificate for `flatGadgetEntryInt`. -/
@[fun_prop]
theorem computableInPolyTime_flatGadgetEntryInt {w i c : α → ℕ}
    (hw : ComputableInPolyTime w e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun x => flatGadgetEntryInt (w x) (i x) (c x)) e encIntBin := by
  have hpow : ComputableInPolyTime (fun x => ((2 ^ (c x % w x) : ℕ) : ℤ)) e encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp (by polytime))
  polytime [flatGadgetEntryInt]

@[local fun_prop]
private theorem poly_decompBitInt {q w c j : α → ℕ} {T : α → IntTable}
    (hq : ComputableInPolyTime q e encNat) (hw : ComputableInPolyTime w e encUnary)
    (hT : ComputableInPolyTime T e IntTable.enc) (hc : ComputableInPolyTime c e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => decompBitInt (q x) (w x) (T x) (c x) (j x)) e encIntBin := by
  have hpow : ComputableInPolyTime (fun x => 2 ^ (c x % w x)) e encNat :=
    binary_two_pow.comp (by polytime)
  polytime [decompBitInt]

@[local fun_prop]
private theorem poly_pkConstTable {n q w : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime n e encUnary) (hq : ComputableInPolyTime q e encNat)
    (hw : ComputableInPolyTime w e encUnary) (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x => pkConstTable (n x) (q x) (w x) (b x)) e IntTable.enc := by
  polytime [pkConstTable, RowTable.tabulate]

@[local fun_prop]
private theorem poly_pkNotTable {n q w : α → ℕ} {T : α → IntTable}
    (hn : ComputableInPolyTime n e encUnary) (hq : ComputableInPolyTime q e encNat)
    (hw : ComputableInPolyTime w e encUnary) (hT : ComputableInPolyTime T e IntTable.enc) :
    ComputableInPolyTime (fun x => pkNotTable (n x) (q x) (w x) (T x)) e IntTable.enc := by
  polytime [pkNotTable, RowTable.tabulate]

@[local fun_prop]
private theorem poly_pkAndTable {n q w : α → ℕ} {T₁ T₂ : α → IntTable}
    (hn : ComputableInPolyTime n e encUnary) (hq : ComputableInPolyTime q e encNat)
    (hw : ComputableInPolyTime w e encUnary) (hT₁ : ComputableInPolyTime T₁ e IntTable.enc)
    (hT₂ : ComputableInPolyTime T₂ e IntTable.enc) :
    ComputableInPolyTime (fun x => pkAndTable (n x) (q x) (w x) (T₁ x) (T₂ x)) e IntTable.enc := by
  polytime [pkAndTable, RowTable.tabulate]

private theorem length_enc_ctExecInterp_le (n q w : ℕ) (op : Boolean.Op)
    (f : Fin (Boolean.signature.Arity op) → CtWire) :
    (ctWireEnc (ctExecInterp n q w op f)).length ≤
      3 + (2 * tableMaxLen n (n * w) (q.size + 1) + 1 +
        (n * w) * (2 * (q.size + 1) + 1)) := by
  have hpk : (IntTable.enc (ctExecInterp n q w op f).pk).length ≤
      tableMaxLen n (n * w) (q.size + 1) := by
    have heq : (ctExecInterp n q w op f).pk = pkExecInterp n q w op (fun a => (f a).pk) := by
      cases op <;> rfl
    rw [heq]; exact (pkExec_tableBounded n q w op _).length_enc_le
  have hct : (natListEnc (ctExecInterp n q w op f).ct).length ≤
      (n * w) * (2 * (q.size + 1) + 1) := by
    refine length_encList_le_mul encNat (by cases op <;> simp [ctExecInterp, ctZeroVec, ctNotVec,
      ctAndVec, ctOrVec]) fun x hx => ?_
    have hxle : x ≤ q := by
      cases op <;> simp only [ctExecInterp, ctZeroVec, ctNotVec, ctAndVec, ctOrVec,
        List.mem_map] at hx <;> rcases hx with ⟨_, _, rfl⟩
      · exact Nat.zero_le q
      · exact canonModNat_le q _
      · exact canonModNat_le q _
      · exact canonModNat_le q _
    have hmono := length_encNat_mono hxle
    rw [length_encNat_eq_size q] at hmono
    exact hmono.trans (Nat.le_succ _)
  have hbool : (encBool (ctExecInterp n q w op f).val).length = 1 := by
    cases (ctExecInterp n q w op f).val <;> rfl
  enc_len [ctWireEnc_apply, ctWireEncFields]

private theorem poly_gateArg {Par Wire : Type}
    {encPar : Par ↪ List Bool} {encWire : Wire ↪ List Bool} (d : Wire) (i : ℕ) :
    ComputableInPolyTime
      (fun p : (Par × List Wire) × (Boolean.Op × List ℕ) =>
        p.2.2[i]?.elim d (p.1.2.getD · d))
      (encProd (encProd encPar (encList encWire)) Boolean.encGate) encWire := by
  polytime

private theorem poly_evalCodeStep_of_branches {Par Wire : Type}
    {encPar : Par ↪ List Bool} {encWire : Wire ↪ List Bool}
    (interp : Par → Interpretation Boolean.signature Wire) (d : Wire)
    (hbranch : ∀ op : Boolean.Op,
      ComputableInPolyTime
        (fun p : (Par × List Wire) × (Boolean.Op × List ℕ) =>
          interp p.1.1 op fun a => p.2.2[a.val]?.elim d (p.1.2.getD · d))
        (encProd (encProd encPar (encList encWire)) Boolean.encGate) encWire) :
    ComputableInPolyTime
      (fun p : (Par × List Wire) × (Boolean.Op × List ℕ) =>
        evalCodeStep (interp p.1.1) d (p.1.2, p.2))
      (encProd (encProd encPar (encList encWire)) Boolean.encGate) (encList encWire) := by
  have hval := finite_cases (tagEncoding := Boolean.encOp)
    (branch := fun op (p : (Par × List Wire) × (Boolean.Op × List ℕ)) =>
      interp p.1.1 op fun a => p.2.2[a.val]?.elim d (p.1.2.getD · d))
    (by polytime : ComputableInPolyTime
      (fun p : (Par × List Wire) × (Boolean.Op × List ℕ) => p.2.1)
      (encProd (encProd encPar (encList encWire)) Boolean.encGate) Boolean.encOp) hbranch
  polytime [evalCodeStep]

private theorem poly_evalCode_bounded_growth {Inp Par Wire : Type}
    {encInp : Inp ↪ List Bool} {encPar : Par ↪ List Bool} {encWire : Wire ↪ List Bool}
    (par : Inp → Par) (gates : Inp → List (Boolean.Op × List ℕ)) (init : Inp → List Wire)
    (interp : Par → Interpretation Boolean.signature Wire) (d : Wire) (bound : Inp → ℕ)
    (hpar : ComputableInPolyTime par encInp encPar)
    (hgates : ComputableInPolyTime gates encInp (encList Boolean.encGate))
    (hinit : ComputableInPolyTime init encInp (encList encWire))
    (hbranch : ∀ op : Boolean.Op,
      ComputableInPolyTime
        (fun p : (Par × List Wire) × (Boolean.Op × List ℕ) =>
          interp p.1.1 op fun a => p.2.2[a.val]?.elim d (p.1.2.getD · d))
        (encProd (encProd encPar (encList encWire)) Boolean.encGate) encWire)
    (hbound_pb : PolyBounded (fun x => (encInp x).length) bound)
    (hbound : ∀ x op f, (encWire (interp (par x) op f)).length ≤ bound x) :
    ComputableInPolyTime
      (fun x => evalCode (interp (par x)) d (init x) (gates x)) encInp (encList encWire) := by
  have hgrowth_pb : PolyBounded (fun x => (encInp x).length) (fun x => 2 * bound x + 1) := by
    growth_poly
  exact foldlWith_of_bounded_growth (encA := Boolean.encGate)
    (step := fun p st gate => evalCodeStep (interp p) d (st, gate))
    hpar hgates hinit (poly_evalCodeStep_of_branches interp d hbranch) hgrowth_pb
      fun x st gate _ => by
      dsimp only
      simp only [evalCodeStep, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, length_delimit]
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (hbound x gate.1 _)) 1) _

/-- Unconditional polynomial-time certificate for `evalPkExec`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_evalPkExec :
    ComputableInPolyTime evalPkExec EvalPkInput.enc IntTable.enc := by
  have hparts := (Boolean.computableInPolyTime_arity_code 1).comp
    (by polytime : ComputableInPolyTime (fun x : EvalPkInput => x.circuit)
      EvalPkInput.enc (Boolean.encCircuit 1))
  have htrace := poly_evalCode_bounded_growth
    (encPar := pkParEnc) (encWire := IntTable.enc)
    (par := fun x : EvalPkInput => PkPar.mk x.modulus x.n x.width)
    (gates := fun x => x.circuit.2.code.1)
    (init := fun x => (List.range x.circuit.1).map fun i =>
      normModTable x.n (x.n * x.width) x.modulus (x.initPks.getD i emptyIntTable))
    (interp := fun par => pkExecInterp par.n par.modulus par.width) emptyIntTable
    (bound := fun x => tableMaxLen x.n (x.n * x.width) (x.modulus.size + 1))
    (by polytime) hparts.snd'.fst'
    (listTabulate hparts.fst' (by polytime [normModTable, RowTable.tabulate]))
    (fun op => by
      have ha0 := poly_gateArg (encPar := pkParEnc) (encWire := IntTable.enc) emptyIntTable 0
      have ha1 := poly_gateArg (encPar := pkParEnc) (encWire := IntTable.enc) emptyIntTable 1
      cases op <;> polytime [pkExecInterp, pkOrTable])
    (by simp only [← length_encNat_eq_size]; growth_poly [tableMaxLen])
    (fun x op f => (pkExec_tableBounded x.n x.modulus x.width op f).length_enc_le)
  exact listGetD_binary (encA := IntTable.enc) emptyIntTable htrace
    (listGetD_binary (encA := encNat) 0 hparts.snd'.snd' (const 0))

/-- Unconditional polynomial-time certificate for `evalCtExec`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_evalCtExec :
    ComputableInPolyTime evalCtExec EvalCtInput.enc (encList encNat) := by
  let d : CtWire := ⟨false, emptyIntTable, []⟩
  have hparts := (Boolean.computableInPolyTime_arity_code 1).comp
    (by polytime : ComputableInPolyTime (fun x : EvalCtInput => x.circuit)
      EvalCtInput.enc (Boolean.encCircuit 1))
  have htrace := poly_evalCode_bounded_growth
    (encPar := pkParEnc) (encWire := ctWireEnc)
    (par := fun x : EvalCtInput => PkPar.mk x.modulus x.n x.width)
    (gates := fun x => x.circuit.2.code.1)
    (init := fun x => (List.range x.circuit.1).map fun i =>
      CtWire.mk (x.attrs.getD i false)
        (normModTable x.n (x.n * x.width) x.modulus (x.initPks.getD i emptyIntTable))
        (normModVec (x.n * x.width) x.modulus (x.initCts.getD i [])))
    (interp := fun par => ctExecInterp par.n par.modulus par.width) d
    (bound := fun x => 3 + (2 * tableMaxLen x.n (x.n * x.width) (x.modulus.size + 1) + 1 +
      (x.n * x.width) * (2 * (x.modulus.size + 1) + 1)))
    (by polytime) hparts.snd'.fst'
    (listTabulate hparts.fst' (by polytime [normModTable, normModVec, RowTable.tabulate]))
    (fun op => by
      have ha0 := poly_gateArg (encPar := pkParEnc) (encWire := ctWireEnc) d 0
      have ha1 := poly_gateArg (encPar := pkParEnc) (encWire := ctWireEnc) d 1
      cases op <;> polytime [ctExecInterp, pkOrTable, ctOrVec, ctAndVec, ctNotVec, ctZeroVec])
    (by simp only [← length_encNat_eq_size]; growth_poly [tableMaxLen])
    (fun x op f => length_enc_ctExecInterp_le x.n x.modulus x.width op f)
  exact ctWireEnc_ct_polyTime (listGetD_binary (encA := ctWireEnc) d htrace
    (listGetD_binary (encA := encNat) 0 hparts.snd'.snd' (const 0)))

private def simTraceInv (x : EvalSimInput) (pre : List (Boolean.Op × List ℕ))
    (st : List SimWire) : Prop :=
  st.length = x.circuit.1 + pre.length ∧
    ∀ u ∈ st, TableBounded x.n (x.n * x.width) x.modulus u.pk ∧
      TableBounded x.mA (x.n * x.width)
        ((x.n * x.width + 1) ^ pre.length * 2 ^ (EvalSimInput.enc x).length) u.sim

private theorem simStep_tableBounded {mA n q w B : ℕ} (op : Boolean.Op)
    (f : Fin (Boolean.signature.Arity op) → SimWire)
    (hf : ∀ a r j, ((f a).sim.entry r j).natAbs ≤ B) :
    TableBounded n (n * w) q (simExecInterp mA n q w op f).pk ∧
      TableBounded mA (n * w) ((n * w + 1) * B) (simExecInterp mA n q w op f).sim := by
  refine ⟨(show (simExecInterp mA n q w op f).pk = pkExecInterp n q w op (fun a => (f a).pk) by
    cases op <;> rfl) ▸ pkExec_tableBounded n q w op _, ?_⟩
  have hAnd {R₁ R₂ : IntTable} (T₂ : IntTable) (v₁ : Bool)
      (h₁ : ∀ r k, (R₁.entry r k).natAbs ≤ B) (h₂ : ∀ r k, (R₂.entry r k).natAbs ≤ B) :
      TableBounded mA (n * w) ((n * w + 1) * B) (simAndTable mA n q w T₂ v₁ R₁ R₂) :=
    tableBounded_tabulate fun i _ l _ => by
      rw [List.sum_map_range]
      exact natAbs_sub_dotProduct_binary_le (by cases v₁ <;> simp [h₂ i l]) (fun k => h₁ i k.val)
        fun k => by
          simp only [decompBitInt, apply_ite Int.natAbs, Int.natAbs_zero, Int.natAbs_natCast]
          split_ifs <;> omega
  have hNot {B' : ℕ} {R : IntTable} (hR : ∀ r k, (R.entry r k).natAbs ≤ B') :
      TableBounded mA (n * w) B' (simNotTable mA n w R) :=
    tableBounded_tabulate fun i _ l _ => by simpa using hR i l
  cases op with
  | const b => exact tableBounded_tabulate fun _ _ _ _ => by simp
  | not => exact hNot fun r j => (hf 0 r j).trans (Nat.le_mul_of_pos_left B (Nat.succ_pos _))
  | and => exact hAnd _ _ (hf 0) (hf 1)
  | or => exact hNot (hAnd _ _ (hNot (hf 0)).entry_le (hNot (hf 1)).entry_le).entry_le

private def simTraceBound (x : EvalSimInput) : ℕ :=
  (2 * (EvalSimInput.enc x).length) * (2 * (3 +
    (2 * tableMaxLen x.n (x.n * x.width) ((encNat x.modulus).length + 1) + 1 +
      tableMaxLen x.mA (x.n * x.width)
        ((EvalSimInput.enc x).length * (x.n * x.width + 1) +
          (EvalSimInput.enc x).length + 1 + 1))) + 1)

private theorem simTraceInv_step (x : EvalSimInput) (pre : List (Boolean.Op × List ℕ))
    (st : List SimWire) (gate : Boolean.Op × List ℕ) (hinv : simTraceInv x pre st) :
    simTraceInv x (pre ++ [gate])
      (evalCodeStep (simExecInterp x.mA x.n x.modulus x.width)
        ⟨false, emptyIntTable, emptyIntTable⟩ (st, gate)) := by
  refine ⟨by simp [evalCodeStep, hinv.1, Nat.add_assoc], fun u hu => ?_⟩
  rw [List.length_append, List.length_singleton, pow_succ', mul_assoc]
  rcases List.mem_append.mp hu with hu | hu
  · exact ⟨(hinv.2 u hu).1, (hinv.2 u hu).2.wf, (hinv.2 u hu).2.rows, (hinv.2 u hu).2.cols,
      fun r j => ((hinv.2 u hu).2.entry_le r j).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  · rw [List.mem_singleton.mp hu]
    refine simStep_tableBounded gate.1 _ fun a r j => ?_
    rcases gate.2[a.val]? with _ | idx
    · simp [emptyIntTable, RowTable.entry]
    · rcases lt_or_ge idx st.length with hidx | hidx
      · simpa [List.getElem?_eq_getElem hidx] using
          (hinv.2 _ (List.getElem_mem hidx)).2.entry_le r j
      · simp [List.getElem?_eq_none hidx, emptyIntTable, RowTable.entry]

private theorem simTraceInv_enc_bound (x : EvalSimInput) (pre : List (Boolean.Op × List ℕ))
    (st : List SimWire) (hpre : pre <+: x.circuit.2.code.1) (hinv : simTraceInv x pre st) :
    (encList simWireEnc st).length ≤ simTraceBound x := by
  unfold simTraceBound
  set L := (EvalSimInput.enc x).length
  have hcirc : (Boolean.encCircuit 1 x.circuit).length ≤ L := by
    enc_len [L, EvalSimInput.enc_apply, EvalSimInput.encFields, boolCircuit1Enc]
  have h2 : pre.length ≤ L := hpre.length_le.trans <| (length_le_length_encList _ _).trans <|
    (length_le_encProd_left _ _ _).trans <| (length_le_encProd_right _ _ _).trans
      (Boolean.encCircuit_apply x.circuit ▸ hcirc)
  have hpow : (x.n * x.width + 1) ^ pre.length * 2 ^ L <
      2 ^ (L * (x.n * x.width + 1) + L + 1) :=
    (Nat.mul_le_mul_right (2 ^ L) <| (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans <|
      (Nat.pow_mul 2 _ _).symm.trans_le <| Nat.pow_le_pow_right two_pos <|
        mul_comm _ pre.length ▸ Nat.mul_le_mul_right (x.n * x.width + 1) h2).trans_lt
      (Nat.pow_add 2 (L * (x.n * x.width + 1)) L ▸
        Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))
  refine length_encList_le_mul simWireEnc
    (by linarith [hinv.1, Boolean.le_length_encCircuit x.circuit]) fun u hu => ?_
  have hpk := (length_encNat_eq_size x.modulus).symm ▸ (hinv.2 u hu).1.length_enc_le
  have hsim := (hinv.2 u hu).2.length_enc_le_of_lt hpow
  have hb : (encBool u.val).length = 1 := by cases u.val <;> rfl
  enc_len [simWireEnc_apply, simWireEncFields]

/-- Unconditional polynomial-time certificate for `evalSimExec`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_evalSimExec :
    ComputableInPolyTime evalSimExec EvalSimInput.enc IntTable.enc := by
  let d : SimWire := ⟨false, emptyIntTable, emptyIntTable⟩
  have hparts := (Boolean.computableInPolyTime_arity_code 1).comp
    (by polytime : ComputableInPolyTime (fun x : EvalSimInput => x.circuit) _ _)
  have hstep := poly_evalCodeStep_of_branches (encPar := simParEnc) (encWire := simWireEnc)
    (interp := fun par => simExecInterp par.mA par.n par.modulus par.width) d fun op => by
      have ha0 := poly_gateArg (encPar := simParEnc) (encWire := simWireEnc) d 0
      have ha1 := poly_gateArg (encPar := simParEnc) (encWire := simWireEnc) d 1
      cases op <;> polytime [simExecInterp, pkOrTable, simOrTable, simAndTable, simNotTable,
        simZeroTable, RowTable.tabulate]
  have htrace := (foldlWith_spec (encA := Boolean.encGate)
    (par := fun x : EvalSimInput => SimPar.mk x.modulus x.n x.width x.mA)
    (step := fun (par : SimPar) st gate =>
      evalCodeStep (simExecInterp par.mA par.n par.modulus par.width) d (st, gate))
    (by polytime) hparts.snd'.fst'
    (listTabulate (g := fun x i => SimWire.mk (x.attrs.getD i false)
      (normModTable x.n (x.n * x.width) x.modulus (x.initPks.getD i emptyIntTable))
      (normIntTable x.mA (x.n * x.width) (x.initSims.getD i emptyIntTable)))
      hparts.fst' (by polytime [normModTable, normIntTable, RowTable.tabulate]))
    hstep simTraceInv
    (fun x => ⟨by simp, fun u hu => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      have hsims : (encList IntTable.enc x.initSims).length ≤ (EvalSimInput.enc x).length := by
        enc_len [EvalSimInput.enc_apply, EvalSimInput.encFields, tableListEnc]
      refine ⟨tableBounded_tabulate fun _ _ _ _ => by simpa [canonModInt] using canonModNat_le _ _,
        tableBounded_tabulate fun r' _ j' _ => ?_⟩
      rcases lt_or_ge i x.initSims.length with hi | hi
      · simpa [List.getElem?_eq_getElem hi] using
          (IntTable.natAbs_entry_lt_two_pow_enc _ r' j').le.trans
            (Nat.pow_le_pow_right two_pos
              ((length_le_encList_of_mem IntTable.enc (List.getElem_mem hi)).trans hsims))
      · simp [List.getElem?_eq_none hi, emptyIntTable, RowTable.entry]⟩)
    (fun x pre st gate _ => simTraceInv_step x pre st gate)
    (by growth_poly [simTraceBound, tableMaxLen]) simTraceInv_enc_bound).1
  exact simWireEnc_sim_polyTime (listGetD_binary (encA := simWireEnc) d htrace
    (listGetD_binary (encA := encNat) 0 hparts.snd'.snd' (const 0)))

end PolyTime

end Cslib.Crypto.AdvancedEnc.BGG14
