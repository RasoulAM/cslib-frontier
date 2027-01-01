/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.FieldTheory.Finite.SubfieldBasis
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Complexity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Circuit.Complexity.Composition
import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
import CslibFrontier.Tactic.TotalDegree
import CslibFrontier.Tactic.UniformRelabel
import Cslib.Computability.Circuit.Boolean.Synthesis
import Mathlib.Algebra.CharP.Two -- shake: keep
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Umans low-degree extension, augmented LDE, and `q ^ d`-ary PRG interface

This module formalizes Sections 3-5 of Umans's optimal-seed pseudorandom generator construction
[Umans2003, pp. 9-15] over the subfield tower `Cslib.FieldTheory.Finite.SubfieldTower E h c d`:

1. **Non-standard low-degree extension** (`Cslib.Crypto.PRG.Umans.umansLDE`,
   [Umans2003, Theorem 8, p. 10]): given a truth table `x : Fin n → Bool` with `n < h ^ d`,
   `umansLDE T x : MvPolynomial (Fin d) T.Kq` interpolates `x i` at the `T.Khd`-grid point
   `T.coord (T.alpha ^ (T.r * i))` with total degree at most `d * (h - 1) ≤ d * h`. Using the
   finite-field Lagrange denominator identity `∏ u ≠ a, (a - u) = -1` (and `= 1` in
   characteristic `2`), evaluation is division-free (`eval_umansLDE`, `eval_umansLDE_of_charP_two`).
2. **Augmented low-degree extension** (`umansAugLDETuple`, `umansAugLDEVal`, `umansAugLDE`,
   [Umans2003, Definition 9 and Theorem 10, pp. 11-12]): composing `umansLDE T x` with the
   `T.Kq`-linear inverse Frobenius powers `T.sigmaInvPow j = σ ^ (-j)` gives a `d`-tuple of
   multivariate polynomials of total degree at most `d * (h - 1)` whose coordinate `0`
   interpolates `x` and whose evaluation intertwines `T.sigma` with `cyclicShift`
   (`umansAugLDEVal_sigma`). Mapping coordinate tuples back into `E` via any `T.Kq`-normal basis
   `hη : IsNormalBasisElem T.Kq η` gives `umansAugLDE T hη x : E → E` satisfying
   `umansAugLDE T hη x (T.sigma y) = T.sigma (umansAugLDE T hη x y)` (`umansAugLDE_sigma`).
3. **List-unpredictable `q`-ary PRG interface and index-symmetry reduction** (`IsQaryPRG`,
   `umansQaryPRG`, `umansQaryPRGBits`, [Umans2003, Definition 11 and Section 5-6, pp. 12-15]):
   `IsQaryPRG G ρ L w` generalizes Umans's Definition 11 by parameterizing the predictor list
   size `L : ℕ` explicitly (so downstream concatenated RS o Hadamard list codes with list size
   `4 * M ^ 3` fit directly) and using `≤ ρ` to match `Cslib.Crypto.PRG.Generator.Secure`. For
   `umansQaryPRG T x m y k = umansAugLDEVal T x (T.alpha ^ (k + 1) * y)`, any `i`-th-element
   list-predictor reduces via `y ↦ α ^ (m - 1 - i) * y` and zero-gate input rewiring to a
   last-element predictor with identical success probability and circuit size
   (`exists_last_predictor_of_predictor`, `isQaryPRG_umansQaryPRGBits_iff_last`).

## Main definitions

* `Cslib.Crypto.PRG.Umans.umansLDE`: non-standard `d`-variate LDE over `T.Kq` [Umans2003, Thm 8].
* `Cslib.Crypto.PRG.Umans.umansAugLDETuple`: `d`-tuple of multivariate polynomials forming the
  coordinate-tuple augmented LDE [Umans2003, Def 9 & Thm 10].
* `Cslib.Crypto.PRG.Umans.umansAugLDEVal`: coordinate-tuple evaluation `E → (Fin d → T.Kq)`.
* `Cslib.Crypto.PRG.Umans.umansAugLDE`: normal-basis augmented LDE `E → E`.
* `Cslib.Crypto.PRG.Umans.qaryPrefix`, `Cslib.Crypto.PRG.Umans.qaryPredictProb`,
  `Cslib.Crypto.PRG.Umans.IsQaryPRG`: explicit-list-size `ρ`-`q`-ary PRG predicate
  [Umans2003, Def 11].
* `Cslib.Crypto.PRG.Umans.umansQaryPRG`, `Cslib.Crypto.PRG.Umans.umansQaryPRGBits`: Umans's
  `q ^ d`-ary PRG over `E` and its bit-encoded form [Umans2003, Thm 14].

## Main results

* `Cslib.Crypto.PRG.Umans.totalDegree_umansLDE_le`,
  `Cslib.Crypto.PRG.Umans.eval_umansLDE_embed`: Umans Theorem 8 `(P1)` and `(P2)`
  [Umans2003, p. 10].
* `Cslib.Crypto.PRG.Umans.totalDegree_umansAugLDETuple_le`,
  `Cslib.Crypto.PRG.Umans.umansAugLDEVal_embed_zero`,
  `Cslib.Crypto.PRG.Umans.umansAugLDEVal_sigma`,
  `Cslib.Crypto.PRG.Umans.umansAugLDE_sigma`: Umans Theorem 10 `(Ptilde1)`-`(Ptilde3)`
  [Umans2003, pp. 11-12].
* `Cslib.Crypto.PRG.Umans.exists_last_predictor_of_predictor`,
  `Cslib.Crypto.PRG.Umans.isQaryPRG_umansQaryPRGBits_iff_last`: index-symmetry reduction from
  arbitrary-position to last-element predictors.

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Theorem 8 (p. 10),
  Definition 9 and Theorem 10 (pp. 11-12), Definition 11 (pp. 12-13), and Theorem 14 / Section 6
  (pp. 14-15) in author preprint `U02-final.ps`.
* Reuses `SubfieldBasis.lean` (and transitively finite-field foundations by The Tau Ceti
  contributors, Brandon Weeks, Nick L. Leppelmeier, Karn Seth, Jiahao Zhang, Edward Lockhart, and
  Samuel Schlesinger), `CslibFrontier/Foundations/Data/MvPolynomial/LinearSubstitution.lean`
  (Aviv Bar Natan and Samuel Schlesinger, transitively `Substitution.lean` and `Degrees.lean` by
  Samuel Schlesinger, lean-canny contributors, and Erik Demaine),
  `CslibFrontier/Foundations/Data/BitString/Block.lean` (Samuel Schlesinger),
  `CslibFrontier/Computability/Circuit/Complexity/Composition.lean` (Samuel Schlesinger),
  `CslibFrontier/Tactic/TotalDegree.lean` and `CslibFrontier/Tactic/UniformRelabel.lean`
  (Samuel Schlesinger), and upstream `Cslib.Computability.Circuit`.
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.FieldTheory.Finite Cslib.FieldTheory.OreStickelberger
open scoped BigOperators

section LDE

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-! ### 1. Umans non-standard low-degree extension (Theorem 8) -/

/-- Division-free univariate Lagrange axis factor `-∏ u ≠ a, (X_j - u)`. -/
private noncomputable def lagrangeAxis (T : SubfieldTower E h c d) (j : Fin d) (a : T.Kh) :
    MvPolynomial (Fin d) T.Kq :=
  letI : Fintype T.Kh := Fintype.ofFinite T.Kh
  letI : DecidableEq T.Kh := Classical.decEq _
  (-(∏ u ∈ Finset.univ.erase a,
    (MvPolynomial.X j - MvPolynomial.C (algebraMap T.Kh T.Kq u))))

/-- Multivariate Lagrange indicator polynomial for a grid point `v : Fin d → T.Kh`. -/
private noncomputable def lagrangeGrid (T : SubfieldTower E h c d) (v : Fin d → T.Kh) :
    MvPolynomial (Fin d) T.Kq :=
  ∏ j : Fin d, lagrangeAxis T j (v j)

private theorem eval_lagrangeAxis (T : SubfieldTower E h c d) [Fintype T.Kh] [DecidableEq T.Kh]
    (j : Fin d) (a : T.Kh) (v : Fin d → T.Kq) :
    MvPolynomial.eval v (lagrangeAxis T j a) =
      -(∏ u ∈ Finset.univ.erase a, (v j - algebraMap T.Kh T.Kq u)) := by
  unfold lagrangeAxis
  simp only [map_neg, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext u
  simp

private theorem eval_lagrangeAxis_Kh (T : SubfieldTower E h c d) [DecidableEq T.Kh]
    (j : Fin d) (a : T.Kh) (w : Fin d → T.Kh) :
    MvPolynomial.eval (fun k => algebraMap T.Kh T.Kq (w k)) (lagrangeAxis T j a) =
      if w j = a then 1 else 0 := by
  let : Fintype T.Kh := Fintype.ofFinite T.Kh
  rw [eval_lagrangeAxis]
  split_ifs with hwa
  · subst hwa
    have hmap : (∏ u ∈ Finset.univ.erase (w j),
        (algebraMap T.Kh T.Kq (w j) - algebraMap T.Kh T.Kq u)) =
        algebraMap T.Kh T.Kq (∏ u ∈ Finset.univ.erase (w j), (w j - u)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun _ _ => (map_sub _ _ _).symm
    rw [hmap, prod_sub_erase_eq_neg_one, map_neg, map_one, neg_neg]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ _⟩)
      (sub_self (algebraMap T.Kh T.Kq (w j))), neg_zero]

private theorem eval_lagrangeGrid_Kh (T : SubfieldTower E h c d) [DecidableEq T.Kh]
    (v w : Fin d → T.Kh) :
    MvPolynomial.eval (fun k => algebraMap T.Kh T.Kq (w k)) (lagrangeGrid T v) =
      if w = v then 1 else 0 := by
  simp only [lagrangeGrid, map_prod, eval_lagrangeAxis_Kh]
  split_ifs with hwv
  · subst hwv
    simp
  · have ⟨j, hj⟩ : ∃ j : Fin d, w j ≠ v j := Function.ne_iff.mp hwv
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem totalDegree_lagrangeAxis_le (T : SubfieldTower E h c d) (j : Fin d) (a : T.Kh) :
    (lagrangeAxis T j a).totalDegree ≤ h - 1 := by
  let : Fintype T.Kh := Fintype.ofFinite T.Kh
  let : DecidableEq T.Kh := Classical.decEq _
  have hcard : #(Finset.univ.erase a) = h - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      ← Nat.card_eq_fintype_card, T.card_Kh]
  total_degree [lagrangeAxis, hcard]

private theorem totalDegree_lagrangeGrid_le (T : SubfieldTower E h c d) (v : Fin d → T.Kh) :
    (lagrangeGrid T v).totalDegree ≤ d * (h - 1) := by
  have haxis : ∀ j : Fin d, (lagrangeAxis T j (v j)).totalDegree ≤ h - 1 :=
    fun j => totalDegree_lagrangeAxis_le T j (v j)
  total_degree [lagrangeGrid, haxis]

/-- **Umans non-standard low-degree extension** [Umans2003, Theorem 8, p. 10]: for a Boolean truth
table `x : Fin n → Bool`, `umansLDE T x` is the `d`-variate polynomial over `T.Kq` summing the
Lagrange grid indicators of the `T.Khd`-points `T.embedNat i = α ^ (r * i)` where `x i = true`. -/
noncomputable def umansLDE (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) :
    MvPolynomial (Fin d) T.Kq :=
  ∑ i : Fin n, if x i then lagrangeGrid T (T.khdCoord ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩)
    else 0

/-- Defining polynomial equation of `umansLDE`. -/
theorem umansLDE_eq (T : SubfieldTower E h c d) [Fintype T.Kh] [DecidableEq T.Kh]
    {n : ℕ} (x : Fin n → Bool) :
    umansLDE T x = ∑ i : Fin n, if x i then
      ∏ j : Fin d, -(∏ u ∈ Finset.univ.erase
        (T.khdCoord ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ j),
        (MvPolynomial.X j - MvPolynomial.C (algebraMap T.Kh T.Kq u)))
    else 0 := by
  unfold umansLDE
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · unfold lagrangeGrid
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold lagrangeAxis
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext u
    simp
  · rfl

/-- Explicit division-free evaluation formula for `umansLDE T x` at any point `v : Fin d → T.Kq`. -/
theorem eval_umansLDE (T : SubfieldTower E h c d) [Fintype T.Kh] [DecidableEq T.Kh]
    {n : ℕ} (x : Fin n → Bool) (v : Fin d → T.Kq) :
    MvPolynomial.eval v (umansLDE T x) =
      ∑ i : Fin n, if x i then
        ∏ j : Fin d, -(∏ u ∈ Finset.univ.erase
          (T.khdCoord ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ j),
          (v j - algebraMap T.Kh T.Kq u))
      else 0 := by
  rw [umansLDE_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · simp only [map_prod, map_neg, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  · simp

/-- Characteristic-`2` sign-free, division-free evaluation formula for `umansLDE T x`. -/
theorem eval_umansLDE_of_charP_two (T : SubfieldTower E h c d) [Fintype T.Kh] [DecidableEq T.Kh]
    [CharP E 2] {n : ℕ} (x : Fin n → Bool) (v : Fin d → T.Kq) :
    MvPolynomial.eval v (umansLDE T x) =
      ∑ i : Fin n, if x i then
        ∏ j : Fin d, ∏ u ∈ Finset.univ.erase
          (T.khdCoord ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ j),
          (v j + algebraMap T.Kh T.Kq u)
      else 0 := by
  have : CharP T.Kq 2 := ⟨fun k => by
    rw [← (algebraMap T.Kq E).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff E 2]⟩
  rw [eval_umansLDE]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [CharTwo.neg_eq]
    exact Finset.prod_congr rfl fun u _ => CharTwo.sub_eq_add _ _
  · rfl

/-- **Umans Theorem 8 `(P1)`** [Umans2003, p. 10]: `umansLDE T x` has total degree at most
`d * (h - 1)` (hence at most `d * h`). -/
theorem totalDegree_umansLDE_le (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) :
    (umansLDE T x).totalDegree ≤ d * (h - 1) := by
  unfold umansLDE
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  split_ifs
  · exact totalDegree_lagrangeGrid_le T _
  · simp

/-- **Umans Theorem 8 `(P2)`** [Umans2003, p. 10]: when `n < h ^ d`, `umansLDE T x` evaluates at
the embedded index `T.alpha ^ (T.r * i)` to `if x i then 1 else 0`. -/
theorem eval_umansLDE_embed (T : SubfieldTower E h c d) {n : ℕ} (hn : n < h ^ d)
    (x : Fin n → Bool) (i : Fin n) :
    MvPolynomial.eval (T.coord (T.alpha ^ (T.r * i.val))) (umansLDE T x) =
      if x i then 1 else 0 := by
  classical
  have hcoord : T.coord (T.alpha ^ (T.r * i.val)) =
      fun k => algebraMap T.Kh T.Kq
        (T.khdCoord ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ k) := by
    funext k
    rw [← T.embedNat_eq i.val]
    exact T.coord_coe_Khd ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ k
  unfold umansLDE
  rw [hcoord, map_sum, Finset.sum_eq_single i]
  · split_ifs <;> simp [eval_lagrangeGrid_Kh]
  · intro j _ hji
    split_ifs
    · rw [eval_lagrangeGrid_Kh]
      have hne : T.khdCoord ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ ≠
          T.khdCoord ⟨T.embedNat j.val, T.embedNat_mem_Khd j.val⟩ := by
        intro heq
        have hval := congrArg Subtype.val (T.khdCoord.injective heq)
        have hij := T.embedNat_injOn (by omega : i.val < h ^ d - 1) (by omega : j.val < h ^ d - 1)
          hval
        exact hji (Fin.ext hij).symm
      rw [ite_eq_right hne]
    · rfl
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### 2. Linear substitution and Umans augmented LDE (Definition 9 & Theorem 10) -/

/-- Coordinate-space matrix representing the `T.Kq`-linear automorphism `T.sigmaInvPow j`. -/
private noncomputable def coordSigmaInvPowMat (T : SubfieldTower E h c d) (j : Fin d) :
    Matrix (Fin d) (Fin d) T.Kq :=
  fun k l => T.coord (T.sigmaInvPow j (T.coord.symm (Pi.single l 1))) k

/-- **Coordinate-tuple augmented low-degree extension** [Umans2003, Definition 9 & Theorem 10,
pp. 11-12]: coordinate `j : Fin d` is the `d`-variate polynomial over `T.Kq` obtained by
precomposing `umansLDE T x` with the `T.Kq`-linear automorphism `σ ^ (-j)`. -/
noncomputable def umansAugLDETuple (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool)
    (j : Fin d) : MvPolynomial (Fin d) T.Kq :=
  Cslib.ForMathlib.MvPolynomial.linearSubst (coordSigmaInvPowMat T j) (umansLDE T x)

/-- Defining polynomial equation of `umansAugLDETuple`. -/
theorem umansAugLDETuple_eq (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool)
    (j : Fin d) :
    umansAugLDETuple T x j = MvPolynomial.aeval (fun k : Fin d =>
      ∑ l : Fin d, MvPolynomial.C
        (T.coord (T.sigmaInvPow j (T.coord.symm (Pi.single l 1))) k) *
        MvPolynomial.X l) (umansLDE T x) := by
  rfl

/-- Evaluation of `umansAugLDETuple T x j` at `T.coord y` equals evaluation of `umansLDE T x` at
`T.coord (T.sigmaInvPow j y)`. -/
@[simp, scoped grind =]
theorem eval_umansAugLDETuple (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool)
    (j : Fin d) (y : E) :
    MvPolynomial.eval (T.coord y) (umansAugLDETuple T x j) =
      MvPolynomial.eval (T.coord (T.sigmaInvPow j y)) (umansLDE T x) := by
  unfold umansAugLDETuple
  rw [Cslib.ForMathlib.MvPolynomial.eval_linearSubst]
  refine congrArg (fun v => MvPolynomial.eval v (umansLDE T x)) ?_
  have hy : T.coord y = ∑ l : Fin d, T.coord y l • Pi.single l (1 : T.Kq) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  funext k
  conv_rhs => rw [← T.coord.symm_apply_apply y, hy, map_sum, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, coordSigmaInvPowMat, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Coordinate `0` of `umansAugLDETuple T x` is `umansLDE T x` itself. -/
@[simp, scoped grind =]
theorem umansAugLDETuple_zero (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) :
    umansAugLDETuple T x ⟨0, T.d_pos⟩ = umansLDE T x := by
  unfold umansAugLDETuple
  have hone : coordSigmaInvPowMat T ⟨0, T.d_pos⟩ = 1 := by
    ext k l
    simp only [coordSigmaInvPowMat, T.sigmaInvPow_zero, LinearEquiv.apply_symm_apply,
      Matrix.one_apply, Pi.single_apply]
  rw [hone, Cslib.ForMathlib.MvPolynomial.linearSubst_one]

/-- **Umans Theorem 10 `(Ptilde1)`** [Umans2003, p. 12]: every coordinate polynomial of
`umansAugLDETuple T x` has total degree at most `d * (h - 1)` (hence at most `d * h`). -/
theorem totalDegree_umansAugLDETuple_le (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool)
    (j : Fin d) : (umansAugLDETuple T x j).totalDegree ≤ d * (h - 1) :=
  (Cslib.ForMathlib.MvPolynomial.totalDegree_linearSubst_le _ _).trans (totalDegree_umansLDE_le T x)

/-- Coordinate-tuple value `E → (Fin d → T.Kq)` of the augmented low-degree extension. -/
noncomputable def umansAugLDEVal (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool)
    (y : E) : Fin d → T.Kq :=
  fun j => MvPolynomial.eval (T.coord y) (umansAugLDETuple T x j)

/-- Defining equation of `umansAugLDEVal`. -/
@[simp, scoped grind =]
theorem umansAugLDEVal_apply (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) (y : E)
    (j : Fin d) :
    umansAugLDEVal T x y j = MvPolynomial.eval (T.coord y) (umansAugLDETuple T x j) := by
  rfl

/-- **Umans Theorem 10 `(Ptilde2)`** [Umans2003, p. 12]: coordinate `0` of `umansAugLDEVal T x`
interpolates `x i` at `T.alpha ^ (T.r * i)` whenever `n < h ^ d`. -/
theorem umansAugLDEVal_embed_zero (T : SubfieldTower E h c d) {n : ℕ} (hn : n < h ^ d)
    (x : Fin n → Bool) (i : Fin n) :
    umansAugLDEVal T x (T.alpha ^ (T.r * i.val)) ⟨0, T.d_pos⟩ = if x i then 1 else 0 := by
  rw [umansAugLDEVal_apply, umansAugLDETuple_zero, eval_umansLDE_embed T hn x i]

/-- **Umans Theorem 10 `(Ptilde3)` (coordinate-tuple form)** [Umans2003, p. 12]: applying
`T.sigma` to the input cyclically shifts the output tuple via `cyclicShift`. -/
@[simp, scoped grind =]
theorem umansAugLDEVal_sigma (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) (y : E) :
    umansAugLDEVal T x (T.sigma y) = cyclicShift T.Kq d (umansAugLDEVal T x y) := by
  funext j
  simp only [umansAugLDEVal_apply, eval_umansAugLDETuple, cyclicShift_apply, T.sigmaInvPow_sigma]

/-- Iterated Frobenius equivariance of `umansAugLDEVal`. -/
theorem umansAugLDEVal_sigma_pow (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool)
    (k : ℕ) (y : E) :
    umansAugLDEVal T x ((T.sigma ^ k) y) = ((cyclicShift T.Kq d) ^ k) (umansAugLDEVal T x y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, umansAugLDEVal_sigma, ih, pow_succ', mul_apply_eq_comp]

/-- **Normal-basis augmented low-degree extension `LDE~_x : E → E`** [Umans2003, Definition 9 &
Theorem 10, pp. 11-12]: reconstructs an element of `E` from `umansAugLDEVal T x y` in the
`T.Kq`-normal basis generated by `hη : IsNormalBasisElem T.Kq η`. -/
noncomputable def umansAugLDE (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) {n : ℕ} (x : Fin n → Bool) (y : E) : E :=
  (T.normalCoord hη).symm (umansAugLDEVal T x y)

/-- Defining equation of `umansAugLDE`. -/
theorem umansAugLDE_eq (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) {n : ℕ} (x : Fin n → Bool) (y : E) :
    umansAugLDE T hη x y = (T.normalCoord hη).symm (umansAugLDEVal T x y) := by
  rfl

/-- Normal-basis coordinates of `umansAugLDE T hη x y` are `umansAugLDEVal T x y`. -/
@[simp, scoped grind =]
theorem normalCoord_umansAugLDE (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) {n : ℕ} (x : Fin n → Bool) (y : E) :
    T.normalCoord hη (umansAugLDE T hη x y) = umansAugLDEVal T x y := by
  rw [umansAugLDE, LinearEquiv.apply_symm_apply]

/-- **Umans Theorem 10 `(Ptilde3)` (normal-basis `E → E` form)** [Umans2003, p. 12]:
`umansAugLDE T hη x` commutes with the `q`-Frobenius automorphism `T.sigma`. -/
@[simp, scoped grind =]
theorem umansAugLDE_sigma (T : SubfieldTower E h c d) [Fintype T.Kq] {η : E}
    (hη : IsNormalBasisElem T.Kq η) {n : ℕ} (x : Fin n → Bool) (y : E) :
    umansAugLDE T hη x (T.sigma y) = T.sigma (umansAugLDE T hη x y) := by
  rw [umansAugLDE, umansAugLDE, umansAugLDEVal_sigma, T.sigma_normalCoord_symm]

end LDE

/-! ### 3. List-unpredictable `q`-ary PRG interface (Umans Definition 11) -/

section QaryPRG

/-- Flatten the first `i` output blocks of a `q`-ary generator `G` on seed `y` into a bit string
of length `i * kbar`. -/
def qaryPrefix {Seed : Type*} {m kbar : ℕ} (G : Seed → Fin m → BitString kbar) (i : Fin m)
    (y : Seed) : BitString (i.val * kbar) :=
  blocksEquiv.symm fun j : Fin i.val => G y (Fin.castLT j (lt_trans j.isLt i.isLt))

/-- Defining equation of `qaryPrefix`. -/
theorem qaryPrefix_eq {Seed : Type*} {m kbar : ℕ} (G : Seed → Fin m → BitString kbar)
    (i : Fin m) (y : Seed) :
    qaryPrefix G i y =
      blocksEquiv.symm fun j : Fin i.val => G y (Fin.castLT j (lt_trans j.isLt i.isLt)) := by
  rfl

/-- Block `j` of `qaryPrefix G i y` is the `j`-th output block of `G y`. -/
@[simp, scoped grind =]
theorem block_qaryPrefix {Seed : Type*} {m kbar : ℕ} (G : Seed → Fin m → BitString kbar)
    (i : Fin m) (y : Seed) (j : Fin i.val) :
    block (qaryPrefix G i y) j = G y (Fin.castLT j (lt_trans j.isLt i.isLt)) := by
  unfold qaryPrefix
  rw [block_blocksEquiv_symm]

/-- Fraction of seeds `y : Seed` on which a multi-output list-predictor
`g : BitString (i * kbar) → BitString (L * kbar)` includes `G y i` among its `L` predicted
blocks. -/
noncomputable def qaryPredictProb {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar L : ℕ}
    (G : Seed → Fin m → BitString kbar) (i : Fin m)
    (g : BitString (i.val * kbar) → BitString (L * kbar)) : ℝ :=
  (((Cslib.Probability.PMF.uniformOfFintype Seed).map fun y =>
    decide (∃ ℓ : Fin L, block (g (qaryPrefix G i y)) ℓ = G y i)) true).toReal

/-- Defining equation of `qaryPredictProb`. -/
theorem qaryPredictProb_eq {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar L : ℕ}
    (G : Seed → Fin m → BitString kbar) (i : Fin m)
    (g : BitString (i.val * kbar) → BitString (L * kbar)) :
    qaryPredictProb G i g =
      (#(Finset.univ.filter fun y : Seed => ∃ ℓ : Fin L, block (g (qaryPrefix G i y)) ℓ = G y i) :
        ℝ) / Fintype.card Seed := by
  unfold qaryPredictProb
  rw [PMF.map_apply, tsum_fintype]
  have hconst : ∀ y : Seed, Cslib.Probability.PMF.uniformOfFintype Seed y =
      (Fintype.card Seed : ENNReal)⁻¹ := fun y => by
    simp
  simp_rw [hconst, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- `qaryPredictProb` is always nonnegative. -/
theorem qaryPredictProb_nonneg {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar L : ℕ}
    (G : Seed → Fin m → BitString kbar) (i : Fin m)
    (g : BitString (i.val * kbar) → BitString (L * kbar)) :
    0 ≤ qaryPredictProb G i g :=
  ENNReal.toReal_nonneg

/-- `qaryPredictProb` is at most `1`. -/
theorem qaryPredictProb_le_one {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar L : ℕ}
    (G : Seed → Fin m → BitString kbar) (i : Fin m)
    (g : BitString (i.val * kbar) → BitString (L * kbar)) :
    qaryPredictProb G i g ≤ 1 := by
  rw [qaryPredictProb_eq, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- **Umans Definition 11 (`ρ`-`q`-ary PRG with explicit list size `L`)** [Umans2003, pp. 12-13]:
`G : Seed → Fin m → BitString kbar` is a `ρ`-`q`-ary PRG for list size `L` and De Morgan circuit
size `w` if no De Morgan circuit `g` of size at most `w` predicts block `i` from the preceding
`i` blocks in a list of `L` candidates with probability exceeding `ρ`.

Formal-setting notes relative to [Umans2003, Def 11]: the list size `L : ℕ` is explicit rather
than fixed to `ρ ^ (-2)` (accommodating concatenated RS o Hadamard codes with list size
`4 * M ^ 3`), and the bound is non-strict (`≤ ρ`) to match `Cslib.Crypto.PRG.Generator.Secure`. -/
def IsQaryPRG {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar : ℕ}
    (G : Seed → Fin m → BitString kbar) (ρ : ℝ) (L w : ℕ) : Prop :=
  ∀ (i : Fin m) (g : BitString (i.val * kbar) → BitString (L * kbar)),
    complexity interpretation g ≤ w → qaryPredictProb G i g ≤ ρ

/-- Defining equivalence of `IsQaryPRG`. -/
theorem isQaryPRG_iff {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar : ℕ}
    (G : Seed → Fin m → BitString kbar) (ρ : ℝ) (L w : ℕ) :
    IsQaryPRG G ρ L w ↔
      ∀ (i : Fin m) (g : BitString (i.val * kbar) → BitString (L * kbar)),
        complexity interpretation g ≤ w → qaryPredictProb G i g ≤ ρ := by
  rfl

/-- `IsQaryPRG` is monotone in the error bound `ρ` and antitone in the circuit size bound `w`. -/
theorem IsQaryPRG.mono {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m kbar L : ℕ}
    {G : Seed → Fin m → BitString kbar} {ρ₁ ρ₂ : ℝ} {w₁ w₂ : ℕ}
    (hG : IsQaryPRG G ρ₁ L w₁) (hρ : ρ₁ ≤ ρ₂) (hw : w₂ ≤ w₁) :
    IsQaryPRG G ρ₂ L w₂ :=
  fun i g hg => (hG i g (hg.trans hw)).trans hρ

/-- Bijective seed reparameterization preserves `qaryPredictProb` exactly. -/
theorem qaryPredictProb_comp_equiv {Seed₁ Seed₂ : Type*} [Fintype Seed₁] [Nonempty Seed₁]
    [Fintype Seed₂] [Nonempty Seed₂] {m kbar L : ℕ} (G : Seed₂ → Fin m → BitString kbar)
    (e : Seed₁ ≃ Seed₂) (i : Fin m)
    (g : BitString (i.val * kbar) → BitString (L * kbar)) :
    qaryPredictProb (fun y => G (e y)) i g = qaryPredictProb G i g := by
  unfold qaryPredictProb
  congr 2
  relabel_uniform e

/-- Bijective seed reparameterization preserves `IsQaryPRG` losslessly. -/
theorem isQaryPRG_comp_equiv {Seed₁ Seed₂ : Type*} [Fintype Seed₁] [Nonempty Seed₁]
    [Fintype Seed₂] [Nonempty Seed₂] {m kbar L w : ℕ} {G : Seed₂ → Fin m → BitString kbar}
    {ρ : ℝ} (e : Seed₁ ≃ Seed₂) :
    IsQaryPRG (fun y => G (e y)) ρ L w ↔ IsQaryPRG G ρ L w := by
  simp only [isQaryPRG_iff, qaryPredictProb_comp_equiv]

/-! ### 4. Umans `q ^ d`-ary PRG and index-symmetry reduction -/

/-- **Umans `q ^ d`-ary pseudorandom generator** [Umans2003, Theorem 14, p. 14]: maps seed `y : E`
to the `m`-tuple `k ↦ umansAugLDEVal T x (α ^ (k + 1) * y)` of `T.Kq ^ d` symbols. -/
noncomputable def umansQaryPRG {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
    (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) (m : ℕ) (y : E) (k : Fin m) :
    Fin d → T.Kq :=
  umansAugLDEVal T x (T.alpha ^ (k.val + 1) * y)

/-- Defining equation of `umansQaryPRG`. -/
@[simp, scoped grind =]
theorem umansQaryPRG_apply {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
    (T : SubfieldTower E h c d) {n : ℕ} (x : Fin n → Bool) (m : ℕ) (y : E) (k : Fin m) :
    umansQaryPRG T x m y k = umansAugLDEVal T x (T.alpha ^ (k.val + 1) * y) := by
  rfl

/-- Bit-encoded form of `umansQaryPRG` under a block encoding `enc`. -/
noncomputable def umansQaryPRGBits {E : Type*} [Field E] [Fintype E] {h c d kbar : ℕ}
    (T : SubfieldTower E h c d) (enc : (Fin d → T.Kq) ≃ BitString kbar) {n : ℕ}
    (x : Fin n → Bool) (m : ℕ) (y : E) (k : Fin m) : BitString kbar :=
  enc (umansQaryPRG T x m y k)

/-- Defining equation of `umansQaryPRGBits`. -/
@[simp, scoped grind =]
theorem umansQaryPRGBits_apply {E : Type*} [Field E] [Fintype E] {h c d kbar : ℕ}
    (T : SubfieldTower E h c d) (enc : (Fin d → T.Kq) ≃ BitString kbar) {n : ℕ}
    (x : Fin n → Bool) (m : ℕ) (y : E) (k : Fin m) :
    umansQaryPRGBits T enc x m y k = enc (umansAugLDEVal T x (T.alpha ^ (k.val + 1) * y)) := by
  rfl

/-- **Index-symmetry reduction** [Umans2003, Section 6, p. 15]: for `umansQaryPRGBits`, any
predictor `g` for an arbitrary position `i : Fin m` yields a last-element predictor `g'` for
position `m - 1` with identical success probability and no larger De Morgan circuit size
(via zero-gate suffix rewiring and the seed bijection `z ↦ α ^ (m - 1 - i) * z`). -/
theorem exists_last_predictor_of_predictor {E : Type*} [Field E] [Fintype E] {h c d kbar n m L : ℕ}
    (T : SubfieldTower E h c d) (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (i : Fin m) (g : BitString (i.val * kbar) → BitString (L * kbar)) :
    ∃ g' : BitString ((m - 1) * kbar) → BitString (L * kbar),
      complexity interpretation g' ≤ complexity interpretation g ∧
      qaryPredictProb (umansQaryPRGBits T enc x m) ⟨m - 1, Nat.sub_lt i.pos Nat.one_pos⟩ g' =
        qaryPredictProb (umansQaryPRGBits T enc x m) i g := by
  set s := m - 1 - i.val
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt i.pos Nat.one_pos⟩
  let select : Fin (i.val * kbar) → Fin ((m - 1) * kbar) := fun p =>
    let jb := finProdFinEquiv.symm p
    have hlt : s + jb.1.val < m - 1 := by
      have h1 := jb.1.isLt
      have h2 := i.isLt
      omega
    finProdFinEquiv (⟨s + jb.1.val, hlt⟩, jb.2)
  let g' : BitString ((m - 1) * kbar) → BitString (L * kbar) := fun u => g (u ∘ select)
  refine ⟨g', ?_, ?_⟩
  · exact complexity_comp_wiring_le select g
  · have hpref : ∀ z : E,
        qaryPrefix (umansQaryPRGBits T enc x m) lastIdx z ∘ select =
          qaryPrefix (umansQaryPRGBits T enc x m) i (T.alpha ^ s * z) := by
      intro z
      funext p
      set jb := finProdFinEquiv.symm p
      have hp : p = finProdFinEquiv jb := (Equiv.apply_symm_apply finProdFinEquiv p).symm
      have hs_lt : s + jb.1.val < m - 1 := by
        have h1 := jb.1.isLt
        have h2 := i.isLt
        omega
      have hl : (qaryPrefix (umansQaryPRGBits T enc x m) lastIdx z) (select p) =
          block (qaryPrefix (umansQaryPRGBits T enc x m) lastIdx z) ⟨s + jb.1.val, hs_lt⟩ jb.2 :=
        rfl
      have hr : qaryPrefix (umansQaryPRGBits T enc x m) i (T.alpha ^ s * z) p =
          block (qaryPrefix (umansQaryPRGBits T enc x m) i (T.alpha ^ s * z)) jb.1 jb.2 := by
        rw [block_apply, ← hp]
      change (qaryPrefix (umansQaryPRGBits T enc x m) lastIdx z) (select p) = _
      rw [hl, hr, block_qaryPrefix, block_qaryPrefix, umansQaryPRGBits_apply,
        umansQaryPRGBits_apply]
      have hmul : T.alpha ^ (s + jb.1.val + 1) * z =
          T.alpha ^ (jb.1.val + 1) * (T.alpha ^ s * z) := by
        rw [show s + jb.1.val + 1 = (jb.1.val + 1) + s by omega, pow_add, mul_assoc]
      dsimp only [Fin.val_castLT]
      exact congrFun (congrArg enc (congrArg (umansAugLDEVal T x) hmul)) jb.2
    have htarg : ∀ z : E,
        umansQaryPRGBits T enc x m z lastIdx =
          umansQaryPRGBits T enc x m (T.alpha ^ s * z) i := by
      intro z
      simp only [umansQaryPRGBits_apply, lastIdx]
      congr 2
      have hexp : m - 1 + 1 = (i.val + 1) + s := by
        have h2 := i.isLt
        omega
      rw [hexp, pow_add, mul_assoc]
    have heq : qaryPredictProb (umansQaryPRGBits T enc x m) lastIdx g' =
        qaryPredictProb (fun z => umansQaryPRGBits T enc x m (T.alpha ^ s * z)) i g := by
      rw [qaryPredictProb_eq, qaryPredictProb_eq]
      congr 2
      apply congrArg Finset.card
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', hpref z, htarg z]
      rfl
    rw [heq]
    exact qaryPredictProb_comp_equiv (umansQaryPRGBits T enc x m)
      (Equiv.mulLeft₀ (T.alpha ^ s) (pow_ne_zero s T.alpha_ne_zero)) i g

/-- `umansQaryPRGBits` is a `ρ`-`q`-ary PRG if and only if no size-`≤ w` last-element predictor
exceeds success probability `ρ`. -/
theorem isQaryPRG_umansQaryPRGBits_iff_last {E : Type*} [Field E] [Fintype E]
    {h c d kbar n m L w : ℕ} {ρ : ℝ} (T : SubfieldTower E h c d)
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 0 < m) :
    IsQaryPRG (umansQaryPRGBits T enc x m) ρ L w ↔
      ∀ g : BitString ((m - 1) * kbar) → BitString (L * kbar),
        complexity interpretation g ≤ w →
        qaryPredictProb (umansQaryPRGBits T enc x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g ≤ ρ := by
  constructor
  · intro hG g hg
    exact hG ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g hg
  · intro hlast i g hg
    obtain ⟨g', hg'_size, hg'_prob⟩ := exists_last_predictor_of_predictor T enc x i g
    rw [← hg'_prob]
    exact hlast g' (hg'_size.trans hg)

end QaryPRG

/-! ### 5. Concrete non-vacuity and boundary witnesses -/

section Witnesses

-- Passing non-vacuity witness for `IsQaryPRG` with `m = 2` blocks, `kbar = 2` bits per block,
-- and list size `L = 2`: two independent 2-bit blocks resist list-size-2 predictors at `ρ = 1 / 2`.
private example :
    IsQaryPRG (fun (y : BitString 2 × BitString 2) (i : Fin 2) => if i.val = 0 then y.1 else y.2)
      (1 / 2) 2 1 := by
  let G : BitString 2 × BitString 2 → Fin 2 → BitString 2 :=
    fun y i => if i.val = 0 then y.1 else y.2
  have hcard : Fintype.card (BitString 2 × BitString 2) = 16 := by
    simp [Fintype.card_prod]
  have hpref1 : ∀ a b : BitString 2,
      qaryPrefix G ⟨1, by decide⟩ (a, b) = blocksEquiv.symm (fun _ : Fin 1 => a) := fun a b => by
    rw [qaryPrefix_eq]
    congr 1
    funext j
    fin_cases j
    rfl
  intro i g _
  rw [qaryPredictProb_eq, hcard]
  have hle8 : #(Finset.univ.filter fun y : BitString 2 × BitString 2 =>
      ∃ ℓ : Fin 2, block (g (qaryPrefix G i y)) ℓ = G y i) ≤ 8 := by
    fin_cases i
    · set u0 := qaryPrefix G ⟨0, by decide⟩ (fun _ => false, fun _ => false)
      have hsub : (Finset.univ.filter fun y : BitString 2 × BitString 2 =>
          ∃ ℓ : Fin 2, block (g (qaryPrefix G ⟨0, by decide⟩ y)) ℓ = G y ⟨0, by decide⟩) ⊆
          (Finset.univ.image fun ℓ : Fin 2 => block (g u0) ℓ) ×ˢ
            (Finset.univ : Finset (BitString 2)) := by
        intro y hy
        obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.mp hy).2
        have hu : qaryPrefix G ⟨0, by decide⟩ y = u0 := funext fun p => p.elim0
        rw [hu] at hℓ
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, by
          simpa [G] using hℓ⟩, Finset.mem_univ _⟩
      calc _ ≤ #((Finset.univ.image fun ℓ : Fin 2 => block (g u0) ℓ) ×ˢ
              (Finset.univ : Finset (BitString 2))) := Finset.card_le_card hsub
        _ ≤ 2 * 4 := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul Finset.card_image_le (by simp)
        _ = 8 := rfl
    · have hsub : (Finset.univ.filter fun y : BitString 2 × BitString 2 =>
          ∃ ℓ : Fin 2, block (g (qaryPrefix G ⟨1, by decide⟩ y)) ℓ = G y ⟨1, by decide⟩) ⊆
          Finset.univ.biUnion fun a : BitString 2 =>
            Finset.univ.image fun ℓ : Fin 2 =>
              (a, block (g (blocksEquiv.symm (fun _ : Fin 1 => a))) ℓ) := by
        intro ⟨a, b⟩ hy
        obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.mp hy).2
        rw [hpref1 a b] at hℓ
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, Prod.ext rfl hℓ⟩⟩
      calc _ ≤ ∑ _a : BitString 2, 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        _ = 8 := by simp
  have hle8' : ((#(Finset.univ.filter fun y : BitString 2 × BitString 2 =>
      ∃ ℓ : Fin 2, block (g (qaryPrefix G i y)) ℓ = G y i) : ℕ) : ℝ) ≤ 8 := by
    exact_mod_cast hle8
  linarith

-- Failing non-vacuity witness for `IsQaryPRG` with `m = 2`, `kbar = 2`, `L = 2`: a 1-gate
-- prefix-reading predictor at `i = 1` reads `qaryPrefix` and outputs `[y.1, flip0 y.1]`,
-- achieving success probability `1 / 2 > 1 / 4`.
private example :
    ¬ IsQaryPRG (fun (y : BitString 2 × BitString 2) (i : Fin 2) => if i.val = 0 then y.1 else y.2)
      (1 / 4) 2 1 := by
  let G : BitString 2 × BitString 2 → Fin 2 → BitString 2 :=
    fun y i => if i.val = 0 then y.1 else y.2
  have hcard : Fintype.card (BitString 2 × BitString 2) = 16 := by
    simp [Fintype.card_prod]
  have hpref1 : ∀ a b : BitString 2,
      qaryPrefix G ⟨1, by decide⟩ (a, b) = blocksEquiv.symm (fun _ : Fin 1 => a) := fun a b => by
    rw [qaryPrefix_eq]
    congr 1
    funext j
    fin_cases j
    rfl
  intro hbad
  let g : BitString (1 * 2) → BitString (2 * 2) := fun u p =>
    if p.val = 2 then !(u ⟨0, by decide⟩) else u ⟨p.val % 2, Nat.mod_lt _ (by decide)⟩
  have hsyn : Synthesis interpretation (inputs (1 * 2))
      (inputs (1 * 2) ∪ {fun u => !(u ⟨0, by decide⟩)}) 1 := by
    have h0 : Synthesis interpretation (inputs (1 * 2)) {fun u => u ⟨0, by decide⟩} 0 :=
      Synthesis.of_mem ⟨⟨0, by decide⟩, rfl⟩
    simpa only [zero_add] using (Synthesis.of_subset Set.Subset.rfl).union h0.not
  have hcomp : complexity interpretation g ≤ 1 := by
    have hrange : Set.range (fun p u => g u p) ⊆
        inputs (1 * 2) ∪ {fun u => !(u ⟨0, by decide⟩)} := by
      rintro _ ⟨p, rfl⟩
      fin_cases p
      · exact Or.inl ⟨⟨0, by decide⟩, rfl⟩
      · exact Or.inl ⟨⟨1, by decide⟩, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨1, by decide⟩, rfl⟩
    obtain ⟨c, hc, hsize⟩ := (hsyn.mono Set.Subset.rfl hrange le_rfl).exists_circuit_outputs
    exact (complexity_le_of_computes c hc).trans hsize
  have hle := hbad ⟨1, by decide⟩ g hcomp
  have hcnt : #(Finset.univ.filter fun y : BitString 2 × BitString 2 =>
      ∃ ℓ : Fin 2, block (g (qaryPrefix G ⟨1, by decide⟩ y)) ℓ = G y ⟨1, by decide⟩) = 8 := by
    have hcond : ∀ y : BitString 2 × BitString 2,
        (∃ ℓ : Fin 2, block (g (qaryPrefix G ⟨1, by decide⟩ y)) ℓ = G y ⟨1, by decide⟩) ↔
        (y.2 = y.1 ∨ y.2 = fun t : Fin 2 =>
          if t.val = 0 then !(y.1 ⟨0, by decide⟩) else y.1 t) := by
      intro ⟨a, b⟩
      rw [hpref1 a b]
      have hb0 : block (g (blocksEquiv.symm (fun _ : Fin 1 => a))) ⟨0, by decide⟩ = a := by
        funext t
        fin_cases t <;> rfl
      have hb1 : block (g (blocksEquiv.symm (fun _ : Fin 1 => a))) ⟨1, by decide⟩ =
          fun t : Fin 2 => if t.val = 0 then !(a ⟨0, by decide⟩) else a t := by
        funext t
        fin_cases t <;> rfl
      constructor
      · rintro ⟨ℓ, hℓ⟩
        fin_cases ℓ
        · exact Or.inl (hb0.symm.trans hℓ).symm
        · exact Or.inr (hb1.symm.trans hℓ).symm
      · rintro (h | h)
        · exact ⟨⟨0, by decide⟩, hb0.trans h.symm⟩
        · exact ⟨⟨1, by decide⟩, hb1.trans h.symm⟩
    simp_rw [hcond]
    decide
  rw [qaryPredictProb_eq, hcnt, hcard] at hle
  norm_num at hle

-- Non-vacuity witness instantiating `umansLDE` and `umansAugLDEVal` on a concrete tower
-- `(h = 2, c = 2, d = 3)` with `n = 2 < 2 ^ 3`.
private example :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (T : SubfieldTower E 2 2 3),
      let x : Fin 2 → Bool := fun i => decide (i.val = 0)
      (umansLDE T x).totalDegree ≤ 3 ∧
      umansAugLDEVal T x (T.alpha ^ (T.r * 0)) ⟨0, T.d_pos⟩ = 1 ∧
      umansAugLDEVal T x (T.alpha ^ (T.r * 1)) ⟨0, T.d_pos⟩ = 0 := by
  obtain ⟨E, hFieldE, hFinE, _, ⟨T⟩⟩ :=
    exists_subfieldTower (ZMod 2) (by norm_num : 0 < 2) (by norm_num : 0 < 3) (by decide)
  let : Field E := hFieldE
  let : Fintype E := hFinE
  have hT : SubfieldTower E 2 2 3 := by simpa [ZMod.card] using T
  refine ⟨E, hFieldE, hFinE, hT, ?_, ?_, ?_⟩
  · simpa using totalDegree_umansLDE_le hT (fun i : Fin 2 => decide (i.val = 0))
  · simpa using umansAugLDEVal_embed_zero hT (by norm_num : 2 < 2 ^ 3)
      (fun i : Fin 2 => decide (i.val = 0)) ⟨0, by decide⟩
  · simpa using umansAugLDEVal_embed_zero hT (by norm_num : 2 < 2 ^ 3)
      (fun i : Fin 2 => decide (i.val = 0)) ⟨1, by decide⟩

end Witnesses

end Cslib.Crypto.PRG.Umans
