/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Computability.PolyTime.GaloisRingInterpolation
import CslibFrontier.Computability.PolyTime.GaloisRingUnits
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Lagrange interpolation and evaluation on binary field words

The binary coefficient words are interpreted in the power basis of the supplied modulus.
Interpolation reuses the Galois-ring coefficient-list implementation at precision one,
converting the coefficient words at the input and extracting low bits at the output.
The same conversion allows Horner evaluation directly on the interpolator's output.

* `Cslib.BinaryField.map_monicOf_bits` and `Cslib.BinaryField.galoisBinaryEquiv` identify the
  precision-1 Galois ring over `tail.map Bool.toNat` with
  `AdjoinRoot (polyOfBits (tail ++ [true]))`.
* `Cslib.BinaryField.eval_interpolateWords` gives agreement at distinct decoded nodes.
* `Cslib.BinaryField.length_of_mem_interpolateWords` and
  `Cslib.BinaryField.encodedLength_interpolateWords` give the coefficient word width and total
  framed bit length of the interpolant.
* `Cslib.BinaryField.degree_interpolateWords_lt` puts the degree strictly below the node count.
* `Cslib.BinaryField.computableInPolyTime_interpolateWords` certifies the executable
  coefficient-list interpolator.
* `Cslib.BinaryField.length_evalCoefficientWords` and
  `Cslib.BinaryField.fieldOfBits_evalCoefficientWords` identify the length and decoded value of
  Horner evaluation.
* `Cslib.BinaryField.length_nodalWords`, `Cslib.BinaryField.length_of_mem_nodalWords`, and
  `Cslib.BinaryField.ofCoeffList_nodalWords` identify the coefficient count, word width, and
  product of linear factors from a node list.
-/

public section

namespace Cslib.BinaryField

open Polynomial Finset

private theorem polyOfBits_eq_coeffSum (word : List Bool) :
    polyOfBits word =
      ∑ i ∈ range word.length, C (BitString.bitEquiv.symm (word.getD i false)) * X ^ i := by
  simpa only [aeval_X_left_apply, smul_eq_C_mul] using aeval_polyOfBits (X : (ZMod 2)[X]) word

/-- Mapping the integer monic polynomial of `tail.map Bool.toNat` modulo `2` yields
`polyOfBits (tail ++ [true])`. -/
theorem map_monicOf_bits (tail : List Bool) :
    (GaloisRingArith.monicOf (tail.map Bool.toNat)).map (Int.castRingHom (ZMod 2)) =
      polyOfBits (tail ++ [true]) := by
  rw [GaloisRingArith.map_monicOf, polyOfBits_append, polyOfBits_eq_coeffSum tail]
  simp only [List.length_map, polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_true, C_1,
    mul_zero, add_zero, mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  change C (((tail.map Bool.toNat).getD i (Bool.toNat false) : ℕ) : ZMod 2) * X ^ i = _
  rw [List.getD_map]
  rfl

/-- `ZMod 2`-algebra equivalence identifying the precision-1 Galois ring
`GaloisRingArith.Ring 1 (tail.map Bool.toNat)` with `AdjoinRoot (polyOfBits (tail ++ [true]))`. -/
@[expose] noncomputable def galoisBinaryEquiv (tail : List Bool) :
    GaloisRingArith.Ring 1 (tail.map Bool.toNat) ≃ₐ[ZMod 2]
      AdjoinRoot (polyOfBits (tail ++ [true])) :=
  AdjoinRoot.algEquivOfEq (ZMod 2) _ _ (map_monicOf_bits tail)

private theorem bitEquiv_symm_testBit_zero (a : ℕ) :
    BitString.bitEquiv.symm (a.testBit 0) = (a : ZMod 2) := by
  change (a.bodd.toNat : ZMod 2) = _
  rw [← Nat.mod_two_of_bodd, ZMod.natCast_mod]

private theorem galoisBinaryEquiv_val (tail : List Bool) (c : List ℕ) :
    galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat) c) =
      BinaryField.fieldOfBits (BinaryField.modulusBasis tail) (c.map (·.testBit 0)) := by
  simp only [GaloisRingArith.val, GaloisRingArith.modVal, List.length_map, map_sum, map_mul,
    map_pow, map_natCast, galoisBinaryEquiv, AdjoinRoot.algEquivOfEq_root, BinaryField.fieldOfBits,
    BinaryField.ofBits, BinaryField.modulusBasis_apply, Algebra.smul_def]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (c.getD i 0 : AdjoinRoot (polyOfBits (tail ++ [true]))) *
      AdjoinRoot.root (polyOfBits (tail ++ [true])) ^ i)]
  apply Finset.sum_congr rfl
  intro i _
  change _ = algebraMap (ZMod 2) _
    (BitString.bitEquiv.symm ((c.map (·.testBit 0)).getD i (Nat.testBit 0 0))) * _
  rw [List.getD_map, bitEquiv_symm_testBit_zero, map_natCast]

private theorem map_testBit_zero_map_toNat (word : List Bool) :
    (word.map Bool.toNat).map (·.testBit 0) = word := by
  have h : (fun a : ℕ => a.testBit 0) ∘ Bool.toNat = id := by
    funext b
    cases b <;> rfl
  rw [List.map_map, h, List.map_id]

private theorem galoisBinaryEquiv_val_bits (tail word : List Bool) :
    galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat) (word.map Bool.toNat)) =
      BinaryField.fieldOfBits (BinaryField.modulusBasis tail) word := by
  rw [galoisBinaryEquiv_val, map_testBit_zero_map_toNat]

private theorem galoisBinaryEquiv_val_getD_bits (tail : List Bool) (words : List (List Bool))
    (j : ℕ) :
    galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat)
      ((words.map (List.map Bool.toNat)).getD j [])) =
      fieldOfBits (modulusBasis tail) (words.getD j []) := by
  change galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat)
    ((words.map (List.map Bool.toNat)).getD j (([] : List Bool).map Bool.toNat))) = _
  rw [List.getD_map]
  exact galoisBinaryEquiv_val_bits tail (words.getD j [])

private theorem galoisBinaryEquiv_pval (tail : List Bool) (words : List (List ℕ)) :
    (GaloisRingArith.pval 1 (tail.map Bool.toNat) words).map
        (galoisBinaryEquiv tail).toAlgHom.toRingHom =
      ofCoeffList (words.map fun a => BinaryField.fieldOfBits (BinaryField.modulusBasis tail)
        (a.map (·.testBit 0))) := by
  ext i
  rw [coeff_map, GaloisRingArith.coeff_pval, coeff_ofCoeffList]
  have hzero : fieldOfBits (modulusBasis tail) (([] : List ℕ).map (·.testBit 0)) = 0 :=
    fieldOfBits_nil _
  rw [← hzero, List.getD_map]
  exact galoisBinaryEquiv_val tail (words.getD i [])

attribute [local fun_prop] computableInPolyTime_boolToNatVector

/-- Evaluate a coefficient list in constant-term-first order, using Horner's rule in the
binary quotient. The modulus tail has an implicit leading one. The evaluation point and
each coefficient use the modulus-width prefix, with missing coordinates set to zero. -/
def evalCoefficientWords (tail : List Bool) (coefficients : List (List Bool)) (point : List Bool) :
    List Bool :=
  (GaloisRingArith.peval 1 (tail.map Bool.toNat) (coefficients.map (List.map Bool.toNat))
    (point.map Bool.toNat)).map (·.testBit 0)

/-- Horner evaluation returns one bit per coordinate of the modulus tail. -/
theorem length_evalCoefficientWords (tail : List Bool) (coefficients : List (List Bool))
    (point : List Bool) :
    (evalCoefficientWords tail coefficients point).length = tail.length := by
  rw [evalCoefficientWords, List.length_map, GaloisRingArith.peval, FieldOps.peval]
  cases coefficients <;> simp [GaloisRingArith.galoisOps]

/-- Decoding the Horner output gives evaluation of the coefficient-list polynomial at the
decoded point. The quotient law also holds for reducible moduli. -/
theorem fieldOfBits_evalCoefficientWords (tail : List Bool) (coefficients : List (List Bool))
    (point : List Bool) :
    let decode := fieldOfBits (modulusBasis tail)
    decode (evalCoefficientWords tail coefficients point) =
      (ofCoeffList (coefficients.map decode)).eval (decode point) := by
  intro decode
  let e := galoisBinaryEquiv tail
  let fl := tail.map Bool.toNat
  let P := coefficients.map (List.map Bool.toNat)
  let z := GaloisRingArith.val 1 fl (point.map Bool.toNat)
  have hmap : (GaloisRingArith.pval 1 fl P).map e.toAlgHom.toRingHom =
      ofCoeffList (coefficients.map decode) := by
    change (GaloisRingArith.pval 1 _ P).map (galoisBinaryEquiv tail).toAlgHom.toRingHom = _
    rw [galoisBinaryEquiv_pval]
    dsimp only [P]
    rw [List.map_map]
    exact congrArg ofCoeffList (List.map_congr_left fun w _ =>
      congrArg decode (map_testBit_zero_map_toNat w))
  change fieldOfBits (modulusBasis tail) ((GaloisRingArith.peval 1 fl P
    (point.map Bool.toNat)).map (·.testBit 0)) =
      (ofCoeffList (coefficients.map decode)).eval (fieldOfBits (modulusBasis tail) point)
  rw [← galoisBinaryEquiv_val, GaloisRingArith.peval_eq, ← hmap,
    ← galoisBinaryEquiv_val_bits tail point]
  change e ((GaloisRingArith.pval 1 fl P).eval z) =
    ((GaloisRingArith.pval 1 fl P).map e.toAlgHom.toRingHom).eval (e.toAlgHom.toRingHom z)
  rw [eval_map_apply]
  rfl

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Horner evaluation runs in polynomial time in the explicit modulus, coefficients and point. -/
@[fun_prop]
theorem computableInPolyTime_evalCoefficientWords {I : Type} {enc : I ↪ List Bool}
    {tail point : I → List Bool} {coefficients : I → List (List Bool)}
    (htail : ComputableInPolyTime tail enc encBits)
    (hcoefficients : ComputableInPolyTime coefficients enc (encList encBits))
    (hpoint : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun i => evalCoefficientWords (tail i) (coefficients i) (point i))
      enc encBits := by
  polytime [evalCoefficientWords]

/-- The constant-term-first coefficients of the product of the linear factors at all node
words, with multiplicity. Nodes use the same modulus-width coordinates as interpolation. -/
def nodalWords (tail : List Bool) (nodes : List (List Bool)) : List (List Bool) :=
  let v := nodes.map (List.map Bool.toNat)
  (GaloisRingArith.basisNum 1 (tail.map Bool.toNat) v v.length).map (List.map (·.testBit 0))

/-- The nodal polynomial has one more coefficient word than there are input nodes. -/
theorem length_nodalWords (tail : List Bool) (nodes : List (List Bool)) :
    (nodalWords tail nodes).length = nodes.length + 1 := by
  simp [nodalWords, GaloisRingArith.basisNum, FieldOps.length_basisNum]

/-- Every coefficient word of `nodalWords` has one bit per coordinate of the modulus tail. -/
theorem length_of_mem_nodalWords {tail : List Bool} {nodes : List (List Bool)} {word : List Bool}
    (hword : word ∈ nodalWords tail nodes) : word.length = tail.length := by
  simp only [nodalWords, List.mem_map] at hword
  obtain ⟨c, hc, rfl⟩ := hword
  rw [List.length_map]
  let fl := tail.map Bool.toNat
  have hmem : ∀ w ∈ GaloisRingArith.basisNum 1 fl (nodes.map (List.map Bool.toNat))
      (nodes.map (List.map Bool.toNat)).length, w.length = fl.length := by
    unfold GaloisRingArith.basisNum FieldOps.basisNum
    refine (List.range _).foldlRecOn
      (motive := fun P : List (List ℕ) => ∀ w ∈ P, w.length = fl.length) _ ?_ ?_
    · intro w hw
      rw [List.mem_singleton] at hw
      subst hw
      simp [GaloisRingArith.galoisOps, GaloisRingArith.one]
    · intro P hP j _
      split_ifs
      · exact hP
      · intro w hw
        simp only [FieldOps.pmulLinear, GaloisRingArith.galoisOps, List.mem_map] at hw
        obtain ⟨_, _, rfl⟩ := hw
        exact GaloisRingArith.length_add ..
  simpa [fl] using hmem c hc

/-- The decoded coefficient list is the product of one linear factor per node. -/
theorem ofCoeffList_nodalWords (tail : List Bool) (nodes : List (List Bool)) :
    let decode := fieldOfBits (modulusBasis tail)
    ofCoeffList ((nodalWords tail nodes).map decode) =
      Lagrange.nodal (range nodes.length) (fun j => decode (nodes.getD j [])) := by
  intro decode
  let v := nodes.map (List.map Bool.toNat)
  simp only [nodalWords, List.map_map, Function.comp_def, decode]
  rw [Lagrange.nodal_eq, ← galoisBinaryEquiv_pval, GaloisRingArith.pval_basisNum,
    erase_eq_of_notMem (notMem_range_self : v.length ∉ range v.length), Polynomial.map_prod,
    show v.length = nodes.length from List.length_map _]
  apply prod_congr rfl
  intro j _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change X - C (galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat)
    (v.getD j []))) = _
  rw [galoisBinaryEquiv_val_getD_bits]

/-- Over the binary field, the nodal polynomial vanishes precisely at the decoded nodes. -/
theorem eval_nodalWords_eq_zero_iff (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool))
    (point : AdjoinRoot (polyOfBits (tail ++ [true]))) :
    let decode := fieldOfBits (modulusBasis tail)
    (ofCoeffList ((nodalWords tail nodes).map decode)).eval point = 0 ↔
      point ∈ nodes.map decode := by
  intro decode
  dsimp only [decode]
  rw [ofCoeffList_nodalWords, Lagrange.eval_nodal_eq_zero_iff]
  simp only [mem_range, List.mem_iff_getElem, List.length_map, List.getElem_map]
  refine exists_congr fun j => ?_
  rw [← exists_prop]
  exact exists_congr fun hj => by rw [List.getD_eq_getElem _ _ hj]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The nodal coefficient list is computable in polynomial time from the explicit nodes
and modulus tail. -/
@[fun_prop]
theorem computableInPolyTime_nodalWords {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {nodes : I → List (List Bool)}
    (htail : ComputableInPolyTime tail enc encBits)
    (hnodes : ComputableInPolyTime nodes enc (encList encBits)) :
    ComputableInPolyTime (fun i => nodalWords (tail i) (nodes i)) enc (encList encBits) := by
  polytime [nodalWords]

/-- Interpolate from binary-coordinate node and value words. The modulus is given by its lower
coefficients with an implicit leading one. Missing values are zero and extra values are
ignored. The output lists coefficients starting at the constant term. -/
def interpolateWords (tail : List Bool) (nodes values : List (List Bool)) : List (List Bool) :=
  (GaloisRingArith.interp 1 (tail.map Bool.toNat) (nodes.map (List.map Bool.toNat))
    (values.map (List.map Bool.toNat))).map (List.map (·.testBit 0))

/-- The interpolator returns one coefficient word per node, including any trailing zeros. -/
theorem length_interpolateWords (tail : List Bool) (nodes values : List (List Bool)) :
    (interpolateWords tail nodes values).length = nodes.length := by
  simp only [interpolateWords, List.length_map, GaloisRingArith.length_interp]

/-- Every coefficient word returned by interpolation has one bit per coordinate of the
modulus tail. -/
theorem length_of_mem_interpolateWords {tail : List Bool} {nodes values : List (List Bool)}
    {word : List Bool} (hword : word ∈ interpolateWords tail nodes values) :
    word.length = tail.length := by
  simp only [interpolateWords, List.mem_map] at hword
  obtain ⟨c, hc, rfl⟩ := hword
  simpa only [List.length_map] using GaloisRingArith.length_of_mem_interp _ _ hc

open Turing.MultiTapeTM in
/-- The framed output has one delimiter overhead and twice the field width per coefficient. -/
theorem encodedLength_interpolateWords (tail : List Bool) (nodes values : List (List Bool)) :
    (encList encBits (interpolateWords tail nodes values)).length =
      nodes.length * (2 * tail.length + 1) := by
  rw [length_encList_of_forall encBits, length_interpolateWords]
  intro c hc
  simp only [encBits_apply, length_of_mem_interpolateWords hc]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The coefficient-list interpolator runs in polynomial time in the modulus and the explicit
lists of node and value words. -/
@[fun_prop]
theorem computableInPolyTime_interpolateWords {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {nodes values : I → List (List Bool)}
    (htail : ComputableInPolyTime tail enc encBits)
    (hnodes : ComputableInPolyTime nodes enc (encList encBits))
    (hvalues : ComputableInPolyTime values enc (encList encBits)) :
    ComputableInPolyTime (fun i => interpolateWords (tail i) (nodes i) (values i))
      enc (encList encBits) := by
  polytime [interpolateWords]

/-- At distinct decoded nodes over the supplied binary field, interpolation gives the
decoded value at each node. Only the modulus-width prefix of a word is used. -/
theorem eval_interpolateWords (tail : List Bool)
    [hfield : Fact (Irreducible (polyOfBits (tail ++ [true])))]
    (nodes values : List (List Bool)) :
    let decode := BinaryField.fieldOfBits (BinaryField.modulusBasis tail)
    Function.Injective (fun i : Fin nodes.length => decode (nodes.getD i [])) →
    ∀ i : Fin nodes.length,
      (ofCoeffList ((interpolateWords tail nodes values).map decode)).eval
        (decode (nodes.getD i [])) = decode (values.getD i []) := by
  intro decode hnodes i
  let fl := tail.map Bool.toNat
  let v := nodes.map (List.map Bool.toNat)
  let y := values.map (List.map Bool.toNat)
  let e := galoisBinaryEquiv tail
  have hv : v.length = nodes.length := List.length_map _
  have hexpand := galoisBinaryEquiv_val_getD_bits tail
  have hinv (j : ℕ) (hj : j < v.length) :
      GaloisRingArith.val 1 fl (GaloisRingArith.basisDen 1 fl v j) *
        GaloisRingArith.val 1 fl (GaloisRingArith.inv 1 fl (GaloisRingArith.basisDen 1 fl v j)) =
          1 := by
    refine GaloisRingArith.val_mul_inv_of_isUnit (by
      rw [map_monicOf_bits]
      exact hfield.out) (GaloisRingArith.isUnit_val_basisDen (v := v) ?_ ⟨j, hj⟩)
    intro a b hab
    apply (isUnit_map_iff e _).mp
    rw [map_sub, hexpand, hexpand, isUnit_iff_ne_zero, sub_ne_zero]
    intro h
    exact hab ((Fin.cast_injective hv) (hnodes (a₁ := Fin.cast hv a) (a₂ := Fin.cast hv b) h))
  let P := GaloisRingArith.pval 1 fl (GaloisRingArith.interp 1 fl v y)
  calc
    _ = (P.map e.toAlgHom.toRingHom).eval (e (GaloisRingArith.val 1 fl (v.getD i []))) := by
      rw [galoisBinaryEquiv_pval, hexpand]
      simp only [interpolateWords, List.map_map, Function.comp_def, decode, fl, v, y]
    _ = e (GaloisRingArith.val 1 fl (y.getD i [])) := by
      change (P.map e.toAlgHom.toRingHom).eval
        (e.toAlgHom.toRingHom (GaloisRingArith.val 1 fl (v.getD i []))) = _
      rw [eval_map_apply]
      exact congrArg e (GaloisRingArith.eval_pval_interp v y hinv (hv.symm ▸ i.isLt))
    _ = _ := hexpand values i

/-- The decoded interpolant has degree strictly below the number of input nodes. -/
theorem degree_interpolateWords_lt (tail : List Bool) (nodes values : List (List Bool)) :
    let decode := BinaryField.fieldOfBits (BinaryField.modulusBasis tail)
    (ofCoeffList ((interpolateWords tail nodes values).map decode)).degree < nodes.length := by
  intro decode
  let fl := tail.map Bool.toNat
  let v := nodes.map (List.map Bool.toNat)
  let y := values.map (List.map Bool.toNat)
  have h := galoisBinaryEquiv_pval tail (GaloisRingArith.interp 1 fl v y)
  simp only [interpolateWords, List.map_map, Function.comp_def, decode]
  rw [← h]
  exact degree_map_le.trans_lt (by
    simpa only [v, List.length_map] using
      GaloisRingArith.degree_pval_interp_lt (p := 1) (fl := fl) v y)

end Cslib.BinaryField
