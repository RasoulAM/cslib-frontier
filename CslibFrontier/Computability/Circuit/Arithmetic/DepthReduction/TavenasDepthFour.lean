/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.Balanced
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.DepthFourBound
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Monomials
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.LinarithCast

/-!
# Tavenas's depth-four reduction and monomial-counting lower bounds

Formalizes Tavenas's homogeneous depth-four chasm (`ΣΠ^{[a]}ΣΠ^{[b]}`), its exact bridges to
`SPCircuit` and `SPFormula`, and its Section 7 monomial-counting lower bounds for the determinant
and permanent over arbitrary commutative semirings and rings
[Tavenas2015, §§2-3 & §§6-7, pp. 5, 10-14], building on [AgrawalVinay2008] and [Koiran2012].

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthReduction.HomogDepthFourCircuit`: layered `ΣΠΣΠ` circuits.
* `Cslib.Circuits.Arithmetic.DepthReduction.HomogDepthFourCircuit.IsHomogeneous`: homogeneity.
* `Cslib.Circuits.Arithmetic.DepthReduction.HomogDepthFourCircuit.toSPCircuit`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogDepthFourCircuit.toSPFormula`: bridges.
* `Cslib.Circuits.Arithmetic.DepthReduction.monomialSupport`: union of monomial supports
  ([Tavenas2015, §7 Def. 5, p. 12]).

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_of_mulBalancedCircuit`:
  Tavenas Lemma 3 ([Tavenas2015, §6 Lemma 3, pp. 10-12]).
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_component`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_of_circuit`: Theorem 1.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_perm_of_mem_VP`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_det`: Theorem 2 & `det`.
* `Cslib.Circuits.Arithmetic.DepthReduction.monomialSupport_sum_subset`,
  `Cslib.Circuits.Arithmetic.DepthReduction.card_monomialSupport_prod_le`: Tavenas Lemma 5.
* `Cslib.Circuits.Arithmetic.DepthReduction.size_lower_bound_of_topProdFanIn_le`: Lemma 6.
* `Cslib.Circuits.Arithmetic.DepthReduction.size_lower_bound_of_bottomFanIn_ge`: Theorem 3.
* `Cslib.Circuits.Arithmetic.DepthReduction.det_depthFour_tight`: Tavenas Corollary 3.

## References

* [S. Tavenas, *Improved bounds for reduction to depth 4 and depth 3*][Tavenas2015],
  arXiv:1304.5777v2, §2 (p. 5), §3 Theorems 1-2 (p. 5), §6 Lemmas 3-4 (pp. 10-12), and
  §7 Definitions 5-6, Lemmas 5-6, Theorem 3, and Corollary 3 (pp. 12-14).
* [M. Agrawal, V. Vinay, *Arithmetic Circuits: A Chasm at Depth Four*][AgrawalVinay2008]
* [P. Koiran, *Arithmetic circuits: The chasm at depth four gets wider*][Koiran2012]
* Reuses `SPCircuit` from `CslibFrontier/Computability/Circuit/Arithmetic/SPCircuit.lean`
  (author: Karn Seth), `detFamily`, `permFamily`, `genericMatrix`, and `detFamily_mem_VP` from
  `CslibFrontier/Computability/Circuit/Arithmetic/Determinant.lean` (authors: Paul Cadman,
  Samuel Schlesinger, Aviv Bar Natan), `card_support_permanent_genericMatrix` and
  `card_support_det_genericMatrix` from
  `CslibFrontier/Computability/Circuit/Arithmetic/Determinant/Monomials.lean` (authors: Swarat
  Chaudhuri, Samuel Schlesinger), `SPFormula.formalDegree` and
  `SPFormula.HasBottomProdFanInLe` from
  `CslibFrontier/Computability/Circuit/Arithmetic/ShiftedPartial/DepthFourBound.lean`,
  `Cslib.logb_add_choose_le` from `CslibFrontier/Foundations/Data/Nat/Choose/Real.lean` (authors:
  Samuel Schlesinger, OpenAI, Anthropic, PBC, Erik Demaine), `MvPolynomial.prod_X_eq_monomial` from
  `CslibFrontier/Foundations/Data/MvPolynomial/MonomialProd.lean` (authors: Phillipp Schoppmann,
  Samuel Schlesinger), and `Nat.half_pow_half_le_factorial` from
  `CslibFrontier/Foundations/Data/Nat/Factorial.lean`.
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial

universe u

/-! ### 1. Layered depth-four `ΣΠΣΠ` circuits, combinators, and bridges -/

/-- A layered depth-four `ΣΠΣΠ` arithmetic circuit over `K` in `n` variables
([Tavenas2015, §2, p. 5 and §§6-7, pp. 10-14]). -/
structure HomogDepthFourCircuit (K : Type u) (n : ℕ) where
  /-- Number of bottom multiplication gates (level 1). -/
  numBottomProd : ℕ
  /-- Variable-input list of each level-1 multiplication gate. -/
  bottomInputs : Fin numBottomProd → List (Fin n)
  /-- Number of bottom addition gates (level 2). -/
  numBottomSum : ℕ
  /-- Weighted level-1 children of each level-2 addition gate. -/
  bottomSumTerms : Fin numBottomSum → List (K × Fin numBottomProd)
  /-- Number of top multiplication gates (level 3, top sum fan-in). -/
  topFanIn : ℕ
  /-- Scalar coefficient of each level-3 gate into the top addition gate (level 4). -/
  topCoeff : Fin topFanIn → K
  /-- Level-2 children of each level-3 multiplication gate. -/
  topFactors : Fin topFanIn → List (Fin numBottomSum)

namespace HomogDepthFourCircuit
section Basic
variable {K : Type u} {n : ℕ}

/-- Monomial computed by level-1 multiplication gate `j`. -/
@[expose] noncomputable def bottomProdPoly [CommSemiring K] (D : HomogDepthFourCircuit K n)
    (j : Fin D.numBottomProd) : MvPolynomial (Fin n) K := ((D.bottomInputs j).map X).prod

/-- Polynomial computed by level-2 addition gate `q`. -/
@[expose] noncomputable def bottomSumPoly [CommSemiring K] (D : HomogDepthFourCircuit K n)
    (q : Fin D.numBottomSum) : MvPolynomial (Fin n) K :=
  ((D.bottomSumTerms q).map fun t => MvPolynomial.C t.1 * D.bottomProdPoly t.2).sum

/-- Polynomial computed by level-3 multiplication gate `i`. -/
@[expose] noncomputable def topProdPoly [CommSemiring K] (D : HomogDepthFourCircuit K n)
    (i : Fin D.topFanIn) : MvPolynomial (Fin n) K := ((D.topFactors i).map D.bottomSumPoly).prod

/-- Output polynomial computed by the top addition gate (level 4). -/
@[expose] noncomputable def polynomial [CommSemiring K] (D : HomogDepthFourCircuit K n) :
    MvPolynomial (Fin n) K := ∑ i : Fin D.topFanIn, MvPolynomial.C (D.topCoeff i) * D.topProdPoly i

/-- Maximum fan-in of level-3 multiplication gates. -/
@[expose] def topProdFanIn (D : HomogDepthFourCircuit K n) : ℕ :=
  (Finset.univ : Finset (Fin D.topFanIn)).sup fun i => (D.topFactors i).length

/-- Maximum fan-in (degree) of level-1 bottom multiplication gates. -/
@[expose] def bottomDeg (D : HomogDepthFourCircuit K n) : ℕ :=
  (Finset.univ : Finset (Fin D.numBottomProd)).sup fun j => (D.bottomInputs j).length

/-- Total gate count (`1 + topFanIn + numBottomSum + numBottomProd`), matching `D.toSPCircuit.size`.
Adding `n` recovers Tavenas's node count including input leaves. -/
@[expose] def size (D : HomogDepthFourCircuit K n) : ℕ :=
  1 + D.topFanIn + D.numBottomSum + D.numBottomProd

/-- Syntactic homogeneity of degree `d`: level-2 gates combine equal-degree monomials and every
level-3 gate sums its factor degrees to `d`. -/
@[expose] def IsHomogeneous (D : HomogDepthFourCircuit K n) (d : ℕ) : Prop :=
  ∃ bottomDegOf : Fin D.numBottomSum → ℕ,
    (∀ q, ∀ t ∈ D.bottomSumTerms q, (D.bottomInputs t.2).length = bottomDegOf q) ∧
    (∀ i, ((D.topFactors i).map bottomDegOf).sum = d)

/-- Upper bound characterization for `topProdFanIn`. -/
@[simp] theorem topProdFanIn_le_iff (D : HomogDepthFourCircuit K n) {a : ℕ} :
    D.topProdFanIn ≤ a ↔ ∀ i : Fin D.topFanIn, (D.topFactors i).length ≤ a := by simp [topProdFanIn]
/-- Upper bound characterization for `bottomDeg`. -/
@[simp] theorem bottomDeg_le_iff (D : HomogDepthFourCircuit K n) {b : ℕ} :
    D.bottomDeg ≤ b ↔ ∀ j : Fin D.numBottomProd, (D.bottomInputs j).length ≤ b := by
  simp [bottomDeg]
/-- Every level-3 multiplication gate has fan-in at most `D.topProdFanIn`. -/
theorem length_topFactors_le_topProdFanIn (D : HomogDepthFourCircuit K n) (i : Fin D.topFanIn) :
    (D.topFactors i).length ≤ D.topProdFanIn := D.topProdFanIn_le_iff.mp le_rfl i
/-- Every level-1 multiplication gate has fan-in at most `D.bottomDeg`. -/
theorem length_bottomInputs_le_bottomDeg (D : HomogDepthFourCircuit K n) (j : Fin D.numBottomProd) :
    (D.bottomInputs j).length ≤ D.bottomDeg := D.bottomDeg_le_iff.mp le_rfl j

/-- Every level-1 gate computes a homogeneous polynomial of degree `(D.bottomInputs j).length`. -/
theorem isHomogeneous_bottomProdPoly [CommSemiring K] (D : HomogDepthFourCircuit K n)
    (j : Fin D.numBottomProd) : (D.bottomProdPoly j).IsHomogeneous (D.bottomInputs j).length := by
  unfold bottomProdPoly
  induction D.bottomInputs j with
  | nil => simpa using isHomogeneous_one (Fin n) K
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm _ 1]
    exact (isHomogeneous_X K x).mul ih

/-- Syntactic homogeneity implies semantic homogeneity of degree `d`. -/
theorem IsHomogeneous.isHomogeneous_polynomial [CommSemiring K] {D : HomogDepthFourCircuit K n}
    {d : ℕ} (hD : D.IsHomogeneous d) : D.polynomial.IsHomogeneous d := by
  obtain ⟨degOf, hbot, htop⟩ := hD
  have hL : ∀ (k : ℕ) (L : List (K × Fin D.numBottomProd)),
      (∀ t ∈ L, (D.bottomInputs t.2).length = k) →
      ((L.map fun t : K × Fin D.numBottomProd =>
        MvPolynomial.C t.1 * D.bottomProdPoly t.2).sum).IsHomogeneous k := by
    intro k L
    induction L with
    | nil => exact fun _ => by simpa using isHomogeneous_zero (Fin n) K k
    | cons t tl ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      exact ((h t List.mem_cons_self ▸ D.isHomogeneous_bottomProdPoly t.2).C_mul t.1).add
        (ih fun t' ht' => h t' (.tail t ht'))
  have hprod : ∀ L : List (Fin D.numBottomSum),
      ((L.map D.bottomSumPoly).prod).IsHomogeneous ((L.map degOf).sum) := fun L => by
    induction L with
    | nil => simpa using isHomogeneous_one (Fin n) K
    | cons q qs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact (hL (degOf q) (D.bottomSumTerms q) (hbot q)).mul ih
  exact IsHomogeneous.sum _ _ _ fun i _ => (htop i ▸ hprod (D.topFactors i)).C_mul (D.topCoeff i)

/-! #### Internal combinators: `rename`, `sumFin`, and `ofMonomials` -/

private def rename {m : ℕ} (ι : Fin m → Fin n) (D : HomogDepthFourCircuit K m) :
    HomogDepthFourCircuit K n where
  numBottomProd := D.numBottomProd
  bottomInputs j := (D.bottomInputs j).map ι
  numBottomSum := D.numBottomSum
  bottomSumTerms := D.bottomSumTerms
  topFanIn := D.topFanIn
  topCoeff := D.topCoeff
  topFactors := D.topFactors

private theorem polynomial_rename [CommSemiring K] {m : ℕ} (ι : Fin m → Fin n)
    (D : HomogDepthFourCircuit K m) :
    (D.rename ι).polynomial = MvPolynomial.rename ι D.polynomial := by
  have h1 : ∀ j, (D.rename ι).bottomProdPoly j = MvPolynomial.rename ι (D.bottomProdPoly j) :=
    fun j => by
      simp only [bottomProdPoly, rename, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun x _ => by simp)
  have h2 : ∀ q, (D.rename ι).bottomSumPoly q = MvPolynomial.rename ι (D.bottomSumPoly q) :=
    fun q => by
      dsimp only [bottomSumPoly]
      rw [show (D.rename ι).bottomSumTerms = D.bottomSumTerms from rfl, map_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      change MvPolynomial.C t.1 * (D.rename ι).bottomProdPoly t.2 =
        MvPolynomial.rename ι (MvPolynomial.C t.1 * D.bottomProdPoly t.2)
      rw [map_mul, rename_C, h1]
  have h3 : ∀ i, (D.rename ι).topProdPoly i = MvPolynomial.rename ι (D.topProdPoly i) :=
    fun i => by
      dsimp only [topProdPoly]
      rw [show (D.rename ι).topFactors = D.topFactors from rfl, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun q _ => h2 q)
  dsimp only [polynomial]
  rw [show (D.rename ι).topCoeff = D.topCoeff from rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, rename_C, h3]

private theorem IsHomogeneous.rename {m d : ℕ} {D : HomogDepthFourCircuit K m}
    (hD : D.IsHomogeneous d) (ι : Fin m → Fin n) : (D.rename ι).IsHomogeneous d := by
  obtain ⟨degOf, hbot, htop⟩ := hD
  exact ⟨degOf, fun q t ht => by simpa [HomogDepthFourCircuit.rename] using hbot q t ht, htop⟩

private theorem topProdFanIn_rename {m : ℕ} (ι : Fin m → Fin n)
    (D : HomogDepthFourCircuit K m) : (D.rename ι).topProdFanIn = D.topProdFanIn := rfl

private theorem bottomDeg_rename {m : ℕ} (ι : Fin m → Fin n)
    (D : HomogDepthFourCircuit K m) : (D.rename ι).bottomDeg = D.bottomDeg :=
  Finset.sup_congr rfl fun _ _ => List.length_map ι

private theorem size_rename {m : ℕ} (ι : Fin m → Fin n)
    (D : HomogDepthFourCircuit K m) : (D.rename ι).size = D.size := rfl

private def sumFin {m : ℕ} (Ds : Fin m → HomogDepthFourCircuit K n) :
    HomogDepthFourCircuit K n where
  numBottomProd := ∑ r : Fin m, (Ds r).numBottomProd
  bottomInputs j := (Ds (finSigmaFinEquiv.symm j).1).bottomInputs (finSigmaFinEquiv.symm j).2
  numBottomSum := ∑ r : Fin m, (Ds r).numBottomSum
  bottomSumTerms q :=
    let p := finSigmaFinEquiv.symm q
    ((Ds p.1).bottomSumTerms p.2).map fun t => (t.1, finSigmaFinEquiv ⟨p.1, t.2⟩)
  topFanIn := ∑ r : Fin m, (Ds r).topFanIn
  topCoeff i := (Ds (finSigmaFinEquiv.symm i).1).topCoeff (finSigmaFinEquiv.symm i).2
  topFactors i :=
    let p := finSigmaFinEquiv.symm i
    ((Ds p.1).topFactors p.2).map fun q => finSigmaFinEquiv ⟨p.1, q⟩

private theorem polynomial_sumFin [CommSemiring K] {m : ℕ}
    (Ds : Fin m → HomogDepthFourCircuit K n) :
    (sumFin Ds).polynomial = ∑ r : Fin m, (Ds r).polynomial := by
  have h1 (r : Fin m) (j : Fin (Ds r).numBottomProd) :
      (sumFin Ds).bottomProdPoly (finSigmaFinEquiv ⟨r, j⟩) = (Ds r).bottomProdPoly j := by
    simp only [bottomProdPoly, sumFin]
    rw [Equiv.symm_apply_apply]
  have h2 (r : Fin m) (q : Fin (Ds r).numBottomSum) :
      (sumFin Ds).bottomSumPoly (finSigmaFinEquiv ⟨r, q⟩) = (Ds r).bottomSumPoly q := by
    simp only [bottomSumPoly, sumFin]
    rw [Equiv.symm_apply_apply, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ =>
      congrArg (MvPolynomial.C t.1 * ·) (h1 r t.2))
  have h3 (r : Fin m) (i : Fin (Ds r).topFanIn) :
      (sumFin Ds).topProdPoly (finSigmaFinEquiv ⟨r, i⟩) = (Ds r).topProdPoly i := by
    simp only [topProdPoly, sumFin]
    rw [Equiv.symm_apply_apply, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun q _ => h2 r q)
  let e : Fin (sumFin Ds).topFanIn ≃ Σ r : Fin m, Fin (Ds r).topFanIn := finSigmaFinEquiv.symm
  rw [polynomial, Fintype.sum_equiv e _ fun p =>
      MvPolynomial.C ((Ds p.1).topCoeff p.2) * (Ds p.1).topProdPoly p.2]
  · exact Fintype.sum_sigma _
  · intro i
    have hi : finSigmaFinEquiv (e i) = i := Equiv.apply_symm_apply _ i
    exact congrArg (MvPolynomial.C ((Ds (e i).1).topCoeff (e i).2) * ·)
      (by simpa only [hi] using h3 (e i).1 (e i).2)

private theorem topProdFanIn_sumFin_le {m a : ℕ} (Ds : Fin m → HomogDepthFourCircuit K n)
    (h : ∀ r, (Ds r).topProdFanIn ≤ a) : (sumFin Ds).topProdFanIn ≤ a :=
  (topProdFanIn_le_iff _).mpr fun i => by
    simpa [sumFin] using
      ((Ds (finSigmaFinEquiv.symm i).1).length_topFactors_le_topProdFanIn _).trans (h _)

private theorem bottomDeg_sumFin_le {m b : ℕ} (Ds : Fin m → HomogDepthFourCircuit K n)
    (h : ∀ r, (Ds r).bottomDeg ≤ b) : (sumFin Ds).bottomDeg ≤ b :=
  (bottomDeg_le_iff _).mpr fun j =>
    ((Ds (finSigmaFinEquiv.symm j).1).length_bottomInputs_le_bottomDeg _).trans (h _)

private theorem size_sumFin_le {m : ℕ} (Ds : Fin m → HomogDepthFourCircuit K n) :
    (sumFin Ds).size ≤ 1 + ∑ r : Fin m, (Ds r).size := by
  simp only [size, sumFin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private def ofMonomials [One K] (L : List (K × List (Fin n))) : HomogDepthFourCircuit K n where
  numBottomProd := L.length
  bottomInputs j := L[j].2
  numBottomSum := 1
  bottomSumTerms _ := List.ofFn fun j : Fin L.length => (L[j].1, j)
  topFanIn := 1
  topCoeff _ := 1
  topFactors _ := [0]

private theorem polynomial_ofMonomials [CommSemiring K]
    (L : List (K × List (Fin n))) :
    (ofMonomials L).polynomial = (L.map fun t => MvPolynomial.C t.1 * (t.2.map X).prod).sum := by
  dsimp only [polynomial, ofMonomials]
  rw [Fin.sum_univ_one]
  simp only [map_one, one_mul, topProdPoly, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, bottomSumPoly, bottomProdPoly, List.map_ofFn, Function.comp_def]
  exact congrArg List.sum (List.ext_getElem (by simp) fun a _ _ => by simp)

private theorem isHomogeneous_ofMonomials [One K] {L : List (K × List (Fin n))} {d : ℕ}
    (hL : ∀ t ∈ L, t.2.length = d) : (ofMonomials L).IsHomogeneous d := by
  refine ⟨fun _ => d, fun _ t ht => ?_, fun _ => by simp [ofMonomials]⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact hL L[j] (List.getElem_mem j.isLt)

private theorem topProdFanIn_ofMonomials [One K] (L : List (K × List (Fin n))) :
    (ofMonomials L).topProdFanIn = 1 :=
  Finset.sup_const (s := (Finset.univ : Finset (Fin 1))) Finset.univ_nonempty 1

private theorem bottomDeg_ofMonomials_le [One K] {L : List (K × List (Fin n))} {b : ℕ}
    (hL : ∀ t ∈ L, t.2.length ≤ b) : (ofMonomials L).bottomDeg ≤ b :=
  (bottomDeg_le_iff _).mpr fun j => hL L[j] (List.getElem_mem j.isLt)

private theorem size_ofMonomials [One K] (L : List (K × List (Fin n))) :
    (ofMonomials L).size = L.length + 3 :=
  Nat.add_comm 3 L.length

/-! #### Bridges to `SPCircuit` and `SPFormula` -/

/-- Exact compilation into an unbounded-fan-in `SPCircuit` of product-depth `≤ 2` and identical
`size`. -/
@[expose] def toSPCircuit (D : HomogDepthFourCircuit K n) : SPCircuit K n :=
  let l1 : Circuit (sigmaPiSignature K) n D.numBottomProd := Circuit.pi fun j =>
    Circuit.oneGate (SigmaPiOp.mul (D.bottomInputs j).length) fun a => (D.bottomInputs j)[a]
  let l2 : Circuit (sigmaPiSignature K) D.numBottomProd D.numBottomSum := Circuit.pi fun q =>
    Circuit.oneGate (SigmaPiOp.add (D.bottomSumTerms q).length fun a => (D.bottomSumTerms q)[a].1)
      fun a => (D.bottomSumTerms q)[a].2
  let l3 : Circuit (sigmaPiSignature K) D.numBottomSum D.topFanIn := Circuit.pi fun i =>
    Circuit.oneGate (SigmaPiOp.mul (D.topFactors i).length) fun a => (D.topFactors i)[a]
  let l4 : Circuit (sigmaPiSignature K) D.topFanIn 1 :=
    Circuit.oneGate (SigmaPiOp.add D.topFanIn D.topCoeff) id
  ((l4.comp l3).comp l2).comp l1

/-- `D.toSPCircuit` computes the same polynomial as `D`. -/
@[simp, scoped grind =] theorem polynomial_toSPCircuit [CommSemiring K]
    (D : HomogDepthFourCircuit K n) : D.toSPCircuit.polynomial = D.polynomial := by
  unfold toSPCircuit SPCircuit.polynomial
  simp only [Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_oneGate,
    sigmaPiInterpretationWith_add, sigmaPiInterpretationWith_mul, id_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (MvPolynomial.C (D.topCoeff i) * ·) ?_
  rw [topProdPoly, ← List.prod_ofFn]
  refine congrArg List.prod (List.ext_getElem (by simp) fun a _ _ => ?_)
  simp only [List.getElem_ofFn, List.getElem_map, bottomSumPoly, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun b _ _ => ?_)
  simp only [List.getElem_ofFn, List.getElem_map, bottomProdPoly, ← List.prod_ofFn]
  exact congrArg (MvPolynomial.C _ * ·)
    (congrArg List.prod (List.ext_getElem (by simp) fun c _ _ => by simp))

/-- `D.toSPCircuit` has the exact same gate count as `D`. -/
@[simp, scoped grind =] theorem size_toSPCircuit (D : HomogDepthFourCircuit K n) :
    D.toSPCircuit.size = D.size := by
  simp [toSPCircuit, size, Nat.add_comm]

/-- `D.toSPCircuit` has product-depth at most `2`. -/
theorem productDepth_toSPCircuit_le (D : HomogDepthFourCircuit K n) :
    D.toSPCircuit.productDepth ≤ 2 := by
  unfold toSPCircuit SPCircuit.productDepth
  have hpi : ∀ {m p} (op : Fin m → SigmaPiOp K) (w : (i : Fin m) → Fin (op i).arity → Fin p)
      (k : ℕ), (∀ i, (op i).mulCost ≤ k) →
      (Circuit.pi (σ := sigmaPiSignature K) fun i =>
        Circuit.oneGate (op i) (w i)).depthWith SigmaPiOp.mulCost ≤ k :=
    fun _ _ _ hk => Circuit.depthWith_pi_le _ _ fun i => by simpa using hk i
  exact (Circuit.depthWith_comp_le _ _ _).trans <|
    Nat.add_le_add ((Circuit.depthWith_comp_le _ _ _).trans <|
      Nat.add_le_add ((Circuit.depthWith_comp_le _ _ _).trans <|
        Nat.add_le_add (by simp : (Circuit.oneGate (σ := sigmaPiSignature K)
          (SigmaPiOp.add D.topFanIn D.topCoeff) id).depthWith SigmaPiOp.mulCost ≤ 0)
        (hpi _ _ 1 fun _ => by simp)) (hpi _ _ 0 fun _ => by simp)) (hpi _ _ 1 fun _ => by simp)

/-- Direct unfolding into an `SPFormula` of product-depth `≤ 2` and bottom fan-in `≤ D.bottomDeg`.
Empty factor lists emit `const 1` and empty level-2 sums emit `zero`, keeping remaining level-3
`mul` gates at product-depth `2`. -/
@[expose] def toSPFormula [One K] (D : HomogDepthFourCircuit K n) : SPFormula K n :=
  let botProd (j : Fin D.numBottomProd) : SPFormula K n :=
    SPFormula.mul fun a : Fin (D.bottomInputs j).length => .input (D.bottomInputs j)[a]
  let botSum (q : Fin D.numBottomSum) : SPFormula K n :=
    SPFormula.add (fun a : Fin (D.bottomSumTerms q).length => (D.bottomSumTerms q)[a].1)
      fun a => botProd (D.bottomSumTerms q)[a].2
  SPFormula.add D.topCoeff fun i =>
    if (D.topFactors i).isEmpty then SPFormula.const 1
    else if (D.topFactors i).any fun q => (D.bottomSumTerms q).isEmpty then SPFormula.zero
    else SPFormula.mul fun a : Fin (D.topFactors i).length => botSum (D.topFactors i)[a]

/-- `D.toSPFormula` computes the same polynomial as `D`. -/
@[simp, scoped grind =] theorem polynomial_toSPFormula [CommSemiring K]
    (D : HomogDepthFourCircuit K n) : D.toSPFormula.polynomial = D.polynomial := by
  unfold toSPFormula
  rw [SPFormula.polynomial_add]
  refine Finset.sum_congr rfl fun i _ => congrArg (MvPolynomial.C (D.topCoeff i) * ·) ?_
  split_ifs with hempty hany
  · simp [topProdPoly, List.isEmpty_iff.mp hempty]
  · obtain ⟨q, hq, hq0⟩ := by simpa [List.any_eq_true, List.isEmpty_iff] using hany
    rw [SPFormula.polynomial_zero, topProdPoly,
      List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, by simp [bottomSumPoly, hq0]⟩)]
  · rw [SPFormula.polynomial_mul, topProdPoly, ← List.prod_ofFn]
    refine congrArg List.prod (List.ext_getElem (by simp) fun a _ _ => ?_)
    simp only [List.getElem_ofFn, List.getElem_map, SPFormula.polynomial_add, bottomSumPoly,
      ← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem (by simp) fun b _ _ => ?_)
    simp only [List.getElem_ofFn, List.getElem_map, SPFormula.polynomial_mul,
      SPFormula.polynomial_input, bottomProdPoly, ← List.prod_ofFn]
    exact congrArg (MvPolynomial.C _ * ·)
      (congrArg List.prod (List.ext_getElem (by simp) fun c _ _ => by simp))

/-- `D.toSPFormula` has product-depth at most `2`. -/
theorem productDepth_toSPFormula_le [One K] (D : HomogDepthFourCircuit K n) :
    D.toSPFormula.productDepth ≤ 2 := by
  rw [toSPFormula, SPFormula.productDepth_add]
  exact Finset.sup_le fun _ _ => by split_ifs <;> simp

/-- `D.toSPFormula` satisfies `HasBottomProdFanInLe D.bottomDeg`. -/
theorem hasBottomProdFanInLe_toSPFormula [One K] (D : HomogDepthFourCircuit K n) :
    D.toSPFormula.HasBottomProdFanInLe D.bottomDeg := by
  intro i
  dsimp only [toSPFormula]
  split_ifs with hempty hany
  · trivial
  · exact fun j => Fin.elim0 j
  · have hne : 0 < (D.topFactors i).length :=
      List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr hempty)
    have hqne : ∀ a : Fin (D.topFactors i).length,
        0 < (D.bottomSumTerms (D.topFactors i)[a]).length := fun a =>
      List.length_pos_iff.mpr fun h0 => hany <|
        List.any_eq_true.mpr ⟨(D.topFactors i)[a], List.getElem_mem a.isLt, List.isEmpty_iff.mpr h0⟩
    refine ⟨fun hd1 => ?_, fun a b =>
      ⟨fun _ => D.length_bottomInputs_le_bottomDeg _, fun _ => trivial⟩⟩
    let a0 : Fin (D.topFactors i).length := ⟨0, hne⟩
    let b0 : Fin (D.bottomSumTerms (D.topFactors i)[a0]).length := ⟨0, hqne a0⟩
    let f (a : Fin (D.topFactors i).length) : SPFormula K n :=
      SPFormula.add (fun b : Fin (D.bottomSumTerms (D.topFactors i)[a]).length =>
        (D.bottomSumTerms (D.topFactors i)[a])[b].1) fun b => SPFormula.mul fun c :
        Fin (D.bottomInputs (D.bottomSumTerms (D.topFactors i)[a])[b].2).length =>
          .input (D.bottomInputs (D.bottomSumTerms (D.topFactors i)[a])[b].2)[c]
    have hsup1 : 1 ≤ (Finset.univ : Finset (Fin (D.topFactors i).length)).sup
        (fun a => (f a).productDepth) :=
      (le_trans (by simp) (Finset.le_sup (Finset.mem_univ b0)) : 1 ≤ (f a0).productDepth).trans
        (Finset.le_sup (f := fun a => (f a).productDepth) (Finset.mem_univ a0))
    change (SPFormula.mul f).productDepth = 1 at hd1
    rw [SPFormula.productDepth_mul] at hd1
    omega

/-- Syntactic homogeneity of degree `d` bounds `D.toSPFormula.formalDegree` by `d`. -/
theorem formalDegree_toSPFormula_le [One K] {D : HomogDepthFourCircuit K n} {d : ℕ}
    (hD : D.IsHomogeneous d) : D.toSPFormula.formalDegree ≤ d := by
  obtain ⟨degOf, hbot, htop⟩ := hD
  dsimp only [toSPFormula, SPFormula.formalDegree]
  refine Finset.sup_le fun i _ => ?_
  split_ifs
  · exact Nat.zero_le d
  · simp [SPFormula.formalDegree]
  · refine (Finset.sum_le_sum (g := fun a : Fin (D.topFactors i).length =>
      degOf (D.topFactors i)[a]) fun a _ => Finset.sup_le fun b _ => by
        simpa [SPFormula.formalDegree] using (hbot _ _ (List.getElem_mem b.isLt)).le).trans ?_
    rw [← List.sum_ofFn, ← htop i]
    exact le_of_eq (congrArg List.sum (List.ext_getElem (by simp) fun a _ _ => by simp))

end Basic
end HomogDepthFourCircuit

/-! ### 2. Tavenas Lemma 3: cutting a `MulBalancedCircuit` to depth four -/

section Lemma3
variable {K : Type u} [CommSemiring K]

private noncomputable def expToList {σ : Type*} (e : σ →₀ ℕ) : List σ :=
  e.support.toList.flatMap fun i => List.replicate (e i) i

private theorem length_expToList {σ : Type*} (e : σ →₀ ℕ) : (expToList e).length = e.degree := by
  simp [expToList, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finsupp.degree_apply]

private theorem prod_map_expToList {σ R : Type*} [CommMonoid R] (f : σ → R) (e : σ →₀ ℕ) :
    ((expToList e).map f).prod = e.prod fun i k => f i ^ k := by
  have h : ∀ L : List σ, ((L.flatMap fun i => List.replicate (e i) i).map f).prod =
      (L.map fun i => f i ^ e i).prod := fun L => by
    induction L with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
  simpa [expToList, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finsupp.prod]
    using h e.support.toList

private theorem sum_map_expToList {σ : Type*} (w : σ → ℕ) (e : σ →₀ ℕ) :
    ((expToList e).map w).sum = Finsupp.weight w e := by
  have h : ∀ L : List σ, ((L.flatMap fun i => List.replicate (e i) i).map w).sum =
      (L.map fun i => e i * w i).sum := fun L => by
    induction L with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
  simpa [expToList, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList,
    Finsupp.weight_apply, Finsupp.sum] using h e.support.toList

private noncomputable def cutCircuit {n : ℕ} (B : MulBalancedCircuit K n) (t b : ℕ)
    (eWire : Fin (B.circuit.size + n) ≃ Wire n B.circuit.size)
    (eE₁ : Fin (monomialExponentsLe (Fin n) b).card ≃ {α // α ∈ monomialExponentsLe (Fin n) b})
    (eE₃ : Fin (B.cutPoly t (B.circuit.outputs 0)).support.card ≃
      {e // e ∈ (B.cutPoly t (B.circuit.outputs 0)).support}) : HomogDepthFourCircuit K n where
  numBottomProd := (monomialExponentsLe (Fin n) b).card
  bottomInputs j := expToList (eE₁ j).val
  numBottomSum := B.circuit.size + n
  bottomSumTerms q := if hdeg : B.deg (eWire q) ≤ b then
      (B.wirePoly (eWire q)).support.attach.toList.map fun α =>
        ((B.wirePoly (eWire q)).coeff α.val, eE₁.symm ⟨α.val, mem_monomialExponentsLe.mpr <| by
          rw [Finsupp.degree_eq_weight_one]
          exact (B.isHomogeneous_wirePoly (eWire q)
            (MvPolynomial.mem_support_iff.mp α.property)).le.trans hdeg⟩)
    else []
  topFanIn := (B.cutPoly t (B.circuit.outputs 0)).support.card
  topCoeff i := (B.cutPoly t (B.circuit.outputs 0)).coeff (eE₃ i).val
  topFactors i := (expToList (eE₃ i).val).map eWire.symm

private theorem cutCircuit_bottomSumPoly {n : ℕ} (B : MulBalancedCircuit K n) (t b : ℕ)
    (eWire : Fin (B.circuit.size + n) ≃ Wire n B.circuit.size)
    (eE₁ : Fin (monomialExponentsLe (Fin n) b).card ≃ {α // α ∈ monomialExponentsLe (Fin n) b})
    (eE₃ : Fin (B.cutPoly t (B.circuit.outputs 0)).support.card ≃
      {e // e ∈ (B.cutPoly t (B.circuit.outputs 0)).support})
    (q : Fin (B.circuit.size + n)) (hq : B.deg (eWire q) ≤ b) :
    (cutCircuit B t b eWire eE₁ eE₃).bottomSumPoly q = B.wirePoly (eWire q) := by
  have hprod : ∀ j, (cutCircuit B t b eWire eE₁ eE₃).bottomProdPoly j =
      MvPolynomial.monomial (eE₁ j).val 1 := fun j => by
    simp only [cutCircuit, HomogDepthFourCircuit.bottomProdPoly, prod_map_expToList]
    simpa only [map_one, one_mul] using
      (MvPolynomial.monomial_eq (s := (eE₁ j).val) (a := (1 : K))).symm
  unfold HomogDepthFourCircuit.bottomSumPoly
  simp_rw [hprod]
  simp only [cutCircuit, hq, ↓reduceDIte, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
    ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  conv_rhs => rw [(B.wirePoly (eWire q)).as_sum]
  exact (Finset.sum_attach (B.wirePoly (eWire q)).support fun α =>
    MvPolynomial.C ((B.wirePoly (eWire q)).coeff α) * MvPolynomial.monomial α 1).trans
    (Finset.sum_congr rfl fun α _ => by
      rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one])

/-- **Tavenas Lemma 3** ([Tavenas2015, §6 Lemma 3, pp. 10-12]): cutting a homogeneous
`×`-balanced circuit `B` of size `S` and degree `d` at `t = ⌈d / a⌉` (`1 ≤ a ≤ d`) yields a
homogeneous depth-four circuit with `topProdFanIn ≤ 8 * a`, `bottomDeg ≤ d / a`,
`topFanIn ≤ choose (σ + 8 * a) (8 * a)`, `numBottomSum = σ`, and
`numBottomProd = choose (n + d / a) (d / a)` for `σ = S + n`. -/
theorem exists_homogDepthFourCircuit_of_mulBalancedCircuit {n a : ℕ}
    (B : MulBalancedCircuit K n) (ha : 1 ≤ a) (hd : a ≤ B.outDeg) :
    let σ := B.circuit.size + n
    ∃ D : HomogDepthFourCircuit K n,
      D.polynomial = B.circuit.polynomial ∧ D.IsHomogeneous B.outDeg ∧
      D.topProdFanIn ≤ 8 * a ∧ D.bottomDeg ≤ B.outDeg / a ∧
      D.topFanIn ≤ Nat.choose (σ + 8 * a) (8 * a) ∧ D.numBottomSum = σ ∧
      D.numBottomProd = Nat.choose (n + B.outDeg / a) (B.outDeg / a) := by
  classical
  intro σ
  set t := (B.outDeg + a - 1) / a
  set b := B.outDeg / a
  set P := B.cutPoly t (B.circuit.outputs 0)
  have hPdeg : P.totalDegree ≤ 8 * a :=
    (B.totalDegree_cutPoly_le t _).trans (B.cutDeg_le_eight_mul ha _)
  have hmax_le_b : max 1 (t - 1) ≤ b := max_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by
      have hmul : t * a ≤ B.outDeg + a - 1 := Nat.div_mul_le_self (B.outDeg + a - 1) a
      rw [Nat.sub_mul, one_mul]
      omega))
  let eWire : Fin σ ≃ Wire n B.circuit.size :=
    (Fintype.equivFinOfCardEq (by rw [Wire.card, Nat.add_comm])).symm
  let eE₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe (monomialExponentsLe (Fin n) b))).symm
  let eE₃ := (Fintype.equivFinOfCardEq (Fintype.card_coe P.support)).symm
  let D := cutCircuit B t b eWire eE₁ eE₃
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [← B.wirePoly_output, ← B.aeval_cutPoly t (B.circuit.outputs 0)]
    conv_rhs => rw [show B.cutPoly t (B.circuit.outputs 0) = P from rfl, P.as_sum, map_sum]
    refine (Fintype.sum_equiv (eE₃ : Fin D.topFanIn ≃ {e // e ∈ P.support})
      (fun i : Fin D.topFanIn => MvPolynomial.C (D.topCoeff i) * D.topProdPoly i)
      (fun e : {e // e ∈ P.support} =>
        MvPolynomial.C (P.coeff e.val) * e.val.prod fun v k => B.wirePoly v ^ k) fun i => ?_).trans
      ((Finset.sum_coe_sort P.support fun e =>
        MvPolynomial.C (P.coeff e) * e.prod fun v k => B.wirePoly v ^ k).trans
        (Finset.sum_congr rfl fun e _ => by rw [aeval_monomial, algebraMap_eq]))
    refine congrArg (MvPolynomial.C (P.coeff (eE₃ i).val) * ·) ?_
    change (((expToList (eE₃ i).val).map eWire.symm).map
      fun q : Fin σ => D.bottomSumPoly q).prod = _
    rw [List.map_map, List.map_congr_left (g := B.wirePoly) fun v hv => ?_, prod_map_expToList]
    have hvb := (B.cutPoly_support_deg t _ (eE₃ i).property
      (Finsupp.mem_support_iff.mpr (by simpa [expToList] using hv))).2.trans hmax_le_b
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      cutCircuit_bottomSumPoly B t b eWire eE₁ eE₃ (eWire.symm v) (by simpa using hvb)
  · refine ⟨fun q => B.deg (eWire q), fun q term hterm => ?_, fun i => by
      simp only [D, cutCircuit, List.map_map, Function.comp_def, Equiv.apply_symm_apply,
        sum_map_expToList]
      exact B.isWeightedHomogeneous_cutPoly t _ (MvPolynomial.mem_support_iff.mp (eE₃ i).property)⟩
    simp only [D, cutCircuit] at hterm
    split_ifs at hterm with hq
    · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hterm
      simp only [D, cutCircuit, Equiv.apply_symm_apply, length_expToList,
        Finsupp.degree_eq_weight_one]
      exact B.isHomogeneous_wirePoly (eWire q) (MvPolynomial.mem_support_iff.mp α.property)
    · cases hterm
  · exact (HomogDepthFourCircuit.topProdFanIn_le_iff _).mpr fun i => by
      simp only [D, cutCircuit, List.length_map, length_expToList]
      exact (MvPolynomial.le_totalDegree (eE₃ i).property).trans hPdeg
  · exact (HomogDepthFourCircuit.bottomDeg_le_iff _).mpr fun j => by
      simp only [D, cutCircuit, length_expToList]
      exact mem_monomialExponentsLe.mp (eE₁ j).property
  · exact (Finset.card_le_card (fun e he => mem_monomialExponentsLe.mpr
      ((MvPolynomial.le_totalDegree he).trans hPdeg) :
        P.support ⊆ monomialExponentsLe (Wire n B.circuit.size) (8 * a))).trans
      (by rw [card_monomialExponentsLe, Wire.card, Nat.add_comm n B.circuit.size,
        Nat.choose_symm_add])
  · exact (card_monomialExponentsLe (σ := Fin n) b).trans
      (by rw [Fintype.card_fin, Nat.choose_symm_add])

end Lemma3

/-! ### 3. Tavenas Lemma 4, Theorem 1, Theorem 2, and determinant depth-four upper bound -/

section UpperBounds

private theorem logb_add_two_ge_one (x : ℕ) : (1 : ℝ) ≤ Real.logb 2 ((x : ℝ) + 2) :=
  (Real.logb_self_eq_one one_lt_two).symm.trans_le <|
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) x])

private theorem choose_add_le_two_rpow_universal (k l : ℕ) :
    ((k + l).choose l : ℝ) ≤ (2 : ℝ) ^ (4 * (l : ℝ) * Real.logb 2 ((k : ℝ) + 2)) := by
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) := logb_add_two_ge_one k
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rcases le_or_gt l k with hlk | hkl
  · rw [← Real.rpow_logb two_pos one_lt_two.ne'
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left l k)))]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((Cslib.logb_add_choose_le hl hlk).trans ?_)
    have hlogle : Real.logb 2 ((k : ℝ) / l) ≤ Real.logb 2 ((k : ℝ) + 2) :=
      Real.logb_le_logb_of_le one_lt_two (div_pos (by cast_linarith) (by cast_linarith))
        ((div_le_self (Nat.cast_nonneg k) (by exact_mod_cast hl)).trans (by linarith))
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  · have h1 : ((k + l).choose l : ℝ) ≤ (2 : ℝ) ^ ((k + l : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.choose_le_two_pow (k + l) l
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hkl' : ((k + l : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by cast_linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) l]

private noncomputable abbrev tavenasLs (s d : ℕ) : ℝ := Real.logb 2 ((((d + 2) * (s + 2) : ℕ) : ℝ))
private noncomputable abbrev tavenasLn (n : ℕ) : ℝ := Real.logb 2 ((n : ℝ) + 2)

private theorem exists_ofMonomials_eq {K : Type u} [CommSemiring K] {n d : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous d) :
    ∃ D : HomogDepthFourCircuit K n,
      D.polynomial = p ∧ D.IsHomogeneous d ∧ D.topProdFanIn = 1 ∧ D.bottomDeg ≤ d ∧
      D.size ≤ Nat.choose (n + d) d + 3 := by
  classical
  let L : List (K × List (Fin n)) := p.support.toList.map fun e => (p.coeff e, expToList e)
  have hdeg : ∀ t ∈ L, t.2.length = d := fun t ht => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    rw [length_expToList, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp (Finset.mem_toList.mp he))
  refine ⟨HomogDepthFourCircuit.ofMonomials L, ?_,
    HomogDepthFourCircuit.isHomogeneous_ofMonomials hdeg,
    HomogDepthFourCircuit.topProdFanIn_ofMonomials L,
    HomogDepthFourCircuit.bottomDeg_ofMonomials_le fun t ht => (hdeg t ht).le, ?_⟩
  · simp only [HomogDepthFourCircuit.polynomial_ofMonomials, L, List.map_map, Function.comp_def,
      prod_map_expToList, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun e _ => (MvPolynomial.monomial_eq (s := e) (a := p.coeff e)).symm
  · rw [HomogDepthFourCircuit.size_ofMonomials]
    have hcard : L.length ≤ Nat.choose (n + d) d := by
      simp only [L, List.length_map, Finset.length_toList]
      exact (Finset.card_le_card fun e he => mem_monomialExponentsLe.mpr (by
        rw [Finsupp.degree_eq_weight_one]
        exact (hp (MvPolynomial.mem_support_iff.mp he)).le)).trans (by
        rw [card_monomialExponentsLe, Fintype.card_fin, Nat.choose_symm_add])
    omega

private theorem tavenas_params_props {n s d : ℕ} (hd : 1 ≤ d) :
    let L_s := tavenasLs s d
    let L_n := tavenasLn n
    let α := √((d : ℝ) * L_n / L_s)
    let β := √((d : ℝ) * L_s / L_n)
    let R := √((d : ℝ) * L_s * L_n)
    1 ≤ L_s ∧ 1 ≤ L_n ∧ 1 ≤ R ∧ α * L_s = R ∧ β * L_n = R ∧ α * β = d := by
  intro L_s L_n α β R
  have hLs1 : 1 ≤ L_s := (logb_add_two_ge_one 0).trans <|
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by exact_mod_cast (by nlinarith : 2 ≤ (d + 2) * (s + 2)))
  have hLn1 : 1 ≤ L_n := logb_add_two_ge_one n
  have hR1 : 1 ≤ R := by
    simpa [R] using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hLs1) hLn1)
  refine ⟨hLs1, hLn1, hR1, ?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (by linarith : 0 ≤ L_s), ← Real.sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by field_simp)
  · rw [← Real.sqrt_sq (by linarith : 0 ≤ L_n), ← Real.sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by field_simp)
  · rw [← Real.sqrt_mul (by positivity),
      show ((d : ℝ) * L_n / L_s) * ((d : ℝ) * L_s / L_n) = (d : ℝ) ^ 2 by field_simp,
      Real.sqrt_sq (Nat.cast_nonneg d)]

private theorem tavenas_Ls_le_R {d : ℕ} {L_s L_n : ℝ} (hd1 : 1 ≤ d) (hLs1 : 1 ≤ L_s)
    (hLn1 : 1 ≤ L_n) (hβd : √((d : ℝ) * L_s / L_n) < d) :
    L_s ≤ √((d : ℝ) * L_s * L_n) := by
  have hsq : (d : ℝ) * L_s / L_n < (d : ℝ) ^ 2 := by
    have h := mul_lt_mul'' hβd hβd (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at h
  have hLs_le : L_s ≤ (d : ℝ) * L_n := by
    have := (div_lt_iff₀ (by linarith : 0 < L_n)).mp hsq
    nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd1]
  simpa [Real.sqrt_sq (by linarith : 0 ≤ L_s)] using
    Real.sqrt_le_sqrt (by nlinarith : L_s ^ 2 ≤ (d : ℝ) * L_s * L_n)

private theorem logb_sigma_le {s d Hsz m Bsz : ℕ} (hH : Hsz ≤ (d + 1) ^ 2 * (s + 1))
    (hm : m ≤ s + 1) (hB : Bsz ≤ (Hsz + m + 1) ^ 4) :
    Real.logb 2 (((Bsz + m : ℕ) : ℝ) + 2) ≤ 9 * tavenasLs s d := by
  have hbase : Hsz + m + 1 ≤ (d + 2) ^ 2 * (s + 2) := by
    have hsq : (d + 2) ^ 2 = (d + 1) ^ 2 + 2 * d + 3 := by ring
    have := Nat.mul_le_mul (by omega : (d + 1) ^ 2 + 2 ≤ (d + 2) ^ 2)
      (show s + 1 ≤ s + 2 by omega)
    nlinarith
  have hB' : Bsz ≤ (d + 2) ^ 8 * (s + 2) ^ 4 :=
    (hB.trans (Nat.pow_le_pow_left hbase 4)).trans_eq (by ring)
  have hm2 : m + 2 ≤ (d + 2) ^ 8 * (s + 2) ^ 4 := by
    have := Nat.mul_le_mul
      ((by decide : 2 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left (show 2 ≤ d + 2 by omega) 8))
      (Nat.le_self_pow (by omega : 4 ≠ 0) (s + 2))
    omega
  have hpow : 2 * ((d + 2) ^ 8 * (s + 2) ^ 4) ≤ ((d + 2) * (s + 2)) ^ 9 := by
    calc 2 * ((d + 2) ^ 8 * (s + 2) ^ 4) = (2 * (d + 2) ^ 8) * (s + 2) ^ 4 := by ring
      _ ≤ ((d + 2) * (d + 2) ^ 8) * (s + 2) ^ 9 := Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (by omega))
          (Nat.pow_le_pow_right (by omega : 1 ≤ s + 2) (by omega : 4 ≤ 9))
      _ = ((d + 2) * (s + 2)) ^ 9 := by ring
  refine (Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast (by omega : Bsz + m + 2 ≤ ((d + 2) * (s + 2)) ^ 9) :
      ((Bsz + m : ℕ) : ℝ) + 2 ≤ ((((d + 2) * (s + 2) : ℕ) : ℝ)) ^ (9 : ℕ))).trans ?_
  rw [Real.logb_pow]
  norm_cast

private theorem exists_homogDepthFourCircuit_of_balanced_param {K : Type u} [CommSemiring K]
    {m n d k a : ℕ} {ι : Fin m → Fin n} (c : Circuit (arithSignature K) n 1)
    (c' : Circuit (arithSignature K) m 1) (hsz_eq : c'.size = c.size)
    (hren : MvPolynomial.rename ι (c'.polynomial 0) = c.polynomial 0)
    (hms : m ≤ c.size + 1) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hR1k : √((d : ℝ) * tavenasLs c.size d / tavenasLn n) < k) (ha1 : 1 ≤ a) (hak : a ≤ k)
    (haα : (a : ℝ) ≤ √((d : ℝ) * tavenasLn n / tavenasLs c.size d))
    (hka : ((k / a : ℕ) : ℝ) ≤ 2 * √((d : ℝ) * tavenasLs c.size d / tavenasLn n) + 1)
    (hbot_ch : (((m + k / a).choose (k / a) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (9 * √((d : ℝ) * tavenasLs c.size d * tavenasLn n))) :
    ∃ D : HomogDepthFourCircuit K n,
      D.polynomial = (c.polynomial 0).homogeneousComponent k ∧ D.IsHomogeneous k ∧
      (D.topProdFanIn : ℝ) ≤ 8 * √((d : ℝ) * tavenasLn n / tavenasLs c.size d) + 1 ∧
      (D.bottomDeg : ℝ) ≤ 2 * √((d : ℝ) * tavenasLs c.size d / tavenasLn n) + 1 ∧
      (D.size : ℝ) ≤ (2 : ℝ) ^ (290 * √((d : ℝ) * tavenasLs c.size d * tavenasLn n)) := by
  set L_s := tavenasLs c.size d
  set L_n := tavenasLn n
  set α := √((d : ℝ) * L_n / L_s)
  set R := √((d : ℝ) * L_s * L_n)
  have hd1 : 1 ≤ d := hk1.trans hkd
  obtain ⟨hLs1, hLn1, hR1, hαR, _, _⟩ := tavenas_params_props (n := n) (s := c.size) hd1
  have hLsR : L_s ≤ R := tavenas_Ls_le_R hd1 hLs1 hLn1 (hR1k.trans_le (by exact_mod_cast hkd))
  obtain ⟨H, hHpoly, hHdeg, hHsz⟩ := exists_homogCircuit_component c' k
  obtain ⟨B, hBpoly, hBdeg, hBsz⟩ := exists_mulBalancedCircuit_of_homogCircuit H
  have hHsz' : H.circuit.size ≤ (d + 1) ^ 2 * (c.size + 1) :=
    hsz_eq ▸ hHsz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
  set σ := B.circuit.size + m
  have hLσ : Real.logb 2 ((σ : ℝ) + 2) ≤ 9 * L_s := logb_sigma_le hHsz' hms hBsz
  obtain ⟨D₀, hDpoly, hDhom, hDtop, hDbot, hDtopFan, hDsum, hDprod⟩ :=
    exists_homogDepthFourCircuit_of_mulBalancedCircuit B ha1 ((hBdeg.trans hHdeg) ▸ hak)
  rw [hBdeg.trans hHdeg] at hDhom hDbot hDprod
  refine ⟨D₀.rename ι, by rw [HomogDepthFourCircuit.polynomial_rename, hDpoly, hBpoly, hHpoly,
    MvPolynomial.rename_homogeneousComponent, hren], hDhom.rename ι, ?_, ?_, ?_⟩
  · rw [HomogDepthFourCircuit.topProdFanIn_rename]
    cast_linarith
  · rw [HomogDepthFourCircuit.bottomDeg_rename]
    exact (Nat.cast_le.mpr hDbot).trans hka
  · rw [HomogDepthFourCircuit.size_rename]
    have hσ_le : (σ : ℝ) ≤ (2 : ℝ) ^ (9 * R) := by
      have := (Real.rpow_logb two_pos one_lt_two.ne' (by positivity : (0 : ℝ) < (σ : ℝ) + 2)).symm
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : Real.logb 2 ((σ : ℝ) + 2) ≤ 9 * R)
      linarith
    have htop_le : (D₀.topFanIn : ℝ) ≤ (2 : ℝ) ^ (288 * R) := by
      refine (Nat.cast_le.mpr hDtopFan).trans <| (choose_add_le_two_rpow_universal σ (8 * a)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have h0 : 0 ≤ Real.logb 2 ((σ : ℝ) + 2) := by linarith [logb_add_two_ge_one σ]
      have : 4 * ((8 * a : ℕ) : ℝ) * Real.logb 2 ((σ : ℝ) + 2) ≤ 32 * α * (9 * L_s) := by
        cast_nlinarith
      nlinarith [hαR]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (288 * R) := Real.one_le_rpow (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (9 * R) ≤ (2 : ℝ) ^ (288 * R) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hDs : (D₀.numBottomSum : ℝ) = σ := by exact_mod_cast hDsum
    have hDp : (D₀.numBottomProd : ℝ) ≤ (2 : ℝ) ^ (9 * R) := hDprod ▸ hbot_ch
    calc (D₀.size : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (288 * R) := by
          simp only [HomogDepthFourCircuit.size, Nat.cast_add, Nat.cast_one]
          norm_num
          linarith
      _ ≤ (2 : ℝ) ^ (290 * R) := (Real.rpow_add two_pos _ _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- Homogeneous-component depth-four reduction ([Tavenas2015, §3 Thm. 1, p. 5]): for `k ≤ d`
(`1 ≤ d`), `(c.polynomial 0).homogeneousComponent k` has a homogeneous degree-`k` depth-four
circuit with `topProdFanIn ≤ 8 * α + 1`, `bottomDeg ≤ 2 * β + 1`, and `size ≤ 2 ^ (290 * R)`. -/
theorem exists_homogDepthFourCircuit_component {K : Type u} [CommSemiring K]
    {n d k : ℕ} (c : Circuit (arithSignature K) n 1) (hd1 : 1 ≤ d) (hkd : k ≤ d) :
    let L_s := Real.logb 2 ((((d + 2) * (c.size + 2) : ℕ) : ℝ))
    let L_n := Real.logb 2 ((n : ℝ) + 2)
    let α := √((d : ℝ) * L_n / L_s)
    let β := √((d : ℝ) * L_s / L_n)
    let R := √((d : ℝ) * L_s * L_n)
    ∃ D : HomogDepthFourCircuit K n,
      D.polynomial = (c.polynomial 0).homogeneousComponent k ∧ D.IsHomogeneous k ∧
      (D.topProdFanIn : ℝ) ≤ 8 * α + 1 ∧ (D.bottomDeg : ℝ) ≤ 2 * β + 1 ∧
      (D.size : ℝ) ≤ (2 : ℝ) ^ (290 * R) := by
  intro L_s L_n α β R
  obtain ⟨hLs1, hLn1, hR1, hαR, hβR, hαβ⟩ := tavenas_params_props (n := n) (s := c.size) hd1
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  obtain ⟨m, ι, c', hm_le, _, hsz_eq, hren⟩ := exists_restricted_arithCircuit c
  have hmn : m ≤ n := hm_le.trans (min_le_left _ _)
  have hms : m ≤ c.size + 1 := hm_le.trans (min_le_right _ _)
  by_cases hR1k : (k : ℝ) ≤ β
  · obtain ⟨D₀, hpoly, hhom, htop, hbot, hsz⟩ :=
      exists_ofMonomials_eq ((c'.polynomial 0).homogeneousComponent k)
        (homogeneousComponent_isHomogeneous k _)
    refine ⟨D₀.rename ι, by rw [HomogDepthFourCircuit.polynomial_rename, hpoly,
      MvPolynomial.rename_homogeneousComponent, hren], hhom.rename ι,
      by simp only [HomogDepthFourCircuit.topProdFanIn_rename, htop, Nat.cast_one]
         linarith,
      (HomogDepthFourCircuit.bottomDeg_rename ι D₀).symm ▸
        ((Nat.cast_le.mpr hbot).trans (by linarith)), ?_⟩
    rw [HomogDepthFourCircuit.size_rename]
    have hpow : ((m + k).choose k : ℝ) ≤ (2 : ℝ) ^ (4 * R) :=
      (Nat.cast_le.mpr (Nat.choose_le_choose k (Nat.add_le_add_right hmn k))).trans <|
        (choose_add_le_two_rpow_universal n k).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * R) := Real.one_le_rpow (by norm_num) (by linarith)
    have h4 : (D₀.size : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (4 * R) := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      cast_linarith
    exact (h4.trans_eq (Real.rpow_add two_pos _ _).symm).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · push Not at hR1k
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp (hβ0.trans_lt hR1k))
    by_cases hR2k : (k : ℝ) ≤ α
    · refine exists_homogDepthFourCircuit_of_balanced_param c c' hsz_eq hren hms hk1 hkd hR1k
        hk1 le_rfl hR2k (by rw [Nat.div_self (by omega), Nat.cast_one]
                            linarith) ?_
      rw [Nat.div_self (by omega), Nat.choose_one_right]
      have hLsR := tavenas_Ls_le_R hd1 hLs1 hLn1 (hR1k.trans_le (by exact_mod_cast hkd))
      have hm_le_ds : ((m + 1 : ℕ) : ℝ) ≤ ((((d + 2) * (c.size + 2) : ℕ) : ℝ)) := by
        exact_mod_cast (by nlinarith : m + 1 ≤ (d + 2) * (c.size + 2))
      rw [← Real.rpow_logb two_pos one_lt_two.ne'
        (by positivity : (0 : ℝ) < ((((d + 2) * (c.size + 2) : ℕ) : ℝ)))] at hm_le_ds
      exact hm_le_ds.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · push Not at hR2k
      have hα1 : 1 < α := by
        nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < (d : ℝ) * L_s / L_n),
          hR1k.trans_le (hαβ.symm ▸ (by exact_mod_cast hkd : (k : ℝ) ≤ d))]
      let a := Nat.floor α
      have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hα1.le).ne'
      have haα : (a : ℝ) ≤ α := Nat.floor_le (by linarith)
      have hka_le : ((k / a : ℕ) : ℝ) ≤ 2 * β := by
        have : ((k / a : ℕ) : ℝ) * a ≤ d := by exact_mod_cast (Nat.div_mul_le_self k a).trans hkd
        have : α ≤ 2 * (a : ℝ) := by
          linarith [Nat.lt_floor_add_one α, (Nat.one_le_cast (α := ℝ)).mpr ha1]
        have : (d : ℝ) ≤ 2 * β * a := hαβ ▸ (by nlinarith)
        nlinarith
      exact exists_homogDepthFourCircuit_of_balanced_param c c' hsz_eq hren hms hk1 hkd hR1k
        ha1 (by exact_mod_cast haα.trans hR2k.le) haα (by linarith) <|
        (Nat.cast_le.mpr (Nat.choose_le_choose (k / a) (Nat.add_le_add_right hmn _))).trans <|
          (choose_add_le_two_rpow_universal n (k / a)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))

private theorem nat_add_one_le_two_rpow_sqrt {d : ℕ} {L_s L_n : ℝ} (hLn : 1 ≤ L_n)
    (hLs : Real.logb 2 ((d + 1 : ℕ) : ℝ) ≤ L_s) :
    ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ √((d : ℝ) * L_s * L_n) := by
  have h2 : Real.logb 2 ((d + 1 : ℕ) : ℝ) ≤ d :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by exact_mod_cast Nat.lt_two_pow_self (n := d))).trans_eq (Real.logb_two_pow d)
  have hlog0 : 0 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ d + 1))
  have hsq1 : Real.logb 2 ((d + 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) * L_s := by
    rw [sq]
    exact mul_le_mul h2 hLs hlog0 (Nat.cast_nonneg d)
  have hsq := hsq1.trans
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) (hlog0.trans hLs)) hLn)
  rw [← Real.rpow_logb two_pos one_lt_two.ne' (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((Real.sqrt_sq hlog0).symm.trans_le (Real.sqrt_le_sqrt hsq))

/-- **Tavenas Theorem 1** ([Tavenas2015, §3 Thm. 1, p. 5 and §6, pp. 10-11]): every `n`-variate
polynomial of degree `≤ d` (`1 ≤ d`) computed by a size-`s` fan-in-two arithmetic circuit has a
depth-four circuit with `topProdFanIn ≤ 8 * α + 1`, `bottomDeg ≤ 2 * β + 1`, and
`size ≤ 2 ^ (292 * R)`, preserving homogeneity of degree `d`. -/
theorem exists_homogDepthFourCircuit_of_circuit {K : Type u} [CommSemiring K] {n d : ℕ}
    (c : Circuit (arithSignature K) n 1) (hd1 : 1 ≤ d) (hdeg : (c.polynomial 0).totalDegree ≤ d) :
    let L_s := Real.logb 2 ((((d + 2) * (c.size + 2) : ℕ) : ℝ))
    let L_n := Real.logb 2 ((n : ℝ) + 2)
    let α := √((d : ℝ) * L_n / L_s)
    let β := √((d : ℝ) * L_s / L_n)
    let R := √((d : ℝ) * L_s * L_n)
    ∃ D : HomogDepthFourCircuit K n,
      D.polynomial = c.polynomial 0 ∧
      ((c.polynomial 0).IsHomogeneous d → D.IsHomogeneous d) ∧
      (D.topProdFanIn : ℝ) ≤ 8 * α + 1 ∧
      (D.bottomDeg : ℝ) ≤ 2 * β + 1 ∧
      (D.size : ℝ) ≤ (2 : ℝ) ^ (292 * R) := by
  classical
  intro L_s L_n α β R
  obtain ⟨_, hLn1, hR1, -, -, -⟩ := tavenas_params_props (n := n) (s := c.size) hd1
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  by_cases hhom : (c.polynomial 0).IsHomogeneous d
  · obtain ⟨D, hpoly, hDhom, htop, hbot, hsz⟩ := exists_homogDepthFourCircuit_component c hd1 le_rfl
    exact ⟨D, hpoly.trans (by simpa using homogeneousComponent_of_mem hhom (m := d)),
      fun _ => hDhom, htop, hbot,
      hsz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩
  · choose Ds hDpoly _ hDtop hDbot hDsz using fun k : Fin (d + 1) =>
      exists_homogDepthFourCircuit_component c hd1 (Nat.lt_succ_iff.mp k.isLt)
    refine ⟨HomogDepthFourCircuit.sumFin Ds, ?_, fun h => absurd h hhom,
      (Nat.cast_le.mpr (HomogDepthFourCircuit.topProdFanIn_sumFin_le Ds fun r =>
        Nat.le_floor (hDtop r))).trans (Nat.floor_le (by linarith)),
      (Nat.cast_le.mpr (HomogDepthFourCircuit.bottomDeg_sumFin_le Ds fun r =>
        Nat.le_floor (hDbot r))).trans (Nat.floor_le (by linarith)), ?_⟩
    · rw [HomogDepthFourCircuit.polynomial_sumFin, Finset.sum_congr rfl fun r _ => hDpoly r,
        Fin.sum_univ_eq_sum_range (fun k => (c.polynomial 0).homogeneousComponent k) (d + 1)]
      exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hk =>
        homogeneousComponent_eq_zero k _
          (Nat.succ_le_iff.mp (not_lt.mp (Finset.mem_range.not.mp hk)))).symm.trans
        (c.polynomial 0).sum_homogeneousComponent
    · have hd_pow : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ R := nat_add_one_le_two_rpow_sqrt hLn1
        (Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by exact_mod_cast (by nlinarith : d + 1 ≤ (d + 2) * (c.size + 2))))
      have hsum_sz : ((HomogDepthFourCircuit.sumFin Ds).size : ℝ) ≤
          1 + ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (290 * R) := by
        have hle := Nat.cast_le (α := ℝ).mpr (HomogDepthFourCircuit.size_sumFin_le Ds)
        push_cast at hle
        have hsum_le : ∑ r : Fin (d + 1), ((Ds r).size : ℝ) ≤
            ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (290 * R) :=
          (Finset.sum_le_sum fun r _ => (hDsz r : ((Ds r).size : ℝ) ≤ (2 : ℝ) ^ (290 * R))).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              R, L_s, L_n])
        exact hle.trans (add_le_add_right hsum_le 1)
      have hge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (290 * R) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ d + 1))
          (Real.one_le_rpow (by norm_num) (by linarith))
      calc ((HomogDepthFourCircuit.sumFin Ds).size : ℝ)
          ≤ (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ R * (2 : ℝ) ^ (290 * R)) := by
            rw [Real.rpow_one]
            exact (by linarith : _ ≤ 2 * (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (290 * R))).trans
              (by gcongr)
        _ ≤ (2 : ℝ) ^ (292 * R) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem exists_pow_bound_of_polynomiallyBounded {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ M : ℕ, 3 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (n + 2) * (f n + 2) ≤ (n + 2) ^ M := by
  obtain ⟨C, d, hCd⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨C + d + 3, by omega, fun n _ => ?_⟩
  have h1 : f n + 2 ≤ (C + 2) * (n + 2) ^ d := by
    have := Nat.one_le_pow d (n + 2) (by omega)
    have := (hCd n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) d))
    nlinarith
  have hC : C + 2 ≤ (n + 2) ^ (C + 2) :=
    (Nat.lt_two_pow_self (n := C + 2)).le.trans (Nat.pow_le_pow_left (by omega) _)
  calc (n + 2) * (f n + 2) ≤ (n + 2) * ((n + 2) ^ (C + 2) * (n + 2) ^ d) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ hC))
    _ = (n + 2) ^ (C + d + 3) := by
        rw [← pow_add, ← pow_succ', show C + 2 + d + 1 = C + d + 3 by omega]

private theorem exists_homogDepthFourCircuit_of_polySize {K : Type u} [CommSemiring K]
    (f : ∀ n, MvPolynomial (Fin (n * n)) K) (hhom : ∀ n, (f n).IsHomogeneous n)
    (c : ∀ n, Circuit (arithSignature K) (n * n) 1) (hc_poly : ∀ n, (c n).polynomial 0 = f n)
    (hc_size : PolynomiallyBounded fun n => (c n).size) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ D : HomogDepthFourCircuit K (n * n),
        D.polynomial = f n ∧ D.IsHomogeneous n ∧
        (D.topProdFanIn : ℝ) ≤ C * √(n : ℝ) ∧ (D.bottomDeg : ℝ) ≤ C * √(n : ℝ) ∧
        (D.size : ℝ) ≤ (2 : ℝ) ^ (C * √(n : ℝ) * Real.logb 2 ((n : ℝ) + 2)) := by
  obtain ⟨M, hM3, hM⟩ := exists_pow_bound_of_polynomiallyBounded hc_size
  let C : ℝ := 292 * √(2 * (M : ℝ)) + 20
  have hC : C = 292 * √(2 * (M : ℝ)) + 20 := rfl
  refine ⟨C, by positivity, fun n hn => ?_⟩
  obtain ⟨D, hDpoly, hDhom, hDtop, hDbot, hDsz⟩ :=
    exists_homogDepthFourCircuit_of_circuit (c n) hn (hc_poly n ▸ (hhom n).totalDegree_le)
  set L := tavenasLn n
  set L_s := tavenasLs (c n).size n
  set L_n := tavenasLn (n * n)
  have hL1 : 1 ≤ L := logb_add_two_ge_one n
  have hLs_ge : L ≤ L_s := Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast (by nlinarith : n + 2 ≤ (n + 2) * ((c n).size + 2)))
  have hLs_le : L_s ≤ (M : ℝ) * L := (Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast hM n hn : (((n + 2) * ((c n).size + 2) : ℕ) : ℝ) ≤
      ((n : ℝ) + 2) ^ M)).trans (by rw [Real.logb_pow])
  have hLn_ge : L ≤ L_n := Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast (by nlinarith : n + 2 ≤ n * n + 2))
  have hLn_le : L_n ≤ 2 * L := (Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast (by nlinarith : n * n + 2 ≤ (n + 2) ^ 2) :
      ((n * n : ℕ) : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (2 : ℕ))).trans
    (by simpa [L, tavenasLn] using (Real.logb_pow 2 ((n : ℝ) + 2) 2).le)
  have hsqn1 : 1 ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hM1 : (1 : ℝ) ≤ √(2 * (M : ℝ)) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * (M : ℝ) by cast_linarith)
  have hdiv : ∀ x y : ℝ, 1 ≤ y → (n : ℝ) * x ≤ 2 * (M : ℝ) * (n : ℝ) * y →
      √((n : ℝ) * x / y) ≤ √(2 * (M : ℝ)) * √(n : ℝ) := fun x y hy hxy => by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ (by linarith)).mpr hxy)
  have hα_le := hdiv L_n L_s (by linarith) <| by
    have : (n : ℝ) * L_n ≤ 2 * (n : ℝ) * L_s := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    cast_nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by linarith : 0 ≤ L_s)]
  have hβ_le := hdiv L_s L_n (by linarith) <| by
    have : 0 ≤ (M : ℝ) * (n : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_le : √((n : ℝ) * L_s * L_n) ≤ √(2 * (M : ℝ)) * √(n : ℝ) * L := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by linarith : 0 ≤ L),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hLs_le hLn_le (by linarith) (by positivity)) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  exact ⟨D, hDpoly.trans (hc_poly n), hDhom (hc_poly n ▸ hhom n), by nlinarith, by nlinarith,
    hDsz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))⟩

private theorem isHomogeneous_prod_genericMatrix {K : Type u} [CommSemiring K] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, genericMatrix K n (σ i) i).IsHomogeneous n := by
  simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i => genericMatrix K n (σ i) i) (fun _ => 1) fun i _ => by
      simpa [genericMatrix] using isHomogeneous_X (R := K) (finProdFinEquiv (σ i, i))

/-- **Tavenas Theorem 2** ([Tavenas2015, §3 Thm. 2, p. 5]): if `permFamily K ∈ VP K`, the `n × n`
permanent has homogeneous depth-four circuits of size `2 ^ (O(√n * log₂(n + 2)))` and `O(√n)`
multiplication fan-in. -/
theorem exists_homogDepthFourCircuit_perm_of_mem_VP {K : Type u} [CommSemiring K]
    (hperm : permFamily K ∈ VP K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ D : HomogDepthFourCircuit K (n * n),
        D.polynomial = (genericMatrix K n).permanent ∧ D.IsHomogeneous n ∧
        (D.topProdFanIn : ℝ) ≤ C * √(n : ℝ) ∧ (D.bottomDeg : ℝ) ≤ C * √(n : ℝ) ∧
        (D.size : ℝ) ≤ (2 : ℝ) ^ (C * √(n : ℝ) * Real.logb 2 ((n : ℝ) + 2)) := by
  obtain ⟨_, c, hc_size, hc_poly⟩ := hperm
  exact exists_homogDepthFourCircuit_of_polySize (fun n => (genericMatrix K n).permanent)
    (fun n => by
      rw [Matrix.permanent]
      exact IsHomogeneous.sum _ _ _ fun σ _ => isHomogeneous_prod_genericMatrix n σ)
    c hc_poly hc_size

/-- **Unconditional determinant depth-four upper bound**: over any commutative ring `K`, the
`n × n` determinant has homogeneous depth-four circuits of size `2 ^ (O(√n * log₂(n + 2)))` and
`O(√n)` multiplication fan-in. -/
theorem exists_homogDepthFourCircuit_det (K : Type u) [CommRing K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ D : HomogDepthFourCircuit K (n * n),
        D.polynomial = (genericMatrix K n).det ∧ D.IsHomogeneous n ∧
        (D.topProdFanIn : ℝ) ≤ C * √(n : ℝ) ∧ (D.bottomDeg : ℝ) ≤ C * √(n : ℝ) ∧
        (D.size : ℝ) ≤ (2 : ℝ) ^ (C * √(n : ℝ) * Real.logb 2 ((n : ℝ) + 2)) := by
  obtain ⟨_, c, hc_size, hc_poly⟩ := detFamily_mem_VP (K := K)
  refine exists_homogDepthFourCircuit_of_polySize (fun n => (genericMatrix K n).det)
    (fun n => by
      rw [Matrix.det_apply]
      refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul,
        ← map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin (n * n)) K)]
      exact (isHomogeneous_prod_genericMatrix n σ).C_mul _) c hc_poly hc_size

end UpperBounds

/-! ### 4. Tavenas Section 7: monomial-counting lower bounds (Lemmas 5-6, Theorem 3, Corollary 3) -/

section LowerBounds
variable {K : Type u}

/-- Union of monomial supports of a finite set of polynomials ([Tavenas2015, §7 Def. 5, p. 12]). -/
@[expose] noncomputable def monomialSupport [CommSemiring K] {σ : Type*}
    (E : Finset (MvPolynomial σ K)) : Finset (σ →₀ ℕ) :=
  open scoped Classical in E.biUnion MvPolynomial.support

/-- Membership characterization for `monomialSupport`. -/
@[simp] theorem mem_monomialSupport_iff [CommSemiring K] {σ : Type*}
    {E : Finset (MvPolynomial σ K)} {e : σ →₀ ℕ} :
    e ∈ monomialSupport E ↔ ∃ f ∈ E, e ∈ f.support := by classical simp [monomialSupport]

/-- **Tavenas Lemma 5 (sum closure)** ([Tavenas2015, §7 Lemma 5, p. 13]): if every polynomial in
`S` is a finite `K`-linear combination of polynomials in `E`, then
`monomialSupport S ⊆ monomialSupport E`. -/
theorem monomialSupport_sum_subset [CommSemiring K] {σ : Type*}
    {E S : Finset (MvPolynomial σ K)}
    (hS : ∀ q ∈ S, ∃ L : List (K × MvPolynomial σ K),
      (∀ t ∈ L, t.2 ∈ E) ∧ q = (L.map fun t => MvPolynomial.C t.1 * t.2).sum) :
    monomialSupport S ⊆ monomialSupport E := by
  classical
  intro e he
  obtain ⟨q, hqS, heq⟩ := mem_monomialSupport_iff.mp he
  obtain ⟨L, hLE, rfl⟩ := hS q hqS
  clear hqS hS
  induction L with
  | nil => simp at heq
  | cons t tl ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    rcases Finset.mem_union.mp (MvPolynomial.support_add heq) with ht | htl
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at ht
      exact mem_monomialSupport_iff.mpr ⟨t.2, hLE t List.mem_cons_self,
        MvPolynomial.mem_support_iff.mpr fun h0 => ht (by simp [h0])⟩
    · exact ih (fun u hu => hLE u (.tail t hu)) htl

private noncomputable def prodMonomials {σ : Type*} (M : Finset (σ →₀ ℕ)) (v : ℕ) :
    Finset (σ →₀ ℕ) :=
  open scoped Classical in
  Finset.univ.image fun φ : Fin v → Option M =>
    ∑ j : Fin v, match φ j with | none => 0 | some x => x.val

private theorem card_prodMonomials_le {σ : Type*} (M : Finset (σ →₀ ℕ)) (v : ℕ) :
    (prodMonomials M v).card ≤ (M.card + 1) ^ v := by
  classical exact Finset.card_image_le.trans (by simp [Fintype.card_option])

private theorem support_prod_list_subset_prodMonomials [CommSemiring K] {σ : Type*}
    {M : Finset (σ →₀ ℕ)} {v : ℕ} (L : List (MvPolynomial σ K)) (hlen : L.length ≤ v)
    (hM : ∀ p ∈ L, p.support ⊆ M) : L.prod.support ⊆ prodMonomials M v := by
  classical
  induction L generalizing v with
  | nil =>
    intro e he
    rw [List.prod_nil, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
    have he0 : e = 0 := by_contra fun hne => he (ite_eq_right hne)
    exact he0 ▸ Finset.mem_image.mpr ⟨fun _ => none, Finset.mem_univ _, by simp⟩
  | cons a tl ih =>
    cases v with
    | zero => simp at hlen
    | succ v' =>
      intro e he
      rw [List.prod_cons] at he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a tl.prod he)
      obtain ⟨φ', _, hφ'⟩ := Finset.mem_image.mp <|
        ih (Nat.succ_le_succ_iff.mp hlen) (fun p hp => hM p (.tail a hp)) he₂
      refine Finset.mem_image.mpr
        ⟨Fin.cons (some ⟨e₁, hM a List.mem_cons_self he₁⟩) φ', Finset.mem_univ _, ?_⟩
      rw [Fin.sum_univ_succ]
      simpa using congrArg (e₁ + ·) hφ'

/-- **Tavenas Lemma 5 (product closure)** ([Tavenas2015, §7 Lemma 5, p. 13]): if every polynomial
in `P` is a product of at most `v` polynomials from `E`, then
`(monomialSupport P).card ≤ ((monomialSupport E).card + 1) ^ v`. -/
theorem card_monomialSupport_prod_le [CommSemiring K] {σ : Type*}
    {E P : Finset (MvPolynomial σ K)} {v : ℕ}
    (hP : ∀ q ∈ P, ∃ L : List (MvPolynomial σ K), L.length ≤ v ∧ (∀ p ∈ L, p ∈ E) ∧ q = L.prod) :
    (monomialSupport P).card ≤ ((monomialSupport E).card + 1) ^ v := by
  refine (Finset.card_le_card fun e he => ?_).trans (card_prodMonomials_le (monomialSupport E) v)
  obtain ⟨q, hqP, heq⟩ := mem_monomialSupport_iff.mp he
  obtain ⟨L, hlen, hLE, rfl⟩ := hP q hqP
  exact support_prod_list_subset_prodMonomials L hlen
    (fun p hp _ h => mem_monomialSupport_iff.mpr ⟨p, hLE p hp, h⟩) heq

open scoped Classical in
private theorem bottomSum_support_subset [CommSemiring K] {n : ℕ}
    (D : HomogDepthFourCircuit K n) :
    monomialSupport (Finset.univ.image D.bottomSumPoly) ⊆
      monomialSupport (Finset.univ.image D.bottomProdPoly) := by
  refine monomialSupport_sum_subset fun p hp => ?_
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(D.bottomSumTerms q).map fun t => (t.1, D.bottomProdPoly t.2),
    fun t ht => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u.2),
    by simp [HomogDepthFourCircuit.bottomSumPoly, List.map_map, Function.comp_def]⟩

/-- Each factor contributes at least `t` to any surviving monomial, even for mixed-degree sums. -/
private theorem length_mul_le_degree [CommSemiring K] {n t : ℕ}
    (D : HomogDepthFourCircuit K n) (hbot : ∀ j, t ≤ (D.bottomInputs j).length)
    (L : List (Fin D.numBottomSum)) {e : Fin n →₀ ℕ}
    (he : e ∈ (L.map D.bottomSumPoly).prod.support) : L.length * t ≤ e.degree := by
  classical
  induction L generalizing e with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.prod_cons] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
    obtain ⟨p, hp, hap⟩ := mem_monomialSupport_iff.mp (bottomSum_support_subset D
      (mem_monomialSupport_iff.mpr ⟨D.bottomSumPoly q,
        Finset.mem_image_of_mem _ (Finset.mem_univ q), ha⟩))
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    have hdeg : a.degree = (D.bottomInputs j).length := by
      rw [Finsupp.degree_eq_weight_one]
      exact D.isHomogeneous_bottomProdPoly j (MvPolynomial.mem_support_iff.mp hap)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ t, map_add]
    exact Nat.add_le_add ((hbot j).trans_eq hdeg.symm) (ih hb)

-- Only top products sharing a monomial with the output need to be counted.
private theorem card_support_depthFour_le [CommSemiring K] {n v : ℕ}
    (D : HomogDepthFourCircuit K n)
    (hv : ∀ i : Fin D.topFanIn, ∀ e ∈ D.polynomial.support,
      e ∈ (D.topProdPoly i).support → (D.topFactors i).length ≤ v) :
    D.polynomial.support.card ≤ (D.numBottomProd + 1) ^ v := by
  classical
  let expOf (L : List (Fin n)) : Fin n →₀ ℕ := ∑ a : Fin L.length, Finsupp.single L[a.val] 1
  have hprod_eq : ∀ L : List (Fin n),
      ((L.map (X : Fin n → MvPolynomial (Fin n) K)).prod) = MvPolynomial.monomial (expOf L) 1 :=
    fun L => by
      conv_lhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn, List.prod_ofFn]
      simpa only [expOf, Function.comp_apply] using
        MvPolynomial.prod_X_eq_monomial (R := K) Finset.univ fun a : Fin L.length => L[a.val]
  let M₁ : Finset (Fin n →₀ ℕ) := Finset.univ.image fun j => expOf (D.bottomInputs j)
  let B₁ : Finset (MvPolynomial (Fin n) K) := Finset.univ.image D.bottomProdPoly
  let E : Finset (MvPolynomial (Fin n) K) := Finset.univ.image D.bottomSumPoly
  let P : Finset (MvPolynomial (Fin n) K) :=
    (Finset.univ.filter fun i : Fin D.topFanIn => (D.topFactors i).length ≤ v).image D.topProdPoly
  have hEB₁ : monomialSupport E ⊆ monomialSupport B₁ := bottomSum_support_subset D
  have hB₁M₁ : monomialSupport B₁ ⊆ M₁ := fun e he => by
    obtain ⟨p, hp, hep⟩ := mem_monomialSupport_iff.mp he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    rw [HomogDepthFourCircuit.bottomProdPoly, hprod_eq, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_monomial] at hep
    exact (by_contra fun hne => hep (ite_eq_right (Ne.symm hne)) :
      expOf (D.bottomInputs j) = e) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hpoly_sub : D.polynomial.support ⊆ monomialSupport P := fun e he => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hi
    have htop : e ∈ (D.topProdPoly i).support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hi (by simp [h0])
    exact mem_monomialSupport_iff.mpr ⟨D.topProdPoly i,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv i e he htop⟩), htop⟩
  have hP : ∀ p ∈ P, ∃ L : List (MvPolynomial (Fin n) K),
      L.length ≤ v ∧ (∀ f ∈ L, f ∈ E) ∧ p = L.prod := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(D.topFactors i).map D.bottomSumPoly, by simpa using (Finset.mem_filter.mp hi).2,
      fun f hf => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf
        exact Finset.mem_image_of_mem _ (Finset.mem_univ q), rfl⟩
  have hE_card : (monomialSupport E).card ≤ D.numBottomProd :=
    (Finset.card_le_card (hEB₁.trans hB₁M₁)).trans (Finset.card_image_le.trans_eq (by simp))
  exact (Finset.card_le_card hpoly_sub).trans <|
    (card_monomialSupport_prod_le hP).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hE_card 1) v)

private theorem two_rpow_le_of_factorial_le_pow {n v S : ℕ} (hn : 4 ≤ n) (hv : 1 ≤ v)
    (hfac : n.factorial ≤ S ^ v) :
    (2 : ℝ) ^ (((n : ℝ) / (3 * (v : ℝ))) * Real.logb 2 ((n : ℝ) / 3)) ≤ (S : ℝ) := by
  have hhalf_r : ((n / 2 : ℕ) : ℝ) ^ (n / 2) ≤ (S : ℝ) ^ v := by
    exact_mod_cast (Nat.half_pow_half_le_factorial n).trans hfac
  have hge : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have h3 : n ≤ 3 * (n / 2) := by omega
    cast_linarith
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 =>
    (Nat.factorial_pos n).not_ge (by simpa [h0, zero_pow (by omega : v ≠ 0)] using hfac)
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / 3) := Real.logb_pos one_lt_two (by linarith)
  have hpow2 : (2 : ℝ) ^ (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) / 3)) ≤ (S : ℝ) ^ (v : ℝ) := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos one_lt_two.ne' (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (by positivity) hge _).trans hhalf_r
  have hpow3 : (2 : ℝ) ^ (((n : ℝ) / 3) * Real.logb 2 ((n : ℝ) / 3)) ≤ (S : ℝ) ^ (v : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)).trans hpow2
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hroot := Real.rpow_le_rpow (by positivity) hpow3 (inv_nonneg.mpr hvpos.le)
  rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul hSpos.le, mul_inv_cancel₀ hvpos.ne',
    Real.rpow_one] at hroot
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_eq (by ring))).trans hroot

/-- **Tavenas Lemma 6** ([Tavenas2015, §7 Lemma 6, p. 13]): depth-four circuits computing a
polynomial with `≥ n!` monomials and level-3 fan-in `≤ v` satisfy `n! ≤ (D.numBottomProd + 1) ^ v`
and `2 ^ ((n / (3 * v)) * log₂(n / 3)) ≤ D.size` for `4 ≤ n, 1 ≤ v`. -/
theorem size_lower_bound_of_topProdFanIn_le [CommSemiring K] {m n v : ℕ}
    (D : HomogDepthFourCircuit K m) (hcard : n.factorial ≤ D.polynomial.support.card)
    (hv : D.topProdFanIn ≤ v) :
    n.factorial ≤ (D.numBottomProd + 1) ^ v ∧
    (4 ≤ n → 1 ≤ v →
      (2 : ℝ) ^ (((n : ℝ) / (3 * (v : ℝ))) * Real.logb 2 ((n : ℝ) / 3)) ≤ (D.size : ℝ)) := by
  have h1 : n.factorial ≤ (D.numBottomProd + 1) ^ v := hcard.trans <|
    card_support_depthFour_le D fun i _ _ _ => (D.length_topFactors_le_topProdFanIn i).trans hv
  exact ⟨h1, fun hn hv1 => two_rpow_le_of_factorial_le_pow hn hv1
    (h1.trans (Nat.pow_le_pow_left
      (show D.numBottomProd + 1 ≤ 1 + D.topFanIn + D.numBottomSum + D.numBottomProd by omega) v))⟩

/-- Strengthening of **Tavenas Theorem 3** ([Tavenas2015, §7 Thm. 3, pp. 12-13]): only the
output needs total degree at most `n`. Higher-degree terms may cancel between gates.
Depth-four circuits with `≥ n!` monomials and bottom multiplication fan-in `≥ t ≥ 1` satisfy
`n! ≤ (D.numBottomProd + 1) ^ (n / t)` and `2 ^ ((t / 3) * log₂(n / 3)) ≤ D.size` (`4 ≤ n`). -/
theorem size_lower_bound_of_bottomFanIn_ge [CommSemiring K] {m n t : ℕ}
    (D : HomogDepthFourCircuit K m) (hcard : n.factorial ≤ D.polynomial.support.card)
    (hdeg : D.polynomial.totalDegree ≤ n) (ht : 1 ≤ t)
    (hbot : ∀ j : Fin D.numBottomProd, t ≤ (D.bottomInputs j).length) :
    n.factorial ≤ (D.numBottomProd + 1) ^ (n / t) ∧
    (4 ≤ n → (2 : ℝ) ^ (((t : ℝ) / 3) * Real.logb 2 ((n : ℝ) / 3)) ≤ (D.size : ℝ)) := by
  have h1 : n.factorial ≤ (D.numBottomProd + 1) ^ (n / t) := hcard.trans <|
    card_support_depthFour_le D fun i e he hi => by
      have hle : e.degree ≤ D.polynomial.totalDegree := MvPolynomial.le_totalDegree he
      exact (Nat.le_div_iff_mul_le ht).mpr
        ((length_mul_le_degree D hbot (D.topFactors i) hi).trans (hle.trans hdeg))
  refine ⟨h1, fun hn => ?_⟩
  rcases Nat.eq_zero_or_pos (n / t) with h0 | hpos
  · rw [h0, pow_zero] at h1
    have : 24 ≤ n.factorial := (by decide : 24 ≤ Nat.factorial 4).trans (Nat.factorial_le hn)
    omega
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans
      (two_rpow_le_of_factorial_le_pow hn hpos
        (h1.trans (Nat.pow_le_pow_left
          (show D.numBottomProd + 1 ≤ 1 + D.topFanIn + D.numBottomSum + D.numBottomProd by omega)
          (n / t))))
    have hdiv : ((n / t : ℕ) : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n t
    have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
      (Real.logb_nonneg one_lt_two (by linarith))

/-- **Tavenas Corollary 3** ([Tavenas2015, §7 Cor. 3, p. 14]): matching `2 ^ (Θ(√n * log n))`
depth-four upper and lower bounds for the `n × n` generic determinant over any nontrivial
commutative ring `K`. The lower bound requires either small top products or large bottom products,
without syntactic homogeneity in either case. -/
theorem det_depthFour_tight (K : Type u) [CommRing K] [Nontrivial K] :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ D : HomogDepthFourCircuit K (n * n),
        D.polynomial = (genericMatrix K n).det ∧ D.IsHomogeneous n ∧
        (D.topProdFanIn : ℝ) ≤ C₁ * √(n : ℝ) ∧ (D.bottomDeg : ℝ) ≤ C₁ * √(n : ℝ) ∧
        (D.size : ℝ) ≤ (2 : ℝ) ^ (C₁ * √(n : ℝ) * Real.logb 2 ((n : ℝ) + 2))) ∧
    (∀ c : ℝ, 0 < c → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ), 4 ≤ n →
      ∀ (D : HomogDepthFourCircuit K (n * n)),
        D.polynomial = (genericMatrix K n).det →
        ((D.topProdFanIn : ℝ) ≤ c * √(n : ℝ) ∨
          ∀ j : Fin D.numBottomProd, c * √(n : ℝ) ≤ (D.bottomInputs j).length) →
        (2 : ℝ) ^ (C₂ * √(n : ℝ) * Real.logb 2 ((n : ℝ) / 3)) ≤ (D.size : ℝ)) := by
  refine ⟨exists_homogDepthFourCircuit_det K, fun c hc => ?_⟩
  let C₂ : ℝ := min (1 / (3 * (c + 1))) (c / 6)
  refine ⟨C₂, lt_min (by positivity) (by positivity), fun n hn D hpoly hbranch => ?_⟩
  have hcard : n.factorial ≤ D.polynomial.support.card :=
    hpoly ▸ (card_support_det_genericMatrix (K := K) n).ge
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : 2 ≤ √(n : ℝ) := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt hnr
  have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) / 3) := Real.logb_nonneg one_lt_two (by linarith)
  rcases hbranch with htop | hbot
  · let v := max 1 D.topProdFanIn
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans
      ((size_lower_bound_of_topProdFanIn_le D hcard (le_max_right _ _)).2 hn (le_max_left _ _))
    have hv_le : (v : ℝ) ≤ (c + 1) * √(n : ℝ) := by
      simp only [v, Nat.cast_max, Nat.cast_one, max_le_iff]
      exact ⟨by nlinarith, by nlinarith⟩
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) hlog0
    have h1 : 3 * C₂ * (c + 1) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (c + 1))).mp (min_le_left _ _ : C₂ ≤ _)
      linarith
    have hC20 : 0 ≤ C₂ := le_of_lt (lt_min (by positivity) (by positivity))
    calc C₂ * √(n : ℝ) * (3 * (v : ℝ)) ≤ C₂ * √(n : ℝ) * (3 * ((c + 1) * √(n : ℝ))) := by gcongr
      _ = (3 * C₂ * (c + 1)) * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ ≤ 1 * (n : ℝ) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  · have hdeg : D.polynomial.totalDegree ≤ n := by
      rw [hpoly]
      exact totalDegree_det_genericMatrix_le n
    have hC2 : C₂ ≤ c / 6 := min_le_right _ _
    by_cases hct : 1 ≤ c * √(n : ℝ)
    · let t := Nat.ceil (c * √(n : ℝ))
      have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      have ht_ge : c * √(n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by nlinarith : C₂ * √(n : ℝ) ≤ (t : ℝ) / 3) hlog0)).trans
        ((size_lower_bound_of_bottomFanIn_ge D hcard hdeg ht1 fun j =>
          Nat.ceil_le.mpr (hbot j)).2 hn)
    · have hcoeff : C₂ * √(n : ℝ) ≤ ((1 : ℕ) : ℝ) / 3 :=
        Nat.cast_one (R := ℝ) ▸ (by nlinarith : C₂ * √(n : ℝ) ≤ 1 / 3)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hcoeff hlog0)).trans
        ((size_lower_bound_of_bottomFanIn_ge D hcard hdeg le_rfl fun j => Nat.succ_le_of_lt (by
          exact_mod_cast (lt_of_lt_of_le (by positivity) (hbot j) :
            (0 : ℝ) < (D.bottomInputs j).length))).2 hn)

end LowerBounds

/-! ### 5. Inline non-vacuity and boundary witnesses -/

/-- At order four, even circuits with cancellations and mixed-degree sums need at least
four bottom products if each reads at least two variables. -/
private example (D : HomogDepthFourCircuit ℤ (4 * 4))
    (hpoly : D.polynomial = (genericMatrix ℤ 4).det)
    (hbot : ∀ j, 2 ≤ (D.bottomInputs j).length) : 4 ≤ D.numBottomProd := by
  have hcard : Nat.factorial 4 ≤ D.polynomial.support.card :=
    hpoly ▸ (card_support_det_genericMatrix (K := ℤ) 4).ge
  have hdeg : D.polynomial.totalDegree ≤ 4 := by
    rw [hpoly]
    exact totalDegree_det_genericMatrix_le 4
  have h := (size_lower_bound_of_bottomFanIn_ge D hcard hdeg (by decide : 1 ≤ 2) hbot).1
  by_contra! hsmall
  exact (by decide : ¬ Nat.factorial 4 ≤ 4 ^ (4 / 2)) (h.trans
    (Nat.pow_le_pow_left (by omega : D.numBottomProd + 1 ≤ 4) _))

/-- Non-vacuity witness for `2 × 2` generic permanent over `ℤ` (`toSPCircuit`, `toSPFormula`,
`HasBottomProdFanInLe`, `formalDegree`, and Lemma 6's factorial bound). -/
private example : ∃ D : HomogDepthFourCircuit ℤ (2 * 2),
    D.polynomial = (genericMatrix ℤ 2).permanent ∧ D.IsHomogeneous 2 ∧
    D.toSPCircuit.polynomial = (genericMatrix ℤ 2).permanent ∧ D.toSPCircuit.productDepth ≤ 2 ∧
    D.toSPFormula.HasBottomProdFanInLe 2 ∧ D.toSPFormula.formalDegree ≤ 2 ∧
    Nat.factorial 2 ≤ (D.numBottomProd + 1) ^ 1 := by
  let D := HomogDepthFourCircuit.ofMonomials (K := ℤ) (n := 4)
    [((1 : ℤ), [(0 : Fin 4), 3]), ((1 : ℤ), [1, 2])]
  have hpoly : D.polynomial = (genericMatrix ℤ 2).permanent := by
    rw [HomogDepthFourCircuit.polynomial_ofMonomials, Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, map_one, one_mul, mul_one, add_zero, Fin.prod_univ_two, genericMatrix,
      Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    change X (0 : Fin 4) * X 3 + X 1 * X 2 = X 0 * X 3 + X 2 * X 1
    ring
  have hhom : D.IsHomogeneous 2 := ⟨fun _ => 2, by decide, by decide⟩
  have hbot : D.bottomDeg = 2 := by decide
  refine ⟨D, hpoly, hhom, by rw [D.polynomial_toSPCircuit, hpoly], D.productDepth_toSPCircuit_le,
    Eq.mp (congrArg D.toSPFormula.HasBottomProdFanInLe hbot) D.hasBottomProdFanInLe_toSPFormula,
    D.formalDegree_toSPFormula_le hhom, (size_lower_bound_of_topProdFanIn_le D
      (hpoly ▸ (card_support_permanent_genericMatrix (K := ℤ) 2).ge)
      (HomogDepthFourCircuit.topProdFanIn_ofMonomials _).le).1⟩

end Cslib.Circuits.Arithmetic.DepthReduction
