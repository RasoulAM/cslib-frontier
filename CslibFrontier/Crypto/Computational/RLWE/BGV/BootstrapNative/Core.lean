/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PackedBootstrap
public import CslibFrontier.Crypto.Computational.RLWE.PackedBootstrapNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ModInvZMod
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.ZMod.Basic

/-!
# Core Native Operations and Semantics for Exact BGV Bootstrapping

Defines the native residue-list algorithms for coefficient-level and packed SIMD
Brakerski–Gentry–Vaikuntanathan (BGV) bootstrapping and proves their exact semantic equivalences
against `CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean` under explicit zero-collapse
guards. Uniform polynomial-time Turing machine witnesses and closed nonzero, boundary, and
guard-separation witnesses live in
`CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative.lean`.

## Scope

Reuses `BinaryGcd.modInv`, `BinaryGcd.natCast_modInv_mod_eq_inv`, `RLWE.digitExtractLiftSteps`,
`RLWE.packedBootstrapDiagsOfParams`, `RLWE.ct_eq_zero_of_q_one`, `RLWE.centerLiftPoly_zero`,
`BGV.bgvModSwitchResidues`, `BGV.bgvDecryptResidues`, `SlotBatching.fullLinearResidues`,
`KeySwitch.kskFamilyResidues`, `RLWE.encLiftStepsResidues`, `RLWE.PackedBootstrapKeysResidues`,
`RLWE.PackedBootstrapDiagsResidues`, `ctMonomialMulResidues`, `ctMulConstResidues`,
`ctScalarMulResidues`, `ctSubResidues`, and `valMinAbsResidue`. Lifting-polynomial step lists
(`RLWE.digitExtractLiftSteps`) and C2S/S2C diagonal tables are precomputed inputs. Their computation
from `(p, e, r, ζ₀)` is not realized here.

Registered in the results registry (CslibFrontierResults/Entries/BGVBootstrapNative.lean) under
`bgv-bootstrap-native-equiv`.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvDivPlainResidues`, `Cslib.Crypto.RLWE.BGV.bgvHornerCtResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvDigitExtractWithResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvHomLinearPhaseResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedHomPhaseResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapCoeffWithResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapDecryptResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapDecryptResidues`: native residue-list algorithms.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvHornerCtResidues_len`: output component lengths equal `d` for all
  inputs (reused by the digit-extraction PPT invariant in
  `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative.lean`).
* `Cslib.Crypto.RLWE.BGV.bgvDivPlainResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvHornerCtResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvDigitExtractWithResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvHomLinearPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedHomPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapCoeffWithResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapWithResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapWithResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapDecryptResidues_eq`: semantic equivalences on
  canonical residue projections under explicit zero-collapse guards.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in Computer
  Science, vol. 10820, pp. 315–337, Springer, 2018.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, Lecture Notes in
  Computer Science, vol. 7417, pp. 850–867, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, Lecture Notes in Computer Science, vol. 8616, pp. 554–571, Springer, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Cslib.Negacyclic Turing.MultiTapeTM

/-! ### 1. Native Operations -/

/-- Native residue-list realization of `bgvDivPlain`, computing `(p : ZMod Q)⁻¹` via
`BinaryGcd.modInv (p % Q) Q` for `Q > 0` and `Int.sign p` (`if p = 0 then 0 else 1`) at `Q = 0`. -/
@[expose] def bgvDivPlainResidues (p Q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let inv := if Q = 0 then (if p = 0 then 0 else 1) else BinaryGcd.modInv (p % Q) Q
  (scaleResidues Q inv ct.1, scaleResidues Q inv ct.2)

/-- Native residue-list Horner evaluator realizing `bgvHornerCt` with coefficients centered modulo
`T` via `valMinAbsResidue` and multiplication via `mulRelinResidues`. Fails closed to the zero
residue pair when `d = 0` or `Q = 0`. -/
@[expose] def bgvHornerCtResidues (d Q T b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (cs : List ℤ) : List ℕ × List ℕ :=
  let zero := List.replicate d 0
  if d = 0 || Q = 0 then (zero, zero)
  else
    let constCt (a : ℤ) : List ℕ × List ℕ :=
      let c : ℤ := valMinAbsResidue T (a % (T : ℤ)).toNat
      (zero, (c % (Q : ℤ)).toNat :: List.replicate (d - 1) 0)
    match cs.reverse with
    | [] => (zero, zero)
    | a₀ :: rest =>
        rest.foldl (fun acc a =>
          ctAddResidues Q (constCt a) (mulRelinResidues d Q b ℓ rlk ct acc)) (constCt a₀)

/-- Native residue-list digit extraction realizing `bgvDigitExtractWith` for any precomputed step
list `steps : List (ℕ × List ℤ)`, unifying Halevi–Shoup and Chen–Han lifting polynomials. -/
@[expose] def bgvDigitExtractWithResidues (d p Q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (steps : List (ℕ × List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  steps.foldl (fun acc step =>
    let ctD := bgvHornerCtResidues d Q step.1 b ℓ rlk acc step.2
    bgvDivPlainResidues p Q (ctSubResidues Q acc ctD)) ct

/-- Native residue-list realization of `bgvHomLinearPhase`, building row `i` of `rotMatrix a`
linearly via `List.take`, `List.drop`, and `List.reverse` (clamping `i + 1` at `a.length` so `i`
stays binary) and zipping against `bk`. -/
@[expose] def bgvHomLinearPhaseResidues (d Q T i : ℕ) (bk : List (List ℕ × List ℕ))
    (a : List ℤ) (bVal : ℕ) : List ℕ × List ℕ :=
  let bC : ℤ := valMinAbsResidue T bVal
  let initMask := List.replicate d 0
  let initBody := if d = 0 then [] else (bC % (Q : ℤ)).toNat :: List.replicate (d - 1) 0
  let k := min (i + 1) a.length
  let row := (a.take k).reverse ++ ((a.drop k).reverse.map (-·))
  let terms := (row.zip bk).map fun (aInt, bkj) =>
    ctScalarMulResidues Q (-(valMinAbsResidue T (aInt % (T : ℤ)).toNat)) bkj
  ((terms.map Prod.fst).foldl (addResidues Q) initMask,
    (terms.map Prod.snd).foldl (addResidues Q) initBody)

/-- Native residue-list realization of `bgvPackedHomPhase`, centering `a` and `bPoly` modulo `T`
and computing `(0, b_c) - a_c * bk_s` modulo `Q`. -/
@[expose] def bgvPackedHomPhaseResidues (d Q T : ℕ) (bkS : List ℕ × List ℕ)
    (a bPoly : List ℤ) : List ℕ × List ℕ :=
  let cm (p : List ℤ) : List ℕ :=
    let red := (p.take d).map fun z =>
      (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat
    red ++ List.replicate (d - red.length) 0
  ctSubResidues Q (List.replicate d 0, cm bPoly) (ctMulConstResidues d Q (cm a) bkS)

/-- Native residue-list single-coefficient BGV bootstrapping realizing `bgvBootstrapCoeffWith`
with output plaintext modulus `T_e` (`= p ^ e`) and derived shift `p ^ steps.length`. -/
@[expose] def bgvBootstrapCoeffWithResidues (d p Q T_e b ℓ q₀ i : ℕ)
    (rlk bk : List (List ℕ × List ℕ)) (steps : List (ℕ × List ℤ))
    (aMs bMs aSc bSc : List ℤ) : List ℕ × List ℕ :=
  let pR := p ^ steps.length
  let T_bk := T_e * pR
  let h : ℤ := (((pR - 1) / 2 : ℕ) : ℤ)
  let q₀C := valMinAbsResidue T_e (q₀ % T_e)
  let bScI := ((bSc.getD i 0 + h) % (T_bk : ℤ)).toNat
  let bMsI := (bMs.getD i 0 % (T_e : ℤ)).toNat
  let ctZ' := bgvHomLinearPhaseResidues d Q T_bk i bk aSc bScI
  let ctI := bgvDigitExtractWithResidues d p Q b ℓ rlk steps ctZ'
  let ctZ := bgvHomLinearPhaseResidues d Q T_e i bk aMs bMsI
  ctSubResidues Q ctZ (ctScalarMulResidues Q q₀C ctI)

/-- Native residue-list full-polynomial BGV bootstrapping realizing `bgvBootstrapWith` with output
plaintext modulus `T_e` (`= p ^ e`) and derived shift `p ^ steps.length`. -/
@[expose] def bgvBootstrapWithResidues (d p Q T_e b ℓ q_in q₀ : ℕ)
    (rlk bk : List (List ℕ × List ℕ)) (steps : List (ℕ × List ℤ))
    (ctIn : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let pR := p ^ steps.length
  let rs (xs : List ℤ) := xs.map fun x => (2 * (pR : ℤ) * x + (q₀ : ℤ)) / (2 * (q₀ : ℤ))
  let ctMs := bgvModSwitchResidues T_e q_in q₀ ctIn
  let aMs := ctMs.1.map (valMinAbsResidue q₀)
  let bMs := ctMs.2.map (valMinAbsResidue q₀)
  let terms := (List.range d).map fun i =>
    ctMonomialMulResidues d Q i
      (bgvBootstrapCoeffWithResidues d p Q T_e b ℓ q₀ i rlk bk steps aMs bMs (rs aMs) (rs bMs))
  ((terms.map Prod.fst).foldl (addResidues Q) (List.replicate d 0),
    (terms.map Prod.snd).foldl (addResidues Q) (List.replicate d 0))

/-- Native residue-list packed SIMD BGV bootstrapping realizing `bgvPackedBootstrapWith`, reusing
`RLWE.PackedBootstrapKeysResidues`, `RLWE.PackedBootstrapDiagsResidues`,
`SlotBatching.fullLinearResidues`, `bgvPackedHomPhaseResidues`, and `bgvDigitExtractWithResidues`.
-/
@[expose] def bgvPackedBootstrapWithResidues (d p Q T_e b ℓ q_in q₀ : ℕ)
    (keys : PackedBootstrapKeysResidues) (diags : PackedBootstrapDiagsResidues)
    (steps : List (ℕ × List ℤ)) (ctIn : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let pR := p ^ steps.length
  let rs (xs : List ℤ) := xs.map fun x => (2 * (pR : ℤ) * x + (q₀ : ℤ)) / (2 * (q₀ : ℤ))
  let T_bk := T_e * pR
  let h : ℤ := (((pR - 1) / 2 : ℕ) : ℤ)
  let ctMs := bgvModSwitchResidues T_e q_in q₀ ctIn
  let aMs := ctMs.1.map (valMinAbsResidue q₀)
  let bMs := ctMs.2.map (valMinAbsResidue q₀)
  let ctZ' := bgvPackedHomPhaseResidues d Q T_bk keys.bkS (rs aMs) ((rs bMs).map (· + h))
  let ctC2S := fullLinearResidues d Q b ℓ keys.babyKeys keys.giantKeys keys.swapKey
    diags.dSameC2S diags.dCrossC2S ctZ'
  let ctISlots := bgvDigitExtractWithResidues d p Q b ℓ keys.rlk steps ctC2S
  let ctI := fullLinearResidues d Q b ℓ keys.babyKeys keys.giantKeys keys.swapKey
    diags.dSameS2C diags.dCrossS2C ctISlots
  let ctZ := bgvPackedHomPhaseResidues d Q T_e keys.bkS aMs bMs
  let q₀C := valMinAbsResidue T_e (q₀ % T_e)
  ctSubResidues Q ctZ (ctScalarMulResidues Q q₀C ctI)

/-- End-to-end native coefficient-level BGV bootstrap-and-decrypt pipeline at modulus `(T_e, Q)`. -/
@[expose] def bgvBootstrapDecryptResidues (d p Q T_e b ℓ q_in q₀ : ℕ)
    (rlk bk : List (List ℕ × List ℕ)) (steps : List (ℕ × List ℤ))
    (sOut : List ℕ) (ctIn : List ℕ × List ℕ) : List ℕ :=
  bgvDecryptResidues d T_e Q sOut
    (bgvBootstrapWithResidues d p Q T_e b ℓ q_in q₀ rlk bk steps ctIn)

/-- End-to-end native packed SIMD BGV bootstrap-and-decrypt pipeline at modulus `(T_e, Q)`. -/
@[expose] def bgvPackedBootstrapDecryptResidues (d p Q T_e b ℓ q_in q₀ : ℕ)
    (keys : PackedBootstrapKeysResidues) (diags : PackedBootstrapDiagsResidues)
    (steps : List (ℕ × List ℤ)) (sOut : List ℕ) (ctIn : List ℕ × List ℕ) : List ℕ :=
  bgvDecryptResidues d T_e Q sOut
    (bgvPackedBootstrapWithResidues d p Q T_e b ℓ q_in q₀ keys diags steps ctIn)

/-! ### 2. Private Semantic Helpers and Exact Equivalences -/

private theorem list_eq_replicate_zero_of_lt_one {l : List ℕ} {d : ℕ}
    (hl : l.length = d) (hb : ∀ r ∈ l, r < 1) : l = List.replicate d 0 :=
  List.ext_getElem (by simp [hl]) fun k hk _ => by
    have := hb l[k] (List.getElem_mem hk)
    simp only [List.getElem_replicate]
    omega

private theorem foldl_addResidues_one_lt (xs : List (List ℕ)) (init : List ℕ)
    (hi : ∀ r ∈ init, r < 1) : ∀ r ∈ xs.foldl (addResidues 1) init, r < 1 := by
  induction xs generalizing init with
  | nil => exact hi
  | cons _ xs ih =>
    refine ih _ fun _ hr => ?_
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
    omega

private theorem roundScaleInt_eq {d t q : ℕ} (p : Negacyclic ℤ d) :
    (List.ofFn p.coeffs).map (fun x => (2 * (t : ℤ) * x + (q : ℤ)) / (2 * (q : ℤ))) =
      List.ofFn (roundScalePoly t q p).coeffs := by
  rw [List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  cases q with
  | zero => simp [coeffs_roundScalePoly]
  | succ q =>
    simpa [coeffs_roundScalePoly] using
      (ZMod.round_scale_eq_div (Nat.succ_pos q) t (p.coeffs i)).symm

private theorem replicate_zero_eq_ofFn_zero {α : Type*} [Zero α] (d : ℕ) :
    List.replicate d (0 : α) = List.ofFn (0 : Negacyclic α d).coeffs :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem valMinAbsResidue_zero_self (q : ℕ) : valMinAbsResidue q 0 = 0 := by
  by_cases h0 : q = 0 <;> simp [valMinAbsResidue, h0]

private theorem roundScalePoly_zero (d t q₀ : ℕ) :
    roundScalePoly t q₀ (0 : Negacyclic ℤ d) = 0 := by
  ext k
  cases q₀ <;> simp [coeffs_roundScalePoly]

private theorem map_roundScale_replicate_zero (d p r q₀ : ℕ) :
    (List.replicate d (0 : ℤ)).map
      (fun x => (2 * (p ^ r : ℤ) * x + (q₀ : ℤ)) / (2 * (q₀ : ℤ))) = List.replicate d 0 := by
  simp only [List.map_replicate, mul_zero, zero_add]
  congr 1
  cases q₀ with
  | zero => simp
  | succ n => exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem monomialMulResidues_replicate_zero (d Q i : ℕ) :
    monomialMulResidues d Q i (List.replicate d 0) = List.replicate d 0 :=
  List.ext_getElem (by simp [monomialMulResidues]) fun _ _ _ => by
    have hg (k : ℕ) : (List.replicate d 0)[k]?.getD 0 = 0 := by
      rw [List.getElem?_replicate]
      split_ifs <;> rfl
    simp [monomialMulResidues, hg]

private theorem ct_one_eq_replicate_zero_of_len {d : ℕ} (ct : List ℕ × List ℕ)
    (h1 : ct.1.length = d) (h2 : ct.2.length = d)
    (hb1 : ∀ x ∈ ct.1, x < 1) (hb2 : ∀ x ∈ ct.2, x < 1) :
    ct = (List.replicate d 0, List.replicate d 0) :=
  Prod.ext (list_eq_replicate_zero_of_lt_one h1 hb1) (list_eq_replicate_zero_of_lt_one h2 hb2)

private theorem ctSubScalar_q_one_eq_zero {d : ℕ} (c : ℤ) (a b : List ℕ × List ℕ)
    (ha1 : a.1.length = d) (ha2 : a.2.length = d)
    (hb1 : b.1.length = d) (hb2 : b.2.length = d) :
    ctSubResidues 1 a (ctScalarMulResidues 1 c b) = (List.replicate d 0, List.replicate d 0) :=
  ct_one_eq_replicate_zero_of_len _
    (by simp [ctSubResidues, subResidues, ctScalarMulResidues, ha1, hb1])
    (by simp [ctSubResidues, subResidues, ctScalarMulResidues, ha2, hb2])
    (fun _ hr => (List.mem_map.mp hr).elim fun _ ⟨_, he⟩ => he ▸ by simp)
    (fun _ hr => (List.mem_map.mp hr).elim fun _ ⟨_, he⟩ => he ▸ by simp)

private theorem centerLift_map_valMinAbs {d q : ℕ} (p : Negacyclic (ZMod q) d)
    (h : q = 0 → p = 0) :
    (polyResidues p.coeffs).map (valMinAbsResidue q) = List.ofFn (centerLiftPoly p).coeffs := by
  by_cases hq : q = 0
  · subst hq
    simp only [h rfl, polyResidues, centerLiftPoly_zero]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp [valMinAbsResidue_zero_self]
  · have : NeZero q := ⟨hq⟩
    rw [polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun _ => by
      simp [valMinAbsResidue_val, coeffs_centerLiftPoly]

private theorem bgvModSwitch_eq_zero_of_le_one {d T_e q_in q₀ : ℕ} (h : q_in = 1 ∨ q₀ = 1)
    (ctIn : Ciphertext d q_in) :
    modSwitch T_e q_in q₀ ctIn = 0 ∧
      bgvModSwitchResidues T_e q_in q₀ (ctResidues ctIn) =
        (List.replicate d 0, List.replicate d 0) := by
  rcases h with rfl | rfl
  · have hct : ctIn = 0 := ct_eq_zero_of_q_one rfl ctIn
    have hrc0 : roundCongruent T_e 1 q₀ 0 = 0 := by
      cases T_e with
      | zero => simp [roundCongruent]
      | succ n =>
        simp only [roundCongruent, Nat.succ_ne_zero, one_ne_zero, or_self, ↓reduceIte, mul_zero,
          Int.natCast_one, one_mul, zero_add]
        exact Int.mul_eq_zero.mpr (Or.inr (Int.ediv_eq_zero_of_lt (by omega) (by omega)))
    refine ⟨by ext k <;> simp [modSwitch, hct, castPoly, roundCongruentPoly, centerLiftPoly_zero,
        hrc0],
      by simp [bgvModSwitchResidues, bgvModSwitchPolyResidues, bgvModSwitchResidue, hct,
        ctResidues, polyResidues, valMinAbsResidue, hrc0]⟩
  · exact ⟨ct_eq_zero_of_q_one rfl _, Prod.ext
      (list_eq_replicate_zero_of_lt_one (by simp [bgvModSwitchResidues, bgvModSwitchPolyResidues,
        ctResidues, polyResidues]) fun _ hr => by
          rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
          simp [bgvModSwitchResidue])
      (list_eq_replicate_zero_of_lt_one (by simp [bgvModSwitchResidues, bgvModSwitchPolyResidues,
        ctResidues, polyResidues]) fun _ hr => by
          rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
          simp [bgvModSwitchResidue])⟩

private theorem centerMod_eq {d Q T : ℕ} (hT : d ≠ 0 → 0 < T) (hQ : d ≠ 0 → T ≠ 1 → 0 < Q)
    (p : Negacyclic ℤ d) :
    (let red := ((List.ofFn p.coeffs).take d).map fun z =>
      (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat
    red ++ List.replicate (d - red.length) 0) =
      polyResidues (castPoly (q := Q) (centerLiftPoly (castPoly (q := T) p))).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [polyResidues]
  have : NeZero T := ⟨(hT hd).ne'⟩
  refine List.ext_getElem (by simp [polyResidues]) fun k hk _ => ?_
  have hkd : k < d := by simpa [polyResidues] using hk
  simp only [List.take_of_length_le (by simp : (List.ofFn p.coeffs).length ≤ d),
    List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil,
    List.map_ofFn, List.getElem_ofFn, Function.comp_apply, polyResidues, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly, ZMod.toNat_emod_eq_val, valMinAbsResidue_val]
  by_cases hT1 : T = 1
  · subst hT1
    rw [Subsingleton.elim ((p.coeffs ⟨k, hkd⟩ : ZMod 1)) 0]
    simp
  · have : NeZero Q := ⟨(hQ hd hT1).ne'⟩
    rw [← ZMod.val_intCast, Int.toNat_natCast]

private theorem ctResidues_const_one {d Q T : ℕ} (hT : d ≠ 0 → 0 < T)
    (hQ : d ≠ 0 → T ≠ 1 → 0 < Q) (a : ℤ) :
    (List.replicate d 0,
      if d = 0 then []
      else (valMinAbsResidue T (a % (T : ℤ)).toNat % (Q : ℤ)).toNat ::
        List.replicate (d - 1) 0) =
      ctResidues (⟨0, castPoly (q := Q) ((a : ZMod T).valMinAbs • (1 : Negacyclic ℤ d))⟩ :
        Ciphertext d Q) := by
  cases d with
  | zero => simp [ctResidues, polyResidues]
  | succ d =>
    have : NeZero T := ⟨(hT (Nat.succ_ne_zero d)).ne'⟩
    refine Prod.ext (by simp only [ctResidues, polyResidues, Negacyclic.coeffs_zero,
        Pi.zero_apply, ZMod.val_zero, List.ofFn_const])
      (List.ext_getElem (by simp [ctResidues, polyResidues]) fun k hk _ => ?_)
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.getElem_cons_zero, ctResidues, polyResidues,
        List.getElem_ofFn, castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul,
        Negacyclic.coeffs_one, Pi.smul_apply, smul_eq_mul, mul_one, ZMod.toNat_emod_eq_val,
        valMinAbsResidue_val]
      by_cases hT1 : T = 1
      · subst hT1
        rw [Subsingleton.elim (a : ZMod 1) 0]
        simp
      · have : NeZero Q := ⟨(hQ (Nat.succ_ne_zero d) hT1).ne'⟩
        rw [← ZMod.val_intCast, Int.toNat_natCast]
    | succ k =>
      simp [ctResidues, polyResidues, castPoly, List.getElem_replicate]

private theorem ctSubResidues_zero_of_len {d Q : ℕ} (c : List ℕ × List ℕ)
    (h1 : c.1.length = d) (h2 : c.2.length = d) :
    ctSubResidues Q (List.replicate d 0, List.replicate d 0) (ctScalarMulResidues Q 0 c) =
      (List.replicate d 0, List.replicate d 0) := by
  simp [ctSubResidues, ctScalarMulResidues, List.map_const', h1, h2, subResidues_replicate_zero]

private theorem bgvHomLinearPhaseResidues_ofFn_len {d Q T i : ℕ}
    (bk : Fin d → Ciphertext d Q) (a : List ℤ) (bVal : ℕ) :
    (bgvHomLinearPhaseResidues d Q T i (List.ofFn fun j => ctResidues (bk j)) a bVal).1.length =
      d ∧
    (bgvHomLinearPhaseResidues d Q T i (List.ofFn fun j => ctResidues (bk j)) a bVal).2.length =
      d :=
  ⟨length_foldl_addResidues Q d _ _ (by simp) fun _ hl => by
      rcases List.mem_map.mp hl with ⟨_, hm, rfl⟩
      rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      rcases List.mem_ofFn.mp (List.of_mem_zip hp).2 with ⟨_, he⟩
      simp [← he, ctScalarMulResidues, ctResidues, polyResidues],
   length_foldl_addResidues Q d _ _ (by
      by_cases h : d = 0
      · simp [h]
      · simp [h]
        omega) fun _ hl => by
      rcases List.mem_map.mp hl with ⟨_, hm, rfl⟩
      rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      rcases List.mem_ofFn.mp (List.of_mem_zip hp).2 with ⟨_, he⟩
      simp [← he, ctScalarMulResidues, ctResidues, polyResidues]⟩

private theorem bgvHomLinearPhaseResidues_zero {d Q T i : ℕ} (hd : d ≠ 0)
    (bk : Fin d → Ciphertext d Q) (a : List ℤ) (bVal : ℕ)
    (h : Q = 1 ∨ T = 1 ∨ ((∀ x ∈ a, x = 0) ∧ bVal = 0)) :
    bgvHomLinearPhaseResidues d Q T i (List.ofFn fun j => ctResidues (bk j)) a bVal =
      (List.replicate d 0, List.replicate d 0) := by
  have hlen := bgvHomLinearPhaseResidues_ofFn_len (Q := Q) (T := T) (i := i) bk a bVal
  have hsc0 (l : List ℕ) (hl : l.length = d) :
      l.map (fun r => (0 * (r : ℤ) % (Q : ℤ)).toNat) = List.replicate d 0 := by
    simp [List.map_const', hl]
  have hzero (hcoeff : ∀ x ∈ (a.take (min (i + 1) a.length)).reverse ++
        (a.drop (min (i + 1) a.length)).reverse.map (-·),
        valMinAbsResidue T (x % (T : ℤ)).toNat = 0)
      (hb : valMinAbsResidue T bVal = 0) :
      bgvHomLinearPhaseResidues d Q T i (List.ofFn fun j => ctResidues (bk j)) a bVal =
        (List.replicate d 0, List.replicate d 0) := by
    dsimp only [bgvHomLinearPhaseResidues]
    rw [ite_eq_right hd, show (valMinAbsResidue T bVal % (Q : ℤ)).toNat :: List.replicate (d - 1) 0
        = List.replicate d 0 by cases d with | zero => contradiction | succ n =>
          simp [hb, List.replicate_succ]]
    have hmem (f : List ℕ × List ℕ → List ℕ)
        (hf : ∀ c : Ciphertext d Q, f (ctScalarMulResidues Q 0 (ctResidues c)) =
          List.replicate d 0) :
        ∀ l ∈ ((((a.take (min (i + 1) a.length)).reverse ++
          (a.drop (min (i + 1) a.length)).reverse.map (-·)).zip
          (List.ofFn fun j => ctResidues (bk j))).map fun x =>
            ctScalarMulResidues Q (-(valMinAbsResidue T (x.1 % (T : ℤ)).toNat)) x.2).map f,
          l = List.replicate d 0 := fun _ hl => by
      rw [List.map_map] at hl
      rcases List.mem_map.mp hl with ⟨⟨x, _⟩, hx, rfl⟩
      rcases List.mem_ofFn.mp (List.of_mem_zip hx).2 with ⟨j, rfl⟩
      simpa only [Function.comp_apply, hcoeff x (List.of_mem_zip hx).1, neg_zero] using hf (bk j)
    exact Prod.ext
      (foldl_addResidues_replicate_zero d Q _ (hmem Prod.fst fun _ => by
        simpa [ctScalarMulResidues] using hsc0 _ (by simp [ctResidues, polyResidues])))
      (foldl_addResidues_replicate_zero d Q _ (hmem Prod.snd fun _ => by
        simpa [ctScalarMulResidues] using hsc0 _ (by simp [ctResidues, polyResidues])))
  rcases h with rfl | rfl | ⟨ha, rfl⟩
  · exact ct_one_eq_replicate_zero_of_len _ hlen.1 hlen.2
      (foldl_addResidues_one_lt _ _ fun _ hr => by simp [List.eq_of_mem_replicate hr])
      (foldl_addResidues_one_lt _ _ fun _ hr => by
        by_cases h0 : d = 0
        · simp [h0] at hr
        · simp only [h0, ↓reduceIte, List.mem_cons, List.mem_replicate, ne_eq] at hr
          rcases hr with rfl | ⟨_, rfl⟩
          · simp
          · exact Nat.one_pos)
  · exact hzero (fun _ _ => by simp [valMinAbsResidue]) (by simp [valMinAbsResidue, Nat.mod_one])
  · exact hzero (fun x hx => by
      have hx0 : x = 0 := by
        rcases List.mem_append.mp hx with h1 | h2
        · exact ha x (List.mem_of_mem_take (List.mem_reverse.mp h1))
        · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
          simp [ha y (List.mem_of_mem_drop (List.mem_reverse.mp hy))]
      simp [hx0, valMinAbsResidue_zero_self]) (valMinAbsResidue_zero_self T)

private theorem bgvPackedHomPhaseResidues_zero {d Q T : ℕ} (bkS : List ℕ × List ℕ)
    (a bP : List ℤ) (h : Q = 1 ∨ T = 1 ∨ ((∀ x ∈ a, x = 0) ∧ (∀ x ∈ bP, x = 0))) :
    bgvPackedHomPhaseResidues d Q T bkS a bP = (List.replicate d 0, List.replicate d 0) := by
  have hcm (xs : List ℤ) (hz : ∀ z ∈ xs,
      (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat = 0) :
      (xs.take d).map (fun z => (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat) ++
      List.replicate (d - ((xs.take d).map fun z =>
        (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat).length) 0 =
      List.replicate d 0 :=
    List.ext_getElem (by simp) fun k hk _ => by
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate,
        List.getElem_replicate] at hk ⊢
      by_cases hk' : k < ((xs.take d).map fun z =>
          (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat).length
      · rw [List.getElem_append_left hk', List.getElem_map]
        exact hz _ (List.mem_of_mem_take (List.getElem_mem (by simpa using hk')))
      · rw [List.getElem_append_right (Nat.le_of_not_lt hk'), List.getElem_replicate]
  dsimp only [bgvPackedHomPhaseResidues]
  have hz : ∀ (u v : List ℤ), (∀ z ∈ u, (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat
      = 0) → (∀ z ∈ v, (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat = 0) →
      ctSubResidues Q (List.replicate d 0, (v.take d).map (fun z =>
        (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat) ++ List.replicate
        (d - ((v.take d).map fun z =>
          (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat).length) 0)
      (ctMulConstResidues d Q ((u.take d).map (fun z =>
        (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat) ++ List.replicate
        (d - ((u.take d).map fun z =>
          (valMinAbsResidue T (z % (T : ℤ)).toNat % (Q : ℤ)).toNat).length) 0) bkS) =
      (List.replicate d 0, List.replicate d 0) := fun u v hu hv => by
    rw [hcm u hu, hcm v hv, ctMulConstResidues,
      negacyclicMulResidues_zero_of_or d Q _ _ (Or.inl fun _ hx => List.eq_of_mem_replicate hx),
      negacyclicMulResidues_zero_of_or d Q _ _ (Or.inl fun _ hx => List.eq_of_mem_replicate hx)]
    exact Prod.ext (subResidues_replicate_zero d Q) (subResidues_replicate_zero d Q)
  rcases h with rfl | rfl | ⟨ha, hb⟩
  · exact hz a bP (fun _ _ => by simp) (fun _ _ => by simp)
  · exact hz a bP (fun _ _ => by simp [valMinAbsResidue]) (fun _ _ => by simp [valMinAbsResidue])
  · exact hz a bP (fun z h => by simp [ha z h, valMinAbsResidue_zero_self])
      (fun z h => by simp [hb z h, valMinAbsResidue_zero_self])

private theorem mulRelin_zero_right {d Q b ℓ : ℕ} (rlk : KeySwitchKey d Q ℓ)
    (x : Ciphertext d Q) : mulRelin b ℓ rlk x 0 = 0 := by
  have hpd (j : Fin ℓ) : polyDecomp b ℓ (0 : Negacyclic (ZMod Q) d) j = 0 :=
    Negacyclic.ext <| funext fun _ => by simp [polyDecomp]
  ext i <;> simp [mulRelin, tensorMul, relin, keySwitch, keySwitchWith, hpd]

private theorem bgvHornerCt_T_one {d Q b ℓ : ℕ} (rlk : KeySwitchKey d Q ℓ) (ct : Ciphertext d Q)
    (cs : List ℤ) : bgvHornerCt 1 b ℓ rlk ct cs = 0 := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    cases cs with
    | nil => ext i <;> simp [bgvHornerCt, castPoly, Subsingleton.elim (a : ZMod 1) 0]
    | cons _ _ =>
      ext i <;>
        simp [bgvHornerCt, ih, mulRelin_zero_right, materializeCiphertext_eq, castPoly,
          Subsingleton.elim (a : ZMod 1) 0]

/-- Both residue lists returned by `bgvHornerCtResidues` have length `d` for all inputs. -/
theorem bgvHornerCtResidues_len {d Q T b ℓ : ℕ} (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (cs : List ℤ) :
    (bgvHornerCtResidues d Q T b ℓ rlk ct cs).1.length = d ∧
      (bgvHornerCtResidues d Q T b ℓ rlk ct cs).2.length = d := by
  dsimp only [bgvHornerCtResidues]
  split_ifs with hz
  · simp
  · have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hz
    have hstep (xs : List ℤ) (acc : List ℕ × List ℕ) (h1 : acc.1.length = d)
        (h2 : acc.2.length = d) :
        (xs.foldl (fun acc a => ctAddResidues Q
          (List.replicate d 0, (valMinAbsResidue T (a % (T : ℤ)).toNat % (Q : ℤ)).toNat ::
            List.replicate (d - 1) 0)
          (mulRelinResidues d Q b ℓ rlk ct acc)) acc).1.length = d ∧
        (xs.foldl (fun acc a => ctAddResidues Q
          (List.replicate d 0, (valMinAbsResidue T (a % (T : ℤ)).toNat % (Q : ℤ)).toNat ::
            List.replicate (d - 1) 0)
          (mulRelinResidues d Q b ℓ rlk ct acc)) acc).2.length = d := by
      induction xs generalizing acc with
      | nil => exact ⟨h1, h2⟩
      | cons _ xs ih =>
        refine ih _ ?_ ?_ <;>
          simp [ctAddResidues, addResidues, mulRelinResidues, relinResidues, ctSubResidues,
            subResidues, keySwitchResidues, keySwitchWithResidues, negacyclicInnerResidues,
            padResidues, Nat.sub_add_cancel hd]
    cases cs.reverse with
    | nil => simp
    | cons _ rest =>
      exact hstep rest _ (by simp) (by
        simp only [List.length_cons, List.length_replicate]
        omega)

private theorem bgvHornerCtResidues_q_one {d T b ℓ : ℕ} (hd : d ≠ 0)
    (rlk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) (cs : List ℤ) :
    bgvHornerCtResidues d 1 T b ℓ rlk ct cs = (List.replicate d 0, List.replicate d 0) := by
  have hlen := bgvHornerCtResidues_len (d := d) (Q := 1) (T := T) (b := b) (ℓ := ℓ) rlk ct cs
  simp only [bgvHornerCtResidues, hd, decide_false, Bool.false_or] at hlen ⊢
  cases hrev : cs.reverse with
  | nil => rfl
  | cons a₀ rest =>
    simp only [hrev] at hlen
    refine ct_one_eq_replicate_zero_of_len _ hlen.1 hlen.2 ?_ ?_ <;>
      (cases hr : rest.reverse with
       | nil => simp [List.reverse_eq_nil_iff.mp hr]
       | cons x xs =>
         rw [← List.reverse_reverse rest, hr, List.reverse_cons]
         dsimp only
         rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
         exact fun _ h => (List.mem_map.mp h).choose_spec.2 ▸ Nat.mod_lt _ Nat.one_pos)

private theorem bgvDigitExtractWithResidues_len {d p Q b ℓ : ℕ} (rlk : List (List ℕ × List ℕ))
    (steps : List (ℕ × List ℤ)) (acc : List ℕ × List ℕ)
    (h1 : acc.1.length = d) (h2 : acc.2.length = d) :
    (bgvDigitExtractWithResidues d p Q b ℓ rlk steps acc).1.length = d ∧
      (bgvDigitExtractWithResidues d p Q b ℓ rlk steps acc).2.length = d := by
  induction steps generalizing acc with
  | nil => exact ⟨h1, h2⟩
  | cons step steps ih =>
    have hd := bgvHornerCtResidues_len (d := d) (Q := Q) (T := step.1) (b := b) (ℓ := ℓ)
      rlk acc step.2
    exact ih _
      (by simp [bgvDivPlainResidues, scaleResidues, ctSubResidues, subResidues, h1, hd.1])
      (by simp [bgvDivPlainResidues, scaleResidues, ctSubResidues, subResidues, h2, hd.2])

private theorem bgvDigitExtractWith_zero_of_p_zero (liftPoly : ℕ → Polynomial ℤ)
    {d Q e r b ℓ : ℕ} (rlk : KeySwitchKey d Q ℓ) (ct : Ciphertext d Q) (hr : r ≠ 0) :
    bgvDigitExtractWith liftPoly 0 e b ℓ rlk r ct = 0 := by
  cases r with
  | zero => contradiction
  | succ r' =>
    rw [bgvDigitExtractWith_succ]
    dsimp only
    rw [show bgvDivPlain 0 Q _ = 0 by ext k <;> simp [bgvDivPlain, ZMod.inv_zero]]
    exact Nat.rec (bgvDigitExtractWith_zero liftPoly 0 e b ℓ rlk 0) (fun _ ihn => by
      rw [bgvDigitExtractWith_succ]
      dsimp only
      rw [show bgvDivPlain 0 Q _ = 0 by ext k <;> simp [bgvDivPlain, ZMod.inv_zero], ihn]) r'

private theorem zmod_eq_zero_of_eq_one {n : ℕ} (h : n = 1) (z : ZMod n) : z = 0 :=
  (show Subsingleton (ZMod n) from h ▸ inferInstance).elim z 0

private theorem valMinAbsResidue_mod_eq_valMinAbs (T q₀ : ℕ) [NeZero T] :
    valMinAbsResidue T (q₀ % T) = (q₀ : ZMod T).valMinAbs := by
  rw [← ZMod.val_natCast, valMinAbsResidue_val]

private theorem bgvModSwitch_roundScale_zero {d q_in q₀ p e r : ℕ}
    (hq1 : q_in = 1 ∨ q₀ = 1) (ctIn : Ciphertext d q_in) :
    modSwitch (p ^ e) q_in q₀ ctIn = 0 ∧
      bgvModSwitchResidues (p ^ e) q_in q₀ (ctResidues ctIn) =
        (polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).mask.coeffs,
         polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).body.coeffs) ∧
      (polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).mask.coeffs).map (valMinAbsResidue q₀) =
        List.ofFn (centerLiftPoly (modSwitch (p ^ e) q_in q₀ ctIn).mask).coeffs ∧
      (polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).body.coeffs).map (valMinAbsResidue q₀) =
        List.ofFn (centerLiftPoly (modSwitch (p ^ e) q_in q₀ ctIn).body).coeffs ∧
      List.replicate d ((2 * ((p ^ r : ℕ) : ℤ) * 0 + (q₀ : ℤ)) / (2 * (q₀ : ℤ))) =
        List.replicate d 0 := by
  obtain ⟨hmod, hmodR⟩ := bgvModSwitch_eq_zero_of_le_one (T_e := p ^ e) hq1 ctIn
  have hzl : (List.replicate d 0).map (valMinAbsResidue q₀) =
      List.ofFn (centerLiftPoly (0 : Negacyclic (ZMod q₀) d)).coeffs := by
    simp [valMinAbsResidue_zero_self, centerLiftPoly_zero, replicate_zero_eq_ofFn_zero]
  exact ⟨hmod, by simpa [hmod, polyResidues, replicate_zero_eq_ofFn_zero] using hmodR,
    by simp [hmod, polyResidues, hzl], by simp [hmod, polyResidues, hzl],
    by simpa [List.map_replicate] using map_roundScale_replicate_zero d p r q₀⟩

private theorem bgvModSwitch_centerLift_of_guards {d q_in q₀ p e : ℕ}
    (ctIn : Ciphertext d q_in) (hqIn : q₀ ≠ 1 → 0 < q_in) (hq₀ : q_in ≠ 1 → 0 < q₀) :
    bgvModSwitchResidues (p ^ e) q_in q₀ (ctResidues ctIn) =
      (polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).mask.coeffs,
       polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).body.coeffs) ∧
    (polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).mask.coeffs).map (valMinAbsResidue q₀) =
      List.ofFn (centerLiftPoly (modSwitch (p ^ e) q_in q₀ ctIn).mask).coeffs ∧
    (polyResidues (modSwitch (p ^ e) q_in q₀ ctIn).body.coeffs).map (valMinAbsResidue q₀) =
      List.ofFn (centerLiftPoly (modSwitch (p ^ e) q_in q₀ ctIn).body).coeffs := by
  by_cases hq1 : q_in = 1 ∨ q₀ = 1
  · obtain ⟨_, hmodR, haL, hbL, _⟩ := bgvModSwitch_roundScale_zero (d := d) (p := p) (e := e)
      (r := 0) hq1 ctIn
    exact ⟨hmodR, haL, hbL⟩
  · obtain ⟨hqin1, hq01⟩ := not_or.mp hq1
    have : NeZero q_in := ⟨(hqIn hq01).ne'⟩
    have : NeZero q₀ := ⟨(hq₀ hqin1).ne'⟩
    exact ⟨bgvModSwitchResidues_eq ctIn,
      centerLift_map_valMinAbs _ fun h0 => absurd h0 (NeZero.ne q₀),
      centerLift_map_valMinAbs _ fun h0 => absurd h0 (NeZero.ne q₀)⟩

private theorem foldl_ctMonomialMul_zero (d Q : ℕ) (t : ℕ → List ℕ × List ℕ)
    (ht : ∀ i, t i = (List.replicate d 0, List.replicate d 0))
    (g : List ℕ × List ℕ → List ℕ)
    (hg : g (List.replicate d 0, List.replicate d 0) = List.replicate d 0) :
    (((List.range d).map fun i => ctMonomialMulResidues d Q i (t i)).map g).foldl
      (addResidues Q) (List.replicate d 0) = List.replicate d 0 :=
  foldl_addResidues_replicate_zero d Q _ fun _ hm => by
    rcases List.mem_map.mp hm with ⟨_, h', rfl⟩
    rcases List.mem_map.mp h' with ⟨i, _, rfl⟩
    simp [ht i, ctMonomialMulResidues, monomialMulResidues_replicate_zero, hg]

/-- `bgvDivPlainResidues` computes `ctResidues (bgvDivPlain p Q ct)` unconditionally for all
`d, p, Q : ℕ` (including `d = 0`, `p = 0`, `p = 1`, `Q = 0`, `Q = 1`, and non-coprime `(p, Q)`). -/
theorem bgvDivPlainResidues_eq {d p Q : ℕ} (ct : Ciphertext d Q) :
    bgvDivPlainResidues p Q (ctResidues ct) = ctResidues (bgvDivPlain p Q ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvDivPlainResidues, ctResidues, polyResidues, scaleResidues]
  have hsc (c : ℕ) (hc : (c : ZMod Q) = (p : ZMod Q)⁻¹) (f : Negacyclic (ZMod Q) d) :
      scaleResidues Q c (polyResidues f.coeffs) = polyResidues (((p : ZMod Q)⁻¹ • f).coeffs) := by
    rw [scaleResidues, polyResidues, polyResidues, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    simpa only [Function.comp_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      ZMod.val_mul, ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.mod_mul_mod] using
      congrArg ZMod.val (show (c : ZMod Q) * f.coeffs i = (p : ZMod Q)⁻¹ * f.coeffs i by rw [hc])
  cases Q with
  | zero =>
    exact Prod.ext
      (hsc _ (by cases p with
        | zero => simp [ZMod.inv_zero]
        | succ n => exact (Int.sign_eq_one_iff_pos.mpr (Int.natCast_pos.mpr (Nat.succ_pos n))).symm)
        ct.mask)
      (hsc _ (by cases p with
        | zero => simp [ZMod.inv_zero]
        | succ n => exact (Int.sign_eq_one_iff_pos.mpr (Int.natCast_pos.mpr (Nat.succ_pos n))).symm)
        ct.body)
  | succ Q' =>
    simp only [bgvDivPlainResidues, bgvDivPlain, ctResidues, Nat.succ_ne_zero, ↓reduceIte]
    exact Prod.ext (hsc _ (BinaryGcd.natCast_modInv_mod_eq_inv _ _ (Nat.succ_pos Q')) ct.mask)
      (hsc _ (BinaryGcd.natCast_modInv_mod_eq_inv _ _ (Nat.succ_pos Q')) ct.body)

/-- `bgvHornerCtResidues` computes `ctResidues (bgvHornerCt T b ℓ rlk ct cs)` under
`d ≠ 0 → cs ≠ [] → Q ≠ 1 → 0 < T` and `d ≠ 0 → cs ≠ [] → T ≠ 1 → 0 < Q`. -/
theorem bgvHornerCtResidues_eq {d Q T b ℓ : ℕ} (rlk : KeySwitchKey d Q ℓ)
    (ct : Ciphertext d Q) (cs : List ℤ)
    (hT : d ≠ 0 → cs ≠ [] → Q ≠ 1 → 0 < T) (hQ : d ≠ 0 → cs ≠ [] → T ≠ 1 → 0 < Q) :
    bgvHornerCtResidues d Q T b ℓ (kskResidues rlk) (ctResidues ct) cs =
      ctResidues (bgvHornerCt T b ℓ rlk ct cs) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvHornerCtResidues, ctResidues, polyResidues]
  by_cases hQ1 : Q = 1
  · subst hQ1
    rw [bgvHornerCtResidues_q_one hd, ct_eq_zero_of_q_one rfl (bgvHornerCt T b ℓ rlk ct cs),
      ctResidues_zero]
  cases hrev : cs.reverse with
  | nil =>
    simp only [List.reverse_eq_nil_iff.mp hrev, bgvHornerCtResidues, List.reverse_nil, bgvHornerCt]
    split_ifs <;> exact (ctResidues_zero (d := d) (q := Q)).symm
  | cons a₀ rest =>
    have hTpos : 0 < T := hT hd (fun h => by simp [h] at hrev) hQ1
    by_cases hQ0 : Q = 0
    · rw [show T = 1 from by_contra fun h => absurd (hQ hd (fun h' => by simp [h'] at hrev) h)
        (by omega), bgvHornerCt_T_one]
      simp [bgvHornerCtResidues, hQ0, ctResidues, polyResidues]
    have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
    have : NeZero Q := ⟨hQ0⟩
    have hconst (x : ℤ) := (ite_eq_right hd).symm ▸
      ctResidues_const_one (d := d) (Q := Q) (T := T) (fun _ => hTpos) (fun _ _ => hQpos) x
    have hfold : ∀ (xs : List ℤ) ys a₁, xs.reverse = a₁ :: ys →
        ys.foldl (fun acc x => ctAddResidues Q (List.replicate d 0,
          (valMinAbsResidue T (x % (T : ℤ)).toNat % (Q : ℤ)).toNat :: List.replicate (d - 1) 0)
          (mulRelinResidues d Q b ℓ (kskResidues rlk) (ctResidues ct) acc))
          (List.replicate d 0, (valMinAbsResidue T (a₁ % (T : ℤ)).toNat % (Q : ℤ)).toNat ::
            List.replicate (d - 1) 0) = ctResidues (bgvHornerCt T b ℓ rlk ct xs) :=
      List.rec (fun _ _ h => by simp at h) fun x xs ih ys a₁ h => by
        cases xs with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj (by simpa using h)
          simpa [bgvHornerCt] using hconst x
        | cons y ys' =>
          cases hyt : (y :: ys').reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hyt) (List.cons_ne_nil y ys')
          | cons z zs =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj (by simpa [List.reverse_cons, hyt] using h)
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih zs z hyt,
              mulRelinResidues_eq, hconst x, ctAddResidues_eq]
            simp [bgvHornerCt, materializeCiphertext_eq]
    simpa [bgvHornerCtResidues, hd, hQ0, hrev] using hfold cs rest a₀ hrev

/-- `bgvDigitExtractWithResidues` on `digitExtractLiftSteps liftPoly p e r` computes
`ctResidues (bgvDigitExtractWith liftPoly p e b ℓ rlk r ct)` under
`d ≠ 0 → r ≠ 0 → 1 < p → 0 < Q` (no `0 < p` or coprimality hypothesis required, as at `p = 0`
`bgvDivPlain 0 Q` collapses both sides to zero). -/
theorem bgvDigitExtractWithResidues_eq (liftPoly : ℕ → Polynomial ℤ) {d p Q e b ℓ : ℕ}
    (rlk : KeySwitchKey d Q ℓ) (r : ℕ) (ct : Ciphertext d Q)
    (hQ : d ≠ 0 → r ≠ 0 → 1 < p → 0 < Q) :
    bgvDigitExtractWithResidues d p Q b ℓ (kskResidues rlk)
        (digitExtractLiftSteps liftPoly p e r) (ctResidues ct) =
      ctResidues (bgvDigitExtractWith liftPoly p e b ℓ rlk r ct) := by
  induction r generalizing ct with
  | zero => simp [bgvDigitExtractWithResidues, digitExtractLiftSteps]
  | succ r ih =>
    let T := p ^ (e + r + 1)
    let cs := (List.range ((liftPoly (e + r + 1)).natDegree + 1)).map (liftPoly (e + r + 1)).coeff
    rw [bgvDigitExtractWithResidues, digitExtractLiftSteps, List.foldl_cons,
      bgvDigitExtractWith_succ]
    change (digitExtractLiftSteps liftPoly p e r).foldl _
      (bgvDivPlainResidues p Q (ctSubResidues Q (ctResidues ct)
        (bgvHornerCtResidues d Q T b ℓ (kskResidues rlk) (ctResidues ct) cs))) = _
    by_cases hp0 : p = 0
    · subst hp0
      have hdL := bgvHornerCtResidues_len (d := d) (Q := Q) (T := T) (b := b) (ℓ := ℓ)
        (kskResidues rlk) (ctResidues ct) cs
      have hsc0 (l : List ℕ) (hl : l.length = d) :
          scaleResidues Q (if Q = 0 then 0 else BinaryGcd.modInv (0 % Q) Q) l =
            List.replicate d 0 := by
        cases Q with
        | zero => simp [scaleResidues, List.map_const', hl]
        | succ Q' =>
          have hinv : ((BinaryGcd.modInv 0 (Q' + 1) : ℕ) : ZMod (Q' + 1)) = 0 := by
            simpa [ZMod.inv_zero] using BinaryGcd.natCast_modInv_mod_eq_inv 0 (Q' + 1) Q'.succ_pos
          exact List.ext_getElem (by simp [scaleResidues, hl]) fun _ _ _ => by
            simp only [scaleResidues, Nat.add_one_ne_zero, ↓reduceIte, List.getElem_map,
              List.getElem_replicate, ← ZMod.val_natCast (Q' + 1), Nat.cast_mul, Nat.cast_zero,
              ZMod.val_zero, hinv, zero_mul]
      dsimp only [bgvDivPlainResidues, ctSubResidues, ctResidues, polyResidues] at hdL ⊢
      rw [show (scaleResidues Q _ _, scaleResidues Q _ _) = ctResidues (0 : Ciphertext d Q) from
            (ctResidues_zero (d := d) (q := Q)).symm ▸ Prod.ext
              (hsc0 _ (by simp [subResidues, hdL.1])) (hsc0 _ (by simp [subResidues, hdL.2])),
        show bgvDivPlain 0 Q (ct - bgvHornerCt T b ℓ rlk ct cs) = 0 by
          ext k <;> simp [bgvDivPlain, ZMod.inv_zero]]
      exact ih 0 fun _ _ h => absurd h (by omega)
    by_cases hd : d = 0
    · subst hd
      exact (show bgvDivPlainResidues p Q (ctSubResidues Q (ctResidues ct)
          (bgvHornerCtResidues 0 Q T b ℓ (kskResidues rlk) (ctResidues ct) cs)) =
          ctResidues (0 : Ciphertext 0 Q) by
        simp [bgvDivPlainResidues, ctSubResidues, subResidues, ctResidues, polyResidues,
          scaleResidues]) ▸ ih 0 fun h => absurd rfl h
    by_cases hp1 : p = 1
    · subst hp1
      dsimp only
      rw [bgvHornerCtResidues_eq rlk ct cs (fun _ _ _ => by simp [T])
          (fun _ _ hT1 => absurd (by simp [T]) hT1),
        show bgvHornerCt (1 ^ (e + r + 1)) b ℓ rlk ct cs = 0 by
          simpa using bgvHornerCt_T_one rlk ct cs,
        show ct - (0 : Ciphertext d Q) = ct by ext i <;> simp, ctResidues_zero,
        show ctSubResidues Q (ctResidues ct) (List.replicate d 0, List.replicate d 0) =
          ctResidues ct from Prod.ext (subResidues_polyResidues_replicate_zero ct.mask.coeffs)
            (subResidues_polyResidues_replicate_zero ct.body.coeffs), bgvDivPlainResidues_eq]
      exact ih _ fun _ _ h => absurd h (by omega)
    · have hQpos : 0 < Q := hQ hd (Nat.succ_ne_zero r) (by omega)
      have : NeZero Q := ⟨hQpos.ne'⟩
      rw [bgvHornerCtResidues_eq rlk ct cs (fun _ _ _ => pow_pos (Nat.pos_of_ne_zero hp0) _)
          (fun _ _ _ => hQpos), ctSubResidues_eq, bgvDivPlainResidues_eq]
      exact ih _ fun _ _ _ => hQpos

/-- `bgvHomLinearPhaseResidues` computes `ctResidues (bgvHomLinearPhase T bk a bVal i)` under
`Q ≠ 1 → 0 < T` and `T ≠ 1 → 0 < Q`. -/
theorem bgvHomLinearPhaseResidues_eq {d Q T : ℕ} (bk : Fin d → Ciphertext d Q)
    (a : Negacyclic ℤ d) (bVal : ZMod T) (i : Fin d)
    (hT : Q ≠ 1 → 0 < T) (hQ : T ≠ 1 → 0 < Q) :
    bgvHomLinearPhaseResidues d Q T i.val (List.ofFn fun j => ctResidues (bk j))
        (List.ofFn a.coeffs) bVal.val =
      ctResidues (bgvHomLinearPhase T bk a bVal i) := by
  have hd : d ≠ 0 := Nat.ne_of_gt i.pos
  by_cases hQ1 : Q = 1
  · subst hQ1
    rw [bgvHomLinearPhaseResidues_zero hd _ _ _ (Or.inl rfl),
      ct_eq_zero_of_q_one rfl (bgvHomLinearPhase T bk a bVal i), ctResidues_zero]
  by_cases hT1 : T = 1
  · subst hT1
    rw [bgvHomLinearPhaseResidues_zero hd _ _ _ (Or.inr (Or.inl rfl))]
    ext <;> simp [bgvHomLinearPhase, ctResidues, polyResidues, Subsingleton.elim (_ : ZMod 1) 0]
  have : NeZero T := ⟨(hT hQ1).ne'⟩
  have hQpos : 0 < Q := hQ hT1
  have : NeZero Q := ⟨hQpos.ne'⟩
  let w : Fin d → ℤ := fun j => if h : j.val ≤ i.val then a.coeffs ⟨i.val - j.val, by omega⟩
    else -a.coeffs ⟨d + i.val - j.val, by omega⟩
  have hrow : ((List.ofFn a.coeffs).take (min (i.val + 1) (List.ofFn a.coeffs).length)).reverse ++
      ((List.ofFn a.coeffs).drop (min (i.val + 1) (List.ofFn a.coeffs).length)).reverse.map (-·) =
      List.ofFn w := by
    have hlt : ((List.ofFn a.coeffs).take (i.val + 1)).reverse.length = i.val + 1 := by simp
    rw [show min (i.val + 1) (List.ofFn a.coeffs).length = i.val + 1 by simp]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    by_cases hji : j ≤ i.val
    · rw [List.getElem_append_left (hlt.symm ▸ Nat.lt_succ_of_le hji)]
      simp only [List.getElem_reverse, List.getElem_take, List.getElem_ofFn, w, dite_eq_left hji,
        List.length_take, List.length_ofFn, min_eq_left (Nat.succ_le_of_lt i.isLt)]
      exact congrArg a.coeffs (Fin.ext (show i.val.succ - 1 - j = i.val - j by omega))
    · rw [List.getElem_append_right (hlt.symm ▸ Nat.lt_of_not_ge hji)]
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_drop, List.getElem_ofFn, w,
        dite_eq_right hji, List.length_drop, List.length_ofFn, hlt]
      exact congrArg (-a.coeffs ·) (Fin.ext (show i.val + 1 +
        (d - (i.val + 1) - 1 - (j - (i.val + 1))) = d + i.val - j from
        (fun (_ : j < d) => by omega) (by simpa [List.length_append] using hj)))
  let c (j : Fin d) : ℤ := (rotMatrix (castPoly (q := T) a).coeffs i j).valMinAbs
  let t : List (Ciphertext d Q) := List.ofFn fun j => (-(c j) : ZMod Q) • bk j
  have hterms : (((List.ofFn w).zip (List.ofFn fun j => ctResidues (bk j))).map
      fun (aInt, bkj) => ctScalarMulResidues Q (-(valMinAbsResidue T (aInt % (T : ℤ)).toNat)) bkj) =
      t.map ctResidues := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, show t = _ from rfl, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    simp only [Function.comp_apply, ZMod.toNat_emod_eq_val, valMinAbsResidue_val, c, w, castPoly,
      ctScalarMulResidues_eq, rotMatrix, Matrix.of_apply, coeffs_mapPoly, Int.coe_castRingHom]
    exact congrArg (fun z : ZMod Q => ctResidues (z • bk j)) (by split_ifs <;> simp)
  have hinitB := congrArg Prod.snd (ctResidues_const_one (d := d) (Q := Q) (T := T)
    (fun _ => hT hQ1) (fun _ _ => hQpos) bVal.valMinAbs)
  rw [ite_eq_right hd, show valMinAbsResidue T (bVal.valMinAbs % (T : ℤ)).toNat = bVal.valMinAbs
    by rw [ZMod.toNat_emod_eq_val, ZMod.coe_valMinAbs, valMinAbsResidue_val]] at hinitB
  unfold bgvHomLinearPhaseResidues bgvHomLinearPhase
  dsimp only
  rw [hrow, hterms, ite_eq_right hd, show (valMinAbsResidue T bVal.val % (Q : ℤ)).toNat ::
      List.replicate (d - 1) 0 = polyResidues (castPoly (q := Q) (bVal.valMinAbs • 1)).coeffs by
      simpa only [valMinAbsResidue_val, ZMod.coe_valMinAbs, ctResidues] using hinitB,
    show List.replicate d 0 = polyResidues (0 : Negacyclic _ d).coeffs by simp [polyResidues],
    show (t.map ctResidues).map Prod.fst = (t.map (·.mask)).map (polyResidues ·.coeffs) by
      simp [Function.comp_def, ctResidues],
    show (t.map ctResidues).map Prod.snd = (t.map (·.body)).map (polyResidues ·.coeffs) by
      simp [Function.comp_def, ctResidues],
    foldl_addResidues_eq _ (fun _ _ => hQpos), foldl_addResidues_eq _ (fun _ _ => hQpos)]
  exact Prod.ext (by simp [t, ctResidues, List.sum_ofFn, c, sub_eq_add_neg, Finset.sum_neg_distrib])
    (by simp [t, ctResidues, List.sum_ofFn, c, sub_eq_add_neg, Finset.sum_neg_distrib])

/-- `bgvPackedHomPhaseResidues` computes `ctResidues (bgvPackedHomPhase T bkS a bPoly)` under
`d ≠ 0 → Q ≠ 1 → 0 < T` and `d ≠ 0 → T ≠ 1 → 0 < Q`. -/
theorem bgvPackedHomPhaseResidues_eq {d Q T : ℕ} (bkS : Ciphertext d Q)
    (a bPoly : Negacyclic ℤ d) (hT : d ≠ 0 → Q ≠ 1 → 0 < T) (hQ : d ≠ 0 → T ≠ 1 → 0 < Q) :
    bgvPackedHomPhaseResidues d Q T (ctResidues bkS) (List.ofFn a.coeffs)
        (List.ofFn bPoly.coeffs) =
      ctResidues (bgvPackedHomPhase T bkS a bPoly) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvPackedHomPhaseResidues, ctSubResidues, ctResidues, polyResidues, subResidues]
  by_cases hQ1 : Q = 1
  · subst hQ1
    rw [bgvPackedHomPhaseResidues_zero _ _ _ (Or.inl rfl),
      ct_eq_zero_of_q_one rfl (bgvPackedHomPhase T bkS a bPoly), ctResidues_zero]
  by_cases hT1 : T = 1
  · subst hT1
    have h0 (p : Negacyclic ℤ d) :
        castPoly (q := Q) (centerLiftPoly (castPoly (q := 1) p)) = 0 := by
      ext k
      simp [castPoly, coeffs_centerLiftPoly, Subsingleton.elim (p.coeffs k : ZMod 1) 0]
    have hmc0 : bkS.mulConst 0 = 0 := by ext k <;> simp [Ciphertext.mulConst]
    rw [bgvPackedHomPhaseResidues_zero _ _ _ (Or.inr (Or.inl rfl))]
    simp [bgvPackedHomPhase, materializeCiphertext_eq, h0, hmc0, ctResidues, polyResidues]
  · have : NeZero Q := ⟨(hQ hd hT1).ne'⟩
    rw [bgvPackedHomPhaseResidues]
    dsimp only
    rw [centerMod_eq (fun _ => hT hd hQ1) (fun _ _ => hQ hd hT1) a,
      centerMod_eq (fun _ => hT hd hQ1) (fun _ _ => hQ hd hT1) bPoly, bgvPackedHomPhase,
      materializeCiphertext_eq, ctMulConstResidues_eq,
      show (List.replicate d 0,
        polyResidues (castPoly (q := Q) (centerLiftPoly (castPoly (q := T) bPoly))).coeffs) =
        ctResidues ⟨0, castPoly (q := Q) (centerLiftPoly (castPoly (q := T) bPoly))⟩ by
        simp [ctResidues, polyResidues], ctSubResidues_eq]

private theorem bgvBootstrapCoeffWithResidues_T_one (liftPoly : ℕ → Polynomial ℤ)
    {d p Q e r b ℓ q₀ : ℕ} (hd : d ≠ 0) (hTe1 : p ^ e = 1) (rlk : KeySwitchKey d Q ℓ)
    (bk : Fin d → Ciphertext d Q) (i : ℕ) (aMs bMs aSc bSc : List ℤ) :
    bgvBootstrapCoeffWithResidues d p Q (p ^ e) b ℓ q₀ i (kskResidues rlk)
      (List.ofFn fun j => ctResidues (bk j)) (digitExtractLiftSteps liftPoly p e r)
      aMs bMs aSc bSc = (List.replicate d 0, List.replicate d 0) := by
  have hbkL := bgvHomLinearPhaseResidues_ofFn_len (Q := Q) (T := p ^ e * p ^ r) (i := i) bk aSc
    ((bSc.getD i 0 + (((p ^ r - 1) / 2 : ℕ) : ℤ)) % ((p ^ e * p ^ r : ℕ) : ℤ)).toNat
  have hctI := bgvDigitExtractWithResidues_len (d := d) (p := p) (Q := Q) (b := b) (ℓ := ℓ)
    (kskResidues rlk) (digitExtractLiftSteps liftPoly p e r) _ hbkL.1 hbkL.2
  dsimp only [bgvBootstrapCoeffWithResidues]
  rw [show (digitExtractLiftSteps liftPoly p e r).length = r from digitExtractLiftSteps_length ..,
    show valMinAbsResidue (p ^ e) (q₀ % p ^ e) = 0 by simp [hTe1, valMinAbsResidue, Nat.mod_one],
    show bgvHomLinearPhaseResidues d Q (p ^ e) i (List.ofFn fun j => ctResidues (bk j)) aMs
      ((bMs.getD i 0 % ((p ^ e : ℕ) : ℤ)).toNat) = (List.replicate d 0, List.replicate d 0) by
      rw [hTe1]
      exact bgvHomLinearPhaseResidues_zero hd _ _ _ (Or.inr (Or.inl rfl)),
    ctSubResidues_zero_of_len _ hctI.1 hctI.2]

/-- `bgvBootstrapCoeffWithResidues` on `digitExtractLiftSteps liftPoly p e r` and `T_e = p ^ e`
computes `ctResidues (bgvBootstrapCoeffWith liftPoly p e r b ℓ q₀ rlk bk aMs bMs aSc bSc i)` under
`Q ≠ 1 → p ^ e ≠ 1 → 0 < p` and `p ^ e ≠ 1 → 0 < Q` (no coprimality guard needed). -/
theorem bgvBootstrapCoeffWithResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {d p Q e r b ℓ q₀ : ℕ} (rlk : KeySwitchKey d Q ℓ) (bk : Fin d → Ciphertext d Q)
    (aMs bMs aSc bSc : Negacyclic ℤ d) (i : Fin d)
    (hp : Q ≠ 1 → p ^ e ≠ 1 → 0 < p) (hQ : p ^ e ≠ 1 → 0 < Q) :
    bgvBootstrapCoeffWithResidues d p Q (p ^ e) b ℓ q₀ i.val (kskResidues rlk)
        (List.ofFn fun j => ctResidues (bk j)) (digitExtractLiftSteps liftPoly p e r)
        (List.ofFn aMs.coeffs) (List.ofFn bMs.coeffs) (List.ofFn aSc.coeffs)
        (List.ofFn bSc.coeffs) =
      ctResidues (bgvBootstrapCoeffWith liftPoly p e r b ℓ q₀ rlk bk aMs bMs aSc bSc i) := by
  have hd : d ≠ 0 := Nat.ne_of_gt i.pos
  by_cases hTe1 : p ^ e = 1
  · have hz1 (z : ZMod (p ^ e)) : z = 0 :=
      (show Subsingleton (ZMod (p ^ e)) from hTe1 ▸ inferInstance).elim z 0
    have hz : bgvHomLinearPhase (p ^ e) bk aMs (bMs.coeffs i : ZMod (p ^ e)) i = 0 := by
      ext k <;> simp [bgvHomLinearPhase, hz1]
    rw [bgvBootstrapCoeffWithResidues_T_one liftPoly hd hTe1, bgvBootstrapCoeffWith]
    simp [hz, hz1 (q₀ : ZMod (p ^ e)), ZMod.valMinAbs_zero, ctResidues, polyResidues]
  · have hQpos : 0 < Q := hQ hTe1
    by_cases hQ1 : Q = 1
    · subst hQ1
      have hlenL := bgvHomLinearPhaseResidues_ofFn_len (Q := 1) (T := p ^ e * p ^ r) (i := i.val)
        bk (List.ofFn aSc.coeffs)
        (((List.ofFn bSc.coeffs).getD i.val 0 + (((p ^ r - 1) / 2 : ℕ) : ℤ)) %
          ((p ^ e * p ^ r : ℕ) : ℤ)).toNat
      have hctI := bgvDigitExtractWithResidues_len (d := d) (p := p) (Q := 1) (b := b) (ℓ := ℓ)
        (kskResidues rlk) (digitExtractLiftSteps liftPoly p e r) _ hlenL.1 hlenL.2
      dsimp only [bgvBootstrapCoeffWithResidues]
      rw [digitExtractLiftSteps_length,
        bgvHomLinearPhaseResidues_zero hd _ _ _ (Or.inl rfl),
        ct_eq_zero_of_q_one rfl (bgvBootstrapCoeffWith liftPoly p e r b ℓ q₀ rlk bk aMs bMs aSc
          bSc i), ctResidues_zero]
      exact ctSubScalar_q_one_eq_zero _ _ _ (by simp) (by simp) hctI.1 hctI.2
    have hpPos : 0 < p := hp hQ1 hTe1
    have : NeZero Q := ⟨hQpos.ne'⟩
    have : NeZero (p ^ e) := ⟨(pow_pos hpPos e).ne'⟩
    have : NeZero (p ^ (e + r)) := ⟨(pow_pos hpPos (e + r)).ne'⟩
    have hbSc : (((List.ofFn bSc.coeffs).getD i.val 0 + (((p ^ r - 1) / 2 : ℕ) : ℤ)) %
        ((p ^ (e + r) : ℕ) : ℤ)).toNat = ((bSc.coeffs i : ZMod (p ^ (e + r))) +
          (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some,
        ZMod.toNat_emod_eq_val, Int.cast_add, Int.cast_natCast]
    have hbMs : ((List.ofFn bMs.coeffs).getD i.val 0 % ((p ^ e : ℕ) : ℤ)).toNat =
        (bMs.coeffs i : ZMod (p ^ e)).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some,
        ZMod.toNat_emod_eq_val]
    dsimp only [bgvBootstrapCoeffWithResidues]
    rw [show (digitExtractLiftSteps liftPoly p e r).length = r from digitExtractLiftSteps_length ..,
      (pow_add p e r).symm, valMinAbsResidue_mod_eq_valMinAbs, hbSc, hbMs,
      bgvHomLinearPhaseResidues_eq bk aSc _ i (fun _ => pow_pos hpPos _) (fun _ => hQpos),
      bgvDigitExtractWithResidues_eq liftPoly rlk r _ (fun _ _ _ => hQpos),
      bgvHomLinearPhaseResidues_eq bk aMs _ i (fun _ => pow_pos hpPos _) (fun _ => hQpos),
      ctScalarMulResidues_eq, ctSubResidues_eq, bgvBootstrapCoeffWith]

private theorem bgvDigitExtract_zero_of_rp (liftPoly : ℕ → Polynomial ℤ) {d p Q e r b ℓ : ℕ}
    (rlk : KeySwitchKey d Q ℓ) (hrp : r = 0 ∨ p = 0) :
    (∀ ct : Ciphertext d Q,
      bgvDigitExtractWith liftPoly p e b ℓ rlk r ct = if r = 0 then ct else 0) ∧
      bgvDigitExtractWithResidues d p Q b ℓ (kskResidues rlk) (digitExtractLiftSteps liftPoly p e r)
        (List.replicate d 0, List.replicate d 0) = (List.replicate d 0, List.replicate d 0) := by
  refine ⟨fun ct => ?_, ?_⟩
  · rcases hrp with rfl | rfl
    · simp
    · cases r with
      | zero => simp
      | succ r => simp [bgvDigitExtractWith_zero_of_p_zero liftPoly rlk ct (Nat.succ_ne_zero r)]
  · rcases hrp with rfl | rfl
    · simp [bgvDigitExtractWithResidues, digitExtractLiftSteps]
    · rw [← ctResidues_zero (d := d) (q := Q),
        bgvDigitExtractWithResidues_eq liftPoly rlk r 0 (fun _ _ h => absurd h (by omega))]
      cases r with
      | zero => simp [bgvDigitExtractWith_zero, ctResidues_zero]
      | succ r => rw [bgvDigitExtractWith_zero_of_p_zero liftPoly rlk 0 (Nat.succ_ne_zero r),
          ctResidues_zero]

private theorem bgvBootstrapWith_zero_mod (liftPoly : ℕ → Polynomial ℤ)
    {d q_in q₀ Q p e r b ℓ : ℕ} (hd : d ≠ 0) (rlk : KeySwitchKey d Q ℓ)
    (bk : Fin d → Ciphertext d Q) (ctIn : Ciphertext d q_in)
    (hq1 : q_in = 1 ∨ q₀ = 1) (hrp : r = 0 ∨ p = 0 ∨ p ^ e ∣ q₀) :
    bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn = 0 ∧
      bgvBootstrapWithResidues d p Q (p ^ e) b ℓ q_in q₀ (kskResidues rlk)
        (List.ofFn fun j => ctResidues (bk j)) (digitExtractLiftSteps liftPoly p e r)
        (ctResidues ctIn) = ctResidues (0 : Ciphertext d Q) := by
  obtain ⟨hmod, hmodR, _, _, hr0⟩ := bgvModSwitch_roundScale_zero (d := d) (p := p) (e := e)
    (r := r) hq1 ctIn
  have hz_term (i : ℕ) : bgvBootstrapCoeffWithResidues d p Q (p ^ e) b ℓ q₀ i
      (kskResidues rlk) (List.ofFn fun j => ctResidues (bk j))
      (digitExtractLiftSteps liftPoly p e r)
      (List.replicate d 0) (List.replicate d 0) (List.replicate d 0) (List.replicate d 0) =
      (List.replicate d 0, List.replicate d 0) := by
    have hg0 : (List.replicate d 0).getD i (0 : ℤ) = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    rcases (show (r = 0 ∨ p = 0) ∨ p ^ e ∣ q₀ by tauto) with hrp' | hdvd
    · obtain ⟨_, hdeR⟩ := bgvDigitExtract_zero_of_rp liftPoly (e := e) (b := b) rlk hrp'
      have hh0 : (p ^ r - 1) / 2 = 0 := by rcases hrp' with rfl | rfl <;> (try cases r) <;> simp
      dsimp only [bgvBootstrapCoeffWithResidues]
      rw [show (digitExtractLiftSteps liftPoly p e r).length = r from
          digitExtractLiftSteps_length .., hh0, hg0]
      simp only [Int.natCast_zero, add_zero, Int.zero_emod, Int.toNat_zero]
      rw [bgvHomLinearPhaseResidues_zero hd bk _ 0 (Or.inr (Or.inr ⟨fun _ h =>
        List.eq_of_mem_replicate h, rfl⟩)), bgvHomLinearPhaseResidues_zero hd bk _ 0
        (Or.inr (Or.inr ⟨fun _ h => List.eq_of_mem_replicate h, rfl⟩)), hdeR]
      simp [ctSubResidues, ctScalarMulResidues, subResidues_replicate_zero]
    · have hbkL := bgvHomLinearPhaseResidues_ofFn_len (Q := Q) (T := p ^ e * p ^ r) (i := i) bk
        (List.replicate d 0) ((0 + (((p ^ r - 1) / 2 : ℕ) : ℤ)) % ((p ^ e * p ^ r : ℕ) : ℤ)).toNat
      have hctI := bgvDigitExtractWithResidues_len (d := d) (p := p) (Q := Q) (b := b) (ℓ := ℓ)
        (kskResidues rlk) (digitExtractLiftSteps liftPoly p e r) _ hbkL.1 hbkL.2
      dsimp only [bgvBootstrapCoeffWithResidues]
      rw [show (digitExtractLiftSteps liftPoly p e r).length = r from
          digitExtractLiftSteps_length .., hg0, Nat.mod_eq_zero_of_dvd hdvd,
        valMinAbsResidue_zero_self]
      simp only [Int.zero_emod, Int.toNat_zero]
      rw [bgvHomLinearPhaseResidues_zero hd bk _ 0 (Or.inr (Or.inr ⟨fun _ h =>
        List.eq_of_mem_replicate h, rfl⟩)), ctSubResidues_zero_of_len _ hctI.1 hctI.2]
  have hboot0 : bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn = 0 := by
    have hph0 (T : ℕ) (i : Fin d) : bgvHomLinearPhase T bk 0 0 i = 0 := by
      ext k <;> simp [bgvHomLinearPhase, rotMatrix]
    dsimp only [bgvBootstrapWith, bgvBootstrapCoeffWith]
    rcases (show (r = 0 ∨ p = 0) ∨ p ^ e ∣ q₀ by tauto) with hrp' | hdvd
    · obtain ⟨hde, _⟩ := bgvDigitExtract_zero_of_rp liftPoly (e := e) (b := b) rlk hrp'
      have hh0 : (p ^ r - 1) / 2 = 0 := by rcases hrp' with rfl | rfl <;> (try cases r) <;> simp
      simp only [hmod, Ciphertext.mask_zero, Ciphertext.body_zero, centerLiftPoly_zero,
        roundScalePoly_zero, Negacyclic.coeffs_zero, Pi.zero_apply, hh0, Nat.cast_zero, add_zero,
        Int.cast_zero, hph0, hde]
      split_ifs <;> ext k <;> simp [Ciphertext.mulConst]
    · simp only [hmod, Ciphertext.mask_zero, Ciphertext.body_zero, centerLiftPoly_zero,
        roundScalePoly_zero, Negacyclic.coeffs_zero, Pi.zero_apply, Int.cast_zero, hph0,
        (ZMod.natCast_eq_zero_iff q₀ (p ^ e)).mpr hdvd, ZMod.valMinAbs_zero]
      ext k <;> simp [Ciphertext.mulConst]
  refine ⟨hboot0, ?_⟩
  dsimp only [bgvBootstrapWithResidues]
  rw [show (digitExtractLiftSteps liftPoly p e r).length = r from digitExtractLiftSteps_length ..,
    hmodR, hmod, ctResidues_zero]
  dsimp only
  simp only [Ciphertext.mask_zero, Ciphertext.body_zero,
    show polyResidues (0 : Negacyclic (ZMod q₀) d).coeffs = List.replicate d 0 by
      simp [polyResidues, replicate_zero_eq_ofFn_zero],
    List.map_replicate, valMinAbsResidue_zero_self, hr0]
  exact Prod.ext (foldl_ctMonomialMul_zero d Q _ hz_term Prod.fst rfl)
    (foldl_ctMonomialMul_zero d Q _ hz_term Prod.snd rfl)

private theorem length_foldl_addResidues_range {α : Type*} (Q d n : ℕ) (f : ℕ → α)
    (g : α → List ℕ) (hg : ∀ i, (g (f i)).length = d) :
    ((((List.range n).map f).map g).foldl (addResidues Q) (List.replicate d 0)).length = d :=
  length_foldl_addResidues Q d _ (List.replicate d 0) (by simp) fun _ h => by
    rcases List.mem_map.mp h with ⟨_, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    exact hg i

private theorem bgvBootstrapWith_zero_collapse (liftPoly : ℕ → Polynomial ℤ)
    {d q_in q₀ Q p e r b ℓ : ℕ} (hd : d ≠ 0) (rlk : KeySwitchKey d Q ℓ)
    (bk : Fin d → Ciphertext d Q) (ctIn : Ciphertext d q_in) (h : p ^ e = 1 ∨ Q = 1) :
    bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn = 0 ∧
      bgvBootstrapWithResidues d p Q (p ^ e) b ℓ q_in q₀ (kskResidues rlk)
        (List.ofFn fun j => ctResidues (bk j)) (digitExtractLiftSteps liftPoly p e r)
        (ctResidues ctIn) = ctResidues (0 : Ciphertext d Q) := by
  rcases h with hTe1 | rfl
  · have hz1 := zmod_eq_zero_of_eq_one hTe1
    have hboot0 : bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn = 0 := by
      simp only [bgvBootstrapWith, bgvBootstrapCoeffWith,
        show ∀ i a bv, bgvHomLinearPhase (p ^ e) bk a bv i = 0 from
          fun _ _ _ => by ext k <;> simp [bgvHomLinearPhase, hz1],
        hz1 (q₀ : ZMod (p ^ e)), ZMod.valMinAbs_zero]
      ext k <;> simp [Ciphertext.mulConst]
    have hc i := bgvBootstrapCoeffWithResidues_T_one (r := r) (b := b) (ℓ := ℓ) (q₀ := q₀)
      liftPoly hd hTe1 rlk bk i
    rw [bgvBootstrapWithResidues, digitExtractLiftSteps_length, ctResidues_zero]
    exact ⟨hboot0, Prod.ext (foldl_ctMonomialMul_zero d Q _ (hc · ..) Prod.fst rfl)
      (foldl_ctMonomialMul_zero d Q _ (hc · ..) Prod.snd rfl)⟩
  · have hl (g : List ℕ × List ℕ → List ℕ) (hg : g = Prod.fst ∨ g = Prod.snd) a₁ b₁ c₁ d₁ :=
      list_eq_replicate_zero_of_lt_one (length_foldl_addResidues_range 1 d d
        (fun i => ctMonomialMulResidues d 1 i (bgvBootstrapCoeffWithResidues d
          p 1 (p ^ e) b ℓ q₀ i (kskResidues rlk) (List.ofFn fun j => ctResidues (bk j))
          (digitExtractLiftSteps liftPoly p e r) a₁ b₁ c₁ d₁)) g fun _ => by
        rcases hg with rfl | rfl <;> simp [ctMonomialMulResidues, monomialMulResidues])
        (foldl_addResidues_one_lt _ _ fun _ hr => by simp [List.eq_of_mem_replicate hr])
    rw [ct_eq_zero_of_q_one rfl (bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn),
      ctResidues_zero]
    exact ⟨rfl, Prod.ext (hl Prod.fst (Or.inl rfl) _ _ _ _) (hl Prod.snd (Or.inr rfl) _ _ _ _)⟩

/-- `bgvBootstrapWithResidues` on `digitExtractLiftSteps liftPoly p e r` and `T_e = p ^ e` computes
`ctResidues (bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn)` (note `hQ` drops the
`0 < Q` requirement under `q_in = 1` when `p ^ e ∣ q₀`, including `q₀ = 0`). -/
theorem bgvBootstrapWithResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {d q_in q₀ Q p e r b ℓ : ℕ} (rlk : KeySwitchKey d Q ℓ) (bk : Fin d → Ciphertext d Q)
    (ctIn : Ciphertext d q_in)
    (hp : d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → q₀ ≠ 1 → 0 < p)
    (hqIn : d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in)
    (hq₀ : d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀)
    (hQ : d ≠ 0 → p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ 0 < p ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q) :
    bgvBootstrapWithResidues d p Q (p ^ e) b ℓ q_in q₀ (kskResidues rlk)
        (List.ofFn fun j => ctResidues (bk j)) (digitExtractLiftSteps liftPoly p e r)
        (ctResidues ctIn) =
      ctResidues (bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvBootstrapWithResidues, ctResidues, polyResidues]
  by_cases hc : p ^ e = 1 ∨ Q = 1
  · have h0 := bgvBootstrapWith_zero_collapse liftPoly (q₀ := q₀) (p := p) (e := e) (r := r)
      (b := b) hd rlk bk ctIn hc
    rw [h0.1, h0.2]
  obtain ⟨hTe1, hQ1⟩ := not_or.mp hc
  by_cases hz : (q_in = 1 ∨ q₀ = 1) ∧ (r = 0 ∨ p = 0 ∨ p ^ e ∣ q₀)
  · have h0 := bgvBootstrapWith_zero_mod liftPoly (e := e) (b := b) hd rlk bk ctIn hz.1 hz.2
    rw [h0.1, h0.2]
  have hpos : ¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ 0 < p ∨ q_in ≠ 1 ∧ q₀ ≠ 1 := by
    simp only [Nat.pos_iff_ne_zero]
    tauto
  have hQpos : 0 < Q := hQ hd hTe1 hpos
  have hpPos : 0 < p := hpos.elim (fun h => h.2.2) fun ⟨h1, h2⟩ => hp hd hQ1 hTe1 h1 h2
  have : NeZero Q := ⟨hQpos.ne'⟩
  obtain ⟨hmodR, haL, hbL⟩ := bgvModSwitch_centerLift_of_guards ctIn
    (hqIn hd hQ1 hTe1) (hq₀ hd hQ1 hTe1)
  dsimp only [bgvBootstrapWithResidues]
  rw [show (digitExtractLiftSteps liftPoly p e r).length = r from
      digitExtractLiftSteps_length .., hmodR]
  dsimp only
  rw [haL, hbL, roundScaleInt_eq _, roundScaleInt_eq _, show ((List.range d).map fun i =>
      ctMonomialMulResidues d Q i (bgvBootstrapCoeffWithResidues d p Q (p ^ e) b ℓ q₀ i
        (kskResidues rlk) (List.ofFn fun j => ctResidues (bk j))
        (digitExtractLiftSteps liftPoly p e r) _ _ _ _)) = List.ofFn fun i : Fin d =>
        ctResidues (Ciphertext.mulConst (negacyclicMonomial i.val) (bgvBootstrapCoeffWith
          liftPoly p e r b ℓ q₀ rlk bk _ _ _ _ i)) from List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [bgvBootstrapCoeffWithResidues_eq liftPoly rlk bk _ _ _ _ ⟨i, by simpa using hi⟩
        (fun _ _ => hpPos) (fun _ => hQpos), ctMonomialMulResidues_eq]]
  exact foldl_addResidues_ctOfFn (fun _ _ => hQpos) _

private theorem bgvPackedBootstrapWith_zero_mod (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in q₀ Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) Q ℓ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ℓ) (swapKey : KeySwitchKey (2 ^ m) Q ℓ)
    (bkS : Ciphertext (2 ^ m) Q) (ctIn : Ciphertext (2 ^ m) q_in)
    (hq1 : q_in = 1 ∨ q₀ = 1) (hzeroI : r = 0 ∨ n₁ = 0 ∨ n₂ = 0 ∨ p ^ e ∣ q₀) :
    let diags := packedBootstrapDiagsOfParams hm hp ζ₀ hζ₀ e r n₁ n₂
    bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
        rlk babyKeys giantKeys swapKey bkS ctIn = 0 ∧
      bgvPackedBootstrapWithResidues (2 ^ m) p Q (p ^ e) b ℓ q_in q₀
        (packedBootstrapKeysResidues rlk babyKeys giantKeys swapKey bkS)
        diags (digitExtractLiftSteps liftPoly p e r) (ctResidues ctIn) =
        ctResidues (0 : Ciphertext (2 ^ m) Q) := by
  intro diags
  obtain ⟨hmod, hmodR, _, _, hr0⟩ := bgvModSwitch_roundScale_zero (d := 2 ^ m) (p := p) (e := e)
    (r := r) hq1 ctIn
  have hzR : bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
      rlk babyKeys giantKeys swapKey bkS ctIn = 0 := by
    have hph (T : ℕ) : bgvPackedHomPhase T bkS 0 0 = 0 := by
      ext k <;> simp [bgvPackedHomPhase, Ciphertext.mulConst, materializeCiphertext_eq,
        centerLiftPoly_zero]
    rw [bgvPackedBootstrapWith]
    simp only [hmod, Ciphertext.mask_zero, Ciphertext.body_zero, centerLiftPoly_zero,
      roundScalePoly_zero, hph]
    rcases hzeroI with rfl | hn | hn | hdvd
    · rw [show (0 : Negacyclic ℤ (2 ^ m)) + Negacyclic.ofCoeffs
          (fun _ => (((p ^ 0 - 1) / 2 : ℕ) : ℤ)) = 0 by
            ext k
            simp, hph,
        show (0 : Ciphertext (2 ^ m) Q) = ⟨0, 0⟩ from rfl, fullLinear_zero_ct,
        bgvDigitExtractWith_zero, fullLinear_zero_ct]
      ext k <;> simp
    · subst hn
      simp only [fullLinear, bsgsDiag, Finset.univ_eq_empty, Finset.sum_empty]
      ext k <;> simp
    · subst hn
      simp only [fullLinear, bsgsDiag, Finset.univ_eq_empty, Finset.sum_empty]
      ext k <;> simp
    · simp only [(ZMod.natCast_eq_zero_iff q₀ (p ^ e)).mpr hdvd, ZMod.valMinAbs_zero]
      ext k <;> simp
  refine ⟨hzR, ?_⟩
  dsimp only [bgvPackedBootstrapWithResidues, packedBootstrapKeysResidues]
  rw [show (digitExtractLiftSteps liftPoly p e r).length = r from digitExtractLiftSteps_length ..,
    hmodR, hmod]
  dsimp only
  simp only [Ciphertext.mask_zero, Ciphertext.body_zero,
    show polyResidues (0 : Negacyclic (ZMod q₀) (2 ^ m)).coeffs = List.replicate (2 ^ m) 0 by
      simp [polyResidues, replicate_zero_eq_ofFn_zero],
    List.map_replicate, valMinAbsResidue_zero_self]
  have hphZ (T : ℕ) : bgvPackedHomPhaseResidues (2 ^ m) Q T (ctResidues bkS)
      (List.replicate (2 ^ m) 0) (List.replicate (2 ^ m) 0) =
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) :=
    bgvPackedHomPhaseResidues_zero _ _ _ (Or.inr (Or.inr ⟨fun _ h => List.eq_of_mem_replicate h,
      fun _ h => List.eq_of_mem_replicate h⟩))
  rcases hzeroI with rfl | hn | hn | hdvd
  · have hr1 : List.replicate (2 ^ m) ((2 * ((p ^ 0 : ℕ) : ℤ) * 0 + (q₀ : ℤ)) / (2 * (q₀ : ℤ)) +
        (((p ^ 0 - 1) / 2 : ℕ) : ℤ)) = List.replicate (2 ^ m) 0 := by
      simpa using hr0
    rw [hr0, hr1, hphZ, hphZ, fullLinearResidues_zero_ct,
      (bgvDigitExtract_zero_of_rp liftPoly (e := e) (b := b) rlk (Or.inl rfl)).2,
      fullLinearResidues_zero_ct, ctResidues_zero]
    simp [ctSubResidues, ctScalarMulResidues, subResidues_replicate_zero]
  · subst hn
    rw [hr0, hphZ, fullLinearResidues_zero (Or.inl (by simp [kskFamilyResidues])) _ _ _ _,
      ctResidues_zero]
    simp [ctSubResidues, ctScalarMulResidues, subResidues_replicate_zero]
  · subst hn
    rw [hr0, hphZ, fullLinearResidues_zero (Or.inr (by simp [kskFamilyResidues])) _ _ _ _,
      ctResidues_zero]
    simp [ctSubResidues, ctScalarMulResidues, subResidues_replicate_zero]
  · rw [hr0, hphZ, Nat.mod_eq_zero_of_dvd hdvd, valMinAbsResidue_zero_self, ctResidues_zero]
    exact ctSubResidues_zero_of_len _ (fullLinearResidues_len ..).1 (fullLinearResidues_len ..).2

/-- `bgvPackedBootstrapWithResidues` computes `ctResidues (bgvPackedBootstrapWith ...)` using
`RLWE.packedBootstrapKeysResidues` and `RLWE.packedBootstrapDiagsResidues` (note `hQ` drops the
`0 < Q` requirement under `q_in = 1` when `p ^ e ∣ q₀`, including `q₀ = 0`). -/
theorem bgvPackedBootstrapWithResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in q₀ Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ℓ : ℕ)
    (rlk : KeySwitchKey (2 ^ m) Q ℓ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) Q ℓ)
    (bkS : Ciphertext (2 ^ m) Q) (ctIn : Ciphertext (2 ^ m) q_in)
    (hqIn : Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in)
    (hq₀ : Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀)
    (hQ : p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q) :
    let diags := packedBootstrapDiagsOfParams hm hp ζ₀ hζ₀ e r n₁ n₂
    bgvPackedBootstrapWithResidues (2 ^ m) p Q (p ^ e) b ℓ q_in q₀
        (packedBootstrapKeysResidues rlk babyKeys giantKeys swapKey bkS)
        diags (digitExtractLiftSteps liftPoly p e r) (ctResidues ctIn) =
      ctResidues (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
        rlk babyKeys giantKeys swapKey bkS ctIn) := by
  intro diags
  by_cases hTe1 : p ^ e = 1
  · have : NeZero (p ^ e) := ⟨by omega⟩
    have hz1 := zmod_eq_zero_of_eq_one hTe1
    have hcp f : castPoly (q := Q) (centerLiftPoly (castPoly (q := p ^ e) (d := 2 ^ m) f)) = 0 :=
      Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_centerLiftPoly, hz1]
    dsimp only [bgvPackedBootstrapWithResidues]
    rw [digitExtractLiftSteps_length, valMinAbsResidue_mod_eq_valMinAbs,
      hz1 (q₀ : ZMod (p ^ e)), ZMod.valMinAbs_zero, hTe1,
      bgvPackedHomPhaseResidues_zero _ _ _ (Or.inr (Or.inl rfl)),
      ctSubResidues_zero_of_len _ (fullLinearResidues_len ..).1 (fullLinearResidues_len ..).2]
    simp [bgvPackedBootstrapWith, ctResidues, polyResidues, bgvPackedHomPhase, hcp, hTe1,
      hz1 (q₀ : ZMod (p ^ e)), ZMod.valMinAbs_zero, Ciphertext.mulConst, materializeCiphertext_eq]
  by_cases hQ1 : Q = 1
  · subst hQ1
    dsimp only [bgvPackedBootstrapWithResidues, packedBootstrapKeysResidues]
    rw [bgvPackedHomPhaseResidues_zero _ _ _ (Or.inl rfl),
      ct_eq_zero_of_q_one rfl (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r
        n₁ n₂ b ℓ rlk babyKeys giantKeys swapKey bkS ctIn), ctResidues_zero]
    exact ctSubScalar_q_one_eq_zero _ _ _ (by simp) (by simp)
      (fullLinearResidues_len ..).1 (fullLinearResidues_len ..).2
  by_cases hz : (q_in = 1 ∨ q₀ = 1) ∧ (r = 0 ∨ n₁ = 0 ∨ n₂ = 0 ∨ p ^ e ∣ q₀)
  · have h0 := bgvPackedBootstrapWith_zero_mod liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
      rlk babyKeys giantKeys swapKey bkS ctIn hz.1 hz.2
    rw [h0.1, h0.2]
  have hQpos : 0 < Q := hQ hTe1 (by tauto)
  have : NeZero Q := ⟨hQpos.ne'⟩
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  obtain ⟨hmodR, haL, hbL⟩ := bgvModSwitch_centerLift_of_guards ctIn (hqIn hQ1 hTe1) (hq₀ hQ1 hTe1)
  dsimp only [bgvPackedBootstrapWithResidues, packedBootstrapKeysResidues,
    packedBootstrapDiagsOfParams, packedBootstrapDiagsResidues, diags]
  rw [show (digitExtractLiftSteps liftPoly p e r).length = r from digitExtractLiftSteps_length ..,
    (pow_add p e r).symm, valMinAbsResidue_mod_eq_valMinAbs, hmodR,
    haL, hbL, roundScaleInt_eq _, roundScaleInt_eq _, List.map_ofFn,
    bgvPackedHomPhaseResidues_eq (T := p ^ (e + r)) bkS _ _ (fun _ _ => pow_pos hp.pos _)
      (fun _ _ => hQpos), fullLinearResidues_eq b (fun _ _ => hQpos),
    bgvDigitExtractWithResidues_eq liftPoly rlk r _ (fun _ _ _ => hQpos),
    fullLinearResidues_eq b (fun _ _ => hQpos),
    bgvPackedHomPhaseResidues_eq bkS _ _ (fun _ _ => pow_pos hp.pos _) (fun _ _ => hQpos),
    ctScalarMulResidues_eq, ctSubResidues_eq]
  rfl

/-- `bgvBootstrapDecryptResidues` computes `polyResidues (BGV.decrypt (p ^ e) sOut ...).coeffs`
under the same guards as `bgvBootstrapWithResidues_eq`. -/
theorem bgvBootstrapDecryptResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {d q_in q₀ Q p e r b ℓ : ℕ} (rlk : KeySwitchKey d Q ℓ) (bk : Fin d → Ciphertext d Q)
    (sOut : Negacyclic (ZMod Q) d) (ctIn : Ciphertext d q_in)
    (hp : d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → q₀ ≠ 1 → 0 < p)
    (hqIn : d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in)
    (hq₀ : d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀)
    (hQ : d ≠ 0 → p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ 0 < p ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q) :
    bgvBootstrapDecryptResidues d p Q (p ^ e) b ℓ q_in q₀ (kskResidues rlk)
        (List.ofFn fun j => ctResidues (bk j)) (digitExtractLiftSteps liftPoly p e r)
        (polyResidues sOut.coeffs) (ctResidues ctIn) =
      polyResidues (decrypt (p ^ e) sOut
        (bgvBootstrapWith liftPoly (q₀ := q₀) p e r b ℓ rlk bk ctIn)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvBootstrapDecryptResidues, bgvDecryptResidues, subResidues, padResidues, polyResidues]
  by_cases hTe1 : p ^ e = 1
  · rw [bgvBootstrapDecryptResidues, hTe1, bgvDecryptResidues_t_one]
    exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim (_ : ZMod 1) 0]
  by_cases hQ1 : Q = 1
  · subst hQ1
    rw [bgvBootstrapDecryptResidues,
      bgvBootstrapWithResidues_eq liftPoly rlk bk ctIn hp hqIn hq₀ hQ, bgvDecryptResidues_eq]
  by_cases hq1 : q_in = 1 ∨ q₀ = 1
  · by_cases hrp : r = 0 ∨ p = 0 ∨ p ^ e ∣ q₀
    · have h0 := bgvBootstrapWith_zero_mod liftPoly (e := e) (b := b) hd rlk bk ctIn hq1 hrp
      rw [bgvBootstrapDecryptResidues, h0.1, h0.2, bgvDecryptResidues_zero_ct]
    · have : NeZero Q := ⟨(hQ hd hTe1 (Or.inl (by
        simp only [Nat.pos_iff_ne_zero]
        tauto))).ne'⟩
      rw [bgvBootstrapDecryptResidues,
        bgvBootstrapWithResidues_eq liftPoly rlk bk ctIn hp hqIn hq₀ hQ, bgvDecryptResidues_eq]
  · have : NeZero Q := ⟨(hQ hd hTe1 (Or.inr (not_or.mp hq1))).ne'⟩
    rw [bgvBootstrapDecryptResidues,
      bgvBootstrapWithResidues_eq liftPoly rlk bk ctIn hp hqIn hq₀ hQ, bgvDecryptResidues_eq]

/-- `bgvPackedBootstrapDecryptResidues` computes
`polyResidues (BGV.decrypt (p ^ e) sOut (bgvPackedBootstrapWith ...)).coeffs` under the same
guards as `bgvPackedBootstrapWithResidues_eq`. -/
theorem bgvPackedBootstrapDecryptResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in q₀ Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ℓ : ℕ)
    (rlk : KeySwitchKey (2 ^ m) Q ℓ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) Q ℓ)
    (bkS : Ciphertext (2 ^ m) Q) (sOut : Negacyclic (ZMod Q) (2 ^ m))
    (ctIn : Ciphertext (2 ^ m) q_in)
    (hqIn : Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in)
    (hq₀ : Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀)
    (hQ : p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q) :
    let diags := packedBootstrapDiagsOfParams hm hp ζ₀ hζ₀ e r n₁ n₂
    bgvPackedBootstrapDecryptResidues (2 ^ m) p Q (p ^ e) b ℓ q_in q₀
        (packedBootstrapKeysResidues rlk babyKeys giantKeys swapKey bkS)
        diags (digitExtractLiftSteps liftPoly p e r) (polyResidues sOut.coeffs) (ctResidues ctIn) =
      polyResidues (decrypt (p ^ e) sOut
        (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
          rlk babyKeys giantKeys swapKey bkS ctIn)).coeffs := by
  intro diags
  by_cases hTe1 : p ^ e = 1
  · rw [bgvPackedBootstrapDecryptResidues, hTe1, bgvDecryptResidues_t_one]
    exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim (_ : ZMod 1) 0]
  by_cases hq0 : Q = 0
  · subst hq0
    have hq1 : q_in = 1 ∨ q₀ = 1 := by
      by_contra h
      exact (hQ hTe1 (Or.inr (not_or.mp h))).ne' rfl
    have hz : r = 0 ∨ n₁ = 0 ∨ n₂ = 0 ∨ p ^ e ∣ q₀ := by
      by_contra h
      exact (hQ hTe1 (Or.inl (by tauto))).ne' rfl
    have h0 := bgvPackedBootstrapWith_zero_mod liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
      rlk babyKeys giantKeys swapKey bkS ctIn hq1 hz
    rw [bgvPackedBootstrapDecryptResidues, h0.1, h0.2, bgvDecryptResidues_zero_ct]
  · have : NeZero Q := ⟨hq0⟩
    rw [bgvPackedBootstrapDecryptResidues,
      bgvPackedBootstrapWithResidues_eq liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ b ℓ
        rlk babyKeys giantKeys swapKey bkS ctIn hqIn hq₀ hQ, bgvDecryptResidues_eq]

end Cslib.Crypto.RLWE.BGV
