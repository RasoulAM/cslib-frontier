/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BFV.PolyEvalBSGS
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.PolyEvalNative
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Native Residue Arithmetic for Homomorphic BFV BSGS Polynomial Evaluation

Provides full-input native residue-list realizations, exact algebraic agreement theorems, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the homomorphic
baby-step/giant-step (BSGS) polynomial evaluator `BFV.bfvPolyEvalBSGS` in
`CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGS.lean` over `Negacyclic (ZMod q) d`,
reusing the shared generic BSGS engine in
`CslibFrontier/Crypto/Computational/RLWE/BSGS/PolyEvalNative.lean` (`RLWE.bsgsCoeffBlocks`,
`RLWE.bsgsChunkResidues`, `RLWE.babyPowersWithResidues`, `RLWE.giantPowersRevWithResidues`,
`RLWE.treeEvalWithResidues`, and `RLWE.polyEvalBSGSWithResidues`) together with
`BFV.bfvMulResidues` and `BFV.bfvTrivialCtResidues` from
`CslibFrontier/Crypto/Computational/RLWE/BFV/Native.lean`:

1. **BFV BSGS phase operators** (`bfvBabyPowersResidues`, `bfvGiantPowersRevResidues`,
   `bfvTreeEvalResidues`): instantiate the shared generic BSGS core with `BFV.bfvMulResidues` and
   unit constant `q / t * (1 % t)` (matching `BFV.trivialCt t (plainLift 1)` for all `t, q : ℕ`,
   including `t = 0`, `t = 1`, and `q = 0`).
2. **End-to-end BSGS evaluator** (`bfvPolyEvalBSGSResidues`): derives `k := (blocks.getD 0
   []).length` and `r := blocks.length.size - 1`, keeping only ring degree `d` in unary `encUnary`
   (while `t, q, b, ℓ, rlk, blocks, ct` are binary, reusing `encList (encList encIntBin)` directly).
   At `q = 0`, `trivialCt t (plainLift 1) = 0` and `BFV.mul` returns `0`, so
   `bfvPolyEvalBSGSResidues_eq` holds whenever `d ≠ 0 → 1 < k → 0 < q` (including `k = 1` at
   `q = 0`).

## Scope

This module covers native residue-list execution, exact agreement with `BFV.bfvPolyEvalBSGS` and its
BSGS phases, and uniform polynomial-time certificates. Only `d` (plus explicit table lengths `n`,
`r` on the standalone phase operators) uses `encUnary`; `t`, `q`, `b`, `ℓ`, `rlk`, `blocks`, and
`ct` are binary. Noise bounds, CRT slot batching, RNS arithmetic, NTT optimizations, sampling, and
security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvBabyPowersResidues`: native descending baby-step power table realizing
  `polyEvalBSGSWith.babyOf` for BFV (`BFV.mul`, `BFV.trivialCt t (plainLift 1)`).
* `Cslib.Crypto.RLWE.BFV.bfvGiantPowersRevResidues`: native ascending giant-step power list
  realizing `(polyEvalBSGSWith.gs ...).reverse` for BFV.
* `Cslib.Crypto.RLWE.BFV.bfvTreeEvalResidues`: native bottom-up balanced binary giant-step tree
  evaluator realizing `polyEvalBSGSWith.treeOf` for BFV.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGSResidues`: end-to-end native BFV BSGS evaluator realizing
  `BFV.bfvPolyEvalBSGS`.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvBabyPowersResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvGiantPowersRevResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvTreeEvalResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGSResidues_eq`: exact agreement theorems on canonical residue
  projections under exact zero-collapse guards (`d ≠ 0 → n ≠ 0 → 0 < q`, `d ≠ 0 → r ≠ 0 → 0 < q`,
  `d ≠ 0 → 0 < q` with `d ≠ 0 → r' ≠ 0 → gs ≠ []`, and `d ≠ 0 → 1 < k → 0 < q`).
* `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvBabyPowersResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvGiantPowersRevResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvTreeEvalResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvPolyEvalBSGSResidues`: unconditional `@[fun_prop]`
  uniform polynomial-time certificates.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science,
  vol. 7417, pp. 868–886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM Journal on Computing 2(1), pp. 60–66, 1973.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS Turing.MultiTapeTM

/-! ### 1. Native Residue-List Definitions -/

/-- Native descending table `[ct ^ n, …, ct ^ 1, one]` of BFV baby-step ciphertext powers
instantiating `RLWE.babyPowersWithResidues` with `bfvMulResidues` and unit constant
`q / t * (1 % t)` (matching `bfvTrivialCtResidues` on `plainLift 1`). -/
@[expose] def bfvBabyPowersResidues (d t q b ℓ n : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  babyPowersWithResidues (bfvMulResidues d t q b ℓ rlk) (q / t * (1 % t)) d q n ct

/-- Native ascending list `[xk, xk ^ 2, …, xk ^ (2 ^ (r - 1))]` of BFV giant-step ciphertext powers
instantiating `RLWE.giantPowersRevWithResidues` with `bfvMulResidues`. -/
@[expose] def bfvGiantPowersRevResidues (d t q b ℓ r : ℕ) (rlk : List (List ℕ × List ℕ))
    (xk : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  giantPowersRevWithResidues (bfvMulResidues d t q b ℓ rlk) d q r xk

/-- Native bottom-up balanced binary BFV giant-step tree evaluator instantiating
`RLWE.treeEvalWithResidues` with `bfvMulResidues`. -/
@[expose] def bfvTreeEvalResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (gsRev leaves : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  treeEvalWithResidues (bfvMulResidues d t q b ℓ rlk) d q gsRev leaves

/-- End-to-end native BFV BSGS polynomial evaluator instantiating `RLWE.polyEvalBSGSWithResidues`
with `bfvMulResidues` and unit constant `q / t * (1 % t)`. -/
@[expose] def bfvPolyEvalBSGSResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (blocks : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  polyEvalBSGSWithResidues (bfvMulResidues d t q b ℓ rlk) (q / t * (1 % t)) d q blocks ct

/-! ### 2. Exact Semantic Equivalences -/

private theorem ctResidues_trivialCt_zero {d t q : ℕ} :
    trivialCt t (q := q) (0 : Negacyclic ℤ d) = 0 := by
  ext i <;> simp [trivialCt]

private theorem ctResidues_trivialCt_one {d t q : ℕ} (hd : d ≠ 0) :
    ctResidues (trivialCt t (q := q) (plainLift (1 : Negacyclic (ZMod t) d))) =
      (List.replicate d 0, (q / t * (1 % t) % q) :: List.replicate (d - 1) 0) := by
  have hval1 : ((1 : ZMod t).val : ℤ) = (1 % t : ℕ) := by
    simp [ZMod.val_one_eq_one_mod]
  have hpl : List.ofFn (plainLift (1 : Negacyclic (ZMod t) d)).coeffs =
      ((1 % t : ℕ) : ℤ) :: List.replicate (d - 1) (0 : ℤ) := by
    cases d with
    | zero => exact absurd rfl hd
    | succ d =>
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      cases i with
      | zero => simp [coeffs_plainLift, Negacyclic.coeffs_one, hval1]
      | succ i => simp [coeffs_plainLift, Negacyclic.coeffs_one, List.getElem_cons_succ]
  rw [← bfvTrivialCtResidues_eq, hpl]
  refine Prod.ext rfl ?_
  cases d with
  | zero => exact absurd rfl hd
  | succ d =>
    refine List.ext_getElem (by simp [bfvTrivialCtResidues]) fun i _ _ => ?_
    cases i with
    | zero =>
      simp only [bfvTrivialCtResidues, List.getElem_map, List.getElem_range, List.getElem_cons_zero,
        List.getD_cons_zero]
      rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
    | succ i =>
      simp [bfvTrivialCtResidues, List.getD_eq_getElem?_getD,
        List.getElem?_getD_replicate_default_eq]

private theorem bfvMul_zero_q0 {d t b ℓ : ℕ} (rlk : KeySwitchKey d 0 ℓ) (x y : Ciphertext d 0) :
    mul t b ℓ rlk x y = 0 := by
  have h0 (p : Negacyclic ℤ d) : castPoly (q := 0) (roundScalePoly t 0 p) = 0 :=
    Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
  have hpd (j : Fin ℓ) : polyDecomp b ℓ (0 : Negacyclic (ZMod 0) d) j = 0 :=
    Negacyclic.ext <| funext fun _ => by simp [polyDecomp]
  ext i <;> simp [mul, tensorMul, tensorMulInt, QuadCiphertext.map, relin, keySwitch,
    keySwitchWith, h0, hpd]

/-- `bfvBabyPowersResidues` agrees with `(polyEvalBSGSWith.babyOf ...).map ctResidues` on
canonical residue projections for all `d, t, q, b, ℓ, n : ℕ` with `d ≠ 0 → n ≠ 0 → 0 < q`. -/
theorem bfvBabyPowersResidues_eq {d t q ℓ : ℕ} (b n : ℕ) (hq : d ≠ 0 → n ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    bfvBabyPowersResidues d t q b ℓ n (kskResidues rlk) (ctResidues ct) =
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
        (trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))) ct n).map ctResidues := by
  by_cases hd : d = 0
  · subst hd
    exact babyPowersWithResidues_eq (fun h => absurd rfl h) (mul t b ℓ rlk)
      (bfvMulResidues 0 t q b ℓ (kskResidues rlk)) (fun _ _ => bfvMulResidues_eq rlk)
      (trivialCt t (plainLift 1)) (q / t * (1 % t)) (fun h => absurd rfl h) ct n
  by_cases hn : n = 0
  · subst hn
    rw [bfvBabyPowersResidues, babyPowersWithResidues, polyEvalBSGSWith.babyOf]
    by_cases hq0 : q = 0
    · subst hq0
      have h1 := ctResidues_trivialCt_one (d := d) (t := t) (q := 0) hd
      have hrep : List.replicate d 0 = 0 :: List.replicate (d - 1) 0 := by
        cases d with
        | zero => exact absurd rfl hd
        | succ d => rfl
      simp [hd, h1, hrep]
    · simp only [hd, hq0, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        List.range_zero, List.foldl_nil]
      exact congrArg List.singleton (ctResidues_trivialCt_one hd).symm
  exact babyPowersWithResidues_eq (fun _ => hq hd hn) (mul t b ℓ rlk)
    (bfvMulResidues d t q b ℓ (kskResidues rlk)) (fun _ _ => bfvMulResidues_eq rlk)
    (trivialCt t (plainLift 1)) (q / t * (1 % t)) ctResidues_trivialCt_one ct n

/-- `bfvGiantPowersRevResidues` agrees with `((polyEvalBSGSWith.gs ...).map ctResidues).reverse`
for all `d, t, q, b, ℓ, r : ℕ` with `d ≠ 0 → r ≠ 0 → 0 < q`. -/
theorem bfvGiantPowersRevResidues_eq {d t q ℓ : ℕ} (b r : ℕ) (hq : d ≠ 0 → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (xk : Ciphertext d q) :
    bfvGiantPowersRevResidues d t q b ℓ r (kskResidues rlk) (ctResidues xk) =
      ((polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
        xk r).map ctResidues).reverse :=
  giantPowersRevWithResidues_eq r hq (mul t b ℓ rlk)
    (bfvMulResidues d t q b ℓ (kskResidues rlk)) (fun _ _ => bfvMulResidues_eq rlk) xk

/-- `bfvTreeEvalResidues` agrees with `ctResidues (polyEvalBSGSWith.treeOf ...)` on canonical
residue projections for all `d, t, q, b, ℓ, s, r' : ℕ` with `d ≠ 0 → 0 < q` and
`d ≠ 0 → r' ≠ 0 → gs ≠ []`. -/
theorem bfvTreeEvalResidues_eq {d t q ℓ : ℕ} (b : ℕ) (hq : d ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (chunk : ℕ → Ciphertext d q)
    (gs : List (Ciphertext d q)) (s r' offset : ℕ) (hgs : d ≠ 0 → r' ≠ 0 → gs ≠ []) :
    bfvTreeEvalResidues d t q b ℓ (kskResidues rlk)
      ((List.range r').map fun u => ctResidues (gs.getD (gs.length - 1 - (s + u)) 0))
      (List.ofFn fun i : Fin (2 ^ r') => ctResidues
        (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
          (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
          chunk gs s (offset + i.val * 2 ^ s))) =
      ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
        chunk gs (s + r') offset) :=
  treeEvalWithResidues_eq hq (mul t b ℓ rlk)
    (bfvMulResidues d t q b ℓ (kskResidues rlk)) (fun _ _ => bfvMulResidues_eq rlk)
    chunk gs s r' offset hgs

/-- `bfvPolyEvalBSGSResidues` agrees with `ctResidues (BFV.bfvPolyEvalBSGS t b ℓ rlk k r cs ct)`
for all `d, t, q, b, ℓ, k, r : ℕ` with `d ≠ 0 → 1 < k → 0 < q` (at `k = 1, q = 0`,
`trivialCt t (plainLift 1) = 0` and `BFV.mul = 0`, so both sides collapse to zero). -/
theorem bfvPolyEvalBSGSResidues_eq {d t q ℓ : ℕ} (b k r : ℕ) (hq : d ≠ 0 → 1 < k → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (cs : ℕ → ℤ) (ct : Ciphertext d q) :
    bfvPolyEvalBSGSResidues d t q b ℓ (kskResidues rlk) (bsgsCoeffBlocks k r cs) (ctResidues ct) =
      ctResidues (bfvPolyEvalBSGS t b ℓ rlk k r cs ct) := by
  rw [bfvPolyEvalBSGS_eq, ctResidues_trivialCt_zero]
  by_cases hd : d = 0
  · subst hd
    simp [bfvPolyEvalBSGSResidues, polyEvalBSGSWithResidues, ctResidues, polyResidues]
  by_cases hk : k = 0
  · subst hk
    simp [bfvPolyEvalBSGSResidues, polyEvalBSGSWithResidues, polyEvalBSGSWith, ctResidues_zero,
      bsgsCoeffBlocks]
  by_cases hk1 : k = 1
  · subst hk1
    by_cases hq0 : q = 0
    · subst hq0
      have h1 : trivialCt t (q := 0) (plainLift (1 : Negacyclic (ZMod t) d)) = 0 := by
        ext i <;> simp [trivialCt, delta]
      have hchunk (b' : List (Ciphertext d 0)) (hb0 : b'.getD (b'.length - 1) 0 = 0) (off : ℕ) :
          polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
            bfvScalarMul 0 cs b' off 1 = 0 := by
        change (if cs (off + 0) = 0 then (0 : Ciphertext d 0)
          else materializeCiphertext (0 + bfvScalarMul (cs (off + 0))
            (b'.getD (b'.length - 1 - 0) 0))) = 0
        rw [Nat.sub_zero, hb0]
        split_ifs
        · rfl
        · ext i <;> simp [bfvScalarMul, materializeCiphertext_eq]
      have htree (b' g : List (Ciphertext d 0)) (s off : ℕ)
          (hc : ∀ o, polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
            bfvScalarMul 0 cs b' o 1 = 0) :
          let addM := fun x y : Ciphertext d 0 => materializeCiphertext (x + y)
          let mulM := fun x y : Ciphertext d 0 => materializeCiphertext (mul t b ℓ rlk x y)
          let ch := fun o => polyEvalBSGSWith.chunkOf addM bfvScalarMul 0 cs b' o 1
          polyEvalBSGSWith.treeOf addM mulM ch g s off = 0 := by
        intro addM mulM ch
        induction s generalizing off with
        | zero => exact hc off
        | succ s ih =>
          change addM (polyEvalBSGSWith.treeOf addM mulM ch g s off)
            (mulM _ (polyEvalBSGSWith.treeOf addM mulM ch g s (off + 2 ^ s))) = 0
          rw [ih, ih, show ∀ x, mulM x 0 = 0 from fun x => by
            simp [mulM, bfvMul_zero_q0, materializeCiphertext_eq]]
          ext i <;> simp [addM, materializeCiphertext_eq]
      have hb0 : polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
          (0 : Ciphertext d 0) ct 0 = [0] := rfl
      have hb1 : polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
          (0 : Ciphertext d 0) ct 1 = [ct, 0] := rfl
      rw [bfvPolyEvalBSGSResidues, polyEvalBSGSWithResidues, polyEvalBSGSWith]
      dsimp only
      rw [ite_eq_left (by simp), ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left rfl, h1, hb0, hchunk [0] rfl 0, ctResidues_zero]
      · rw [ite_eq_right hr0, h1, hb1]
        simp only [mul_one]
        rw [htree [ct, 0] _ r 0 (fun o => hchunk [ct, 0] rfl o), ctResidues_zero]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
      exact polyEvalBSGSWithResidues_eq 1 r (fun _ _ => hqpos) (mul t b ℓ rlk)
        (bfvMulResidues d t q b ℓ (kskResidues rlk)) (fun _ _ => bfvMulResidues_eq rlk)
        (trivialCt t (plainLift 1)) (q / t * (1 % t)) ctResidues_trivialCt_one cs ct
  · exact polyEvalBSGSWithResidues_eq k r (fun hd' _ => hq hd' (by omega)) (mul t b ℓ rlk)
      (bfvMulResidues d t q b ℓ (kskResidues rlk)) (fun _ _ => bfvMulResidues_eq rlk)
      (trivialCt t (plainLift 1)) (q / t * (1 % t)) ctResidues_trivialCt_one cs ct

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bfvBabyPowersResidues` is computable in uniform polynomial time with unary `d`, `n` and
binary `t`, `q`, `b`, `ℓ`, `rlk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bfvBabyPowersResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ n : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvBabyPowersResidues (d x) (t x) (q x) (b x) (ℓ x) (n x) (rlk x) (ct x))
      enc (encList encCtResidues) :=
  computableInPolyTime_babyPowersWithResidues hd hq hn (by realize_ppt) hct
    (fun hf h1 h2 => computableInPolyTime_bfvMulResidues (hd.comp hf) (ht.comp hf) (hq.comp hf)
      (hb.comp hf) (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq) (rlk x) _)

/-- `bfvGiantPowersRevResidues` is computable in uniform polynomial time with unary `d`, `r` and
binary `t`, `q`, `b`, `ℓ`, `rlk`, and `xk`. -/
@[fun_prop]
theorem computableInPolyTime_bfvGiantPowersRevResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {xk : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hxk : ComputableInPolyTime xk enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvGiantPowersRevResidues (d x) (t x) (q x) (b x) (ℓ x) (r x) (rlk x) (xk x))
      enc (encList encCtResidues) :=
  computableInPolyTime_giantPowersRevWithResidues hd hq hr hxk
    (fun hf h1 h2 => computableInPolyTime_bfvMulResidues (hd.comp hf) (ht.comp hf) (hq.comp hf)
      (hb.comp hf) (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq) (rlk x) _)

/-- `bfvTreeEvalResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `b`, `ℓ`, `rlk`, `gsRev`, and `leaves`. -/
@[fun_prop]
theorem computableInPolyTime_bfvTreeEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {gsRev leaves : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hgs : ComputableInPolyTime gsRev enc (encList encCtResidues))
    (hleaves : ComputableInPolyTime leaves enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bfvTreeEvalResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (gsRev x) (leaves x))
      enc encCtResidues :=
  computableInPolyTime_treeEvalWithResidues hd hq hgs hleaves
    (fun hf h1 h2 => computableInPolyTime_bfvMulResidues (hd.comp hf) (ht.comp hf) (hq.comp hf)
      (hb.comp hf) (hℓ.comp hf) (hrlk.comp hf) h1 h2)

/-- `bfvPolyEvalBSGSResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `b`, `ℓ`, `rlk`, `blocks`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bfvPolyEvalBSGSResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hblocks : ComputableInPolyTime blocks enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvPolyEvalBSGSResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (blocks x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_polyEvalBSGSWithResidues hd hq (by realize_ppt) hblocks hct
    (fun hf h1 h2 => computableInPolyTime_bfvMulResidues (hd.comp hf) (ht.comp hf) (hq.comp hf)
      (hb.comp hf) (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq) (rlk x) _)

/-! ### 4. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def bfvBsgsWitCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => -2
  | 2 => 3
  | 3 => -1
  | 4 => 2
  | 5 => -1
  | _ => 0

private def bfvBsgsWitRLK : KeySwitchKey 2 257 3 :=
  ⟨fun j =>
    match j.val with
    | 0 => ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![5, 3]⟩
    | 1 => ⟨Negacyclic.ofCoeffs ![4, 7], Negacyclic.ofCoeffs ![1, 6]⟩
    | _ => ⟨Negacyclic.ofCoeffs ![3, 2], Negacyclic.ofCoeffs ![7, 4]⟩⟩

private def bfvBsgsWitCt : Ciphertext 2 257 :=
  ⟨Negacyclic.ofCoeffs ![3, 5], Negacyclic.ofCoeffs ![51, 102]⟩

-- Active degree-5 witness (`k = 2, r = 3, d = 2, t = 5, q = 257, b = 3, ℓ = 3`, signed
-- coefficients including negative values, nonzero `rlk` and `ct`), pinning exact computed residue
-- outputs for both `bfvBabyPowersResidues` and `bfvPolyEvalBSGSResidues` via `decide +kernel`, plus
-- nonzero linear evaluation at `r = 0, k = 2` (`[[3, -2]]`).
private example :
    let rlkR := kskResidues bfvBsgsWitRLK
    let ctR := ctResidues bfvBsgsWitCt
    let blocks := bsgsCoeffBlocks 2 3 bfvBsgsWitCoeffs
    bfvBabyPowersResidues 2 5 257 3 3 2 rlkR ctR =
      [([242, 24], [102, 207]), ([3, 5], [51, 102]), ([0, 0], [51, 0])] ∧
    bfvPolyEvalBSGSResidues 2 5 257 3 3 rlkR blocks ctR = ([213, 159], [63, 2]) ∧
    ([213, 159], [63, 2]) ≠ ([0, 0], [0, 0]) ∧
    ([213, 159], [63, 2]) ≠ ctR ∧
    bfvPolyEvalBSGSResidues 2 5 257 3 3 rlkR blocks ctR =
      ctResidues (bfvPolyEvalBSGS 5 3 3 bfvBsgsWitRLK 2 3 bfvBsgsWitCoeffs bfvBsgsWitCt) ∧
    bfvPolyEvalBSGSResidues 2 5 257 3 3 rlkR [[3, -2]] ctR = ([251, 247], [51, 53]) := by
  have hrlkR : kskResidues bfvBsgsWitRLK =
      [([2, 1], [5, 3]), ([4, 7], [1, 6]), ([3, 2], [7, 4])] := by decide +kernel
  have hctR : ctResidues bfvBsgsWitCt = ([3, 5], [51, 102]) := by decide +kernel
  have hblocks : bsgsCoeffBlocks 2 3 bfvBsgsWitCoeffs =
      [[1, -2], [3, -1], [2, -1], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]] := by decide +kernel
  have hbaby : bfvBabyPowersResidues 2 5 257 3 3 2
      [([2, 1], [5, 3]), ([4, 7], [1, 6]), ([3, 2], [7, 4])] ([3, 5], [51, 102]) =
      [([242, 24], [102, 207]), ([3, 5], [51, 102]), ([0, 0], [51, 0])] := by decide +kernel
  have heval : bfvPolyEvalBSGSResidues 2 5 257 3 3
      [([2, 1], [5, 3]), ([4, 7], [1, 6]), ([3, 2], [7, 4])]
      [[1, -2], [3, -1], [2, -1], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]]
      ([3, 5], [51, 102]) = ([213, 159], [63, 2]) := by decide +kernel
  have hlin : bfvPolyEvalBSGSResidues 2 5 257 3 3
      [([2, 1], [5, 3]), ([4, 7], [1, 6]), ([3, 2], [7, 4])] [[3, -2]]
      ([3, 5], [51, 102]) = ([251, 247], [51, 53]) := by decide +kernel
  refine ⟨by rw [hrlkR, hctR, hbaby], by rw [hrlkR, hctR, hblocks, heval], by decide, ?_,
    bfvPolyEvalBSGSResidues_eq 3 2 3 (fun _ _ => by decide)
      bfvBsgsWitRLK bfvBsgsWitCoeffs bfvBsgsWitCt,
    by rw [hrlkR, hctR, hlin]⟩
  rw [hctR]
  decide

-- Boundary witnesses: `(d = 0, q = 0)`, `(k = 0, q = 0)`, `(k = 1, r = 0, q = 0)`,
-- `(k = 1, r = 1, q = 0)`, `(n = 0, q = 0)`, `(t = 0, q = 17)`, `(t = 1, q = 17)`, and `q = 1`.
private example (rlk0 : KeySwitchKey 0 0 2) (ct0 : Ciphertext 0 0)
    (rlk20 : KeySwitchKey 2 0 2) (ct20 : Ciphertext 2 0)
    (rlk17 : KeySwitchKey 2 17 2) (ct17 : Ciphertext 2 17)
    (rlk1 : KeySwitchKey 2 1 2) (ct1 : Ciphertext 2 1) :
    bfvBabyPowersResidues 2 5 0 3 2 0 (kskResidues rlk20) (ctResidues ct20) =
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul 5 3 2 rlk20 x y))
        (trivialCt 5 (plainLift (1 : Negacyclic (ZMod 5) 2))) ct20 0).map ctResidues ∧
    bfvPolyEvalBSGSResidues 0 5 0 3 2 (kskResidues rlk0) (bsgsCoeffBlocks 2 1 bfvBsgsWitCoeffs)
      (ctResidues ct0) = ctResidues (bfvPolyEvalBSGS 5 3 2 rlk0 2 1 bfvBsgsWitCoeffs ct0) ∧
    bfvPolyEvalBSGSResidues 2 5 0 3 2 (kskResidues rlk20) (bsgsCoeffBlocks 0 2 bfvBsgsWitCoeffs)
      (ctResidues ct20) = ctResidues (bfvPolyEvalBSGS 5 3 2 rlk20 0 2 bfvBsgsWitCoeffs ct20) ∧
    bfvPolyEvalBSGSResidues 2 5 0 3 2 (kskResidues rlk20) (bsgsCoeffBlocks 1 0 bfvBsgsWitCoeffs)
      (ctResidues ct20) = ctResidues (bfvPolyEvalBSGS 5 3 2 rlk20 1 0 bfvBsgsWitCoeffs ct20) ∧
    bfvPolyEvalBSGSResidues 2 5 0 3 2 (kskResidues rlk20) (bsgsCoeffBlocks 1 1 bfvBsgsWitCoeffs)
      (ctResidues ct20) = ctResidues (bfvPolyEvalBSGS 5 3 2 rlk20 1 1 bfvBsgsWitCoeffs ct20) ∧
    bfvPolyEvalBSGSResidues 2 0 17 3 2 (kskResidues rlk17) (bsgsCoeffBlocks 2 1 bfvBsgsWitCoeffs)
      (ctResidues ct17) = ctResidues (bfvPolyEvalBSGS 0 3 2 rlk17 2 1 bfvBsgsWitCoeffs ct17) ∧
    bfvPolyEvalBSGSResidues 2 1 17 3 2 (kskResidues rlk17) (bsgsCoeffBlocks 2 1 bfvBsgsWitCoeffs)
      (ctResidues ct17) = ctResidues (bfvPolyEvalBSGS 1 3 2 rlk17 2 1 bfvBsgsWitCoeffs ct17) ∧
    bfvPolyEvalBSGSResidues 2 5 1 3 2 (kskResidues rlk1) (bsgsCoeffBlocks 2 1 bfvBsgsWitCoeffs)
      (ctResidues ct1) = ctResidues (bfvPolyEvalBSGS 5 3 2 rlk1 2 1 bfvBsgsWitCoeffs ct1) :=
  ⟨bfvBabyPowersResidues_eq 3 0 (fun _ h => absurd rfl h) rlk20 ct20,
    bfvPolyEvalBSGSResidues_eq 3 2 1 (fun h _ => absurd rfl h) rlk0 bfvBsgsWitCoeffs ct0,
    bfvPolyEvalBSGSResidues_eq 3 0 2 (fun _ h => by omega) rlk20 bfvBsgsWitCoeffs ct20,
    bfvPolyEvalBSGSResidues_eq 3 1 0 (fun _ h => by omega) rlk20 bfvBsgsWitCoeffs ct20,
    bfvPolyEvalBSGSResidues_eq 3 1 1 (fun _ h => by omega) rlk20 bfvBsgsWitCoeffs ct20,
    bfvPolyEvalBSGSResidues_eq 3 2 1 (fun _ _ => by decide) rlk17 bfvBsgsWitCoeffs ct17,
    bfvPolyEvalBSGSResidues_eq 3 2 1 (fun _ _ => by decide) rlk17 bfvBsgsWitCoeffs ct17,
    bfvPolyEvalBSGSResidues_eq 3 2 1 (fun _ _ => by decide) rlk1 bfvBsgsWitCoeffs ct1⟩

-- Concrete `≠` separations at `q = 0` for `bfvBabyPowersResidues_eq`,
-- `bfvGiantPowersRevResidues_eq`, `bfvTreeEvalResidues_eq`, and `bfvPolyEvalBSGSResidues_eq`.
private example (rlk : KeySwitchKey 1 0 0) :
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    bfvBabyPowersResidues 1 5 0 0 0 1 (kskResidues rlk) (ctResidues ct1) ≠
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul 5 0 0 rlk x y))
        (trivialCt 5 (plainLift (1 : Negacyclic (ZMod 5) 1))) ct1 1).map ctResidues ∧
    bfvGiantPowersRevResidues 1 5 0 0 0 1 (kskResidues rlk) (ctResidues ct1) ≠
      ((polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mul 5 0 0 rlk x y))
        ct1 1).map ctResidues).reverse ∧
    bfvTreeEvalResidues 1 5 0 0 0 (kskResidues rlk) [] [ctResidues ct1] ≠ ctResidues ct1 ∧
    bfvPolyEvalBSGSResidues 1 5 0 0 0 (kskResidues rlk) (bsgsCoeffBlocks 2 0 fun _ => 1)
      (ctResidues ct1) ≠ ctResidues (bfvPolyEvalBSGS 5 0 0 rlk 2 0 (fun _ => 1) ct1) ∧
    bfvPolyEvalBSGSResidues 1 5 0 0 0 (kskResidues rlk) (bsgsCoeffBlocks 2 1 fun _ => 1)
      (ctResidues ct1) ≠ ctResidues (bfvPolyEvalBSGS 5 0 0 rlk 2 1 (fun _ => 1) ct1) := by
  intro ct1
  have h10 : ctResidues ct1 = ([0], [1]) := by simp [ct1, ctResidues, polyResidues]
  have h1 : trivialCt 5 (q := 0) (plainLift (1 : Negacyclic (ZMod 5) 1)) = 0 := by
    ext i <;> simp [trivialCt, delta]
  have hch : polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
      bfvScalarMul 0 (fun _ => 1) ([ct1, 0] : List (Ciphertext 1 0)) 0 2 = ct1 := by
    change materializeCiphertext (materializeCiphertext (0 + bfvScalarMul 1 0) +
      bfvScalarMul 1 ct1) = ct1
    ext i <;> simp [bfvScalarMul, materializeCiphertext_eq, ct1]
  have hr0 : bfvPolyEvalBSGS 5 0 0 rlk 2 0 (fun _ => 1) ct1 = ct1 := by
    rw [bfvPolyEvalBSGS_eq, ctResidues_trivialCt_zero]
    have hb1 : polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul 5 0 0 rlk x y))
        (0 : Ciphertext 1 0) ct1 1 = [ct1, 0] := rfl
    rw [polyEvalBSGSWith, ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_left rfl, h1,
      show 2 - 1 = 1 by rfl, hb1]
    exact hch
  have hr1 : bfvPolyEvalBSGS 5 0 0 rlk 2 1 (fun _ => 1) ct1 = ct1 := by
    rw [bfvPolyEvalBSGS_eq, ctResidues_trivialCt_zero]
    have hb2 : polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul 5 0 0 rlk x y))
        0 ct1 2 = [0, ct1, 0] := by
      change materializeCiphertext (mul 5 0 0 rlk ct1 ct1) :: [ct1, 0] = [0, ct1, 0]
      rw [bfvMul_zero_q0, materializeCiphertext_eq]
    have hch2 (off : ℕ) : polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        bfvScalarMul 0 (fun _ => 1) ([0, ct1, 0] : List (Ciphertext 1 0)) off 2 = ct1 := by
      change materializeCiphertext (materializeCiphertext (0 + bfvScalarMul 1 0) +
        bfvScalarMul 1 ct1) = ct1
      ext i <;> simp [bfvScalarMul, materializeCiphertext_eq, ct1]
    rw [polyEvalBSGSWith, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
      ite_eq_right (by decide : (1 : ℕ) ≠ 0), h1, hb2]
    change materializeCiphertext (polyEvalBSGSWith.chunkOf _ bfvScalarMul 0 (fun _ => 1)
      [0, ct1, 0] (0 * 2) 2 + materializeCiphertext (mul 5 0 0 rlk 0
        (polyEvalBSGSWith.chunkOf _ bfvScalarMul 0 (fun _ => 1) [0, ct1, 0] (1 * 2) 2))) = ct1
    rw [hch2, hch2, bfvMul_zero_q0, materializeCiphertext_eq, materializeCiphertext_eq]
    ext i <;> simp [ct1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bfvBabyPowersResidues, babyPowersWithResidues, polyEvalBSGSWith.babyOf, h10]
  · simp [bfvGiantPowersRevResidues, giantPowersRevWithResidues, polyEvalBSGSWith.gs, h10]
  · simp [bfvTreeEvalResidues, treeEvalWithResidues, h10]
  · rw [hr0, h10]
    simp [bfvPolyEvalBSGSResidues, polyEvalBSGSWithResidues]
  · rw [hr1, h10]
    simp [bfvPolyEvalBSGSResidues, polyEvalBSGSWithResidues]

-- Concrete `≠` separation for `gs ≠ []` on `bfvTreeEvalResidues_eq` (`d = 1, t = 1, q = 2,
-- s = 0, r' = 1, gs = []`, `chunk _ = ⟨0, 1⟩`): native evaluates `([0], [1])`, spec returns
-- `([0], [0])`.
private example (rlk : KeySwitchKey 1 2 0) :
    bfvTreeEvalResidues 1 1 2 0 0 (kskResidues rlk)
      ((List.range 1).map fun u =>
        ctResidues (([] : List (Ciphertext 1 2)).getD (0 - 1 - (0 + u)) 0))
      (List.ofFn fun i : Fin (2 ^ 1) => ctResidues
        (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
          (fun x y => materializeCiphertext (mul 1 0 0 rlk x y))
          (fun _ => (⟨0, 1⟩ : Ciphertext 1 2)) [] 0 (0 + i.val * 2 ^ 0))) ≠
      ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mul 1 0 0 rlk x y))
        (fun _ => (⟨0, 1⟩ : Ciphertext 1 2)) [] 1 0) := by
  have h12 : ctResidues (⟨0, 1⟩ : Ciphertext 1 2) = ([0], [1]) := by
    simp only [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, Negacyclic.coeffs_one, ↓reduceIte]
    exact congrArg (List.singleton 0, List.singleton ·) (by decide : (1 : ZMod 2).val = 1)
  have h02 : ctResidues (0 : Ciphertext 1 2) = ([0], [0]) := by
    simp [ctResidues, polyResidues]
  have hmul1 : mul 1 0 0 rlk (⟨0, 1⟩ : Ciphertext 1 2) ⟨0, 1⟩ = ⟨0, 1⟩ := by
    have htm : tensorMul 1 (⟨0, 1⟩ : Ciphertext 1 2) ⟨0, 1⟩ = ⟨1, 0, 0⟩ := by
      ext i <;> fin_cases i <;> decide +kernel
    ext i <;> simp [mul, htm, relin, keySwitch, keySwitchWith]
  have hmul0 : mul 1 0 0 rlk (0 : Ciphertext 1 2) ⟨0, 1⟩ = 0 := by
    have htm : tensorMul 1 (0 : Ciphertext 1 2) ⟨0, 1⟩ = ⟨0, 0, 0⟩ := by
      ext i <;> fin_cases i <;> decide +kernel
    ext i <;> simp [mul, htm, relin, keySwitch, keySwitchWith]
  have hrhs : polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
      (fun x y => materializeCiphertext (mul 1 0 0 rlk x y))
      (fun _ => (⟨0, 1⟩ : Ciphertext 1 2)) [] 1 0 = 0 := by
    change materializeCiphertext ((⟨0, 1⟩ : Ciphertext 1 2) +
      materializeCiphertext (mul 1 0 0 rlk ⟨0, 1⟩ ⟨0, 1⟩)) = 0
    rw [materializeCiphertext_eq, hmul1, materializeCiphertext_eq]
    ext j
    · simp
    · simp only [Ciphertext.body_add, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_one,
        Fin.val_eq_zero, ↓reduceIte, Ciphertext.body_zero, Negacyclic.coeffs_zero, Pi.zero_apply]
      decide
  have hlhs : bfvTreeEvalResidues 1 1 2 0 0 (kskResidues rlk) [([0], [0])]
      [([0], [1]), ([0], [1])] = ([0], [1]) := by
    rw [bfvTreeEvalResidues, treeEvalWithResidues, ite_eq_right (by decide)]
    dsimp only
    have hp : (padResidues 1 2 [0], padResidues 1 2 [1]) = ([0], [1]) := by decide
    simp only [List.map_cons, List.map_nil, hp, List.foldl_cons, List.foldl_nil, pairAdjacent,
      List.getD_cons_zero]
    rw [← h02, ← h12, bfvMulResidues_eq, ctAddResidues_eq, hmul0,
      show (⟨0, 1⟩ : Ciphertext 1 2) + 0 = ⟨0, 1⟩ by ext j <;> simp, h12]
  rw [hrhs, h02, List.range_one, List.map_singleton, List.getD_nil, h02, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero]
  change bfvTreeEvalResidues 1 1 2 0 0 (kskResidues rlk) [([0], [0])]
    [ctResidues (⟨0, 1⟩ : Ciphertext 1 2), ctResidues (⟨0, 1⟩ : Ciphertext 1 2)] ≠ ([0], [0])
  rw [h12, hlhs]
  decide

end Cslib.Crypto.RLWE.BFV
