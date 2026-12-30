/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGS
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.PolyEvalNative
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Homomorphic BGV BSGS Polynomial Evaluation

Provides full-input native residue-list realizations, exact algebraic agreement theorems, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the homomorphic
baby-step/giant-step (BSGS) polynomial evaluator `BGV.bgvPolyEvalBSGS` in
`CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean` over `Negacyclic (ZMod q) d`,
delegating directly to the shared generic BSGS core in
`CslibFrontier/Crypto/Computational/RLWE/BSGS/PolyEvalNative.lean` together with
`RLWE.mulRelinResidues`, `RLWE.ctScalarMulResidues`, and `RLWE.ctAddResidues` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`:

1. **BSGS phase realizations** (`bgvBabyPowersResidues`, `bgvGiantPowersRevResidues`,
   `bgvTreeEvalResidues`): instantiate the shared generic BSGS operators with
   `RLWE.mulRelinResidues` and unit constant `1`.
2. **End-to-end BSGS evaluator** (`bgvPolyEvalBSGSResidues`): delegates to
   `RLWE.polyEvalBSGSWithResidues` (reusing `RLWE.bsgsCoeffBlocks` and `RLWE.bsgsChunkResidues`
   directly), deriving `k := (blocks.getD 0 []).length` and `r := blocks.length.size - 1` so only
   the ring degree `d` uses unary `encUnary`. Fails closed to
   `(List.replicate d 0, List.replicate d 0)` when `d = 0`, `q = 0`, or `k = 0`; evaluates chunk
   `0` when `r = 0`; and combines the balanced binary giant-step tree bottom-up when `r ≠ 0`.

## Scope

This module covers native residue-list execution, exact agreement with `BGV.bgvPolyEvalBSGS` and its
baby-step, giant-step, and tree-evaluation `polyEvalBSGSWith` phases, and uniform polynomial-time
certificates. Only `d` (plus explicit table lengths `n`, `r` on the standalone phase operators) uses
`encUnary`; `q`, `b`, `ℓ`, `rlk`, `blocks`, and `ct` are binary, using
`encList (encList encIntBin)` directly without introducing a duplicate encoding abbreviation. Noise
bounds, CRT slot batching, RNS arithmetic, NTT optimizations, sampling, and security claims belong
to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvBabyPowersResidues`: native descending baby-step power table realizing
  `polyEvalBSGSWith.babyOf` for BGV (`mulRelin`).
* `Cslib.Crypto.RLWE.BGV.bgvGiantPowersRevResidues`: native ascending giant-step power list
  realizing `(polyEvalBSGSWith.gs ...).reverse` for BGV (`mulRelin`).
* `Cslib.Crypto.RLWE.BGV.bgvTreeEvalResidues`: native bottom-up balanced binary giant-step tree
  evaluator realizing `polyEvalBSGSWith.treeOf` for BGV (`+`, `mulRelin`).
* `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGSResidues`: end-to-end native BSGS evaluator realizing
  `BGV.bgvPolyEvalBSGS`.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvBabyPowersResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvGiantPowersRevResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvTreeEvalResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGSResidues_eq`: exact agreement theorems on canonical
  residue projections under zero-collapse guards.
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvBabyPowersResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvGiantPowersRevResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvTreeEvalResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvPolyEvalBSGSResidues`: unconditional
  `@[fun_prop]` uniform polynomial-time certificates.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM Journal on Computing 2(1), pp. 60–66, 1973.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS Turing.MultiTapeTM

/-! ### 1. Native Residue-List Definitions -/

/-- Native descending table `[ct ^ n, …, ct ^ 1, ⟨0, 1⟩]` of BGV baby-step ciphertext powers
instantiating `RLWE.babyPowersWithResidues` with `mulRelinResidues` and unit constant `1`. -/
@[expose] def bgvBabyPowersResidues (d q b ℓ n : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  babyPowersWithResidues (mulRelinResidues d q b ℓ rlk) 1 d q n ct

/-- Native ascending list `[xk, xk ^ 2, …, xk ^ (2 ^ (r - 1))]` of BGV giant-step ciphertext powers
instantiating `RLWE.giantPowersRevWithResidues` with `mulRelinResidues`. -/
@[expose] def bgvGiantPowersRevResidues (d q b ℓ r : ℕ) (rlk : List (List ℕ × List ℕ))
    (xk : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  giantPowersRevWithResidues (mulRelinResidues d q b ℓ rlk) d q r xk

/-- Native bottom-up balanced binary BGV giant-step tree evaluator instantiating
`RLWE.treeEvalWithResidues` with `mulRelinResidues`. -/
@[expose] def bgvTreeEvalResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (gsRev leaves : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  treeEvalWithResidues (mulRelinResidues d q b ℓ rlk) d q gsRev leaves

/-- End-to-end native BGV BSGS polynomial evaluator instantiating `RLWE.polyEvalBSGSWithResidues`
with `mulRelinResidues` and unit constant `1`. -/
@[expose] def bgvPolyEvalBSGSResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (blocks : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  polyEvalBSGSWithResidues (mulRelinResidues d q b ℓ rlk) 1 d q blocks ct

/-! ### 2. Exact Semantic Equivalences -/

private theorem ctResidues_one {d q : ℕ} (hd : d ≠ 0) :
    ctResidues (⟨0, 1⟩ : Ciphertext d q) =
      (List.replicate d 0, (1 % q) :: List.replicate (d - 1) 0) := by
  refine Prod.ext polyResidues_zero ?_
  cases d with
  | zero => exact absurd rfl hd
  | succ d =>
    refine List.ext_getElem (by simp [ctResidues, polyResidues]) fun i _ _ => ?_
    cases i with
    | zero =>
      simp only [ctResidues, polyResidues, List.getElem_ofFn, List.getElem_cons_zero,
        Negacyclic.coeffs_one, ↓reduceIte, ZMod.val_one_eq_one_mod]
    | succ i => simp [ctResidues, polyResidues, Negacyclic.coeffs_one, List.getElem_cons_succ]

private theorem bgvScalarMul_eq_smul {d q : ℕ} :
    (bgvScalarMul : ℤ → Ciphertext d q → Ciphertext d q) =
      fun (c : ℤ) ct => (c : ZMod q) • ct := by
  funext c ct
  exact materializeCiphertext_eq _

/-- `bgvBabyPowersResidues` agrees with `(polyEvalBSGSWith.babyOf ...).map ctResidues` on
canonical residue projections for all `d, q, b, ℓ, n : ℕ` with `d ≠ 0 → 0 < q`. -/
theorem bgvBabyPowersResidues_eq {d q ℓ : ℕ} (b n : ℕ) (hq : d ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    bgvBabyPowersResidues d q b ℓ n (kskResidues rlk) (ctResidues ct) =
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
        ⟨0, 1⟩ ct n).map ctResidues :=
  babyPowersWithResidues_eq hq (mulRelin b ℓ rlk)
    (mulRelinResidues d q b ℓ (kskResidues rlk)) (fun _ hqpos x y => by
      have : NeZero q := ⟨hqpos.ne'⟩
      exact mulRelinResidues_eq b rlk x y)
    ⟨0, 1⟩ 1 ctResidues_one ct n

/-- `bgvGiantPowersRevResidues` agrees with `((polyEvalBSGSWith.gs ...).map ctResidues).reverse` on
canonical residue projections for all `d, q, b, ℓ, r : ℕ` with `d ≠ 0 → r ≠ 0 → 0 < q`. -/
theorem bgvGiantPowersRevResidues_eq {d q ℓ : ℕ} (b r : ℕ) (hq : d ≠ 0 → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (xk : Ciphertext d q) :
    bgvGiantPowersRevResidues d q b ℓ r (kskResidues rlk) (ctResidues xk) =
      ((polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
        xk r).map ctResidues).reverse :=
  giantPowersRevWithResidues_eq r hq (mulRelin b ℓ rlk)
    (mulRelinResidues d q b ℓ (kskResidues rlk)) (fun _ hqpos x y => by
      have : NeZero q := ⟨hqpos.ne'⟩
      exact mulRelinResidues_eq b rlk x y) xk

/-- `bgvTreeEvalResidues` agrees with `ctResidues (polyEvalBSGSWith.treeOf ...)` on canonical
residue projections for all `d, q, b, ℓ, s, r' : ℕ` with `d ≠ 0 → 0 < q` and
`d ≠ 0 → r' ≠ 0 → gs ≠ []`. -/
theorem bgvTreeEvalResidues_eq {d q ℓ : ℕ} (b : ℕ) (hq : d ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (chunk : ℕ → Ciphertext d q)
    (gs : List (Ciphertext d q)) (s r' offset : ℕ) (hgs : d ≠ 0 → r' ≠ 0 → gs ≠ []) :
    bgvTreeEvalResidues d q b ℓ (kskResidues rlk)
      ((List.range r').map fun u => ctResidues (gs.getD (gs.length - 1 - (s + u)) 0))
      (List.ofFn fun i : Fin (2 ^ r') => ctResidues
        (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
          (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
          chunk gs s (offset + i.val * 2 ^ s))) =
      ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
        chunk gs (s + r') offset) :=
  treeEvalWithResidues_eq hq (mulRelin b ℓ rlk)
    (mulRelinResidues d q b ℓ (kskResidues rlk)) (fun _ hqpos x y => by
      have : NeZero q := ⟨hqpos.ne'⟩
      exact mulRelinResidues_eq b rlk x y) chunk gs s r' offset hgs

/-- `bgvPolyEvalBSGSResidues` agrees with `ctResidues (BGV.bgvPolyEvalBSGS b ℓ rlk k r cs ct)`
for all `d, q, b, ℓ, k, r : ℕ` with `d ≠ 0 → k ≠ 0 → 0 < q`. -/
theorem bgvPolyEvalBSGSResidues_eq {d q ℓ : ℕ} (b k r : ℕ) (hq : d ≠ 0 → k ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (cs : ℕ → ℤ) (ct : Ciphertext d q) :
    bgvPolyEvalBSGSResidues d q b ℓ (kskResidues rlk) (bsgsCoeffBlocks k r cs) (ctResidues ct) =
      ctResidues (bgvPolyEvalBSGS b ℓ rlk k r cs ct) := by
  rw [bgvPolyEvalBSGS_eq, bgvScalarMul_eq_smul]
  exact polyEvalBSGSWithResidues_eq k r hq (mulRelin b ℓ rlk)
    (mulRelinResidues d q b ℓ (kskResidues rlk)) (fun _ hqpos x y => by
      have : NeZero q := ⟨hqpos.ne'⟩
      exact mulRelinResidues_eq b rlk x y)
    ⟨0, 1⟩ 1 ctResidues_one cs ct

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bgvBabyPowersResidues` is computable in uniform polynomial time with unary `d`, `n` and
binary `q`, `b`, `ℓ`, `rlk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bgvBabyPowersResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ n : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvBabyPowersResidues (d x) (q x) (b x) (ℓ x) (n x) (rlk x) (ct x))
      enc (encList encCtResidues) :=
  computableInPolyTime_babyPowersWithResidues hd hq hn (ComputableInPolyTime.const 1) hct
    (fun hf h1 h2 => computableInPolyTime_mulRelinResidues (hd.comp hf) (hq.comp hf) (hb.comp hf)
      (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq) (rlk x) _)

/-- `bgvGiantPowersRevResidues` is computable in uniform polynomial time with unary `d`, `r` and
binary `q`, `b`, `ℓ`, `rlk`, and `xk`. -/
@[fun_prop]
theorem computableInPolyTime_bgvGiantPowersRevResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {xk : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hxk : ComputableInPolyTime xk enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvGiantPowersRevResidues (d x) (q x) (b x) (ℓ x) (r x) (rlk x) (xk x))
      enc (encList encCtResidues) :=
  computableInPolyTime_giantPowersRevWithResidues hd hq hr hxk
    (fun hf h1 h2 => computableInPolyTime_mulRelinResidues (hd.comp hf) (hq.comp hf) (hb.comp hf)
      (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq) (rlk x) _)

/-- `bgvTreeEvalResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, `rlk`, `gsRev`, and `leaves`. -/
@[fun_prop]
theorem computableInPolyTime_bgvTreeEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {gsRev leaves : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hgs : ComputableInPolyTime gsRev enc (encList encCtResidues))
    (hleaves : ComputableInPolyTime leaves enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bgvTreeEvalResidues (d x) (q x) (b x) (ℓ x) (rlk x) (gsRev x) (leaves x))
      enc encCtResidues :=
  computableInPolyTime_treeEvalWithResidues hd hq hgs hleaves
    (fun hf h1 h2 => computableInPolyTime_mulRelinResidues (hd.comp hf) (hq.comp hf) (hb.comp hf)
      (hℓ.comp hf) (hrlk.comp hf) h1 h2)

/-- `bgvPolyEvalBSGSResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, `rlk`, `blocks`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bgvPolyEvalBSGSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hblocks : ComputableInPolyTime blocks enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvPolyEvalBSGSResidues (d x) (q x) (b x) (ℓ x) (rlk x) (blocks x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_polyEvalBSGSWithResidues hd hq (ComputableInPolyTime.const 1) hblocks hct
    (fun hf h1 h2 => computableInPolyTime_mulRelinResidues (hd.comp hf) (hq.comp hf) (hb.comp hf)
      (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq) (rlk x) _)

/-! ### 4. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def bsgsWitCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => -2
  | 2 => 3
  | 3 => -1
  | 4 => 2
  | 5 => -1
  | _ => 0

private def bsgsWitRLK : KeySwitchKey 2 17 2 :=
  ⟨fun j =>
    match j.val with
    | 0 => ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![5, 3]⟩
    | _ => ⟨Negacyclic.ofCoeffs ![4, 7], Negacyclic.ofCoeffs ![1, 6]⟩⟩

private def bsgsWitCt : Ciphertext 2 17 :=
  ⟨Negacyclic.ofCoeffs ![3, 5], Negacyclic.ofCoeffs ![2, 11]⟩

-- Active degree-5 witness (`k = 2, r = 3, d = 2, q = 17, b = 3, ℓ = 2`, signed coefficients
-- including negative values, nonzero `rlk` and `ct`), pinning exact computed residue outputs for
-- both `bgvBabyPowersResidues` and `bgvPolyEvalBSGSResidues` via `decide +kernel`, plus nonzero
-- linear evaluation at `r = 0, k = 2` (`[[3, -2]]`).
private example :
    let rlkR := kskResidues bsgsWitRLK
    let ctR := ctResidues bsgsWitCt
    let blocks := bsgsCoeffBlocks 2 3 bsgsWitCoeffs
    bgvBabyPowersResidues 2 17 3 2 2 rlkR ctR =
      [([11, 16], [3, 5]), ([3, 5], [2, 11]), ([0, 0], [1, 0])] ∧
    bgvPolyEvalBSGSResidues 2 17 3 2 rlkR blocks ctR = ([3, 7], [13, 14]) ∧
    ([3, 7], [13, 14]) ≠ ([0, 0], [0, 0]) ∧
    ([3, 7], [13, 14]) ≠ ctR ∧
    bgvPolyEvalBSGSResidues 2 17 3 2 rlkR blocks ctR =
      ctResidues (bgvPolyEvalBSGS 3 2 bsgsWitRLK 2 3 bsgsWitCoeffs bsgsWitCt) ∧
    bgvPolyEvalBSGSResidues 2 17 3 2 rlkR [[3, -2]] ctR = ([11, 7], [16, 12]) := by
  have hrlkR : kskResidues bsgsWitRLK = [([2, 1], [5, 3]), ([4, 7], [1, 6])] := by decide +kernel
  have hctR : ctResidues bsgsWitCt = ([3, 5], [2, 11]) := by decide +kernel
  have hblocks : bsgsCoeffBlocks 2 3 bsgsWitCoeffs =
      [[1, -2], [3, -1], [2, -1], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]] := by decide +kernel
  have hbaby : bgvBabyPowersResidues 2 17 3 2 2 [([2, 1], [5, 3]), ([4, 7], [1, 6])]
      ([3, 5], [2, 11]) = [([11, 16], [3, 5]), ([3, 5], [2, 11]), ([0, 0], [1, 0])] := by
    decide +kernel
  have heval : bgvPolyEvalBSGSResidues 2 17 3 2 [([2, 1], [5, 3]), ([4, 7], [1, 6])]
      [[1, -2], [3, -1], [2, -1], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]]
      ([3, 5], [2, 11]) = ([3, 7], [13, 14]) := by decide +kernel
  have hlin : bgvPolyEvalBSGSResidues 2 17 3 2 [([2, 1], [5, 3]), ([4, 7], [1, 6])]
      [[3, -2]] ([3, 5], [2, 11]) = ([11, 7], [16, 12]) := by decide +kernel
  refine ⟨by rw [hrlkR, hctR, hbaby], by rw [hrlkR, hctR, hblocks, heval], by decide, ?_,
    bgvPolyEvalBSGSResidues_eq 3 2 3 (fun _ _ => by decide) bsgsWitRLK bsgsWitCoeffs bsgsWitCt,
    by rw [hrlkR, hctR, hlin]⟩
  rw [hctR]
  decide

-- Boundary witnesses: `(d = 0, q = 0)`, `(k = 0, q = 0)`, and `q = 1`.
private example (rlk0 : KeySwitchKey 0 0 2) (ct0 : Ciphertext 0 0)
    (rlkK0 : KeySwitchKey 2 0 2) (ctK0 : Ciphertext 2 0)
    (rlk1 : KeySwitchKey 2 1 2) (ct1 : Ciphertext 2 1) :
    bgvBabyPowersResidues 0 0 3 2 2 (kskResidues rlk0) (ctResidues ct0) =
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mulRelin 3 2 rlk0 x y))
        ⟨0, 1⟩ ct0 2).map ctResidues ∧
    bgvPolyEvalBSGSResidues 0 0 3 2 (kskResidues rlk0) (bsgsCoeffBlocks 2 1 bsgsWitCoeffs)
      (ctResidues ct0) = ctResidues (bgvPolyEvalBSGS 3 2 rlk0 2 1 bsgsWitCoeffs ct0) ∧
    bgvPolyEvalBSGSResidues 2 0 3 2 (kskResidues rlkK0) (bsgsCoeffBlocks 0 2 bsgsWitCoeffs)
      (ctResidues ctK0) = ctResidues (bgvPolyEvalBSGS 3 2 rlkK0 0 2 bsgsWitCoeffs ctK0) ∧
    bgvPolyEvalBSGSResidues 2 0 3 2 (kskResidues rlkK0) [] (ctResidues ctK0) =
      ([0, 0], [0, 0]) ∧
    bgvBabyPowersResidues 2 1 3 2 2 (kskResidues rlk1) (ctResidues ct1) =
      [([0, 0], [0, 0]), ([0, 0], [0, 0]), ([0, 0], [0, 0])] ∧
    bgvPolyEvalBSGSResidues 2 1 3 2 (kskResidues rlk1) (bsgsCoeffBlocks 2 1 bsgsWitCoeffs)
      (ctResidues ct1) = ([0, 0], [0, 0]) ∧
    bgvPolyEvalBSGSResidues 2 1 3 2 (kskResidues rlk1) (bsgsCoeffBlocks 2 1 bsgsWitCoeffs)
      (ctResidues ct1) = ctResidues (bgvPolyEvalBSGS 3 2 rlk1 2 1 bsgsWitCoeffs ct1) := by
  have hz1 (x : ZMod 1) : x.val = 0 := by
    rw [Subsingleton.elim x 0]
    rfl
  have hrlk1 : kskResidues rlk1 = [([0, 0], [0, 0]), ([0, 0], [0, 0])] := by
    simp [kskResidues, ctResidues, polyResidues, hz1]
  have hct1 : ctResidues ct1 = ([0, 0], [0, 0]) := by
    simp [ctResidues, polyResidues, hz1]
  have hb1 : bsgsCoeffBlocks 2 1 bsgsWitCoeffs = [[1, -2], [3, -1]] := by decide +kernel
  refine ⟨bgvBabyPowersResidues_eq 3 2 (fun h => absurd rfl h) rlk0 ct0,
    bgvPolyEvalBSGSResidues_eq 3 2 1 (fun h _ => absurd rfl h) rlk0 bsgsWitCoeffs ct0,
    bgvPolyEvalBSGSResidues_eq 3 0 2 (fun _ h => absurd rfl h) rlkK0 bsgsWitCoeffs ctK0,
    by simp [bgvPolyEvalBSGSResidues, polyEvalBSGSWithResidues], ?_, ?_,
    bgvPolyEvalBSGSResidues_eq 3 2 1 (fun _ _ => by decide) rlk1 bsgsWitCoeffs ct1⟩
  · rw [hrlk1, hct1]
    decide +kernel
  · rw [hrlk1, hct1, hb1]
    decide +kernel

-- Concrete `≠` guard separations at `q = 0` for `bgvBabyPowersResidues_eq`, `bsgsChunkResidues_eq`,
-- `bgvGiantPowersRevResidues_eq`, `bgvTreeEvalResidues_eq`, and `bgvPolyEvalBSGSResidues_eq`.
private example (rlk : KeySwitchKey 1 0 0) (ct : Ciphertext 1 0) :
    bgvBabyPowersResidues 1 0 0 0 0 (kskResidues rlk) (ctResidues ct) ≠
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mulRelin 0 0 rlk x y))
        ⟨0, 1⟩ ct 0).map ctResidues ∧
    bsgsChunkResidues 1 0 1 [1] [ctResidues (⟨0, 1⟩ : Ciphertext 1 0)] ≠
      ctResidues (polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        bgvScalarMul 0 (fun _ => 1) ([⟨0, 1⟩] : List (Ciphertext 1 0)) 0 1) ∧
    bgvGiantPowersRevResidues 1 0 0 0 1 (kskResidues rlk) (ctResidues (⟨0, 1⟩ : Ciphertext 1 0)) ≠
      ((polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mulRelin 0 0 rlk x y))
        (⟨0, 1⟩ : Ciphertext 1 0) 1).map ctResidues).reverse ∧
    bgvTreeEvalResidues 1 0 0 0 (kskResidues rlk) [] [ctResidues (⟨0, 1⟩ : Ciphertext 1 0)] ≠
      ctResidues (⟨0, 1⟩ : Ciphertext 1 0) ∧
    bgvPolyEvalBSGSResidues 1 0 0 0 (kskResidues rlk) (bsgsCoeffBlocks 1 0 fun _ => 1)
      (ctResidues ct) ≠ ctResidues (bgvPolyEvalBSGS 0 0 rlk 1 0 (fun _ => 1) ct) ∧
    bgvPolyEvalBSGSResidues 1 0 0 0 (kskResidues rlk) (bsgsCoeffBlocks 2 1 fun _ => 1)
      (ctResidues (0 : Ciphertext 1 0)) ≠
      ctResidues (bgvPolyEvalBSGS 0 0 rlk 2 1 (fun _ => 1) (0 : Ciphertext 1 0)) := by
  have h10 : ctResidues (⟨0, 1⟩ : Ciphertext 1 0) = ([0], [1]) := by
    simp [ctResidues, polyResidues]
  have hr0_rhs : bgvPolyEvalBSGS 0 0 rlk 1 0 (fun _ => 1) ct = ⟨0, 1⟩ := by
    rw [bgvPolyEvalBSGS_eq]
    ext <;> simp [polyEvalBSGSWith, polyEvalBSGSWith.babyOf, polyEvalBSGSWith.chunkOf,
      bgvScalarMul, materializeCiphertext_eq]
  have hr1_rhs : bgvPolyEvalBSGS 0 0 rlk 2 1 (fun _ => 1) (0 : Ciphertext 1 0) = ⟨0, 1⟩ := by
    rw [bgvPolyEvalBSGS_eq]
    have hmul0 : ∀ x : Ciphertext 1 0, mulRelin 0 0 rlk 0 x = 0 := fun x => by
      ext <;> simp [mulRelin, relin, tensorMul, keySwitch, keySwitchWith]
    have hb2 : polyEvalBSGSWith.babyOf (fun x y => mulRelin 0 0 rlk x y)
        ⟨0, 1⟩ (0 : Ciphertext 1 0) 2 = [0, 0, ⟨0, 1⟩] := by
      have : polyEvalBSGSWith.babyOf (fun x y => mulRelin 0 0 rlk x y)
          ⟨0, 1⟩ (0 : Ciphertext 1 0) 2 = mulRelin 0 0 rlk 0 0 :: [0, ⟨0, 1⟩] := rfl
      rw [this, hmul0]
    have hgs1 : polyEvalBSGSWith.gs (fun x y => mulRelin 0 0 rlk x y)
        (0 : Ciphertext 1 0) 1 = [0] := rfl
    have hch : ∀ off, polyEvalBSGSWith.chunkOf (· + ·)
        bgvScalarMul 0 (fun _ => 1) ([0, 0, ⟨0, 1⟩] : List (Ciphertext 1 0)) off 2 = ⟨0, 1⟩ := by
      intro off
      change (0 + bgvScalarMul 1 ⟨0, 1⟩) + bgvScalarMul 1 0 = ⟨0, 1⟩
      ext <;> simp [bgvScalarMul, materializeCiphertext_eq]
    simp only [polyEvalBSGSWith, materializeCiphertext_eq]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), hb2, List.getD_cons_zero, hgs1]
    simp only [polyEvalBSGSWith.treeOf, hch, List.length_singleton, Nat.sub_self]
    change (⟨0, 1⟩ : Ciphertext 1 0) + mulRelin 0 0 rlk 0 ⟨0, 1⟩ = ⟨0, 1⟩
    rw [hmul0]
    ext <;> simp
  have hch1 : polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
      bgvScalarMul 0 (fun _ => 1) ([⟨0, 1⟩] : List (Ciphertext 1 0)) 0 1 = ⟨0, 1⟩ := by
    change materializeCiphertext (0 + bgvScalarMul 1 ⟨0, 1⟩) = ⟨0, 1⟩
    ext <;> simp [bgvScalarMul, materializeCiphertext_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bgvBabyPowersResidues, babyPowersWithResidues, polyEvalBSGSWith.babyOf, h10]
  · rw [hch1, h10]
    simp [bsgsChunkResidues]
  · simp [bgvGiantPowersRevResidues, giantPowersRevWithResidues, polyEvalBSGSWith.gs, h10]
  · rw [h10]
    simp [bgvTreeEvalResidues, treeEvalWithResidues]
  · rw [hr0_rhs, h10]
    simp [bgvPolyEvalBSGSResidues, polyEvalBSGSWithResidues]
  · rw [hr1_rhs, h10]
    simp [bgvPolyEvalBSGSResidues, polyEvalBSGSWithResidues]

-- Concrete `≠` separation for `gs ≠ []` on `bgvTreeEvalResidues_eq` (`d = 1, q = 2, s = 0,
-- r' = 1, gs = []`, `chunk _ = ⟨0, 1⟩`): native evaluates `([0], [1])`, spec returns `([0], [0])`.
private example (rlk : KeySwitchKey 1 2 0) :
    bgvTreeEvalResidues 1 2 0 0 (kskResidues rlk)
      ((List.range 1).map fun u =>
        ctResidues (([] : List (Ciphertext 1 2)).getD (0 - 1 - (0 + u)) 0))
      (List.ofFn fun i : Fin (2 ^ 1) => ctResidues
        (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
          (fun x y => materializeCiphertext (mulRelin 0 0 rlk x y))
          (fun _ => (⟨0, 1⟩ : Ciphertext 1 2)) [] 0 (0 + i.val * 2 ^ 0))) ≠
      ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mulRelin 0 0 rlk x y))
        (fun _ => (⟨0, 1⟩ : Ciphertext 1 2)) [] 1 0) := by
  have h12 : ctResidues (⟨0, 1⟩ : Ciphertext 1 2) = ([0], [1]) := by
    simp only [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, Negacyclic.coeffs_one, ↓reduceIte]
    exact congrArg (List.singleton 0, List.singleton ·) (by decide : (1 : ZMod 2).val = 1)
  have h02 : ctResidues (0 : Ciphertext 1 2) = ([0], [0]) := by
    simp [ctResidues, polyResidues]
  have hrhs : polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
      (fun x y => materializeCiphertext (mulRelin 0 0 rlk x y))
      (fun _ => (⟨0, 1⟩ : Ciphertext 1 2)) [] 1 0 = 0 := by
    change materializeCiphertext ((⟨0, 1⟩ : Ciphertext 1 2) +
      materializeCiphertext (mulRelin 0 0 rlk ⟨0, 1⟩ ⟨0, 1⟩)) = 0
    have hmul : mulRelin 0 0 rlk (⟨0, 1⟩ : Ciphertext 1 2) ⟨0, 1⟩ = ⟨0, 1⟩ := by
      ext j <;> simp [mulRelin, relin, tensorMul, keySwitch, keySwitchWith]
    rw [materializeCiphertext_eq, hmul, materializeCiphertext_eq]
    ext j
    · simp
    · simp only [Ciphertext.body_add, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_one,
        Fin.val_eq_zero, ↓reduceIte, Ciphertext.body_zero, Negacyclic.coeffs_zero, Pi.zero_apply]
      decide
  have hlhs : bgvTreeEvalResidues 1 2 0 0 (kskResidues rlk) [([0], [0])]
      [([0], [1]), ([0], [1])] = ([0], [1]) := by
    rw [bgvTreeEvalResidues, treeEvalWithResidues, ite_eq_right (by decide)]
    dsimp only
    have hp : (padResidues 1 2 [0], padResidues 1 2 [1]) = ([0], [1]) := by decide
    simp only [List.map_cons, List.map_nil, hp, List.foldl_cons, List.foldl_nil, pairAdjacent,
      List.getD_cons_zero]
    rw [← h02, ← h12, mulRelinResidues_eq, ctAddResidues_eq,
      show mulRelin 0 0 rlk 0 ⟨0, 1⟩ = 0 by
        ext j <;> simp [mulRelin, relin, tensorMul, keySwitch, keySwitchWith],
      show (⟨0, 1⟩ : Ciphertext 1 2) + 0 = ⟨0, 1⟩ by ext j <;> simp, h12]
  rw [hrhs, h02, List.range_one, List.map_singleton, List.getD_nil, h02, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero]
  change bgvTreeEvalResidues 1 2 0 0 (kskResidues rlk) [([0], [0])]
    [ctResidues (⟨0, 1⟩ : Ciphertext 1 2), ctResidues (⟨0, 1⟩ : Ciphertext 1 2)] ≠ ([0], [0])
  rw [h12, hlhs]
  decide

end Cslib.Crypto.RLWE.BGV
