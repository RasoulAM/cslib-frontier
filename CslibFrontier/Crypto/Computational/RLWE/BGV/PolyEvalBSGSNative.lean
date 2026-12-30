/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGS
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Native Residue Arithmetic for Homomorphic BGV BSGS Polynomial Evaluation

Provides full-input native residue-list realizations, exact algebraic agreement theorems, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the homomorphic
baby-step/giant-step (BSGS) polynomial evaluator `BGV.bgvPolyEvalBSGS` in
`CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean` over `Negacyclic (ZMod q) d`,
reusing `BGV.bgvScalarMulResidues` from `CslibFrontier/Crypto/Computational/RLWE/BGV/Native.lean`
and `RLWE.ctAddResidues`, `RLWE.mulRelinResidues`, `RLWE.encCtResidues`, and
`RLWE.encKeySwitchKeyResidues` from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`:

1. **BSGS phase realizations** (`bgvBabyPowersResidues`, `bgvChunkResidues`,
   `bgvGiantPowersRevResidues`, `bgvTreeEvalResidues`): node-for-node native residue-list
   realizations of `polyEvalBSGSWith.{babyOf, chunkOf, gs, treeOf}` for BGV (`mulRelin`,
   `bgvScalarMul`, `+`, `0`, `⟨0, 1⟩`), padding ciphertext inputs at entry via `padResidues`
   so every certificate holds unconditionally for arbitrary inputs.
2. **Coefficient blocks (`bsgsCoeffBlocks`) and end-to-end BSGS evaluator
   (`bgvPolyEvalBSGSResidues`)**: stores the `k * 2 ^ r` integer coefficients as `2 ^ r` blocks of
   length `k`, deriving `k := (blocks.getD 0 []).length` and `r := blocks.length.size - 1` so
   `2 ^ r ≤ blocks.length` (when `blocks ≠ []`) and only the ring degree `d` uses unary
   `encUnary`. Fails closed to `(List.replicate d 0, List.replicate d 0)` when `d = 0`, `q = 0`, or
   `k = 0`; evaluates chunk `0` when `r = 0`; and combines the balanced binary giant-step tree
   bottom-up when `r ≠ 0`.

## Scope

This module covers native residue-list execution, exact agreement with `BGV.bgvPolyEvalBSGS` and its
four `polyEvalBSGSWith` phases, and uniform polynomial-time certificates. Only `d` (plus explicit
table lengths `n`, `r` on the standalone phase operators) uses `encUnary`; `q`, `k`, `b`, `ℓ`,
`rlk`, `blocks`, `row`, and `ct` are binary, using `encList (encList encIntBin)` directly
without introducing a duplicate encoding abbreviation. Noise bounds, CRT slot batching, RNS
arithmetic, NTT optimizations, sampling, and security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bsgsCoeffBlocks`: canonical `2 ^ r × k` integer block table of
  `cs : ℕ → ℤ`.
* `Cslib.Crypto.RLWE.BGV.bgvBabyPowersResidues`: native descending baby-step power table realizing
  `polyEvalBSGSWith.babyOf`.
* `Cslib.Crypto.RLWE.BGV.bgvChunkResidues`: native linear baby-step chunk evaluator realizing
  `polyEvalBSGSWith.chunkOf`.
* `Cslib.Crypto.RLWE.BGV.bgvGiantPowersRevResidues`: native ascending giant-step power list
  realizing `(polyEvalBSGSWith.gs ...).reverse`.
* `Cslib.Crypto.RLWE.BGV.bgvTreeEvalResidues`: native bottom-up balanced binary giant-step tree
  evaluator realizing `polyEvalBSGSWith.treeOf`.
* `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGSResidues`: end-to-end native BSGS evaluator realizing
  `BGV.bgvPolyEvalBSGS`.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvBabyPowersResidues_eq`, `Cslib.Crypto.RLWE.BGV.bgvChunkResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvGiantPowersRevResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvTreeEvalResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPolyEvalBSGSResidues_eq`: exact agreement theorems on canonical
  residue projections under zero-collapse guards.
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvBabyPowersResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvChunkResidues`,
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

/-- Canonical `2 ^ r × k` integer coefficient block table of `cs : ℕ → ℤ`, placing
`cs (off * k + j)` at row `off < 2 ^ r`, column `j < k`. -/
@[expose] def bsgsCoeffBlocks (k r : ℕ) (cs : ℕ → ℤ) : List (List ℤ) :=
  List.ofFn fun off : Fin (2 ^ r) => List.ofFn fun j : Fin k => cs (off.val * k + j.val)

/-- Native descending table `[ct ^ n, …, ct ^ 1, ⟨0, 1⟩]` of baby-step ciphertext powers realizing
`polyEvalBSGSWith.babyOf` for BGV (`mulRelin`). Pads `ct` at step `0` so intermediate entries stay
bounded for arbitrary inputs, and fails closed to
`List.replicate (n + 1) (List.replicate d 0, List.replicate d 0)` when `d = 0` or `q = 0`. -/
@[expose] def bgvBabyPowersResidues (d q b ℓ n : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let zero := List.replicate d 0
  if d = 0 || q = 0 then List.replicate (n + 1) (zero, zero)
  else
    let one' : List ℕ × List ℕ := (zero, (1 % q) :: List.replicate (d - 1) 0)
    (List.range n).foldl (fun (ih : List (List ℕ × List ℕ)) i =>
      match i with
      | 0 => (padResidues d q ct.1, padResidues d q ct.2) :: ih
      | i' + 1 =>
        let m := (i' + 2) / 2
        let m' := (i' + 2) - m
        mulRelinResidues d q b ℓ rlk
          (ih.getD (i' + 1 - m) one') (ih.getD (i' + 1 - m') one') :: ih) [one']

/-- Native baby-step linear chunk evaluator realizing `polyEvalBSGSWith.chunkOf` for BGV
(`bgvScalarMul`, `+`, `0`). Caps the loop at `min k row.length`, skips zero coefficients, pads
read baby-step entries via `padResidues`, and fails closed to
`(List.replicate d 0, List.replicate d 0)` when `d = 0` or `q = 0`. -/
@[expose] def bgvChunkResidues (d q k : ℕ) (row : List ℤ)
    (baby : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 then zero
  else
    (List.range (min k row.length)).foldl (fun rest j =>
      let c := row.getD j 0
      if c = 0 then rest
      else
        let e := baby.getD (baby.length - 1 - j) zero
        ctAddResidues q rest (bgvScalarMulResidues q c (padResidues d q e.1, padResidues d q e.2)))
      zero

/-- Native ascending list `[xk, xk ^ 2, …, xk ^ (2 ^ (r - 1))]` of giant-step ciphertext powers
realizing `(polyEvalBSGSWith.gs ...).reverse` for BGV (`mulRelin`). Pads `xk` at step `0`, and
fails closed to `List.replicate r (List.replicate d 0, List.replicate d 0)` when `d = 0` or
`q = 0`. -/
@[expose] def bgvGiantPowersRevResidues (d q b ℓ r : ℕ) (rlk : List (List ℕ × List ℕ))
    (xk : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 then List.replicate r zero
  else
    let xk' := (padResidues d q xk.1, padResidues d q xk.2)
    ((List.range r).foldl (fun (ih : List (List ℕ × List ℕ)) i =>
      match i with
      | 0 => [xk']
      | _ + 1 =>
        let p := ih.headD xk'
        mulRelinResidues d q b ℓ rlk p p :: ih) []).reverse

/-- Native bottom-up balanced binary giant-step tree evaluator realizing `polyEvalBSGSWith.treeOf`
for BGV (`+`, `mulRelin`). Pads `leaves` at entry, merges adjacent pairs across `gsRev` via
`pairAdjacent`, and fails closed to `(List.replicate d 0, List.replicate d 0)` when `d = 0` or
`q = 0`. -/
@[expose] def bgvTreeEvalResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (gsRev leaves : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 then zero
  else
    let init := leaves.map fun c => (padResidues d q c.1, padResidues d q c.2)
    (gsRev.foldl (fun (cur : List (List ℕ × List ℕ)) g =>
      pairAdjacent (fun lo hi => ctAddResidues q lo (mulRelinResidues d q b ℓ rlk g hi)) cur)
      init).getD 0 zero

/-- Native residue-list BGV BSGS polynomial evaluator realizing `BGV.bgvPolyEvalBSGS` on a table
`blocks` of `2 ^ r` coefficient blocks of length `k`, deriving `k := (blocks.getD 0 []).length` and
`r := blocks.length.size - 1`. Fails closed to `(List.replicate d 0, List.replicate d 0)` when
`d = 0`, `q = 0`, or `k = 0`; evaluates chunk `0` when `r = 0`; and evaluates the balanced binary
giant-step tree bottom-up when `r ≠ 0`. -/
@[expose] def bgvPolyEvalBSGSResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (blocks : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  let k := (blocks.getD 0 []).length
  let r := blocks.length.size - 1
  if d = 0 || q = 0 || k = 0 then zero
  else if r = 0 then
    bgvChunkResidues d q k (blocks.getD 0 []) (bgvBabyPowersResidues d q b ℓ (k - 1) rlk ct)
  else
    let baby := bgvBabyPowersResidues d q b ℓ k rlk ct
    let gsRev := bgvGiantPowersRevResidues d q b ℓ r rlk (baby.getD 0 zero)
    let leaves := (blocks.take (2 ^ r)).map fun row => bgvChunkResidues d q k row baby
    bgvTreeEvalResidues d q b ℓ rlk gsRev leaves

/-! ### 2. Exact Semantic Equivalences -/

private theorem padCt_ctResidues {d q : ℕ} (ct : Ciphertext d q) :
    (padResidues d q (ctResidues ct).1, padResidues d q (ctResidues ct).2) = ctResidues ct :=
  Prod.ext (padResidues_polyResidues ct.mask.coeffs) (padResidues_polyResidues ct.body.coeffs)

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
        Negacyclic.coeffs_one]
      cases q with
      | zero => simp
      | succ q => simpa [ZMod.val_natCast] using (ZMod.val_natCast (n := q + 1) 1)
    | succ i => simp [ctResidues, polyResidues, Negacyclic.coeffs_one, List.getElem_cons_succ]

private theorem bgvBabyOf_len {d q ℓ : ℕ} (b : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) (n : ℕ) :
    (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
      ⟨0, 1⟩ ct n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ _ => simpa [polyEvalBSGSWith.babyOf] using ih

private theorem bgvGS_len {d q ℓ : ℕ} (b : ℕ) (rlk : KeySwitchKey d q ℓ)
    (xk : Ciphertext d q) (r : ℕ) :
    (polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
      xk r).length = r := by
  induction r with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ _ => simpa [polyEvalBSGSWith.gs] using ih

/-- `bgvBabyPowersResidues` agrees with `(polyEvalBSGSWith.babyOf ...).map ctResidues` on
canonical residue projections for all `d, q, b, ℓ, n : ℕ` with `d ≠ 0 → 0 < q`. -/
theorem bgvBabyPowersResidues_eq {d q ℓ : ℕ} (b n : ℕ) (hq : d ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    bgvBabyPowersResidues d q b ℓ n (kskResidues rlk) (ctResidues ct) =
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
        ⟨0, 1⟩ ct n).map ctResidues := by
  by_cases hd : d = 0
  · subst hd
    rw [bgvBabyPowersResidues, ite_eq_left (by simp)]
    exact List.ext_getElem (by simp [bgvBabyOf_len b rlk ct n]) fun _ _ _ => by
      simp [ctResidues, polyResidues]
  let : NeZero q := ⟨(hq hd).ne'⟩
  have hne : (d = 0 || q = 0) = false := by simp [hd, NeZero.ne q]
  rw [bgvBabyPowersResidues, ite_eq_right (by simp [hne])]
  dsimp only
  rw [← ctResidues_one (q := q) hd]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases n with
    | zero =>
      rw [padCt_ctResidues]
      rfl
    | succ n' =>
      set prev := polyEvalBSGSWith.babyOf
        (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y)) ⟨0, 1⟩ ct (n' + 1)
      change mulRelinResidues d q b ℓ (kskResidues rlk)
          ((prev.map ctResidues).getD (n' + 1 - (n' + 2) / 2) (ctResidues ⟨0, 1⟩))
          ((prev.map ctResidues).getD (n' + 1 - (n' + 2 - (n' + 2) / 2)) (ctResidues ⟨0, 1⟩)) ::
        prev.map ctResidues =
        ctResidues (materializeCiphertext (mulRelin b ℓ rlk
          (prev.getD (n' + 1 - (n' + 2) / 2) ⟨0, 1⟩)
          (prev.getD (n' + 1 - (n' + 2 - (n' + 2) / 2)) ⟨0, 1⟩))) :: prev.map ctResidues
      rw [List.getD_map, List.getD_map, mulRelinResidues_eq, materializeCiphertext_eq]

/-- `bgvChunkResidues` agrees with `ctResidues (polyEvalBSGSWith.chunkOf ...)` on canonical
residue projections for all `d, q, m : ℕ` with `d ≠ 0 → m ≠ 0 → 0 < q`. -/
theorem bgvChunkResidues_eq {d q : ℕ} (cs : ℕ → ℤ) (baby : List (Ciphertext d q)) (base m : ℕ)
    (hq : d ≠ 0 → m ≠ 0 → 0 < q) :
    bgvChunkResidues d q m (List.ofFn fun j : Fin m => cs (base + j.val)) (baby.map ctResidues) =
      ctResidues (polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        bgvScalarMul 0 cs baby base m) := by
  by_cases hd : d = 0
  · subst hd
    rw [bgvChunkResidues, ite_eq_left (by simp)]
    simp [ctResidues, polyResidues]
  by_cases hm : m = 0
  · subst hm
    simp [bgvChunkResidues, polyEvalBSGSWith.chunkOf, ctResidues_zero]
  let : NeZero q := ⟨(hq hd hm).ne'⟩
  have hne : (d = 0 || q = 0) = false := by simp [hd, NeZero.ne q]
  rw [bgvChunkResidues, ite_eq_right (by simp [hne])]
  dsimp only
  rw [← ctResidues_zero (d := d) (q := q), List.length_map, List.length_ofFn, min_self]
  suffices h : ∀ n ≤ m, (List.range n).foldl (fun rest j =>
      let c := (List.ofFn fun j : Fin m => cs (base + j.val)).getD j 0
      if c = 0 then rest
      else
        let e := (baby.map ctResidues).getD (baby.length - 1 - j) (ctResidues 0)
        ctAddResidues q rest (bgvScalarMulResidues q c (padResidues d q e.1, padResidues d q e.2)))
      (ctResidues (0 : Ciphertext d q)) =
      ctResidues (polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        bgvScalarMul 0 cs baby base n) from h m le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    simp only [polyEvalBSGSWith.chunkOf, List.getD_ofFn_of_lt _ (by omega : n < m) _,
      List.getD_map, padCt_ctResidues]
    split_ifs
    · rfl
    · rw [bgvScalarMulResidues_eq, ctAddResidues_eq, materializeCiphertext_eq]

/-- `bgvGiantPowersRevResidues` agrees with `((polyEvalBSGSWith.gs ...).map ctResidues).reverse` on
canonical residue projections for all `d, q, b, ℓ, r : ℕ` with `d ≠ 0 → r ≠ 0 → 0 < q`. -/
theorem bgvGiantPowersRevResidues_eq {d q ℓ : ℕ} (b r : ℕ) (hq : d ≠ 0 → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (xk : Ciphertext d q) :
    bgvGiantPowersRevResidues d q b ℓ r (kskResidues rlk) (ctResidues xk) =
      ((polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
        xk r).map ctResidues).reverse := by
  by_cases hd : d = 0
  · subst hd
    rw [bgvGiantPowersRevResidues, ite_eq_left (by simp)]
    exact List.ext_getElem (by simp [bgvGS_len b rlk xk r]) fun _ _ _ => by
      simp [ctResidues, polyResidues]
  by_cases hr : r = 0
  · subst hr
    simp [bgvGiantPowersRevResidues, polyEvalBSGSWith.gs]
  have hqpos : 0 < q := hq hd hr
  let : NeZero q := ⟨hqpos.ne'⟩
  have hne : (d = 0 || q = 0) = false := by simp [hd, NeZero.ne q]
  rw [bgvGiantPowersRevResidues, ite_eq_right (by simp [hne])]
  dsimp only
  rw [padCt_ctResidues]
  refine congrArg List.reverse ?_
  suffices ∀ m, (List.range m).foldl (fun (ih : List (List ℕ × List ℕ)) i =>
      match i with
      | 0 => [ctResidues xk]
      | _ + 1 =>
        let p := ih.headD (ctResidues xk)
        mulRelinResidues d q b ℓ (kskResidues rlk) p p :: ih) [] =
      (polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
        xk m).map ctResidues from this r
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases m with
    | zero => rfl
    | succ m' =>
      set prev := polyEvalBSGSWith.gs
        (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y)) xk (m' + 1)
      have hhead : (prev.map ctResidues).headD (ctResidues xk) = ctResidues (prev.headD xk) := by
        cases prev <;> rfl
      change mulRelinResidues d q b ℓ (kskResidues rlk)
          ((prev.map ctResidues).headD (ctResidues xk))
          ((prev.map ctResidues).headD (ctResidues xk)) :: prev.map ctResidues =
        ctResidues (materializeCiphertext (mulRelin b ℓ rlk (prev.headD xk) (prev.headD xk))) ::
          prev.map ctResidues
      rw [hhead, mulRelinResidues_eq, materializeCiphertext_eq]

private theorem pairAdjacent_ofFn_eq {α β : Type*} (g : α → α → β) :
    ∀ {n m : ℕ} (_ : n = 2 * m) (f : Fin n → α),
      pairAdjacent g (List.ofFn f) =
        List.ofFn fun j : Fin m =>
          g (f ⟨2 * j.val, by omega⟩) (f ⟨2 * j.val + 1, by omega⟩)
  | _, 0, hn, _ => by
    subst hn
    rfl
  | _, m + 1, hn, f => by
    subst hn
    have hsplit : List.ofFn f =
        f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
          List.ofFn (fun i : Fin (2 * m) => f ⟨i.val + 2, by omega⟩) :=
      List.ext_getElem (by simp) fun i _ _ => by
        match i with
        | 0 => simp
        | 1 => simp
        | i + 2 => simp
    rw [hsplit]
    dsimp only [pairAdjacent]
    rw [pairAdjacent_ofFn_eq g rfl, List.ofFn_succ]
    congr 1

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
        chunk gs (s + r') offset) := by
  by_cases hd : d = 0
  · subst hd
    rw [bgvTreeEvalResidues, ite_eq_left (by simp)]
    simp [ctResidues, polyResidues]
  let : NeZero q := ⟨(hq hd).ne'⟩
  have hne : (d = 0 || q = 0) = false := by simp [hd, NeZero.ne q]
  rw [bgvTreeEvalResidues, ite_eq_right (by simp [hne])]
  dsimp only
  rw [List.map_ofFn]
  simp only [Function.comp_def, padCt_ctResidues]
  induction r' generalizing s with
  | zero => simp
  | succ r' ih =>
    have hrange : (List.range (r' + 1)).map
        (fun u => ctResidues (gs.getD (gs.length - 1 - (s + u)) 0)) =
        ctResidues (gs.getD (gs.length - 1 - s) 0) ::
          (List.range r').map fun u => ctResidues (gs.getD (gs.length - 1 - ((s + 1) + u)) 0) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons rfl (List.map_congr_left fun u _ => ?_)
      change ctResidues (gs.getD (gs.length - 1 - (s + (u + 1))) 0) =
        ctResidues (gs.getD (gs.length - 1 - (s + 1 + u)) 0)
      rw [show s + (u + 1) = s + 1 + u by omega]
    have hgs_pos : 0 < gs.length := List.length_pos_of_ne_nil (hgs hd (Nat.succ_ne_zero r'))
    rw [hrange, List.foldl_cons, pairAdjacent_ofFn_eq _ (pow_succ' 2 r')]
    have hstep_eq :
        (List.ofFn fun i : Fin (2 ^ r') => ctAddResidues q
          (ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
            (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
            chunk gs s (offset + 2 * i.val * 2 ^ s)))
          (mulRelinResidues d q b ℓ (kskResidues rlk) (ctResidues (gs.getD (gs.length - 1 - s) 0))
            (ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
              (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
              chunk gs s (offset + (2 * i.val + 1) * 2 ^ s))))) =
        List.ofFn fun i : Fin (2 ^ r') => ctResidues
          (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
            (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
            chunk gs (s + 1) (offset + i.val * 2 ^ (s + 1))) :=
      congrArg List.ofFn <| funext fun i => by
        simp only [mulRelinResidues_eq, ctAddResidues_eq, materializeCiphertext_eq,
          polyEvalBSGSWith.treeOf]
        rw [show offset + 2 * i.val * 2 ^ s = offset + i.val * 2 ^ (s + 1) by ring,
          show offset + (2 * i.val + 1) * 2 ^ s = offset + i.val * 2 ^ (s + 1) + 2 ^ s by ring,
          List.getD_congr_default (l := gs) (i := gs.length - 1 - s) (by omega) 0 _]
    rw [hstep_eq]
    simpa only [show s + 1 + r' = s + (r' + 1) by omega] using
      ih (s + 1) (fun hd' _ => hgs hd' (Nat.succ_ne_zero r'))

/-- `bgvPolyEvalBSGSResidues` agrees with `ctResidues (BGV.bgvPolyEvalBSGS b ℓ rlk k r cs ct)`
for all `d, q, b, ℓ, k, r : ℕ` with `d ≠ 0 → k ≠ 0 → 0 < q`. -/
theorem bgvPolyEvalBSGSResidues_eq {d q ℓ : ℕ} (b k r : ℕ) (hq : d ≠ 0 → k ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (cs : ℕ → ℤ) (ct : Ciphertext d q) :
    bgvPolyEvalBSGSResidues d q b ℓ (kskResidues rlk) (bsgsCoeffBlocks k r cs) (ctResidues ct) =
      ctResidues (bgvPolyEvalBSGS b ℓ rlk k r cs ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvPolyEvalBSGSResidues, ctResidues, polyResidues]
  by_cases hk : k = 0
  · subst hk
    simp [bgvPolyEvalBSGSResidues, bgvPolyEvalBSGS_zero, ctResidues_zero, bsgsCoeffBlocks]
  have hqpos : 0 < q := hq hd hk
  let : NeZero q := ⟨hqpos.ne'⟩
  rw [bgvPolyEvalBSGSResidues, bgvPolyEvalBSGS_eq]
  dsimp only
  have hlen_bl : (bsgsCoeffBlocks k r cs).length = 2 ^ r := by simp [bsgsCoeffBlocks]
  rw [show (bsgsCoeffBlocks k r cs).length.size - 1 = r by
      rw [hlen_bl, ← Nat.log2_eq_size_sub_one, Nat.log2_two_pow],
    show ((bsgsCoeffBlocks k r cs).getD 0 []).length = k by simp [bsgsCoeffBlocks],
    ite_eq_right (by simp [hd, hqpos.ne', hk])]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, polyEvalBSGSWith, hk]
    rw [bgvBabyPowersResidues_eq b (k - 1) (fun _ => hqpos) rlk ct, bsgsCoeffBlocks,
      List.getD_ofFn_of_lt _ (by decide : 0 < 2 ^ 0) _]
    simpa only [zero_mul] using bgvChunkResidues_eq cs _ 0 k (fun _ _ => hqpos)
  simp only [hr0, ↓reduceIte, polyEvalBSGSWith, hk]
  set mul := fun x y : Ciphertext d q => materializeCiphertext (mulRelin b ℓ rlk x y)
  set baby := polyEvalBSGSWith.babyOf mul ⟨0, 1⟩ ct k
  set xk := baby.getD 0 ⟨0, 1⟩
  set gs := polyEvalBSGSWith.gs mul xk r
  have hlen_gs : gs.length = r := bgvGS_len b rlk xk r
  have hxk : (baby.map ctResidues).getD 0 (ctResidues (0 : Ciphertext d q)) = ctResidues xk := by
    have hbl : baby.length = k + 1 := bgvBabyOf_len b rlk ct k
    cases hbc : baby <;> simp_all [xk]
  have hgs_rev : bgvGiantPowersRevResidues d q b ℓ r (kskResidues rlk) (ctResidues xk) =
      (List.range r).map fun u => ctResidues (gs.getD (gs.length - 1 - (0 + u)) 0) := by
    rw [bgvGiantPowersRevResidues_eq b r (fun _ _ => hqpos) rlk xk]
    refine List.ext_getElem (by simpa [hlen_gs]) fun u hu _ => ?_
    have hur : u < r := hlen_gs ▸ (by simpa using hu)
    simp only [List.getElem_reverse, List.length_map, hlen_gs, List.getElem_map, List.getElem_range,
      zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show r - 1 - u < gs.length by omega), Option.getD_some]
    exact congrArg ctResidues <| by
      change gs[_] = gs[_]
      congr 1
      exact congrArg (· - 1 - u) hlen_gs
  have hleaves : ((bsgsCoeffBlocks k r cs).take (2 ^ r)).map
      (fun row => bgvChunkResidues d q k row (baby.map ctResidues)) =
      List.ofFn fun i : Fin (2 ^ r) => ctResidues (polyEvalBSGSWith.treeOf
        (fun x y => materializeCiphertext (x + y)) mul
        (fun off => polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
          bgvScalarMul 0 cs baby (off * k) k) gs 0 (0 + i.val * 2 ^ 0)) := by
    rw [List.take_of_length_le hlen_bl.le, bsgsCoeffBlocks, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    change bgvChunkResidues d q k _ (baby.map ctResidues) =
      ctResidues (polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        bgvScalarMul 0 cs baby ((0 + i.val * 2 ^ 0) * k) k)
    rw [zero_add, pow_zero, mul_one]
    exact bgvChunkResidues_eq cs baby (i.val * k) k (fun _ _ => hqpos)
  rw [bgvBabyPowersResidues_eq b k (fun _ => hqpos) rlk ct,
    ← ctResidues_zero (d := d) (q := q), hxk, hgs_rev, hleaves]
  simpa only [zero_add] using bgvTreeEvalResidues_eq b (fun _ => hqpos) rlk
    (fun off => polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
      bgvScalarMul 0 cs baby (off * k) k) gs 0 r 0
    (fun _ hr => List.ne_nil_of_length_pos (hlen_gs ▸ Nat.pos_of_ne_zero hr))

/-! ### 3. Boundedness Invariants and Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private def CtBounded (d q : ℕ) (ct : List ℕ × List ℕ) : Prop :=
  ct.1.length ≤ d ∧ ct.2.length ≤ d ∧ (∀ v ∈ ct.1, v < q) ∧ (∀ v ∈ ct.2, v < q)

private theorem ctBounded_zero (d q : ℕ) (hq : 0 < q) :
    CtBounded d q (List.replicate d 0, List.replicate d 0) :=
  ⟨by simp, by simp,
    fun _ hv => by
      rw [List.eq_of_mem_replicate hv]
      exact hq,
    fun _ hv => by
      rw [List.eq_of_mem_replicate hv]
      exact hq⟩

private theorem ctBounded_one (d q : ℕ) (hd : d ≠ 0) (hq : 0 < q) :
    CtBounded d q (List.replicate d 0, (1 % q) :: List.replicate (d - 1) 0) :=
  ⟨by simp, by
    simp only [List.length_cons, List.length_replicate]
    omega,
    fun _ hv => by
      rw [List.eq_of_mem_replicate hv]
      exact hq,
    fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.mod_lt _ hq
      · rw [List.eq_of_mem_replicate hv]
        exact hq⟩

private theorem padResidues_bounded (d q : ℕ) (hq : 0 < q) (p : List ℕ) :
    (padResidues d q p).length ≤ d ∧ ∀ v ∈ padResidues d q p, v < q :=
  ⟨by simp [padResidues], fun v hv => by
    simp only [padResidues, List.mem_map, List.mem_range] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact Nat.mod_lt _ hq⟩

private theorem padCt_bounded (d q : ℕ) (hq : 0 < q) (ct : List ℕ × List ℕ) :
    CtBounded d q (padResidues d q ct.1, padResidues d q ct.2) :=
  ⟨(padResidues_bounded d q hq ct.1).1, (padResidues_bounded d q hq ct.2).1,
    (padResidues_bounded d q hq ct.1).2, (padResidues_bounded d q hq ct.2).2⟩

private theorem subResidues_bounded (d q : ℕ) (hq : 0 < q) (p₁ p₂ : List ℕ)
    (h₁ : p₁.length ≤ d) :
    (subResidues q p₁ p₂).length ≤ d ∧ ∀ v ∈ subResidues q p₁ p₂, v < q := by
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  refine ⟨by
    simp only [subResidues, List.length_map, List.length_zip]
    omega, fun v hv => ?_⟩
  simp only [subResidues, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact (Int.toNat_lt (Int.emod_nonneg _ hqZ.ne')).mpr (Int.emod_lt_of_pos _ hqZ)

private theorem ctAddResidues_bounded (d q : ℕ) (hq : 0 < q) (c₁ c₂ : List ℕ × List ℕ)
    (h₁ : c₁.1.length ≤ d ∧ c₁.2.length ≤ d) (h₂ : c₂.1.length ≤ d ∧ c₂.2.length ≤ d) :
    CtBounded d q (ctAddResidues q c₁ c₂) :=
  ⟨by
      have := h₁.1
      have := h₂.1
      simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega,
    by
      have := h₁.2
      have := h₂.2
      simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega,
    fun v hv => by
      simp only [ctAddResidues, addResidues, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact Nat.mod_lt _ hq,
    fun v hv => by
      simp only [ctAddResidues, addResidues, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact Nat.mod_lt _ hq⟩

private theorem bgvScalarMulResidues_bounded (d q : ℕ) (hq : 0 < q) (c : ℤ)
    (ct : List ℕ × List ℕ) (h : CtBounded d q ct) :
    CtBounded d q (bgvScalarMulResidues q c ct) := by
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hmod (r : ℕ) : (c * (r : ℤ) % (q : ℤ)).toNat < q :=
    (Int.toNat_lt (Int.emod_nonneg _ hqZ.ne')).mpr (Int.emod_lt_of_pos _ hqZ)
  refine ⟨by simpa [bgvScalarMulResidues] using h.1, by simpa [bgvScalarMulResidues] using h.2.1,
    fun v hv => ?_, fun v hv => ?_⟩ <;>
  · simp only [bgvScalarMulResidues, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact hmod _

private theorem mulRelinResidues_bounded (d q b ℓ : ℕ) (hq : 0 < q)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ : List ℕ × List ℕ) :
    CtBounded d q (mulRelinResidues d q b ℓ rlk c₁ c₂) := by
  dsimp only [mulRelinResidues, relinResidues, keySwitchResidues, keySwitchWithResidues,
    ctSubResidues]
  generalize ctTensorResidues d q c₁ c₂ = qct
  obtain ⟨c0, c1, c2⟩ := qct
  have hneg := subResidues_bounded d q hq (List.replicate d 0) (padResidues d q c1) (by simp)
  have hm := subResidues_bounded d q hq
    (subResidues q (List.replicate d 0) (padResidues d q c1))
    (subResidues q (List.replicate d 0)
      (negacyclicInnerResidues d q
        (polyDecompResidues d q b (min rlk.length ℓ) c2) (rlk.map Prod.fst))) hneg.1
  have hb := subResidues_bounded d q hq
    (padResidues d q c0)
    (subResidues q (padResidues d q (List.replicate d 0))
      (negacyclicInnerResidues d q
        (polyDecompResidues d q b (min rlk.length ℓ) c2) (rlk.map Prod.snd)))
    (padResidues_bounded d q hq c0).1
  exact ⟨hm.1, hb.1, hm.2, hb.2⟩

private theorem computableInPolyTime_dOrQGuard {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun x => decide (d x = 0) || decide (q x = 0)) enc encBool := by
  realize_ppt

private theorem computableInPolyTime_ctZero {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues := by realize_ppt

private theorem computableInPolyTime_padCt {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => (padResidues (d x) (q x) (ct x).1, padResidues (d x) (q x) (ct x).2))
      enc encCtResidues := by realize_ppt

private theorem computableInPolyTime_ctListFold {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {encL : List β ↪ List Bool}
    [ListEncoding encB encL] [SizedListEncoding encB encL]
    {d q cap : α → ℕ} {list : α → List β}
    {init zeroOut : α → List (List ℕ × List ℕ)}
    {step : α → List (List ℕ × List ℕ) → β → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hlist : ComputableInPolyTime list enc encL)
    (hzeroOut : ComputableInPolyTime zeroOut enc (encList encCtResidues))
    (hinit : ComputableInPolyTime init enc (encList encCtResidues))
    (hstep : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × β =>
        step p.1.1 p.1.2 p.2) (encProd (encProd enc (encList encCtResidues)) encB)
      (encList encCtResidues))
    (lenInv : α → List β → ℕ → Prop)
    (hbase_len : ∀ x, d x ≠ 0 → q x ≠ 0 → lenInv x [] (init x).length)
    (hbase_bd : ∀ x, d x ≠ 0 → q x ≠ 0 → ∀ c ∈ init x, CtBounded (d x) (q x) c)
    (hstep_len : ∀ x pre ih b, d x ≠ 0 → q x ≠ 0 → pre ++ [b] <+: list x →
      lenInv x pre ih.length → lenInv x (pre ++ [b]) (step x ih b).length)
    (hstep_bd : ∀ x ih b, d x ≠ 0 → q x ≠ 0 → b ∈ list x →
      (∀ c ∈ ih, CtBounded (d x) (q x) c) → ∀ c ∈ step x ih b, CtBounded (d x) (q x) c)
    (hlen_le : ∀ x pre k, pre <+: list x → lenInv x pre k → k ≤ cap x) :
    ComputableInPolyTime
      (fun x => if d x = 0 || q x = 0 then zeroOut x else (list x).foldl (step x) (init x))
      enc (encList encCtResidues) := by
  have hguard := computableInPolyTime_dOrQGuard hd hq
  have hdn : PolyBounded (fun x => (enc x).length) d := by
    simpa [encUnary_apply] using hd.polyBounded_length
  have hcn : PolyBounded (fun x => (enc x).length) cap := by
    simpa [encUnary_apply] using hcap.polyBounded_length
  let init' (x : α) := if d x = 0 || q x = 0 then [] else init x
  let step' (x : α) (ih : List (List ℕ × List ℕ)) (b : β) :=
    if d x = 0 || q x = 0 then [] else step x ih b
  have hinit' : ComputableInPolyTime init' enc (encList encCtResidues) := by
    realize_ppt [init']
  have hstep' : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × β =>
      step' p.1.1 p.1.2 p.2) (encProd (encProd enc (encList encCtResidues)) encB)
    (encList encCtResidues) := by
    realize_ppt [step']
  have hfold := (ComputableInPolyTime.foldlWith_spec (par := id) ComputableInPolyTime.id'
    hlist hinit' hstep'
    (fun x pre ih =>
      ((d x = 0 ∨ q x = 0) ∧ ih = []) ∨
      (d x ≠ 0 ∧ q x ≠ 0 ∧ lenInv x pre ih.length ∧ ∀ c ∈ ih, CtBounded (d x) (q x) c))
    (fun x => by
      by_cases hg : d x = 0 ∨ q x = 0
      · exact Or.inl ⟨hg, by rcases hg with h | h <;> simp [init', h]⟩
      · push Not at hg
        simp only [init', hg.1, hg.2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨hg.1, hg.2, hbase_len x hg.1 hg.2, hbase_bd x hg.1 hg.2⟩)
    (fun x pre ih b hpre hinv => by
      rcases hinv with ⟨hg, _⟩ | ⟨hd0, hq0, hlen, hbd⟩
      · exact Or.inl ⟨hg, by rcases hg with h | h <;> simp [step', h]⟩
      · simp only [id_eq, step', hd0, hq0, decide_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte]
        exact Or.inr ⟨hd0, hq0, hstep_len x pre ih b hd0 hq0 hpre hlen,
          hstep_bd x ih b hd0 hq0 (hpre.subset (by simp)) hbd⟩)
    (size := fun x => cap x * (2 * (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) + 1))
    (by growth_poly [hdn, hcn, hq.polyBounded_length])
    (fun x pre ih hpre hinv => by
      rcases hinv with ⟨_, rfl⟩ | ⟨_, _, hlen, hbd⟩
      · simp [encList_nil]
      · exact length_encList_le_mul encCtResidues (hlen_le x pre _ hpre hlen) fun c hc =>
          encCtResidues_length_le_of_bounds (d x) (q x) c (hbd c hc))).1
  refine (hguard.ite' hzeroOut hfold).of_enc_eq fun x => congrArg (encList encCtResidues) ?_
  by_cases hg : d x = 0 ∨ q x = 0
  · rcases hg with h | h <;> simp [h]
  · push Not at hg
    simp only [init', step', id_eq, hg.1, hg.2, decide_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]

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
      enc (encList encCtResidues) := by
  let oneOf (x : α) : List ℕ × List ℕ :=
    (List.replicate (d x) 0, (1 % q x) :: List.replicate (d x - 1) 0)
  let stepFn (x : α) (ih : List (List ℕ × List ℕ)) (i : ℕ) : List (List ℕ × List ℕ) :=
    match i with
    | 0 => (padResidues (d x) (q x) (ct x).1, padResidues (d x) (q x) (ct x).2) :: ih
    | i' + 1 =>
      let m := (i' + 2) / 2
      mulRelinResidues (d x) (q x) (b x) (ℓ x) (rlk x)
        (ih.getD (i' + 1 - m) (oneOf x)) (ih.getD (i' + 1 - ((i' + 2) - m)) (oneOf x)) :: ih
  have hone : ComputableInPolyTime oneOf enc encCtResidues := by realize_ppt [oneOf]
  have hzeroTab : ComputableInPolyTime
      (fun x => List.replicate (n x + 1) (List.replicate (d x) 0, List.replicate (d x) 0))
      enc (encList encCtResidues) := by realize_ppt
  have hinit := (ComputableInPolyTime.cons encCtResidues).comp
    (hone.prod (ComputableInPolyTime.const []))
  have hpx := (ComputableInPolyTime.fst enc (encList encCtResidues)).comp
    (ComputableInPolyTime.fst _ encUnary)
  have hpih := (ComputableInPolyTime.snd enc (encList encCtResidues)).comp
    (ComputableInPolyTime.fst _ encUnary)
  have hpi := ComputableInPolyTime.snd (encProd enc (encList encCtResidues)) encUnary
  have hp1 := ComputableInPolyTime.unary_add.comp (hpi.prod (ComputableInPolyTime.const 1))
  have hm := (ComputableInPolyTime.unary_div_const 2).comp hp1
  have hstep : ComputableInPolyTime
      (fun p : (α × List (List ℕ × List ℕ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encList encCtResidues)) encUnary) (encList encCtResidues) := by
    have h0 : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × ℕ =>
        (padResidues (d p.1.1) (q p.1.1) (ct p.1.1).1,
          padResidues (d p.1.1) (q p.1.1) (ct p.1.1).2) :: p.1.2)
        (encProd (encProd enc (encList encCtResidues)) encUnary) (encList encCtResidues) := by
      realize_ppt
    have hsucc := (ComputableInPolyTime.cons encCtResidues).comp
      ((computableInPolyTime_mulRelinResidues (hd.comp hpx) (hq.comp hpx) (hb.comp hpx)
          (hℓ.comp hpx) (hrlk.comp hpx)
          (ComputableInPolyTime.listGetD_dyn hpih
            (ComputableInPolyTime.unary_sub.comp (hpi.prod hm)) (hone.comp hpx))
          (ComputableInPolyTime.listGetD_dyn hpih
            (ComputableInPolyTime.unary_sub.comp
              (hpi.prod (ComputableInPolyTime.unary_sub.comp (hp1.prod hm))))
            (hone.comp hpx))).prod hpih)
    exact ((by realize_ppt : ComputableInPolyTime
        (fun p : (α × List (List ℕ × List ℕ)) × ℕ => decide (p.2 = 0))
        (encProd (encProd enc (encList encCtResidues)) encUnary) encBool).ite' h0 hsucc).of_enc_eq
      fun ⟨⟨_, _⟩, i⟩ => congrArg (encList encCtResidues) <| by cases i <;> rfl
  exact (computableInPolyTime_ctListFold hd hq
    (ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.unary_range' hn) hzeroTab hinit hstep
    (fun _ pre k => k = pre.length + 1) (fun _ _ _ => rfl)
    (fun x hd0 hq0 c hc =>
      (List.mem_singleton.mp hc) ▸ ctBounded_one (d x) (q x) hd0 (Nat.pos_of_ne_zero hq0))
    (fun _ _ _ i _ _ _ hlen => by cases i <;> simp [stepFn, hlen])
    (fun x _ i _ hq0 _ hbd c hc => by
      have hqpos := Nat.pos_of_ne_zero hq0
      cases i with
      | zero => exact (List.mem_cons.mp hc).elim (fun h => h ▸ padCt_bounded _ _ hqpos _) (hbd c)
      | succ _ =>
        exact (List.mem_cons.mp hc).elim
          (fun h => h ▸ mulRelinResidues_bounded _ _ _ _ hqpos _ _ _) (hbd c))
    (fun x pre _ hpre hlen => hlen.symm ▸ Nat.succ_le_succ
      (by simpa only [List.length_range] using hpre.length_le))).of_enc_eq
    fun _ => rfl

/-- `bgvChunkResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `k`,
`row`, and `baby`. -/
@[fun_prop]
theorem computableInPolyTime_bgvChunkResidues {α : Type} {enc : α ↪ List Bool}
    {d q k : α → ℕ} {row : α → List ℤ} {baby : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hrow : ComputableInPolyTime row enc (encList encIntBin))
    (hbaby : ComputableInPolyTime baby enc (encList encCtResidues)) :
    ComputableInPolyTime (fun x => bgvChunkResidues (d x) (q x) (k x) (row x) (baby x))
      enc encCtResidues := by
  let zeroOf (x : α) : List ℕ × List ℕ := (List.replicate (d x) 0, List.replicate (d x) 0)
  let stepFn (x : α) (rest : List ℕ × List ℕ) (j : ℕ) : List ℕ × List ℕ :=
    let c := (row x).getD j 0
    if c = 0 then rest else
      let e := (baby x).getD ((baby x).length - 1 - j) (zeroOf x)
      ctAddResidues (q x) rest
        (bgvScalarMulResidues (q x) c (padResidues (d x) (q x) e.1, padResidues (d x) (q x) e.2))
  have hzero := computableInPolyTime_ctZero hd
  let stepG (x : α) (rest : List ℕ × List ℕ) (j : ℕ) : List ℕ × List ℕ :=
    if d x = 0 || q x = 0 then zeroOf x else stepFn x rest j
  have hstepG : ComputableInPolyTime
      (fun p : (α × (List ℕ × List ℕ)) × ℕ => stepG p.1.1 p.1.2 p.2)
      (encProd (encProd enc encCtResidues) encUnary) encCtResidues := by
    have he : ComputableInPolyTime (fun a : (α × (List ℕ × List ℕ)) × ℕ =>
        (baby a.1.1).getD ((baby a.1.1).length - 1 - a.2) (zeroOf a.1.1))
        (encProd (encProd enc encCtResidues) encUnary) encCtResidues :=
      ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) (by realize_ppt [zeroOf])
    have hc : ComputableInPolyTime (fun a : (α × (List ℕ × List ℕ)) × ℕ =>
        (row a.1.1).getD a.2 0)
        (encProd (encProd enc encCtResidues) encUnary) encIntBin :=
      ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt)
        (ComputableInPolyTime.const 0)
    realize_ppt [stepG, stepFn, zeroOf]
  have hcap := (ComputableInPolyTime.binary_min_unary'
    (show ComputableInPolyTime (fun x => (row x).length) enc encUnary by realize_ppt) hk).of_enc_eq
    fun x => congrArg encUnary (min_comm (k x) (row x).length)
  have hfold := ComputableInPolyTime.foldlWith_inv ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' hcap) hzero hstepG
    (fun x acc => acc = zeroOf x ∨ (0 < q x ∧ CtBounded (d x) (q x) acc)) (fun _ => Or.inl rfl)
    (fun x acc j _ hacc => by
      by_cases hg : d x = 0 ∨ q x = 0
      · exact Or.inl (by rcases hg with h | h <;> simp [stepG, h, zeroOf])
      · push Not at hg
        have hqpos := Nat.pos_of_ne_zero hg.2
        simp only [stepG, hg.1, hg.2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          stepFn]
        split_ifs
        · exact hacc
        · have hl : acc.1.length ≤ d x ∧ acc.2.length ≤ d x :=
            hacc.elim (fun h => h ▸ ⟨by simp [zeroOf], by simp [zeroOf]⟩) fun ⟨_, h⟩ => ⟨h.1, h.2.1⟩
          let e := (baby x).getD ((baby x).length - 1 - j) (zeroOf x)
          have hs := bgvScalarMulResidues_bounded (d x) (q x) hqpos ((row x).getD j 0)
            (padResidues (d x) (q x) e.1, padResidues (d x) (q x) e.2) (padCt_bounded _ _ hqpos e)
          exact Or.inr ⟨hqpos, ctAddResidues_bounded (d x) (q x) hqpos _ _ hl ⟨hs.1, hs.2.1⟩⟩)
    (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
    (by
      have hdn : PolyBounded (fun x => (enc x).length) d := by
        simpa [encUnary_apply] using hd.polyBounded_length
      growth_poly [hdn, hq.polyBounded_length])
    (fun x acc hacc => by
      rcases hacc with rfl | ⟨_, hbd⟩
      · have hz := length_encList_le_mul encNat (show (List.replicate (d x) 0).length ≤ d x by simp)
          fun _ hr => List.eq_of_mem_replicate hr ▸ length_encNat_mono (Nat.zero_le (q x))
        have hdel := length_delimit (encList encNat (List.replicate (d x) 0))
        simp only [encCtResidues, zeroOf, encProd_apply, List.length_append]
        linarith
      · exact encCtResidues_length_le_of_bounds (d x) (q x) acc hbd)
  refine ((computableInPolyTime_dOrQGuard hd hq).ite' hzero hfold).of_enc_eq fun x =>
    congrArg encCtResidues ?_
  by_cases hg : d x = 0 ∨ q x = 0
  · rcases hg with h | h <;> simp [bgvChunkResidues, h]
  · push Not at hg
    simp [bgvChunkResidues, hg.1, hg.2, stepG, stepFn, zeroOf]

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
      enc (encList encCtResidues) := by
  let xkOf (x : α) := (padResidues (d x) (q x) (xk x).1, padResidues (d x) (q x) (xk x).2)
  let stepFn (x : α) (ih : List (List ℕ × List ℕ)) (i : ℕ) :=
    match i with
    | 0 => [xkOf x]
    | _ + 1 =>
      let p := ih.headD (xkOf x)
      mulRelinResidues (d x) (q x) (b x) (ℓ x) (rlk x) p p :: ih
  have hxk' := computableInPolyTime_padCt hd hq hxk
  have hzeroRev : ComputableInPolyTime
      (fun x => List.replicate (r x) (List.replicate (d x) 0, List.replicate (d x) 0))
      enc (encList encCtResidues) := by realize_ppt
  have hpx := (ComputableInPolyTime.fst enc (encList encCtResidues)).comp
    (ComputableInPolyTime.fst _ encUnary)
  have hpih := (ComputableInPolyTime.snd enc (encList encCtResidues)).comp
    (ComputableInPolyTime.fst _ encUnary)
  have hpv := ComputableInPolyTime.listHeadDWithInput hpih (hxk'.comp hpx)
  have hstepG : ComputableInPolyTime
      (fun p : (α × List (List ℕ × List ℕ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encList encCtResidues)) encUnary) (encList encCtResidues) := by
    have hp0 : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × ℕ =>
        decide (p.2 = 0)) (encProd (encProd enc (encList encCtResidues)) encUnary) encBool := by
      realize_ppt
    have h0 := (ComputableInPolyTime.cons encCtResidues).comp
      ((hxk'.comp hpx).prod (ComputableInPolyTime.const []))
    have hs := (ComputableInPolyTime.cons encCtResidues).comp
      ((computableInPolyTime_mulRelinResidues (hd.comp hpx) (hq.comp hpx) (hb.comp hpx)
          (hℓ.comp hpx) (hrlk.comp hpx) hpv hpv).prod hpih)
    exact (hp0.ite' h0 hs).of_enc_eq fun ⟨⟨_, _⟩, i⟩ =>
      congrArg (encList encCtResidues) <| by cases i <;> rfl
  have hfold := computableInPolyTime_ctListFold hd hq hr (ComputableInPolyTime.unary_range' hr)
    hzeroRev (ComputableInPolyTime.const []) hstepG (fun _ pre k => k ≤ pre.length)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ hc => by simp at hc)
    (fun _ _ _ i _ _ _ hlen => by
      cases i with
      | zero => simp [stepFn]
      | succ _ =>
        simp only [stepFn, List.length_cons, List.length_append]
        omega)
    (fun x _ i _ hq0 _ hbd c hc => by
      have hqpos := Nat.pos_of_ne_zero hq0
      cases i with
      | zero => exact (List.mem_singleton.mp hc) ▸ padCt_bounded _ _ hqpos _
      | succ _ =>
        exact (List.mem_cons.mp hc).elim
          (fun h => h ▸ mulRelinResidues_bounded _ _ _ _ hqpos _ _ _) (hbd c))
    (fun _ pre _ hpre hlen => hlen.trans (by simpa only [List.length_range] using hpre.length_le))
  refine ((ComputableInPolyTime.listReverse encCtResidues).comp hfold).of_enc_eq fun x =>
    congrArg (encList encCtResidues) ?_
  by_cases h : d x = 0 ∨ q x = 0
  · rcases h with h | h <;> simp [bgvGiantPowersRevResidues, h]
  · push Not at h
    simp [bgvGiantPowersRevResidues, h.1, h.2, stepFn, xkOf]

private theorem computableInPolyTime_pairAdjacentCt {π : Type} {encP : π ↪ List Bool}
    {f : π → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hf : ComputableInPolyTime (fun p : (π × (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
      f p.1.1 p.1.2 p.2) (encProd (encProd encP encCtResidues) encCtResidues) encCtResidues) :
    ComputableInPolyTime (fun p : π × List (List ℕ × List ℕ) => pairAdjacent (f p.1) p.2)
      (encStreamInput encP encCtResidues) (encList encCtResidues) := by
  obtain ⟨deg, hstream⟩ := ComputableInOWithOutput.streamPairAdjacentWith hf
  have hbound : PolyBounded (fun p => (encStreamInput encP encCtResidues p).length)
      (fun p => (encStreamInput encP encCtResidues p).length + (p.2.length + 1) *
        ((encP p.1).length + listMax (fun c => (encCtResidues c).length) p.2 + 1) ^ deg) := by
    refine PolyBounded.mono (by growth_poly :
      PolyBounded (fun p => (encStreamInput encP encCtResidues p).length)
        (fun p => (encStreamInput encP encCtResidues p).length +
          ((encStreamInput encP encCtResidues p).length + 1) *
          (2 * (encStreamInput encP encCtResidues p).length + 1) ^ deg)) fun p => ?_
    have h1 : (encP p.1).length ≤ (encStreamInput encP encCtResidues p).length := by
      dsimp only [encStreamInput]
      enc_len
    have h2 : (encList encCtResidues p.2).length ≤
        (encStreamInput encP encCtResidues p).length := by
      dsimp only [encStreamInput]
      enc_len
    have h3 := (Cslib.Encoding.length_le_length_encList encCtResidues p.2).trans h2
    have h4 : listMax (fun c => (encCtResidues c).length) p.2 ≤
        (encStreamInput encP encCtResidues p).length :=
      (listMax_le fun _ hc => by
        have := length_two_encElem_le_encList encCtResidues hc
        omega).trans h2
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right h3 1)
      (Nat.pow_le_pow_left (by omega) deg)) _
  exact hstream.computableInPolyTime hbound hbound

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
      enc encCtResidues := by
  let f (par : α × (List ℕ × List ℕ)) (lo hi : List ℕ × List ℕ) : List ℕ × List ℕ :=
    ctAddResidues (q par.1) lo
      (mulRelinResidues (d par.1) (q par.1) (b par.1) (ℓ par.1) (rlk par.1) par.2 hi)
  have hzero := computableInPolyTime_ctZero hd
  have hinit := ComputableInPolyTime.mapWith
    (computableInPolyTime_padCt (hd.comp (ComputableInPolyTime.fst _ _))
      (hq.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    ComputableInPolyTime.id' hleaves
  have hstepT : ComputableInPolyTime
      (fun p : (α × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        pairAdjacent (f (p.1.1, p.2)) p.1.2)
      (encProd (encProd enc (encList encCtResidues)) encCtResidues) (encList encCtResidues) :=
    (computableInPolyTime_pairAdjacentCt (encP := encProd enc encCtResidues) (f := f)
      (by dsimp only [f]; realize_ppt)).comp
      (g := fun p : (α × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        ((p.1.1, p.2), p.1.2)) (by fun_prop)
  have hfoldT := computableInPolyTime_ctListFold hd hq
    ((ComputableInPolyTime.length_list encCtResidues).comp hleaves) hgs
    (ComputableInPolyTime.const []) hinit hstepT (fun x _ k => k ≤ (leaves x).length)
    (fun _ _ _ => by simp)
    (fun _ _ hq0 _ hc => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      exact padCt_bounded _ _ (Nat.pos_of_ne_zero hq0) _)
    (fun _ _ _ _ _ _ _ hl => (ComputableInOWithOutput.pairAdjacent_mem_args _).1.trans hl)
    (fun x cur g _ hq0 _ hbd c hc => by
      have hqpos := Nat.pos_of_ne_zero hq0
      obtain ⟨lo, hlo, hi, _, rfl⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args cur).2 c hc
      have hl := hbd lo hlo
      have hm := mulRelinResidues_bounded (d x) (q x) (b x) (ℓ x) hqpos (rlk x) g hi
      exact ctAddResidues_bounded (d x) (q x) hqpos _ _ ⟨hl.1, hl.2.1⟩ ⟨hm.1, hm.2.1⟩)
    (fun _ _ _ _ h => h)
  refine (ComputableInPolyTime.listGetD_dyn hfoldT (ComputableInPolyTime.const 0) hzero).of_enc_eq
    fun x => congrArg encCtResidues ?_
  by_cases hg : d x = 0 ∨ q x = 0
  · rcases hg with h | h <;> simp [bgvTreeEvalResidues, h]
  · push Not at hg
    simp [bgvTreeEvalResidues, hg.1, hg.2]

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
      enc encCtResidues := by
  let kOf (x : α) := ((blocks x).getD 0 []).length
  let rOf (x : α) := (blocks x).length.size - 1
  have hzero := computableInPolyTime_ctZero hd
  have hk : ComputableInPolyTime kOf enc encUnary := by realize_ppt [kOf]
  have hkB : ComputableInPolyTime kOf enc encNat := by realize_ppt [kOf]
  have hblenN : ComputableInPolyTime (fun x => (blocks x).length) enc encNat := by realize_ppt
  have hblenU : ComputableInPolyTime (fun x => (blocks x).length) enc encUnary := by realize_ppt
  have hr : ComputableInPolyTime rOf enc encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.binary_size.comp hblenN).prod (ComputableInPolyTime.const 1))
  have h2r : ComputableInPolyTime (fun x => 2 ^ rOf x) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.unary_add.comp (hblenU.prod (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.binary_two_pow.comp hr)).of_enc_eq fun x => congrArg encUnary <| by
        change 2 ^ rOf x = min ((blocks x).length + 1) (2 ^ rOf x)
        symm
        refine min_eq_right ?_
        cases hbl : (blocks x).length with
        | zero => simp [rOf, hbl]
        | succ m =>
          simp only [rOf, hbl, ← Nat.log2_eq_size_sub_one]
          exact (Nat.log2_self_le (Nat.succ_ne_zero m)).trans (Nat.le_succ _)
  have hgd : ComputableInPolyTime (fun x => decide (d x = 0 || q x = 0 || kOf x = 0))
      enc encBool := by realize_ppt
  have hr0 : ComputableInPolyTime (fun x => decide (rOf x = 0)) enc encBool := by realize_ppt
  have hbaby0 := computableInPolyTime_bgvBabyPowersResidues hd hq hb hℓ
    (ComputableInPolyTime.unary_sub.comp (hk.prod (ComputableInPolyTime.const 1))) hrlk hct
  have hbase := computableInPolyTime_bgvChunkResidues hd hq hkB
    (ComputableInPolyTime.listGetDWithInput hblocks (ComputableInPolyTime.const 0) []) hbaby0
  have hbabyK := computableInPolyTime_bgvBabyPowersResidues hd hq hb hℓ hk hrlk hct
  have hgs := computableInPolyTime_bgvGiantPowersRevResidues hd hq hb hℓ hr hrlk
    (ComputableInPolyTime.listGetD_dyn hbabyK (ComputableInPolyTime.const 0) hzero)
  have hleaves := ComputableInPolyTime.mapWith
    (computableInPolyTime_bgvChunkResidues
      (hd.comp (ComputableInPolyTime.fst enc (encList encIntBin)))
      (hq.comp (ComputableInPolyTime.fst enc (encList encIntBin)))
      (hkB.comp (ComputableInPolyTime.fst enc (encList encIntBin)))
      (ComputableInPolyTime.snd enc (encList encIntBin))
      (hbabyK.comp (ComputableInPolyTime.fst enc (encList encIntBin))))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.listTakeWithInput hblocks h2r)
  have htree := computableInPolyTime_bgvTreeEvalResidues hd hq hb hℓ hrlk hgs hleaves
  refine (hgd.ite' hzero (hr0.ite' hbase htree)).of_enc_eq fun x => congrArg encCtResidues ?_
  by_cases h1 : d x = 0 ∨ q x = 0 ∨ kOf x = 0
  · rcases h1 with h | h | h
    · simp [bgvPolyEvalBSGSResidues, kOf, h]
    · simp [bgvPolyEvalBSGSResidues, kOf, h]
    · have he : (blocks x)[0]?.getD [] = [] := List.length_eq_zero_iff.mp h
      simp [bgvPolyEvalBSGSResidues, kOf, he]
  · push Not at h1
    by_cases h2 : rOf x = 0 <;>
      simp [bgvPolyEvalBSGSResidues, kOf, rOf, h1.1, h1.2.1, h2]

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
    by simp [bgvPolyEvalBSGSResidues], ?_, ?_,
    bgvPolyEvalBSGSResidues_eq 3 2 1 (fun _ _ => by decide) rlk1 bsgsWitCoeffs ct1⟩
  · rw [hrlk1, hct1]
    decide +kernel
  · rw [hrlk1, hct1, hb1]
    decide +kernel

-- Concrete `≠` guard separations at `q = 0` for `bgvBabyPowersResidues_eq`, `bgvChunkResidues_eq`,
-- `bgvGiantPowersRevResidues_eq`, `bgvTreeEvalResidues_eq`, and `bgvPolyEvalBSGSResidues_eq`.
private example (rlk : KeySwitchKey 1 0 0) (ct : Ciphertext 1 0) :
    bgvBabyPowersResidues 1 0 0 0 0 (kskResidues rlk) (ctResidues ct) ≠
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mulRelin 0 0 rlk x y))
        ⟨0, 1⟩ ct 0).map ctResidues ∧
    bgvChunkResidues 1 0 1 [1] [ctResidues (⟨0, 1⟩ : Ciphertext 1 0)] ≠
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
  · simp [bgvBabyPowersResidues, polyEvalBSGSWith.babyOf, h10]
  · rw [hch1, h10]
    simp [bgvChunkResidues]
  · simp [bgvGiantPowersRevResidues, polyEvalBSGSWith.gs, h10]
  · rw [h10]
    simp [bgvTreeEvalResidues]
  · rw [hr0_rhs, h10]
    simp [bgvPolyEvalBSGSResidues]
  · rw [hr1_rhs, h10]
    simp [bgvPolyEvalBSGSResidues]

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
    rw [bgvTreeEvalResidues, ite_eq_right (by decide)]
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
