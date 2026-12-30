/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Foundations.Data.Polynomial.BSGS
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Shared Native Residue Core for RLWE BSGS Polynomial Evaluation

Provides the scheme-agnostic native residue-list realizations, boundedness invariants, exact
semantic agreement theorems, and uniform `Turing.MultiTapeTM.ComputableInPolyTime` builders for
`Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith` instantiated over `Ciphertext d q` with
componentwise addition, `RLWE.ctScalarMulResidues`, and a scheme-supplied homomorphic
multiplication `mulRes` (used by both
`CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGSNative.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGSNative.lean`):

1. **Block tables and phase operators** (`bsgsCoeffBlocks`, `babyPowersWithResidues`,
   `bsgsChunkResidues`, `giantPowersRevWithResidues`, `treeEvalWithResidues`,
   `polyEvalBSGSWithResidues`): generic realizations mirroring `polyEvalBSGSWith.{babyOf, chunkOf,
   gs, treeOf}` with `padResidues` entry padding, `min k row.length` chunk capping (so `k` stays
   binary `encNat`), and `Turing.MultiTapeTM.pairAdjacent` bottom-up tree layers.
2. **Generic exact agreements and polynomial-time builders**: parameterized over `mul`/`mulRes` and
   the scheme's constant-term unit encoding `oneConst`, reusing `padResidues_bounds` and
   `ctAddResidues_bounds` from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`.

## Scope

This module supplies shared native residue-list BSGS plumbing for RLWE schemes over
`Negacyclic (ZMod q) d`; scheme-specific multiplications (`mulRelin`, `BFV.mul`), unit constants,
`q = 0` collapse branches, `@[fun_prop]` specializations, and concrete witnesses live in each
scheme's `*PolyEvalBSGSNative.lean` module. Noise bounds, CRT slot batching, RNS arithmetic, NTT
optimizations, sampling, and security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.bsgsCoeffBlocks`: canonical `2 ^ r × k` integer block table of `cs : ℕ → ℤ`.
* `Cslib.Crypto.RLWE.babyPowersWithResidues`: generic descending baby-step power table.
* `Cslib.Crypto.RLWE.bsgsChunkResidues`: baby-step linear chunk evaluator via
  `ctScalarMulResidues` and `ctAddResidues`.
* `Cslib.Crypto.RLWE.giantPowersRevWithResidues`: generic ascending giant-step power list.
* `Cslib.Crypto.RLWE.treeEvalWithResidues`: generic bottom-up balanced binary giant-step tree
  evaluator using `pairAdjacent`.
* `Cslib.Crypto.RLWE.polyEvalBSGSWithResidues`: generic end-to-end native BSGS evaluator.

## Main results

* `Cslib.Crypto.RLWE.babyPowersWithResidues_eq`, `Cslib.Crypto.RLWE.bsgsChunkResidues_eq`,
  `Cslib.Crypto.RLWE.giantPowersRevWithResidues_eq`,
  `Cslib.Crypto.RLWE.treeEvalWithResidues_eq`,
  `Cslib.Crypto.RLWE.polyEvalBSGSWithResidues_eq`: generic agreement theorems on canonical residue
  projections.
* `Cslib.Crypto.RLWE.computableInPolyTime_bsgsChunkResidues`: uniform `@[fun_prop]`
  polynomial-time certificate with unary `d` and binary `q`, `k`, `row`, and `baby`.
* `Cslib.Crypto.RLWE.computableInPolyTime_babyPowersWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_giantPowersRevWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_treeEvalWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_polyEvalBSGSWithResidues`: generic polynomial-time
  builders parameterized by the scheme's multiplication and unit-constant certificates.

## References

Background reference only.

* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM Journal on Computing 2(1), pp. 60–66, 1973.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.ForMathlib.Polynomial.BSGS Turing.MultiTapeTM

/-! ### 1. Generic Native BSGS Definitions -/

/-- Canonical `2 ^ r × k` integer coefficient block table of `cs : ℕ → ℤ`, placing
`cs (off * k + j)` at row `off < 2 ^ r`, column `j < k`. -/
@[expose] def bsgsCoeffBlocks (k r : ℕ) (cs : ℕ → ℤ) : List (List ℤ) :=
  List.ofFn fun off : Fin (2 ^ r) => List.ofFn fun j : Fin k => cs (off.val * k + j.val)

/-- Generic native descending table `[ct ^ n, …, ct ^ 1, one']` of baby-step ciphertext powers
realizing `polyEvalBSGSWith.babyOf` using `mulRes` and constant-term unit `oneConst`. Fails closed
to `List.replicate (n + 1) (zero, zero)` when `d = 0` or `q = 0`. -/
@[expose] def babyPowersWithResidues
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (oneConst d q n : ℕ) (ct : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let zero := List.replicate d 0
  if d = 0 || q = 0 then List.replicate (n + 1) (zero, zero)
  else
    let one' : List ℕ × List ℕ := (zero, (oneConst % q) :: List.replicate (d - 1) 0)
    (List.range n).foldl (fun (ih : List (List ℕ × List ℕ)) i =>
      match i with
      | 0 => (padResidues d q ct.1, padResidues d q ct.2) :: ih
      | i' + 1 =>
        let m := (i' + 2) / 2
        let m' := (i' + 2) - m
        mulRes (ih.getD (i' + 1 - m) one') (ih.getD (i' + 1 - m') one') :: ih) [one']

/-- Native baby-step linear chunk evaluator realizing `polyEvalBSGSWith.chunkOf` with
`ctScalarMulResidues`, `ctAddResidues`, and zero ciphertext. Caps the loop at `min k row.length`,
skips zero coefficients, pads read baby-step entries via `padResidues`, and fails closed to
`(List.replicate d 0, List.replicate d 0)` when `d = 0` or `q = 0`. -/
@[expose] def bsgsChunkResidues (d q k : ℕ) (row : List ℤ)
    (baby : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 then zero
  else
    (List.range (min k row.length)).foldl (fun rest j =>
      let c := row.getD j 0
      if c = 0 then rest
      else
        let e := baby.getD (baby.length - 1 - j) zero
        ctAddResidues q rest (ctScalarMulResidues q c (padResidues d q e.1, padResidues d q e.2)))
      zero

/-- Generic native ascending list `[xk, xk ^ 2, …, xk ^ (2 ^ (r - 1))]` of giant-step ciphertext
powers realizing `(polyEvalBSGSWith.gs ...).reverse` using `mulRes`. Fails closed to
`List.replicate r (zero, zero)` when `d = 0` or `q = 0`. -/
@[expose] def giantPowersRevWithResidues
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (d q r : ℕ) (xk : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 then List.replicate r zero
  else
    let xk' := (padResidues d q xk.1, padResidues d q xk.2)
    ((List.range r).foldl (fun (ih : List (List ℕ × List ℕ)) i =>
      match i with
      | 0 => [xk']
      | _ + 1 =>
        let p := ih.headD xk'
        mulRes p p :: ih) []).reverse

/-- Generic native bottom-up balanced binary giant-step tree evaluator realizing
`polyEvalBSGSWith.treeOf` with `ctAddResidues` and `mulRes` via `pairAdjacent`. Fails closed to
`(List.replicate d 0, List.replicate d 0)` when `d = 0` or `q = 0`. -/
@[expose] def treeEvalWithResidues
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (d q : ℕ) (gsRev leaves : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 then zero
  else
    let init := leaves.map fun c => (padResidues d q c.1, padResidues d q c.2)
    (gsRev.foldl (fun (cur : List (List ℕ × List ℕ)) g =>
      pairAdjacent (fun lo hi => ctAddResidues q lo (mulRes g hi)) cur)
      init).getD 0 zero

/-- Generic end-to-end native BSGS polynomial evaluator deriving `k := (blocks.getD 0 []).length`
and `r := blocks.length.size - 1`. Fails closed when `d = 0`, `q = 0`, or `k = 0`; evaluates chunk
`0` when `r = 0`; and evaluates the balanced binary giant-step tree bottom-up when `r ≠ 0`. -/
@[expose] def polyEvalBSGSWithResidues
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (oneConst d q : ℕ) (blocks : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)
  let k := (blocks.getD 0 []).length
  let r := blocks.length.size - 1
  if d = 0 || q = 0 || k = 0 then zero
  else if r = 0 then
    bsgsChunkResidues d q k (blocks.getD 0 [])
      (babyPowersWithResidues mulRes oneConst d q (k - 1) ct)
  else
    let baby := babyPowersWithResidues mulRes oneConst d q k ct
    let gsRev := giantPowersRevWithResidues mulRes d q r (baby.getD 0 zero)
    let leaves := (blocks.take (2 ^ r)).map fun row => bsgsChunkResidues d q k row baby
    treeEvalWithResidues mulRes d q gsRev leaves

/-! ### 2. Generic Exact Semantic Equivalences -/

private theorem dOrQ_false {d q : ℕ} (hd : d ≠ 0) (hq : 0 < q) : (d = 0 || q = 0) = false := by
  simp [hd, hq.ne']

private theorem padCt_ctResidues {d q : ℕ} (ct : Ciphertext d q) :
    (padResidues d q (ctResidues ct).1, padResidues d q (ctResidues ct).2) = ctResidues ct :=
  Prod.ext (padResidues_polyResidues ct.mask.coeffs) (padResidues_polyResidues ct.body.coeffs)

/-- `babyPowersWithResidues` agrees with `(polyEvalBSGSWith.babyOf ...).map ctResidues` whenever
`d ≠ 0 → 0 < q`, given exact `mulRes` and unit-constant agreement. -/
theorem babyPowersWithResidues_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q)
    (mul : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : d ≠ 0 → 0 < q → ∀ x y, mulRes (ctResidues x) (ctResidues y) = ctResidues (mul x y))
    (one : Ciphertext d q) (oneConst : ℕ)
    (hone : d ≠ 0 →
      ctResidues one = (List.replicate d 0, (oneConst % q) :: List.replicate (d - 1) 0))
    (ct : Ciphertext d q) (n : ℕ) :
    babyPowersWithResidues mulRes oneConst d q n (ctResidues ct) =
      (polyEvalBSGSWith.babyOf (fun x y => materializeCiphertext (mul x y)) one ct n).map
        ctResidues := by
  by_cases hd : d = 0
  · subst hd
    rw [babyPowersWithResidues, ite_eq_left (by simp)]
    exact List.ext_getElem (by simp [length_babyTableWith]) fun _ _ _ => by
      simp [ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd).ne'⟩
  rw [babyPowersWithResidues, ite_eq_right (by simp [dOrQ_false hd (hq hd)])]
  dsimp only
  rw [← hone hd]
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
        (fun x y => materializeCiphertext (mul x y)) one ct (n' + 1)
      change mulRes
          ((prev.map ctResidues).getD (n' + 1 - (n' + 2) / 2) (ctResidues one))
          ((prev.map ctResidues).getD (n' + 1 - (n' + 2 - (n' + 2) / 2)) (ctResidues one)) ::
        prev.map ctResidues =
        ctResidues (materializeCiphertext (mul
          (prev.getD (n' + 1 - (n' + 2) / 2) one)
          (prev.getD (n' + 1 - (n' + 2 - (n' + 2) / 2)) one))) :: prev.map ctResidues
      rw [List.getD_map, List.getD_map, hmul hd (hq hd), materializeCiphertext_eq]

/-- `bsgsChunkResidues` agrees with `ctResidues (polyEvalBSGSWith.chunkOf ...)` on canonical
residue projections for all `d, q, m : ℕ` with `d ≠ 0 → m ≠ 0 → 0 < q`. -/
theorem bsgsChunkResidues_eq {d q : ℕ} (cs : ℕ → ℤ) (baby : List (Ciphertext d q)) (base m : ℕ)
    (hq : d ≠ 0 → m ≠ 0 → 0 < q) :
    bsgsChunkResidues d q m (List.ofFn fun j : Fin m => cs (base + j.val)) (baby.map ctResidues) =
      ctResidues (polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        (fun (c : ℤ) ct => (c : ZMod q) • ct) 0 cs baby base m) := by
  by_cases hd : d = 0
  · subst hd
    rw [bsgsChunkResidues, ite_eq_left (by simp)]
    simp [ctResidues, polyResidues]
  by_cases hm : m = 0
  · subst hm
    simp [bsgsChunkResidues, polyEvalBSGSWith.chunkOf, ctResidues_zero]
  have : NeZero q := ⟨(hq hd hm).ne'⟩
  rw [bsgsChunkResidues, ite_eq_right (by simp [dOrQ_false hd (hq hd hm)])]
  dsimp only
  rw [← ctResidues_zero (d := d) (q := q), List.length_map, List.length_ofFn, min_self]
  suffices h : ∀ n ≤ m, (List.range n).foldl (fun rest j =>
      let c := (List.ofFn fun j : Fin m => cs (base + j.val)).getD j 0
      if c = 0 then rest
      else
        let e := (baby.map ctResidues).getD (baby.length - 1 - j) (ctResidues 0)
        ctAddResidues q rest (ctScalarMulResidues q c (padResidues d q e.1, padResidues d q e.2)))
      (ctResidues (0 : Ciphertext d q)) =
      ctResidues (polyEvalBSGSWith.chunkOf (fun x y => materializeCiphertext (x + y))
        (fun (c : ℤ) ct => (c : ZMod q) • ct) 0 cs baby base n) from h m le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    simp only [polyEvalBSGSWith.chunkOf, List.getD_ofFn_of_lt _ (by omega : n < m) _,
      List.getD_map, padCt_ctResidues]
    split_ifs
    · rfl
    · rw [ctScalarMulResidues_eq, ctAddResidues_eq, materializeCiphertext_eq]

/-- `giantPowersRevWithResidues` agrees with `((polyEvalBSGSWith.gs ...).map ctResidues).reverse`
whenever `d ≠ 0 → r ≠ 0 → 0 < q`, given exact `mulRes` agreement. -/
theorem giantPowersRevWithResidues_eq {d q : ℕ} (r : ℕ) (hq : d ≠ 0 → r ≠ 0 → 0 < q)
    (mul : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : d ≠ 0 → 0 < q → ∀ x y, mulRes (ctResidues x) (ctResidues y) = ctResidues (mul x y))
    (xk : Ciphertext d q) :
    giantPowersRevWithResidues mulRes d q r (ctResidues xk) =
      ((polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mul x y))
        xk r).map ctResidues).reverse := by
  by_cases hd : d = 0
  · subst hd
    rw [giantPowersRevWithResidues, ite_eq_left (by simp)]
    exact List.ext_getElem (by simp [length_giantTableWith]) fun _ _ _ => by
      simp [ctResidues, polyResidues]
  by_cases hr : r = 0
  · subst hr
    simp [giantPowersRevWithResidues, polyEvalBSGSWith.gs]
  have : NeZero q := ⟨(hq hd hr).ne'⟩
  rw [giantPowersRevWithResidues, ite_eq_right (by simp [dOrQ_false hd (hq hd hr)])]
  dsimp only
  rw [padCt_ctResidues]
  refine congrArg List.reverse ?_
  suffices ∀ m, (List.range m).foldl (fun (ih : List (List ℕ × List ℕ)) i =>
      match i with
      | 0 => [ctResidues xk]
      | _ + 1 =>
        let p := ih.headD (ctResidues xk)
        mulRes p p :: ih) [] =
      (polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mul x y)) xk m).map ctResidues from
    this r
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases m with
    | zero => rfl
    | succ m' =>
      set prev := polyEvalBSGSWith.gs (fun x y => materializeCiphertext (mul x y)) xk (m' + 1)
      have hhead : (prev.map ctResidues).headD (ctResidues xk) =
          ctResidues (prev.headD xk) := by
        cases prev <;> rfl
      change mulRes
          ((prev.map ctResidues).headD (ctResidues xk))
          ((prev.map ctResidues).headD (ctResidues xk)) :: prev.map ctResidues =
        ctResidues (materializeCiphertext (mul (prev.headD xk) (prev.headD xk))) ::
          prev.map ctResidues
      rw [hhead, hmul hd (hq hd hr), materializeCiphertext_eq]

/-- `treeEvalWithResidues` agrees with `ctResidues (polyEvalBSGSWith.treeOf ...)` whenever
`d ≠ 0 → 0 < q` and `d ≠ 0 → r' ≠ 0 → gs ≠ []`, given exact `mulRes` agreement. -/
theorem treeEvalWithResidues_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q)
    (mul : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : d ≠ 0 → 0 < q → ∀ x y, mulRes (ctResidues x) (ctResidues y) = ctResidues (mul x y))
    (chunk : ℕ → Ciphertext d q) (gs : List (Ciphertext d q)) (s r' offset : ℕ)
    (hgs : d ≠ 0 → r' ≠ 0 → gs ≠ []) :
    treeEvalWithResidues mulRes d q
      ((List.range r').map fun u => ctResidues (gs.getD (gs.length - 1 - (s + u)) 0))
      (List.ofFn fun i : Fin (2 ^ r') => ctResidues
        (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
          (fun x y => materializeCiphertext (mul x y))
          chunk gs s (offset + i.val * 2 ^ s))) =
      ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mul x y))
        chunk gs (s + r') offset) := by
  by_cases hd : d = 0
  · subst hd
    rw [treeEvalWithResidues, ite_eq_left (by simp)]
    simp [ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd).ne'⟩
  rw [treeEvalWithResidues, ite_eq_right (by simp [dOrQ_false hd (hq hd)])]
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
    rw [hrange, List.foldl_cons, pairAdjacent_ofFn _ (pow_succ' 2 r')]
    have hstep_eq :
        (List.ofFn fun i : Fin (2 ^ r') => ctAddResidues q
          (ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
            (fun x y => materializeCiphertext (mul x y))
            chunk gs s (offset + 2 * i.val * 2 ^ s)))
          (mulRes (ctResidues (gs.getD (gs.length - 1 - s) 0))
            (ctResidues (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
              (fun x y => materializeCiphertext (mul x y))
              chunk gs s (offset + (2 * i.val + 1) * 2 ^ s))))) =
        List.ofFn fun i : Fin (2 ^ r') => ctResidues
          (polyEvalBSGSWith.treeOf (fun x y => materializeCiphertext (x + y))
            (fun x y => materializeCiphertext (mul x y))
            chunk gs (s + 1) (offset + i.val * 2 ^ (s + 1))) :=
      congrArg List.ofFn <| funext fun i => by
        simp only [hmul hd (hq hd), ctAddResidues_eq, materializeCiphertext_eq,
          polyEvalBSGSWith.treeOf]
        rw [show offset + 2 * i.val * 2 ^ s = offset + i.val * 2 ^ (s + 1) by ring,
          show offset + (2 * i.val + 1) * 2 ^ s = offset + i.val * 2 ^ (s + 1) + 2 ^ s by ring,
          List.getD_congr_default (l := gs) (i := gs.length - 1 - s) (by omega) 0 _]
    rw [hstep_eq]
    simpa only [show s + 1 + r' = s + (r' + 1) by omega] using
      ih (s + 1) (fun hd' _ => hgs hd' (Nat.succ_ne_zero r'))

/-- `polyEvalBSGSWithResidues` agrees with `ctResidues (polyEvalBSGSWith ...)` whenever
`d ≠ 0 → k ≠ 0 → 0 < q`, given exact `mulRes` and unit-constant agreement. -/
theorem polyEvalBSGSWithResidues_eq {d q : ℕ} (k r : ℕ) (hq : d ≠ 0 → k ≠ 0 → 0 < q)
    (mul : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : d ≠ 0 → 0 < q → ∀ x y, mulRes (ctResidues x) (ctResidues y) = ctResidues (mul x y))
    (one : Ciphertext d q) (oneConst : ℕ)
    (hone : d ≠ 0 →
      ctResidues one = (List.replicate d 0, (oneConst % q) :: List.replicate (d - 1) 0))
    (cs : ℕ → ℤ) (ct : Ciphertext d q) :
    polyEvalBSGSWithResidues mulRes oneConst d q (bsgsCoeffBlocks k r cs) (ctResidues ct) =
      ctResidues (polyEvalBSGSWith
        (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mul x y))
        (fun (c : ℤ) ct => (c : ZMod q) • ct) 0 one k r cs ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [polyEvalBSGSWithResidues, ctResidues, polyResidues]
  by_cases hk : k = 0
  · subst hk
    simp [polyEvalBSGSWithResidues, polyEvalBSGSWith, ctResidues_zero, bsgsCoeffBlocks]
  have hqpos : 0 < q := hq hd hk
  let : NeZero q := ⟨hqpos.ne'⟩
  have hlen_bl : (bsgsCoeffBlocks k r cs).length = 2 ^ r := by simp [bsgsCoeffBlocks]
  rw [polyEvalBSGSWithResidues]
  dsimp only
  rw [show (bsgsCoeffBlocks k r cs).length.size - 1 = r by
      rw [hlen_bl, ← Nat.log2_eq_size_sub_one, Nat.log2_two_pow],
    show ((bsgsCoeffBlocks k r cs).getD 0 []).length = k by simp [bsgsCoeffBlocks],
    ite_eq_right (by simp [hd, hqpos.ne', hk])]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, polyEvalBSGSWith, hk]
    rw [babyPowersWithResidues_eq (fun _ => hqpos) mul mulRes hmul one oneConst hone ct (k - 1),
      bsgsCoeffBlocks, List.getD_ofFn_of_lt _ (by decide : 0 < 2 ^ 0) _]
    simpa only [zero_mul] using bsgsChunkResidues_eq cs _ 0 k (fun _ _ => hqpos)
  simp only [hr0, ↓reduceIte, polyEvalBSGSWith, hk]
  set mulM := fun x y : Ciphertext d q => materializeCiphertext (mul x y)
  set addM := fun x y : Ciphertext d q => materializeCiphertext (x + y)
  set baby := polyEvalBSGSWith.babyOf mulM one ct k
  set xk := baby.getD 0 one
  set gs := polyEvalBSGSWith.gs mulM xk r
  set ch := fun off => polyEvalBSGSWith.chunkOf addM (fun (c : ℤ) ct => (c : ZMod q) • ct)
    0 cs baby (off * k) k
  have hlen_gs : gs.length = r := length_giantTableWith mulM xk r
  have hxk : (baby.map ctResidues).getD 0 (ctResidues (0 : Ciphertext d q)) = ctResidues xk := by
    have hbl : baby.length = k + 1 := length_babyTableWith mulM one ct k
    cases hbc : baby <;> simp_all [xk]
  have hgs_rev : giantPowersRevWithResidues mulRes d q r (ctResidues xk) =
      (List.range r).map fun u => ctResidues (gs.getD (gs.length - 1 - (0 + u)) 0) := by
    rw [giantPowersRevWithResidues_eq r (fun _ _ => hqpos) mul mulRes hmul xk]
    refine List.ext_getElem (by simpa [hlen_gs]) fun u hu _ => ?_
    have hur : u < r := hlen_gs ▸ (by simpa using hu)
    simp only [List.getElem_reverse, List.length_map, hlen_gs, List.getElem_map, List.getElem_range,
      zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show r - 1 - u < gs.length by omega), Option.getD_some]
    exact congrArg ctResidues (by
      congr 1
      exact congrArg (· - 1 - u) hlen_gs)
  have hleaves : ((bsgsCoeffBlocks k r cs).take (2 ^ r)).map
      (fun row => bsgsChunkResidues d q k row (baby.map ctResidues)) =
      List.ofFn fun i : Fin (2 ^ r) =>
        ctResidues (polyEvalBSGSWith.treeOf addM mulM ch gs 0 (0 + i.val * 2 ^ 0)) := by
    rw [List.take_of_length_le hlen_bl.le, bsgsCoeffBlocks, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    change bsgsChunkResidues d q k _ (baby.map ctResidues) = ctResidues (ch (0 + i.val * 2 ^ 0))
    simpa only [ch, zero_add, pow_zero, mul_one] using
      bsgsChunkResidues_eq cs baby (i.val * k) k (fun _ _ => hqpos)
  rw [babyPowersWithResidues_eq (fun _ => hqpos) mul mulRes hmul one oneConst hone ct k,
    ← ctResidues_zero (d := d) (q := q), hxk, hgs_rev, hleaves]
  simpa only [zero_add] using treeEvalWithResidues_eq (fun _ => hqpos) mul mulRes hmul
    ch gs 0 r 0 (fun _ hr => List.ne_nil_of_length_pos (hlen_gs ▸ Nat.pos_of_ne_zero hr))

/-! ### 3. Boundedness Invariants and Generic Polynomial-Time Builders -/

private def CtBounded (d q : ℕ) (ct : List ℕ × List ℕ) : Prop :=
  ct.1.length ≤ d ∧ ct.2.length ≤ d ∧ (∀ v ∈ ct.1, v < q) ∧ (∀ v ∈ ct.2, v < q)

private theorem ctBounded_const_head (d q c : ℕ) (hd : d ≠ 0) (hq : 0 < q) :
    CtBounded d q (List.replicate d 0, (c % q) :: List.replicate (d - 1) 0) :=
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

private theorem padCt_bounded (d q : ℕ) (hq : 0 < q) (ct : List ℕ × List ℕ) :
    CtBounded d q (padResidues d q ct.1, padResidues d q ct.2) :=
  ⟨(padResidues_bounds d q (fun _ => hq.ne') ct.1).1,
    (padResidues_bounds d q (fun _ => hq.ne') ct.2).1,
    (padResidues_bounds d q (fun _ => hq.ne') ct.1).2,
    (padResidues_bounds d q (fun _ => hq.ne') ct.2).2⟩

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

/-- Generic uniform polynomial-time builder for `babyPowersWithResidues`. -/
theorem computableInPolyTime_babyPowersWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q n oneConst : α → ℕ} {ct : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (honeC : ComputableInPolyTime oneConst enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hmul_ppt : ∀ {γ : Type} {encG : γ ↪ List Bool} {f : γ → α} {c₁ c₂ : γ → List ℕ × List ℕ},
      ComputableInPolyTime f encG enc →
      ComputableInPolyTime c₁ encG encCtResidues →
      ComputableInPolyTime c₂ encG encCtResidues →
      ComputableInPolyTime (fun z => mulRes (f z) (c₁ z) (c₂ z)) encG encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, d x ≠ 0 → q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ v ∈ (mulRes x c₁ c₂).1, v < q x) ∧ (∀ v ∈ (mulRes x c₁ c₂).2, v < q x)) :
    ComputableInPolyTime
      (fun x => babyPowersWithResidues (mulRes x) (oneConst x) (d x) (q x) (n x) (ct x))
      enc (encList encCtResidues) := by
  let oneOf (x : α) : List ℕ × List ℕ :=
    (List.replicate (d x) 0, (oneConst x % q x) :: List.replicate (d x - 1) 0)
  let stepFn (x : α) (ih : List (List ℕ × List ℕ)) (i : ℕ) :=
    match i with
    | 0 => (padResidues (d x) (q x) (ct x).1, padResidues (d x) (q x) (ct x).2) :: ih
    | i' + 1 =>
      let m := (i' + 2) / 2
      let m' := (i' + 2) - m
      mulRes x (ih.getD (i' + 1 - m) (oneOf x)) (ih.getD (i' + 1 - m') (oneOf x)) :: ih
  have hone : ComputableInPolyTime oneOf enc encCtResidues := by realize_ppt [oneOf]
  let encS := encProd (encProd enc (encList encCtResidues)) encUnary
  have hpx : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × ℕ => p.1.1) encS enc :=
    (ComputableInPolyTime.fst enc (encList encCtResidues)).comp
      (ComputableInPolyTime.fst _ encUnary)
  have hpih := (ComputableInPolyTime.snd enc (encList encCtResidues)).comp
    (ComputableInPolyTime.fst _ encUnary)
  have hstepG : ComputableInPolyTime
      (fun p : (α × List (List ℕ × List ℕ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      encS (encList encCtResidues) := by
    have hidx (sub : ℕ → ℕ) (hsub : ComputableInPolyTime
        (fun p : (α × List (List ℕ × List ℕ)) × ℕ => sub p.2) encS encUnary) :=
      ComputableInPolyTime.listGetD_dyn hpih hsub (hone.comp hpx)
    have h0 := (ComputableInPolyTime.cons encCtResidues).comp
      ((computableInPolyTime_padCt (hd.comp hpx) (hq.comp hpx) (hct.comp hpx)).prod hpih)
    have hm1 := hidx (fun i => i - (i + 1) / 2) (by realize_ppt)
    have hm2 := hidx (fun i => i - (i + 1 - (i + 1) / 2)) (by realize_ppt)
    have hs := (ComputableInPolyTime.cons encCtResidues).comp ((hmul_ppt hpx hm1 hm2).prod hpih)
    have hp0 : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × ℕ =>
        decide (p.2 = 0)) encS encBool := by realize_ppt
    exact (hp0.ite' h0 hs).of_enc_eq fun ⟨⟨_, _⟩, i⟩ =>
      congrArg (encList encCtResidues) <| by cases i <;> rfl
  have hcap := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 1))
  exact (computableInPolyTime_ctListFold hd hq hcap (ComputableInPolyTime.unary_range' hn)
    (show ComputableInPolyTime
        (fun x => List.replicate (n x + 1) (List.replicate (d x) 0, List.replicate (d x) 0))
        enc (encList encCtResidues) from by realize_ppt)
    ((ComputableInPolyTime.cons encCtResidues).comp (hone.prod
      (ComputableInPolyTime.const []))) hstepG (fun _ pre k => k = pre.length + 1)
    (fun _ _ _ => rfl)
    (fun x hd0 hq0 c hc =>
      (List.mem_singleton.mp hc) ▸ ctBounded_const_head (d x) (q x) (oneConst x) hd0
        (Nat.pos_of_ne_zero hq0))
    (fun _ _ _ i _ _ _ hlen => by cases i <;> simp [stepFn, hlen])
    (fun x _ i hd0 hq0 _ hbd c hc => by
      have hqpos := Nat.pos_of_ne_zero hq0
      cases i with
      | zero => exact (List.mem_cons.mp hc).elim (fun h => h ▸ padCt_bounded _ _ hqpos _) (hbd c)
      | succ _ =>
        exact (List.mem_cons.mp hc).elim (fun h => h ▸ hmul_bd x _ _ hd0 hq0) (hbd c))
    (fun x pre _ hpre hlen => hlen.symm ▸ Nat.succ_le_succ
      (by simpa only [List.length_range] using hpre.length_le))).of_enc_eq fun _ => rfl

/-- `bsgsChunkResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `k`,
`row`, and `baby`. -/
@[fun_prop]
theorem computableInPolyTime_bsgsChunkResidues {α : Type} {enc : α ↪ List Bool}
    {d q k : α → ℕ} {row : α → List ℤ} {baby : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hrow : ComputableInPolyTime row enc (encList encIntBin))
    (hbaby : ComputableInPolyTime baby enc (encList encCtResidues)) :
    ComputableInPolyTime (fun x => bsgsChunkResidues (d x) (q x) (k x) (row x) (baby x))
      enc encCtResidues := by
  let zeroOf (x : α) : List ℕ × List ℕ := (List.replicate (d x) 0, List.replicate (d x) 0)
  let stepG (x : α) (rest : List ℕ × List ℕ) (j : ℕ) : List ℕ × List ℕ :=
    if d x = 0 || q x = 0 then zeroOf x
    else if (row x).getD j 0 = 0 then rest
    else
      let e := (baby x).getD ((baby x).length - 1 - j) (zeroOf x)
      ctAddResidues (q x) rest
        (ctScalarMulResidues (q x) ((row x).getD j 0)
          (padResidues (d x) (q x) e.1, padResidues (d x) (q x) e.2))
  have hzero := computableInPolyTime_ctZero hd
  let encS := encProd (encProd enc encCtResidues) encUnary
  have hstepG : ComputableInPolyTime
      (fun p : (α × (List ℕ × List ℕ)) × ℕ => stepG p.1.1 p.1.2 p.2) encS encCtResidues := by
    have he := ComputableInPolyTime.listGetD_dyn (encIn := encS) (encA := encCtResidues)
      (list := fun a => baby a.1.1) (index := fun a => (baby a.1.1).length - 1 - a.2)
      (fallback := fun a => zeroOf a.1.1)
      (by realize_ppt) (by realize_ppt) (by realize_ppt [zeroOf])
    have hc := ComputableInPolyTime.listGetD_dyn (encIn := encS) (encA := encIntBin)
      (list := fun a => row a.1.1) (index := fun a => a.2) (fallback := fun _ => 0)
      (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const 0)
    realize_ppt [stepG, zeroOf]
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
        simp only [stepG, hg.1, hg.2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact hacc
        · have hl : acc.1.length ≤ d x ∧ acc.2.length ≤ d x :=
            hacc.elim (fun h => h ▸ ⟨by simp [zeroOf], by simp [zeroOf]⟩) fun ⟨_, h⟩ => ⟨h.1, h.2.1⟩
          exact Or.inr ⟨hqpos, ctAddResidues_bounds (d x) (q x) (fun _ => hqpos.ne') _ _ hl⟩)
    (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
    (by
      have hdn : PolyBounded (fun x => (enc x).length) d := by
        simpa [encUnary_apply] using hd.polyBounded_length
      growth_poly [hdn, hq.polyBounded_length])
    (fun x acc hacc => hacc.elim (fun h => by
      subst h
      have hz := length_encList_le_mul encNat (show (List.replicate (d x) 0).length ≤ d x by simp)
        fun _ hr => List.eq_of_mem_replicate hr ▸ length_encNat_mono (Nat.zero_le (q x))
      simp only [encCtResidues, zeroOf, encProd_apply, List.length_append]
      linarith [length_delimit (encList encNat (List.replicate (d x) 0))])
      fun ⟨_, hbd⟩ => encCtResidues_length_le_of_bounds (d x) (q x) acc hbd)
  refine ((computableInPolyTime_dOrQGuard hd hq).ite' hzero hfold).of_enc_eq fun x =>
    congrArg encCtResidues <| by
      by_cases hg : d x = 0 ∨ q x = 0
      · rcases hg with h | h <;> simp [bsgsChunkResidues, h]
      · push Not at hg
        simp [bsgsChunkResidues, hg.1, hg.2, stepG, zeroOf]

/-- Generic uniform polynomial-time builder for `giantPowersRevWithResidues`. -/
theorem computableInPolyTime_giantPowersRevWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q r : α → ℕ} {xk : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hr : ComputableInPolyTime r enc encUnary)
    (hxk : ComputableInPolyTime xk enc encCtResidues)
    (hmul_ppt : ∀ {γ : Type} {encG : γ ↪ List Bool} {f : γ → α} {c₁ c₂ : γ → List ℕ × List ℕ},
      ComputableInPolyTime f encG enc →
      ComputableInPolyTime c₁ encG encCtResidues →
      ComputableInPolyTime c₂ encG encCtResidues →
      ComputableInPolyTime (fun z => mulRes (f z) (c₁ z) (c₂ z)) encG encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, d x ≠ 0 → q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ v ∈ (mulRes x c₁ c₂).1, v < q x) ∧ (∀ v ∈ (mulRes x c₁ c₂).2, v < q x)) :
    ComputableInPolyTime
      (fun x => giantPowersRevWithResidues (mulRes x) (d x) (q x) (r x) (xk x))
      enc (encList encCtResidues) := by
  let xkOf (x : α) := (padResidues (d x) (q x) (xk x).1, padResidues (d x) (q x) (xk x).2)
  let stepFn (x : α) (ih : List (List ℕ × List ℕ)) (i : ℕ) :=
    match i with
    | 0 => [xkOf x]
    | _ + 1 =>
      let p := ih.headD (xkOf x)
      mulRes x p p :: ih
  have hxk' := computableInPolyTime_padCt hd hq hxk
  have hpv := ComputableInPolyTime.listHeadDWithInput
    ((ComputableInPolyTime.snd enc (encList encCtResidues)).comp
      (ComputableInPolyTime.fst _ encUnary))
    (hxk'.comp ((ComputableInPolyTime.fst enc (encList encCtResidues)).comp
      (ComputableInPolyTime.fst _ encUnary)))
  have hstepG : ComputableInPolyTime
      (fun p : (α × List (List ℕ × List ℕ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encList encCtResidues)) encUnary) (encList encCtResidues) := by
    let pfx := (ComputableInPolyTime.fst enc (encList encCtResidues)).comp
      (ComputableInPolyTime.fst _ encUnary)
    let pih := (ComputableInPolyTime.snd enc (encList encCtResidues)).comp
      (ComputableInPolyTime.fst _ encUnary)
    have hp0 : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × ℕ =>
        decide (p.2 = 0)) (encProd (encProd enc (encList encCtResidues)) encUnary) encBool := by
      realize_ppt
    have h0 := (ComputableInPolyTime.cons encCtResidues).comp
      ((hxk'.comp pfx).prod (ComputableInPolyTime.const []))
    have hs := (ComputableInPolyTime.cons encCtResidues).comp
      ((hmul_ppt pfx hpv hpv).prod pih)
    exact (hp0.ite' h0 hs).of_enc_eq fun ⟨⟨_, _⟩, i⟩ =>
      congrArg (encList encCtResidues) <| by cases i <;> rfl
  have hfold := computableInPolyTime_ctListFold hd hq hr (ComputableInPolyTime.unary_range' hr)
    (show ComputableInPolyTime
        (fun x => List.replicate (r x) (List.replicate (d x) 0, List.replicate (d x) 0))
        enc (encList encCtResidues) from by realize_ppt)
    (ComputableInPolyTime.const []) hstepG (fun _ pre k => k ≤ pre.length)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ hc => by simp at hc)
    (fun _ _ _ i _ _ _ hlen => by
      cases i with
      | zero => simp [stepFn]
      | succ _ =>
        simp only [stepFn, List.length_cons, List.length_append]
        omega)
    (fun x _ i hd0 hq0 _ hbd c hc => by
      have hqpos := Nat.pos_of_ne_zero hq0
      cases i with
      | zero => exact (List.mem_singleton.mp hc) ▸ padCt_bounded _ _ hqpos _
      | succ _ =>
        exact (List.mem_cons.mp hc).elim (fun h => h ▸ hmul_bd x _ _ hd0 hq0) (hbd c))
    (fun _ pre _ hpre hlen => hlen.trans (by simpa only [List.length_range] using hpre.length_le))
  refine ((ComputableInPolyTime.listReverse encCtResidues).comp hfold).of_enc_eq fun x =>
    congrArg (encList encCtResidues) ?_
  by_cases h : d x = 0 ∨ q x = 0
  · rcases h with h | h <;> simp [giantPowersRevWithResidues, h]
  · push Not at h
    simp [giantPowersRevWithResidues, h.1, h.2, stepFn, xkOf]

/-- Generic uniform polynomial-time builder for `treeEvalWithResidues`. -/
theorem computableInPolyTime_treeEvalWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {gsRev leaves : α → List (List ℕ × List ℕ)}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hgs : ComputableInPolyTime gsRev enc (encList encCtResidues))
    (hleaves : ComputableInPolyTime leaves enc (encList encCtResidues))
    (hmul_ppt : ∀ {γ : Type} {encG : γ ↪ List Bool} {f : γ → α} {c₁ c₂ : γ → List ℕ × List ℕ},
      ComputableInPolyTime f encG enc →
      ComputableInPolyTime c₁ encG encCtResidues →
      ComputableInPolyTime c₂ encG encCtResidues →
      ComputableInPolyTime (fun z => mulRes (f z) (c₁ z) (c₂ z)) encG encCtResidues) :
    ComputableInPolyTime
      (fun x => treeEvalWithResidues (mulRes x) (d x) (q x) (gsRev x) (leaves x))
      enc encCtResidues := by
  let f (par : α × (List ℕ × List ℕ)) (lo hi : List ℕ × List ℕ) : List ℕ × List ℕ :=
    ctAddResidues (q par.1) lo (mulRes par.1 par.2 hi)
  have hzero := computableInPolyTime_ctZero hd
  have hinit := ComputableInPolyTime.mapWith
    (computableInPolyTime_padCt (hd.comp (ComputableInPolyTime.fst _ _))
      (hq.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    ComputableInPolyTime.id' hleaves
  have hstepF : ComputableInPolyTime
      (fun p : ((α × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        f p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd enc encCtResidues) encCtResidues) encCtResidues)
      encCtResidues := by
    let encF := encProd (encProd (encProd enc encCtResidues) encCtResidues) encCtResidues
    have hp1 : ComputableInPolyTime
        (fun p : ((α × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) => p.1.1.1)
        encF enc := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun p : ((α × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) => p.1.1.2)
        encF encCtResidues := by fun_prop
    have hlo : ComputableInPolyTime
        (fun p : ((α × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) => p.1.2)
        encF encCtResidues := by fun_prop
    have hhi : ComputableInPolyTime
        (fun p : ((α × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) => p.2)
        encF encCtResidues := by fun_prop
    exact computableInPolyTime_ctAddResidues (hq.comp hp1) hlo (hmul_ppt hp1 hp2 hhi)
  have hstepT : ComputableInPolyTime
      (fun p : (α × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        pairAdjacent (f (p.1.1, p.2)) p.1.2)
      (encProd (encProd enc (encList encCtResidues)) encCtResidues) (encList encCtResidues) :=
    (ComputableInPolyTime.pairAdjacentWith hstepF).comp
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
      obtain ⟨lo, hlo, hi, _, rfl⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args cur).2 c hc
      have hl := hbd lo hlo
      exact ctAddResidues_bounds (d x) (q x) (fun _ => hq0) lo (mulRes x g hi) ⟨hl.1, hl.2.1⟩)
    (fun _ _ _ _ h => h)
  refine (ComputableInPolyTime.listGetD_dyn hfoldT (ComputableInPolyTime.const 0) hzero).of_enc_eq
    fun x => congrArg encCtResidues ?_
  by_cases hg : d x = 0 ∨ q x = 0
  · rcases hg with h | h <;> simp [treeEvalWithResidues, h]
  · push Not at hg
    simp [treeEvalWithResidues, hg.1, hg.2]

/-- Generic uniform polynomial-time builder for `polyEvalBSGSWithResidues` (only `d` is unary;
`q`, `oneConst`, `blocks`, and `ct` are binary). -/
theorem computableInPolyTime_polyEvalBSGSWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q oneConst : α → ℕ} {blocks : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (honeC : ComputableInPolyTime oneConst enc encNat)
    (hblocks : ComputableInPolyTime blocks enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hmul_ppt : ∀ {γ : Type} {encG : γ ↪ List Bool} {f : γ → α} {c₁ c₂ : γ → List ℕ × List ℕ},
      ComputableInPolyTime f encG enc →
      ComputableInPolyTime c₁ encG encCtResidues →
      ComputableInPolyTime c₂ encG encCtResidues →
      ComputableInPolyTime (fun z => mulRes (f z) (c₁ z) (c₂ z)) encG encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, d x ≠ 0 → q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
      (∀ v ∈ (mulRes x c₁ c₂).1, v < q x) ∧ (∀ v ∈ (mulRes x c₁ c₂).2, v < q x)) :
    ComputableInPolyTime
      (fun x => polyEvalBSGSWithResidues (mulRes x) (oneConst x) (d x) (q x) (blocks x) (ct x))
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
  have hbaby0 := computableInPolyTime_babyPowersWithResidues hd hq
    (ComputableInPolyTime.unary_sub.comp (hk.prod (ComputableInPolyTime.const 1)))
    honeC hct hmul_ppt hmul_bd
  have hbase := computableInPolyTime_bsgsChunkResidues hd hq hkB
    (ComputableInPolyTime.listGetDWithInput hblocks (ComputableInPolyTime.const 0) []) hbaby0
  have hbabyK := computableInPolyTime_babyPowersWithResidues hd hq hk honeC hct hmul_ppt hmul_bd
  have hgs := computableInPolyTime_giantPowersRevWithResidues hd hq hr
    (ComputableInPolyTime.listGetD_dyn hbabyK (ComputableInPolyTime.const 0) hzero)
    hmul_ppt hmul_bd
  have hleaves := ComputableInPolyTime.mapWith
    (computableInPolyTime_bsgsChunkResidues
      (hd.comp (ComputableInPolyTime.fst enc (encList encIntBin)))
      (hq.comp (ComputableInPolyTime.fst enc (encList encIntBin)))
      (hkB.comp (ComputableInPolyTime.fst enc (encList encIntBin)))
      (ComputableInPolyTime.snd enc (encList encIntBin))
      (hbabyK.comp (ComputableInPolyTime.fst enc (encList encIntBin))))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.listTakeWithInput hblocks h2r)
  have htree := computableInPolyTime_treeEvalWithResidues hd hq hgs hleaves hmul_ppt
  refine (hgd.ite' hzero (hr0.ite' hbase htree)).of_enc_eq fun x => congrArg encCtResidues ?_
  by_cases h1 : d x = 0 ∨ q x = 0 ∨ kOf x = 0
  · rcases h1 with h | h | h
    · simp [polyEvalBSGSWithResidues, kOf, h]
    · simp [polyEvalBSGSWithResidues, kOf, h]
    · have he : (blocks x)[0]?.getD [] = [] := List.length_eq_zero_iff.mp h
      simp [polyEvalBSGSWithResidues, kOf, he]
  · push Not at h1
    by_cases h2 : rOf x = 0 <;>
      simp [polyEvalBSGSWithResidues, kOf, rOf, h1.1, h1.2.1, h2]

end Cslib.Crypto.RLWE
