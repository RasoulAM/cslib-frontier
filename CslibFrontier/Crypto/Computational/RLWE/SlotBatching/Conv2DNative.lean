/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2D

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Packed Homomorphic 2D Convolution

Provides a full-input polynomial-time native `List ℕ` realization, exact semantic equivalence, and
a uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witness for the depth-0 packed
2D zero-padded cross-correlation `slotConv2D` in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2D.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean` and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [SmartVercauteren2014]):

1. **Native 2D cross-correlation (`slotConv2DResidues`)**: returns the zero residue pair when
   `q = 0`, and otherwise folds over active offsets `(dr, dc)` with `dr < H ∧ dc < W` (deriving
   `kH := min rotKeys.length masks.length` and per-row `kW` from list lengths) using
   `rotStepResidues`, modulo-`q` reduced integer masks, `ctMulConstResidues`, and
   `ctAddResidues q`.
2. **Exact agreement (`slotConv2DResidues_eq`)**: certifies agreement with `slotConv2D` on
   canonical residue projections under `slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q` (all four
   empty-active corners `kH = 0`, `kW = 0`, `H = 0`, `W = 0` agree even at `q = 0`).
3. **Uniform polynomial-time witness (`computableInPolyTime_slotConv2DResidues`)**: encodes only
   ring degree `d` in unary `encUnary`, with `q`, `b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, and `ct`
   all encoded in binary.

## Scope

This module supplies native residue-list arithmetic and a uniform polynomial-time Turing machine
witness reusing `encCtResidues`, `encKeySwitchKeyResidues`, and `encIntPolyList` directly (with
no new encoding abbreviations). Only ring degree `d` uses unary `encUnary`; `q`, `b`, `ℓ`, `H`, `W`,
rotation keys, integer masks, and ciphertexts use binary encodings. Noise bounds, CRT slot
encoding/decoding, and security reductions belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotConv2DResidues`: native residue-list realization of
  `slotConv2D` (returning `(List.replicate d 0, List.replicate d 0)` when `q = 0`).

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.slotConv2DResidues_eq`: exact agreement between
  `slotConv2DResidues` and `slotConv2D` on canonical residue projections under
  `slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotConv2DResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witness with unary `d` and binary `q`, `b`, `ℓ`,
  `H`, `W`, `rotKeys`, `masks`, and `ct`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417,
  pp. 850–867, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Packed 2D Convolution -/

/-- Native residue-list realization of `slotConv2D`. Returns the length-`d` zero ciphertext
residue pair when `q = 0`; otherwise derives `kH := min rotKeys.length masks.length` and per-row
`kW` from list lengths and folds active offsets `(dr, dc)` with `dr < H ∧ dc < W` via
`rotStepResidues`, modulo-`q` reduced masks, `ctMulConstResidues`, and `ctAddResidues q`. -/
@[expose] def slotConv2DResidues (d q b ℓ H W : ℕ)
    (rotKeys : List (List (List (List ℕ × List ℕ))))
    (masks : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  if q = 0 then zero
  else
    let kH := min rotKeys.length masks.length
    (List.range kH).foldl (fun accR dr =>
      if dr < H then
        let rkRow := rotKeys.getD dr []
        let mRow := masks.getD dr []
        let kW := min rkRow.length mRow.length
        let rowSum := (List.range kW).foldl (fun accC dc =>
          if dc < W then
            let c := (mRow.getD dc []).map fun v => (v % (q : ℤ)).toNat
            let r := rotStepResidues d q b ℓ (dr * W + dc) (rkRow.getD dc []) ct
            ctAddResidues q accC (ctMulConstResidues d q c r)
          else accC) zero
        ctAddResidues q accR rowSum
      else accR) zero

/-! ### 2. Exact Semantic Equivalence -/

private theorem ct_add_zero {d q : ℕ} (x : Ciphertext d q) : x + 0 = x :=
  Ciphertext.ext (add_zero _) (add_zero _)

private theorem ct_zero_add {d q : ℕ} (x : Ciphertext d q) : 0 + x = x :=
  Ciphertext.ext (zero_add _) (zero_add _)

private theorem ct_add_assoc {d q : ℕ} (x y z : Ciphertext d q) : x + y + z = x + (y + z) :=
  Ciphertext.ext (add_assoc _ _ _) (add_assoc _ _ _)

private theorem foldl_ite_ctAddResidues_eq {α : Type*} {d q : ℕ} [NeZero q]
    (P : α → Prop) [DecidablePred P] (f : α → Ciphertext d q) (xs : List α) :
    xs.foldl (fun acc a => if P a then ctAddResidues q acc (ctResidues (f a)) else acc)
        (ctResidues (0 : Ciphertext d q)) =
      ctResidues (xs.foldr (fun a acc => if P a then f a + acc else acc) 0) := by
  have hite (ys : List α) (x : Ciphertext d q) :
      ys.foldl (fun acc a => if P a then ctAddResidues q acc (ctResidues (f a)) else acc)
          (ctResidues x) =
        ys.foldl (fun acc a => ctAddResidues q acc (ctResidues (if P a then f a else 0)))
          (ctResidues x) := by
    induction ys generalizing x with
    | nil => rfl
    | cons a ys ih =>
      by_cases ha : P a <;>
        simp only [List.foldl_cons, ha, ↓reduceIte, ctAddResidues_eq, ct_add_zero, ih]
  have hfl (ys : List α) (x : Ciphertext d q) :
      ys.foldl (fun acc a => ctAddResidues q acc (ctResidues (if P a then f a else 0)))
          (ctResidues x) =
        ctResidues (x + ys.foldr (fun a acc => if P a then f a + acc else acc) 0) := by
    induction ys generalizing x with
    | nil => simp [ct_add_zero]
    | cons a ys ih =>
      by_cases ha : P a <;>
        simp only [List.foldl_cons, List.foldr_cons, ha, ↓reduceIte, ctAddResidues_eq,
          ih, ct_add_zero, ct_add_assoc]
  rw [hite, hfl, ct_zero_add]

/-- `slotConv2DResidues` agrees with `slotConv2D` on canonical residue projections whenever
`slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`. When `slotConv2DActiveCount H W kH kW = 0`
(i.e. `kH = 0`, `kW = 0`, `H = 0`, or `W = 0`), both sides equal the zero ciphertext residue pair
even at `q = 0`. -/
theorem slotConv2DResidues_eq {m q ℓ H W kH kW : ℕ} (b : ℕ)
    (hq : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    slotConv2DResidues (2 ^ m) q b ℓ H W
        (List.ofFn fun dr => kskFamilyResidues (rotKeys dr))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (ctResidues ct) =
      ctResidues (slotConv2D b ℓ H W rotKeys mask ct) := by
  by_cases hq0 : q = 0
  · have hact0 : slotConv2DActiveCount H W kH kW = 0 :=
      by_contra fun hne => (hq hne).ne' hq0
    subst hq0
    rw [slotConv2D_eq_zero_of_active_zero rotKeys mask ct hact0, ctResidues_zero]
    simp [slotConv2DResidues]
  · let : NeZero q := ⟨hq0⟩
    have hpos : 0 < q := Nat.pos_of_ne_zero hq0
    let rkL := List.ofFn fun dr => kskFamilyResidues (rotKeys dr)
    let mL := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs
    let f (dr : Fin kH) (dc : Fin kW) := Ciphertext.mulConst (castPoly (mask dr dc))
      (rotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct)
    let rowAlg (dr : Fin kH) : Ciphertext (2 ^ m) q := (List.finRange kW).foldr (fun dc accC =>
      if dr.val < H ∧ dc.val < W then
        materializeCiphertext (materializeCiphertext (f dr dc) + accC) else accC) 0
    have hrow (dr : Fin kH) (hdr : dr.val < H) :
        (List.range kW).foldl (fun accC dc => if dc < W then ctAddResidues q accC
          (ctMulConstResidues (2 ^ m) q (((mL.getD dr.val []).getD dc []).map fun v =>
            (v % (q : ℤ)).toNat) (rotStepResidues (2 ^ m) q b ℓ (dr.val * W + dc)
            ((rkL.getD dr.val []).getD dc []) (ctResidues ct))) else accC)
          (ctResidues (0 : Ciphertext (2 ^ m) q)) = ctResidues (rowAlg dr) := by
      rw [show List.range kW = (List.finRange kW).map Fin.val by
            simp [List.map_coe_finRange_eq_range], List.foldl_map,
        show (List.finRange kW).foldl _ (ctResidues 0) = (List.finRange kW).foldl (fun accC dc =>
            if dc.val < W then ctAddResidues q accC (ctResidues (f dr dc)) else accC)
            (ctResidues 0) from congrArg (fun fn => (List.finRange kW).foldl fn (ctResidues 0)) <|
          funext fun _ => funext fun dc => by
            by_cases hdc : dc.val < W <;>
              simp [hdc, f, rkL, kskFamilyResidues, mL, intResidues_castPoly (fun _ => hpos),
                rotStepResidues_eq b _ (fun _ => hpos), ctMulConstResidues_eq],
        foldl_ite_ctAddResidues_eq]
      exact congrArg ctResidues <| by simp only [rowAlg, hdr, true_and, materializeCiphertext_eq]
    rw [slotConv2DResidues, ite_eq_right hq0]
    dsimp only
    rw [show min rkL.length mL.length = kH by simp [rkL, mL],
      show List.range kH = (List.finRange kH).map Fin.val by simp [List.map_coe_finRange_eq_range],
      List.foldl_map, ← ctResidues_zero (d := 2 ^ m) (q := q),
      show (List.finRange kH).foldl _ (ctResidues 0) = (List.finRange kH).foldl (fun accR dr =>
          if dr.val < H then ctAddResidues q accR (ctResidues (rowAlg dr)) else accR)
          (ctResidues 0) from congrArg (fun fn => (List.finRange kH).foldl fn (ctResidues 0)) <|
        funext fun accR => funext fun dr => by
          by_cases hdr : dr.val < H
          · simp only [hdr, ↓reduceIte]
            rw [show min (rkL.getD dr.val []).length (mL.getD dr.val []).length = kW by
              simp [rkL, mL]]
            exact congrArg (ctAddResidues q accR) (hrow dr hdr)
          · simp [hdr],
      foldl_ite_ctAddResidues_eq, slotConv2D]
    refine congrArg ctResidues <| List.rec (motive := fun ys =>
      ys.foldr (fun dr accR => if dr.val < H then rowAlg dr + accR else accR) 0 =
        ys.foldr (fun dr accR => materializeCiphertext (rowAlg dr + accR)) 0) rfl
      (fun dr _ ih => by
        by_cases hdr : dr.val < H
        · simp only [List.foldr_cons, hdr, ↓reduceIte, materializeCiphertext_eq, ih]
        · have hz : rowAlg dr = 0 := List.rec (motive := fun zs => zs.foldr (fun dc accC =>
            if dr.val < H ∧ dc.val < W then
              materializeCiphertext (materializeCiphertext (f dr dc) + accC) else accC) 0 = 0)
            rfl (fun _ _ _ => by simp [hdr]) (List.finRange kW)
          simp only [List.foldr_cons, hdr, ↓reduceIte, hz, ct_zero_add,
            materializeCiphertext_eq, ih]) (List.finRange kH)

/-! ### 3. Uniform Polynomial-Time Turing Machine Witness -/

private theorem ctFoldl_range_ite_ppt {α P : Type} {enc : α ↪ List Bool} {encP : P ↪ List Bool}
    {d q n : α → ℕ} {par : α → P} {qOf : P → ℕ}
    {cond : P → ℕ → Prop} [∀ p i, Decidable (cond p i)]
    {term : P → ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq_pos : ∀ x, 0 < q x) (hqOf : ∀ x, qOf (par x) = q x)
    (hpar : ComputableInPolyTime par enc encP) (hn : ComputableInPolyTime n enc encUnary)
    (hstep : ComputableInPolyTime (fun p : (P × (List ℕ × List ℕ)) × ℕ =>
      if cond p.1.1 p.2 then ctAddResidues (qOf p.1.1) p.1.2 (term p.1.1 p.2) else p.1.2)
      (encProd (encProd encP encCtResidues) encUnary) encCtResidues) :
    ComputableInPolyTime (fun x =>
      (List.range (n x)).foldl (fun acc i =>
        if cond (par x) i then ctAddResidues (q x) acc (term (par x) i) else acc)
        (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues := by
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa [encUnary_apply] using hd.polyBounded_length
  refine (ComputableInPolyTime.foldlWith_inv (encP := encP) (encB := encCtResidues)
    (encA := encUnary) (par := par) (list := fun x => List.range (n x))
    (init := fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
    (step := fun p acc i => if cond p i then ctAddResidues (qOf p) acc (term p i) else acc)
    hpar (by realize_ppt) (by realize_ppt) hstep
    (fun x acc => acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ v ∈ acc.1, v < q x) ∧ (∀ v ∈ acc.2, v < q x))
    (fun x => ⟨by simp, by simp,
      fun _ hv => by simpa [List.eq_of_mem_replicate hv] using hq_pos x,
      fun _ hv => by simpa [List.eq_of_mem_replicate hv] using hq_pos x⟩)
    (fun x _ _ _ hacc => by
      split_ifs
      · refine ⟨by simpa [hqOf, ctAddResidues, addResidues] using
            (Nat.min_le_left _ _).trans hacc.1,
          by simpa [hqOf, ctAddResidues, addResidues] using
            (Nat.min_le_left _ _).trans hacc.2.1,
          fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, e⟩ =>
            e ▸ (hqOf x).symm ▸ Nat.mod_lt _ (hq_pos x),
          fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, e⟩ =>
            e ▸ (hqOf x).symm ▸ Nat.mod_lt _ (hq_pos x)⟩
      · exact hacc)
    (by growth_poly [hdB, hq.polyBounded_length])
    (fun x acc hacc => encCtResidues_length_le_of_bounds (d x) (q x) acc hacc)).of_enc_eq
      fun x => by simp [hqOf]

private theorem rowConv2D_ppt {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ W dr : α → ℕ} {rkRow : α → List (List (List ℕ × List ℕ))}
    {mRow : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hq_pos : ∀ x, 0 < q x) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hW : ComputableInPolyTime W enc encNat)
    (hdr : ComputableInPolyTime dr enc encUnary)
    (hrk : ComputableInPolyTime rkRow enc (encList encKeySwitchKeyResidues))
    (hm : ComputableInPolyTime mRow enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x =>
      (List.range (min (rkRow x).length (mRow x).length)).foldl (fun accC dc =>
        if dc < W x then
          ctAddResidues (q x) accC (ctMulConstResidues (d x) (q x)
            (((mRow x).getD dc []).map fun v => (v % (q x : ℤ)).toNat)
            (rotStepResidues (d x) (q x) (b x) (ℓ x) (dr x * W x + dc)
              ((rkRow x).getD dc []) (ct x)))
        else accC) (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues :=
  ctFoldl_range_ite_ppt hd hq hq_pos (qOf := fun p => p.1.1.1.2) (fun _ => rfl)
    (n := fun x => min (rkRow x).length (mRow x).length)
    (cond := fun p dc => dc < p.2.1.1)
    (term := fun p dc => ctMulConstResidues p.1.1.1.1 p.1.1.1.2
      ((List.getD p.1.2.2 dc []).map fun v => (v % (p.1.1.1.2 : ℤ)).toNat)
      (rotStepResidues p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2
        (p.2.1.2 * p.2.1.1 + dc) (p.1.2.1.getD dc []) p.2.2))
    ((((hd.prod hq).prod (hb.prod hℓ)).prod (hrk.prod hm)).prod ((hW.prod hdr).prod hct))
    (by realize_ppt) (by realize_ppt)

/-- `slotConv2DResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotConv2DResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ H W : α → ℕ}
    {rotKeys : α → List (List (List (List ℕ × List ℕ)))}
    {masks : α → List (List (List ℤ))}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hH : ComputableInPolyTime H enc encNat)
    (hW : ComputableInPolyTime W enc encNat)
    (hrk : ComputableInPolyTime rotKeys enc (encList (encList encKeySwitchKeyResidues)))
    (hm : ComputableInPolyTime masks enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotConv2DResidues (d x) (q x) (b x) (ℓ x) (H x) (W x)
        (rotKeys x) (masks x) (ct x))
      enc encCtResidues := by
  let qp (x : α) := if q x = 0 then 1 else q x
  have hqp : ComputableInPolyTime qp enc encNat := by realize_ppt [qp]
  have hqp_pos (x : α) : 0 < qp x := by
    dsimp only [qp]
    split_ifs <;> omega
  let rowFn (p : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List (List ℕ × List ℕ))) ×
      List (List (List ℤ)))) × ((ℕ × ℕ) × (List ℕ × List ℕ))) (dr : ℕ) :=
    let q' := if p.1.1.1.2 = 0 then 1 else p.1.1.1.2
    let rkRow := p.1.2.1.getD dr []
    let mRow := List.getD p.1.2.2 dr []
    (List.range (min rkRow.length mRow.length)).foldl (fun accC dc =>
      if dc < p.2.1.2 then
        ctAddResidues q' accC (ctMulConstResidues p.1.1.1.1 q'
          ((mRow.getD dc []).map fun v => (v % (q' : ℤ)).toNat)
          (rotStepResidues p.1.1.1.1 q' p.1.1.2.1 p.1.1.2.2
            (dr * p.2.1.2 + dc) (rkRow.getD dc []) p.2.2))
      else accC) (List.replicate p.1.1.1.1 0, List.replicate p.1.1.1.1 0)
  have hrow_ppt : ComputableInPolyTime (fun p => rowFn p.1 p.2)
      (encProd (encProd
        (encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
          (encProd (encList (encList encKeySwitchKeyResidues)) (encList encIntPolyList)))
        (encProd (encProd encNat encNat) encCtResidues)) encUnary) encCtResidues :=
    rowConv2D_ppt (by realize_ppt) (by realize_ppt) (fun _ => by split_ifs <;> omega)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hfold := ctFoldl_range_ite_ppt hd hqp hqp_pos (qOf := fun p => p.1.1.1.2) (fun _ => rfl)
    (n := fun x => min (rotKeys x).length (masks x).length)
    (cond := fun p dr => dr < p.2.1.1) (term := rowFn)
    ((((hd.prod hqp).prod (hb.prod hℓ)).prod (hrk.prod hm)).prod ((hH.prod hW).prod hct))
    (by realize_ppt) (by realize_ppt)
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues)
    hfold).of_enc_eq fun x => by
    by_cases hqz : q x = 0 <;> simp [slotConv2DResidues, hqz, qp, rowFn]

/-! ### 4. Concrete Nonzero, Boundary, and Separation Witnesses -/

private def witP8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℕ) : Negacyclic (ZMod 17) (2 ^ 3) :=
  Negacyclic.ofCoeffs ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]

private def witZ8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℤ) : Negacyclic ℤ (2 ^ 3) :=
  Negacyclic.ofCoeffs ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]

-- Active `m = 3` (`d = 8`, `2 × 2` grid `H = W = 2`, `2 × 2` kernel `kH = kW = 2`, `q = 17`,
-- `b = 3`, `ℓ = 2`, signed masks, nonzero keys & ciphertext) pinning the computed residue pair.
private example :
    let k00 : KeySwitchKey (2 ^ 3) 17 2 :=
      ⟨![⟨witP8 1 2 0 3 4 1 2 0, witP8 5 0 1 2 3 6 0 1⟩,
         ⟨witP8 2 3 1 0 6 2 0 4, witP8 1 4 2 3 0 5 3 2⟩]⟩
    let k01 : KeySwitchKey (2 ^ 3) 17 2 :=
      ⟨![⟨witP8 3 1 4 2 2 5 1 6, witP8 0 2 3 1 4 0 5 3⟩,
         ⟨witP8 4 2 0 1 1 3 4 2, witP8 2 1 5 0 3 2 1 5⟩]⟩
    let k10 : KeySwitchKey (2 ^ 3) 17 2 :=
      ⟨![⟨witP8 1 0 2 5 3 4 6 1, witP8 2 3 0 4 1 5 2 0⟩,
         ⟨witP8 3 4 1 2 0 6 3 5, witP8 4 1 2 0 5 3 1 2⟩]⟩
    let k11 : KeySwitchKey (2 ^ 3) 17 2 :=
      ⟨![⟨witP8 5 1 3 0 2 4 1 3, witP8 1 2 4 5 0 3 6 1⟩,
         ⟨witP8 0 3 2 4 5 1 0 2, witP8 3 5 1 2 4 0 2 3⟩]⟩
    let rks : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 3) 17 2 := ![![k00, k01], ![k10, k11]]
    let ms : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) :=
      ![![witZ8 1 (-2) 3 0 (-1) 4 2 (-3), witZ8 2 1 (-1) 4 0 (-2) 3 1],
        ![witZ8 (-3) 1 0 2 5 (-1) 1 (-2), witZ8 4 (-1) 2 (-3) 1 0 (-4) 2]]
    let ct : Ciphertext (2 ^ 3) 17 := ⟨witP8 3 5 7 11 2 13 1 6, witP8 4 2 9 1 8 5 3 7⟩
    let rksL := [
      [[([1, 2, 0, 3, 4, 1, 2, 0], [5, 0, 1, 2, 3, 6, 0, 1]),
        ([2, 3, 1, 0, 6, 2, 0, 4], [1, 4, 2, 3, 0, 5, 3, 2])],
       [([3, 1, 4, 2, 2, 5, 1, 6], [0, 2, 3, 1, 4, 0, 5, 3]),
        ([4, 2, 0, 1, 1, 3, 4, 2], [2, 1, 5, 0, 3, 2, 1, 5])]],
      [[([1, 0, 2, 5, 3, 4, 6, 1], [2, 3, 0, 4, 1, 5, 2, 0]),
        ([3, 4, 1, 2, 0, 6, 3, 5], [4, 1, 2, 0, 5, 3, 1, 2])],
       [([5, 1, 3, 0, 2, 4, 1, 3], [1, 2, 4, 5, 0, 3, 6, 1]),
        ([0, 3, 2, 4, 5, 1, 0, 2], [3, 5, 1, 2, 4, 0, 2, 3])]]]
    let msL := [
      [[1, -2, 3, 0, -1, 4, 2, -3], [2, 1, -1, 4, 0, -2, 3, 1]],
      [[-3, 1, 0, 2, 5, -1, 1, -2], [4, -1, 2, -3, 1, 0, -4, 2]]]
    let ctL := ([3, 5, 7, 11, 2, 13, 1, 6], [4, 2, 9, 1, 8, 5, 3, 7])
    slotConv2DResidues 8 17 3 2 2 2 rksL msL ctL =
      ([10, 12, 7, 7, 5, 9, 16, 13], [15, 13, 2, 3, 10, 7, 5, 11]) ∧
    slotConv2DResidues 8 17 3 2 2 2 rksL msL ctL =
      ctResidues (slotConv2D 3 2 2 2 rks ms ct) := by
  intro k00 k01 k10 k11 rks ms ct rksL msL ctL
  refine ⟨by decide +kernel, ?_⟩
  have h := slotConv2DResidues_eq (m := 3) (q := 17) (ℓ := 2) (H := 2) (W := 2)
    (kH := 2) (kW := 2) 3 (fun _ => by decide) rks ms ct
  rw [show (List.ofFn fun dr => kskFamilyResidues (rks dr)) = rksL by
      decide +kernel,
    show (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (ms dr dc).coeffs) = msL by
      decide +kernel,
    show ctResidues ct = ctL by decide +kernel] at h
  exact h

-- Boundary witnesses: all four `active = 0` corners (`kH = 0`, `kW = 0`, `H = 0`, `W = 0`) at
-- `q = 0`, `q = 1`, `1 × 1` kernel (`shift = 0` only), `d = 0`, and `q = 0` separation.
private example :
    let ct1 : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]⟩
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨0, Negacyclic.ofCoeffs ![1]⟩
    let e0 : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let u0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let m0 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    let mNeg : Negacyclic ℤ (2 ^ 0) := Negacyclic.ofCoeffs ![-1]
    slotConv2DResidues 2 0 0 0 2 2 [] [] ([1, 0], [0, 1]) =
      ctResidues (slotConv2D 0 0 2 2 (Fin.elim0 : Fin 0 → Fin 2 → _)
        (Fin.elim0 : Fin 0 → Fin 2 → _) ct1) ∧
    slotConv2DResidues 2 0 0 0 2 2 [[]] [[]] ([1, 0], [0, 1]) =
      ctResidues (slotConv2D 0 0 2 2 (fun (_ : Fin 1) => Fin.elim0)
        (fun (_ : Fin 1) => Fin.elim0) ct1) ∧
    slotConv2DResidues 2 0 0 0 0 2 [[[]]] [[[1, 0]]] ([1, 0], [0, 1]) =
      ctResidues (slotConv2D 0 0 0 2 (fun (_ _ : Fin 1) => e0) (fun _ _ => m0) ct1) ∧
    slotConv2DResidues 2 0 0 0 2 0 [[[]]] [[[1, 0]]] ([1, 0], [0, 1]) =
      ctResidues (slotConv2D 0 0 2 0 (fun (_ _ : Fin 1) => e0) (fun _ _ => m0) ct1) ∧
    slotConv2DResidues 2 1 0 0 2 2 [[[], []], [[], []]] [[[1, 0], [1, 0]], [[1, 0], [1, 0]]]
      ([0, 0], [0, 0]) = ([0, 0], [0, 0]) ∧
    slotConv2DResidues 4 17 0 0 2 2 [[[]]] [[[3, -1, 0, 2]]]
      ([2, 1, 5, 4], [1, 3, 2, 0]) = ([8, 8, 6, 11], [14, 4, 3, 0]) ∧
    slotConv2DResidues 0 17 0 0 2 2 [[[]]] [[[]]] ([], []) = ([], []) ∧
    slotConv2DResidues 1 0 0 0 1 1 [[[]]] [[[-1]]] ([0], [1]) ≠
      ctResidues (slotConv2D 0 0 1 1 (fun (_ _ : Fin 1) => u0) (fun _ _ => mNeg) ct0) := by
  intro ct1 ct0 e0 u0 m0 mNeg
  have hct1 : ctResidues ct1 = ([1, 0], [0, 1]) := by decide
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · simpa [kskFamilyResidues, kskResidues, hct1] using
      slotConv2DResidues_eq (m := 1) (q := 0) (ℓ := 0) (H := 2)
      (W := 2) (kH := 0) (kW := 2) 0 (by simp [slotConv2DActiveCount]) Fin.elim0 Fin.elim0 ct1
  · simpa [kskFamilyResidues, kskResidues, hct1] using
      slotConv2DResidues_eq (m := 1) (q := 0) (ℓ := 0) (H := 2)
      (W := 2) (kH := 1) (kW := 0) 0 (by simp [slotConv2DActiveCount]) (fun _ => Fin.elim0)
      (fun _ => Fin.elim0) ct1
  · simpa [kskFamilyResidues, kskResidues, e0, m0, hct1] using
      slotConv2DResidues_eq (m := 1) (q := 0) (ℓ := 0)
      (H := 0) (W := 2) (kH := 1) (kW := 1) 0 (by simp [slotConv2DActiveCount]) (fun _ _ => e0)
      (fun _ _ => m0) ct1
  · simpa [kskFamilyResidues, kskResidues, e0, m0, hct1] using
      slotConv2DResidues_eq (m := 1) (q := 0) (ℓ := 0)
      (H := 2) (W := 0) (kH := 1) (kW := 1) 0 (by simp [slotConv2DActiveCount]) (fun _ _ => e0)
      (fun _ _ => m0) ct1
  intro h
  have hb := congrArg Prod.snd h
  have hl : (slotConv2DResidues 1 0 0 0 1 1 [[[]]] [[[-1]]] ([0], [1])).2 = [0] := by decide
  have hr : (ctResidues (slotConv2D 0 0 1 1 (fun (_ _ : Fin 1) => u0)
      (fun _ _ => mNeg) ct0)).2 = [1] := by
    simp only [slotConv2D, Nat.pow_zero, List.finRange_succ, List.finRange_zero,
      List.foldr_cons, Fin.val_zero, zero_lt_one, and_self, ↓reduceIte,
      materializeCiphertext_eq, rotStep, zero_mul, add_zero, Ciphertext.mulConst, ctResidues,
      polyResidues, mNeg, ct0, castPoly]
    decide
  rw [hl, hr] at hb
  exact absurd hb (by decide)

end Cslib.Crypto.RLWE.SlotBatching
