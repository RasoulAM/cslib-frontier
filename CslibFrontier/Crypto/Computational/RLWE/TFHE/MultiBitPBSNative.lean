/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiBitPBS
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Bit TFHE Blind Rotation and PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the deterministic
multi-bit TFHE indicator key-bundle, blind rotation, and programmable bootstrapping (`MultiBitPBS`)
pipeline over `Negacyclic (ZMod q) d` and scalar `LWECiphertext (k * β) q` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Framed binary encoding and projections** (`encMultiBitBKResidues`,
   `multiBitGroupBKResidues`, `multiBitBKResidues`): reuses `encBKResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean` and `rgswResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`, indexing each group's `2 ^ β`
   indicator entries in little-endian bit order (`fun i => idx.val.testBit i.val`, matching
   `Cslib.BitString.equivFin`).
2. **Indicator key-bundle** (`keyBundleResidues`): precomputes the `bk_g.length` dot-product
   exponents modulo `2 * d` (returning `0` when `d = 0`), rotates each gadget row via
   `ctMonomialMulResidues`, and sums coordinatewise modulo `q`. Caps gadget length at
   `min (pick (bk_g.getD 0 ([], []))).length ℓ` so `ℓ` and `β` stay binary (`encNat`) and only `d`
   uses unary `encUnary`.
3. **Multi-bit blind rotation** (`multiBitBlindRotateAccResidues`,
   `multiBitBlindRotateResidues`): slices `a` into `β`-bit groups via `Cslib.BitString.listBlock`,
   rotates `acc₀` by `X^{2 * d - b % (2 * d)}`, and folds `rgswExternalProductResidues` against
   `keyBundleResidues` (short-circuiting `q = 0` to `([], [])` so the fold accumulator stays
   bounded for all `q : ℕ`). Keeps `q`, `b_g`, `ℓ`, `β`, `b`, and all residue lists binary
   (`encNat`) and only `d` unary (`encUnary`).
4. **End-to-end multi-bit PBS** (`multiBitPBSResidues`): composes `lweModSwitchResidues` to
   `2 * d`, `multiBitBlindRotateResidues`, `sampleExtractResidues`, and `lweKeySwitchResidues` to
   output dimension `ct.1.length`. Keeps `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `β`, and all residue lists
   binary (`encNat`) and only `d` unary (`encUnary`).

## Scope

This module provides native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.keyBundle`, `TFHE.multiBitBlindRotateAcc`, `TFHE.multiBitBlindRotate`, and
`TFHE.multiBitPBS`. Only the ring degree `d` uses unary `encUnary`; `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`,
`β`, `b`, and all key, ciphertext, and lookup-table residues use binary `encNat` (with `k` and
`2 ^ β` supplied by the input list `bk`, and output dimension `n = ct.1.length`).

`keyBundleResidues_eq` holds under `d ≠ 0 → ℓ ≠ 0 → β ≠ 0 → 0 < q` (including `q = 0` whenever
`d = 0`, `ℓ = 0`, or `β = 0`); `multiBitBlindRotateAccResidues_eq` and
`multiBitBlindRotateResidues_eq` hold under `d ≠ 0 → 0 < q` (including `q = 0` when `d = 0`);
`multiBitPBSResidues_eq` assumes `[NeZero d]` and `[NeZero q]`. Noise bounds, sampling, and
security claims remain in separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encMultiBitBKResidues`: framed binary encoding (`encList encBKResidues`)
  for multi-group multi-bit bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.multiBitGroupBKResidues`, `Cslib.Crypto.RLWE.TFHE.multiBitBKResidues`:
  canonical little-endian residue projections of multi-bit bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.keyBundleResidues`: native monomial-weighted indicator key-bundle.
* `Cslib.Crypto.RLWE.TFHE.multiBitBlindRotateAccResidues`,
  `Cslib.Crypto.RLWE.TFHE.multiBitBlindRotateResidues`: native multi-bit blind rotation.
* `Cslib.Crypto.RLWE.TFHE.multiBitPBSResidues`: native end-to-end multi-bit programmable
  bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.keyBundleResidues_eq` (`d ≠ 0 → ℓ ≠ 0 → β ≠ 0 → 0 < q`),
  `Cslib.Crypto.RLWE.TFHE.multiBitBlindRotateAccResidues_eq` (`d ≠ 0 → 0 < q`),
  `Cslib.Crypto.RLWE.TFHE.multiBitBlindRotateResidues_eq` (`d ≠ 0 → 0 < q`), and
  `Cslib.Crypto.RLWE.TFHE.multiBitPBSResidues_eq` (`[NeZero d]`, `[NeZero q]`): exact semantic
  agreement with `TFHE.keyBundle`, `TFHE.multiBitBlindRotateAcc`, `TFHE.multiBitBlindRotate`, and
  `TFHE.multiBitPBS`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_keyBundleResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_multiBitBlindRotateAccResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_multiBitBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_multiBitPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

These entries cover TFHE bootstrapping and GSW/RGSW external products rather than the `2 ^ β`
one-hot indicator-key variant realized here.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, pp. 3–33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, pp. 75–92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### 1. Framed Binary Encodings and Projections -/

/-- Encoding of a full `k`-group multi-bit bootstrapping key residue table:
`encList encBKResidues`, indexed by group `g` then little-endian bit pattern `idx`,
with every residue in binary (`encNat`). -/
abbrev encMultiBitBKResidues :
    List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) ↪ List Bool :=
  encList encBKResidues

/-- Canonical residue list of one group's indicator bootstrapping key, enumerating
`v : Fin β → Bool` over `idx : Fin (2 ^ β)` via little-endian `idx.val.testBit i.val`. -/
@[expose] def multiBitGroupBKResidues {d q ℓ β : ℕ}
    (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  List.ofFn fun idx : Fin (2 ^ β) => rgswResidues (bk_g fun i => idx.val.testBit i.val)

/-- Canonical residue table of a `k`-group multi-bit bootstrapping key. -/
@[expose] def multiBitBKResidues {d q ℓ k β : ℕ}
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ) :
    List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) :=
  List.ofFn fun g : Fin k => multiBitGroupBKResidues (bk g)

/-! ### 2. Native Multi-Bit Key-Bundle, Blind Rotation, and PBS -/

/-- Native monomial-weighted indicator key-bundle realizing `TFHE.keyBundle`. Precomputes each
entry's dot-product exponent modulo `2 * d` (using `0` when `d = 0`), rotates every gadget row via
`ctMonomialMulResidues`, and sums coordinatewise modulo `q`. Caps gadget length at the first entry
and `ℓ` so `ℓ` and `β` stay binary (`encNat`) and only `d` is unary (`encUnary`). -/
@[expose] def keyBundleResidues (d q ℓ : ℕ)
    (bk_g : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) (a_g : List ℕ) :
    List (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  let exps := (List.range bk_g.length).map fun idx =>
    if d = 0 then 0
    else
      ((List.range a_g.length).map fun i =>
        if idx.testBit i then a_g.getD i 0 else 0).sum % (2 * d)
  let sumPart (pick : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) →
      List (List ℕ × List ℕ)) :=
    let nRows := min (pick (bk_g.getD 0 ([], []))).length ℓ
    (List.range nRows).map fun j =>
      let terms := (bk_g.zip exps).map fun (entry, e) =>
        ctMonomialMulResidues d q e ((pick entry).getD j ([], []))
      let mask := (List.range d).map fun c => (terms.map fun ct => ct.1.getD c 0 % q).sum % q
      let body := (List.range d).map fun c => (terms.map fun ct => ct.2.getD c 0 % q).sum % q
      (mask, body)
  (sumPart Prod.fst, sumPart Prod.snd)

/-- Native `k`-step multi-bit blind rotation from an encrypted accumulator `acc₀`, slicing `a`
into `β`-bit blocks via `Cslib.BitString.listBlock` and folding `rgswExternalProductResidues`
against `keyBundleResidues`. Fails closed uniformly to `([], [])` when `q = 0` (matching
`blindRotateAccResidues`) so the fold accumulator stays unconditionally bounded for all `q : ℕ`. -/
@[expose] def multiBitBlindRotateAccResidues (d q b_g ℓ β : ℕ)
    (bk : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))
    (a : List ℕ) (b : ℕ) (acc₀ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let init := ctMonomialMulResidues d q (if d = 0 then 0 else 2 * d - b % (2 * d)) acc₀
    ((List.range bk.length).zip bk).foldl
      (fun acc (g, bk_g) =>
        rgswExternalProductResidues d q b_g ℓ
          (keyBundleResidues d q ℓ bk_g (BitString.listBlock β a g)) acc)
      init

/-- Native `k`-step multi-bit blind rotation of a test-polynomial residue list `tv`. -/
@[expose] def multiBitBlindRotateResidues (d q b_g ℓ β : ℕ)
    (bk : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  multiBitBlindRotateAccResidues d q b_g ℓ β bk a b (List.replicate d 0, tv)

/-- Native end-to-end multi-bit TFHE programmable bootstrapping: `lweModSwitchResidues` to
`2 * d`, `multiBitBlindRotateResidues` on `lut`, `sampleExtractResidues`, and
`lweKeySwitchResidues` to output dimension `ct.1.length`. -/
@[expose] def multiBitPBSResidues (d q b_g b_ks ℓ ℓ_ks β : ℕ)
    (bk : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct
  let acc := multiBitBlindRotateResidues d q b_g ℓ β bk ct_ms.1 ct_ms.2 lut
  lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 3. Exact Semantic Equivalences -/

private theorem keyBundle_exp_eq {d β : ℕ} (hd : d ≠ 0) (a_g : Fin β → ZMod (2 * d))
    (idx : Fin (2 ^ β)) :
    ((List.range β).map fun i =>
        if idx.val.testBit i then (polyResidues a_g).getD i 0 else 0).sum % (2 * d) =
      (a_g ⬝ᵥ binarySecret (2 * d) (fun i => idx.val.testBit i.val)).val := by
  let : NeZero (2 * d) := ⟨by omega⟩
  rw [List.map_range_eq_ofFn, List.sum_ofFn,
    ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos (2 * d))), ZMod.natCast_mod, Nat.cast_sum]
  refine congrArg ZMod.val <| Finset.sum_congr rfl fun i _ => ?_
  simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
    Option.getD_some, binarySecret]
  cases idx.val.testBit i.val <;> simp

private theorem keyBundlePart_eq {d q ℓ β : ℕ} [NeZero q] (hd : d ≠ 0)
    (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ) (a_g : Fin β → ZMod (2 * d))
    (pick : RGSWCiphertext d q ℓ → Fin ℓ → Ciphertext d q)
    (pickR : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) → List (List ℕ × List ℕ))
    (hpick : ∀ C, pickR (rgswResidues C) = List.ofFn fun j => ctResidues (pick C j)) :
    let exps := (List.range (multiBitGroupBKResidues bk_g).length).map fun idx =>
      if d = 0 then 0
      else ((List.range (polyResidues a_g).length).map fun i =>
        if idx.testBit i then (polyResidues a_g).getD i 0 else 0).sum % (2 * d)
    let nRows := min (pickR ((multiBitGroupBKResidues bk_g).getD 0 ([], []))).length ℓ
    ((List.range nRows).map fun j =>
      let terms := ((multiBitGroupBKResidues bk_g).zip exps).map fun (entry, e) =>
        ctMonomialMulResidues d q e ((pickR entry).getD j ([], []))
      ((List.range d).map fun c => (terms.map fun ct => ct.1.getD c 0 % q).sum % q,
       (List.range d).map fun c => (terms.map fun ct => ct.2.getD c 0 % q).sum % q)) =
    List.ofFn fun j : Fin ℓ =>
      ctResidues (materializeCiphertext
        ⟨∑ v : Fin β → Bool,
          negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (pick (bk_g v) j).mask,
         ∑ v : Fin β → Bool,
          negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (pick (bk_g v) j).body⟩) := by
  have hsum (j : Fin ℓ) (isMask : Bool) :
      (List.ofFn fun c : Fin d =>
        (List.ofFn fun idx : Fin (2 ^ β) =>
          let ct := ctResidues ((pick (bk_g fun i => idx.val.testBit i.val) j).mulConst
            (negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d)
              (fun i => idx.val.testBit i.val)).val))
          (if isMask then ct.1 else ct.2)[c.val]?.getD 0 % q).sum % q) =
      polyResidues (∑ v : Fin β → Bool, negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val *
        if isMask then (pick (bk_g v) j).mask else (pick (bk_g v) j).body).coeffs := by
    refine List.ext_getElem (by simp [polyResidues]) fun c hc _ => ?_
    have hcd : c < d := by simpa using hc
    simp only [polyResidues, List.getElem_ofFn, List.sum_ofFn, Negacyclic.coeffs_sum,
      Finset.sum_apply]
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_sum]
    refine congrArg ZMod.val <| Fintype.sum_equiv (BitString.equivFin β).symm _ _ fun idx => ?_
    have hbit := funext (BitString.equivFin_symm_apply idx)
    cases isMask <;> simp [hbit, ctResidues, polyResidues, Ciphertext.mulConst, hcd, mul_comm]
  dsimp only
  rw [show (pickR ((multiBitGroupBKResidues bk_g).getD 0 ([], []))).length = ℓ by
        simp [multiBitGroupBKResidues, List.getD_eq_getElem?_getD, Nat.two_pow_pos β, hpick],
    Nat.min_self, List.map_range_eq_ofFn]
  simp only [multiBitGroupBKResidues, List.length_ofFn, hd, ↓reduceIte,
    List.map_range_eq_ofFn, Cslib.ForMathlib.List.zip_ofFn,
    show (polyResidues a_g).length = β by simp [polyResidues]]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hterm (idx : Fin (2 ^ β)) :
      (List.ofFn fun i : Fin β =>
        if idx.val.testBit i.val then (polyResidues a_g)[i.val]?.getD 0 else 0).sum % (2 * d) =
      (a_g ⬝ᵥ binarySecret (2 * d) (fun i => idx.val.testBit i.val)).val := by
    simpa only [List.map_range_eq_ofFn, List.getD_eq_getElem?_getD] using
      keyBundle_exp_eq hd a_g idx
  simp only [List.map_ofFn, Function.comp_def, hpick, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some, hterm, ctMonomialMulResidues_eq,
    materializeCiphertext_eq, Fin.eta]
  exact Prod.ext (hsum j true) (hsum j false)

private theorem keyBundlePart_eq_zero_beta {d ℓ : ℕ}
    (bk_g : (Fin 0 → Bool) → RGSWCiphertext d 0 ℓ) (a_g : Fin 0 → ZMod (2 * d))
    (pick : RGSWCiphertext d 0 ℓ → Fin ℓ → Ciphertext d 0)
    (pickR : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) → List (List ℕ × List ℕ))
    (hpick : ∀ C, pickR (rgswResidues C) = List.ofFn fun j => ctResidues (pick C j)) :
    let exps := (List.range (multiBitGroupBKResidues bk_g).length).map fun idx =>
      if d = 0 then 0
      else ((List.range (polyResidues a_g).length).map fun i =>
        if idx.testBit i then (polyResidues a_g).getD i 0 else 0).sum % (2 * d)
    let nRows := min (pickR ((multiBitGroupBKResidues bk_g).getD 0 ([], []))).length ℓ
    ((List.range nRows).map fun j =>
      let terms := ((multiBitGroupBKResidues bk_g).zip exps).map fun (entry, e) =>
        ctMonomialMulResidues d 0 e ((pickR entry).getD j ([], []))
      ((List.range d).map fun c => (terms.map fun ct => ct.1.getD c 0 % 0).sum % 0,
       (List.range d).map fun c => (terms.map fun ct => ct.2.getD c 0 % 0).sum % 0)) =
    List.ofFn fun j : Fin ℓ =>
      ctResidues (materializeCiphertext
        ⟨∑ v : Fin 0 → Bool,
          negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (pick (bk_g v) j).mask,
         ∑ v : Fin 0 → Bool,
          negacyclicMonomial (a_g ⬝ᵥ binarySecret (2 * d) v).val * (pick (bk_g v) j).body⟩) := by
  have hmon (f : Fin d → ZMod 0) :
      monomialMulResidues d 0 0 (List.ofFn fun i => (f i).val) = List.ofFn fun i => (f i).val :=
    List.ext_getElem (by simp [monomialMulResidues]) fun i hi _ => by
      simp [monomialMulResidues, List.getD_eq_getElem?_getD,
        show i < d by simpa [monomialMulResidues] using hi]
  have hcoord (g : Fin d → ZMod 0) : (List.ofFn fun i : Fin d => (List.ofFn fun _ : Fin (2 ^ 0) =>
        (if h : i.val < d then some (g ⟨i.val, h⟩).val else none).getD 0).sum) =
      List.ofFn fun i : Fin d => (g i).val :=
    List.ext_getElem (by simp) fun c hc _ => by
      simp only [List.getElem_ofFn, List.sum_ofFn, show (2 ^ 0 : ℕ) = 1 from rfl,
        Fin.sum_univ_one, show c < d by simpa using hc, dite_true, Option.getD_some, Fin.eta]
  dsimp only
  rw [show (pickR ((multiBitGroupBKResidues bk_g).getD 0 ([], []))).length = ℓ by
        simp [multiBitGroupBKResidues, List.getD_eq_getElem?_getD, hpick],
    Nat.min_self, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  simp only [multiBitGroupBKResidues, polyResidues, List.length_ofFn, List.range_zero,
    List.map_nil, List.sum_nil, Nat.zero_mod, ite_self, List.map_range_eq_ofFn,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, hpick,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some,
    ctMonomialMulResidues, ctResidues, hmon, Nat.mod_zero, Fintype.sum_unique, dotProduct,
    Finset.univ_eq_empty, Finset.sum_empty, ZMod.val_zero, negacyclicMonomial_zero, one_mul,
    materializeCiphertext_eq, show ∀ x : Fin (2 ^ 0), x = 0 from fun x => Fin.ext (by omega),
    show ∀ v : Fin 0 → Bool, bk_g v = bk_g Fin.elim0 from
      fun v => congrArg bk_g (funext fun i => i.elim0)]
  exact Prod.ext (hcoord _) (hcoord _)

/-- `keyBundleResidues` agrees with `TFHE.keyBundle` whenever `d ≠ 0 → ℓ ≠ 0 → β ≠ 0 → 0 < q`
(holding unconditionally at `q = 0` when `d = 0`, `ℓ = 0`, or `β = 0`). -/
theorem keyBundleResidues_eq {d q ℓ β : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → β ≠ 0 → 0 < q)
    (bk_g : (Fin β → Bool) → RGSWCiphertext d q ℓ) (a_g : Fin β → ZMod (2 * d)) :
    keyBundleResidues d q ℓ (multiBitGroupBKResidues bk_g) (polyResidues a_g) =
      rgswResidues (keyBundle bk_g a_g) := by
  by_cases hd : d = 0
  · subst hd
    refine Prod.ext ?_ ?_ <;>
      simp [keyBundleResidues, rgswResidues, keyBundle_maskPart, keyBundle_bodyPart, ctResidues,
        polyResidues, multiBitGroupBKResidues, List.getD_eq_getElem?_getD, Nat.two_pow_pos β]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [keyBundleResidues, rgswResidues, keyBundle_maskPart, keyBundle_bodyPart]
  simp only [keyBundleResidues, rgswResidues, keyBundle_maskPart, keyBundle_bodyPart]
  by_cases hq0 : q = 0
  · subst hq0
    have hβ : β = 0 := by_contra fun h => (hq hd hℓ h).ne' rfl
    subst hβ
    exact Prod.ext (keyBundlePart_eq_zero_beta bk_g a_g (·.maskPart) Prod.fst fun _ => rfl)
      (keyBundlePart_eq_zero_beta bk_g a_g (·.bodyPart) Prod.snd fun _ => rfl)
  have : NeZero q := ⟨hq0⟩
  exact Prod.ext (keyBundlePart_eq hd bk_g a_g (·.maskPart) Prod.fst fun _ => rfl)
    (keyBundlePart_eq hd bk_g a_g (·.bodyPart) Prod.snd fun _ => rfl)

/-- `multiBitBlindRotateAccResidues` agrees with `TFHE.multiBitBlindRotateAcc` whenever
`d ≠ 0 → 0 < q` (holding unconditionally at `d = 0` for all `q : ℕ`, including `q = 0`). -/
theorem multiBitBlindRotateAccResidues_eq {d q ℓ k β : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d)) (acc₀ : Ciphertext d q) :
    multiBitBlindRotateAccResidues d q b_g ℓ β (multiBitBKResidues bk) (polyResidues a) b.val
        (ctResidues acc₀) =
      ctResidues (multiBitBlindRotateAcc b_g bk a b acc₀) := by
  by_cases hd : d = 0
  · subst hd
    by_cases hq0 : q = 0
    · subst hq0
      simp [multiBitBlindRotateAccResidues, ctResidues, polyResidues]
    · simp only [multiBitBlindRotateAccResidues, hq0, ↓reduceIte, ctResidues, polyResidues,
        List.ofFn_zero]
      have hfold (l : List (ℕ × _)) (init : List ℕ × List ℕ) (hi : init = ([], [])) :
          l.foldl (fun acc p => rgswExternalProductResidues 0 q b_g ℓ
            (keyBundleResidues 0 q ℓ p.2 (BitString.listBlock β (polyResidues a) p.1)) acc)
            init = ([], []) := by
        induction l generalizing init with
        | nil => exact hi
        | cons _ _ ih =>
          exact ih _ (by simp [rgswExternalProductResidues, addResidues, negacyclicInnerResidues])
      exact hfold _ _ (by simp [ctMonomialMulResidues, monomialMulResidues])
  have : NeZero q := ⟨(hq hd).ne'⟩
  have hb : (if d = 0 then 0 else 2 * d - b.val % (2 * d)) = 2 * d - b.val := by
    let : NeZero (2 * d) := ⟨by omega⟩
    simp [hd, Nat.mod_eq_of_lt (ZMod.val_lt b)]
  have hzip : (List.range (multiBitBKResidues bk).length).zip (multiBitBKResidues bk) =
      List.ofFn fun g : Fin k => (g.val, multiBitGroupBKResidues (bk g)) :=
    List.ext_getElem (by simp [multiBitBKResidues]) fun _ _ _ => by simp [multiBitBKResidues]
  have hfold : ∀ (m : ℕ) (bk' : Fin m → (Fin β → Bool) → RGSWCiphertext d q ℓ)
      (a' : Fin m → Fin β → ZMod (2 * d)) (init : Ciphertext d q),
      (∀ g : Fin m, BitString.listBlock β (polyResidues a) g.val = polyResidues (a' g)) →
      (List.ofFn fun g : Fin m => (g.val, multiBitGroupBKResidues (bk' g))).foldl
        (fun acc p => rgswExternalProductResidues d q b_g ℓ
          (keyBundleResidues d q ℓ p.2 (BitString.listBlock β (polyResidues a) p.1)) acc)
        (ctResidues init) =
      ctResidues (Fin.foldl m (fun acc g => materializeCiphertext
        (rgswExternalProduct b_g ℓ (keyBundle (bk' g) (a' g)) acc)) init) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _
      simp
    | succ r ih =>
      intro bk' a' init ha'
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (fun g => bk' g.castSucc) (fun g => a' g.castSucc) init (fun g => ha' g.castSucc)]
      simp only [materializeCiphertext_eq]
      rw [show BitString.listBlock β (polyResidues a) r = polyResidues (a' (Fin.last r)) from by
            simpa using ha' (Fin.last r),
        keyBundleResidues_eq (fun _ _ _ => NeZero.pos q), rgswExternalProductResidues_eq]
  rw [multiBitBlindRotateAccResidues, ite_eq_right (NeZero.ne q), hb, hzip,
    ctMonomialMulResidues_eq, multiBitBlindRotateAcc_eq, materializeCiphertext_eq]
  exact hfold k bk (BitString.block a) (acc₀.mulConst (negacyclicMonomial (2 * d - b.val)))
    fun g => (BitString.listBlock_ofFn (fun i => (a i).val) g).trans
      (congrArg List.ofFn (funext fun i => BitString.block_apply _ g i))

/-- `multiBitBlindRotateResidues` agrees with `TFHE.multiBitBlindRotate` whenever
`d ≠ 0 → 0 < q`. -/
theorem multiBitBlindRotateResidues_eq {d q ℓ k β : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (a : Fin (k * β) → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    multiBitBlindRotateResidues d q b_g ℓ β (multiBitBKResidues bk) (polyResidues a) b.val
        (polyResidues tv.coeffs) =
      ctResidues (multiBitBlindRotate b_g bk a b tv) := by
  have hzero : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [multiBitBlindRotateResidues, hzero]
  change multiBitBlindRotateAccResidues d q b_g ℓ β (multiBitBKResidues bk) (polyResidues a) b.val
    (ctResidues ⟨0, tv⟩) = _
  rw [multiBitBlindRotateAccResidues_eq hq, multiBitBlindRotate_eq]

/-- `multiBitPBSResidues` agrees with `TFHE.multiBitPBS` for all nonzero `d` and `q`. -/
theorem multiBitPBSResidues_eq {d q ℓ ℓ_ks k β : ℕ} [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ)
    (ksk : LWEKeySwitchKey d (k * β) q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext (k * β) q) :
    multiBitPBSResidues d q b_g b_ks ℓ ℓ_ks β (multiBitBKResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
      lweCtResidues (multiBitPBS b_g b_ks bk ksk f ct) := by
  have hlen : (lweCtResidues ct).1.length = k * β := by simp [lweCtResidues, polyResidues]
  rw [multiBitPBSResidues]
  dsimp only
  rw [lweModSwitchResidues_eq, hlen, lweCtResidues,
    multiBitBlindRotateResidues_eq (fun _ => NeZero.pos q),
    sampleExtractResidues_eq, lweKeySwitchResidues_eq, multiBitPBS_eq, materializeLWECt_eq]

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

@[fun_prop]
private theorem computableInPolyTime_listBlock {α : Type} {enc : α ↪ List Bool}
    {β g : α → ℕ} {l : α → List ℕ}
    (hβ : ComputableInPolyTime β enc encNat) (hg : ComputableInPolyTime g enc encNat)
    (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => BitString.listBlock (β x) (l x) (g x)) enc (encList encNat) := by
  have hd := ComputableInPolyTime.binary_min_unary' (by realize_ppt : ComputableInPolyTime
    (fun x => (l x).length) enc encUnary) (ComputableInPolyTime.binary_mul' hg hβ)
  have hdropped : ComputableInPolyTime (fun x => (l x).drop (g x * β x)) enc (encList encNat) :=
    (ComputableInPolyTime.listDropWithInput hl hd).of_enc_eq fun x =>
      congrArg (encList encNat) <| by
        rcases le_total (l x).length (g x * β x) with h | h
        · rw [Nat.min_eq_left h, List.drop_eq_nil_of_le (Nat.le_refl _), List.drop_eq_nil_of_le h]
        · rw [Nat.min_eq_right h]
  have ht := ComputableInPolyTime.binary_min_unary' (by realize_ppt : ComputableInPolyTime
    (fun x => ((l x).drop (g x * β x)).length) enc encUnary) hβ
  exact (ComputableInPolyTime.listTakeWithInput hdropped ht).of_enc_eq fun x =>
    congrArg (encList encNat) <| by
      rcases le_total ((l x).drop (g x * β x)).length (β x) with h | h
      · rw [BitString.listBlock, Nat.min_eq_left h, List.take_of_length_le (Nat.le_refl _),
          List.take_of_length_le h]
      · rw [BitString.listBlock, Nat.min_eq_right h]

private theorem computableInPolyTime_keyBundlePart {α : Type} {enc : α ↪ List Bool}
    {d q ℓ : α → ℕ}
    {bk_g : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {exps : α → List ℕ}
    {pick : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbk_g : ComputableInPolyTime bk_g enc encBKResidues)
    (hexps : ComputableInPolyTime exps enc (encList encNat))
    (hpick : ComputableInPolyTime pick encRGSWResidues (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x =>
        (List.range (min (pick ((bk_g x).getD 0 ([], []))).length (ℓ x))).map fun j =>
          let terms := ((bk_g x).zip (exps x)).map fun (entry, e) =>
            ctMonomialMulResidues (d x) (q x) e ((pick entry).getD j ([], []))
          ((List.range (d x)).map fun c => (terms.map fun ct => ct.1.getD c 0 % q x).sum % q x,
           (List.range (d x)).map fun c => (terms.map fun ct => ct.2.getD c 0 % q x).sum % q x))
      enc (encList encCtResidues) := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hzip : ComputableInPolyTime (fun x => (bk_g x).zip (exps x))
      enc (encList (encProd encRGSWResidues encNat)) := by realize_ppt
  have hp0 := hpick.comp (ComputableInPolyTime.listGetD_binary (encA := encRGSWResidues)
    (encL := encBKResidues) ([], []) hbk_g (ComputableInPolyTime.const 0))
  have hrangeJ := ComputableInPolyTime.range_binary'
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime
        (fun x => (pick ((bk_g x).getD 0 ([], []))).length) enc encUnary) hℓ)
  have hterms := ComputableInPolyTime.mapWith
    (computableInPolyTime_ctMonomialMulResidues
      (hd.comp (hfst.comp (ComputableInPolyTime.fst _ _)))
      (hq.comp (hfst.comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd encRGSWResidues encNat).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.listGetD_binary (encA := encCtResidues)
        (encL := encList encCtResidues) ([], [])
        (hpick.comp ((ComputableInPolyTime.fst _ encNat).comp (ComputableInPolyTime.snd _ _)))
        ((ComputableInPolyTime.snd enc encNat).comp (ComputableInPolyTime.fst _ _))))
    ComputableInPolyTime.id' (hzip.comp hfst)
  have hsumList : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encNat) encNat := by
    realize_ppt
  have hsumCoord (sel : List ℕ × List ℕ → List ℕ)
      (hsel : ComputableInPolyTime sel encCtResidues (encList encNat)) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.binary_mod'
        (hsumList.comp (ComputableInPolyTime.mapWith
          (ComputableInPolyTime.binary_mod'
            (ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
              (hsel.comp (ComputableInPolyTime.snd _ encCtResidues))
              ((ComputableInPolyTime.snd _ encNat).comp (ComputableInPolyTime.fst _ encCtResidues)))
            ((hq.comp hfst).comp ((ComputableInPolyTime.fst _ encNat).comp
              (ComputableInPolyTime.fst _ encCtResidues))))
          ComputableInPolyTime.id' (hterms.comp (ComputableInPolyTime.fst _ encNat))))
        ((hq.comp hfst).comp (ComputableInPolyTime.fst _ encNat)))
      ComputableInPolyTime.id' (ComputableInPolyTime.range_binary' (hd.comp hfst))
  exact ComputableInPolyTime.mapWith
    ((hsumCoord Prod.fst (ComputableInPolyTime.fst _ _)).prod
      (hsumCoord Prod.snd (ComputableInPolyTime.snd _ _)))
    ComputableInPolyTime.id' hrangeJ

/-- `keyBundleResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`ℓ`, `bk_g`, and `a_g` (hence `β` is binary/implicit in `bk_g`). -/
@[fun_prop]
theorem computableInPolyTime_keyBundleResidues {α : Type} {enc : α ↪ List Bool}
    {d q ℓ : α → ℕ}
    {bk_g : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a_g : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbk_g : ComputableInPolyTime bk_g enc encBKResidues)
    (ha_g : ComputableInPolyTime a_g enc (encList encNat)) :
    ComputableInPolyTime (fun x => keyBundleResidues (d x) (q x) (ℓ x) (bk_g x) (a_g x))
      enc encRGSWResidues := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hsumList : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encNat) encNat := by
    realize_ppt
  have hbit := ComputableInPolyTime.ite'
    (ComputableInPolyTime.binary_testBit_binary
      ((ComputableInPolyTime.snd enc encNat).comp (ComputableInPolyTime.fst _ encNat))
      (ComputableInPolyTime.snd _ encNat))
    (ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      (ha_g.comp (hfst.comp (ComputableInPolyTime.fst _ encNat)))
      (ComputableInPolyTime.snd _ encNat))
    (ComputableInPolyTime.const 0)
  have hd1 : ComputableInPolyTime (fun p : α × ℕ => d p.1) (encProd enc encNat) encUnary :=
    hd.comp hfst
  have h2d : ComputableInPolyTime (fun p : α × ℕ => 2 * d p.1) (encProd enc encNat) encNat := by
    realize_ppt
  have hcond : ComputableInPolyTime (fun p : α × ℕ => decide (d p.1 = 0))
      (encProd enc encNat) encBool := by realize_ppt
  have hexp : ComputableInPolyTime
      (fun p : α × ℕ => if d p.1 = 0 then 0
        else ((List.range (a_g p.1).length).map fun i =>
          if p.2.testBit i then (a_g p.1).getD i 0 else 0).sum % (2 * d p.1))
      (encProd enc encNat) encNat :=
    (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod'
        (hsumList.comp (ComputableInPolyTime.mapWith hbit ComputableInPolyTime.id'
          (ComputableInPolyTime.range_binary'
            (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (a_g p.1).length)
              (encProd enc encNat) encUnary)))) h2d)).of_enc_eq fun _ => by simp
  have hexps := ComputableInPolyTime.mapWith hexp ComputableInPolyTime.id'
    (ComputableInPolyTime.range_binary'
      (by realize_ppt : ComputableInPolyTime (fun x => (bk_g x).length) enc encUnary))
  exact ((computableInPolyTime_keyBundlePart hd hq hℓ hbk_g hexps
      (ComputableInPolyTime.fst _ _)).prod
    (computableInPolyTime_keyBundlePart hd hq hℓ hbk_g hexps
      (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => by simp [keyBundleResidues]

private theorem rgswExternalProductResidues_inv (d q b ℓ : ℕ) (hq : q ≠ 0)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (acc : List ℕ × List ℕ) :
    let out := rgswExternalProductResidues d q b ℓ C acc
    out.1.length ≤ d ∧ out.2.length ≤ d ∧
      (∀ r ∈ out.1, r < q) ∧ (∀ r ∈ out.2, r < q) := by
  have hadd (u₁ u₂ r₁ r₂ : List (List ℕ)) :
      (addResidues q (negacyclicInnerResidues d q u₁ r₁)
        (negacyclicInnerResidues d q u₂ r₂)).length ≤ d ∧
      ∀ r ∈ addResidues q (negacyclicInnerResidues d q u₁ r₁)
        (negacyclicInnerResidues d q u₂ r₂), r < q :=
    ⟨by simp [addResidues, negacyclicInnerResidues],
     fun _ hr => by
       rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
       exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩
  exact ⟨(hadd _ _ _ _).1, (hadd _ _ _ _).1, (hadd _ _ _ _).2, (hadd _ _ _ _).2⟩

/-- `multiBitBlindRotateAccResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b_g`, `ℓ`, `β`, `b`, `bk`, `a`, and `acc₀`. -/
@[fun_prop]
theorem computableInPolyTime_multiBitBlindRotateAccResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ β b : α → ℕ}
    {bk : α → List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))}
    {a : α → List ℕ} {acc₀ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hβ : ComputableInPolyTime β enc encNat)
    (hbk : ComputableInPolyTime bk enc encMultiBitBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat)) (hb : ComputableInPolyTime b enc encNat)
    (hacc₀ : ComputableInPolyTime acc₀ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => multiBitBlindRotateAccResidues (d x) (q x) (b_g x) (ℓ x) (β x)
        (bk x) (a x) (b x) (acc₀ x))
      enc encCtResidues := by
  let par (x : α) := (((d x, q x), (b_g x, ℓ x)), (β x, a x))
  let init (x : α) := if q x = 0 then ([], [])
    else ctMonomialMulResidues (d x) (q x)
      (if d x = 0 then 0 else 2 * d x - b x % (2 * d x)) (acc₀ x)
  let step (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ)) (acc : List ℕ × List ℕ)
      (e : ℕ × List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) :=
    if p.1.1.2 = 0 then ([], []) else rgswExternalProductResidues p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
      (keyBundleResidues p.1.1.1 p.1.1.2 p.1.2.2 e.2 (BitString.listBlock p.2.1 p.2.2 e.1)) acc
  let inv (x : α) (acc : List ℕ × List ℕ) := if q x = 0 then acc = ([], [])
    else acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  refine (ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
      (encProd encNat (encList encNat))) (encA := encProd encNat encBKResidues)
    (encL := encList (encProd encNat encBKResidues)) (encB := encCtResidues)
    (par := par) (list := fun x => (List.range (bk x).length).zip (bk x))
    (init := init) (step := step)
    (hpar := by realize_ppt)
    (hlist := by
      have := ComputableInPolyTime.range_binary'
        (by realize_ppt : ComputableInPolyTime (fun x => (bk x).length) enc encUnary)
      realize_ppt)
    (hinit := by dsimp only [init]
                 realize_ppt)
    (hstep := by dsimp only [step]
                 realize_ppt)
    inv
    (fun x => by
      by_cases hqx : q x = 0 <;> simp only [inv, init, ctMonomialMulResidues, hqx, ↓reduceIte]
      have hmon (e : ℕ) (p : List ℕ) : (monomialMulResidues (d x) (q x) e p).length ≤ d x ∧
          ∀ r ∈ monomialMulResidues (d x) (q x) e p, r < q x :=
        ⟨by simp [monomialMulResidues], fun _ hr => by
          rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
          split_ifs <;> exact Nat.mod_lt _ (Nat.pos_of_ne_zero hqx)⟩
      exact ⟨(hmon _ _).1, (hmon _ _).1, (hmon _ _).2, (hmon _ _).2⟩)
    (fun x acc _ _ hinv => by
      by_cases hqx : q x = 0 <;> simp only [inv, step, par, hqx, ↓reduceIte] at hinv ⊢
      exact rgswExternalProductResidues_inv (d x) (q x) (b_g x) (ℓ x) hqx _ acc)
    (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) (by growth_poly)
    (fun x acc hinv => by
      by_cases hqx : q x = 0
      · simp only [inv, hqx, ite_true] at hinv
        simp [hinv, encCtResidues, encProd_apply, encList_nil]
      · simp only [inv, hqx, ite_false] at hinv
        have hlen (l : List ℕ) (hl : l.length ≤ d x) (hb : ∀ r ∈ l, r < q x) :=
          length_encList_le_mul encNat hl fun _ hr => length_encNat_mono (hb _ hr).le
        have := hlen acc.1 hinv.1 hinv.2.2.1
        have := hlen acc.2 hinv.2.1 hinv.2.2.2
        simp only [encCtResidues, encProd_apply, List.length_append, length_delimit]
        linarith)).of_enc_eq fun x => congrArg encCtResidues <| by
    by_cases hqx : q x = 0 <;>
      simp only [multiBitBlindRotateAccResidues, init, step, par, hqx, ↓reduceIte]
    exact (List.foldl_fixed' (fun _ => rfl) _).symm

/-- `multiBitBlindRotateResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `b_g`, `ℓ`, `β`, `b`, `bk`, `a`, and `tv`. -/
@[fun_prop]
theorem computableInPolyTime_multiBitBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ β b : α → ℕ}
    {bk : α → List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hβ : ComputableInPolyTime β enc encNat)
    (hbk : ComputableInPolyTime bk enc encMultiBitBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat)) (hb : ComputableInPolyTime b enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => multiBitBlindRotateResidues (d x) (q x) (b_g x) (ℓ x) (β x)
        (bk x) (a x) (b x) (tv x))
      enc encCtResidues := by
  realize_ppt [multiBitBlindRotateResidues]

/-- `multiBitPBSResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `β`, `bk`, `ksk`, `lut`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_multiBitPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks β : α → ℕ}
    {bk : α → List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))}
    {ksk : α → List (List (List ℕ × ℕ))} {lut : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hβ : ComputableInPolyTime β enc encNat)
    (hbk : ComputableInPolyTime bk enc encMultiBitBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => multiBitPBSResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x) (β x)
        (bk x) (ksk x) (lut x) (ct x))
      enc encLWECtResidues := by
  realize_ppt [multiBitPBSResidues]

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: non-degenerate `β = 2, k = 1, d = 2, q = 17, b_g = 2, ℓ = 3, b_ks = 2, ℓ_ks = 3`, four
-- distinct nonzero RGSW entries in `bk 0`, nonzero `s_in = ![true, false]`, `S = ![3, -2]`,
-- errors, `ksk`, negacyclic LUT, and `ct_in = ⟨![5, 7], 3⟩`, verifying `multiBitPBSResidues_eq`
-- and pinning the exact concrete `keyBundleResidues` and `multiBitPBSResidues` outputs.
private example :
    let s_in : Fin (1 * 2) → Bool := ![true, false]
    let S : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, -2]
    let mkRGSW (idx : ℕ) (μ : Negacyclic (ZMod 17) 2) : RGSWCiphertext 2 17 3 :=
      { maskPart := fun j =>
          let a0 : Negacyclic (ZMod 17) 2 :=
            Negacyclic.ofCoeffs ![((idx * 3 + j.val * 2 + 1 : ℕ) : ZMod 17),
              ((idx + j.val * 5 + 2 : ℕ) : ZMod 17)]
          let e0 : Negacyclic (ZMod 17) 2 :=
            Negacyclic.ofCoeffs ![if (idx + j.val) % 2 = 0 then 1 else -1,
              if j.val % 2 = 0 then 1 else 0]
          ⟨a0, a0 * S - ((2 ^ (j.val * 2) : ℕ) : ZMod 17) • (μ * S) + e0⟩
        bodyPart := fun j =>
          let a1 : Negacyclic (ZMod 17) 2 :=
            Negacyclic.ofCoeffs ![((idx * 2 + j.val * 3 + 4 : ℕ) : ZMod 17),
              ((idx * 5 + j.val + 1 : ℕ) : ZMod 17)]
          let e1 : Negacyclic (ZMod 17) 2 :=
            Negacyclic.ofCoeffs ![if (idx + j.val) % 3 = 0 then -1 else 1,
              if idx % 2 = 0 then 1 else -1]
          ⟨a1, a1 * S + ((2 ^ (j.val * 2) : ℕ) : ZMod 17) • μ + e1⟩ }
    let bk : Fin 1 → (Fin 2 → Bool) → RGSWCiphertext 2 17 3 := fun g v =>
      let idx := (BitString.equivFin 2 v).val
      mkRGSW idx (if BitString.block s_in g = v then 1 else 0)
    let ksk : LWEKeySwitchKey 2 (1 * 2) 17 3 :=
      ⟨fun j r =>
        let am : Fin (1 * 2) → ZMod 17 :=
          ![((j.val * 3 + r.val * 2 + 1 : ℕ) : ZMod 17),
            ((j.val * 2 + r.val * 5 + 3 : ℕ) : ZMod 17)]
        let ek : ZMod 17 := if (j.val + r.val) % 2 = 0 then 1 else -1
        ⟨am, am ⬝ᵥ binarySecret 17 s_in + ((2 ^ (r.val * 2) : ℕ) : ZMod 17) * S.coeffs j + ek⟩⟩
    let f : ZMod (2 * 2) → ZMod 17 := fun x =>
      match x.val with | 0 => 1 | 1 => 3 | 2 => -1 | _ => -3
    let ct_in : LWECiphertext (1 * 2) 17 := ⟨![5, 7], 3⟩
    multiBitPBSResidues 2 17 2 2 3 3 2 (multiBitBKResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (multiBitPBS 2 2 bk ksk f ct_in) ∧
    multiBitPBSResidues 2 17 2 2 3 3 2 (multiBitBKResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) = ([14, 8], 13) ∧
    keyBundleResidues 2 17 3 (multiBitGroupBKResidues (bk 0)) [1, 2] =
      ([([13, 9], [4, 15]), ([13, 9], [15, 6]), ([13, 9], [8, 4])],
       [([6, 3], [5, 0]), ([6, 3], [9, 1]), ([6, 3], [7, 11])]) :=
  ⟨multiBitPBSResidues_eq 2 2 _ _ _ _, by decide, by decide⟩

-- W2: closed `0`-binder boundaries (`d = 0`, `k = 0`, `β = 0`, `ℓ = 0`, `b_g = 0`, `q = 1`, and
-- `q = 0` agreement cases invoking `*_eq`), plus concrete `≠` separation counterexamples backing
-- every kept `0 < q` guard (`keyBundleResidues_eq`, `multiBitBlindRotateAccResidues_eq`,
-- `multiBitBlindRotateResidues_eq`, and `multiBitPBSResidues_eq`).
private example :
    keyBundleResidues 0 0 1 [([([], [])], [([], [])])] [] = ([([], [])], [([], [])]) ∧
    keyBundleResidues 2 0 0 [([], [])] [1, 2] = ([], []) ∧
    keyBundleResidues 2 0 1 (multiBitGroupBKResidues (d := 2) (q := 0) (ℓ := 1) (β := 0)
        fun _ => ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩,
                  fun _ => ⟨Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]⟩⟩) [] =
      rgswResidues (keyBundle (d := 2) (q := 0) (ℓ := 1) (β := 0)
        (fun _ => ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩,
                   fun _ => ⟨Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]⟩⟩)
        Fin.elim0) ∧
    multiBitBlindRotateAccResidues 0 0 0 0 0 [] [] 0 ([], []) = ([], []) ∧
    multiBitBlindRotateResidues 2 1 0 0 0 [] [] 0 [0, 0] = ([0, 0], [0, 0]) ∧
    multiBitPBSResidues 2 1 0 0 0 0 0 [] [] [0, 0] ([], 0) = ([], 0) ∧
    keyBundleResidues 1 0 1
        (multiBitGroupBKResidues (d := 1) (q := 0) (ℓ := 1) (β := 1)
          fun v => if v 0 then ⟨fun _ => ⟨1, 0⟩, fun _ => ⟨0, 0⟩⟩
                   else ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) [1] ≠
      rgswResidues (keyBundle (d := 1) (q := 0) (ℓ := 1) (β := 1)
        (fun v => if v 0 then ⟨fun _ => ⟨1, 0⟩, fun _ => ⟨0, 0⟩⟩
                  else ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) ![1]) ∧
    multiBitBlindRotateAccResidues 1 0 0 0 0 [] [] 0 ([0], [0]) ≠
      ctResidues (multiBitBlindRotateAcc (d := 1) (q := 0) (ℓ := 0) (k := 0) (β := 0) 0
        Fin.elim0 Fin.elim0 0 ⟨0, 0⟩) ∧
    multiBitBlindRotateResidues 1 0 0 0 0 [] [] 0 [0] ≠
      ctResidues (multiBitBlindRotate (d := 1) (q := 0) (ℓ := 0) (k := 0) (β := 0) 0
        Fin.elim0 Fin.elim0 0 0) ∧
    multiBitPBSResidues 1 0 0 0 0 0 0 [] [] [1] ([], 0) ≠
      lweCtResidues (multiBitPBS (d := 1) (q := 0) (ℓ := 0) (ℓ_ks := 0) (k := 0) (β := 0) 0 0
        Fin.elim0 ⟨fun _ => Fin.elim0⟩ (fun _ => 1) ⟨Fin.elim0, 0⟩) := by
  refine ⟨by decide, by decide, keyBundleResidues_eq (fun _ _ h => absurd rfl h) _ _,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun C => (C.1.getD 0 ([], [])).1.getD 0 0) h
    have hL : (keyBundleResidues 1 0 1
        (multiBitGroupBKResidues (d := 1) (q := 0) (ℓ := 1) (β := 1)
          fun v => if v 0 then ⟨fun _ => ⟨1, 0⟩, fun _ => ⟨0, 0⟩⟩
                   else ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) [1]).1.getD 0 ([], []) |>.1.getD 0 0 =
        0 := by decide
    rw [hL] at h1
    rw [rgswResidues] at h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one, dite_true,
      Option.getD_some, keyBundle_maskPart, materializeCiphertext_eq, ctResidues, polyResidues,
      show ∀ (f : (Fin 1 → Bool) → Negacyclic (ZMod 0) 1),
        ∑ v : Fin 1 → Bool, f v = f (fun _ => false) + f (fun _ => true) from fun f => by
        rw [Fintype.sum_equiv ((BitString.equivFin 1).trans (finCongr (pow_one 2))) f
          (fun idx => f ((BitString.equivFin 1).symm (finCongr (pow_one 2).symm idx)))
          (fun _ => by simp), Fin.sum_univ_two]
        have hf : (BitString.equivFin 1).symm 0 = fun _ => false :=
          funext fun i => by
            rw [BitString.equivFin_symm_apply]
            fin_cases i
            decide
        have ht : (BitString.equivFin 1).symm 1 = fun _ => true :=
          funext fun i => by
            rw [BitString.equivFin_symm_apply]
            fin_cases i
            decide
        simp [hf, ht]] at h1
    revert h1
    decide
  · intro h
    have h1 := congrArg (fun ct => ct.1.length) h
    simp [multiBitBlindRotateAccResidues, ctResidues, polyResidues] at h1
  · intro h
    have h1 := congrArg (fun ct => ct.1.length) h
    simp [multiBitBlindRotateResidues, multiBitBlindRotateAccResidues, ctResidues,
      polyResidues] at h1
  · intro h
    have h1 := congrArg Prod.snd h
    rw [multiBitPBS_eq, materializeLWECt_eq, lweCtResidues, lweKeySwitch_body,
      sampleExtract_body, multiBitBlindRotate_eq, multiBitBlindRotateAcc_eq] at h1
    simp only [Fin.foldl_zero, Fin.sum_univ_zero, materializeCiphertext_eq, Ciphertext.mulConst,
      mul_one, multiBitPBSResidues, multiBitBlindRotateResidues,
      multiBitBlindRotateAccResidues, sampleExtractResidues, lweKeySwitchResidues, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none, Nat.mod_zero,
      List.length_nil, Nat.min_zero, List.range_zero, List.map_nil, Int.natCast_zero,
      Int.emod_zero, lweModSwitch_body] at h1
    have hms0 : (ZMod.modulusSwitch 2 (0 : ZMod 0)).val = 0 := by
      simp [ZMod.modulusSwitch]
    rw [hms0] at h1
    revert h1
    decide

end Cslib.Crypto.RLWE.TFHE
