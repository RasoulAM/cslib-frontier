/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixDiv

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.Nat.Clog

/-!
# Native TFHE Radix Select, Equality, Multiplication, and Division: Definitions and Equivalences

Defines the word-level `List ℕ` realizations (`tfheMaskLimbResidues`, `tfheRadixSelectResidues`,
`tfheRadixMaxResidues`, `tfheRadixMinResidues`, `tfheRadixEqResidues`, `tfheRadixMulLimbResidues`,
`tfheRadixMulModResidues`, `tfheRadixMulResidues`, `tfheRadixDivModRemResidues`,
`tfheRadixDivModStepResidues`, and `tfheRadixDivModResidues`) and proves their exact semantic
equivalence theorems against `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMul` and `RadixDiv`.
Polynomial-time certificates live in `RadixMulDivNative.PolyTime`; the composed phase pipeline,
concrete witnesses, and guard separations live in `RadixMulDivNative`.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheMaskLimbResidues`, `Cslib.Crypto.RLWE.TFHE.tfheRadixSelectResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMaxResidues`, `Cslib.Crypto.RLWE.TFHE.tfheRadixMinResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixEqResidues`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixMulLimbResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMulModResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMulResidues`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModRemResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModStepResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModResidues`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheMaskLimbResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixSelectResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMaxResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMinResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixEqResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMulLimbResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMulModResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixMulResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModRemResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModStepResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModResidues_eq`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### 1. Native Operations -/

/-- Native single-limb masking realizing `TFHE.tfheMaskLimb`. -/
@[expose] def tfheMaskLimbResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ct_mask ct_x : List ℕ × ℕ) : List ℕ × ℕ :=
  let f := radixLUTResidues (2 * B) d q (fun u => if u < B then 0 else u - B)
  fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
    cbk ksk f (lweAddResidues q ct_x ct_mask)

/-- Native `k`-limb radix-`B` multiplexer realizing `TFHE.tfheRadixSelect`. -/
@[expose] def tfheRadixSelectResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ct_b : List ℕ × ℕ) (A C : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let fA := radixLUTResidues (2 * B) d q (fun u => if u % 2 = 1 then B else 0)
  let fC := radixLUTResidues (2 * B) d q (fun u => if u % 2 = 1 then 0 else B)
  let fId := radixLUTResidues (2 * B) d q id
  let mA := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk fA ct_b
  let mC := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk fC ct_b
  (A.zip C).map fun (a_i, c_i) =>
    let sA := tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk mA a_i
    let sC := tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk mC c_i
    fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk fId (lweAddResidues q sA sC)

/-- Native `k`-limb unsigned maximum realizing `TFHE.tfheRadixMax`. -/
@[expose] def tfheRadixMaxResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A C : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let n := (A.headD ([], 0)).1.length
  let lt := tfheRadixLtResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk A C
  tfheRadixSelectResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk lt C A

/-- Native `k`-limb unsigned minimum realizing `TFHE.tfheRadixMin`. -/
@[expose] def tfheRadixMinResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A C : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let n := (A.headD ([], 0)).1.length
  let lt := tfheRadixLtResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk A C
  tfheRadixSelectResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk lt A C

/-- Native `k`-limb unsigned equality realizing `TFHE.tfheRadixEq`. Takes unary `n` so empty
operand lists preserve the output mask dimension of `lweConstResidues`. -/
@[expose] def tfheRadixEqResidues (n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A C : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  let fEq := radixLUTResidues (2 * B) d q (fun u => if u = B - 1 then 1 else 0)
  let fAnd := radixLUTResidues (2 * B) d q (fun u => if u = 2 then 1 else 0)
  (A.zip C).foldl
    (fun acc (a_i, c_i) =>
      let diff := lweAddResidues q a_i (negateLimbResidues B q c_i)
      let eq_i := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk fEq diff
      fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk fAnd (lweAddResidues q acc eq_i))
    (lweConstResidues n (2 * B) q 1)

/-- Native scalar-limb multiplication realizing `TFHE.tfheRadixMulLimb` over `Nat.clog 2 B =
(B - 1).size` MSB-first steps, keeping `B` binary (`encNat`). -/
@[expose] def tfheRadixMulLimbResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A : List (List ℕ × ℕ)) (ct_y : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  let n := ct_y.1.length
  let w := (B - 1).size
  let zeroCt := lweConstResidues n (2 * B) q 0
  (List.range w).foldl
    (fun acc r =>
      let dbl := (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk acc acc zeroCt).1
      let fBit := radixLUTResidues (2 * B) d q
        (fun u => if (u >>> (w - 1 - r)) % 2 = 1 then B else 0)
      let mask := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk fBit ct_y
      let term := A.map
        (tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk mask)
      (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk dbl term zeroCt).1)
    (List.replicate A.length zeroCt)

/-- Native modular `m`-limb multiplication realizing `TFHE.tfheRadixMulMod` via linear limb
shifting (`replicate`/`append`/`take`). Takes unary `n` and `m` for `k = 0`. -/
@[expose] def tfheRadixMulModResidues (n m d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let zeroCt := lweConstResidues n (2 * B) q 0
  let pad := List.replicate m zeroCt
  (B_ct.foldl
    (fun (acc, j) b_j =>
      let shifted := (List.replicate j zeroCt ++ A ++ pad).take m
      let prod := tfheRadixMulLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk shifted b_j
      ((tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk acc prod zeroCt).1, j + 1))
    (pad, 0)).1

/-- Native exact `2 * k`-limb multiplication realizing `TFHE.tfheRadixMul` (no `n` or `m` unary
parameter required, since `k = 0` returns `[]`). -/
@[expose] def tfheRadixMulResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let n := (A.headD ([], 0)).1.length
  tfheRadixMulModResidues n (2 * A.length) d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
    cbk ksk A B_ct

/-- Native single-bit restoring remainder step realizing `TFHE.tfheRadixDivModRem`, guarding
`w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w` before evaluating `2 ^ w` so `w` stays binary (`encNat`). -/
@[expose] def tfheRadixDivModRemResidues (d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (aVec bExt rem : List (List ℕ × ℕ)) (step : ℕ) : (List ℕ × ℕ) × List (List ℕ × ℕ) :=
  let n := (aVec.headD ([], 0)).1.length
  let k := aVec.length
  if w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w then
    let z := (List.replicate n 0, 0)
    (z, List.replicate k z)
  else
    let w' := min (q.size - 1) w
    let B := 2 ^ w'
    let zeroCt := lweConstResidues n (2 * B) q 0
    let idx := w' * k - 1 - step
    let fBit := radixLUTResidues (2 * B) d q (fun u => (u >>> (idx % w')) % 2)
    let bit_a := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk fBit (aVec.getD (idx / w') zeroCt)
    let rem_ext := rem ++ [zeroCt]
    let rem2 := (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk rem_ext rem_ext bit_a).1
    let sub := tfheRadixSubResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk rem2 bExt
    let cout := sub.2
    let rem_next := tfheRadixSelectResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk cout (sub.1.take k) (rem2.take k)
    (cout, rem_next)

/-- Native single MSB-first restoring division step realizing `TFHE.tfheRadixDivModStep`, keeping
`w` binary (`encNat`). -/
@[expose] def tfheRadixDivModStepResidues (d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (aVec bExt quot rem : List (List ℕ × ℕ)) (step : ℕ) :
    List (List ℕ × ℕ) × List (List ℕ × ℕ) :=
  let n := (aVec.headD ([], 0)).1.length
  let k := aVec.length
  if w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w then
    let z := (List.replicate n 0, 0)
    (List.replicate k z, List.replicate k z)
  else
    let w' := min (q.size - 1) w
    let B := 2 ^ w'
    let (cout, rem_next) := tfheRadixDivModRemResidues d q w' b_br b_ks b_pf b_out
      ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk aVec bExt rem step
    let quot_next := (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk quot quot cout).1
    (quot_next, rem_next)

/-- Native `k`-limb restoring radix-`2 ^ w` integer division realizing `TFHE.tfheRadixDivMod`,
guarding `w = 0 ∨ A.length = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w` before evaluating `2 ^ w` so `w`
stays binary (`encNat`). Derives mask length `n` from `A.headD` (unused when `A = []`). -/
@[expose] def tfheRadixDivModResidues (d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) : List (List ℕ × ℕ) × List (List ℕ × ℕ) :=
  let n := (A.headD ([], 0)).1.length
  let k := A.length
  if w = 0 ∨ k = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w then
    let z := lweConstResidues n 2 q 0
    (List.replicate k z, List.replicate k z)
  else
    let w' := min (q.size - 1) w
    let B := 2 ^ w'
    let zeroCt := lweConstResidues n (2 * B) q 0
    let init := List.replicate k zeroCt
    let bExt := B_ct ++ [zeroCt]
    (List.range (w' * k)).foldl
      (fun (quot, rem) step =>
        tfheRadixDivModStepResidues d q w' b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          cbk ksk A bExt quot rem step)
      (init, init)

/-! ### 2. Private Zero-LUT and Collapse Helpers -/

private theorem radixLUT_eq_zero_of_spec (B d q : ℕ) (g : ℕ → ℕ)
    (h : B = 0 ∨ q < 2 * B ∨ (d < B ∧ g 0 = 0) ∨ ∀ v < 2 * B, g v = 0) :
    radixLUTResidues (2 * B) d q g = List.replicate (2 * d) 0 ∧
      radixLUT (2 * B) d q g = fun _ => 0 := by
  rcases h with hB | hq | ⟨hlt, hg⟩ | hgv
  · exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
        simp [radixLUTResidues, hB],
      funext fun _ => by simp [radixLUT, hB]⟩
  · have hq0 : q / (2 * B) = 0 := Nat.div_eq_of_lt hq
    exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
        simp [radixLUTResidues, hq0],
      funext fun _ => by simp [radixLUT, hq0]⟩
  · have hw : 2 * d / (2 * B) = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
        simp [radixLUTResidues, hw, hg],
      funext fun _ => by simp [radixLUT, hw, hg]⟩
  · by_cases hB : B = 0
    · exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
          simp [radixLUTResidues, hB],
        funext fun _ => by simp [radixLUT, hB]⟩
    · have hpos : 0 < 2 * B := by omega
      exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
          simp [radixLUTResidues, hgv _ (Nat.mod_lt _ hpos)],
        funext fun _ => by simp [radixLUT, hgv _ (Nat.mod_lt _ hpos)]⟩

private theorem lweAddResidues_len (q : ℕ) (a b : List ℕ × ℕ) (ha : a.1.length = b.1.length) :
    (lweAddResidues q a b).1.length = a.1.length := by
  simp [lweAddResidues, addResidues, ha]

private theorem lweCt_zero_res (n q : ℕ) :
    lweCtResidues (⟨0, 0⟩ : LWECiphertext n q) = (List.replicate n 0, 0) :=
  Prod.ext polyResidues_zero (by simp [lweCtResidues])

private theorem radixLUT_eq_zero_of_g0 (B d q : ℕ) (g : ℕ → ℕ)
    (hdiv : B = 0 ∨ d < B ∨ q < 2 * B) (hg : g 0 = 0) :
    radixLUTResidues (2 * B) d q g = List.replicate (2 * d) 0 ∧
      radixLUT (2 * B) d q g = fun _ => 0 :=
  radixLUT_eq_zero_of_spec B d q g
    (hdiv.elim Or.inl fun h => h.elim (fun hd => Or.inr (Or.inr (Or.inl ⟨hd, hg⟩)))
      (Or.inr ∘ Or.inl))

private theorem radixAdd_zero_lut {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (hdiv : B = 0 ∨ d < B ∨ q < 2 * B)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) (ct_cin : LWECiphertext n q) :
    (∀ i, (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin).1 i = ⟨0, 0⟩) ∧
      (k ≠ 0 → (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin).2 = ⟨0, 0⟩) := by
  have hm := (radixLUT_eq_zero_of_g0 B d q (· % B) hdiv (Nat.zero_mod B)).2
  have hd' := (radixLUT_eq_zero_of_g0 B d q (· / B) hdiv (Nat.zero_div B)).2
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun h => absurd rfl h⟩
  | succ k ih =>
    have hprev := ih (Fin.init A) (Fin.init B_ct)
    exact ⟨Fin.lastCases
        (by simp [tfheRadixAdd, materializeLWECt_eq, hm, fullDomainPBS_zero_lut])
        (fun j => by simp [tfheRadixAdd, hprev.1 j]),
      fun _ => by simp [tfheRadixAdd, materializeLWECt_eq, hd', fullDomainPBS_zero_lut]⟩

private theorem size_le_succ_iff_lt (q w : ℕ) : q.size ≤ w + 1 ↔ q < 2 * 2 ^ w := by
  rw [Nat.size_le, pow_succ']

private theorem headD_ofFn_mask_len {n q k : ℕ} (hk : k ≠ 0) (A : Fin k → LWECiphertext n q) :
    ((List.ofFn fun i => lweCtResidues (A i)).headD ([], 0)).1.length = n := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k => simp [lweCtResidues, polyResidues]

private theorem divMod_guard_cases {d q w : ℕ} (hw0 : w ≠ 0) :
    (w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w → q < 2 * 2 ^ w ∨ d < 2 ^ w) ∧
    (¬(w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w) →
      min (q.size - 1) w = w ∧ 2 ^ w ≤ d ∧ 2 * 2 ^ w ≤ q) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases hc with h | h | h
    · exact absurd h hw0
    · exact Or.inl ((size_le_succ_iff_lt q w).mp h)
    · exact Or.inr (Nat.size_le.mp h)
  · push Not at hc
    refine ⟨Nat.min_eq_right (by omega), ?_, ?_⟩
    · by_contra hlt
      exact absurd (Nat.size_le.mpr (Nat.lt_of_not_ge hlt)) (not_le_of_gt hc.2.2)
    · by_contra hlt
      exact absurd ((size_le_succ_iff_lt q w).mpr (Nat.lt_of_not_ge hlt)) (not_le_of_gt hc.2.1)

/-! ### 3. Exact Semantic Equivalences -/

/-- `tfheMaskLimbResidues` agrees with `lweCtResidues (TFHE.tfheMaskLimb ...)` whenever
`ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheMaskLimbResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct_mask ct_x : LWECiphertext n q) :
    tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (lweCtResidues ct_mask) (lweCtResidues ct_x) =
      lweCtResidues (tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk ct_mask ct_x) := by
  unfold tfheMaskLimbResidues tfheMaskLimb
  by_cases hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B
  · have hspec : B = 0 ∨ q < 2 * B ∨
        (d < B ∧ (if (0 : ℕ) < B then 0 else 0 - B) = 0) ∨
        ∀ v < 2 * B, (if v < B then 0 else v - B) = 0 := by
      rcases hdiv with hB | hlt | hq
      · exact Or.inr (Or.inr (Or.inr fun v hv => by split_ifs <;> omega))
      · exact Or.inr (Or.inr (Or.inl ⟨hlt, by simp⟩))
      · exact Or.inr (Or.inl hq)
    have hz := radixLUT_eq_zero_of_spec B d q (fun u => if u < B then 0 else u - B) hspec
    rw [hz.1, hz.2, fullDomainPBSResidues_zero_lut, materializeLWECt_eq, materializeLWECt_eq,
      fullDomainPBS_zero_lut, lweCt_zero_res,
      lweAddResidues_len q _ _ (by simp [lweCtResidues, polyResidues])]
    simp [lweCtResidues, polyResidues]
  · push Not at hdiv
    have hB2 : 2 ≤ B := by omega
    have : NeZero q := ⟨by omega⟩
    have ho := fun h1 h2 h3 h4 => hq_odd h1 h2 h3 h4 hB2 hdiv.2.1 hdiv.2.2
    simp only [materializeLWECt_eq, lweAddResidues_eq, radixLUTResidues_eq,
      fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho]

/-- `tfheRadixSelectResidues` agrees with `TFHE.tfheRadixSelect` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixSelectResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct_b : LWECiphertext n q) (A C : Fin k → LWECiphertext n q) :
    tfheRadixSelectResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (lweCtResidues ct_b)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (C i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk ct_b A C).get i) := by
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixSelectResidues, tfheRadixSelect]
  · unfold tfheRadixSelectResidues tfheRadixSelect
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, Vector.get_ofFn, materializeLWECt_eq]
    by_cases hdiv : B = 0 ∨ d < B ∨ q < 2 * B
    · have hzI := radixLUT_eq_zero_of_g0 B d q id hdiv rfl
      have hlen_pbs (f : List ℕ) (ct : List ℕ × ℕ) :
          (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            (circuitBootKeyResidues cbk) (lweKSKResidues ksk) f ct).1.length = ct.1.length := by
        simp [fullDomainPBSResidues, lweKeySwitchResidues]
      have hlenA : (lweCtResidues (A i)).1.length = n := by simp [lweCtResidues, polyResidues]
      have hlenC : (lweCtResidues (C i)).1.length = n := by simp [lweCtResidues, polyResidues]
      have hlenB : (lweCtResidues ct_b).1.length = n := by simp [lweCtResidues, polyResidues]
      simp only [hzI.1, hzI.2, tfheMaskLimbResidues,
        fullDomainPBSResidues_zero_lut, fullDomainPBS_zero_lut, lweAddResidues, addResidues,
        List.length_map, List.length_zip, hlen_pbs, hlenA, hlenC, hlenB, Nat.min_self,
        lweCt_zero_res]
    · push Not at hdiv
      have : NeZero q := ⟨by omega⟩
      have ho := fun h1 h2 h3 h4 => hq_odd hk h1 h2 h3 h4 hdiv.1 hdiv.2.1 hdiv.2.2
      have hm_eq (ct_m ct_x : LWECiphertext n q) :
          tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
            (lweCtResidues ct_m) (lweCtResidues ct_x) =
          lweCtResidues (tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk ct_m ct_x) := by
        unfold tfheMaskLimbResidues tfheMaskLimb
        simp only [materializeLWECt_eq, lweAddResidues_eq, radixLUTResidues_eq,
          fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho]
      simp only [hm_eq, lweAddResidues_eq, radixLUTResidues_eq,
        fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho]

/-- `tfheRadixMaxResidues` agrees with `TFHE.tfheRadixMax` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixMaxResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A C : Fin k → LWECiphertext n q) :
    tfheRadixMaxResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (C i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk A C).get i) := by
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixMaxResidues, tfheRadixSelectResidues, tfheRadixMax, tfheRadixSelect]
  · rw [tfheRadixMaxResidues]
    dsimp only
    rw [headD_ofFn_mask_len hk A,
      tfheRadixLtResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd,
      tfheRadixSelectResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd]
    rfl

/-- `tfheRadixMinResidues` agrees with `TFHE.tfheRadixMin` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixMinResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A C : Fin k → LWECiphertext n q) :
    tfheRadixMinResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (C i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixMin B b_br b_ks b_pf b_out ℓ_out cbk ksk A C).get i) := by
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixMinResidues, tfheRadixSelectResidues, tfheRadixMin, tfheRadixSelect]
  · rw [tfheRadixMinResidues]
    dsimp only
    rw [headD_ofFn_mask_len hk A,
      tfheRadixLtResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd,
      tfheRadixSelectResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd]
    rfl

private theorem foldl_list_range_fin {β γ : Type*} :
    ∀ (s : ℕ) (f1 : β → ℕ → β) (f2 : γ → Fin s → γ) (rep : γ → β),
      (∀ (r : Fin s) (acc : γ), f1 (rep acc) r.val = rep (f2 acc r)) →
      ∀ (init : γ), (List.range s).foldl f1 (rep init) = rep (Fin.foldl s f2 init)
  | 0, _, _, _, _, _ => by simp
  | s + 1, f1, f2, rep, hf, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.foldl_succ_last, foldl_list_range_fin s f1 (fun a r => f2 a r.castSucc) rep
        (fun r a => hf r.castSucc a) init]
    simpa only [Fin.val_last] using hf (Fin.last s) _

private theorem radixEq_step_zero_collapse {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (acc a_i c_i : LWECiphertext n q) :
    let fEq := radixLUTResidues (2 * B) d q (fun u => if u = B - 1 then 1 else 0)
    let fAnd := radixLUTResidues (2 * B) d q (fun u => if u = 2 then 1 else 0)
    fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fAnd
        (lweAddResidues q (lweCtResidues acc)
          (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fEq
            (lweAddResidues q (lweCtResidues a_i) (negateLimbResidues B q (lweCtResidues c_i))))) =
      lweCtResidues (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * B) d q (fun u => if u = 2 then 1 else 0))
        (materializeLWECt (acc + materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * B) d q (fun u => if u = B - 1 then 1 else 0))
          (materializeLWECt (a_i + negateLimb B q c_i))))))) := by
  have hzA := radixLUT_eq_zero_of_spec B d q (fun u => if u = 2 then 1 else 0) <| by
    rcases hdiv with hB | hlt | hq
    · exact Or.inr (Or.inr (Or.inr fun v hv => by split_ifs <;> omega))
    · exact Or.inr (Or.inr (Or.inl ⟨hlt, by simp⟩))
    · exact Or.inr (Or.inl hq)
  dsimp only
  rw [hzA.1, hzA.2, fullDomainPBSResidues_zero_lut, materializeLWECt_eq, materializeLWECt_eq,
    fullDomainPBS_zero_lut, lweCt_zero_res]
  have hlen : (lweCtResidues acc).1.length = n := by simp [lweCtResidues, polyResidues]
  have hlenA : (lweCtResidues a_i).1.length = n := by simp [lweCtResidues, polyResidues]
  have hlenC : (negateLimbResidues B q (lweCtResidues c_i)).1.length = n := by
    simp [negateLimbResidues, lweSubResidues, subResidues, lweConstResidues,
      lweCtResidues, polyResidues]
  have hlen_pbs (f : List ℕ) (ct : List ℕ × ℕ) :
      (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) f ct).1.length = ct.1.length := by
    simp [fullDomainPBSResidues, lweKeySwitchResidues]
  refine Prod.ext ?_ rfl
  simp only [lweAddResidues, addResidues, List.length_map, List.length_zip, hlen_pbs, hlen, hlenA,
    hlenC, Nat.min_self]

/-- `tfheRadixEqResidues` agrees with `lweCtResidues (TFHE.tfheRadixEq ...)` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixEqResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A C : Fin k → LWECiphertext n q) :
    tfheRadixEqResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (C i)) =
      lweCtResidues (tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk A C) := by
  induction k with
  | zero =>
    simp [tfheRadixEqResidues, tfheRadixEq, lweConstResidues_eq]
  | succ k ih =>
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hprev := ih (fun _ => hq_odd hk) (Fin.init A) (Fin.init C)
    unfold tfheRadixEqResidues at hprev ⊢
    rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
      List.zip_append (by simp), List.foldl_append, List.zip_cons_cons, List.zip_nil_right,
      List.foldl_cons, List.foldl_nil]
    change (let fEq := radixLUTResidues (2 * B) d q (fun u => if u = B - 1 then 1 else 0)
            let fAnd := radixLUTResidues (2 * B) d q (fun u => if u = 2 then 1 else 0)
            let acc := (List.ofFn fun i => lweCtResidues (Fin.init A i)).zip
              (List.ofFn fun i => lweCtResidues (Fin.init C i)) |>.foldl _ _
            fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
              (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fAnd
              (lweAddResidues q acc
                (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
                  (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fEq
                  (lweAddResidues q (lweCtResidues (A (Fin.last k)))
                    (negateLimbResidues B q (lweCtResidues (C (Fin.last k)))))))) = _
    dsimp only
    rw [hprev, tfheRadixEq]
    by_cases hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B
    · exact radixEq_step_zero_collapse B b_br b_ks b_pf b_out ℓ_out hdiv cbk ksk _ _ _
    · push Not at hdiv
      have hB2 : 2 ≤ B := by omega
      have : NeZero q := ⟨by omega⟩
      have ho := fun h1 h2 h3 h4 => hq_odd hk h1 h2 h3 h4 hB2 hdiv.2.1 hdiv.2.2
      have hqpos : 0 < q := by omega
      simp only [negateLimbResidues_eq B hqpos, lweAddResidues_eq, radixLUTResidues_eq,
        fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho, materializeLWECt_eq]

private theorem radixMulLimb_step_eq {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (hm : m ≠ 0) (hB2 : 2 ≤ B)
    (hq_odd : m ≠ 0 → 2 ≤ B → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin m → LWECiphertext n q) (ct_y : LWECiphertext n q)
    (acc : Vector (LWECiphertext n q) m) (k : ℕ) :
    let w := Nat.clog 2 B
    let fBit := radixLUTResidues (2 * B) d q (fun u => if (u >>> (w - 1 - k)) % 2 = 1 then B else 0)
    let mask := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fBit (lweCtResidues ct_y)
    let dbl := (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
      (List.ofFn fun i => lweCtResidues (acc.get i))
      (List.ofFn fun i => lweCtResidues (acc.get i))
      (lweCtResidues (lweConst (n := n) (2 * B) q 0))).1
    let term := (List.ofFn fun i => lweCtResidues (A i)).map
      (tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) mask)
    (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) dbl term
        (lweCtResidues (lweConst (n := n) (2 * B) q 0))).1 =
      List.ofFn fun i =>
        lweCtResidues ((Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
          (Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
            acc.get acc.get (lweConst (n := n) (2 * B) q 0)).1).get
          (Vector.ofFn fun j => tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk
            (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
              (radixLUT (2 * B) d q (fun u => if u.testBit (w - 1 - k) then B else 0)) ct_y))
            (A j)).get
          (lweConst (n := n) (2 * B) q 0)).1).get i) := by
  have hbit (u : ℕ) : ((u >>> (Nat.clog 2 B - 1 - k)) % 2 = 1) ↔
      u.testBit (Nat.clog 2 B - 1 - k) = true := by
    rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hadd_eq := tfheRadixAddResidues_eq (k := m) B b_br b_ks b_pf b_out ℓ_out
    (fun _ h1 h2 h3 h4 _ h6 h7 => hq_odd hm hB2 h1 h2 h3 h4 h6 h7) cbk ksk
  have hof {α : Type} {t : ℕ} (f : Fin t → α) : (Vector.ofFn f).get = f :=
    funext fun j => Vector.get_ofFn f j
  dsimp only
  simp only [hbit, List.map_ofFn, hof, Function.comp_def]
  by_cases hdiv : d < B ∨ q < 2 * B
  · have hzB := radixLUT_eq_zero_of_g0 B d q
      (fun u => if u.testBit (Nat.clog 2 B - 1 - k) then B else 0) (Or.inr hdiv) (by simp)
    have hzM := radixLUT_eq_zero_of_g0 B d q
      (fun u => if u < B then 0 else u - B) (Or.inr hdiv) (by simp)
    have hlenA (i : Fin m) : (lweCtResidues (A i)).1.length = n := by
      simp [lweCtResidues, polyResidues]
    have hlenY : (lweCtResidues ct_y).1.length = n := by simp [lweCtResidues, polyResidues]
    simp only [hzB.1, hzB.2, tfheMaskLimbResidues, tfheMaskLimb, hzM.1, hzM.2,
      materializeLWECt_eq, fullDomainPBSResidues_zero_lut, fullDomainPBS_zero_lut,
      lweAddResidues, addResidues, hlenA, hlenY,
      List.length_map, List.length_zip, List.length_replicate, Nat.min_self]
    rw [show (List.ofFn fun _ : Fin m => (List.replicate n 0, 0)) =
        List.ofFn fun _ : Fin m => lweCtResidues (⟨0, 0⟩ : LWECiphertext n q) by
          simp [lweCt_zero_res], hadd_eq]
    dsimp only
    rw [hadd_eq]
  · push Not at hdiv
    have : NeZero q := ⟨by omega⟩
    have ho := fun h1 h2 h3 h4 => hq_odd hm hB2 h1 h2 h3 h4 hdiv.1 hdiv.2
    simp only [radixLUTResidues_eq, fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho]
    rw [show (fun i => tfheMaskLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf
          ℓ_out (circuitBootKeyResidues cbk) (lweKSKResidues ksk) _ (lweCtResidues (A i))) =
        (fun i => lweCtResidues (tfheMaskLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk _ (A i))) from
        funext fun i => tfheMaskLimbResidues_eq B b_br b_ks b_pf b_out ℓ_out
          (fun h1 h2 h3 h4 _ h6 h7 => hq_odd hm hB2 h1 h2 h3 h4 h6 h7) cbk ksk _ (A i), hadd_eq]
    dsimp only
    rw [hadd_eq]
    simp only [materializeLWECt_eq]

/-- `tfheRadixMulLimbResidues` agrees with `TFHE.tfheRadixMulLimb` whenever
`m ≠ 0 → 2 ≤ B → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixMulLimbResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : m ≠ 0 → 2 ≤ B → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin m → LWECiphertext n q) (ct_y : LWECiphertext n q) :
    tfheRadixMulLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (lweCtResidues ct_y) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixMulLimb B b_br b_ks b_pf b_out ℓ_out cbk ksk A ct_y).get i) := by
  unfold tfheRadixMulLimbResidues tfheRadixMulLimb
  have hlenY : (lweCtResidues ct_y).1.length = n := by simp [lweCtResidues, polyResidues]
  dsimp only
  rw [hlenY, ← Nat.clog_two_eq_size_pred B, lweConstResidues_eq, List.length_ofFn]
  by_cases hm : m = 0
  · subst hm
    have hnil (s : ℕ) (f : List (List ℕ × ℕ) → ℕ → List (List ℕ × ℕ)) (hf : ∀ r, f [] r = []) :
        (List.range s).foldl f [] = [] :=
      Nat.rec rfl (fun s ih => by simp [List.range_succ, ih, hf]) s
    rw [show List.replicate 0 (lweCtResidues (lweConst (n := n) (2 * B) q 0)) = [] from rfl,
      hnil _ _ fun _ => by simp [tfheRadixAddResidues]]
    simp
  · rw [show List.replicate m (lweCtResidues (lweConst (n := n) (2 * B) q 0)) =
        List.ofFn fun i => lweCtResidues ((Vector.replicate m
          (lweConst (n := n) (2 * B) q 0)).get i) by simp [List.ofFn_const]]
    refine foldl_list_range_fin (Nat.clog 2 B) _ _
      (fun v : Vector (LWECiphertext n q) m => List.ofFn fun i => lweCtResidues (v.get i))
      (fun r acc => ?_) (Vector.replicate m (lweConst (n := n) (2 * B) q 0))
    exact radixMulLimb_step_eq B b_br b_ks b_pf b_out ℓ_out hm
      (Nat.lt_of_not_ge fun h => absurd r.isLt (by simp [Nat.clog_of_right_le_one h]))
      hq_odd cbk ksk A ct_y acc r.val

private theorem mulMod_shift_eq {n q B k m : ℕ} (A : Fin k → LWECiphertext n q) (j : ℕ) :
    (List.replicate j (lweCtResidues (lweConst (n := n) (2 * B) q 0)) ++
      (List.ofFn fun i => lweCtResidues (A i)) ++
      List.replicate m (lweCtResidues (lweConst (n := n) (2 * B) q 0))).take m =
    List.ofFn fun i : Fin m => lweCtResidues
      (if h : j ≤ i.val ∧ i.val - j < k then A ⟨i.val - j, h.2⟩
        else lweConst (n := n) (2 * B) q 0) := by
  refine List.ext_getElem (by
      simp only [List.length_take, List.length_append, List.length_replicate, List.length_ofFn]
      omega) fun i hi _ => ?_
  rw [List.getElem_take, List.getElem_ofFn]
  by_cases h1 : i < j
  · simp [h1, Nat.not_le_of_gt h1]
  · by_cases h2 : i - j < k
    · simp [h2, Nat.le_of_not_lt h1]
    · simp [List.getElem_append, h1, h2]

private theorem foldl_list_ofFn_fin {β γ δ : Type*} :
    ∀ (t : ℕ) (xs : Fin t → β) (j0 : ℕ) (step1 : γ × ℕ → β → γ × ℕ) (step2 : δ → Fin t → δ)
      (rep : δ → γ),
      (∀ (j : Fin t) (acc : δ),
        step1 (rep acc, j0 + j.val) (xs j) = (rep (step2 acc j), j0 + j.val + 1)) →
      ∀ (init : δ),
        (List.ofFn xs).foldl step1 (rep init, j0) = (rep (Fin.foldl t step2 init), j0 + t)
  | 0, _, _, _, _, _, _, _ => by simp
  | t + 1, xs, j0, step1, step2, rep, hf, init => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.foldl_succ_last, foldl_list_ofFn_fin t (fun i => xs i.castSucc) j0 step1
        (fun a j => step2 a j.castSucc) rep (fun j a => hf j.castSucc a) init]
    simpa [Nat.add_assoc] using hf (Fin.last t) _

private theorem radixAdd_fst_mod_zero {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (hB : B ≤ 1)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (X Y : Fin m → LWECiphertext n q) (cin : LWECiphertext n q) :
    (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (X i))
        (List.ofFn fun i => lweCtResidues (Y i)) (lweCtResidues cin)).1 =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk X Y cin).1 i) := by
  have hz := radixLUT_eq_zero_of_spec B d q (· % B)
    (Or.inr (Or.inr (Or.inr fun _ _ => by cases B with
      | zero => omega | succ B => simp [show B = 0 by omega, Nat.mod_one])))
  have hfold (l : List ((List ℕ × ℕ) × (List ℕ × ℕ))) (acc : List (List ℕ × ℕ)) (c : List ℕ × ℕ)
      (hc : c.1.length = n) (hl : ∀ p ∈ l, p.1.1.length = n ∧ p.2.1.length = n) :
      (l.foldl (fun (a, ct) ab =>
        let s := lweAddResidues q (lweAddResidues q ab.1 ab.2) ct
        (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (List.replicate (2 * d) 0) s :: a,
         fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (radixLUTResidues (2 * B) d q (· / B)) s)) (acc, c)).1 =
        List.replicate l.length (List.replicate n 0, 0) ++ acc := by
    induction l generalizing acc c with
    | nil => simp
    | cons ab rest ih =>
      have hs : (lweAddResidues q (lweAddResidues q ab.1 ab.2) c).1.length = n := by
        simp [lweAddResidues, addResidues, (hl ab (by simp)).1, (hl ab (by simp)).2, hc]
      rw [List.foldl_cons, ih _ _ (by simp [fullDomainPBSResidues, lweKeySwitchResidues, hs])
        (fun p hp => hl p (by simp [hp]))]
      simp [fullDomainPBSResidues_zero_lut, hs, List.replicate_succ', List.append_assoc]
  have hspec (k : ℕ) (A B_ct : Fin k → LWECiphertext n q) (c : LWECiphertext n q) (i : Fin k) :
      (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct c).1 i = ⟨0, 0⟩ :=
    Nat.rec (fun _ _ _ i => i.elim0) (fun _ ih _ _ _ => Fin.lastCases
      (by simp [tfheRadixAdd, materializeLWECt_eq, hz.2, fullDomainPBS_zero_lut])
      (fun j => by simp [tfheRadixAdd, ih])) k A B_ct c i
  simp only [tfheRadixAddResidues, hz.1]
  rw [hfold _ [] _ (by simp [lweCtResidues, polyResidues]) (fun p hp => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Cslib.ForMathlib.List.zip_ofFn _ _ ▸ hp)
      simp [lweCtResidues, polyResidues]),
    List.append_nil, List.reverse_replicate, Cslib.ForMathlib.List.zip_ofFn, List.length_ofFn]
  simp only [hspec, lweCt_zero_res, List.ofFn_const]

/-- `tfheRadixMulModResidues` agrees with `TFHE.tfheRadixMulMod` whenever
`m ≠ 0 → k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q`.
-/
theorem tfheRadixMulModResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : m ≠ 0 → k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheRadixMulModResidues n m d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixMulMod (m := m) B b_br b_ks b_pf b_out ℓ_out
          cbk ksk A B_ct).get i) := by
  unfold tfheRadixMulModResidues tfheRadixMulMod
  rw [lweConstResidues_eq]
  dsimp only
  rw [show List.replicate m (lweCtResidues (lweConst (n := n) (2 * B) q 0)) =
      List.ofFn fun i => lweCtResidues
        ((Vector.replicate m (lweConst (n := n) (2 * B) q 0)).get i) by simp [List.ofFn_const]]
  refine congrArg Prod.fst (foldl_list_ofFn_fin k (fun i => lweCtResidues (B_ct i)) 0 _ _
    (fun v : Vector (LWECiphertext n q) m => List.ofFn fun i => lweCtResidues (v.get i))
    (fun j acc => ?_) (Vector.replicate m (lweConst (n := n) (2 * B) q 0)))
  simp only [Nat.zero_add]
  rw [show (List.ofFn fun i => lweCtResidues
        ((Vector.replicate m (lweConst (n := n) (2 * B) q 0)).get i)) =
      List.replicate m (lweCtResidues (lweConst (n := n) (2 * B) q 0)) by simp [List.ofFn_const],
    mulMod_shift_eq A j.val]
  refine Prod.ext ?_ rfl
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hof {α : Type} {t : ℕ} (f : Fin t → α) : (Vector.ofFn f).get = f :=
    funext fun j => Vector.get_ofFn f j
  by_cases hB2 : 2 ≤ B
  · rw [tfheRadixMulLimbResidues_eq B b_br b_ks b_pf b_out ℓ_out
        (fun hm hB' h1 h2 h3 h4 h5 h6 => hq_odd hm hk0 h1 h2 h3 h4 hB' h5 h6),
      tfheRadixAddResidues_eq B b_br b_ks b_pf b_out ℓ_out
        (fun hm h1 h2 h3 h4 _ h6 h7 => hq_odd hm hk0 h1 h2 h3 h4 hB2 h6 h7)]
    simp only [hof]
  · rw [tfheRadixMulLimbResidues_eq B b_br b_ks b_pf b_out ℓ_out
        (fun _ hB2 => absurd hB2 (by omega)) cbk ksk,
      radixAdd_fst_mod_zero B b_br b_ks b_pf b_out ℓ_out (by omega) cbk ksk]
    simp only [hof]

/-- `tfheRadixMulResidues` agrees with `TFHE.tfheRadixMul` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixMulResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheRadixMulResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) := by
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixMulResidues, tfheRadixMulModResidues]
  · rw [tfheRadixMulResidues]
    dsimp only
    rw [List.length_ofFn, headD_ofFn_mask_len hk A,
      tfheRadixMulModResidues_eq B b_br b_ks b_pf b_out ℓ_out (fun _ => hq_odd)]
    rfl

private theorem divModRem_zero_collapse {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hdiv : q < 2 * 2 ^ w ∨ d < 2 ^ w)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (aVec : Vector (LWECiphertext n q) k) (bExt : Vector (LWECiphertext n q) (k + 1))
    (rem : Vector (LWECiphertext n q) k) (step : Fin (w * k)) :
    let res := tfheRadixDivModRem w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt rem step
    res.1 = ⟨0, 0⟩ ∧ ∀ i, res.2.get i = ⟨0, 0⟩ := by
  have hd_or : 2 ^ w = 0 ∨ d < 2 ^ w ∨ q < 2 * 2 ^ w :=
    hdiv.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h))
  have hId := (radixLUT_eq_zero_of_g0 (2 ^ w) d q id hd_or rfl).2
  refine ⟨?_, fun i => ?_⟩
  · dsimp only [tfheRadixDivModRem, tfheRadixSub]
    rw [materializeLWECt_eq]
    exact (radixAdd_zero_lut (2 ^ w) b_br b_ks b_pf b_out ℓ_out hd_or cbk ksk _ _ _).2
      (Nat.succ_ne_zero k)
  · dsimp only [tfheRadixDivModRem, tfheRadixSelect, tfheMaskLimb]
    rw [Vector.get_ofFn, materializeLWECt_eq, hId, fullDomainPBS_zero_lut]

private theorem divModRem_active_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (ho : ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (aVec : Vector (LWECiphertext n q) k) (bExt : Vector (LWECiphertext n q) (k + 1))
    (rem : Vector (LWECiphertext n q) k) (step : Fin (w * k)) :
    let B := 2 ^ w
    let zeroCt := lweConstResidues n (2 * B) q 0
    let idx := w * k - 1 - step.val
    let fBit := radixLUTResidues (2 * B) d q (fun u => (u >>> (idx % w)) % 2)
    let bit_a := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fBit
      ((List.ofFn fun i => lweCtResidues (aVec.get i)).getD (idx / w) zeroCt)
    let rem_ext := (List.ofFn fun i => lweCtResidues (rem.get i)) ++ [zeroCt]
    let rem2 := (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) rem_ext rem_ext bit_a).1
    let sub := tfheRadixSubResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) rem2
      (List.ofFn fun i => lweCtResidues (bExt.get i))
    (sub.2, tfheRadixSelectResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) sub.2 (sub.1.take k) (rem2.take k)) =
      let res := tfheRadixDivModRem w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt rem step
      (lweCtResidues res.1, List.ofFn fun i => lweCtResidues (res.2.get i)) := by
  have hw0 : w ≠ 0 := fun h => by
    have := step.isLt
    simp [h] at this
  have hidx_lt : w * k - 1 - step.val < w * k := by
    have := step.isLt
    omega
  have hi_lt : (w * k - 1 - step.val) / w < k := Nat.div_lt_of_lt_mul hidx_lt
  have hsnoc : (List.ofFn fun i => lweCtResidues (rem.get i)) ++
      [lweCtResidues (lweConst (n := n) (2 * 2 ^ w) q 0)] =
      List.ofFn fun i : Fin (k + 1) =>
        lweCtResidues (Fin.snoc (α := fun _ => LWECiphertext n q) rem.get
          (lweConst (n := n) (2 * 2 ^ w) q 0) i) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have htake : ∀ f : Fin (k + 1) → LWECiphertext n q,
      (List.ofFn fun i => lweCtResidues (f i)).take k =
        List.ofFn fun i : Fin k => lweCtResidues (f i.castSucc) := fun f =>
    List.ext_getElem (by simp) fun i hi _ => by
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      rfl
  have hof : ∀ {α : Type} {t : ℕ} (f : Fin t → α), (Vector.ofFn f).get = f :=
    fun f => funext fun j => Vector.get_ofFn f j
  dsimp only
  simp only [Nat.shiftRight_eq_div_pow]
  rw [List.getD_ofFn_of_lt _ hi_lt]
  simp only [lweConstResidues_eq, hsnoc, radixLUTResidues_eq,
    fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho,
    tfheRadixAddResidues_eq (k := k + 1) (2 ^ w) b_br b_ks b_pf b_out ℓ_out
      (fun _ h1 h2 h3 h4 _ _ _ => ho h1 h2 h3 h4) cbk ksk,
    tfheRadixSubResidues_eq (k := k + 1) (2 ^ w) b_br b_ks b_pf b_out ℓ_out
      (fun _ h1 h2 h3 h4 _ _ _ => ho h1 h2 h3 h4) cbk ksk,
    htake,
    tfheRadixSelectResidues_eq (k := k) (2 ^ w) b_br b_ks b_pf b_out ℓ_out
      (fun _ h1 h2 h3 h4 _ _ _ => ho h1 h2 h3 h4) cbk ksk]
  dsimp only [tfheRadixDivModRem]
  simp only [materializeLWECt_eq, Vector.get_ofFn, hof]

/-- `tfheRadixDivModRemResidues` agrees with `TFHE.tfheRadixDivModRem` whenever
`ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`. -/
theorem tfheRadixDivModRemResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (aVec : Vector (LWECiphertext n q) k) (bExt : Vector (LWECiphertext n q) (k + 1))
    (rem : Vector (LWECiphertext n q) k) (step : Fin (w * k)) :
    let res := tfheRadixDivModRem w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt rem step
    tfheRadixDivModRemResidues d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (aVec.get i))
        (List.ofFn fun i => lweCtResidues (bExt.get i))
        (List.ofFn fun i => lweCtResidues (rem.get i)) step.val =
      (lweCtResidues res.1, List.ofFn fun i => lweCtResidues (res.2.get i)) := by
  have hwk0 : w ≠ 0 ∧ k ≠ 0 :=
    ⟨fun h => absurd step.isLt (by simp [h]), fun h => absurd step.isLt (by simp [h])⟩
  have hg := divMod_guard_cases (d := d) (q := q) hwk0.1
  unfold tfheRadixDivModRemResidues
  dsimp only
  rw [headD_ofFn_mask_len hwk0.2 aVec.get]
  by_cases hc : w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w
  · have hcol := divModRem_zero_collapse w b_br b_ks b_pf b_out ℓ_out (hg.1 hc) cbk ksk aVec bExt
      rem step
    rw [ite_eq_left hc, hcol.1, lweCt_zero_res]
    exact Prod.ext rfl (by simp [hcol.2, lweCt_zero_res, List.ofFn_const])
  · obtain ⟨hmin, hle_d, hle_q⟩ := hg.2 hc
    have : NeZero q := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hle_q)⟩
    rw [ite_eq_right hc, hmin,
      show (List.ofFn fun i => lweCtResidues (aVec.get i)).length = k from List.length_ofFn]
    exact divModRem_active_eq w b_br b_ks b_pf b_out ℓ_out
      (fun h1 h2 h3 h4 => hq_odd h1 h2 h3 h4 hle_d hle_q) cbk ksk aVec bExt rem step

/-- `tfheRadixDivModStepResidues` agrees with `TFHE.tfheRadixDivModStep` whenever
`ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`. -/
theorem tfheRadixDivModStepResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (aVec : Vector (LWECiphertext n q) k) (bExt : Vector (LWECiphertext n q) (k + 1))
    (quot rem : Vector (LWECiphertext n q) k) (step : Fin (w * k)) :
    let res := tfheRadixDivModStep w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt quot rem step
    tfheRadixDivModStepResidues d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (aVec.get i))
        (List.ofFn fun i => lweCtResidues (bExt.get i))
        (List.ofFn fun i => lweCtResidues (quot.get i))
        (List.ofFn fun i => lweCtResidues (rem.get i)) step.val =
      (List.ofFn fun i => lweCtResidues (res.1.get i),
       List.ofFn fun i => lweCtResidues (res.2.get i)) := by
  have hwk0 : w ≠ 0 ∧ k ≠ 0 :=
    ⟨fun h => absurd step.isLt (by simp [h]), fun h => absurd step.isLt (by simp [h])⟩
  have hg := divMod_guard_cases (d := d) (q := q) hwk0.1
  unfold tfheRadixDivModStepResidues
  dsimp only
  rw [headD_ofFn_mask_len hwk0.2 aVec.get, List.length_ofFn]
  by_cases hc : w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w
  · have hdiv := hg.1 hc
    have hd_or : 2 ^ w = 0 ∨ d < 2 ^ w ∨ q < 2 * 2 ^ w :=
      hdiv.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h))
    have hrem := divModRem_zero_collapse w b_br b_ks b_pf b_out ℓ_out hdiv cbk ksk aVec bExt rem
      step
    rw [ite_eq_left hc]
    dsimp only [tfheRadixDivModStep]
    simp only [Vector.get_ofFn,
      (radixAdd_zero_lut (2 ^ w) b_br b_ks b_pf b_out ℓ_out hd_or cbk ksk _ _ _).1,
      hrem.2, lweCt_zero_res, List.ofFn_const]
  · rw [ite_eq_right hc, (hg.2 hc).1,
      tfheRadixDivModRemResidues_eq w b_br b_ks b_pf b_out ℓ_out hq_odd cbk ksk aVec bExt rem step,
      tfheRadixAddResidues_eq (2 ^ w) b_br b_ks b_pf b_out ℓ_out
        (fun _ h1 h2 h3 h4 _ h6 h7 => hq_odd h1 h2 h3 h4 h6 h7)]
    dsimp only [tfheRadixDivModStep]
    simp only [Vector.get_ofFn]

private theorem fin_foldl_of_all {α : Type*} {m : ℕ} {P : α → Prop}
    (f : α → Fin m → α) (init : α) (hm : 0 < m) (hf : ∀ a r, P (f a r)) :
    P (Fin.foldl m f init) := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m =>
    rw [Fin.foldl_succ_last]
    exact hf _ _

private theorem divMod_guard_zero_collapse {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ) (hwk : w * k ≠ 0)
    (hdiv : q < 2 * 2 ^ w ∨ d < 2 ^ w)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    let res := Fin.foldl (w * k)
      (fun (st : Vector (LWECiphertext n q) k × Vector (LWECiphertext n q) k) step =>
        tfheRadixDivModStep w b_br b_ks b_pf b_out ℓ_out cbk ksk
          (Vector.ofFn A) (Vector.ofFn (Fin.snoc B_ct (lweConst (2 * 2 ^ w) q 0))) st.1 st.2 step)
      (Vector.replicate k (lweConst (2 * 2 ^ w) q 0),
       Vector.replicate k (lweConst (2 * 2 ^ w) q 0))
    (List.replicate k (lweConstResidues n 2 q 0), List.replicate k (lweConstResidues n 2 q 0)) =
      (List.ofFn fun i => lweCtResidues (res.1.get i),
       List.ofFn fun i => lweCtResidues (res.2.get i)) := by
  have hd_or : 2 ^ w = 0 ∨ d < 2 ^ w ∨ q < 2 * 2 ^ w :=
    hdiv.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h))
  have hz0 : lweConst (n := n) 2 q 0 = ⟨0, 0⟩ := by simp [lweConst]
  have hres0 := fin_foldl_of_all
    (P := fun st : Vector (LWECiphertext n q) k × Vector (LWECiphertext n q) k =>
      (∀ i, st.1.get i = ⟨0, 0⟩) ∧ (∀ i, st.2.get i = ⟨0, 0⟩))
    (fun st step => tfheRadixDivModStep w b_br b_ks b_pf b_out ℓ_out cbk ksk
      (Vector.ofFn A) (Vector.ofFn (Fin.snoc B_ct (lweConst (2 * 2 ^ w) q 0))) st.1 st.2 step)
    (Vector.replicate k (lweConst (2 * 2 ^ w) q 0),
     Vector.replicate k (lweConst (2 * 2 ^ w) q 0))
    (Nat.pos_of_ne_zero hwk)
    fun st step => by
      dsimp only [tfheRadixDivModStep]
      exact ⟨fun i => by
          rw [Vector.get_ofFn]
          exact (radixAdd_zero_lut (2 ^ w) b_br b_ks b_pf b_out ℓ_out hd_or cbk ksk _ _ _).1 i,
        (divModRem_zero_collapse w b_br b_ks b_pf b_out ℓ_out hdiv cbk ksk _ _ _ step).2⟩
  simp only [hres0.1, hres0.2, lweCt_zero_res, lweConstResidues_eq, hz0, List.ofFn_const]

/-- `tfheRadixDivModResidues` agrees with `TFHE.tfheRadixDivMod` whenever
`k ≠ 0 → 1 ≤ w → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`.
-/
theorem tfheRadixDivModResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → 1 ≤ w → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    let res := tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    tfheRadixDivModResidues d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) =
      (List.ofFn fun i => lweCtResidues (res.1.get i),
       List.ofFn fun i => lweCtResidues (res.2.get i)) := by
  unfold tfheRadixDivModResidues tfheRadixDivMod
  dsimp only
  rw [List.length_ofFn]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [headD_ofFn_mask_len hk0 A]
    by_cases hwk : w * k = 0
    · have hw0 : w = 0 := (Nat.mul_eq_zero.mp hwk).resolve_right hk0
      rw [ite_eq_left (Or.inl hw0), ite_eq_left hwk, lweConstResidues_eq]
      exact Prod.ext (by simp [List.ofFn_const]) (by simp [List.ofFn_const])
    · have hw0 : w ≠ 0 := fun h => hwk (by simp [h])
      have hg := divMod_guard_cases (d := d) (q := q) hw0
      by_cases hc : w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w
      · rw [ite_eq_left (by tauto), ite_eq_right hwk]
        exact divMod_guard_zero_collapse w b_br b_ks b_pf b_out ℓ_out hwk (hg.1 hc) cbk ksk A B_ct
      · rw [ite_eq_right (by tauto), ite_eq_right hwk, (hg.2 hc).1, lweConstResidues_eq]
        set z := lweConst (n := n) (2 * 2 ^ w) q 0
        set aVec := Vector.ofFn A
        set bExt := Vector.ofFn (Fin.snoc (α := fun _ => LWECiphertext n q) B_ct z)
        have hsnoc : (List.ofFn fun i => lweCtResidues (B_ct i)) ++ [lweCtResidues z] =
            List.ofFn fun i => lweCtResidues (bExt.get i) := by
          rw [List.ofFn_succ', List.concat_eq_append]
          simp [bExt, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsnoc, show (List.ofFn fun i => lweCtResidues (A i)) =
            List.ofFn fun i => lweCtResidues (aVec.get i) by simp [aVec],
          show List.replicate k (lweCtResidues z) =
            List.ofFn fun i => lweCtResidues ((Vector.replicate k z).get i) by
              simp [List.ofFn_const]]
        exact foldl_list_range_fin (w * k) _ _
          (fun st : Vector (LWECiphertext n q) k × Vector (LWECiphertext n q) k =>
            (List.ofFn fun i => lweCtResidues (st.1.get i),
             List.ofFn fun i => lweCtResidues (st.2.get i)))
          (fun r st => tfheRadixDivModStepResidues_eq w b_br b_ks b_pf b_out ℓ_out
            (hq_odd hk0 (Nat.pos_of_ne_zero hw0)) cbk ksk aVec bExt st.1 st.2 r)
          (Vector.replicate k z, Vector.replicate k z)

end Cslib.Crypto.RLWE.TFHE
