/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixBitwise

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Multi-Limb Radix Bitwise Logic and Shifts

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for deterministic
multi-limb radix-`2 ^ w` unsigned TFHE bitwise operations and constant-amount logical shifts from
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixBitwise`:

1. **Bitwise complement (`tfheRadixBitNotResidues`)**: maps `negateLimbResidues (2 ^ w) q` (from
   `TFHE.RadixArithNative`) across operand limbs with zero bootstrapping calls, collapsing to
   `lweSubResidues q (List.replicate ct.1.length 0, 0) ct` whenever `q.size ≤ w`.
2. **Unified binary bitwise evaluator (`tfheRadixBitOpResidues`)**: parameterized by
   `bitLUT : ℕ → ℕ`, folds `j ∈ List.range w` using `fullDomainPBSResidues` (from
   `TFHE.FullDomainNative`), `radixLUTResidues`, and `lweAddResidues`, collapsing to mask-length-
   preserving zero ciphertexts whenever `w = 0` or `d.size ≤ w`, and deriving the LWE mask
   dimension directly from each operand limb. Bitwise `AND`, `OR`, and `XOR` specialize `bitLUT`
   directly without separate wrapper definitions.
3. **Constant-amount logical shifts (`tfheRadixShlResidues`, `tfheRadixShrResidues`)**: returns
   zero constant ciphertexts whenever `w * A.length ≤ s`, collapses to mask-length-preserving zero
   ciphertexts whenever `d.size ≤ w` without allocating `2 ^ w`, and otherwise splits
   `s = (s / w) * w + s % w` and combines at most two shifted limb contributions via
   `fullDomainPBSResidues`.
4. **Uniform polynomial-time witnesses**: keeps `w`, `q`, `s`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys,
   and ciphertext residues in binary (`encNat`), using unary `encUnary` only for `d` and `ℓ_out`
   (and deriving `n` from operand mask lengths).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.tfheRadixBitNot`, `TFHE.tfheRadixBitOp`, `TFHE.tfheRadixShl`, and
`TFHE.tfheRadixShr`. `tfheRadixBitNotResidues_eq` requires only `k ≠ 0 → 0 < q`; the bootstrapped
bitwise and shift equivalences hold without `Odd q` whenever `k = 0`, `w = 0`, `w * k ≤ s` (for
shifts), `ℓ_out = 0`, `b_out = 0`, `ℓ_pf = 0`, `b_pf = 0`, `d < 2 ^ w`, or `q < 2 * 2 ^ w`
(including `q = 0`). Noise sampling, probabilistic bounds, arithmetic shifts, variable shift
amounts, and security or hardness claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitNotResidues`: native `k`-limb bitwise complement.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOpResidues`: native unified binary bitwise evaluator.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixShlResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixShrResidues`: native constant-amount logical shifts.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitNotResidues_eq`: exact agreement under `k ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOpResidues_eq`: exact agreement under
  `k ≠ 0 → w ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixShlResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixShrResidues_eq`: exact agreement under
  `s < w * k → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixBitNotResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixBitOpResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixShlResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixShrResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Radix Bitwise Logic and Logical Shift Operations -/

/-- Native `k`-limb radix-`2 ^ w` bitwise complement realizing `TFHE.tfheRadixBitNot`. Guards
`q.size ≤ w` (`q < 2 ^ w`) to avoid allocating `2 ^ w`. -/
@[expose] def tfheRadixBitNotResidues (w q : ℕ) (A : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  if q.size ≤ w then
    A.map fun ct => lweSubResidues q (List.replicate ct.1.length 0, 0) ct
  else
    let B := 2 ^ w
    A.map (negateLimbResidues B q)

/-- Native unified `k`-limb radix-`2 ^ w` binary bitwise evaluator realizing `TFHE.tfheRadixBitOp`.
Specialize `bitLUT` to `fun u => if u = 2 then 1 else 0`, `fun u => if 1 ≤ u then 1 else 0`, or
`fun u => if u = 1 then 1 else 0` for `AND`, `OR`, or `XOR`. Uses unary `d` and `ℓ_out`, binary
`w`, guards `w = 0` and `d.size ≤ w` to avoid allocating `2 ^ w`, and derives mask length from
each operand limb. -/
@[expose] def tfheRadixBitOpResidues (d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (bitLUT : ℕ → ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  if w = 0 then
    (A.zip B_ct).map fun (ctA, _) => (List.replicate ctA.1.length 0, 0)
  else if d.size ≤ w then
    (A.zip B_ct).map fun (ctA, ctB) => (List.replicate (min ctA.1.length ctB.1.length) 0, 0)
  else
    let M := 2 * 2 ^ w
    let fId := radixLUTResidues M d q id
    (A.zip B_ct).map fun (ctA, ctB) =>
      (List.range w).foldl
        (fun acc j =>
          let fBit := radixLUTResidues M d q (fun u => (u / 2 ^ j) % 2)
          let fTerm := radixLUTResidues M d q (fun u => bitLUT u * 2 ^ j)
          let bitA := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            cbk ksk fBit ctA
          let bitB := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            cbk ksk fBit ctB
          let term := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            cbk ksk fTerm (lweAddResidues q bitA bitB)
          fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            cbk ksk fId (lweAddResidues q acc term))
        (lweConstResidues ctA.1.length M q 0)

/-- Native constant-amount logical left shift on `k`-limb radix-`2 ^ w` ciphertexts realizing
`TFHE.tfheRadixShl`. Uses unary `d` and `ℓ_out`, binary `w` and `s`, guards `w * A.length ≤ s` and
`d.size ≤ w` to avoid allocating `2 ^ w`, linear `take`/`drop`/`zip` stream transforms, and
derives mask lengths from operand limbs. -/
@[expose] def tfheRadixShlResidues (d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  if w * A.length ≤ s then A.map fun ct => (List.replicate ct.1.length 0, 0)
  else if d.size ≤ w then
    let q_s := s / w
    let zeros := (A.take q_s).map fun ct => (List.replicate ct.1.length 0, 0)
    let src := A.take (A.length - q_s)
    let upper :=
      if s % w = 0 then src.map fun ct => (List.replicate ct.1.length 0, 0)
      else (src.take 1).map (fun ct => (List.replicate ct.1.length 0, 0)) ++
        ((src.drop 1).zip src).map fun (cur, prev) =>
          (List.replicate (min cur.1.length prev.1.length) 0, 0)
    zeros ++ upper
  else
    let M := 2 * 2 ^ w
    let q_s := s / w
    let r_s := s % w
    let pbsLo := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
      (radixLUTResidues M d q (fun u => (u * 2 ^ r_s) % 2 ^ w))
    let pbsHi := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
      (radixLUTResidues M d q (fun u => u / 2 ^ (w - r_s)))
    let pbsId := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
      (radixLUTResidues M d q id)
    let zeros := (A.take q_s).map fun ct => lweConstResidues ct.1.length M q 0
    let src := A.take (A.length - q_s)
    let upper :=
      if r_s = 0 then src.map pbsLo
      else (src.take 1).map pbsLo ++
        ((src.drop 1).zip src).map fun (cur, prev) =>
          pbsId (lweAddResidues q (pbsLo cur) (pbsHi prev))
    zeros ++ upper

/-- Native constant-amount logical right shift on `k`-limb radix-`2 ^ w` ciphertexts realizing
`TFHE.tfheRadixShr`. Uses unary `d` and `ℓ_out`, binary `w` and `s`, guards `w * A.length ≤ s` and
`d.size ≤ w` to avoid allocating `2 ^ w`, linear `take`/`drop`/`zip` stream transforms, and
derives mask lengths from operand limbs. -/
@[expose] def tfheRadixShrResidues (d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  if w * A.length ≤ s then A.map fun ct => (List.replicate ct.1.length 0, 0)
  else if d.size ≤ w then
    let q_s := s / w
    let src := A.drop q_s
    let lower :=
      if s % w = 0 then src.map fun ct => (List.replicate ct.1.length 0, 0)
      else ((src.zip (src.drop 1)).map fun (cur, nxt) =>
          (List.replicate (min cur.1.length nxt.1.length) 0, 0)) ++
        (src.drop (src.length - 1)).map fun ct => (List.replicate ct.1.length 0, 0)
    let zeros := (A.drop (A.length - q_s)).map fun ct => (List.replicate ct.1.length 0, 0)
    lower ++ zeros
  else
    let M := 2 * 2 ^ w
    let q_s := s / w
    let r_s := s % w
    let pbsLo := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
      (radixLUTResidues M d q (fun u => u / 2 ^ r_s))
    let pbsHi := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
      (radixLUTResidues M d q (fun u => (u * 2 ^ (w - r_s)) % 2 ^ w))
    let pbsId := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
      (radixLUTResidues M d q id)
    let src := A.drop q_s
    let lower :=
      if r_s = 0 then src.map pbsLo
      else ((src.zip (src.drop 1)).map fun (cur, nxt) =>
          pbsId (lweAddResidues q (pbsLo cur) (pbsHi nxt))) ++
        (src.drop (src.length - 1)).map pbsLo
    let zeros := (A.drop (A.length - q_s)).map fun ct => lweConstResidues ct.1.length M q 0
    lower ++ zeros

/-! ### 2. Exact Semantic Equivalences -/

private theorem radixLUTResidues_zero_of_size_le {w d q : ℕ} (hd : d.size ≤ w) (g : ℕ → ℕ)
    (hg : g 0 = 0) : radixLUTResidues (2 * 2 ^ w) d q g = List.replicate (2 * d) 0 := by
  have hlt : d < 2 ^ w := Nat.size_le.mp hd
  have hdiv : (2 * d) / (2 * 2 ^ w) = 0 := Nat.div_eq_of_lt (by omega)
  by_cases hd0 : d = 0
  · subst hd0
    simp [radixLUTResidues]
  · have : NeZero d := ⟨hd0⟩
    rw [radixLUTResidues_eq, radixLUT_eq_zero_of_width_zero g hdiv hg]
    simp [lutResidues]

private theorem tfheRadixBitNotResidues_eq_raw (w q : ℕ) (A : List (List ℕ × ℕ)) :
    tfheRadixBitNotResidues w q A = A.map (negateLimbResidues (2 ^ w) q) := by
  unfold tfheRadixBitNotResidues
  split_ifs with h
  · have hlt : q < 2 * 2 ^ w := lt_of_lt_of_le (Nat.size_le.mp h) (by omega)
    exact List.map_congr_left fun ct _ => by
      simp [negateLimbResidues, lweConstResidues, Nat.div_eq_of_lt hlt]
  · rfl

/-- `tfheRadixBitNotResidues` agrees with `TFHE.tfheRadixBitNot` whenever `k ≠ 0 → 0 < q`. -/
theorem tfheRadixBitNotResidues_eq {n q k : ℕ} (w : ℕ) (hq : k ≠ 0 → 0 < q)
    (A : Fin k → LWECiphertext n q) :
    tfheRadixBitNotResidues w q (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i => lweCtResidues ((tfheRadixBitNot w A).get i) := by
  rw [tfheRadixBitNotResidues_eq_raw]
  cases k with
  | zero => simp
  | succ k =>
    have hpos := hq (Nat.succ_ne_zero k)
    rw [List.map_ofFn]
    exact List.ext_getElem (by simp) fun i hi _ => by
      simp [tfheRadixBitNot, Vector.get_ofFn, negateLimbResidues_eq (2 ^ w) hpos]

private theorem bitOpFold_eq {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ) (bitLUT : ℕ → ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ctA ctB : LWECiphertext n q)
    (hdeg : d < 2 ^ w ∨ q < 2 * 2 ^ w ∨
      (ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)) :
    let M := 2 * 2 ^ w
    let fId := radixLUTResidues M d q id
    (List.range w).foldl
      (fun acc j =>
        let fBit := radixLUTResidues M d q (fun u => (u / 2 ^ j) % 2)
        let fTerm := radixLUTResidues M d q (fun u => bitLUT u * 2 ^ j)
        let bitA := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fBit (lweCtResidues ctA)
        let bitB := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fBit (lweCtResidues ctB)
        let term := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fTerm (lweAddResidues q bitA bitB)
        fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) fId (lweAddResidues q acc term))
      (lweConstResidues (lweCtResidues ctA).1.length M q 0) =
    lweCtResidues (Fin.foldl w (fun acc j =>
      let bitA := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT M d q (fun u => (u / 2 ^ j.val) % 2)) ctA)
      let bitB := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT M d q (fun u => (u / 2 ^ j.val) % 2)) ctB)
      let term := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT M d q (fun u => bitLUT u * 2 ^ j.val)) (materializeLWECt (bitA + bitB)))
      materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT M d q id) (materializeLWECt (acc + term)))) (lweConst M q 0)) := by
  let pbsR (f : List ℕ) (ct : List ℕ × ℕ) :=
    fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) f ct
  let pbsA (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :=
    materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct)
  let stepR (acc : List ℕ × ℕ) (j : ℕ) :=
    let fB := radixLUTResidues (2 * 2 ^ w) d q (fun u => (u / 2 ^ j) % 2)
    let fT := radixLUTResidues (2 * 2 ^ w) d q (fun u => bitLUT u * 2 ^ j)
    pbsR (radixLUTResidues (2 * 2 ^ w) d q id) (lweAddResidues q acc
      (pbsR fT (lweAddResidues q (pbsR fB (lweCtResidues ctA)) (pbsR fB (lweCtResidues ctB)))))
  let stepA (acc : LWECiphertext n q) (j : ℕ) :=
    let fB := radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j) % 2)
    let fT := radixLUT (2 * 2 ^ w) d q (fun u => bitLUT u * 2 ^ j)
    pbsA (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (acc +
      pbsA fT (materializeLWECt (pbsA fB ctA + pbsA fB ctB))))
  dsimp only
  change (List.range w).foldl stepR
      (lweConstResidues (lweCtResidues ctA).1.length (2 * 2 ^ w) q 0) =
    lweCtResidues (Fin.foldl w (fun acc j => stepA acc j.val) (lweConst (2 * 2 ^ w) q 0))
  rw [show (lweCtResidues ctA).1.length = n by simp [lweCtResidues, polyResidues]]
  have hfold (hinv : ∀ m acc,
      acc = Fin.foldl m (fun a j => stepA a j.val) (lweConst (2 * 2 ^ w) q 0) →
      stepR (lweCtResidues acc) m = lweCtResidues (stepA acc m)) :
      ∀ m, (List.range m).foldl stepR (lweConstResidues n (2 * 2 ^ w) q 0) =
        lweCtResidues (Fin.foldl m (fun a j => stepA a j.val) (lweConst (2 * 2 ^ w) q 0)) := by
    intro m
    induction m with
    | zero => exact lweConstResidues_eq (2 * 2 ^ w) q 0
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.foldl_succ_last, ih]
      simpa only [Fin.val_last, Fin.val_castSucc] using hinv m _ rfl
  have hz_case (hd : d < 2 ^ w ∨ q < 2 * 2 ^ w) :=
    have hz : radixLUT (2 * 2 ^ w) d q id = fun _ => 0 :=
      hd.elim (fun h => radixLUT_eq_zero_of_width_zero id (Nat.div_eq_of_lt (by omega)) rfl)
        (fun h => radixLUT_eq_zero_of_scale_zero id (Nat.div_eq_of_lt h))
    have hzr : radixLUTResidues (2 * 2 ^ w) d q id = List.replicate (2 * d) 0 := by
      rw [radixLUTResidues_eq, hz]
      simp [lutResidues]
    hfold fun m acc hacc => by
      have h0 : acc = ⟨0, 0⟩ := by
        rw [hacc]
        cases m with
        | zero => simp [lweConst]
        | succ _ => simp [stepA, pbsA, Fin.foldl_succ_last, hz, fullDomainPBS_zero_lut,
            materializeLWECt_eq]
      simp [stepR, stepA, pbsR, pbsA, h0, hz, hzr, fullDomainPBSResidues_zero_lut,
        fullDomainPBS_zero_lut, lweAddResidues, addResidues, fullDomainPBSResidues_mask_length,
        lweCtResidues, polyResidues, materializeLWECt_eq] w
  rcases hdeg with hlt | hq | ho
  · exact hz_case (Or.inl hlt)
  · exact hz_case (Or.inr hq)
  · by_cases h0 : q = 0
    · subst h0
      exact hz_case (Or.inr (by positivity))
    · have : NeZero q := ⟨h0⟩
      exact hfold (fun _ _ _ => by
        simp only [stepR, stepA, pbsR, pbsA, radixLUTResidues_eq,
          fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho,
          lweAddResidues_eq, materializeLWECt_eq]) w

/-- `tfheRadixBitOpResidues` agrees with `TFHE.tfheRadixBitOp` whenever
`k ≠ 0 → w ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`
(requiring no `Odd q` when `k = 0`, `w = 0`, `d < 2 ^ w`, or `q < 2 * 2 ^ w`, even if
`bitLUT 0 ≠ 0`). -/
theorem tfheRadixBitOpResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ) (bitLUT : ℕ → ℕ)
    (hq_odd : k ≠ 0 → w ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheRadixBitOpResidues d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out bitLUT
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) =
      List.ofFn fun i =>
        lweCtResidues
          ((tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) := by
  by_cases hkw : k = 0 ∨ w = 0
  · rcases hkw with rfl | rfl
    · simp [tfheRadixBitOpResidues]
    · simp only [tfheRadixBitOpResidues, ↓reduceIte, tfheRadixBitOp, Vector.get_ofFn,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Fin.foldl_zero, Function.comp_def]
      exact List.ext_getElem (by simp) fun i _ _ => by
        simp [lweCtResidues, polyResidues, lweConst]
  · push Not at hkw
    by_cases hds : d.size ≤ w
    · have hz : radixLUT (2 * 2 ^ w) d q id = fun _ => 0 :=
        radixLUT_eq_zero_of_width_zero id
          (Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hds) (by decide))) rfl
      simp only [tfheRadixBitOpResidues, hkw.2, hds, ↓reduceIte, tfheRadixBitOp, Vector.get_ofFn,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def]
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkw.2
      simp only [List.getElem_ofFn, Fin.foldl_succ_last, hz, fullDomainPBS_zero_lut,
        materializeLWECt_eq, lweCtResidues, ZMod.val_zero]
      exact Prod.ext (by simp [polyResidues]) rfl
    · simp only [tfheRadixBitOpResidues, hkw.2, hds, ↓reduceIte, tfheRadixBitOp, Vector.get_ofFn,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def]
      exact List.ext_getElem (by simp) fun _ _ _ => by
        simp only [List.getElem_ofFn]
        exact bitOpFold_eq w b_br b_ks b_pf b_out ℓ_out bitLUT cbk ksk _ _
          (if h2 : q < 2 * 2 ^ w then Or.inr (Or.inl h2)
           else Or.inr (Or.inr fun hℓo hbo hℓp hbp => hq_odd hkw.1 hkw.2 hℓo hbo hℓp hbp
             (Nat.le_of_not_lt (mt Nat.size_le.mpr hds)) (Nat.le_of_not_lt h2)))

private theorem shiftLimb_eq {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] (himp : c₂ → c₁)
    (g₁ g₂ : ℕ → ℕ) (hg₁ : g₁ 0 = 0) (hg₂ : g₂ 0 = 0)
    (ct₀ : LWECiphertext n q)
    (ct₁ : c₁ → LWECiphertext n q) (ct₂ : c₂ → LWECiphertext n q)
    (hguard : d < 2 ^ w ∨ q < 2 * 2 ^ w ∨
      (ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)) :
    let M := 2 * 2 ^ w
    let loR :=
      if h : c₁ then
        fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (radixLUTResidues M d q g₁) (lweCtResidues (ct₁ h))
      else lweConstResidues (lweCtResidues ct₀).1.length M q 0
    let lo :=
      if h : c₁ then
        materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT M d q g₁) (ct₁ h))
      else lweConst M q 0
    (if h : c₂ then
      fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (radixLUTResidues M d q id)
        (lweAddResidues q loR
          (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
            (radixLUTResidues M d q g₂) (lweCtResidues (ct₂ h))))
     else loR) =
    lweCtResidues (if h : c₂ then
      materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk (radixLUT M d q id)
        (materializeLWECt (lo + materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT M d q g₂) (ct₂ h)))))
     else lo) := by
  have hl : ∀ ct : LWECiphertext n q, (lweCtResidues ct).1.length = n := fun _ => by
    simp [lweCtResidues, polyResidues]
  suffices hzero : (d < 2 ^ w ∨ q < 2 * 2 ^ w) → _ by
    rcases hguard with hlt | hq | ho
    · exact hzero (Or.inl hlt)
    · exact hzero (Or.inr hq)
    · by_cases h0 : q = 0
      · subst h0
        exact hzero (Or.inr (by positivity))
      · have : NeZero q := ⟨h0⟩
        by_cases h2 : c₂
        · have h1 := himp h2
          simp only [h1, h2, ↓reduceDIte, radixLUTResidues_eq,
            fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho,
            lweAddResidues_eq, materializeLWECt_eq]
        · by_cases h1 : c₁
          · simp only [h1, h2, ↓reduceDIte, radixLUTResidues_eq,
              fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho, materializeLWECt_eq]
          · simp only [h1, h2, ↓reduceDIte, hl, lweConstResidues_eq]
  intro hd
  have hz (g : ℕ → ℕ) (hg : g 0 = 0) : radixLUT (2 * 2 ^ w) d q g = fun _ => 0 :=
    hd.elim (fun h => radixLUT_eq_zero_of_width_zero g (Nat.div_eq_of_lt (by omega)) hg)
      (fun h => radixLUT_eq_zero_of_scale_zero g (Nat.div_eq_of_lt h))
  have hzr (g : ℕ → ℕ) (hg : g 0 = 0) :
      radixLUTResidues (2 * 2 ^ w) d q g = List.replicate (2 * d) 0 := by
    rw [radixLUTResidues_eq, hz g hg]
    simp [lutResidues]
  by_cases h2 : c₂
  · have h1 := himp h2
    simp only [h1, h2, ↓reduceDIte, hz g₁ hg₁, hzr g₁ hg₁, hz g₂ hg₂, hzr g₂ hg₂, hz id rfl,
      hzr id rfl, fullDomainPBSResidues_zero_lut, fullDomainPBS_zero_lut, materializeLWECt_eq,
      lweAddResidues, addResidues, lweCtResidues, polyResidues, List.length_ofFn]
    exact Prod.ext (by simp) (by simp)
  · by_cases h1 : c₁
    · have h := hl (ct₁ h1)
      simp only [h1, h2, ↓reduceDIte, hz g₁ hg₁, hzr g₁ hg₁, fullDomainPBSResidues_zero_lut,
        fullDomainPBS_zero_lut, materializeLWECt_eq, lweCtResidues, polyResidues_zero,
        ZMod.val_zero]
      exact Prod.ext (congrArg (fun m => List.replicate m 0) (by simpa [lweCtResidues] using h)) rfl
    · simp only [h1, h2, ↓reduceDIte, hl, lweConstResidues_eq]

private theorem shiftLinear_eq {n d q ℓ_pf k : ℕ}
    (w s b_pf b_out ℓ_out : ℕ)
    (hq_odd : s < w * k → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (A : Fin k → LWECiphertext n q)
    (lhs : List (List ℕ × ℕ)) (rhs : Fin k → LWECiphertext n q)
    (hz : w * k ≤ s → lhs = (List.ofFn fun i => lweCtResidues (A i)).map
      fun ct => lweConstResidues ct.1.length (2 * 2 ^ w) q 0)
    (hzer : w * k ≤ s → ∀ i : Fin k, rhs i = lweConst (2 * 2 ^ w) q 0)
    (hact : s < w * k →
      (d < 2 ^ w ∨ q < 2 * 2 ^ w ∨ (ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)) →
      lhs = List.ofFn fun i => lweCtResidues (rhs i)) :
    lhs = List.ofFn fun i => lweCtResidues (rhs i) := by
  by_cases hswk : w * k ≤ s
  · rw [hz hswk, List.map_ofFn]
    exact List.ext_getElem (by simp) fun i hi _ => by
      have hik : i < k := by simpa using hi
      simp [hzer hswk ⟨i, hik⟩, lweCtResidues, polyResidues, lweConstResidues_eq, lweConst]
  · have hlt := Nat.lt_of_not_ge hswk
    exact hact hlt (if h1 : d < 2 ^ w then Or.inl h1
      else if h2 : q < 2 * 2 ^ w then Or.inr (Or.inl h2)
      else Or.inr (Or.inr fun hℓo hbo hℓp hbp =>
        hq_odd hlt hℓo hbo hℓp hbp (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)))

private theorem tfheRadixShlResidues_eq_raw
    (d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A : List (List ℕ × ℕ)) :
    tfheRadixShlResidues d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk A =
      let M := 2 * 2 ^ w
      if w * A.length ≤ s then A.map fun ct => lweConstResidues ct.1.length M q 0
      else
        let q_s := s / w
        let r_s := s % w
        let pbsLo := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (radixLUTResidues M d q (fun u => (u * 2 ^ r_s) % 2 ^ w))
        let pbsHi := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (radixLUTResidues M d q (fun u => u / 2 ^ (w - r_s)))
        let pbsId := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (radixLUTResidues M d q id)
        let zeros := (A.take q_s).map fun ct => lweConstResidues ct.1.length M q 0
        let src := A.take (A.length - q_s)
        let upper :=
          if r_s = 0 then src.map pbsLo
          else (src.take 1).map pbsLo ++
            ((src.drop 1).zip src).map fun (cur, prev) =>
              pbsId (lweAddResidues q (pbsLo cur) (pbsHi prev))
        zeros ++ upper := by
  unfold tfheRadixShlResidues
  by_cases h1 : w * A.length ≤ s
  · simp only [h1, ↓reduceIte]
    exact List.map_congr_left fun _ _ => by simp [lweConstResidues]
  · by_cases h2 : d.size ≤ w
    · have hfp : fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (List.replicate (2 * d) 0) = fun ct => (List.replicate ct.1.length 0, 0) :=
        funext fun ct => fullDomainPBSResidues_zero_lut _ _ _ _ _ _ _ _ _ _ _ _ ct
      simp only [h1, h2, ↓reduceIte,
        radixLUTResidues_zero_of_size_le h2 (fun u => (u * 2 ^ (s % w)) % 2 ^ w) (by simp),
        radixLUTResidues_zero_of_size_le h2 (fun u => u / 2 ^ (w - s % w)) (by simp),
        radixLUTResidues_zero_of_size_le h2 id rfl, hfp,
        lweConstResidues, Nat.zero_mul, Nat.zero_mod,
        lweAddResidues, addResidues, List.length_map, List.length_zip, List.length_replicate]
    · simp only [h1, h2, ↓reduceIte]

private theorem tfheRadixShrResidues_eq_raw
    (d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A : List (List ℕ × ℕ)) :
    tfheRadixShrResidues d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk A =
      let M := 2 * 2 ^ w
      if w * A.length ≤ s then A.map fun ct => lweConstResidues ct.1.length M q 0
      else
        let q_s := s / w
        let r_s := s % w
        let pbsLo := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (radixLUTResidues M d q (fun u => u / 2 ^ r_s))
        let pbsHi := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (radixLUTResidues M d q (fun u => (u * 2 ^ (w - r_s)) % 2 ^ w))
        let pbsId := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (radixLUTResidues M d q id)
        let src := A.drop q_s
        let lower :=
          if r_s = 0 then src.map pbsLo
          else ((src.zip (src.drop 1)).map fun (cur, nxt) =>
              pbsId (lweAddResidues q (pbsLo cur) (pbsHi nxt))) ++
            (src.drop (src.length - 1)).map pbsLo
        let zeros := (A.drop (A.length - q_s)).map fun ct => lweConstResidues ct.1.length M q 0
        lower ++ zeros := by
  unfold tfheRadixShrResidues
  by_cases h1 : w * A.length ≤ s
  · simp only [h1, ↓reduceIte]
    exact List.map_congr_left fun _ _ => by simp [lweConstResidues]
  · by_cases h2 : d.size ≤ w
    · have hfp : fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
          (List.replicate (2 * d) 0) = fun ct => (List.replicate ct.1.length 0, 0) :=
        funext fun ct => fullDomainPBSResidues_zero_lut _ _ _ _ _ _ _ _ _ _ _ _ ct
      simp only [h1, h2, ↓reduceIte,
        radixLUTResidues_zero_of_size_le h2 (fun u => u / 2 ^ (s % w)) (by simp),
        radixLUTResidues_zero_of_size_le h2 (fun u => (u * 2 ^ (w - s % w)) % 2 ^ w) (by simp),
        radixLUTResidues_zero_of_size_le h2 id rfl, hfp,
        lweConstResidues, Nat.zero_mul, Nat.zero_mod,
        lweAddResidues, addResidues, List.length_map, List.length_zip, List.length_replicate]
    · simp only [h1, h2, ↓reduceIte]

/-- `tfheRadixShlResidues` agrees with `TFHE.tfheRadixShl` whenever
`s < w * k → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`. -/
theorem tfheRadixShlResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : s < w * k → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) :
    tfheRadixShlResidues d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixShl w s b_br b_ks b_pf b_out ℓ_out cbk ksk A).get i) := by
  rw [tfheRadixShlResidues_eq_raw]
  refine shiftLinear_eq w s b_pf b_out ℓ_out hq_odd A _ _
    (fun h => by simp [h])
    (fun h _ => by simp [tfheRadixShl, h, Vector.get_ofFn]) ?_
  intro hlt hguard
  have hwpos : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
  have hqs_lt : s / w < k := (Nat.div_lt_iff_lt_mul hwpos).mpr (by rwa [Nat.mul_comm])
  have hnot : ¬ (w * k ≤ s) := Nat.not_le_of_gt hlt
  simp only [tfheRadixShl, List.length_ofFn, hnot, ↓reduceIte, Vector.get_ofFn]
  apply List.ext_getElem
  · by_cases hr : s % w = 0
    · simp [hr]
      omega
    · simp [hr]
      omega
  · intro i hi _
    have hik : i < k := by
      by_cases hr : s % w = 0 <;> simp [hr] at hi <;> omega
    simp only [List.getElem_ofFn]
    have hstep := shiftLimb_eq w b_br b_ks b_pf b_out ℓ_out cbk ksk
      (c₁ := s / w ≤ i) (c₂ := s % w ≠ 0 ∧ s / w + 1 ≤ i) (fun h => by omega)
      (fun u => (u * 2 ^ (s % w)) % 2 ^ w) (fun u => u / 2 ^ (w - s % w))
      (by simp) (by simp) (A ⟨i, hik⟩)
      (fun _ => A ⟨i - s / w, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hik⟩)
      (fun _ => A ⟨i - s / w - 1,
        Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hik⟩)
      hguard
    dsimp only at hstep
    by_cases h1 : s / w ≤ i
    · rw [List.getElem_append_right (by simpa [Nat.min_eq_left hqs_lt.le] using h1)]
      simp only [List.length_map, List.length_take, List.length_ofFn,
        Nat.min_eq_left hqs_lt.le]
      by_cases hr : s % w = 0
      · have h2 : ¬ (s % w ≠ 0 ∧ s / w + 1 ≤ i) := by simp [hr]
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hstep ⊢
        rw [← hstep]
        simp [hr, List.getElem_take]
      · have hm1 : min 1 (k - s / w) = 1 := Nat.min_eq_left (by omega)
        by_cases h1' : s / w + 1 ≤ i
        · have h2 : s % w ≠ 0 ∧ s / w + 1 ≤ i := ⟨hr, h1'⟩
          simp only [dite_eq_left h1, dite_eq_left h2] at hstep
          rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, ← hstep]
          simp only [hr, ↓reduceIte]
          rw [List.getElem_append_right (by simpa [hm1] using (show 1 ≤ i - s / w by omega))]
          simp [List.getElem_zip, List.getElem_take, hm1,
            Nat.sub_add_cancel (show 1 ≤ i - s / w by omega)]
        · have h2 : ¬ (s % w ≠ 0 ∧ s / w + 1 ≤ i) := by tauto
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hstep ⊢
          rw [← hstep]
          simp only [hr, ↓reduceIte]
          rw [List.getElem_append_left (by simpa [hm1] using (show i - s / w < 1 by omega))]
          simp [List.getElem_take, show i - s / w = 0 by omega]
    · have h2 : ¬ (s % w ≠ 0 ∧ s / w + 1 ≤ i) := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hstep ⊢
      rw [← hstep]
      rw [List.getElem_append_left (by simpa [Nat.min_eq_left hqs_lt.le] using Nat.lt_of_not_ge h1)]
      simp [List.getElem_take]

/-- `tfheRadixShrResidues` agrees with `TFHE.tfheRadixShr` whenever
`s < w * k → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → 2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q`. -/
theorem tfheRadixShrResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : s < w * k → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) :
    tfheRadixShrResidues d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i =>
        lweCtResidues ((tfheRadixShr w s b_br b_ks b_pf b_out ℓ_out cbk ksk A).get i) := by
  rw [tfheRadixShrResidues_eq_raw]
  refine shiftLinear_eq w s b_pf b_out ℓ_out hq_odd A _ _
    (fun h => by simp [h])
    (fun h _ => by simp [tfheRadixShr, h, Vector.get_ofFn]) ?_
  intro hlt hguard
  have hwpos : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
  have hqs_lt : s / w < k := (Nat.div_lt_iff_lt_mul hwpos).mpr (by rwa [Nat.mul_comm])
  have hnot : ¬ (w * k ≤ s) := Nat.not_le_of_gt hlt
  simp only [tfheRadixShr, List.length_ofFn, hnot, ↓reduceIte, Vector.get_ofFn]
  have hsub1 : k - (s / w + 1) + 1 = k - s / w :=
    (Nat.sub_sub k (s / w) 1).symm ▸ Nat.sub_add_cancel (Nat.sub_pos_of_lt hqs_lt)
  have hadd : k - s / w + (k - (k - s / w)) = k := by
    rw [Nat.sub_sub_self hqs_lt.le, Nat.sub_add_cancel hqs_lt.le]
  have hm : min (k - s / w) (k - (s / w + 1)) = k - (s / w + 1) :=
    Nat.min_eq_right (Nat.sub_le_sub_left (Nat.le_succ _) k)
  have hlen' : min (k - s / w) (k - (s / w + 1)) +
      (k - (s / w + (k - s / w - 1)) + (k - (k - s / w))) = k := by
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hqs_lt)
    rw [hm, show s / w + (k - s / w - 1) = k - 1 by
      rw [← Nat.add_sub_assoc (Nat.sub_pos_of_lt hqs_lt), Nat.add_sub_cancel' hqs_lt.le],
      Nat.sub_sub_self hk1, ← Nat.add_assoc, hsub1, hadd]
  apply List.ext_getElem
  · by_cases hr : s % w = 0 <;> simp [hr, hadd, hlen']
  · intro i hi _
    have hik : i < k := by by_cases hr : s % w = 0 <;> simpa [hr, hadd, hlen'] using hi
    simp only [List.getElem_ofFn]
    have hstep := shiftLimb_eq w b_br b_ks b_pf b_out ℓ_out cbk ksk
      (c₁ := i + s / w < k) (c₂ := s % w ≠ 0 ∧ i + s / w + 1 < k) (fun h => by omega)
      (fun u => u / 2 ^ (s % w)) (fun u => (u * 2 ^ (w - s % w)) % 2 ^ w)
      (by simp) (by simp) (A ⟨i, hik⟩)
      (fun h => A ⟨i + s / w, h⟩) (fun h => A ⟨i + s / w + 1, h.2⟩) hguard
    dsimp only at hstep
    by_cases h1 : i + s / w < k
    · rw [List.getElem_append_left (by by_cases hr : s % w = 0 <;> simp [hr] <;> omega)]
      by_cases hr : s % w = 0
      · have h2 : ¬ (s % w ≠ 0 ∧ i + s / w + 1 < k) := by simp [hr]
        simp only [dite_eq_left h1, dite_eq_right h2, ite_eq_right h2] at hstep ⊢
        rw [← hstep]
        simp [hr, List.getElem_drop, Nat.add_comm (s / w) i]
      · by_cases h1' : i + s / w + 1 < k
        · have h2 : s % w ≠ 0 ∧ i + s / w + 1 < k := ⟨hr, h1'⟩
          simp only [dite_eq_left h1, dite_eq_left h2, ite_eq_left h2] at hstep ⊢
          rw [← hstep]
          simp only [hr, ↓reduceIte]
          rw [List.getElem_append_left (by simpa [hm] using (show i < k - (s / w + 1) by omega))]
          simp [List.getElem_zip, List.getElem_drop, Nat.add_comm (s / w) i,
            show i + s / w + 1 = s / w + (1 + i) by omega, Nat.add_assoc]
        · have h2 : ¬ (s % w ≠ 0 ∧ i + s / w + 1 < k) := by tauto
          simp only [dite_eq_left h1, dite_eq_right h2, ite_eq_right h2] at hstep ⊢
          rw [← hstep]
          simp only [hr, ↓reduceIte]
          rw [List.getElem_append_right (by simpa [hm] using (show k - (s / w + 1) ≤ i by omega))]
          simp [List.getElem_drop, hm, Nat.sub_sub,
            show s / w + (k - (s / w + 1)) + (i - (k - (s / w + 1))) = i + s / w by omega]
    · have h2 : ¬ (s % w ≠ 0 ∧ i + s / w + 1 < k) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2, ite_eq_right h2] at hstep ⊢
      rw [← hstep]
      rw [List.getElem_append_right (by by_cases hr : s % w = 0 <;> simp [hr] <;> omega)]
      simp [List.getElem_drop, lweCtResidues, polyResidues]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

private theorem size_le_iff_lt_pow_min (n w : ℕ) : n.size ≤ w ↔ n < 2 ^ min n.size w := by
  by_cases h : n.size ≤ w
  · exact iff_of_true h (by simpa [Nat.min_eq_left h] using Nat.lt_size_self n)
  · exact iff_of_false h (by
      simpa [Nat.min_eq_right (Nat.le_of_not_ge h)] using mt Nat.size_le.mpr h)

/-- `tfheRadixBitNotResidues` is computable in uniform polynomial time with binary `w`, `q`, and
operand limbs. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixBitNotResidues {α : Type} {enc : α ↪ List Bool}
    {w q : α → ℕ} {A : α → List (List ℕ × ℕ)}
    (hw : ComputableInPolyTime w enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x => tfheRadixBitNotResidues (w x) (q x) (A x))
      enc (encList encLWECtResidues) := by
  let w' (x : α) := min (q x).size (w x)
  have hw' : ComputableInPolyTime w' enc encUnary :=
    (ComputableInPolyTime.binary_size.comp hq).binary_min_unary' hw
  have _ : ComputableInPolyTime (fun x => 2 ^ w' x) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hw'
  have hc : ComputableInPolyTime (fun x => decide (q x < 2 ^ w' x)) enc encBool := by realize_ppt
  have hzero := ComputableInPolyTime.mapWith
    (by realize_ppt : ComputableInPolyTime
      (fun p : α × (List ℕ × ℕ) => lweSubResidues (q p.1) (List.replicate p.2.1.length 0, 0) p.2)
      (encProd enc encLWECtResidues) encLWECtResidues) ComputableInPolyTime.id' hA
  have hact := ComputableInPolyTime.mapWith
    (by realize_ppt : ComputableInPolyTime
      (fun p : α × (List ℕ × ℕ) => negateLimbResidues (2 ^ w' p.1) (q p.1) p.2)
      (encProd enc encLWECtResidues) encLWECtResidues) ComputableInPolyTime.id' hA
  exact (ComputableInPolyTime.ite' hc hzero hact).of_enc_eq fun x =>
    congrArg (encList encLWECtResidues) <| by
      unfold tfheRadixBitNotResidues
      by_cases h : (q x).size ≤ w x
      · have hlt : q x < 2 ^ w' x := (size_le_iff_lt_pow_min (q x) (w x)).mp h
        simp only [h, ↓reduceIte, decide_eq_true_eq, hlt]
      · have hnlt : ¬ q x < 2 ^ w' x := mt (size_le_iff_lt_pow_min (q x) (w x)).mpr h
        have hwE : w' x = w x := Nat.min_eq_right (Nat.le_of_not_ge h)
        simp only [h, ↓reduceIte, decide_eq_true_eq]
        rw [ite_eq_right hnlt]
        simp only [hwE]

private theorem bitOpStep_polyTime {α : Type} {enc : α ↪ List Bool}
    {d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {bitLUT : α → ℕ → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encUnary)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hLUT : ComputableInPolyTime (fun p : α × ℕ => bitLUT p.1 p.2) (encProd enc encNat) encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues) :
    ComputableInPolyTime
      (fun t : ((α × ((List ℕ × ℕ) × (List ℕ × ℕ))) × (List ℕ × ℕ)) × ℕ =>
        fullDomainPBSResidues (d t.1.1.1) (q t.1.1.1) (b_br t.1.1.1) (b_ks t.1.1.1)
          (b_pf t.1.1.1) (b_out t.1.1.1) (ℓ_br t.1.1.1) (ℓ_ks t.1.1.1) (ℓ_pf t.1.1.1)
          (ℓ_out t.1.1.1) (cbk t.1.1.1) (ksk t.1.1.1)
          (radixLUTResidues (2 * 2 ^ w t.1.1.1) (d t.1.1.1) (q t.1.1.1) id)
          (lweAddResidues (q t.1.1.1) t.1.2
            (fullDomainPBSResidues (d t.1.1.1) (q t.1.1.1) (b_br t.1.1.1) (b_ks t.1.1.1)
              (b_pf t.1.1.1) (b_out t.1.1.1) (ℓ_br t.1.1.1) (ℓ_ks t.1.1.1) (ℓ_pf t.1.1.1)
              (ℓ_out t.1.1.1) (cbk t.1.1.1) (ksk t.1.1.1)
              (radixLUTResidues (2 * 2 ^ w t.1.1.1) (d t.1.1.1) (q t.1.1.1)
                (fun u => bitLUT t.1.1.1 u * 2 ^ t.2))
              (lweAddResidues (q t.1.1.1)
                (fullDomainPBSResidues (d t.1.1.1) (q t.1.1.1) (b_br t.1.1.1) (b_ks t.1.1.1)
                  (b_pf t.1.1.1) (b_out t.1.1.1) (ℓ_br t.1.1.1) (ℓ_ks t.1.1.1) (ℓ_pf t.1.1.1)
                  (ℓ_out t.1.1.1) (cbk t.1.1.1) (ksk t.1.1.1)
                  (radixLUTResidues (2 * 2 ^ w t.1.1.1) (d t.1.1.1) (q t.1.1.1)
                    (fun u => (u / 2 ^ t.2) % 2)) t.1.1.2.1)
                (fullDomainPBSResidues (d t.1.1.1) (q t.1.1.1) (b_br t.1.1.1) (b_ks t.1.1.1)
                  (b_pf t.1.1.1) (b_out t.1.1.1) (ℓ_br t.1.1.1) (ℓ_ks t.1.1.1) (ℓ_pf t.1.1.1)
                  (ℓ_out t.1.1.1) (cbk t.1.1.1) (ksk t.1.1.1)
                  (radixLUTResidues (2 * 2 ^ w t.1.1.1) (d t.1.1.1) (q t.1.1.1)
                    (fun u => (u / 2 ^ t.2) % 2)) t.1.1.2.2)))))
      (encProd (encProd (encProd enc (encProd encLWECtResidues encLWECtResidues)) encLWECtResidues)
        encUnary) encLWECtResidues := by
  let eP := encProd enc (encProd encLWECtResidues encLWECtResidues)
  let eT := encProd (encProd eP encLWECtResidues) encUnary
  let eU := encProd enc encUnary
  have _ := ComputableInPolyTime.binary_two_pow.comp hw
  have hpa := ComputableInPolyTime.fst (encProd eP encLWECtResidues) encUnary
  have hf1 := (ComputableInPolyTime.fst eP encLWECtResidues).comp hpa
  have hfx := (ComputableInPolyTime.fst enc (encProd encLWECtResidues encLWECtResidues)).comp hf1
  have hproj := hfx.prod (ComputableInPolyTime.snd (encProd eP encLWECtResidues) encUnary)
  have _ := ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd enc encUnary)
  have hM : ComputableInPolyTime (fun x => 2 * 2 ^ w x) enc encNat := by realize_ppt
  have hMU := hM.comp (.fst enc encUnary)
  have hfId := computableInPolyTime_radixLUTResidues (g := fun _ => id) hM hd hq (.snd _ _)
  have hfB := computableInPolyTime_radixLUTResidues (g := fun p u => (u / 2 ^ p.2) % 2)
    hMU (hd.comp (.fst _ _)) (hq.comp (.fst _ _)) (by realize_ppt)
  have _ := hLUT.comp (((ComputableInPolyTime.fst enc encUnary).comp
    (ComputableInPolyTime.fst eU encNat)).prod (ComputableInPolyTime.snd eU encNat))
  have hfT := computableInPolyTime_radixLUTResidues (g := fun p u => bitLUT p.1 u * 2 ^ p.2)
    hMU (hd.comp (.fst _ _)) (hq.comp (.fst _ _)) (by realize_ppt)
  have hpbs {lut : _ → List ℕ} {ct : _ → List ℕ × ℕ}
      (hl : ComputableInPolyTime lut eT (encList encNat))
      (hc : ComputableInPolyTime ct eT encLWECtResidues) :=
    computableInPolyTime_fullDomainPBSResidues (hd.comp hfx) (hq.comp hfx) (hb_br.comp hfx)
      (hb_ks.comp hfx) (hb_pf.comp hfx) (hb_out.comp hfx) (hℓ_br.comp hfx) (hℓ_ks.comp hfx)
      (hℓ_pf.comp hfx) (hℓ_out.comp hfx) (hcbk.comp hfx) (hksk.comp hfx) hl hc
  have hbitA := hpbs (hfB.comp hproj)
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd enc _).comp hf1))
  have hbitB := hpbs (hfB.comp hproj)
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd enc _).comp hf1))
  have hterm := hpbs (hfT.comp hproj)
    (computableInPolyTime_lweAddResidues (hq.comp hfx) hbitA hbitB)
  exact hpbs (hfId.comp hfx) (computableInPolyTime_lweAddResidues (hq.comp hfx)
    ((ComputableInPolyTime.snd eP encLWECtResidues).comp hpa) hterm)

private theorem mapZeroCt_polyTime {α : Type} {enc : α ↪ List Bool}
    {l : α → List (List ℕ × ℕ)} (hl : ComputableInPolyTime l enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x => (l x).map fun ct => (List.replicate ct.1.length 0, 0))
      enc (encList encLWECtResidues) :=
  (ComputableInPolyTime.map (by realize_ppt : ComputableInPolyTime
    (fun ct : List ℕ × ℕ => (List.replicate ct.1.length 0, 0))
    encLWECtResidues encLWECtResidues)).comp hl

private theorem zeroPair_polyTime {α : Type} {enc : α ↪ List Bool}
    {l : α → List ((List ℕ × ℕ) × (List ℕ × ℕ))}
    (hl : ComputableInPolyTime l enc (encList (encProd encLWECtResidues encLWECtResidues))) :
    ComputableInPolyTime
      (fun x => (l x).map fun p => (List.replicate (min p.1.1.length p.2.1.length) 0, 0))
      enc (encList encLWECtResidues) :=
  (ComputableInPolyTime.map (by realize_ppt : ComputableInPolyTime
    (fun p : (List ℕ × ℕ) × (List ℕ × ℕ) => (List.replicate (min p.1.1.length p.2.1.length) 0, 0))
    (encProd encLWECtResidues encLWECtResidues) encLWECtResidues)).comp hl

/-- `tfheRadixBitOpResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`,
and binary `q`, `w`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, operand lists, and a polynomial-time
`bitLUT`. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixBitOpResidues {α : Type} {enc : α ↪ List Bool}
    {d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {bitLUT : α → ℕ → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hLUT : ComputableInPolyTime (fun p : α × ℕ => bitLUT p.1 p.2) (encProd enc encNat) encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixBitOpResidues (d x) (q x) (w x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (bitLUT x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encList encLWECtResidues) := by
  let w' (x : α) := min (d x).size (w x)
  let encPair := encProd enc (encProd encLWECtResidues encLWECtResidues)
  let Bnd (p : α × ((List ℕ × ℕ) × (List ℕ × ℕ))) := (encLWECtResidues p.2.1).length +
    (2 * (p.2.1.1.length * (2 * (encNat (q p.1)).length + 1)) + 1 + (encNat (q p.1)).length)
  have hdB := ComputableInPolyTime.unary_to_binary.comp hd
  have hw' := (ComputableInPolyTime.binary_size.comp hdB).binary_min_unary' hw
  have _ := ComputableInPolyTime.binary_two_pow.comp hw'
  have _ : PolyBounded (fun p => (encPair p).length) (fun p => p.2.1.1.length) := by
    simpa only [encUnary_apply, List.length_replicate] using (by realize_ppt :
      ComputableInPolyTime (fun p => p.2.1.1.length) encPair encUnary).polyBounded_length
  have _ := (hq.comp (.fst enc (encProd encLWECtResidues encLWECtResidues))).polyBounded_length
  have _ := ((ComputableInPolyTime.fst encLWECtResidues encLWECtResidues).comp
    (.snd enc (encProd encLWECtResidues encLWECtResidues))).polyBounded_length
  let step (p : α × ((List ℕ × ℕ) × (List ℕ × ℕ))) (acc : List ℕ × ℕ) (j : ℕ) :=
    let pbs f := fullDomainPBSResidues (d p.1) (q p.1) (b_br p.1) (b_ks p.1) (b_pf p.1) (b_out p.1)
      (ℓ_br p.1) (ℓ_ks p.1) (ℓ_pf p.1) (ℓ_out p.1) (cbk p.1) (ksk p.1) f
    let fB := radixLUTResidues (2 * 2 ^ w' p.1) (d p.1) (q p.1) (fun u => (u / 2 ^ j) % 2)
    pbs (radixLUTResidues (2 * 2 ^ w' p.1) (d p.1) (q p.1) id) (lweAddResidues (q p.1) acc
      (pbs (radixLUTResidues (2 * 2 ^ w' p.1) (d p.1) (q p.1) (fun u => bitLUT p.1 u * 2 ^ j))
        (lweAddResidues (q p.1) (pbs fB p.2.1) (pbs fB p.2.2))))
  have hzip := (ComputableInPolyTime.zip encLWECtResidues encLWECtResidues).comp (hA.prod hB_ct)
  have hact := ComputableInPolyTime.mapWith (ComputableInPolyTime.foldlWith_inv (encP := encPair)
    (encA := encUnary) (encB := encLWECtResidues) (par := id) (step := step) .id'
    (ComputableInPolyTime.range.comp (hw'.comp (.fst _ _))) (by realize_ppt : ComputableInPolyTime
      (fun p : α × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        lweConstResidues p.2.1.1.length (2 * 2 ^ w' p.1) (q p.1) 0) encPair encLWECtResidues)
    (bitOpStep_polyTime hd hq hw' hb_br hb_ks hb_pf hb_out hℓ_br hℓ_ks hℓ_pf hℓ_out
      hLUT hcbk hksk)
    (fun p acc => acc.1.length ≤ p.2.1.1.length ∧ (encLWECtResidues acc).length ≤ Bnd p)
    (fun p => ⟨by simp [lweConstResidues], by
      have h3 : (encLWECtResidues (lweConstResidues p.2.1.1.length (2 * 2 ^ w' p.1) (q p.1) 0)
          ).length ≤ 2 * (encList encNat (List.replicate p.2.1.1.length 0)).length + 1 +
            (encNat 0).length := by
        simp only [lweConstResidues, Nat.zero_mul, Nat.zero_mod]
        enc_len [encLWECtResidues]
      exact (h3.trans (Nat.add_le_add (Nat.add_le_add_right ((Nat.mul_le_mul_left 2
        (length_encList_le_mul encNat (b := 0) (by rw [List.length_replicate])
          fun _ hv => by simp [List.eq_of_mem_replicate hv])).trans (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_left _ (by simp : 2 * (encNat 0).length + 1 ≤
            2 * (encNat (q p.1)).length + 1)))) 1) (by simp))).trans (Nat.le_add_left _ _)⟩)
    (fun p _ _ _ ⟨haccL, _⟩ => fullDomainPBSResidues_enc_le _ _ _ _ _ _ _ _ _ _ p.2.1.1.length
      (Bnd p) (Nat.le_add_left _ _) _ _ _ _ (by
        simpa only [lweAddResidues, addResidues, List.length_map, List.length_zip] using
          (Nat.min_le_left _ _).trans haccL))
    (size := Bnd) (by growth_poly) (fun _ _ h => h.2)) .id' hzip
  refine (ComputableInPolyTime.ite' (by realize_ppt : ComputableInPolyTime (fun x =>
    decide (w x = 0)) enc encBool) (mapZeroCt_polyTime ((ComputableInPolyTime.map (.fst _ _)
    ).comp hzip)) (ComputableInPolyTime.ite' (by realize_ppt : ComputableInPolyTime (fun x =>
    decide (d x < 2 ^ w' x)) enc encBool) (zeroPair_polyTime hzip) hact)).of_enc_eq fun x =>
    congrArg (encList encLWECtResidues) ?_
  unfold tfheRadixBitOpResidues
  by_cases h0 : w x = 0
  · simp [h0]
  · by_cases hs : (d x).size ≤ w x <;> simp only [h0, hs, ↓reduceIte, decide_eq_true_eq]
    · rw [ite_eq_left ((size_le_iff_lt_pow_min (d x) (w x)).mp hs)]
      simp only [Function.comp_apply]
    · rw [ite_eq_right (mt (size_le_iff_lt_pow_min (d x) (w x)).mpr hs)]
      simp only [w', Nat.min_eq_right (Nat.le_of_not_ge hs), Function.comp_apply, id_eq, step]

private theorem shiftClamp_eq {α : Type} {w s : α → ℕ} {A : α → List (List ℕ × ℕ)} {x : α}
    (h : ¬ w x * (A x).length ≤ s x) :
    min (w x) (s x % w x) = s x % w x ∧ min (A x).length (s x / w x) = s x / w x := by
  have hwpos : 0 < w x := Nat.pos_of_ne_zero fun h0 => h (by simp [h0])
  have hqlt : s x / w x < (A x).length :=
    (Nat.div_lt_iff_lt_mul hwpos).mpr (Nat.mul_comm (A x).length (w x) ▸ Nat.lt_of_not_ge h)
  exact ⟨Nat.min_eq_right (Nat.mod_lt (s x) hwpos).le, Nat.min_eq_right hqlt.le⟩

private theorem shiftAssemble_polyTime {α : Type} {enc : α ↪ List Bool}
    {w s : α → ℕ} {A : α → List (List ℕ × ℕ)} (isRight : Bool)
    {fZ fL : α → List (List ℕ × ℕ) → List (List ℕ × ℕ)}
    {fP : α → List ((List ℕ × ℕ) × (List ℕ × ℕ)) → List (List ℕ × ℕ)}
    (hw : ComputableInPolyTime w enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (mZ : ∀ {l}, ComputableInPolyTime l enc (encList encLWECtResidues) →
      ComputableInPolyTime (fun x => fZ x (l x)) enc (encList encLWECtResidues))
    (mL : ∀ {l}, ComputableInPolyTime l enc (encList encLWECtResidues) →
      ComputableInPolyTime (fun x => fL x (l x)) enc (encList encLWECtResidues))
    (mP : ∀ {l}, ComputableInPolyTime l enc
      (encList (encProd encLWECtResidues encLWECtResidues)) →
      ComputableInPolyTime (fun x => fP x (l x)) enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x =>
        let q_s := min (A x).length (s x / w x)
        if isRight then
          let src := (A x).drop q_s
          (if s x % w x = 0 then fL x src
           else fP x (src.zip (src.drop 1)) ++ fL x (src.drop (src.length - 1))) ++
          fZ x ((A x).drop ((A x).length - q_s))
        else
          let src := (A x).take ((A x).length - q_s)
          fZ x ((A x).take q_s) ++
          (if s x % w x = 0 then fL x src
           else fL x (src.take 1) ++ fP x ((src.drop 1).zip src)))
      enc (encList encLWECtResidues) := by
  have h1 : ComputableInPolyTime (fun _ : α => 1) enc encUnary := by realize_ppt
  have hlenU := (ComputableInPolyTime.length_list encLWECtResidues).comp hA
  have hqU := hlenU.binary_min_unary' (by realize_ppt : ComputableInPolyTime (fun x => s x / w x)
    enc encNat)
  have hcMod : ComputableInPolyTime (fun x => decide (s x % w x = 0)) enc encBool := by realize_ppt
  have happ := ComputableInPolyTime.listAppend encLWECtResidues
  have hzip := ComputableInPolyTime.zip encLWECtResidues encLWECtResidues
  cases isRight
  · let hsrc := ComputableInPolyTime.listTakeWithInput hA (hlenU.unary_sub' hqU)
    exact (happ.comp ((mZ (ComputableInPolyTime.listTakeWithInput hA hqU)).prod
      (ComputableInPolyTime.ite' hcMod (mL hsrc)
        (happ.comp ((mL (ComputableInPolyTime.listTakeWithInput hsrc h1)).prod
          (mP (hzip.comp ((ComputableInPolyTime.listDropWithInput hsrc h1).prod hsrc)))))))
      ).of_enc_eq fun x => by simp [Function.comp_apply]
  · let hsrc := ComputableInPolyTime.listDropWithInput hA hqU
    exact (happ.comp ((ComputableInPolyTime.ite' hcMod (mL hsrc)
      (happ.comp ((mP (hzip.comp (hsrc.prod (ComputableInPolyTime.listDropWithInput hsrc h1)))
        ).prod (mL (ComputableInPolyTime.listDropWithInput hsrc
          (((ComputableInPolyTime.length_list encLWECtResidues).comp hsrc).unary_sub' h1)))))
      ).prod (mZ (ComputableInPolyTime.listDropWithInput hA (hlenU.unary_sub' hqU))))
      ).of_enc_eq fun x => by simp [Function.comp_apply]

private theorem shiftStream_polyTime {α : Type} {enc : α ↪ List Bool}
    {d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A : α → List (List ℕ × ℕ)}
    (isRight : Bool) (gLo gHi : ℕ → ℕ → ℕ → ℕ)
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hgLo : ComputableInPolyTime
      (fun p : α × ℕ =>
        gLo (min (d p.1).size (w p.1))
          (min (min (d p.1).size (w p.1)) (s p.1 % w p.1)) p.2)
      (encProd enc encNat) encNat)
    (hgHi : ComputableInPolyTime
      (fun p : α × ℕ =>
        gHi (min (d p.1).size (w p.1))
          (min (min (d p.1).size (w p.1)) (s p.1 % w p.1)) p.2)
      (encProd enc encNat) encNat) :
    ComputableInPolyTime
      (fun x =>
        if w x * (A x).length ≤ s x then (A x).map fun ct => (List.replicate ct.1.length 0, 0)
        else if (d x).size ≤ w x then
          let q_s := s x / w x
          if isRight then
            let src := (A x).drop q_s
            (if s x % w x = 0 then src.map fun ct => (List.replicate ct.1.length 0, 0)
             else ((src.zip (src.drop 1)).map fun (cur, nxt) =>
                 (List.replicate (min cur.1.length nxt.1.length) 0, 0)) ++
               (src.drop (src.length - 1)).map fun ct => (List.replicate ct.1.length 0, 0)) ++
            ((A x).drop ((A x).length - q_s)).map fun ct => (List.replicate ct.1.length 0, 0)
          else
            let src := (A x).take ((A x).length - q_s)
            ((A x).take q_s).map (fun ct => (List.replicate ct.1.length 0, 0)) ++
            (if s x % w x = 0 then src.map fun ct => (List.replicate ct.1.length 0, 0)
             else (src.take 1).map (fun ct => (List.replicate ct.1.length 0, 0)) ++
               ((src.drop 1).zip src).map fun (cur, prev) =>
                 (List.replicate (min cur.1.length prev.1.length) 0, 0))
        else
          let M := 2 * 2 ^ w x
          let q_s := s x / w x
          let r_s := s x % w x
          let pbsLo := fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
            (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
            (radixLUTResidues M (d x) (q x) (gLo (w x) r_s))
          let pbsHi := fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
            (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
            (radixLUTResidues M (d x) (q x) (gHi (w x) r_s))
          let pbsId := fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
            (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
            (radixLUTResidues M (d x) (q x) id)
          if isRight then
            let src := (A x).drop q_s
            (if r_s = 0 then src.map pbsLo
             else ((src.zip (src.drop 1)).map fun (cur, nxt) =>
                 pbsId (lweAddResidues (q x) (pbsLo cur) (pbsHi nxt))) ++
               (src.drop (src.length - 1)).map pbsLo) ++
            ((A x).drop ((A x).length - q_s)).map fun ct => lweConstResidues ct.1.length M (q x) 0
          else
            let src := (A x).take ((A x).length - q_s)
            ((A x).take q_s).map (fun ct => lweConstResidues ct.1.length M (q x) 0) ++
            (if r_s = 0 then src.map pbsLo
             else (src.take 1).map pbsLo ++
               ((src.drop 1).zip src).map fun (cur, prev) =>
                 pbsId (lweAddResidues (q x) (pbsLo cur) (pbsHi prev))))
      enc (encList encLWECtResidues) := by
  let w' (x : α) := min (d x).size (w x)
  have hdB := ComputableInPolyTime.unary_to_binary.comp hd
  have hw' := (ComputableInPolyTime.binary_size.comp hdB).binary_min_unary' hw
  have _ := ComputableInPolyTime.binary_two_pow.comp hw'
  have hM : ComputableInPolyTime (fun x => 2 * 2 ^ w' x) enc encNat := by realize_ppt
  have hfId := computableInPolyTime_radixLUTResidues (g := fun _ => id) hM hd hq (.snd _ _)
  have hfLo := computableInPolyTime_radixLUTResidues
    (g := fun x u => gLo (w' x) (min (w' x) (s x % w x)) u) hM hd hq hgLo
  have hfHi := computableInPolyTime_radixLUTResidues
    (g := fun x u => gHi (w' x) (min (w' x) (s x % w x)) u) hM hd hq hgHi
  have hpbs {β} {e : β ↪ List Bool} {f : β → α} (hf : ComputableInPolyTime f e enc)
      {lut : β → List ℕ} {ct : β → List ℕ × ℕ} (hl : ComputableInPolyTime lut e _)
      (hc : ComputableInPolyTime ct e _) :=
    computableInPolyTime_fullDomainPBSResidues (hd.comp hf) (hq.comp hf) (hb_br.comp hf)
      (hb_ks.comp hf) (hb_pf.comp hf) (hb_out.comp hf) (hℓ_br.comp hf) (hℓ_ks.comp hf)
      (hℓ_pf.comp hf) (hℓ_out.comp hf) (hcbk.comp hf) (hksk.comp hf) hl hc
  have hmapZ {l} (hl : ComputableInPolyTime l enc (encList encLWECtResidues)) :=
    ComputableInPolyTime.mapWith (computableInPolyTime_lweConstResidues
      (by realize_ppt : ComputableInPolyTime (fun p : α × (List ℕ × ℕ) => p.2.1.length)
        (encProd enc encLWECtResidues) encUnary)
      (hM.comp (.fst _ _)) (hq.comp (.fst _ _)) (.const 0)) .id' hl
  have hmapLo {l} (hl : ComputableInPolyTime l enc (encList encLWECtResidues)) :=
    ComputableInPolyTime.mapWith (hpbs (.fst enc encLWECtResidues)
      (hfLo.comp (.fst _ _)) (.snd _ _)) .id' hl
  have hmapPair {l} (hl : ComputableInPolyTime l enc
      (encList (encProd encLWECtResidues encLWECtResidues))) :=
    let hfx := ComputableInPolyTime.fst enc (encProd encLWECtResidues encLWECtResidues)
    let hpr := ComputableInPolyTime.snd enc (encProd encLWECtResidues encLWECtResidues)
    ComputableInPolyTime.mapWith (hpbs hfx (hfId.comp hfx) (computableInPolyTime_lweAddResidues
      (hq.comp hfx) (hpbs hfx (hfLo.comp hfx) ((ComputableInPolyTime.fst _ _).comp hpr))
      (hpbs hfx (hfHi.comp hfx) ((ComputableInPolyTime.snd _ _).comp hpr)))) .id' hl
  have hzero := shiftAssemble_polyTime isRight hw hs hA mapZeroCt_polyTime mapZeroCt_polyTime
    zeroPair_polyTime
  have hact := shiftAssemble_polyTime isRight hw hs hA hmapZ hmapLo hmapPair
  refine (ComputableInPolyTime.ite' (by realize_ppt : ComputableInPolyTime (fun x =>
      decide (w x * (A x).length ≤ s x)) enc encBool) (mapZeroCt_polyTime hA)
    (ComputableInPolyTime.ite' (by realize_ppt : ComputableInPolyTime (fun x =>
      decide (d x < 2 ^ w' x)) enc encBool) hzero hact)).of_enc_eq fun x =>
    congrArg (encList encLWECtResidues) ?_
  by_cases h : w x * (A x).length ≤ s x
  · simp [h]
  · obtain ⟨hrm, hq'⟩ := shiftClamp_eq h
    by_cases hs' : (d x).size ≤ w x
    · cases isRight <;> (
        simp only [h, hs', ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true]
        rw [ite_eq_left ((size_le_iff_lt_pow_min (d x) (w x)).mp hs')]
        simp only [hq'])
    · cases isRight <;> (
        simp only [h, hs', ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true]
        rw [ite_eq_right (mt (size_le_iff_lt_pow_min (d x) (w x)).mpr hs')]
        simp only [show w' x = w x from Nat.min_eq_right (Nat.le_of_not_ge hs'),
          Function.comp_apply, hrm, hq'])

/-- `tfheRadixShlResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`, and
binary `q`, `w`, `s`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, and operand list. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixShlResidues {α : Type} {enc : α ↪ List Bool}
    {d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixShlResidues (d x) (q x) (w x) (s x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x))
      enc (encList encLWECtResidues) := by
  have hw' := (ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hd)).binary_min_unary' hw
  have hrmU := hw'.binary_min_unary' (by realize_ppt : ComputableInPolyTime (fun x => s x % w x)
    enc encNat)
  have _ := ComputableInPolyTime.binary_two_pow.comp hw'
  have _ := ComputableInPolyTime.binary_two_pow.comp hrmU
  have _ := ComputableInPolyTime.binary_two_pow.comp (hw'.unary_sub' hrmU)
  exact shiftStream_polyTime false
    (fun w r u => (u * 2 ^ r) % 2 ^ w) (fun w r u => u / 2 ^ (w - r))
    hd hq hw hs hb_br hb_ks hb_pf hb_out hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA
    (by realize_ppt) (by realize_ppt)

/-- `tfheRadixShrResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`, and
binary `q`, `w`, `s`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, and operand list. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixShrResidues {α : Type} {enc : α ↪ List Bool}
    {d q w s b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixShrResidues (d x) (q x) (w x) (s x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x))
      enc (encList encLWECtResidues) := by
  have hw' := (ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hd)).binary_min_unary' hw
  have hrmU := hw'.binary_min_unary' (by realize_ppt : ComputableInPolyTime (fun x => s x % w x)
    enc encNat)
  have _ := ComputableInPolyTime.binary_two_pow.comp hw'
  have _ := ComputableInPolyTime.binary_two_pow.comp hrmU
  have _ := ComputableInPolyTime.binary_two_pow.comp (hw'.unary_sub' hrmU)
  exact shiftStream_polyTime true
    (fun _ r u => u / 2 ^ r) (fun w r u => (u * 2 ^ (w - r)) % 2 ^ w)
    hd hq hw hs hb_br hb_ks hb_pf hb_out hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA
    (by realize_ppt) (by realize_ppt)

/-! ### 4. Closed Non-Degenerate, Boundary, and Separation Witnesses -/

private def activeBWCBK : CircuitBootKey 1 4 17 2 2 :=
  { bk := fun _ =>
      ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, 2, 1, 3],
          Negacyclic.ofCoeffs ![3, j.val + 4, 2, 1]⟩,
       fun j => ⟨Negacyclic.ofCoeffs ![2, j.val + 1, 3, 1],
          Negacyclic.ofCoeffs ![j.val + 5, 3, 1, 2]⟩⟩
    pfksMask :=
      ⟨fun i => ⟨fun j => ⟨Negacyclic.ofCoeffs ![i.val + 1, j.val + 2, 1, 2],
          Negacyclic.ofCoeffs ![i.val + 3, j.val + 1, 2, 1]⟩⟩,
       ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, 3, 2, 1],
          Negacyclic.ofCoeffs ![2, j.val + 4, 1, 3]⟩⟩⟩
    pfksBody :=
      ⟨fun i => ⟨fun j => ⟨Negacyclic.ofCoeffs ![i.val + 2, j.val + 1, 3, 1],
          Negacyclic.ofCoeffs ![j.val + 2, i.val + 3, 1, 2]⟩⟩,
       ⟨fun j => ⟨Negacyclic.ofCoeffs ![3, j.val + 2, 1, 1],
          Negacyclic.ofCoeffs ![j.val + 1, 5, 2, 2]⟩⟩⟩ }

private def activeBWKSK : LWEKeySwitchKey 4 1 17 2 :=
  ⟨fun j r => ⟨![j.val + 1], r.val + j.val + 2⟩⟩

-- Active `w = 2`, `k = 2`, `d = 4`, `n = 1`, `q = 17`, `s = 3` witness pinning exact outputs for
-- `BitNot`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, and `Shr` (checked with `decide +kernel`).
private example :
    let A : Fin 2 → LWECiphertext 1 17 := ![⟨![1], 5⟩, ⟨![2], 9⟩]
    let B_ct : Fin 2 → LWECiphertext 1 17 := ![⟨![3], 4⟩, ⟨![1], 6⟩]
    let cbkR := circuitBootKeyResidues activeBWCBK
    let kskR := lweKSKResidues activeBWKSK
    let aR := List.ofFn fun i => lweCtResidues (A i)
    let bR := List.ofFn fun i => lweCtResidues (B_ct i)
    let andF := fun u => if u = 2 then 1 else 0
    let orF := fun u => if 1 ≤ u then 1 else 0
    let xorF := fun u => if u = 1 then 1 else 0
    tfheRadixBitNotResidues 2 17 aR = [([16], 1), ([15], 14)] ∧
      tfheRadixBitOpResidues 4 17 2 2 2 2 2 2 2 2 2 andF cbkR kskR aR bR =
        [([4], 0), ([0], 9)] ∧
      tfheRadixBitOpResidues 4 17 2 2 2 2 2 2 2 2 2 orF cbkR kskR aR bR =
        [([8], 5), ([12], 9)] ∧
      tfheRadixBitOpResidues 4 17 2 2 2 2 2 2 2 2 2 xorF cbkR kskR aR bR =
        [([4], 14), ([14], 6)] ∧
      tfheRadixShlResidues 4 17 2 3 2 2 2 2 2 2 2 2 cbkR kskR aR =
        [([0], 0), ([10], 2)] ∧
      tfheRadixShrResidues 4 17 2 3 2 2 2 2 2 2 2 2 cbkR kskR aR =
        [([16], 3), ([0], 0)] ∧
      tfheRadixBitNotResidues 2 17 aR =
        List.ofFn (fun i => lweCtResidues ((tfheRadixBitNot 2 A).get i)) ∧
      tfheRadixBitOpResidues 4 17 2 2 2 2 2 2 2 2 2 andF cbkR kskR aR bR =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixBitAnd 2 2 2 2 2 2 activeBWCBK activeBWKSK A B_ct).get i)) ∧
      tfheRadixBitOpResidues 4 17 2 2 2 2 2 2 2 2 2 orF cbkR kskR aR bR =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixBitOr 2 2 2 2 2 2 activeBWCBK activeBWKSK A B_ct).get i)) ∧
      tfheRadixBitOpResidues 4 17 2 2 2 2 2 2 2 2 2 xorF cbkR kskR aR bR =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixBitXor 2 2 2 2 2 2 activeBWCBK activeBWKSK A B_ct).get i)) ∧
      tfheRadixShlResidues 4 17 2 3 2 2 2 2 2 2 2 2 cbkR kskR aR =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixShl 2 3 2 2 2 2 2 activeBWCBK activeBWKSK A).get i)) ∧
      tfheRadixShrResidues 4 17 2 3 2 2 2 2 2 2 2 2 cbkR kskR aR =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixShr 2 3 2 2 2 2 2 activeBWCBK activeBWKSK A).get i)) := by
  intro A B_ct cbkR kskR aR bR andF orF xorF
  have hodd : Odd 17 := ⟨8, by decide⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    tfheRadixBitNotResidues_eq 2 (fun _ => by decide) A,
    tfheRadixBitOpResidues_eq 2 2 2 2 2 2 andF (fun _ _ _ _ _ _ _ _ => hodd)
      activeBWCBK activeBWKSK A B_ct,
    tfheRadixBitOpResidues_eq 2 2 2 2 2 2 orF (fun _ _ _ _ _ _ _ _ => hodd)
      activeBWCBK activeBWKSK A B_ct,
    tfheRadixBitOpResidues_eq 2 2 2 2 2 2 xorF (fun _ _ _ _ _ _ _ _ => hodd)
      activeBWCBK activeBWKSK A B_ct,
    tfheRadixShlResidues_eq 2 3 2 2 2 2 2 (fun _ _ _ _ _ _ _ => hodd) activeBWCBK activeBWKSK A,
    tfheRadixShrResidues_eq 2 3 2 2 2 2 2 (fun _ _ _ _ _ _ _ => hodd) activeBWCBK activeBWKSK A⟩

-- Boundary witnesses: `k = 0`, `w = 0`, `w * k ≤ s`, `d < 2 ^ w` (including `bitLUT 0 = 1`),
-- and `q < 2 * 2 ^ w` (all without `Odd q`).
private example :
    let zcbk (d q : ℕ) : CircuitBootKey 1 d q 1 1 :=
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let zksk (d q : ℕ) : LWEKeySwitchKey d 1 q 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    let A1 : Fin 1 → LWECiphertext 1 6 := ![⟨![1], 0⟩]
    let B1 : Fin 1 → LWECiphertext 1 6 := ![⟨![0], 0⟩]
    let xnorF := fun u => if u = 0 then 1 else 0
    tfheRadixBitNotResidues 2 0 [] =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixBitNot 2 (Fin.elim0 : Fin 0 → LWECiphertext 1 0)).get i)) ∧
      tfheRadixBitOpResidues 1 0 2 1 1 1 1 1 1 1 1 xnorF (circuitBootKeyResidues (zcbk 1 0))
          (lweKSKResidues (zksk 1 0)) [] [] =
        List.ofFn (fun i => lweCtResidues ((tfheRadixBitOp 2 xnorF 1 1 1 1 1 (zcbk 1 0) (zksk 1 0)
          Fin.elim0 Fin.elim0).get i)) ∧
      tfheRadixBitOpResidues 1 6 1 1 1 1 1 1 1 1 1 xnorF (circuitBootKeyResidues (zcbk 1 6))
          (lweKSKResidues (zksk 1 6)) [([1], 0)] [([0], 0)] =
        List.ofFn (fun i => lweCtResidues ((tfheRadixBitOp 1 xnorF 1 1 1 1 1 (zcbk 1 6) (zksk 1 6)
          A1 B1).get i)) ∧
      tfheRadixBitOpResidues 4 6 2 1 1 1 1 1 1 1 1 xnorF (circuitBootKeyResidues (zcbk 4 6))
          (lweKSKResidues (zksk 4 6)) [([1], 0)] [([0], 0)] =
        List.ofFn (fun i => lweCtResidues ((tfheRadixBitOp 2 xnorF 1 1 1 1 1 (zcbk 4 6) (zksk 4 6)
          A1 B1).get i)) ∧
      tfheRadixShlResidues 1 6 0 0 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 1 6))
          (lweKSKResidues (zksk 1 6)) [([1], 0)] =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixShl 0 0 1 1 1 1 1 (zcbk 1 6) (zksk 1 6) A1).get i)) ∧
      tfheRadixShlResidues 4 6 2 0 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 4 6))
          (lweKSKResidues (zksk 4 6)) [([1], 0)] =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixShl 2 0 1 1 1 1 1 (zcbk 4 6) (zksk 4 6) A1).get i)) ∧
      tfheRadixShrResidues 1 6 2 4 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 1 6))
          (lweKSKResidues (zksk 1 6)) [([1], 0)] =
        List.ofFn (fun i =>
          lweCtResidues ((tfheRadixShr 2 4 1 1 1 1 1 (zcbk 1 6) (zksk 1 6) A1).get i)) := by
  intro zcbk zksk A1 B1 xnorF
  exact ⟨tfheRadixBitNotResidues_eq 2 (fun h => absurd rfl h) Fin.elim0,
    tfheRadixBitOpResidues_eq 2 1 1 1 1 1 xnorF (fun h => absurd rfl h) (zcbk 1 0) (zksk 1 0)
      Fin.elim0 Fin.elim0,
    tfheRadixBitOpResidues_eq 1 1 1 1 1 1 xnorF (fun _ _ _ _ _ _ h => absurd h (by decide))
      (zcbk 1 6) (zksk 1 6) A1 B1,
    tfheRadixBitOpResidues_eq 2 1 1 1 1 1 xnorF (fun _ _ _ _ _ _ _ h => absurd h (by decide))
      (zcbk 4 6) (zksk 4 6) A1 B1,
    tfheRadixShlResidues_eq 0 0 1 1 1 1 1 (fun h => by simp at h) (zcbk 1 6) (zksk 1 6) A1,
    tfheRadixShlResidues_eq 2 0 1 1 1 1 1 (fun _ _ _ _ _ _ h => absurd h (by decide))
      (zcbk 4 6) (zksk 4 6) A1,
    tfheRadixShrResidues_eq 2 4 1 1 1 1 1 (fun h => by omega) (zcbk 1 6) (zksk 1 6) A1⟩

-- Separation counterexample backing `0 < q` in `tfheRadixBitNotResidues_eq` (`k = 1, w = 2,
-- q = 0`).
private example :
    let A : Fin 1 → LWECiphertext 0 0 := ![⟨Fin.elim0, 1⟩]
    tfheRadixBitNotResidues 2 0 [([], 1)] ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixBitNot 2 A).get i) := by
  intro A h
  have := congrArg (fun l : List (List ℕ × ℕ) => (l.headD ([], 0)).2) h
  simp [tfheRadixBitNotResidues, tfheRadixBitNot, lweSubResidues, negateLimb, lweConst,
    lweCtResidues, Vector.get_ofFn, A] at this

private def bwQ6CBK : CircuitBootKey 1 2 6 1 1 :=
  { bk := fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    pfksMask := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    pfksBody := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 1⟩⟩⟩ }

private def bwQ6KSK : LWEKeySwitchKey 2 1 6 1 := ⟨fun _ _ => ⟨0, 0⟩⟩

private theorem bw_q6_cb_eq
    (htv1 : List.replicate 2 1 = polyResidues (testPoly (constSignLUT 2 6 1)).coeffs) :
    rgswResidues (circuitBootstrap 1 2 2 1 bwQ6CBK ⟨![0], 1⟩) =
      ([([0, 0], [0, 0])], [([0, 0], [2, 0])]) := by
  have hms1 : lweModSwitch (2 * 2) (⟨![0], 1⟩ : LWECiphertext 1 6) = ⟨![0], 1⟩ := by
    have h : lweCtResidues (lweModSwitch (2 * 2) (⟨![0], 1⟩ : LWECiphertext 1 6)) = ([0], 1) :=
      (lweModSwitchResidues_eq (q' := 4) (⟨![0], 1⟩ : LWECiphertext 1 6)).symm.trans (by decide)
    exact LWECiphertext.ext (funext fun i => ZMod.val_injective 4 (by
      fin_cases i
      simpa [lweCtResidues, polyResidues] using congrArg (fun p : List ℕ × ℕ => p.1.headD 0) h))
      (ZMod.val_injective 4 (by
        simpa [lweCtResidues, show (1 : ZMod 4).val = 1 by decide] using congrArg Prod.snd h))
  let l0 := sampleExtract (blindRotate 1 bwQ6CBK.bk ![0] 1 (testPoly (constSignLUT 2 6 1)))
  have hse : lweCtResidues l0 = ([0, 0], 1) := by
    rw [← sampleExtractResidues_eq, ← blindRotateResidues_eq, ← htv1]
    decide
  let r0 : LWECiphertext 2 6 := let l := sampleExtract (blindRotate 1 bwQ6CBK.bk ![0] 1
    (testPoly (constSignLUT 2 6 ((2 : ZMod 6)⁻¹ * (2 ^ (0 * 2) : ZMod 6)))))
    ⟨l.mask, l.body + (2 : ZMod 6)⁻¹ * (2 ^ (0 * 2) : ZMod 6)⟩
  have hrow : lweCtResidues r0 = ([0, 0], 2) := by
    dsimp only [r0]
    rw [show (2 : ZMod 6)⁻¹ = 1 from congrArg Int.cast (show (Nat.xgcd 2 6).1 = 1 by
      decide +kernel), Nat.zero_mul, pow_zero, mul_one]
    exact Prod.ext (congrArg Prod.fst hse : polyResidues l0.mask = [0, 0]) (by
      change (l0.body + 1).val = 2
      rw [ZMod.val_add, show l0.body.val = 1 from congrArg Prod.snd hse]
      decide)
  have hpf (ksk : PrivFuncKSKey 2 2 6 1) (out : List ℕ × List ℕ)
      (h : privFuncKeySwitchResidues 2 6 2 1 (privFuncKSKResidues ksk) ([0, 0], 2) = out) :
      (List.ofFn fun _ : Fin 1 => ctResidues (privFuncKeySwitch 2 ksk r0)) = [out] :=
    List.ext_getElem (by simp) fun j hj _ => by
      obtain rfl : j = 0 := by simpa using hj
      simp only [List.getElem_ofFn, List.getElem_singleton]
      rw [← privFuncKeySwitchResidues_eq 2 (fun _ _ _ => by decide), hrow, h]
  unfold circuitBootstrap
  rw [hms1]
  exact Prod.ext (hpf bwQ6CBK.pfksMask _ (by decide)) (hpf bwQ6CBK.pfksBody _ (by decide))

private theorem bw_q6_pbs_eq (f : ZMod (2 * 2) → ZMod 6) (ct : LWECiphertext 1 6) (b : ℕ)
    (hb : b ≤ 2) (hct : lweCtResidues ct = ([0], b)) :
    let tvHi := (List.range 2).map fun j => (6 - (lutResidues f).getD (j + 2) 0 % 6) % 6
    let tvLo := (List.range 2).map fun j => (lutResidues f).getD j 0 % 6
    let ms := lweModSwitchResidues 6 4 ([0], b)
    lweCtResidues (fullDomainPBS 1 1 2 2 1 bwQ6CBK bwQ6KSK f ct) =
      lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues bwQ6KSK)
        (sampleExtractResidues 2 6 (blindRotateAccResidues 2 6 1 1 (bkResidues bwQ6CBK.bk)
          ms.1 ms.2 (rgswCMuxResidues 2 6 2 1 ([([0, 0], [0, 0])], [([0, 0], [2, 0])])
            ([0, 0], tvHi) ([0, 0], tvLo)))) := by
  have htv1 : List.replicate 2 1 = polyResidues (testPoly (constSignLUT 2 6 1)).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, coeffs_testPoly, constSignLUT, show (1 : ZMod 6).val = 1 by decide]
  have hms_eq := (lweModSwitchResidues_eq (q' := 4) ct).symm.trans (by rw [hct])
  have hsgn : lweKeySwitch 1 bwQ6KSK (sampleExtract (blindRotate 1 bwQ6CBK.bk
      (lweModSwitch 4 ct).mask (lweModSwitch 4 ct).body
      (testPoly (constSignLUT 2 6 ((6 / 4 : ℕ) : ZMod 6))))) = ⟨![0], 1⟩ := by
    have h : lweCtResidues (lweKeySwitch 1 bwQ6KSK (sampleExtract (blindRotate 1 bwQ6CBK.bk
        (lweModSwitch 4 ct).mask (lweModSwitch 4 ct).body
        (testPoly (constSignLUT 2 6 ((6 / 4 : ℕ) : ZMod 6)))))) = ([0], 1) := by
      rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateResidues_eq,
        show polyResidues (lweModSwitch 4 ct).mask = _ from congrArg Prod.fst hms_eq,
        show (lweModSwitch 4 ct).body.val = _ from congrArg Prod.snd hms_eq,
        show ((6 / 4 : ℕ) : ZMod 6) = 1 by decide, ← htv1]
      exact (show ∀ k : Fin 3, lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues bwQ6KSK)
          (sampleExtractResidues 2 6 (blindRotateResidues 2 6 1 1 (bkResidues bwQ6CBK.bk)
            (lweModSwitchResidues 6 4 ([0], k.val)).1 (lweModSwitchResidues 6 4 ([0], k.val)).2
            (List.replicate 2 1))) = ([0], 1) by decide) ⟨b, Nat.lt_succ_of_le hb⟩
    exact LWECiphertext.ext (funext fun i => ZMod.val_injective 6 (by
      fin_cases i
      simpa [lweCtResidues, polyResidues] using congrArg (fun p : List ℕ × ℕ => p.1.headD 0) h))
      (ZMod.val_injective 6 (by
        simpa [lweCtResidues, show (1 : ZMod 6).val = 1 by decide] using congrArg Prod.snd h))
  dsimp only
  unfold fullDomainPBS
  dsimp only
  rw [hsgn, ← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateAccResidues_eq,
    ← rgswCMuxResidues_eq, bw_q6_cb_eq htv1]
  simp only [ctResidues]
  rw [show polyResidues (testPoly (negacyclicLo 2 6 f)).coeffs =
        (List.range 2).map fun j => (lutResidues f).getD j 0 % 6 from
      List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
        have hj2 : j < 2 := by simpa [polyResidues] using hj
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
          simp [lutResidues, polyResidues, coeffs_testPoly, negacyclicLo,
            Nat.mod_eq_of_lt (ZMod.val_lt _)],
    show polyResidues (testPoly (negacyclicHi 2 6 f)).coeffs =
        (List.range 2).map fun j => (6 - (lutResidues f).getD (j + 2) 0 % 6) % 6 from
      List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
        have hj2 : j < 2 := by simpa [polyResidues] using hj
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
          simp [lutResidues, polyResidues, coeffs_testPoly, negacyclicHi, ZMod.neg_val',
            Nat.mod_eq_of_lt (ZMod.val_lt _), show (1 + 1 : ZMod (2 * 2)) = 2 by decide,
            show (2 + 1 : ZMod (2 * 2)) = 1 + 2 by decide],
    show polyResidues (Negacyclic.coeffs (0 : Negacyclic (ZMod 6) 2)) = [0, 0] by decide,
    show polyResidues (lweModSwitch 4 ct).mask = _ from congrArg Prod.fst hms_eq,
    show (lweModSwitch 4 ct).body.val = _ from congrArg Prod.snd hms_eq]

-- Separation counterexample backing `Odd q` in `tfheRadixBitOpResidues_eq` (`w = 1, k = 1,
-- d = 2, q = 6, b_pf = 2, b_out = 2`).
private example :
    let xnorF := fun u => if u = 0 then 1 else 0
    tfheRadixBitOpResidues 2 6 1 1 1 2 2 1 1 1 1 xnorF (circuitBootKeyResidues bwQ6CBK)
        (lweKSKResidues bwQ6KSK) [([0], 0)] [([0], 0)] ≠
      List.ofFn fun i => lweCtResidues
        ((tfheRadixBitOp 1 xnorF 1 1 2 2 1 bwQ6CBK bwQ6KSK ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get i) := by
  intro xnorF h
  have hstep (f : ℕ → ℕ) (ct : LWECiphertext 1 6) (b : ℕ) (hb : b ≤ 2)
      (hct : lweCtResidues ct = ([0], b)) := by
    simpa only [radixLUTResidues_eq, circuitBootKeyResidues] using
      bw_q6_pbs_eq (radixLUT 4 2 6 f) ct b hb hct
  have hval := congrArg (fun l : List (List ℕ × ℕ) => (l.headD ([], 0)).2) h
  rw [show (tfheRadixBitOpResidues 2 6 1 1 1 2 2 1 1 1 1 xnorF (circuitBootKeyResidues bwQ6CBK)
      (lweKSKResidues bwQ6KSK) [([0], 0)] [([0], 0)]).headD ([], 0) = ([0], 4)
      by decide +kernel] at hval
  simp only [tfheRadixBitOp, Vector.get_ofFn, List.ofFn_succ, List.ofFn_zero, List.headD_cons,
    Fin.foldl_succ_last, Fin.foldl_zero, materializeLWECt_eq, Fin.val_last,
    Matrix.cons_val_zero] at hval
  let b0 := fullDomainPBS 1 1 2 2 1 bwQ6CBK bwQ6KSK (radixLUT 4 2 6 fun u => (u / 2 ^ 0) % 2)
    ⟨![0], 0⟩
  let t0 := fullDomainPBS 1 1 2 2 1 bwQ6CBK bwQ6KSK (radixLUT 4 2 6 fun u => xnorF u * 2 ^ 0)
    (b0 + b0)
  have hb : lweCtResidues b0 = ([0], 0) :=
    (hstep _ ⟨![0], 0⟩ 0 (by decide) (by decide)).trans (by decide)
  have ht : lweCtResidues t0 = ([0], 2) := (hstep _ (b0 + b0) 0 (by decide) (by
    rw [← lweAddResidues_eq, hb]
    decide)).trans (by decide)
  have h0 : lweCtResidues (lweConst (n := 1) 4 6 0) = ([0], 0) := by
    rw [← lweConstResidues_eq]
    decide
  have ho : lweCtResidues (fullDomainPBS 1 1 2 2 1 bwQ6CBK bwQ6KSK (radixLUT 4 2 6 id)
      (lweConst 4 6 0 + t0)) = ([0], 3) :=
    (hstep id (lweConst 4 6 0 + t0) 2 (by decide) (by
      rw [← lweAddResidues_eq, h0, ht]
      decide)).trans (by decide)
  exact absurd ((congrArg Prod.snd ho).symm.trans hval.symm) (by decide)

-- Separation counterexample backing `Odd q` in `tfheRadixShlResidues_eq` (`s = 0, q = 6`).
private example :
    tfheRadixShlResidues 2 6 1 0 1 1 2 2 1 1 1 1 (circuitBootKeyResidues bwQ6CBK)
        (lweKSKResidues bwQ6KSK) [([0], 1)] ≠
      List.ofFn fun i => lweCtResidues
        ((tfheRadixShl 1 0 1 1 2 2 1 bwQ6CBK bwQ6KSK ![⟨![0], 1⟩]).get i) := by
  intro h
  have hval := congrArg (fun l : List (List ℕ × ℕ) => (l.headD ([], 0)).2) h
  rw [show (tfheRadixShlResidues 2 6 1 0 1 1 2 2 1 1 1 1 (circuitBootKeyResidues bwQ6CBK)
      (lweKSKResidues bwQ6KSK) [([0], 1)]).headD ([], 0) = ([0], 5) by decide +kernel] at hval
  simp only [tfheRadixShl, show ¬ (1 * 1 ≤ 0) by decide, ↓reduceIte, Vector.get_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.headD_cons, materializeLWECt_eq,
    show 0 % 1 = 0 by decide, show 0 / 1 = 0 by decide, show 2 * 2 ^ 1 = 4 by decide,
    ne_eq, not_true_eq_false, false_and, Nat.le_refl, Nat.sub_zero, Fin.val_zero,
    Matrix.cons_val_fin_one] at hval
  have ho := bw_q6_pbs_eq (radixLUT 4 2 6 fun u => (u * 2 ^ 0) % 2 ^ 1) ⟨![0], 1⟩ 1
    (by decide) (by decide)
  rw [← radixLUTResidues_eq] at ho
  rw [congrArg Prod.snd ho] at hval
  exact absurd hval (by decide)

-- Separation counterexample backing `Odd q` in `tfheRadixShrResidues_eq` (`s = 0, q = 6`).
private example :
    tfheRadixShrResidues 2 6 1 0 1 1 2 2 1 1 1 1 (circuitBootKeyResidues bwQ6CBK)
        (lweKSKResidues bwQ6KSK) [([0], 0)] ≠
      List.ofFn fun i => lweCtResidues
        ((tfheRadixShr 1 0 1 1 2 2 1 bwQ6CBK bwQ6KSK ![⟨![0], 0⟩]).get i) := by
  intro h
  have hval := congrArg (fun l : List (List ℕ × ℕ) => (l.headD ([], 0)).2) h
  rw [show (tfheRadixShrResidues 2 6 1 0 1 1 2 2 1 1 1 1 (circuitBootKeyResidues bwQ6CBK)
      (lweKSKResidues bwQ6KSK) [([0], 0)]).headD ([], 0) = ([0], 4) by decide +kernel] at hval
  simp only [tfheRadixShr, show ¬ (1 * 1 ≤ 0) by decide, ↓reduceIte, Vector.get_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.headD_cons, materializeLWECt_eq,
    Nat.zero_div, Nat.zero_mod, Nat.add_zero, show 2 * 2 ^ 1 = 4 by decide,
    ne_eq, not_true_eq_false, false_and, ↓reduceDIte, Fin.val_zero, Nat.zero_lt_one,
    Fin.mk_zero, Matrix.cons_val_zero] at hval
  have ho := bw_q6_pbs_eq (radixLUT 4 2 6 fun u => u / 2 ^ 0) ⟨![0], 0⟩ 0
    (by decide) (by decide)
  rw [← radixLUTResidues_eq] at ho
  rw [congrArg Prod.snd ho] at hval
  exact absurd hval (by decide)

end Cslib.Crypto.RLWE.TFHE
