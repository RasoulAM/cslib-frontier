/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomainNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Multi-Limb Radix Arithmetic

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for deterministic
multi-limb radix-`B` unsigned TFHE addition, subtraction, and comparison from
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith`:

1. **Constant ciphertexts, limb complement, and radix lookup tables** (`lweConstResidues`,
   `negateLimbResidues`, `radixLUTResidues`): exact residue realizations of `TFHE.lweConst`,
   `TFHE.negateLimb`, and `TFHE.radixLUT`, reusing `lweSubResidues` from `TFHE.Native`.
2. **Multi-limb addition, subtraction, and comparison** (`tfheRadixAddResidues`,
   `tfheRadixSubResidues`, `tfheRadixLtResidues`): folds `A.zip B_ct` using `lweAddResidues` and
   `fullDomainPBSResidues` (from `TFHE.FullDomainNative`) with radix sum (`· % B`) and carry
   (`· / B`) lookup tables, deriving the LWE mask dimension from the running ciphertext inside
   `tfheRadixAddResidues`, and defining subtraction and strict comparison directly via
   `negateLimbResidues`, `lweConstResidues`, and `lweSubResidues`.
3. **Uniform polynomial-time witnesses**: keeps `q`, `B`, `b_br`, `b_ks`, `b_pf`, `b_out`, `ℓ_br`,
   `ℓ_ks`, `ℓ_pf`, keys, and ciphertext residues in binary (`encNat`), using unary `encUnary` only
   for `d`, `ℓ_out`, and the output mask length `n` in `lweConstResidues`, `tfheRadixSubResidues`,
   and `tfheRadixLtResidues` (where empty operand lists do not determine `n`).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.lweConst`, `TFHE.negateLimb`, `TFHE.radixLUT`, `TFHE.tfheRadixAdd`,
`TFHE.tfheRadixSub`, and `TFHE.tfheRadixLt`. When `k = 0`, `ℓ_out = 0`, `b_out = 0`, `ℓ_pf = 0`,
`b_pf = 0`, `B = 0`, `d < B`, or `q < 2 * B` (including `q = 0`), the radix addition, subtraction,
and comparison theorems hold without `Odd q`. Noise sampling, probabilistic bounds, signed radix
multiplication/division, and security or hardness claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.lweConstResidues`: native trivial constant LWE ciphertext.
* `Cslib.Crypto.RLWE.TFHE.negateLimbResidues`: native limbwise complement `(B - 1) - v` in `2 * B`.
* `Cslib.Crypto.RLWE.TFHE.radixLUTResidues`: native nearest-bucket radix lookup table.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixAddResidues`: native `k`-limb radix-`B` unsigned addition.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixSubResidues`: native `k`-limb radix-`B` unsigned subtraction.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixLtResidues`: native `k`-limb radix-`B` unsigned `<`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweConstResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.negateLimbResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.radixLUTResidues_eq`: exact semantic agreement for the limb primitives
  (`lweConstResidues_eq` and `radixLUTResidues_eq` unconditional; `negateLimbResidues_eq` under
  `0 < q`).
* `Cslib.Crypto.RLWE.TFHE.tfheRadixAddResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixSubResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixLtResidues_eq`: exact semantic agreement with
  `TFHE.tfheRadixAdd`, `TFHE.tfheRadixSub`, and `TFHE.tfheRadixLt` under
  `k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweConstResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_negateLimbResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_radixLUTResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixAddResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixSubResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixLtResidues`: uniform `@[fun_prop]`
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

/-! ### 1. Native Radix Primitives and Multi-Limb Operations -/

/-- Native trivial constant scalar LWE ciphertext realizing `TFHE.lweConst`. -/
@[expose] def lweConstResidues (n M q v : ℕ) : List ℕ × ℕ :=
  (List.replicate n 0, (v * (q / M)) % q)

/-- Native limbwise complement `(B - 1) - v` in message space `2 * B`, realizing
`TFHE.negateLimb` via `lweSubResidues` and `lweConstResidues`. -/
@[expose] def negateLimbResidues (B q : ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  lweSubResidues q (lweConstResidues ct.1.length (2 * B) q (B - 1)) ct

/-- Native length-`2 * d` nearest-bucket lookup table realizing `TFHE.radixLUT`. -/
@[expose] def radixLUTResidues (M d q : ℕ) (g : ℕ → ℕ) : List ℕ :=
  let w := (2 * d) / M
  (List.range (2 * d)).map fun x => (g (((x + w / 2) / w) % M) * (q / M)) % q

/-- Native `k`-limb radix-`B` unsigned integer addition realizing `TFHE.tfheRadixAdd` by folding
`A.zip B_ct` with `lweAddResidues` and `fullDomainPBSResidues`. Keeps `q`, `B`, `b_*`, `ℓ_br`,
`ℓ_ks`, and `ℓ_pf` binary (`encNat`), derives the LWE mask dimension from the running ciphertext,
and uses unary `encUnary` only for `d` and `ℓ_out`. -/
@[expose] def tfheRadixAddResidues (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) (ct_cin : List ℕ × ℕ) :
    List (List ℕ × ℕ) × (List ℕ × ℕ) :=
  let fMod := radixLUTResidues (2 * B) d q (· % B)
  let fDiv := radixLUTResidues (2 * B) d q (· / B)
  let (rev, c) := (A.zip B_ct).foldl
    (fun (acc, ct_c) (a_i, b_i) =>
      let ct_sum := lweAddResidues q (lweAddResidues q a_i b_i) ct_c
      let s_i := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk fMod ct_sum
      let c_next := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk fDiv ct_sum
      (s_i :: acc, c_next))
    ([], ct_cin)
  (rev.reverse, c)

/-- Native `k`-limb radix-`B` unsigned integer subtraction realizing `TFHE.tfheRadixSub` via
`tfheRadixAddResidues`, `negateLimbResidues`, and `lweConstResidues`. Takes unary `n` so empty
operand lists preserve the output carry mask dimension. -/
@[expose] def tfheRadixSubResidues (n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) : List (List ℕ × ℕ) × (List ℕ × ℕ) :=
  tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
    A (B_ct.map (negateLimbResidues B q)) (lweConstResidues n (2 * B) q 1)

/-- Native `k`-limb radix-`B` unsigned strict comparison realizing `TFHE.tfheRadixLt` as
`lweConst - cout` from `tfheRadixSubResidues`. -/
@[expose] def tfheRadixLtResidues (n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  lweSubResidues q (lweConstResidues n (2 * B) q 1)
    (tfheRadixSubResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk A B_ct).2

/-! ### 2. Exact Semantic Equivalences -/

/-- `lweConstResidues` agrees unconditionally with `lweCtResidues (TFHE.lweConst ...)`. -/
theorem lweConstResidues_eq {n : ℕ} (M q v : ℕ) :
    lweConstResidues n M q v = lweCtResidues (lweConst (n := n) M q v) := by
  have hz : List.replicate n 0 = polyResidues (0 : Fin n → ZMod q) :=
    (polyResidues_zero (d := n) (q := q)).symm
  cases q with
  | zero => simp [lweConstResidues, lweCtResidues, lweConst, hz]
  | succ q =>
    simp only [lweConstResidues, lweCtResidues, lweConst, hz, ZMod.val_natCast]

/-- `negateLimbResidues` agrees with `lweCtResidues (TFHE.negateLimb ...)` whenever `0 < q`. -/
theorem negateLimbResidues_eq {n q : ℕ} (B : ℕ) (hq : 0 < q) (ct : LWECiphertext n q) :
    negateLimbResidues B q (lweCtResidues ct) = lweCtResidues (negateLimb B q ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hl : (lweCtResidues ct).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [negateLimbResidues, hl, lweConstResidues_eq, lweSubResidues_eq]
  rfl

/-- `radixLUTResidues` agrees unconditionally with `lutResidues (TFHE.radixLUT ...)`. -/
theorem radixLUTResidues_eq (M d q : ℕ) (g : ℕ → ℕ) :
    radixLUTResidues M d q g = lutResidues (radixLUT M d q g) := by
  cases q with
  | zero =>
    apply List.ext_getElem (by simp [radixLUTResidues, lutResidues]) fun _ _ _ => ?_
    simp [radixLUTResidues, lutResidues, radixLUT]
  | succ q =>
    apply List.ext_getElem (by simp [radixLUTResidues, lutResidues]) fun i hi _ => ?_
    have hi2d : i < 2 * d := by simpa [radixLUTResidues] using hi
    have : NeZero (2 * d) := ⟨by omega⟩
    simp only [radixLUTResidues, lutResidues, radixLUT, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt hi2d]

private theorem radixAddFold_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) (BR : Fin k → List ℕ × ℕ) (ct_cin : LWECiphertext n q)
    (hstep : ∀ (i : Fin k) (c : LWECiphertext n q) (g : ℕ → ℕ), g 0 = 0 →
      fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (radixLUTResidues (2 * B) d q g)
          (lweAddResidues q (lweAddResidues q (lweCtResidues (A i)) (BR i)) (lweCtResidues c)) =
        lweCtResidues (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * B) d q g) (materializeLWECt (A i + B_ct i + c)))) :
    tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn BR) (lweCtResidues ct_cin) =
      let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin
      (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2) := by
  let step (st : List (List ℕ × ℕ) × (List ℕ × ℕ)) (ab : (List ℕ × ℕ) × (List ℕ × ℕ)) :=
    let s := lweAddResidues q (lweAddResidues q ab.1 ab.2) st.2
    (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
      (radixLUTResidues (2 * B) d q (· % B)) s :: st.1,
     fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
      (radixLUTResidues (2 * B) d q (· / B)) s)
  have hfold : ∀ (m : ℕ) (a b : Fin m → LWECiphertext n q) (br : Fin m → List ℕ × ℕ)
      (_ : ∀ i c (g : ℕ → ℕ), g 0 = 0 →
        fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (radixLUTResidues (2 * B) d q g)
          (lweAddResidues q (lweAddResidues q (lweCtResidues (a i)) (br i)) (lweCtResidues c)) =
        lweCtResidues (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * B) d q g) (materializeLWECt (a i + b i + c))))
      (acc : List (List ℕ × ℕ)) (c : LWECiphertext n q),
      ((List.ofFn fun i => lweCtResidues (a i)).zip (List.ofFn br)).foldl step
        (acc, lweCtResidues c) =
      let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk a b c
      ((List.ofFn fun i => lweCtResidues (res.1 i)).reverse ++ acc, lweCtResidues res.2) := by
    intro m
    induction m with
    | zero => simp [tfheRadixAdd]
    | succ m ih =>
      intro a b br hs acc c
      rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
        List.zip_append (by simp), List.foldl_append, List.zip_cons_cons, List.zip_nil_right,
        List.foldl_cons, List.foldl_nil]
      change step (((List.ofFn fun i => lweCtResidues (Fin.init a i)).zip
        (List.ofFn (Fin.init br))).foldl step (acc, lweCtResidues c))
        (lweCtResidues (a (Fin.last m)), br (Fin.last m)) = _
      rw [ih (Fin.init a) (Fin.init b) (Fin.init br) (fun i => hs i.castSucc) acc c]
      simp only [step, hs (Fin.last m) _ (· % B) (Nat.zero_mod B),
        hs (Fin.last m) _ (· / B) (Nat.zero_div B), tfheRadixAdd, List.ofFn_succ',
        List.concat_eq_append, List.reverse_append, List.reverse_singleton, Fin.snoc_castSucc,
        Fin.snoc_last, materializeLWECt_eq, List.cons_append, List.nil_append]
  simp only [tfheRadixAddResidues]
  rw [hfold k A B_ct BR hstep [] ct_cin]
  simp

private theorem radixAddFold_eq_zero_lut {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (hdiv : B = 0 ∨ d < B ∨ q < 2 * B)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) (BR : Fin k → List ℕ × ℕ)
    (hBR : ∀ i, (BR i).1.length = n) (ct_cin : LWECiphertext n q) :
    tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn BR) (lweCtResidues ct_cin) =
      let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin
      (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2) :=
  radixAddFold_eq B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct BR ct_cin fun i _ g hg => by
    have hzero : radixLUTResidues (2 * B) d q g = List.replicate (2 * d) 0 ∧
        radixLUT (2 * B) d q g = fun _ => 0 := by
      rcases hdiv with hB | hlt | hq
      · exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
            simp [radixLUTResidues, hB],
          funext fun _ => by simp [radixLUT, hB]⟩
      · have hw : 2 * d / (2 * B) = 0 := Nat.div_eq_of_lt (by omega)
        exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
            simp [radixLUTResidues, hw, hg],
          funext fun _ => by simp [radixLUT, hw, hg]⟩
      · have hq0 : q / (2 * B) = 0 := Nat.div_eq_of_lt hq
        exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
            simp [radixLUTResidues, hq0],
          funext fun _ => by simp [radixLUT, hq0]⟩
    simp [hzero.1, hzero.2, fullDomainPBSResidues_zero_lut, fullDomainPBS_zero_lut,
      lweAddResidues, addResidues, lweCtResidues, polyResidues, hBR]

/-- `tfheRadixAddResidues` agrees with `TFHE.tfheRadixAdd` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`
(requiring no `0 < q` guard when `k = 0`, `B = 0`, `d < B`, or `q < 2 * B`). -/
theorem tfheRadixAddResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) (ct_cin : LWECiphertext n q) :
    tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) (lweCtResidues ct_cin) =
      let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin
      (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2) := by
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixAddResidues, tfheRadixAdd]
  · by_cases hdiv : B = 0 ∨ d < B ∨ q < 2 * B
    · exact radixAddFold_eq_zero_lut B b_br b_ks b_pf b_out ℓ_out hdiv cbk ksk A B_ct
        (fun i => lweCtResidues (B_ct i)) (fun _ => by simp [lweCtResidues, polyResidues]) ct_cin
    · push Not at hdiv
      have : NeZero q := ⟨by omega⟩
      have ho := fun h1 h2 h3 h4 => hq_odd hk h1 h2 h3 h4 hdiv.1 hdiv.2.1 hdiv.2.2
      exact radixAddFold_eq B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
        (fun i => lweCtResidues (B_ct i)) ct_cin fun _ _ _ _ => by
          simp only [lweAddResidues_eq, radixLUTResidues_eq,
            fullDomainPBSResidues_eq b_br b_ks b_pf b_out ℓ_out ho, materializeLWECt_eq]

/-- `tfheRadixSubResidues` agrees with `TFHE.tfheRadixSub` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixSubResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheRadixSubResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) =
      let res := tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
      (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2) := by
  unfold tfheRadixSubResidues tfheRadixSub
  rw [List.map_ofFn, lweConstResidues_eq]
  by_cases hdiv : B = 0 ∨ d < B ∨ q < 2 * B
  · exact radixAddFold_eq_zero_lut B b_br b_ks b_pf b_out ℓ_out hdiv cbk ksk A
      (fun i => negateLimb B q (B_ct i))
      (fun i => negateLimbResidues B q (lweCtResidues (B_ct i)))
      (fun _ => by simp [negateLimbResidues, lweSubResidues, subResidues, lweConstResidues,
        lweCtResidues, polyResidues]) (lweConst (2 * B) q 1)
  · push Not at hdiv
    have hq : 0 < q := by omega
    rw [show (negateLimbResidues B q ∘ fun i => lweCtResidues (B_ct i)) =
        (fun i => lweCtResidues (negateLimb B q (B_ct i))) from
        funext fun i => negateLimbResidues_eq B hq (B_ct i)]
    exact tfheRadixAddResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd cbk ksk A
      (fun i => negateLimb B q (B_ct i)) (lweConst (2 * B) q 1)

/-- `tfheRadixLtResidues` agrees with `lweCtResidues (TFHE.tfheRadixLt ...)` whenever
`k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheRadixLtResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheRadixLtResidues n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (B_ct i)) =
      lweCtResidues (tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct) := by
  unfold tfheRadixLtResidues tfheRadixLt
  rw [tfheRadixSubResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd cbk ksk A B_ct,
    lweConstResidues_eq]
  cases q with
  | zero =>
    have hl : ∀ g : ℕ → ℕ, radixLUT (2 * B) d 0 g = fun _ => 0 := fun g => by
      funext _
      simp [radixLUT]
    have h0 : ∀ (m : ℕ) (a b : Fin m → LWECiphertext n 0),
        (tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk a b).2 = ⟨0, 0⟩ := fun m => by
      cases m with
      | zero =>
        intro _ _
        simp [tfheRadixSub, tfheRadixAdd, lweConst]
      | succ m =>
        intro a b
        simp [tfheRadixSub, tfheRadixAdd, hl, fullDomainPBS_zero_lut, materializeLWECt_eq]
    have hzr : polyResidues (0 : Fin n → ZMod 0) = List.replicate n 0 :=
      polyResidues_zero (d := n) (q := 0)
    simp only [h0 k A B_ct, lweSubResidues, subResidues, lweCtResidues, lweConst, hzr]
    exact Prod.ext
      (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues])
      (by simp)
  | succ q =>
    have : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
    exact lweSubResidues_eq _ _

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `lweConstResidues` is computable in uniform polynomial time with unary `n` and binary `M`,
`q`, and `v`. -/
@[fun_prop]
theorem computableInPolyTime_lweConstResidues {α : Type} {enc : α ↪ List Bool}
    {n M q v : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hM : ComputableInPolyTime M enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => lweConstResidues (n x) (M x) (q x) (v x))
      enc encLWECtResidues :=
  (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)).prod (by realize_ppt)

/-- `negateLimbResidues` is computable in uniform polynomial time with binary `B`, `q`, and
ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_negateLimbResidues {α : Type} {enc : α ↪ List Bool}
    {B q : α → ℕ} {ct : α → List ℕ × ℕ}
    (hB : ComputableInPolyTime B enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => negateLimbResidues (B x) (q x) (ct x))
      enc encLWECtResidues := by
  have hlen : ComputableInPolyTime (fun x => (ct x).1.length) enc encUnary := by realize_ppt
  have h2B : ComputableInPolyTime (fun x => 2 * B x) enc encNat := by realize_ppt
  have hBm : ComputableInPolyTime (fun x => B x - 1) enc encNat := by realize_ppt
  exact computableInPolyTime_lweSubResidues hq
    (computableInPolyTime_lweConstResidues hlen h2B hq hBm) hct

/-- `radixLUTResidues` is computable in uniform polynomial time with unary `d` and binary `M`,
`q`, and lookup function `g`. -/
@[fun_prop]
theorem computableInPolyTime_radixLUTResidues {α : Type} {enc : α ↪ List Bool}
    {M d q : α → ℕ} {g : α → ℕ → ℕ}
    (hM : ComputableInPolyTime M enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hg : ComputableInPolyTime (fun p : α × ℕ => g p.1 p.2) (encProd enc encNat) encNat) :
    ComputableInPolyTime (fun x => radixLUTResidues (M x) (d x) (q x) (g x))
      enc (encList encNat) := by
  have hfst : ComputableInPolyTime Prod.fst (encProd enc encNat) enc :=
    ComputableInPolyTime.fst enc encNat
  have h2d : ComputableInPolyTime (fun x => 2 * d x) enc encUnary := by realize_ppt
  have hbucket : ComputableInPolyTime
      (fun p : α × ℕ =>
        let w := (2 * d p.1) / M p.1
        ((p.2 + w / 2) / w) % M p.1)
      (encProd enc encNat) encNat := by
    have hdN : ComputableInPolyTime d enc encNat := by realize_ppt
    realize_ppt
  have hval : ComputableInPolyTime
      (fun p : α × ℕ =>
        let w := (2 * d p.1) / M p.1
        (g p.1 (((p.2 + w / 2) / w) % M p.1) * (q p.1 / M p.1)) % q p.1)
      (encProd enc encNat) encNat := by
    have hgv := hg.comp (hfst.prod hbucket)
    realize_ppt
  exact ComputableInPolyTime.mapWith hval ComputableInPolyTime.id'
    (ComputableInPolyTime.range_binary.comp h2d)

private theorem fullDomainPBSResidues_enc_le
    (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n B : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ B)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (f : List ℕ) (ct : List ℕ × ℕ) (hct : ct.1.length ≤ n) :
    let out := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk f ct
    out.1.length ≤ n ∧ (encLWECtResidues out).length ≤ B := by
  let out := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk f ct
  have hle : out.1.length ≤ n :=
    (show out.1.length = ct.1.length by simp [out, fullDomainPBSResidues,
      lweKeySwitchResidues]).le.trans hct
  have hmem : ∀ v ∈ out.1, v ≤ q := fun v hv => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by
      simpa only [out, fullDomainPBSResidues, lweKeySwitchResidues] using hv)
    cases q with
    | zero => simp
    | succ q => exact (Nat.mod_lt _ (Nat.succ_pos q)).le
  have hbody : out.2 ≤ q := by
    cases q with
    | zero =>
      have hse0 : sampleExtractResidues d 0 ([], []) = (List.replicate d 0, 0) := Prod.ext
        (List.ext_getElem (by simp [sampleExtractResidues, sampleExtractAtResidues])
          fun _ _ _ => by simp [sampleExtractResidues, sampleExtractAtResidues])
        (by simp [sampleExtractResidues, sampleExtractAtResidues])
      have hba0 (m b a) : blindRotateAccResidues d 0 b_br ℓ_br cbk.1 m b a = ([], []) := by
        simp [blindRotateAccResidues, blindRotateAccWithResidues]
      simp [out, fullDomainPBSResidues, hba0, hse0, lweKeySwitchResidues_zero_ct]
    | succ q =>
      have hpos : (0 : ℤ) < ((q + 1 : ℕ) : ℤ) := by omega
      unfold out fullDomainPBSResidues lweKeySwitchResidues
      exact ((Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr (Int.emod_lt_of_pos _ hpos)).le
  have h1 := Nat.mul_le_mul_left 2
    (length_encList_le_mul encNat hle fun v hv => length_encNat_mono (hmem v hv))
  have h2 := length_encNat_mono hbody
  have h3 : (encLWECtResidues out).length ≤
      2 * (encList encNat out.1).length + 1 + (encNat out.2).length := by
    enc_len [encLWECtResidues]
  exact ⟨hle, (h3.trans (Nat.add_le_add (Nat.add_le_add_right h1 1) h2)).trans hB⟩

/-- `tfheRadixAddResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out` and
binary `q`, `B`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, operand lists, and carry-in ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixAddResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)} {ct_cin : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues))
    (hcin : ComputableInPolyTime ct_cin enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheRadixAddResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (B_ct x) (ct_cin x))
      enc (encProd (encList encLWECtResidues) encLWECtResidues) := by
  let fMod x := radixLUTResidues (2 * B x) (d x) (q x) (· % B x)
  let fDiv x := radixLUTResidues (2 * B x) (d x) (q x) (· / B x)
  let Bnd x := (encLWECtResidues (ct_cin x)).length +
    (2 * ((ct_cin x).1.length * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length)
  let encItem := encProd encLWECtResidues encLWECtResidues
  let encAcc := encProd (encList encLWECtResidues) encLWECtResidues
  have hfMod : ComputableInPolyTime fMod enc (encList encNat) :=
    computableInPolyTime_radixLUTResidues (by realize_ppt) hd hq (by realize_ppt)
  have hfDiv : ComputableInPolyTime fDiv enc (encList encNat) :=
    computableInPolyTime_radixLUTResidues (by realize_ppt) hd hq (by realize_ppt)
  have hzip := (ComputableInPolyTime.zip encLWECtResidues encLWECtResidues).comp (hA.prod hB_ct)
  have hqB := hq.polyBounded_length
  have hcinB := hcin.polyBounded_length
  have hzB := hzip.polyBounded_length
  have hlenB : PolyBounded (fun x => (enc x).length) (fun x => (ct_cin x).1.length) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => (ct_cin x).1.length) enc encUnary
        ).polyBounded_length
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encProd (encProd encNat encNat) (encProd (encProd encNat encNat)
      (encProd (encProd encNat encUnary) (encProd encCircuitBootKeyResidues
        (encProd encLWEKSKResidues (encProd (encList encNat) (encList encNat)))))))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encP := encP) (encA := encItem)
    (encL := encList encItem) (encB := encAcc)
    (par := fun x => (((d x, q x), (b_br x, b_ks x)), ((b_pf x, b_out x),
      ((ℓ_br x, ℓ_ks x), ((ℓ_pf x, ℓ_out x), (cbk x, (ksk x, (fMod x, fDiv x))))))))
    (list := fun x => (A x).zip (B_ct x)) (init := fun x => ([], ct_cin x))
    (step := fun (((d', q'), (b_br', b_ks')), ((b_pf', b_out'),
        ((ℓ_br', ℓ_ks'), ((ℓ_pf', ℓ_out'), (cbk', (ksk', (fm, fd'))))))) st ab =>
      let s := lweAddResidues q' (lweAddResidues q' ab.1 ab.2) st.2
      (fullDomainPBSResidues d' q' b_br' b_ks' b_pf' b_out' ℓ_br' ℓ_ks' ℓ_pf' ℓ_out'
        cbk' ksk' fm s :: st.1,
       fullDomainPBSResidues d' q' b_br' b_ks' b_pf' b_out' ℓ_br' ℓ_ks' ℓ_pf' ℓ_out'
        cbk' ksk' fd' s))
    (by realize_ppt) hzip (by realize_ppt) (by realize_ppt)
    (fun x pre st => st.1.length = pre.length ∧ (∀ s ∈ st.1, (encLWECtResidues s).length ≤ Bnd x)
      ∧ st.2.1.length ≤ (ct_cin x).1.length ∧ (encLWECtResidues st.2).length ≤ Bnd x)
    (fun _ => ⟨rfl, by simp, le_rfl, Nat.le_add_right _ _⟩)
    (fun x _ st ab _ ⟨h1, h2, h3, _⟩ => by
      have hsumL : (lweAddResidues (q x) (lweAddResidues (q x) ab.1 ab.2) st.2).1.length ≤
          (ct_cin x).1.length := by
        simpa only [lweAddResidues, addResidues, List.length_map, List.length_zip] using
          (Nat.min_le_right _ _).trans h3
      have hstep (f) := fullDomainPBSResidues_enc_le (d x) (q x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (ct_cin x).1.length (Bnd x)
        (Nat.le_add_left _ _) (cbk x) (ksk x) f _ hsumL
      exact ⟨by simp [h1], fun _ hm => (List.mem_cons.mp hm).elim (· ▸ (hstep (fMod x)).2) (h2 _),
        (hstep (fDiv x)).1, (hstep (fDiv x)).2⟩)
    (size := fun x => 2 * ((encList encItem ((A x).zip (B_ct x))).length * (2 * Bnd x + 1)) +
      1 + Bnd x) (by growth_poly) (fun x pre st hpre ⟨h1, h2, _, h4⟩ => by
      have hl := length_encList_le_mul encLWECtResidues (h1.le.trans (hpre.length_le.trans
        (Cslib.Encoding.length_le_length_encList encItem ((A x).zip (B_ct x))))) h2
      have hp : (encAcc st).length ≤ 2 * (encList encLWECtResidues st.1).length + 1 +
          (encLWECtResidues st.2).length := by enc_len [encAcc]
      omega)).1
  exact ((ComputableInPolyTime.listReverse encLWECtResidues).comp
    ((ComputableInPolyTime.fst _ _).comp hfold)).prod ((ComputableInPolyTime.snd _ _).comp hfold)

/-- `tfheRadixSubResidues` is computable in uniform polynomial time with unary `n`, `d`, and
`ℓ_out`, and binary `q`, `B`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, and operand lists. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixSubResidues {α : Type} {enc : α ↪ List Bool}
    {n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixSubResidues (n x) (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encProd (encList encLWECtResidues) encLWECtResidues) := by
  have hneg : ComputableInPolyTime (fun x => (B_ct x).map (negateLimbResidues (B x) (q x)))
      enc (encList encLWECtResidues) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_negateLimbResidues
        (hB.comp (ComputableInPolyTime.fst enc encLWECtResidues))
        (hq.comp (ComputableInPolyTime.fst enc encLWECtResidues))
        (ComputableInPolyTime.snd enc encLWECtResidues))
      ComputableInPolyTime.id' hB_ct
  have h2B : ComputableInPolyTime (fun x => 2 * B x) enc encNat := by realize_ppt
  have h1 : ComputableInPolyTime (fun _ => 1) enc encNat := ComputableInPolyTime.const 1
  exact computableInPolyTime_tfheRadixAddResidues hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hneg
    (computableInPolyTime_lweConstResidues hn h2B hq h1)

/-- `tfheRadixLtResidues` is computable in uniform polynomial time with unary `n`, `d`, and
`ℓ_out`, and binary `q`, `B`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, and operand lists. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixLtResidues {α : Type} {enc : α ↪ List Bool}
    {n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixLtResidues (n x) (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (B_ct x))
      enc encLWECtResidues := by
  have h2B : ComputableInPolyTime (fun x => 2 * B x) enc encNat := by realize_ppt
  have h1 : ComputableInPolyTime (fun _ => 1) enc encNat := ComputableInPolyTime.const 1
  have hsub := (ComputableInPolyTime.snd _ _).comp
    (computableInPolyTime_tfheRadixSubResidues hn hd hq hB hb_br hb_ks hb_pf hb_out
      hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hB_ct)
  exact computableInPolyTime_lweSubResidues hq (computableInPolyTime_lweConstResidues hn h2B hq h1)
    hsub

/-! ### 4. Closed Non-Degenerate, Boundary, and Separation Witnesses -/

private def activeCBK : CircuitBootKey 1 2 17 2 2 :=
  { bk := fun _ =>
      ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, 2], Negacyclic.ofCoeffs ![3, j.val + 4]⟩,
       fun j => ⟨Negacyclic.ofCoeffs ![2, j.val + 1], Negacyclic.ofCoeffs ![j.val + 5, 3]⟩⟩
    pfksMask :=
      ⟨fun i => ⟨fun j => ⟨Negacyclic.ofCoeffs ![i.val + 1, j.val + 2],
        Negacyclic.ofCoeffs ![i.val + 3, j.val + 1]⟩⟩,
       ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, 3], Negacyclic.ofCoeffs ![2, j.val + 4]⟩⟩⟩
    pfksBody :=
      ⟨fun i => ⟨fun j => ⟨Negacyclic.ofCoeffs ![i.val + 2, j.val + 1],
        Negacyclic.ofCoeffs ![j.val + 2, i.val + 3]⟩⟩,
       ⟨fun j => ⟨Negacyclic.ofCoeffs ![3, j.val + 2], Negacyclic.ofCoeffs ![j.val + 1, 5]⟩⟩⟩ }

private def activeKSK : LWEKeySwitchKey 2 1 17 2 :=
  ⟨fun j r => ⟨![j.val + 1], r.val + j.val + 2⟩⟩

-- Active `k = 2`, `B = 2`, `d = 2`, `n = 1`, `q = 17` witness with nonzero keys and operands,
-- verifying agreement and pinning exact computed outputs for all six native operations.
private example :
    let A : Fin 2 → LWECiphertext 1 17 := ![⟨![1], 5⟩, ⟨![2], 9⟩]
    let B_ct : Fin 2 → LWECiphertext 1 17 := ![⟨![3], 4⟩, ⟨![1], 6⟩]
    let cin : LWECiphertext 1 17 := ⟨![2], 3⟩
    let cbkR := circuitBootKeyResidues activeCBK
    let kskR := lweKSKResidues activeKSK
    let aR := List.ofFn fun i => lweCtResidues (A i)
    let bR := List.ofFn fun i => lweCtResidues (B_ct i)
    let cR := lweCtResidues cin
    lweConstResidues 1 4 17 1 = ([0], 4) ∧
      negateLimbResidues 2 17 ([3], 4) = ([14], 0) ∧
      radixLUTResidues 4 2 17 (· % 2) = [0, 4, 0, 4] ∧
      tfheRadixAddResidues 2 17 2 2 2 2 2 2 2 2 2 cbkR kskR aR bR cR =
        ([([11], 13), ([0], 0)], ([13], 1)) ∧
      tfheRadixSubResidues 1 2 17 2 2 2 2 2 2 2 2 2 cbkR kskR aR bR =
        ([([0], 0), ([0], 4)], ([0], 4)) ∧
      tfheRadixLtResidues 1 2 17 2 2 2 2 2 2 2 2 2 cbkR kskR aR bR = ([0], 0) ∧
      tfheRadixAddResidues 2 17 2 2 2 2 2 2 2 2 2 cbkR kskR aR bR cR =
        (let res := tfheRadixAdd 2 2 2 2 2 2 activeCBK activeKSK A B_ct cin
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixSubResidues 1 2 17 2 2 2 2 2 2 2 2 2 cbkR kskR aR bR =
        (let res := tfheRadixSub 2 2 2 2 2 2 activeCBK activeKSK A B_ct
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixLtResidues 1 2 17 2 2 2 2 2 2 2 2 2 cbkR kskR aR bR =
        lweCtResidues (tfheRadixLt 2 2 2 2 2 2 activeCBK activeKSK A B_ct) := by
  intro A B_ct cin cbkR kskR aR bR cR
  have hodd : Odd 17 := ⟨8, by decide⟩
  exact ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    tfheRadixAddResidues_eq 2 2 2 2 2 2 (fun _ _ _ _ _ _ _ _ => hodd)
      activeCBK activeKSK A B_ct cin,
    tfheRadixSubResidues_eq 2 2 2 2 2 2 (fun _ _ _ _ _ _ _ _ => hodd)
      activeCBK activeKSK A B_ct,
    tfheRadixLtResidues_eq 2 2 2 2 2 2 (fun _ _ _ _ _ _ _ _ => hodd)
      activeCBK activeKSK A B_ct⟩

-- Degenerate and zero-collapse boundaries (`k = 0`, `q = 0`, `B = 0`, `d < B`, `q < 2 * B`).
private example :
    let zcbk (q ℓ_br ℓ_pf : ℕ) : CircuitBootKey 1 1 q ℓ_br ℓ_pf :=
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let zksk (q ℓ_ks : ℕ) : LWEKeySwitchKey 1 1 q ℓ_ks := ⟨fun _ _ => ⟨0, 0⟩⟩
    lweConstResidues 1 0 0 5 = lweCtResidues (lweConst (n := 1) 0 0 5) ∧
      radixLUTResidues 0 1 0 (· % 1) = lutResidues (radixLUT 0 1 0 (· % 1)) ∧
      tfheRadixAddResidues 1 0 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 0 1 1))
          (lweKSKResidues (zksk 0 1)) [] [] ([0], 0) = ([], ([0], 0)) ∧
      tfheRadixAddResidues 1 0 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 0 1 1))
          (lweKSKResidues (zksk 0 1)) [([1], 0)] [([0], 0)] ([0], 0) =
        (let res := tfheRadixAdd 2 1 1 1 1 1 (zcbk 0 1 1) (zksk 0 1)
          ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixAddResidues 1 2 0 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 2 1 1))
          (lweKSKResidues (zksk 2 1)) [([1], 0)] [([0], 0)] ([0], 0) =
        (let res := tfheRadixAdd 0 1 1 1 1 1 (zcbk 2 1 1) (zksk 2 1)
          ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixAddResidues 1 2 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 2 1 1))
          (lweKSKResidues (zksk 2 1)) [([1], 0)] [([0], 0)] ([0], 0) =
        (let res := tfheRadixAdd 2 1 1 1 1 1 (zcbk 2 1 1) (zksk 2 1)
          ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixAddResidues 1 6 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6 1 1))
          (lweKSKResidues (zksk 6 1)) [([1], 0)] [([0], 0)] ([0], 0) =
        (let res := tfheRadixAdd 2 1 1 1 1 1 (zcbk 6 1 1) (zksk 6 1)
          ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixSubResidues 1 1 0 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 0 1 1))
          (lweKSKResidues (zksk 0 1)) [([1], 0)] [([0], 0)] =
        (let res := tfheRadixSub 1 1 1 1 1 1 (zcbk 0 1 1) (zksk 0 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩]
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixSubResidues 1 1 6 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6 1 1))
          (lweKSKResidues (zksk 6 1)) [([1], 0)] [([0], 0)] =
        (let res := tfheRadixSub 2 1 1 1 1 1 (zcbk 6 1 1) (zksk 6 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩]
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) ∧
      tfheRadixLtResidues 1 1 0 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 0 1 1))
          (lweKSKResidues (zksk 0 1)) [([1], 0)] [([0], 0)] =
        lweCtResidues (tfheRadixLt 1 1 1 1 1 1 (zcbk 0 1 1) (zksk 0 1)
          ![⟨![1], 0⟩] ![⟨![0], 0⟩]) ∧
      tfheRadixLtResidues 1 1 6 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6 1 1))
          (lweKSKResidues (zksk 6 1)) [([1], 0)] [([0], 0)] =
        lweCtResidues (tfheRadixLt 2 1 1 1 1 1 (zcbk 6 1 1) (zksk 6 1)
          ![⟨![1], 0⟩] ![⟨![0], 0⟩]) := by
  intro zcbk zksk
  exact ⟨lweConstResidues_eq 0 0 5, radixLUTResidues_eq 0 1 0 (· % 1), by decide,
    tfheRadixAddResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ _ h => by omega)
      (zcbk 0 1 1) (zksk 0 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩,
    tfheRadixAddResidues_eq 0 1 1 1 1 1 (fun _ _ _ _ _ h => absurd rfl h)
      (zcbk 2 1 1) (zksk 2 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩,
    tfheRadixAddResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ _ h => by omega)
      (zcbk 2 1 1) (zksk 2 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩,
    tfheRadixAddResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ h => absurd h (by decide))
      (zcbk 6 1 1) (zksk 6 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩,
    tfheRadixSubResidues_eq 1 1 1 1 1 1 (fun _ _ _ _ _ _ _ h => by omega)
      (zcbk 0 1 1) (zksk 0 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩],
    tfheRadixSubResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ h => absurd h (by decide))
      (zcbk 6 1 1) (zksk 6 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩],
    tfheRadixLtResidues_eq 1 1 1 1 1 1 (fun _ _ _ _ _ _ _ h => by omega)
      (zcbk 0 1 1) (zksk 0 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩],
    tfheRadixLtResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ h => absurd h (by decide))
      (zcbk 6 1 1) (zksk 6 1) ![⟨![1], 0⟩] ![⟨![0], 0⟩]⟩

private def q6CBK : CircuitBootKey 1 2 6 1 1 :=
  { bk := fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    pfksMask := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    pfksBody := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 1⟩⟩⟩ }

private def q6KSK : LWEKeySwitchKey 2 1 6 1 := ⟨fun _ _ => ⟨0, 0⟩⟩

private theorem q6_tv1 (c : ZMod 6) :
    List.replicate 2 c.val = polyResidues (testPoly (constSignLUT 2 6 c)).coeffs :=
  List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
    simp [polyResidues, coeffs_testPoly, constSignLUT]

private theorem q6_lift {q : ℕ} [NeZero q] (ct : LWECiphertext 1 q) (b : ℕ) (hb : b < q)
    (h : lweCtResidues ct = ([0], b)) : ct = ⟨![0], b⟩ :=
  LWECiphertext.ext (funext fun i => ZMod.val_injective q (by
    fin_cases i
    simpa [lweCtResidues, polyResidues] using congrArg (fun p : List ℕ × ℕ => p.1.headD 0) h))
    (ZMod.val_injective q (by
      simpa [lweCtResidues, ZMod.val_natCast_of_lt hb] using congrArg Prod.snd h))

private theorem q6_cb_eq :
    rgswResidues (circuitBootstrap 1 2 1 1 q6CBK ⟨![0], 1⟩) =
      ([([0, 0], [0, 0])], [([0, 0], [2, 0])]) := by
  have hinv6 : (2 : ZMod 6)⁻¹ = 1 :=
    congrArg Int.cast (show (Nat.xgcd 2 6).1 = 1 by decide +kernel)
  have hms1 : lweModSwitch (2 * 2) (⟨![0], 1⟩ : LWECiphertext 1 6) = ⟨![0], 1⟩ :=
    q6_lift _ 1 (by decide)
      ((lweModSwitchResidues_eq (q' := 4) (⟨![0], 1⟩ : LWECiphertext 1 6)).symm.trans (by decide))
  have hse : lweCtResidues (sampleExtract (blindRotate 1 q6CBK.bk ![0] 1
      (testPoly (constSignLUT 2 6 1)))) = ([0, 0], 1) := by
    rw [← sampleExtractResidues_eq, ← blindRotateResidues_eq, (q6_tv1 1).symm]
    decide
  let lwe0 := sampleExtract (blindRotate 1 q6CBK.bk ![0] 1
    (testPoly (constSignLUT 2 6 ((2 : ZMod 6)⁻¹ * (2 ^ (0 * 1) : ZMod 6)))))
  let row0 : LWECiphertext 2 6 := ⟨lwe0.mask, lwe0.body + (2 : ZMod 6)⁻¹ * (2 ^ (0 * 1) : ZMod 6)⟩
  have hrow : lweCtResidues row0 = ([0, 0], 2) := by
    dsimp only [row0, lwe0]
    rw [hinv6, Nat.zero_mul, pow_zero, mul_one]
    have hse_snd : (sampleExtract (blindRotate 1 q6CBK.bk ![0] 1
        (testPoly (constSignLUT 2 6 1)))).body.val = 1 := congrArg Prod.snd hse
    refine Prod.ext (congrArg Prod.fst hse : polyResidues _ = [0, 0]) ?_
    change ((sampleExtract (blindRotate 1 q6CBK.bk ![0] 1
      (testPoly (constSignLUT 2 6 1)))).body + (1 : ZMod 6)).val = 2
    rw [ZMod.val_add, hse_snd, show (1 : ZMod 6).val = 1 by decide]
  have hpf (ksk : PrivFuncKSKey 2 2 6 1) (out : List ℕ × List ℕ)
      (h : privFuncKeySwitchResidues 2 6 2 1 (privFuncKSKResidues ksk) ([0, 0], 2) = out) :
      (List.ofFn fun _ : Fin 1 => ctResidues (privFuncKeySwitch 2 ksk row0)) = [out] :=
    List.ext_getElem (by simp) fun j hj _ => by
      have := show j = 0 by simpa using hj
      subst this
      simp only [List.getElem_ofFn, List.getElem_singleton]
      rw [← privFuncKeySwitchResidues_eq 2 (fun _ _ _ => by decide), hrow]
      exact h
  unfold circuitBootstrap
  rw [hms1]
  exact Prod.ext (hpf q6CBK.pfksMask ([0, 0], [0, 0]) (by decide))
    (hpf q6CBK.pfksBody ([0, 0], [2, 0]) (by decide))

private theorem q6_hi_lo :
    polyResidues (testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 (· / 2)))).coeffs = [5, 5] ∧
      polyResidues (testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 (· / 2)))).coeffs = [0, 0] := by
  have hhi : (testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 (· / 2)))).coeffs = ![5, 5] :=
    funext fun i => by
      fin_cases i <;> simp only [coeffs_testPoly] <;> decide
  have hlo : (testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 (· / 2)))).coeffs = ![0, 0] :=
    funext fun i => by
      fin_cases i <;> simp only [coeffs_testPoly] <;> decide
  rw [hhi, hlo]
  exact ⟨by decide, by decide⟩

private theorem q6_pbs_body_eq (ct : LWECiphertext 1 6) (hct : lweCtResidues ct = ([0], 0)) :
    (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK (radixLUT 4 2 6 (· / 2)) ct).body = 1 := by
  have hms_eq : lweModSwitch (2 * 2) ct = ⟨![0], 0⟩ :=
    q6_lift _ 0 (by decide) (by
      rw [← lweModSwitchResidues_eq, hct]
      decide)
  have hsgn_eq : lweKeySwitch 1 q6KSK (sampleExtract (blindRotate 1 q6CBK.bk ![0] 0
      (testPoly (constSignLUT 2 6 ((6 / 4 : ℕ) : ZMod 6))))) = ⟨![0], 1⟩ :=
    q6_lift _ 1 (by decide) (by
      rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateResidues_eq,
        show polyResidues (testPoly (constSignLUT 2 6 ((6 / 4 : ℕ) : ZMod 6))).coeffs =
          List.replicate 2 1 from (q6_tv1 1).symm]
      decide)
  have hres : lweCtResidues (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK (radixLUT 4 2 6 (· / 2)) ct) =
      ([0], 1) := by
    unfold fullDomainPBS
    simp only [hms_eq, hsgn_eq]
    rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateAccResidues_eq,
      ← rgswCMuxResidues_eq, q6_cb_eq]
    change lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues q6KSK)
      (sampleExtractResidues 2 6 (blindRotateAccResidues 2 6 1 1 (bkResidues q6CBK.bk) [0] 0
        (rgswCMuxResidues 2 6 1 1 ([([0, 0], [0, 0])], [([0, 0], [2, 0])])
          (polyResidues 0,
            polyResidues (testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 (· / 2)))).coeffs)
          (polyResidues 0,
            polyResidues (testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 (· / 2)))).coeffs))))
      = ([0], 1)
    rw [q6_hi_lo.1, q6_hi_lo.2]
    decide
  exact ZMod.val_injective 6 (by
    rw [show (1 : ZMod 6).val = 1 by decide]
    exact congrArg Prod.snd hres)

private theorem q6_sub_body_eq :
    (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK (radixLUT 4 2 6 (· / 2))
      ((⟨![0], 0⟩ : LWECiphertext 1 6) + negateLimb 2 6 ⟨![0], 2⟩ + lweConst 4 6 1)).body = 1 := by
  have h := q6_pbs_body_eq
    (materializeLWECt ((⟨![0], 0⟩ : LWECiphertext 1 6) + negateLimb 2 6 ⟨![0], 2⟩ +
      lweConst 4 6 1))
    (Prod.ext
      (by
        rw [materializeLWECt_eq]
        simp [lweCtResidues, polyResidues, negateLimb, lweConst])
      (by decide))
  rwa [materializeLWECt_eq] at h

-- Separation counterexamples backing `0 < q` in `negateLimbResidues_eq` (`B = 0, q = 0`) and
-- `Odd q` in `tfheRadixAddResidues_eq` (`q = 6, B = 2, k = 1, d = 2, n = 1, b_pf = 2`).
private example :
    negateLimbResidues 0 0 ([], 1) ≠ lweCtResidues (negateLimb (n := 0) 0 0 ⟨Fin.elim0, 1⟩) ∧
      tfheRadixAddResidues 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues q6CBK)
          (lweKSKResidues q6KSK) [([0], 0)] [([0], 0)] ([0], 0) ≠
        (let res := tfheRadixAdd 2 1 1 2 1 1 q6CBK q6KSK ![⟨![0], 0⟩] ![⟨![0], 0⟩] ⟨![0], 0⟩
         (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg Prod.snd h
    simp [negateLimbResidues, lweSubResidues, lweConstResidues, negateLimb, lweConst,
      lweCtResidues] at this
  · have hnat : (tfheRadixAddResidues 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues q6CBK)
        (lweKSKResidues q6KSK) [([0], 0)] [([0], 0)] ([0], 0)).2.2 = 5 := by decide
    have halg := q6_pbs_body_eq
      (materializeLWECt ((⟨![0], 0⟩ : LWECiphertext 1 6) + ⟨![0], 0⟩ + ⟨![0], 0⟩))
      (Prod.ext (by simp [materializeLWECt_eq, lweCtResidues, polyResidues])
        (by simp [materializeLWECt_eq, lweCtResidues]))
    rw [materializeLWECt_eq] at halg
    have := congrArg (fun x => x.2.2) h
    rw [hnat] at this
    simp only [tfheRadixAdd, materializeLWECt_eq, lweCtResidues] at this
    change 5 = (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK (radixLUT 4 2 6 (· / 2))
      (⟨![0], 0⟩ + ⟨![0], 0⟩ + ⟨![0], 0⟩)).body.val at this
    rw [halg] at this
    exact absurd this (by decide)

-- Separation counterexample backing `Odd q` in `tfheRadixSubResidues_eq` (`B = 2 ≤ d = 2, q = 6`).
private example :
    tfheRadixSubResidues 1 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues q6CBK)
        (lweKSKResidues q6KSK) [([0], 0)] [([0], 2)] ≠
      (let res := tfheRadixSub 2 1 1 2 1 1 q6CBK q6KSK ![⟨![0], 0⟩] ![⟨![0], 2⟩]
       (List.ofFn fun i => lweCtResidues (res.1 i), lweCtResidues res.2)) := by
  intro h
  have hnat : (tfheRadixSubResidues 1 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues q6CBK)
      (lweKSKResidues q6KSK) [([0], 0)] [([0], 2)]).2.2 = 5 := by decide
  have := congrArg (fun x => x.2.2) h
  rw [hnat] at this
  simp only [tfheRadixSub, tfheRadixAdd, materializeLWECt_eq, lweCtResidues, Fin.snoc_zero] at this
  change 5 = (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK (radixLUT 4 2 6 (· / 2))
    (⟨![0], 0⟩ + negateLimb 2 6 ⟨![0], 2⟩ + lweConst 4 6 1)).body.val at this
  rw [q6_sub_body_eq] at this
  exact absurd this (by decide)

-- Separation counterexample backing `Odd q` in `tfheRadixLtResidues_eq` (`B = 2 ≤ d = 2, q = 6`).
private example :
    tfheRadixLtResidues 1 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues q6CBK)
        (lweKSKResidues q6KSK) [([0], 0)] [([0], 2)] ≠
      lweCtResidues (tfheRadixLt 2 1 1 2 1 1 q6CBK q6KSK ![⟨![0], 0⟩] ![⟨![0], 2⟩]) := by
  intro h
  have hnat : (tfheRadixLtResidues 1 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues q6CBK)
      (lweKSKResidues q6KSK) [([0], 0)] [([0], 2)]).2 = 2 := by decide
  have := congrArg Prod.snd h
  rw [hnat] at this
  simp only [tfheRadixLt, tfheRadixSub, tfheRadixAdd, materializeLWECt_eq, lweConst,
    lweCtResidues, Fin.snoc_zero] at this
  change 2 = ((1 : ZMod 6) - (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK
    (radixLUT 4 2 6 (· / 2)) (⟨![0], 0⟩ + negateLimb 2 6 ⟨![0], 2⟩ + ⟨0, 1⟩)).body).val at this
  have hsub := q6_sub_body_eq
  change (fullDomainPBS 1 1 2 1 1 q6CBK q6KSK (radixLUT 4 2 6 (· / 2))
    (⟨![0], 0⟩ + negateLimb 2 6 ⟨![0], 2⟩ + ⟨0, 1⟩)).body = 1 at hsub
  rw [hsub] at this
  exact absurd this (by decide)

end Cslib.Crypto.RLWE.TFHE
