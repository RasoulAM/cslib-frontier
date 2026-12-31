/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.NativeParams
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedRadix
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Two's-Complement Signed Radix-`B` TFHE

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the two's-complement
signed radix-`B` TFHE ops in `CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedRadix.lean`,
plus six evaluation-to-phase pipelines composing with `lwePhaseResidues`:

1. **Core signed-radix operations** (`tfheSignedSignBitResidues`, `tfheSignedNegResidues`,
   `tfheSignedAddResidues`, `tfheSignedSubResidues`, `tfheSignedLtResidues`,
   `tfheSignedExtendResidues`): reuse `TFHECircuitBootParams`, `fullDomainPBSResidues`,
   `radixLUTResidues`, `lweConstResidues`, `lweAddResidues`, `tfheRadixAddResidues`,
   `tfheRadixSubResidues`, and `tfheRadixLtResidues`; `n := cbk.1.length` and `k := A.length`.
2. **Phase pipelines** (`tfheSignedSignBitPhaseResidues`, `tfheSignedNegPhaseResidues`,
   `tfheSignedAddPhaseResidues`, `tfheSignedSubPhaseResidues`, `tfheSignedLtPhaseResidues`,
   `tfheSignedExtendPhaseResidues`): compose each core operation directly with `lwePhaseResidues`.
3. **Uniform polynomial-time witnesses**: all 12 `computableInPolyTime_*` theorems are unconditional
   (binary `encNat` for `q`, `B`, `b_*`, `ellBr`, `ellKs`, `ellPf`, keys, `s`, ciphertexts;
   unary `encUnary` only for `d`, `TFHECircuitBootParams.ellOut`, and target width `k'`).

## Scope

* Semantic agreement theorems guard `Odd q` only when the operation invokes a non-collapsing
  `fullDomainPBS`:
  - `tfheSignedLtResidues_eq`, `tfheSignedLtPhaseResidues_eq`:
    `k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q →
    Odd q` (backed by a concrete `B = 1`, `d = 1`, `q = 6` separation).
  - `tfheSignedSignBitResidues_eq`, `tfheSignedSignBitPhaseResidues_eq`,
    `tfheSignedNegResidues_eq`, `tfheSignedNegPhaseResidues_eq`, `tfheSignedAddResidues_eq`,
    `tfheSignedAddPhaseResidues_eq`, `tfheSignedSubResidues_eq`, `tfheSignedSubPhaseResidues_eq`:
    same guard with `2 ≤ B` (at `B = 1`, `SignBit` uses constant LUT `1`, whose negacyclic halves
    coincide for even `q > 0` so `rgswCMux` cancels; `Neg`, `Add`, and `Sub` discard the carry and
    output only `· % 1 = 0` limbs (plus, for `Add`/`Sub`, the overflow LUT `u = 2`, which is zero
    on `u < 2 * 1 = 2`)).
  - `tfheSignedExtendResidues_eq`: assumes `hk : k ≤ k'` and guards `Odd q` on `k ≠ 0 → k < k' →
    p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q`
    (at `B = 1`, `B - 1 = 0`).
  - `tfheSignedExtendPhaseResidues_eq`: additionally assumes `k ≠ 0 → n ≠ 0 → 0 < q`, since low
    limbs `i < k` pass through verbatim (at `n = 0`, masks are empty so
    `lwePhaseResidues_eq_of_mask_eq_zero` applies even at `q = 0`).
* All definitions are computable and use `A.reverse` to inspect or update the MSB limb in linear
  time. Deterministic noise bounds live in
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedRadix.lean`; signed multiplication,
  probabilistic noise bounds, and computational security reductions are out of scope.
* Registered under `tfhe-signed-radix-native` in the result registry entry `TFHESignedRadixNative`.

## Main definitions

* Core: `Cslib.Crypto.RLWE.TFHE.tfheSignedSignBitResidues`, `tfheSignedNegResidues`,
  `tfheSignedAddResidues`, `tfheSignedSubResidues`, `tfheSignedLtResidues`,
  `tfheSignedExtendResidues`.
* Phase: `Cslib.Crypto.RLWE.TFHE.tfheSignedSignBitPhaseResidues`, `tfheSignedNegPhaseResidues`,
  `tfheSignedAddPhaseResidues`, `tfheSignedSubPhaseResidues`, `tfheSignedLtPhaseResidues`,
  `tfheSignedExtendPhaseResidues`.

## Main results

* Semantic equivalences: `Cslib.Crypto.RLWE.TFHE.tfheSignedSignBitResidues_eq`,
  `tfheSignedNegResidues_eq`, `tfheSignedAddResidues_eq`, `tfheSignedSubResidues_eq`,
  `tfheSignedLtResidues_eq`, `tfheSignedExtendResidues_eq`, and their six `*PhaseResidues_eq`
  counterparts.
* Polynomial-time witnesses:
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheSignedSignBitResidues`,
  `computableInPolyTime_tfheSignedNegResidues`, `computableInPolyTime_tfheSignedAddResidues`,
  `computableInPolyTime_tfheSignedSubResidues`, `computableInPolyTime_tfheSignedLtResidues`,
  `computableInPolyTime_tfheSignedExtendResidues`,
  `computableInPolyTime_tfheSignedSignBitPhaseResidues`,
  `computableInPolyTime_tfheSignedNegPhaseResidues`,
  `computableInPolyTime_tfheSignedAddPhaseResidues`,
  `computableInPolyTime_tfheSignedSubPhaseResidues`,
  `computableInPolyTime_tfheSignedLtPhaseResidues`,
  `computableInPolyTime_tfheSignedExtendPhaseResidues`.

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

/-! ### 1. Native Two's-Complement Signed-Radix Operations and Phase Pipelines -/

/-- Native residue realization of `TFHE.tfheSignedSignBit`, deriving the LWE mask dimension from
`cbk.1.length` and reading the MSB limb via `A.reverse`. -/
@[expose] def tfheSignedSignBitResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A : List (List ℕ × ℕ)) : List ℕ × ℕ := match A.reverse with
  | [] => lweConstResidues cbk.1.length (2 * B) q 0
  | last :: _ => fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
      cbk ksk (radixLUTResidues (2 * B) d q fun u => if B / 2 ≤ u then 1 else 0) last

/-- Native residue realization of `TFHE.tfheSignedNeg`, delegating to `tfheRadixSubResidues` from
an all-zero limb list of length `A.length` and deriving `n` from `cbk.1.length`. -/
@[expose] def tfheSignedNegResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let zeros := List.replicate A.length (lweConstResidues cbk.1.length (2 * B) q 0)
  (tfheRadixSubResidues cbk.1.length d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
    p.ellOut cbk ksk zeros A).1

/-- Native residue realization of `TFHE.tfheSignedAdd`, returning `(out, ovf)` and deriving `n`
from `cbk.1.length`. -/
@[expose] def tfheSignedAddResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A B_ct : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) × (List ℕ × ℕ) := match A with
  | [] => ([], lweConstResidues cbk.1.length (2 * B) q 0)
  | _ :: _ =>
    let out := (tfheRadixAddResidues d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk A B_ct (lweConstResidues cbk.1.length (2 * B) q 0)).1
    let sa := tfheSignedSignBitResidues d q B p cbk ksk A
    let sb := tfheSignedSignBitResidues d q B p cbk ksk B_ct
    let so := tfheSignedSignBitResidues d q B p cbk ksk out
    let sameSign := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if u = 0 ∨ u = 2 then 1 else 0)
      (lweAddResidues q sa sb)
    let diffOut := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if u = 1 then 1 else 0)
      (lweAddResidues q sa so)
    let ovf := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if u = 2 then 1 else 0)
      (lweAddResidues q sameSign diffOut)
    (out, ovf)

/-- Native residue realization of `TFHE.tfheSignedSub`, returning `(out, ovf)` and deriving `n`
from `cbk.1.length`. -/
@[expose] def tfheSignedSubResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A B_ct : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) × (List ℕ × ℕ) :=
  match A with
  | [] => ([], lweConstResidues cbk.1.length (2 * B) q 0)
  | _ :: _ =>
    let out := (tfheRadixSubResidues cbk.1.length d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs
      p.ellPf p.ellOut cbk ksk A B_ct).1
    let sa := tfheSignedSignBitResidues d q B p cbk ksk A
    let sb := tfheSignedSignBitResidues d q B p cbk ksk B_ct
    let so := tfheSignedSignBitResidues d q B p cbk ksk out
    let diffSign := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if u = 1 then 1 else 0)
      (lweAddResidues q sa sb)
    let diffOut := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if u = 1 then 1 else 0)
      (lweAddResidues q sa so)
    let ovf := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if u = 2 then 1 else 0)
      (lweAddResidues q diffSign diffOut)
    (out, ovf)

/-- Native residue realization of `TFHE.tfheSignedLt`, flipping each MSB limb by `B / 2 (mod B)`
via `List.reverse` and delegating to `tfheRadixLtResidues`. -/
@[expose] def tfheSignedLtResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A B_ct : List (List ℕ × ℕ)) : List ℕ × ℕ := match A with
  | [] => lweConstResidues cbk.1.length (2 * B) q 0
  | _ :: _ => let fFlip := radixLUTResidues (2 * B) d q fun u => (u + B / 2) % B
    let flip (X : List (List ℕ × ℕ)) : List (List ℕ × ℕ) := match X.reverse with
      | [] => []
      | last :: revInit =>
        (fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
          cbk ksk fFlip last :: revInit).reverse
    tfheRadixLtResidues cbk.1.length d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut cbk ksk (flip A) (flip B_ct)

/-- Native residue realization of `TFHE.tfheSignedExtend` to target width `k'`, deriving `n` from
`cbk.1.length` and computing at most one fill limb from the MSB. -/
@[expose] def tfheSignedExtendResidues (d q B : ℕ) (p : TFHECircuitBootParams) (k' : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (A : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  match A.reverse with
  | [] => List.replicate k' (lweConstResidues cbk.1.length (2 * B) q 0)
  | last :: _ => if A.length < k' then
      let fill := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
        p.ellOut cbk ksk (radixLUTResidues (2 * B) d q fun u => if B / 2 ≤ u then B - 1 else 0) last
      A ++ List.replicate (k' - A.length) fill else A

/-- End-to-end native signed sign-bit extraction followed by `lwePhaseResidues`. -/
@[expose] def tfheSignedSignBitPhaseResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ) (A : List (List ℕ × ℕ)) : ℕ :=
  lwePhaseResidues q s (tfheSignedSignBitResidues d q B p cbk ksk A)

/-- End-to-end native signed negation followed by limbwise `lwePhaseResidues`. -/
@[expose] def tfheSignedNegPhaseResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ) (A : List (List ℕ × ℕ)) : List ℕ :=
  (tfheSignedNegResidues d q B p cbk ksk A).map (lwePhaseResidues q s)

/-- End-to-end native signed addition followed by `lwePhaseResidues` on limbs and overflow. -/
@[expose] def tfheSignedAddPhaseResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ) (A B_ct : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  let r := tfheSignedAddResidues d q B p cbk ksk A B_ct
  (r.1.map (lwePhaseResidues q s), lwePhaseResidues q s r.2)

/-- End-to-end native signed subtraction followed by `lwePhaseResidues` on limbs and overflow. -/
@[expose] def tfheSignedSubPhaseResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ) (A B_ct : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  let r := tfheSignedSubResidues d q B p cbk ksk A B_ct
  (r.1.map (lwePhaseResidues q s), lwePhaseResidues q s r.2)

/-- End-to-end native signed `<` comparison followed by `lwePhaseResidues`. -/
@[expose] def tfheSignedLtPhaseResidues (d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ) (A B_ct : List (List ℕ × ℕ)) : ℕ :=
  lwePhaseResidues q s (tfheSignedLtResidues d q B p cbk ksk A B_ct)

/-- End-to-end native signed extension followed by limbwise `lwePhaseResidues`. -/
@[expose] def tfheSignedExtendPhaseResidues (d q B : ℕ) (p : TFHECircuitBootParams) (k' : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ) (A : List (List ℕ × ℕ)) : List ℕ :=
  (tfheSignedExtendResidues d q B p k' cbk ksk A).map (lwePhaseResidues q s)

/-! ### 2. Exact Semantic Equivalences -/

private theorem cbk_len_eq {n d q ℓ_br ℓ_pf : ℕ} (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) :
    (circuitBootKeyResidues cbk).1.length = n := by simp [circuitBootKeyResidues, bkResidues]

private theorem ofFn_reverse_succ {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    (List.ofFn f).reverse = f (Fin.last m) :: (List.ofFn (Fin.init f)).reverse := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  rfl

private theorem ofFn_lweCt_len {n q k : ℕ} (X : Fin k → LWECiphertext n q) :
    ∀ x ∈ List.ofFn (fun i => lweCtResidues (X i)), x.1.length = n := fun _ hx => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  simp [lweCtResidues, polyResidues]

private theorem map_negate_len {B n q : ℕ} {l : List (List ℕ × ℕ)} (hl : ∀ x ∈ l, x.1.length = n) :
    ∀ x ∈ l.map (negateLimbResidues B q), x.1.length = n := fun _ hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp [negateLimbResidues, lweSubResidues, subResidues, lweConstResidues, hl y hy]

private theorem radixLUT_eq_zero_of {B d q : ℕ} {g : ℕ → ℕ}
    (h : B = 0 ∨ q < 2 * B ∨ (d < B ∧ g 0 = 0) ∨ ∀ v < 2 * B, g v = 0) :
    radixLUTResidues (2 * B) d q g = List.replicate (2 * d) 0 ∧
      radixLUT (2 * B) d q g = fun _ => 0 := by
  by_cases hB : B = 0
  · subst hB
    exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by simp [radixLUTResidues],
      funext fun _ => by simp [radixLUT]⟩
  · have hz : ∀ v, g (v / (2 * d / (2 * B)) % (2 * B)) * (q / (2 * B)) = 0 := fun v => by
      rcases h with rfl | hq | ⟨hd, hg0⟩ | hg
      · exact absurd rfl hB
      · simp [Nat.div_eq_of_lt hq]
      · simp [Nat.div_eq_of_lt (by omega : 2 * d < 2 * B), hg0]
      · simp [hg _ (Nat.mod_lt _ (by omega))]
    exact ⟨List.ext_getElem (by simp [radixLUTResidues]) fun i _ _ => by
        simp [radixLUTResidues, hz],
      funext fun i => by
        dsimp only [radixLUT]
        rw [hz, Nat.cast_zero]⟩

private theorem fdpbs_eq_of_lut_zero {n d q B : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (cbk : CircuitBootKey n d q p.ellBr p.ellPf)
    (ksk : LWEKeySwitchKey d n q p.ellKs) (g : ℕ → ℕ)
    (hz : radixLUTResidues (2 * B) d q g = List.replicate (2 * d) 0 ∧
      radixLUT (2 * B) d q g = fun _ => 0)
    (ctR : List ℕ × ℕ) (hctR : ctR.1.length = n) (ct : LWECiphertext n q) :
    fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (radixLUTResidues (2 * B) d q g) ctR =
      (List.replicate n 0, 0) ∧
    lweCtResidues (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
        (radixLUT (2 * B) d q g) ct) = (List.replicate n 0, 0) := by
  refine ⟨?_, ?_⟩
  · rw [hz.1, fullDomainPBSResidues_zero_lut, hctR]
  · rw [hz.2, fullDomainPBS_zero_lut]
    simp [lweCtResidues, polyResidues_zero]

private theorem fdpbs_eq_of_active {n d q B : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (hq : 0 < q)
    (hodd : p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (g : ℕ → ℕ) (ct : LWECiphertext n q) :
    fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (radixLUTResidues (2 * B) d q g) (lweCtResidues ct) =
      lweCtResidues (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
        (radixLUT (2 * B) d q g) ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [radixLUTResidues_eq]
  exact fullDomainPBSResidues_eq p.bBr p.bKs p.bPf p.bOut p.ellOut hodd cbk ksk _ ct

private theorem fdpbs_eq_of_b1_even {n d q : ℕ} [NeZero d] (p : TFHECircuitBootParams)
    (hq : 2 ≤ q) (heven : ¬ Odd q) (cbk : CircuitBootKey n d q p.ellBr p.ellPf)
    (ksk : LWEKeySwitchKey d n q p.ellKs) (ct : LWECiphertext n q) :
    fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (radixLUTResidues 2 d q fun u => if 1 / 2 ≤ u then 1 else 0) (lweCtResidues ct) =
      lweCtResidues (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
        (radixLUT 2 d q fun u => if 1 / 2 ≤ u then 1 else 0) ct) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp heven
  have hm : (m + m) / 2 = m ∧ m < m + m ∧ -(m : ZMod (m + m)) = m :=
    ⟨by omega, by omega, by rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_self]⟩
  have hfR : radixLUTResidues 2 d (m + m) (fun u => if 1 / 2 ≤ u then 1 else 0) =
      List.replicate (2 * d) m := List.ext_getElem (by simp [radixLUTResidues]) fun _ _ _ => by
    simp [radixLUTResidues, hm.1, Nat.mod_eq_of_lt hm.2.1]
  have hfA : radixLUT 2 d (m + m) (fun u => if 1 / 2 ≤ u then 1 else 0) =
      fun _ => (m : ZMod (m + m)) := funext fun _ => by simp [radixLUT, hm.1]
  have hhalf (f : ℕ → ℕ) (h : ∀ j < d, f j = m) : (List.range d).map f = List.replicate d m := by
    simpa [List.ext_getElem_iff] using h
  have hloR := hhalf (fun j => (List.replicate (2 * d) m).getD j 0 % (m + m)) fun j hj => by
    simp [List.getD_eq_getElem?_getD, show j < 2 * d by omega, Nat.mod_eq_of_lt hm.2.1]
  have hhiR := hhalf (fun j =>
    (m + m - (List.replicate (2 * d) m).getD (j + d) 0 % (m + m)) % (m + m)) fun j hj => by
    simp [List.getD_eq_getElem?_getD, show j + d < 2 * d by omega, Nat.mod_eq_of_lt hm.2.1]
  have hloA : ctResidues ⟨0, testPoly (fun _ => (m : ZMod (m + m)))⟩ =
      (List.replicate d 0, List.replicate d m) := Prod.ext polyResidues_zero (by
    simp [ctResidues, polyResidues, coeffs_testPoly, ZMod.val_natCast_of_lt hm.2.1])
  have hcmuxR (cR) : rgswCMuxResidues d (m + m) p.bOut p.ellOut cR (List.replicate d 0,
      List.replicate d m) (List.replicate d 0, List.replicate d m) =
      (List.replicate d 0, List.replicate d m) := by
    have hz : ∀ x ∈ List.replicate d 0, x = 0 := fun _ => List.eq_of_mem_replicate
    simp [rgswCMuxResidues, ctSubResidues, subResidues, rgswExternalProductResidues,
      polyDecompResidues_eq_replicate_zero _ _ _ _ _ (Or.inr (Or.inr hz)),
      negacyclicInnerResidues_zero_left d (m + m) _ _ (fun _ hp =>
        List.eq_of_mem_replicate hp ▸ hz), ctAddResidues, addResidues, Nat.mod_eq_of_lt hm.2.1]
  unfold fullDomainPBSResidues fullDomainPBS
  rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateAccResidues_eq,
    ← rgswCMuxResidues_eq]
  simp only [hfR, hfA, hloR, hhiR, ← hloA, lweModSwitchResidues_eq,
    show negacyclicLo d (m + m) (fun _ => (m : ZMod (m + m))) = fun _ => (m : ZMod (m + m)) from
      funext fun _ => by simp [negacyclicLo, hm.2.2],
    show negacyclicHi d (m + m) (fun _ => (m : ZMod (m + m))) = fun _ => (m : ZMod (m + m)) from
      funext fun _ => by simp [negacyclicHi, hm.2.2]]
  rw [hloA, hcmuxR, hcmuxR, show (lweCtResidues ct).1.length = n by
    simp [lweCtResidues, polyResidues]]
  rfl

private abbrev CBKRes := List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
  (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
  (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))

private theorem fdpbs_len (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : CBKRes) (ksk : List (List (List ℕ × ℕ))) (f : List ℕ) (ct : List ℕ × ℕ) :
    (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk f ct).1.length =
      ct.1.length := by simp [fullDomainPBSResidues, lweKeySwitchResidues]

private theorem lweAdd_len (q : ℕ) (a b : List ℕ × ℕ) :
    (lweAddResidues q a b).1.length = min a.1.length b.1.length := by
  simp [lweAddResidues, addResidues]

private abbrev signedRadixStep (d q B : ℕ) (p : TFHECircuitBootParams) (cbk : CBKRes)
    (ksk : List (List (List ℕ × ℕ))) (st : List (List ℕ × ℕ) × (List ℕ × ℕ))
    (ab : (List ℕ × ℕ) × (List ℕ × ℕ)) : List (List ℕ × ℕ) × (List ℕ × ℕ) :=
  let s := lweAddResidues q (lweAddResidues q ab.1 ab.2) st.2
  let f g := fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
    cbk ksk (radixLUTResidues (2 * B) d q g) s
  (f (· % B) :: st.1, f (· / B))

private theorem radixAddFold_fst_zero {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (AR BR : List (List ℕ × ℕ)) (hAR : AR.length = k) (hBR : BR.length = k)
    (hAlen : ∀ x ∈ AR, x.1.length = n) (hBlen : ∀ x ∈ BR, x.1.length = n)
    (cinR : List ℕ × ℕ) (hcin : cinR.1.length = n)
    (A B_ct : Fin k → LWECiphertext n q) (cin : LWECiphertext n q) :
    (tfheRadixAddResidues d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) AR BR cinR).1 =
      List.replicate k (List.replicate n 0, 0) ∧
    ∀ i : Fin k, (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct cin).1 i =
      ⟨0, 0⟩ := by
  have hz := radixLUT_eq_zero_of (B := B) (d := d) (q := q) (g := (· % B)) (by
    rcases hdiv with hB | hd | hq
    · exact if h0 : B = 0 then Or.inl h0 else Or.inr (Or.inr (Or.inr fun _ _ => by
        rw [show B = 1 by omega, Nat.mod_one]))
    · exact Or.inr (Or.inr (Or.inl ⟨hd, Nat.zero_mod B⟩))
    · exact Or.inr (Or.inl hq))
  have hfold : ∀ (pairs : List ((List ℕ × ℕ) × (List ℕ × ℕ))) acc (c : List ℕ × ℕ),
      (∀ ab ∈ pairs, ab.1.1.length = n ∧ ab.2.1.length = n) → c.1.length = n →
      (pairs.foldl (signedRadixStep d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk))
        (acc, c)).1 = List.replicate pairs.length (List.replicate n 0, 0) ++ acc := fun pairs => by
    induction pairs with
    | nil => simp
    | cons ab rest ih =>
      intro acc c hp hc
      have hs : (lweAddResidues q (lweAddResidues q ab.1 ab.2) c).1.length = n := by
        simp [lweAdd_len, (hp ab (by simp)).1, (hp ab (by simp)).2, hc]
      rw [List.foldl_cons]
      dsimp only [signedRadixStep]
      rw [(fdpbs_eq_of_lut_zero p cbk ksk (· % B) hz _ hs cin).1,
        ih _ _ (fun x hx => hp x (by simp [hx])) (by rw [fdpbs_len, hs]),
        List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
  have halg : ∀ m (a b : Fin m → LWECiphertext n q) c (i : Fin m),
      (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk a b c).1 i = ⟨0, 0⟩ := fun m => by
    induction m with
    | zero => exact fun _ _ _ i => i.elim0
    | succ m ih =>
      intro a b c i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [tfheRadixAdd, hz.2, fullDomainPBS_zero_lut, materializeLWECt_eq]
      · simpa [tfheRadixAdd, Fin.snoc_castSucc] using ih (Fin.init a) (Fin.init b) c j
  refine ⟨?_, halg k A B_ct cin⟩
  simp only [tfheRadixAddResidues]
  rw [hfold (AR.zip BR) [] cinR (fun ab h =>
      ⟨hAlen _ (List.of_mem_zip h).1, hBlen _ (List.of_mem_zip h).2⟩) hcin,
    List.length_zip, hAR, hBR, Nat.min_self, List.append_nil, List.reverse_replicate]

private theorem signBit_len {n d q B : ℕ} (p : TFHECircuitBootParams)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A : List (List ℕ × ℕ)) (hA : ∀ x ∈ A, x.1.length = n) :
    (tfheSignedSignBitResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk) A).1.length
      = n := by
  have hcbk : _ := cbk_len_eq cbk
  unfold tfheSignedSignBitResidues
  cases hr : A.reverse with
  | nil => simp [lweConstResidues, hcbk]
  | cons last rest =>
    rw [fdpbs_len]
    exact hA last (List.mem_reverse.mp (by simp [hr]))

private abbrev fdpbsR (d q B : ℕ) (p : TFHECircuitBootParams) (cbk : CBKRes)
    (ksk : List (List (List ℕ × ℕ))) (g : ℕ → ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk
    (radixLUTResidues (2 * B) d q g) ct

private theorem signedOvf_zero_of {n d q B : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (g1 : ℕ → ℕ) (saR sbR soR : List ℕ × ℕ)
    (hsa : saR.1.length = n) (hsb : sbR.1.length = n) (hso : soR.1.length = n)
    (sa sb so : LWECiphertext n q) :
    fdpbsR d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (fun u => if u = 2 then 1 else 0)
        (lweAddResidues q
          (fdpbsR d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk) g1
            (lweAddResidues q saR sbR))
          (fdpbsR d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
            (fun u => if u = 1 then 1 else 0) (lweAddResidues q saR soR))) =
      (List.replicate n 0, 0) ∧
    lweCtResidues (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
        (radixLUT (2 * B) d q fun u => if u = 2 then 1 else 0)
        (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
            (radixLUT (2 * B) d q g1) (sa + sb) +
          fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
            (radixLUT (2 * B) d q fun u => if u = 1 then 1 else 0) (sa + so))) =
      (List.replicate n 0, 0) := fdpbs_eq_of_lut_zero p cbk ksk (fun u => if u = 2 then 1 else 0)
    (radixLUT_eq_zero_of (by
      rcases hdiv with hB | hd | hq
      · exact Or.inr (Or.inr (Or.inr fun v _ => by simp [show v ≠ 2 by omega]))
      · exact Or.inr (Or.inr (Or.inl ⟨hd, by decide⟩))
      · exact Or.inr (Or.inl hq))) _ (by simp only [fdpbsR, lweAdd_len, fdpbs_len, hsa, hsb, hso,
        Nat.min_self]) _

private theorem radixSub_snd_zero {n d q B m : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (hdiv : B = 0 ∨ d < B ∨ q < 2 * B)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (AR BR : List (List ℕ × ℕ)) (hAR : AR.length = m + 1) (hBR : BR.length = m + 1)
    (hAlen : ∀ x ∈ AR, x.1.length = n) (hBlen : ∀ x ∈ BR, x.1.length = n) :
    radixLUT (2 * B) d q (· / B) = 0 ∧
    (tfheRadixSubResidues n d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
      (circuitBootKeyResidues cbk) (lweKSKResidues ksk) AR BR).2 = (List.replicate n 0, 0) := by
  have hz := radixLUT_eq_zero_of (B := B) (d := d) (q := q) (g := (· / B)) <|
    hdiv.elim Or.inl fun h =>
      h.elim (fun hd => Or.inr (Or.inr (Or.inl ⟨hd, Nat.zero_div B⟩))) (Or.inr ∘ Or.inl)
  have hlast : ∀ ps acc (c : List ℕ × ℕ), ps ≠ [] →
      (∀ ab ∈ ps, ab.1.1.length = n ∧ ab.2.1.length = n) → c.1.length = n →
      (ps.foldl (signedRadixStep d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk))
        (acc, c)).2 = (List.replicate n 0, 0) := fun ps => by
    induction ps with
    | nil => exact fun _ _ h => absurd rfl h
    | cons ab rest ih =>
      intro acc c _ hp hc
      rw [List.foldl_cons]
      dsimp only [signedRadixStep]
      rw [(fdpbs_eq_of_lut_zero p cbk ksk (· / B) hz _
        (by simp [lweAdd_len, (hp ab (by simp)).1, (hp ab (by simp)).2, hc])
        (lweConst (2 * B) q 0)).1]
      cases rest with
      | nil => rfl
      | cons r rs => exact ih _ _ (by simp) (fun x hx => hp x (by simp [hx])) (by simp)
  exact ⟨hz.2, hlast _ [] _
    (fun h => Nat.succ_ne_zero m (by simpa [hAR, hBR] using congrArg List.length h))
    (fun ab h => ⟨hAlen _ (List.of_mem_zip h).1, map_negate_len hBlen _ (List.of_mem_zip h).2⟩)
    (by simp [lweConstResidues])⟩

private theorem flipMsb_len {n d q B m : ℕ} (p : TFHECircuitBootParams)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (X : Fin (m + 1) → LWECiphertext n q) :
    let f := match (List.ofFn fun i => lweCtResidues (X i)).reverse with
      | [] => []
      | last :: revInit =>
        (fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (radixLUTResidues (2 * B) d q fun u => (u + B / 2) % B) last :: revInit).reverse
    f.length = m + 1 ∧ ∀ x ∈ f, x.1.length = n := by
  rw [ofFn_reverse_succ]
  simp only [List.reverse_cons, List.reverse_reverse, List.length_append, List.length_ofFn,
    List.length_singleton, true_and]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ofFn_lweCt_len (Fin.init X) x h
  · simp [List.mem_singleton.mp h, fdpbs_len, lweCtResidues, polyResidues]

/-- Exact semantic agreement for `tfheSignedSignBitResidues` against `TFHE.tfheSignedSignBit`
under `k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q →
Odd q`. At `B = 1` the LUT is constant `1` (whose negacyclic halves match for even `q > 0`). -/
theorem tfheSignedSignBitResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A : Fin k → LWECiphertext n q) :
    tfheSignedSignBitResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) =
      lweCtResidues (tfheSignedSignBit B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A) := by
  cases k with
  | zero => simp [tfheSignedSignBitResidues, tfheSignedSignBit, cbk_len_eq, lweConstResidues_eq]
  | succ m =>
    simp only [tfheSignedSignBitResidues, ofFn_reverse_succ, tfheSignedSignBit, materializeLWECt_eq]
    by_cases hdiv : B = 0 ∨ d < B ∨ q < 2 * B
    · obtain ⟨h1, h2⟩ := fdpbs_eq_of_lut_zero p cbk ksk _
        (radixLUT_eq_zero_of (B := B) (d := d) (q := q)
          (g := fun u => if B / 2 ≤ u then 1 else 0) <|
          hdiv.elim Or.inl fun h => h.elim (fun hd => Or.inr (Or.inr (Or.inl ⟨hd,
            ite_eq_right (Nat.not_le_of_gt (Nat.div_pos (Nat.lt_of_le_of_lt (NeZero.pos d) hd)
              (by decide)))⟩))) (Or.inr ∘ Or.inl)) (lweCtResidues (A (Fin.last m)))
        (by simp [lweCtResidues, polyResidues]) (A (Fin.last m))
      exact h1.trans h2.symm
    · push Not at hdiv
      by_cases hB2 : 2 ≤ B
      · exact fdpbs_eq_of_active p (by omega)
          (fun h1 h2 h3 h4 => hq_odd (Nat.succ_ne_zero m) h1 h2 h3 h4 hB2 hdiv.2.1 hdiv.2.2)
          cbk ksk _ _
      · obtain rfl : B = 1 := by omega
        by_cases ho : Odd q
        · exact fdpbs_eq_of_active p (by omega) (fun _ _ _ _ => ho) cbk ksk _ _
        · exact fdpbs_eq_of_b1_even p (by omega) ho cbk ksk _

/-- Exact semantic agreement for `tfheSignedNegResidues` against `TFHE.tfheSignedNeg` under
`k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q →
Odd q`. -/
theorem tfheSignedNegResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A : Fin k → LWECiphertext n q) :
    tfheSignedNegResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i => lweCtResidues
        ((tfheSignedNeg B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A).get i) := by
  simp only [tfheSignedNegResidues, tfheSignedNeg, tfheRadixSubResidues, List.length_ofFn,
    cbk_len_eq, Vector.get_ofFn]
  by_cases hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B
  · obtain ⟨h1, h2⟩ := radixAddFold_fst_zero p hdiv cbk ksk
      (List.replicate k (lweConstResidues n (2 * B) q 0))
      ((List.ofFn fun i => lweCtResidues (A i)).map (negateLimbResidues B q))
      (List.length_replicate ..) (by simp)
      (fun x hx => by simp [List.eq_of_mem_replicate hx, lweConstResidues])
      (map_negate_len (ofFn_lweCt_len A))
      (lweConstResidues n (2 * B) q 1) (by simp [lweConstResidues])
      (fun _ => lweConst (2 * B) q 0) (fun i => negateLimb B q (A i)) (lweConst (2 * B) q 1)
    rw [h1]
    exact List.ext_getElem (by simp) fun i hi _ => by
      simp [tfheRadixSub, h2 ⟨i, by simpa using hi⟩, lweCtResidues, polyResidues_zero,
        ZMod.val_zero]
  · push Not at hdiv
    rw [show List.replicate k (lweConstResidues n (2 * B) q 0) =
      List.ofFn fun _ : Fin k => lweCtResidues (lweConst (n := n) (2 * B) q 0) by
        simp [lweConstResidues_eq, List.ofFn_const]]
    simpa only [Vector.get_ofFn, tfheRadixSubResidues] using congrArg Prod.fst
      (tfheRadixSubResidues_eq B p.bBr p.bKs p.bPf p.bOut p.ellOut
        (fun hk h1 h2 h3 h4 _ hd hq => hq_odd hk h1 h2 h3 h4 (by omega) hd hq)
        cbk ksk (fun _ => lweConst (2 * B) q 0) A)

private abbrev signedOvfR (d q B : ℕ) (p : TFHECircuitBootParams) (cbk : CBKRes)
    (ksk : List (List (List ℕ × ℕ))) (g1 : ℕ → ℕ) (A B_ct out : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  let sa := tfheSignedSignBitResidues d q B p cbk ksk A
  fdpbsR d q B p cbk ksk (fun u => if u = 2 then 1 else 0) (lweAddResidues q
    (fdpbsR d q B p cbk ksk g1
      (lweAddResidues q sa (tfheSignedSignBitResidues d q B p cbk ksk B_ct)))
    (fdpbsR d q B p cbk ksk (fun u => if u = 1 then 1 else 0)
      (lweAddResidues q sa (tfheSignedSignBitResidues d q B p cbk ksk out))))

private abbrev signedOvfC {n d q k : ℕ} [NeZero d] (B : ℕ) (p : TFHECircuitBootParams)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (g1 : ℕ → ℕ) (A B_ct out : Fin k → LWECiphertext n q) : LWECiphertext n q :=
  let sa := tfheSignedSignBit B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A
  fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
    (radixLUT (2 * B) d q fun u => if u = 2 then 1 else 0)
    (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk (radixLUT (2 * B) d q g1)
        (sa + tfheSignedSignBit B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk B_ct) +
      fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
        (radixLUT (2 * B) d q fun u => if u = 1 then 1 else 0)
        (sa + tfheSignedSignBit B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk out))

private abbrev signedPairR (n d q B : ℕ) (p : TFHECircuitBootParams) (cbk : CBKRes)
    (ksk : List (List (List ℕ × ℕ))) (g1 : ℕ → ℕ) (A B_ct B'R : List (List ℕ × ℕ))
    (cR : List ℕ × ℕ) : List (List ℕ × ℕ) × (List ℕ × ℕ) := match A with
  | [] => ([], lweConstResidues n (2 * B) q 0)
  | _ :: _ =>
    let out := (tfheRadixAddResidues d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
      cbk ksk A B'R cR).1
    (out, signedOvfR d q B p cbk ksk g1 A B_ct out)

private abbrev signedPairC {d q : ℕ} [NeZero d] (n B : ℕ) (p : TFHECircuitBootParams)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (g1 : ℕ → ℕ) {k : ℕ} (A B_ct B' : Fin k → LWECiphertext n q) (c : LWECiphertext n q) :
    List (List ℕ × ℕ) × (List ℕ × ℕ) :=
  match k, A, B_ct, B' with
  | 0, _, _, _ => ([], lweCtResidues (lweConst (n := n) (2 * B) q 0))
  | _ + 1, A, B_ct, B' =>
    let out := (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B' c).1
    (List.ofFn fun i => lweCtResidues (out i),
      lweCtResidues (signedOvfC B p cbk ksk g1 A B_ct out))

private theorem signedAddSub_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (g1 : ℕ → ℕ) (A B_ct B' : Fin k → LWECiphertext n q) (c : LWECiphertext n q)
    (B'R : List (List ℕ × ℕ)) (cR : List ℕ × ℕ)
    (hB'len : B'R.length = k) (hB'ct : ∀ r ∈ B'R, r.1.length = n) (hcRlen : cR.1.length = n)
    (hfold_eq : 0 < q → (p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
        B ≤ d → 2 * B ≤ q → Odd q) →
      (tfheRadixAddResidues d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) B'R cR).1 =
      List.ofFn fun i => lweCtResidues
        ((tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B' c).1 i)) :
    signedPairR n d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk) g1
      (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) B'R cR =
      signedPairC n B p cbk ksk g1 A B_ct B' c := by
  cases k with
  | zero => simp [signedPairR, signedPairC, lweConstResidues_eq]
  | succ m =>
    rw [List.ofFn_succ (f := fun i => lweCtResidues (A i))]
    dsimp only [signedPairR, signedPairC]
    rw [← List.ofFn_succ (f := fun i => lweCtResidues (A i))]
    by_cases hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B
    · obtain ⟨hout1, hout2⟩ := radixAddFold_fst_zero p hdiv cbk ksk
        (List.ofFn fun i => lweCtResidues (A i)) B'R (List.length_ofFn ..) hB'len
        (ofFn_lweCt_len A) hB'ct cR hcRlen A B' c
      have hso := signBit_len (d := d) (B := B) p cbk ksk
        (List.replicate (m + 1) (List.replicate n 0, 0))
        (fun _ hx => by simp [List.eq_of_mem_replicate hx])
      rw [← hout1] at hso
      obtain ⟨hov1, hov2⟩ := signedOvf_zero_of p hdiv cbk ksk g1 _ _ _
        (signBit_len p cbk ksk _ (ofFn_lweCt_len A))
        (signBit_len p cbk ksk _ (ofFn_lweCt_len B_ct)) hso _ _ _
      exact Prod.ext (hout1.trans (List.ext_getElem (by simp) fun i hi _ => by
        have hi' : i < m + 1 := by simpa using hi
        rw [List.getElem_replicate, List.getElem_ofFn, hout2 ⟨i, hi'⟩]
        exact Prod.ext (polyResidues_zero (d := n) (q := q)) ZMod.val_zero).symm)
        (hov1.trans hov2.symm)
    · push Not at hdiv
      have hqpos : 0 < q := by omega
      have : NeZero q := ⟨hqpos.ne'⟩
      have hodd := fun h1 h2 h3 h4 hd hq => hq_odd (Nat.succ_ne_zero m) h1 h2 h3 h4 (by omega) hd hq
      have hout := hfold_eq hqpos hodd
      refine Prod.ext hout ?_
      have hsb (X : Fin (m + 1) → LWECiphertext n q) :=
        tfheSignedSignBitResidues_eq p (fun _ h1 h2 h3 h4 _ => hodd h1 h2 h3 h4) cbk ksk X
      simp only [signedOvfR, signedOvfC, hout, hsb A, hsb B_ct, hsb _, lweAddResidues_eq,
        fdpbs_eq_of_active p hqpos (fun h1 h2 h3 h4 => hodd h1 h2 h3 h4 hdiv.2.1 hdiv.2.2)]

private theorem signedPair_unwrap {n d q B k : ℕ} [NeZero d] (p : TFHECircuitBootParams)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (g1 : ℕ → ℕ) (A B_ct B' : Fin k → LWECiphertext n q) (c : LWECiphertext n q)
    (B'R : List (List ℕ × ℕ)) (cR : List ℕ × ℕ)
    (h : signedPairR n d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk) g1
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) B'R cR
      = signedPairC n B p cbk ksk g1 A B_ct B' c) :
    let outR := (tfheRadixAddResidues d q B p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf
      p.ellOut (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
      (List.ofFn fun i => lweCtResidues (A i)) B'R cR).1
    (match List.ofFn fun i => lweCtResidues (A i) with
      | [] => ([], lweConstResidues n (2 * B) q 0)
      | _ :: _ => (outR, signedOvfR d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk) g1
          (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i))
          outR)) =
    match k, A, B_ct, B' with
      | 0, _, _, _ => ([], lweCtResidues (lweConst (n := n) (2 * B) q 0))
      | _ + 1, A, B_ct, B' =>
        let outC := (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B' c).1
        (List.ofFn fun i => lweCtResidues (outC i),
          lweCtResidues (signedOvfC B p cbk ksk g1 A B_ct (Vector.ofFn outC).get)) := by
  cases k with
  | zero => simpa [signedPairR, signedPairC] using h
  | succ m =>
    have hvg (f : Fin (m + 1) → LWECiphertext n q) : (Vector.ofFn f).get = f :=
      funext (Vector.get_ofFn f)
    simpa only [signedPairR, signedPairC, signedOvfR, fdpbsR, hvg] using h

/-- Exact semantic agreement for `tfheSignedAddResidues` against `TFHE.tfheSignedAdd` under
`k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q →
Odd q`. -/
theorem tfheSignedAddResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheSignedAddResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) =
      let res := tfheSignedAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct
      (List.ofFn fun i => lweCtResidues (res.1.get i), lweCtResidues res.2) := by
  have h := signedPair_unwrap p cbk ksk (fun u => if u = 0 ∨ u = 2 then 1 else 0) A B_ct B_ct
    (lweConst (2 * B) q 0) _ _ (signedAddSub_eq p hq_odd cbk ksk _ A B_ct B_ct
      (lweConst (2 * B) q 0) (List.ofFn fun i => lweCtResidues (B_ct i))
      (lweConstResidues n (2 * B) q 0) (List.length_ofFn ..) (ofFn_lweCt_len B_ct)
      (by simp [lweConstResidues]) fun hqpos hodd => by
        have : NeZero q := ⟨hqpos.ne'⟩
        rw [lweConstResidues_eq]
        exact congrArg Prod.fst (tfheRadixAddResidues_eq B p.bBr p.bKs p.bPf p.bOut p.ellOut
          (fun _ h1 h2 h3 h4 _ hd hq => hodd h1 h2 h3 h4 hd hq)
          cbk ksk A B_ct (lweConst (2 * B) q 0)))
  cases k with
  | zero => simpa [tfheSignedAddResidues, tfheSignedAdd, cbk_len_eq] using h
  | succ m =>
    simpa only [tfheSignedAddResidues, tfheSignedAdd, cbk_len_eq, materializeLWECt_eq,
      signedOvfR, signedOvfC, fdpbsR, Vector.get_ofFn, funext (Vector.get_ofFn
        (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct _).1)] using h

/-- Exact semantic agreement for `tfheSignedSubResidues` against `TFHE.tfheSignedSub` under
`k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q →
Odd q`. -/
theorem tfheSignedSubResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheSignedSubResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) =
      let res := tfheSignedSub B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct
      (List.ofFn fun i => lweCtResidues (res.1.get i), lweCtResidues res.2) := by
  have h := signedPair_unwrap p cbk ksk (fun u => if u = 1 then 1 else 0) A B_ct
    (fun i => negateLimb B q (B_ct i)) (lweConst (2 * B) q 1) _ _
    (signedAddSub_eq p hq_odd cbk ksk _ A B_ct _ (lweConst (2 * B) q 1)
      ((List.ofFn fun i => lweCtResidues (B_ct i)).map (negateLimbResidues B q))
      (lweConstResidues n (2 * B) q 1) (by simp) (map_negate_len (ofFn_lweCt_len B_ct))
      (by simp [lweConstResidues]) fun hqpos hodd => by
        have : NeZero q := ⟨hqpos.ne'⟩
        exact congrArg Prod.fst (tfheRadixSubResidues_eq B p.bBr p.bKs p.bPf p.bOut p.ellOut
          (fun _ h1 h2 h3 h4 _ hd hq => hodd h1 h2 h3 h4 hd hq) cbk ksk A B_ct))
  cases k with
  | zero => simpa [tfheSignedSubResidues, tfheSignedSub, cbk_len_eq] using h
  | succ m =>
    simpa only [tfheSignedSubResidues, tfheSignedSub, tfheRadixSubResidues, tfheRadixSub,
      cbk_len_eq, materializeLWECt_eq, signedOvfR, signedOvfC, fdpbsR, Vector.get_ofFn,
      funext (Vector.get_ofFn (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A
        (fun i => negateLimb B q (B_ct i)) _).1)] using h

/-- Exact semantic agreement for `tfheSignedLtResidues` against `TFHE.tfheSignedLt` under
`k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q →
Odd q`. -/
theorem tfheSignedLtResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A B_ct : Fin k → LWECiphertext n q) :
    tfheSignedLtResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) =
      lweCtResidues (tfheSignedLt B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct) := by
  cases k with
  | zero => simp [tfheSignedLtResidues, tfheSignedLt, cbk_len_eq, lweConstResidues_eq]
  | succ m =>
    rw [List.ofFn_succ (f := fun i => lweCtResidues (A i))]
    simp only [tfheSignedLtResidues, cbk_len_eq, tfheSignedLt]
    rw [← List.ofFn_succ (f := fun i => lweCtResidues (A i))]
    by_cases hdiv : B = 0 ∨ d < B ∨ q < 2 * B
    · obtain ⟨hfAl, hfAc⟩ := flipMsb_len (B := B) p cbk ksk A
      obtain ⟨hfBl, hfBc⟩ := flipMsb_len (B := B) p cbk ksk B_ct
      obtain ⟨hz2, hs2⟩ := radixSub_snd_zero p hdiv cbk ksk _ _ hfAl hfBl hfAc hfBc
      simp only [tfheRadixLt, tfheRadixLtResidues, lweConstResidues_eq]
      rw [hs2, show (tfheRadixSub B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk _ _).2 = ⟨0, 0⟩ by
          simp only [tfheRadixSub, tfheRadixAdd, materializeLWECt_eq, hz2]
          exact fullDomainPBS_zero_lut _ _ _ _ _ _ _ _,
        show (List.replicate n 0, 0) = lweCtResidues (⟨0, 0⟩ : LWECiphertext n q) by
          simp [lweCtResidues, polyResidues_zero]]
      cases q with
      | zero => simp [lweSubResidues, subResidues, lweConst, lweCtResidues, polyResidues_zero]
      | succ q' => exact @lweSubResidues_eq n (q' + 1) ⟨Nat.succ_ne_zero q'⟩ _ _
    · push Not at hdiv
      have hflip (X : Fin (m + 1) → LWECiphertext n q) :
          (match (List.ofFn fun i => lweCtResidues (X i)).reverse with
            | [] => []
            | l :: r => (fdpbsR d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
                (fun u => (u + B / 2) % B) l :: r).reverse) =
          List.ofFn fun i => lweCtResidues ((Vector.ofFn (Fin.snoc (Fin.init X)
            (materializeLWECt (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
              (radixLUT (2 * B) d q fun u => (u + B / 2) % B) (X (Fin.last m)))))).get i) := by
        rw [ofFn_reverse_succ]
        simp only [List.reverse_cons, List.reverse_reverse, Vector.get_ofFn, List.ofFn_succ',
          List.concat_eq_append, Fin.snoc_castSucc, Fin.snoc_last, materializeLWECt_eq]
        exact congrArg (List.ofFn (fun i : Fin m => lweCtResidues (X i.castSucc)) ++ [·])
          (fdpbs_eq_of_active p (by omega)
            (fun h1 h2 h3 h4 => hq_odd (Nat.succ_ne_zero m) h1 h2 h3 h4 hdiv.1 hdiv.2.1 hdiv.2.2)
            cbk ksk _ _)
      rw [hflip A, hflip B_ct]
      exact tfheRadixLtResidues_eq B p.bBr p.bKs p.bPf p.bOut p.ellOut hq_odd cbk ksk _ _

/-- Exact semantic agreement for `tfheSignedExtendResidues` against `TFHE.tfheSignedExtend` for
`hk : k ≤ k'` under `k ≠ 0 → k < k' → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q`. -/
theorem tfheSignedExtendResidues_eq {n d q B k k' : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (hk : k ≤ k')
    (hq_odd : k ≠ 0 → k < k' → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (A : Fin k → LWECiphertext n q) :
    tfheSignedExtendResidues d q B p k' (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i => lweCtResidues
        ((tfheSignedExtend B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk hk A).get i) := by
  have hfill : ∀ (m : ℕ) (x : LWECiphertext n q),
      (k = m + 1) → m + 1 < k' →
      fullDomainPBSResidues d q p.bBr p.bKs p.bPf p.bOut p.ellBr p.ellKs p.ellPf p.ellOut
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (radixLUTResidues (2 * B) d q fun u => if B / 2 ≤ u then B - 1 else 0) (lweCtResidues x) =
      lweCtResidues (fullDomainPBS p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk
        (radixLUT (2 * B) d q fun u => if B / 2 ≤ u then B - 1 else 0) x) := by
    intro m x hkm hlt
    by_cases hdiv : B ≤ 1 ∨ d < B ∨ q < 2 * B
    · have hz := radixLUT_eq_zero_of (B := B) (d := d) (q := q)
        (g := fun u => if B / 2 ≤ u then B - 1 else 0) (by
        rcases hdiv with hB | hd | hq
        · exact Or.inr (Or.inr (Or.inr fun _ _ => by split_ifs <;> omega))
        · have hB2 : 2 ≤ B := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (NeZero.pos d) hd)
          have hng : ¬ B / 2 ≤ 0 := Nat.not_le_of_gt (Nat.div_pos hB2 (by decide))
          exact Or.inr (Or.inr (Or.inl ⟨hd, by simp [hng]⟩))
        · exact Or.inr (Or.inl hq))
      obtain ⟨h1, h2⟩ := fdpbs_eq_of_lut_zero p cbk ksk _ hz (lweCtResidues x)
        (by simp [lweCtResidues, polyResidues]) x
      exact h1.trans h2.symm
    · push Not at hdiv
      exact fdpbs_eq_of_active p (by omega)
        (fun h1 h2 h3 h4 => hq_odd (hkm ▸ Nat.succ_ne_zero m) (hkm ▸ hlt) h1 h2 h3 h4 (by omega)
          hdiv.2.1 hdiv.2.2) cbk ksk _ _
  cases k with
  | zero => simp [tfheSignedExtendResidues, tfheSignedExtend, cbk_len_eq, lweConstResidues_eq,
      Vector.get_ofFn, List.ofFn_const]
  | succ m =>
    simp only [tfheSignedExtendResidues, ofFn_reverse_succ, List.length_ofFn, tfheSignedExtend,
      materializeLWECt_eq]
    by_cases hlt : m + 1 < k'
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, hfill m _ rfl hlt]
      refine List.ext_getElem (by
        simp only [List.length_append, List.length_ofFn, List.length_replicate]
        omega) fun i hi _ => ?_
      by_cases hi' : i < m + 1
      · rw [List.getElem_append_left (by rwa [List.length_ofFn])]
        simp only [List.getElem_ofFn, Vector.get_ofFn, hi', ↓reduceDIte]
      · rw [List.getElem_append_right (Nat.le_of_not_lt (by rwa [List.length_ofFn]))]
        simp only [List.getElem_replicate, List.getElem_ofFn, Vector.get_ofFn, hi', ↓reduceDIte]
    · obtain rfl : k' = m + 1 := Nat.le_antisymm (not_lt.mp hlt) hk
      simp [Vector.get_ofFn]

/-- Exact semantic agreement for `tfheSignedSignBitPhaseResidues` under
`k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q →
Odd q`. -/
theorem tfheSignedSignBitPhaseResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s : Fin n → ZMod q) (A : Fin k → LWECiphertext n q) :
    tfheSignedSignBitPhaseResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (polyResidues s) (List.ofFn fun i => lweCtResidues (A i)) =
      ((tfheSignedSignBit B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A).phase s).val := by
  unfold tfheSignedSignBitPhaseResidues
  rw [tfheSignedSignBitResidues_eq p hq_odd cbk ksk A]
  refine lwePhaseResidues_eq_of_mask_eq_zero s _ fun hq0 => ?_
  subst hq0
  cases k with
  | zero => simp [tfheSignedSignBit, lweConst]
  | succ _ =>
    have hz := radixLUT_eq_zero_of (d := d) (q := 0) (B := B)
      (g := fun u => if B / 2 ≤ u then 1 else 0) (if hB : B = 0 then Or.inl hB else Or.inr
        (Or.inl (by omega)))
    simp [tfheSignedSignBit, materializeLWECt_eq, hz.2, fullDomainPBS_zero_lut]

/-- Exact semantic agreement for `tfheSignedNegPhaseResidues`. -/
theorem tfheSignedNegPhaseResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s : Fin n → ZMod q) (A : Fin k → LWECiphertext n q) :
    tfheSignedNegPhaseResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (polyResidues s) (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i =>
        (((tfheSignedNeg B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A).get i).phase s).val := by
  unfold tfheSignedNegPhaseResidues
  rw [tfheSignedNegResidues_eq p hq_odd cbk ksk A, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => lwePhaseResidues_eq_of_mask_eq_zero s _ fun hq0 => ?_)
  subst hq0
  have hdiv : B ≤ 1 ∨ d < B ∨ 0 < 2 * B :=
    if hB : B = 0 then Or.inl (by omega) else Or.inr (Or.inr (by omega))
  have halg := (radixAddFold_fst_zero p hdiv cbk ksk
    (List.replicate k (lweConstResidues n (2 * B) 0 0))
    ((List.ofFn fun i => lweCtResidues (A i)).map (negateLimbResidues B 0))
    (List.length_replicate ..) (by simp)
    (fun x hx => by simp [List.eq_of_mem_replicate hx, lweConstResidues])
    (map_negate_len (ofFn_lweCt_len A)) (lweConstResidues n (2 * B) 0 1)
    (by simp [lweConstResidues]) (fun _ => lweConst (2 * B) 0 0)
    (fun i => negateLimb B 0 (A i)) (lweConst (2 * B) 0 1)).2 i
  simp [tfheSignedNeg, tfheRadixSub, Vector.get_ofFn, halg]

private theorem signedAddSub_phase_of_eq {n d B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (cbk : CircuitBootKey n d 0 p.ellBr p.ellPf)
    (ksk : LWEKeySwitchKey d n 0 p.ellKs) (g1 : ℕ → ℕ)
    (A B_ct B' : Fin k → LWECiphertext n 0) (c : LWECiphertext n 0)
    (B'R : List (List ℕ × ℕ)) (cR : List ℕ × ℕ) (hB'len : B'R.length = k)
    (hB'ct : ∀ x ∈ B'R, x.1.length = n) (hcR : cR.1.length = n) :
    (∀ i, ((tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B' c).1 i).mask = 0) ∧
    (signedOvfC B p cbk ksk g1 A B_ct
      (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B' c).1).mask = 0 := by
  have hdiv : B ≤ 1 ∨ d < B ∨ 0 < 2 * B :=
    if hB : B ≤ 1 then Or.inl hB else Or.inr (Or.inr (by omega))
  have halg := (radixAddFold_fst_zero p hdiv cbk ksk (List.ofFn fun i => lweCtResidues (A i)) B'R
    (List.length_ofFn ..) hB'len (ofFn_lweCt_len A) hB'ct cR hcR A B' c).2
  have hz := radixLUT_eq_zero_of (B := B) (d := d) (q := 0) (g := fun u => if u = 2 then 1 else 0)
    (if hB : B ≤ 1 then Or.inr (Or.inr (Or.inr fun v _ => by simp [show v ≠ 2 by omega]))
     else Or.inr (Or.inl (by omega)))
  exact ⟨fun i => by simp [halg i], by simp [signedOvfC, hz.2, fullDomainPBS_zero_lut]⟩

private theorem signedPair_phase_eq {n q k : ℕ} (s : Fin n → ZMod q)
    (resR : List (List ℕ × ℕ) × (List ℕ × ℕ)) (out : Fin k → LWECiphertext n q)
    (ovf : LWECiphertext n q)
    (heq : resR = (List.ofFn fun i => lweCtResidues (out i), lweCtResidues ovf))
    (hm : q = 0 → (∀ i, (out i).mask = 0) ∧ ovf.mask = 0) :
    (resR.1.map (lwePhaseResidues q (polyResidues s)), lwePhaseResidues q (polyResidues s) resR.2) =
      (List.ofFn fun i => ((out i).phase s).val, (ovf.phase s).val) := by
  rw [heq, List.map_ofFn]
  exact Prod.ext
    (congrArg List.ofFn (funext fun i => lwePhaseResidues_eq_of_mask_eq_zero s _ fun h =>
      (hm h).1 i))
    (lwePhaseResidues_eq_of_mask_eq_zero s _ fun h => (hm h).2)

/-- Exact semantic agreement for `tfheSignedAddPhaseResidues`. -/
theorem tfheSignedAddPhaseResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s : Fin n → ZMod q) (A B_ct : Fin k → LWECiphertext n q) :
    tfheSignedAddPhaseResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (polyResidues s)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) =
      let res := tfheSignedAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct
      (List.ofFn fun i => ((res.1.get i).phase s).val, (res.2.phase s).val) :=
  signedPair_phase_eq s _ _ _ (tfheSignedAddResidues_eq p hq_odd cbk ksk A B_ct) fun hq0 => by
    subst hq0
    cases k with
    | zero => exact ⟨fun i => i.elim0, by simp [tfheSignedAdd, lweConst]⟩
    | succ m =>
      obtain ⟨h1, h2⟩ := signedAddSub_phase_of_eq p cbk ksk
        (fun u => if u = 0 ∨ u = 2 then 1 else 0) A B_ct B_ct (lweConst (2 * B) 0 0)
        (List.ofFn fun i => lweCtResidues (B_ct i))
        (lweConstResidues n (2 * B) 0 0) (List.length_ofFn ..) (ofFn_lweCt_len B_ct)
        (by simp [lweConstResidues])
      exact ⟨fun i => by simpa [tfheSignedAdd, Vector.get_ofFn] using h1 i,
        by simpa [tfheSignedAdd, materializeLWECt_eq, funext (Vector.get_ofFn
          (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct _).1)] using h2⟩

/-- Exact semantic agreement for `tfheSignedSubPhaseResidues`. -/
theorem tfheSignedSubPhaseResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s : Fin n → ZMod q) (A B_ct : Fin k → LWECiphertext n q) :
    tfheSignedSubPhaseResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (polyResidues s)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) =
      let res := tfheSignedSub B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct
      (List.ofFn fun i => ((res.1.get i).phase s).val, (res.2.phase s).val) :=
  signedPair_phase_eq s _ _ _ (tfheSignedSubResidues_eq p hq_odd cbk ksk A B_ct) fun hq0 => by
    subst hq0
    cases k with
    | zero => exact ⟨fun i => i.elim0, by simp [tfheSignedSub, lweConst]⟩
    | succ m =>
      obtain ⟨h1, h2⟩ := signedAddSub_phase_of_eq p cbk ksk (fun u => if u = 1 then 1 else 0) A B_ct
        (fun i => negateLimb B 0 (B_ct i)) (lweConst (2 * B) 0 1)
        ((List.ofFn fun i => lweCtResidues (B_ct i)).map (negateLimbResidues B 0))
        (lweConstResidues n (2 * B) 0 1) (by simp) (map_negate_len (ofFn_lweCt_len B_ct))
        (by simp [lweConstResidues])
      exact ⟨fun i => by simpa [tfheSignedSub, tfheRadixSub, Vector.get_ofFn] using h1 i,
        by simpa [tfheSignedSub, tfheRadixSub, materializeLWECt_eq, funext (Vector.get_ofFn
          (tfheRadixAdd B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A
            (fun i => negateLimb B 0 (B_ct i)) _).1)] using h2⟩

/-- Exact semantic agreement for `tfheSignedLtPhaseResidues`. -/
theorem tfheSignedLtPhaseResidues_eq {n d q B k : ℕ} [NeZero d]
    (p : TFHECircuitBootParams)
    (hq_odd : k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s : Fin n → ZMod q) (A B_ct : Fin k → LWECiphertext n q) :
    tfheSignedLtPhaseResidues d q B p (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (polyResidues s)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i)) =
      ((tfheSignedLt B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk A B_ct).phase s).val := by
  unfold tfheSignedLtPhaseResidues
  rw [tfheSignedLtResidues_eq p hq_odd cbk ksk A B_ct]
  refine lwePhaseResidues_eq_of_mask_eq_zero s _ fun hq0 => ?_
  subst hq0
  cases k with
  | zero => simp [tfheSignedLt, lweConst]
  | succ m =>
    have hl : ∀ g : ℕ → ℕ, radixLUT (2 * B) d 0 g = fun _ => 0 := fun g =>
      funext fun _ => by simp [radixLUT]
    simp [tfheSignedLt, tfheRadixLt, tfheRadixSub, tfheRadixAdd, hl, fullDomainPBS_zero_lut,
      materializeLWECt_eq, lweConst]

/-- Exact semantic agreement for `tfheSignedExtendPhaseResidues` for `hk : k ≤ k'`, additionally
assuming `k ≠ 0 → n ≠ 0 → 0 < q` because low limbs `i < k` pass through verbatim into
`lwePhaseResidues` (at `n = 0` all masks are empty). -/
theorem tfheSignedExtendPhaseResidues_eq {n d q B k k' : ℕ} [NeZero d]
    (p : TFHECircuitBootParams) (hk : k ≤ k') (hq : k ≠ 0 → n ≠ 0 → 0 < q)
    (hq_odd : k ≠ 0 → k < k' → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q p.ellBr p.ellPf) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s : Fin n → ZMod q) (A : Fin k → LWECiphertext n q) :
    tfheSignedExtendPhaseResidues d q B p k' (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (polyResidues s) (List.ofFn fun i => lweCtResidues (A i)) =
      List.ofFn fun i =>
        (((tfheSignedExtend B p.bBr p.bKs p.bPf p.bOut p.ellOut cbk ksk hk A).get i).phase s).val
    := by
  unfold tfheSignedExtendPhaseResidues
  rw [tfheSignedExtendResidues_eq p hk hq_odd cbk ksk A, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => lwePhaseResidues_eq_of_mask_eq_zero s _ fun hq0 => ?_)
  subst hq0
  cases k with
  | zero => simp [tfheSignedExtend, Vector.get_ofFn, lweConst]
  | succ m =>
    have hn0 : n = 0 := by_contra fun hn => (hq (Nat.succ_ne_zero m) hn).ne' rfl
    subst hn0
    exact funext fun j => j.elim0

/-! ### 3. Unconditional Uniform Polynomial-Time Witnesses -/

private theorem p_fields_ppt {α : Type} {enc : α ↪ List Bool} {p : α → TFHECircuitBootParams}
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams) :
    ComputableInPolyTime (fun x => (p x).bBr) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).bKs) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).bPf) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).bOut) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).ellBr) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).ellKs) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).ellPf) enc encNat ∧
    ComputableInPolyTime (fun x => (p x).ellOut) enc encUnary :=
  ⟨by realize_ppt, by realize_ppt, by realize_ppt, by realize_ppt,
   by realize_ppt, by realize_ppt, by realize_ppt, by realize_ppt⟩

private theorem computableInPolyTime_fdpbs {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams} {cbk : α → CBKRes}
    {ksk : α → List (List (List ℕ × ℕ))} {ct : α → List ℕ × ℕ} {g : α → ℕ → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hg : ComputableInPolyTime (fun x : α × ℕ => g x.1 x.2) (encProd enc encNat) encNat) :
    ComputableInPolyTime (fun x =>
      fullDomainPBSResidues (d x) (q x) (p x).bBr (p x).bKs (p x).bPf (p x).bOut
        (p x).ellBr (p x).ellKs (p x).ellPf (p x).ellOut (cbk x) (ksk x)
        (radixLUTResidues (2 * B x) (d x) (q x) (g x)) (ct x))
      enc encLWECtResidues := by
  obtain ⟨hbBr, hbKs, hbPf, hbOut, hellBr, hellKs, hellPf, hellOut⟩ := p_fields_ppt hp
  exact computableInPolyTime_fullDomainPBSResidues hd hq hbBr hbKs hbPf hbOut hellBr hellKs hellPf
    hellOut hcbk hksk (computableInPolyTime_radixLUTResidues (by realize_ppt) hd hq hg) hct

private theorem computableInPolyTime_listLastD {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β} {d : α → β}
    (hl : ComputableInPolyTime l enc (encList encB)) (hd : ComputableInPolyTime d enc encB) :
    ComputableInPolyTime (fun x => (l x).reverse.headD (d x)) enc encB :=
  ComputableInPolyTime.listHeadDWithInput ((ComputableInPolyTime.listReverse encB).comp hl) hd

@[local fun_prop]
private theorem computableInPolyTime_lweConst0 {α : Type} {enc : α ↪ List Bool}
    {q B : α → ℕ} {cbk : α → CBKRes}
    (hq : ComputableInPolyTime q enc encNat) (hB : ComputableInPolyTime B enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues) :
    ComputableInPolyTime (fun x => lweConstResidues (cbk x).1.length (2 * B x) (q x) 0)
      enc encLWECtResidues :=
  computableInPolyTime_lweConstResidues (by realize_ppt) (by realize_ppt) hq (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_flipMsb {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams} {cbk : α → CBKRes}
    {ksk : α → List (List (List ℕ × ℕ))} {X : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hX : ComputableInPolyTime X enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      match (X x).reverse with
      | [] => []
      | last :: revInit =>
        (fullDomainPBSResidues (d x) (q x) (p x).bBr (p x).bKs (p x).bPf (p x).bOut
          (p x).ellBr (p x).ellKs (p x).ellPf (p x).ellOut (cbk x) (ksk x)
          (radixLUTResidues (2 * B x) (d x) (q x) fun u => (u + B x / 2) % B x)
          last :: revInit).reverse)
      enc (encList encLWECtResidues) := by
  have hrev := (ComputableInPolyTime.listReverse encLWECtResidues).comp hX
  have hlast := computableInPolyTime_listLastD hX (ComputableInPolyTime.const ([], 0))
  have hinit := (ComputableInPolyTime.listTail encLWECtResidues).comp hrev
  have hmsb := computableInPolyTime_fdpbs (g := fun x u => (u + B x / 2) % B x)
    hd hq hB hp hcbk hksk hlast (by realize_ppt)
  refine (ComputableInPolyTime.ite ((ComputableInPolyTime.listIsEmpty' encLWECtResidues).comp hrev)
    (ComputableInPolyTime.const [])
    ((ComputableInPolyTime.listReverse encLWECtResidues).comp
      ((ComputableInPolyTime.cons encLWECtResidues).comp (hmsb.prod hinit)))).of_enc_eq
    fun x => congrArg (encList encLWECtResidues) ?_
  cases hr : (X x).reverse with
  | nil => simp [Function.comp_apply, hr]
  | cons head tail =>
    have hdl : tail.reverse = (X x).dropLast := by
      rw [← List.reverse_reverse (as := X x), hr, List.reverse_cons, List.dropLast_concat]
    have hgl : (X x).getLast?.getD ([], 0) = head := by
      rw [List.getLast?_eq_head?_reverse, hr]
      rfl
    simp [Function.comp_apply, hr, hdl, hgl]

/-- `tfheSignedSignBitResidues` is computable in uniform polynomial time (unary `d`, `p.ellOut`). -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedSignBitResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedSignBitResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (A x))
      enc encLWECtResidues := by
  refine (ComputableInPolyTime.ite
    ((ComputableInPolyTime.listIsEmpty' encLWECtResidues).comp
      ((ComputableInPolyTime.listReverse encLWECtResidues).comp hA))
    (computableInPolyTime_lweConst0 hq hB hcbk)
    (computableInPolyTime_fdpbs (g := fun x u => if B x / 2 ≤ u then 1 else 0)
      hd hq hB hp hcbk hksk
      (computableInPolyTime_listLastD hA (ComputableInPolyTime.const ([], 0)))
      (by realize_ppt))).of_enc_eq fun x => congrArg encLWECtResidues ?_
  unfold tfheSignedSignBitResidues
  cases hr : (A x).reverse <;> simp [Function.comp_apply, hr]

/-- `tfheSignedNegResidues` is computable in uniform polynomial time (unary `d`, `p.ellOut`). -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedNegResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedNegResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (A x))
      enc (encList encLWECtResidues) := by
  obtain ⟨hbBr, hbKs, hbPf, hbOut, hellBr, hellKs, hellPf, hellOut⟩ := p_fields_ppt hp
  exact (ComputableInPolyTime.fst _ _).comp (computableInPolyTime_tfheRadixSubResidues
    (by realize_ppt) hd hq hB hbBr hbKs hbPf hbOut hellBr hellKs hellPf hellOut hcbk hksk
    (ComputableInPolyTime.replicate (by realize_ppt) (computableInPolyTime_lweConst0 hq hB hcbk))
    hA)

private theorem computableInPolyTime_signedPair {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams} {cbk : α → CBKRes}
    {ksk : α → List (List (List ℕ × ℕ))} {A B_ct out : α → List (List ℕ × ℕ)} {g1 : α → ℕ → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues))
    (hout : ComputableInPolyTime out enc (encList encLWECtResidues))
    (hg1 : ComputableInPolyTime (fun x : α × ℕ => g1 x.1 x.2) (encProd enc encNat) encNat) :
    ComputableInPolyTime (fun x => match A x with
      | [] => ([], lweConstResidues (cbk x).1.length (2 * B x) (q x) 0)
      | _ :: _ => (out x, signedOvfR (d x) (q x) (B x) (p x) (cbk x) (ksk x) (g1 x)
          (A x) (B_ct x) (out x)))
      enc (encProd (encList encLWECtResidues) encLWECtResidues) := by
  have hsa := computableInPolyTime_tfheSignedSignBitResidues hd hq hB hp hcbk hksk hA
  have hsb := computableInPolyTime_tfheSignedSignBitResidues hd hq hB hp hcbk hksk hB_ct
  have hso := computableInPolyTime_tfheSignedSignBitResidues hd hq hB hp hcbk hksk hout
  have hc1 := computableInPolyTime_fdpbs hd hq hB hp hcbk hksk
    (computableInPolyTime_lweAddResidues hq hsa hsb) hg1
  have hc2 := computableInPolyTime_fdpbs (g := fun _ u => if u = 1 then 1 else 0)
    hd hq hB hp hcbk hksk (computableInPolyTime_lweAddResidues hq hsa hso) (by realize_ppt)
  have hov := computableInPolyTime_fdpbs (g := fun _ u => if u = 2 then 1 else 0)
    hd hq hB hp hcbk hksk (computableInPolyTime_lweAddResidues hq hc1 hc2) (by realize_ppt)
  refine (ComputableInPolyTime.ite ((ComputableInPolyTime.listIsEmpty' encLWECtResidues).comp hA)
    ((ComputableInPolyTime.const []).prod (computableInPolyTime_lweConst0 hq hB hcbk))
    (hout.prod hov)).of_enc_eq fun x =>
    congrArg (encProd (encList encLWECtResidues) encLWECtResidues) ?_
  cases h : A x <;> simp [Function.comp_apply, h]

/-- `tfheSignedAddResidues` is computable in uniform polynomial time (unary `d`, `p.ellOut`). -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedAddResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedAddResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encProd (encList encLWECtResidues) encLWECtResidues) := by
  obtain ⟨hbBr, hbKs, hbPf, hbOut, hellBr, hellKs, hellPf, hellOut⟩ := p_fields_ppt hp
  exact computableInPolyTime_signedPair (g1 := fun _ u => if u = 0 ∨ u = 2 then 1 else 0)
    hd hq hB hp hcbk hksk hA hB_ct ((ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_tfheRadixAddResidues hd hq hB hbBr hbKs hbPf hbOut hellBr hellKs
        hellPf hellOut hcbk hksk hA hB_ct (computableInPolyTime_lweConst0 hq hB hcbk)))
    (by realize_ppt)

/-- `tfheSignedSubResidues` is computable in uniform polynomial time (unary `d`, `p.ellOut`). -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedSubResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedSubResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encProd (encList encLWECtResidues) encLWECtResidues) := by
  obtain ⟨hbBr, hbKs, hbPf, hbOut, hellBr, hellKs, hellPf, hellOut⟩ := p_fields_ppt hp
  exact computableInPolyTime_signedPair (g1 := fun _ u => if u = 1 then 1 else 0)
    hd hq hB hp hcbk hksk hA hB_ct ((ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_tfheRadixSubResidues (by realize_ppt) hd hq hB hbBr hbKs hbPf hbOut
        hellBr hellKs hellPf hellOut hcbk hksk hA hB_ct)) (by realize_ppt)

/-- `tfheSignedLtResidues` is computable in uniform polynomial time (unary `d`, `p.ellOut`). -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedLtResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedLtResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (A x) (B_ct x))
      enc encLWECtResidues := by
  obtain ⟨hbBr, hbKs, hbPf, hbOut, hellBr, hellKs, hellPf, hellOut⟩ := p_fields_ppt hp
  have hn : ComputableInPolyTime (fun x => (cbk x).1.length) enc encUnary := by realize_ppt
  refine (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
      (fun x => (A x).isEmpty) enc encBool) (computableInPolyTime_lweConst0 hq hB hcbk)
    (computableInPolyTime_tfheRadixLtResidues hn hd hq hB hbBr hbKs hbPf hbOut
      hellBr hellKs hellPf hellOut hcbk hksk
      (computableInPolyTime_flipMsb hd hq hB hp hcbk hksk hA)
      (computableInPolyTime_flipMsb hd hq hB hp hcbk hksk hB_ct))).of_enc_eq fun x =>
    congrArg encLWECtResidues ?_
  unfold tfheSignedLtResidues
  cases hA : A x <;> simp

/-- `tfheSignedExtendResidues` is in uniform poly-time (unary `d`, `p.ellOut`, `k'`). -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedExtendResidues {α : Type} {enc : α ↪ List Bool}
    {d q B k' : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hk' : ComputableInPolyTime k' enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedExtendResidues (d x) (q x) (B x) (p x) (k' x) (cbk x) (ksk x) (A x))
      enc (encList encLWECtResidues) := by
  refine (ComputableInPolyTime.ite
    ((ComputableInPolyTime.listIsEmpty' encLWECtResidues).comp
      ((ComputableInPolyTime.listReverse encLWECtResidues).comp hA))
    (ComputableInPolyTime.replicate hk' (computableInPolyTime_lweConst0 hq hB hcbk))
    (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime
        (fun x => decide ((A x).length < k' x)) enc encBool)
      ((ComputableInPolyTime.listAppend encLWECtResidues).comp
        (hA.prod (ComputableInPolyTime.replicate
          (by realize_ppt : ComputableInPolyTime (fun x => k' x - (A x).length) enc encUnary)
          (computableInPolyTime_fdpbs (g := fun x u => if B x / 2 ≤ u then B x - 1 else 0)
            hd hq hB hp hcbk hksk
            (computableInPolyTime_listLastD hA (ComputableInPolyTime.const ([], 0)))
            (by realize_ppt)))))
      hA)).of_enc_eq fun x => congrArg (encList encLWECtResidues) ?_
  unfold tfheSignedExtendResidues
  cases hr : (A x).reverse with
  | nil => simp [Function.comp_apply, hr]
  | cons last tail =>
    have hgl : (A x).getLast?.getD ([], 0) = last := by
      rw [List.getLast?_eq_head?_reverse, hr]
      rfl
    by_cases h : (A x).length < k' x <;> simp [Function.comp_apply, hr, h, hgl]

/-- `tfheSignedSignBitPhaseResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedSignBitPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ} {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedSignBitPhaseResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (s x) (A x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_tfheSignedSignBitResidues hd hq hB hp hcbk hksk hA)

@[local fun_prop]
private theorem map_lwePhase_ppt {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {s : α → List ℕ} {l : α → List (List ℕ × ℕ)}
    (hq : ComputableInPolyTime q enc encNat) (hs : ComputableInPolyTime s enc (encList encNat))
    (hl : ComputableInPolyTime l enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x => (l x).map (lwePhaseResidues (q x) (s x)))
      enc (encList encNat) := by
  have hf : ComputableInPolyTime
      (fun p : α × (List ℕ × ℕ) => lwePhaseResidues (q p.1) (s p.1) p.2)
      (encProd enc encLWECtResidues) encNat :=
    computableInPolyTime_lwePhaseResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact ComputableInPolyTime.mapWith hf (by realize_ppt) hl

/-- `tfheSignedNegPhaseResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedNegPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ} {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedNegPhaseResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (s x) (A x))
      enc (encList encNat) := map_lwePhase_ppt hq hs
    (computableInPolyTime_tfheSignedNegResidues hd hq hB hp hcbk hksk hA)

/-- `tfheSignedAddPhaseResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedAddPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedAddPhaseResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (s x) (A x) (B_ct x))
      enc (encProd (encList encNat) encNat) := by
  have hr := computableInPolyTime_tfheSignedAddResidues hd hq hB hp hcbk hksk hA hB_ct
  unfold tfheSignedAddPhaseResidues
  realize_ppt

/-- `tfheSignedSubPhaseResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedSubPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedSubPhaseResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (s x) (A x) (B_ct x))
      enc (encProd (encList encNat) encNat) := by
  have _ := computableInPolyTime_tfheSignedSubResidues hd hq hB hp hcbk hksk hA hB_ct
  unfold tfheSignedSubPhaseResidues
  realize_ppt

/-- `tfheSignedLtPhaseResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedLtPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedLtPhaseResidues (d x) (q x) (B x) (p x) (cbk x) (ksk x) (s x) (A x) (B_ct x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_tfheSignedLtResidues hd hq hB hp hcbk hksk hA hB_ct)

/-- `tfheSignedExtendPhaseResidues` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tfheSignedExtendPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B k' : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ} {A : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hk' : ComputableInPolyTime k' enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x =>
      tfheSignedExtendPhaseResidues (d x) (q x) (B x) (p x) (k' x) (cbk x) (ksk x) (s x) (A x))
      enc (encList encNat) := map_lwePhase_ppt hq hs
    (computableInPolyTime_tfheSignedExtendResidues hd hq hB hp hk' hcbk hksk hA)

/-! ### 4. Active, Boundary, and Separation Witnesses -/

private def sCBK : CircuitBootKey 1 2 17 2 2 :=
  ⟨fun _ => ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, 2], Negacyclic.ofCoeffs ![3, j.val + 4]⟩,
    fun j => ⟨Negacyclic.ofCoeffs ![2, j.val + 1], Negacyclic.ofCoeffs ![j.val + 5, 3]⟩⟩,
   ⟨fun i => ⟨fun j => ⟨Negacyclic.ofCoeffs ![i.val + 1, j.val + 2], Negacyclic.ofCoeffs
      ![i.val + 3, j.val + 1]⟩⟩, ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, 3],
      Negacyclic.ofCoeffs ![2, j.val + 4]⟩⟩⟩, ⟨fun i => ⟨fun j => ⟨Negacyclic.ofCoeffs
      ![i.val + 2, j.val + 1], Negacyclic.ofCoeffs ![j.val + 2, i.val + 3]⟩⟩,
    ⟨fun j => ⟨Negacyclic.ofCoeffs ![3, j.val + 2], Negacyclic.ofCoeffs ![j.val + 1, 5]⟩⟩⟩⟩
private def sKSK : LWEKeySwitchKey 2 1 17 2 := ⟨fun j r => ⟨![j.val + 1], r.val + j.val + 2⟩⟩
private abbrev sPar : TFHECircuitBootParams := ⟨2, 2, 2, 2, 2, 2, 2, 2⟩

-- Active `k = 2`, `B = 2`, `d = 2`, `n = 1`, `q = 17` witness chaining literal `decide +kernel`
-- pins to `*_eq` (with nonzero masks) for all 12 operations.
private example :
    let A : Fin 2 → LWECiphertext 1 17 := ![⟨![1], 5⟩, ⟨![2], 9⟩]
    let B_ct : Fin 2 → LWECiphertext 1 17 := ![⟨![3], 4⟩, ⟨![1], 6⟩]
    let s : Fin 1 → ZMod 17 := ![1]
    let p := sPar
    ([([1], 5), ([2], 9)] = List.ofFn (fun i => lweCtResidues (A i)) ∧
      [([3], 4), ([1], 6)] = List.ofFn (fun i => lweCtResidues (B_ct i)) ∧ [1] = polyResidues s) ∧
    ([0], 4) = lweCtResidues (tfheSignedSignBit 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A) ∧
    [([4], 10), ([0], 0)] = List.ofFn (fun i => lweCtResidues
      ((tfheSignedNeg 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A).get i)) ∧
    ([([7], 0), ([11], 13)], ([4], 7)) =
      (let r := tfheSignedAdd 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A B_ct
       (List.ofFn (fun i => lweCtResidues (r.1.get i)), lweCtResidues r.2)) ∧
    ([([0], 0), ([0], 4)], ([11], 16)) =
      (let r := tfheSignedSub 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A B_ct
       (List.ofFn (fun i => lweCtResidues (r.1.get i)), lweCtResidues r.2)) ∧
    ([9], 6) = lweCtResidues (tfheSignedLt 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A B_ct) ∧
    [([1], 5), ([2], 9), ([0], 4)] = List.ofFn (fun i => lweCtResidues ((tfheSignedExtend (k' := 3)
      2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK (by decide) A).get i)) ∧
    4 = ((tfheSignedSignBit 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A).phase s).val ∧
    [6, 0] = List.ofFn (fun i =>
      (((tfheSignedNeg 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A).get i).phase s).val) ∧
    ([10, 2], 3) = (let r := tfheSignedAdd 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A B_ct
      (List.ofFn (fun i => ((r.1.get i).phase s).val), (r.2.phase s).val)) ∧
    ([0, 4], 5) = (let r := tfheSignedSub 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A B_ct
      (List.ofFn (fun i => ((r.1.get i).phase s).val), (r.2.phase s).val)) ∧
    14 = ((tfheSignedLt 2 p.bBr p.bKs p.bPf p.bOut p.ellOut sCBK sKSK A B_ct).phase s).val ∧
    [4, 7, 4] = List.ofFn (fun i => (((tfheSignedExtend (k' := 3) 2 p.bBr p.bKs p.bPf p.bOut
      p.ellOut sCBK sKSK (by decide) A).get i).phase s).val) := by
  let cbkR := ([([([1, 2], [3, 4]), ([2, 2], [3, 5])], [([2, 1], [5, 3]), ([2, 2], [6, 3])])],
    (([[([1, 2], [3, 1]), ([1, 3], [3, 2])], [([2, 2], [4, 1]), ([2, 3], [4, 2])]],
      [([1, 3], [2, 4]), ([2, 3], [2, 5])]), ([[([2, 1], [2, 3]), ([2, 2], [3, 3])],
      [([3, 1], [2, 4]), ([3, 2], [3, 4])]], [([3, 2], [1, 5]), ([3, 3], [2, 5])])))
  let kskR := [[([1], 2), ([1], 3)], [([2], 3), ([2], 4)]]
  let aR := [([1], 5), ([2], 9)]
  let bR := [([3], 4), ([1], 6)]
  have hcbkR : circuitBootKeyResidues sCBK = cbkR :=
    Prod.ext (by decide +kernel) (Prod.ext (by decide +kernel) (by decide +kernel))
  have hkskR : lweKSKResidues sKSK = kskR := by decide +kernel
  have haR : aR = List.ofFn fun i =>
      lweCtResidues ((![⟨![1], 5⟩, ⟨![2], 9⟩] : Fin 2 → LWECiphertext 1 17) i) := by decide +kernel
  have hbR : bR = List.ofFn fun i =>
      lweCtResidues ((![⟨![3], 4⟩, ⟨![1], 6⟩] : Fin 2 → LWECiphertext 1 17) i) := by decide +kernel
  have hsR : ([1] : List ℕ) = polyResidues (![1] : Fin 1 → ZMod 17) := by decide +kernel
  have ho : ∀ {k b1 b2 b3 b4 B d q : ℕ}, k ≠ 0 → b1 ≠ 0 → b2 ≠ 0 → b3 ≠ 0 → b4 ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd 17 := fun _ _ _ _ _ _ _ _ => ⟨8, by decide⟩
  have hoL : ∀ {k b1 b2 b3 b4 B d q : ℕ}, k ≠ 0 → b1 ≠ 0 → b2 ≠ 0 → b3 ≠ 0 → b4 ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd 17 := fun _ _ _ _ _ _ _ _ => ⟨8, by decide⟩
  have hoE : ∀ {k k' b1 b2 b3 b4 B d q : ℕ}, k ≠ 0 → k < k' → b1 ≠ 0 → b2 ≠ 0 → b3 ≠ 0 → b4 ≠ 0 →
      2 ≤ B → B ≤ d → 2 * B ≤ q → Odd 17 := fun _ _ _ _ _ _ _ _ _ => ⟨8, by decide⟩
  refine ⟨⟨haR, hbR, hsR⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only
    simp only [← tfheSignedSignBitResidues_eq sPar ho sCBK sKSK,
      ← tfheSignedNegResidues_eq sPar ho sCBK sKSK, ← tfheSignedAddResidues_eq sPar ho sCBK sKSK,
      ← tfheSignedSubResidues_eq sPar ho sCBK sKSK, ← tfheSignedLtResidues_eq sPar hoL sCBK sKSK,
      ← tfheSignedExtendResidues_eq sPar (by decide : 2 ≤ 3) hoE sCBK sKSK,
      ← tfheSignedSignBitPhaseResidues_eq sPar ho sCBK sKSK, hcbkR, hkskR, ← haR, ← hbR, ← hsR,
      ← tfheSignedNegPhaseResidues_eq sPar ho sCBK sKSK,
      ← tfheSignedAddPhaseResidues_eq sPar ho sCBK sKSK,
      ← tfheSignedSubPhaseResidues_eq sPar ho sCBK sKSK,
      ← tfheSignedLtPhaseResidues_eq sPar hoL sCBK sKSK,
      ← tfheSignedExtendPhaseResidues_eq sPar (by decide : 2 ≤ 3)
        (fun _ _ => by decide : 2 ≠ 0 → 1 ≠ 0 → 0 < 17) hoE sCBK sKSK]
    decide +kernel

private def zCBK (q : ℕ) : CircuitBootKey 1 1 q 1 1 :=
  ⟨fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩,
   ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩

-- Active `k = 0`, `k' = k`, `B = 1`, `d < B`, `q = 2 < 2 * B`, `q = 0`, and `n = 0` boundaries,
-- each linked to `*_eq`.
private example :
    let zksk q : LWEKeySwitchKey 1 1 q 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    let c0 : CircuitBootKey 0 1 0 1 1 := ⟨fun i => i.elim0,
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let k0 : LWEKeySwitchKey 1 0 0 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    let a1 q : Fin 1 → LWECiphertext 1 q := ![⟨![1], 2⟩]
    let b1 q : Fin 1 → LWECiphertext 1 q := ![⟨![0], 1⟩]
    ([0], 0) = lweCtResidues (tfheSignedSignBit 1 1 1 1 1 1 (zCBK 0) (zksk 0) ![]) ∧
    [([0], 0)] = List.ofFn (fun i =>
      lweCtResidues ((tfheSignedNeg 1 1 1 1 1 1 (zCBK 6) (zksk 6) (a1 6)).get i)) ∧
    ([([0], 0)], ([0], 0)) = (let r := tfheSignedAdd 1 1 1 1 1 1 (zCBK 6) (zksk 6) (a1 6) (b1 6)
      (List.ofFn (fun i => lweCtResidues (r.1.get i)), lweCtResidues r.2)) ∧
    ([([0], 0)], ([0], 0)) = (let r := tfheSignedSub 1 1 1 1 1 1 (zCBK 6) (zksk 6) (a1 6) (b1 6)
      (List.ofFn (fun i => lweCtResidues (r.1.get i)), lweCtResidues r.2)) ∧
    [([1], 2), ([0], 0)] = List.ofFn (fun i => lweCtResidues
      ((tfheSignedExtend (k' := 2) 1 1 1 1 1 1 (zCBK 6) (zksk 6) (by decide) (a1 6)).get i)) ∧
    [([1], 2)] = List.ofFn (fun i => lweCtResidues
      ((tfheSignedExtend (k' := 1) 1 1 1 1 1 1 (zCBK 6) (zksk 6) le_rfl (a1 6)).get i)) ∧
    [0, 0] = List.ofFn (fun i =>
      (((tfheSignedExtend (k' := 2) 1 1 1 1 1 1 (zCBK 0) (zksk 0) (by decide) ![]).get i).phase
        ![1]).val) ∧
    [2] = List.ofFn (fun i =>
      (((tfheSignedExtend (k' := 1) 1 1 1 1 1 1 c0 k0 le_rfl ![⟨Fin.elim0, 2⟩]).get i).phase
        Fin.elim0).val) ∧
    0 = ((tfheSignedLt 2 1 1 1 1 1 (zCBK 2) (zksk 2) (a1 2) (b1 2)).phase ![1]).val ∧
    0 = ((tfheSignedSignBit 2 1 1 1 1 1 (zCBK 6) (zksk 6) (a1 6)).phase ![1]).val := by
  intro zksk c0 k0 a1 b1
  let zp : TFHECircuitBootParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  exact ⟨(by decide +kernel : tfheSignedSignBitResidues 1 0 0 zp _ _ [] = _).symm.trans
      (tfheSignedSignBitResidues_eq zp (fun h => (h rfl).elim) (zCBK 0) (zksk 0) ![]),
    (by decide +kernel : tfheSignedNegResidues 1 6 1 zp _ _ [([1], 2)] = _).symm.trans
      (tfheSignedNegResidues_eq zp (fun _ _ _ _ _ h => by omega) (zCBK 6) (zksk 6) (a1 6)),
    (by decide +kernel : tfheSignedAddResidues 1 6 1 zp _ _ [([1], 2)] [([0], 1)] = _).symm.trans
      (tfheSignedAddResidues_eq zp (fun _ _ _ _ _ h => by omega) (zCBK 6) (zksk 6) (a1 6) (b1 6)),
    (by decide +kernel : tfheSignedSubResidues 1 6 1 zp _ _ [([1], 2)] [([0], 1)] = _).symm.trans
      (tfheSignedSubResidues_eq zp (fun _ _ _ _ _ h => by omega) (zCBK 6) (zksk 6) (a1 6) (b1 6)),
    (by decide +kernel : tfheSignedExtendResidues 1 6 1 zp 2 _ _ [([1], 2)] = _).symm.trans
      (tfheSignedExtendResidues_eq zp (by decide) (fun _ _ _ _ _ _ h => by omega)
        (zCBK 6) (zksk 6) (a1 6)),
    (by decide +kernel : tfheSignedExtendResidues 1 6 2 zp 1 _ _ [([1], 2)] = _).symm.trans
      (tfheSignedExtendResidues_eq zp le_rfl (fun _ h => (lt_irrefl 1 h).elim)
        (zCBK 6) (zksk 6) (a1 6)),
    (by decide +kernel : tfheSignedExtendPhaseResidues 1 0 0 zp 2 _ _ [1] [] = _).symm.trans
      (tfheSignedExtendPhaseResidues_eq zp (by decide) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (zCBK 0) (zksk 0) ![1] ![]),
    (by decide +kernel : tfheSignedExtendPhaseResidues 1 0 2 zp 1 _ _ [] [([], 2)] = _).symm.trans
      (tfheSignedExtendPhaseResidues_eq zp le_rfl (fun _ h => (h rfl).elim)
        (fun _ h => (lt_irrefl 1 h).elim) c0 k0 Fin.elim0 ![⟨Fin.elim0, 2⟩]),
    (by
      let zc := ([([([0], [0])], [([0], [0])])], ([[([0], [0])]], [([0], [0])]),
        ([[([0], [0])]], [([0], [0])]))
      have hzc : circuitBootKeyResidues (zCBK 2) = zc :=
        Prod.ext (by decide +kernel) (Prod.ext (by decide +kernel) (by decide +kernel))
      have hzk : lweKSKResidues (zksk 2) = [[([0], 0)]] := by decide +kernel
      refine (by decide +kernel : tfheSignedLtPhaseResidues 1 2 2 zp zc [[([0], 0)]] [1]
        [([1], 0)] [([0], 1)] = 0).symm.trans ?_
      simpa only [hzc, hzk, a1, b1, show (2 : ZMod 2) = 0 by decide, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, lweCtResidues, polyResidues, ZMod.val_one, ZMod.val_zero] using
        tfheSignedLtPhaseResidues_eq (B := 2) zp (fun _ _ _ _ _ _ h _ => absurd h (by decide))
          (zCBK 2) (zksk 2) ![1] ![⟨![1], 0⟩] ![⟨![0], 1⟩]),
    (by decide +kernel : tfheSignedSignBitPhaseResidues 1 6 2 zp (circuitBootKeyResidues (zCBK 6))
        (lweKSKResidues (zksk 6)) [1] [([1], 2)] = 0).symm.trans
      (tfheSignedSignBitPhaseResidues_eq zp (fun _ _ _ _ _ _ h _ => by omega)
        (zCBK 6) (zksk 6) ![1] (a1 6))⟩

-- Isolated `2 * B ≤ q` (`d = 2, B = 2, q = 2`) and `SignBit` `B = 1` even-`q` (`d = 1, q = 6`)
-- boundaries, each linked to `*_eq`.
private example :
    let c2 : CircuitBootKey 1 2 2 1 1 := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩,
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let k2 : LWEKeySwitchKey 2 1 2 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    let k6 : LWEKeySwitchKey 1 1 6 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    0 = ((tfheSignedLt 2 1 1 1 1 1 c2 k2 ![⟨![1], 0⟩] ![⟨![0], 1⟩]).phase ![1]).val ∧
    ([0], 3) = lweCtResidues (tfheSignedSignBit 1 1 1 1 1 1 (zCBK 6) k6 ![⟨![1], 2⟩]) := by
  intro c2 k2 k6
  let zp : TFHECircuitBootParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  refine ⟨?_, (by decide +kernel : tfheSignedSignBitResidues 1 6 1 zp
      (circuitBootKeyResidues (zCBK 6)) (lweKSKResidues k6) [([1], 2)] = ([0], 3)).symm.trans
    (tfheSignedSignBitResidues_eq zp (fun _ _ _ _ _ h => by omega) (zCBK 6) k6 ![⟨![1], 2⟩])⟩
  have h1 := tfheSignedLtPhaseResidues_eq (B := 2) zp
    (fun _ _ _ _ _ _ _ h => absurd h (by decide)) c2 k2 ![1] ![⟨![1], 0⟩] ![⟨![0], 1⟩]
  exact (by decide +kernel : tfheSignedLtPhaseResidues 2 2 2 zp
      (circuitBootKeyResidues c2) (lweKSKResidues k2) [1] [([1], 0)] [([0], 1)] = 0).symm.trans h1

private def q6CBK (d : ℕ) : CircuitBootKey 1 d 6 1 1 :=
  ⟨fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩,
   ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 1⟩⟩⟩⟩
private def q6KSK (d : ℕ) : LWEKeySwitchKey d 1 6 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
private def q6Par : TFHECircuitBootParams := ⟨1, 1, 2, 1, 1, 1, 1, 1⟩

private theorem q6_constSign_coeffs (d : ℕ) (c : ZMod 6) (hc : c.val = 1) :
    polyResidues (testPoly (constSignLUT d 6 c)).coeffs = List.replicate d 1 :=
  List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
    have hjd : j < d := by simpa [polyResidues] using hj
    simp [polyResidues, coeffs_testPoly, constSignLUT, hjd,
      Nat.mod_eq_of_lt (by omega : j < 2 * d), hc]

private theorem q6_cb_eq (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) :
    rgswResidues (circuitBootstrap 1 2 1 1 (q6CBK d) ⟨![0], if d = 1 then 5 else 1⟩) =
      ([(List.replicate d 0, List.replicate d 0)],
       [(List.replicate d 0, 2 :: List.replicate (d - 1) 0)]) := by
  have hinv : (2 : ZMod 6)⁻¹ = 1 := congrArg Int.cast (by decide +kernel : (Nat.xgcd 2 6).1 = 1)
  have : NeZero (2 * d) := ⟨by rcases hd with rfl | rfl <;> decide⟩
  have hms : lweModSwitch (2 * d) (⟨![0], ((if d = 1 then 5 else 1 : ℕ) : ZMod 6)⟩ :
      LWECiphertext 1 6) = ⟨![0], ((if d = 1 then 0 else 1 : ℕ) : ZMod (2 * d))⟩ :=
    lweCtResidues_injective (by
      rw [← lweModSwitchResidues_eq]
      rcases hd with rfl | rfl <;> decide)
  let e := sampleExtract (blindRotate 1 (q6CBK d).bk ![0]
    ((if d = 1 then 0 else 1 : ℕ) : ZMod (2 * d)) (testPoly (constSignLUT d 6 1)))
  have hse : lweCtResidues e = (List.replicate d 0, 1) := by
    rw [← sampleExtractResidues_eq, ← blindRotateResidues_eq,
      q6_constSign_coeffs d 1 (by decide)]
    rcases hd with rfl | rfl <;> decide
  have hrow : lweCtResidues (⟨e.mask, e.body + 1⟩ : LWECiphertext d 6) =
      (List.replicate d 0, 2) :=
    Prod.ext (congrArg Prod.fst hse : polyResidues e.mask = List.replicate d 0) (by
      change (e.body + (1 : ZMod 6)).val = 2
      rw [ZMod.val_add, show e.body.val = 1 from congrArg Prod.snd hse]
      decide)
  unfold circuitBootstrap
  rw [show (if d = 1 then (5 : ZMod 6) else 1) = ((if d = 1 then 5 else 1 : ℕ) : ZMod 6) by
    rcases hd with rfl | rfl <;> decide, hms, Prod.ext_iff]
  simp only [hinv, one_mul, mul_one]
  constructor <;> refine List.ext_getElem (by simp [rgswResidues]) fun j hj _ => ?_ <;>
  · obtain rfl : j = 0 := by simpa [rgswResidues] using hj
    simp only [rgswResidues, List.getElem_ofFn, List.getElem_singleton, pow_zero]
    rw [← privFuncKeySwitchResidues_eq 2 (fun _ _ _ => by decide)]
    change privFuncKeySwitchResidues d 6 2 1 _ (lweCtResidues ⟨e.mask, e.body + 1⟩) = _
    rw [hrow]
    rcases hd with rfl | rfl <;> decide

private theorem q6_pbs_eq (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (B b ms out : ℕ) (g : ℕ → ℕ) (hi lo : List ℕ)
    (hb : b < 6) (hms : ms = 0 ∨ ms = 1) (hout : out < 6) (hsgnOk : d = 2 ∨ ms = 1)
    (hhi : polyResidues (testPoly (negacyclicHi d 6 (radixLUT (2 * B) d 6 g))).coeffs = hi)
    (hlo : polyResidues (testPoly (negacyclicLo d 6 (radixLUT (2 * B) d 6 g))).coeffs = lo)
    (hmsR : lweModSwitchResidues 6 (2 * d) ([0], b) = ([0], ms))
    (hresR : lweKeySwitchResidues d 1 6 1 1 (lweKSKResidues (q6KSK d))
      (sampleExtractResidues d 6 (blindRotateAccResidues d 6 1 1 (bkResidues (q6CBK d).bk) [0] ms
        (rgswCMuxResidues d 6 1 1
          ([(List.replicate d 0, List.replicate d 0)],
           [(List.replicate d 0, 2 :: List.replicate (d - 1) 0)])
          (List.replicate d 0, hi) (List.replicate d 0, lo)))) = ([0], out)) :
    fullDomainPBS 1 1 2 1 1 (q6CBK d) (q6KSK d) (radixLUT (2 * B) d 6 g) ⟨![0], b⟩ =
      ⟨![0], out⟩ := by
  have : NeZero (2 * d) := ⟨by rcases hd with rfl | rfl <;> decide⟩
  have hms_eq : lweModSwitch (2 * d) (⟨![0], b⟩ : LWECiphertext 1 6) = ⟨![0], ms⟩ :=
    lweCtResidues_injective (by
      rw [← lweModSwitchResidues_eq (q' := 2 * d),
        show lweCtResidues (⟨![0], b⟩ : LWECiphertext 1 6) = ([0], b)
          by simp [lweCtResidues, polyResidues, ZMod.val_natCast_of_lt hb], hmsR]
      rcases hd with rfl | rfl <;> rcases hms with rfl | rfl <;> decide)
  have hsgn_eq : lweKeySwitch 1 (q6KSK d) (sampleExtract (blindRotate 1 (q6CBK d).bk ![0] ms
      (testPoly (constSignLUT d 6 ((6 / 4 : ℕ) : ZMod 6))))) =
      ⟨![0], ((if d = 1 then 5 else 1 : ℕ) : ZMod 6)⟩ :=
    lweCtResidues_injective (by
      rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq (q := 6), ← blindRotateResidues_eq,
        q6_constSign_coeffs d ((6 / 4 : ℕ) : ZMod 6) (by decide)]
      rcases hd with rfl | rfl <;> rcases hms with rfl | rfl <;>
        first | decide | simp at hsgnOk)
  refine lweCtResidues_injective (Eq.trans (b := ([0], out)) ?_
    (Eq.symm (by simp [lweCtResidues, polyResidues, ZMod.val_natCast_of_lt hout])))
  unfold fullDomainPBS
  simp only [hms_eq, hsgn_eq, show ((if d = 1 then 5 else 1 : ℕ) : ZMod 6) = if d = 1 then 5 else 1
    by rcases hd with rfl | rfl <;> decide]
  rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateAccResidues_eq,
    ← rgswCMuxResidues_eq, q6_cb_eq d hd,
    show ctResidues ⟨0, testPoly (negacyclicHi d 6 (radixLUT (2 * B) d 6 g))⟩ =
      (List.replicate d 0, hi) from Prod.ext polyResidues_zero hhi,
    show ctResidues ⟨0, testPoly (negacyclicLo d 6 (radixLUT (2 * B) d 6 g))⟩ =
      (List.replicate d 0, lo) from Prod.ext polyResidues_zero hlo]
  convert hresR using 4
  · simp [polyResidues]
  · rcases hd with rfl | rfl <;> rcases hms with rfl | rfl <;> decide

private theorem q6_ct_add (a b : ZMod 6) : (⟨![0], a⟩ : LWECiphertext 1 6) + ⟨![0], b⟩ =
    ⟨![0], a + b⟩ := LWECiphertext.ext (funext fun i => by simp [Fin.eq_zero i]) rfl
private theorem q6_ct_sub (a b : ZMod 6) : (⟨![0], a⟩ : LWECiphertext 1 6) - ⟨![0], b⟩ =
    ⟨![0], a - b⟩ := LWECiphertext.ext (funext fun i => by simp [Fin.eq_zero i]) rfl
private theorem q6_ct_zero (a : ZMod 6) : (⟨0, a⟩ : LWECiphertext 1 6) = ⟨![0], a⟩ :=
  LWECiphertext.ext (funext fun i => by simp [Fin.eq_zero i]) rfl

private theorem q6_d2_pbs (b ms out : ℕ) (g : ℕ → ℕ) (hi lo : List ℕ) (hms : ms = 0 ∨ ms = 1)
    (hb : b < 6 := by decide) (hout : out < 6 := by decide)
    (hhi : polyResidues (testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 g))).coeffs = hi := by decide)
    (hlo : polyResidues (testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 g))).coeffs = lo := by decide)
    (hmsR : lweModSwitchResidues 6 4 ([0], b) = ([0], ms) := by decide)
    (hresR : lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues (q6KSK 2))
      (sampleExtractResidues 2 6 (blindRotateAccResidues 2 6 1 1 (bkResidues (q6CBK 2).bk) [0] ms
        (rgswCMuxResidues 2 6 1 1 ([(List.replicate 2 0, List.replicate 2 0)],
          [(List.replicate 2 0, 2 :: List.replicate 1 0)])
          (List.replicate 2 0, hi) (List.replicate 2 0, lo)))) = ([0], out) := by decide) :
    fullDomainPBS 1 1 2 1 1 (q6CBK 2) (q6KSK 2) (radixLUT 4 2 6 g) ⟨![0], b⟩ = ⟨![0], out⟩ :=
  q6_pbs_eq 2 (.inr rfl) 2 b ms out g hi lo hb hms hout (.inl rfl) hhi hlo hmsR hresR

private abbrev q6cR (d : ℕ) := circuitBootKeyResidues (q6CBK d)
private abbrev q6kR (d : ℕ) := lweKSKResidues (q6KSK d)

-- Concrete `0 < q` separation (`k = k' = 1`, `q = 0`) and `Odd q` separations (`q = 6`, `d = 2`,
-- `n = 1`, `B = 2`) for `SignBit` and `Extend` (core + phase).
private example :
    let zksk : LWEKeySwitchKey 1 1 0 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    tfheSignedExtendPhaseResidues 1 0 2 q6Par 1 (circuitBootKeyResidues (zCBK 0))
        (lweKSKResidues zksk) [1] [([1], 0)] ≠ List.ofFn (fun i =>
      (((tfheSignedExtend (k' := 1) 2 1 1 2 1 1 (zCBK 0) zksk le_rfl ![⟨![1], 0⟩]).get i).phase
        ![1]).val) ∧
    tfheSignedSignBitResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [([0], 0)] ≠
      lweCtResidues (tfheSignedSignBit 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩]) ∧
    tfheSignedSignBitPhaseResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [0] [([0], 0)] ≠
      ((tfheSignedSignBit 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩]).phase ![0]).val ∧
    tfheSignedExtendResidues 2 6 2 q6Par 2 (q6cR 2) (q6kR 2) [([0], 0)] ≠ List.ofFn (fun i =>
      lweCtResidues ((tfheSignedExtend (k' := 2) 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2)
        (by decide) ![⟨![0], 0⟩]).get i)) ∧
    tfheSignedExtendPhaseResidues 2 6 2 q6Par 2 (q6cR 2) (q6kR 2) [0] [([0], 0)] ≠
      List.ofFn (fun i => (((tfheSignedExtend (k' := 2) 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2)
        (by decide) ![⟨![0], 0⟩]).get i).phase ![0]).val) := by
  have hsgn := q6_d2_pbs 0 0 1 (fun u => if 1 ≤ u then 1 else 0) [5, 5] [0, 1] (.inl rfl)
  rw [Nat.cast_zero] at hsgn
  have hv1 : (1 : ZMod 6).val = 1 := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [tfheSignedExtend, Vector.get_ofFn, LWECiphertext.phase] using
      congrArg (·.headD 9) ((by decide : _ = [0]).symm.trans h)
  · simpa [tfheSignedSignBit, materializeLWECt_eq, hsgn, lweCtResidues, hv1] using
      congrArg Prod.snd ((by decide : _ = ([0], 5)).symm.trans h)
  · simpa [tfheSignedSignBit, materializeLWECt_eq, hsgn, LWECiphertext.phase, hv1] using
      (by decide : _ = 5).symm.trans h
  · simpa [tfheSignedExtend, Vector.get_ofFn, materializeLWECt_eq, hsgn, lweCtResidues, hv1] using
      congrArg (fun l => (l.getD 1 ([], 0)).2)
        ((by decide : _ = [([0], 0), ([0], 5)]).symm.trans h)
  · simpa [tfheSignedExtend, Vector.get_ofFn, materializeLWECt_eq, hsgn, LWECiphertext.phase, hv1]
      using congrArg (·.getD 1 9) ((by decide : _ = [0, 5]).symm.trans h)

-- Concrete `Odd q` separations at `q = 6`, `d = 2`, `n = 1`, `B = 2` for `Lt` and `Neg`.
private example :
    let nA : Fin 2 → LWECiphertext 1 6 := ![⟨![0], 2⟩, ⟨![0], 0⟩]
    tfheSignedLtResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [([0], 0)] [([0], 2)] ≠
      lweCtResidues (tfheSignedLt 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 2⟩]) ∧
    tfheSignedLtPhaseResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [0] [([0], 0)] [([0], 2)] ≠
      ((tfheSignedLt 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 2⟩]).phase ![0]).val ∧
    tfheSignedNegResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [([0], 2), ([0], 0)] ≠ List.ofFn (fun i =>
      lweCtResidues ((tfheSignedNeg 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) nA).get i)) ∧
    tfheSignedNegPhaseResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [0] [([0], 2), ([0], 0)] ≠
      List.ofFn (fun i => (((tfheSignedNeg 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) nA).get i).phase
        ![0]).val) := by
  have pM2 := q6_d2_pbs 2 1 5 (· % 2) [0, 5] [0, 1] (.inr rfl)
  have pD0 := q6_d2_pbs 0 0 1 (· / 2) [5, 5] [0, 0] (.inl rfl)
  have pD1 := q6_d2_pbs 1 1 1 (· / 2) [5, 5] [0, 0] (.inr rfl)
  have pFa := q6_d2_pbs 0 0 5 (fun u => (u + 1) % 2) [5, 0] [1, 0] (.inl rfl)
  have pFb := q6_d2_pbs 2 1 0 (fun u => (u + 1) % 2) [5, 0] [1, 0] (.inr rfl)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at pM2 pD0 pD1 pFa pFb
  have hlt : tfheSignedLt 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 2⟩] =
      ⟨![0], 0⟩ := by
    simp only [tfheSignedLt, tfheRadixLt, tfheRadixSub, tfheRadixAdd, materializeLWECt_eq,
      negateLimb, lweConst, Fin.snoc_zero, Fin.isValue, Vector.get_ofFn, Matrix.cons_val_zero,
      Fin.last_zero, show (2 * 2 : ℕ) = 4 by decide, show (2 - 1 : ℕ) = 1 by decide,
      show (6 / 4 : ℕ) = 1 by decide, Nat.mul_one, Nat.cast_one, q6_ct_zero, pFa, pFb,
      q6_ct_sub, q6_ct_add, show (1 : ZMod 6) - 0 = 1 by decide,
      show (5 : ZMod 6) + 1 + 1 = 1 by decide, pD1, sub_self]
  have hneg : ((tfheSignedNeg 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 2⟩, ⟨![0], 0⟩]).get 1) =
      ⟨![0], 5⟩ := by
    change (tfheSignedNeg 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 2⟩, ⟨![0], 0⟩]).get
      (Fin.last 1) = ⟨![0], 5⟩
    simp only [tfheSignedNeg, tfheRadixSub, tfheRadixAdd, materializeLWECt_eq, negateLimb,
      lweConst, Vector.get_ofFn, show (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (Fin.last 1 : Fin 2) = 1 from rfl, Fin.isValue,
      Fin.init_def, Matrix.cons_val_zero, Matrix.cons_val_one, q6_ct_zero, q6_ct_sub, q6_ct_add,
      show (2 * 2 : ℕ) = 4 by decide, show (2 - 1 : ℕ) = 1 by decide,
      show (6 / 4 : ℕ) = 1 by decide, Nat.mul_one, Nat.cast_zero, Nat.cast_one, zero_add,
      show (1 : ZMod 6) - 2 + 1 = 0 by decide, show (1 : ZMod 6) - 0 + 1 = 2 by decide, pD0, pM2]
    exact Fin.snoc_last _ _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [hlt, lweCtResidues] using
      congrArg Prod.snd ((by decide +kernel : _ = ([0], 2)).symm.trans h)
  · simpa [hlt, LWECiphertext.phase] using (by decide +kernel : _ = 2).symm.trans h
  · have h2 := congrArg (fun l => (l.getD 1 ([], 0)).2)
      ((by decide +kernel : _ = [([0], 0), ([0], 0)]).symm.trans h)
    simp [hneg, lweCtResidues, show (5 : ZMod 6).val = 5 by decide] at h2
  · have h2 := congrArg (·.getD 1 9) ((by decide +kernel : _ = [0, 0]).symm.trans h)
    simp [hneg, LWECiphertext.phase, show (5 : ZMod 6).val = 5 by decide] at h2

-- Concrete `Odd q` separations at `q = 6`, `d = 2`, `n = 1`, `B = 2` for `Add` and `Sub`.
private example :
    tfheSignedAddResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [([0], 0)] [([0], 0)] ≠
      (let r := tfheSignedAdd 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 0⟩]
       (List.ofFn (fun i => lweCtResidues (r.1.get i)), lweCtResidues r.2)) ∧
    tfheSignedAddPhaseResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [0] [([0], 0)] [([0], 0)] ≠
      (let r := tfheSignedAdd 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 0⟩]
       (List.ofFn (fun i => ((r.1.get i).phase ![0]).val), (r.2.phase ![0]).val)) ∧
    tfheSignedSubResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [([0], 0)] [([0], 2)] ≠
      (let r := tfheSignedSub 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
       (List.ofFn (fun i => lweCtResidues (r.1.get i)), lweCtResidues r.2)) ∧
    tfheSignedSubPhaseResidues 2 6 2 q6Par (q6cR 2) (q6kR 2) [0] [([0], 0)] [([0], 2)] ≠
      (let r := tfheSignedSub 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
       (List.ofFn (fun i => ((r.1.get i).phase ![0]).val), (r.2.phase ![0]).val)) := by
  have pS0 := q6_d2_pbs 0 0 1 (fun u => if 1 ≤ u then 1 else 0) [5, 5] [0, 1] (.inl rfl)
  have pS2 := q6_d2_pbs 2 1 5 (fun u => if 1 ≤ u then 1 else 0) [5, 5] [0, 1] (.inr rfl)
  have pM0 := q6_d2_pbs 0 0 0 (· % 2) [0, 5] [0, 1] (.inl rfl)
  have pSa2 := q6_d2_pbs 2 1 0 (fun u => if u = 0 ∨ u = 2 then 1 else 0) [5, 0] [1, 0] (.inr rfl)
  have pDi0 := q6_d2_pbs 0 0 0 (fun u => if u = 1 then 1 else 0) [0, 0] [0, 1] (.inl rfl)
  have pDi2 := q6_d2_pbs 2 1 2 (fun u => if u = 1 then 1 else 0) [0, 0] [0, 1] (.inr rfl)
  have pOv2 := q6_d2_pbs 2 1 0 (fun u => if u = 2 then 1 else 0) [5, 0] [0, 0] (.inr rfl)
  simp only [Nat.cast_zero, Nat.cast_ofNat] at pS0 pS2 pM0 pSa2 pDi0 pDi2 pOv2
  have hadd : (tfheSignedAdd 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 0⟩]).2 =
      ⟨![0], 0⟩ := by
    simp only [tfheSignedAdd, tfheRadixAdd, tfheSignedSignBit, materializeLWECt_eq, lweConst,
      Vector.get_ofFn, Fin.isValue, Fin.last_zero, Fin.snoc_zero, Matrix.cons_val_zero, q6_ct_zero,
      q6_ct_add, show (2 * 2 : ℕ) = 4 by decide, Nat.zero_mul, Nat.cast_zero, Nat.cast_one,
      add_zero, zero_add, pS0, pM0, show (1 : ZMod 6) + 1 = 2 by decide, pSa2, pDi2, pOv2]
  have hsub : (tfheSignedSub 2 1 1 2 1 1 (q6CBK 2) (q6KSK 2) ![⟨![0], 0⟩] ![⟨![0], 2⟩]).2 =
      ⟨![0], 0⟩ := by
    simp only [tfheSignedSub, tfheRadixSub, tfheRadixAdd, tfheSignedSignBit, materializeLWECt_eq,
      negateLimb, lweConst, Vector.get_ofFn, Fin.isValue, Fin.last_zero, Fin.snoc_zero,
      Matrix.cons_val_zero, q6_ct_zero, q6_ct_sub, q6_ct_add, show (2 * 2 : ℕ) = 4 by decide,
      show (2 - 1 : ℕ) = 1 by decide, show (2 / 2 : ℕ) = 1 by decide, Nat.mul_one, Nat.cast_one,
      zero_add, show (1 : ZMod 6) - 2 + 1 = 0 by decide, pS0, pS2, pM0,
      show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) + 5 = 0 by decide, pDi0, pDi2, pOv2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h2 := congrArg (Prod.snd ∘ Prod.snd)
      ((by decide +kernel : _ = ([([0], 0)], ([0], 5))).symm.trans h)
    simp [hadd, lweCtResidues] at h2
  · simpa [hadd, LWECiphertext.phase] using
      congrArg Prod.snd ((by decide +kernel : _ = ([0], 5)).symm.trans h)
  · have h2 := congrArg (Prod.snd ∘ Prod.snd)
      ((by decide +kernel : _ = ([([0], 0)], ([0], 5))).symm.trans h)
    simp [hsub, lweCtResidues] at h2
  · simpa [hsub, LWECiphertext.phase] using
      congrArg Prod.snd ((by decide +kernel : _ = ([0], 5)).symm.trans h)

-- Concrete `B = 1`, `d = 1`, `q = 6`, `n = 1`, `k = 1` separation for `Lt` and `LtPhase`.
private example :
    tfheSignedLtResidues 1 6 1 q6Par (q6cR 1) (q6kR 1) [([0], 0)] [([0], 0)] ≠
      lweCtResidues (tfheSignedLt 1 1 1 2 1 1 (q6CBK 1) (q6KSK 1) ![⟨![0], 0⟩] ![⟨![0], 0⟩]) ∧
    tfheSignedLtPhaseResidues 1 6 1 q6Par (q6cR 1) (q6kR 1) [0] [([0], 0)] [([0], 0)] ≠
      ((tfheSignedLt 1 1 1 2 1 1 (q6CBK 1) (q6KSK 1) ![⟨![0], 0⟩] ![⟨![0], 0⟩]).phase
        ![0]).val := by
  have pM0 : fullDomainPBS 1 1 2 1 1 (q6CBK 1) (q6KSK 1) (radixLUT 2 1 6 (· % 1)) ⟨![0], 0⟩ =
      ⟨![0], 0⟩ := by
    rw [show radixLUT 2 1 6 (· % 1) = fun _ => 0 from funext fun _ => by
      simp [radixLUT, Nat.mod_one], fullDomainPBS_zero_lut]
    exact q6_ct_zero 0
  have pD3 := q6_pbs_eq 1 (Or.inl rfl) 1 3 1 1 (· / 1) [3] [0]
    (by decide) (Or.inr rfl) (by decide) (.inr rfl) (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.cast_one, show (2 * 1 : ℕ) = 2 by decide] at pD3
  have hlt : tfheSignedLt 1 1 1 2 1 1 (q6CBK 1) (q6KSK 1) ![⟨![0], 0⟩] ![⟨![0], 0⟩] =
      ⟨![0], 2⟩ := by
    simp only [tfheSignedLt, tfheRadixLt, tfheRadixSub, tfheRadixAdd, materializeLWECt_eq,
      negateLimb, lweConst, Fin.snoc_zero, Fin.isValue, Vector.get_ofFn, Matrix.cons_val_zero,
      Fin.last_zero, show (2 * 1 : ℕ) = 2 by decide, show (1 - 1 : ℕ) = 0 by decide,
      show (1 / 2 : ℕ) = 0 by decide, show (6 / 2 : ℕ) = 3 by decide, Nat.zero_mul, Nat.cast_zero,
      q6_ct_zero, pM0, q6_ct_add, one_mul, add_zero, sub_self, zero_add, pD3, q6_ct_sub]
    exact LWECiphertext.ext rfl (by decide)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [hlt, lweCtResidues, show (2 : ZMod 6).val = 2 by decide] using
      congrArg Prod.snd ((by decide +kernel : _ = ([0], 0)).symm.trans h)
  · simpa [hlt, LWECiphertext.phase, show (2 : ZMod 6).val = 2 by decide] using
      (by decide +kernel : _ = 0).symm.trans h

end Cslib.Crypto.RLWE.TFHE
