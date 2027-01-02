/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Crypto.Computational.RLWE.Compare.Native
public import CslibFrontier.Init

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for BFV Homomorphic Comparison

Provides full-input polynomial-time native `List ℕ` realizations, exact agreement lemmas with
`CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean`, and uniform `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` witnesses for BFV homomorphic exponentiation, equality,
selection, odd-power polynomial summation, sign, and strict half-range less-than over
`R_q = ℤ_q[X] / (X^d + 1)` (background: [Brakerski2012], [FanVercauteren2012],
[SmartVercauteren2014]):

1. **Native BFV comparison operations** (`bfvPowResidues`, `bfvEqResidues`, `bfvSelectResidues`,
   `bfvOddSumResidues`, `bfvSignResidues`, `bfvLtResidues`): instantiate the shared combinators of
   `CslibFrontier/Crypto/Computational/RLWE/Compare/Native.lean` with `bfvMulResidues`, the
   trivial BFV unit ciphertext
   `bfvTrivialCtResidues d t q [1]`, and unsigned scalar scaling
   `Int.ofNat`.
2. **Exact agreement lemmas**: prove unconditional agreement for `bfvPowResidues`,
   `bfvSelectResidues`, `bfvOddSumResidues`, and `bfvSignResidues` (for all `d, t, q, b, ℓ : ℕ`,
   including `q = 0`), and `q = 0`-guarded agreement for `bfvEqResidues`
   (`d ≠ 0 → t = 2 → 0 < q`) and `bfvLtResidues` (`d ≠ 0 → 3 ≤ t → signPolyCoeff t 0 ≠ 0 → 0 < q`).
3. **Uniform polynomial-time certificates**: `@[fun_prop]` `ComputableInPolyTime` theorems reusing
   `relinResidues_bounds` (with no contravariant `hmul_bd` premise on public theorems).

## Scope

`d` is unary in all six operations; `n` is binary in `bfvPowResidues` and unary in
`bfvOddSumResidues` (which folds over `n` terms); `t` is binary in `bfvPowResidues`,
`bfvEqResidues`, `bfvSelectResidues`, and `bfvOddSumResidues`, and unary in `bfvSignResidues` and
`bfvLtResidues` (matching `signPolyCoeffResidues`). Noise bounds, decryption correctness, and SIMD
batching live in `CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean`.

No `CslibFrontierResults/` entry is claimed by this module alone; its operations are consumed by
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/EndToEndNative.lean` and registered in
`CslibFrontierResults.Entries.PackedFHEEndToEndNative` (`packed-fhe-end-to-end-native`).

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvPowResidues`, `Cslib.Crypto.RLWE.BFV.bfvEqResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvSelectResidues`, `Cslib.Crypto.RLWE.BFV.bfvOddSumResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvSignResidues`, `Cslib.Crypto.RLWE.BFV.bfvLtResidues`: native BFV
  comparison operations.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvPowResidues_eq`, `Cslib.Crypto.RLWE.BFV.bfvEqResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvSelectResidues_eq`, `Cslib.Crypto.RLWE.BFV.bfvOddSumResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvSignResidues_eq`, `Cslib.Crypto.RLWE.BFV.bfvLtResidues_eq`: exact
  agreement with `CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean` (unconditional for
  `Pow`, `Select`, `OddSum`, `Sign`; `q = 0` guards for `Eq` and `Lt`).
* `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvPowResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEqResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvSelectResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvOddSumResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvSignResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvLtResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, LNCS 7417, pp. 868–886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open Turing.MultiTapeTM

/-! ### 1. Native BFV Comparison Operations -/

/-- Native BFV binary square-and-multiply exponentiation over `encCtResidues`. -/
@[expose] def bfvPowResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (n : ℕ) : List ℕ × List ℕ :=
  ctPowWithResidues d q (bfvTrivialCtResidues d t q [1])
    (bfvMulResidues d t q b ℓ rlk) ct n

/-- Native BFV homomorphic equality `1 - (ctA - ctB) ^ (t - 1)`. -/
@[expose] def bfvEqResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctEqWithResidues d q (bfvTrivialCtResidues d t q [1])
    (bfvMulResidues d t q b ℓ rlk) t ctA ctB

/-- Native BFV homomorphic selection `ctY + ctC * (ctX - ctY)`. -/
@[expose] def bfvSelectResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ctC ctX ctY : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctSelectWithResidues q (bfvMulResidues d t q b ℓ rlk) ctC ctX ctY

/-- Native BFV odd-power polynomial sum scaled by unsigned representatives `Int.ofNat`. -/
@[expose] def bfvOddSumResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (c : ℕ → ℕ) (ct : List ℕ × List ℕ) (n : ℕ) : List ℕ × List ℕ :=
  ctOddSumWithResidues d q (bfvTrivialCtResidues d t q [1])
    (bfvMulResidues d t q b ℓ rlk) (fun k => Int.ofNat (c k)) ct n

/-- Native BFV homomorphic sign evaluation over `encCtResidues`. -/
@[expose] def bfvSignResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctSignWithResidues d q (bfvTrivialCtResidues d t q [1])
    (bfvMulResidues d t q b ℓ rlk) t Int.ofNat ct

/-- Native BFV homomorphic half-range strict less-than evaluation over `encCtResidues`. -/
@[expose] def bfvLtResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ctA ctB : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctLtWithResidues d q (bfvTrivialCtResidues d t q [1])
    (bfvMulResidues d t q b ℓ rlk) t Int.ofNat ctA ctB

/-! ### 2. Exact Agreement Lemmas -/

private theorem bfvPow_step {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (k : ℕ) (hk : 2 ≤ k) :
    bfvPow t b ℓ rlk ct k =
      if k % 2 = 0 then
        materializeCiphertext (mul t b ℓ rlk (bfvPow t b ℓ rlk ct (k / 2))
          (bfvPow t b ℓ rlk ct (k / 2)))
      else
        materializeCiphertext (mul t b ℓ rlk
          (materializeCiphertext (mul t b ℓ rlk (bfvPow t b ℓ rlk ct (k / 2))
            (bfvPow t b ℓ rlk ct (k / 2)))) ct) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bfvPow]

/-- `bfvPowResidues` agrees with `BFV.bfvPow` unconditionally for all `d, t, q, b, ℓ, n : ℕ`. -/
theorem bfvPowResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) (n : ℕ) :
    bfvPowResidues d t q b ℓ (kskResidues rlk) (ctResidues ct) n =
      ctResidues (bfvPow t b ℓ rlk ct n) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hmul0 : ∀ a c : List ℕ × List ℕ, bfvMulResidues 0 t q b ℓ (kskResidues rlk) a c =
        ([], []) := fun _ _ => by
      simp [bfvMulResidues, relinResidues, keySwitchResidues, keySwitchWithResidues,
        negacyclicMulResidues, padResidues, polyDecompResidues, negacyclicInnerResidues]
      rfl
    simp [bfvPowResidues, ctPowWithResidues_d0 q _ hmul0, bfvTrivialCtResidues,
      ctResidues, polyResidues]
  · have hone : bfvTrivialCtResidues d t q [1] =
        ctResidues (trivialCt (q := q) t (plainLift (1 : Negacyclic (ZMod t) d))) := by
      rw [ctResidues_trivialCt_one hd0]
      cases d with
      | zero => exact absurd rfl hd0
      | succ d =>
        refine Prod.ext rfl (List.ext_getElem (by simp [bfvTrivialCtResidues]) fun i _ _ => ?_)
        cases i with
        | zero =>
          simp only [bfvTrivialCtResidues, List.getElem_map, List.getElem_range,
            List.getElem_cons_zero, List.getD_cons_zero]
          cases t with
          | zero => simp
          | succ t =>
            cases t with
            | zero => simp
            | succ t =>
              rw [Nat.mod_eq_of_lt (show 1 < t + 2 by omega), mul_one, mul_one,
                ← Int.natCast_emod, Int.toNat_natCast]
        | succ i => simp [bfvTrivialCtResidues]
    exact ctPowWithResidues_eq_of_rec
      (bfvTrivialCtResidues d t q [1])
      (trivialCt t (plainLift (1 : Negacyclic (ZMod t) d)))
      (bfvMulResidues d t q b ℓ (kskResidues rlk))
      (fun c₁ c₂ => materializeCiphertext (mul t b ℓ rlk c₁ c₂))
      (bfvPow t b ℓ rlk ct) ct n hone
      (fun _ _ c₁ c₂ => by rw [bfvMulResidues_eq, materializeCiphertext_eq])
      (fun _ hqz c₁ c₂ => by
        subst hqz
        rw [materializeCiphertext_eq, bfvMul_zero_q0])
      (by rw [bfvPow]) (by rw [bfvPow]) (bfvPow_step rlk ct)

private theorem bfvPow_q0_eq_zero {d t b ℓ : ℕ} (rlk : KeySwitchKey d 0 ℓ)
    (ct : Ciphertext d 0) (k : ℕ) (hk : 2 ≤ k) : bfvPow t b ℓ rlk ct k = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  rw [hm, bfvPow]
  dsimp only
  split_ifs <;> rw [materializeCiphertext_eq, bfvMul_zero_q0]

/-- `bfvEqResidues` agrees with `BFV.bfvEq` whenever `d ≠ 0 → t = 2 → 0 < q`. -/
theorem bfvEqResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ctA ctB : Ciphertext d q)
    (hq : d ≠ 0 → t = 2 → 0 < q) :
    bfvEqResidues d t q b ℓ (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
      ctResidues (bfvEq t b ℓ rlk ctA ctB) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bfvEqResidues, ctEqWithResidues, ctSubResidues, subResidues, ctResidues, polyResidues,
      ctPowWithResidues, bfvTrivialCtResidues]
  · by_cases hqz : q = 0
    · subst hqz
      have htne2 : t ≠ 2 := fun h => absurd (hq hd0 h) (by omega)
      have hone0 : bfvTrivialCtResidues d t 0 [1] =
          (List.replicate d 0, List.replicate d 0) :=
        Prod.ext rfl (List.ext_getElem (by simp [bfvTrivialCtResidues]) fun _ _ _ => by
          simp [bfvTrivialCtResidues])
      have htriv0 : trivialCt t (plainLift (1 : Negacyclic (ZMod t) d)) = (0 : Ciphertext d 0) := by
        ext i <;> simp [trivialCt, delta]
      have hsub0 (l : List ℕ) (hl : l.length = d) :
          subResidues 0 (List.replicate d 0) l = List.replicate d 0 := by
        rw [← hl]
        exact List.ext_getElem (by simp [subResidues]) fun i hi _ => by
          simp [subResidues]
      dsimp only [bfvEqResidues, ctEqWithResidues, bfvEq]
      rw [hone0, materializeCiphertext_eq, htriv0]
      rcases (show t = 0 ∨ t = 1 ∨ 3 ≤ t by omega) with rfl | rfl | ht3
      · rw [Nat.zero_sub, bfvPow.eq_1, htriv0,
          show (0 : Ciphertext d 0) - 0 = 0 from Ciphertext.ext (sub_self _) (sub_self _),
          ctResidues_zero]
        simp only [ctPowWithResidues, ↓reduceIte, ctSubResidues]
        exact Prod.ext (hsub0 _ (by simp)) (hsub0 _ (by simp))
      · rw [Nat.sub_self, bfvPow.eq_1, htriv0,
          show (0 : Ciphertext d 0) - 0 = 0 from Ciphertext.ext (sub_self _) (sub_self _),
          ctResidues_zero]
        simp only [ctPowWithResidues, ↓reduceIte, ctSubResidues]
        exact Prod.ext (hsub0 _ (by simp)) (hsub0 _ (by simp))
      · rw [bfvPow_q0_eq_zero rlk _ (t - 1) (by omega),
          show (0 : Ciphertext d 0) - 0 = 0 from Ciphertext.ext (sub_self _) (sub_self _),
          ctResidues_zero]
        have hp0 : ctPowWithResidues d 0 (List.replicate d 0, List.replicate d 0)
            (bfvMulResidues d t 0 b ℓ (kskResidues rlk))
            (ctSubResidues 0 (ctResidues ctA) (ctResidues ctB)) (t - 1) =
            (List.replicate d 0, List.replicate d 0) := by
          simp [ctPowWithResidues, show t - 1 ≠ 0 by omega, show t - 1 ≠ 1 by omega]
        rw [hp0]
        simp only [ctSubResidues]
        exact Prod.ext (hsub0 _ (by simp)) (hsub0 _ (by simp))
    · let : NeZero q := ⟨hqz⟩
      have hone : bfvTrivialCtResidues d t q [1] =
          ctResidues (trivialCt (q := q) t (plainLift (1 : Negacyclic (ZMod t) d))) := by
        simpa [bfvPowResidues, ctPowWithResidues, hqz, bfvPow.eq_1] using
          bfvPowResidues_eq (t := t) (b := b) rlk ctA 0
      dsimp only [bfvEqResidues, ctEqWithResidues, bfvEq]
      rw [ctSubResidues_eq,
        show ctResidues (ctA - ctB) = ctResidues (materializeCiphertext (ctA - ctB)) by
          rw [materializeCiphertext_eq],
        show ctPowWithResidues d q _ _ _ (t - 1) =
          bfvPowResidues d t q b ℓ (kskResidues rlk) _ (t - 1) from rfl,
        bfvPowResidues_eq rlk _ (t - 1), hone, ctSubResidues_eq,
        materializeCiphertext_eq, materializeCiphertext_eq]

private theorem subResidues_q0_eq {d : ℕ} (p₁ p₂ : Negacyclic (ZMod 0) d) :
    subResidues 0 (polyResidues p₁.coeffs) (polyResidues p₂.coeffs) =
      polyResidues (Negacyclic.ofCoeffs fun i =>
        (((p₁.coeffs i).val - (p₂.coeffs i).val : ℕ) : ZMod 0)).coeffs :=
  List.ext_getElem (by simp [subResidues, polyResidues]) fun i hi _ => by
    have hid : i < d := by simpa [subResidues, polyResidues] using hi
    simp only [subResidues, polyResidues, List.getElem_map, List.getElem_zip,
      List.getElem_ofFn, Nat.cast_zero, Int.emod_zero]
    change (((p₁.coeffs ⟨i, hid⟩).val : ℤ) - ((p₂.coeffs ⟨i, hid⟩).val : ℤ)).toNat =
      (p₁.coeffs ⟨i, hid⟩).val - (p₂.coeffs ⟨i, hid⟩).val
    by_cases hle : (p₂.coeffs ⟨i, hid⟩).val ≤ (p₁.coeffs ⟨i, hid⟩).val
    · rw [← Int.ofNat_sub hle, Int.toNat_natCast]
    · rw [Int.toNat_eq_zero.mpr (by omega), Nat.sub_eq_zero_of_le (by omega)]

/-- `bfvSelectResidues` agrees with `BFV.bfvSelect` unconditionally for all `d, t, q, b, ℓ : ℕ`. -/
theorem bfvSelectResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ)
    (ctC ctX ctY : Ciphertext d q) :
    bfvSelectResidues d t q b ℓ (kskResidues rlk) (ctResidues ctC) (ctResidues ctX)
        (ctResidues ctY) = ctResidues (bfvSelect t b ℓ rlk ctC ctX ctY) := by
  by_cases hqz : q = 0
  · subst hqz
    have hm0 : bfvMulResidues d t 0 b ℓ (kskResidues rlk) (ctResidues ctC)
        (ctSubResidues 0 (ctResidues ctX) (ctResidues ctY)) =
        (List.replicate d 0, List.replicate d 0) := by
      have hsub : ctSubResidues 0 (ctResidues ctX) (ctResidues ctY) = ctResidues
          (⟨Negacyclic.ofCoeffs fun i => (((ctX.mask.coeffs i).val -
            (ctY.mask.coeffs i).val : ℕ) : ZMod 0),
            Negacyclic.ofCoeffs fun i => (((ctX.body.coeffs i).val -
              (ctY.body.coeffs i).val : ℕ) : ZMod 0)⟩ : Ciphertext d 0) :=
        Prod.ext (subResidues_q0_eq ctX.mask ctY.mask) (subResidues_q0_eq ctX.body ctY.body)
      rw [hsub, bfvMulResidues_eq, bfvMul_zero_q0, ctResidues_zero]
    have hadd0 (p : Negacyclic (ZMod 0) d) :
        addResidues 0 (polyResidues p.coeffs) (List.replicate d 0) = polyResidues p.coeffs :=
      List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => by
        simp [addResidues, polyResidues]
    dsimp only [bfvSelectResidues, ctSelectWithResidues, bfvSelect]
    rw [hm0, materializeCiphertext_eq, bfvMul_zero_q0,
      show ctY + 0 = ctY from Ciphertext.ext (add_zero _) (add_zero _)]
    exact Prod.ext (hadd0 ctY.mask) (hadd0 ctY.body)
  · let : NeZero q := ⟨hqz⟩
    dsimp only [bfvSelectResidues, ctSelectWithResidues, bfvSelect]
    rw [ctSubResidues_eq, bfvMulResidues_eq, ctAddResidues_eq, materializeCiphertext_eq,
      materializeCiphertext_eq]

/-- `bfvOddSumResidues` agrees with `BFV.bfvOddSum` unconditionally for all
`d, t, q, b, ℓ, n : ℕ`. -/
theorem bfvOddSumResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (c : ℕ → ZMod t)
    (ct : Ciphertext d q) (n : ℕ) :
    bfvOddSumResidues d t q b ℓ (kskResidues rlk) (fun k => (c k).val) (ctResidues ct) n =
      ctResidues (bfvOddSum t b ℓ rlk c ct n) :=
  ctOddSumWithResidues_eq_of_rec
    (bfvTrivialCtResidues d t q [1])
    (bfvMulResidues d t q b ℓ (kskResidues rlk))
    (fun k => Int.ofNat (c k).val)
    (bfvPow t b ℓ rlk ct) (bfvOddSum t b ℓ rlk c ct) ct n
    (fun hqz k _ _ => by
      subst hqz
      cases k with
      | zero => exact Or.inl ⟨rfl, Int.natCast_nonneg _⟩
      | succ k =>
        refine Or.inr ⟨by omega, ?_⟩
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, bfvPow]
        dsimp only
        split_ifs <;> rw [materializeCiphertext_eq, bfvMul_zero_q0])
    (fun k _ _ => bfvPowResidues_eq rlk ct (2 * k + 1))
    (by rw [bfvOddSum]) (fun k => by
      have hz : Int.ofNat (c k).val = 0 ↔ c k = 0 := by
        simp [ZMod.val_eq_zero]
      rw [bfvOddSum]
      by_cases hcz : c k = 0 <;> simp [hcz, Int.cast_natCast])

/-- `bfvSignResidues` agrees with `BFV.bfvSign` unconditionally for all `d, t, q, b, ℓ : ℕ`. -/
theorem bfvSignResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    bfvSignResidues d t q b ℓ (kskResidues rlk) (ctResidues ct) =
      ctResidues (bfvSign t b ℓ rlk ct) := by
  have hfun : (fun k => Int.ofNat (signPolyCoeffResidues t k)) =
      (fun k => Int.ofNat (signPolyCoeff t k).val) :=
    funext fun k => by rw [signPolyCoeffResidues_eq]
  rw [bfvSignResidues, ctSignWithResidues, hfun, bfvSign]
  exact bfvOddSumResidues_eq rlk (signPolyCoeff t) ct ((t - 1) / 2)

private theorem bfvSign_q0_eq_zero {d t b ℓ : ℕ} (rlk : KeySwitchKey d 0 ℓ)
    (ct : Ciphertext d 0) (ht3 : 3 ≤ t) (hc0 : signPolyCoeff t 0 = 0) :
    bfvSign t b ℓ rlk ct = 0 ∧
      ctSignWithResidues d 0 (bfvTrivialCtResidues d t 0 [1])
        (bfvMulResidues d t 0 b ℓ (kskResidues rlk)) t Int.ofNat (ctResidues ct) =
        (List.replicate d 0, List.replicate d 0) := by
  have hzero : bfvSign t b ℓ rlk ct = 0 := by
    have hall : ∀ k ≤ (t - 1) / 2, 1 ≤ k → bfvOddSum t b ℓ rlk (signPolyCoeff t) ct k = 0 := by
      intro k hk hk1
      induction k with
      | zero => omega
      | succ k ih =>
        rw [bfvOddSum]
        cases k with
        | zero => simp [hc0, bfvOddSum]
        | succ k =>
          rw [ih (by omega) (by omega)]
          dsimp only
          split_ifs
          · rfl
          · rw [bfvPow_q0_eq_zero rlk ct (2 * (k + 1) + 1) (by omega), materializeCiphertext_eq]
            exact Ciphertext.ext (by simp) (by simp)
    exact hall _ (le_refl _) (by omega)
  exact ⟨hzero, by rw [← bfvSignResidues, bfvSignResidues_eq, hzero, ctResidues_zero]⟩

private theorem bfvLtResidues_q0_eq {d t b ℓ : ℕ} (rlk : KeySwitchKey d 0 ℓ)
    (ctA ctB : Ciphertext d 0) (hd0 : d ≠ 0)
    (hq : d ≠ 0 → 3 ≤ t → signPolyCoeff t 0 ≠ 0 → 0 < 0) :
    bfvLtResidues d t 0 b ℓ (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
      ctResidues (bfvLt t b ℓ rlk ctA ctB) := by
  let z := List.replicate d 0
  have hzadd : (0 : Ciphertext d 0) + 0 = 0 := Ciphertext.ext (by simp) (by simp)
  have hzsmul (c : ZMod 0) : c • (0 : Ciphertext d 0) = 0 := Ciphertext.ext (by simp) (by simp)
  have hadd0 : ctAddResidues 0 (z, z) (z, z) = (z, z) := by simp [ctAddResidues, addResidues, z]
  by_cases ht3 : 3 ≤ t
  · by_cases hc0 : signPolyCoeff t 0 = 0
    · let ctD : Ciphertext d 0 :=
        ⟨Negacyclic.ofCoeffs fun i => (((ctB.mask.coeffs i).val - (ctA.mask.coeffs i).val : ℕ) :
            ZMod 0), Negacyclic.ofCoeffs fun i => (((ctB.body.coeffs i).val -
            (ctA.body.coeffs i).val : ℕ) : ZMod 0)⟩
      dsimp only [bfvLtResidues, ctLtWithResidues, bfvLt]
      rw [show ctSubResidues 0 (ctResidues ctB) (ctResidues ctA) = ctResidues ctD from
          Prod.ext (subResidues_q0_eq ctB.mask ctA.mask) (subResidues_q0_eq ctB.body ctA.body),
        (bfvSign_q0_eq_zero (b := b) rlk ctD ht3 hc0).2,
        (bfvSign_q0_eq_zero (b := b) rlk (materializeCiphertext (ctB - ctA)) ht3 hc0).1,
        bfvPow_q0_eq_zero rlk _ (t - 1) (by omega), materializeCiphertext_eq,
        materializeCiphertext_eq, hzadd, hzsmul, ctResidues_zero,
        show ctPowWithResidues d 0 _ _ _ (t - 1) = (z, z) by
          simp [ctPowWithResidues, show t - 1 ≠ 0 by omega, show t - 1 ≠ 1 by omega, z], hadd0]
      simp [ctScalarMulResidues, z]
    · exact absurd (hq hd0 ht3 hc0) (by omega)
  · rcases (show t = 0 ∨ (t = 1 ∨ t = 2) by omega) with rfl | ht12
    · have htriv0 : trivialCt 0 (plainLift (1 : Negacyclic (ZMod 0) d)) = (0 : Ciphertext d 0) :=
        Ciphertext.ext (by simp [trivialCt, delta]) (by simp [trivialCt, delta])
      dsimp only [bfvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues,
        bfvLt, bfvSign, bfvOddSum]
      rw [materializeCiphertext_eq, materializeCiphertext_eq, Nat.zero_sub, bfvPow.eq_1,
        show (0 : ℕ) / 2 = 0 from rfl, htriv0,
        show bfvOddSum 0 b ℓ rlk (signPolyCoeff 0) (materializeCiphertext (ctB - ctA)) 0 = 0
          from rfl, hzadd, hzsmul, ctResidues_zero, List.range_zero, List.foldl_nil,
        show ctPowWithResidues d 0 (bfvTrivialCtResidues d 0 0 [1]) _ _ 0 =
          (z, z) by simp [ctPowWithResidues, bfvTrivialCtResidues, z], hadd0]
      simp [ctScalarMulResidues, z]
    · obtain ⟨hinv1, hinv2, hhalf, hle1⟩ :
          ((2 : ZMod t)⁻¹).val = 0 ∧ inv2Residue t = 0 ∧ (t - 1) / 2 = 0 ∧ t - 1 ≤ 1 := by
        rcases ht12 with rfl | rfl
        · exact ⟨by rw [Subsingleton.elim (2 : ZMod 1)⁻¹ 0, ZMod.val_zero], rfl, rfl, by omega⟩
        · exact ⟨by rw [show (2 : ZMod 2) = 0 from rfl, ZMod.inv_zero, ZMod.val_zero],
            rfl, rfl, by omega⟩
      let oneRes := bfvTrivialCtResidues d t 0 [1]
      let subRes := ctSubResidues 0 (ctResidues ctB) (ctResidues ctA)
      let p := ctPowWithResidues d 0 oneRes (bfvMulResidues d t 0 b ℓ (kskResidues rlk))
        subRes (t - 1)
      have hlen : p.1.length = d ∧ p.2.length = d := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h <;>
          simp [p, h, ctPowWithResidues, oneRes, subRes, bfvTrivialCtResidues, ctSubResidues,
            subResidues, ctResidues, polyResidues]
      dsimp only [bfvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues, bfvLt]
      rw [materializeCiphertext_eq, hinv1, Nat.cast_zero,
        show (0 : ZMod 0) • _ = (0 : Ciphertext d 0) from Ciphertext.ext (by simp) (by simp),
        ctResidues_zero, hinv2, hhalf, List.range_zero, List.foldl_nil]
      simp [ctScalarMulResidues, ctAddResidues, addResidues, Function.comp_def, List.map_const',
        p, oneRes, subRes, hlen.1, hlen.2]

/-- `bfvLtResidues` agrees with `BFV.bfvLt` whenever `d ≠ 0 → 3 ≤ t → signPolyCoeff t 0 ≠ 0 →
0 < q`. -/
theorem bfvLtResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ) (ctA ctB : Ciphertext d q)
    (hq : d ≠ 0 → 3 ≤ t → signPolyCoeff t 0 ≠ 0 → 0 < q) :
    bfvLtResidues d t q b ℓ (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
      ctResidues (bfvLt t b ℓ rlk ctA ctB) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hmul0 : ∀ a c : List ℕ × List ℕ, bfvMulResidues 0 t q b ℓ (kskResidues rlk) a c =
        ([], []) := fun _ _ => by
      simp [bfvMulResidues, relinResidues, keySwitchResidues, keySwitchWithResidues,
        negacyclicMulResidues, padResidues, polyDecompResidues, negacyclicInnerResidues]
      rfl
    have hpow := ctPowWithResidues_d0 q (bfvMulResidues 0 t q b ℓ (kskResidues rlk)) hmul0 (t - 1)
    simp [bfvLtResidues, ctLtWithResidues, bfvTrivialCtResidues, ctSubResidues, subResidues, hpow,
      ctAddResidues, addResidues, ctScalarMulResidues, ctResidues, polyResidues]
  · by_cases hqz : q = 0
    · subst hqz
      exact bfvLtResidues_q0_eq rlk ctA ctB hd0 hq
    · let : NeZero q := ⟨hqz⟩
      dsimp only [bfvLtResidues, ctLtWithResidues, bfvLt]
      rw [inv2Residue_eq, ctSubResidues_eq,
        show ctResidues (ctB - ctA) = ctResidues (materializeCiphertext (ctB - ctA)) by
          rw [materializeCiphertext_eq],
        show ctSignWithResidues d q _ _ t Int.ofNat _ =
          bfvSignResidues d t q b ℓ (kskResidues rlk) _ from rfl,
        bfvSignResidues_eq rlk _,
        show ctPowWithResidues d q _ _ _ (t - 1) =
          bfvPowResidues d t q b ℓ (kskResidues rlk) _ (t - 1) from rfl,
        bfvPowResidues_eq rlk _ (t - 1),
        ctAddResidues_eq, ctScalarMulResidues_eq, materializeCiphertext_eq,
        materializeCiphertext_eq, materializeCiphertext_eq]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem bfvMulResidues_bounds (d t q b ℓ : ℕ) (hq : q ≠ 0)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ : List ℕ × List ℕ) :
    (bfvMulResidues d t q b ℓ rlk c₁ c₂).1.length ≤ d ∧
      (bfvMulResidues d t q b ℓ rlk c₁ c₂).2.length ≤ d ∧
      (∀ r ∈ (bfvMulResidues d t q b ℓ rlk c₁ c₂).1, r < q) ∧
      (∀ r ∈ (bfvMulResidues d t q b ℓ rlk c₁ c₂).2, r < q) :=
  relinResidues_bounds d q b ℓ (fun _ => hq) rlk (bfvTensorMulResidues d t q c₁ c₂)

private theorem bfvOneCt_polyTime {α : Type} {enc : α ↪ List Bool} {d t q : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime
      (fun x => bfvTrivialCtResidues (d x) (t x) (q x) [1])
      enc encCtResidues :=
  computableInPolyTime_bfvTrivialCtResidues hd ht hq (by realize_ppt)

/-- `bfvPowResidues` is computable in uniform polynomial time with unary `d` and binary `t`, `q`,
`b`, `ℓ`, `rlk`, `ct`, and `n`. -/
@[fun_prop]
theorem computableInPolyTime_bfvPowResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ n : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun x => bfvPowResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ct x) (n x))
      enc encCtResidues :=
  computableInPolyTime_ctPowWithResidues hd hq (bfvOneCt_polyTime hd ht hq) hct hn
    (computableInPolyTime_bfvMulResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x c₁ c₂ hq' => bfvMulResidues_bounds (d x) (t x) (q x) (b x) (ℓ x) hq' (rlk x) c₁ c₂)

/-- `bfvEqResidues` is computable in uniform polynomial time with unary `d` and binary `t`, `q`,
`b`, `ℓ`, `rlk`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_bfvEqResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ctA ctB : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvEqResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ctA x) (ctB x))
      enc encCtResidues :=
  computableInPolyTime_ctEqWithResidues hd hq (bfvOneCt_polyTime hd ht hq) ht hA hB
    (computableInPolyTime_bfvMulResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x c₁ c₂ hq' => bfvMulResidues_bounds (d x) (t x) (q x) (b x) (ℓ x) hq' (rlk x) c₁ c₂)

/-- `bfvSelectResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `b`, `ℓ`, `rlk`, `ctC`, `ctX`, and `ctY`. -/
@[fun_prop]
theorem computableInPolyTime_bfvSelectResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {ctC ctX ctY : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hC : ComputableInPolyTime ctC enc encCtResidues)
    (hX : ComputableInPolyTime ctX enc encCtResidues)
    (hY : ComputableInPolyTime ctY enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvSelectResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ctC x) (ctX x) (ctY x))
      enc encCtResidues :=
  computableInPolyTime_ctSelectWithResidues hq hC hX hY
    (computableInPolyTime_bfvMulResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))

/-- `bfvOddSumResidues` is computable in uniform polynomial time with unary `d` and `n`, and
binary `t`, `q`, `b`, `ℓ`, `rlk`, `c`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bfvOddSumResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ n : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {c : α → ℕ → ℕ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hc : ComputableInPolyTime (fun p : α × ℕ => c p.1 p.2) (encProd enc encUnary) encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime
      (fun x => bfvOddSumResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (c x) (ct x) (n x))
      enc encCtResidues :=
  computableInPolyTime_ctOddSumWithResidues hd hq (bfvOneCt_polyTime hd ht hq)
    (ComputableInPolyTime.intBin_natCast.comp hc) hct hn
    (computableInPolyTime_bfvMulResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x c₁ c₂ hq' => bfvMulResidues_bounds (d x) (t x) (q x) (b x) (ℓ x) hq' (rlk x) c₁ c₂)

/-- `bfvSignResidues` is computable in uniform polynomial time with unary `d` and `t`, and binary
`q`, `b`, `ℓ`, `rlk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bfvSignResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvSignResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ct x))
      enc encCtResidues :=
  have htBin := ComputableInPolyTime.unary_to_binary.comp ht
  computableInPolyTime_ctSignWithResidues hd hq (bfvOneCt_polyTime hd htBin hq) ht
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd _ _)) hct
    (computableInPolyTime_bfvMulResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x c₁ c₂ hq' => bfvMulResidues_bounds (d x) (t x) (q x) (b x) (ℓ x) hq' (rlk x) c₁ c₂)

/-- `bfvLtResidues` is computable in uniform polynomial time with unary `d` and `t`, and binary
`q`, `b`, `ℓ`, `rlk`, `ctA`, and `ctB`. -/
@[fun_prop]
theorem computableInPolyTime_bfvLtResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ctA ctB : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hA : ComputableInPolyTime ctA enc encCtResidues)
    (hB : ComputableInPolyTime ctB enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvLtResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) (ctA x) (ctB x))
      enc encCtResidues :=
  have htBin := ComputableInPolyTime.unary_to_binary.comp ht
  computableInPolyTime_ctLtWithResidues hd hq (bfvOneCt_polyTime hd htBin hq) ht
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd _ _)) hA hB
    (computableInPolyTime_bfvMulResidues (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x c₁ c₂ hq' => bfvMulResidues_bounds (d x) (t x) (q x) (b x) (ℓ x) hq' (rlk x) c₁ c₂)

/-! ### 4. Closed Active, Boundary, and Guard-Separation Witnesses -/

-- W1: Active `d = 4, t = 5, q = 37, b = 3, ℓ = 2` (`2^6 = 64 ≥ 37`) pinned outputs + agreement
-- checks for all six native BFV comparison operations.
private example :
    let rlk : KeySwitchKey 4 37 2 :=
      ⟨fun j => match j.val with
        | 0 => ⟨Negacyclic.ofCoeffs ![1, 2, 0, 3], Negacyclic.ofCoeffs ![4, 1, 2, 0]⟩
        | _ => ⟨Negacyclic.ofCoeffs ![2, 0, 1, 1], Negacyclic.ofCoeffs ![3, 2, 0, 4]⟩⟩
    let ctA : Ciphertext 4 37 :=
      ⟨Negacyclic.ofCoeffs ![1, 0, 2, 1], Negacyclic.ofCoeffs ![3, 1, 0, 2]⟩
    let ctB : Ciphertext 4 37 :=
      ⟨Negacyclic.ofCoeffs ![2, 1, 0, 1], Negacyclic.ofCoeffs ![5, 2, 1, 0]⟩
    let ctC : Ciphertext 4 37 :=
      ⟨Negacyclic.ofCoeffs ![0, 1, 1, 0], Negacyclic.ofCoeffs ![1, 2, 0, 1]⟩
    let c : ℕ → ZMod 5 := fun k => if k = 0 then 1 else if k = 1 then 3 else 0
    bfvPowResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) 3 =
        ([12, 14, 14, 29], [12, 12, 6, 2]) ∧
      bfvPowResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) 3 =
        ctResidues (bfvPow 5 3 2 rlk ctA 3) ∧
      bfvEqResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ([17, 6, 21, 6], [32, 34, 25, 28]) ∧
      bfvEqResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ctResidues (bfvEq 5 3 2 rlk ctA ctB) ∧
      bfvSelectResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctC) (ctResidues ctA)
          (ctResidues ctB) = ([2, 0, 0, 1], [4, 1, 0, 0]) ∧
      bfvSelectResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctC) (ctResidues ctA)
          (ctResidues ctB) = ctResidues (bfvSelect 5 3 2 rlk ctC ctA ctB) ∧
      bfvOddSumResidues 4 5 37 3 2 (kskResidues rlk) (fun k => (c k).val) (ctResidues ctA) 2 =
        ([0, 5, 7, 14], [2, 0, 18, 8]) ∧
      bfvOddSumResidues 4 5 37 3 2 (kskResidues rlk) (fun k => (c k).val) (ctResidues ctA) 2 =
        ctResidues (bfvOddSum 5 3 2 rlk c ctA 2) ∧
      bfvSignResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) =
        ([13, 19, 23, 7], [17, 13, 24, 12]) ∧
      bfvSignResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) =
        ctResidues (bfvSign 5 3 2 rlk ctA) ∧
      bfvLtResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ([18, 30, 6, 34], [3, 28, 31, 19]) ∧
      bfvLtResidues 4 5 37 3 2 (kskResidues rlk) (ctResidues ctA) (ctResidues ctB) =
        ctResidues (bfvLt 5 3 2 rlk ctA ctB) := by
  intro rlk ctA ctB ctC c
  refine ⟨by decide, bfvPowResidues_eq rlk ctA 3,
    by decide, bfvEqResidues_eq rlk ctA ctB (by decide),
    by decide, bfvSelectResidues_eq rlk ctC ctA ctB,
    by decide, bfvOddSumResidues_eq rlk c ctA 2,
    by decide, bfvSignResidues_eq rlk ctA,
    by decide, bfvLtResidues_eq rlk ctA ctB (by decide)⟩

-- W2: Unconditional `q = 0` and `d = 0` boundary agreements across `n ∈ {0, 1}` and
-- `t ∈ {0, 1, 2, 3, 4}`.
private example (rlk0 : KeySwitchKey 0 0 0) (rlk1 : KeySwitchKey 1 0 0)
    (ct0 : Ciphertext 0 0) (ct1 : Ciphertext 1 0) :
    bfvPowResidues 0 5 0 0 0 (kskResidues rlk0) (ctResidues ct0) 3 =
        ctResidues (bfvPow 5 0 0 rlk0 ct0 3) ∧
      bfvPowResidues 1 5 0 0 0 (kskResidues rlk1) (ctResidues ct1) 3 =
        ctResidues (bfvPow 5 0 0 rlk1 ct1 3) ∧
      bfvEqResidues 1 1 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bfvEq 1 0 0 rlk1 ct1 ct1) ∧
      bfvEqResidues 1 3 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bfvEq 3 0 0 rlk1 ct1 ct1) ∧
      bfvSelectResidues 1 5 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1)
          (ctResidues ct1) = ctResidues (bfvSelect 5 0 0 rlk1 ct1 ct1 ct1) ∧
      bfvOddSumResidues 1 5 0 0 0 (kskResidues rlk1) (fun _ => (3 : ZMod 5).val)
          (ctResidues ct1) 2 = ctResidues (bfvOddSum 5 0 0 rlk1 (fun _ => 3) ct1 2) ∧
      bfvSignResidues 1 5 0 0 0 (kskResidues rlk1) (ctResidues ct1) =
        ctResidues (bfvSign 5 0 0 rlk1 ct1) ∧
      bfvLtResidues 1 0 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bfvLt 0 0 0 rlk1 ct1 ct1) ∧
      bfvLtResidues 1 2 0 0 0 (kskResidues rlk1) (ctResidues ct1) (ctResidues ct1) =
        ctResidues (bfvLt 2 0 0 rlk1 ct1 ct1) :=
  ⟨bfvPowResidues_eq rlk0 ct0 3, bfvPowResidues_eq rlk1 ct1 3,
    bfvEqResidues_eq rlk1 ct1 ct1 (by decide), bfvEqResidues_eq rlk1 ct1 ct1 (by decide),
    bfvSelectResidues_eq rlk1 ct1 ct1 ct1, bfvOddSumResidues_eq rlk1 _ ct1 2,
    bfvSignResidues_eq rlk1 ct1, bfvLtResidues_eq rlk1 ct1 ct1 (by decide),
    bfvLtResidues_eq rlk1 ct1 ct1 (by decide)⟩

-- W3: `≠` separations showing every kept `q = 0` guard in BFV/CompareNative is necessary.
private example :
    let rlk : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
    let ct1 : Ciphertext 1 0 := ⟨0, 1⟩
    let ct0 : Ciphertext 1 0 := 0
    bfvEqResidues 1 2 0 0 0 (kskResidues rlk) (ctResidues ct1) (ctResidues ct0) ≠
        ctResidues (bfvEq 2 0 0 rlk ct1 ct0) ∧
      bfvLtResidues 1 3 0 0 0 (kskResidues rlk) (ctResidues ct1) (ctResidues ct0) ≠
        ctResidues (bfvLt 3 0 0 rlk ct1 ct0) ∧
      bfvLtResidues 1 4 0 0 0 (kskResidues rlk) (ctResidues ct1) (ctResidues ct0) ≠
        ctResidues (bfvLt 4 0 0 rlk ct1 ct0) := by
  intro rlk ct1 ct0
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    dsimp only [bfvEq, bfvEqResidues, ctEqWithResidues, ctPowWithResidues, ctSubResidues,
      subResidues, bfvTrivialCtResidues] at hb
    rw [materializeCiphertext_eq, materializeCiphertext_eq, bfvPow.eq_2] at hb
    simp [trivialCt, delta, ctResidues, polyResidues, ct0, ct1, Ciphertext.body_sub] at hb
  · intro h
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    have hc0 : signPolyCoeff 3 0 = 1 := by decide
    have hi : inv2Residue 3 = 2 := by decide
    have hi' : ((2 : ZMod 3)⁻¹).val = 2 := by rw [← inv2Residue_eq, hi]
    have hp2 : bfvPow 3 0 0 rlk (materializeCiphertext (ct0 - ct1)) 2 = 0 := by
      rw [bfvPow]
      dsimp only
      rw [show (0 + 2) % 2 = 0 by omega]
      simp [materializeCiphertext_eq, bfvMul_zero_q0]
    dsimp only [bfvLt, bfvSign] at hb
    rw [materializeCiphertext_eq, materializeCiphertext_eq, show (3 : ℕ) - 1 = 2 from rfl,
      hp2, bfvOddSum, bfvOddSum] at hb
    have hb' : ((1 : ZMod 3).cast : ZMod 0) = 0 := by
      simpa [bfvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues,
        ctPowWithResidues, ctSubResidues, subResidues, ctAddResidues, addResidues,
        ctScalarMulResidues, signPolyCoeffResidues_eq, hi, hi', hc0,
        ctResidues, polyResidues, ct0, ct1, materializeCiphertext_eq, bfvPow,
        Ciphertext.body_add, Ciphertext.body_smul] using hb
    exact absurd hb' (by decide)
  · intro h
    have hb := congrArg (fun p : List ℕ × List ℕ => p.2[0]?) h
    have hc0 : signPolyCoeff 4 0 = 2 := by decide
    have hi : inv2Residue 4 = 1 := by decide
    have hi' : ((2 : ZMod 4)⁻¹).val = 1 := by rw [← inv2Residue_eq, hi]
    have hp3 : bfvPow 4 0 0 rlk (materializeCiphertext (ct0 - ct1)) 3 = 0 := by
      rw [bfvPow]
      dsimp only
      rw [show (1 + 2) % 2 = 1 by omega]
      simp only [one_ne_zero, ↓reduceIte, materializeCiphertext_eq, bfvMul_zero_q0]
    dsimp only [bfvLt, bfvSign] at hb
    rw [materializeCiphertext_eq, materializeCiphertext_eq, show (4 : ℕ) - 1 = 3 from rfl,
      hp3, bfvOddSum, bfvOddSum] at hb
    have h2ne : (2 : ZMod 4) ≠ 0 := by decide
    have h2c : ((2 : ZMod 4).cast : ZMod 0) = 2 := rfl
    simp [bfvLtResidues, ctLtWithResidues, ctSignWithResidues, ctOddSumWithResidues,
      ctPowWithResidues, ctSubResidues, subResidues, ctAddResidues, addResidues,
      ctScalarMulResidues, signPolyCoeffResidues_eq, hi, hi', hc0, h2ne, h2c,
      show (2 : ZMod 0).val = 2 from rfl,
      ctResidues, polyResidues, ct0, ct1, materializeCiphertext_eq, bfvPow,
      Ciphertext.body_add, Ciphertext.body_smul, Ciphertext.body_sub] at hb

end Cslib.Crypto.RLWE.BFV
