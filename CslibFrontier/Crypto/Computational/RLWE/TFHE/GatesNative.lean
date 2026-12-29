/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Bootstrapped Boolean Gates

Provides full-input polynomial-time native residue realizations, exact algebraic agreement theorems,
and uniform `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the deterministic TFHE
bootstrapped Boolean gate layer in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean`:

1. **Encodings and sign-bit primitives** (`encBootBinGate`, `evalKeyResidues`, `signLUTResidues`,
   `decodeBoolResidues`, `bootConstResidues`): fixed two-bit encoding for `BootBinGate`, canonical
   residue projection for `TFHEEvalKey` (reusing `encProd encBKResidues encLWEKSKResidues` inline),
   constant `+(q / 8)` negacyclic sign table, upper-half-circle sign decoder, and noiseless trivial
   Boolean constant ciphertext. All three agreement theorems (`signLUTResidues_eq`,
   `decodeBoolResidues_eq`, `bootConstResidues_eq`) hold unconditionally (including `d = 0`,
   `n = 0`, `q = 0`, and `q = 1`).
2. **Affine gate input** (`BootBinGate.affineInputResidues`): computes the shifted sum (or scaled
   shifted sum for `.xor`) fed into `pbs` with `signLUT`. Agrees with `BootBinGate.affineInput`
   under `0 < q` (separated at `q = 0` for all three gates, even at `n = 0`).
3. **Single-PBS binary gates** (`BootBinGate.applyResidues`): composes `pbsResidues`,
   `signLUTResidues`, and `BootBinGate.affineInputResidues` (covering `.and`, `.or`, and `bootXor`,
   which delegates definitionally to `BootBinGate.xor.apply`). Agrees unconditionally with
   `BootBinGate.apply` for `[NeZero d]` (at `q = 0`, `signLUT d 0 = 0`, so both sides collapse to
   `(List.replicate n 0, 0)`).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for `CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean`, reusing
`pbsResidues`, `lweAddResidues`, `lweNegResidues`, `lwePhaseResidues`, `lweCtResidues`,
`bkResidues`, `lweKSKResidues`, `encLWECtResidues`, `encBKResidues`, and `encLWEKSKResidues` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`. Only the ring degree `d` in
`BootBinGate.applyResidues` and the output mask dimension `n` in `bootConstResidues` use unary
`encUnary`; `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `op`, secret `s`, evaluation keys, and ciphertexts use
binary encodings (`encNat` / `encBool` / `encBootBinGate`). Noise margins, `8 ∣ q` decoding
soundness, arbitrary-depth circuit evaluation, and security claims remain in the companion
algebraic module. Negation uses `lweNegResidues` directly (no wrapper definition is added), and
`bootXor` delegates definitionally to `BootBinGate.xor.apply`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encBootBinGate`: fixed two-bit encoding for `BootBinGate`.
* `Cslib.Crypto.RLWE.TFHE.evalKeyResidues`: canonical residue projection of `TFHEEvalKey`.
* `Cslib.Crypto.RLWE.TFHE.signLUTResidues`: native residue list of `testPoly (signLUT d q)`.
* `Cslib.Crypto.RLWE.TFHE.decodeBoolResidues`: native sign-bit decoder realizing `decodeBool`.
* `Cslib.Crypto.RLWE.TFHE.bootConstResidues`: native trivial ciphertext for `bootInterpretation`
  constants.
* `Cslib.Crypto.RLWE.TFHE.BootBinGate.affineInputResidues`: native shifted-sum input ciphertext for
  `BootBinGate`.
* `Cslib.Crypto.RLWE.TFHE.BootBinGate.applyResidues`: native single-PBS evaluator for
  `BootBinGate` (`.and`, `.or`, and `bootXor`).

## Main results

* `Cslib.Crypto.RLWE.TFHE.signLUTResidues_eq`, `Cslib.Crypto.RLWE.TFHE.decodeBoolResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.bootConstResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.BootBinGate.applyResidues_eq`: unconditional semantic agreements
  (including `q = 0`).
* `Cslib.Crypto.RLWE.TFHE.BootBinGate.affineInputResidues_eq`: exact semantic agreement under
  `0 < q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_signLUTResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_decodeBoolResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_bootConstResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_affineInputResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_applyResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates.

## References

Background reference only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science 10031, pp. 3–33, Springer, 2016.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Circuits Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Encodings and Native Bootstrapped Gate Operations -/

/-- Fixed two-bit encoding of `BootBinGate`: `.and ↦ [false, false]`, `.or ↦ [false, true]`,
`.xor ↦ [true, false]`. -/
@[expose] def encBootBinGate : BootBinGate ↪ List Bool where
  toFun
    | .and => [false, false]
    | .or => [false, true]
    | .xor => [true, false]
  inj' a b h := by cases a <;> cases b <;> cases h <;> rfl

/-- Canonical residue projection `(bkResidues ek.bk, lweKSKResidues ek.ksk)` of a `TFHEEvalKey`. -/
@[expose] def evalKeyResidues {d n q ℓ ℓ_ks : ℕ} (ek : TFHEEvalKey d n q ℓ ℓ_ks) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × List (List (List ℕ × ℕ)) :=
  (bkResidues ek.bk, lweKSKResidues ek.ksk)

/-- Native residue list of `testPoly (signLUT d q)`, constant at `(q / 8) % q`. -/
@[expose] def signLUTResidues (d q : ℕ) : List ℕ :=
  List.replicate d ((q / 8) % q)

/-- Native upper-half-circle sign-bit decoder testing `lwePhaseResidues q s ct < q / 2`. -/
@[expose] def decodeBoolResidues (q : ℕ) (s : List ℕ) (ct : List ℕ × ℕ) : Bool :=
  decide (lwePhaseResidues q s ct < q / 2)

/-- Native trivial LWE ciphertext encoding Boolean constant `b` at `±(q / 8)` modulo `q`. -/
@[expose] def bootConstResidues (n q : ℕ) (b : Bool) : List ℕ × ℕ :=
  (List.replicate n 0, if b then (q / 8) % q else (q - (q / 8) % q) % q)

/-- Native affine shifted-sum LWE input fed into `pbs` with `signLUT` for a `BootBinGate`. -/
@[expose] def BootBinGate.affineInputResidues (q : ℕ) (ct₁ ct₂ : List ℕ × ℕ) :
    BootBinGate → List ℕ × ℕ
  | .and =>
    let s := lweAddResidues q ct₁ ct₂
    (s.1, (s.2 + (q - (q / 8) % q)) % q)
  | .or =>
    let s := lweAddResidues q ct₁ ct₂
    (s.1, (s.2 + q / 8) % q)
  | .xor =>
    let s := lweAddResidues q ct₁ ct₂
    (s.1.map fun x => (2 * x) % q, (2 * s.2 + 2 * (q / 8)) % q)

/-- Native single-PBS homomorphic evaluation of a `BootBinGate` (`.and`, `.or`, and `bootXor`),
composing `pbsResidues`, `signLUTResidues`, and `BootBinGate.affineInputResidues`. -/
@[expose] def BootBinGate.applyResidues (d q b_g b_ks ℓ ℓ_ks : ℕ)
    (ek : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × List (List (List ℕ × ℕ)))
    (ct₁ ct₂ : List ℕ × ℕ) (op : BootBinGate) : List ℕ × ℕ :=
  pbsResidues d q b_g b_ks ℓ ℓ_ks ek.1 ek.2 (signLUTResidues d q)
    (op.affineInputResidues q ct₁ ct₂)

/-! ### 2. Exact Semantic Equivalences -/

/-- `signLUTResidues` agrees unconditionally with `polyResidues (testPoly (signLUT d q)).coeffs`
(including `d = 0`, `q = 0`, and `q = 1`). -/
theorem signLUTResidues_eq (d q : ℕ) :
    signLUTResidues d q = polyResidues (testPoly (signLUT d q)).coeffs := by
  refine List.ext_getElem (by simp [signLUTResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [signLUTResidues] using hi
  have hlt : (i : ZMod (2 * d)).val < d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hid
  simp only [signLUTResidues, List.getElem_replicate, polyResidues, List.getElem_ofFn,
    coeffs_testPoly, signLUT]
  rw [ite_eq_left hlt, ZMod.val_natCast]

/-- `decodeBoolResidues` agrees unconditionally with `decodeBool` on canonical projections
(including `n = 0`, `q = 0`, and `q = 1`). -/
theorem decodeBoolResidues_eq {n q : ℕ} (s : Fin n → Bool) (ct : LWECiphertext n q) :
    decodeBoolResidues q (polyResidues (binarySecret q s)) (lweCtResidues ct) =
      decodeBool q s ct := by
  by_cases hq : q = 0
  · subst hq
    simp [decodeBoolResidues, decodeBool]
  · let : NeZero q := ⟨hq⟩
    rw [decodeBoolResidues, decodeBool, lwePhaseResidues_eq]

/-- `bootConstResidues` agrees unconditionally with the trivial Boolean constant ciphertext
`⟨0, (boolPhase q b : ZMod q)⟩` (including `n = 0`, `q = 0`, and `q = 1`). -/
theorem bootConstResidues_eq (n q : ℕ) (b : Bool) :
    bootConstResidues n q b =
      lweCtResidues (⟨0, (boolPhase q b : ZMod q)⟩ : LWECiphertext n q) := by
  apply Prod.ext
  · refine List.ext_getElem (by simp [bootConstResidues, lweCtResidues, polyResidues])
      fun _ _ _ => by simp [bootConstResidues, lweCtResidues, polyResidues]
  · cases b
    · simp only [bootConstResidues, Bool.false_eq_true, ↓reduceIte, lweCtResidues, boolPhase,
        Int.cast_neg, Int.cast_natCast]
      by_cases hq : q = 0
      · subst hq
        simp
      · let : NeZero q := ⟨hq⟩
        rw [ZMod.neg_val', ZMod.val_natCast]
    · simp only [bootConstResidues, ↓reduceIte, lweCtResidues, boolPhase, Int.cast_natCast,
        ZMod.val_natCast]

/-- `BootBinGate.affineInputResidues` agrees with `BootBinGate.affineInput` on canonical residue
pairs whenever `0 < q` (separated at `q = 0` for all three gates, even at `n = 0`). -/
theorem BootBinGate.affineInputResidues_eq {n q : ℕ} (hq : 0 < q)
    (ct₁ ct₂ : LWECiphertext n q) (op : BootBinGate) :
    op.affineInputResidues q (lweCtResidues ct₁) (lweCtResidues ct₂) =
      lweCtResidues (op.affineInput ct₁ ct₂) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hneg : (-((q / 8 : ℕ) : ZMod q)).val = (q - (q / 8) % q) % q := by
    rw [ZMod.neg_val', ZMod.val_natCast]
  cases op
  · simp only [BootBinGate.affineInputResidues, BootBinGate.affineInput]
    rw [lweAddResidues_eq]
    simp only [lweCtResidues, shiftLWECt_mask, shiftLWECt_body, LWECiphertext.mask_add,
      LWECiphertext.body_add, ZMod.val_add, hneg]
    congr 1
    rw [← Nat.add_mod_mod]
  · simp only [BootBinGate.affineInputResidues, BootBinGate.affineInput]
    rw [lweAddResidues_eq]
    simp only [lweCtResidues, shiftLWECt_mask, shiftLWECt_body, LWECiphertext.mask_add,
      LWECiphertext.body_add, ZMod.val_add, ZMod.val_natCast]
    congr 1
    exact (Nat.add_mod_mod _ _ _).symm
  · simp only [BootBinGate.affineInputResidues, BootBinGate.affineInput]
    rw [lweAddResidues_eq]
    apply Prod.ext
    · refine List.ext_getElem
        (by simp [lweCtResidues, polyResidues]) fun i _ _ => ?_
      simp only [lweCtResidues, polyResidues, List.getElem_map, List.getElem_ofFn,
        shiftLWECt_mask, LWECiphertext.mask_add, two_nsmul, Pi.add_apply, ZMod.val_add, two_mul]
    · simp only [lweCtResidues, shiftLWECt_body, LWECiphertext.body_add, two_nsmul, two_mul,
        ZMod.val_add, ZMod.val_natCast]
      rw [Nat.add_mod, Nat.add_mod (q / 8) (q / 8) q]

/-- `BootBinGate.applyResidues` agrees unconditionally with `BootBinGate.apply` for `[NeZero d]`
(at `q = 0`, `signLUT d 0 = 0`, so both sides collapse to `(List.replicate n 0, 0)`). -/
theorem BootBinGate.applyResidues_eq {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (ct₁ ct₂ : LWECiphertext n q) (op : BootBinGate) :
    op.applyResidues d q b_g b_ks ℓ ℓ_ks (evalKeyResidues ek)
        (lweCtResidues ct₁) (lweCtResidues ct₂) =
      lweCtResidues (op.apply b_g b_ks ek ct₁ ct₂) := by
  by_cases hq : q = 0
  · subst hq
    have htv : testPoly (signLUT d 0) = 0 := by
      ext j
      simp [coeffs_testPoly, signLUT]
    have hlen : (op.affineInputResidues 0 (lweCtResidues ct₁) (lweCtResidues ct₂)).1.length = n :=
      by cases op <;> simp [BootBinGate.affineInputResidues, lweAddResidues, addResidues,
        lweCtResidues, polyResidues]
    have h0 (j : ℕ) : (if j < d then some (0 : ℕ) else none).getD 0 = 0 := by
      split_ifs <;> rfl
    have hse0 : sampleExtractResidues d 0 ([], []) = (List.replicate d 0, 0) := by
      simp [sampleExtractResidues, sampleExtractAtResidues]
    have hks0 : lweKeySwitchResidues d n 0 b_ks ℓ_ks (evalKeyResidues ek).2
        (List.replicate d 0, 0) = (List.replicate n 0, 0) := by
      apply Prod.ext
      · refine List.ext_getElem (by simp [lweKeySwitchResidues]) fun i _ _ => ?_
        simp [lweKeySwitchResidues, List.getD_eq_getElem?_getD, List.getElem?_replicate, h0]
      · simp [lweKeySwitchResidues, List.getD_eq_getElem?_getD, List.getElem?_replicate, h0,
          Function.comp_def]
    have hse_m : sampleExtract (⟨0, 0⟩ : Ciphertext d 0) = ⟨0, 0⟩ := by
      ext j <;> simp [sampleExtract_mask, sampleExtract_body]
    have hbr0 : ∀ (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)),
        blindRotate b_g ek.bk a b 0 = ⟨0, 0⟩ := fun a b => by
      have hacc : blindRotate b_g ek.bk a b 0 = blindRotateAcc b_g ek.bk a b ⟨0, 0⟩ := by
        rw [blindRotate_eq, blindRotateAcc_eq]
        simp [Ciphertext.mulConst]
      rw [hacc, blindRotateAcc_zero]
    rw [BootBinGate.applyResidues, pbsResidues, BootBinGate.apply, pbs_eq, htv, hbr0, hse_m]
    dsimp only
    rw [hlen, show blindRotateResidues d 0 b_g ℓ (evalKeyResidues ek).1 _ _ (signLUTResidues d 0) =
      ([], []) by simp [blindRotateResidues, blindRotateAccResidues, blindRotateAccWithResidues],
      hse0, hks0]
    apply Prod.ext
    · refine List.ext_getElem (by simp [lweCtResidues, polyResidues]) fun i _ _ => ?_
      simp [lweKeySwitch_mask, Radix.digit_eq_div_pow_mod, lweCtResidues, polyResidues]
    · simp [lweKeySwitch_body, Radix.digit_eq_div_pow_mod, lweCtResidues]
  · let : NeZero q := ⟨hq⟩
    rw [BootBinGate.applyResidues, evalKeyResidues, signLUTResidues_eq,
      op.affineInputResidues_eq (Nat.pos_of_ne_zero hq), pbsResidues_eq, BootBinGate.apply]

/-! ### 3. Uniform Polynomial-Time Turing Machine Certificates -/

/-- `signLUTResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_signLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) :
    ComputableInPolyTime (fun x => signLUTResidues (d x) (q x)) enc (encList encNat) := by
  realize_ppt [signLUTResidues]

/-- `decodeBoolResidues` is computable in polynomial time with all inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_decodeBoolResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => decodeBoolResidues (q x) (s x) (ct x)) enc encBool := by
  realize_ppt [decodeBoolResidues]

/-- `bootConstResidues` is computable in polynomial time with unary `n` and binary `q`, `b`. -/
@[fun_prop]
theorem computableInPolyTime_bootConstResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => bootConstResidues (n x) (q x) (b x)) enc encLWECtResidues := by
  realize_ppt [bootConstResidues]

/-- `BootBinGate.affineInputResidues` is computable in polynomial time with all inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_affineInputResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → List ℕ × ℕ} {op : α → BootBinGate}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encLWECtResidues)
    (hop : ComputableInPolyTime op enc encBootBinGate) :
    ComputableInPolyTime (fun x => (op x).affineInputResidues (q x) (ct₁ x) (ct₂ x))
      enc encLWECtResidues := by
  let : Finite BootBinGate := Finite.of_injective
    (fun | .and => (0 : Fin 3) | .or => 1 | .xor => 2)
    (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)
  have htag (target : BootBinGate) :
      ComputableInPolyTime (fun x => decide (op x = target)) enc encBool :=
    (ComputableInPolyTime.of_finite (encIn := encBootBinGate) (encOut := encBool)
      fun o => decide (o = target)).comp hop
  have hAnd : ComputableInPolyTime (fun x => BootBinGate.and.affineInputResidues (q x) (ct₁ x)
      (ct₂ x)) enc encLWECtResidues := by realize_ppt [BootBinGate.affineInputResidues]
  have hOr : ComputableInPolyTime (fun x => BootBinGate.or.affineInputResidues (q x) (ct₁ x)
      (ct₂ x)) enc encLWECtResidues := by realize_ppt [BootBinGate.affineInputResidues]
  have hXor : ComputableInPolyTime (fun x => BootBinGate.xor.affineInputResidues (q x) (ct₁ x)
      (ct₂ x)) enc encLWECtResidues := by realize_ppt [BootBinGate.affineInputResidues]
  exact (ComputableInPolyTime.ite (htag BootBinGate.and) hAnd
    (ComputableInPolyTime.ite (htag BootBinGate.or) hOr hXor)).of_enc_eq fun x => by
    cases op x <;> rfl

/-- `BootBinGate.applyResidues` is computable in polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `ek`, `ct₁`, `ct₂`, and `op`. -/
@[fun_prop]
theorem computableInPolyTime_applyResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks : α → ℕ}
    {ek : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × List (List (List ℕ × ℕ))}
    {ct₁ ct₂ : α → List ℕ × ℕ} {op : α → BootBinGate}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hbg : ComputableInPolyTime b_g enc encNat)
    (hbks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓks : ComputableInPolyTime ℓ_ks enc encNat)
    (hek : ComputableInPolyTime ek enc (encProd encBKResidues encLWEKSKResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encLWECtResidues)
    (hop : ComputableInPolyTime op enc encBootBinGate) :
    ComputableInPolyTime
      (fun x => (op x).applyResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (ek x) (ct₁ x) (ct₂ x))
      enc encLWECtResidues := by
  realize_ppt [BootBinGate.applyResidues]

/-! ### 4. Concrete Non-Degenerate, Boundary, and Separation Witnesses -/

private def witGatePoly (a b : ℕ) : Negacyclic (ZMod 16) 2 :=
  Negacyclic.ofCoeffs ![a, b]

private def witGateEvalKey : TFHEEvalKey 2 2 16 2 2 where
  bk
    | 0 => ⟨![⟨witGatePoly 1 2, witGatePoly 3 4⟩, ⟨witGatePoly 5 1, witGatePoly 2 6⟩],
            ![⟨witGatePoly 2 0, witGatePoly 1 3⟩, ⟨witGatePoly 4 5, witGatePoly 0 2⟩]⟩
    | 1 => ⟨![⟨witGatePoly 3 1, witGatePoly 0 5⟩, ⟨witGatePoly 1 4, witGatePoly 6 2⟩],
            ![⟨witGatePoly 0 3, witGatePoly 4 1⟩, ⟨witGatePoly 2 2, witGatePoly 3 5⟩]⟩
  ksk := ⟨![![⟨![1, 3], 2⟩, ⟨![2, 0], 5⟩],
            ![⟨![0, 2], 4⟩, ⟨![3, 1], 1⟩]]⟩

private def witGateCt1 : LWECiphertext 2 16 := ⟨![3, 7], 5⟩
private def witGateCt2 : LWECiphertext 2 16 := ⟨![1, 4], 9⟩
private def witGateSec : Fin 2 → Bool := ![true, false]

-- Active non-degenerate `d = 2, n = 2, q = 16` (`8 ∣ 16`), `b_g = 2, ℓ = 2, b_ks = 2, ℓ_ks = 2`
-- witness exercising `signLUT`, `decodeBool` (`true` and `false`), `.const`, `.not`, and all
-- three `BootBinGate` operations (`.and`, `.or`, `.xor` / `bootXor`).
private example :
    let bkLit :=
      [([([1, 2], [3, 4]), ([5, 1], [2, 6])], [([2, 0], [1, 3]), ([4, 5], [0, 2])]),
       ([([3, 1], [0, 5]), ([1, 4], [6, 2])], [([0, 3], [4, 1]), ([2, 2], [3, 5])])]
    let kskLit := [[([1, 3], 2), ([2, 0], 5)], [([0, 2], 4), ([3, 1], 1)]]
    let ekLit := (bkLit, kskLit)
    signLUTResidues 2 16 = [2, 2] ∧
    decodeBoolResidues 16 [1, 0] ([3, 7], 5) = true ∧
    decodeBoolResidues 16 [1, 0] ([1, 4], 9) = false ∧
    decodeBoolResidues 16 (polyResidues (binarySecret 16 witGateSec)) (lweCtResidues witGateCt1) =
      decodeBool 16 witGateSec witGateCt1 ∧
    bootConstResidues 2 16 true = ([0, 0], 2) ∧
    bootConstResidues 2 16 false = ([0, 0], 14) ∧
    bootConstResidues 2 16 false =
      lweCtResidues (bootInterpretation 2 2 witGateEvalKey (.const false) Fin.elim0) ∧
    lweNegResidues 16 ([3, 7], 5) = ([13, 9], 11) ∧
    lweNegResidues 16 (lweCtResidues witGateCt1) =
      lweCtResidues (bootInterpretation 2 2 witGateEvalKey .not ![witGateCt1]) ∧
    BootBinGate.and.applyResidues 2 16 2 2 2 2 ekLit ([3, 7], 5) ([1, 4], 9) = ([10, 12], 4) ∧
    BootBinGate.and.applyResidues 2 16 2 2 2 2 (evalKeyResidues witGateEvalKey)
        (lweCtResidues witGateCt1) (lweCtResidues witGateCt2) =
      lweCtResidues (bootInterpretation 2 2 witGateEvalKey .and ![witGateCt1, witGateCt2]) ∧
    BootBinGate.or.applyResidues 2 16 2 2 2 2 ekLit ([3, 7], 5) ([1, 4], 9) = ([10, 10], 1) ∧
    BootBinGate.or.applyResidues 2 16 2 2 2 2 (evalKeyResidues witGateEvalKey)
        (lweCtResidues witGateCt1) (lweCtResidues witGateCt2) =
      lweCtResidues (bootInterpretation 2 2 witGateEvalKey .or ![witGateCt1, witGateCt2]) ∧
    BootBinGate.xor.applyResidues 2 16 2 2 2 2 ekLit ([3, 7], 5) ([1, 4], 9) = ([8, 4], 11) ∧
    BootBinGate.xor.applyResidues 2 16 2 2 2 2 (evalKeyResidues witGateEvalKey)
        (lweCtResidues witGateCt1) (lweCtResidues witGateCt2) =
      lweCtResidues (bootXor 2 2 witGateEvalKey witGateCt1 witGateCt2) := by
  refine ⟨by decide, by decide, by decide,
    decodeBoolResidues_eq witGateSec witGateCt1,
    by decide, by decide, bootConstResidues_eq 2 16 false,
    by decide,
    by
      have h := lweNegResidues_eq witGateCt1
      simpa [bootInterpretation, lweCtResidues] using h,
    by decide +kernel,
    BootBinGate.and.applyResidues_eq 2 2 witGateEvalKey witGateCt1 witGateCt2,
    by decide +kernel,
    BootBinGate.or.applyResidues_eq 2 2 witGateEvalKey witGateCt1 witGateCt2,
    by decide +kernel,
    BootBinGate.xor.applyResidues_eq 2 2 witGateEvalKey witGateCt1 witGateCt2⟩

-- Boundary agreements (`d = 0`, `n = 0`, `q = 0`, `q = 1`) and concrete `q = 0` separations for
-- `BootBinGate.affineInputResidues_eq` on all three gates (even at `n = 0`).
private example :
    let ek0 : TFHEEvalKey 2 0 0 1 1 := ⟨fun i => i.elim0, ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩⟩
    let c1 : LWECiphertext 0 0 := ⟨Fin.elim0, (1 : ℤ)⟩
    let c2 : LWECiphertext 0 0 := ⟨Fin.elim0, (-1 : ℤ)⟩
    let ct1 : LWECiphertext 0 1 := ⟨Fin.elim0, 0⟩
    signLUTResidues 0 0 = polyResidues (testPoly (signLUT 0 0)).coeffs ∧
    decodeBoolResidues 0 (polyResidues (binarySecret 0 Fin.elim0)) (lweCtResidues c1) =
      decodeBool 0 Fin.elim0 c1 ∧
    bootConstResidues 0 0 true =
      lweCtResidues (⟨0, (boolPhase 0 true : ZMod 0)⟩ : LWECiphertext 0 0) ∧
    BootBinGate.and.affineInputResidues 1 (lweCtResidues ct1) (lweCtResidues ct1) =
      lweCtResidues (BootBinGate.and.affineInput ct1 ct1) ∧
    BootBinGate.and.applyResidues 2 0 1 1 1 1 (evalKeyResidues ek0)
        (lweCtResidues c1) (lweCtResidues c2) =
      lweCtResidues (BootBinGate.and.apply 1 1 ek0 c1 c2) ∧
    BootBinGate.and.affineInputResidues 0 (lweCtResidues c1) (lweCtResidues c2) ≠
      lweCtResidues (BootBinGate.and.affineInput c1 c2) ∧
    BootBinGate.or.affineInputResidues 0 (lweCtResidues c1) (lweCtResidues c2) ≠
      lweCtResidues (BootBinGate.or.affineInput c1 c2) ∧
    BootBinGate.xor.affineInputResidues 0 (lweCtResidues c1) (lweCtResidues c2) ≠
      lweCtResidues (BootBinGate.xor.affineInput c1 c2) := by
  refine ⟨signLUTResidues_eq 0 0, decodeBoolResidues_eq Fin.elim0 _, bootConstResidues_eq 0 0 true,
    BootBinGate.and.affineInputResidues_eq (by decide) _ _,
    BootBinGate.and.applyResidues_eq 1 1 _ _ _,
    by decide, by decide, by decide⟩

end Cslib.Crypto.RLWE.TFHE
