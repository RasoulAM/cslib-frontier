/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.SlotBatching
public import CslibFrontier.Init

import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Homomorphic Slot Rotation and Row Swap for Public-Key BFV and BGV

Connects the native Galois automorphism key-switching operation `automorphKeySwitchResidues` of
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` to the SIMD-packed BFV/BGV
public-key encryption and slot-decryption layer of
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/SlotBatching.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [LyubashevskyPeikertRegev2010],
[SmartVercauteren2014]):

1. **Word-level Galois automorphism, column rotation, and row swap** (`automorphSlotCtWord`,
   `rotateSlotCtWord`, `swapSlotRowsCtWord`): wraps `automorphKeySwitchResidues` on framed
   `encodeCiphertext` words (without rewriting through `keySwitchResidues`), reducing `k` modulo
   `2 * d` and computing `powMod (2 * d) 5 (r % (d / 2))` so both `k` and `r` remain in binary
   (`encNat`). Ships exact `*_eq` bridges to `automorphKeySwitch` (plus `d = 0` boundary equality)
   and `@[fun_prop]` `ComputableInPolyTime` certificates.
2. **End-to-end public-key encrypt → rotate / swap → slot-decrypt correctness**
   (`bfv_slotRotate_encryptDet_eq`, `bfv_slotSwap_encryptDet_eq`, `bgv_slotRotate_encryptDet_eq`,
   `bgv_slotSwap_encryptDet_eq`): composes `PublicKey.encryptDet`, `automorphKeySwitch`, and
   `bfvSlotDecryptWord` / `bgvSlotDecryptWord` to recover `slotRotatePlainResidues r` and row-swap
   `Prod.swap` on canonical `slotMatrixResidues`.
3. **Public-key encrypt-then-rotate decryption-failure games** (`pkSlotRotateDecryptErrorGame`,
   `succProbability_pkBFVSlotRotateDecryptErrorGame_le_of_validKSK`,
   `succProbability_pkBGVSlotRotateDecryptErrorGame_le_of_validKSK`,
   `succProbability_pkSlotRotateDecryptErrorGame_eq_one`): compares slot decryption after rotation
   directly against the true target `slotRotatePlainResidues r slots`, proves conditional
   five-tail union bounds over `(sampleS, sampleEPk, sampleU, sampleE0, sampleE1)` assuming a
   caller-supplied deterministic valid key oracle `kskOf`, and proves exact `= 1` failure when
   every sampled mask triggers a mismatch.

## Scope

* Dimension `d` is encoded in unary (`encUnary`) while `q, b, ℓ, k, r` use binary (`encNat`),
  matching `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`.
* Semantic correctness of `bfvSlotDecryptWord` / `bgvSlotDecryptWord` and `batchEquiv` requires
  `[Fact t.Prime]`, `1 ≤ m`, and `IsPrimitiveRoot ζ (2 * 2 ^ m)`.
* In `pkSlotRotateDecryptErrorGame` and the two `*_le_of_validKSK` theorems, the rotation key is
  supplied by a deterministic oracle `kskOf : List Bool → List (List ℕ × List ℕ)` assumed valid
  with error at most `B_ksk` for every bounded secret `s`. Sampling the rotation key and bounding
  its own error tail (for instance via `bgvKeyGenWithEvalKeys` in
  `CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean`) is not modeled here.
* `automorphSlotCtWord_eq` requires `d ≠ 0 → q ≠ 0` (covering `d = 0, q = 0` via
  `automorphSlotCtWord_zero_dim`, which also holds for arbitrary raw `ksk` and `ct` words);
  `rotateSlotCtWord_eq` (for every `m : ℕ`, including `m = 0`) and `swapSlotRowsCtWord_eq`
  require `[NeZero q]` since `2 ^ m ≠ 0`.
* The `= 1` failure theorem assumes every mask `aL` causes a slot mismatch under `dec` and
  `rotateSlotCtWord`; a concrete `m = 2, d = 4, t = 17, q = 4093, ζ = 2, r = 1` overflow witness
  discharges it using true target `slotRotatePlainResidues 1 (slotMatrixResidues u)`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.automorphSlotCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.rotateSlotCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.swapSlotRowsCtWord`: word-level Galois automorphism, SIMD column
  rotation (`τ_{5 ^ r}`), and SIMD row swap (`τ_{2 * d - 1}`) on framed public-key ciphertexts.
* `Cslib.Crypto.RLWE.PublicKey.pkSlotRotateDecryptErrorGame`: fresh-encryption followed by
  slot-rotation decryption-failure game against the true rotated slot matrix.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.automorphSlotCtWord_zero_dim`,
  `Cslib.Crypto.RLWE.PublicKey.automorphSlotCtWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rotateSlotCtWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.swapSlotRowsCtWord_eq`: exact semantic bridges to
  `automorphKeySwitch` (and `d = 0` boundary equality).
* `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_automorphSlotCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rotateSlotCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_swapSlotRowsCtWord`: uniform polynomial-time
  Turing machine certificates with unary `d` and binary `q, b, ℓ, k, r`.
* `Cslib.Crypto.RLWE.PublicKey.bfv_slotRotate_encryptDet_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bfv_slotSwap_encryptDet_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgv_slotRotate_encryptDet_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgv_slotSwap_encryptDet_eq`: end-to-end public-key encrypt,
  rotate/swap, and slot-decrypt correctness for BFV and BGV.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_pkBFVSlotRotateDecryptErrorGame_le_of_validKSK`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_pkBGVSlotRotateDecryptErrorGame_le_of_validKSK`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_pkSlotRotateDecryptErrorGame_eq_one`: conditional
  five-tail failure upper bounds (given a valid deterministic `kskOf` oracle) and exact `= 1`
  failure criterion for public-key encrypt-then-rotate.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), pp. 1–36,
  2014 (ITCS 2012; IACR ePrint 2011/277).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.SlotBatching Cslib.Negacyclic Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Word-Level Galois Automorphism, Column Rotation, and Row Swap -/

/-- Word-level Galois automorphism `τ_k` and base-`2^b` key-switching on a framed public-key
ciphertext word, reusing `automorphKeySwitchResidues` (reducing `k` modulo `2 * d`, or `0` when
`d = 0`). -/
@[expose] def automorphSlotCtWord (d q b ℓ k : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List Bool) : List Bool :=
  let c := decodeRLWEBatchResidues 1 d ct
  let res := automorphKeySwitchResidues d q b ℓ k ksk
    (padResidues d q (c.1.headD []), padResidues d q (c.2.headD []))
  ctWord d q res.1 res.2

/-- Word-level SIMD column rotation `τ_{5 ^ r}` on a framed public-key ciphertext word. Computes
`powMod (2 * d) 5 (r % (d / 2))` (or `1` when `d < 2`) so `r` remains in binary (`encNat`). -/
@[expose] def rotateSlotCtWord (d q b ℓ r : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List Bool) : List Bool :=
  let k := if d < 2 then 1 else powMod (2 * d) 5 (r % (d / 2))
  automorphSlotCtWord d q b ℓ k ksk ct

/-- Word-level SIMD row swap `τ_{2 * d - 1}` on a framed public-key ciphertext word. -/
@[expose] def swapSlotRowsCtWord (d q b ℓ : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List Bool) : List Bool :=
  automorphSlotCtWord d q b ℓ (2 * d - 1) ksk ct

/-- At dimension `d = 0`, `automorphSlotCtWord` yields `ctWord 0 q [] []` for every modulus
`q : ℕ` (including `q = 0`). -/
theorem automorphSlotCtWord_zero_dim (q b ℓ k : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List Bool) :
    automorphSlotCtWord 0 q b ℓ k ksk ct = ctWord 0 q [] [] := by
  have hks0 : ∀ p : List ℕ × List ℕ, keySwitchResidues 0 q b ℓ ksk p = ([], []) := fun _ => rfl
  simp only [automorphSlotCtWord, automorphKeySwitchResidues, hks0]

/-- `automorphSlotCtWord` agrees with `automorphKeySwitch` on framed ciphertexts and canonical
key-switching key residue lists whenever `d ≠ 0 → q ≠ 0` (holding unconditionally at `d = 0`). -/
theorem automorphSlotCtWord_eq {d q ℓ : ℕ} (hq : d ≠ 0 → q ≠ 0) (b k : ℕ) (hk : Odd k)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    automorphSlotCtWord d q b ℓ k (kskResidues ksk) (encodeCiphertext ct) =
      encodeCiphertext (automorphKeySwitch b ℓ k hk ksk ct) := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [automorphSlotCtWord_zero_dim]
    simp [ctWord, encodeRLWEBatchResidues, rotMatrixResidues, encodeCiphertext,
      ModuleLWE.encodeSample, ModuleSIS.encodeMatrix, SIS.encodeMatrix]
  · have : NeZero q := ⟨hq hd0⟩
    unfold automorphSlotCtWord
    simp only [decode_encodeCiphertext, List.headD_cons, padResidues_eq_polyResidues,
      decodePolyResidues_polyResidues]
    change let res := automorphKeySwitchResidues d q b ℓ k (kskResidues ksk) (ctResidues ct)
      ctWord d q res.1 res.2 = _
    rw [automorphKeySwitchResidues_eq b k hk ksk ct]
    exact ctWord_eq (automorphKeySwitch b ℓ k hk ksk ct)

/-- `rotateSlotCtWord` at dimension `2 ^ m` agrees with `automorphKeySwitch b ℓ (5 ^ r)` for
every `m : ℕ` (including `m = 0`, where `d = 1` and `k = 1`). -/
theorem rotateSlotCtWord_eq {m q ℓ : ℕ} [NeZero q] (b r : ℕ)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    rotateSlotCtWord (2 ^ m) q b ℓ r (kskResidues ksk) (encodeCiphertext ct) =
      encodeCiphertext (automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct) := by
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : Odd 1 := by decide
    have hrot : rotateSlotCtWord (2 ^ 0) q b ℓ r (kskResidues ksk) (encodeCiphertext ct) =
        automorphSlotCtWord (2 ^ 0) q b ℓ 1 (kskResidues ksk) (encodeCiphertext ct) := by
      simp [rotateSlotCtWord]
    rw [hrot, automorphSlotCtWord_eq (fun _ => NeZero.ne q) b 1 h1 ksk ct]
    refine congrArg encodeCiphertext ?_
    unfold automorphKeySwitch
    have hmod : 1 % (2 * 2 ^ 0) = 5 ^ r % (2 * 2 ^ 0) := by
      simpa using (Nat.odd_iff.mp (Odd.pow odd_five)).symm
    rw [show ct.mapAut 1 h1 = ct.mapAut (5 ^ r) (Odd.pow odd_five) from
      Ciphertext.ext (galoisAutomorph_congr h1 (Odd.pow odd_five) hmod _)
        (galoisAutomorph_congr h1 (Odd.pow odd_five) hmod _)]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hd2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have h2d : 2 * 2 ^ m ≠ 0 := by positivity
    have : NeZero (2 * 2 ^ m) := ⟨h2d⟩
    let k := powMod (2 * 2 ^ m) 5 (r % (2 ^ m / 2))
    have hk_val : k = 5 ^ r % (2 * 2 ^ m) := by
      have hpow : (5 : ZMod (2 * 2 ^ m)) ^ (r % (2 ^ m / 2)) = (5 : ZMod (2 * 2 ^ m)) ^ r := by
        conv_rhs => rw [← Nat.div_add_mod r (2 ^ m / 2), pow_add, pow_mul,
          zmod_five_pow_halfDim_eq_one hm, one_pow, one_mul]
      have hv := congrArg ZMod.val hpow
      rw [← Nat.cast_ofNat (n := 5), ← Nat.cast_pow, ← Nat.cast_pow,
        ZMod.val_natCast, ZMod.val_natCast] at hv
      simpa only [k, powMod_of_ne_zero h2d] using hv
    have hk_odd : Odd k := by
      rw [hk_val, Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
      exact Nat.odd_iff.mp (Odd.pow odd_five)
    have hrot : rotateSlotCtWord (2 ^ m) q b ℓ r (kskResidues ksk) (encodeCiphertext ct) =
        automorphSlotCtWord (2 ^ m) q b ℓ k (kskResidues ksk) (encodeCiphertext ct) := by
      simp [rotateSlotCtWord, show ¬ 2 ^ m < 2 by omega, k]
    rw [hrot, automorphSlotCtWord_eq (fun _ => NeZero.ne q) b k hk_odd ksk ct]
    congr 1
    unfold automorphKeySwitch
    rw [show ct.mapAut k hk_odd = ct.mapAut (5 ^ r) (Odd.pow odd_five) from
      Ciphertext.ext
        (galoisAutomorph_congr hk_odd (Odd.pow odd_five) (by rw [hk_val, Nat.mod_mod]) _)
        (galoisAutomorph_congr hk_odd (Odd.pow odd_five) (by rw [hk_val, Nat.mod_mod]) _)]

/-- `swapSlotRowsCtWord` at dimension `2 ^ m` agrees with
`automorphKeySwitch b ℓ (2 * 2 ^ m - 1)`. -/
theorem swapSlotRowsCtWord_eq {m q ℓ : ℕ} [NeZero q] (b : ℕ)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    swapSlotRowsCtWord (2 ^ m) q b ℓ (kskResidues ksk) (encodeCiphertext ct) =
      encodeCiphertext (automorphKeySwitch b ℓ (2 * 2 ^ m - 1)
        (odd_two_mul_two_pow_sub_one m) ksk ct) :=
  automorphSlotCtWord_eq (fun _ => NeZero.ne q) b (2 * 2 ^ m - 1)
    (odd_two_mul_two_pow_sub_one m) ksk ct

/-- `automorphSlotCtWord` is computable in uniform polynomial time with unary `d` and binary
`q, b, ℓ, k`. -/
@[fun_prop]
theorem computableInPolyTime_automorphSlotCtWord {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ k : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime
      (fun x => automorphSlotCtWord (d x) (q x) (b x) (ℓ x) (k x) (ksk x) (ct x))
      enc encBits := by
  have _ := @computableInPolyTime_encodeRLWEBatchResidues
  realize_ppt [automorphSlotCtWord, ctWord]

/-- `rotateSlotCtWord` is computable in uniform polynomial time with unary `d` and binary
`q, b, ℓ, r`. -/
@[fun_prop]
theorem computableInPolyTime_rotateSlotCtWord {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ r : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime
      (fun x => rotateSlotCtWord (d x) (q x) (b x) (ℓ x) (r x) (ksk x) (ct x))
      enc encBits := by
  have _ : ComputableInPolyTime
      (fun x => powMod (2 * d x) 5 (r x % (d x / 2))) enc encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [rotateSlotCtWord]

/-- `swapSlotRowsCtWord` is computable in uniform polynomial time with unary `d` and binary
`q, b, ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_swapSlotRowsCtWord {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime
      (fun x => swapSlotRowsCtWord (d x) (q x) (b x) (ℓ x) (ksk x) (ct x))
      enc encBits := by
  realize_ppt [swapSlotRowsCtWord]

/-! ### 2. End-to-End Packed Public-Key Encrypt, Rotate/Swap, and Slot-Decrypt Correctness -/

private theorem slotMatrixResidues_swap {m t : ℕ} (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    slotMatrixResidues (fun row col => u row.rev col) = (slotMatrixResidues u).swap := rfl

private theorem slotMatrixResidues_congr {m t : ℕ}
    {f g : Fin 2 → Fin (2 ^ m / 2) → ZMod t} (h : ∀ row col, f row col = g row col) :
    slotMatrixResidues f = slotMatrixResidues g := by
  refine Prod.ext (congrArg List.ofFn <| funext fun col => congrArg ZMod.val (h 0 col))
    (congrArg List.ofFn <| funext fun col => congrArg ZMod.val (h 1 col))

/-- **End-to-end packed BFV public-key encrypt → column-rotate → slot-decrypt correctness**
(`η = 1`): recovers `slotRotatePlainResidues r (slotMatrixResidues u)`. -/
theorem bfv_slotRotate_encryptDet_eq {m t q ℓ b r B_s B_e B_u B_e' B_ksk : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s e u_epk e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (sL : List ℕ)
    (hsL : decodePolyResidues (2 ^ m) q sL = castPoly s)
    (hautk : IsKSK b (castPoly s) (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly s))
      ksk e_int)
    (he_int : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u_epk.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ))
    (hq_g : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * (pkNoiseBound (2 ^ m) B_s B_e B_u B_e' +
      ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % t) + (q % t) * (t - 1)) < q) :
    let msg := (batchEquiv hm ζ hprim).symm u
    let ct := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e))
      (castPoly u_epk) (castPoly e₀) (castPoly e₁)
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg))
    bfvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sL)
        (rotateSlotCtWord (2 ^ m) q b ℓ r (kskResidues ksk) (encodeCiphertext ct)) =
      slotRotatePlainResidues r (slotMatrixResidues u) := by
  have : NeZero q := ⟨by omega⟩
  intro msg ct
  rw [rotateSlotCtWord_eq b r ksk ct, bfvSlotDecryptWord_eq hm ζ hprim sL, hsL,
    slotRotatePlainResidues_eq]
  refine slotMatrixResidues_congr fun row col => ?_
  have hph : ct.phase (castPoly s) = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg +
      (e * u_epk + e₁ - e₀ * s)) := by
    simp [ct, phase_encryptDet_keyGenDet, add_comm]
  exact BFV.batchEquiv_decrypt_automorphKeySwitch_five_pow hm ζ hprim b ℓ B_ksk hq_g ksk e_int
    he_int r (castPoly s) hautk ct u (e * u_epk + e₁ - e₀ * s) hph
    (abs_pkNoise_le hs he hu he₀ he₁) hdec row col

/-- **End-to-end packed BFV public-key encrypt → row-swap → slot-decrypt correctness**
(`η = 1`): recovers `(slotMatrixResidues u).swap`. -/
theorem bfv_slotSwap_encryptDet_eq {m t q ℓ b B_s B_e B_u B_e' B_ksk : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s e u_epk e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (sL : List ℕ)
    (hsL : decodePolyResidues (2 ^ m) q sL = castPoly s)
    (hautk : IsKSK b (castPoly s)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s)) ksk e_int)
    (he_int : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u_epk.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ))
    (hq_g : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * (pkNoiseBound (2 ^ m) B_s B_e B_u B_e' +
      ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % t) + (q % t) * (t - 1)) < q) :
    let msg := (batchEquiv hm ζ hprim).symm u
    let ct := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e))
      (castPoly u_epk) (castPoly e₀) (castPoly e₁)
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg))
    bfvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sL)
        (swapSlotRowsCtWord (2 ^ m) q b ℓ (kskResidues ksk) (encodeCiphertext ct)) =
      (slotMatrixResidues u).swap := by
  have : NeZero q := ⟨by omega⟩
  intro msg ct
  rw [swapSlotRowsCtWord_eq b ksk ct, bfvSlotDecryptWord_eq hm ζ hprim sL, hsL,
    ← slotMatrixResidues_swap]
  refine slotMatrixResidues_congr fun row col => ?_
  have hph : ct.phase (castPoly s) = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg +
      (e * u_epk + e₁ - e₀ * s)) := by
    simp [ct, phase_encryptDet_keyGenDet, add_comm]
  exact BFV.batchEquiv_decrypt_automorphKeySwitch_swap hm ζ hprim b ℓ B_ksk hq_g ksk e_int
    he_int (castPoly s) hautk ct u (e * u_epk + e₁ - e₀ * s) hph
    (abs_pkNoise_le hs he hu he₀ he₁) hdec row col

private theorem bgv_pk_phase_spec {d q t B_s B_e B_u B_e' : ℕ} [NeZero t]
    (s e u_epk e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d)
    (msg : Negacyclic (ZMod t) d)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u_epk.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ)) :
    let v := centerLiftPoly msg + (t : ℤ) • (e * u_epk + e₁ - e₀ * s)
    (encryptDet t (keyGenDet t (castPoly s) a (castPoly e))
      (castPoly u_epk) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly msg))).phase
      (castPoly s) = castPoly v ∧
    castPoly (q := t) v = msg ∧
    ∀ i, |v.coeffs i| ≤ ((t / 2 + t * pkNoiseBound d B_s B_e B_u B_e' : ℕ) : ℤ) := by
  refine ⟨by simp [phase_encryptDet_keyGenDet, Algebra.smul_def, add_comm], ?_, fun i => ?_⟩
  · have htz : castPoly (q := t) ((t : ℤ) • (e * u_epk + e₁ - e₀ * s)) = 0 := by
      rw [show (t : ℤ) • (e * u_epk + e₁ - e₀ * s) = ((t : ℕ) : ℤ) • _ from rfl,
        BGV.castPoly_smul_nat, ZMod.natCast_self, zero_smul]
    simp only [map_add, htz, add_zero, castPoly_centerLiftPoly]
  · have h1 : |(centerLiftPoly msg).coeffs i| ≤ ((t / 2 : ℕ) : ℤ) := by
      rw [coeffs_centerLiftPoly, ← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (msg.coeffs i))
    have h2 : |((t : ℤ) • (e * u_epk + e₁ - e₀ * s)).coeffs i| ≤
        ((t * pkNoiseBound d B_s B_e B_u B_e' : ℕ) : ℤ) :=
      BGV.abs_natSmul_coeffs_le (abs_pkNoise_le hs he hu he₀ he₁) i
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (by simpa [Nat.cast_add] using add_le_add h1 h2)

/-- **End-to-end packed BGV public-key encrypt → column-rotate → slot-decrypt correctness**
(`η = t`): recovers `slotRotatePlainResidues r (slotMatrixResidues u)`. -/
theorem bgv_slotRotate_encryptDet_eq {m t q ℓ b r B_s B_e B_u B_e' B_ksk : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s e u_epk e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (sL : List ℕ)
    (hsL : decodePolyResidues (2 ^ m) q sL = castPoly s)
    (hautk : IsKSK b (castPoly s) (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly s))
      ksk fun j => (t : ℤ) • e_int j)
    (he_int : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u_epk.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ))
    (hq_g : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * ((t / 2 + t * pkNoiseBound (2 ^ m) B_s B_e B_u B_e') +
      t * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q) :
    let msg := (batchEquiv hm ζ hprim).symm u
    let ct := encryptDet t (keyGenDet t (castPoly s) a (castPoly e))
      (castPoly u_epk) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly msg))
    bgvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sL)
        (rotateSlotCtWord (2 ^ m) q b ℓ r (kskResidues ksk) (encodeCiphertext ct)) =
      slotRotatePlainResidues r (slotMatrixResidues u) := by
  have : NeZero q := ⟨by omega⟩
  intro msg ct
  rw [rotateSlotCtWord_eq b r ksk ct, bgvSlotDecryptWord_eq hm ζ hprim sL, hsL,
    slotRotatePlainResidues_eq]
  refine slotMatrixResidues_congr fun row col => ?_
  obtain ⟨hph, hmu, hv⟩ := bgv_pk_phase_spec s e u_epk e₀ e₁ a msg hs he hu he₀ he₁
  exact BGV.batchEquiv_decrypt_automorphKeySwitch_five_pow hm ζ hprim b ℓ B_ksk hq_g
    (castPoly s) ksk e_int he_int r hautk ct _ u hph hmu hv hdec row col

/-- **End-to-end packed BGV public-key encrypt → row-swap → slot-decrypt correctness**
(`η = t`): recovers `(slotMatrixResidues u).swap`. -/
theorem bgv_slotSwap_encryptDet_eq {m t q ℓ b B_s B_e B_u B_e' B_ksk : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s e u_epk e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (sL : List ℕ)
    (hsL : decodePolyResidues (2 ^ m) q sL = castPoly s)
    (hautk : IsKSK b (castPoly s)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s)) ksk
      fun j => (t : ℤ) • e_int j)
    (he_int : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u_epk.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ))
    (hq_g : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * ((t / 2 + t * pkNoiseBound (2 ^ m) B_s B_e B_u B_e') +
      t * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < q) :
    let msg := (batchEquiv hm ζ hprim).symm u
    let ct := encryptDet t (keyGenDet t (castPoly s) a (castPoly e))
      (castPoly u_epk) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly msg))
    bgvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sL)
        (swapSlotRowsCtWord (2 ^ m) q b ℓ (kskResidues ksk) (encodeCiphertext ct)) =
      (slotMatrixResidues u).swap := by
  have : NeZero q := ⟨by omega⟩
  intro msg ct
  rw [swapSlotRowsCtWord_eq b ksk ct, bgvSlotDecryptWord_eq hm ζ hprim sL, hsL,
    ← slotMatrixResidues_swap]
  refine slotMatrixResidues_congr fun row col => ?_
  obtain ⟨hph, hmu, hv⟩ := bgv_pk_phase_spec s e u_epk e₀ e₁ a msg hs he hu he₀ he₁
  exact BGV.batchEquiv_decrypt_automorphKeySwitch_swap hm ζ hprim b ℓ B_ksk hq_g
    (castPoly s) ksk e_int he_int hautk ct _ u hph hmu hv hdec row col

/-! ### 3. Public-Key Encrypt-Then-Rotate Decryption-Failure Games -/

/-- Decryption-failure game for public-key encryption followed by word-level column rotation
`rotateSlotCtWord` using a caller-supplied deterministic rotation-key oracle `kskOf` (sampling
the rotation key and its error tail is not modeled here): samples `(pk, sk) ← F.keyGen κ` and
`ct ← F.encrypt κ pk msg`, rotates `ct` under `kskOf sk`, and checks whether `dec sk` fails to
recover the true rotated slot matrix `slotRotatePlainResidues r slots`. -/
@[expose] noncomputable def pkSlotRotateDecryptErrorGame (F : Family) (b ℓ r : ℕ)
    (kskOf : List Bool → List (List ℕ × List ℕ))
    (dec : List Bool → List Bool → List ℕ × List ℕ)
    (msg : List Bool) (slots : List ℕ × List ℕ) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (pk, sk) ← F.keyGen κ
    let ct ← F.encrypt κ pk msg
    return decide (dec sk (rotateSlotCtWord (F.d κ) (F.q κ) b ℓ r (kskOf sk) ct) ≠
      slotRotatePlainResidues r slots)

private theorem pkSlotRotateDecrypt_eq_of_dim_eq {m q η b ℓ r B_s B_e B_u B_e' : ℕ} [NeZero q]
    {d : ℕ} (h : d = 2 ^ m) (P : Negacyclic ℤ (2 ^ m) → Prop)
    (dec : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (s e u_epk e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (sL : List ℕ)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (msg : Negacyclic (ZMod q) (2 ^ m))
    (target : List ℕ × List ℕ)
    (hsL : decodePolyResidues d q sL = castPoly s)
    (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) (he : ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hu : ∀ i, |u_epk.coeffs i| ≤ (B_u : ℤ)) (he₀ : ∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ)) (hP : P (h ▸ s))
    (hok : ∀ (s' e' u' e0' e1' : Negacyclic ℤ (2 ^ m)) (a' : Negacyclic (ZMod q) (2 ^ m)),
      decodePolyResidues (2 ^ m) q sL = castPoly s' →
      (∀ i, |s'.coeffs i| ≤ (B_s : ℤ)) → (∀ i, |e'.coeffs i| ≤ (B_e : ℤ)) →
      (∀ i, |u'.coeffs i| ≤ (B_u : ℤ)) → (∀ i, |e0'.coeffs i| ≤ (B_e' : ℤ)) →
      (∀ i, |e1'.coeffs i| ≤ (B_e' : ℤ)) → P s' →
      dec (2 ^ m) (encList encNat sL)
        (rotateSlotCtWord (2 ^ m) q b ℓ r (kskResidues ksk)
          (encodeCiphertext (encryptDet η (keyGenDet η (castPoly s') a' (castPoly e'))
            (castPoly u') (castPoly e0') (castPoly e1') msg))) = target) :
    dec d (encList encNat sL)
      (rotateSlotCtWord d q b ℓ r (kskResidues ksk)
        (encodeCiphertext (encryptDet η (keyGenDet η (castPoly s) a (castPoly e))
          (castPoly u_epk) (castPoly e₀) (castPoly e₁)
          (decodePolyResidues d q (coeffResidues msg))))) = target := by
  subst h
  rw [decodePolyResidues_coeffResidues]
  exact hok s e u_epk e₀ e₁ a hsL hs he hu he₀ he₁ hP

/-- Conditional BFV public-key encrypt-then-rotate failure bound (`F.η κ = 1`): assumes the
rotation key is supplied by a deterministic oracle `kskOf` that returns a valid automorphism key
with error at most `B_ksk` for every bounded secret `s`; sampling the rotation key and its error
tail is not modeled here. Under the combined BFV noise budget, failure against the true target
`slotRotatePlainResidues r (slotMatrixResidues u)` is at most the five-tail union bound. -/
theorem succProbability_pkBFVSlotRotateDecryptErrorGame_le_of_validKSK
    {m t b ℓ r B_s B_e B_u B_e' B_ksk : ℕ}
    [Fact t.Prime] (F : Family) (κ : ℕ) (hm : 1 ≤ m) (hd : F.d κ = 2 ^ m) (hη : F.η κ = 1)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (kskOf : List Bool → List (List ℕ × List ℕ))
    (hks : ∀ (s : Negacyclic ℤ (F.d κ)) (sL : List ℕ),
      decodePolyResidues (F.d κ) (F.q κ) sL = castPoly s →
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      ∃ (ksk : KeySwitchKey (2 ^ m) (F.q κ) ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m)),
        kskOf (encList encNat sL) = kskResidues ksk ∧
        IsKSK b (castPoly (hd ▸ s))
          (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly (hd ▸ s))) ksk e_int ∧
        ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hq_g : F.q κ ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (t * (pkNoiseBound (2 ^ m) B_s B_e B_u B_e' +
      ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + F.q κ % t) + (F.q κ % t) * (t - 1)) < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    let msg := (bfvSlotEncodeWord (2 ^ m) (F.q κ) t ζ.val (slotMatrixResidues u)).getD []
    Game.succProbability (pkSlotRotateDecryptErrorGame F b ℓ r kskOf
      (bfvSlotDecryptWord (F.d κ) t (F.q κ) ζ.val) msg (slotMatrixResidues u) κ) ≤
      δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  have : NeZero (F.q κ) := ⟨by omega⟩
  intro msg
  refine succProbability_pkEncrypt_bind_le F κ msg B_s B_e B_u B_e' B_e'
    (fun sk ct => decide (bfvSlotDecryptWord (F.d κ) t (F.q κ) ζ.val sk
      (rotateSlotCtWord (F.d κ) (F.q κ) b ℓ r (kskOf sk) ct) ≠
        slotRotatePlainResidues r (slotMatrixResidues u)))
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1
    fun s e u_epk e₀ e₁ a sL hsL hs he hu he0 he1 => ?_
  obtain ⟨ksk, e_int, hksk, hautk, he_int⟩ := hks s sL hsL hs
  have hmsg : msg = encList encNat (coeffResidues (castPoly (q := F.q κ)
      ((BFV.delta (F.q κ) t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u)))) := by
    simp [msg, bfvSlotEncodeWord_eq hm ζ hprim u]
  rw [decide_eq_false_iff_not, not_not, hksk, hmsg, hη, Decoder.decode_enc]
  let m_q := castPoly (q := F.q κ)
    ((BFV.delta (F.q κ) t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u))
  exact pkSlotRotateDecrypt_eq_of_dim_eq (m := m) (q := F.q κ) (η := 1) hd
    (fun s' => IsKSK b (castPoly s') (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly s'))
      ksk e_int)
    (fun d' => bfvSlotDecryptWord d' t (F.q κ) ζ.val) s e u_epk e₀ e₁ a sL ksk m_q
    (slotRotatePlainResidues r (slotMatrixResidues u)) hsL hs he hu he0 he1 hautk
    fun s' e' u' e0' e1' a' hsL' hs' he' hu' he0' he1' hautk' =>
      bfv_slotRotate_encryptDet_eq hm ζ hprim s' e' u' e0' e1' a' ksk e_int u sL hsL'
        hautk' he_int hs' he' hu' he0' he1' hq_g hdec

/-- Conditional BGV public-key encrypt-then-rotate failure bound (`F.η κ = t`): assumes the
rotation key is supplied by a deterministic oracle `kskOf` that returns a valid `t`-scaled
automorphism key with error at most `B_ksk` for every bounded secret `s`; sampling the rotation
key and its error tail (e.g., via `bgvKeyGenWithEvalKeys`) is not modeled here. Under the
combined BGV noise budget, failure against the true target
`slotRotatePlainResidues r (slotMatrixResidues u)` is at most the five-tail union bound. -/
theorem succProbability_pkBGVSlotRotateDecryptErrorGame_le_of_validKSK
    {m t b ℓ r B_s B_e B_u B_e' B_ksk : ℕ}
    [Fact t.Prime] (F : Family) (κ : ℕ) (hm : 1 ≤ m) (hd : F.d κ = 2 ^ m) (hη : F.η κ = t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (kskOf : List Bool → List (List ℕ × List ℕ))
    (hks : ∀ (s : Negacyclic ℤ (F.d κ)) (sL : List ℕ),
      decodePolyResidues (F.d κ) (F.q κ) sL = castPoly s →
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      ∃ (ksk : KeySwitchKey (2 ^ m) (F.q κ) ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m)),
        kskOf (encList encNat sL) = kskResidues ksk ∧
        IsKSK b (castPoly (hd ▸ s))
          (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly (hd ▸ s))) ksk
          (fun j => (t : ℤ) • e_int j) ∧
        ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hq_g : F.q κ ≤ 2 ^ (ℓ * b))
    (hdec : 2 * ((t / 2 + t * pkNoiseBound (2 ^ m) B_s B_e B_u B_e') +
      t * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    let msg := (bgvSlotEncodeWord (2 ^ m) (F.q κ) t ζ.val (slotMatrixResidues u)).getD []
    Game.succProbability (pkSlotRotateDecryptErrorGame F b ℓ r kskOf
      (bgvSlotDecryptWord (F.d κ) t (F.q κ) ζ.val) msg (slotMatrixResidues u) κ) ≤
      δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  have : NeZero (F.q κ) := ⟨by omega⟩
  intro msg
  refine succProbability_pkEncrypt_bind_le F κ msg B_s B_e B_u B_e' B_e'
    (fun sk ct => decide (bgvSlotDecryptWord (F.d κ) t (F.q κ) ζ.val sk
      (rotateSlotCtWord (F.d κ) (F.q κ) b ℓ r (kskOf sk) ct) ≠
        slotRotatePlainResidues r (slotMatrixResidues u)))
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1
    fun s e u_epk e₀ e₁ a sL hsL hs he hu he0 he1 => ?_
  obtain ⟨ksk, e_int, hksk, hautk, he_int⟩ := hks s sL hsL hs
  have hmsg : msg = encList encNat (coeffResidues (castPoly (q := F.q κ)
      (centerLiftPoly ((batchEquiv hm ζ hprim).symm u)))) := by
    simp [msg, bgvSlotEncodeWord_eq hm ζ hprim u]
  rw [decide_eq_false_iff_not, not_not, hksk, hmsg, hη, Decoder.decode_enc]
  let m_q := castPoly (q := F.q κ) (centerLiftPoly ((batchEquiv hm ζ hprim).symm u))
  exact pkSlotRotateDecrypt_eq_of_dim_eq (m := m) (q := F.q κ) (η := t) hd
    (fun s' => IsKSK b (castPoly s') (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly s'))
      ksk fun j => (t : ℤ) • e_int j)
    (fun d' => bgvSlotDecryptWord d' t (F.q κ) ζ.val) s e u_epk e₀ e₁ a sL ksk m_q
    (slotRotatePlainResidues r (slotMatrixResidues u)) hsL hs he hu he0 he1 hautk
    fun s' e' u' e0' e1' a' hsL' hs' he' hu' he0' he1' hautk' =>
      bgv_slotRotate_encryptDet_eq hm ζ hprim s' e' u' e0' e1' a' ksk e_int u sL hsL'
        hautk' he_int hs' he' hu' he0' he1' hq_g hdec

/-- Exact `= 1` failure criterion for `pkSlotRotateDecryptErrorGame`: if every outcome in the
sampler supports yields a mismatch against `slotRotatePlainResidues r slots` for every mask `aL`,
then the failure game succeeds with probability `1`. -/
theorem succProbability_pkSlotRotateDecryptErrorGame_eq_one (F : Family) (b ℓ r : ℕ)
    (kskOf : List Bool → List (List ℕ × List ℕ))
    (dec : List Bool → List Bool → List ℕ × List ℕ)
    (msg : List Bool) (slots : List ℕ × List ℕ) (κ : ℕ)
    (hbad : ∀ aL,
      ∀ sL ∈ (ProbComp.eval (F.sampleS κ)).support,
      ∀ eL ∈ (ProbComp.eval (F.sampleEPk κ)).support,
      ∀ uL ∈ (ProbComp.eval (F.sampleU κ)).support,
      ∀ e0L ∈ (ProbComp.eval (F.sampleE0 κ)).support,
      ∀ e1L ∈ (ProbComp.eval (F.sampleE1 κ)).support,
      let pk := keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) sL)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) eL)
      let ct := encodeCiphertext (encryptDet (F.η κ) pk
        (decodePolyResidues (F.d κ) (F.q κ) uL) (decodePolyResidues (F.d κ) (F.q κ) e0L)
        (decodePolyResidues (F.d κ) (F.q κ) e1L)
        (decodePolyResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg)))
      dec (encList encNat sL)
          (rotateSlotCtWord (F.d κ) (F.q κ) b ℓ r (kskOf (encList encNat sL)) ct) ≠
        slotRotatePlainResidues r slots) :
    Game.succProbability (pkSlotRotateDecryptErrorGame F b ℓ r kskOf dec msg slots κ) = 1 := by
  have hpure : pkSlotRotateDecryptErrorGame F b ℓ r kskOf dec msg slots κ = PMF.pure true := by
    unfold pkSlotRotateDecryptErrorGame
    simp only [pmf_norm, Family.eval_keyGen, Family.eval_encrypt]
    refine PMF.bind_eq_pure_of_forall_mem_support fun aL _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun sL hsL =>
      PMF.bind_eq_pure_of_forall_mem_support fun eL heL =>
      PMF.bind_eq_pure_of_forall_mem_support fun uL huL =>
      PMF.bind_eq_pure_of_forall_mem_support fun e0L he0L =>
      PMF.bind_eq_pure_of_forall_mem_support fun e1L he1L => by
        simp [hbad aL sL hsL eL heL uL huL e0L he0L e1L he1L]
  simp [hpure, Game.succProbability]

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private def witEK : Fin 6 → Negacyclic ℤ 4 := fun _ => ofCoeffs ![1, 0, 0, 0]

private def witRotKey (scale k : ℕ) (hk : Odd k) (s : Negacyclic (ZMod 4093) 4) :
    KeySwitchKey 4 4093 6 :=
  ⟨fun j =>
    let aj : Negacyclic (ZMod 4093) 4 := ofCoeffs ![3, 5, 7, 11]
    ⟨aj, aj * s + (2 ^ (j.val * 2) : ZMod 4093) • galoisAutomorph k hk s +
      castPoly ((scale : ℤ) • witEK j)⟩⟩

private theorem abs_witEK_le : ∀ j i, |(witEK j).coeffs i| ≤ 1 :=
  fun j i => by
    fin_cases j <;> fin_cases i <;> decide

private theorem witSlots_eq :
    slotMatrixResidues (![![15, 11], ![16, 13]] : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17) =
      ([15, 11], [16, 13]) := by
  decide

private theorem witZ_val : (2 : ZMod 17).val = 2 :=
  ZMod.val_natCast_of_lt (by decide)

private noncomputable def witRotFamily (ηVal : ℕ) (sL eL uL e0L e1L : List ℕ) : Family where
  d _ := 4
  q _ := 4093
  η _ := ηVal
  sampleS _ := pure sL
  sampleEPk _ := pure eL
  sampleU _ := pure uL
  sampleE0 _ := pure e0L
  sampleE1 _ := pure e1L

private theorem isKSK_witRotKey (scale k : ℕ) (hk : Odd k) (s : Negacyclic (ZMod 4093) 4) :
    IsKSK 2 s (galoisAutomorph k hk s) (witRotKey scale k hk s)
      (fun j => (scale : ℤ) • witEK j) :=
  fun j => by
    simp only [witRotKey, Ciphertext.phase]
    abel

-- W1a: Non-degenerate `m = 2, d = 4, t = 17, q = 4093, ζ = 2, b = 2, ℓ = 6` witness with distinct
-- nonzero slots `([15, 11], [16, 13])`, nonzero secret/errors, and nonzero KSK error (`B_ksk = 1`):
-- verifies BFV & BGV rotation (`r = 1`, `r = 5` wrapping mod `2`) and row-swap decryption.
private example :
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![15, 11], ![16, 13]]
    let s : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, -1, 1, 0]
    let e : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, 0, -1, 0]
    let a : Negacyclic (ZMod 4093) (2 ^ 2) := ofCoeffs ![3, 5, 7, 11]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let sL := polyResidues (castPoly (q := 4093) s).coeffs
    let ctBfv := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e))
      (castPoly e) (castPoly e) (castPoly e)
      (castPoly ((BFV.delta 4093 17 : ℤ) • BFV.plainLift
        ((batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim).symm u)))
    let ctBgv := encryptDet 17 (keyGenDet 17 (castPoly s) a (castPoly e))
      (castPoly e) (castPoly e) (castPoly e)
      (castPoly (centerLiftPoly ((batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim).symm u)))
    bfvSlotDecryptWord 4 17 4093 2 (encList encNat sL)
        (rotateSlotCtWord 4 4093 2 6 1
          (kskResidues (witRotKey 1 (5 ^ 1) (Odd.pow odd_five) (castPoly s)))
          (encodeCiphertext ctBfv)) = ([11, 15], [13, 16]) ∧
      bfvSlotDecryptWord 4 17 4093 2 (encList encNat sL)
        (swapSlotRowsCtWord 4 4093 2 6
          (kskResidues (witRotKey 1 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s)))
          (encodeCiphertext ctBfv)) = ([16, 13], [15, 11]) ∧
      bgvSlotDecryptWord 4 17 4093 2 (encList encNat sL)
        (rotateSlotCtWord 4 4093 2 6 5
          (kskResidues (witRotKey 17 (5 ^ 5) (Odd.pow odd_five) (castPoly s)))
          (encodeCiphertext ctBgv)) = ([11, 15], [13, 16]) ∧
      bgvSlotDecryptWord 4 17 4093 2 (encList encNat sL)
        (swapSlotRowsCtWord 4 4093 2 6
          (kskResidues (witRotKey 17 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s)))
          (encodeCiphertext ctBgv)) = ([16, 13], [15, 11]) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro u s e a hprim sL ctBfv ctBgv
  have hs : ∀ i, |s.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have he : ∀ i, |e.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have hsL : decodePolyResidues 4 4093 sL = castPoly s := decodePolyResidues_polyResidues _
  have hsl : slotMatrixResidues u = ([15, 11], [16, 13]) := witSlots_eq
  have h4 : 2 ^ 2 = 4 := rfl
  have hrot1 : slotRotatePlainResidues 1 ([15, 11], [16, 13]) = ([11, 15], [13, 16]) := by decide
  have hrot5 : slotRotatePlainResidues 5 ([15, 11], [16, 13]) = ([11, 15], [13, 16]) := by decide
  have hks1 : IsKSK 2 (castPoly s) (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (castPoly s))
      (witRotKey 1 (5 ^ 1) (Odd.pow odd_five) (castPoly s)) witEK := by
    simpa only [Nat.cast_one, one_smul] using
      isKSK_witRotKey 1 (5 ^ 1) (Odd.pow odd_five) (castPoly s)
  have hks7 : IsKSK 2 (castPoly s)
      (galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s))
      (witRotKey 1 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s)) witEK := by
    simpa only [Nat.cast_one, one_smul] using
      isKSK_witRotKey 1 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hsl, hrot1, witZ_val, h4] using bfv_slotRotate_encryptDet_eq (m := 2) (by decide)
      (2 : ZMod 17) hprim s e e e e a (witRotKey 1 (5 ^ 1) (Odd.pow odd_five) (castPoly s))
      witEK u sL hsL hks1 abs_witEK_le hs he he he he (by decide) (by norm_num [pkNoiseBound])
  · simpa only [hsl, witZ_val, h4, Prod.swap] using bfv_slotSwap_encryptDet_eq (m := 2) (by decide)
      (2 : ZMod 17) hprim s e e e e a
      (witRotKey 1 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s))
      witEK u sL hsL hks7 abs_witEK_le hs he he he he (by decide) (by norm_num [pkNoiseBound])
  · simpa only [hsl, hrot5, witZ_val, h4] using bgv_slotRotate_encryptDet_eq (m := 2) (by decide)
      (2 : ZMod 17) hprim s e e e e a (witRotKey 17 (5 ^ 5) (Odd.pow odd_five) (castPoly s))
      witEK u sL hsL (isKSK_witRotKey 17 (5 ^ 5) (Odd.pow odd_five) (castPoly s)) abs_witEK_le
      hs he he he he (by decide) (by norm_num [pkNoiseBound])
  · simpa only [hsl, witZ_val, h4, Prod.swap] using bgv_slotSwap_encryptDet_eq (m := 2) (by decide)
      (2 : ZMod 17) hprim s e e e e a
      (witRotKey 17 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s))
      witEK u sL hsL
      (isKSK_witRotKey 17 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) (castPoly s))
      abs_witEK_le hs he he he he (by decide) (by norm_num [pkNoiseBound])

-- W1b: Joint hypothesis satisfiability witness (`< 1`, using point-mass zero-tail samplers, not
-- a non-trivial tail evaluation) for both conditional BFV and BGV encrypt-then-rotate bounds at
-- `m = 2, d = 4, t = 17, q = 4093, ζ = 2, b = 2, ℓ = 6, r = 1`, with secret-dependent `kskOf`
-- carrying nonzero KSK error (`B_ksk = 1`) and bounded nonzero secret/errors (`B = 1`).
private example :
    let s : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, -1, 1, 0]
    let e : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, 0, -1, 0]
    let sL := polyResidues (castPoly (q := 4093) s).coeffs
    let eL := polyResidues (castPoly (q := 4093) e).coeffs
    let kskOf (scale : ℕ) (sk : List Bool) : List (List ℕ × List ℕ) :=
      kskResidues (witRotKey scale (5 ^ 1) (Odd.pow odd_five)
        (decodePolyResidues 4 4093 ((Decoder.list Decoder.nat).decode sk)))
    let msgBfv := (bfvSlotEncodeWord 4 4093 17 2 ([15, 11], [16, 13])).getD []
    let msgBgv := (bgvSlotEncodeWord 4 4093 17 2 ([15, 11], [16, 13])).getD []
    Game.succProbability (pkSlotRotateDecryptErrorGame (witRotFamily 1 sL eL eL eL eL)
      2 6 1 (kskOf 1) (bfvSlotDecryptWord 4 17 4093 2) msgBfv ([15, 11], [16, 13]) 0) < 1 ∧
      Game.succProbability (pkSlotRotateDecryptErrorGame (witRotFamily 17 sL eL eL eL eL)
        2 6 1 (kskOf 17) (bgvSlotDecryptWord 4 17 4093 2) msgBgv ([15, 11], [16, 13]) 0) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro s e sL eL kskOf msgBfv msgBgv
  let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![15, 11], ![16, 13]]
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
  have hsl : slotMatrixResidues u = ([15, 11], [16, 13]) := witSlots_eq
  have h4 : 2 ^ 2 = 4 := rfl
  have htS : Game.succProbability ((ProbComp.eval (pure sL)).map (exceedsBoundRes 4 4093 1)) ≤ 0 :=
    by simp [show exceedsBoundRes 4 4093 1 sL = false by decide, pmf_norm, Game.succProbability]
  have htE : Game.succProbability ((ProbComp.eval (pure eL)).map (exceedsBoundRes 4 4093 1)) ≤ 0 :=
    by simp [show exceedsBoundRes 4 4093 1 eL = false by decide, pmf_norm, Game.succProbability]
  refine ⟨?_, ?_⟩
  · have h := succProbability_pkBFVSlotRotateDecryptErrorGame_le_of_validKSK (m := 2) (t := 17)
      (b := 2) (ℓ := 6) (r := 1) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_ksk := 1)
      (witRotFamily 1 sL eL eL eL eL) 0 (by decide) rfl rfl (2 : ZMod 17) hprim u (kskOf 1)
      (fun (s' : Negacyclic ℤ 4) sL' hsL' _ =>
        ⟨witRotKey 1 (5 ^ 1) (Odd.pow odd_five) (castPoly s'), witEK,
          by
            simp only [kskOf, Decoder.decode_enc]
            dsimp only [witRotFamily] at hsL'
            rw [hsL']
            rfl,
          by
            have hk := isKSK_witRotKey 1 (5 ^ 1) (Odd.pow odd_five) (castPoly s')
            simp only [Nat.cast_one, one_smul] at hk
            exact hk,
          abs_witEK_le⟩)
      (by decide) (by norm_num [witRotFamily, pkNoiseBound]) 0 0 0 0 0 htS htE htE htE htE
    simpa only [msgBfv, hsl, witZ_val, h4, witRotFamily, add_zero] using h.trans_lt (by norm_num)
  · have h := succProbability_pkBGVSlotRotateDecryptErrorGame_le_of_validKSK (m := 2) (t := 17)
      (b := 2) (ℓ := 6) (r := 1) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_ksk := 1)
      (witRotFamily 17 sL eL eL eL eL) 0 (by decide) rfl rfl (2 : ZMod 17) hprim u (kskOf 17)
      (fun s' sL' hsL' _ =>
        ⟨witRotKey 17 (5 ^ 1) (Odd.pow odd_five) (castPoly s'), witEK,
          by
            simp only [kskOf, Decoder.decode_enc]
            dsimp only [witRotFamily] at hsL'
            rw [hsL']
            rfl,
          isKSK_witRotKey 17 (5 ^ 1) (Odd.pow odd_five) (castPoly s'), abs_witEK_le⟩)
      (by decide) (by norm_num [witRotFamily, pkNoiseBound]) 0 0 0 0 0 htS htE htE htE htE
    simpa only [msgBgv, hsl, witZ_val, h4, witRotFamily, add_zero] using h.trans_lt (by norm_num)

private theorem bfv_decrypt_4093_17_rot_add_one
    (s : Negacyclic (ZMod 4093) 4) (kskZ : KeySwitchKey 4 4093 6)
    (mPoly : Negacyclic (ZMod 17) 4)
    (hks : IsKSK 2 s (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) s) kskZ 0)
    (ct : Ciphertext 4 4093)
    (hph_ct : ct.phase s = castPoly ((BFV.delta 4093 17 : ℤ) • (BFV.plainLift mPoly + 1))) :
    BFV.decrypt 17 s (automorphKeySwitch 2 6 (5 ^ 1) (Odd.pow odd_five) kskZ ct) =
      galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (mPoly + 1) := by
  have hdelta : BFV.delta 4093 17 = 240 := by decide
  have hph_rot : (automorphKeySwitch 2 6 (5 ^ 1) (Odd.pow odd_five) kskZ ct).phase s =
      castPoly ((240 : ℤ) • (galoisAutomorph (5 ^ 1) (Odd.pow odd_five)
        (BFV.plainLift mPoly + 1))) := by
    have hks' := phase_automorphKeySwitch 2 6 (by decide : 4093 ≤ 2 ^ (6 * 2))
      (5 ^ 1) (Odd.pow odd_five) s kskZ 0
      (fun j => by simpa only [Pi.zero_apply, map_zero, add_zero] using hks j) ct
    rw [hph_ct, hdelta] at hks'
    simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Nat.cast_ofNat,
      ← mapPoly_galoisAutomorph, map_zsmul] using hks'
  ext i
  rw [BFV.decrypt, Negacyclic.coeffs_ofCoeffs, congrArg (fun p => p.coeffs i) hph_rot]
  have hbd := abs_le.mp (abs_galoisAutomorph_le (k := 5 ^ 1) (B := 16) (p := BFV.plainLift mPoly)
    (Odd.pow odd_five) (by decide) (fun j => by
      simpa only [BFV.coeffs_plainLift, Int.abs_natCast, Nat.cast_ofNat] using
        Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (ZMod.val_lt (mPoly.coeffs j)))) i)
  have h1bd := abs_le.mp (show |(1 : Negacyclic ℤ 4).coeffs i| ≤ 1 by fin_cases i <;> decide)
  set v := (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (BFV.plainLift mPoly) + 1).coeffs i
  have hv_eq : v = (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (BFV.plainLift mPoly)).coeffs i +
      (1 : Negacyclic ℤ 4).coeffs i := rfl
  have hcast : (castPoly (q := 4093) ((240 : ℤ) • (galoisAutomorph (5 ^ 1) (Odd.pow odd_five)
      (BFV.plainLift mPoly + 1)))).coeffs i = ((240 * v : ℤ) : ZMod 4093) := by
    rw [map_add, map_one, show (240 : ℤ) = ((240 : ℕ) : ℤ) from rfl, BGV.castPoly_smul_nat,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    simp [v, castPoly]
  rw [hcast, ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide),
    show (2 * ((17 : ℕ) : ℤ) * (240 * v) + ((4093 : ℕ) : ℤ)) / (2 * ((4093 : ℕ) : ℤ)) = v by
      omega]
  change (castPoly (q := 17) (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (BFV.plainLift mPoly) + 1)
    ).coeffs i = (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (mPoly + 1)).coeffs i
  rw [map_add, mapPoly_galoisAutomorph, map_add, map_one, BFV.castPoly_plainLift, map_one]

-- W1c: True-target `= 1` overflow failure witness at `m = 2, d = 4, t = 17, q = 4093, ζ = 2,
-- r = 1`: large constant error `e₁ = [240, 0, 0, 0]` shifts the rotated BFV plaintext by `+1`,
-- corrupting slot `(0, 0)` of the true target `([11, 15], [13, 16])` for every mask `aL`.
private example :
    let zL : List ℕ := [0, 0, 0, 0]
    let sL : List ℕ := [1, 0, 0, 0]
    let e1L : List ℕ := [240, 0, 0, 0]
    let msgBfv := (bfvSlotEncodeWord 4 4093 17 2 ([15, 11], [16, 13])).getD []
    let kskZ : KeySwitchKey 4 4093 6 :=
      ⟨fun j => ⟨0, (2 ^ (j.val * 2) : ZMod 4093) •
        galoisAutomorph (5 ^ 1) (Odd.pow odd_five) (decodePolyResidues 4 4093 sL)⟩⟩
    Game.succProbability (pkSlotRotateDecryptErrorGame (witRotFamily 1 sL zL zL zL e1L)
      2 6 1 (fun _ => kskResidues kskZ) (bfvSlotDecryptWord 4 17 4093 2)
      msgBfv ([15, 11], [16, 13]) 0) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro zL sL e1L msgBfv kskZ
  let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![15, 11], ![16, 13]]
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
  refine succProbability_pkSlotRotateDecryptErrorGame_eq_one _ 2 6 1 _ _ msgBfv _ 0 ?_
  intro aL sL' hsL' eL' heL' uL' huL' e0L' he0L' e1L' he1L'
  simp only [witRotFamily, pmf_norm, PMF.support_pure, Set.mem_singleton_iff]
    at hsL' heL' huL' he0L' he1L'
  subst hsL' heL' huL' he0L' he1L'
  let mPoly := (batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim).symm u
  have henc := bfvSlotEncodeWord_eq (m := 2) (by decide) (q := 4093) (t := 17) (2 : ZMod 17) hprim u
  rw [witZ_val] at henc
  have hmsg : msgBfv = encList encNat (coeffResidues (castPoly (q := 4093)
      ((BFV.delta 4093 17 : ℤ) • BFV.plainLift mPoly))) := by
    rw [show msgBfv = (bfvSlotEncodeWord 4 4093 17 2 (slotMatrixResidues u)).getD [] from
      by rw [witSlots_eq], show bfvSlotEncodeWord 4 4093 17 2 _ = _ from henc, Option.getD_some]
  have h0d : decodePolyResidues 4 4093 zL = (0 : Negacyclic (ZMod 4093) 4) :=
    Negacyclic.ext (funext fun i => by fin_cases i <;> decide)
  have h1 : (decodePolyResidues 4 4093 e1L : Negacyclic (ZMod 4093) 4) =
      castPoly ((240 : ℤ) • (1 : Negacyclic ℤ 4)) :=
    Negacyclic.ext (funext fun i => by fin_cases i <;> decide)
  dsimp only [witRotFamily]
  rw [hmsg, Decoder.decode_enc, decodePolyResidues_coeffResidues, h0d]
  let ct := encryptDet 1 (keyGenDet 1 (decodePolyResidues 4 4093 sL)
    (decodePolyResidues 4 4093 aL) 0) 0 0 (decodePolyResidues 4 4093 e1L)
    (castPoly ((BFV.delta 4093 17 : ℤ) • BFV.plainLift mPoly))
  have hdec_eq := bfv_decrypt_4093_17_rot_add_one (decodePolyResidues 4 4093 sL) kskZ mPoly
    (fun j => by simp [kskZ, Ciphertext.phase]) ct
    (by
      rw [phase_encryptDet_keyGenDet, h1]
      simp [BFV.delta, smul_add, add_comm])
  change bfvSlotDecryptWord (2 ^ 2) 17 4093 (2 : ZMod 17).val (encList encNat sL)
      (rotateSlotCtWord (2 ^ 2) 4093 2 6 1 (kskResidues kskZ) (encodeCiphertext ct)) ≠
    slotRotatePlainResidues 1 ([15, 11], [16, 13])
  rw [rotateSlotCtWord_eq (m := 2) 2 1 kskZ,
    bfvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim sL,
    show decodePolyResidues (2 ^ 2) 4093 sL = decodePolyResidues 4 4093 sL from rfl,
    hdec_eq, ← witSlots_eq, slotRotatePlainResidues_eq]
  intro heq
  let c0 : Fin (2 ^ 2 / 2) := ⟨0, by decide⟩
  have hval : ((batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim)
      (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) mPoly) 0 c0 + 1).val = (u 0 (rotCol 1 c0)).val :=
    by simpa [slotMatrixResidues, map_add, map_one, List.ofFn_succ, c0, u] using
      congrArg (fun p => p.1.headD 0) heq
  rw [batchEquiv_galois_five_pow, RingEquiv.apply_symm_apply] at hval
  exact Nat.one_ne_zero (by
    simpa [ZMod.val_one, ZMod.val_zero] using
      congrArg ZMod.val (show (1 : ZMod 17) = 0 by simpa using ZMod.val_injective 17 hval))

-- W2: Boundary checks (`d = 0`, `q = 0`, `ℓ = 0`, `b = 0`, `r = 0`, `d = 1`, plus agreement
-- boundaries `automorphSlotCtWord_eq` at `d = 0, q = 0` and `rotateSlotCtWord_eq` at `m = 0`).
private example :
    (∀ (q b ℓ k r : ℕ) (ksk : List (List ℕ × List ℕ)) (ct : List Bool),
      automorphSlotCtWord 0 q b ℓ k ksk ct = ctWord 0 q [] [] ∧
        rotateSlotCtWord 0 q b ℓ r ksk ct = ctWord 0 q [] [] ∧
        swapSlotRowsCtWord 0 q b ℓ ksk ct = ctWord 0 q [] [] ∧
        rotateSlotCtWord 1 q b ℓ r ksk ct = automorphSlotCtWord 1 q b ℓ 1 ksk ct ∧
        rotateSlotCtWord 4 4093 2 6 0 ksk ct = automorphSlotCtWord 4 4093 2 6 1 ksk ct ∧
        automorphSlotCtWord 4 0 2 6 5 [] ct =
          ctWord 4 0 (List.replicate 4 0)
            (padResidues 4 0 (galoisAutomorphResidues 4 0 5
              (padResidues 4 0 ((decodeRLWEBatchResidues 1 4 ct).2.headD [])))) ∧
        automorphSlotCtWord 4 4093 0 0 5 [] ct =
          automorphSlotCtWord 4 4093 2 0 5 [] ct) ∧
      (∀ (ℓ b k : ℕ) (hk : Odd k) (ksk : KeySwitchKey 0 0 ℓ) (ct : Ciphertext 0 0),
        automorphSlotCtWord 0 0 b ℓ k (kskResidues ksk) (encodeCiphertext ct) =
          encodeCiphertext (automorphKeySwitch b ℓ k hk ksk ct)) ∧
      (∀ (q ℓ : ℕ) [NeZero q] (b r : ℕ) (ksk : KeySwitchKey (2 ^ 0) q ℓ)
          (ct : Ciphertext (2 ^ 0) q),
        rotateSlotCtWord (2 ^ 0) q b ℓ r (kskResidues ksk) (encodeCiphertext ct) =
          encodeCiphertext (automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct)) :=
  ⟨fun q b ℓ k r ksk ct =>
    ⟨automorphSlotCtWord_zero_dim q b ℓ k ksk ct,
      automorphSlotCtWord_zero_dim q b ℓ _ ksk ct,
      automorphSlotCtWord_zero_dim q b ℓ _ ksk ct,
      by simp [rotateSlotCtWord],
      by simp [rotateSlotCtWord, powMod],
      by
        have hsub0 : ∀ l : List ℕ, subResidues 0 (padResidues 4 0 l) (List.replicate 4 0) =
            padResidues 4 0 l := fun l => by
          simp [subResidues, padResidues, List.range_succ]
        have hq0 : ∀ p : List ℕ × List ℕ,
            keySwitchResidues 4 0 2 6 [] p = (List.replicate 4 0, padResidues 4 0 p.2) :=
          fun p => Prod.ext rfl (hsub0 p.2)
        simp only [automorphSlotCtWord, automorphKeySwitchResidues, hq0]
        rfl,
      rfl⟩,
    fun _ b k hk ksk ct => automorphSlotCtWord_eq (fun h => absurd rfl h) b k hk ksk ct,
    fun _ _ _ b r ksk ct => rotateSlotCtWord_eq b r ksk ct⟩

end Cslib.Crypto.RLWE.PublicKey
