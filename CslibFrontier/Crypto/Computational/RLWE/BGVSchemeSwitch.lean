/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Crypto.Computational.RLWE.TreePack
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Packed BGV ↔ TFHE Bidirectional Scheme Switching

Formalizes deterministic bidirectional switching between packed BGV ciphertexts over the
`2 × (2 ^ m / 2)` CRT slot encoding (`SlotBatching.batchEquiv` in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`) and `Vector`-materialized
dimension-`2 ^ m` scalar LWE/TFHE ciphertexts (`LWECiphertext`), yielding exact slotwise
non-polynomial lookup-table (`LUT`) evaluation on packed BGV ciphertexts using standard
unmodified `TreePack.packLWEsScaled` and `SchemeSwitch.lweEvalLUT` (no special `t`-scaled
expansion or bootstrapping keys):

1. **Exact `BGV slots → MSB-scaled LWE`** (`bgvSlotsToLWENoiseBound`, `bgvSlotsToLWE`,
   `bgvSlotsToLWE_phase_and_noise_le`): applies `SlotBatching.fullLinear` with
   `SlotBatching.slotToCoeffMat` (`materializeCiphertext`), scales the LSB BGV ciphertext by
   `((q / t : ℕ) : ZMod q)` via `BGV.bgvScalarMul`, and extracts all `2 ^ m` coefficients via
   `SchemeSwitch.sampleExtractAt` into a `Vector (LWECiphertext (2 ^ m) q) (2 ^ m)` (materialized
   via `materializeLWECt`). Using `((t * (q / t) : ℕ) : ZMod q) = -((q % t : ℕ) : ZMod q)`, the
   resulting LWE noise satisfies `|e_r| ≤ (q % t) * ((B_lin + (t - 1)) / t)` (with zero
   multiplicative blowup when `q ≡ 1 (mod t)`).
2. **Exact `MSB-scaled LWE → BGV slots`** (`lweToBGVSlotsNoiseBound`, `lweToBGVSlots`,
   `bgv_batchEquiv_decrypt_lweToBGVSlots`): packs `2 ^ m` LWE ciphertexts encrypting
   `(((-(q % t : ℕ) : ZMod t)⁻¹ * w_r).val * (q / t : ℕ)) + e_r` via unmodified
   `TreePack.packLWEsScaled` (`m` expansion keys, odd `q`, unit gain), multiplies the packed RLWE
   ciphertext by `(t : ZMod q)` via `BGV.bgvScalarMul` (zero keys, zero multiplicative noise blowup
   on `e_pack`; exact additive `q % t` wrap term), cancels
   `-(q % t)` against `(-(q % t))⁻¹` modulo `t` when `Nat.Coprime q t`, and applies
   `SlotBatching.fullLinear` with `SlotBatching.coeffToSlotMat` to recover every slot exactly via
   `SlotBatching.bgv_batchEquiv_decrypt_fullLinear`.
3. **End-to-end exact slotwise BGV LUT evaluation** (`bgvEvalLUT`,
   `bgv_batchEquiv_decrypt_bgvEvalLUT`): composes `bgvSlotsToLWE`, per-slot
   `SchemeSwitch.lweEvalLUT` (absorbing the `(-(q % t))⁻¹` pre-twist into the plaintext LUT `f`),
   and `lweToBGVSlots` to recover exact `g row col : ZMod t` simultaneously in every slot
   `(row, col)` for any negacyclic LUT `f` satisfying the slotwise flatness condition.

## Scope

All results are deterministic algebraic identities and worst-case `ℓ_∞` noise bounds for the
`2 × (2 ^ m / 2)` CRT slot layout (`1 ≤ m`, prime `t`, primitive `2 * 2 ^ m`-th root `ζ : ZMod t`,
and odd `q` coprime to `t` for `lweToBGVSlots` and `bgvEvalLUT`). Every public definition is
computable (`0` `noncomputable` definitions), `fullLinear` and `BGV.bgvScalarMul` intermediates are
materialized via `materializeCiphertext`, and multi-ciphertext outputs are materialized in `Vector`
via `materializeLWECt`; `bgvSlotsToLWE` and `lweToBGVSlots` take precomputed BSGS diagonals
`diagSame, diagCross`, and `bgvEvalLUT` invokes `bgvSlotsToLWE`, per-slot `lweEvalLUT`, and
`lweToBGVSlots` directly with no asymptotic runtime claim proved.

This module completes the bidirectional scheme-switching triad alongside approximate CKKS
switching (`CslibFrontier/Crypto/Computational/RLWE/SchemeSwitch.lean`, via `InspiRING.pack`) and
exact BFV switching (`CslibFrontier/Crypto/Computational/RLWE/BFVSchemeSwitch.lean`, via
`TreePack.packLWEsScaled`). In `bgvSlotsToLWE_phase_and_noise_le`, all dimension, key, diagonal,
and input hypotheses are guarded on `q ≠ 0 →` (at `q = 0`, `q / t = 0` and `q % t = 0` yield
identically zero extracted ciphertexts); `bgv_batchEquiv_decrypt_lweToBGVSlots` and
`bgv_batchEquiv_decrypt_bgvEvalLUT` derive `0 < q` from `hdec`. Because blind rotation shares ring
dimension `2 ^ m ≤ t / 2` and nonzero binary secrets enforce flatness radius `≥ 1`, arbitrary
pointwise functions on `[0, t / 2)` without local flatness are not covered; full-domain
non-negacyclic LUTs on `[0, t)`, security reductions, prime-power plaintext moduli, and native
runtime certificates are also out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvSlotsToLWENoiseBound`,
  `Cslib.Crypto.RLWE.BGVSchemeSwitch.lweToBGVSlotsNoiseBound`: closed-form worst-case `ℓ_∞` noise
  bounds for `bgvSlotsToLWE` and `lweToBGVSlots` (tracking exact `q % t` scaling factors).
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvSlotsToLWE`: forward `BGV slots → MSB-scaled LWE` switch
  returning a materialized `Vector (LWECiphertext (2 ^ m) q) (2 ^ m)`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.lweToBGVSlots`: inverse `MSB-scaled LWE → BGV slots` switch
  via unmodified `TreePack.packLWEsScaled`, `BGV.bgvScalarMul`, and `SlotBatching.fullLinear`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvEvalLUT`: end-to-end exact slotwise LUT evaluation
  composing `bgvSlotsToLWE`, per-slot `SchemeSwitch.lweEvalLUT`, and `lweToBGVSlots`.

## Main results

* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvSlotsToLWE_phase_and_noise_le`: exact MSB-scaled LWE
  phases and worst-case `ℓ_∞` noise bound across all `2 ^ m` extracted ciphertexts (`q ≠ 0 →`
  guards).
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgv_batchEquiv_decrypt_lweToBGVSlots`: exact slotwise BGV
  decryption recovery for `lweToBGVSlots` (`0 < q` derived from `hdec`).
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvEvalLUT_eq_zero`: zero-collapse lemma for `bgvEvalLUT`
  whenever `n₁ = 0`, `n₂ = 0`, or `q ∣ t`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgv_batchEquiv_decrypt_bgvEvalLUT`: end-to-end exact
  slotwise BGV decryption recovering `g row col` simultaneously in every slot `(row, col)` under
  the modulo-`2 * 2 ^ m` approximation, flatness, and noise-budget guards (`0 < q` derived from
  `hdec`).

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS 12726, pp. 460–479, Springer, 2021.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGVSchemeSwitch

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open Cslib.Crypto.RLWE.SlotBatching Cslib.Crypto.RLWE.SchemeSwitch
open Cslib.Crypto.RLWE.TreePack Cslib.Crypto.RLWE.TFHE

/-! ### 1. Exact `BGV slots → MSB-scaled LWE` Switching -/

/-- Closed-form worst-case `ℓ_∞` noise bound for `bgvSlotsToLWE`, tracking the exact `(q % t)`
factor from `t * (q / t) ≡ -(q % t) (mod q)`. -/
@[expose] def bgvSlotsToLWENoiseBound (m t q b ℓ n₁ n₂ B_ksk B_d B_v : ℕ) : ℕ :=
  let B_lin := 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
    t * ((2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
      (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk))
  (q % t) * ((B_lin + (t - 1)) / t)

/-- Forward `BGV slots → MSB-scaled LWE` switch: applies `SlotBatching.fullLinear` with
precomputed BSGS diagonals `diagSame, diagCross`, scales by `((q / t : ℕ) : ZMod q)` via
`BGV.bgvScalarMul`, and extracts all `2 ^ m` coefficients via `SchemeSwitch.sampleExtractAt` into
a materialized `Vector (LWECiphertext (2 ^ m) q) (2 ^ m)`. -/
@[expose] def bgvSlotsToLWE {m q ℓ n₁ n₂ : ℕ} (t b : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Vector (LWECiphertext (2 ^ m) q) (2 ^ m) :=
  let ct_lin := materializeCiphertext
    (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct)
  let ct_sc := BGV.bgvScalarMul ((q / t : ℕ) : ℤ) ct_lin
  Vector.ofFn fun r => materializeLWECt (sampleExtractAt r ct_sc)

/-- Phase and worst-case `ℓ_∞` noise bound for `bgvSlotsToLWE`: every extracted LWE ciphertext
`cts[r.val]` has phase `(q / t : ℕ) * (u ((slotIndexEquiv hm).symm r)).val + e_r` modulo `q` with
`|e_r| ≤ bgvSlotsToLWENoiseBound`. All dimension, key, diagonal, and input hypotheses are guarded on
`q ≠ 0 →`. -/
theorem bgvSlotsToLWE_phase_and_noise_le {m t q b ℓ n₁ n₂ B_ksk B_d B_v : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : q ≠ 0 → n₂ * n₁ = 2 ^ m / 2) (hq : q ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : q ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (t : ℤ) • e_baby j k))
    (he_baby : q ≠ 0 → ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : q ≠ 0 → ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (he_giant : q ≠ 0 → ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : q ≠ 0 →
      IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
        (fun j => (t : ℤ) • e_swap j))
    (he_swap : q ≠ 0 → ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : q ≠ 0 → ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => slotToCoeffMat hm ζ hprim r r))
    (hCross_mod : q ≠ 0 → ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => slotToCoeffMat hm ζ hprim r r.rev))
    (hSame_bd : q ≠ 0 → ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : q ≠ 0 → ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : q ≠ 0 → ct.phase s = castPoly v)
    (hmu : q ≠ 0 → castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : q ≠ 0 → ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v) :
    let cts := bgvSlotsToLWE t b babyKeys giantKeys swapKey diagSame diagCross ct
    ∀ r : Fin (2 ^ m), ∃ e_r : ℤ,
      cts[r.val].phase s.coeffs =
        (((q / t : ℕ) : ℤ) *
            ((u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2).val : ℤ) +
          e_r : ZMod q) ∧
      |e_r| ≤ (bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_v : ℤ) := by
  intro cts r
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨0, by simp [cts, bgvSlotsToLWE, BGV.bgvScalarMul, materializeLWECt_eq,
      materializeCiphertext_eq, phase_sampleExtractAt, Ciphertext.phase_smul],
      by simp [bgvSlotsToLWENoiseBound]⟩
  have : NeZero q := ⟨hq0⟩
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  obtain ⟨e_ks, hp, he_ks⟩ := fullLinear_phase_and_noise_le b ℓ n₁ n₂ t B_ksk B_d (hq hq0) s
    babyKeys e_baby (hbaby hq0) (he_baby hq0) giantKeys e_giant (hgiant hq0) (he_giant hq0)
    swapKey e_swap (hswap hq0) (he_swap hq0) diagSame diagCross (hSame_bd hq0) (hCross_bd hq0)
    ct v (hph hq0)
  let vOut := bsgsPoly diagSame v +
    bsgsPoly diagCross (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) v)
  let target := Negacyclic.ofCoeffs fun idx =>
    u ((slotIndexEquiv hm).symm idx).1 ((slotIndexEquiv hm).symm idx).2
  have hwLin_cast : castPoly (q := t) (vOut + (t : ℤ) • e_ks) = target :=
    (batchEquiv hm ζ hprim).injective <| funext fun row => funext fun col => by
      rw [map_add, BGV.castPoly_smul_nat, CharP.cast_eq_zero, zero_smul, add_zero,
        batchEquiv_fullLinear_poly hm ζ hprim (hn hq0) (slotToCoeffMat hm ζ hprim) diagSame
          diagCross (hSame_mod hq0) (hCross_mod hq0) v u (hmu hq0) row col,
        slotToCoeffMat_mulVec hm ζ hprim u row col]
  obtain ⟨k, hk⟩ := exists_quot_of_castPoly_eq t _ _
    (hwLin_cast.trans (BFV.castPoly_plainLift target).symm)
  let B_lin := 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) + t * ((2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d +
    n₂ * n₁ * 2 ^ m * B_d) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk))
  have hvOut_bd : |vOut.coeffs r| ≤ ((2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) : ℕ) : ℤ) := by
    simpa only [← two_mul, Nat.cast_mul, Nat.cast_ofNat] using Negacyclic.abs_add_coeffs_le
      (abs_bsgsPoly_le (hSame_bd hq0) (hv hq0)) (abs_bsgsPoly_le (hCross_bd hq0)
        (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
          ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) (hv hq0))) r
  have hk_bd : |k.coeffs r| ≤ (((B_lin + (t - 1)) / t : ℕ) : ℤ) := by
    have hkr := congrArg (fun p => p.coeffs r) hk
    have h3 := BGV.abs_natSmul_coeffs_le he_ks (t := t) r
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hkr h3
    refine Int.natCast_ediv (B_lin + (t - 1)) t ▸
      Int.le_ediv_of_mul_le (Nat.cast_pos.mpr (Fact.out : t.Prime).pos) ?_
    rw [mul_comm, ← abs_of_nonneg (Nat.cast_nonneg (α := ℤ) t), ← abs_mul, show (t : ℤ) *
      k.coeffs r = vOut.coeffs r + (t : ℤ) * e_ks.coeffs r - (BFV.plainLift target).coeffs r by
        linarith]
    simp only [B_lin, Nat.cast_add]
    linarith [abs_sub (vOut.coeffs r + (t : ℤ) * e_ks.coeffs r) ((BFV.plainLift target).coeffs r),
      abs_add_le (vOut.coeffs r) ((t : ℤ) * e_ks.coeffs r), BFV.abs_plainLift_le target r]
  refine ⟨-((q % t : ℕ) : ℤ) * k.coeffs r, ?_,
    by simpa only [neg_mul, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (q % t)),
      bgvSlotsToLWENoiseBound, B_lin, Nat.cast_mul] using
      mul_le_mul_of_nonneg_left hk_bd (Nat.cast_nonneg (q % t))⟩
  have hph_sc : (BGV.bgvScalarMul ((q / t : ℕ) : ℤ) (materializeCiphertext
      (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct))).phase s =
      castPoly (((q / t : ℕ) : ℤ) • BFV.plainLift target - ((q % t : ℕ) : ℤ) • k) := by
    rw [BGV.bgvScalarMul, materializeCiphertext_eq, Ciphertext.phase_smul, materializeCiphertext_eq,
      hp, hk, map_add, smul_add, BGV.castPoly_smul_nat, smul_smul, Int.cast_natCast,
      BFV.delta_mul_mod_eq_neg_rem q t, neg_smul, map_sub,
      BGV.castPoly_smul_nat, BGV.castPoly_smul_nat, sub_eq_add_neg]
  simp only [cts, bgvSlotsToLWE, Vector.getElem_ofFn, materializeLWECt_eq, phase_sampleExtractAt,
    hph_sc, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, BFV.coeffs_plainLift, target, Int.cast_sub,
    Int.cast_mul, Int.cast_neg, Int.cast_natCast, Fin.eta]
  ring

/-! ### 2. Exact `MSB-scaled LWE → BGV slots` Switching -/

/-- Closed-form worst-case `ℓ_∞` noise bound for `lweToBGVSlots`, accounting for the exact
`(q % t)` wrap term after scaling the packed RLWE ciphertext by `t`. -/
@[expose] def lweToBGVSlotsNoiseBound
    (m t q b_pk ℓ_pk B_pk b ℓ n₁ n₂ B_ksk B_d B_in : ℕ) : ℕ :=
  let B_sc := t / 2 + t * (packLWEsScaledNoiseBound m b_pk ℓ_pk B_pk B_in + q % t)
  2 * (n₂ * n₁ * 2 ^ m * B_d * B_sc) +
    t * ((2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
      (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk))

/-- Inverse `MSB-scaled LWE → BGV slots` switch: packs `2 ^ m` scalar LWE ciphertexts under
`s.coeffs` via unmodified `TreePack.packLWEsScaled` (`m` expansion keys, odd `q`, unit gain),
scales by `(t : ZMod q)` via `BGV.bgvScalarMul` (zero keys, zero multiplicative noise blowup on
`e_pack`; exact additive `q % t` wrap term), and applies `SlotBatching.fullLinear` with precomputed
BSGS diagonals `diagSame, diagCross`. -/
@[expose] def lweToBGVSlots {m q ℓ_pk ℓ n₁ n₂ : ℕ} (t b_pk b : ℕ)
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let packed := packLWEsScaled b_pk expKeys fun r => cts[r.val]
  let scaled := BGV.bgvScalarMul (t : ℤ) packed
  materializeCiphertext (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross scaled)

private theorem bgv_untwist_wrap {d q t : ℕ} [Fact t.Prime] (hq_cop : Nat.Coprime q t)
    (w : Fin d → ZMod t) :
    let w' : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs fun r => (-(q % t : ℕ) : ZMod t)⁻¹ * w r
    let wPoly : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs w
    ∃ k_wrap : Negacyclic ℤ d,
      -((q % t : ℕ) : ℤ) • BFV.plainLift w' = centerLiftPoly wPoly + (t : ℤ) • k_wrap ∧
      ∀ r : Fin d, |k_wrap.coeffs r| ≤ (q % t : ℕ) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  have ht_pos : 0 < t := (Fact.out : t.Prime).pos
  have hlt : q % t ≤ t := (Nat.mod_lt q ht_pos).le
  intro w' wPoly
  have hinv : (-(q % t : ℕ) : ZMod t) * (-(q % t : ℕ) : ZMod t)⁻¹ = 1 :=
    (by rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub] :
      (-(q % t : ℕ) : ZMod t) = ((t - q % t : ℕ) : ZMod t)) ▸ ZMod.coe_mul_inv_eq_one _ (by
        rw [Nat.coprime_comm, Nat.coprime_self_sub_right hlt, Nat.Coprime, Nat.gcd_comm,
          ← Nat.gcd_rec]
        exact hq_cop.symm)
  obtain ⟨k_wrap, hk_wrap, hk_bd⟩ := bgv_exists_scaled_err (B_out := q % t * (t - 1))
    (-((q % t : ℕ) : ℤ) • BFV.plainLift w') wPoly
    (by
      rw [show castPoly (q := t) (-((q % t : ℕ) : ℤ) • BFV.plainLift w') =
          (-(q % t : ℕ) : ZMod t) • castPoly (q := t) (BFV.plainLift w') by
        simpa only [Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast] using
          mapPoly_smul (Int.castRingHom (ZMod t)) (-((q % t : ℕ) : ℤ)) (BFV.plainLift w'),
        BFV.castPoly_plainLift]
      ext r
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, w', wPoly, ← mul_assoc, hinv,
        one_mul])
    (fun r => by
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (q % t)), Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (BFV.abs_plainLift_le w' r) (Nat.cast_nonneg _))
  refine ⟨k_wrap, hk_wrap, fun r => (hk_bd r).trans ?_⟩
  have hnat : q % t * (t - 1) + t / 2 < t * (q % t + 1) := by
    have hlt_mod := Nat.mod_lt q ht_pos
    have hdiv : q % t * (t - 1) + q % t = q % t * t := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht_pos]
    rw [mul_comm t (q % t + 1), Nat.succ_mul]
    omega
  exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hnat))

/-- Exact slotwise BGV decryption correctness for `lweToBGVSlots`: when each input LWE ciphertext
encrypts `(((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val * (q / t : ℕ)) + eIn r` modulo `q` with
`Odd q` and `Nat.Coprime q t`, `BGV.decrypt` recovers `w (slotIndex m row col)` simultaneously in
every slot `(row, col)` under `hdec` (`0 < q` is derived from `hdec`). -/
theorem bgv_batchEquiv_decrypt_lweToBGVSlots
    {m t q b_pk ℓ_pk B_pk b ℓ n₁ n₂ B_ksk B_d B_in : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk)) (hq_lin : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (hexp : CoeffExpansion.IsExpandKey le_rfl b_pk s expKeys B_pk)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (t : ℤ) • e_baby j k))
    (he_baby : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (he_giant : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (t : ℤ) • e_swap j))
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => coeffToSlotMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => coeffToSlotMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m))
    (w : Fin (2 ^ m) → ZMod t) (eIn : Fin (2 ^ m) → ℤ)
    (hph : ∀ r : Fin (2 ^ m),
      cts[r.val].phase s.coeffs =
        (((q / t : ℕ) : ℤ) * (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ) + eIn r : ZMod q))
    (he : ∀ r : Fin (2 ^ m), |eIn r| ≤ (B_in : ℤ))
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_pk b ℓ n₁ n₂ B_ksk B_d B_in < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BGV.decrypt t s
      (lweToBGVSlots t b_pk b expKeys babyKeys giantKeys swapKey diagSame diagCross cts)) row col =
      w (slotIndex m row col) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  let w' := Negacyclic.ofCoeffs fun r => (-(q % t : ℕ) : ZMod t)⁻¹ * w r
  let wPoly : Negacyclic (ZMod t) (2 ^ m) := Negacyclic.ofCoeffs w
  obtain ⟨e_pack, hph_pack, he_pack⟩ := packLWEsScaled_phase_and_noise_le (fun _ => hq_odd) b_pk
    (fun _ => hq_pk) s expKeys hexp (fun r => cts[r.val])
    (fun r => ((((q / t : ℕ) : ℤ) * ((w'.coeffs r).val : ℤ) : ℤ) : ZMod q)) eIn (fun r => by
      simpa only [w', Negacyclic.coeffs_ofCoeffs, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        using hph r) he
  obtain ⟨k_wrap, hk_wrap, hk_bd⟩ := bgv_untwist_wrap hq_cop w
  let v_sc := centerLiftPoly wPoly + (t : ℤ) • (k_wrap + e_pack)
  have hph_sc : (BGV.bgvScalarMul (t : ℤ)
      (packLWEsScaled b_pk expKeys fun r => cts[r.val])).phase s = castPoly v_sc := by
    rw [BGV.bgvScalarMul, materializeCiphertext_eq, Ciphertext.phase_smul, hph_pack,
      show Negacyclic.ofCoeffs (fun r =>
          ((((q / t : ℕ) : ℤ) * ((w'.coeffs r).val : ℤ) : ℤ) : ZMod q)) =
        ((q / t : ℕ) : ZMod q) • castPoly (BFV.plainLift w') by
        ext r
        simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_mapPoly,
          Int.coe_castRingHom, BFV.coeffs_plainLift, Int.cast_mul, Int.cast_natCast],
      Int.cast_natCast, smul_add, ← smul_assoc, smul_eq_mul, mul_comm (t : ZMod q),
      BFV.delta_mul_mod_eq_neg_rem q t,
      show -((q % t : ℕ) : ZMod q) • castPoly (q := q) (BFV.plainLift w') =
        castPoly (q := q) (-((q % t : ℕ) : ℤ) • BFV.plainLift w') by
        simpa only [Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast] using (mapPoly_smul
          (Int.castRingHom (ZMod q)) (-((q % t : ℕ) : ℤ)) (BFV.plainLift w')).symm,
      ← BGV.castPoly_smul_nat, ← map_add, hk_wrap]
    congr 1
    simp only [v_sc, smul_add]
    abel
  simpa only [lweToBGVSlots, materializeCiphertext_eq, coeffToSlotMat_mulVec hm ζ hprim wPoly
    row col, wPoly, Negacyclic.coeffs_ofCoeffs] using
    bgv_batchEquiv_decrypt_fullLinear hm ζ hprim hn hq_lin s babyKeys e_baby he_baby giantKeys
      e_giant he_giant hbaby hgiant swapKey e_swap hswap he_swap (coeffToSlotMat hm ζ hprim)
      diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd _ v_sc
      (batchEquiv hm ζ hprim wPoly) hph_sc
      (by simp only [v_sc, RingEquiv.symm_apply_apply, map_add, castPoly_centerLiftPoly,
        BGV.castPoly_smul_nat, CharP.cast_eq_zero, zero_smul, add_zero])
      (fun r => (Negacyclic.abs_add_coeffs_le (abs_centerLiftPoly_le wPoly)
        (BGV.abs_natSmul_coeffs_le (fun idx =>
          (Negacyclic.abs_add_coeffs_le hk_bd he_pack idx).trans_eq
            (congrArg Nat.cast (Nat.add_comm _ _))) (t := t)) r).trans_eq (Nat.cast_add _ _).symm)
      (by simpa only [lweToBGVSlotsNoiseBound, mul_comm] using hdec) row col

/-! ### 3. End-to-End Exact Slotwise BGV LUT Evaluation -/

/-- End-to-end exact slotwise non-polynomial LUT evaluation on packed BGV ciphertexts: switches
slots to `2 ^ m` MSB-scaled scalar LWE ciphertexts (`bgvSlotsToLWE`), evaluates unmodified
`SchemeSwitch.lweEvalLUT` on each ciphertext (with the `(-(q % t))⁻¹` pre-twist absorbed into the
plaintext LUT `f`), and packs back into BGV CRT slots (`lweToBGVSlots`). -/
@[expose] def bgvEvalLUT {m q ℓ n₁ n₂ ℓ_g ℓ_ks ℓ_pk n : ℕ}
    (t b b_g b_ks b_pk : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let cts := bgvSlotsToLWE t b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct
  let evaled := Vector.ofFn fun r => materializeLWECt (lweEvalLUT b_g b_ks bk ksk f cts[r.val])
  lweToBGVSlots t b_pk b expKeys babyKeys giantKeys swapKey diagSameC2S diagCrossC2S evaled

/-- `bgvEvalLUT` collapses to `0` whenever `n₁ = 0`, `n₂ = 0`, or `q ∣ t`. -/
theorem bgvEvalLUT_eq_zero {m t q ℓ n₁ n₂ ℓ_g ℓ_ks ℓ_pk n : ℕ} (b b_g b_ks b_pk : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (h0 : n₁ = 0 ∨ n₂ = 0 ∨ q ∣ t) :
    bgvEvalLUT t b b_g b_ks b_pk babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
      bk ksk f expKeys diagSameC2S diagCrossC2S ct = 0 := by
  rcases h0 with rfl | rfl | hdvd
  · simp only [bgvEvalLUT, lweToBGVSlots, materializeCiphertext_eq]
    exact Ciphertext.ext (by simp [fullLinear, bsgsDiag]) (by simp [fullLinear, bsgsDiag])
  · simp only [bgvEvalLUT, lweToBGVSlots, materializeCiphertext_eq]
    exact Ciphertext.ext (by simp [fullLinear, bsgsDiag]) (by simp [fullLinear, bsgsDiag])
  · have ht0 : (t : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff t q).mpr hdvd
    rw [bgvEvalLUT, lweToBGVSlots, materializeCiphertext_eq, BGV.bgvScalarMul,
      materializeCiphertext_eq, Int.cast_natCast, ht0,
      show ∀ c : Ciphertext (2 ^ m) q, (0 : ZMod q) • c = ⟨0, 0⟩ from fun _ =>
        Ciphertext.ext (by simp) (by simp),
      fullLinear_zero_ct]
    rfl

/-- **End-to-end exact `bgvEvalLUT` decryption correctness**: under the modulo-`2 * 2 ^ m` slot
approximation, flatness covering `bgvSlotsToLWENoiseBound`, LWE key switching, and modulus-switch
rounding, and the `lweToBGVSlots` noise budget (`0 < q` derived from `hdec`), `BGV.decrypt`
recovers `g row col` exactly in every slot `(row, col)`. -/
theorem bgv_batchEquiv_decrypt_bgvEvalLUT
    {m t q b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk n B_ksk B_d B_v B_rgsw B_lweks B_exp : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_lin : q ≤ 2 ^ (ℓ * b)) (hq_g : q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (t : ℤ) • e_baby j k))
    (he_baby : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (he_giant : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (t : ℤ) • e_swap j))
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameS2C_mod : ∀ i j, castPoly (q := t) (diagSameS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => slotToCoeffMat hm ζ hprim r r))
    (hCrossS2C_mod : ∀ i j, castPoly (q := t) (diagCrossS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => slotToCoeffMat hm ζ hprim r r.rev))
    (hSameS2C_bd : ∀ i j idx, |(diagSameS2C i j).coeffs idx| ≤ B_d)
    (hCrossS2C_bd : ∀ i j idx, |(diagCrossS2C i j).coeffs idx| ≤ B_d)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (hbk : IsBootstrappingKey b_g s s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) s.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin 2 → Fin (2 ^ m / 2) → ZMod (2 * 2 ^ m))
    (g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (tol : ℝ)
    (hfg : ∀ row col, f (mSlot row col) =
      (((-(q % t : ℕ) : ZMod t)⁻¹ * g row col).val * (q / t : ℕ) : ℕ))
    (expKeys : CoeffExpansion.ExpandKey m m q ℓ_pk)
    (hexp : CoeffExpansion.IsExpandKey le_rfl b_pk s expKeys B_exp)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameC2S_mod : ∀ i j, castPoly (q := t) (diagSameC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => coeffToSlotMat hm ζ hprim r r))
    (hCrossC2S_mod : ∀ i j, castPoly (q := t) (diagCrossC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => coeffToSlotMat hm ζ hprim r r.rev))
    (hSameC2S_bd : ∀ i j idx, |(diagSameC2S i j).coeffs idx| ≤ B_d)
    (hCrossC2S_bd : ∀ i j idx, |(diagCrossC2S i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (htol : ∀ row col, ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (u row col).val : ℝ) -
        (((mSlot row col).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ row col (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          ((bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_v +
            2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℝ) +
        (1 + (BitString.weight s_in : ℝ)) / 2 →
      f (mSlot row col + (δ : ZMod (2 * 2 ^ m))) = f (mSlot row col))
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
      (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BGV.decrypt t s
      (bgvEvalLUT t b b_g b_ks b_pk babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
        bk ksk f expKeys diagSameC2S diagCrossC2S ct)) row col =
      g row col := by
  have hq0 : q ≠ 0 := (Nat.zero_lt_of_lt hdec).ne'
  have : NeZero q := ⟨hq0⟩
  let cts := bgvSlotsToLWE t b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct
  let E_s2c := bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_v
  have hmid := bgvSlotsToLWE_phase_and_noise_le hm ζ hprim (fun _ => hn) (fun _ => hq_lin) s
    babyKeys e_baby
    (fun _ => hbaby) (fun _ => he_baby) giantKeys e_giant (fun _ => hgiant) (fun _ => he_giant)
    swapKey e_swap (fun _ => hswap) (fun _ => he_swap) diagSameS2C diagCrossS2C
    (fun _ => hSameS2C_mod) (fun _ => hCrossS2C_mod) (fun _ => hSameS2C_bd)
    (fun _ => hCrossS2C_bd) ct u v (fun _ => hph) (fun _ => hmu) (fun _ => hv)
  have hslot (r : Fin (2 ^ m)) : ∃ e_r : ℤ,
      (materializeLWECt (lweEvalLUT b_g b_ks bk ksk f cts[r.val])).phase s.coeffs =
        (((q / t : ℕ) : ℤ) *
            (((-(q % t : ℕ) : ZMod t)⁻¹ *
              g ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2).val : ℤ) +
          e_r : ZMod q) ∧
      |e_r| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℤ) := by
    let rc := (slotIndexEquiv hm).symm r
    obtain ⟨e_s, hph_s, hbd_s⟩ := hmid r
    obtain ⟨k, htol_k⟩ := htol rc.1 rc.2
    have hα : 0 ≤ (2 * (2 ^ m : ℕ) : ℝ) / q := by positivity
    have htol_q : ∃ k : ℤ, |(2 * (2 ^ m : ℕ) : ℝ) / q *
        ((((q / t : ℕ) : ℤ) * ((u rc.1 rc.2).val : ℤ) + e_s : ℤ) : ℝ) -
        (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤
        tol + (2 * (2 ^ m : ℕ) : ℝ) / q * (E_s2c : ℝ) := ⟨k, by
      have he_sc := mul_le_mul_of_nonneg_left (show |(e_s : ℝ)| ≤ E_s2c by exact_mod_cast hbd_s) hα
      have htri := abs_add_le
        ((2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (u rc.1 rc.2).val : ℝ) -
          (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ)))
        ((2 * (2 ^ m : ℕ) : ℝ) / q * (e_s : ℝ))
      rw [abs_mul, abs_of_nonneg hα] at htri
      rw [show (2 * (2 ^ m : ℕ) : ℝ) / q *
            ((((q / t : ℕ) : ℤ) * ((u rc.1 rc.2).val : ℤ) + e_s : ℤ) : ℝ) -
            (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ)) =
          ((2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (u rc.1 rc.2).val : ℝ) -
            (((mSlot rc.1 rc.2).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))) +
          (2 * (2 ^ m : ℕ) : ℝ) / q * (e_s : ℝ) by
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
        ring]
      linarith⟩
    obtain ⟨e_r, hph_e, hbd_e⟩ := lweEvalLUT_phase_and_error_le b_g b_ks B_rgsw B_lweks hq_g hq_ks
      s s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf cts[r.val] (mSlot rc.1 rc.2)
      (((q / t : ℕ) : ℤ) * ((u rc.1 rc.2).val : ℤ) + e_s)
      (tol + (2 * (2 ^ m : ℕ) : ℝ) / q * (E_s2c : ℝ))
      (by simpa only [rc, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hph_s) htol_q
      (fun δ hδ => hflat rc.1 rc.2 δ (by
        rw [Nat.cast_add, mul_add, ← add_assoc]
        exact hδ))
    exact ⟨e_r, by
      rw [materializeLWECt_eq, hph_e, hfg rc.1 rc.2]
      simp only [rc, Nat.cast_mul, Int.cast_natCast, mul_comm], hbd_e⟩
  choose e_lut he_ph he_bd using hslot
  have hinv : (slotIndexEquiv hm).symm (slotIndex m row col) = (row, col) := by
    rw [← slotIndexEquiv_apply hm (row, col), Equiv.symm_apply_apply]
  simpa only [bgvEvalLUT, hinv] using
    bgv_batchEquiv_decrypt_lweToBGVSlots hm hq_odd hq_cop ζ hprim hn hq_pk hq_lin s
      expKeys hexp babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap
      hswap he_swap diagSameC2S diagCrossC2S hSameC2S_mod hCrossC2S_mod hSameC2S_bd hCrossC2S_bd
      (Vector.ofFn fun r => materializeLWECt (lweEvalLUT b_g b_ks bk ksk f cts[r.val]))
      (fun r => g ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2) e_lut
      (fun r => by simpa only [Vector.getElem_ofFn] using he_ph r) he_bd hdec row col

/-! ### 4. Non-Vacuous and Boundary Witnesses -/

-- Witness W1: `m = 3` (`d = 8, h = 4, n₁ = 2, n₂ = 2`), `t = 17`, `ζ = 3` (`3^8 ≡ -1 mod 17`),
-- odd `q = 17 * 2 ^ 52 + 1` (`q % 17 = 1`, zero multiplicative blowup in `bgvSlotsToLWE` and
-- active `(-(q % 17))⁻¹ = -1` pre-twist in `lweToBGVSlots`), `b = 10, ℓ = 6`, nonzero secret
-- `S = X`, nonzero binary secret `s_in = ![true]`, nonzero masks `1` and errors `1`, 4 distinct
-- slot values `{1, 2, 5, 6}`, and a non-polynomial threshold LUT, exercising end-to-end
-- `bgv_batchEquiv_decrypt_bgvEvalLUT`.
private def witBGVQ : ℕ := 17 * 2 ^ 52 + 1
private def witBGVS : Negacyclic (ZMod witBGVQ) 8 := negacyclicX
private def witBGVKSK (s' : Negacyclic (ZMod witBGVQ) 8) : KeySwitchKey 8 witBGVQ 6 :=
  kskEncrypt 10 witBGVS s' (fun _ => 1) (fun _ => (17 : ℤ) • (1 : Negacyclic ℤ 8))
private def witBGVU : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 5, 6], ![6, 5, 2, 1]]
private def witBGVG : Fin 2 → Fin 4 → ZMod 17 := ![![0, 0, 1, 1], ![1, 1, 0, 0]]
private def witBGVMSlot : Fin 2 → Fin 4 → ZMod 16 := ![![1, 2, 5, 6], ![6, 5, 2, 1]]
private def witBGVSign (x : ZMod 16) : ℤ :=
  if x.val < 4 then 0 else if x.val < 8 then 1 else if x.val < 12 then 0 else -1

private def witBGVLUT (x : ZMod 16) : ZMod witBGVQ :=
  ((16 * (witBGVQ / 17) : ℕ) : ZMod witBGVQ) * (witBGVSign x : ZMod witBGVQ)

private theorem witBGV_lut_negacyclic : IsNegacyclicLUT 8 witBGVQ witBGVLUT := fun x => by
  have hneg : ∀ y : ZMod 16, witBGVSign (y + 8) = -witBGVSign y := by decide
  change witBGVLUT (x + 8) = -witBGVLUT x
  rw [witBGVLUT, witBGVLUT, hneg x, Int.cast_neg, mul_neg]

private theorem witBGV_htol (r : Fin 2) (c : Fin 4) : ∃ k : ℤ,
    |(2 * (2 ^ 3 : ℕ) : ℝ) / witBGVQ * ((witBGVQ / 17 : ℕ) * (witBGVU r c).val : ℝ) -
      (((witBGVMSlot r c).val : ℝ) + (k : ℝ) * (2 * (2 ^ 3 : ℕ) : ℝ))| ≤ 2 / 5 := by
  have hval : (witBGVU r c).val = (witBGVMSlot r c).val ∧ (witBGVMSlot r c).val ≤ 6 := by
    revert r c
    decide
  have hscale : |(2 * (2 ^ 3 : ℕ) : ℝ) / witBGVQ * ((witBGVQ / 17 : ℕ) : ℝ) - 1| ≤ 1 / 15 := by
    rw [show (2 * (2 ^ 3 : ℕ) : ℝ) / witBGVQ * ((witBGVQ / 17 : ℕ) : ℝ) - 1 =
      -(2 ^ 52 + 1 : ℝ) / (17 * 2 ^ 52 + 1 : ℝ) by norm_num [witBGVQ],
      abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num
  refine ⟨0, ?_⟩
  calc |(2 * (2 ^ 3 : ℕ) : ℝ) / witBGVQ * ((witBGVQ / 17 : ℕ) * (witBGVU r c).val : ℝ) -
        (((witBGVMSlot r c).val : ℝ) + ((0 : ℤ) : ℝ) * (2 * (2 ^ 3 : ℕ) : ℝ))|
      = |((2 * (2 ^ 3 : ℕ) : ℝ) / witBGVQ * ((witBGVQ / 17 : ℕ) : ℝ) - 1) *
          ((witBGVMSlot r c).val : ℝ)| := by
        congr 1
        rw [hval.1]
        push_cast
        ring
    _ = |(2 * (2 ^ 3 : ℕ) : ℝ) / witBGVQ * ((witBGVQ / 17 : ℕ) : ℝ) - 1| *
          ((witBGVMSlot r c).val : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (witBGVMSlot r c).val)]
    _ ≤ (1 / 15 : ℝ) * 6 :=
        mul_le_mul hscale (by exact_mod_cast hval.2) (Nat.cast_nonneg _) (by norm_num)
    _ = 2 / 5 := by norm_num

private theorem witBGV_hflat (r : Fin 2) (c : Fin 4) (δ : ℤ) (hbd : |(δ : ℝ)| ≤ 3 / 2) :
    witBGVLUT (witBGVMSlot r c + (δ : ZMod 16)) = witBGVLUT (witBGVMSlot r c) := by
  have hlt : -2 < δ ∧ δ < 2 := by
    have ⟨hlo, hhi⟩ := abs_le.mp hbd
    exact ⟨by exact_mod_cast (by linarith : (-2 : ℝ) < δ),
      by exact_mod_cast (by linarith : (δ : ℝ) < 2)⟩
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  have hsign : ∀ (d : Fin 3) (r' : Fin 2) (c' : Fin 4),
      witBGVSign (witBGVMSlot r' c' + (((d.val : ℤ) - 1 : ℤ) : ZMod 16)) =
        witBGVSign (witBGVMSlot r' c') := by decide
  rw [witBGVLUT, witBGVLUT]
  refine congrArg (fun z : ℤ => ((16 * (witBGVQ / 17) : ℕ) : ZMod witBGVQ) * (z : ZMod witBGVQ)) ?_
  rcases hcases with rfl | rfl | rfl
  · exact hsign 0 r c
  · exact hsign 1 r c
  · exact hsign 2 r c

private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let baby : Fin 2 → KeySwitchKey 8 witBGVQ 6 := fun j =>
      witBGVKSK (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) witBGVS)
    let giant : Fin 2 → KeySwitchKey 8 witBGVQ 6 := fun i =>
      witBGVKSK (galoisAutomorph (5 ^ (i.val * 2)) (Odd.pow odd_five) witBGVS)
    let swap : KeySwitchKey 8 witBGVQ 6 :=
      witBGVKSK (galoisAutomorph 15 (odd_two_mul_two_pow_sub_one 3) witBGVS)
    let expK : CoeffExpansion.ExpandKey 3 3 witBGVQ 6 :=
      ⟨fun r => kskEncrypt 10 witBGVS (CoeffExpansion.stepAutomorph le_rfl r witBGVS)
        (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 8))⟩
    let bk : Fin 1 → RGSWCiphertext 8 witBGVQ 6 := fun i =>
      rgswEncrypt 10 witBGVS (if (![true] : Fin 1 → Bool) i then 1 else 0)
        (fun _ => 1) (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 8)) (fun _ => (1 : Negacyclic ℤ 8))
    let ksk : LWEKeySwitchKey 8 1 witBGVQ 6 :=
      ⟨fun j r => ⟨fun _ => 1, (fun _ => (1 : ZMod witBGVQ)) ⬝ᵥ binarySecret witBGVQ ![true] +
        (2 ^ (r.val * 10) : ZMod witBGVQ) * witBGVS.coeffs j + (1 : ℤ)⟩⟩
    let ct := BGV.encrypt 17 witBGVS 1 (1 : Negacyclic ℤ 8)
      ((batchEquiv (by decide : 1 ≤ 3) 3 hprim).symm witBGVU)
    let s2cS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r))
    let s2cC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    let c2sS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r))
    let c2sC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    witBGVQ % 17 = 1 ∧ galoisAutomorph 5 odd_five witBGVS ≠ witBGVS ∧
    (∀ row col, batchEquiv (by decide : 1 ≤ 3) 3 hprim (BGV.decrypt 17 witBGVS
      (bgvEvalLUT 17 10 10 10 10 baby giant swap s2cS s2cC bk ksk witBGVLUT expK c2sS c2sC ct))
        row col = witBGVG row col) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim baby giant swap expK bk ksk ct s2cS s2cC c2sS c2sC
  have hne : galoisAutomorph 5 odd_five witBGVS ≠ witBGVS := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod witBGVQ) 8 => p.coeffs ⟨5, by decide⟩) h
    have : (1 : ZMod witBGVQ) = 0 := by
      simpa [witBGVS, galoisAutomorph_X, negacyclicX] using h1
    exact absurd this (by decide)
  have hodd : Odd witBGVQ := ⟨17 * 2 ^ 51, by decide⟩
  have hmod1 : witBGVQ % 17 = 1 := by decide
  have hcop : Nat.Coprime witBGVQ 17 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 17).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  have hksk_lwe : IsLWEKeySwitchKey 10 (binarySecret witBGVQ ![true]) witBGVS.coeffs ksk
      (fun _ _ => (1 : ℤ)) := fun j r => by
    simp [ksk, LWECiphertext.phase]
    ring
  have hbk : IsBootstrappingKey 10 witBGVS ![true] bk (fun _ _ => (1 : Negacyclic ℤ 8))
      (fun _ _ => (1 : Negacyclic ℤ 8)) := fun i => by
    dsimp only [bk]
    simpa using isRGSW_rgswEncrypt 10 witBGVS (if (![true] : Fin 1 → Bool) i then 1 else 0)
      (fun _ => 1) (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 8)) (fun _ => (1 : Negacyclic ℤ 8))
  refine ⟨hmod1, hne, fun row col => bgv_batchEquiv_decrypt_bgvEvalLUT
    (b := 10) (ℓ := 6) (n₁ := 2) (n₂ := 2) (b_g := 10) (ℓ_g := 6) (b_ks := 10) (ℓ_ks := 6)
    (b_pk := 10) (ℓ_pk := 6) (B_ksk := 1) (B_d := 8) (B_v := 25) (B_rgsw := 1) (B_lweks := 1)
    (B_exp := 1) (by decide) hodd hcop 3 hprim (by decide) (by decide) (by decide) (by decide)
    (by decide) witBGVS ![true] baby (fun _ _ => 1) (fun _ _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ => abs_one_coeffs_le) giant (fun _ _ => 1) (fun _ _ => isKSK_kskEncrypt _ _ _ _ _)
    (fun _ _ => abs_one_coeffs_le) swap (fun _ => 1) (isKSK_kskEncrypt _ _ _ _ _)
    (fun _ => abs_one_coeffs_le) s2cS s2cC (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) bk (fun _ _ => 1) (fun _ _ => 1) hbk
    (fun _ _ => abs_one_coeffs_le) (fun _ _ => abs_one_coeffs_le) ksk (fun _ _ => 1) hksk_lwe
    (fun _ _ => by decide) witBGVLUT witBGV_lut_negacyclic witBGVMSlot witBGVG (2 / 5 : ℝ)
    (fun r c => by
      have hi17 : (-1 : ZMod 17)⁻¹ = -1 := ZMod.inv_eq_of_mul_eq_one 17 (-1) (-1) (by decide)
      fin_cases r <;> fin_cases c <;>
        simp [witBGVLUT, witBGVSign, witBGVMSlot, witBGVG, hmod1, hi17,
          show (-1 : ZMod 17).val = 16 by decide, show (1 : ZMod 16).val = 1 by decide,
          show (2 : ZMod 16).val = 2 by decide, show (5 : ZMod 16).val = 5 by decide,
          show (6 : ZMod 16).val = 6 by decide])
    expK (fun _ => ⟨fun _ => 1, isKSK_kskEncrypt _ _ _ _ _, fun _ => abs_one_coeffs_le⟩)
    c2sS c2sC (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    ct witBGVU _ (BGV.phase_encrypt 17 witBGVS 1 1 _)
    (by rw [map_add, castPoly_centerLiftPoly, BGV.castPoly_smul_nat, CharP.cast_eq_zero,
      zero_smul, add_zero])
    (fun i => (BGV.abs_encrypt_phase_le (B_e := 1) _ abs_one_coeffs_le i).trans (by norm_num))
    witBGV_htol
    (fun r c δ hδ => witBGV_hflat r c δ (hδ.trans (by
      norm_num [bgvSlotsToLWENoiseBound, bsgsKsFactor, BitString.weight, witBGVQ])))
    (by norm_num [lweToBGVSlotsNoiseBound, packLWEsScaledNoiseBound, brNoiseBound, bsgsKsFactor,
      witBGVQ]) row col⟩

-- Witness W2: Boundary witnesses covering (a) `q = 0` on `bgvSlotsToLWE_phase_and_noise_le` (all
-- key/input hypotheses vacuous) and (b) `m = 1, t = 5, ζ = 2`, odd `q = 2 ^ 25 + 1` (`q % 5 = 3`,
-- activating the non-unit `q % t` factor in both directions), exercising
-- `bgvSlotsToLWE_phase_and_noise_le` and `bgv_batchEquiv_decrypt_lweToBGVSlots`.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q := 2 ^ 25 + 1
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let rlk0 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let cts0 := bgvSlotsToLWE (m := 1) (q := 0) (n₁ := 1) (n₂ := 1) 5 0
      (fun _ => rlk0) (fun _ => rlk0) rlk0 (fun _ _ => 0) (fun _ _ => 0)
      (⟨0, 0⟩ : Ciphertext 2 0)
    let s : Negacyclic (ZMod q) 2 := negacyclicX
    let ksk (s' : Negacyclic (ZMod q) 2) : KeySwitchKey 2 q 4 :=
      kskEncrypt 10 s s' (fun _ => 1) (fun _ => (5 : ℤ) • (1 : Negacyclic ℤ 2))
    let swap := ksk (galoisAutomorph 3 (odd_two_mul_two_pow_sub_one 1) s)
    let baby : Fin 1 → KeySwitchKey 2 q 4 := fun j =>
      ksk (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)
    let giant : Fin 1 → KeySwitchKey 2 q 4 := fun i =>
      ksk (galoisAutomorph (5 ^ (i.val * 1)) (Odd.pow odd_five) s)
    let expK : CoeffExpansion.ExpandKey 1 1 q 4 :=
      ⟨fun r => kskEncrypt 10 s (CoeffExpansion.stepAutomorph le_rfl r s)
        (fun _ => 1) (fun _ => (1 : Negacyclic ℤ 2))⟩
    let u : Fin 2 → Fin 1 → ZMod 5 := ![![1], ![4]]
    let ct := BGV.encrypt 5 s 1 (1 : Negacyclic ℤ 2)
      ((batchEquiv (by decide : 1 ≤ 1) 2 hprim).symm u)
    let s2cS (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => slotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r))
    let s2cC (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => slotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r.rev))
    let c2sS (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => coeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r))
    let c2sC (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => coeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r.rev))
    let cts := bgvSlotsToLWE 5 10 baby giant swap s2cS s2cC ct
    (∀ r : Fin 2, cts0[r.val].phase (0 : Negacyclic (ZMod 0) 2).coeffs = 0) ∧
    q % 5 = 3 ∧
    (∀ row col, batchEquiv (by decide : 1 ≤ 1) 2 hprim (BGV.decrypt 5 s
      (lweToBGVSlots 5 10 10 expK baby giant swap c2sS c2sC cts)) row col =
        (-(q % 5 : ℕ) : ZMod 5) * u row col) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro q hprim rlk0 cts0 s ksk swap baby giant expK u ct s2cS s2cC c2sS c2sC cts
  have hq0 := bgvSlotsToLWE_phase_and_noise_le (m := 1) (t := 5) (q := 0) (b := 0) (ℓ := 0)
    (n₁ := 1) (n₂ := 1) (B_ksk := 0) (B_d := 0) (B_v := 0) (by decide) 2 hprim
    (by simp) (by simp) 0 (fun _ => rlk0) (fun _ => Fin.elim0) (by simp) (by simp)
    (fun _ => rlk0) (fun _ => Fin.elim0) (by simp) (by simp) rlk0 Fin.elim0 (by simp) (by simp)
    (fun _ _ => 0) (fun _ _ => 0) (by simp) (by simp) (by simp) (by simp) ⟨0, 0⟩ u 0
    (by simp) (by simp) (by simp)
  have hodd : Odd q := ⟨2 ^ 24, by decide⟩
  have hmod3 : q % 5 = 3 := by decide
  have hcop : Nat.Coprime q 5 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  have hmid := bgvSlotsToLWE_phase_and_noise_le (b := 10) (ℓ := 4) (n₁ := 1) (n₂ := 1)
    (B_ksk := 1) (B_d := 2) (B_v := 7) (by decide) 2 hprim (fun _ => by decide) (fun _ => by decide)
    s baby (fun _ _ => 1) (fun _ _ h => absurd (by omega) h) (fun _ _ _ => abs_one_coeffs_le)
    giant (fun _ _ => 1) (fun _ _ h => absurd (by omega) h) (fun _ _ _ => abs_one_coeffs_le)
    swap (fun _ => 1) (fun _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ => abs_one_coeffs_le)
    s2cS s2cC (fun _ _ _ => castPoly_centerLiftPoly _) (fun _ _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ _ => abs_centerLiftPoly_le _ _)
    ct u _ (fun _ => BGV.phase_encrypt 5 s 1 1 _)
    (fun _ => by rw [map_add, castPoly_centerLiftPoly, BGV.castPoly_smul_nat, CharP.cast_eq_zero,
      zero_smul, add_zero])
    (fun _ i => (BGV.abs_encrypt_phase_le (B_e := 1) _ abs_one_coeffs_le i).trans (by norm_num))
  choose e_r he_ph he_bd using hmid
  refine ⟨fun r => ?_, hmod3, fun row col => ?_⟩
  · dsimp only at hq0
    obtain ⟨e_0, h1, h2⟩ := hq0 r
    have he0 : e_0 = 0 := abs_nonpos_iff.mp (by simpa [bgvSlotsToLWENoiseBound] using h2)
    simpa [cts0, he0] using h1
  let f_tw (r : Fin 2) : ZMod 5 :=
    (-(q % 5 : ℕ) : ZMod 5) * u ((slotIndexEquiv (by decide : 1 ≤ 1)).symm r).1
      ((slotIndexEquiv (by decide : 1 ≤ 1)).symm r).2
  have htw (r : Fin 2) : (-(q % 5 : ℕ) : ZMod 5)⁻¹ * f_tw r =
      u ((slotIndexEquiv (by decide : 1 ≤ 1)).symm r).1
        ((slotIndexEquiv (by decide : 1 ≤ 1)).symm r).2 := by
    have hinv5 : (-(q % 5 : ℕ) : ZMod 5)⁻¹ * (-(q % 5 : ℕ) : ZMod 5) = 1 := by
      rw [hmod3, show (-(3 : ℕ) : ZMod 5) = 2 by decide,
        ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
      decide
    rw [show f_tw r = _ from rfl, ← mul_assoc, hinv5, one_mul]
  have hdec_eq := bgv_batchEquiv_decrypt_lweToBGVSlots (b_pk := 10) (ℓ_pk := 4)
    (B_pk := 1) (b := 10) (ℓ := 4) (n₁ := 1) (n₂ := 1) (B_ksk := 1) (B_d := 2)
    (B_in := bgvSlotsToLWENoiseBound 1 5 q 10 4 1 1 1 2 7)
    (by decide) hodd hcop 2 hprim (by decide) (by decide) (by decide) s expK
    (fun _ => ⟨fun _ => 1, isKSK_kskEncrypt _ _ _ _ _, fun _ => abs_one_coeffs_le⟩)
    baby (fun _ _ => 1) (fun _ h => absurd (by omega) h) (fun _ _ => abs_one_coeffs_le)
    giant (fun _ _ => 1) (fun _ h => absurd (by omega) h) (fun _ _ => abs_one_coeffs_le)
    swap (fun _ => 1) (isKSK_kskEncrypt _ _ _ _ _) (fun _ => abs_one_coeffs_le)
    c2sS c2sC (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    cts f_tw e_r (fun r => by simpa only [htw r] using he_ph r) he_bd (by norm_num
      [lweToBGVSlotsNoiseBound, packLWEsScaledNoiseBound, bgvSlotsToLWENoiseBound, bsgsKsFactor, q])
    row col
  rw [hdec_eq]
  have : (slotIndexEquiv (by decide : 1 ≤ 1)).symm (slotIndex 1 row col) = (row, col) := by
    rw [← slotIndexEquiv_apply (by decide : 1 ≤ 1) (row, col), Equiv.symm_apply_apply]
  simp only [f_tw, this]

end Cslib.Crypto.RLWE.BGVSchemeSwitch
