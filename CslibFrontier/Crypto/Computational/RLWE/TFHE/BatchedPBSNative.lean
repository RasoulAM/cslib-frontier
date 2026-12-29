/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.BatchedPBS
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Value and Batched TFHE Bootstrapping

Provides full-input polynomial-time native residue-list realizations, exact semantic equivalences,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for deterministic
multi-value (`CslibFrontier/Crypto/Computational/RLWE/TFHE/MultiValue.lean`) and shared-key
batched (`CslibFrontier/Crypto/Computational/RLWE/TFHE/BatchedPBS.lean`) TFHE programmable
bootstrapping over `Negacyclic (ZMod q) d` and `LWECiphertext n q` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Universal test-polynomial and factor realizations** (`mvInitPolyResidues`,
   `mvFactorPolyResidues`): realizes `mvInitPoly d q scale` using `(q + 1) / 2` as the inverse of
   `2` for odd `q` (guard `d ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q`) and realizes
   `mvFactorPoly g = (1 - X) * ∑ g_j X^j` directly from the length-`d` table
   `[g 0, ..., g (d - 1)]` via wrap-around cyclic differences (unconditional for all `d : ℕ`).
2. **Shared blind rotation, extraction, and multi-value PBS** (`mvBlindRotateResidues`,
   `mvExtractResidues`, `mvPBSResidues`): reuses `lweModSwitchResidues`, `blindRotateResidues`,
   `sampleExtractResidues`, `lweKeySwitchResidues`, and `ctMulConstResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. `mvPBSResidues` binds
   `let acc := mvBlindRotateResidues ...` once (skipping it when `gs` is empty) and maps
   extraction, factor polynomial construction, and key switching across `gs : List (List ℤ)`,
   sharing the single blind rotation across all `k` outputs under call-by-value evaluation.
3. **Shared-key multi-ciphertext batched PBS** (`batchPBSResidues`): zips `fs : List (List ℕ)`
   and `cts : List (List ℕ × ℕ)` and maps `pbsResidues` with one shared `(bk, ksk)` key pair.

## Scope

All operations use the framed binary residue encodings `encLWECtResidues`, `encLWEKSKResidues`,
`encBKResidues` (`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`), `encCtResidues`
(`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`), `encPolyVecResidues`
(`CslibFrontier/Crypto/Computational/SIS/Native.lean`), and `encList (encList encIntBin)`. Only
the ring degree `d` uses unary `encUnary`; `mvPBSResidues` and `batchPBSResidues` derive the LWE
dimension `n` from input ciphertext mask lengths (matching `pbsResidues` in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`), so no separate unary `n` parameter is
taken. All moduli (`q`), decomposition bit-widths (`b_g`, `b_ks`), gadget
lengths (`ℓ`, `ℓ_ks`), scaling factor (`scale`), and residue entries use binary `encNat` or
`encIntBin`, and batch counts `k` come from explicit `gs`, `fs`, and `cts` input lists rather than
unary counters. `mvFactorPolyResidues` reads the first `d` entries `[g 0, ..., g (d - 1)]`
(matching `mvFactorPoly`), and `batchPBSResidues` truncates mismatched `fs`/`cts` lists via
`List.zip`. Sampling, noise bounds, and computational security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.mvInitPolyResidues`: native residue list for `mvInitPoly d q scale`.
* `Cslib.Crypto.RLWE.TFHE.mvFactorPolyResidues`: native integer coefficient list for
  `mvFactorPoly g` from `[g 0, ..., g (d - 1)]`.
* `Cslib.Crypto.RLWE.TFHE.mvBlindRotateResidues`: native shared blind rotation of
  `mvInitPolyResidues` driven by `lweModSwitchResidues q (2 * d)`.
* `Cslib.Crypto.RLWE.TFHE.mvExtractResidues`: native plaintext multiplication by an integer factor
  polynomial reduced modulo `q`, followed by `sampleExtractResidues`.
* `Cslib.Crypto.RLWE.TFHE.mvPBSResidues`: native multi-value PBS binding one shared
  `mvBlindRotateResidues` accumulator across `gs : List (List ℤ)`.
* `Cslib.Crypto.RLWE.TFHE.batchPBSResidues`: native shared-key batched PBS zipping `fs` and
  `cts` through `pbsResidues`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.mvInitPolyResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.mvFactorPolyResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.mvBlindRotateResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.mvExtractResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.mvPBSResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.batchPBSResidues_eq`: exact agreement with `mvInitPoly`,
  `mvFactorPoly`, `mvBlindRotate`, `mvExtract`, `mvPBS`, and `batchPBS` on canonical residue
  representations under zero-collapse guards (`d ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q`,
  `d ≠ 0 → 0 < q`, `[NeZero d]` and `[NeZero q]` on `mvExtractResidues_eq`,
  `[NeZero d]` with `k ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q` on `mvPBSResidues_eq`, and
  `[NeZero d]` with `k ≠ 0 → 0 < q` on `batchPBSResidues_eq`).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_mvInitPolyResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_mvFactorPolyResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_mvBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_mvExtractResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_mvPBSResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_batchPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Multi-Value and Batched PBS Operations -/

/-- Native residue list for `mvInitPoly d q scale`, using `(q + 1) / 2` as `(2 : ZMod q)⁻¹` when
`q` is odd. -/
@[expose] def mvInitPolyResidues (d q scale : ℕ) : List ℕ :=
  List.replicate d (((q + 1) / 2 * scale) % q)

/-- Native integer coefficient list for `mvFactorPoly g = (1 - X) * ∑ j : Fin d, g j • X ^ j`,
given the length-`d` table `g = [g 0, ..., g (d - 1)]`. -/
@[expose] def mvFactorPolyResidues (d : ℕ) (g : List ℤ) : List ℤ :=
  (List.range d).map fun j =>
    if j = 0 then g.getD 0 0 + g.getD (d - 1) 0
    else g.getD j 0 - g.getD (j - 1) 0

/-- Native shared blind rotation of `mvInitPolyResidues d q scale` driven by
`lweModSwitchResidues q (2 * d) ct_in`. -/
@[expose] def mvBlindRotateResidues (d q b_g ℓ scale : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ct_in : List ℕ × ℕ) : List ℕ × List ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct_in
  blindRotateResidues d q b_g ℓ bk ct_ms.1 ct_ms.2 (mvInitPolyResidues d q scale)

/-- Native single-output MV-PBS extraction: reduces integer factor polynomial `v` modulo `q`,
multiplies the accumulator via `ctMulConstResidues`, and applies `sampleExtractResidues`. -/
@[expose] def mvExtractResidues (d q : ℕ) (acc : List ℕ × List ℕ) (v : List ℤ) :
    List ℕ × ℕ :=
  let vr := v.map fun c => (c % (q : ℤ)).toNat
  sampleExtractResidues d q (ctMulConstResidues d q vr acc)

/-- Native multi-value programmable bootstrapping: returns `[]` on empty `gs`, otherwise binds
`acc := mvBlindRotateResidues d q b_g ℓ scale bk ct_in` once and maps factor construction,
extraction, and LWE key switching (with output dimension `ct_in.1.length`) across `gs`. -/
@[expose] def mvPBSResidues (d q b_g b_ks ℓ ℓ_ks scale : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (gs : List (List ℤ)) (ct_in : List ℕ × ℕ) :
    List (List ℕ × ℕ) :=
  if gs.isEmpty then []
  else
    let acc := mvBlindRotateResidues d q b_g ℓ scale bk ct_in
    gs.map fun g =>
      lweKeySwitchResidues d ct_in.1.length q b_ks ℓ_ks ksk
        (mvExtractResidues d q acc (mvFactorPolyResidues d g))

/-- Native shared-key batched PBS: zips `fs` and `cts` (truncating to the shorter list) and maps
`pbsResidues` with one shared `(bk, ksk)` key pair. -/
@[expose] def batchPBSResidues (d q b_g b_ks ℓ ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (fs : List (List ℕ)) (cts : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  (fs.zip cts).map fun p => pbsResidues d q b_g b_ks ℓ ℓ_ks bk ksk p.1 p.2

/-! ### 2. Exact Semantic Equivalences -/

/-- `mvInitPolyResidues` agrees with `mvInitPoly d q scale` on canonical residue lists whenever
`d ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q` (so `d = 0` or `q ∣ scale` holds for every modulus `q : ℕ`,
including `q = 0` and even `q`). -/
theorem mvInitPolyResidues_eq (d q scale : ℕ) (hq_odd : d ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q) :
    mvInitPolyResidues d q scale = polyResidues (mvInitPoly d q (scale : ZMod q)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [mvInitPolyResidues, polyResidues]
  · by_cases hs : (scale : ZMod q) = 0
    · apply List.ext_getElem (by simp [mvInitPolyResidues, polyResidues]) fun i _ _ => ?_
      have hmod : (q + 1) / 2 * scale % q = 0 := by
        cases q with
        | zero =>
          have h0 : scale = 0 := Int.ofNat_eq_zero.mp hs
          simp [h0]
        | succ q =>
          have hdvd : q + 1 ∣ scale := (ZMod.natCast_eq_zero_iff scale (q + 1)).mp hs
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
      simp [mvInitPolyResidues, polyResidues, mvInitPoly, hs, hmod]
    · obtain ⟨m, rfl⟩ := hq_odd hd hs
      let : NeZero (2 * m + 1) := ⟨by omega⟩
      have h2 : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 := by
        have : ((2 * m + 2 : ℕ) : ZMod (2 * m + 1)) = 1 := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self,
            zero_add, Nat.cast_one]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one]
          using this
      have hinv : (2 : ZMod (2 * m + 1))⁻¹ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) :=
        ZMod.inv_eq_of_mul_eq_one (2 * m + 1) _ _ h2
      have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      apply List.ext_getElem (by simp [mvInitPolyResidues, polyResidues]) fun i _ _ => ?_
      simp only [mvInitPolyResidues, polyResidues, mvInitPoly, univTestPoly, hinv, hhalf,
        List.getElem_replicate, List.getElem_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, mul_one]
      rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- `mvFactorPolyResidues` agrees with `(mvFactorPoly g).coeffs` unconditionally for all `d : ℕ`. -/
theorem mvFactorPolyResidues_eq {d : ℕ} (g : ZMod (2 * d) → ℤ) :
    mvFactorPolyResidues d (List.ofFn fun j : Fin d => g (j.val : ZMod (2 * d))) =
      List.ofFn (mvFactorPoly g).coeffs := by
  cases d with
  | zero => simp [mvFactorPolyResidues]
  | succ d =>
    let : NeZero (d + 1) := ⟨Nat.succ_ne_zero d⟩
    apply List.ext_getElem (by simp [mvFactorPolyResidues]) fun j hj _ => ?_
    have hjd : j < d + 1 := by simpa [mvFactorPolyResidues] using hj
    simp only [mvFactorPolyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hget (k : ℕ) (hk : k < d + 1) :
        (List.ofFn fun i : Fin (d + 1) => g (i.val : ZMod (2 * (d + 1)))).getD k 0 =
          g (k : ZMod (2 * (d + 1))) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hk, Option.getD_some]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, show (⟨0, hjd⟩ : Fin (d + 1)) = 0 from rfl, coeffs_mvFactorPoly_zero,
        hget 0 (by omega), show d + 1 - 1 = d by omega, hget d (by omega)]
      simp
    · rw [ite_eq_right hj0, coeffs_mvFactorPoly_pos g (Nat.pos_of_ne_zero hj0),
        hget j hjd, hget (j - 1) (by omega)]

/-- `mvBlindRotateResidues` agrees with `mvBlindRotate` on canonical residue representations
whenever `d ≠ 0 → 0 < q` and `d ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q` (covering `d = 0, q = 0` and
`q ∣ scale` at positive even `q`). -/
theorem mvBlindRotateResidues_eq {d q ℓ n : ℕ} (scale : ℕ)
    (hq_pos : d ≠ 0 → 0 < q) (hq_odd : d ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q) (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ct_in : LWECiphertext n q) :
    mvBlindRotateResidues d q b_g ℓ scale (bkResidues bk) (lweCtResidues ct_in) =
      ctResidues (mvBlindRotate b_g bk (scale : ZMod q) ct_in) := by
  by_cases hq : q = 0
  · subst hq
    have hd : d = 0 := by_contra fun hd => (Nat.not_lt_zero 0) (hq_pos hd)
    subst hd
    simp [mvBlindRotateResidues, blindRotateResidues, blindRotateAccResidues,
      blindRotateAccWithResidues, ctResidues, polyResidues]
  · let : NeZero q := ⟨hq⟩
    rw [mvBlindRotateResidues]
    dsimp only
    rw [lweModSwitchResidues_eq, mvInitPolyResidues_eq d q scale hq_odd, lweCtResidues,
      blindRotateResidues_eq, mvBlindRotate]

/-- `mvExtractResidues` agrees with `mvExtract` on canonical residue representations. -/
theorem mvExtractResidues_eq {d q : ℕ} [NeZero d] [NeZero q] (acc : Ciphertext d q)
    (v : Negacyclic ℤ d) :
    mvExtractResidues d q (ctResidues acc) (List.ofFn v.coeffs) =
      lweCtResidues (mvExtract acc v) := by
  have hvr : (List.ofFn v.coeffs).map (fun c => (c % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) v).coeffs := by
    apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    have hid : i < d := by simpa [polyResidues] using hi
    simp only [List.getElem_map, List.getElem_ofFn, polyResidues, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, ZMod.toNat_emod_eq_val]
  rw [mvExtractResidues]
  dsimp only
  rw [hvr, ctMulConstResidues_eq, sampleExtractResidues_eq, mvExtract]

private theorem mvPBS_scale_zero {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (gs : Fin k → ZMod (2 * d) → ℤ) (ct_in : LWECiphertext n q) (r : Fin k) :
    mvPBS b_g b_ks bk ksk (0 : ZMod q) gs ct_in r = ⟨0, 0⟩ := by
  have hcast0 : castPoly (q := q) (⟨fun _ => 0⟩ : Negacyclic ℤ d) = 0 := by
    ext i
    simp [castPoly]
  have hfold : ∀ (m : ℕ) (bk' : Fin m → RGSWCiphertext d q ℓ) (a' : Fin m → ZMod (2 * d)),
      Fin.foldl m (fun acc i =>
        rgswCMux b_g ℓ (bk' i) acc (acc.mulConst (negacyclicMonomial (a' i).val)))
        (0 : Ciphertext d q) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ _
      rfl
    | succ m ih =>
      intro bk' a'
      rw [Fin.foldl_succ_last, ih]
      simp [rgswCMux_eq, rgswExternalProduct_eq, Ciphertext.mulConst, polyDecomp,
        Ciphertext.ext_iff, hcast0]
  have hbr : mvBlindRotate b_g bk (0 : ZMod q) ct_in = 0 := by
    rw [mvBlindRotate, mvInitPoly, mul_zero, zero_smul, blindRotate_eq]
    rw [show ({ mask := 0, body := negacyclicMonomial _ * 0 } : Ciphertext d q) = 0 by
      ext i <;> simp]
    exact hfold n bk _
  have hext : mvExtract (0 : Ciphertext d q) (mvFactorPoly (gs r)) = ⟨0, 0⟩ := by
    apply LWECiphertext.ext
    · funext j
      simp [mvExtract, sampleExtract_mask, Ciphertext.mulConst]
    · simp [mvExtract, sampleExtract_body, Ciphertext.mulConst]
  rw [mvPBS]
  dsimp only
  rw [hbr, hext]
  apply LWECiphertext.ext
  · funext i
    simp [lweKeySwitch_mask, Radix.digit_eq_div_pow_mod]
  · simp [lweKeySwitch_body, Radix.digit_eq_div_pow_mod]

private theorem mvPBSResidues_zero_mod {d ℓ ℓ_ks n : ℕ}
    (b_g b_ks : ℕ) (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (v : List ℤ) (ct_in : List ℕ × ℕ) :
    (lweKeySwitchResidues d n 0 b_ks ℓ_ks ksk
      (mvExtractResidues d 0 (mvBlindRotateResidues d 0 b_g ℓ 0 bk ct_in) v)).2 = 0 := by
  have hjet (u : List ℤ) (t : ℕ) : (mulZJet (2 * d) u [])[t]?.getD 0 = 0 := by
    by_cases ht : t < 2 * d <;>
      simp [mulZJet, ForMathlib.Polynomial.CoeffList.mulJet,
        ForMathlib.Polynomial.CoeffList.cauchyCoeff, ht]
  have hbody_ext (u : List ℕ) :
      (sampleExtractResidues d 0 (ctMulConstResidues d 0 u ([], []))).2 = 0 := by
    dsimp only [sampleExtractResidues, sampleExtractAtResidues, ctMulConstResidues]
    rw [Nat.mod_zero]
    by_cases hd : 0 < d
    · rw [negacyclicMulResidues, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hd]
      simp [hjet]
    · simp [negacyclicMulResidues, Nat.eq_zero_of_not_pos hd]
  have hbr0 : mvBlindRotateResidues d 0 b_g ℓ 0 bk ct_in = ([], []) := by
    simp [mvBlindRotateResidues, blindRotateResidues, blindRotateAccResidues,
      blindRotateAccWithResidues]
  rw [mvExtractResidues, hbr0]
  dsimp only
  simp only [lweKeySwitchResidues, hbody_ext, Nat.mod_zero, Nat.cast_zero, zero_sub,
    Int.emod_zero, Int.toNat_eq_zero, neg_nonpos]
  exact Int.natCast_nonneg _

/-- `mvPBSResidues` agrees with `mvPBS` on canonical residue representations whenever
`k ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q` (so empty batches `k = 0` and `q ∣ scale` batches hold
even at `q = 0` and even `q`). -/
theorem mvPBSResidues_eq {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (scale : ℕ)
    (hq_odd : k ≠ 0 → (scale : ZMod q) ≠ 0 → Odd q) (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (gs : Fin k → ZMod (2 * d) → ℤ) (ct_in : LWECiphertext n q) :
    mvPBSResidues d q b_g b_ks ℓ ℓ_ks scale (bkResidues bk) (lweKSKResidues ksk)
        (List.ofFn fun r => List.ofFn fun j : Fin d => gs r (j.val : ZMod (2 * d)))
        (lweCtResidues ct_in) =
      List.ofFn fun r => lweCtResidues (mvPBS b_g b_ks bk ksk (scale : ZMod q) gs ct_in r) := by
  by_cases hk : k = 0
  · subst hk
    simp [mvPBSResidues]
  · have hlen : (lweCtResidues ct_in).1.length = n := by simp [lweCtResidues, polyResidues]
    have hne : (List.ofFn fun r : Fin k =>
        List.ofFn fun j : Fin d => gs r (j.val : ZMod (2 * d))).isEmpty = false := by
      simp [hk]
    by_cases hq : q = 0
    · subst hq
      have hs : scale = 0 := by_contra fun hs => by
        exact absurd (hq_odd hk fun h0 => hs (Int.ofNat_eq_zero.mp h0)) (by decide)
      subst hs
      rw [mvPBSResidues, hne]
      simp only [Bool.false_eq_true, ↓reduceIte, hlen, Nat.cast_zero, mvPBS_scale_zero,
        List.map_ofFn, Function.comp_def]
      congr 1
      funext r
      apply Prod.ext
      · apply List.ext_getElem
          (by simp [lweKeySwitchResidues, lweCtResidues, polyResidues]) fun _ _ _ => by
          simp [lweKeySwitchResidues, lweCtResidues, polyResidues]
      · exact mvPBSResidues_zero_mod b_g b_ks (bkResidues bk) (lweKSKResidues ksk) _ _
    · let : NeZero q := ⟨hq⟩
      rw [mvPBSResidues, hne]
      simp only [Bool.false_eq_true, ↓reduceIte, hlen, List.map_ofFn, Function.comp_def]
      congr 1
      funext r
      rw [mvBlindRotateResidues_eq scale (fun _ => Nat.pos_of_ne_zero hq)
            (fun _ hs => hq_odd hk hs) b_g bk ct_in,
          mvFactorPolyResidues_eq, mvExtractResidues_eq, lweKeySwitchResidues_eq, mvPBS]

/-- `batchPBSResidues` agrees with `batchPBS` on canonical residue representations whenever
`k ≠ 0 → 0 < q` (so empty batches `k = 0` hold even at `q = 0`). -/
theorem batchPBSResidues_eq {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (hq : k ≠ 0 → 0 < q)
    (b_g b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin k → ZMod (2 * d) → ZMod q) (cts : Fin k → LWECiphertext n q) :
    batchPBSResidues d q b_g b_ks ℓ ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        (List.ofFn fun r => polyResidues (testPoly (fs r)).coeffs)
        (List.ofFn fun r => lweCtResidues (cts r)) =
      List.ofFn fun r => lweCtResidues (batchPBS b_g b_ks bk ksk fs cts r) := by
  by_cases hk : k = 0
  · subst hk
    simp [batchPBSResidues]
  · let : NeZero q := ⟨(hq hk).ne'⟩
    apply List.ext_getElem (by simp [batchPBSResidues]) fun r hr _ => ?_
    have hrk : r < k := by simpa [batchPBSResidues] using hr
    simp only [batchPBSResidues, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      pbsResidues_eq, batchPBS_eq]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `mvInitPolyResidues` is computable in polynomial time with unary `d` and binary `q`, `scale`. -/
@[fun_prop]
theorem computableInPolyTime_mvInitPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d q scale : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hscale : ComputableInPolyTime scale enc encNat) :
    ComputableInPolyTime (fun x => mvInitPolyResidues (d x) (q x) (scale x))
      enc (encList encNat) := by
  unfold mvInitPolyResidues
  realize_ppt

/-- `mvFactorPolyResidues` is computable in polynomial time with unary `d` and binary integer
table entries. -/
@[fun_prop]
theorem computableInPolyTime_mvFactorPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {g : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hg : ComputableInPolyTime g enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => mvFactorPolyResidues (d x) (g x))
      enc (encList encIntBin) := by
  unfold mvFactorPolyResidues
  realize_ppt

/-- `mvBlindRotateResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`ℓ`, `scale`. -/
@[fun_prop]
theorem computableInPolyTime_mvBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ scale : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ct_in : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hscale : ComputableInPolyTime scale enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hct : ComputableInPolyTime ct_in enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => mvBlindRotateResidues (d x) (q x) (b_g x) (ℓ x) (scale x) (bk x) (ct_in x))
      enc encCtResidues := by
  realize_ppt [mvBlindRotateResidues]

/-- `mvExtractResidues` is computable in polynomial time with unary `d` and binary `q` and integer
factor polynomial coefficients. -/
@[fun_prop]
theorem computableInPolyTime_mvExtractResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {acc : α → List ℕ × List ℕ} {v : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hacc : ComputableInPolyTime acc enc encCtResidues)
    (hv : ComputableInPolyTime v enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => mvExtractResidues (d x) (q x) (acc x) (v x))
      enc encLWECtResidues := by
  realize_ppt [mvExtractResidues]

/-- `mvPBSResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`, `b_ks`,
`ℓ`, `ℓ_ks`, `scale` (deriving `n` from `ct_in.1.length` and `k` from `gs`). -/
@[fun_prop]
theorem computableInPolyTime_mvPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks scale : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {gs : α → List (List ℤ)} {ct_in : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hscale : ComputableInPolyTime scale enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hgs : ComputableInPolyTime gs enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct_in enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => mvPBSResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x) (scale x)
        (bk x) (ksk x) (gs x) (ct_in x))
      enc (encList encLWECtResidues) := by
  unfold mvPBSResidues
  realize_ppt

/-- `batchPBSResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`b_ks`, `ℓ`, `ℓ_ks` (deriving `n` from each ciphertext mask length and `k` from `fs.zip cts`). -/
@[fun_prop]
theorem computableInPolyTime_batchPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {fs : α → List (List ℕ)} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hfs : ComputableInPolyTime fs enc encPolyVecResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => batchPBSResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (bk x) (ksk x) (fs x) (cts x))
      enc (encList encLWECtResidues) := by
  unfold batchPBSResidues
  realize_ppt

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

private def witBatchedPoly (a b : ℕ) : Negacyclic (ZMod 17) 2 :=
  Negacyclic.ofCoeffs ![a, b]

private def witBatchedBK : Fin 1 → RGSWCiphertext 2 17 3 :=
  ![⟨![⟨witBatchedPoly 3 5, witBatchedPoly 8 2⟩,
       ⟨witBatchedPoly 3 5, witBatchedPoly 5 5⟩,
       ⟨witBatchedPoly 3 5, witBatchedPoly 10 0⟩],
     ![⟨witBatchedPoly 3 5, witBatchedPoly 10 1⟩,
       ⟨witBatchedPoly 3 5, witBatchedPoly 13 1⟩,
       ⟨witBatchedPoly 3 5, witBatchedPoly 8 1⟩]⟩]

private def witBatchedKSK : LWEKeySwitchKey 2 1 17 3 :=
  ⟨![![⟨![7], 9⟩, ⟨![7], 12⟩, ⟨![7], 7⟩],
     ![⟨![7], 7⟩, ⟨![7], 4⟩, ⟨![7], 9⟩]]⟩

private def witBatchedCt₀ : LWECiphertext 1 17 := ⟨![9], 6⟩
private def witBatchedCt₁ : LWECiphertext 1 17 := ⟨![4], 11⟩

private def witBatchedGs : Fin 2 → ZMod 4 → ℤ :=
  ![fun x => if x.val = 0 then 1 else if x.val = 1 then 2 else if x.val = 2 then -1 else -2,
    fun x => if x.val = 0 then 3 else if x.val = 1 then -1 else if x.val = 2 then -3 else 1]

private def witBatchedFs : Fin 2 → ZMod 4 → ZMod 17 :=
  ![fun x => (witBatchedGs 0 x : ZMod 17), fun x => (witBatchedGs 1 x : ZMod 17)]

-- W1a: non-degenerate multi-value PBS (`d = 2, n = 1, Odd q = 17, k = 2`, distinct nonzero
-- negacyclic integer LUTs, concrete nonzero BK/KSK/ct/scale corresponding to `s_in = ![true]`,
-- `S = 1 - X`, `msk = 3 + 5X`, `err = 1 - X`, and KSK mask `![7]` with error `1`), verifying
-- `mvPBSResidues_eq` and pinning the exact concrete output via `decide`.
private example :
    mvPBSResidues 2 17 2 2 3 3 5 (bkResidues witBatchedBK) (lweKSKResidues witBatchedKSK)
      (List.ofFn fun r => List.ofFn fun j : Fin 2 => witBatchedGs r (j.val : ZMod 4))
      (lweCtResidues witBatchedCt₀) = [([2], 1), ([2], 6)] ∧
      mvPBSResidues 2 17 2 2 3 3 5 (bkResidues witBatchedBK) (lweKSKResidues witBatchedKSK)
        (List.ofFn fun r => List.ofFn fun j : Fin 2 => witBatchedGs r (j.val : ZMod 4))
        (lweCtResidues witBatchedCt₀) =
        List.ofFn fun r => lweCtResidues
          (mvPBS 2 2 witBatchedBK witBatchedKSK (5 : ZMod 17) witBatchedGs witBatchedCt₀ r) :=
  ⟨by decide, mvPBSResidues_eq 5 (fun _ _ => ⟨8, rfl⟩) 2 2 witBatchedBK witBatchedKSK
    witBatchedGs witBatchedCt₀⟩

-- W1b: non-degenerate shared-key batched PBS (`d = 2, n = 1, q = 17, k = 2`, distinct nonzero LUTs
-- and distinct nonzero ciphertexts), verifying `batchPBSResidues_eq` and pinning the exact
-- concrete output via `decide`.
private example :
    batchPBSResidues 2 17 2 2 3 3 (bkResidues witBatchedBK) (lweKSKResidues witBatchedKSK)
      (List.ofFn fun r => polyResidues (testPoly (d := 2) (q := 17) (witBatchedFs r)).coeffs)
      (List.ofFn fun r => lweCtResidues (![witBatchedCt₀, witBatchedCt₁] r)) =
      [([6], 6), ([16], 1)] ∧
      batchPBSResidues 2 17 2 2 3 3 (bkResidues witBatchedBK) (lweKSKResidues witBatchedKSK)
        (List.ofFn fun r => polyResidues (testPoly (d := 2) (q := 17) (witBatchedFs r)).coeffs)
        (List.ofFn fun r => lweCtResidues (![witBatchedCt₀, witBatchedCt₁] r)) =
        List.ofFn fun r => lweCtResidues
          (batchPBS 2 2 witBatchedBK witBatchedKSK witBatchedFs
            ![witBatchedCt₀, witBatchedCt₁] r) :=
  ⟨by decide, batchPBSResidues_eq (fun _ => by omega) 2 2 witBatchedBK witBatchedKSK
    witBatchedFs ![witBatchedCt₀, witBatchedCt₁]⟩

-- W2: closed 0-binder boundaries (`d = 0` and `k = 0` at `q = 0`, `scale = 0` at `q = 0`/`2`,
-- nonzero multiple `scale = 4` at even `q = 4`, `q = 1`, `b_g = 0`, `ℓ = 0`, mismatched
-- `fs`/`cts` lengths, and separation counterexamples backing `Odd q` and `0 < q`).
private example :
    mvInitPolyResidues 0 0 5 = [] ∧
      mvInitPolyResidues 0 0 5 = polyResidues (mvInitPoly 0 0 (5 : ZMod 0)).coeffs ∧
      mvFactorPolyResidues 0 [] = [] ∧
      mvBlindRotateResidues 0 0 2 3 5 [] ([], 0) = ([], []) ∧
      mvBlindRotateResidues 0 0 2 3 5 (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 0 0 3))
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) =
        ctResidues (mvBlindRotate 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 0 0 3) (5 : ZMod 0)
          (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) ∧
      mvPBSResidues 2 0 2 2 3 3 5
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3))
        (lweKSKResidues (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3))
        (List.ofFn fun r : Fin 0 => List.ofFn fun j : Fin 2 => (Fin.elim0 r : ZMod 4 → ℤ) j)
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) =
        List.ofFn (fun r : Fin 0 => lweCtResidues
          (mvPBS 2 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3)
            (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3)
            (5 : ZMod 0) Fin.elim0 ⟨Fin.elim0, 0⟩ r)) ∧
      batchPBSResidues 2 0 2 2 3 3
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3))
        (lweKSKResidues (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3))
        (List.ofFn fun r : Fin 0 => polyResidues (testPoly (d := 2) (q := 0) (Fin.elim0 r)).coeffs)
        (List.ofFn fun r : Fin 0 => lweCtResidues (Fin.elim0 r : LWECiphertext 0 0)) =
        List.ofFn (fun r : Fin 0 => lweCtResidues
          (batchPBS 2 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3)
            (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3)
            Fin.elim0 Fin.elim0 r)) :=
  ⟨rfl, mvInitPolyResidues_eq 0 0 5 (fun h _ => absurd rfl h), rfl, rfl,
   mvBlindRotateResidues_eq 5 (fun h => absurd rfl h) (fun h _ => absurd rfl h) 2 Fin.elim0
     ⟨Fin.elim0, 0⟩,
   mvPBSResidues_eq 5 (fun h _ => absurd rfl h) 2 2 Fin.elim0 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
     Fin.elim0 ⟨Fin.elim0, 0⟩,
   batchPBSResidues_eq (fun h => absurd rfl h) 2 2 Fin.elim0 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
     Fin.elim0 Fin.elim0⟩

private example :
    mvInitPolyResidues 2 0 0 = polyResidues (mvInitPoly 2 0 (0 : ZMod 0)).coeffs ∧
      mvInitPolyResidues 1 4 4 = polyResidues (mvInitPoly 1 4 (4 : ZMod 4)).coeffs ∧
      mvBlindRotateResidues 2 2 2 3 0 (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 2 3))
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 2)) =
        ctResidues (mvBlindRotate 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 2 3) (0 : ZMod 2)
          (⟨Fin.elim0, 0⟩ : LWECiphertext 0 2)) ∧
      mvBlindRotateResidues 1 4 2 3 4 (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 1 4 3))
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 4)) =
        ctResidues (mvBlindRotate 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 1 4 3) (4 : ZMod 4)
          (⟨Fin.elim0, 0⟩ : LWECiphertext 0 4)) ∧
      mvPBSResidues 2 0 2 2 3 3 0
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3))
        (lweKSKResidues (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3))
        (List.ofFn fun _ : Fin 1 => List.ofFn fun j : Fin 2 => (witBatchedGs 0 (j.val : ZMod 4)))
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) =
        List.ofFn (fun r : Fin 1 => lweCtResidues
          (mvPBS 2 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3)
            (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3)
            (0 : ZMod 0) (fun _ => witBatchedGs 0) ⟨Fin.elim0, 0⟩ r)) ∧
      mvPBSResidues 1 4 2 2 3 3 4
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 1 4 3))
        (lweKSKResidues (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 1 0 4 3))
        (List.ofFn fun _ : Fin 1 => List.ofFn fun _ : Fin 1 => (1 : ℤ))
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 4)) =
        List.ofFn (fun r : Fin 1 => lweCtResidues
          (mvPBS 2 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 1 4 3)
            (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 1 0 4 3)
            (4 : ZMod 4) (fun _ _ => 1) ⟨Fin.elim0, 0⟩ r)) :=
  ⟨mvInitPolyResidues_eq 2 0 0 (fun _ h => absurd rfl h),
   mvInitPolyResidues_eq 1 4 4 (fun _ h => absurd (by decide) h),
   mvBlindRotateResidues_eq 0 (fun _ => by omega) (fun _ h => absurd rfl h) 2 Fin.elim0
     ⟨Fin.elim0, 0⟩,
   mvBlindRotateResidues_eq 4 (fun _ => by omega) (fun _ h => absurd (by decide) h) 2 Fin.elim0
     ⟨Fin.elim0, 0⟩,
   mvPBSResidues_eq (d := 2) (q := 0) (ℓ := 3) (ℓ_ks := 3) (n := 0) (k := 1) 0
     (fun _ h => absurd rfl h) 2 2 Fin.elim0 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
     (fun _ => witBatchedGs 0) ⟨Fin.elim0, 0⟩,
   mvPBSResidues_eq (d := 1) (q := 4) (ℓ := 3) (ℓ_ks := 3) (n := 0) (k := 1) 4
     (fun _ h => absurd (by decide) h) 2 2 Fin.elim0 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
     (fun _ _ => 1) ⟨Fin.elim0, 0⟩⟩

private example :
    mvInitPolyResidues 2 1 5 = [0, 0] ∧
      mvInitPolyResidues 2 17 0 = [0, 0] ∧
      mvExtractResidues 2 1 ([0, 0], [0, 0]) [1, -1] = ([0, 0], 0) ∧
      mvBlindRotateResidues 2 17 0 3 5 (bkResidues witBatchedBK)
        (lweCtResidues witBatchedCt₀) = ([0, 0], [11, 6]) ∧
      mvBlindRotateResidues 2 17 2 0 5
        (bkResidues (fun _ : Fin 1 => (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 2 17 0)))
        (lweCtResidues witBatchedCt₀) = ([0, 0], [11, 6]) ∧
      batchPBSResidues 2 17 2 2 3 3 (bkResidues witBatchedBK) (lweKSKResidues witBatchedKSK)
        [[1, 2], [3, 16]] [lweCtResidues witBatchedCt₀] = [([6], 6)] ∧
      batchPBSResidues 2 17 2 2 3 3 (bkResidues witBatchedBK) (lweKSKResidues witBatchedKSK)
        [[1, 2]] [lweCtResidues witBatchedCt₀, lweCtResidues witBatchedCt₁] = [([6], 6)] := by
  decide

private example :
    mvInitPolyResidues 2 2 1 ≠ polyResidues (mvInitPoly 2 2 (1 : ZMod 2)).coeffs ∧
      mvBlindRotateResidues 2 0 2 3 5 (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3))
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) ≠
        ctResidues (mvBlindRotate 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3) (5 : ZMod 0)
          (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) ∧
      batchPBSResidues 2 0 2 2 3 3
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3))
        (lweKSKResidues (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3))
        (List.ofFn fun _ : Fin 1 => polyResidues (testPoly (d := 2) (q := 0) (fun _ => 1)).coeffs)
        (List.ofFn fun _ : Fin 1 => lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) ≠
        List.ofFn (fun r : Fin 1 => lweCtResidues
          (batchPBS 2 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3)
            (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3)
            (fun _ _ => 1) (fun _ => ⟨Fin.elim0, 0⟩) r)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hhead := congrArg List.head? h
    have hinv2 : (2 : ZMod 2)⁻¹ = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide]
      exact ZMod.inv_zero 2
    simp [mvInitPolyResidues, polyResidues, mvInitPoly, hinv2] at hhead
  · have hlen := congrArg (fun p => p.1.length) h
    simp [mvBlindRotateResidues, blindRotateResidues, blindRotateAccResidues,
      blindRotateAccWithResidues, ctResidues, polyResidues] at hlen
  · have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
    have hlhs :
        ((batchPBSResidues 2 0 2 2 3 3 (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3))
          (lweKSKResidues (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3))
          (List.ofFn fun _ : Fin 1 =>
            polyResidues (testPoly (d := 2) (q := 0) (fun _ => 1)).coeffs)
          (List.ofFn fun _ : Fin 1 => lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0))).headD
            ([], 0)).2 = 0 := by
      have hse : sampleExtractResidues 2 0 ([], []) = ([0, 0], 0) := by decide
      simp only [batchPBSResidues, pbsResidues, blindRotateResidues, blindRotateAccResidues,
        blindRotateAccWithResidues, decide_true, Bool.or_true, List.ofFn_succ, List.ofFn_zero,
        List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.headD_cons,
        ↓reduceIte, hse, lweKeySwitchResidues, Nat.mod_zero, Nat.cast_zero, zero_sub,
        Int.emod_zero, Int.toNat_eq_zero, neg_nonpos]
      exact Int.natCast_nonneg _
    have hrhs :
        ((List.ofFn fun r : Fin 1 => lweCtResidues
          (batchPBS 2 2 (Fin.elim0 : Fin 0 → RGSWCiphertext 2 0 3)
            (⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ : LWEKeySwitchKey 2 0 0 3)
            (fun _ _ => 1) (fun _ => ⟨Fin.elim0, 0⟩) r)).headD ([], 0)).2 = 1 := by
      have hms : (lweModSwitch 4 (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)).body = 0 := by
        simp [lweModSwitch_body, ZMod.modulusSwitch]
      simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons, lweCtResidues, batchPBS_eq,
        pbs_eq, blindRotate_eq, Fin.foldl_zero, sampleExtract_body, lweKeySwitch_body,
        mul_zero, Finset.sum_const_zero, sub_zero, hms, ZMod.val_zero, Nat.sub_zero,
        Negacyclic.coeffs_negacyclicMonomial_mul]
      simp [testPoly]
    exact absurd (hlhs.symm.trans (hbody.trans hrhs)) (by decide)

end Cslib.Crypto.RLWE.TFHE
