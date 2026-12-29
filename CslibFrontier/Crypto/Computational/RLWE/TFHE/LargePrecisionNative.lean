/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomainNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecision
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Without-Padding Large-Precision PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for multi-bit LSB-first
bit extraction and without-padding large-precision programmable bootstrapping
(`CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecision.lean`) over `Negacyclic (ZMod q) d`
and `LWECiphertext n q`:

1. **Single-bit LSB extraction** (`extractBitStepResidues`): scales the input ciphertext by
   `powMod q 2 (p - 1 - j)` and shifts the body by `-(q / 4)` modulo `q`, modulus-switches to
   `2 * d`, runs two blind rotations with `constSignLUT` (using `q >>> p` and `powMod q 2 j` for
   the halving shift `((q + 1) / 2 * (powMod q 2 j * (q >>> p) % q)) % q`), and subtracts via
   `lweSubResidues`. Fails closed to `(([], 0), ([], 0))` when `d = 0` or `q = 0`.
2. **Full `p`-bit extraction** (`extractBitsResidues`): folds `extractBitStepResidues` over
   `j = 0, ..., p - 1`, returning the `p` extracted selector ciphertexts in LSB-first order
   (or `[]` when `d = 0`, `q = 0`, or `p = 0`).
3. **Without-padding large-precision PBS** (`wopPBSResidues`): caps `p' := min p table.length`
   (matching `p` on canonical length-`2 ^ p` tables while keeping `p` binary), runs
   `extractBitsResidues`, maps `circuitBootstrapResidues` over the selector ciphertexts, builds
   trivial leaves from `table`, evaluates `cmuxTreeResidues`, and applies `sampleExtractResidues`
   and `lweKeySwitchResidues`. Short-circuits when `p' = 0`, `ℓ_out = 0`, or `b_out = 0`.

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.extractBitStep`, `TFHE.extractBits`, and `TFHE.wopPBS`, reusing
`encCircuitBootKeyResidues`, `circuitBootKeyResidues`, `encBKResidues`, `encLWEKSKResidues`,
`encLWECtResidues`, `bkResidues`, `lweKSKResidues`, `lweCtResidues`, `circuitBootstrapResidues`,
and `cmuxTreeResidues` directly from `TFHE.FullDomainNative`, `TFHE.Native`, and `CMuxTree.Native`.

* In `extractBitStepResidues`, only `d` uses unary `encUnary`; `q`, `p`, `j`, `b_br`, `b_ks`,
  `ℓ_br`, `ℓ_ks`, and framed residue lists use binary `encNat`.
* In `extractBitsResidues`, `d` and `p` use unary `encUnary` (`p` is the output list length); `q`,
  `b_br`, `b_ks`, `ℓ_br`, `ℓ_ks`, and framed residue lists use binary `encNat`.
* In `wopPBSResidues`, `d` and `ℓ_out` use unary `encUnary` (`ℓ_out` is the intermediate RGSW
  gadget length produced by `circuitBootstrapResidues`, matching `TFHE.FullDomainNative`); `p`
  remains binary `encNat` via `p' := min p table.length`, and `q`, `b_br`, `b_pf`, `b_out`, `ℓ_br`,
  `ℓ_pf`, `b_ks`, `ℓ_ks`, and framed residue lists use binary `encNat`.

Noise sampling, sub-Gaussian analysis, `PrivFuncKSKey`-compressed vertical packing, and
computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.extractBitStepResidues`: native single-bit LSB extraction and subtraction
  step realizing `TFHE.extractBitStep`.
* `Cslib.Crypto.RLWE.TFHE.extractBitsResidues`: native LSB-first `p`-bit extraction realizing
  `TFHE.extractBits`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSResidues`: native without-padding large-precision PBS realizing
  `TFHE.wopPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.extractBitStepResidues_eq`: exact agreement with `TFHE.extractBitStep`
  under `[NeZero d] [NeZero q]` and `((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) ≠ 0 → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.extractBitsResidues_eq`: exact agreement with `TFHE.extractBits` under
  `[NeZero d]`, `p ≠ 0 → 0 < q`, and `1 < p → 2 ^ p ≤ q → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSResidues_eq`: exact agreement with `TFHE.wopPBS` under
  `[NeZero d]`, `p ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q`, and
  `p ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_extractBitStepResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_extractBitsResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_wopPBSResidues`: uniform `@[fun_prop]`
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

/-! ### 1. Native Bit Extraction and Without-Padding PBS Operations -/

/-- Native single-bit LSB extraction and subtraction step realizing `TFHE.extractBitStep`.
Scales `ct` by `powMod q 2 (p - 1 - j)`, shifts the body by `-(q / 4)` modulo `q`, modulus-switches
to `2 * d`, runs two blind rotations with `constSignLUT` (computing the halving shift via
`powMod q 2 j` and `q >>> p`), and subtracts via `lweSubResidues`. Fails closed to
`(([], 0), ([], 0))` when `d = 0` or `q = 0` so polynomial-time output bounds hold for all inputs.
-/
@[expose] def extractBitStepResidues (d q p j b_br b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ct : List ℕ × ℕ) :
    (List ℕ × ℕ) × (List ℕ × ℕ) :=
  if d = 0 || q = 0 then (([], 0), ([], 0))
  else
    let s := powMod q 2 (p - 1 - j)
    let ctShift : List ℕ × ℕ :=
      (ct.1.map fun a => s * a % q, (s * ct.2 % q + (q - q / 4)) % q)
    let ctMs := lweModSwitchResidues q (2 * d) ctShift
    let runBR (tv : ℕ) :=
      lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk
        (sampleExtractResidues d q
          (blindRotateResidues d q b_br ℓ_br bk ctMs.1 ctMs.2 (List.replicate d tv)))
    let bitCt := runBR (q / 4)
    let half := ((q + 1) / 2 * (powMod q 2 j * (q >>> p) % q)) % q
    let rawCt := runBR half
    (bitCt, lweSubResidues q ct (rawCt.1, (rawCt.2 + half) % q))

/-- Native LSB-first `p`-bit extraction realizing `TFHE.extractBits`. Folds
`extractBitStepResidues` over `List.range p` and reverses the accumulated selector list (returning
`[]` when `d = 0`, `q = 0`, or `p = 0`). -/
@[expose] def extractBitsResidues (d q p b_br b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ct : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  if d = 0 || q = 0 || p = 0 then []
  else
    ((List.range p).foldl
      (fun (acc, cur) j =>
        let step := extractBitStepResidues d q p j b_br b_ks ℓ_br ℓ_ks bk ksk cur
        (step.1 :: acc, step.2))
      ([], ct)).1.reverse

/-- Native without-padding large-precision TFHE programmable bootstrapping realizing `TFHE.wopPBS`.
Caps `p' := min p table.length` so `p` remains binary `encNat` while agreeing with `p` on canonical
length-`2 ^ p` tables. Returns `([], 0)` when `d = 0` or when `q = 0` with nonzero
`p', ℓ_out, b_out`; short-circuits to `(List.replicate ct.1.length 0, table.getD 0 0 % q)` when
`p' = 0`, `ℓ_out = 0`, or `b_out = 0`. -/
@[expose] def wopPBSResidues (d q p b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (table : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let p' := min p table.length
  if d = 0 then ([], 0)
  else if p' = 0 || ℓ_out = 0 || b_out = 0 then
    (List.replicate ct.1.length 0, table.getD 0 0 % q)
  else if q = 0 then ([], 0)
  else
    let sels := extractBitsResidues d q p' b_br b_ks ℓ_br ℓ_ks cbk.1 ksk ct
    let rgswSels := sels.map fun s =>
      circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out cbk s
    let leaves := table.map fun v => (List.replicate d 0, v % q :: List.replicate (d - 1) 0)
    let acc := cmuxTreeResidues d q b_out ℓ_out rgswSels leaves
    lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 2. Exact Semantic Equivalences -/

private theorem half_shift_eq {q p j : ℕ} [NeZero q]
    (hodd : ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) ≠ 0 → Odd q) :
    ((q + 1) / 2 * (powMod q 2 j * (q >>> p) % q)) % q =
      ((2 : ZMod q)⁻¹ * ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q)).val := by
  have hpow : powMod q 2 j * (q >>> p) % q = (2 ^ j * (q / 2 ^ p)) % q := by
    rw [powMod_of_ne_zero (NeZero.ne q), Nat.shiftRight_eq_div_pow, Nat.mod_mul_mod]
  rw [hpow, ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_mul,
    ZMod.natCast_mod]
  by_cases h0 : ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) = 0
  · simp [h0]
  · obtain ⟨m, hm⟩ := hodd h0
    have hmul : (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
      have h : 2 * ((q + 1) / 2) = q + 1 := by omega
      have hc : ((2 * ((q + 1) / 2) : ℕ) : ZMod q) = 1 := by
        rw [h]
        simp
      exact_mod_cast hc
    rw [(ZMod.inv_eq_of_mul_eq_one q 2 _ hmul).symm]

private theorem extractBitStep_run_eq {n d q ℓ_br ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (p j b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct : LWECiphertext n q) (x : ZMod q) :
    let ctShift : LWECiphertext n q :=
      ⟨(2 ^ (p - 1 - j) : ZMod q) • ct.mask, (2 ^ (p - 1 - j) : ZMod q) • ct.body - (q / 4 : ℕ)⟩
    let ctMs := lweModSwitchResidues q (2 * d)
      ((lweCtResidues ct).1.map fun a => powMod q 2 (p - 1 - j) * a % q,
       (powMod q 2 (p - 1 - j) * (lweCtResidues ct).2 % q + (q - q / 4)) % q)
    lweKeySwitchResidues d (lweCtResidues ct).1.length q b_ks ℓ_ks (lweKSKResidues ksk)
      (sampleExtractResidues d q (blindRotateResidues d q b_br ℓ_br (bkResidues bk)
        ctMs.1 ctMs.2 (List.replicate d x.val))) =
    lweCtResidues (lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br bk
      (lweModSwitch (2 * d) ctShift).mask (lweModSwitch (2 * d) ctShift).body
      (testPoly (constSignLUT d q x))))) := by
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
  dsimp only
  have hshift :
      ((lweCtResidues ct).1.map fun a => powMod q 2 (p - 1 - j) * a % q,
        (powMod q 2 (p - 1 - j) * (lweCtResidues ct).2 % q + (q - q / 4)) % q) =
      lweCtResidues (⟨(2 ^ (p - 1 - j) : ZMod q) • ct.mask,
        (2 ^ (p - 1 - j) : ZMod q) • ct.body - (q / 4 : ℕ)⟩ : LWECiphertext n q) := by
    apply Prod.ext
    · exact List.ext_getElem (by simp [lweCtResidues, polyResidues]) fun i hi _ => by
        simp only [lweCtResidues, polyResidues, List.getElem_map, List.getElem_ofFn,
          Pi.smul_apply, smul_eq_mul, powMod_of_ne_zero (NeZero.ne q)]
        rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_mul,
          ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    · simp only [lweCtResidues, smul_eq_mul, powMod_of_ne_zero (NeZero.ne q)]
      rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod]
      simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        ZMod.natCast_zmod_val, Nat.cast_sub (Nat.div_le_self q 4), ZMod.natCast_self,
        sub_eq_add_neg, zero_add]
  have htv : List.replicate d x.val = polyResidues (testPoly (constSignLUT d q x)).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
      have hid : i < d := by simpa using hi
      simp [polyResidues, coeffs_testPoly, constSignLUT,
        Nat.mod_eq_of_lt (show i < 2 * d by omega), hid]
  rw [hshift, lweModSwitchResidues_eq,
    show (lweCtResidues ct).1.length = n by simp [lweCtResidues, polyResidues], htv,
    lweCtResidues, blindRotateResidues_eq, sampleExtractResidues_eq, lweKeySwitchResidues_eq]

/-- `extractBitStepResidues` agrees with `TFHE.extractBitStep` under `[NeZero d] [NeZero q]` and
`((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) ≠ 0 → Odd q` (so even `q` is permitted whenever
`2 ^ j * (q / 2 ^ p)` vanishes modulo `q`, e.g. when `q < 2 ^ p`). -/
theorem extractBitStepResidues_eq {n d q ℓ_br ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (p j b_br b_ks : ℕ) (hodd : ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) ≠ 0 → Odd q)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct : LWECiphertext n q) :
    extractBitStepResidues d q p j b_br b_ks ℓ_br ℓ_ks
        (bkResidues bk) (lweKSKResidues ksk) (lweCtResidues ct) =
      let step := extractBitStep p j b_br b_ks bk ksk ct
      (lweCtResidues step.1, lweCtResidues step.2) := by
  let half : ZMod q := (2 : ZMod q)⁻¹ * ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q)
  let ctShift : LWECiphertext n q :=
    ⟨(2 ^ (p - 1 - j) : ZMod q) • ct.mask, (2 ^ (p - 1 - j) : ZMod q) • ct.body - (q / 4 : ℕ)⟩
  let raw := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br bk
    (lweModSwitch (2 * d) ctShift).mask (lweModSwitch (2 * d) ctShift).body
    (testPoly (constSignLUT d q half))))
  have hsub : ((lweCtResidues raw).1, ((lweCtResidues raw).2 + half.val) % q) =
      lweCtResidues (⟨raw.mask, raw.body + half⟩ : LWECiphertext n q) := by
    simp [lweCtResidues, ZMod.val_add]
  have hq4 := extractBitStep_run_eq p j b_br b_ks bk ksk ct ((q / 4 : ℕ) : ZMod q)
  rw [ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos q) (by decide))] at hq4
  unfold extractBitStepResidues extractBitStep
  rw [ite_eq_right (by simp [NeZero.ne d, NeZero.ne q])]
  dsimp only
  rw [half_shift_eq hodd, hq4, extractBitStep_run_eq p j b_br b_ks bk ksk ct]
  refine Prod.ext (by simp) ?_
  change lweSubResidues q (lweCtResidues ct)
    ((lweCtResidues raw).1, ((lweCtResidues raw).2 + half.val) % q) = _
  rw [hsub, lweSubResidues_eq]
  rfl

private theorem extractBits_foldl_eq {n d q ℓ_br ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (p b_br b_ks : ℕ) (hodd : ∀ j < p, ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) ≠ 0 → Odd q)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ (k j : ℕ) (_hjk : j + k ≤ p) (acc : List (List ℕ × ℕ)) (ct : LWECiphertext n q),
      ((List.range' j k).foldl
        (fun (a, cur) i =>
          let step := extractBitStepResidues d q p i b_br b_ks ℓ_br ℓ_ks
            (bkResidues bk) (lweKSKResidues ksk) cur
          (step.1 :: a, step.2))
        (acc, lweCtResidues ct)).1.reverse =
      acc.reverse ++ List.ofFn fun lvl : Fin k =>
        lweCtResidues
          (Nat.rec (motive := fun k => ℕ → LWECiphertext n q → Fin k → LWECiphertext n q)
            (fun _ _ => Fin.elim0)
            (fun _ ih j' c =>
              let step := extractBitStep p j' b_br b_ks bk ksk c
              Fin.cons step.1 (ih (j' + 1) step.2)) k j ct lvl)
  | 0, _, _, acc, _ => by simp
  | k + 1, j, hjk, acc, ct => by
    rw [List.range'_succ, List.foldl_cons]
    dsimp only
    rw [extractBitStepResidues_eq p j b_br b_ks (hodd j (by omega)) bk ksk ct,
      extractBits_foldl_eq p b_br b_ks hodd bk ksk k (j + 1) (by omega),
      List.reverse_cons, List.append_assoc, List.singleton_append, List.ofFn_succ]
    simp

/-- `extractBitsResidues` agrees with `TFHE.extractBits` under `[NeZero d]`, `p ≠ 0 → 0 < q`, and
`1 < p → 2 ^ p ≤ q → Odd q` (holding unconditionally at `q = 0` when `p = 0`, and for even `q`
whenever `p = 1` or `q < 2 ^ p`, since `p = 1` discards `step.2` where `(2 : ZMod q)⁻¹` enters). -/
theorem extractBitsResidues_eq {n d q ℓ_br ℓ_ks : ℕ} [NeZero d]
    (p b_br b_ks : ℕ) (hq : p ≠ 0 → 0 < q) (hodd : 1 < p → 2 ^ p ≤ q → Odd q)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct : LWECiphertext n q) :
    extractBitsResidues d q p b_br b_ks ℓ_br ℓ_ks
        (bkResidues bk) (lweKSKResidues ksk) (lweCtResidues ct) =
      List.ofFn fun lvl : Fin p => lweCtResidues (extractBits p b_br b_ks bk ksk ct lvl) := by
  by_cases hp : p = 0
  · subst hp
    simp [extractBitsResidues]
  · have : NeZero q := ⟨(hq hp).ne'⟩
    by_cases hp1 : p = 1
    · subst hp1
      have hfst := extractBitStep_run_eq 1 0 b_br b_ks bk ksk ct ((q / 4 : ℕ) : ZMod q)
      rw [ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos q) (by decide))] at hfst
      rw [extractBitsResidues, ite_eq_right (by simp [NeZero.ne d, NeZero.ne q])]
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, extractBitStepResidues, List.ofFn_succ, List.ofFn_zero,
        Fin.isValue]
      rw [ite_eq_right (by simp [NeZero.ne d, NeZero.ne q])]
      dsimp only
      exact congrArg (fun x => [x]) (by simpa [extractBits, extractBitStep] using hfst)
    · have hp_gt : 1 < p := by omega
      have hstep : ∀ j < p, ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) ≠ 0 → Odd q := fun j _ hne =>
        hodd hp_gt (by
          by_contra hlt
          simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)] at hne)
      rw [extractBitsResidues, ite_eq_right (by simp [NeZero.ne d, NeZero.ne q, hp]),
        List.range_eq_range']
      simpa [extractBits] using
        extractBits_foldl_eq p b_br b_ks hstep bk ksk p 0 (by omega) [] ct

private theorem toNat_emod_lt {q : ℕ} (hq : 0 < q) (a : ℤ) : (a % (q : ℤ)).toNat < q :=
  (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne'))).mpr
    (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq))

private theorem extractBitStep_wf {d q n : ℕ} [NeZero d] (hq : 0 < q)
    (p j b_br b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (cur : List ℕ × ℕ) (hcur : cur.1.length = n) :
    let st := extractBitStepResidues d q p j b_br b_ks ℓ_br ℓ_ks bk ksk cur
    (st.1.1.length = n ∧ (∀ v ∈ st.1.1, v < q) ∧ st.1.2 < q) ∧
      (st.2.1.length = n ∧ (∀ v ∈ st.2.1, v < q) ∧ st.2.2 < q) := by
  have hks (m : List ℕ × ℕ) :
      let o := lweKeySwitchResidues d cur.1.length q b_ks ℓ_ks ksk m
      o.1.length = n ∧ (∀ v ∈ o.1, v < q) ∧ o.2 < q :=
    ⟨by simpa [lweKeySwitchResidues] using hcur,
     fun _ hv => by
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
       exact Nat.mod_lt _ hq,
     toNat_emod_lt hq _⟩
  dsimp only [extractBitStepResidues]
  rw [ite_eq_right (by simp [NeZero.ne d, hq.ne'])]
  refine ⟨hks _, by simp [lweSubResidues, subResidues, lweKeySwitchResidues, hcur], ?_,
    toNat_emod_lt hq _⟩
  intro _ hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact toNat_emod_lt hq _

private theorem wopPBS_eq_zero_of_skip {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (p b_br b_pf b_out ℓ_out b_ks : ℕ) (hskip : p = 0 ∨ ℓ_out = 0 ∨ b_out = 0)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ p) → ZMod q) (ct : LWECiphertext n q) :
    wopPBS p b_br b_pf b_out ℓ_out b_ks cbk ksk table ct = ⟨0, table 0⟩ := by
  have hcmux (b ℓ k : ℕ) (hbℓ : ℓ = 0 ∨ b = 0) (s : Fin k → RGSWCiphertext d q ℓ)
      (f : Fin (2 ^ k) → Ciphertext d q) : cmuxTree b ℓ k s f = f 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [cmuxTree, ih]
      rcases hbℓ with rfl | rfl <;> ext i <;> simp [rgswCMux_eq, rgswExternalProduct_eq,
        show ∀ (m : ℕ) (a : Negacyclic (ZMod q) d) j, polyDecomp 0 m a j = 0 from
          fun _ _ _ => Negacyclic.ext (funext fun _ => by simp [polyDecomp])]
  rw [wopPBS]
  dsimp only
  rw [show cmuxTree b_out ℓ_out p (fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk
      (extractBits p b_br b_ks cbk.bk ksk ct i)) (fun idx => ⟨0, table idx • 1⟩) =
      ⟨0, table 0 • 1⟩ by
    rcases hskip with rfl | rfl | rfl
    · rfl
    · exact hcmux b_out 0 p (Or.inl rfl) _ _
    · exact hcmux 0 ℓ_out p (Or.inr rfl) _ _]
  ext i <;> simp [lweKeySwitch_mask, lweKeySwitch_body, sampleExtract_mask, sampleExtract_body,
    Radix.digit_eq_div_pow_mod, Negacyclic.coeffs_smul, Negacyclic.coeffs_one]

private theorem extractBitsResidues_lift {n d q : ℕ} [NeZero d] [NeZero q]
    (p b_br b_ks ℓ_br ℓ_ks : ℕ) (hp : p ≠ 0)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ct : LWECiphertext n q) :
    let ex := extractBitsResidues d q p b_br b_ks ℓ_br ℓ_ks bk ksk (lweCtResidues ct)
    ex.length = p ∧ ∀ s ∈ ex, ∃ s' : LWECiphertext n q, lweCtResidues s' = s := by
  let step (x : List (List ℕ × ℕ) × (List ℕ × ℕ)) (i : ℕ) :=
    let st := extractBitStepResidues d q p i b_br b_ks ℓ_br ℓ_ks bk ksk x.2
    (st.1 :: x.1, st.2)
  have hfold (l : List ℕ) (a : List (List ℕ × ℕ)) (c : List ℕ × ℕ)
      (ha : ∀ s ∈ a, s.1.length = n ∧ (∀ v ∈ s.1, v < q) ∧ s.2 < q) (hc : c.1.length = n) :
      (l.foldl step (a, c)).1.length = a.length + l.length ∧
        ∀ s ∈ (l.foldl step (a, c)).1, s.1.length = n ∧ (∀ v ∈ s.1, v < q) ∧ s.2 < q := by
    induction l generalizing a c with
    | nil => exact ⟨by simp, ha⟩
    | cons i is ih =>
      have hst := extractBitStep_wf (d := d) (n := n) (NeZero.pos q) p i b_br b_ks ℓ_br ℓ_ks bk
        ksk c hc
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using
        ih _ _ (fun s hs => (List.mem_cons.mp hs).elim (· ▸ hst.1) (ha s)) hst.2.1
  have ⟨hl, hm⟩ := hfold (List.range p) [] (lweCtResidues ct) (by simp)
    (by simp [lweCtResidues, polyResidues])
  rw [extractBitsResidues, ite_eq_right (by simp [NeZero.ne d, NeZero.ne q, hp])]
  refine ⟨by simpa using hl, fun s hs => ?_⟩
  obtain ⟨hsl, hsm, hsb⟩ := hm s (List.mem_reverse.mp hs)
  exact ⟨⟨fun i => (s.1[i.val]'(hsl ▸ i.isLt) : ZMod q), (s.2 : ZMod q)⟩, Prod.ext
    (List.ext_getElem (by simp [lweCtResidues, polyResidues, hsl]) fun i hi _ => by
      simp [lweCtResidues, polyResidues, ZMod.val_natCast_of_lt (hsm _ (List.getElem_mem _))])
    (by simp [lweCtResidues, ZMod.val_natCast_of_lt hsb])⟩

/-- `wopPBSResidues` agrees with `TFHE.wopPBS` on canonical length-`2 ^ p` tables under
`[NeZero d]`, `p ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q`, and
`p ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q` (when `ℓ_pf = 0` or `b_pf = 0`,
`circuitBootstrap` outputs the zero RGSW ciphertext independently of `extractBits`). -/
theorem wopPBSResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (p b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hq : p ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → 0 < q)
    (hodd : p ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ p) → ZMod q) (ct : LWECiphertext n q) :
    wopPBSResidues d q p b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun idx => (table idx).val) (lweCtResidues ct) =
      lweCtResidues (wopPBS p b_br b_pf b_out ℓ_out b_ks cbk ksk table ct) := by
  have hp_min : min p (List.ofFn fun idx : Fin (2 ^ p) => (table idx).val).length = p :=
    (List.length_ofFn (f := fun idx : Fin (2 ^ p) => (table idx).val)).symm ▸
      Nat.min_eq_left Nat.lt_two_pow_self.le
  by_cases hskip : p = 0 ∨ ℓ_out = 0 ∨ b_out = 0
  · rw [wopPBSResidues, hp_min, ite_eq_right (NeZero.ne d),
      ite_eq_left (by rcases hskip with rfl | rfl | rfl <;> simp),
      wopPBS_eq_zero_of_skip p b_br b_pf b_out ℓ_out b_ks hskip cbk ksk table ct]
    cases q with
    | zero => simp [lweCtResidues, polyResidues, List.ofFn_const]
    | succ _ => simp [lweCtResidues, polyResidues, List.ofFn_const,
        Nat.mod_eq_of_lt (ZMod.val_lt (table 0))]
  · push Not at hskip
    have : NeZero q := ⟨(hq hskip.1 hskip.2.1 hskip.2.2).ne'⟩
    have hleaves : (List.ofFn fun idx : Fin (2 ^ p) => (table idx).val).map
        (fun v => (List.replicate d 0, v % q :: List.replicate (d - 1) 0)) =
        List.ofFn fun idx : Fin (2 ^ p) => ctResidues (⟨0, table idx • 1⟩ : Ciphertext d q) := by
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun idx => Prod.ext (by simp [ctResidues, polyResidues])
        (List.ext_getElem (by simp [ctResidues, polyResidues, Nat.sub_add_cancel (NeZero.pos d)])
          fun i _ _ => by cases i <;> simp [ctResidues, polyResidues, Negacyclic.coeffs_smul,
            Negacyclic.coeffs_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]))
    have hsels_eq : (extractBitsResidues d q p b_br b_ks ℓ_br ℓ_ks (bkResidues cbk.bk)
          (lweKSKResidues ksk) (lweCtResidues ct)).map (fun s => circuitBootstrapResidues d q b_br
          b_pf b_out ℓ_br ℓ_pf ℓ_out (circuitBootKeyResidues cbk) s) =
        List.ofFn fun lvl : Fin p => rgswResidues (circuitBootstrap b_br b_pf b_out ℓ_out cbk
          (extractBits p b_br b_ks cbk.bk ksk ct lvl)) := by
      by_cases hpf : ℓ_pf = 0 ∨ b_pf = 0
      · have ⟨hlen, hlift⟩ := extractBitsResidues_lift (d := d) p b_br b_ks ℓ_br ℓ_ks hskip.1
          (bkResidues cbk.bk) (lweKSKResidues ksk) ct
        refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
        obtain ⟨s', hs'⟩ := hlift _ (List.getElem_mem (l := _) (n := k) (by simpa using hk))
        simp only [List.getElem_map, List.getElem_ofFn, ← hs']
        rw [circuitBootstrapResidues_eq b_br b_pf b_out ℓ_out
          (fun _ h1 h2 => hpf.elim (absurd · h1) (absurd · h2)) cbk s']
        rcases hpf with rfl | rfl <;>
          simp [circuitBootstrap, privFuncKeySwitch, Radix.digit_eq_div_pow_mod, Nat.mod_one]
      · push Not at hpf
        have ho := hodd hskip.1 hskip.2.1 hskip.2.2 hpf.1 hpf.2
        rw [extractBitsResidues_eq p b_br b_ks (fun _ => NeZero.pos q) (fun _ _ => ho),
          List.map_ofFn]
        exact congrArg List.ofFn (funext fun lvl =>
          circuitBootstrapResidues_eq b_br b_pf b_out ℓ_out (fun _ _ _ => ho) cbk _)
    rw [wopPBSResidues, hp_min, ite_eq_right (NeZero.ne d),
      ite_eq_right (by simp [hskip.1, hskip.2.1, hskip.2.2]), ite_eq_right (NeZero.ne q)]
    dsimp only [circuitBootKeyResidues]
    rw [show (bkResidues cbk.bk, privFuncKSKResidues cbk.pfksMask,
          privFuncKSKResidues cbk.pfksBody) = circuitBootKeyResidues cbk from rfl,
      hsels_eq, hleaves, cmuxTreeResidues_eq (fun _ _ _ _ => NeZero.pos q),
      show (lweCtResidues ct).1.length = n by simp [lweCtResidues, polyResidues],
      sampleExtractResidues_eq, lweKeySwitchResidues_eq]
    rfl

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `extractBitStepResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `p`, `j`, `b_br`, `b_ks`, `ℓ_br`, `ℓ_ks`, keys, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_extractBitStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q p j b_br b_ks ℓ_br ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encNat)
    (hj : ComputableInPolyTime j enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => extractBitStepResidues (d x) (q x) (p x) (j x) (b_br x) (b_ks x)
        (ℓ_br x) (ℓ_ks x) (bk x) (ksk x) (ct x))
      enc (encProd encLWECtResidues encLWECtResidues) := by
  have hdn : ComputableInPolyTime d enc encNat := by realize_ppt
  have hlen : ComputableInPolyTime (fun x => (ct x).1.length) enc encUnary := by realize_ppt
  have h2 := ComputableInPolyTime.const (encIn := enc) (encOut := encNat) (2 : ℕ)
  have hs := computableInPolyTime_powMod hq h2 (by realize_ppt :
    ComputableInPolyTime (fun x => p x - 1 - j x) enc encNat)
  have hpowj := computableInPolyTime_powMod hq h2 hj
  have hshr := ComputableInPolyTime.binary_shiftRight' hq hp
  have hhalf : ComputableInPolyTime
      (fun x => ((q x + 1) / 2 * (powMod (q x) 2 (j x) * (q x >>> p x) % q x)) % q x)
      enc encNat := by realize_ppt
  have hctShift : ComputableInPolyTime
      (fun x => ((ct x).1.map fun a => powMod (q x) 2 (p x - 1 - j x) * a % q x,
        (powMod (q x) 2 (p x - 1 - j x) * (ct x).2 % q x + (q x - q x / 4)) % q x))
      enc encLWECtResidues := by realize_ppt
  have hctMs : ComputableInPolyTime
      (fun x => lweModSwitchResidues (q x) (2 * d x)
        ((ct x).1.map fun a => powMod (q x) 2 (p x - 1 - j x) * a % q x,
         (powMod (q x) 2 (p x - 1 - j x) * (ct x).2 % q x + (q x - q x / 4)) % q x))
      enc encLWECtResidues := by realize_ppt
  have hrun (tv : α → ℕ) (htv : ComputableInPolyTime tv enc encNat) :=
    computableInPolyTime_lweKeySwitchResidues hdn hlen hq hb_ks hℓ_ks hksk
      (computableInPolyTime_sampleExtractResidues hd hq
        (computableInPolyTime_blindRotateResidues hd hq hb_br hℓ_br hbk
          ((ComputableInPolyTime.fst _ _).comp hctMs)
          ((ComputableInPolyTime.snd _ _).comp hctMs)
          (by realize_ppt : ComputableInPolyTime (fun x => List.replicate (d x) (tv x))
            enc (encList encNat))))
  have hbit := hrun (fun x => q x / 4) (by realize_ppt)
  have hraw := hrun _ hhalf
  have hctSub : ComputableInPolyTime
      (fun x =>
        let r := lweKeySwitchResidues (d x) (ct x).1.length (q x) (b_ks x) (ℓ_ks x) (ksk x)
          (sampleExtractResidues (d x) (q x)
            (blindRotateResidues (d x) (q x) (b_br x) (ℓ_br x) (bk x)
              (lweModSwitchResidues (q x) (2 * d x)
                ((ct x).1.map fun a => powMod (q x) 2 (p x - 1 - j x) * a % q x,
                 (powMod (q x) 2 (p x - 1 - j x) * (ct x).2 % q x + (q x - q x / 4)) % q x)).1
              (lweModSwitchResidues (q x) (2 * d x)
                ((ct x).1.map fun a => powMod (q x) 2 (p x - 1 - j x) * a % q x,
                 (powMod (q x) 2 (p x - 1 - j x) * (ct x).2 % q x + (q x - q x / 4)) % q x)).2
              (List.replicate (d x)
                (((q x + 1) / 2 * (powMod (q x) 2 (j x) * (q x >>> p x) % q x)) % q x))))
        (r.1, (r.2 + ((q x + 1) / 2 * (powMod (q x) 2 (j x) * (q x >>> p x) % q x)) % q x) %
          q x))
      enc encLWECtResidues :=
    ((ComputableInPolyTime.fst _ _).comp hraw).prod (by realize_ppt)
  have hsub := computableInPolyTime_lweSubResidues hq hct hctSub
  have hcond : ComputableInPolyTime (fun x => d x = 0 || q x = 0) enc encBool := by realize_ppt
  exact (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const (([], 0), ([], 0)))
    (hbit.prod hsub)).of_enc_eq fun x => congrArg (encProd encLWECtResidues encLWECtResidues) (by
      unfold extractBitStepResidues
      rfl)

private theorem extractBitStep_preserves_bound (d q p j b_br b_ks ℓ_br ℓ_ks n B : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ B)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (cur : List ℕ × ℕ)
    (hcur : cur.1.length ≤ n) :
    let step := extractBitStepResidues d q p j b_br b_ks ℓ_br ℓ_ks bk ksk cur
    (step.1.1.length ≤ n ∧ (encLWECtResidues step.1).length ≤ B) ∧
      (step.2.1.length ≤ n ∧ (encLWECtResidues step.2).length ≤ B) := by
  have hbd (c : List ℕ × ℕ) (hl : c.1.length ≤ n)
      (hm : ∀ v ∈ c.1, v < q) (hb : c.2 < q) : (encLWECtResidues c).length ≤ B := by
    have h1 := length_encList_le_mul encNat hl fun v hv => length_encNat_mono (hm v hv).le
    have h2 : (encNat c.2).length ≤ (encNat q).length := length_encNat_mono hb.le
    have h3 : (encLWECtResidues c).length ≤
        2 * (encList encNat c.1).length + 1 + (encNat c.2).length := by
      dsimp only [encLWECtResidues]
      enc_len
    omega
  by_cases hz : d = 0 ∨ q = 0
  · have h0 : (encNat 0).length ≤ (encNat q).length := length_encNat_mono (Nat.zero_le q)
    have h3 : (encLWECtResidues ([], 0)).length ≤ 1 + (encNat 0).length := by
      have h := show (encLWECtResidues ([], 0)).length ≤
          2 * (encList encNat []).length + 1 + (encNat 0).length by
        dsimp only [encLWECtResidues]
        enc_len
      simpa only [encList_nil, List.length_nil, mul_zero, zero_add] using h
    rw [extractBitStepResidues, ite_eq_left (by rcases hz with rfl | rfl <;> simp)]
    dsimp only
    exact ⟨⟨by simp, by omega⟩, ⟨by simp, by omega⟩⟩
  · push Not at hz
    have : NeZero d := ⟨hz.1⟩
    have hw := extractBitStep_wf (d := d) (n := cur.1.length) (Nat.pos_of_ne_zero hz.2)
      p j b_br b_ks ℓ_br ℓ_ks bk ksk cur rfl
    exact ⟨⟨hw.1.1.le.trans hcur, hbd _ (hw.1.1.le.trans hcur) hw.1.2.1 hw.1.2.2⟩,
      ⟨hw.2.1.le.trans hcur, hbd _ (hw.2.1.le.trans hcur) hw.2.2.1 hw.2.2.2⟩⟩

/-- `extractBitsResidues` is computable in uniform polynomial time with unary `d` and `p` and
binary `q`, `b_br`, `b_ks`, `ℓ_br`, `ℓ_ks`, keys, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_extractBitsResidues {α : Type} {enc : α ↪ List Bool}
    {d q p b_br b_ks ℓ_br ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encUnary)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => extractBitsResidues (d x) (q x) (p x) (b_br x) (b_ks x)
        (ℓ_br x) (ℓ_ks x) (bk x) (ksk x) (ct x))
      enc (encList encLWECtResidues) := by
  let szB (x : α) :=
    2 * ((ct x).1.length * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length
  let B (x : α) := max (encLWECtResidues (ct x)).length (szB x)
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encProd (encProd encNat encNat) (encProd encNat (encProd encBKResidues encLWEKSKResidues)))
  let encAcc := encProd (encList encLWECtResidues) encLWECtResidues
  have hpB : PolyBounded (fun x => (enc x).length) p := by
    simpa only [encUnary_apply, List.length_replicate] using hp.polyBounded_length
  have hqB := hq.polyBounded_length
  have hctB := hct.polyBounded_length
  have hlenB : PolyBounded (fun x => (enc x).length) (fun x => (ct x).1.length) := by
    have := (by realize_ppt : ComputableInPolyTime (fun x => (ct x).1.length) enc encUnary
      ).polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using this
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encP := encP) (encA := encNat) (encL := encList encNat) (encB := encAcc)
    (par := fun x => (((d x, q x), (p x, b_br x)),
      ((b_ks x, ℓ_br x), (ℓ_ks x, (bk x, ksk x)))))
    (list := fun x => List.range (p x)) (init := fun x => ([], ct x))
    (step := fun par st j =>
      let s := extractBitStepResidues par.1.1.1 par.1.1.2 par.1.2.1 j par.1.2.2
        par.2.1.1 par.2.1.2 par.2.2.1 par.2.2.2.1 par.2.2.2.2 st.2
      (s.1 :: st.1, s.2))
    (by realize_ppt) (ComputableInPolyTime.range_binary.comp hp) (by realize_ppt) (by realize_ppt)
    (fun x pre st => st.1.length = pre.length ∧ (∀ c ∈ st.1, (encLWECtResidues c).length ≤ B x) ∧
      st.2.1.length ≤ (ct x).1.length ∧ (encLWECtResidues st.2).length ≤ B x)
    (fun _ => ⟨rfl, by simp, le_rfl, le_max_left _ _⟩)
    (fun x _ st j _ hinv => by
      have hst := extractBitStep_preserves_bound (d x) (q x) (p x) j (b_br x) (b_ks x)
        (ℓ_br x) (ℓ_ks x) (ct x).1.length (B x) (le_max_right _ _) (bk x) (ksk x) st.2 hinv.2.2.1
      exact ⟨by simp [hinv.1], fun _ hc =>
        (List.mem_cons.mp hc).elim (fun h => h ▸ hst.1.2) (hinv.2.1 _), hst.2.1, hst.2.2⟩)
    (size := fun x => 2 * (p x * (2 * ((encLWECtResidues (ct x)).length + szB x) + 1)) + 1 +
      ((encLWECtResidues (ct x)).length + szB x))
    (by growth_poly)
    (fun x pre st hpre hinv => by
      have hB_le : B x ≤ (encLWECtResidues (ct x)).length + szB x :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hlist := length_encList_le_mul encLWECtResidues
        (hinv.1.le.trans (by simpa using hpre.length_le)) fun c hc => (hinv.2.1 c hc).trans hB_le
      have h2 := hinv.2.2.2.trans hB_le
      have henc : (encAcc st).length ≤
          2 * (encList encLWECtResidues st.1).length + 1 + (encLWECtResidues st.2).length := by
        dsimp only [encAcc]
        enc_len
      omega)).1
  have hrev := (ComputableInPolyTime.listReverse encLWECtResidues).comp
    ((ComputableInPolyTime.fst _ _).comp hfold)
  exact (ComputableInPolyTime.ite (by realize_ppt :
      ComputableInPolyTime (fun x => d x = 0 || q x = 0 || p x = 0) enc encBool)
    (ComputableInPolyTime.const []) hrev).of_enc_eq fun x =>
      congrArg (encList encLWECtResidues) rfl

/-- `wopPBSResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out` and
binary `q`, `p`, `b_br`, `b_pf`, `b_out`, `ℓ_br`, `ℓ_pf`, `b_ks`, `ℓ_ks`, keys, lookup table, and
ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_wopPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q p b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {table : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htable : ComputableInPolyTime table enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => wopPBSResidues (d x) (q x) (p x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x) (cbk x) (ksk x) (table x) (ct x))
      enc encLWECtResidues := by
  have hdn : ComputableInPolyTime d enc encNat := by realize_ppt
  have hℓ_nat : ComputableInPolyTime ℓ_out enc encNat := by realize_ppt
  have hctlen : ComputableInPolyTime (fun x => (ct x).1.length) enc encUnary := by realize_ppt
  have htlen : ComputableInPolyTime (fun x => (table x).length) enc encUnary := by realize_ppt
  have hp' : ComputableInPolyTime (fun x => min (p x) (table x).length) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' htlen hp).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_comm _ _)
  have hsels := computableInPolyTime_extractBitsResidues hd hq hp' hb_br hb_ks hℓ_br hℓ_ks
    ((ComputableInPolyTime.fst _ _).comp hcbk) hksk hct
  have hfst := ComputableInPolyTime.fst enc encLWECtResidues
  have hsnd := ComputableInPolyTime.snd enc encLWECtResidues
  have hrgsw : ComputableInPolyTime
      (fun x => (extractBitsResidues (d x) (q x) (min (p x) (table x).length)
          (b_br x) (b_ks x) (ℓ_br x) (ℓ_ks x) (cbk x).1 (ksk x) (ct x)).map fun s =>
        circuitBootstrapResidues (d x) (q x) (b_br x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_pf x) (ℓ_out x) (cbk x) s)
      enc (encList encRGSWResidues) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_circuitBootstrapResidues (hd.comp hfst) (hq.comp hfst)
        (hb_br.comp hfst) (hb_pf.comp hfst) (hb_out.comp hfst) (hℓ_br.comp hfst)
        (hℓ_pf.comp hfst) (hℓ_out.comp hfst) (hcbk.comp hfst) hsnd)
      ComputableInPolyTime.id' hsels
  have hleaves : ComputableInPolyTime
      (fun x => (table x).map fun v =>
        (List.replicate (d x) 0, v % q x :: List.replicate (d x - 1) 0))
      enc (encList encCtResidues) := by realize_ppt
  have hacc := computableInPolyTime_cmuxTreeResidues hd hq hb_out hℓ_nat hrgsw hleaves
  have hse := computableInPolyTime_sampleExtractResidues hd hq hacc
  have hmain := computableInPolyTime_lweKeySwitchResidues hdn hctlen hq hb_ks hℓ_ks hksk hse
  have hskip : ComputableInPolyTime
      (fun x => (List.replicate (ct x).1.length 0, (table x).getD 0 0 % q x))
      enc encLWECtResidues := by realize_ppt
  have hc0 : ComputableInPolyTime (fun x => decide (d x = 0)) enc encBool := by realize_ppt
  have hc1 : ComputableInPolyTime
      (fun x => min (p x) (table x).length = 0 || ℓ_out x = 0 || b_out x = 0)
      enc encBool := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool := by realize_ppt
  exact (ComputableInPolyTime.ite hc0 (ComputableInPolyTime.const ([], 0))
    (ComputableInPolyTime.ite hc1 hskip
      (ComputableInPolyTime.ite hc2 (ComputableInPolyTime.const ([], 0)) hmain))).of_enc_eq
    fun x => congrArg encLWECtResidues (by
      unfold wopPBSResidues
      simp only [decide_eq_true_eq])

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: non-degenerate `wopPBS` (`p = 2, d = 2, n = 1, Odd q = 17, b = 2, ℓ = 3`), 4-entry
-- non-negacyclic table `![3, 11, 5, 14]`, nonzero `cbk`, `ksk`, and `ct`, pinning their
-- residue encodings for `W1b`.
private example :
    let q := 17
    let bkR := [([([1, 2], [14, 2]), ([2, 2], [12, 15]), ([3, 2], [1, 10])],
      [([1, 2], [16, 4]), ([1, 3], [0, 5]), ([1, 4], [10, 6])])]
    let cbkR := (bkR,
      ([[([1, 2], [0, 15]), ([2, 2], [14, 9]), ([3, 2], [2, 2])],
        [([1, 2], [16, 13]), ([2, 2], [10, 1]), ([3, 2], [3, 4])]],
       [([1, 2], [0, 15]), ([1, 3], [14, 9]), ([1, 4], [2, 2])]),
      ([[([1, 2], [2, 0]), ([2, 2], [5, 0]), ([3, 2], [0, 0])],
        [([1, 2], [3, 0]), ([2, 2], [9, 0]), ([3, 2], [16, 0])]],
       [([1, 2], [2, 0]), ([1, 3], [5, 0]), ([1, 4], [0, 0])]))
    let kskR := [[([1], 2), ([2], 5), ([3], 0)], [([2], 3), ([3], 9), ([4], 16)]]
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let mkPFKS (out : Negacyclic (ZMod q) 2) : PrivFuncKSKey 2 2 q 3 :=
      { maskKeys := fun i => ⟨fun j =>
          ⟨Negacyclic.ofCoeffs ![j.val + 1, 2],
           (2 ^ (j.val * 2) : ZMod q) • ((castPoly (q := q) S).coeffs i • out) + castPoly e⟩⟩
        bodyKey := ⟨fun j =>
          ⟨Negacyclic.ofCoeffs ![1, j.val + 2],
           (2 ^ (j.val * 2) : ZMod q) • out + castPoly e⟩⟩ }
    let cbk : CircuitBootKey 1 2 q 3 3 :=
      { bk := fun i => rgswEncrypt 2 (castPoly S) (if s_in i then 1 else 0)
          (fun j => Negacyclic.ofCoeffs ![j.val + 1, 2])
          (fun j => Negacyclic.ofCoeffs ![1, j.val + 2])
          (fun _ => e) (fun _ => e)
        pfksMask := mkPFKS (-castPoly S)
        pfksBody := mkPFKS 1 }
    let ksk : LWEKeySwitchKey 2 1 q 3 :=
      ⟨fun j r => ⟨![(r.val + j.val + 1 : ZMod q)],
        (2 ^ (r.val * 2) : ZMod q) * (castPoly (q := q) S).coeffs j + 1⟩⟩
    let table : Fin (2 ^ 2) → ZMod q := ![3, 11, 5, 14]
    let ct : LWECiphertext 1 q := ⟨![3], 9⟩
    table 0 ≠ -table 2 ∧
      circuitBootKeyResidues cbk = cbkR ∧ lweKSKResidues ksk = kskR ∧
      (List.ofFn fun i => (table i).val) = [3, 11, 5, 14] ∧ lweCtResidues ct = ([3], 9) ∧
      wopPBSResidues 2 q 2 2 2 2 3 3 3 2 3 (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (List.ofFn fun i => (table i).val) (lweCtResidues ct) =
        lweCtResidues (wopPBS 2 2 2 2 3 2 cbk ksk table ct) := by
  intro q bkR cbkR kskR s_in S e mkPFKS cbk ksk table ct
  have hmul (a b : Fin 2 → ZMod q) :
      negacyclicMul a b = ![a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0] :=
    funext fun i => by
      fin_cases i <;> (
        simp [negacyclicMul, -rotMatrix_mulVec, rotMatrix, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
        ring)
  have hmapS : (castPoly (q := q) S).coeffs = ![1, 2] :=
    funext fun i => by fin_cases i <;> simp [castPoly, S, coeffs_mapPoly]
  have hmapE : (castPoly (q := q) e).coeffs = ![1, 0] :=
    funext fun i => by fin_cases i <;> simp [castPoly, e, coeffs_mapPoly]
  have hone : (1 : Negacyclic (ZMod q) 2).coeffs = ![1, 0] :=
    funext fun i => by fin_cases i <;> simp [Negacyclic.coeffs_one]
  have hbk : bkResidues cbk.bk = bkR := by
    simp only [bkResidues, rgswResidues, ctResidues, polyResidues, Matrix.cons_val_fin_one,
      ↓reduceIte, rgswEncrypt_maskPart, neg_mul, one_mul, smul_neg, Negacyclic.coeffs_ofCoeffs,
      List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      Negacyclic.coeffs_add, Negacyclic.coeffs_mul, hmapS, Nat.succ_eq_add_one, Nat.reduceAdd,
      hmul, mul_one, Matrix.cons_val_one, Negacyclic.coeffs_neg, Negacyclic.coeffs_smul,
      Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
      Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty, hmapE,
      Pi.add_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add,
      zero_mul, pow_zero, neg_add_cancel_right, add_neg_cancel_right, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, Fin.val_eq_zero, Nat.reduceMul, rgswEncrypt_bodyPart, hone, mul_zero,
      List.cons.injEq, Prod.mk.injEq, and_true, ZMod.val_eq_zero, q, s_in, bkR, cbk]
    repeat' (first | refine ⟨?_, ?_⟩ | decide)
  have hpm : privFuncKSKResidues cbk.pfksMask = cbkR.2.1 := by
    simp only [privFuncKSKResidues, kskResidues, ctResidues, polyResidues, List.ofFn_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      List.ofFn_zero, coeffs_mapPoly, eq_intCast, smul_neg, Negacyclic.coeffs_add,
      Negacyclic.coeffs_neg, Negacyclic.coeffs_smul, hmapS, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.smul_cons, smul_eq_mul, mul_one, Matrix.smul_empty, Matrix.neg_cons,
      Matrix.neg_empty, hmapE, Pi.add_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.cast_zero, zero_add, zero_mul, pow_zero, one_mul, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, Fin.val_eq_zero, Nat.reduceMul, Int.cast_one, neg_add_cancel, ZMod.val_zero,
      Int.cast_ofNat, Prod.mk.injEq, List.cons.injEq, and_true, true_and, q, S, mkPFKS, cbkR, cbk]
    repeat' (first | refine ⟨?_, ?_⟩ | decide)
  have hpb : privFuncKSKResidues cbk.pfksBody = cbkR.2.2 := by
    simp only [privFuncKSKResidues, kskResidues, ctResidues, polyResidues, List.ofFn_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      List.ofFn_zero, coeffs_mapPoly, eq_intCast, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      hone, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero,
      Matrix.smul_empty, hmapE, Pi.add_apply, add_zero, ZMod.val_zero, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.cast_zero, zero_add, zero_mul, pow_zero, one_mul, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, Fin.val_eq_zero, Nat.reduceMul, Int.cast_one, Int.cast_ofNat,
      Prod.mk.injEq, List.cons.injEq, and_true, ZMod.val_eq_zero, q, S, mkPFKS, cbkR, cbk]
    repeat' (first | refine ⟨?_, ?_⟩ | decide)
  exact ⟨by decide, Prod.ext hbk (Prod.ext hpm hpb), by decide, by decide, by decide,
    wopPBSResidues_eq 2 2 2 2 3 2 (fun _ _ _ => by decide)
      (fun _ _ _ _ _ => ⟨8, by decide⟩) cbk ksk table ct⟩

-- W1b: pin exact concrete `extractBitsResidues` and `wopPBSResidues` outputs for the `W1`
-- residue encodings via `decide`.
private example :
    let q := 17
    let bkR := [([([1, 2], [14, 2]), ([2, 2], [12, 15]), ([3, 2], [1, 10])],
      [([1, 2], [16, 4]), ([1, 3], [0, 5]), ([1, 4], [10, 6])])]
    let cbkR := (bkR,
      ([[([1, 2], [0, 15]), ([2, 2], [14, 9]), ([3, 2], [2, 2])],
        [([1, 2], [16, 13]), ([2, 2], [10, 1]), ([3, 2], [3, 4])]],
       [([1, 2], [0, 15]), ([1, 3], [14, 9]), ([1, 4], [2, 2])]),
      ([[([1, 2], [2, 0]), ([2, 2], [5, 0]), ([3, 2], [0, 0])],
        [([1, 2], [3, 0]), ([2, 2], [9, 0]), ([3, 2], [16, 0])]],
       [([1, 2], [2, 0]), ([1, 3], [5, 0]), ([1, 4], [0, 0])]))
    let kskR := [[([1], 2), ([2], 5), ([3], 0)], [([2], 3), ([3], 9), ([4], 16)]]
    let ctR := ([3], 9)
    let tbl := [3, 11, 5, 14]
    extractBitsResidues 2 q 2 2 2 3 3 bkR kskR ctR = [([16], 5), ([0], 13)] ∧
      wopPBSResidues 2 q 2 2 2 2 3 3 3 2 3 cbkR kskR tbl ctR = ([3], 16) := by
  intro q bkR cbkR kskR ctR tbl
  have hcb0 : circuitBootstrapResidues 2 q 2 2 2 3 3 3 cbkR ([16], 5) =
      ([([1, 2], [0, 15]), ([1, 3], [14, 9]), ([1, 4], [2, 2])],
       [([1, 2], [2, 0]), ([1, 3], [5, 0]), ([1, 4], [0, 0])]) := by decide
  have hcb1 : circuitBootstrapResidues 2 q 2 2 2 3 3 3 cbkR ([0], 13) =
      ([([0, 0], [0, 0]), ([0, 0], [0, 0]), ([0, 0], [0, 0])],
       [([0, 0], [0, 0]), ([0, 0], [0, 0]), ([0, 0], [0, 0])]) := by decide
  have hbits : extractBitsResidues 2 q 2 2 2 3 3 bkR kskR ctR = [([16], 5), ([0], 13)] := by
    decide
  have hwop : wopPBSResidues 2 q 2 2 2 2 3 3 3 2 3 cbkR kskR tbl ctR = ([3], 16) := by
    rw [wopPBSResidues]
    dsimp only [cbkR, kskR, tbl, ctR, q]
    rw [show min 2 [3, 11, 5, 14].length = 2 by decide]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Bool.or_self]
    rw [hbits, List.map_cons, List.map_cons, List.map_nil, hcb0, hcb1]
    decide
  exact ⟨hbits, hwop⟩

-- W2: degenerate and zero-collapse boundaries plus `≠` separation counterexamples backing every
-- kept `0 < q` and `Odd q` hypothesis.
private example :
    let zBK (n d q ℓ : ℕ) : Fin n → RGSWCiphertext d q ℓ :=
      fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zKSK (d n q ℓ : ℕ) : LWEKeySwitchKey d n q ℓ := ⟨fun _ _ => ⟨0, 0⟩⟩
    let zCBK (n d q ℓ_br ℓ_pf : ℕ) : CircuitBootKey n d q ℓ_br ℓ_pf :=
      ⟨zBK n d q ℓ_br, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    extractBitsResidues 1 0 0 1 1 0 0 [] [[]] ([], 0) =
      List.ofFn (fun lvl : Fin 0 => lweCtResidues
        (extractBits 0 1 1 (zBK 0 1 0 0) (zKSK 1 0 0 0) ⟨Fin.elim0, 0⟩ lvl)) ∧
    extractBitsResidues 1 2 2 1 1 0 0 [] [[]] ([], 0) =
      List.ofFn (fun lvl : Fin 2 => lweCtResidues
        (extractBits 2 1 1 (zBK 0 1 2 0) (zKSK 1 0 2 0) ⟨Fin.elim0, 0⟩ lvl)) ∧
    extractBitsResidues 1 6 1 1 1 0 0 [] [[]] ([], 1) =
      List.ofFn (fun lvl : Fin 1 => lweCtResidues
        (extractBits 1 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 1⟩ lvl)) ∧
    wopPBSResidues 1 2 0 1 1 1 0 0 1 1 0 (circuitBootKeyResidues (zCBK 0 1 2 0 0))
        (lweKSKResidues (zKSK 1 0 2 0)) [1] ([], 0) =
      lweCtResidues (wopPBS 0 1 1 1 1 1 (zCBK 0 1 2 0 0) (zKSK 1 0 2 0)
        (fun _ => (1 : ZMod 2)) ⟨Fin.elim0, 0⟩) ∧
    wopPBSResidues 1 2 1 1 0 1 0 0 1 1 0 (circuitBootKeyResidues (zCBK 0 1 2 0 0))
        (lweKSKResidues (zKSK 1 0 2 0)) [0, 1] ([], 0) =
      lweCtResidues (wopPBS 1 1 0 1 1 1 (zCBK 0 1 2 0 0) (zKSK 1 0 2 0)
        ![0, 1] ⟨Fin.elim0, 0⟩) ∧
    wopPBSResidues 1 0 0 1 1 1 0 0 1 1 0 (circuitBootKeyResidues (zCBK 0 1 0 0 0))
        (lweKSKResidues (zKSK 1 0 0 0)) [5] ([], 0) =
      lweCtResidues (wopPBS 0 1 1 1 1 1 (zCBK 0 1 0 0 0) (zKSK 1 0 0 0)
        (fun _ => (5 : ZMod 0)) ⟨Fin.elim0, 0⟩) ∧
    wopPBSResidues 1 1 2 0 0 1 0 0 0 0 0 (circuitBootKeyResidues (zCBK 0 1 1 0 0))
        (lweKSKResidues (zKSK 1 0 1 0)) [] ([], 0) = ([], 0) ∧
    extractBitStepResidues 1 2 2 0 1 1 0 0 [] [[]] ([], 0) =
      (let st := extractBitStep 2 0 1 1 (zBK 0 1 2 0) (zKSK 1 0 2 0) ⟨Fin.elim0, 0⟩
       (lweCtResidues st.1, lweCtResidues st.2)) := by
  intro zBK zKSK zCBK
  have ha1 := extractBitsResidues_eq 0 1 1 (fun h => absurd rfl h) (fun h => by omega)
    (zBK 0 1 0 0) (zKSK 1 0 0 0) ⟨Fin.elim0, 0⟩
  have ha2 := extractBitsResidues_eq 2 1 1 (fun _ => by decide) (fun _ h => by omega)
    (zBK 0 1 2 0) (zKSK 1 0 2 0) ⟨Fin.elim0, 0⟩
  have ha2_even := extractBitsResidues_eq 1 1 1 (fun _ => by decide) (fun h => by omega)
    (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 1⟩
  have ha3 := wopPBSResidues_eq 0 1 1 1 1 1 (fun h => absurd rfl h) (fun h => absurd rfl h)
    (zCBK 0 1 2 0 0) (zKSK 1 0 2 0) (fun _ => (1 : ZMod 2)) ⟨Fin.elim0, 0⟩
  have ha4 := wopPBSResidues_eq 1 1 0 1 1 1 (fun _ _ _ => by decide)
    (fun _ _ _ h => absurd rfl h) (zCBK 0 1 2 0 0) (zKSK 1 0 2 0) ![0, 1] ⟨Fin.elim0, 0⟩
  have ha5 := wopPBSResidues_eq 0 1 1 1 1 1 (fun h => absurd rfl h) (fun h => absurd rfl h)
    (zCBK 0 1 0 0 0) (zKSK 1 0 0 0) (fun _ => (5 : ZMod 0)) ⟨Fin.elim0, 0⟩
  have ha6 := extractBitStepResidues_eq 2 0 1 1 (fun h => by simp at h)
    (zBK 0 1 2 0) (zKSK 1 0 2 0) ⟨Fin.elim0, 0⟩
  exact ⟨by simpa [zBK, zKSK, bkResidues, lweKSKResidues, lweCtResidues, polyResidues] using ha1,
    by simpa [zBK, zKSK, bkResidues, lweKSKResidues, lweCtResidues, polyResidues] using ha2,
    by simpa [zBK, zKSK, bkResidues, lweKSKResidues, lweCtResidues, polyResidues,
        show (1 : ZMod 6).val = 1 by decide] using ha2_even,
    by simpa [lweCtResidues, polyResidues, List.ofFn_succ, List.ofFn_zero,
        show (1 : ZMod 2).val = 1 by decide] using ha3,
    by simpa [lweCtResidues, polyResidues, List.ofFn_succ, List.ofFn_zero,
        show (1 : ZMod 2).val = 1 by decide] using ha4,
    by simpa [lweCtResidues, polyResidues, List.ofFn_succ, List.ofFn_zero,
        show (5 : ZMod 0).val = 5 by rfl] using ha5,
    by decide,
    by simpa [zBK, zKSK, bkResidues, lweKSKResidues, lweCtResidues, polyResidues] using ha6⟩

private theorem zmod6_ms_facts :
    (2 : ZMod 6) * (2 : ZMod 6)⁻¹ = 2 ∧
    (∀ x : ℤ, ZMod.modulusSwitch 2 (x : ZMod 6) = (((4 * x + 6) / 12 : ℤ) : ZMod 2)) ∧
    (∀ a : Negacyclic (ZMod 6) 1, Negacyclic.negacyclicMonomial 2 * a = a) := by
  refine ⟨by simpa [show Nat.gcd (2 : ZMod 6).val 6 = 2 by decide] using
      ZMod.mul_inv_eq_gcd (2 : ZMod 6), fun x => ?_, fun a => ?_⟩
  · rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    norm_num
  · rw [show (Negacyclic.negacyclicMonomial 2 : Negacyclic (ZMod 6) 1) = 1 from
      Negacyclic.ext (funext fun i => by
        fin_cases i
        simp [Negacyclic.coeffs_negacyclicMonomial]), one_mul]

-- W2b: Separation counterexamples backing `extractBitStepResidues_eq` and `extractBitsResidues_eq`.
private example :
    let zBK (n d q ℓ : ℕ) : Fin n → RGSWCiphertext d q ℓ :=
      fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zKSK (d n q ℓ : ℕ) : LWEKeySwitchKey d n q ℓ := ⟨fun _ _ => ⟨0, 0⟩⟩
    extractBitStepResidues 1 0 1 0 1 1 0 0 [] [] ([1], 0) ≠
      (let st := extractBitStep 1 0 1 1 (zBK 1 1 0 0) (zKSK 1 1 0 0) ⟨![1], 0⟩
       (lweCtResidues st.1, lweCtResidues st.2)) ∧
    extractBitStepResidues 1 6 2 0 1 1 0 0 [] [[]] ([], 0) ≠
      (let st := extractBitStep 2 0 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩
       (lweCtResidues st.1, lweCtResidues st.2)) ∧
    extractBitsResidues 1 0 1 1 1 0 0 [] [] ([1], 0) ≠
      List.ofFn (fun lvl : Fin 1 => lweCtResidues
        (extractBits 1 1 1 (zBK 1 1 0 0) (zKSK 1 1 0 0) ⟨![1], 0⟩ lvl)) ∧
    extractBitsResidues 1 6 2 1 1 0 0 [] [[]] ([], 0) ≠
      List.ofFn (fun lvl : Fin 2 => lweCtResidues
        (extractBits 2 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩ lvl)) := by
  intro zBK zKSK
  obtain ⟨h2inv, hms, hmul1⟩ := zmod6_ms_facts
  have hms_n1 : ZMod.modulusSwitch 2 ((2 ^ (2 - 1 - 0) : ZMod 6) • (0 : ZMod 6) -
      ((6 / 4 : ℕ) : ZMod 6)) = 0 := by
    rw [show (2 ^ (2 - 1 - 0) : ZMod 6) • (0 : ZMod 6) - ((6 / 4 : ℕ) : ZMod 6) =
      ((-1 : ℤ) : ZMod 6) by decide]
    simpa using hms (-1)
  have hms_3 : ZMod.modulusSwitch 2 ((2 ^ (2 - 1 - 1) : ZMod 6) • (4 : ZMod 6) -
      ((6 / 4 : ℕ) : ZMod 6)) = 1 := by
    rw [show (2 ^ (2 - 1 - 1) : ZMod 6) • (4 : ZMod 6) - ((6 / 4 : ℕ) : ZMod 6) =
      ((3 : ℤ) : ZMod 6) by decide]
    simpa using hms 3
  have h0 : (extractBitStep 2 0 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩).2.body = 4 := by
    rw [extractBitStep]
    simp only [lweKeySwitch_body, sampleExtract_body, blindRotate_eq, Fin.foldl_zero,
      Fin.sum_univ_zero, lweModSwitch_body, hms_n1, ZMod.val_zero, tsub_zero, hmul1,
      coeffs_testPoly, constSignLUT, Fin.isValue, Fin.val_zero, Nat.cast_zero,
      show (0 : ℕ) < 1 by decide, ↓reduceIte, Finset.sum_const_zero, sub_zero,
      show (6 / 2 ^ 2 : ℕ) = 1 by decide, pow_zero, mul_one, Nat.cast_one]
    rw [show (0 : ZMod 6) - ((2 : ZMod 6)⁻¹ + (2 : ZMod 6)⁻¹) =
      -((2 : ZMod 6) * (2 : ZMod 6)⁻¹) by ring, h2inv]
    decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x => x.2.1.headD 0) h
    simp [extractBitStepResidues, extractBitStep, lweCtResidues, polyResidues,
      lweKeySwitch_mask] at this
  · have := congrArg (fun x => x.2.2) h
    rw [show (lweCtResidues (extractBitStep 2 0 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0)
        ⟨Fin.elim0, 0⟩).2).2 = 4 from by
      change (extractBitStep 2 0 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩).2.body.val = 4
      rw [h0]
      decide] at this
    exact absurd this (by decide)
  · have := congrArg List.length h
    simp [extractBitsResidues] at this
  · have hspec : (extractBits 2 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩
        ⟨1, by decide⟩).body = 5 := by
      change (extractBitStep 2 1 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0)
        (extractBitStep 2 0 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩).2).1.body = 5
      rw [extractBitStep]
      simp only [lweKeySwitch_body, sampleExtract_body, blindRotate_eq, Fin.foldl_zero,
        Fin.sum_univ_zero, lweModSwitch_body, h0, hms_3]
      decide
    have := congrArg (fun l => (l.getD 1 ([], 0)).2) h
    rw [show ((List.ofFn fun lvl : Fin 2 => lweCtResidues
        (extractBits 2 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩ lvl)).getD 1
        ([], 0)).2 = 5 from by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by decide)]
      change (extractBits 2 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 0⟩
        ⟨1, by decide⟩).body.val = 5
      rw [hspec]
      decide] at this
    exact absurd this (by decide)

-- W2c: Separation counterexamples backing `wopPBSResidues_eq`.
private example :
    let zBK (n d q ℓ : ℕ) : Fin n → RGSWCiphertext d q ℓ :=
      fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zKSK (d n q ℓ : ℕ) : LWEKeySwitchKey d n q ℓ := ⟨fun _ _ => ⟨0, 0⟩⟩
    let zCBK (n d q ℓ_br ℓ_pf : ℕ) : CircuitBootKey n d q ℓ_br ℓ_pf :=
      ⟨zBK n d q ℓ_br, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let cbk6 : CircuitBootKey 0 1 6 0 1 :=
      ⟨zBK 0 1 6 0,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 1⟩⟩⟩⟩
    wopPBSResidues 1 0 1 1 1 1 0 0 1 1 0 (circuitBootKeyResidues (zCBK 1 1 0 0 0))
        (lweKSKResidues (zKSK 1 1 0 0)) [0, 5] ([1], 0) ≠
      lweCtResidues (wopPBS 1 1 1 1 1 1 (zCBK 1 1 0 0 0) (zKSK 1 1 0 0)
        ![0, 5] ⟨![1], 0⟩) ∧
    wopPBSResidues 1 6 1 1 2 1 0 1 1 1 0 (circuitBootKeyResidues cbk6)
        (lweKSKResidues (zKSK 1 0 6 0)) [0, 1] ([], 1) ≠
      lweCtResidues (wopPBS 1 1 2 1 1 1 cbk6 (zKSK 1 0 6 0) ![0, 1] ⟨Fin.elim0, 1⟩) := by
  intro zBK zKSK zCBK cbk6
  obtain ⟨h2inv, hms, hmul1⟩ := zmod6_ms_facts
  have hms_0 : ZMod.modulusSwitch 2 ((2 ^ (1 - 1 - 0) : ZMod 6) • (1 : ZMod 6) -
      ((6 / 4 : ℕ) : ZMod 6)) = 0 := by
    rw [show (2 ^ (1 - 1 - 0) : ZMod 6) • (1 : ZMod 6) - ((6 / 4 : ℕ) : ZMod 6) =
      ((0 : ℤ) : ZMod 6) by decide]
    simpa using hms 0
  have hms_1 : ZMod.modulusSwitch 2 (1 : ZMod 6) = 0 := by simpa using hms 1
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun x => x.1.length) h
    simp [wopPBSResidues, lweCtResidues, polyResidues] at this
  · intro h
    have hbit : (extractBits 1 1 1 cbk6.bk (zKSK 1 0 6 0) ⟨Fin.elim0, 1⟩ 0).body = 1 := by
      change (extractBitStep 1 0 1 1 (zBK 0 1 6 0) (zKSK 1 0 6 0) ⟨Fin.elim0, 1⟩).1.body = 1
      rw [extractBitStep]
      simp only [lweKeySwitch_body, sampleExtract_body, blindRotate_eq, Fin.foldl_zero,
        Fin.sum_univ_zero, lweModSwitch_body, hms_0, ZMod.val_zero, tsub_zero, hmul1]
      decide
    have hsel : (circuitBootstrap 1 2 1 1 cbk6
        (extractBits 1 1 1 cbk6.bk (zKSK 1 0 6 0) ⟨Fin.elim0, 1⟩ 0)).bodyPart 0 =
        ⟨0, (2 : ZMod 6) • 1⟩ := by
      ext i
      · simp [circuitBootstrap, privFuncKeySwitch, cbk6]
      · fin_cases i
        have harg : ((2 : ZMod 6)⁻¹ + (2 : ZMod 6)⁻¹ : ZMod 6) = 2 := by
          rw [← two_mul, h2inv]
        simp only [circuitBootstrap, privFuncKeySwitch, sampleExtract_body, sampleExtract_mask,
          blindRotate_eq, Fin.foldl_zero, Fin.sum_univ_one,
          lweModSwitch_body, hbit, cbk6, zKSK]
        rw [hms_1]
        simp only [ZMod.val_zero, tsub_zero, hmul1, coeffs_testPoly, constSignLUT, Fin.isValue,
          Fin.val_zero, Nat.cast_zero,
          pow_zero, mul_one, show (0 : ℕ) < 1 by decide, ↓reduceIte, harg]
        decide
    have hspec : (wopPBS 1 1 2 1 1 1 cbk6 (zKSK 1 0 6 0) ![0, 1] ⟨Fin.elim0, 1⟩).body = 2 := by
      rw [wopPBS]
      simp only [cmuxTree, rgswCMux_eq, rgswExternalProduct_eq, lweKeySwitch_body,
        sampleExtract_body, Fin.sum_univ_one, Fin.sum_univ_zero, hsel, zKSK]
      decide
    have := congrArg Prod.snd h
    have hr : (lweCtResidues (wopPBS 1 1 2 1 1 1 cbk6 (zKSK 1 0 6 0) ![0, 1]
        ⟨Fin.elim0, 1⟩)).2 = 2 := by
      dsimp only [lweCtResidues]
      rw [hspec]
      decide
    rw [hr] at this
    exact absurd this (by decide)

end Cslib.Crypto.RLWE.TFHE
