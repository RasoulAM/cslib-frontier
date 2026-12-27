/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.BitGateProduct
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrary Batched Slot Permutations via Beneš Switching Networks

Realizes arbitrary column permutations `π : Equiv.Perm (Fin (2 ^ (m - 1)))` identically across
both rows of the `2 × (2 ^ m / 2)` CRT slot encoding (`batchEquiv` in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`) using Beneš-style single-bit
switching layers (background: [Benes1964, Waksman1968, GentryHaleviSmart2012, HaleviShoup2014]):

1. **Binary word–index bridge and Beneš layers** (`BenesLayer`, `stayMask`, `fwdMask`, `bwdMask`,
   `benesLayerEval`, `benesPermEval`): decomposes each single-bit switch on `Fin (2 ^ k)` into
   three mutually exclusive cyclic-diagonal masks `{0, +2 ^ bit, -2 ^ bit}`, reuses
   `Cslib.BitString.zmodEquivFin` to connect `Fin (2 ^ k)` with `Fin k → ZMod 2`, and lifts
   `Cslib.isGateProduct_vShape_finRange` and `Cslib.length_vShape` from
   `CslibFrontier/Foundations/Combinatorics/BitGateProduct.lean` to prove
   `exists_benesLayers_perm` with `2 * k - 1` layers (`0` when `k = 0`).
2. **Computable homomorphic Beneš evaluator** (`BenesEncodedLayer`, `homBenesLayer`,
   `homBenesPerm`, `benesKsBound`): chains `materializeCiphertext`-bounded layers over caller-
   supplied integer mask triples (materializing both intermediate rotations and cast mask
   polynomials) using `rotFwd` (`+2 ^ s`) and `rotBwd` (`2 ^ (m - 1) - 2 ^ s`) via `RLWE.rotStep`
   (exponent reduction by `Nat.powMod`), with two key switches per layer and zero
   ciphertext–ciphertext multiplications.
3. **Unified phase/noise bounds and BGV/BFV decryption correctness**: exact `η`-scaled phase and
   worst-case `ℓ_∞` noise bounds (`homBenesLayer_phase_and_noise_le`,
   `homBenesPerm_phase_and_noise_le`), slotwise BGV and BFV decryption theorems
   (`bgv_batchEquiv_decrypt_homBenesPerm`, `bfv_batchEquiv_decrypt_homBenesPerm`), and
   ciphertext-oblivious existential headlines (`exists_homBenesPerm_bgv_decrypt`,
   `exists_homBenesPerm_bfv_decrypt`) for arbitrary `π : Equiv.Perm (Fin (2 ^ (m - 1)))`.

## Scope

All results are deterministic algebraic and worst-case `ℓ_∞` noise bounds over the
`2 × (2 ^ m / 2)` CRT slot layout (`1 ≤ m`, prime `t`, primitive `2 * 2 ^ m`-th root
`ζ : ZMod t`). Each layer applies the same column permutation to both rows (`Fin 2`); independent
per-row permutations, Waksman's fixed-switch savings, and security reductions are out of scope.
`homBenesLayer` and `homBenesPerm` are computable evaluators taking caller-supplied integer mask
triples `BenesEncodedLayer m`, materializing intermediate `RLWE.rotStep` outputs and cast masks
before `mulConst`, and executing `2 * layers.length` calls to `RLWE.rotStep` (no asymptotic
runtime claim is proved). For `r = m - 2`, `2 ^ (m - 1) - 2 ^ r = 2 ^ r`, so `rotBwd (m - 2)`
applies the same automorphism as `rotFwd (m - 2)`. For `k = m - 1`, the network uses `2 * k - 1`
layers and `2 * (2 * k - 1)` key switches at multiplicative depth `2 * k - 1` with `(3 * d * B_d)`
per-layer noise growth, compared to `bsgsDiag` (`(n₁ - 1) + (n₂ - 1)` key switches at depth `1`
with `n₁ + n₂` keys, e.g. `6` vs `14` at `k = 4`; Beneš uses fewer key switches only for `k ≥ 9`).
The existential theorems `exists_benesLayers_perm` and `exists_homBenesPerm_{bgv,bfv}_decrypt`
choose the layer configuration purely from `(m, t, ζ, π)` (independent of `q`, secret key,
rotation keys, ciphertext, and plaintext), obtaining it non-constructively from the
Hall-matching decomposition in `CslibFrontier/Foundations/Combinatorics/BitGateProduct.lean`; no
computable routing algorithm is formalized. In `homBenesPerm_phase_and_noise_le`, `hq_pos` and
`hq` are guarded on `enc ≠ [] →`, `hrotFwd` and `hrotBwd` range over `E ∈ enc`, `hmask_step`
ranges over `E ∈ enc`, and `hmask_stay` ranges over `E ∈ enc.tail`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.BenesLayer`: target bit and per-index switch flag on
  `Fin (2 ^ k)`.
* `Cslib.Crypto.RLWE.SlotBatching.stayMask`, `Cslib.Crypto.RLWE.SlotBatching.fwdMask`,
  `Cslib.Crypto.RLWE.SlotBatching.bwdMask`: mutually exclusive binary masks for cyclic shifts
  `{0, +2 ^ bit, -2 ^ bit}`.
* `Cslib.Crypto.RLWE.SlotBatching.benesLayerTarget`,
  `Cslib.Crypto.RLWE.SlotBatching.benesLayerEval`,
  `Cslib.Crypto.RLWE.SlotBatching.benesPermEval`: plaintext single-layer and multi-layer slot
  pullbacks.
* `Cslib.Crypto.RLWE.SlotBatching.BenesEncodedLayer`: target bit and integer mask polynomial
  triple `(stayPt, fwdPt, bwdPt)` consumed by the homomorphic evaluator.
* `Cslib.Crypto.RLWE.SlotBatching.IsBenesMaskTriple`: exposed CRT slot-encoding predicate matching
  an encoded layer's integer masks to a `BenesLayer (m - 1)` across both rows.
* `Cslib.Crypto.RLWE.SlotBatching.homBenesLayer`,
  `Cslib.Crypto.RLWE.SlotBatching.homBenesPerm`: computable materialized homomorphic layer and
  folded network evaluators using `rotFwd` and `rotBwd`.
* `Cslib.Crypto.RLWE.SlotBatching.benesKsBound`: recursive worst-case `ℓ_∞` key-switching noise
  multiplier after `layers` switching layers.
* `Cslib.Crypto.RLWE.SlotBatching.benesLayerPoly`,
  `Cslib.Crypto.RLWE.SlotBatching.benesPermPoly`: exact plaintext polynomial action of one or
  more encoded layers.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.exists_benesLayers_perm`: every permutation of `Fin (2 ^ k)`
  factors into `2 * k - 1` Beneš layers (`0` when `k = 0`).
* `Cslib.Crypto.RLWE.SlotBatching.homBenesLayer_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.homBenesPerm_phase_and_noise_le`: unified `η`-scaled phase and
  `ℓ_∞` key-switching noise bounds.
* `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_homBenesPerm`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_homBenesPerm`: slotwise BGV and BFV
  decryption correctness for any encoded Beneš layer list.
* `Cslib.Crypto.RLWE.SlotBatching.exists_homBenesPerm_bgv_decrypt`,
  `Cslib.Crypto.RLWE.SlotBatching.exists_homBenesPerm_bfv_decrypt`: for every
  `π : Equiv.Perm (Fin (2 ^ (m - 1)))`, there exist `2 * (m - 1) - 1` ciphertext- and
  key-oblivious encoded layers evaluating `π` on all batched BGV or BFV slots.

## References

Background references only.

* [V. E. Beneš, *Optimal Rearrangeable Multistage Connecting Networks*][Benes1964], Bell System
  Technical Journal 43(4), pp. 1641–1656, 1964.
* [A. Waksman, *A Permutation Network*][Waksman1968], Journal of the ACM 15(1), pp. 159–163,
  1968.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], CRYPTO 2014, Part I,
  LNCS 8616, pp. 554–571, Springer, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Binary Word–Index Bridge and Beneš Switching Layers -/

private theorem val_zmodEquivFin_flipBit {k : ℕ} (w : Fin k → ZMod 2) (s : Fin k) :
    (w s = 0 → (BitString.zmodEquivFin k (flipBit s w)).val =
      (BitString.zmodEquivFin k w).val + 2 ^ s.val) ∧
    (w s = 1 → (BitString.zmodEquivFin k (flipBit s w)).val + 2 ^ s.val =
      (BitString.zmodEquivFin k w).val) := by
  have hsum (u : Fin k → ZMod 2) :
      (BitString.zmodEquivFin k u).val =
        (BitString.bitEquiv (u s)).toNat * 2 ^ s.val +
          ∑ i ∈ Finset.univ.erase s, (BitString.bitEquiv (u i)).toNat * 2 ^ i.val := by
    rw [show (BitString.zmodEquivFin k u).val =
          ∑ i : Fin k, (BitString.bitEquiv (u i)).toNat * 2 ^ i.val from
        BitString.val_equivFin_eq_sum (fun i => BitString.bitEquiv (u i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have herase :
      ∑ i ∈ Finset.univ.erase s, (BitString.bitEquiv (flipBit s w i)).toNat * 2 ^ i.val =
        ∑ i ∈ Finset.univ.erase s, (BitString.bitEquiv (w i)).toNat * 2 ^ i.val :=
    Finset.sum_congr rfl fun i hi => by
      rw [flipBit_apply_of_ne (Finset.mem_erase.mp hi).1]
  have h0 : (BitString.bitEquiv (0 : ZMod 2)).toNat = 0 := by decide
  have h1 : (BitString.bitEquiv (1 : ZMod 2)).toNat = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [hsum (flipBit s w), hsum w, herase, flipBit_apply_self, hs, zero_add, h0, h1]
    omega
  · rw [hsum (flipBit s w), hsum w, herase, flipBit_apply_self, hs, h11, h0, h1]
    omega

/-- One Beneš switching layer over `2 ^ k` slots: maps each index `i` with `flip i = true` to the
index with bit `bit` flipped, and fixes `i` when `flip i = false`. -/
structure BenesLayer (k : ℕ) where
  /-- Target bit index `s ∈ Fin k`. -/
  bit : Fin k
  /-- Per-index switch flag (`true` sends `i` to the index with bit `bit` flipped). -/
  flip : Fin (2 ^ k) → Bool

/-- Binary stay mask (`shift = 0`) for layer `L`. -/
@[expose] def stayMask {k : ℕ} (L : BenesLayer k) (i : Fin (2 ^ k)) : Bool :=
  !L.flip i

/-- Binary forward mask (`shift = +2 ^ L.bit`) for layer `L`. -/
@[expose] def fwdMask {k : ℕ} (L : BenesLayer k) (i : Fin (2 ^ k)) : Bool :=
  L.flip i && !i.val.testBit L.bit.val

/-- Binary backward mask (`shift = -2 ^ L.bit`, i.e. `2 ^ k - 2 ^ L.bit`) for layer `L`. -/
@[expose] def bwdMask {k : ℕ} (L : BenesLayer k) (i : Fin (2 ^ k)) : Bool :=
  L.flip i && i.val.testBit L.bit.val

/-- Source index selected at output index `i` by Beneš layer `L`. -/
@[expose] def benesLayerTarget {k : ℕ} (L : BenesLayer k) (i : Fin (2 ^ k)) : Fin (2 ^ k) :=
  if stayMask L i then i
  else if fwdMask L i then ⟨(i.val + 2 ^ L.bit.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  else ⟨(i.val + (2 ^ k - 2 ^ L.bit.val)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- Plaintext pullback action of one Beneš layer on a slot vector. -/
@[expose] def benesLayerEval {R : Type*} {k : ℕ} (L : BenesLayer k) (v : Fin (2 ^ k) → R) :
    Fin (2 ^ k) → R :=
  fun i => v (benesLayerTarget L i)

/-- Plaintext pullback action of a list of Beneš layers, applied left to right. -/
@[expose] def benesPermEval {R : Type*} {k : ℕ} :
    List (BenesLayer k) → (Fin (2 ^ k) → R) → (Fin (2 ^ k) → R)
  | [], v => v
  | L :: rest, v => benesPermEval rest (benesLayerEval L v)

private theorem benesLayerTarget_eq_bitGate {k : ℕ} {s : Fin k}
    {h : (Fin k → ZMod 2) → ZMod 2} (i : Fin (2 ^ k)) :
    let e := BitString.zmodEquivFin k
    let L : BenesLayer k := ⟨s, fun j => decide (h (e.symm j) = 1)⟩
    benesLayerTarget L i = e (bitGate s h (e.symm i)) := by
  intro e L
  apply Fin.ext
  have hw : (e (e.symm i)).val = i.val := congrArg Fin.val (e.apply_symm_apply i)
  have hbit : e.symm i s = BitString.bitEquiv.symm (i.val.testBit s.val) := by
    simp only [e, BitString.zmodEquivFin, Equiv.symm_trans_apply, Equiv.piCongrRight_symm_apply,
      Pi.map_apply, BitString.equivFin_symm_apply]
    rfl
  cases hfl : L.flip i
  · have hh0 : h (e.symm i) = 0 :=
      (ZMod.eq_zero_or_one _).resolve_right (by simpa [L] using hfl)
    simp [benesLayerTarget, stayMask, hfl, bitGate, hh0]
  · have hh1 : h (e.symm i) = 1 := by simpa [L] using hfl
    have hbg : bitGate s h (e.symm i) = flipBit s (e.symm i) := by simp [bitGate, flipBit, hh1]
    rw [hbg]
    cases hbt : i.val.testBit s.val
    · have hs0 : e.symm i s = 0 := by rw [hbit, hbt]; rfl
      have heq : (e (flipBit s (e.symm i))).val = i.val + 2 ^ s.val := by
        simpa only [show BitString.zmodEquivFin k (e.symm i) = e (e.symm i) from rfl, hw] using
          (val_zmodEquivFin_flipBit (e.symm i) s).1 hs0
      have hlt : i.val + 2 ^ s.val < 2 ^ k := by rw [← heq]; exact (e _).isLt
      simp [benesLayerTarget, stayMask, fwdMask, L, hh1, hbt, Nat.mod_eq_of_lt hlt, heq]
    · have hs1 : e.symm i s = 1 := by rw [hbit, hbt]; rfl
      have heq : (e (flipBit s (e.symm i))).val + 2 ^ s.val = i.val := by
        simpa only [show BitString.zmodEquivFin k (e.symm i) = e (e.symm i) from rfl, hw] using
          (val_zmodEquivFin_flipBit (e.symm i) s).2 hs1
      have hle : 2 ^ s.val ≤ 2 ^ k := Nat.pow_le_pow_right two_pos s.isLt.le
      have hadd : i.val + (2 ^ k - 2 ^ s.val) = (e (flipBit s (e.symm i))).val + 2 ^ k := by
        omega
      simp [benesLayerTarget, stayMask, fwdMask, L, hh1, hbt, hadd, Nat.add_mod_right,
        Nat.mod_eq_of_lt (e _).isLt]

private theorem exists_benesLayers_of_gateProduct {k : ℕ} {ts : List (Fin k)}
    {G : (Fin k → ZMod 2) → Fin k → ZMod 2} (hG : IsGateProduct ts G) :
    let e := BitString.zmodEquivFin k
    ∃ layers : List (BenesLayer k), layers.length = ts.length ∧
      ∀ {R : Type*} (v : Fin (2 ^ k) → R) (i : Fin (2 ^ k)),
        benesPermEval layers v i = v (e (G (e.symm i))) := by
  intro e
  induction hG with
  | nil =>
    exact ⟨[], rfl, fun v i => congrArg v (e.apply_symm_apply i).symm⟩
  | @cons t _ _ _ hH _ ih =>
    obtain ⟨h, _, rfl⟩ := hH
    obtain ⟨layers, hlen, hperm⟩ := ih
    let L : BenesLayer k := ⟨t, fun j => decide (h (e.symm j) = 1)⟩
    refine ⟨layers ++ [L], by simp [hlen], fun {R} v i => ?_⟩
    have happ (l₁ l₂ : List (BenesLayer k)) (w : Fin (2 ^ k) → R) :
        benesPermEval (l₁ ++ l₂) w = benesPermEval l₂ (benesPermEval l₁ w) := by
      induction l₁ generalizing w with
      | nil => rfl
      | cons a as iha => exact iha (benesLayerEval a w)
    rw [happ, benesPermEval, benesPermEval, benesLayerEval, hperm, benesLayerTarget_eq_bitGate]
    exact congrArg v (congrArg e (congrArg _ (e.symm_apply_apply _)))

/-- **Every permutation of `Fin (2 ^ k)` factors into `2 * k - 1` Beneš layers** (`0` layers when
`k = 0`), lifted from `Cslib.isGateProduct_vShape_finRange` and `Cslib.length_vShape`. -/
theorem exists_benesLayers_perm {k : ℕ} (π : Equiv.Perm (Fin (2 ^ k))) :
    ∃ layers : List (BenesLayer k), layers.length = 2 * k - 1 ∧
      ∀ {R : Type*} (v : Fin (2 ^ k) → R) (i : Fin (2 ^ k)),
        benesPermEval layers v i = v (π i) := by
  let e := BitString.zmodEquivFin k
  let πw : Equiv.Perm (Fin k → ZMod 2) := e.trans (π.trans e.symm)
  obtain ⟨layers, hlen, hperm⟩ :=
    exists_benesLayers_of_gateProduct (isGateProduct_vShape_finRange πw)
  refine ⟨layers, by simpa [length_vShape] using hlen, fun v i => ?_⟩
  rw [hperm]
  exact congrArg v (e.apply_symm_apply (π (e (e.symm i))) |>.trans
    (congrArg π (e.apply_symm_apply i)))

/-! ### 2. Computable Homomorphic Beneš Evaluator -/

/-- One encoded Beneš switching layer: target bit `bit` and three integer mask polynomials
encoding the `{0, +2 ^ bit, -2 ^ bit}` slot selectors. -/
structure BenesEncodedLayer (m : ℕ) where
  /-- Target bit index `s ∈ Fin (m - 1)`. -/
  bit : Fin (m - 1)
  /-- Integer mask polynomial encoding `stayMask` (`shift = 0`). -/
  stayPt : Negacyclic ℤ (2 ^ m)
  /-- Integer mask polynomial encoding `fwdMask` (`shift = +2 ^ bit`). -/
  fwdPt : Negacyclic ℤ (2 ^ m)
  /-- Integer mask polynomial encoding `bwdMask` (`shift = 2 ^ (m - 1) - 2 ^ bit`). -/
  bwdPt : Negacyclic ℤ (2 ^ m)

/-- Predicate stating that encoded layer `E` matches switching layer `L` across both rows of the
`2 × (2 ^ m / 2)` CRT slot matrix. -/
@[expose] def IsBenesMaskTriple {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (L : BenesLayer (m - 1))
    (E : BenesEncodedLayer m) : Prop :=
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  E.bit = L.bit ∧
  (∀ row : Fin 2, ∀ col : Fin (2 ^ m / 2),
    batchEquiv hm ζ hprim (castPoly (q := t) E.stayPt) row col =
      if stayMask L (finCongr hh col) then 1 else 0) ∧
  (∀ row : Fin 2, ∀ col : Fin (2 ^ m / 2),
    batchEquiv hm ζ hprim (castPoly (q := t) E.fwdPt) row col =
      if fwdMask L (finCongr hh col) then 1 else 0) ∧
  (∀ row : Fin 2, ∀ col : Fin (2 ^ m / 2),
    batchEquiv hm ζ hprim (castPoly (q := t) E.bwdPt) row col =
      if bwdMask L (finCongr hh col) then 1 else 0)

/-- Computable single-layer homomorphic Beneš switch using `2` calls to `RLWE.rotStep`
(`+2 ^ bit` and `2 ^ (m - 1) - 2 ^ bit`), zero ciphertext–ciphertext multiplications, and
materialized rotation outputs, cast mask polynomials, and output ciphertext. -/
@[expose] def homBenesLayer {m q ℓ : ℕ} (b : ℕ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (E : BenesEncodedLayer m) (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let ctFwd := materializeCiphertext (rotStep b ℓ (2 ^ E.bit.val) (rotFwd E.bit) ct)
  let ctBwd := materializeCiphertext (rotStep b ℓ (2 ^ (m - 1) - 2 ^ E.bit.val) (rotBwd E.bit) ct)
  materializeCiphertext
    (ct.mulConst (materializePoly (castPoly E.stayPt)) +
      ctFwd.mulConst (materializePoly (castPoly E.fwdPt)) +
      ctBwd.mulConst (materializePoly (castPoly E.bwdPt)))

/-- Computable multi-layer homomorphic Beneš permutation network folding `enc` left to right. -/
@[expose] def homBenesPerm {m q ℓ : ℕ} (b : ℕ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (enc : List (BenesEncodedLayer m)) (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  enc.foldl (fun acc E => homBenesLayer b rotFwd rotBwd E acc) ct

/-- Plaintext polynomial action of one encoded Beneš layer over any commutative ring `R`. -/
@[expose] def benesLayerPoly {R : Type*} [CommRing R] {m : ℕ} (E : BenesEncodedLayer m)
    (p : Negacyclic R (2 ^ m)) : Negacyclic R (2 ^ m) :=
  mapPoly (Int.castRingHom R) E.stayPt * p +
    mapPoly (Int.castRingHom R) E.fwdPt *
      galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) p +
    mapPoly (Int.castRingHom R) E.bwdPt *
      galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) p

/-- Plaintext polynomial action of a list of encoded Beneš layers, applied left to right. -/
@[expose] def benesPermPoly {R : Type*} [CommRing R] {m : ℕ}
    (enc : List (BenesEncodedLayer m)) (p : Negacyclic R (2 ^ m)) : Negacyclic R (2 ^ m) :=
  enc.foldl (fun acc E => benesLayerPoly E acc) p

/-- Recursive worst-case `ℓ_∞` key-switching noise bound after `layers` Beneš switching layers
with ring dimension `d`, mask bound `B_d`, and per-rotation key-switch bound `B_ks`. -/
@[expose] def benesKsBound (d B_d B_ks : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => benesKsBound d B_d B_ks t + (3 * d * B_d) ^ t * (2 * d * B_d * B_ks)

/-! ### 3. Phase, Noise, and Slot-Evaluation Lemmas -/

private theorem benesLayerPoly_add {R : Type*} [CommRing R] {m : ℕ} (E : BenesEncodedLayer m)
    (p₁ p₂ : Negacyclic R (2 ^ m)) :
    benesLayerPoly E (p₁ + p₂) = benesLayerPoly E p₁ + benesLayerPoly E p₂ := by
  simp only [benesLayerPoly, map_add, mul_add]
  ring

private theorem benesLayerPoly_zsmul {R : Type*} [CommRing R] {m : ℕ} (c : ℤ)
    (E : BenesEncodedLayer m) (p : Negacyclic R (2 ^ m)) :
    benesLayerPoly E (c • p) = c • benesLayerPoly E p := by
  simp only [benesLayerPoly, map_zsmul, mul_smul_comm, smul_add]

private theorem mapPoly_benesLayerPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (E : BenesEncodedLayer m) (p : Negacyclic R (2 ^ m)) :
    mapPoly φ (benesLayerPoly E p) = benesLayerPoly E (mapPoly φ p) := by
  simp only [benesLayerPoly, map_add, map_mul, mapPoly_galoisAutomorph]
  have hcomp (q : Negacyclic ℤ (2 ^ m)) :
      mapPoly φ (mapPoly (Int.castRingHom R) q) = mapPoly (Int.castRingHom S) q := by
    ext i
    simp [mapPoly]
  rw [hcomp, hcomp, hcomp]

private theorem benesPermPoly_add {R : Type*} [CommRing R] {m : ℕ}
    (enc : List (BenesEncodedLayer m)) (p₁ p₂ : Negacyclic R (2 ^ m)) :
    benesPermPoly enc (p₁ + p₂) = benesPermPoly enc p₁ + benesPermPoly enc p₂ := by
  induction enc generalizing p₁ p₂ with
  | nil => rfl
  | cons E rest ih =>
    simpa only [benesPermPoly, List.foldl_cons, benesLayerPoly_add] using
      ih (benesLayerPoly E p₁) (benesLayerPoly E p₂)

private theorem benesPermPoly_zsmul {R : Type*} [CommRing R] {m : ℕ} (c : ℤ)
    (enc : List (BenesEncodedLayer m)) (p : Negacyclic R (2 ^ m)) :
    benesPermPoly enc (c • p) = c • benesPermPoly enc p := by
  induction enc generalizing p with
  | nil => rfl
  | cons E rest ih =>
    simpa only [benesPermPoly, List.foldl_cons, benesLayerPoly_zsmul] using
      ih (benesLayerPoly E p)

private theorem mapPoly_benesPermPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (enc : List (BenesEncodedLayer m)) (p : Negacyclic R (2 ^ m)) :
    mapPoly φ (benesPermPoly enc p) = benesPermPoly enc (mapPoly φ p) := by
  induction enc generalizing p with
  | nil => rfl
  | cons E rest ih =>
    simpa only [benesPermPoly, List.foldl_cons, mapPoly_benesLayerPoly] using
      ih (benesLayerPoly E p)

private theorem abs_benesLayerPoly_le {m B_d B_p : ℕ} {E : BenesEncodedLayer m}
    (hmask : (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    {p : Negacyclic ℤ (2 ^ m)} (hp : ∀ i, |p.coeffs i| ≤ B_p) (i : Fin (2 ^ m)) :
    |(benesLayerPoly E p).coeffs i| ≤ ((3 * 2 ^ m * B_d * B_p : ℕ) : ℤ) := by
  have hcop (r : ℕ) : Nat.Coprime (5 ^ r) (2 ^ m) :=
    (Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m
  have h1 := Negacyclic.abs_mul_coeffs_le hmask.1 hp
  have h2 := Negacyclic.abs_mul_coeffs_le hmask.2.1
    (abs_galoisAutomorph_le (Odd.pow odd_five) (hcop (2 ^ E.bit.val)) hp)
  have h3 := Negacyclic.abs_mul_coeffs_le hmask.2.2
    (abs_galoisAutomorph_le (Odd.pow odd_five) (hcop (2 ^ (m - 1) - 2 ^ E.bit.val)) hp)
  have hsum := Negacyclic.abs_add_coeffs_le (Negacyclic.abs_add_coeffs_le h1 h2) h3 i
  have hid : mapPoly (Int.castRingHom ℤ) = RingHom.id (Negacyclic ℤ (2 ^ m)) :=
    RingHom.ext fun p => Negacyclic.ext (funext fun _ => rfl)
  simp only [benesLayerPoly, hid, RingHom.id_apply]
  exact hsum.trans_eq (by push_cast; ring)

private theorem abs_benesPermPoly_le {m B_d B_p : ℕ} {enc : List (BenesEncodedLayer m)}
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    {p : Negacyclic ℤ (2 ^ m)} (hp : ∀ i, |p.coeffs i| ≤ B_p) (i : Fin (2 ^ m)) :
    |(benesPermPoly enc p).coeffs i| ≤ (((3 * 2 ^ m * B_d) ^ enc.length * B_p : ℕ) : ℤ) := by
  induction enc generalizing p B_p with
  | nil => simpa [benesPermPoly] using hp i
  | cons E rest ih =>
    have hE := abs_benesLayerPoly_le (hmask E (List.mem_cons_self ..)) hp
    have hrest := ih (fun E' hE' => hmask E' (List.mem_cons_of_mem _ hE')) hE
    refine hrest.trans_eq ?_
    simp only [List.length_cons, pow_succ']
    push_cast
    ring

private theorem rotCol_cast_eq {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (col : Fin (2 ^ m / 2)) :
    have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    finCongr hh (rotCol r col) =
      ⟨((finCongr hh col).val + r) % 2 ^ (m - 1), Nat.mod_lt _ (Nat.two_pow_pos (m - 1))⟩ := by
  intro hh
  exact Fin.ext (by simp only [finCongr_apply, Fin.val_cast, rotCol_val, hh])

private theorem batchEquiv_benesLayerPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) {L : BenesLayer (m - 1)} {E : BenesEncodedLayer m}
    (hmask : IsBenesMaskTriple hm ζ hprim L E) (p : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    batchEquiv hm ζ hprim (benesLayerPoly E p) row col =
      benesLayerEval L (fun j => batchEquiv hm ζ hprim p row ((finCongr hh).symm j))
        (finCongr hh col) := by
  intro hh
  obtain ⟨hbit, hstay, hfwd, hbwd⟩ := hmask
  rw [benesLayerPoly, map_add, map_add, map_mul, map_mul, map_mul]
  change batchEquiv hm ζ hprim (castPoly (q := t) E.stayPt) row col *
        batchEquiv hm ζ hprim p row col +
      batchEquiv hm ζ hprim (castPoly (q := t) E.fwdPt) row col *
        batchEquiv hm ζ hprim (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) p)
          row col +
      batchEquiv hm ζ hprim (castPoly (q := t) E.bwdPt) row col *
        batchEquiv hm ζ hprim
          (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) p) row col = _
  rw [hstay row col, hfwd row col, hbwd row col, batchEquiv_galois_five_pow,
    batchEquiv_galois_five_pow, hbit, benesLayerEval, benesLayerTarget]
  cases hfl : L.flip (finCongr hh col) <;>
    cases hbt : (finCongr hh col).val.testBit L.bit.val <;>
    simp only [stayMask, fwdMask, bwdMask, hfl, hbt, Equiv.symm_apply_apply,
      Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, zero_mul, one_mul, zero_add, add_zero]
  · exact congrArg (batchEquiv hm ζ hprim p row)
      (((congrArg (finCongr hh).symm (rotCol_cast_eq hm (2 ^ L.bit.val) col)).symm.trans
        ((finCongr hh).symm_apply_apply _)).symm)
  · exact congrArg (batchEquiv hm ζ hprim p row)
      (((congrArg (finCongr hh).symm
        (rotCol_cast_eq hm (2 ^ (m - 1) - 2 ^ L.bit.val) col)).symm.trans
        ((finCongr hh).symm_apply_apply _)).symm)

private theorem batchEquiv_benesPermPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) {cfg : List (BenesLayer (m - 1))}
    {enc : List (BenesEncodedLayer m)} (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (p : Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    batchEquiv hm ζ hprim (benesPermPoly enc p) row col =
      benesPermEval cfg (fun j => batchEquiv hm ζ hprim p row ((finCongr hh).symm j))
        (finCongr hh col) := by
  induction hrel generalizing p col with
  | nil => simp [benesPermPoly, benesPermEval]
  | cons hL _ ih =>
    intro hh
    change batchEquiv hm ζ hprim (benesPermPoly _ (benesLayerPoly _ p)) row col = _
    rw [ih (benesLayerPoly _ p) col, benesPermEval]
    congr 1
    funext j
    simpa only [Equiv.apply_symm_apply] using batchEquiv_benesLayerPoly hm ζ hprim hL p row
      ((finCongr hh).symm j)

/-- Exact `η`-scaled phase and `ℓ_∞` key-switching noise bound for one `homBenesLayer` call
(two `RLWE.rotStep` calls at `+2 ^ bit` and `2 ^ (m - 1) - 2 ^ bit`). -/
theorem homBenesLayer_phase_and_noise_le {m q b ℓ η B_ksk B_d : ℕ}
    (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (E : BenesEncodedLayer m)
    (hrotFwd : ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit)
        (fun k => (η : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ B_ksk)
    (hrotBwd : ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
        (rotBwd E.bit) (fun k => (η : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ B_ksk)
    (hmask_fwd : ∀ i, |E.fwdPt.coeffs i| ≤ B_d) (hmask_bwd : ∀ i, |E.bwdPt.coeffs i| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly w) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (homBenesLayer b rotFwd rotBwd E ct).phase s =
        castPoly (benesLayerPoly E w + (η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m),
        |e_ks.coeffs i| ≤ ((2 * 2 ^ m * B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) := by
  have hbit_lt : 2 ^ E.bit.val < 2 ^ (m - 1) := Nat.pow_lt_pow_right one_lt_two E.bit.isLt
  have hf_ne : 2 ^ E.bit.val ≠ 0 := (Nat.two_pow_pos E.bit.val).ne'
  have hb_ne : 2 ^ (m - 1) - 2 ^ E.bit.val ≠ 0 := by omega
  obtain ⟨e_f, hph_f, hbd_f⟩ := rotStep_phase_and_noise_le (2 ^ E.bit.val)
    (fun _ => hq_pos) (fun _ => hq) s (rotFwd E.bit) ct w hph (fun _ => hrotFwd)
  obtain ⟨e_b, hph_b, hbd_b⟩ := rotStep_phase_and_noise_le (2 ^ (m - 1) - 2 ^ E.bit.val)
    (fun _ => hq_pos) (fun _ => hq) s (rotBwd E.bit) ct w hph (fun _ => hrotBwd)
  simp only [hf_ne, hb_ne, ↓reduceIte] at hbd_f hbd_b
  refine ⟨E.fwdPt * e_f + E.bwdPt * e_b, ?_, fun i => ?_⟩
  · have hid : mapPoly (Int.castRingHom ℤ) = RingHom.id (Negacyclic ℤ (2 ^ m)) :=
      RingHom.ext fun p => Negacyclic.ext (funext fun _ => rfl)
    simp only [homBenesLayer, materializeCiphertext_eq, materializePoly_eq, Ciphertext.phase_add,
      Ciphertext.phase_mulConst, hph, hph_f, hph_b, benesLayerPoly, castPoly, hid, RingHom.id_apply,
      map_add, map_mul, map_zsmul, mul_add, mul_smul_comm, smul_add]
    ring
  · have hs := Negacyclic.abs_add_coeffs_le
      (Negacyclic.abs_mul_coeffs_le hmask_fwd hbd_f)
      (Negacyclic.abs_mul_coeffs_le hmask_bwd hbd_b) i
    exact hs.trans_eq (by push_cast; ring)

/-- Exact `η`-scaled phase and `ℓ_∞` key-switching noise bound for `homBenesPerm`; modulus
premises are guarded on `enc ≠ [] →`, keys and `fwdPt`/`bwdPt` bounds range over `enc`, and
`stayPt` bounds range over `enc.tail`. -/
theorem homBenesPerm_phase_and_noise_le {m q b ℓ η B_ksk B_d : ℕ}
    (enc : List (BenesEncodedLayer m))
    (hq_pos : enc ≠ [] → 0 < q) (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (hrotFwd : ∀ E ∈ enc, ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit)
        (fun k => (η : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ B_ksk)
    (hrotBwd : ∀ E ∈ enc, ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
        (rotBwd E.bit) (fun k => (η : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ B_ksk)
    (hmask_step : ∀ E ∈ enc, (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (hmask_stay : ∀ E ∈ enc.tail, ∀ i, |E.stayPt.coeffs i| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly w) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (homBenesPerm b rotFwd rotBwd enc ct).phase s =
        castPoly (benesPermPoly enc w + (η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m),
        |e_ks.coeffs i| ≤ (benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)
          enc.length : ℤ) := by
  induction enc generalizing ct w with
  | nil =>
    exact ⟨0, by simp [homBenesPerm, benesPermPoly, hph], fun _ => by simp [benesKsBound]⟩
  | cons E rest ih =>
    have hne : E :: rest ≠ [] := List.cons_ne_nil _ _
    have hE := hmask_step E (List.mem_cons_self ..)
    have hrest_all : ∀ E' ∈ rest, (∀ i, |E'.stayPt.coeffs i| ≤ B_d) ∧
        (∀ i, |E'.fwdPt.coeffs i| ≤ B_d) ∧ (∀ i, |E'.bwdPt.coeffs i| ≤ B_d) := fun E' hE' =>
      ⟨hmask_stay E' hE', (hmask_step E' (List.mem_cons_of_mem _ hE')).1,
        (hmask_step E' (List.mem_cons_of_mem _ hE')).2⟩
    obtain ⟨e₁, hph₁, hbd₁⟩ := homBenesLayer_phase_and_noise_le (hq_pos hne) (hq hne) s
      rotFwd rotBwd E (hrotFwd E (List.mem_cons_self ..)) (hrotBwd E (List.mem_cons_self ..))
      hE.1 hE.2 ct w hph
    obtain ⟨e₂, hph₂, hbd₂⟩ := ih (fun _ => hq_pos hne) (fun _ => hq hne)
      (fun E' hE' => hrotFwd E' (List.mem_cons_of_mem _ hE'))
      (fun E' hE' => hrotBwd E' (List.mem_cons_of_mem _ hE'))
      (fun E' hE' => hmask_step E' (List.mem_cons_of_mem _ hE'))
      (fun E' hE' => hmask_stay E' (List.mem_of_mem_tail hE'))
      (homBenesLayer b rotFwd rotBwd E ct) (benesLayerPoly E w + (η : ℤ) • e₁) hph₁
    refine ⟨benesPermPoly rest e₁ + e₂, ?_, fun i => ?_⟩
    · change (homBenesPerm b rotFwd rotBwd rest (homBenesLayer b rotFwd rotBwd E ct)).phase s =
        castPoly (benesPermPoly rest (benesLayerPoly E w) + (η : ℤ) • (benesPermPoly rest e₁ + e₂))
      rw [hph₂, benesPermPoly_add, benesPermPoly_zsmul, smul_add, ← add_assoc]
    · have hsum := Negacyclic.abs_add_coeffs_le (abs_benesPermPoly_le hrest_all hbd₁) hbd₂ i
      refine hsum.trans_eq ?_
      simp only [List.length_cons, benesKsBound]
      push_cast
      ring

/-! ### 4. BGV and BFV Batched Decryption Theorems -/

/-- BGV `homBenesPerm` decrypts every slot `(row, col)` to `benesPermEval cfg (u row) col` for any
encoded Beneš network `enc` matching `cfg`. -/
theorem bgv_batchEquiv_decrypt_homBenesPerm {m t q b ℓ B_ksk B_d B_v : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (hrotFwd : ∀ E ∈ enc, ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit)
        (fun k => (t : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ B_ksk)
    (hrotBwd : ∀ E ∈ enc, ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
        (rotBwd E.bit) (fun k => (t : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ B_ksk)
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * ((3 * 2 ^ m * B_d) ^ enc.length * B_v +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    batchEquiv hm ζ hprim (BGV.decrypt t s (homBenesPerm b rotFwd rotBwd enc ct)) row col =
      benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col) := by
  intro hh
  obtain ⟨e_ks, hp, he⟩ := homBenesPerm_phase_and_noise_le (η := t) enc (fun _ => by omega) hq s
    rotFwd rotBwd hrotFwd hrotBwd (fun E hE => (hmask E hE).2)
    (fun E hE => (hmask E (List.mem_of_mem_tail hE)).1) ct v hph
  have hdec_eq := BGV.decrypt_scaled s _ (benesPermPoly enc v) e_ks hp
    (abs_benesPermPoly_le hmask hv) he hdec
  rw [hdec_eq, castPoly, mapPoly_benesPermPoly, hmu, batchEquiv_benesPermPoly hm ζ hprim hrel]
  simp only [RingEquiv.apply_symm_apply]

/-- BFV `homBenesPerm` decrypts every slot `(row, col)` to `benesPermEval cfg (u row) col` for any
encoded Beneš network `enc` matching `cfg`. -/
theorem bfv_batchEquiv_decrypt_homBenesPerm {m t q b ℓ B_ksk B_d B_v : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (cfg : List (BenesLayer (m - 1))) (enc : List (BenesEncodedLayer m))
    (hrel : List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc)
    (hq : enc ≠ [] → q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (hrotFwd : ∀ E ∈ enc, ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ E.bit.val)) (Odd.pow odd_five) s) (rotFwd E.bit) e_f ∧
      ∀ k i, |(e_f k).coeffs i| ≤ B_ksk)
    (hrotBwd : ∀ E ∈ enc, ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ E.bit.val)) (Odd.pow odd_five) s)
        (rotBwd E.bit) e_b ∧ ∀ k i, |(e_b k).coeffs i| ≤ B_ksk)
    (hmask : ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ B_d) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ B_d) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ B_d))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * ((3 * 2 ^ m * B_d) ^ enc.length * B_v +
        benesKsBound (2 ^ m) B_d (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) enc.length) +
        (q % t) * ((3 * 2 ^ m * B_d) ^ enc.length * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    batchEquiv hm ζ hprim (BFV.decrypt t s (homBenesPerm b rotFwd rotBwd enc ct)) row col =
      benesPermEval cfg (fun j => u row ((finCongr hh).symm j)) (finCongr hh col) := by
  intro hh
  obtain ⟨e_ks, hp, he⟩ := homBenesPerm_phase_and_noise_le (η := 1) enc (fun _ => by omega) hq s
    rotFwd rotBwd (fun E hE => by simpa using hrotFwd E hE)
    (fun E hE => by simpa using hrotBwd E hE) (fun E hE => (hmask E hE).2)
    (fun E hE => (hmask E (List.mem_of_mem_tail hE)).1) ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  have hdec_eq := BFV.decrypt_scaled s _ (benesPermPoly enc m0) (benesPermPoly enc v) e_ks
    (by rw [hp, benesPermPoly_add, benesPermPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc])
    (abs_benesPermPoly_le hmask (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))
    (abs_benesPermPoly_le hmask hv) he hdec
  rw [hdec_eq, castPoly, mapPoly_benesPermPoly, BFV.castPoly_plainLift,
    batchEquiv_benesPermPoly hm ζ hprim hrel]
  simp only [RingEquiv.apply_symm_apply]

private theorem exists_encodedLayer {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (L : BenesLayer (m - 1)) :
    ∃ E : BenesEncodedLayer m, IsBenesMaskTriple hm ζ hprim L E ∧
      (∀ i, |E.stayPt.coeffs i| ≤ (t - 1 : ℕ)) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ (t - 1 : ℕ)) ∧
      (∀ i, |E.bwdPt.coeffs i| ≤ (t - 1 : ℕ)) := by
  let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  let mkPt (f : Fin (2 ^ (m - 1)) → Bool) : Negacyclic ℤ (2 ^ m) :=
    BFV.plainLift ((batchEquiv hm ζ hprim).symm fun _ col => if f (finCongr hh col) then 1 else 0)
  let E : BenesEncodedLayer m :=
    ⟨L.bit, mkPt (stayMask L), mkPt (fwdMask L), mkPt (bwdMask L)⟩
  have hmk (f : Fin (2 ^ (m - 1)) → Bool) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
      batchEquiv hm ζ hprim (castPoly (q := t) (mkPt f)) row col =
        if f (finCongr hh col) then 1 else 0 := by
    simp only [mkPt, BFV.castPoly_plainLift, RingEquiv.apply_symm_apply]
  exact ⟨E, ⟨rfl, hmk _, hmk _, hmk _⟩,
    BFV.abs_plainLift_le _, BFV.abs_plainLift_le _, BFV.abs_plainLift_le _⟩

private theorem exists_encodedLayers {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (cfg : List (BenesLayer (m - 1))) :
    ∃ enc : List (BenesEncodedLayer m), List.Forall₂ (IsBenesMaskTriple hm ζ hprim) cfg enc ∧
      ∀ E ∈ enc, (∀ i, |E.stayPt.coeffs i| ≤ (t - 1 : ℕ)) ∧
        (∀ i, |E.fwdPt.coeffs i| ≤ (t - 1 : ℕ)) ∧
        (∀ i, |E.bwdPt.coeffs i| ≤ (t - 1 : ℕ)) := by
  induction cfg with
  | nil => exact ⟨[], List.Forall₂.nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons L rest ih =>
    obtain ⟨E, hE, hbd⟩ := exists_encodedLayer hm ζ hprim L
    obtain ⟨enc, hrel, hrest⟩ := ih
    refine ⟨E :: enc, List.Forall₂.cons hE hrel, fun E' hE' => ?_⟩
    rcases List.mem_cons.mp hE' with rfl | hm'
    · exact hbd
    · exact hrest E' hm'

/-- **Existential BGV arbitrary slot permutation**: for every column permutation
`π : Equiv.Perm (Fin (2 ^ (m - 1)))`, there exists a list of `2 * (m - 1) - 1` encoded Beneš
switching layers — depending only on `(m, t, ζ, hprim, π)` — realizing `π` across both rows of any
valid BGV ciphertext. -/
theorem exists_homBenesPerm_bgv_decrypt {m t : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (π : Equiv.Perm (Fin (2 ^ (m - 1)))) :
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    ∃ enc : List (BenesEncodedLayer m), enc.length = 2 * (m - 1) - 1 ∧
      ∀ {q b ℓ B_ksk B_v : ℕ}, (m ≠ 1 → q ≤ 2 ^ (ℓ * b)) →
      ∀ (s : Negacyclic (ZMod q) (2 ^ m))
        (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ),
        (∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
            (fun k => (t : ℤ) • e_f k) ∧ ∀ k i, |(e_f k).coeffs i| ≤ B_ksk) →
        (∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
            (rotBwd r) (fun k => (t : ℤ) • e_b k) ∧ ∀ k i, |(e_b k).coeffs i| ≤ B_ksk) →
        ∀ (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
          (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t),
          ct.phase s = castPoly v →
          castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u →
          (∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v) →
          2 * ((3 * 2 ^ m * (t - 1)) ^ (2 * (m - 1) - 1) * B_v +
            benesKsBound (2 ^ m) (t - 1) (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)
              (2 * (m - 1) - 1) * t) < q →
          ∀ row : Fin 2, ∀ col : Fin (2 ^ m / 2),
            batchEquiv hm ζ hprim (BGV.decrypt t s (homBenesPerm b rotFwd rotBwd enc ct)) row col =
              u row ((finCongr hh).symm (π (finCongr hh col))) := by
  intro hh
  obtain ⟨cfg, hcfg_len, hcfg_eval⟩ := exists_benesLayers_perm π
  obtain ⟨enc, hrel, hmask⟩ := exists_encodedLayers hm ζ hprim cfg
  have hlen : enc.length = 2 * (m - 1) - 1 := hrel.length_eq.symm.trans hcfg_len
  refine ⟨enc, hlen, fun hq s rotFwd rotBwd hrotFwd hrotBwd ct v u hph hmu hv hdec row col => ?_⟩
  rw [bgv_batchEquiv_decrypt_homBenesPerm hm ζ hprim cfg enc hrel
    (fun hne => hq fun h1 => by subst h1; exact hne (List.eq_nil_of_length_eq_zero hlen))
    s rotFwd rotBwd (fun E _ => hrotFwd E.bit) (fun E _ => hrotBwd E.bit) hmask ct v u hph hmu hv
    (hlen.symm ▸ hdec) row col, hcfg_eval]

/-- **Existential BFV arbitrary slot permutation**: for every column permutation
`π : Equiv.Perm (Fin (2 ^ (m - 1)))`, there exists a list of `2 * (m - 1) - 1` encoded Beneš
switching layers — depending only on `(m, t, ζ, hprim, π)` — realizing `π` across both rows of any
valid BFV ciphertext. -/
theorem exists_homBenesPerm_bfv_decrypt {m t : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (π : Equiv.Perm (Fin (2 ^ (m - 1)))) :
    let hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
    ∃ enc : List (BenesEncodedLayer m), enc.length = 2 * (m - 1) - 1 ∧
      ∀ {q b ℓ B_ksk B_v : ℕ}, (m ≠ 1 → q ≤ 2 ^ (ℓ * b)) →
      ∀ (s : Negacyclic (ZMod q) (2 ^ m))
        (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ),
        (∀ r : Fin (m - 1), ∃ e_f : Fin ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r) e_f ∧
          ∀ k i, |(e_f k).coeffs i| ≤ B_ksk) →
        (∀ r : Fin (m - 1), ∃ e_b : Fin ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
            (rotBwd r) e_b ∧ ∀ k i, |(e_b k).coeffs i| ≤ B_ksk) →
        ∀ (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
          (v : Negacyclic ℤ (2 ^ m)),
          ct.phase s =
            castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v) →
          (∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v) →
          2 * (t * ((3 * 2 ^ m * (t - 1)) ^ (2 * (m - 1) - 1) * B_v +
            benesKsBound (2 ^ m) (t - 1) (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) (2 * (m - 1) - 1)) +
            (q % t) * ((3 * 2 ^ m * (t - 1)) ^ (2 * (m - 1) - 1) * (t - 1))) < q →
          ∀ row : Fin 2, ∀ col : Fin (2 ^ m / 2),
            batchEquiv hm ζ hprim (BFV.decrypt t s (homBenesPerm b rotFwd rotBwd enc ct)) row col =
              u row ((finCongr hh).symm (π (finCongr hh col))) := by
  intro hh
  obtain ⟨cfg, hcfg_len, hcfg_eval⟩ := exists_benesLayers_perm π
  obtain ⟨enc, hrel, hmask⟩ := exists_encodedLayers hm ζ hprim cfg
  have hlen : enc.length = 2 * (m - 1) - 1 := hrel.length_eq.symm.trans hcfg_len
  refine ⟨enc, hlen, fun hq s rotFwd rotBwd hrotFwd hrotBwd ct u v hph hv hdec row col => ?_⟩
  rw [bfv_batchEquiv_decrypt_homBenesPerm hm ζ hprim cfg enc hrel
    (fun hne => hq fun h1 => by subst h1; exact hne (List.eq_nil_of_length_eq_zero hlen))
    s rotFwd rotBwd (fun E _ => hrotFwd E.bit) (fun E _ => hrotBwd E.bit) hmask ct u v hph hv
    (hlen.symm ▸ hdec) row col, hcfg_eval]

/-! ### 5. Concrete Positive and Boundary Witnesses -/

-- W1a: Non-cyclic 4-slot permutation `π = ![2, 0, 3, 1]` at `m = 3, d = 8, h = 4, k = 2, t = 17`,
-- `ζ = 3`, `q = 2 ^ 40, b = 4, ℓ = 10`, non-Galois-fixed secret `s = X`, nonzero input mask `1`,
-- and nonzero input and KSK noise, verified end-to-end on both BGV and BFV across all `2 × 4`
-- slots.
private def witL0 : BenesLayer 2 := ⟨1, ![true, false, true, false]⟩
private def witL1 : BenesLayer 2 := ⟨0, ![false, false, true, true]⟩
private def witL2 : BenesLayer 2 := ⟨1, ![false, true, false, true]⟩

private def witE0 : BenesEncodedLayer 3 :=
  ⟨1, Negacyclic.ofCoeffs ![-8, 0, -7, 0, 0, 0, 7, 0],
      Negacyclic.ofCoeffs ![-4, -1, -5, 7, 0, -7, 5, 1],
      Negacyclic.ofCoeffs ![-4, 1, -5, -7, 0, 7, 5, -1]⟩

private def witE1 : BenesEncodedLayer 3 :=
  ⟨0, Negacyclic.ofCoeffs ![-8, -8, 0, 6, 0, -6, 0, 8],
      Negacyclic.ofCoeffs ![-4, 1, -5, -7, 0, 7, 5, -1],
      Negacyclic.ofCoeffs ![-4, 7, 5, 1, 0, -1, -5, -7]⟩

private def witE2 : BenesEncodedLayer 3 :=
  ⟨1, Negacyclic.ofCoeffs ![-8, 0, 7, 0, 0, 0, -7, 0],
      Negacyclic.ofCoeffs ![-4, -7, 5, -1, 0, 1, -5, 7],
      Negacyclic.ofCoeffs ![-4, 7, 5, 1, 0, -1, -5, -7]⟩

private theorem wit_pow17 : (3 : ZMod 17) ^ (2 ^ 3) = -1 := by decide

private theorem wit_hprim17 :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide : 17 ≠ 2) wit_pow17

private theorem wit_mask_ok (p : Negacyclic ℤ 8) (mask : Fin 4 → Bool)
    (h : ∀ (row : Fin 2) (col : Fin 4),
      ∑ i : Fin 8, (p.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ col.val * 15 ^ row.val) % 16 / 2) + 1)) ^ i.val =
        if mask col then 1 else 0) :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    ∀ (row : Fin 2) (col : Fin 4),
      batchEquiv (m := 3) (by decide) 3 wit_hprim17 (castPoly (q := 17) p) row col =
        if mask (finCongr (by decide) col) then 1 else 0 := fun row col => by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  simp only [batchEquiv_apply, negacyclicCRTEquiv_apply, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, slotIndex_val]
  exact h row col

private theorem wit_hrel17 :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    List.Forall₂ (IsBenesMaskTriple (m := 3) (by decide) 3 wit_hprim17)
      [witL0, witL1, witL2] [witE0, witE1, witE2] := by
  have h0s : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE0.stayPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if stayMask witL0 c then 1 else 0 := by decide
  have h0f : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE0.fwdPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if fwdMask witL0 c then 1 else 0 := by decide
  have h0b : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE0.bwdPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if bwdMask witL0 c then 1 else 0 := by decide
  have h1s : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE1.stayPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if stayMask witL1 c then 1 else 0 := by decide
  have h1f : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE1.fwdPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if fwdMask witL1 c then 1 else 0 := by decide
  have h1b : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE1.bwdPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if bwdMask witL1 c then 1 else 0 := by decide
  have h2s : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE2.stayPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if stayMask witL2 c then 1 else 0 := by decide
  have h2f : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE2.fwdPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if fwdMask witL2 c then 1 else 0 := by decide
  have h2b : ∀ (r : Fin 2) (c : Fin 4),
      ∑ i : Fin 8, (witE2.bwdPt.coeffs i : ZMod 17) *
        ((3 : ZMod 17) ^ (2 * ((5 ^ c.val * 15 ^ r.val) % 16 / 2) + 1)) ^ i.val =
        if bwdMask witL2 c then 1 else 0 := by decide
  exact .cons ⟨rfl, wit_mask_ok _ _ h0s, wit_mask_ok _ _ h0f, wit_mask_ok _ _ h0b⟩
    (.cons ⟨rfl, wit_mask_ok _ _ h1s, wit_mask_ok _ _ h1f, wit_mask_ok _ _ h1b⟩
      (.cons ⟨rfl, wit_mask_ok _ _ h2s, wit_mask_ok _ _ h2f, wit_mask_ok _ _ h2b⟩ .nil))

private theorem wit_hmu17 (u : Fin 2 → Fin 4 → ZMod 17) :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let vBgv : Negacyclic ℤ 8 :=
      BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + (17 : ℤ) • 1
    castPoly (q := 17) vBgv = (batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h17 : (17 : ℤ) • (1 : Negacyclic (ZMod 17) 8) = 0 := by
    rw [show (17 : ℤ) • (1 : Negacyclic (ZMod 17) 8) = (17 : ℕ) • 1 from rfl,
      ← Nat.cast_smul_eq_nsmul (ZMod 17), ZMod.natCast_self, zero_smul]
  simp only [map_add, BFV.castPoly_plainLift, map_zsmul, map_one, h17, add_zero]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 40
    let s : Negacyclic (ZMod q) 8 := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
    let u : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 3, 4], ![5, 6, 7, 8]]
    let π : Fin 4 → Fin 4 := ![2, 0, 3, 1]
    let gF (r : Fin 2) := galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s
    let gB (r : Fin 2) := galoisAutomorph (5 ^ (2 ^ (3 - 1) - 2 ^ r.val)) (Odd.pow odd_five) s
    let rotFwd (r : Fin 2) : KeySwitchKey 8 q 10 :=
      kskEncrypt 4 s (gF r) (fun _ => 1) (fun _ => (17 : ℤ) • 1)
    let rotBwd (r : Fin 2) : KeySwitchKey 8 q 10 :=
      kskEncrypt 4 s (gB r) (fun _ => 1) (fun _ => (17 : ℤ) • 1)
    let rotFwdB (r : Fin 2) : KeySwitchKey 8 q 10 :=
      kskEncrypt 4 s (gF r) (fun _ => 1) (fun _ => 1)
    let rotBwdB (r : Fin 2) : KeySwitchKey 8 q 10 :=
      kskEncrypt 4 s (gB r) (fun _ => 1) (fun _ => 1)
    let vBgv : Negacyclic ℤ 8 :=
      BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + (17 : ℤ) • 1
    let ctBgv : Ciphertext 8 q := ⟨1, castPoly vBgv + s⟩
    let ctBfv : Ciphertext 8 q :=
      ⟨1, castPoly ((BFV.delta q 17 : ℤ) •
        BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + 1) + s⟩
    (¬ ∃ c : Fin 4, ∀ i : Fin 4, π i = i + c) ∧ (galoisAutomorph 5 odd_five s ≠ s) ∧
    (∀ row : Fin 2, ∀ col : Fin 4,
      batchEquiv (m := 3) (by decide) 3 wit_hprim17
        (BGV.decrypt 17 s (homBenesPerm 4 rotFwd rotBwd [witE0, witE1, witE2] ctBgv)) row col =
        u row (π col)) ∧
    (∀ row : Fin 2, ∀ col : Fin 4,
      batchEquiv (m := 3) (by decide) 3 wit_hprim17
        (BFV.decrypt 17 s (homBenesPerm 4 rotFwdB rotBwdB [witE0, witE1, witE2] ctBfv)) row col =
        u row (π col)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let q := 2 ^ 40
  let s : Negacyclic (ZMod q) 8 := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
  let u : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 3, 4], ![5, 6, 7, 8]]
  let e1 : Fin 10 → Negacyclic ℤ 8 := fun _ => 1
  let eT : Fin 10 → Negacyclic ℤ 8 := fun _ => (17 : ℤ) • 1
  let gF (r : Fin 2) := galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s
  let gB (r : Fin 2) := galoisAutomorph (5 ^ (2 ^ (3 - 1) - 2 ^ r.val)) (Odd.pow odd_five) s
  let vBgv : Negacyclic ℤ 8 :=
    BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + (17 : ℤ) • 1
  have hmask : ∀ E ∈ ([witE0, witE1, witE2] : List (BenesEncodedLayer 3)),
      (∀ i, |E.stayPt.coeffs i| ≤ (8 : ℕ)) ∧ (∀ i, |E.fwdPt.coeffs i| ≤ (8 : ℕ)) ∧
        (∀ i, |E.bwdPt.coeffs i| ≤ (8 : ℕ)) := fun E hE => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hbv : ∀ i : Fin 8, |vBgv.coeffs i| ≤ (33 : ℕ) := fun i =>
    (Negacyclic.abs_add_coeffs_le (BFV.abs_plainLift_le _)
      (BGV.abs_natSmul_coeffs_le Negacyclic.abs_one_coeffs_le (t := 17)) i).trans (by decide)
  have hnc : ¬ ∃ c : Fin 4, ∀ i : Fin 4, (![2, 0, 3, 1] : Fin 4 → Fin 4) i = i + c := by decide
  have hns : galoisAutomorph 5 odd_five s ≠ s := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod q) 8 => p.coeffs ⟨1, by decide⟩) h
    have hs1 : s.coeffs ⟨1, by decide⟩ = 1 := rfl
    have hg1 : (galoisAutomorph 5 odd_five s).coeffs ⟨1, by decide⟩ = 0 := by
      rw [galoisAutomorph_apply, Negacyclic.coeffs_sum, Finset.sum_apply, Fin.sum_univ_eight]
      simp [s]
    have h01 : (0 : ZMod (2 ^ 40)) = 1 := hg1.symm.trans (h1.trans hs1)
    have : Fact (1 < 2 ^ 40) := ⟨by norm_num⟩
    exact zero_ne_one h01
  refine ⟨hnc, hns, fun row col => ?_, fun row col => ?_⟩
  · have h := bgv_batchEquiv_decrypt_homBenesPerm (m := 3) (t := 17) (q := q) (b := 4) (ℓ := 10)
      (B_ksk := 1) (B_d := 8) (B_v := 33) (by decide) 3 wit_hprim17 [witL0, witL1, witL2]
      [witE0, witE1, witE2] wit_hrel17 (fun _ => by norm_num) s
      (fun r => kskEncrypt 4 s (gF r) (fun _ => 1) eT)
      (fun r => kskEncrypt 4 s (gB r) (fun _ => 1) eT)
      (fun E _ => ⟨e1, isKSK_kskEncrypt 4 s (gF E.bit) (fun _ => 1) eT,
        fun _ => Negacyclic.abs_one_coeffs_le⟩)
      (fun E _ => ⟨e1, isKSK_kskEncrypt 4 s (gB E.bit) (fun _ => 1) eT,
        fun _ => Negacyclic.abs_one_coeffs_le⟩)
      hmask ⟨1, castPoly vBgv + s⟩ vBgv u (by simp [Ciphertext.phase]) (wit_hmu17 u) hbv
      (by simp only [q, List.length_cons, List.length_nil, benesKsBound]; norm_num) row col
    rw [h]
    fin_cases col <;> rfl
  · let ctBfv : Ciphertext 8 q := ⟨1, castPoly ((BFV.delta q 17 : ℤ) •
      BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + 1) + s⟩
    have h := bfv_batchEquiv_decrypt_homBenesPerm (m := 3) (t := 17) (q := q) (b := 4) (ℓ := 10)
      (B_ksk := 1) (B_d := 8) (B_v := 1) (by decide) 3 wit_hprim17 [witL0, witL1, witL2]
      [witE0, witE1, witE2] wit_hrel17 (fun _ => by norm_num) s
      (fun r => kskEncrypt 4 s (gF r) (fun _ => 1) e1)
      (fun r => kskEncrypt 4 s (gB r) (fun _ => 1) e1)
      (fun E _ => ⟨e1, isKSK_kskEncrypt 4 s (gF E.bit) (fun _ => 1) e1,
        fun _ => Negacyclic.abs_one_coeffs_le⟩)
      (fun E _ => ⟨e1, isKSK_kskEncrypt 4 s (gB E.bit) (fun _ => 1) e1,
        fun _ => Negacyclic.abs_one_coeffs_le⟩)
      hmask ctBfv u 1 (by simp [ctBfv, Ciphertext.phase]) Negacyclic.abs_one_coeffs_le
      (by simp only [q, List.length_cons, List.length_nil, benesKsBound]; norm_num) row col
    rw [h]
    fin_cases col <;> rfl

-- W1b: Instantiation of the ciphertext-oblivious `exists_homBenesPerm_bgv_decrypt` at
-- `m = 3, t = 17, ℓ = 11, q = 2 ^ 44` (`B_d = 16`, non-Galois-fixed secret `s = X`).
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let u : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 3, 4], ![5, 6, 7, 8]]
    let π : Fin 4 → Fin 4 := ![2, 0, 3, 1]
    let vBgv : Negacyclic ℤ 8 :=
      BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + (17 : ℤ) • 1
    let sH : Negacyclic (ZMod (2 ^ 44)) 8 := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
    let gFH (r : Fin 2) := galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) sH
    let gBH (r : Fin 2) :=
      galoisAutomorph (5 ^ (2 ^ (3 - 1) - 2 ^ r.val)) (Odd.pow odd_five) sH
    ∃ enc : List (BenesEncodedLayer 3), enc.length = 3 ∧
      ∀ row : Fin 2, ∀ col : Fin 4,
        batchEquiv (m := 3) (by decide) 3 wit_hprim17
          (BGV.decrypt 17 sH (homBenesPerm 4
            (fun r => kskEncrypt 4 sH (gFH r) (fun _ => 1) (fun _ : Fin 11 => (17 : ℤ) • 1))
            (fun r => kskEncrypt 4 sH (gBH r) (fun _ => 1) (fun _ : Fin 11 => (17 : ℤ) • 1))
            enc ⟨1, castPoly vBgv + sH⟩)) row col = u row (π col) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let u : Fin 2 → Fin 4 → ZMod 17 := ![![1, 2, 3, 4], ![5, 6, 7, 8]]
  let vBgv : Negacyclic ℤ 8 :=
    BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 wit_hprim17).symm u) + (17 : ℤ) • 1
  have hbv : ∀ i : Fin 8, |vBgv.coeffs i| ≤ (33 : ℕ) := fun i =>
    (Negacyclic.abs_add_coeffs_le (BFV.abs_plainLift_le _)
      (BGV.abs_natSmul_coeffs_le Negacyclic.abs_one_coeffs_le (t := 17)) i).trans (by decide)
  let πE : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
  obtain ⟨enc, hlen, heval⟩ := exists_homBenesPerm_bgv_decrypt (m := 3) (t := 17)
    (by decide) 3 wit_hprim17 πE
  refine ⟨enc, hlen, fun row col => ?_⟩
  let sH : Negacyclic (ZMod (2 ^ 44)) 8 := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
  let e1H : Fin 11 → Negacyclic ℤ 8 := fun _ => 1
  let eTH : Fin 11 → Negacyclic ℤ 8 := fun _ => (17 : ℤ) • 1
  exact heval (q := 2 ^ 44) (b := 4) (ℓ := 11) (B_ksk := 1) (B_v := 33) (fun _ => by norm_num) sH
    (fun r => kskEncrypt 4 sH (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) sH)
      (fun _ => 1) eTH)
    (fun r => kskEncrypt 4 sH
      (galoisAutomorph (5 ^ (2 ^ (3 - 1) - 2 ^ r.val)) (Odd.pow odd_five) sH) (fun _ => 1) eTH)
    (fun _ => ⟨e1H, isKSK_kskEncrypt 4 sH _ (fun _ => 1) eTH,
      fun _ => Negacyclic.abs_one_coeffs_le⟩)
    (fun _ => ⟨e1H, isKSK_kskEncrypt 4 sH _ (fun _ => 1) eTH,
      fun _ => Negacyclic.abs_one_coeffs_le⟩)
    ⟨1, castPoly vBgv + sH⟩ vBgv u (by simp [Ciphertext.phase]) (wit_hmu17 u) hbv
    (by simp only [benesKsBound]; norm_num) row col

-- W2: Boundary witnesses at `m = 1, k = 0` (`layers = []`, `0` key switches with arbitrary
-- unbounded keys and `q = 0`) and `m = 2, k = 1` (single swap layer on `2` columns).
private example :
    let ct0 : Ciphertext (2 ^ 1) 0 := ⟨0, 0⟩
    let k0 : Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := Fin.elim0
    (∃ e_ks : Negacyclic ℤ (2 ^ 1),
      (homBenesPerm (m := 1) 0 k0 k0 [] ct0).phase 0 = castPoly ((0 : Negacyclic ℤ 2) +
        (17 : ℤ) • e_ks) ∧ ∀ i, |e_ks.coeffs i| ≤ 0) ∧
    (let L : BenesLayer 1 := ⟨0, fun _ => true⟩
     benesLayerEval L (![10, 20] : Fin 2 → ℕ) = ![20, 10]) := by
  refine ⟨?_, by decide⟩
  simpa [benesPermPoly, benesKsBound] using
    homBenesPerm_phase_and_noise_le (m := 1) (q := 0) (b := 0) (ℓ := 0) (η := 17)
      (B_ksk := 1000) (B_d := 1000) [] (fun h => (h rfl).elim) (fun h => (h rfl).elim) 0
      Fin.elim0 Fin.elim0 (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim) ⟨0, 0⟩ 0 (by simp [Ciphertext.phase])

end Cslib.Crypto.RLWE.SlotBatching
