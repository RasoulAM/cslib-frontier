/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact In-Ciphertext Packed SIMD Bitonic Sorting in BGV and BFV

Formalizes oblivious packed-slot Batcher bitonic sorting over a single BGV or BFV ciphertext
holding `2 × 2 ^ (m - 1)` elements of `ZMod t` (for prime `t` with primitive `2 * 2 ^ m`-th root
`ζ : ZMod t`), sorting both hypercube rows simultaneously into exact sorted order under
`SlotBatching.batchEquiv`:

1. **Partner pairing via Galois rotations and centered CRT masks**: at layer exponent `e < m - 1`
   (`h = 2 ^ (m - 1)` columns per row), `partnerCt` rotates the packed ciphertext forward by
   `2 ^ e` and backward by `h - 2 ^ e` using `RLWE.rotStep` and combines them with centered
   `centerLiftPoly`-encoded `{0, 1}` CRT masks (`‖mask‖_∞ ≤ t / 2`), placing slot
   `(row, BitonicSort.partner e col)` into slot `(row, col)` using `2 * (m - 1)` rotation keys
   total (`0` keys when `m = 1`).
2. **Single compare-and-exchange stage**: `slotBitonicStageBGV` / `slotBitonicStageBFV` invoke
   exact `BGV.bgvLt` / `BFV.bfvLt` once per layer, flip the indicator according to each slot's
   bitonic direction (`BitonicSort.dirFn`) using centered `{0, 1}` and `{-1, 1}` CRT masks, and
   swap via `BGV.bgvSelect` / `BFV.bfvSelect`. Half-range values `(u row col).val ≤ (t - 1) / 2`
   are preserved across every stage.
3. **Full bitonic sorting network**: `slotBitonicSortBGV` / `slotBitonicSortBFV` iterate the
   `BitonicSort.numBitonicLayers (m - 1)` layers of `BitonicSort.schedule (m - 1)` with
   `RLWE.materializeCiphertext` after every intermediate operation, prove worst-case `ℓ_∞` noise
   bounds (`slotBitonicSortBGVNoise` / `slotBitonicSortBFVNoise`), and connect directly to
   `Cslib.BitonicSort.cmpRun_schedule`, `Cslib.BitonicSort.sort_sorted`, and
   `Cslib.BitonicSort.sort_perm` to yield exact decryption, `Monotone`/`Antitone`, and `List.Perm`
   theorems for both rows in one ciphertext.

## Scope

All bounds are deterministic worst-case `ℓ_∞` coefficient noise bounds over single-modulus BGV
(`BGV.Basic`, `BGV.Compare`) and scale-invariant BFV (`BFV`, `BFV.Compare`) without modulus
switching between layers. All key, modulus, secret, and half-range (`hrng`) hypotheses in the
full-network theorems are guarded on `1 < m →`; at `m = 1` the schedule is empty and both sorters
return the input ciphertext unchanged (including at `q = 0` with zero keys in the phase/noise
theorems and in both `*_sorted` corollaries, where `hph`, `hmu` in BGV, `hv`, and `hdec` are also
guarded on `1 < m →` since `Fin (2 ^ 1 / 2)` is a subsingleton). The four decryption/permutation
theorems still require `hph`, `hmu` (BGV), `hv`, and `hdec` at `m = 1` to recover the single slot
value. For `1 < m`, `slotBitonicSort{BGV,BFV}_phase_and_noise_le` restrict both rows to the
half-range `(u row col).val ≤ (t - 1) / 2` required by `bgvLt` / `bfvLt`, whereas the four
single-row exact-sort and sortedness theorems
(`{bgv,bfv}_batchEquiv_decrypt_slotBitonicSort{,_sorted}`) require half-range only on the queried
`row`, and the two permutation theorems (`{bgv,bfv}_batchEquiv_decrypt_slotBitonicSort_perm`)
require no half-range assumption at all (since for odd prime `t`, `ltPoly` induces a
disjoint-transposition swap layer on any pair of distinct slot values). Closed non-degenerate
`t = 17` witnesses live in
`CslibFrontierTests.Crypto.BGV` (`m = 3`) and `CslibFrontierTests.Crypto.BFV` (`m = 2`).
Probabilistic noise models, RNS scaling, bootstrapping between layers, and sorting across the two
hypercube rows are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.slotMaskPoly`: computable centered `centerLiftPoly`-lifted CRT
  mask polynomial (`‖·‖_∞ ≤ t / 2`) replicating a column predicate across both rows.
* `Cslib.Crypto.RLWE.SlotBatching.wantMinBit`: per-slot `min`/`max` selection predicate matching
  `Cslib.BitonicSort.dirFn`.
* `Cslib.Crypto.RLWE.SlotBatching.partnerCt`,
  `Cslib.Crypto.RLWE.SlotBatching.partnerCtBGVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBGVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBGVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGVNoise`: computable partner pairing, BGV
  compare-and-exchange stage, layer runner, full sorting network, and `ℕ`-valued noise bounds.
* `Cslib.Crypto.RLWE.SlotBatching.partnerCtBFVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBFV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBFVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBFV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBFVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFVNoise`: computable BFV counterparts tracking
  the `(q % t)` remainder-wrap terms.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGV_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotBitonicSort`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotBitonicSort_sorted`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotBitonicSort_perm`: BGV phase/noise
  invariant, exact agreement with `Cslib.BitonicSort.sort`, `Monotone`/`Antitone` order, and
  unconditional `List.Perm` preservation across both rows.
* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFV_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotBitonicSort`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotBitonicSort_sorted`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotBitonicSort_perm`: BFV counterparts.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Spring Joint
  Computer Conference, pp. 307–314, 1968.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  Article 13, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.BitonicSort Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.FiniteFieldCompare

/-! ### 1. Centered CRT Slot Masks and Partner Pairing -/

/-- Computable centered integer polynomial (`‖·‖_∞ ≤ t / 2`) encoding the column-indexed slot
vector `f` identically across both hypercube rows via `batchEquiv.symm` and `centerLiftPoly`. -/
@[expose] def slotMaskPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (f : Fin (2 ^ m / 2) → ZMod t) :
    Negacyclic ℤ (2 ^ m) :=
  centerLiftPoly ((batchEquiv hm ζ hprim).symm fun _ col => f col)

/-- Column-indexed `ℕ → ZMod t` view of row `row` of a slot matrix, padded with `0` outside
`2 ^ m / 2`. -/
private def slotRowFn {m t : ℕ} (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2)
    (w : ℕ) : ZMod t :=
  if hw : w < 2 ^ m / 2 then u row ⟨w, hw⟩ else 0

/-- Per-slot selector predicate: `true` when column `col` keeps the minimum of its pair in layer
`(d, e)` of a `2 ^ (m - 1)`-column bitonic network with top-level direction `asc`. -/
@[expose] def wantMinBit (m d e : ℕ) (asc : Bool) (col : ℕ) : Bool :=
  col.testBit e == !dirFn (m - 1) asc d col

private theorem partner_lt_halfDim {m e : ℕ} (hm : 1 ≤ m) (he : e < m - 1)
    (col : Fin (2 ^ m / 2)) : partner e col.val < 2 ^ m / 2 :=
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  Nat.lt_of_lt_of_eq (partner_lt he (Nat.lt_of_lt_of_eq col.isLt hh)) hh.symm

private theorem castPoly_slotMaskPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (f : Fin (2 ^ m / 2) → ZMod t) :
    castPoly (q := t) (slotMaskPoly hm ζ hprim f) =
      (batchEquiv hm ζ hprim).symm fun _ col => f col := by
  simp only [slotMaskPoly, castPoly_centerLiftPoly]

private theorem abs_slotMaskPoly_le {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (f : Fin (2 ^ m / 2) → ZMod t) (i : Fin (2 ^ m)) :
    |(slotMaskPoly hm ζ hprim f).coeffs i| ≤ ((t / 2 : ℕ) : ℤ) :=
  abs_centerLiftPoly_le _ i

private theorem map_slotMaskPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (f : Fin (2 ^ m / 2) → ZMod t)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (castPoly (q := t) (slotMaskPoly hm ζ hprim f)) row col = f col := by
  rw [castPoly_slotMaskPoly, RingEquiv.apply_symm_apply]

private theorem rotCol_partner_fwd {m e : ℕ} (hm : 1 ≤ m) (he : e < m - 1)
    (col : Fin (2 ^ m / 2)) (hb : col.val.testBit e = false) :
    (rotCol (2 ^ e) col).val = partner e col.val := by
  have hlt := partner_lt_halfDim hm he col
  rw [rotCol_val, show col.val + 2 ^ e = partner e col.val by simp [partner, hb],
    Nat.mod_eq_of_lt hlt]

private theorem rotCol_partner_bwd {m e : ℕ} (hm : 1 ≤ m) (he : e < m - 1)
    (col : Fin (2 ^ m / 2)) (hb : col.val.testBit e = true) :
    (rotCol (2 ^ (m - 1) - 2 ^ e) col).val = partner e col.val := by
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  have hge : 2 ^ e ≤ col.val := Nat.ge_two_pow_of_testBit hb
  have hpe : 2 ^ e < 2 ^ (m - 1) := Nat.pow_lt_pow_right one_lt_two he
  have hcol : col.val < 2 ^ (m - 1) := Nat.lt_of_lt_of_eq col.isLt hh
  rw [rotCol_val, congrArg ((col.val + (2 ^ (m - 1) - 2 ^ e)) % ·) hh,
    show col.val + (2 ^ (m - 1) - 2 ^ e) = (col.val - 2 ^ e) + 2 ^ (m - 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hcol)]
  simp [partner, hb]

private theorem partner_mask_eq {m t e : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (he : e < m - 1)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    castPoly (q := t) (slotMaskPoly hm ζ hprim fun col => if col.val.testBit e then 0 else 1) *
        galoisAutomorph (5 ^ (2 ^ e)) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u) +
      castPoly (q := t) (slotMaskPoly hm ζ hprim fun col => if col.val.testBit e then 1 else 0) *
        galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ e)) (Odd.pow odd_five)
          ((batchEquiv hm ζ hprim).symm u) =
      (batchEquiv hm ζ hprim).symm fun row col =>
        u row ⟨partner e col.val, partner_lt_halfDim hm he col⟩ := by
  apply (batchEquiv hm ζ hprim).injective
  ext row col
  simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply, map_slotMaskPoly,
    batchEquiv_galois_five_pow, RingEquiv.apply_symm_apply]
  cases hbt : col.val.testBit e
  · have hrf : rotCol (2 ^ e) col = ⟨partner e col.val, partner_lt_halfDim hm he col⟩ :=
      Fin.ext (rotCol_partner_fwd hm he col hbt)
    simp [hrf]
  · have hrb : rotCol (2 ^ (m - 1) - 2 ^ e) col =
        ⟨partner e col.val, partner_lt_halfDim hm he col⟩ :=
      Fin.ext (rotCol_partner_bwd hm he col hbt)
    simp [hrb]

private theorem testBit_low_eq_of_lt {d e w : ℕ} (hd : e < d) :
    (low e w).testBit d = w.testBit d := by
  unfold low
  split_ifs with hbt
  · rw [Nat.testBit_sub_two_pow hbt, decide_eq_true hd.ne', Bool.and_true]
  · rfl

private theorem swapLayer_val_eq_minmax {m t d e : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (he : e < m - 1) (hd : e < d) (asc : Bool) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let w := col.val
    let p := partner e w
    let hp : p < 2 ^ m / 2 := partner_lt_halfDim hm he col
    let self := u row col
    let other := u row ⟨p, hp⟩
    swapLayer e (cmpFlag ZMod.val (dirFn (m - 1) asc) d e (slotRowFn u row))
        (slotRowFn u row) w =
      if wantMinBit m d e asc w then
        if self.val < other.val then self else other
      else
        if self.val < other.val then other else self := by
  intro w p hp self other
  have hdir : dirFn (m - 1) asc d (low e w) = dirFn (m - 1) asc d w := by
    simp only [dirFn, testBit_low_eq_of_lt hd]
  have hself : slotRowFn u row w = self := by simp [slotRowFn, w, col.isLt, self]
  have hoth : slotRowFn u row p = other := by simp [slotRowFn, hp, other]
  have htie : ¬other.val < self.val → ¬self.val < other.val → other = self := fun h1 h2 =>
    ZMod.val_injective t (by omega)
  unfold swapLayer swapSource cmpFlag wantMinBit
  rw [hdir]
  cases hbt : w.testBit e
  · have hlow : low e w = w := by simp [low, hbt]
    have hadd : w + 2 ^ e = p := by simp [p, partner, hbt]
    rw [hlow, show partner e w = p from rfl, hadd]
    cases hdn : dirFn (m - 1) asc d w
    · by_cases h1 : other.val < self.val
      · simp [h1, hself, hoth, not_lt.mpr (le_of_lt h1)]
      · by_cases h2 : self.val < other.val <;> simp [h1, h2, hself, hoth, htie]
    · by_cases h1 : other.val < self.val
      · simp [h1, hself, hoth, not_lt.mpr (le_of_lt h1)]
      · by_cases h2 : self.val < other.val <;> simp [h1, h2, hself, hoth, htie]
  · have hlow : low e w = p := by simp [low, p, partner, hbt]
    have hadd : p + 2 ^ e = w := by
      simp [p, partner, hbt, Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit hbt)]
    rw [hlow, show partner e w = p from rfl, hadd]
    cases hdn : dirFn (m - 1) asc d w <;> by_cases h1 : self.val < other.val <;>
      simp [h1, hself, hoth]

private theorem bgvMulConst_phase_and_noise_le {d t q B_c B : ℕ} (s : Negacyclic (ZMod q) d)
    (c : Negacyclic ℤ d) (hc : ∀ i, |c.coeffs i| ≤ (B_c : ℤ))
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ct.phase s = castPoly v) (hm : castPoly (q := t) v = m)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ)) :
    (Ciphertext.mulConst (castPoly c) ct).phase s = castPoly (c * v) ∧
      castPoly (q := t) (c * v) = castPoly (q := t) c * m ∧
      ∀ i, |(c * v).coeffs i| ≤ ((d * B_c * B : ℕ) : ℤ) :=
  ⟨by rw [Ciphertext.phase_mulConst, hph, ← map_mul], by rw [map_mul, hm], fun i => by
    simpa only [Nat.cast_mul, mul_assoc] using Negacyclic.abs_mul_coeffs_le hc hv i⟩

private theorem bfvMulConst_phase_and_noise_le {d t q B_c B : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (c : Negacyclic ℤ d) (hc : ∀ i, |c.coeffs i| ≤ (B_c : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : BFV.PhaseRel t s ct (BFV.plainLift m) v) (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ)) :
    ∃ v' : Negacyclic ℤ d,
      BFV.PhaseRel t s (Ciphertext.mulConst (castPoly c) ct)
        (BFV.plainLift (castPoly (q := t) c * m)) v' ∧
      ∀ i, |v'.coeffs i| ≤ ((d * B_c * (B + q % t) : ℕ) : ℤ) := by
  obtain ⟨W, hW⟩ := exists_quot_of_castPoly_eq t (c * BFV.plainLift m)
    (BFV.plainLift (castPoly (q := t) c * m))
    (by rw [map_mul, BFV.castPoly_plainLift, BFV.castPoly_plainLift])
  have hW_bd : ∀ i, |W.coeffs i| ≤ ((d * B_c : ℕ) : ℤ) := fun i => by
    have hlt : |(t : ℤ) * W.coeffs i| < (t : ℤ) * ((d * B_c + 1 : ℕ) : ℤ) := by
      rw [quot_coeff_eq hW i]
      refine lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add
        (Negacyclic.abs_mul_coeffs_le hc (BFV.abs_plainLift_le m) i)
        (BFV.abs_plainLift_le _ i))) ?_
      have hnat := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (NeZero.pos t) one_pos)
        (Nat.succ_pos (d * B_c))
      exact_mod_cast (by linarith : d * B_c * (t - 1) + (t - 1) < t * (d * B_c + 1))
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr (NeZero.pos t))] at hlt
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg t)
    omega
  refine ⟨c * v - ((q % t : ℕ) : ℤ) • W, ?_, fun i => ?_⟩
  · rw [BFV.PhaseRel, Ciphertext.phase_mulConst, hph, ← map_mul, mul_add, mul_smul_comm, hW,
      smul_add, add_right_comm, map_add, BFV.castPoly_delta_mul_t]
    simp only [map_add, map_sub]
    abel
  · have h1 := (abs_sub ((c * v).coeffs i) (((q % t : ℕ) : ℤ) * W.coeffs i)).trans_eq
      (by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)])
    have hcv := Negacyclic.abs_mul_coeffs_le hc hv i
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_mul, Nat.cast_add] at hcv hW_bd ⊢
    nlinarith [h1, hcv, hW_bd i, Int.natCast_nonneg (q % t)]

/-- Pair each slot `(row, col)` of a packed BGV or BFV ciphertext with its bitonic partner
`(row, BitonicSort.partner e col)` using two rotations and centered CRT masks. -/
@[expose] def partnerCt {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ)
    (kFwd kBwd : KeySwitchKey (2 ^ m) q ℓ) (e : ℕ) (ct : Ciphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q :=
  let ctF := rotStep b ℓ (2 ^ e) kFwd ct
  let ctB := rotStep b ℓ (2 ^ (m - 1) - 2 ^ e) kBwd ct
  let mF := materializePoly (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
    if col.val.testBit e then 0 else 1))
  let mB := materializePoly (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
    if col.val.testBit e then 1 else 0))
  materializeCiphertext (Ciphertext.mulConst mF ctF + Ciphertext.mulConst mB ctB)

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `partnerCt` in BGV. -/
@[expose] def partnerCtBGVNoise (m t b ℓ B_ksk B : ℕ) : ℕ :=
  let B_rot := B + t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)
  2 * (2 ^ m * (t / 2) * B_rot)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `partnerCt` in BFV. -/
@[expose] def partnerCtBFVNoise (m t q b ℓ B_ksk B : ℕ) : ℕ :=
  let B_rot := B + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk + q % t
  2 * (2 ^ m * (t / 2) * (B_rot + q % t)) + q % t

private theorem partnerCtBGV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B e : ℕ)
    (he : e < m - 1) (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (kF kB : KeySwitchKey (2 ^ m) q ℓ)
    (eF eB : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkF : IsKSK b s (galoisAutomorph (5 ^ (2 ^ e)) (Odd.pow odd_five) s) kF
      fun j => (t : ℤ) • eF j)
    (hkB : IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ e)) (Odd.pow odd_five) s) kB
      fun j => (t : ℤ) • eB j)
    (heF : ∀ j i, |(eF j).coeffs i| ≤ B_ksk) (heB : ∀ j i, |(eB j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ)) :
    let uP : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun row col =>
      u row ⟨partner e col.val, partner_lt_halfDim hm he col⟩
    ∃ vP : Negacyclic ℤ (2 ^ m),
      (partnerCt hm ζ hprim b ℓ kF kB e ct).phase s = castPoly vP ∧
      castPoly (q := t) vP = (batchEquiv hm ζ hprim).symm uP ∧
      ∀ i, |vP.coeffs i| ≤ (partnerCtBGVNoise m t b ℓ B_ksk B : ℤ) := by
  intro uP
  obtain ⟨ef, hpf, hef⟩ := rotStep_phase_and_noise_le (η := t) (2 ^ e) (fun _ => hq_pos)
    (fun _ => hq) s kF ct v hph (fun _ => ⟨eF, hkF, heF⟩)
  obtain ⟨eb, hpb, heb⟩ := rotStep_phase_and_noise_le (η := t) (2 ^ (m - 1) - 2 ^ e)
    (fun _ => hq_pos) (fun _ => hq) s kB ct v hph (fun _ => ⟨eB, hkB, heB⟩)
  simp only [(Nat.two_pow_pos e).ne',
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right one_lt_two he), ↓reduceIte] at hef heb
  have hrot_bd (r : ℕ) (p : Negacyclic ℤ (2 ^ m))
      (hp : ∀ i, |p.coeffs i| ≤ ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ)) (i : Fin (2 ^ m)) :
      |(galoisAutomorph (5 ^ r) (Odd.pow odd_five) v + (t : ℤ) • p).coeffs i| ≤
        ((B + t * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) :=
    (Negacyclic.abs_add_coeffs_le (abs_galoisAutomorph_le (Odd.pow odd_five)
      ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) hv)
      (BGV.abs_natSmul_coeffs_le hp (t := t)) i).trans_eq
      (by simp [Nat.cast_add, Nat.cast_mul])
  have hcm (p : Negacyclic ℤ (2 ^ m)) (r : ℕ) :
      castPoly (q := t) (galoisAutomorph (5 ^ r) (Odd.pow odd_five) v + (t : ℤ) • p) =
        galoisAutomorph (5 ^ r) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u) := by
    rw [map_add, BGV.castPoly_smul_nat, CharP.cast_eq_zero, zero_smul, add_zero,
      mapPoly_galoisAutomorph, hmu]
  obtain ⟨hf_ph, hf_m, hf_bd⟩ := bgvMulConst_phase_and_noise_le s _
    (abs_slotMaskPoly_le hm ζ hprim _) _ _ _ hpf (hcm ef _) (hrot_bd _ ef hef)
  obtain ⟨hb_ph, hb_m, hb_bd⟩ := bgvMulConst_phase_and_noise_le s _
    (abs_slotMaskPoly_le hm ζ hprim _) _ _ _ hpb (hcm eb _) (hrot_bd _ eb heb)
  refine ⟨_, by rw [partnerCt, materializeCiphertext_eq, materializePoly_eq, materializePoly_eq,
    Ciphertext.phase_add, hf_ph, hb_ph, map_add], by
    rw [map_add, hf_m, hb_m]
    exact partner_mask_eq hm ζ hprim he u, fun i =>
    (Negacyclic.abs_add_coeffs_le hf_bd hb_bd i).trans_eq
      (by simp [partnerCtBGVNoise, two_mul])⟩

private theorem partnerCtBFV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B e : ℕ)
    (he : e < m - 1) (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (kF kB : KeySwitchKey (2 ^ m) q ℓ)
    (eF eB : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkF : IsKSK b s (galoisAutomorph (5 ^ (2 ^ e)) (Odd.pow odd_five) s) kF eF)
    (hkB : IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ e)) (Odd.pow odd_five) s) kB eB)
    (heF : ∀ j i, |(eF j).coeffs i| ≤ B_ksk) (heB : ∀ j i, |(eB j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : BFV.PhaseRel t s ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ)) :
    let uP : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun row col =>
      u row ⟨partner e col.val, partner_lt_halfDim hm he col⟩
    ∃ vP : Negacyclic ℤ (2 ^ m),
      BFV.PhaseRel t s (partnerCt hm ζ hprim b ℓ kF kB e ct)
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm uP)) vP ∧
      ∀ i, |vP.coeffs i| ≤ (partnerCtBFVNoise m t q b ℓ B_ksk B : ℤ) := by
  intro uP
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcop (n : ℕ) := (Nat.coprime_two_right.mpr (Odd.pow (n := n) odd_five)).pow_right m
  obtain ⟨vf, hpf, hvf⟩ := BFV.automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B hq (5 ^ (2 ^ e))
    (Odd.pow odd_five) (hcop _) s kF eF hkF heF ct _ v hph hv
  obtain ⟨vb, hpb, hvb⟩ := BFV.automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B hq
    (5 ^ (2 ^ (m - 1) - 2 ^ e)) (Odd.pow odd_five) (hcop _) s kB eB hkB heB ct _ v hph hv
  rw [← rotStep_of_ne_zero b ℓ (Nat.two_pow_pos e).ne'] at hpf
  rw [← rotStep_of_ne_zero b ℓ (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right one_lt_two he))] at hpb
  obtain ⟨vfm, hpfm, hvfm⟩ := bfvMulConst_phase_and_noise_le s
    (slotMaskPoly hm ζ hprim fun col => if col.val.testBit e then 0 else 1)
    (abs_slotMaskPoly_le hm ζ hprim _) _ _ vf hpf hvf
  obtain ⟨vbm, hpbm, hvbm⟩ := bfvMulConst_phase_and_noise_le s
    (slotMaskPoly hm ζ hprim fun col => if col.val.testBit e then 1 else 0)
    (abs_slotMaskPoly_le hm ζ hprim _) _ _ vb hpb hvb
  obtain ⟨hadd, hbd⟩ := BFV.phase_add_noise_le s _ _ _ _ vfm vbm hpfm hpbm hvfm hvbm
  refine ⟨_, ?_, fun i => (hbd i).trans_eq (by
    dsimp only [partnerCtBFVNoise]
    push_cast
    ring)⟩
  rw [partnerCt, materializeCiphertext_eq, materializePoly_eq, materializePoly_eq]
  rwa [partner_mask_eq hm ζ hprim he u] at hadd

/-! ### 2. Single Bitonic Compare-and-Exchange Stage (BGV and BFV) -/

/-- One oblivious compare-and-exchange stage `(d, e)` in packed BGV. -/
@[expose] def slotBitonicStageBGV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool) (d e : ℕ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if he : e < m - 1 then
    let ctP := partnerCt hm ζ hprim b ℓ (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) e ct
    let cLt := BGV.bgvLt t b ℓ rlk ct ctP
    let minPt := materializePoly (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
      if wantMinBit m d e asc col.val then 1 else 0))
    let signPt := materializePoly (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
      if wantMinBit m d e asc col.val then -1 else 1))
    let sel := materializeCiphertext (⟨0, minPt⟩ + Ciphertext.mulConst signPt cLt)
    BGV.bgvSelect b ℓ rlk sel ctP ct
  else ct

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `slotBitonicStageBGV`. -/
@[expose] def slotBitonicStageBGVNoise (m t b ℓ B_ksk B : ℕ) : ℕ :=
  let B_p := partnerCtBGVNoise m t b ℓ B_ksk B
  let B_lt := BGV.bgvLtNoise (2 ^ m) t b ℓ B_ksk B B_p
  let B_sel := t / 2 + 2 ^ m * (t / 2) * B_lt
  BGV.bgvSelectNoise (2 ^ m) t b ℓ B_ksk B_sel B_p B

/-- One oblivious compare-and-exchange stage `(d, e)` in packed BFV. -/
@[expose] def slotBitonicStageBFV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool) (d e : ℕ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if he : e < m - 1 then
    let ctP := partnerCt hm ζ hprim b ℓ (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) e ct
    let cLt := BFV.bfvLt t b ℓ rlk ct ctP
    let minPt := BFV.trivialCt t (materializePoly (BFV.plainLift ((batchEquiv hm ζ hprim).symm
      fun _ col => if wantMinBit m d e asc col.val then 1 else 0)))
    let signPt := materializePoly (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
      if wantMinBit m d e asc col.val then -1 else 1))
    let sel := materializeCiphertext (minPt + Ciphertext.mulConst signPt cLt)
    BFV.bfvSelect t b ℓ rlk sel ctP ct
  else ct

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `slotBitonicStageBFV`. -/
@[expose] def slotBitonicStageBFVNoise (m t q b ℓ B_ksk B_s B : ℕ) : ℕ :=
  let B_p := partnerCtBFVNoise m t q b ℓ B_ksk B
  let B_lt := BFV.bfvLtNoise (2 ^ m) t q b ℓ B_ksk B_s B B_p
  let B_sel := 2 ^ m * (t / 2) * (B_lt + q % t) + q % t
  BFV.bfvSelectNoise (2 ^ m) t q b ℓ B_ksk B_s B_sel B_p B

private theorem batchEquiv_wantMin_select_row {m t d e : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (he : e < m - 1) (hd : e < d)
    (asc : Bool) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2)
    (hrng : ∀ col, (u row col).val ≤ (t - 1) / 2) (col : Fin (2 ^ m / 2)) :
    let uP : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun r c =>
      u r ⟨partner e c.val, partner_lt_halfDim hm he c⟩
    let selM := (batchEquiv hm ζ hprim).symm (fun _ c =>
        if wantMinBit m d e asc c.val then 1 else 0) +
      castPoly (q := t) (slotMaskPoly hm ζ hprim fun c =>
        if wantMinBit m d e asc c.val then -1 else 1) *
        Polynomial.aeval ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u)
          (ltPoly t)
    batchEquiv hm ζ hprim ((batchEquiv hm ζ hprim).symm u + selM *
        ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u)) row col =
      swapLayer e (cmpFlag ZMod.val (dirFn (m - 1) asc) d e (slotRowFn u row))
        (slotRowFn u row) col.val := by
  intro uP selM
  have hlt : batchEquiv hm ζ hprim (Polynomial.aeval
      ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u) (ltPoly t)) row col =
      if (u row col).val < (uP row col).val then 1 else 0 := by
    rw [show batchEquiv hm ζ hprim (Polynomial.aeval _ _) row col =
        (ltPoly t).eval (batchEquiv hm ζ hprim _ row col) from
      map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
        (batchEquiv hm ζ hprim).toRingHom)) _ _,
      map_sub, Pi.sub_apply, Pi.sub_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      eval_ltPoly_sub_eq_ite (hrng col) (hrng _)]
  rw [swapLayer_val_eq_minmax hm he hd asc u row col]
  simp only [selM, map_add, map_mul, map_sub, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
    map_slotMaskPoly, hlt, RingEquiv.apply_symm_apply]
  cases wantMinBit m d e asc col.val <;> split_ifs <;> simp [uP]

private theorem eval_ltPoly_eq_ite {t : ℕ} [Fact t.Prime] (ht2 : t ≠ 2) (x : ZMod t) :
    (ltPoly t).eval x = if x ≠ 0 ∧ x.val ≤ (t - 1) / 2 then 1 else 0 := by
  by_cases hle : x.val ≤ (t - 1) / 2
  · have h := eval_ltPoly_sub_eq_ite (a := (0 : ZMod t)) (b := x) (by simp) hle
    rw [sub_zero, ZMod.val_zero] at h
    by_cases h0 : x = 0
    · simpa only [h0, ZMod.val_zero, lt_self_iff_false, ne_eq, not_true_eq_false, false_and,
        ↓reduceIte] using h
    · have hpos : 0 < x.val := Nat.pos_of_ne_zero fun hv =>
        h0 (ZMod.val_injective t (by simpa using hv))
      simpa only [h0, hle, hpos, ne_eq, not_false_eq_true, and_self, ↓reduceIte] using h
  · have ⟨rk, hrk⟩ : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
    have h0 : x ≠ 0 := fun hx => hle (by simp [hx])
    have he := eval_eqPoly_sub x 0
    simp only [sub_zero, eqPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, h0, ↓reduceIte] at he
    have hpow : x ^ (t - 1) = 1 := (sub_eq_zero.mp he).symm
    have hge : (t + 1) / 2 ≤ x.val := by
      have := (Fact.out : t.Prime).two_le
      omega
    simp only [ltPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, eval_signPoly_neg ht2 hge, hpow,
      neg_add_cancel, mul_zero, hle, and_false, ↓reduceIte]

private theorem batchEquiv_wantMin_select_row_perm {m t d e : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (he : e < m - 1) (hd : e < d)
    (asc : Bool) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2) :
    let uP : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun r c =>
      u r ⟨partner e c.val, partner_lt_halfDim hm he c⟩
    let selM := (batchEquiv hm ζ hprim).symm (fun _ c =>
        if wantMinBit m d e asc c.val then 1 else 0) +
      castPoly (q := t) (slotMaskPoly hm ζ hprim fun c =>
        if wantMinBit m d e asc c.val then -1 else 1) *
        Polynomial.aeval ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u)
          (ltPoly t)
    ∃ flag : ℕ → Bool, ∀ col : Fin (2 ^ m / 2),
      batchEquiv hm ζ hprim ((batchEquiv hm ζ hprim).symm u + selM *
          ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u)) row col =
        swapLayer e flag (slotRowFn u row) col.val := by
  intro uP selM
  have ht2 : t ≠ 2 := ne_two_of_isPrimitiveRoot hprim
  have ⟨rk, hrk⟩ : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  let rawLt (a b : ZMod t) : Bool := decide (b - a ≠ 0 ∧ (b - a).val ≤ (t - 1) / 2)
  refine ⟨fun l => if hl : l < 2 ^ m / 2 then
    wantMinBit m d e asc l != rawLt (u row ⟨l, hl⟩)
      (u row ⟨partner e l, partner_lt_halfDim hm he ⟨l, hl⟩⟩) else false, fun col => ?_⟩
  have hp : partner e col.val < 2 ^ m / 2 := partner_lt_halfDim hm he col
  have hlt : batchEquiv hm ζ hprim (Polynomial.aeval
      ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u) (ltPoly t)) row col =
      if rawLt (u row col) (uP row col) then 1 else 0 := by
    rw [show batchEquiv hm ζ hprim (Polynomial.aeval _ _) row col =
        (ltPoly t).eval (batchEquiv hm ζ hprim _ row col) from
      map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
        (batchEquiv hm ζ hprim).toRingHom)) _ _,
      map_sub, Pi.sub_apply, Pi.sub_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      eval_ltPoly_eq_ite ht2]
    simp only [rawLt, decide_eq_true_eq]
  have hlhs : batchEquiv hm ζ hprim ((batchEquiv hm ζ hprim).symm u + selM *
        ((batchEquiv hm ζ hprim).symm uP - (batchEquiv hm ζ hprim).symm u)) row col =
      if (wantMinBit m d e asc col.val != rawLt (u row col) (uP row col)) then
        u row ⟨partner e col.val, hp⟩ else u row col := by
    simp only [selM, map_add, map_mul, map_sub, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      map_slotMaskPoly, hlt, RingEquiv.apply_symm_apply]
    cases wantMinBit m d e asc col.val <;> cases rawLt (u row col) (uP row col) <;> simp [uP]
  rw [hlhs, swapLayer, swapSource, apply_ite (slotRowFn u row),
    show slotRowFn u row col.val = u row col by simp [slotRowFn, col.isLt],
    show slotRowFn u row (partner e col.val) = u row ⟨partner e col.val, hp⟩ by
      simp [slotRowFn, hp]]
  by_cases hEq : u row col = u row ⟨partner e col.val, hp⟩
  · split_ifs <;> simp [hEq]
  · have hlt_flip : rawLt (u row ⟨partner e col.val, hp⟩) (u row col) =
        !rawLt (u row col) (u row ⟨partner e col.val, hp⟩) := by
      set x : ZMod t := u row ⟨partner e col.val, hp⟩ - u row col
      have hx0 : x ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      have hxv : 1 ≤ x.val := Nat.pos_of_ne_zero fun h => hx0 ((ZMod.val_eq_zero x).mp h)
      have hnv : (-x).val = t - x.val := by simp only [ZMod.neg_val, hx0, ↓reduceIte]
      simp only [rawLt, show u row col - u row ⟨partner e col.val, hp⟩ = -x by ring,
        neg_ne_zero.mpr hx0, ne_eq, not_false_eq_true, true_and, hnv,
        show u row ⟨partner e col.val, hp⟩ - u row col ≠ 0 from hx0]
      change decide (t - x.val ≤ (t - 1) / 2) = !decide (x.val ≤ (t - 1) / 2)
      rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      have := ZMod.val_lt x
      omega
    cases hbt : col.val.testBit e
    · simp only [show low e col.val = col.val by simp [low, hbt], col.isLt, ↓reduceDIte]
      rfl
    · have hlow : low e col.val = partner e col.val := by simp [low, partner, hbt]
      have hwm : wantMinBit m d e asc (partner e col.val) = !wantMinBit m d e asc col.val := by
        simp only [wantMinBit, show (partner e col.val).testBit e = false by
            simp only [partner, hbt, ↓reduceIte, Nat.testBit_sub_two_pow hbt,
              decide_eq_false (not_not.mpr rfl), Bool.and_false],
          hbt, show dirFn (m - 1) asc d (partner e col.val) = dirFn (m - 1) asc d col.val by
            simp only [dirFn, ← hlow, testBit_low_eq_of_lt hd]]
        cases dirFn (m - 1) asc d col.val <;> rfl
      simp only [hlow, hp, ↓reduceDIte,
        show (⟨partner e (partner e col.val), partner_lt_halfDim hm he ⟨partner e col.val, hp⟩⟩
          : Fin (2 ^ m / 2)) = col from Fin.ext (partner_partner e col.val), hwm, hlt_flip]
      cases wantMinBit m d e asc col.val <;> cases rawLt (u row col) (uP row col) <;>
        simp [uP] at *

private theorem slotBitonicStageBGV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B : ℕ) (asc : Bool)
    (d e : ℕ) (he : e < m - 1) (hd : e < d) (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : ∀ r : Fin (m - 1), IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
      (rotFwd r) fun j => (t : ℤ) • eFwd r j)
    (hrotB : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
        (rotBwd r) fun j => (t : ℤ) • eBwd r j)
    (heF : ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk) (heB : ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ)) :
    ∃ (u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v' : Negacyclic ℤ (2 ^ m)),
      (slotBitonicStageBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc d e ct).phase s = castPoly v' ∧
      castPoly (q := t) v' = (batchEquiv hm ζ hprim).symm u' ∧
      (∀ i, |v'.coeffs i| ≤ (slotBitonicStageBGVNoise m t b ℓ B_ksk B : ℤ)) ∧
      (∀ row, (∀ col, (u row col).val ≤ (t - 1) / 2) →
        ∀ col, u' row col =
          swapLayer e (cmpFlag ZMod.val (dirFn (m - 1) asc) d e (slotRowFn u row))
            (slotRowFn u row) col.val) ∧
      (∀ row, ∃ flag : ℕ → Bool, ∀ col,
        u' row col = swapLayer e flag (slotRowFn u row) col.val) := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two (ne_two_of_isPrimitiveRoot hprim)
  obtain ⟨vP, hpP, hmP, hvP⟩ := partnerCtBGV_phase_and_noise_le hm ζ hprim b ℓ B_ksk B e he
    hq_pos hq s (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) (eFwd ⟨e, he⟩) (eBwd ⟨e, he⟩)
    (hrotF ⟨e, he⟩) (hrotB ⟨e, he⟩) (heF ⟨e, he⟩) (heB ⟨e, he⟩) ct u v hph hmu hv
  obtain ⟨vLt, hpLt, hmLt, hvLt⟩ := BGV.bgvLt_phase_and_noise_le hodd b ℓ B_ksk B
    (partnerCtBGVNoise m t b ℓ B_ksk B) s rlk e_rlk ct _ _ _
    (fun _ => ⟨v, hph, hmu, hv⟩) (fun _ => ⟨_, hpP, hmP, hvP⟩)
    (fun _ => hq_pos) (fun _ => hq) (fun _ => hrlk) (fun _ => he_rlk)
  let m0 := slotMaskPoly hm ζ hprim fun col => if wantMinBit m d e asc col.val then 1 else 0
  let m1 := slotMaskPoly hm ζ hprim fun col => if wantMinBit m d e asc col.val then -1 else 1
  obtain ⟨hs_ph, hs_m, hs_bd⟩ := bgvMulConst_phase_and_noise_le s m1
    (abs_slotMaskPoly_le hm ζ hprim _) _ _ _ hpLt hmLt hvLt
  obtain ⟨vOut, hpOut, hmOut, hvOut⟩ := BGV.bgvSelect_phase_and_noise_le b ℓ B_ksk
    (t / 2 + 2 ^ m * (t / 2) * BGV.bgvLtNoise (2 ^ m) t b ℓ B_ksk B
      (partnerCtBGVNoise m t b ℓ B_ksk B))
    (partnerCtBGVNoise m t b ℓ B_ksk B) B hq_pos hq s rlk e_rlk hrlk he_rlk
    (materializeCiphertext (⟨0, materializePoly (castPoly (q := q) m0)⟩ +
      Ciphertext.mulConst (materializePoly (castPoly (q := q) m1))
        (BGV.bgvLt t b ℓ rlk ct (partnerCt hm ζ hprim b ℓ (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) e
          ct))))
    _ ct (m0 + m1 * vLt) _ _ _ _ _
    (by
      rw [materializeCiphertext_eq, materializePoly_eq, materializePoly_eq,
        Ciphertext.phase_add, hs_ph, map_add]
      simp [Ciphertext.phase]) hpP hph rfl hmP hmu
    (fun i => (Negacyclic.abs_add_coeffs_le (abs_slotMaskPoly_le hm ζ hprim _) hs_bd i).trans_eq
      (by simp [Nat.cast_add, Nat.cast_mul, mul_assoc])) hvP hv
  have hsel : castPoly (q := t) (m0 + m1 * vLt) =
      (batchEquiv hm ζ hprim).symm (fun _ col => if wantMinBit m d e asc col.val then 1 else 0) +
      castPoly (q := t) m1 * Polynomial.aeval ((batchEquiv hm ζ hprim).symm
        (fun row col => u row ⟨partner e col.val, partner_lt_halfDim hm he col⟩) -
        (batchEquiv hm ζ hprim).symm u) (ltPoly t) := by
    rw [map_add, castPoly_slotMaskPoly, hs_m]
  refine ⟨batchEquiv hm ζ hprim (castPoly (q := t) vOut), vOut,
    by simpa only [slotBitonicStageBGV, he, ↓reduceDIte] using hpOut,
    (RingEquiv.symm_apply_apply _ _).symm, hvOut,
    fun row hr col => by
      rw [hmOut, hsel]
      exact batchEquiv_wantMin_select_row hm ζ hprim he hd asc u row hr col,
    fun row => by
      obtain ⟨flag, hfl⟩ := batchEquiv_wantMin_select_row_perm hm ζ hprim he hd asc u row
      exact ⟨flag, fun col => by rw [hmOut, hsel]; exact hfl col⟩⟩

private theorem slotBitonicStageBFV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_s B : ℕ) (asc : Bool)
    (d e : ℕ) (he : e < m - 1) (hd : e < d) (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : ∀ r : Fin (m - 1),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotFwd r) (eFwd r))
    (hrotB : ∀ r : Fin (m - 1),
      IsKSK b (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotBwd r) (eBwd r))
    (heF : ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk) (heB : ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : BFV.PhaseRel t (castPoly s) ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ)) :
    ∃ (u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v' : Negacyclic ℤ (2 ^ m)),
      BFV.PhaseRel t (castPoly s)
        (slotBitonicStageBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc d e ct)
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm u')) v' ∧
      (∀ i, |v'.coeffs i| ≤ (slotBitonicStageBFVNoise m t q b ℓ B_ksk B_s B : ℤ)) ∧
      (∀ row, (∀ col, (u row col).val ≤ (t - 1) / 2) →
        ∀ col, u' row col =
          swapLayer e (cmpFlag ZMod.val (dirFn (m - 1) asc) d e (slotRowFn u row))
            (slotRowFn u row) col.val) ∧
      (∀ row, ∃ flag : ℕ → Bool, ∀ col,
        u' row col = swapLayer e flag (slotRowFn u row) col.val) := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two (ne_two_of_isPrimitiveRoot hprim)
  obtain ⟨vP, hpP, hvP⟩ := partnerCtBFV_phase_and_noise_le hm ζ hprim b ℓ B_ksk B e he
    hq_pos hq (castPoly s) (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) (eFwd ⟨e, he⟩) (eBwd ⟨e, he⟩)
    (hrotF ⟨e, he⟩) (hrotB ⟨e, he⟩) (heF ⟨e, he⟩) (heB ⟨e, he⟩) ct u v hph hv
  obtain ⟨vLt, hpLt, hvLt⟩ := BFV.bfvLt_phase_and_noise_le hodd s rlk ct _ _ _ v vP hph hpP hv hvP
    (fun _ => ⟨hq_pos, hq, hs, e_rlk, hrlk, he_rlk⟩)
  obtain ⟨vM, hpM, hvM⟩ := bfvMulConst_phase_and_noise_le (castPoly s)
    (slotMaskPoly hm ζ hprim fun col => if wantMinBit m d e asc col.val then -1 else 1)
    (abs_slotMaskPoly_le hm ζ hprim _) _ _ vLt hpLt hvLt
  obtain ⟨hpSel, hvSel⟩ := BFV.phase_add_noise_le (B₁ := 0) (castPoly s) _ _ _ _ 0 vM
    (BFV.phaseRel_trivialCt (q := q) (t := t) (BFV.plainLift ((batchEquiv hm ζ hprim).symm
      fun _ col => if wantMinBit m d e asc col.val then 1 else 0))) hpM (by simp) hvM
  obtain ⟨vOut, hpOut, hvOut⟩ := BFV.bfvSelect_phase_and_noise_le hq_pos hq s hs rlk e_rlk hrlk
    he_rlk _ _ ct _ _ _ _ _ _ hpSel hpP hph
    (fun i => by simpa only [Int.natCast_emod, Int.natAbs_natCast, zero_add] using hvSel i) hvP hv
  refine ⟨batchEquiv hm ζ hprim _, vOut, ?_, hvOut,
    fun row hr col => batchEquiv_wantMin_select_row hm ζ hprim he hd asc u row hr col,
    fun row => batchEquiv_wantMin_select_row_perm hm ζ hprim he hd asc u row⟩
  rw [RingEquiv.symm_apply_apply]
  simpa only [slotBitonicStageBFV, he, ↓reduceDIte, materializeCiphertext_eq,
    materializePoly_eq] using hpOut

/-! ### 3. Full Bitonic Sorting Network (BGV and BFV) -/

/-- Run a list of bitonic comparator layers on a packed BGV ciphertext. -/
@[expose] def slotBitonicRunBGV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool) :
    List (ℕ × ℕ) → Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q
  | [], ct => ct
  | p :: rest, ct =>
    slotBitonicRunBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc rest
      (slotBitonicStageBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc p.1 p.2 ct)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `k` layers of `slotBitonicStageBGV`. -/
@[expose] def slotBitonicRunBGVNoise (m t b ℓ B_ksk : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | k + 1, B => slotBitonicRunBGVNoise m t b ℓ B_ksk k (slotBitonicStageBGVNoise m t b ℓ B_ksk B)

/-- Full oblivious packed SIMD bitonic sort on a BGV ciphertext (`2 ^ (m - 1)` elements per row,
`numBitonicLayers (m - 1)` comparator layers). -/
@[expose] def slotBitonicSortBGV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  slotBitonicRunBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc (schedule (m - 1)) ct

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `slotBitonicSortBGV`. -/
@[expose] def slotBitonicSortBGVNoise (m t b ℓ B_ksk B : ℕ) : ℕ :=
  slotBitonicRunBGVNoise m t b ℓ B_ksk (numBitonicLayers (m - 1)) B

/-- Run a list of bitonic comparator layers on a packed BFV ciphertext. -/
@[expose] def slotBitonicRunBFV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool) :
    List (ℕ × ℕ) → Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q
  | [], ct => ct
  | p :: rest, ct =>
    slotBitonicRunBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc rest
      (slotBitonicStageBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc p.1 p.2 ct)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `k` layers of `slotBitonicStageBFV`. -/
@[expose] def slotBitonicRunBFVNoise (m t q b ℓ B_ksk B_s : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | k + 1, B => slotBitonicRunBFVNoise m t q b ℓ B_ksk B_s k
      (slotBitonicStageBFVNoise m t q b ℓ B_ksk B_s B)

/-- Full oblivious packed SIMD bitonic sort on a BFV ciphertext (`2 ^ (m - 1)` elements per row,
`numBitonicLayers (m - 1)` comparator layers). -/
@[expose] def slotBitonicSortBFV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  slotBitonicRunBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc (schedule (m - 1)) ct

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `slotBitonicSortBFV`. -/
@[expose] def slotBitonicSortBFVNoise (m t q b ℓ B_ksk B_s B : ℕ) : ℕ :=
  slotBitonicRunBFVNoise m t q b ℓ B_ksk B_s (numBitonicLayers (m - 1)) B

private theorem length_schedule (τ : ℕ) : (schedule τ).length = numBitonicLayers τ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [schedule_succ, List.length_append, ih, mergeLayers, List.length_map,
      List.length_reverse, List.length_range, numBitonicLayers_succ]

private theorem cmpRun_cons_row_eq {m t : ℕ} (hm : 1 ≤ m) (asc : Bool) (p : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) (hrest : ∀ q ∈ rest, q.2 < m - 1)
    (u u1 : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2)
    (hu1 : ∀ col : Fin (2 ^ m / 2),
      u1 row col = swapLayer p.2
        (cmpFlag ZMod.val (dirFn (m - 1) asc) p.1 p.2 (slotRowFn u row))
        (slotRowFn u row) col.val) (col : Fin (2 ^ m / 2)) :
    cmpRun ZMod.val (dirFn (m - 1) asc) rest (slotRowFn u1 row) col.val =
      cmpRun ZMod.val (dirFn (m - 1) asc) (p :: rest) (slotRowFn u row) col.val := by
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  exact cmpRun_congr ZMod.val hrest (fun _ _ _ _ => rfl)
    (fun w hw => by
      have hw' : w < 2 ^ m / 2 := Nat.lt_of_lt_of_eq hw hh.symm
      simpa only [slotRowFn, hw', ↓reduceDIte] using hu1 ⟨w, hw'⟩)
    col.val (Nat.lt_of_lt_of_eq col.isLt hh)

private theorem perm_of_swapLayer {m t e : ℕ} (hm : 1 ≤ m) (he : e < m - 1) (flag : ℕ → Bool)
    (u u1 : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2)
    (hu1 : ∀ col : Fin (2 ^ m / 2), u1 row col = swapLayer e flag (slotRowFn u row) col.val) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    (List.ofFn fun i : Fin (arity (m - 1)) => u1 row (finCongr hh i)).Perm
      (List.ofFn fun i : Fin (arity (m - 1)) => u row (finCongr hh i)) := by
  intro hh
  obtain ⟨π, hπ⟩ := exists_perm_stage (m := m - 1) (sch := [(0, e)]) (by simpa)
    (fun _ => flag) (slotRowFn u row) 1 (by simp)
  let σ : Equiv.Perm (Fin (arity (m - 1))) :=
    (finCongr (arity_eq_two_pow (m - 1))).trans (π.trans (finCongr (arity_eq_two_pow (m - 1))).symm)
  have hfn : (fun i : Fin (arity (m - 1)) => u1 row (finCongr hh i)) =
      (fun i : Fin (arity (m - 1)) => u row (finCongr hh i)) ∘ σ := by
    funext i
    have h1 := hu1 (finCongr hh i)
    have h2 := hπ (finCongr (arity_eq_two_pow (m - 1)) i)
    have hlt : (π (finCongr (arity_eq_two_pow (m - 1)) i)).val < 2 ^ m / 2 :=
      Nat.lt_of_lt_of_eq (π _).isLt (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    rw [h1, show swapLayer e flag (slotRowFn u row) (finCongr hh i).val =
        slotRowFn u row (π (finCongr (arity_eq_two_pow (m - 1)) i)).val from h2]
    simp only [slotRowFn, hlt, ↓reduceDIte, Function.comp_apply, σ]
    exact congrArg (u row) (Fin.ext rfl)
  rw [hfn]
  exact Equiv.Perm.ofFn_comp_perm σ _

private theorem slotBitonicRunBGV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk : ℕ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)) :
    ∀ (sch : List (ℕ × ℕ)) (B : ℕ) (ct : Ciphertext (2 ^ m) q)
      (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m)),
      (∀ p ∈ sch, p.2 < p.1 ∧ p.2 < m - 1) →
      (sch ≠ [] → 0 < q) → (sch ≠ [] → q ≤ 2 ^ (ℓ * b)) →
      (sch ≠ [] → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j) →
      (sch ≠ [] → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk) →
      (sch ≠ [] → ∀ r : Fin (m - 1),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
          fun j => (t : ℤ) • eFwd r j) →
      (sch ≠ [] → ∀ r : Fin (m - 1),
        IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
          (rotBwd r) fun j => (t : ℤ) • eBwd r j) →
      (sch ≠ [] → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk) →
      (sch ≠ [] → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk) →
      ct.phase s = castPoly v →
      castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u →
      (∀ i, |v.coeffs i| ≤ (B : ℤ)) →
      ∃ (u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v' : Negacyclic ℤ (2 ^ m)),
        (slotBitonicRunBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc sch ct).phase s = castPoly v' ∧
        castPoly (q := t) v' = (batchEquiv hm ζ hprim).symm u' ∧
        (∀ i, |v'.coeffs i| ≤ (slotBitonicRunBGVNoise m t b ℓ B_ksk sch.length B : ℤ)) ∧
        (∀ row, (sch ≠ [] → ∀ col, (u row col).val ≤ (t - 1) / 2) →
          ∀ col, u' row col = cmpRun ZMod.val (dirFn (m - 1) asc) sch (slotRowFn u row) col.val) ∧
        (∀ row,
          have hh : arity (m - 1) = 2 ^ m / 2 :=
            (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
          (List.ofFn fun i : Fin (arity (m - 1)) => u' row (finCongr hh i)).Perm
            (List.ofFn fun i : Fin (arity (m - 1)) => u row (finCongr hh i)))
  | [], _, _, u, v, _, _, _, _, _, _, _, _, _, hph, hmu, hv =>
    ⟨u, v, hph, hmu, hv, fun row _ col => by simp [cmpRun, slotRowFn, col.isLt],
      fun _ => List.Perm.refl _⟩
  | p :: rest, B, ct, u, v, hsch, hq_pos, hq, hrlk, he_rlk, hrotF, hrotB, heF, heB,
      hph, hmu, hv => by
    have hne : p :: rest ≠ [] := List.cons_ne_nil _ _
    obtain ⟨hd, he⟩ := hsch p List.mem_cons_self
    obtain ⟨u1, v1, hp1, hm1, hv1, hu1, hfl1⟩ := slotBitonicStageBGV_phase_and_noise_le hm ζ hprim
      b ℓ B_ksk B asc p.1 p.2 he hd (hq_pos hne) (hq hne) s rlk e_rlk rotFwd rotBwd eFwd eBwd
      (hrlk hne) (he_rlk hne) (hrotF hne) (hrotB hne) (heF hne) (heB hne) ct u v hph hmu hv
    obtain ⟨u', v', hp', hm', hv', hu', hpm'⟩ := slotBitonicRunBGV_phase_and_noise_le hm ζ hprim b ℓ
      B_ksk asc s rlk e_rlk rotFwd rotBwd eFwd eBwd rest (slotBitonicStageBGVNoise m t b ℓ B_ksk B)
      _ u1 v1 (fun q hq' => hsch q (List.mem_cons_of_mem _ hq'))
      (fun _ => hq_pos hne) (fun _ => hq hne) (fun _ => hrlk hne) (fun _ => he_rlk hne)
      (fun _ => hrotF hne) (fun _ => hrotB hne) (fun _ => heF hne) (fun _ => heB hne) hp1 hm1 hv1
    refine ⟨u', v', hp', hm', hv', fun row hr col => ?_, fun row => ?_⟩
    · have hr1 : ∀ c, (u1 row c).val ≤ (t - 1) / 2 := fun c => by
        rw [hu1 row (hr hne) c, swapLayer_val_eq_minmax hm he hd asc u row c]
        split_ifs <;> exact hr hne _
      exact (hu' row (fun _ => hr1) col).trans (cmpRun_cons_row_eq hm asc p rest
        (fun q hq' => (hsch q (List.mem_cons_of_mem _ hq')).2) u u1 row (hu1 row (hr hne)) col)
    · obtain ⟨flag, hfl⟩ := hfl1 row
      exact (hpm' row).trans (perm_of_swapLayer hm he flag u u1 row hfl)

private theorem slotBitonicRunBFV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_s : ℕ) (asc : Bool)
    (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)) :
    ∀ (sch : List (ℕ × ℕ)) (B : ℕ) (ct : Ciphertext (2 ^ m) q)
      (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m)),
      (∀ p ∈ sch, p.2 < p.1 ∧ p.2 < m - 1) →
      (sch ≠ [] → 0 < q) → (sch ≠ [] → q ≤ 2 ^ (ℓ * b)) →
      (sch ≠ [] → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (sch ≠ [] → IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk) →
      (sch ≠ [] → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk) →
      (sch ≠ [] → ∀ r : Fin (m - 1),
        IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
          (rotFwd r) (eFwd r)) →
      (sch ≠ [] → ∀ r : Fin (m - 1),
        IsKSK b (castPoly s)
          (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
          (rotBwd r) (eBwd r)) →
      (sch ≠ [] → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk) →
      (sch ≠ [] → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk) →
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v →
      (∀ i, |v.coeffs i| ≤ (B : ℤ)) →
      ∃ (u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v' : Negacyclic ℤ (2 ^ m)),
        BFV.PhaseRel t (castPoly s)
          (slotBitonicRunBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc sch ct)
          (BFV.plainLift ((batchEquiv hm ζ hprim).symm u')) v' ∧
        (∀ i, |v'.coeffs i| ≤ (slotBitonicRunBFVNoise m t q b ℓ B_ksk B_s sch.length B : ℤ)) ∧
        (∀ row, (sch ≠ [] → ∀ col, (u row col).val ≤ (t - 1) / 2) →
          ∀ col, u' row col = cmpRun ZMod.val (dirFn (m - 1) asc) sch (slotRowFn u row) col.val) ∧
        (∀ row,
          have hh : arity (m - 1) = 2 ^ m / 2 :=
            (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
          (List.ofFn fun i : Fin (arity (m - 1)) => u' row (finCongr hh i)).Perm
            (List.ofFn fun i : Fin (arity (m - 1)) => u row (finCongr hh i)))
  | [], _, _, u, v, _, _, _, _, _, _, _, _, _, _, hph, hv =>
    ⟨u, v, hph, hv, fun row _ col => by simp [cmpRun, slotRowFn, col.isLt],
      fun _ => List.Perm.refl _⟩
  | p :: rest, B, ct, u, v, hsch, hq_pos, hq, hs, hrlk, he_rlk, hrotF, hrotB, heF, heB,
      hph, hv => by
    let hn := List.cons_ne_nil p rest
    obtain ⟨hd, he⟩ := hsch p List.mem_cons_self
    obtain ⟨u1, v1, hp1, hv1, hu1, hfl1⟩ := slotBitonicStageBFV_phase_and_noise_le hm ζ hprim b ℓ
      B_ksk B_s B asc p.1 p.2 he hd (hq_pos hn) (hq hn) s (hs hn) rlk e_rlk rotFwd rotBwd eFwd
      eBwd (hrlk hn) (he_rlk hn) (hrotF hn) (hrotB hn) (heF hn) (heB hn) ct u v hph hv
    obtain ⟨u', v', hp', hv', hu', hpm'⟩ := slotBitonicRunBFV_phase_and_noise_le hm ζ hprim b ℓ
      B_ksk B_s asc s rlk e_rlk rotFwd rotBwd eFwd eBwd rest
      (slotBitonicStageBFVNoise m t q b ℓ B_ksk B_s B) _ u1 v1
      (fun q hq' => hsch q (List.mem_cons_of_mem _ hq')) (fun _ => hq_pos hn) (fun _ => hq hn)
      (fun _ => hs hn) (fun _ => hrlk hn) (fun _ => he_rlk hn) (fun _ => hrotF hn)
      (fun _ => hrotB hn) (fun _ => heF hn) (fun _ => heB hn) hp1 hv1
    refine ⟨u', v', hp', hv', fun row hr col => ?_, fun row => ?_⟩
    · have hr1 : ∀ c, (u1 row c).val ≤ (t - 1) / 2 := fun c => by
        rw [hu1 row (hr hn) c, swapLayer_val_eq_minmax hm he hd asc u row c]
        split_ifs <;> exact hr hn _
      exact (hu' row (fun _ => hr1) col).trans (cmpRun_cons_row_eq hm asc p rest
        (fun q hq' => (hsch q (List.mem_cons_of_mem _ hq')).2) u u1 row (hu1 row (hr hn)) col)
    · obtain ⟨flag, hfl⟩ := hfl1 row
      exact (hpm' row).trans (perm_of_swapLayer hm he flag u u1 row hfl)

private theorem schedule_ne_nil_imp {m : ℕ} (h : schedule (m - 1) ≠ []) : 1 < m := by
  by_contra hm1
  have : m - 1 = 0 := by omega
  simp [this, schedule] at h

private theorem sort_slotRow_eq {m t : ℕ} (hm : 1 ≤ m) (asc : Bool)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2)
    (j : Fin (arity (m - 1))) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    cmpRun ZMod.val (dirFn (m - 1) asc) (schedule (m - 1)) (slotRowFn u row) j.val =
      sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) j := by
  intro hh
  have h := congrFun (cmpRun_schedule ZMod.val (m - 1) asc (slotRowFn u row)) j
  simp only [Function.comp_apply] at h
  rw [h]
  congr 1
  funext i
  have hi : i.val < 2 ^ m / 2 := Nat.lt_of_lt_of_eq i.isLt hh
  change (if hw : i.val < 2 ^ m / 2 then u row ⟨i.val, hw⟩ else 0) = u row (finCongr hh i)
  rw [dite_eq_left hi]
  exact congrArg (u row) (Fin.ext rfl)

private theorem mem_schedule_lt {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ schedule (m - 1)) :
    p.2 < p.1 ∧ p.2 < m - 1 := by
  have hm' := mem_schedule hp
  exact ⟨hm'.1, lt_of_lt_of_le hm'.1 hm'.2⟩

private theorem sorted_of_decrypt_eq {m t : ℕ} (hm : 1 ≤ m) (asc : Bool)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (row : Fin 2) (out : Fin (2 ^ m / 2) → ZMod t)
    (heq : ∀ col,
      have hh : arity (m - 1) = 2 ^ m / 2 :=
        (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
      out col = sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i))
        ((finCongr hh).symm col)) :
    if asc then Monotone (fun col => (out col).val) else Antitone (fun col => (out col).val) := by
  have hh : arity (m - 1) = 2 ^ m / 2 :=
    (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
  have hs := sort_sorted ZMod.val (m - 1) asc (fun i => u row (finCongr hh i))
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun _ _ hij => by simpa only [heq, Function.comp_apply] using hs hij
  · simp only [↓reduceIte]
    exact fun _ _ hij => by simpa only [heq, Function.comp_apply] using hs hij

/-- Phase invariant and secret-bound-free noise bound for full oblivious packed SIMD bitonic sort
in BGV (`slotBitonicSortBGV`), with all key and modulus hypotheses guarded on `1 < m →`. -/
theorem slotBitonicSortBGV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B : ℕ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq_pos : 1 < m → 0 < q) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hrlk : 1 < m → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
        fun j => (t : ℤ) • eFwd r j)
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
        (rotBwd r) fun j => (t : ℤ) • eBwd r j)
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    let uS : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun row col =>
      sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct).phase s = castPoly v' ∧
      castPoly (q := t) v' = (batchEquiv hm ζ hprim).symm uS ∧
      ∀ i, |v'.coeffs i| ≤ (slotBitonicSortBGVNoise m t b ℓ B_ksk B : ℤ) := by
  intro hh
  let i := @schedule_ne_nil_imp m
  obtain ⟨u', v', hp', hm', hv', hu', -⟩ := slotBitonicRunBGV_phase_and_noise_le hm ζ hprim b ℓ
    B_ksk asc s rlk e_rlk rotFwd rotBwd eFwd eBwd (schedule (m - 1)) B ct u v
    (fun _ => mem_schedule_lt) (hq_pos ∘ i) (hq ∘ i) (hrlk ∘ i) (he_rlk ∘ i) (hrotF ∘ i)
    (hrotB ∘ i) (heF ∘ i) (heB ∘ i) hph hmu hv
  have hu_eq : u' = fun row col =>
      sort ZMod.val (m - 1) asc (fun j => u row (finCongr hh j)) ((finCongr hh).symm col) := by
    funext row col
    exact (hu' row (fun h => hrng (i h) row) col).trans
      (sort_slotRow_eq hm asc u row ((finCongr hh).symm col))
  exact ⟨v', hp', hu_eq ▸ hm', by simpa only [slotBitonicSortBGVNoise, length_schedule] using hv'⟩

/-- Exact SIMD decryption of `slotBitonicSortBGV`: row `row` decrypts to
`Cslib.BitonicSort.sort ZMod.val (m - 1) asc`, assuming half-range only on `row`. -/
theorem bgv_batchEquiv_decrypt_slotBitonicSort {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B : ℕ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hrlk : 1 < m → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
        fun j => (t : ℤ) • eFwd r j)
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
        (rotBwd r) fun j => (t : ℤ) • eBwd r j)
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hdec : 2 * slotBitonicSortBGVNoise m t b ℓ B_ksk B < q)
    (row : Fin 2) (hrng : 1 < m → ∀ col, (u row col).val ≤ (t - 1) / 2)
    (col : Fin (2 ^ m / 2)) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct)) row col =
      sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col) := by
  intro hh
  let i := @schedule_ne_nil_imp m
  obtain ⟨u', v', hp', hm', hv', hu', -⟩ := slotBitonicRunBGV_phase_and_noise_le hm ζ hprim b ℓ
    B_ksk asc s rlk e_rlk rotFwd rotBwd eFwd eBwd (schedule (m - 1)) B ct u v
    (fun _ => mem_schedule_lt) (fun _ => by omega) (hq ∘ i) (hrlk ∘ i) (he_rlk ∘ i) (hrotF ∘ i)
    (hrotB ∘ i) (heF ∘ i) (heB ∘ i) hph hmu hv
  rw [slotBitonicSortBGV, BGV.decrypt_of_phase s _ v' _ hp' hm' (fun j => by
        have := hv' j
        rw [length_schedule, ← slotBitonicSortBGVNoise] at this
        omega),
    RingEquiv.apply_symm_apply]
  exact (hu' row (hrng ∘ i) col).trans (sort_slotRow_eq hm asc u row ((finCongr hh).symm col))

/-- Sortedness corollary for `slotBitonicSortBGV`: row `row` has `Monotone` (when `asc = true`) or
`Antitone` (when `asc = false`) `ZMod.val` entries, assuming half-range only on `row` and guarding
phase, noise, and decryption hypotheses on `1 < m →`. -/
theorem bgv_batchEquiv_decrypt_slotBitonicSort_sorted {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B : ℕ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hrlk : 1 < m → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
        fun j => (t : ℤ) • eFwd r j)
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
        (rotBwd r) fun j => (t : ℤ) • eBwd r j)
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (hph : 1 < m → ct.phase s = castPoly v)
    (hmu : 1 < m → castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : 1 < m → ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hdec : 1 < m → 2 * slotBitonicSortBGVNoise m t b ℓ B_ksk B < q)
    (row : Fin 2) (hrng : 1 < m → ∀ col, (u row col).val ≤ (t - 1) / 2) :
    let out := fun col =>
      (batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))
        row col).val
    if asc then Monotone out else Antitone out := by
  by_cases hm1 : 1 < m
  · exact sorted_of_decrypt_eq hm asc u row _ fun col =>
      bgv_batchEquiv_decrypt_slotBitonicSort hm ζ hprim b ℓ B_ksk B asc
        s rlk e_rlk rotFwd rotBwd eFwd eBwd hq hrlk he_rlk hrotF hrotB heF heB
        ct u v (hph hm1) (hmu hm1) (hv hm1) (hdec hm1) row hrng col
  · have : m = 1 := by omega
    subst this
    have hsub : ∀ i j : Fin (2 ^ 1 / 2), i = j := fun i j => Fin.ext (by omega)
    cases asc <;> exact fun i j _ => hsub i j ▸ le_rfl

/-- Unconditional permutation corollary for `slotBitonicSortBGV`: row `row` is a permutation of
its input row for all slot values `u` (no half-range assumption). -/
theorem bgv_batchEquiv_decrypt_slotBitonicSort_perm {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B : ℕ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hrlk : 1 < m → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotFwd r)
        fun j => (t : ℤ) • eFwd r j)
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) s)
        (rotBwd r) fun j => (t : ℤ) • eBwd r j)
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hdec : 2 * slotBitonicSortBGVNoise m t b ℓ B_ksk B < q) (row : Fin 2) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    (List.ofFn fun i : Fin (arity (m - 1)) =>
      batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))
        row (finCongr hh i)).Perm
      (List.ofFn fun i : Fin (arity (m - 1)) => u row (finCongr hh i)) := by
  intro hh
  let i := @schedule_ne_nil_imp m
  obtain ⟨u', v', hp', hm', hv', -, hpm'⟩ := slotBitonicRunBGV_phase_and_noise_le hm ζ hprim b ℓ
    B_ksk asc s rlk e_rlk rotFwd rotBwd eFwd eBwd (schedule (m - 1)) B ct u v
    (fun _ => mem_schedule_lt) (fun _ => by omega) (hq ∘ i) (hrlk ∘ i) (he_rlk ∘ i) (hrotF ∘ i)
    (hrotB ∘ i) (heF ∘ i) (heB ∘ i) hph hmu hv
  have hdec' : batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct)) row =
      u' row := funext fun col => by
    rw [slotBitonicSortBGV, BGV.decrypt_of_phase s _ v' _ hp' hm' (fun j => by
        have := hv' j
        rw [length_schedule, ← slotBitonicSortBGVNoise] at this
        omega),
      RingEquiv.apply_symm_apply]
  simpa only [hdec'] using hpm' row

/-- Phase invariant and noise bound for full oblivious packed SIMD bitonic sort in BFV
(`slotBitonicSortBFV`), with all key, modulus, and secret hypotheses guarded on `1 < m →`. -/
theorem slotBitonicSortBFV_phase_and_noise_le {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_s B : ℕ) (asc : Bool)
    (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq_pos : 1 < m → 0 < q) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hs : 1 < m → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hrlk : 1 < m → IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotFwd r) (eFwd r))
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotBwd r) (eBwd r))
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : BFV.PhaseRel t (castPoly s) ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hrng : 1 < m → ∀ row col, (u row col).val ≤ (t - 1) / 2) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    let uS : Fin 2 → Fin (2 ^ m / 2) → ZMod t := fun row col =>
      sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col)
    ∃ v' : Negacyclic ℤ (2 ^ m),
      BFV.PhaseRel t (castPoly s)
        (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct)
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm uS)) v' ∧
      ∀ i, |v'.coeffs i| ≤ (slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B : ℤ) := by
  intro hh
  let i := @schedule_ne_nil_imp m
  obtain ⟨u', v', hp', hv', hu', -⟩ := slotBitonicRunBFV_phase_and_noise_le hm ζ hprim b ℓ B_ksk
    B_s asc s rlk e_rlk rotFwd rotBwd eFwd eBwd (schedule (m - 1)) B ct u v
    (fun _ => mem_schedule_lt) (hq_pos ∘ i) (hq ∘ i) (hs ∘ i) (hrlk ∘ i) (he_rlk ∘ i) (hrotF ∘ i)
    (hrotB ∘ i) (heF ∘ i) (heB ∘ i) hph hv
  have hu_eq : u' = fun row col =>
      sort ZMod.val (m - 1) asc (fun j => u row (finCongr hh j)) ((finCongr hh).symm col) := by
    funext row col
    exact (hu' row (fun h => hrng (i h) row) col).trans
      (sort_slotRow_eq hm asc u row ((finCongr hh).symm col))
  exact ⟨v', hu_eq ▸ hp', by simpa only [slotBitonicSortBFVNoise, length_schedule] using hv'⟩

/-- Exact SIMD decryption of `slotBitonicSortBFV`: row `row` decrypts to
`Cslib.BitonicSort.sort ZMod.val (m - 1) asc`, tracking the `(q % t) * (t - 1)` wrap term and
assuming half-range only on `row`. -/
theorem bfv_batchEquiv_decrypt_slotBitonicSort {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_s B : ℕ) (asc : Bool)
    (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hs : 1 < m → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hrlk : 1 < m → IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotFwd r) (eFwd r))
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotBwd r) (eBwd r))
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : BFV.PhaseRel t (castPoly s) ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hdec : 2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q)
    (row : Fin 2) (hrng : 1 < m → ∀ col, (u row col).val ≤ (t - 1) / 2)
    (col : Fin (2 ^ m / 2)) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))
        row col =
      sort ZMod.val (m - 1) asc (fun i => u row (finCongr hh i)) ((finCongr hh).symm col) := by
  intro hh
  let i := @schedule_ne_nil_imp m
  obtain ⟨u', v', hp', hv', hu', -⟩ := slotBitonicRunBFV_phase_and_noise_le hm ζ hprim b ℓ B_ksk
    B_s asc s rlk e_rlk rotFwd rotBwd eFwd eBwd (schedule (m - 1)) B ct u v
    (fun _ => mem_schedule_lt) (fun _ => by omega) (hq ∘ i) (hs ∘ i) (hrlk ∘ i) (he_rlk ∘ i)
    (hrotF ∘ i) (hrotB ∘ i) (heF ∘ i) (heB ∘ i) hph hv
  rw [slotBitonicSortBFV, BFV.decrypt_correct_int (castPoly s) _
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm u')) v' hp' fun j => by
      have h1 := mul_le_mul_of_nonneg_left (hv' j) (Int.natCast_nonneg t)
      rw [length_schedule, ← slotBitonicSortBFVNoise] at h1
      have h2 := mul_le_mul_of_nonneg_left
        (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u') j) (Int.natCast_nonneg (q % t))
      have hq' : 2 * ((t : ℤ) * (slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B : ℤ) +
          ((q % t : ℕ) : ℤ) * ((t - 1 : ℕ) : ℤ)) < (q : ℤ) := by exact_mod_cast hdec
      omega,
    BFV.castPoly_plainLift, RingEquiv.apply_symm_apply]
  exact (hu' row (hrng ∘ i) col).trans (sort_slotRow_eq hm asc u row ((finCongr hh).symm col))

/-- Sortedness corollary for `slotBitonicSortBFV`: row `row` has `Monotone` (when `asc = true`) or
`Antitone` (when `asc = false`) `ZMod.val` entries, assuming half-range only on `row` and guarding
phase, noise, and decryption hypotheses on `1 < m →`. -/
theorem bfv_batchEquiv_decrypt_slotBitonicSort_sorted {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_s B : ℕ) (asc : Bool)
    (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hs : 1 < m → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hrlk : 1 < m → IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotFwd r) (eFwd r))
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotBwd r) (eBwd r))
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : 1 < m →
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : 1 < m → ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hdec : 1 < m →
      2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q)
    (row : Fin 2) (hrng : 1 < m → ∀ col, (u row col).val ≤ (t - 1) / 2) :
    let out := fun col =>
      (batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))
        row col).val
    if asc then Monotone out else Antitone out := by
  by_cases hm1 : 1 < m
  · exact sorted_of_decrypt_eq hm asc u row _ fun col =>
      bfv_batchEquiv_decrypt_slotBitonicSort hm ζ hprim b ℓ B_ksk B_s B asc
        s rlk e_rlk rotFwd rotBwd eFwd eBwd hq hs hrlk he_rlk hrotF hrotB heF heB
        ct u v (hph hm1) (hv hm1) (hdec hm1) row hrng col
  · have : m = 1 := by omega
    subst this
    have hsub : ∀ i j : Fin (2 ^ 1 / 2), i = j := fun i j => Fin.ext (by omega)
    cases asc <;> exact fun i j _ => hsub i j ▸ le_rfl

/-- Unconditional permutation corollary for `slotBitonicSortBFV`: row `row` is a permutation of
its input row for all slot values `u` (no half-range assumption). -/
theorem bfv_batchEquiv_decrypt_slotBitonicSort_perm {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_s B : ℕ) (asc : Bool)
    (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (eFwd eBwd : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (hs : 1 < m → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hrlk : 1 < m → IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : 1 < m → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (hrotF : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s) (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotFwd r) (eFwd r))
    (hrotB : 1 < m → ∀ r : Fin (m - 1),
      IsKSK b (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ (m - 1) - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (rotBwd r) (eBwd r))
    (heF : 1 < m → ∀ r j i, |(eFwd r j).coeffs i| ≤ B_ksk)
    (heB : 1 < m → ∀ r j i, |(eBwd r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : BFV.PhaseRel t (castPoly s) ct (BFV.plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i, |v.coeffs i| ≤ (B : ℤ))
    (hdec : 2 * (t * slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q)
    (row : Fin 2) :
    have hh : arity (m - 1) = 2 ^ m / 2 :=
      (arity_eq_two_pow _).trans (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
    (List.ofFn fun i : Fin (arity (m - 1)) =>
      batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))
        row (finCongr hh i)).Perm
      (List.ofFn fun i : Fin (arity (m - 1)) => u row (finCongr hh i)) := by
  intro hh
  let i := @schedule_ne_nil_imp m
  obtain ⟨u', v', hp', hv', -, hpm'⟩ := slotBitonicRunBFV_phase_and_noise_le hm ζ hprim b ℓ B_ksk
    B_s asc s rlk e_rlk rotFwd rotBwd eFwd eBwd (schedule (m - 1)) B ct u v
    (fun _ => mem_schedule_lt) (fun _ => by omega) (hq ∘ i) (hs ∘ i) (hrlk ∘ i) (he_rlk ∘ i)
    (hrotF ∘ i) (hrotB ∘ i) (heF ∘ i) (heB ∘ i) hph hv
  have hdec' : batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))
      row = u' row := funext fun col => by
    rw [slotBitonicSortBFV, BFV.decrypt_correct_int (castPoly s) _
        (BFV.plainLift ((batchEquiv hm ζ hprim).symm u')) v' hp' fun j => by
        have h1 := mul_le_mul_of_nonneg_left (hv' j) (Int.natCast_nonneg t)
        rw [length_schedule, ← slotBitonicSortBFVNoise] at h1
        have h2 := mul_le_mul_of_nonneg_left
          (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u') j) (Int.natCast_nonneg (q % t))
        have hq' : 2 * ((t : ℤ) * (slotBitonicSortBFVNoise m t q b ℓ B_ksk B_s B : ℤ) +
            ((q % t : ℕ) : ℤ) * ((t - 1 : ℕ) : ℤ)) < (q : ℤ) := by exact_mod_cast hdec
        omega,
      BFV.castPoly_plainLift, RingEquiv.apply_symm_apply]
  simpa only [hdec'] using hpm' row

/-! ### 4. Degenerate Boundary Witness -/

-- W2: Closed degenerate `m = 1` (1 slot per row, empty schedule, `0` rotation/relin keys) at
-- `q = 0` for both BGV and BFV with out-of-half-range values `3, 4 ∈ ZMod 5` (`> (5 - 1) / 2`),
-- confirming all `1 < m →` guards (including `*_sorted` `hph`, `hmu`, `hv`, `hdec`) are vacuous.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let rlk : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let u : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 := fun row _ => if row.val = 0 then 3 else 4
    let v0 : Negacyclic ℤ (2 ^ 1) :=
      centerLiftPoly ((batchEquiv (m := 1) (by decide) 2 hprim).symm u)
    let ct : Ciphertext (2 ^ 1) 0 := ⟨0, castPoly v0⟩
    (slotBitonicSortBGV (by decide) 2 hprim 0 0 rlk Fin.elim0 Fin.elim0 true ct = ct) ∧
      (slotBitonicSortBFV (by decide) 2 hprim 0 0 rlk Fin.elim0 Fin.elim0 true ct = ct) ∧
      (∃ v, (slotBitonicSortBGV (by decide) 2 hprim 0 0 rlk Fin.elim0 Fin.elim0 true ct).phase
        (0 : Negacyclic (ZMod 0) (2 ^ 1)) = castPoly v ∧
        castPoly (q := 5) v = (batchEquiv (m := 1) (by decide) 2 hprim).symm u ∧
        ∀ i, |v.coeffs i| ≤ (slotBitonicSortBGVNoise 1 5 0 0 0 2 : ℤ)) ∧
      (∃ v, BFV.PhaseRel 5 (castPoly (0 : Negacyclic ℤ (2 ^ 1)))
        (slotBitonicSortBFV (by decide) 2 hprim 0 0 rlk Fin.elim0 Fin.elim0 true ct)
        (BFV.plainLift ((batchEquiv (m := 1) (by decide) 2 hprim).symm u)) v ∧
        ∀ i, |v.coeffs i| ≤ (slotBitonicSortBFVNoise 1 5 0 0 0 0 0 2 : ℤ)) ∧
      Monotone (fun col => (batchEquiv (m := 1) (by decide) 2 hprim
        (BGV.decrypt 5 0 (slotBitonicSortBGV (by decide) 2 hprim 0 0 rlk Fin.elim0 Fin.elim0
          true ct)) 0 col).val) ∧
      Monotone (fun col => (batchEquiv (m := 1) (by decide) 2 hprim
        (BFV.decrypt 5 (castPoly 0) (slotBitonicSortBFV (by decide) 2 hprim 0 0 rlk Fin.elim0
          Fin.elim0 true ct)) 0 col).val) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim rlk u v0 ct
  have huS : ∀ (hh : arity (1 - 1) = 2 ^ 1 / 2),
      (fun row col => sort ZMod.val (1 - 1) true (fun i => u row (finCongr hh i))
        ((finCongr hh).symm col)) = u := fun _ => funext fun _ => funext fun col => by
    fin_cases col
    rfl
  have hbgv := slotBitonicSortBGV_phase_and_noise_le (m := 1) (t := 5) (q := 0) (by decide) 2 hprim
    0 0 0 2 true 0 rlk Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    ct u v0 (by simp [ct, Ciphertext.phase]) (castPoly_centerLiftPoly _)
    (abs_centerLiftPoly_le _) (fun h => by omega)
  have hbfv := slotBitonicSortBFV_phase_and_noise_le (m := 1) (t := 5) (q := 0) (by decide) 2 hprim
    0 0 0 0 2 true 0 rlk Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    (fun h => by omega) ct u v0 (by simp [BFV.PhaseRel, ct, Ciphertext.phase, BFV.delta])
    (abs_centerLiftPoly_le _) (fun h => by omega)
  have hsbgv := bgv_batchEquiv_decrypt_slotBitonicSort_sorted (m := 1) (t := 5) (q := 0) (by decide)
    2 hprim 0 0 0 2 true 0 rlk Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    (fun h => by omega) (fun h => by omega) (fun h => by omega) ct u v0
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    0 (fun h => by omega)
  have hsbfv := bfv_batchEquiv_decrypt_slotBitonicSort_sorted (m := 1) (t := 5) (q := 0) (by decide)
    2 hprim 0 0 0 0 2 true 0 rlk Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega) ct u v0
    (fun h => by omega) (fun h => by omega) (fun h => by omega) 0 (fun h => by omega)
  dsimp only at hbgv hbfv hsbgv hsbfv
  rw [huS] at hbgv hbfv
  exact ⟨rfl, rfl, hbgv, hbfv, hsbgv, hsbfv⟩

end Cslib.Crypto.RLWE.SlotBatching
