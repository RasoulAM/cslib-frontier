/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Hybrid
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Hoisted and Double-Hoisted Hybrid BSGS Linear Transforms

Computable, `Vector`- and `materialize*`-backed hoisted baby-step / giant-step (BSGS) homomorphic
diagonal linear transforms over the `2 × (2 ^ m / 2)` CRT slot encoding
(`batchEquiv` in `CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`) for BGV and BFV
(background: [BossuatMouchetTroncosoPastorizaHubaux2021], [BrakerskiGentryVaikuntanathan2014],
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [HaleviPolyakovShoup2019], [HaleviShoup2018], [SmartVercauteren2014]):

1. **Inverse Galois exponent (`invPowModFive`)**: computable `Nat.powMod`-reduced exponent for
   `τ_{5 ^ (-j)}` on `Negacyclic R (2 ^ m)`, proving
   `τ_{5 ^ j} (τ_{invPowModFive m j} p) = p` for all `m` (`galoisAutomorph_invPowModFive_cancel`).
2. **Single-hoisted BSGS (`hoistedBsgsDiag`)**: decomposes `ct.mask` into `ℓ` base-`2 ^ b` integer
   digits **once** before the baby-step loop, switches each nonzero baby step from `s` to
   `τ_{5 ^ (-j)}(s)` via `keySwitchWith` on the shared `digits` vector, applies `τ_{5 ^ j}` so the
   resulting ciphertext decrypts under `s`, accumulates materialized giant-step inner sums, and
   applies giant-step `rotStep`. Exact phase and `ℓ_∞` noise match `bsgsDiag`
   (`hoistedBsgsDiag_phase_and_noise_le`), with end-to-end packed BGV and BFV decryption theorems.
3. **Double-hoisted hybrid BSGS (`doubleHoistedHybridBsgsDiag`)**: combines single hoisting with
   deferred `ModDown` over the special-modulus ring `ZMod (Q * P)` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean`:
   - *First hoisting:* decomposes `ct.mask` once into `digits`.
   - *Second hoisting:* evaluates each nonzero baby-step key switch and automorphism over
     `ZMod (Q * P)` without calling `modDownPoly`, accumulates the diagonal-weighted sum in
     `ZMod (Q * P)` for each giant step `i`, and calls `modDownPoly t P Q` only once per giant step
     (skipping `modDownPoly` completely when `n₁ ≤ 1`).
   This reduces the per-giant-step baby-step `ModDown` rounding coefficient from
   `(n₁ - 1) * 2 ^ m * B_d` to `1`, yielding `doubleHoistedModDownCount n₁ n₂` total `ModDown`
   pairs (`doubleHoistedHybridBsgsDiag_phase_and_noise_le`,
   `doubleHoistedModDownCount_lt_bsgsKsFactor`, and packed BGV/BFV decryption theorems).

## Scope

* All definitions are `100%` computable (`0` `noncomputable` definitions) and materialize every
  intermediate polynomial and ciphertext via `RLWE.materializePoly`, `RLWE.materializeCiphertext`,
  and `Vector.ofFn`. Exact counts (no asymptotic runtime claim is proved):
  - `hoistedBsgsDiag` runs `1` baby-step `polyDecomp` (constructs `digits` once upfront whenever
    `0 < n₁ ∧ 0 < n₂`, though unused when `n₁ = 1`) plus `n₂ - 1` giant-step `polyDecomp`s (versus
    `n₁ - 1` plus `n₂ - 1` in `bsgsDiag`), and `0` `modDownPoly` calls.
  - `doubleHoistedHybridBsgsDiag` runs `1` baby-step `polyDecomp` (likewise constructed once upfront
    whenever `0 < n₁ ∧ 0 < n₂`, though unused when `n₁ = 1`) plus `n₂ - 1` giant-step `polyDecomp`s,
    and `doubleHoistedModDownCount n₁ n₂` `modDownPoly` pairs (`0` when `n₁ = 0 ∨ n₂ = 0`, otherwise
    `(if n₁ ≤ 1 then 0 else n₂) + (n₂ - 1)`). `doubleHoistedModDownCount_lt_bsgsKsFactor` compares
    this count coefficient against `bsgsKsFactor` (no unhoisted hybrid BSGS transform is defined).
* Unlike the RNS/CKKS settings in [HaleviShoup2018] and [BossuatMouchetTroncosoPastorizaHubaux2021],
  this module operates over integer `centerLiftPoly`-based `modDownPoly` and exact BGV/BFV CRT
  slots (`2 × (2 ^ m / 2)`); the references are background only.
* Key-switching validity, error bounds (`he_baby`, `he_giant`), `0 < Q`, `Q ≤ 2 ^ (ℓ * b)`, `0 < P`,
  `Nat.Coprime t P` (BGV only; BFV passes `t := 1` and uses `Nat.coprime_one_left P`), and secret
  `ℓ₁` norm bound `hs` are guarded sharply on the regimes that invoke them (`0 < n₂ →`,
  `j.val ≠ 0 →`, `i.val * n₁ ≠ 0 →`, `doubleHoistedModDownCount n₁ n₂ ≠ 0 →`); `hdiag` is guarded
  on `j.val ≠ 0 →` in both `*_phase_and_noise_le` theorems because the `j = 0` term involves no
  baby-step key switch.
* `bgv_`/`bfv_batchEquiv_decrypt_*` inherit the `2 × (2 ^ m / 2)` CRT slot layout (`1 ≤ m`, prime
  `t`, primitive `2 * 2 ^ m`-th root `ζ : ZMod t`) from
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean`.
* Special-modulus `Q * P` uses integer `centerLiftPoly`-based `modDownPoly` from
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean`; RNS-decomposed `ModUp`, CKKS
  approximate slots, key-generation sampling, computational RLWE/KDM security, and benchmark
  certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.invPowModFive`: computable `Nat.powMod`-reduced inverse Galois
  exponent representing `τ_{5 ^ (-j)}` on `Negacyclic R (2 ^ m)`.
* `Cslib.Crypto.RLWE.SlotBatching.hoistedBsgsDiag`: single-hoisted BSGS homomorphic diagonal
  transform sharing one `polyDecomp` of `ct.mask` across all baby steps.
* `Cslib.Crypto.RLWE.SlotBatching.hybridRotStep`: hybrid automorphism key-switching step skipping
  key switching at shift `0`.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedModDownCount`: exact `ModDown`-pair count (`0` when
  `n₁ = 0 ∨ n₂ = 0`, otherwise `(if n₁ ≤ 1 then 0 else n₂) + (n₂ - 1)`) for
  `doubleHoistedHybridBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedNoiseBound`: integer-divided `ℓ_∞` noise bound for
  `doubleHoistedHybridBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedBabyModDown`: single deferred `ModDown` over the
  weighted sum of modulus-extended hoisted baby steps.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedHybridBsgsDiag`: double-hoisted hybrid BSGS
  homomorphic diagonal transform over `ZMod (Q * P)` with deferred `modDownPoly`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.odd_invPowModFive`,
  `Cslib.Crypto.RLWE.SlotBatching.galoisAutomorph_invPowModFive_cancel`: oddness of `invPowModFive`
  and `τ_{5 ^ j} (τ_{invPowModFive m j} p) = p` for all `m : ℕ`.
* `Cslib.Crypto.RLWE.SlotBatching.hoistedBaby_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.hoistedBsgsDiag_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_hoistedBsgsDiag`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_hoistedBsgsDiag`: baby-step, full-transform
  phase/`ℓ_∞` noise, and packed BGV/BFV decryption correctness for `hoistedBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.hybridRotStep_phase_and_noise_le`: exact phase and integer
  `P`-scaled noise bound for `hybridRotStep`.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedBabyStep_phase`,
  `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedBabyModDown_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedNoise_sum_le`,
  `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedHybridBsgsDiag_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedModDownCount_lt_bsgsKsFactor`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag`: baby-step,
  deferred-`ModDown`, summed-noise, full-transform phase and `P`-scaled noise bounds, count
  coefficient comparison against `bsgsKsFactor`, and packed BGV/BFV decryption correctness for
  `doubleHoistedHybridBsgsDiag`.

## References

Background references only:

* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping for
  Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], EUROCRYPT 2021, Part I, LNCS 12696,
  pp. 587–617.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019 / LNCS, 2019.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], CRYPTO 2018, Part I, LNCS 10991, pp. 93–120.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Inverse Galois Exponent -/

/-- Computable `Nat.powMod`-reduced exponent representing `τ_{5 ^ (-j)}` on
`Negacyclic R (2 ^ m)`. -/
@[expose] def invPowModFive (m j : ℕ) : ℕ :=
  let h := 2 ^ m / 2
  Nat.powMod 5 ((h - j % h) % h) (2 * 2 ^ m)

/-- `invPowModFive m j` is odd for all `m, j : ℕ`. -/
theorem odd_invPowModFive (m j : ℕ) : Odd (invPowModFive m j) :=
  odd_powMod_five m _

/-- Cancellation identity `τ_{5 ^ j} (τ_{invPowModFive m j} p) = p` for all `m : ℕ`. -/
theorem galoisAutomorph_invPowModFive_cancel {R : Type*} [CommRing R] {m : ℕ}
    (j : ℕ) (p : Negacyclic R (2 ^ m)) :
    galoisAutomorph (Nat.powMod 5 j (2 * 2 ^ m)) (odd_powMod_five m j)
      (galoisAutomorph (invPowModFive m j) (odd_invPowModFive m j) p) = p := by
  by_cases hm0 : m = 0
  · subst hm0
    have h1 := (galoisAutomorph_congr (odd_invPowModFive 0 j) odd_one
      (Nat.odd_iff.mp (odd_invPowModFive 0 j)) p).trans (galoisAutomorph_one p)
    rw [h1]
    exact (galoisAutomorph_congr (odd_powMod_five 0 j) odd_one
      (Nat.odd_iff.mp (odd_powMod_five 0 j)) p).trans (galoisAutomorph_one p)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let h := 2 ^ m / 2
  have hh_pos : 0 < h := halfDim_pos hm
  have hpow : (5 : ZMod (2 * 2 ^ m)) ^ h = 1 := zmod_five_pow_halfDim_eq_one hm
  have hred (a : ℕ) : (5 : ZMod (2 * 2 ^ m)) ^ a = (5 : ZMod (2 * 2 ^ m)) ^ (a % h) := by
    conv_lhs => rw [← Nat.div_add_mod a h, pow_add, pow_mul, hpow, one_pow, one_mul]
  have hprod : (5 : ZMod (2 * 2 ^ m)) ^ (j + (h - j % h) % h) = 1 := by
    rw [pow_add, hred j, hred ((h - j % h) % h), Nat.mod_mod]
    by_cases hj0 : j % h = 0
    · simp [hj0]
    · have hlt : j % h < h := Nat.mod_lt j hh_pos
      rw [Nat.mod_eq_of_lt (by omega : h - j % h < h), ← pow_add,
        Nat.add_sub_cancel' hlt.le, hpow]
  have hmod : (5 ^ (j + (h - j % h) % h)) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
    rw [← ZMod.val_natCast (2 * 2 ^ m) (5 ^ (j + (h - j % h) % h)),
      ← ZMod.val_natCast (2 * 2 ^ m) 1]
    exact congrArg ZMod.val (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hprod)
  have hinv : galoisAutomorph (invPowModFive m j) (odd_invPowModFive m j) p =
      galoisAutomorph (5 ^ ((h - j % h) % h)) (Odd.pow odd_five) p :=
    galoisAutomorph_powMod_five ((h - j % h) % h) p
  rw [hinv, galoisAutomorph_powMod_five, galoisAutomorph_comp]
  exact (galoisAutomorph_congr (Odd.mul (Odd.pow odd_five) (Odd.pow odd_five)) odd_one
    (by rw [← pow_add]; exact hmod) p).trans (galoisAutomorph_one p)

/-! ### 2. Materialized Fold Helpers and Shared Utilities -/

private theorem foldl_materializePoly_add {R : Type*} [CommRing R] {d : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Negacyclic R d),
      Fin.foldl n (fun acc i => materializePoly (acc + f i)) 0 = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, materializePoly_eq,
        foldl_materializePoly_add n (fun i => f i.castSucc)]

private theorem foldl_materializeCt_add {d q : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Ciphertext d q),
      Fin.foldl n (fun acc i => materializeCiphertext (acc + f i)) 0 =
        ⟨∑ i : Fin n, (f i).mask, ∑ i : Fin n, (f i).body⟩
  | 0, _ => by simp [Ciphertext.ext_iff]
  | n + 1, f => by
      rw [Fin.foldl_succ_last, materializeCiphertext_eq,
        foldl_materializeCt_add n (fun i => f i.castSucc), Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      rfl

private theorem abs_galoisAutomorph_dotProduct_le {m q b ℓ B_ksk : ℕ}
    (ctMask : Negacyclic (ZMod q) (2 ^ m)) (e : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he : ∀ k r, |(e k).coeffs r| ≤ B_ksk) (j : ℕ) (idx : Fin (2 ^ m)) :
    |(galoisAutomorph (5 ^ j) (Odd.pow odd_five) (polyDecomp b ℓ ctMask ⬝ᵥ e)).coeffs idx| ≤
      ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) :=
  abs_galoisAutomorph_le (k := 5 ^ j) (Odd.pow odd_five)
    ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m)
    (fun r => by
      simpa only [Nat.cast_mul] using abs_dotProduct_le (abs_polyDecomp_le b ℓ ctMask) he r) idx

private theorem abs_bsgsPoly_err_sum {m n₁ n₂ B_d K : ℕ}
    {diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)} {eb : Fin n₁ → Negacyclic ℤ (2 ^ m)}
    (hdiag : ∀ i j, j.val ≠ 0 → ∀ idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (heb : ∀ j, ∀ l, |(eb j).coeffs l| ≤ (if j.val = 0 then (0 : ℤ) else (K : ℤ)))
    (i : Fin n₂) (l : Fin (2 ^ m)) :
    |(∑ j : Fin n₁, diagPt i j * eb j).coeffs l| ≤ (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) := by
  refine (Negacyclic.abs_sum_coeffs_le Finset.univ (fun j => diagPt i j * eb j) l
    (B := fun j => ((2 ^ m * B_d * (if j.val = 0 then 0 else K) : ℕ) : ℤ)) fun j _ => ?_).trans_eq
    ?_
  · by_cases hj : j.val = 0
    · have h0 : eb j = 0 := Negacyclic.ext (funext fun idx =>
        abs_nonpos_iff.mp (by simpa [hj] using heb j idx))
      simp [hj, h0]
    · exact Negacyclic.abs_mul_coeffs_le (hdiag i j hj)
        (fun idx => by simpa [hj] using heb j idx) l
  · rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.mul_sum, sum_ite_val_eq_zero, smul_eq_mul]
    ring

private theorem batchEquiv_castPoly_bsgsPoly {m t n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (p : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hpu : castPoly (q := t) p = (batchEquiv hm ζ hprim).symm u)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (castPoly (q := t) (bsgsPoly diagPt p)) row col =
      (M row).mulVec (u row) col := by
  rw [castPoly, mapPoly_bsgsPoly, hpu,
    show (fun i j => castPoly (q := t) (diagPt i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val M from
      funext fun i => funext fun j => hdiag_mod i j,
    batchEquiv_bsgsPoly hm ζ hprim hn]
  simp only [RingEquiv.apply_symm_apply]

/-! ### 3. Single-Hoisted BSGS (Halevi–Shoup) -/

/-- Single-hoisted BSGS homomorphic diagonal transform: decomposes `ct.mask` into `ℓ` base-`2 ^ b`
digits **once** before the baby-step loop, switches each nonzero baby step from `s` to
`τ_{5 ^ (-j)}(s)` using `invBabyKeys j` on the shared `digits` vector, applies `τ_{5 ^ j}` so the
output decrypts under `s`, materializes each giant-step inner sum, and applies giant-step
`rotStep`. -/
@[expose] def hoistedBsgsDiag {m q : ℕ} (b ℓ n₁ n₂ : ℕ)
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if n₂ = 0 ∨ n₁ = 0 then 0
  else
    let digits : Vector (Negacyclic ℤ (2 ^ m)) ℓ :=
      Vector.ofFn fun k => materializePoly (polyDecomp b ℓ ct.mask k)
    let baby : Vector (Ciphertext (2 ^ m) q) n₁ :=
      Vector.ofFn fun j =>
        if j.val = 0 then ct
        else
          let g := Nat.powMod 5 j.val (2 * 2 ^ m)
          materializeCiphertext
            ((keySwitchWith (invBabyKeys j) digits.get ct).mapAut g (odd_powMod_five m j.val))
    Fin.foldl n₂ (fun acc i =>
      let inner : Ciphertext (2 ^ m) q :=
        Fin.foldl n₁ (fun s j =>
          materializeCiphertext (s + (baby.get j).mulConst (castPoly (diagPt i j)))) 0
      materializeCiphertext (acc + rotStep b ℓ (i.val * n₁) (giantKeys i) inner)) 0

/-- Phase and `ℓ_∞` noise bound for a single hoisted baby-step rotation sharing the precomputed
digit vector `digits` of `ct.mask`. -/
theorem hoistedBaby_phase_and_noise_le {m q b ℓ n₁ η B_ksk : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v)
    (j : Fin n₁)
    (hq : j.val ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (e_j : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : j.val ≠ 0 →
      IsKSK b (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s) s
        ksk (fun k => (η : ℤ) • e_j k))
    (he_baby : j.val ≠ 0 → ∀ k l, |(e_j k).coeffs l| ≤ B_ksk) :
    let digits := Vector.ofFn fun k => materializePoly (polyDecomp b ℓ ct.mask k)
    let bj : Ciphertext (2 ^ m) q :=
      if j.val = 0 then ct
      else materializeCiphertext ((keySwitchWith ksk digits.get ct).mapAut
        (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val))
    ∃ ej : Negacyclic ℤ (2 ^ m),
      bj.phase s = castPoly (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v + (η : ℤ) • ej) ∧
      ∀ l, |ej.coeffs l| ≤
        if j.val = 0 then 0 else ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) := by
  intro digits bj
  by_cases hj : j.val = 0
  · exact ⟨0, by simp [bj, hj, hph], fun _ => by simp [hj]⟩
  · have hdig : digits.get = polyDecomp b ℓ ct.mask := funext fun k => by
      dsimp only [digits]
      rw [Vector.get_ofFn, materializePoly_eq]
    have hks := phase_keySwitch (d := 2 ^ m) b ℓ (hq hj)
      (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s) s
      ksk (fun k => castPoly ((η : ℤ) • e_j k)) (hbaby hj) ct
    have hks' : (keySwitchWith ksk digits.get ct).phase
        (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s) =
        castPoly (v - (η : ℤ) • (polyDecomp b ℓ ct.mask ⬝ᵥ e_j)) := by
      rw [hdig, ← keySwitch, hks, hph]
      simp only [dotProduct, map_sub, map_sum, map_mul, map_zsmul, Finset.smul_sum, mul_smul_comm]
    refine ⟨-galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (polyDecomp b ℓ ct.mask ⬝ᵥ e_j),
      ?_, fun l => ?_⟩
    · simp only [bj, hj, ↓reduceIte, materializeCiphertext_eq]
      have hmap := Ciphertext.phase_mapAut (Nat.powMod 5 j.val (2 * 2 ^ m))
        (odd_powMod_five m j.val)
        (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s)
        (keySwitchWith ksk digits.get ct)
      rw [galoisAutomorph_invPowModFive_cancel j.val s, hks'] at hmap
      rw [hmap, galoisAutomorph_powMod_five, ← mapPoly_galoisAutomorph, map_sub, smul_neg,
        sub_eq_add_neg, map_add, map_neg]
      simp only [castPoly, map_add, map_neg, map_zsmul]
    · simp only [hj, ↓reduceIte, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
      exact abs_galoisAutomorph_dotProduct_le ct.mask e_j (he_baby hj) j.val l

/-- Exact `η`-scaled phase and `ℓ_∞` key-switching noise bound for `hoistedBsgsDiag`, matching
`bsgsDiag_phase_and_noise_le` while guarding `invBabyKeys`, `he_baby`, `he_giant`, `hdiag`, and
`hq` sharply. -/
theorem hoistedBsgsDiag_phase_and_noise_le {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ η B_ksk B_d : ℕ)
    (hq : (1 < n₁ ∧ 0 < n₂) ∨ (0 < n₁ ∧ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s) s
        (invBabyKeys j) (fun k => (η : ℤ) • e_baby j k))
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (η : ℤ) • e_giant i k))
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : ∀ i j, j.val ≠ 0 → ∀ idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (hoistedBsgsDiag b ℓ n₁ n₂ invBabyKeys giantKeys diagPt ct).phase s =
        castPoly (bsgsPoly diagPt v + (η : ℤ) • e_ks) ∧
      ∀ idx : Fin (2 ^ m), |e_ks.coeffs idx| ≤
        ((bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) := by
  by_cases h0 : n₂ = 0 ∨ n₁ = 0
  · exact ⟨0, by rcases h0 with rfl | rfl <;> simp [hoistedBsgsDiag, bsgsPoly], fun _ => by
      simpa only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero] using Int.natCast_nonneg _⟩
  obtain ⟨hn2, hn1⟩ := not_or.mp h0
  let K := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
  let digits := Vector.ofFn fun k => materializePoly (polyDecomp b ℓ ct.mask k)
  let baby := Vector.ofFn fun j : Fin n₁ => if j.val = 0 then ct else
    materializeCiphertext ((keySwitchWith (invBabyKeys j) digits.get ct).mapAut
      (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val))
  choose eb heb_ph heb_bd using fun j : Fin n₁ => hoistedBaby_phase_and_noise_le s ct v hph j
    (fun hj => hq (Or.inl ⟨by have := j.isLt; omega, Nat.pos_of_ne_zero hn2⟩))
    (invBabyKeys j) (e_baby j) (hbaby (Nat.pos_of_ne_zero hn2) j)
    (fun hj k l => he_baby (Nat.pos_of_ne_zero hn2) j k l hj)
  let inner (i : Fin n₂) := Fin.foldl n₁ (fun s j =>
    materializeCiphertext (s + (baby.get j).mulConst (castPoly (diagPt i j)))) 0
  let errIn (i : Fin n₂) := ∑ j : Fin n₁, diagPt i j * eb j
  have hinner_ph (i : Fin n₂) : (inner i).phase s = castPoly
      ((∑ j : Fin n₁, diagPt i j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v) +
        (η : ℤ) • errIn i) := by
    dsimp only [inner]
    rw [foldl_materializeCt_add]
    simp only [Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib, errIn, Finset.smul_sum,
      ← Finset.sum_add_distrib, map_sum, map_add, map_mul, map_zsmul]
    exact Finset.sum_congr rfl fun j _ => by
      have hm_mul := Ciphertext.phase_mulConst s (castPoly (diagPt i j)) (baby.get j)
      simp only [Ciphertext.phase] at hm_mul
      rw [hm_mul, Vector.get_ofFn]
      exact (congrArg (castPoly (diagPt i j) * ·) (heb_ph j)).trans
        (by rw [map_add, map_zsmul, mul_add, mul_smul_comm])
  choose eg heg_ph heg_bd using fun i : Fin n₂ => rotStep_phase_and_noise_le (i.val * n₁)
    (fun _ => NeZero.pos q)
    (fun hi => hq (Or.inr ⟨Nat.pos_of_ne_zero hn1,
      by have := i.isLt; have := left_ne_zero_of_mul hi; omega⟩)) s
    (giantKeys i) (inner i) _ (hinner_ph i)
    (fun hi => ⟨e_giant i, hgiant i hi, fun k l => he_giant i k l hi⟩)
  let eTot (i : Fin n₂) := galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (errIn i) + eg i
  refine ⟨∑ i : Fin n₂, eTot i, ?_, fun idx => ?_⟩
  · simp only [hoistedBsgsDiag, hn2, hn1, or_self, ↓reduceIte]
    rw [foldl_materializeCt_add, bsgsPoly_eq_nested, Finset.smul_sum,
      map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    simp only [Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have hg := heg_ph i
      simp only [Ciphertext.phase] at hg
      rw [hg, ← map_add]
      exact congrArg castPoly (by simp only [eTot, map_add, map_zsmul, smul_add, add_assoc])
  · refine (Negacyclic.abs_sum_coeffs_le Finset.univ eTot idx
      (B := fun i => ((n₁ - 1) * 2 ^ m * B_d * K + (if i.val = 0 then 0 else K) : ℕ))
      fun i _ => (Negacyclic.abs_add_coeffs_le (abs_galoisAutomorph_le (Odd.pow odd_five)
        ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m)
        (abs_bsgsPoly_err_sum hdiag heb_bd i)) (heg_bd i) idx).trans
        (Nat.cast_le.mpr (Nat.add_le_add_left
          (by by_cases hi : i.val = 0 <;> simp [hi, hn1, K]) _))).trans_eq ?_
    rw [← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_ite_val_eq_zero, smul_eq_mul]
    exact congrArg Nat.cast (by unfold bsgsKsFactor; ring)

/-- Slotwise BGV decryption correctness for `hoistedBsgsDiag`. -/
theorem bgv_batchEquiv_decrypt_hoistedBsgsDiag {m t q b ℓ n₁ n₂ B_ksk B_d B_v : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hq : (1 < n₁ ∧ 0 < n₂) ∨ (0 < n₁ ∧ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s) s
        (invBabyKeys j) (fun k => (t : ℤ) • e_baby j k))
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (BGV.decrypt t s (hoistedBsgsDiag b ℓ n₁ n₂ invBabyKeys giantKeys diagPt ct)) row col =
      (M row).mulVec (u row) col := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := hoistedBsgsDiag_phase_and_noise_le b ℓ n₁ n₂ t B_ksk B_d
    hq s invBabyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant
    diagPt (fun i j _ => hdiag_bd i j) ct v hph
  rw [BGV.decrypt_scaled s _ _ e_ks hp (abs_bsgsPoly_le hdiag_bd hv) he hdec]
  exact batchEquiv_castPoly_bsgsPoly hm ζ hprim hn M diagPt hdiag_mod v u hmu row col

/-- Slotwise BFV decryption correctness for `hoistedBsgsDiag`. -/
theorem bfv_batchEquiv_decrypt_hoistedBsgsDiag {m t q b ℓ n₁ n₂ B_ksk B_d B_v : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hq : (1 < n₁ ∧ 0 < n₂) ∨ (0 < n₁ ∧ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s) s
        (invBabyKeys j) (e_baby j))
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (BFV.decrypt t s (hoistedBsgsDiag b ℓ n₁ n₂ invBabyKeys giantKeys diagPt ct)) row col =
      (M row).mulVec (u row) col := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := hoistedBsgsDiag_phase_and_noise_le b ℓ n₁ n₂ 1 B_ksk B_d
    hq s invBabyKeys e_baby (fun hn2 j hj => by simpa using hbaby hn2 j hj)
    he_baby giantKeys e_giant (fun i hi => by simpa using hgiant i hi) he_giant diagPt
    (fun i j _ => hdiag_bd i j) ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  have hph' : (hoistedBsgsDiag b ℓ n₁ n₂ invBabyKeys giantKeys diagPt ct).phase s =
      castPoly ((BFV.delta q t : ℤ) • bsgsPoly diagPt m0 + (bsgsPoly diagPt v + e_ks)) := by
    rw [hp, bsgsPoly_add, bsgsPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc]
  rw [BFV.decrypt_scaled s _ (bsgsPoly diagPt m0) (bsgsPoly diagPt v) e_ks hph'
    (abs_bsgsPoly_le hdiag_bd (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))
    (abs_bsgsPoly_le hdiag_bd hv) he hdec]
  exact batchEquiv_castPoly_bsgsPoly hm ζ hprim hn M diagPt hdiag_mod m0 u
    (BFV.castPoly_plainLift _) row col

/-! ### 4. Double-Hoisted Hybrid BSGS (Bossuat et al.) -/

/-- Hybrid automorphism key-switching step at shift `g`, skipping key switching when `g = 0` and
reducing `5 ^ g` via `Nat.powMod 5 g (2 * 2 ^ m)`. -/
@[expose] def hybridRotStep {m Q : ℕ} (t b ℓ P g : ℕ) (ksk : KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (ct : Ciphertext (2 ^ m) Q) : Ciphertext (2 ^ m) Q :=
  if g = 0 then ct
  else
    let rot := materializeCiphertext
      (ct.mapAut (Nat.powMod 5 g (2 * 2 ^ m)) (odd_powMod_five m g))
    materializeCiphertext (hybridKeySwitch t b ℓ P ksk rot)

/-- Total number of `modDownPoly` ciphertext pairs executed by `doubleHoistedHybridBsgsDiag`:
`0` when `n₁ = 0 ∨ n₂ = 0`, otherwise `n₂` baby-step deferred `ModDown`s (or `0` when `n₁ ≤ 1`)
plus `n₂ - 1` giant-step `ModDown`s. -/
@[expose] def doubleHoistedModDownCount (n₁ n₂ : ℕ) : ℕ :=
  if n₁ = 0 ∨ n₂ = 0 then 0 else (if n₁ ≤ 1 then 0 else n₂) + (n₂ - 1)

/-- Integer-divided `ℓ_∞` noise upper bound for `doubleHoistedHybridBsgsDiag` at secret `ℓ₁` norm
bound `B_s`. -/
@[expose] def doubleHoistedNoiseBound (d n₁ n₂ b ℓ P B_ksk B_d B_s : ℕ) : ℕ :=
  (bsgsKsFactor d n₁ n₂ B_d * (ℓ * d * (2 ^ b - 1) * B_ksk) +
    doubleHoistedModDownCount n₁ n₂ * ((P / 2) * (1 + B_s))) / P

/-- Accumulates the diagonal-weighted nonzero modulus-extended baby steps in `ZMod (Q * P)` and
applies a single deferred `modDownPoly t P Q`, returning `0` when `n₁ ≤ 1`. -/
@[expose] def doubleHoistedBabyModDown {m Q : ℕ} (t P n₁ : ℕ)
    (babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁)
    (di : Fin n₁ → Negacyclic ℤ (2 ^ m)) : Ciphertext (2 ^ m) Q :=
  if n₁ ≤ 1 then 0
  else
    let accExt : Ciphertext (2 ^ m) (Q * P) :=
      Fin.foldl n₁ (fun e j =>
        if j.val = 0 then e
        else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0
    ⟨materializePoly (modDownPoly t P Q accExt.mask),
     materializePoly (modDownPoly t P Q accExt.body)⟩

/-- Double-hoisted hybrid BSGS homomorphic diagonal transform over `ZMod (Q * P)`: decomposes
`ct.mask` **once** into `digits`, runs baby-step `keySwitchWith` and `mapAut` in `ZMod (Q * P)`
without calling `modDownPoly`, calls `doubleHoistedBabyModDown` once per giant step (skipping it
when `n₁ ≤ 1`), adds the un-switched rotated bodies and `j = 0` term, and finishes with giant-step
`hybridRotStep`. -/
@[expose] def doubleHoistedHybridBsgsDiag {m Q : ℕ} (t b ℓ P n₁ n₂ : ℕ)
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) Q) : Ciphertext (2 ^ m) Q :=
  if n₂ = 0 ∨ n₁ = 0 then 0
  else
    let digits : Vector (Negacyclic ℤ (2 ^ m)) ℓ :=
      Vector.ofFn fun k => materializePoly (polyDecomp b ℓ ct.mask k)
    let babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁ :=
      Vector.ofFn fun j =>
        if j.val = 0 then 0
        else
          let g := Nat.powMod 5 j.val (2 * 2 ^ m)
          materializeCiphertext
            ((keySwitchWith (invBabyKeys j) digits.get 0).mapAut g (odd_powMod_five m j.val))
    let bodyRot : Vector (Negacyclic (ZMod Q) (2 ^ m)) n₁ :=
      Vector.ofFn fun j =>
        if j.val = 0 then ct.body
        else
          let g := Nat.powMod 5 j.val (2 * 2 ^ m)
          materializePoly (galoisAutomorph g (odd_powMod_five m j.val) ct.body)
    Fin.foldl n₂ (fun acc i =>
      let md := doubleHoistedBabyModDown t P n₁ babyExt (diagPt i)
      let innerBody : Negacyclic (ZMod Q) (2 ^ m) :=
        Fin.foldl n₁ (fun br j =>
          materializePoly (br + castPoly (diagPt i j) * bodyRot.get j)) 0
      let mask0 : Negacyclic (ZMod Q) (2 ^ m) :=
        if h0 : 0 < n₁ then castPoly (diagPt i ⟨0, h0⟩) * ct.mask else 0
      let inner : Ciphertext (2 ^ m) Q :=
        materializeCiphertext ⟨mask0 + md.mask, innerBody + md.body⟩
      materializeCiphertext (acc + hybridRotStep t b ℓ P (i.val * n₁) (giantKeys i) inner)) 0

/-- Exact `t`-scaled phase and integer `P`-scaled noise bound for `hybridRotStep`, skipping key
switching and incurring zero error when `g = 0`. -/
theorem hybridRotStep_phase_and_noise_le {m Q t b ℓ P B_ksk : ℕ} [NeZero Q]
    (g : ℕ) (hP : g ≠ 0 → 0 < P) (hcop : g ≠ 0 → Nat.Coprime t P) (hQ : g ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m)) (ksk : KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : g ≠ 0 → IsKSK b (castPoly s)
      ((P : ZMod (Q * P)) • galoisAutomorph (5 ^ g) (Odd.pow odd_five) (castPoly s)) ksk
      fun k => (t : ℤ) • e_int k)
    (he : ∀ k l, g ≠ 0 → |(e_int k).coeffs l| ≤ B_ksk) (ct : Ciphertext (2 ^ m) Q) :
    ∃ qg : Negacyclic ℤ (2 ^ m),
      (hybridRotStep t b ℓ P g ksk ct).phase (castPoly s) =
        galoisAutomorph (5 ^ g) (Odd.pow odd_five) (ct.phase (castPoly s)) -
          (t : ZMod Q) • castPoly qg ∧
      ∀ l, (P : ℤ) * |qg.coeffs l| ≤
        if g = 0 then 0
        else ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) +
          ((P / 2 : ℕ) : ℤ) * (1 + ∑ r : Fin (2 ^ m), |s.coeffs r|) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hybridRotStep, hg], fun _ => by simp [hg]⟩
  · have hk' : IsKSK b (castPoly s)
        ((P : ZMod (Q * P)) • castPoly (galoisAutomorph (5 ^ g) (Odd.pow odd_five) s)) ksk
        fun k => (t : ℤ) • e_int k := by
      simpa only [castPoly, mapPoly_galoisAutomorph] using hksk hg
    obtain ⟨qg, hph, hbd⟩ := phase_hybridKeySwitch t b ℓ P (hP hg) (hcop hg) (hQ hg) ksk
      (ct.mapAut (5 ^ g) (Odd.pow odd_five)) (galoisAutomorph (5 ^ g) (Odd.pow odd_five) s) s e_int
      hk' (fun k l => he k l hg)
    refine ⟨qg, ?_, fun l => by simpa only [hg, ↓reduceIte] using hbd l⟩
    simpa only [hybridRotStep, hg, ↓reduceIte, materializeCiphertext_eq, Ciphertext.mapAut,
      galoisAutomorph_powMod_five, ← Ciphertext.phase_mapAut, castPoly,
      mapPoly_galoisAutomorph] using hph

/-- Exact phase identity for one modulus-extended hoisted baby-step rotation before `ModDown`. -/
theorem doubleHoistedBabyStep_phase {m Q t b ℓ P : ℕ} (j : ℕ)
    (s : Negacyclic ℤ (2 ^ m)) (ksk : KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (u e_j : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : IsKSK b (castPoly (galoisAutomorph (invPowModFive m j) (odd_invPowModFive m j) s))
      ((P : ZMod (Q * P)) • castPoly s) ksk fun k => (t : ℤ) • e_j k) :
    (materializeCiphertext ((keySwitchWith ksk u 0).mapAut
      (Nat.powMod 5 j (2 * 2 ^ m)) (odd_powMod_five m j))).phase (castPoly s) =
      castPoly (-((P : ℤ) • (galoisAutomorph (5 ^ j) (Odd.pow odd_five)
        (∑ k : Fin ℓ, ((2 ^ (k.val * b) : ℕ) : ℤ) • u k) *
        galoisAutomorph (5 ^ j) (Odd.pow odd_five) s)) -
        (t : ℤ) • galoisAutomorph (5 ^ j) (Odd.pow odd_five) (u ⬝ᵥ e_j)) := by
  have hraw := phase_keySwitchWith
    (fun k => (2 ^ (k.val * b) : ZMod (Q * P)) * (P : ZMod (Q * P)))
    (castPoly (galoisAutomorph (invPowModFive m j) (odd_invPowModFive m j) s))
    (castPoly s) ksk u (fun k => castPoly ((t : ℤ) • e_j k))
    (fun k => by simpa only [mul_smul] using hksk k) 0
  have hraw' : (keySwitchWith ksk u 0).phase
      (castPoly (galoisAutomorph (invPowModFive m j) (odd_invPowModFive m j) s)) =
      castPoly (-((P : ℤ) • ((∑ k : Fin ℓ, ((2 ^ (k.val * b) : ℕ) : ℤ) • u k) * s)) -
        (t : ℤ) • (u ⬝ᵥ e_j)) := by
    rw [hraw]
    simp only [dotProduct, Ciphertext.phase_zero, Ciphertext.mask_zero, zero_add, zero_sub,
      neg_mul, map_sub, map_neg, map_zsmul, map_mul, map_sum,
      ← Int.cast_smul_eq_zsmul (ZMod (Q * P)), Int.cast_natCast, Finset.sum_mul, Finset.smul_sum,
      smul_mul_assoc, mul_smul_comm]
    exact congrArg (· - _) (congrArg Neg.neg (Finset.sum_congr rfl fun k _ => by
      rw [mul_smul, smul_comm]
      simp only [Nat.cast_pow, Nat.cast_ofNat]))
  have hmap := Ciphertext.phase_mapAut (Nat.powMod 5 j (2 * 2 ^ m)) (odd_powMod_five m j)
    (galoisAutomorph (invPowModFive m j) (odd_invPowModFive m j) (castPoly s))
    (keySwitchWith ksk u 0)
  rw [galoisAutomorph_invPowModFive_cancel j (castPoly s), ← mapPoly_galoisAutomorph] at hmap
  rw [materializeCiphertext_eq, hmap, hraw']
  simp only [galoisAutomorph_powMod_five, ← mapPoly_galoisAutomorph, map_sub, map_neg,
    map_zsmul, map_mul, castPoly]

private theorem doubleHoisted_acc_phase {m Q t P n₁ : ℕ}
    (s U : Negacyclic ℤ (2 ^ m)) (babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁)
    (eb di : Fin n₁ → Negacyclic ℤ (2 ^ m)) (heb0 : ∀ j : Fin n₁, j.val = 0 → eb j = 0)
    (hbj_ph : ∀ j : Fin n₁, j.val ≠ 0 → (babyExt.get j).phase (castPoly s) =
      castPoly (-((P : ℤ) • (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) U *
        galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)) - (t : ℤ) • eb j)) :
    (Fin.foldl n₁ (fun e j => if j.val = 0 then e
      else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0).phase
        (castPoly s) =
      castPoly (-((P : ℤ) • (∑ j : Fin n₁, if j.val = 0 then 0 else di j *
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) U *
          galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)) +
        (t : ℤ) • (∑ j : Fin n₁, di j * eb j))) := by
  rw [show Fin.foldl n₁ (fun e j => if j.val = 0 then e
        else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0 =
      Fin.foldl n₁ (fun e j => materializeCiphertext (e +
        if j.val = 0 then 0 else (babyExt.get j).mulConst (castPoly (di j)))) 0 from
      congrArg (Fin.foldl n₁ · 0) (funext fun e => funext fun j => by
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceIte, materializeCiphertext_eq]
          exact Ciphertext.ext (add_zero _).symm (add_zero _).symm
        · simp [hj, materializeCiphertext_eq]),
    foldl_materializeCt_add,
    show -((P : ℤ) • (∑ j : Fin n₁, if j.val = 0 then 0 else di j *
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) U *
          galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)) +
        (t : ℤ) • (∑ j : Fin n₁, di j * eb j)) =
      -(P : ℤ) • (∑ j : Fin n₁, if j.val = 0 then 0 else di j *
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) U *
          galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)) -
      (t : ℤ) • (∑ j : Fin n₁, di j * eb j) by
        simp only [neg_smul, sub_eq_add_neg, neg_add], map_sub, map_zsmul, map_zsmul]
  simp only [Ciphertext.phase, Finset.sum_mul, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases hj : j.val = 0
    · simp [hj, heb0 j hj]
    · have hmul := Ciphertext.phase_mulConst (castPoly s) (castPoly (di j)) (babyExt.get j)
      have hbj := hbj_ph j hj
      simp only [Ciphertext.phase] at hmul hbj
      simp only [hj, ↓reduceIte, hmul, hbj, map_sub, map_neg, map_zsmul, map_mul,
        mul_sub, mul_neg, mul_smul_comm, ← Int.cast_smul_eq_zsmul (ZMod (Q * P)), Int.cast_neg,
        Int.cast_natCast, neg_smul]

/-- Phase and single-`ModDown` integer `P`-scaled noise bound for `doubleHoistedBabyModDown`:
all `n₁ - 1` extended baby steps share a single rounding term
`(P / 2) * (1 + ∑ r, |s.coeffs r|)`. -/
theorem doubleHoistedBabyModDown_phase_and_noise_le {m Q t P n₁ K B_d : ℕ}
    (hP : 1 < n₁ → 0 < P) (hcop : 1 < n₁ → Nat.Coprime t P)
    (s U : Negacyclic ℤ (2 ^ m))
    (babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁)
    (eb di : Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hbj_ph : ∀ j : Fin n₁, j.val ≠ 0 → (babyExt.get j).phase (castPoly s) =
      castPoly (-((P : ℤ) • (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) U *
        galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)) - (t : ℤ) • eb j))
    (heb_bd : ∀ j idx, |(eb j).coeffs idx| ≤ if j.val = 0 then (0 : ℤ) else (K : ℤ))
    (hdi : ∀ j, j.val ≠ 0 → ∀ l, |(di j).coeffs l| ≤ B_d) :
    ∃ q_i : Negacyclic ℤ (2 ^ m),
      (doubleHoistedBabyModDown t P n₁ babyExt di).phase (castPoly s) =
        -(∑ j : Fin n₁, if j.val = 0 then 0
          else castPoly (di j) * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly U) *
            galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s)) -
          (t : ZMod Q) • castPoly q_i ∧
      ∀ l, (P : ℤ) * |q_i.coeffs l| ≤
        if n₁ ≤ 1 then 0
        else (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) +
          ((P / 2 : ℕ) : ℤ) * (1 + ∑ r : Fin (2 ^ m), |s.coeffs r|) := by
  by_cases hn1 : n₁ ≤ 1
  · refine ⟨0, (by simp [doubleHoistedBabyModDown, hn1] :
      (doubleHoistedBabyModDown t P n₁ babyExt di).phase (castPoly s) = 0).trans <| by
      rw [map_zero, smul_zero, sub_zero, Finset.sum_eq_zero fun j _ => by
        simp [Nat.lt_one_iff.mp (j.isLt.trans_le hn1)], neg_zero],
      fun _ => by simp [hn1]⟩
  have hgt : 1 < n₁ := by omega
  let accExt := Fin.foldl n₁ (fun e j => if j.val = 0 then e
    else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0
  let R_baby := ∑ j : Fin n₁, di j * eb j
  let T_main := ∑ j : Fin n₁, if j.val = 0 then 0 else di j *
    (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) U *
      galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s)
  let a := centerLiftPoly accExt.mask
  let b_p := centerLiftPoly accExt.body
  obtain ⟨K_q, hK_q⟩ := exists_quot_of_castPoly_eq (Q * P) (b_p - a * s)
    (-((P : ℤ) • T_main + (t : ℤ) • R_baby)) (by
      rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      exact doubleHoisted_acc_phase s U babyExt eb di
        (fun j hj => Negacyclic.ext (funext fun idx =>
          abs_nonpos_iff.mp (by simpa [hj] using heb_bd j idx))) hbj_ph)
  let a' := bgvRNSModDownPolyInt t P a
  let b' := bgvRNSModDownPolyInt t P b_p
  let δa := Negacyclic.ofCoeffs fun l => bgvRNSModDownDelta t P (a.coeffs l : ZMod P)
  let δb := Negacyclic.ofCoeffs fun l => bgvRNSModDownDelta t P (b_p.coeffs l : ZMod P)
  have hPerr : (P : ℤ) • ((Q : ℤ) • K_q - T_main - (b' - a' * s)) =
      (t : ℤ) • (R_baby - (δb - δa * s)) := by
    rw [smul_sub, smul_sub, bgvRNSModDownPoly_phase_eq t P (hcop hgt) a b_p s, hK_q,
      Nat.cast_mul, mul_comm, mul_smul]
    simp only [smul_sub]
    abel
  have hR_bd (l : Fin (2 ^ m)) : |(R_baby - (δb - δa * s)).coeffs l| ≤
      (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) +
        ((P / 2 : ℕ) : ℤ) * (1 + ∑ r : Fin (2 ^ m), |s.coeffs r|) := by
    have h1 := abs_bsgsPoly_err_sum (n₂ := 1) (diagPt := fun _ => di) (eb := eb)
      (fun _ => hdi) heb_bd 0 l
    rw [Negacyclic.coeffs_sub, Pi.sub_apply]
    linarith [abs_sub (R_baby.coeffs l) ((δb - δa * s).coeffs l),
      abs_bgvRNSModDownPoly_delta_sub_mul_le t P (hP hgt) a b_p s l]
  obtain ⟨q_i, hq_eq, hq_bd⟩ := factor_coprime_smul (hcop hgt) hPerr hR_bd
  refine ⟨q_i, ?_, fun l => by simpa only [hn1, ↓reduceIte] using hq_bd l⟩
  simp only [doubleHoistedBabyModDown, hn1, ↓reduceIte, modDownPoly, Ciphertext.phase,
    materializePoly_eq]
  change castPoly (q := Q) b' - castPoly (q := Q) a' * castPoly (q := Q) s = _
  rw [← map_mul, ← map_sub, show b' - a' * s = -T_main - (t : ℤ) • q_i + (Q : ℤ) • K_q by
      rw [← hq_eq]; abel, map_add, map_sub, map_neg, map_zsmul,
    ← Int.cast_smul_eq_zsmul (ZMod Q), Int.cast_natCast, castPoly_smul_self, add_zero]
  exact congrArg (· - (t : ZMod Q) • castPoly q_i) <| congrArg Neg.neg <| by
    simp only [T_main, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      split_ifs <;> simp [map_mul, mapPoly_galoisAutomorph, mul_assoc]

private theorem doubleHoisted_inner_phase {m Q t n₁ : ℕ} (hn1p : 0 < n₁)
    (s : Negacyclic ℤ (2 ^ m)) (di : Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly s) = castPoly v) (md : Ciphertext (2 ^ m) Q)
    (qi : Negacyclic ℤ (2 ^ m))
    (hqi : md.phase (castPoly s) =
      -(∑ j : Fin n₁, if j.val = 0 then 0
        else castPoly (di j) * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) ct.mask *
          galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s)) -
        (t : ZMod Q) • castPoly qi) :
    let bodyRot : Vector (Negacyclic (ZMod Q) (2 ^ m)) n₁ := Vector.ofFn fun j =>
      if j.val = 0 then ct.body else materializePoly (galoisAutomorph
        (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val) ct.body)
    let innerBody := Fin.foldl n₁ (fun br j =>
      materializePoly (br + castPoly (di j) * bodyRot.get j)) 0
    (materializeCiphertext ⟨castPoly (di ⟨0, hn1p⟩) * ct.mask + md.mask, innerBody + md.body⟩).phase
        (castPoly s) =
      castPoly (∑ j : Fin n₁, di j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v) -
        (t : ZMod Q) • castPoly qi := by
  intro bodyRot innerBody
  have hbr : innerBody = ∑ j : Fin n₁,
      castPoly (di j) * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) ct.body :=
    (foldl_materializePoly_add n₁ fun j => castPoly (di j) * bodyRot.get j).trans <|
      Finset.sum_congr rfl fun j _ => (congrArg (castPoly (di j) * ·) (Vector.get_ofFn _ j)).trans
        (by by_cases hj : j.val = 0 <;> simp [hj, materializePoly_eq, galoisAutomorph_powMod_five])
  have hmask0 : castPoly (q := Q) (di ⟨0, hn1p⟩) * ct.mask * castPoly s = ∑ j : Fin n₁,
      if j.val = 0 then castPoly (di j) * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) ct.mask *
        galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s) else 0 := by
    rw [Finset.sum_eq_single ⟨0, hn1p⟩ (fun j _ hj => by simp [Fin.ext_iff.not.mp hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [materializeCiphertext_eq, hbr, Ciphertext.phase, show _ + md.body - (_ + md.mask) * _ =
      (∑ j : Fin n₁, castPoly (di j) * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) ct.body) -
      castPoly (di ⟨0, hn1p⟩) * ct.mask * castPoly s + md.phase (castPoly s) by
    rw [Ciphertext.phase]; ring, hqi, hmask0,
    show ∀ a b c d : Negacyclic (ZMod Q) (2 ^ m), a - b + (-c - d) = a - (b + c) - d by
      intro a b c d; abel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, map_sum]
  exact congrArg (· - (t : ZMod Q) • castPoly qi) (Finset.sum_congr rfl fun j _ => by
    rw [map_mul, mapPoly_galoisAutomorph, ← hph, Ciphertext.phase, map_sub, map_mul, mul_sub]
    split_ifs <;> ring)

/-- Aggregates the `n₂` rotated baby-step `ModDown` errors `qi` and giant-step errors `qg` into
the total `doubleHoistedHybridBsgsDiag` integer `P`-scaled noise bound. -/
theorem doubleHoistedNoise_sum_le {m P n₁ n₂ K B_d : ℕ} (hn1 : 0 < n₁)
    (s : Negacyclic ℤ (2 ^ m)) (qi qg : Fin n₂ → Negacyclic ℤ (2 ^ m))
    (hqi_bd : ∀ i r, (P : ℤ) * |(qi i).coeffs r| ≤
      if n₁ ≤ 1 then 0
      else (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) +
        ((P / 2 : ℕ) : ℤ) * (1 + ∑ k : Fin (2 ^ m), |s.coeffs k|))
    (hqg_bd : ∀ i r, (P : ℤ) * |(qg i).coeffs r| ≤
      if i.val = 0 then 0
      else (K : ℤ) + ((P / 2 : ℕ) : ℤ) * (1 + ∑ k : Fin (2 ^ m), |s.coeffs k|))
    (idx : Fin (2 ^ m)) :
    (P : ℤ) * |(∑ i : Fin n₂,
        -(galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (qi i) + qg i)).coeffs idx| ≤
      ((bsgsKsFactor (2 ^ m) n₁ n₂ B_d * K : ℕ) : ℤ) +
        (doubleHoistedModDownCount n₁ n₂ : ℤ) *
          ((P / 2 : ℕ) : ℤ) * (1 + ∑ r : Fin (2 ^ m), |s.coeffs r|) := by
  by_cases hn2 : n₂ = 0
  · subst hn2; simp [doubleHoistedModDownCount, bsgsKsFactor]
  let M_rd : ℤ := ((P / 2 : ℕ) : ℤ) * (1 + ∑ r : Fin (2 ^ m), |s.coeffs r|)
  let eTot (i : Fin n₂) := -(galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (qi i) + qg i)
  have hPmul : (P : ℤ) * |(∑ i : Fin n₂, eTot i).coeffs idx| ≤
      ∑ i : Fin n₂, (P : ℤ) * |(eTot i).coeffs idx| := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Negacyclic.abs_sum_coeffs_le Finset.univ eTot idx (fun _ _ => le_rfl))
      (Int.natCast_nonneg P)
  have hstep (i : Fin n₂) : (P : ℤ) * |(eTot i).coeffs idx| ≤
      (if n₁ ≤ 1 then 0 else (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) + M_rd) +
        (if i.val = 0 then 0 else (K : ℤ) + M_rd) := by
    have htri : |(eTot i).coeffs idx| ≤
        |(galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (qi i)).coeffs idx| +
          |(qg i).coeffs idx| := by
      simp only [eTot, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg, Negacyclic.coeffs_add,
        Pi.add_apply]
      exact abs_add_le _ _
    obtain ⟨r0, _, hr0⟩ := Finset.exists_max_image Finset.univ
      (fun r : Fin (2 ^ m) => ((qi i).coeffs r).natAbs)
      ⟨⟨0, Nat.two_pow_pos m⟩, Finset.mem_univ _⟩
    have hle := abs_galoisAutomorph_le (k := 5 ^ (i.val * n₁)) (Odd.pow odd_five)
      ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) (p := qi i)
      (B := ((qi i).coeffs r0).natAbs)
      (fun r => by
        rw [← Int.natCast_natAbs ((qi i).coeffs r)]
        exact Int.ofNat_le.mpr (hr0 r (Finset.mem_univ r))) idx
    have hga : (P : ℤ) *
          |(galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (qi i)).coeffs idx| ≤
        if n₁ ≤ 1 then 0 else (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) + M_rd :=
      (mul_le_mul_of_nonneg_left (by simpa [Int.natCast_natAbs] using hle)
        (Int.natCast_nonneg P)).trans (by simpa [M_rd] using hqi_bd i r0)
    have hgb : (P : ℤ) * |(qg i).coeffs idx| ≤ if i.val = 0 then 0 else (K : ℤ) + M_rd := by
      simpa [M_rd] using hqg_bd i idx
    nlinarith [Int.natCast_nonneg P]
  refine hPmul.trans ((Finset.sum_le_sum fun i _ => hstep i).trans_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_val_eq_zero, doubleHoistedModDownCount, hn1.ne', hn2, or_self, ↓reduceIte]
  by_cases h1 : n₁ ≤ 1
  · simp [h1, show n₁ - 1 = 0 by omega, bsgsKsFactor, M_rd]
    ring
  · simp [h1, bsgsKsFactor, M_rd]
    ring

private theorem doubleHoisted_phase_eq_of_count_zero {m Q t b ℓ P n₁ n₂ : ℕ}
    (hmd0 : doubleHoistedModDownCount n₁ n₂ = 0)
    (s : Negacyclic ℤ (2 ^ m))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly s) = castPoly v) :
    (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct).phase
        (castPoly s) = castPoly (bsgsPoly diagPt v) := by
  by_cases h0 : n₂ = 0 ∨ n₁ = 0
  · rcases h0 with rfl | rfl <;> simp [doubleHoistedHybridBsgsDiag, bsgsPoly]
  obtain ⟨hn2, hn1⟩ := not_or.mp h0
  have h1 : n₁ = 1 ∧ n₂ = 1 := by
    simp only [doubleHoistedModDownCount, hn1, hn2, or_self, ↓reduceIte] at hmd0
    split_ifs at hmd0 <;> omega
  rcases h1 with ⟨rfl, rfl⟩
  simp only [doubleHoistedHybridBsgsDiag, doubleHoistedBabyModDown, one_ne_zero, or_self,
    ↓reduceIte, le_refl, zero_lt_one, ↓reduceDIte, Fin.foldl_succ_last, Fin.foldl_zero,
    Fin.isValue, Fin.last_zero, Fin.val_zero, zero_mul, hybridRotStep, materializeCiphertext_eq,
    materializePoly_eq, Ciphertext.phase, Ciphertext.mask_add, Ciphertext.body_add,
    Ciphertext.mask_zero, Ciphertext.body_zero, zero_add, add_zero, bsgsPoly, Fin.sum_univ_one,
    map_mul]
  rw [Vector.get_ofFn]
  simp only [Fin.val_zero, ↓reduceIte, show (⟨0, zero_lt_one⟩ : Fin 1) = 0 from rfl,
    galoisAutomorph_powMod_five, pow_zero, galoisAutomorph_one]
  rw [← hph, Ciphertext.phase]
  ring

/-- Exact `t`-scaled phase and integer `P`-scaled noise bound for `doubleHoistedHybridBsgsDiag`:
each giant step incurs only a single `ModDown` rounding term `(P / 2) * (1 + ∑ r, |s.coeffs r|)`
(independent of `(n₁ - 1) * 2 ^ m * B_d`), giving `doubleHoistedModDownCount n₁ n₂` rounding terms
in total. -/
theorem doubleHoistedHybridBsgsDiag_phase_and_noise_le {m Q t b ℓ P n₁ n₂ B_ksk B_d : ℕ}
    (hQpos : doubleHoistedModDownCount n₁ n₂ ≠ 0 → 0 < Q)
    (hP : doubleHoistedModDownCount n₁ n₂ ≠ 0 → 0 < P)
    (hcop : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Nat.Coprime t P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s))
        ((P : ZMod (Q * P)) • castPoly s) (invBabyKeys j) fun k => (t : ℤ) • e_baby j k)
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s)
        ((P : ZMod (Q * P)) • galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s))
        (giantKeys i) fun k => (t : ℤ) • e_giant i k)
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : ∀ i j, j.val ≠ 0 → ∀ idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly s) = castPoly v) :
    ∃ e_dh : Negacyclic ℤ (2 ^ m),
      (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct).phase
          (castPoly s) = castPoly (bsgsPoly diagPt v + (t : ℤ) • e_dh) ∧
      ∀ idx : Fin (2 ^ m), (P : ℤ) * |e_dh.coeffs idx| ≤
        ((bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) +
          (doubleHoistedModDownCount n₁ n₂ : ℤ) *
            ((P / 2 : ℕ) : ℤ) * (1 + ∑ r : Fin (2 ^ m), |s.coeffs r|) := by
  by_cases hmd0 : doubleHoistedModDownCount n₁ n₂ = 0
  · exact ⟨0, by simpa only [smul_zero, add_zero] using
      doubleHoisted_phase_eq_of_count_zero hmd0 s invBabyKeys giantKeys diagPt ct v hph,
      fun _ => (by simp : (P : ℤ) * |(0 : Negacyclic ℤ (2 ^ m)).coeffs _| = 0).trans_le
        (by positivity)⟩
  have h0 : ¬ (n₂ = 0 ∨ n₁ = 0) := by
    intro h
    exact hmd0 (by simp [doubleHoistedModDownCount, h.symm])
  obtain ⟨hn2, hn1⟩ := not_or.mp h0
  have hn1p : 0 < n₁ := Nat.pos_of_ne_zero hn1
  have : NeZero Q := ⟨(hQpos hmd0).ne'⟩
  let u := polyDecomp b ℓ ct.mask
  let U : Negacyclic ℤ (2 ^ m) := ∑ k : Fin ℓ, ((2 ^ (k.val * b) : ℕ) : ℤ) • u k
  have hU : castPoly (q := Q) U = ct.mask := (map_sum ..).trans <| (Finset.sum_congr rfl fun k _ =>
    by rw [map_zsmul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod Q), Nat.cast_pow,
      Nat.cast_ofNat]).trans (polyDecomp_recompose b ℓ (hq hmd0) ct.mask)
  let eb (j : Fin n₁) :=
    if j.val = 0 then 0 else galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (u ⬝ᵥ e_baby j)
  let digits := Vector.ofFn fun k => materializePoly (u k)
  let babyExt := Vector.ofFn fun j : Fin n₁ => if j.val = 0 then (0 : Ciphertext (2 ^ m) (Q * P))
    else materializeCiphertext ((keySwitchWith (invBabyKeys j) digits.get 0).mapAut
      (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val))
  let bodyRot := Vector.ofFn fun j : Fin n₁ => if j.val = 0 then ct.body else materializePoly
    (galoisAutomorph (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val) ct.body)
  let md (i : Fin n₂) := doubleHoistedBabyModDown t P n₁ babyExt (diagPt i)
  let inner (i : Fin n₂) := materializeCiphertext ⟨castPoly (diagPt i ⟨0, hn1p⟩) * ct.mask +
    (md i).mask, Fin.foldl n₁ (fun br j => materializePoly (br + castPoly (diagPt i j) *
      bodyRot.get j)) 0 + (md i).body⟩
  choose qi hqi_ph hqi_bd using fun i : Fin n₂ => doubleHoistedBabyModDown_phase_and_noise_le
    (fun _ => hP hmd0) (fun _ => hcop hmd0) s U babyExt eb (diagPt i)
    (fun j hj => by
      simpa only [babyExt, digits, Vector.get_ofFn, hj, ↓reduceIte, materializePoly_eq,
        show (Vector.ofFn u).get = u from funext (Vector.get_ofFn u), eb] using
        doubleHoistedBabyStep_phase j.val s (invBabyKeys j) u (e_baby j)
          (hbaby (Nat.pos_of_ne_zero hn2) j hj))
    (fun j idx => if hj : j.val = 0 then by simp [eb, hj] else by
      simpa only [eb, hj, ↓reduceIte] using abs_galoisAutomorph_dotProduct_le ct.mask (e_baby j)
        (fun k r => he_baby (Nat.pos_of_ne_zero hn2) j k r hj) j.val idx) (hdiag i)
  choose qg hqg_ph hqg_bd using fun i : Fin n₂ => hybridRotStep_phase_and_noise_le (i.val * n₁)
    (fun _ => hP hmd0) (fun _ => hcop hmd0) (fun _ => hq hmd0)
    s (giantKeys i) (e_giant i) (hgiant i) (he_giant i) (inner i)
  refine ⟨∑ i : Fin n₂, -(galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (qi i) + qg i),
    ?_, doubleHoistedNoise_sum_le hn1p s qi qg hqi_bd
      (fun i r => by simpa [mul_eq_zero, hn1] using hqg_bd i r)⟩
  simp only [doubleHoistedHybridBsgsDiag, hn2, hn1, or_self, ↓reduceIte, hn1p, ↓reduceDIte]
  rw [foldl_materializeCt_add, bsgsPoly_eq_nested, Finset.smul_sum, map_add, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  simp only [Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => (hqg_ph i).trans ?_
  have hqi' : (md i).phase (castPoly s) = -(∑ j : Fin n₁, if j.val = 0 then 0
      else castPoly (diagPt i j) * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) ct.mask *
        galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s)) -
        (t : ZMod Q) • castPoly (qi i) :=
    hU ▸ hqi_ph i
  rw [doubleHoisted_inner_phase hn1p s (diagPt i) ct v hph (md i) (qi i) hqi']
  simp only [map_sub, map_neg, map_add, ← mapPoly_galoisAutomorph,
    ← Int.cast_natCast (R := ZMod Q), Int.cast_smul_eq_zsmul, map_zsmul, smul_neg, smul_add]
  abel

/-- Strict count-coefficient inequality comparing `doubleHoistedModDownCount n₁ n₂` against
`bsgsKsFactor d n₁ n₂ B_d` whenever `2 ≤ d`, `1 < n₁`, `1 ≤ n₂`, and `1 ≤ B_d`. This compares
the rounding-error count coefficients in the upper bounds (no unhoisted hybrid BSGS transform is
defined). -/
theorem doubleHoistedModDownCount_lt_bsgsKsFactor {d n₁ n₂ B_d : ℕ}
    (hd : 2 ≤ d) (hn₁ : 1 < n₁) (hn₂ : 1 ≤ n₂) (hBd : 1 ≤ B_d) :
    doubleHoistedModDownCount n₁ n₂ < bsgsKsFactor d n₁ n₂ B_d := by
  have h1 : 2 ≤ (n₁ - 1) * d * B_d :=
    calc 2 = 1 * 2 * 1 := by norm_num
      _ ≤ (n₁ - 1) * d * B_d := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hd) hBd
  simp only [doubleHoistedModDownCount, show ¬ (n₁ = 0 ∨ n₂ = 0) by omega, ↓reduceIte,
    not_le.mpr hn₁, bsgsKsFactor]
  have hmul : 2 * n₂ ≤ n₂ * ((n₁ - 1) * d * B_d) := by
    have := Nat.mul_le_mul_left n₂ h1
    linarith
  have hassoc : n₂ * (n₁ - 1) * d * B_d = n₂ * ((n₁ - 1) * d * B_d) := by ring
  rw [hassoc]
  omega

private theorem doubleHoisted_phase_and_noise_nat_le {m Q t b ℓ P n₁ n₂ B_ksk B_d B_s : ℕ}
    (hQpos : doubleHoistedModDownCount n₁ n₂ ≠ 0 → 0 < Q)
    (hP : doubleHoistedModDownCount n₁ n₂ ≠ 0 → 0 < P)
    (hcop : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Nat.Coprime t P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (hs : doubleHoistedModDownCount n₁ n₂ ≠ 0 → ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s))
        ((P : ZMod (Q * P)) • castPoly s) (invBabyKeys j) fun k => (t : ℤ) • e_baby j k)
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s)
        ((P : ZMod (Q * P)) • galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s))
        (giantKeys i) fun k => (t : ℤ) • e_giant i k)
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : ∀ i j, j.val ≠ 0 → ∀ idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly s) = castPoly v) :
    ∃ e_dh : Negacyclic ℤ (2 ^ m),
      (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct).phase
          (castPoly s) = castPoly (bsgsPoly diagPt v + (t : ℤ) • e_dh) ∧
      ∀ idx : Fin (2 ^ m),
        |e_dh.coeffs idx| ≤ (doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s : ℤ) := by
  by_cases hmd0 : doubleHoistedModDownCount n₁ n₂ = 0
  · refine ⟨0, ?_, fun _ => by simp⟩
    simpa only [smul_zero, add_zero] using
      doubleHoisted_phase_eq_of_count_zero hmd0 s invBabyKeys giantKeys diagPt ct v hph
  obtain ⟨e_dh, hp, he⟩ := doubleHoistedHybridBsgsDiag_phase_and_noise_le hQpos hP hcop hq s
    invBabyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant diagPt hdiag ct v hph
  refine ⟨e_dh, hp, fun idx => ?_⟩
  have hmul : (P : ℤ) * |e_dh.coeffs idx| ≤
      ((bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
        doubleHoistedModDownCount n₁ n₂ * ((P / 2) * (1 + B_s)) : ℕ) : ℤ) := by
    refine (he idx).trans ?_
    have hmul_s := mul_le_mul_of_nonneg_left (add_le_add_left (hs hmd0) 1)
      (mul_nonneg (Int.natCast_nonneg (doubleHoistedModDownCount n₁ n₂))
        (Int.natCast_nonneg (P / 2)))
    have hrhs : (doubleHoistedModDownCount n₁ n₂ : ℤ) * ((P / 2 : ℕ) : ℤ) * (1 + (B_s : ℤ)) =
        ((doubleHoistedModDownCount n₁ n₂ * ((P / 2) * (1 + B_s)) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [Nat.cast_add, ← hrhs]
    linarith
  have hnat : |e_dh.coeffs idx|.toNat * P ≤
      bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) +
        doubleHoistedModDownCount n₁ n₂ * ((P / 2) * (1 + B_s)) := by
    rw [mul_comm]
    exact Int.ofNat_le.mp <| by
      simpa only [Nat.cast_mul, Int.toNat_of_nonneg (abs_nonneg (e_dh.coeffs idx))] using hmul
  rw [← Int.toNat_of_nonneg (abs_nonneg (e_dh.coeffs idx))]
  exact Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le (hP hmd0)).mpr hnat)

/-- Slotwise BGV decryption correctness for `doubleHoistedHybridBsgsDiag` at secret `ℓ₁` norm
bound `B_s`. -/
theorem bgv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag
    {m t Q b ℓ P n₁ n₂ B_ksk B_d B_s B_v : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (hP : doubleHoistedModDownCount n₁ n₂ ≠ 0 → 0 < P)
    (hcop : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Nat.Coprime t P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (hs : doubleHoistedModDownCount n₁ n₂ ≠ 0 → ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s))
        ((P : ZMod (Q * P)) • castPoly s) (invBabyKeys j) fun k => (t : ℤ) • e_baby j k)
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s)
        ((P : ZMod (Q * P)) • galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s))
        (giantKeys i) fun k => (t : ℤ) • e_giant i k)
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase (castPoly s) = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s * t) < Q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (BGV.decrypt t (castPoly s)
          (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct)) row col =
      (M row).mulVec (u row) col := by
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨e_dh, hp, he⟩ := doubleHoisted_phase_and_noise_nat_le
    (fun _ => by omega) hP hcop hq s hs invBabyKeys e_baby hbaby he_baby giantKeys e_giant hgiant
    he_giant diagPt (fun i j _ => hdiag_bd i j) ct v hph
  rw [BGV.decrypt_scaled (castPoly s) _ _ e_dh hp (abs_bsgsPoly_le hdiag_bd hv) he hdec]
  exact batchEquiv_castPoly_bsgsPoly hm ζ hprim hn M diagPt hdiag_mod v u hmu row col

/-- Slotwise BFV decryption correctness for `doubleHoistedHybridBsgsDiag` at secret `ℓ₁` norm
bound `B_s`. Because BFV executes `doubleHoistedHybridBsgsDiag` with plaintext factor `1`, no
`Nat.Coprime t P` assumption is needed. -/
theorem bfv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag
    {m t Q b ℓ P n₁ n₂ B_ksk B_d B_s B_v : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (hP : doubleHoistedModDownCount n₁ n₂ ≠ 0 → 0 < P)
    (hq : doubleHoistedModDownCount n₁ n₂ ≠ 0 → Q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (hs : doubleHoistedModDownCount n₁ n₂ ≠ 0 → ∑ r : Fin (2 ^ m), |s.coeffs r| ≤ (B_s : ℤ))
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly (galoisAutomorph (invPowModFive m j.val) (odd_invPowModFive m j.val) s))
        ((P : ZMod (Q * P)) • castPoly s) (invBabyKeys j) (e_baby j))
    (he_baby : 0 < n₂ → ∀ j k l, j.val ≠ 0 → |(e_baby j k).coeffs l| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s)
        ((P : ZMod (Q * P)) • galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s))
        (giantKeys i) (e_giant i))
    (he_giant : ∀ i k l, i.val * n₁ ≠ 0 → |(e_giant i k).coeffs l| ≤ B_ksk)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) Q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (castPoly s) =
      castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        doubleHoistedNoiseBound (2 ^ m) n₁ n₂ b ℓ P B_ksk B_d B_s) +
        (Q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < Q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (BFV.decrypt t (castPoly s)
          (doubleHoistedHybridBsgsDiag 1 b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct)) row col =
      (M row).mulVec (u row) col := by
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨e_dh, hp, he⟩ := doubleHoisted_phase_and_noise_nat_le (t := 1)
    (fun _ => by omega) hP (fun _ => Nat.coprime_one_left P) hq s hs invBabyKeys e_baby
    (fun hn2 j hj => by simpa using hbaby hn2 j hj) he_baby giantKeys e_giant
    (fun i hi => by simpa using hgiant i hi) he_giant diagPt (fun i j _ => hdiag_bd i j) ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  have hph' : (doubleHoistedHybridBsgsDiag 1 b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct).phase
      (castPoly s) = castPoly ((BFV.delta Q t : ℤ) • bsgsPoly diagPt m0 +
        (bsgsPoly diagPt v + e_dh)) := by
    rw [hp, bsgsPoly_add, bsgsPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc]
  rw [BFV.decrypt_scaled (castPoly s) _ (bsgsPoly diagPt m0) (bsgsPoly diagPt v) e_dh hph'
    (abs_bsgsPoly_le hdiag_bd (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))
    (abs_bsgsPoly_le hdiag_bd hv) he hdec]
  exact batchEquiv_castPoly_bsgsPoly hm ζ hprim hn M diagPt hdiag_mod m0 u
    (BFV.castPoly_plainLift _) row col

/-! ### 5. Non-Degenerate and Boundary Witnesses -/

private def witMat : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 17) := fun _ r c =>
  if c.val = (r.val + 1) % 4 then 1
  else if c.val = (r.val + 2) % 4 then 1
  else if c.val = (r.val + 3) % 4 then -1
  else 0

private def witDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

private theorem witDiag_mod (_ : Fact (Nat.Prime 17))
    (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)) :
    ∀ i j : Fin 2,
      castPoly (q := 17) (witDiag i j) =
        diagPoly (m := 3) (by omega) (3 : ZMod 17) hprim 2 i.val j.val witMat := by
  have hval (i j row : Fin 2) (col : Fin (2 ^ 3 / 2)) :
      witMat row (rotCol (m := 3) (2 ^ 3 / 2 - (i.val * 2) % (2 ^ 3 / 2)) col)
        (rotCol (m := 3) j.val col) =
        match i.val, j.val with
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => -1
        | _, _ => 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases col <;> simp [witMat, rotCol_val]
  intro i j
  apply (batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim).injective
  ext row col
  simp only [diagPoly, RingEquiv.apply_symm_apply]
  rw [hval i j row col]
  fin_cases i <;> fin_cases j <;> simp [witDiag]

private theorem witDiag_bd (i j : Fin 2) (idx : Fin 8) : |(witDiag i j).coeffs idx| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> by_cases h : idx.val = 0 <;> simp [witDiag, h]

private def witSecInt : Negacyclic ℤ 8 := 1 + Negacyclic.negacyclicX

private theorem witSecInt_l1 : ∑ r : Fin 8, |witSecInt.coeffs r| = 2 := by decide

-- W1a: Non-degenerate single-hoisted BGV and BFV end-to-end instantiation at `m = 3, d = 8,
-- h = 4, n₁ = 2, n₂ = 2, t = 17, ζ = 3, q = 2 ^ 21, b = 1, ℓ = 21`, nonzero secret `1 + X`,
-- nonzero KSK error `1`, nonzero ciphertext mask `1`, nonzero noise `1`, and non-constant `u`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q := 2 ^ 21
    let s : Negacyclic (ZMod q) 8 := castPoly witSecInt
    let invK (j : Fin 2) (e : Negacyclic ℤ 8) := kskEncrypt 1 (ℓ := 21)
      (galoisAutomorph (invPowModFive 3 j.val) (odd_invPowModFive 3 j.val) s) s
      (fun _ => 1) (fun _ => e)
    let gK (i : Fin 2) (e : Negacyclic ℤ 8) := kskEncrypt 1 (ℓ := 21) s
      (galoisAutomorph (5 ^ (i.val * 2)) (Odd.pow odd_five) s)
      (fun _ => 1) (fun _ => e)
    let u := batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim (castPoly witSecInt)
    let ctBgv : Ciphertext 8 q := ⟨1, s + castPoly witSecInt⟩
    let ctBfv : Ciphertext 8 q :=
      ⟨1, s + castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift (castPoly (q := 17) witSecInt) + 1)⟩
    bsgsKsFactor 8 2 2 1 = 17 ∧ witDiag 1 1 = -1 ∧
    (∀ row col,
      batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim
        (BGV.decrypt 17 s (hoistedBsgsDiag 1 21 2 2
          (fun j => invK j ((17 : ℤ) • 1)) (fun i => gK i ((17 : ℤ) • 1))
          witDiag ctBgv)) row col = (witMat row).mulVec (u row) col) ∧
    (∀ row col,
      batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim
        (BFV.decrypt 17 s (hoistedBsgsDiag 1 21 2 2 (fun j => invK j 1) (fun i => gK i 1)
          witDiag ctBfv)) row col = (witMat row).mulVec (u row) col) := by
  let hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim q s invK gK u ctBgv ctBfv
  have h1 : ∀ idx : Fin 8, |witSecInt.coeffs idx| ≤ 1 := fun idx => by
    fin_cases idx <;> decide
  refine ⟨by decide, rfl, fun row col => ?_, fun row col => ?_⟩
  · exact bgv_batchEquiv_decrypt_hoistedBsgsDiag (b := 1) (ℓ := 21) (n₁ := 2) (n₂ := 2)
      (B_ksk := 1) (B_d := 1) (B_v := 1) (by omega) 3 hprim rfl (fun _ => by decide) s
      (fun j => invK j ((17 : ℤ) • 1)) (fun _ _ => 1) (fun _ j _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) (fun i => gK i ((17 : ℤ) • 1))
      (fun _ _ => 1)
      (fun i _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ idx _ => Negacyclic.abs_one_coeffs_le idx)
      witMat witDiag (witDiag_mod hp17 hprim) witDiag_bd ctBgv witSecInt u
      (by simp [ctBgv, Ciphertext.phase]; rfl) (by simp [u]) h1
      (by unfold bsgsKsFactor; decide) row col
  · exact bfv_batchEquiv_decrypt_hoistedBsgsDiag (b := 1) (ℓ := 21) (n₁ := 2) (n₂ := 2)
      (B_ksk := 1) (B_d := 1) (B_v := 1) (by omega) 3 hprim rfl (fun _ => by decide) s
      (fun j => invK j 1) (fun _ _ => 1) (fun _ j _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) (fun i => gK i 1) (fun _ _ => 1)
      (fun i _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) witMat witDiag (witDiag_mod hp17 hprim)
      witDiag_bd ctBfv u 1 (by simp [ctBfv, u, Ciphertext.phase]; rfl)
      Negacyclic.abs_one_coeffs_le (by unfold bsgsKsFactor; decide) row col

-- W1b: Non-degenerate double-hoisted hybrid BGV and BFV instantiation at `m = 3, d = 8,
-- h = 4, n₁ = 2, n₂ = 2, t = 17, ζ = 3, Q = 2 ^ 16, P = 11, b = 1, ℓ = 20, B_s = 2`, plus
-- count-coefficient inequality `doubleHoistedModDownCount 2 2 < bsgsKsFactor 8 2 2 1` (`3 < 17`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let Q := 2 ^ 16
    let P := 11
    let s : Negacyclic (ZMod Q) 8 := castPoly witSecInt
    let invK (j : Fin 2) (e : Negacyclic ℤ 8) := kskEncrypt 1 (ℓ := 20)
      (castPoly (galoisAutomorph (invPowModFive 3 j.val) (odd_invPowModFive 3 j.val) witSecInt))
      ((P : ZMod (Q * P)) • castPoly witSecInt)
      (fun _ => 1) (fun _ => e)
    let gK (i : Fin 2) (e : Negacyclic ℤ 8) := kskEncrypt 1 (ℓ := 20) (castPoly witSecInt)
      ((P : ZMod (Q * P)) •
        galoisAutomorph (5 ^ (i.val * 2)) (Odd.pow odd_five) (castPoly witSecInt))
      (fun _ => 1) (fun _ => e)
    let u := batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim (castPoly witSecInt)
    let ctBgv : Ciphertext 8 Q := ⟨1, s + castPoly witSecInt⟩
    let ctBfv : Ciphertext 8 Q :=
      ⟨1, s + castPoly ((BFV.delta Q 17 : ℤ) • BFV.plainLift (castPoly (q := 17) witSecInt) + 1)⟩
    doubleHoistedModDownCount 2 2 = 3 ∧
    doubleHoistedNoiseBound 8 2 2 1 20 P 1 1 2 = 251 ∧
    doubleHoistedModDownCount 2 2 < bsgsKsFactor 8 2 2 1 ∧
    (∀ row col,
      batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim
        (BGV.decrypt 17 s (doubleHoistedHybridBsgsDiag 17 1 20 P 2 2
          (fun j => invK j ((17 : ℤ) • 1)) (fun i => gK i ((17 : ℤ) • 1)) witDiag ctBgv))
          row col = (witMat row).mulVec (u row) col) ∧
    (∀ row col,
      batchEquiv (m := 3) (by omega) (3 : ZMod 17) hprim
        (BFV.decrypt 17 s (doubleHoistedHybridBsgsDiag 1 1 20 P 2 2 (fun j => invK j 1)
          (fun i => gK i 1) witDiag ctBfv)) row col = (witMat row).mulVec (u row) col) := by
  let hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim Q P s invK gK u ctBgv ctBfv
  have h1 : ∀ idx : Fin 8, |witSecInt.coeffs idx| ≤ 1 := fun idx => by fin_cases idx <;> decide
  refine ⟨by decide,
    by unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount; decide,
    doubleHoistedModDownCount_lt_bsgsKsFactor (by omega) (by omega) (by omega) (by omega),
    fun row col => ?_, fun row col => ?_⟩
  · exact bgv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag (b := 1) (ℓ := 20) (P := P)
      (n₁ := 2) (n₂ := 2) (B_ksk := 1) (B_d := 1) (B_s := 2) (B_v := 1) (by omega) 3 hprim rfl
      (fun _ => by omega) (fun _ => by decide) (fun _ => by decide)
      witSecInt (fun _ => by exact_mod_cast witSecInt_l1.le)
      (fun j => invK j ((17 : ℤ) • 1)) (fun _ _ => 1)
      (fun _ j _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ _ idx _ => Negacyclic.abs_one_coeffs_le idx)
      (fun i => gK i ((17 : ℤ) • 1)) (fun _ _ => 1) (fun i _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) witMat witDiag (witDiag_mod hp17 hprim)
      witDiag_bd ctBgv witSecInt u (by simp [ctBgv, s, Ciphertext.phase]; rfl) (by simp [u]) h1
      (by unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount; decide) row col
  · exact bfv_batchEquiv_decrypt_doubleHoistedHybridBsgsDiag (b := 1) (ℓ := 20) (P := P)
      (n₁ := 2) (n₂ := 2) (B_ksk := 1) (B_d := 1) (B_s := 2) (B_v := 1) (by omega) 3 hprim rfl
      (fun _ => by omega) (fun _ => by decide)
      witSecInt (fun _ => by exact_mod_cast witSecInt_l1.le) (fun j => invK j 1) (fun _ _ => 1)
      (fun _ j _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) (fun i => gK i 1) (fun _ _ => 1)
      (fun i _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) witMat witDiag (witDiag_mod hp17 hprim)
      witDiag_bd ctBfv u 1 (by simp [ctBfv, s, u, Ciphertext.phase]; rfl)
      Negacyclic.abs_one_coeffs_le
      (by unfold doubleHoistedNoiseBound bsgsKsFactor doubleHoistedModDownCount; decide) row col

-- W2: Boundary witnesses invoking phase theorems at `n₁ = 0`, `n₂ = 0`, exact phase at
-- `n₁ = n₂ = 1` with `P = 0` and arbitrary keys/secret, unbounded `diagPt i 0` at `j = 0` with
-- `B_d = 0, q = 256, ℓ = 8` (`64 < 128`), and `invPowModFive 3 1 = 13`.
private example (ct0 : Ciphertext (2 ^ 3) 1) (v0 : Negacyclic ℤ (2 ^ 3))
    (hph0 : ct0.phase 0 = castPoly v0)
    (k0 : Fin 0 → KeySwitchKey (2 ^ 3) 1 0) (k2 : Fin 2 → KeySwitchKey (2 ^ 3) 1 0)
    (kd0 : Fin 0 → KeySwitchKey (2 ^ 3) (1 * 0) 0)
    (kd2 : Fin 2 → KeySwitchKey (2 ^ 3) (1 * 0) 0)
    (d02 : Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 3)) (d20 : Fin 0 → Fin 2 → Negacyclic ℤ (2 ^ 3))
    (k1 : Fin 1 → KeySwitchKey (2 ^ 1) (256 * 0) 0) (s1 : Negacyclic ℤ (2 ^ 1))
    (ct1 : Ciphertext (2 ^ 1) 256) (d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1))
    (v1 : Negacyclic ℤ (2 ^ 1)) (hph1 : ct1.phase (castPoly s1) = castPoly v1)
    (s3 : Negacyclic (ZMod 256) (2 ^ 3))
    (dBig : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3)) (hBig : ∀ i j, j.val ≠ 0 → dBig i j = 0)
    (ct3 : Ciphertext (2 ^ 3) 256) :
    invPowModFive 3 1 = 13 ∧
    (5 * invPowModFive 3 1) % (2 * 2 ^ 3) = 1 ∧
    doubleHoistedModDownCount 0 2 = 0 ∧
    (∃ e_ks, (hoistedBsgsDiag 0 0 0 2 k0 k2 d02 ct0).phase 0 =
      castPoly (bsgsPoly d02 v0 + (1 : ℤ) • e_ks) ∧ ∀ idx, |e_ks.coeffs idx| ≤ 0) ∧
    (∃ e_dh, (doubleHoistedHybridBsgsDiag 17 0 0 0 0 2 kd0 kd2 d02 ct0).phase (castPoly 0) =
      castPoly (bsgsPoly d02 v0 + (17 : ℤ) • e_dh) ∧ ∀ idx, (0 : ℤ) * |e_dh.coeffs idx| ≤ 0) ∧
    (∃ e_ks, (hoistedBsgsDiag 0 0 2 0 k2 k0 d20 ct0).phase 0 =
      castPoly (bsgsPoly d20 v0 + (1 : ℤ) • e_ks) ∧ ∀ idx, |e_ks.coeffs idx| ≤ 0) ∧
    (∃ e_dh, (doubleHoistedHybridBsgsDiag 17 0 0 0 2 0 kd2 kd0 d20 ct0).phase (castPoly 0) =
      castPoly (bsgsPoly d20 v0 + (17 : ℤ) • e_dh) ∧ ∀ idx, (0 : ℤ) * |e_dh.coeffs idx| ≤ 0) ∧
    doubleHoistedModDownCount 1 1 = 0 ∧
    (doubleHoistedHybridBsgsDiag 17 0 0 0 1 1 k1 k1 d1 ct1).phase (castPoly s1) =
      castPoly (bsgsPoly d1 v1) ∧
    (∃ e_ks : Negacyclic ℤ 8,
      (hoistedBsgsDiag (m := 3) (q := 256) 1 8 2 2 (fun j => kskEncrypt 1 (ℓ := 8)
        (galoisAutomorph (invPowModFive 3 j.val) (odd_invPowModFive 3 j.val) s3) s3
        (fun _ => 1) (fun _ => (1 : ℤ) • (1 : Negacyclic ℤ 8)))
        (fun i => kskEncrypt 1 (ℓ := 8) s3 (galoisAutomorph (5 ^ (i.val * 2)) (Odd.pow odd_five) s3)
          (fun _ => 1) (fun _ => (1 : ℤ) • (1 : Negacyclic ℤ 8)))
        dBig ct3).phase s3 =
        castPoly (bsgsPoly dBig (centerLiftPoly (ct3.phase s3)) + (1 : ℤ) • e_ks) ∧
      ∀ idx, |e_ks.coeffs idx| ≤ 64) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · simpa [bsgsKsFactor] using hoistedBsgsDiag_phase_and_noise_le (m := 3) (q := 1) 0 0 0 2 1 0 0
      (fun h => by omega) 0 k0 (fun _ _ => 0) (fun _ j => Fin.elim0 j)
      (fun _ j => Fin.elim0 j) k2 (fun _ _ => 0) (fun _ h => absurd (by simp) h)
      (fun _ _ _ h => absurd (by simp) h) d02 (fun _ j => Fin.elim0 j) ct0 v0 hph0
  · simpa [bsgsKsFactor, doubleHoistedModDownCount] using
      doubleHoistedHybridBsgsDiag_phase_and_noise_le (m := 3) (Q := 1) (t := 17) (b := 0) (ℓ := 0)
        (P := 0) (n₁ := 0) (n₂ := 2) (B_ksk := 0) (B_d := 0) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) 0 kd0
        (fun _ _ => 0) (fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j) kd2 (fun _ _ => 0)
        (fun _ h => absurd (by simp) h) (fun _ _ _ h => absurd (by simp) h) d02
        (fun _ j => Fin.elim0 j) ct0 v0 (by simpa using hph0)
  · simpa [bsgsKsFactor] using hoistedBsgsDiag_phase_and_noise_le (m := 3) (q := 1) 0 0 2 0 1 0 0
      (fun h => by omega) 0 k2 (fun _ _ => 0) (fun h => absurd h (by omega))
      (fun h => absurd h (by omega)) k0 (fun _ _ => 0) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) d20 (fun i => Fin.elim0 i) ct0 v0 hph0
  · simpa [bsgsKsFactor, doubleHoistedModDownCount] using
      doubleHoistedHybridBsgsDiag_phase_and_noise_le (m := 3) (Q := 1) (t := 17) (b := 0) (ℓ := 0)
        (P := 0) (n₁ := 2) (n₂ := 0) (B_ksk := 0) (B_d := 0) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) 0 kd2
        (fun _ _ => 0) (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) kd0
        (fun _ _ => 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) d20
        (fun i => Fin.elim0 i) ct0 v0 (by simpa using hph0)
  · exact doubleHoisted_phase_eq_of_count_zero (by decide) s1 k1 k1 d1 ct1 v1 hph1
  · simpa [bsgsKsFactor] using hoistedBsgsDiag_phase_and_noise_le (m := 3) (q := 256) 1 8 2 2 1 1 0
      (fun _ => by decide) s3 _ (fun _ _ => 1) (fun _ j _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ _ idx _ => Negacyclic.abs_one_coeffs_le idx) _ (fun _ _ => 1)
      (fun i _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ idx _ => Negacyclic.abs_one_coeffs_le idx)
      dBig (fun i j hj idx => by simp [hBig i j hj]) ct3 (centerLiftPoly (ct3.phase s3))
      (castPoly_centerLiftPoly _).symm

end Cslib.Crypto.RLWE.SlotBatching
