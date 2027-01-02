/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Computational.RLWE.TFHE

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CDKS21 Tree-Based Online LWE-to-RLWE Packing

Computable tree-based online conversion from `2 ^ k` (`k ≤ m`) scalar LWE ciphertexts of
dimension `2 ^ m` to a single RLWE ciphertext over `Negacyclic (ZMod q) (2 ^ m)` without offline
preprocessing (background: [ChenDaiKimSong2021]):

1. **Zero-cost LWE-to-RLWE embedding** (`lweToRLWE`, `phase_lweToRLWE_coeff_zero`): maps
   `ct : LWECiphertext d q` to `⟨negacyclicRev ct.mask, ct.body⟩` (materialized via
   `RLWE.materializeCiphertext`), placing `ct.phase s.coeffs` at constant term `0` by
   `InspiRING.coeffs_zero_negacyclicRev_mul`.
2. **Packing and trace butterfly steps** (`packStep`, `traceStep`, `packStep_phase_and_noise_le`,
   `traceStep_phase_and_noise_le`): at level `r : Fin m`, combines `ctEven` and `X^{2 ^ r} * ctOdd`
   via `automorphKeySwitch` for `τ_{2 ^ m / 2 ^ r + 1}` (reusing `CoeffExpansion.ExpandKey` and
   `Automorphism.halfTrace_cancel`), doubling active-stride coefficients with worst-case noise
   recurrence `2 * B_in + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk` and zero support assumption on input
   ciphertexts.
3. **Sparse and full tree packing** (`packLWEsSparseWithCount`, `packLWEsSparse`, `packLWEs`,
   `packLWEsNoiseBound`, `packLWEsSparse_keySwitch_count_eq`, `packLWEs_keySwitch_count_eq`,
   `packLWEsSparse_keySwitch_count_lt_naive`, `packLWEsSparse_phase_and_noise_le`,
   `packLWEs_phase_and_noise_le`): packs `2 ^ k` LWE ciphertexts in `2 ^ k - 1 + (m - k)` key
   switches (`2 ^ m - 1` for full `k = m`), working for arbitrary moduli `q` (requiring `0 < q`
   only when `m ≠ 0`, including even and power-of-two moduli) with zero at all non-strided indices.
4. **Pre-scaled unit-gain packing and BFV bridge** (`packLWEsScaled`,
   `packLWEsScaledNoiseBound`, `packLWEsScaled_phase_and_noise_le`, `bfv_decrypt_packLWEsScaled`):
   for `m ≠ 0 → Odd q`, pre-scaling each input LWE ciphertext by `(2 ^ m : ZMod q)⁻¹` cancels both
   the `2 ^ m` message factor and the `2 ^ m` input-noise blowup, yielding total noise
   `B_in + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)` and direct BFV decryption via
   `BFV.decrypt_correct_of_nat_bound`.

## Scope

* **Purely computable and materialized:** all definitions are computable (`0` `noncomputable`
  definitions). `lweToRLWE`, `packStep` (including intermediate `shifted` and `diff`), and
  `traceStep` materialize via `RLWE.materializeCiphertext`, `packLWEsScaled` materializes scaled
  inputs via `TFHE.materializeLWECt`, and `packLWEsSparseWithCount` keeps its
  recursive tree helpers `private` (so callers writing numeral dimensions like `Fin 4` against
  `Fin (2 ^ 2)` avoid unfolding the recursion during elaboration). `packLWEsSparse` performs
  exactly `2 ^ k - 1 + (m - k)` `automorphKeySwitch` calls (`2 ^ m - 1` for `packLWEs`); no
  asymptotic runtime claim is proved.
* **Hypotheses and boundaries:** `packLWEsSparse_phase_and_noise_le` and
  `packLWEs_phase_and_noise_le` require no `Odd q` assumption and guard both `hq_pos : m ≠ 0 →
  0 < q` and `hq_decomp : m ≠ 0 → q ≤ 2 ^ (ℓ * b)` on `m ≠ 0 →` (zero key switches at `m = 0`;
  `IsExpandKey` is vacuous on `Fin 0`, and `lweToRLWE (cts 0)` works over any `ZMod q`, including
  `q = 0`). `packLWEsScaled_phase_and_noise_le` guards `Odd q` on `m ≠ 0 →` (at `m = 0`,
  `(2 ^ 0 : ZMod q)⁻¹ = 1` for every `q`). `bfv_decrypt_packLWEsScaled` requires `[NeZero t]`,
  guards all modulus/key/input/budget premises on `t ≠ 1 →` (and `hQ_odd`/`hq_decomp` also on
  `m ≠ 0 →`, since `ZMod 1` is subsingleton), and derives `NeZero q` from `hbudget` when `t ≠ 1`.
* **Relation to sibling modules:** unlike
  `CslibFrontier/Crypto/Computational/RLWE/InspiRING/Pack.lean`
  (offline CRS preprocessing plus 2-KSK trace chain for odd `q`), `TreePack` needs no
  preprocessing and supports even moduli via `m`-key tree packing. `traceStep` computes only the
  even half-trace branch (avoiding `CoeffExpansion.expandStep`'s unused odd branch and monomial
  multiplication). No computational security reductions or probabilistic noise tails are claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TreePack.lweToRLWE`: zero-cost LWE-to-RLWE embedding via `negacyclicRev`.
* `Cslib.Crypto.RLWE.TreePack.packStep`: single-level tree-packing butterfly step.
* `Cslib.Crypto.RLWE.TreePack.traceStep`: single-level half-trace cleanup step (`ctOdd = 0`).
* `Cslib.Crypto.RLWE.TreePack.packLWEsNoiseBound`: worst-case `ℓ_∞` noise bound for `packLWEs`.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparseWithCount`: instrumented sparse tree packing.
* `Cslib.Crypto.RLWE.TreePack.packTree`: binary packing-tree phase of `packLWEsSparse`.
* `Cslib.Crypto.RLWE.TreePack.traceDown`: half-trace cleanup phase of `packLWEsSparse`.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparse`: sparse packing of `2 ^ k` LWE ciphertexts.
* `Cslib.Crypto.RLWE.TreePack.packLWEs`: full packing of `2 ^ m` LWE ciphertexts (`k = m`).
* `Cslib.Crypto.RLWE.TreePack.packLWEsScaledNoiseBound`: unit-gain `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.TreePack.packLWEsScaled`: `Odd q` pre-scaled unit-gain full tree packing.

## Main results

* `Cslib.Crypto.RLWE.TreePack.phase_lweToRLWE_coeff_zero`: constant term equals `ct.phase s.coeffs`.
* `Cslib.Crypto.RLWE.TreePack.packStep_phase_and_noise_le`: active-stride phase and noise bound.
* `Cslib.Crypto.RLWE.TreePack.traceStep_phase_and_noise_le`: trace cleanup phase and noise bound.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparse_keySwitch_count_eq`: exact `2 ^ k - 1 + (m - k)`.
* `Cslib.Crypto.RLWE.TreePack.packLWEs_keySwitch_count_eq`: exact `2 ^ m - 1`.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparse_keySwitch_count_lt_naive`: `< m * 2 ^ k` for `1 ≤ k`.
* `Cslib.Crypto.RLWE.TreePack.packTree_zero`, `Cslib.Crypto.RLWE.TreePack.packTree_succ`:
  recursive equations for the packing-tree phase.
* `Cslib.Crypto.RLWE.TreePack.traceDown_zero`, `Cslib.Crypto.RLWE.TreePack.traceDown_succ`:
  recursive equations for the half-trace cleanup phase.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparse_eq_traceDown_packTree`: phase decomposition of
  `packLWEsSparse`.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparse_phase_and_noise_le`: sparse phase and noise bound.
* `Cslib.Crypto.RLWE.TreePack.packLWEs_phase_and_noise_le`: full phase and noise bound.
* `Cslib.Crypto.RLWE.TreePack.packLWEsScaled_phase_and_noise_le`: unit-gain phase and noise bound.
* `Cslib.Crypto.RLWE.TreePack.bfv_decrypt_packLWEsScaled`: BFV decryption recovery (`t ≠ 1 →`).

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS 12726, pp. 460–479, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TreePack

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open Cslib.Crypto.RLWE.CoeffExpansion Cslib.Crypto.RLWE.InspiRING Cslib.Crypto.RLWE.TFHE

/-! ### 1. Zero-Cost LWE-to-RLWE Embedding -/

/-- Embed a scalar LWE ciphertext `ct : LWECiphertext d q` into an RLWE ciphertext placing
`ct.phase s.coeffs` at coefficient `0` via `InspiRING.negacyclicRev` (materialized). -/
@[expose] def lweToRLWE {d q : ℕ} (ct : LWECiphertext d q) : Ciphertext d q :=
  materializeCiphertext ⟨negacyclicRev ct.mask, Negacyclic.ofCoeffs fun i =>
    if i.val = 0 then ct.body else 0⟩

/-- Constant term `0` of `(lweToRLWE ct).phase s` equals `ct.phase s.coeffs` exactly. -/
theorem phase_lweToRLWE_coeff_zero {d q : ℕ} (hd : d ≠ 0) (s : Negacyclic (ZMod q) d)
    (ct : LWECiphertext d q) :
    ((lweToRLWE ct).phase s).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ = ct.phase s.coeffs := by
  simp only [lweToRLWE, materializeCiphertext_eq, Ciphertext.phase, Negacyclic.coeffs_sub,
    Pi.sub_apply, ↓reduceIte, coeffs_zero_negacyclicRev_mul hd ct.mask s, LWECiphertext.phase]

/-! ### 2. Packing and Trace Butterfly Steps -/

/-- Single-level tree-packing butterfly step at level `r : Fin m`: computes
`(ctEven + X^{2 ^ r} * ctOdd) + automorphKeySwitch (τ_{2 ^ m / 2 ^ r + 1}) (ctEven - X^{2 ^ r} *
ctOdd)` (materialized). -/
@[expose] def packStep {m q ℓ : ℕ} (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m) q ℓ)
    (ctEven ctOdd : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let hk := odd_two_pow_div_add_one r.isLt
  let k_r := 2 ^ m / 2 ^ r.val + 1
  let shifted := materializeCiphertext (ctOdd.mulConst (negacyclicMonomial (2 ^ r.val)))
  let diff := materializeCiphertext (ctEven - shifted)
  materializeCiphertext ((ctEven + shifted) + automorphKeySwitch b ℓ k_r hk ksk_r diff)

/-- Single-level half-trace cleanup step at level `r : Fin m` (`ctOdd = 0` specialization of
`packStep`, materialized). -/
@[expose] def traceStep {m q ℓ : ℕ} (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let hk := odd_two_pow_div_add_one r.isLt
  let k_r := 2 ^ m / 2 ^ r.val + 1
  materializeCiphertext (ct + automorphKeySwitch b ℓ k_r hk ksk_r ct)

private theorem coeffs_mul_pow_two_sub {R : Type*} [CommRing R] {m r : ℕ}
    (p : Negacyclic R (2 ^ m)) (i : Fin (2 ^ m)) (hle : 2 ^ r ≤ i.val) :
    (negacyclicMonomial (2 ^ r) * p).coeffs i =
      p.coeffs ⟨i.val - 2 ^ r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  have hsd : 2 ^ r ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_of_le_of_lt hle i.isLt)
  have h := coeffs_negacyclicMonomial_two_mul_sub_mul hsd (negacyclicMonomial (2 ^ r) * p)
    ⟨i.val - 2 ^ r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hlt : i.val - 2 ^ r + 2 ^ r < 2 ^ m := by omega
  rw [dite_eq_left hlt, ← mul_assoc, ← negacyclicMonomial_add,
    show 2 * 2 ^ m - 2 ^ r + 2 ^ r = 2 * 2 ^ m by omega,
    negacyclicMonomial_eq_pow, negacyclicX_pow_two_mul_d, one_mul] at h
  simpa only [show i.val - 2 ^ r + 2 ^ r = i.val by omega, Fin.eta] using h.symm

private theorem halfTrace_sub_cancel_stride {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m)) (i : Fin (2 ^ m)) (hi : 2 ^ r ∣ i.val) :
    (p - galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 0 else 2 * p.coeffs i := by
  have hadd := halfTrace_cancel hr p i hi
  simp only [Negacyclic.coeffs_add, Pi.add_apply] at hadd
  simp only [Negacyclic.coeffs_sub, Pi.sub_apply]
  split_ifs at hadd ⊢ <;> linear_combination -hadd

private theorem dvd_sub_of_not_dvd_succ {r i : ℕ} (h1 : 2 ^ r ∣ i) (h2 : ¬ 2 ^ (r + 1) ∣ i) :
    2 ^ r ≤ i ∧ 2 ^ (r + 1) ∣ i - 2 ^ r := by
  obtain ⟨t, ht⟩ := h1
  set s := t / 2
  have ht_odd : t % 2 = 1 := by
    by_contra hev
    apply h2
    refine ⟨s, ?_⟩
    have hs : t = 2 * s := by omega
    rw [ht, hs, pow_succ]
    ring
  have ht_pos : 1 ≤ t := by omega
  refine ⟨by rw [ht]; exact Nat.le_mul_of_pos_right _ ht_pos, ⟨s, ?_⟩⟩
  have ht_eq : t = 2 * s + 1 := by omega
  rw [ht, ht_eq, pow_succ]
  calc 2 ^ r * (2 * s + 1) - 2 ^ r
      = 2 ^ r * 2 * s + 2 ^ r - 2 ^ r := by rw [Nat.mul_add, mul_one, mul_assoc]
    _ = 2 ^ r * 2 * s := Nat.add_sub_cancel _ _

/-- Active-stride phase and worst-case `ℓ_∞` noise bound for `packStep` (zero support assumption on
input ciphertexts): for every `i` with `2 ^ r ∣ i.val`, even positions `2 ^ (r + 1) ∣ i.val`
carry `2 * pE.coeffs i` and odd positions carry `2 * pO.coeffs (i - 2 ^ r)`, with stride-restricted
error bounded by `2 * B_in + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk`. -/
theorem packStep_phase_and_noise_le {m q ℓ B_ksk B_in : ℕ} [NeZero q]
    (b : ℕ) (hQ : q ≤ 2 ^ (ℓ * b)) (r : Fin m)
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk_r : KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : IsKSK b z (stepAutomorph le_rfl r z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ctE ctO : Ciphertext (2 ^ m) q) (pE pO : Negacyclic (ZMod q) (2 ^ m))
    (eE eO : Negacyclic ℤ (2 ^ m))
    (hphE : ctE.phase z = pE + castPoly eE) (hphO : ctO.phase z = pO + castPoly eO)
    (heE : ∀ i : Fin (2 ^ m), 2 ^ (r.val + 1) ∣ i.val → |eE.coeffs i| ≤ B_in)
    (heO : ∀ i : Fin (2 ^ m), 2 ^ (r.val + 1) ∣ i.val → |eO.coeffs i| ≤ B_in) :
    let res := packStep b r ksk_r ctE ctO
    ∃ eOut : Negacyclic ℤ (2 ^ m),
      (∀ i : Fin (2 ^ m), 2 ^ r.val ∣ i.val →
        (res.phase z).coeffs i =
          (if h : 2 ^ (r.val + 1) ∣ i.val then 2 * pE.coeffs i
           else 2 * pO.coeffs ⟨i.val - 2 ^ r.val, by omega⟩) +
          (castPoly eOut).coeffs i) ∧
      (∀ i : Fin (2 ^ m), 2 ^ r.val ∣ i.val →
        |eOut.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ)) := by
  dsimp only
  let k_r := 2 ^ m / 2 ^ r.val + 1
  have hk := odd_two_pow_div_add_one r.isLt
  let sh := materializeCiphertext (ctO.mulConst (negacyclicMonomial (2 ^ r.val)))
  let diff := materializeCiphertext (ctE - sh)
  obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hQ k_r hk z ksk_r e_ksk
    hksk he_ksk diff
  let e_ks := polyDecomp b ℓ (galoisAutomorph k_r hk diff.mask) ⬝ᵥ e_ksk
  let eS := negacyclicMonomial (2 ^ r.val) * eO
  let eOut := (eE + galoisAutomorph k_r hk eE) +
    (eS - galoisAutomorph k_r hk eS) - e_ks
  refine ⟨eOut, fun i hi => ?_, fun i hi => ?_⟩
  · have hph : (packStep b r ksk_r ctE ctO).phase z =
        (pE + galoisAutomorph k_r hk pE) +
        ((negacyclicMonomial (2 ^ r.val) * pO) -
          galoisAutomorph k_r hk (negacyclicMonomial (2 ^ r.val) * pO)) +
        castPoly eOut := by
      rw [show packStep b r ksk_r ctE ctO =
          materializeCiphertext ((ctE + sh) + automorphKeySwitch b ℓ k_r hk ksk_r diff)
          from rfl,
        materializeCiphertext_eq, Ciphertext.phase_add, hks_ph, Ciphertext.phase_add,
        show diff.phase z = (ctE - sh).phase z by
          rw [show diff = materializeCiphertext (ctE - sh) from rfl, materializeCiphertext_eq],
        Ciphertext.phase_sub,
        show sh.phase z = negacyclicMonomial (2 ^ r.val) * ctO.phase z by
          rw [show sh = materializeCiphertext (ctO.mulConst (negacyclicMonomial (2 ^ r.val)))
            from rfl, materializeCiphertext_eq, Ciphertext.phase_mulConst],
        hphE, hphO]
      simp only [mul_add, map_add, map_sub, map_mul, castPoly, mapPoly_galoisAutomorph,
        mapPoly_negacyclicMonomial, eOut, eS]
      ring
    rw [hph, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_add, Pi.add_apply,
      halfTrace_cancel r.isLt pE i hi,
      halfTrace_sub_cancel_stride r.isLt (negacyclicMonomial (2 ^ r.val) * pO) i hi]
    by_cases h2 : 2 ^ (r.val + 1) ∣ i.val
    · simp [h2]
    · obtain ⟨hle, _⟩ := dvd_sub_of_not_dvd_succ hi h2
      simp [h2, coeffs_mul_pow_two_sub pO i hle]
  · rw [show eOut.coeffs i =
        (eE + galoisAutomorph k_r hk eE).coeffs i +
        (eS - galoisAutomorph k_r hk eS).coeffs i - e_ks.coeffs i by
          simp only [eOut, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply,
            Pi.add_apply],
      halfTrace_cancel r.isLt eE i hi, halfTrace_sub_cancel_stride r.isLt eS i hi]
    have hsum : |(if 2 ^ (r.val + 1) ∣ i.val then 2 * eE.coeffs i else 0) +
        (if 2 ^ (r.val + 1) ∣ i.val then 0 else 2 * eS.coeffs i)| ≤ 2 * (B_in : ℤ) := by
      by_cases h2 : 2 ^ (r.val + 1) ∣ i.val
      · simp only [h2, ↓reduceIte, add_zero, abs_mul, show |(2 : ℤ)| = 2 by decide]
        linarith [heE i h2]
      · obtain ⟨hle, hd2⟩ := dvd_sub_of_not_dvd_succ hi h2
        simp only [h2, ↓reduceIte, zero_add, abs_mul, show |(2 : ℤ)| = 2 by decide, eS,
          coeffs_mul_pow_two_sub eO i hle]
        linarith [heO ⟨i.val - 2 ^ r.val, by omega⟩ hd2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [abs_sub ((if 2 ^ (r.val + 1) ∣ i.val then 2 * eE.coeffs i else 0) +
      (if 2 ^ (r.val + 1) ∣ i.val then 0 else 2 * eS.coeffs i)) (e_ks.coeffs i), hsum, hks_bd i]

/-- Active-stride phase and worst-case `ℓ_∞` noise bound for `traceStep`, obtained as the
`ctOdd = 0` specialization of `packStep_phase_and_noise_le`. -/
theorem traceStep_phase_and_noise_le {m q ℓ B_ksk B_in : ℕ} [NeZero q]
    (b : ℕ) (hQ : q ≤ 2 ^ (ℓ * b)) (r : Fin m)
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk_r : KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : IsKSK b z (stepAutomorph le_rfl r z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (p : Negacyclic (ZMod q) (2 ^ m)) (e : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase z = p + castPoly e)
    (he : ∀ i : Fin (2 ^ m), 2 ^ (r.val + 1) ∣ i.val → |e.coeffs i| ≤ B_in) :
    ∃ eOut : Negacyclic ℤ (2 ^ m),
      (∀ i : Fin (2 ^ m), 2 ^ r.val ∣ i.val →
        ((traceStep b r ksk_r ct).phase z).coeffs i =
          (if 2 ^ (r.val + 1) ∣ i.val then 2 * p.coeffs i else 0) +
          (castPoly eOut).coeffs i) ∧
      (∀ i : Fin (2 ^ m), 2 ^ r.val ∣ i.val →
        |eOut.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ)) := by
  have h := packStep_phase_and_noise_le b hQ r z ksk_r e_ksk hksk he_ksk ct ⟨0, 0⟩ p 0 e 0 hph
    (by simp [Ciphertext.phase]) he (fun _ _ => by simp)
  have heq : packStep b r ksk_r ct ⟨0, 0⟩ = traceStep b r ksk_r ct := by
    let sh0 := materializeCiphertext
      ((⟨0, 0⟩ : Ciphertext (2 ^ m) q).mulConst (negacyclicMonomial (2 ^ r.val)))
    have hzero : sh0 = 0 := by
      dsimp only [sh0]
      rw [materializeCiphertext_eq]
      ext <;> simp [Ciphertext.mulConst]
    have hdiff : materializeCiphertext (ct - sh0) = ct := by
      rw [hzero, materializeCiphertext_eq]
      ext <;> simp
    have hadd : ct + 0 = ct := by ext <;> simp
    change materializeCiphertext ((ct + sh0) +
        automorphKeySwitch b ℓ (2 ^ m / 2 ^ r.val + 1) (odd_two_pow_div_add_one r.isLt) ksk_r
          (materializeCiphertext (ct - sh0))) =
      materializeCiphertext (ct +
        automorphKeySwitch b ℓ (2 ^ m / 2 ^ r.val + 1) (odd_two_pow_div_add_one r.isLt) ksk_r ct)
    rw [hdiff, hzero, hadd]
  rw [heq] at h
  obtain ⟨eOut, h1, h2⟩ := h
  exact ⟨eOut, fun i hi => by simpa using h1 i hi, h2⟩

/-! ### 3. Sparse and Full Tree Packing -/

/-- Closed-form worst-case `ℓ_∞` noise bound for `packLWEs`:
`2 ^ m * B_in + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)`. -/
@[expose] def packLWEsNoiseBound (m b ℓ B_ksk B_in : ℕ) : ℕ :=
  2 ^ m * B_in + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)

private def packTreeWithCount {m q ℓ : ℕ} (b : ℕ) (ksk : ExpandKey m m q ℓ) :
    (k s : ℕ) → k + s = m → (Fin (2 ^ k) → Ciphertext (2 ^ m) q) →
      Ciphertext (2 ^ m) q × ℕ
  | 0, _, _, cs => (cs ⟨0, Nat.one_pos⟩, 0)
  | k + 1, s, h, cs =>
    let ev := packTreeWithCount b ksk k (s + 1) (by omega)
      fun j => cs ⟨2 * j.val, by rw [pow_succ']; omega⟩
    let od := packTreeWithCount b ksk k (s + 1) (by omega)
      fun j => cs ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩
    (packStep b ⟨s, by omega⟩ (ksk.keys ⟨s, by omega⟩) ev.1 od.1, ev.2 + od.2 + 1)

private def traceDownWithCount {m q ℓ : ℕ} (b : ℕ) (ksk : ExpandKey m m q ℓ) :
    (s : ℕ) → s ≤ m → Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q × ℕ
  | 0, _, ct => (ct, 0)
  | s + 1, hs, ct =>
    let next := traceStep b ⟨s, by omega⟩ (ksk.keys ⟨s, by omega⟩) ct
    let res := traceDownWithCount b ksk s (by omega) next
    (res.1, res.2 + 1)

/-- Binary packing-tree phase of `packLWEsSparse`, folding `2 ^ k` embedded LWE ciphertexts
through levels `m - 1, …, m - k`. -/
def packTree {m q ℓ : ℕ} (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q :=
  (packTreeWithCount b ksk k (m - k) (by omega) fun j => lweToRLWE (cts j)).1

/-- Half-trace cleanup phase of `packLWEsSparse`, applying `s` `traceStep` calls at levels
`s - 1, …, 0`. -/
def traceDown {m q ℓ : ℕ} (b s : ℕ) (hs : s ≤ m)
    (ksk : ExpandKey m m q ℓ) (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  (traceDownWithCount b ksk s hs ct).1

/-- Instrumented sparse tree packing of `2 ^ k` (`k ≤ m`) scalar LWE ciphertexts into the
`2 ^ (m - k)`-strided coefficients of one RLWE ciphertext, paired with its exact
`automorphKeySwitch` call count. -/
def packLWEsSparseWithCount {m q ℓ : ℕ} (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q × ℕ :=
  let p := packTreeWithCount b ksk k (m - k) (by omega) fun j => lweToRLWE (cts j)
  let t := traceDownWithCount b ksk (m - k) (by omega) p.1
  (t.1, p.2 + t.2)

/-- Sparse CDKS21 tree packing of `2 ^ k` (`k ≤ m`) scalar LWE ciphertexts into the
`2 ^ (m - k)`-strided coefficients of one RLWE ciphertext (no `Odd q` requirement). -/
@[expose] def packLWEsSparse {m q ℓ : ℕ} (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q :=
  (packLWEsSparseWithCount b k hk ksk cts).1

/-- Full CDKS21 tree packing of `2 ^ m` scalar LWE ciphertexts into natural-order coefficients
`0, ..., 2 ^ m - 1` of one RLWE ciphertext (`k = m`, no `Odd q` requirement). -/
@[expose] def packLWEs {m q ℓ : ℕ} (b : ℕ)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q :=
  packLWEsSparse b m le_rfl ksk cts

private theorem packTree_fst_congr {m q ℓ : ℕ} (b : ℕ) (ksk : ExpandKey m m q ℓ)
    {t s₁ s₂ : ℕ} (hs : s₁ = s₂) {h₁ : t + s₁ = m} {h₂ : t + s₂ = m}
    {f₁ f₂ : Fin (2 ^ t) → Ciphertext (2 ^ m) q} (hf : ∀ i, f₁ i = f₂ i) :
    (packTreeWithCount b ksk t s₁ h₁ f₁).1 = (packTreeWithCount b ksk t s₂ h₂ f₂).1 := by
  subst hs
  have : f₁ = f₂ := funext hf
  subst this
  rfl

/-- Base case of `packTree` at `k = 0`: embeds the single LWE ciphertext directly. -/
theorem packTree_zero {m q ℓ : ℕ} (b : ℕ) (hk : 0 ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ 0) → LWECiphertext (2 ^ m) q) :
    packTree b 0 hk ksk cts = lweToRLWE (cts ⟨0, Nat.one_pos⟩) := by
  unfold packTree packTreeWithCount
  rfl

/-- Recursive step of `packTree` at `k + 1 ≤ m`, splitting inputs into even and odd indices. -/
theorem packTree_succ {m q ℓ : ℕ} (b k : ℕ) (hk : k + 1 ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ (k + 1)) → LWECiphertext (2 ^ m) q) :
    packTree b (k + 1) hk ksk cts =
      packStep b ⟨m - (k + 1), by omega⟩ (ksk.keys ⟨m - (k + 1), by omega⟩)
        (packTree b k (by omega) ksk fun j => cts ⟨2 * j.val, by
          rw [pow_succ']
          omega⟩)
        (packTree b k (by omega) ksk fun j => cts ⟨2 * j.val + 1, by
          rw [pow_succ']
          omega⟩) := by
  unfold packTree
  rw [packTreeWithCount]
  exact congrArg₂ (packStep b ⟨m - (k + 1), by omega⟩ (ksk.keys ⟨m - (k + 1), by omega⟩))
    (packTree_fst_congr b ksk (s₁ := m - (k + 1) + 1) (s₂ := m - k) (by omega) fun _ => rfl)
    (packTree_fst_congr b ksk (s₁ := m - (k + 1) + 1) (s₂ := m - k) (by omega) fun _ => rfl)

/-- Base case of `traceDown` at `s = 0`: returns the input ciphertext unchanged. -/
theorem traceDown_zero {m q ℓ : ℕ} (b : ℕ) (hs : 0 ≤ m)
    (ksk : ExpandKey m m q ℓ) (ct : Ciphertext (2 ^ m) q) :
    traceDown b 0 hs ksk ct = ct := by
  unfold traceDown
  rw [traceDownWithCount]

/-- Recursive step of `traceDown` at `s + 1 ≤ m`: applies `traceStep` at level `s` then recurses. -/
theorem traceDown_succ {m q ℓ : ℕ} (b s : ℕ) (hs : s + 1 ≤ m)
    (ksk : ExpandKey m m q ℓ) (ct : Ciphertext (2 ^ m) q) :
    traceDown b (s + 1) hs ksk ct =
      traceDown b s (by omega) ksk (traceStep b ⟨s, by omega⟩ (ksk.keys ⟨s, by omega⟩) ct) := by
  unfold traceDown
  rw [traceDownWithCount]

/-- `packLWEsSparse` decomposes into `traceDown` composed with `packTree`. -/
theorem packLWEsSparse_eq_traceDown_packTree {m q ℓ : ℕ} (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    packLWEsSparse b k hk ksk cts =
      traceDown b (m - k) (Nat.sub_le m k) ksk (packTree b k hk ksk cts) := by
  unfold packLWEsSparse packLWEsSparseWithCount traceDown packTree
  rfl

private theorem packTreeWithCount_snd {m q ℓ : ℕ} (b : ℕ) (ksk : ExpandKey m m q ℓ) :
    ∀ (k s : ℕ) (h : k + s = m) (cts : Fin (2 ^ k) → Ciphertext (2 ^ m) q),
      (packTreeWithCount b ksk k s h cts).2 = 2 ^ k - 1 := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s h cts
    change (packTreeWithCount b ksk k (s + 1) (by omega) _).2 +
        (packTreeWithCount b ksk k (s + 1) (by omega) _).2 + 1 = 2 ^ (k + 1) - 1
    rw [ih, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private theorem traceDownWithCount_snd {m q ℓ : ℕ} (b : ℕ) (ksk : ExpandKey m m q ℓ) :
    ∀ (s : ℕ) (hs : s ≤ m) (ct : Ciphertext (2 ^ m) q),
      (traceDownWithCount b ksk s hs ct).2 = s := by
  intro s
  induction s with
  | zero => intros; rfl
  | succ s ih =>
    intro hs ct
    change (traceDownWithCount b ksk s (by omega) _).2 + 1 = s + 1
    rw [ih]

/-- Exact `automorphKeySwitch` call count for sparse tree packing: `2 ^ k - 1 + (m - k)`. -/
theorem packLWEsSparse_keySwitch_count_eq {m q ℓ : ℕ} (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    (packLWEsSparseWithCount b k hk ksk cts).2 = 2 ^ k - 1 + (m - k) := by
  simp only [packLWEsSparseWithCount, packTreeWithCount_snd, traceDownWithCount_snd]

/-- Exact `automorphKeySwitch` call count for full tree packing: `2 ^ m - 1`. -/
theorem packLWEs_keySwitch_count_eq {m q ℓ : ℕ} (b : ℕ)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    (packLWEsSparseWithCount b m le_rfl ksk cts).2 = 2 ^ m - 1 := by
  simp only [packLWEsSparse_keySwitch_count_eq, Nat.sub_self, add_zero]

/-- For `1 ≤ k ≤ m`, sparse tree packing performs strictly fewer `automorphKeySwitch` calls than
`m * 2 ^ k` (which is `2 ^ k` times the `k = 0` single-LWE trace count `m` from
`packLWEsSparse_keySwitch_count_eq`). -/
theorem packLWEsSparse_keySwitch_count_lt_naive {m q ℓ : ℕ} (b k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    (packLWEsSparseWithCount b k hkm ksk cts).2 < m * 2 ^ k := by
  rw [packLWEsSparse_keySwitch_count_eq]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  have hmul : (m - k) * 1 ≤ (m - k) * 2 ^ k := Nat.mul_le_mul_left _ h1
  have hk_mul : 1 * 2 ^ k ≤ k * 2 ^ k := Nat.mul_le_mul_right _ hk1
  have hsplit : m * 2 ^ k = k * 2 ^ k + (m - k) * 2 ^ k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hkm]
  omega

private theorem noiseBound_compose (a c B_in B_ks : ℕ) :
    2 ^ a * (2 ^ c * B_in + (2 ^ c - 1) * B_ks) + (2 ^ a - 1) * B_ks =
      2 ^ (a + c) * B_in + (2 ^ (a + c) - 1) * B_ks := by
  have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h1c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hpow : 2 ^ a * 2 ^ c = 2 ^ (a + c) := (pow_add 2 a c).symm
  have hle : 2 ^ a ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right a c)
  have hsub : 2 ^ a * (2 ^ c - 1) + (2 ^ a - 1) = 2 ^ (a + c) - 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one, hpow]
    omega
  calc 2 ^ a * (2 ^ c * B_in + (2 ^ c - 1) * B_ks) + (2 ^ a - 1) * B_ks
      = (2 ^ a * 2 ^ c) * B_in + (2 ^ a * (2 ^ c - 1) + (2 ^ a - 1)) * B_ks := by ring
    _ = 2 ^ (a + c) * B_in + (2 ^ (a + c) - 1) * B_ks := by rw [hpow, hsub]

private theorem packTree_aux {m q ℓ B_ksk B_in : ℕ}
    (b : ℕ) (hq_pos : m ≠ 0 → 0 < q) (hQ : m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
    (hks : IsExpandKey le_rfl b z ksk B_ksk) :
    ∀ (k s : ℕ) (h : k + s = m) (cts : Fin (2 ^ k) → Ciphertext (2 ^ m) q)
      (μ : Fin (2 ^ k) → ZMod q) (eIn : Fin (2 ^ k) → ℤ),
      (∀ j : Fin (2 ^ k),
        ((cts j).phase z).coeffs ⟨0, Nat.two_pow_pos m⟩ = μ j + (eIn j : ZMod q)) →
      (∀ j : Fin (2 ^ k), |eIn j| ≤ (B_in : ℤ)) →
      ∃ (pOut : Negacyclic (ZMod q) (2 ^ m)) (eOut : Negacyclic ℤ (2 ^ m)),
        (packTreeWithCount b ksk k s h cts).1.phase z = pOut + castPoly eOut ∧
        (∀ i : Fin (2 ^ m), 2 ^ s ∣ i.val →
          pOut.coeffs i = (2 ^ k : ZMod q) * μ ⟨i.val / 2 ^ s, by
            have hmul : 2 ^ k * 2 ^ s = 2 ^ m := by rw [← pow_add, h]
            exact Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩) ∧
        (∀ i : Fin (2 ^ m), 2 ^ s ∣ i.val →
          |eOut.coeffs i| ≤ (2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ))
  | 0, s, h, cts, μ, eIn, hph, he => by
    have hpow : 2 ^ m = 2 ^ s := by rw [← h, zero_add]
    let e0 : Negacyclic ℤ (2 ^ m) :=
      Negacyclic.ofCoeffs fun i => if i.val = 0 then eIn ⟨0, Nat.one_pos⟩ else 0
    refine ⟨(cts ⟨0, Nat.one_pos⟩).phase z - castPoly e0, e0, (sub_add_cancel _ _).symm,
      fun i hi => ?_, fun i hi => by
        simpa [e0, Nat.eq_zero_of_dvd_of_lt hi (hpow ▸ i.isLt)] using he ⟨0, Nat.one_pos⟩⟩
    have hfin : i = ⟨0, Nat.two_pow_pos m⟩ :=
      Fin.ext (Nat.eq_zero_of_dvd_of_lt hi (hpow ▸ i.isLt))
    subst hfin
    simpa [e0, coeffs_mapPoly] using
      congrArg (· - (eIn ⟨0, Nat.one_pos⟩ : ZMod q)) (hph ⟨0, Nat.one_pos⟩)
  | k + 1, s, h, cts, μ, eIn, hph, he => by
    have : NeZero q := ⟨(hq_pos (by omega)).ne'⟩
    obtain ⟨e_ksk, hksk_r, he_ksk⟩ := hks ⟨s, by omega⟩
    let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
    let B_prev := 2 ^ k * B_in + (2 ^ k - 1) * B_ks
    have htwo := pow_succ' 2 k
    let ev (j : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) := ⟨2 * j.val, by linarith [j.isLt, htwo]⟩
    let od (j : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) := ⟨2 * j.val + 1, by linarith [j.isLt, htwo]⟩
    obtain ⟨pE, eE, hphE, hpE, heE⟩ := packTree_aux b hq_pos hQ z ksk hks k (s + 1) (by omega)
      (cts ∘ ev) (μ ∘ ev) (eIn ∘ ev) (fun _ => hph _) (fun _ => he _)
    obtain ⟨pO, eO, hphO, hpO, heO⟩ := packTree_aux b hq_pos hQ z ksk hks k (s + 1) (by omega)
      (cts ∘ od) (μ ∘ od) (eIn ∘ od) (fun _ => hph _) (fun _ => he _)
    obtain ⟨eOut, hstep_ph, hstep_bd⟩ := packStep_phase_and_noise_le (B_in := B_prev) b
      (hQ (by omega)) ⟨s, by omega⟩ z (ksk.keys ⟨s, by omega⟩) e_ksk hksk_r he_ksk
      _ _ pE pO eE eO hphE hphO heE heO
    refine ⟨(packTreeWithCount b ksk (k + 1) s h cts).1.phase z - castPoly eOut, eOut,
      (sub_add_cancel _ _).symm, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [packTreeWithCount, Negacyclic.coeffs_sub, Pi.sub_apply]
      dsimp only [Function.comp_def, ev, od] at hstep_ph
      rw [hstep_ph i hi, add_sub_cancel_right]
      by_cases h2 : 2 ^ (s + 1) ∣ i.val
      · obtain ⟨t, ht⟩ := h2
        rw [dite_eq_left ⟨t, ht⟩, hpE i ⟨t, ht⟩,
          show (2 ^ (k + 1) : ZMod q) = 2 * (2 ^ k : ZMod q) by rw [pow_succ'], mul_assoc]
        have hidx : 2 * (i.val / 2 ^ (s + 1)) = i.val / 2 ^ s := by
          rw [ht, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), pow_succ, mul_assoc,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        exact congrArg (fun x => (2 ^ k : ZMod q) * μ x) (Fin.ext hidx) |> congrArg (2 * ·)
      · obtain ⟨hle, t, ht⟩ := dvd_sub_of_not_dvd_succ hi h2
        rw [dite_eq_right h2, hpO ⟨i.val - 2 ^ s, by omega⟩ ⟨t, ht⟩,
          show (2 ^ (k + 1) : ZMod q) = 2 * (2 ^ k : ZMod q) by rw [pow_succ'], mul_assoc]
        have hidx : 2 * ((i.val - 2 ^ s) / 2 ^ (s + 1)) + 1 = i.val / 2 ^ s := by
          have hi_eq : i.val = 2 ^ s * (2 * t + 1) := by
            rw [← Nat.sub_add_cancel hle, ht, pow_succ]
            ring
          rw [ht, Nat.mul_div_cancel_left _ (Nat.two_pow_pos (s + 1)), hi_eq,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
        exact congrArg (fun x => (2 ^ k : ZMod q) * μ x) (Fin.ext hidx) |> congrArg (2 * ·)
    · have hbd_eq : 2 * B_prev + B_ks = 2 ^ (k + 1) * B_in + (2 ^ (k + 1) - 1) * B_ks := by
        simpa [add_comm 1 k, B_prev] using noiseBound_compose 1 k B_in B_ks
      exact le_trans (show |eOut.coeffs i| ≤ ↑(2 * B_prev + B_ks) from hstep_bd i hi)
        (by exact_mod_cast hbd_eq.le)

private theorem traceDown_aux {m q ℓ B_ksk : ℕ}
    (b : ℕ) (hq_pos : m ≠ 0 → 0 < q) (hQ : m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
    (hks : IsExpandKey le_rfl b z ksk B_ksk) :
    ∀ (s : ℕ) (hs : s ≤ m) (B_in : ℕ) (ct : Ciphertext (2 ^ m) q)
      (p : Negacyclic (ZMod q) (2 ^ m)) (e : Negacyclic ℤ (2 ^ m)),
      ct.phase z = p + castPoly e →
      (∀ i : Fin (2 ^ m), 2 ^ s ∣ i.val → |e.coeffs i| ≤ (B_in : ℤ)) →
      ∃ eOut : Negacyclic ℤ (2 ^ m),
        (∀ i : Fin (2 ^ m),
          ((traceDownWithCount b ksk s hs ct).1.phase z).coeffs i =
            (if 2 ^ s ∣ i.val then (2 ^ s : ZMod q) * p.coeffs i else 0) +
            (castPoly eOut).coeffs i) ∧
        (∀ i : Fin (2 ^ m),
          |eOut.coeffs i| ≤ (2 ^ s * B_in + (2 ^ s - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ))
  | 0, _, _, ct, p, e, hph, he =>
    ⟨e, fun i => by simp [traceDownWithCount, hph], fun i => by simpa using he i (by simp)⟩
  | s + 1, hs, B_in, ct, p, e, hph, he => by
    have hm0 : m ≠ 0 := by omega
    have : NeZero q := ⟨(hq_pos hm0).ne'⟩
    obtain ⟨e_ksk, hksk_r, he_ksk⟩ := hks ⟨s, by omega⟩
    obtain ⟨e1, h1, hb1⟩ := traceStep_phase_and_noise_le b (hQ hm0) ⟨s, by omega⟩ z
      (ksk.keys ⟨s, by omega⟩) e_ksk hksk_r he_ksk ct p e hph he
    let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
    let p1 := (traceStep b ⟨s, by omega⟩ (ksk.keys ⟨s, by omega⟩) ct).phase z - castPoly e1
    obtain ⟨eOut, h2, hb2⟩ := traceDown_aux b hq_pos hQ z ksk hks s (by omega)
      (2 * B_in + B_ks) _ p1 e1 (sub_add_cancel _ _).symm hb1
    refine ⟨eOut, fun i => ?_, fun i => ?_⟩
    · rw [traceDownWithCount, h2 i]
      congr 1
      by_cases hs1 : 2 ^ s ∣ i.val
      · have hp1 : p1.coeffs i = if 2 ^ (s + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
          simpa [p1, add_sub_cancel_right] using
            congrArg (· - (castPoly e1).coeffs i) (h1 i hs1)
        rw [ite_eq_left hs1, hp1]
        by_cases hs2 : 2 ^ (s + 1) ∣ i.val
        · rw [ite_eq_left hs2, ite_eq_left hs2, pow_succ]
          ring
        · simp only [hs2, ↓reduceIte, mul_zero]
      · simp only [hs1, show ¬ 2 ^ (s + 1) ∣ i.val from
          fun h => hs1 (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ s)) h), ↓reduceIte]
    · have hbd_eq := noiseBound_compose s 1 B_in B_ks
      have hbd := hb2 i
      rw [show 2 * B_in + B_ks = 2 ^ 1 * B_in + (2 ^ 1 - 1) * B_ks by omega] at hbd
      exact le_trans hbd (by dsimp only [B_ks] at hbd_eq ⊢; rw [hbd_eq])

/-- Phase and worst-case `ℓ_∞` noise bound for `packLWEsSparse` (no `Odd q` requirement; `hq_pos`
and `hq_decomp` guarded on `m ≠ 0 →`): strided indices `2 ^ (m - k) ∣ i.val` carry
`(2 ^ m : ZMod q) * μ (i / 2 ^ (m - k))`, non-strided indices carry `0`, and noise is bounded by
`packLWEsNoiseBound`. -/
theorem packLWEsSparse_phase_and_noise_le {m q ℓ B_ksk B_in : ℕ}
    (b k : ℕ) (hk : k ≤ m) (hq_pos : m ≠ 0 → 0 < q) (hq_decomp : m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
    (hks : IsExpandKey le_rfl b z ksk B_ksk)
    (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q)
    (μ : Fin (2 ^ k) → ZMod q) (eIn : Fin (2 ^ k) → ℤ)
    (hph : ∀ j : Fin (2 ^ k), (cts j).phase z.coeffs = μ j + (eIn j : ZMod q))
    (he : ∀ j : Fin (2 ^ k), |eIn j| ≤ (B_in : ℤ)) :
    ∃ eOut : Negacyclic ℤ (2 ^ m),
      (∀ i : Fin (2 ^ m),
        ((packLWEsSparse b k hk ksk cts).phase z).coeffs i =
          (if 2 ^ (m - k) ∣ i.val then
            (2 ^ m : ZMod q) * μ ⟨i.val / 2 ^ (m - k), by
              have hmul : 2 ^ k * 2 ^ (m - k) = 2 ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hk]
              exact Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
           else 0) + (castPoly eOut).coeffs i) ∧
      (∀ i : Fin (2 ^ m), |eOut.coeffs i| ≤ (packLWEsNoiseBound m b ℓ B_ksk B_in : ℕ)) := by
  let B_ks := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
  obtain ⟨pP, eP, hphP, hpP, heP⟩ := packTree_aux b hq_pos hq_decomp z ksk hks k (m - k)
    (Nat.add_sub_of_le hk) (fun j => lweToRLWE (cts j)) μ eIn
    (fun j => by rw [phase_lweToRLWE_coeff_zero (Nat.two_pow_pos m).ne', hph j]) he
  obtain ⟨eOut, htr, hbd⟩ := traceDown_aux b hq_pos hq_decomp z ksk hks (m - k) (Nat.sub_le m k)
    (2 ^ k * B_in + (2 ^ k - 1) * B_ks) _ pP eP hphP heP
  refine ⟨eOut, fun i => ?_, fun i => ?_⟩
  · simp only [packLWEsSparse, packLWEsSparseWithCount, htr i]
    congr 1
    by_cases hdv : 2 ^ (m - k) ∣ i.val
    · rw [ite_eq_left hdv, ite_eq_left hdv, hpP i hdv, ← mul_assoc,
        show (2 ^ (m - k) : ZMod q) * (2 ^ k : ZMod q) = (2 ^ m : ZMod q) by
          rw [← pow_add, Nat.sub_add_cancel hk]]
    · simp [hdv]
  · have hbd_eq := noiseBound_compose (m - k) k B_in B_ks
    rw [Nat.sub_add_cancel hk] at hbd_eq
    simpa only [hbd_eq, packLWEsNoiseBound, B_ks] using hbd i

/-- Phase and worst-case `ℓ_∞` noise bound for full `packLWEs` (no `Odd q` requirement; `hq_pos`
and `hq_decomp` guarded on `m ≠ 0 →`). -/
theorem packLWEs_phase_and_noise_le {m q ℓ B_ksk B_in : ℕ}
    (b : ℕ) (hq_pos : m ≠ 0 → 0 < q) (hq_decomp : m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
    (hks : IsExpandKey le_rfl b z ksk B_ksk)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q)
    (μ : Fin (2 ^ m) → ZMod q) (eIn : Fin (2 ^ m) → ℤ)
    (hph : ∀ j : Fin (2 ^ m), (cts j).phase z.coeffs = μ j + (eIn j : ZMod q))
    (he : ∀ j : Fin (2 ^ m), |eIn j| ≤ (B_in : ℤ)) :
    ∃ eOut : Negacyclic ℤ (2 ^ m),
      (∀ i : Fin (2 ^ m),
        ((packLWEs b ksk cts).phase z).coeffs i =
          (2 ^ m : ZMod q) * μ i + (castPoly eOut).coeffs i) ∧
      (∀ i : Fin (2 ^ m), |eOut.coeffs i| ≤ (packLWEsNoiseBound m b ℓ B_ksk B_in : ℕ)) := by
  obtain ⟨eOut, h1, h2⟩ := packLWEsSparse_phase_and_noise_le b m le_rfl hq_pos hq_decomp z ksk hks
    cts μ eIn hph he
  refine ⟨eOut, fun i => ?_, h2⟩
  simpa [packLWEs] using h1 i

/-! ### 4. Pre-Scaled Unit-Gain Packing (`Odd q`) and BFV Decryption Bridge -/

/-- Unit-gain worst-case `ℓ_∞` noise bound for `packLWEsScaled`:
`B_in + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)`. -/
@[expose] def packLWEsScaledNoiseBound (m b ℓ B_ksk B_in : ℕ) : ℕ :=
  B_in + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)

/-- Pre-scaled unit-gain full tree packing for `Odd q`: scales each input LWE ciphertext by
`(2 ^ m : ZMod q)⁻¹` before calling `packLWEs`, canceling both the `2 ^ m` message factor and the
`2 ^ m` input-noise blowup. -/
@[expose] def packLWEsScaled {m q ℓ : ℕ} (b : ℕ) (ksk : ExpandKey m m q ℓ)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let inv : ZMod q := (2 ^ m : ZMod q)⁻¹
  packLWEs b ksk (fun j => materializeLWECt ⟨inv • (cts j).mask, inv * (cts j).body⟩)

/-- Phase and unit-gain `ℓ_∞` noise bound for `packLWEsScaled` (`hQ_odd` and `hq_decomp` guarded
on `m ≠ 0 →`; at `m = 0`, `(2 ^ 0 : ZMod q)⁻¹ = 1` for every `q`, including `q = 0` and even `q`).
-/
theorem packLWEsScaled_phase_and_noise_le {m q ℓ B_ksk B_in : ℕ}
    (hQ_odd : m ≠ 0 → Odd q) (b : ℕ) (hq_decomp : m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
    (hks : IsExpandKey le_rfl b z ksk B_ksk)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q)
    (μ : Fin (2 ^ m) → ZMod q) (eIn : Fin (2 ^ m) → ℤ)
    (hph : ∀ j : Fin (2 ^ m), (cts j).phase z.coeffs = μ j + (eIn j : ZMod q))
    (he : ∀ j : Fin (2 ^ m), |eIn j| ≤ (B_in : ℤ)) :
    ∃ eOut : Negacyclic ℤ (2 ^ m),
      (packLWEsScaled b ksk cts).phase z =
        Negacyclic.ofCoeffs μ + castPoly eOut ∧
      (∀ i : Fin (2 ^ m), |eOut.coeffs i| ≤ (packLWEsScaledNoiseBound m b ℓ B_ksk B_in : ℕ)) := by
  have hq_pos : m ≠ 0 → 0 < q := fun hm => (hQ_odd hm).pos
  have hinv : (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := by
    by_cases hm : m = 0
    · subst hm
      simp
    · have hodd := hQ_odd hm
      have : NeZero q := ⟨hodd.pos.ne'⟩
      have hcop : Nat.Coprime (2 ^ m) q := ((Nat.coprime_two_right.mpr hodd).pow_right m).symm
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one (2 ^ m) hcop
  have hsc (j : Fin (2 ^ m)) :
      (materializeLWECt
        ⟨(2 ^ m : ZMod q)⁻¹ • (cts j).mask, (2 ^ m : ZMod q)⁻¹ * (cts j).body⟩).phase z.coeffs =
        (2 ^ m : ZMod q)⁻¹ * (μ j + (eIn j : ZMod q)) + ((0 : ℤ) : ZMod q) := by
    simp only [materializeLWECt_eq, LWECiphertext.phase, smul_dotProduct, smul_eq_mul,
      Int.cast_zero, add_zero, ← mul_sub]
    rw [← LWECiphertext.phase, hph j]
  obtain ⟨eKS, hpk, hb⟩ := packLWEs_phase_and_noise_le (B_in := 0) b hq_pos hq_decomp z ksk hks
    (fun j => materializeLWECt
      ⟨(2 ^ m : ZMod q)⁻¹ • (cts j).mask, (2 ^ m : ZMod q)⁻¹ * (cts j).body⟩)
    (fun j => (2 ^ m : ZMod q)⁻¹ * (μ j + (eIn j : ZMod q)))
    (fun _ => 0) hsc (fun _ => by simp)
  refine ⟨Negacyclic.ofCoeffs eIn + eKS, Negacyclic.ext (funext fun i => ?_), fun i => ?_⟩
  · rw [packLWEsScaled, hpk i, ← mul_assoc, hinv, one_mul]
    simp only [Negacyclic.coeffs_add, Pi.add_apply, map_add, coeffs_mapPoly, Int.coe_castRingHom]
    ring
  · have hks_i : |eKS.coeffs i| ≤ ((2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) := by
      simpa [packLWEsNoiseBound] using hb i
    simp only [Negacyclic.coeffs_add, Pi.add_apply, packLWEsScaledNoiseBound, Nat.cast_add]
    linarith [abs_add_le (eIn i) (eKS.coeffs i), he i, hks_i]

/-- BFV decryption recovery for `packLWEsScaled`: under `t ≠ 1 →`-guarded hypotheses (and
`m ≠ 0 →` on `hQ_odd`/`hq_decomp`, deriving `NeZero q` from `hbudget` when `t ≠ 1`),
`BFV.decrypt t z` recovers `msg : Negacyclic (ZMod t) (2 ^ m)`. -/
theorem bfv_decrypt_packLWEsScaled {m q ℓ t B_ksk B_in : ℕ} [NeZero t]
    (hQ_odd : t ≠ 1 → m ≠ 0 → Odd q) (b : ℕ) (hq_decomp : t ≠ 1 → m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
    (hks : t ≠ 1 → IsExpandKey le_rfl b z ksk B_ksk)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q)
    (msg : Negacyclic (ZMod t) (2 ^ m)) (eIn : Fin (2 ^ m) → ℤ)
    (hph : t ≠ 1 → ∀ j : Fin (2 ^ m),
      (cts j).phase z.coeffs =
        (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q))
    (he : t ≠ 1 → ∀ j : Fin (2 ^ m), |eIn j| ≤ (B_in : ℤ))
    (hbudget : t ≠ 1 →
      2 * (t * packLWEsScaledNoiseBound m b ℓ B_ksk B_in + (q % t) * (t - 1)) < q) :
    BFV.decrypt t z (packLWEsScaled b ksk cts) = msg := by
  by_cases ht1 : t = 1
  · subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  have : NeZero q := ⟨(Nat.zero_lt_of_lt (hbudget ht1)).ne'⟩
  obtain ⟨eOut, hp, hb⟩ := packLWEsScaled_phase_and_noise_le (hQ_odd ht1) b (hq_decomp ht1)
    z ksk (hks ht1) cts (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs eIn
    (hph ht1) (he ht1)
  have hp' : (packLWEsScaled b ksk cts).phase z =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg + eOut) := by
    rw [map_add]
    exact hp
  exact BFV.decrypt_correct_of_nat_bound z (packLWEsScaled b ksk cts) msg eOut hp' hb (hbudget ht1)

/-! ### 5. Witnesses -/

-- Witness W1a: `m = 2, d = 4`, EVEN modulus `q = 2 ^ 16` (`¬ Odd q`), nonzero secret `z`, nonzero
-- KSK and input errors, testing full `k = 2` (`KS = 3`) and sparse `k = 1` (`KS = 2 < 4`).
private example :
    let q := 2 ^ 16
    let z : Negacyclic (ZMod q) (2 ^ 2) := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1])
    let err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let msk : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let ksk : ExpandKey 2 2 q 8 :=
      ⟨fun r => kskEncrypt 2 z (stepAutomorph le_rfl r z) (fun _ => msk) (fun _ => err)⟩
    let μ : Fin (2 ^ 2) → ZMod q := ![100, 200, 300, 400]
    let eIn : Fin (2 ^ 2) → ℤ := ![1, -1, 1, 0]
    let cts : Fin (2 ^ 2) → LWECiphertext (2 ^ 2) q := fun j =>
      ⟨![3, 5, 7, 11], (![3, 5, 7, 11] : Fin (2 ^ 2) → ZMod q) ⬝ᵥ z.coeffs + μ j + (eIn j : ZMod q)⟩
    ¬ Odd q ∧
      (packLWEsSparseWithCount 2 1 (by decide) ksk (fun j => cts ⟨j.val, by omega⟩)).2 = 2 ∧
      (packLWEsSparseWithCount 2 1 (by decide) ksk (fun j => cts ⟨j.val, by omega⟩)).2 < 2 * 2 ^ 1 ∧
      (packLWEsSparseWithCount 2 2 le_rfl ksk cts).2 = 3 ∧
      (∃ eOut : Negacyclic ℤ (2 ^ 2),
        (∀ i : Fin (2 ^ 2), ((packLWEs 2 ksk cts).phase z).coeffs i =
          (4 : ZMod q) * μ i + (castPoly eOut).coeffs i) ∧
        ∀ i : Fin (2 ^ 2), |eOut.coeffs i| ≤ (packLWEsNoiseBound 2 2 8 1 1 : ℕ)) ∧
      (∃ eS : Negacyclic ℤ (2 ^ 2),
        (∀ i : Fin (2 ^ 2), ((packLWEsSparse 2 1 (by decide) ksk
          (fun j => cts ⟨j.val, by omega⟩)).phase z).coeffs i =
          (if 2 ∣ i.val then (4 : ZMod q) * μ ⟨i.val / 2, by omega⟩ else 0) +
          (castPoly eS).coeffs i) ∧
        ∀ i : Fin (2 ^ 2), |eS.coeffs i| ≤ (packLWEsNoiseBound 2 2 8 1 1 : ℕ)) := by
  intro q z err msk ksk μ eIn cts
  have hks : IsExpandKey le_rfl 2 z ksk 1 := fun r =>
    ⟨fun _ => err, isKSK_kskEncrypt 2 z _ _ _, fun _ i => by
      dsimp only [err]
      fin_cases i <;> decide⟩
  have hph : ∀ j : Fin (2 ^ 2), (cts j).phase z.coeffs = μ j + (eIn j : ZMod q) := fun j => by
    simp only [cts, LWECiphertext.phase]
    ring
  have he : ∀ j : Fin (2 ^ 2), |eIn j| ≤ (1 : ℕ) := fun j => by fin_cases j <;> decide
  refine ⟨fun ⟨t, ht⟩ => by omega,
    packLWEsSparse_keySwitch_count_eq 2 1 (by decide) ksk _,
    packLWEsSparse_keySwitch_count_lt_naive 2 1 (by decide) (by decide) ksk _,
    packLWEs_keySwitch_count_eq 2 ksk cts,
    packLWEs_phase_and_noise_le 2 (fun _ => by decide) (fun _ => by decide) z ksk hks cts μ eIn
      hph he,
    packLWEsSparse_phase_and_noise_le 2 1 (by decide) (fun _ => by decide) (fun _ => by decide) z
      ksk hks
      (fun j => cts ⟨j.val, by omega⟩) (fun j => μ ⟨j.val, by omega⟩)
      (fun j => eIn ⟨j.val, by omega⟩) (fun j => hph _) (fun j => he _)⟩

-- Witness W1b: `m = 2, d = 4`, ODD `q = 65537`, `t = 17`, nonzero secret/KSK/input errors,
-- exercising unit-gain `packLWEsScaled` and `bfv_decrypt_packLWEsScaled`.
private example :
    let q := 65537
    let z : Negacyclic (ZMod q) (2 ^ 2) := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1])
    let err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let msk : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let ksk : ExpandKey 2 2 q 9 :=
      ⟨fun r => kskEncrypt 2 z (stepAutomorph le_rfl r z) (fun _ => msk) (fun _ => err)⟩
    let msg : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 16, 5]
    let eIn : Fin (2 ^ 2) → ℤ := ![1, -1, 1, 0]
    let cts : Fin (2 ^ 2) → LWECiphertext (2 ^ 2) q := fun j =>
      ⟨![3, 5, 7, 11], (![3, 5, 7, 11] : Fin (2 ^ 2) → ZMod q) ⬝ᵥ z.coeffs +
        (castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q)⟩
    BFV.decrypt 17 z (packLWEsScaled 2 ksk cts) = msg := by
  intro q z err msk ksk msg eIn cts
  have hks : IsExpandKey le_rfl 2 z ksk 1 := fun r =>
    ⟨fun _ => err, isKSK_kskEncrypt 2 z _ _ _, fun _ i => by
      dsimp only [err]
      fin_cases i <;> decide⟩
  exact bfv_decrypt_packLWEsScaled (q := q) (B_in := 1) (fun _ _ => ⟨32768, by decide⟩) 2
    (fun _ _ => by decide) z ksk (fun _ => hks) cts msg eIn (fun _ j => by
      dsimp only [cts, LWECiphertext.phase]
      ring)
    (fun _ j => by fin_cases j <;> decide) (fun _ => by decide)

-- Witness W2: `m = 0, k = 0` boundaries — `q = 2 ^ 16, b = 0, ℓ = 0` (proving `hq_decomp` and
-- `Odd q` are inactive at `m = 0`), `q = 0` (proving `hq_pos` is inactive at `m = 0`), and `t = 1`
-- BFV boundary.
private example (ksk₀ : ExpandKey 0 0 (2 ^ 16) 0) (ksk_z : ExpandKey 0 0 0 0)
    (msg₁ : Negacyclic (ZMod 1) (2 ^ 2)) (ksk₁ : ExpandKey 2 2 1 0)
    (cts₁ : Fin (2 ^ 2) → LWECiphertext (2 ^ 2) 1) (z₁ : Negacyclic (ZMod 1) (2 ^ 2)) :
    let q := 2 ^ 16
    let z₀ : Negacyclic (ZMod q) (2 ^ 0) := Negacyclic.ofCoeffs ![1]
    let cts₀ : Fin (2 ^ 0) → LWECiphertext (2 ^ 0) q :=
      fun _ => ⟨![3], (![3] : Fin (2 ^ 0) → ZMod q) ⬝ᵥ z₀.coeffs + (42 : ZMod q)⟩
    let zz : Negacyclic (ZMod 0) (2 ^ 0) := Negacyclic.ofCoeffs ![1]
    let ctsz : Fin (2 ^ 0) → LWECiphertext (2 ^ 0) 0 :=
      fun _ => ⟨![3], (![3] : Fin (2 ^ 0) → ZMod 0) ⬝ᵥ zz.coeffs + (42 : ZMod 0)⟩
    (packLWEsSparseWithCount 0 0 le_rfl ksk₀ cts₀).2 = 0 ∧
      (∃ eOut : Negacyclic ℤ (2 ^ 0),
        (∀ i : Fin (2 ^ 0), ((packLWEs 0 ksk₀ cts₀).phase z₀).coeffs i =
          (1 : ZMod q) * 42 + (castPoly eOut).coeffs i) ∧
        ∀ i : Fin (2 ^ 0), |eOut.coeffs i| ≤ (packLWEsNoiseBound 0 0 0 0 0 : ℕ)) ∧
      (∃ eOut : Negacyclic ℤ (2 ^ 0),
        (∀ i : Fin (2 ^ 0), ((packLWEs 0 ksk_z ctsz).phase zz).coeffs i =
          (1 : ZMod 0) * 42 + (castPoly eOut).coeffs i) ∧
        ∀ i : Fin (2 ^ 0), |eOut.coeffs i| ≤ (packLWEsNoiseBound 0 0 0 0 0 : ℕ)) ∧
      (∃ eOut : Negacyclic ℤ (2 ^ 0),
        (packLWEsScaled 0 ksk₀ cts₀).phase z₀ = Negacyclic.ofCoeffs (fun _ => 42) + castPoly eOut ∧
        ∀ i : Fin (2 ^ 0), |eOut.coeffs i| ≤ (packLWEsScaledNoiseBound 0 0 0 0 0 : ℕ)) ∧
      BFV.decrypt 1 z₁ (packLWEsScaled 0 ksk₁ cts₁) = msg₁ := by
  intro q z₀ cts₀ zz ctsz
  refine ⟨packLWEs_keySwitch_count_eq 0 ksk₀ cts₀,
    packLWEs_phase_and_noise_le 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) z₀ ksk₀
      (fun r => r.elim0) cts₀ (fun _ => 42) (fun _ => 0)
      (fun _ => by simp [cts₀, LWECiphertext.phase]) (fun _ => by simp),
    packLWEs_phase_and_noise_le 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) zz ksk_z
      (fun r => r.elim0) ctsz (fun _ => 42) (fun _ => 0)
      (fun _ => by simp [ctsz, LWECiphertext.phase]) (fun _ => by simp),
    packLWEsScaled_phase_and_noise_le (fun h => (h rfl).elim) 0 (fun h => (h rfl).elim) z₀ ksk₀
      (fun r => r.elim0) cts₀ (fun _ => 42) (fun _ => 0)
      (fun _ => by simp [cts₀, LWECiphertext.phase]) (fun _ => by simp),
    bfv_decrypt_packLWEsScaled (B_ksk := 0) (B_in := 0) (fun h => (h rfl).elim) 0
      (fun h => (h rfl).elim) z₁ ksk₁ (fun h => (h rfl).elim) cts₁ msg₁ (fun _ => 0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)⟩

end Cslib.Crypto.RLWE.TreePack
