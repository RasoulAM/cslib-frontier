/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.Tensor
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugate-Invariant CKKS over the Real Subring

Formalizes conjugate-invariant CKKS arithmetic over the real subring fixed by the conjugation
automorphism `τ_{2d - 1}` of `Negacyclic R d` (background: [KimSong2019], built on
[CheonKimKimSong2017] via `CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`):

1. **Conjugate-invariant subring and compact packing (`IsConjInvariant`, `ciPack`, `ciUnpack`)**:
   characterizes `τ_{2d - 1} p = p` coefficientwise (`p_{d - i} = -p_i` for `i ≠ 0`, and
   `2 * p_n = 0` at `d = 2 * n`), proves ring and Galois automorphism closure, and defines the
   materialized `n`-coefficient packing `ciPack` / `ciUnpack` (exact round-trip whenever `p_n = 0`,
   and automatically for `ℤ`, `ℝ`, `ℂ`, and `ZMod q` with odd `q`).
2. **Purely real canonical embedding and symmetric encoding (`ciEncode`, `ciDecode`)**: shows
   `IsConjInvariant` on `Negacyclic ℤ (2 ^ (m + 1))` holds if and only if every slot of
   `embedInt` has zero imaginary part; defines `ciEncode` by rounding only the `2 ^ m` compact real
   coefficients and packing via `ciPack`, guaranteeing exact `IsConjInvariant` with embedding error
   at most `(2 ^ (m + 1) - 1) / 2`.
3. **Compact ciphertexts and homomorphic operations (`CICiphertext`, `ciToRLWE`, `ciAdd`, `ciSub`,
   `ciRescale`, `ciMulRescale`, `ciRotate`, `stdToCI`, `stdToCIHalf`, `ciDecrypt`)**: stores
   `2 ^ m` mask and `2 ^ m` body coefficients (`2 * 2 ^ m` elements of `ZMod q`) packing `2 ^ m`
   real slots (twice the real slot capacity per coefficient of standard degree-`2 ^ m` CKKS),
   using compact `ciPack` gadget decomposition (`ciDecomp`) so multiplication-relinearization,
   rescaling, rotation, and standard-to-conjugate-invariant conversion preserve `IsConjInvariant`
   and vanishing middle coefficient even for even moduli `q`.

## Scope

* Deterministic algebraic identities and worst-case canonical-embedding / coefficient error bounds
  over `Negacyclic R (2 ^ (m + 1))` (with `2 ^ m` real slots, including `m = 0`). No security
  reductions, sampling laws, or asymptotic runtime claims are proved.
* `ciPack` / `ciUnpack` represent the subring of conjugate-invariant polynomials with vanishing
  middle coefficient (`p.coeffs n = 0`), which equals all of `IsConjInvariant` whenever `2` has no
  nonzero `2`-torsion (including `ℤ`, `ℝ`, `ℂ`, and `ZMod q` for odd `q`). Closure under
  multiplication, Galois automorphisms, `ciDecomp`, and `stdToCI` holds for arbitrary moduli `q`,
  including even `q`.
* `stdToCI` maps a standard ciphertext `ct : Ciphertext (2 ^ (m + 1)) q` encrypted under a
  conjugate-invariant secret `s` (`τ_{2d - 1} s = s`) to a compact `CICiphertext m q` via
  `ct + ct.mapAut (2 * d - 1)` with zero key-switching noise, encrypting `2 * Re(z)` at scale `Δ`
  (equivalently `Re(z)` at scale `2 * Δ`). `stdToCIHalf` multiplies `stdToCI ct` by
  `(2 : ZMod q)⁻¹` for odd `q`, recovering `w` at scale `Δ` when `v + τ v = 2 • w`; dividing by
  `2` in `ZMod q` does not preserve smallness on odd coefficients.
* `ciEncode` uses deterministic coefficientwise rounding of the compact real coefficients rather
  than randomized coordinate-wise rounding.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.IsConjInvariant`: fixed-point predicate for `τ_{2d - 1}`, with closure
  lemmas `Cslib.Crypto.RLWE.CKKS.isConjInvariant_zero`,
  `Cslib.Crypto.RLWE.CKKS.isConjInvariant_one`, `Cslib.Crypto.RLWE.CKKS.isConjInvariant_add`,
  `Cslib.Crypto.RLWE.CKKS.isConjInvariant_sub`, `Cslib.Crypto.RLWE.CKKS.isConjInvariant_neg`,
  `Cslib.Crypto.RLWE.CKKS.isConjInvariant_mul`, `Cslib.Crypto.RLWE.CKKS.isConjInvariant_smul`,
  and `Cslib.Crypto.RLWE.CKKS.isConjInvariant_castPoly`.
* `Cslib.Crypto.RLWE.CKKS.ciPack`, `Cslib.Crypto.RLWE.CKKS.ciUnpack`: materialized compact packing
  and unpacking over `Negacyclic R (n * 2)` (defeq to `2 ^ (m + 1)` at `n = 2 ^ m`), with unfolding
  lemmas `Cslib.Crypto.RLWE.CKKS.ciPack_coeffs`, `Cslib.Crypto.RLWE.CKKS.ciUnpack_apply`,
  `Cslib.Crypto.RLWE.CKKS.ciUnpack_ciPack`, and `Cslib.Crypto.RLWE.CKKS.ciPack_coeffs_mid`.
* `Cslib.Crypto.RLWE.CKKS.ciEncode`, `Cslib.Crypto.RLWE.CKKS.ciDecode`: symmetric conjugate-
  invariant real encoding and real-part decoding for `2 ^ m` slots, with
  `Cslib.Crypto.RLWE.CKKS.isConjInvariant_ciEncode`.
* `Cslib.Crypto.RLWE.CKKS.CICiphertext`, `Cslib.Crypto.RLWE.CKKS.ciToRLWE`,
  `Cslib.Crypto.RLWE.CKKS.ciEncrypt`, `Cslib.Crypto.RLWE.CKKS.ciDecrypt`: compact ciphertext
  container, zero-noise lift, compact encryption, and approximate real decryption.
* `Cslib.Crypto.RLWE.CKKS.ciAdd`, `Cslib.Crypto.RLWE.CKKS.ciSub`,
  `Cslib.Crypto.RLWE.CKKS.ciRescale`, `Cslib.Crypto.RLWE.CKKS.ciDecomp`,
  `Cslib.Crypto.RLWE.CKKS.ciMulRescale`, `Cslib.Crypto.RLWE.CKKS.ciRotate`,
  `Cslib.Crypto.RLWE.CKKS.stdToCI`, `Cslib.Crypto.RLWE.CKKS.stdToCIHalf`: computable compact
  homomorphic operations and ring-switching conversions, with
  `Cslib.Crypto.RLWE.CKKS.ciDecomp_apply`, `Cslib.Crypto.RLWE.CKKS.ciToRLWE_ciAdd`, and
  `Cslib.Crypto.RLWE.CKKS.ciToRLWE_ciSub`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.isConjInvariant_galoisAutomorph`,
  `Cslib.Crypto.RLWE.CKKS.isConjInvariant_iff_coeffs`.
* `Cslib.Crypto.RLWE.CKKS.isConjInvariant_ciPack`,
  `Cslib.Crypto.RLWE.CKKS.ciPack_ciUnpack_of_mid`,
  `Cslib.Crypto.RLWE.CKKS.ciPack_ciUnpack`,
  `Cslib.Crypto.RLWE.CKKS.ciPack_ciUnpack_zmod_odd`,
  `Cslib.Crypto.RLWE.CKKS.ciPack_add`,
  `Cslib.Crypto.RLWE.CKKS.abs_ciPack_coeffs_le`.
* `Cslib.Crypto.RLWE.CKKS.isConjInvariant_iff_embedInt_im_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.abs_embedInt_ciEncode_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.norm_embedInt_ciEncode_add_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_ciDecode_ciEncode_sub_le`.
* `Cslib.Crypto.RLWE.CKKS.ciDecomp_abs_le`,
  `Cslib.Crypto.RLWE.CKKS.ciDecomp_recompose`.
* `Cslib.Crypto.RLWE.CKKS.ciToRLWE_zero`,
  `Cslib.Crypto.RLWE.CKKS.ciAdd_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ciRescale_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ciMulRescale_eq_zero_of_le_one`,
  `Cslib.Crypto.RLWE.CKKS.ciMulRescale_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ciRotate_zero`,
  `Cslib.Crypto.RLWE.CKKS.ciRotate_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.stdToCI_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.stdToCIHalf_phase`,
  `Cslib.Crypto.RLWE.CKKS.stdToCIHalf_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.phase_ciEncrypt`,
  `Cslib.Crypto.RLWE.CKKS.ciDecrypt_error_le`.

## References

Background references only.

* [D. Kim and Y. Song, *Approximate Homomorphic Encryption over the Conjugate-Invariant
  Ring*][KimSong2019], ICISC 2018, LNCS 11396, pp. 85–102.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE

/-! ### 1. Conjugate-Invariant Subring and Compact Packing -/

/-- Conjugate-invariant subring predicate: `p ∈ Negacyclic R d` is fixed by the conjugation
Galois automorphism `τ_{2d - 1}` (`X ↦ X⁻¹`). -/
@[expose] def IsConjInvariant {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (p : Negacyclic R d) : Prop :=
  galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) p = p

theorem isConjInvariant_zero {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    IsConjInvariant hd (0 : Negacyclic R d) := map_zero _

theorem isConjInvariant_one {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    IsConjInvariant hd (1 : Negacyclic R d) := map_one _

theorem isConjInvariant_add {R : Type*} [CommRing R] {d : ℕ} {hd : d ≠ 0}
    {p q : Negacyclic R d} (hp : IsConjInvariant hd p) (hq : IsConjInvariant hd q) :
    IsConjInvariant hd (p + q) := by
  rw [IsConjInvariant, map_add, hp, hq]

theorem isConjInvariant_sub {R : Type*} [CommRing R] {d : ℕ} {hd : d ≠ 0}
    {p q : Negacyclic R d} (hp : IsConjInvariant hd p) (hq : IsConjInvariant hd q) :
    IsConjInvariant hd (p - q) := by
  rw [IsConjInvariant, map_sub, hp, hq]

theorem isConjInvariant_neg {R : Type*} [CommRing R] {d : ℕ} {hd : d ≠ 0}
    {p : Negacyclic R d} (hp : IsConjInvariant hd p) :
    IsConjInvariant hd (-p) := by
  rw [IsConjInvariant, map_neg, hp]

theorem isConjInvariant_mul {R : Type*} [CommRing R] {d : ℕ} {hd : d ≠ 0}
    {p q : Negacyclic R d} (hp : IsConjInvariant hd p) (hq : IsConjInvariant hd q) :
    IsConjInvariant hd (p * q) := by
  rw [IsConjInvariant, map_mul, hp, hq]

theorem isConjInvariant_smul {R : Type*} [CommRing R] {d : ℕ} {hd : d ≠ 0}
    (r : R) {p : Negacyclic R d} (hp : IsConjInvariant hd p) :
    IsConjInvariant hd (r • p) := by
  rw [IsConjInvariant, galoisAutomorph_smul, hp]

theorem isConjInvariant_castPoly {d q : ℕ} {hd : d ≠ 0} {p : Negacyclic ℤ d}
    (hp : IsConjInvariant hd p) :
    IsConjInvariant hd (castPoly (q := q) p) := by
  rw [IsConjInvariant, castPoly, ← mapPoly_galoisAutomorph, hp]

theorem isConjInvariant_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ} {hd : d ≠ 0}
    (k : ℕ) (hk : Odd k) {p : Negacyclic R d} (hp : IsConjInvariant hd p) :
    IsConjInvariant hd (galoisAutomorph k hk p) := by
  rw [IsConjInvariant, galoisAutomorph_comp (odd_two_mul_sub_one hd) hk]
  have hcomm := galoisAutomorph_congr (hk₁ := (odd_two_mul_sub_one hd).mul hk)
    (hk₂ := hk.mul (odd_two_mul_sub_one hd)) (by rw [mul_comm]) p
  rw [hcomm, ← galoisAutomorph_comp hk (odd_two_mul_sub_one hd)]
  exact congrArg (galoisAutomorph k hk) hp

private theorem coprime_two_mul_sub_one {d : ℕ} (hd : d ≠ 0) :
    Nat.Coprime (2 * d - 1) d := by
  refine Nat.eq_one_of_dvd_one ?_
  have hsub := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * d - 1) d) 2)
    (Nat.gcd_dvd_left (2 * d - 1) d)
  rwa [show 2 * d - (2 * d - 1) = 1 by omega] at hsub

private theorem coeffs_galoisAutomorph_conj {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (p : Negacyclic R d) (i : Fin d) (hi : i.val ≠ 0) :
    (galoisAutomorph (2 * d - 1) (odd_two_mul_sub_one hd) p).coeffs
        ⟨d - i.val, by omega⟩ = -p.coeffs i := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hcj := coeffs_galoisAutomorph (odd_two_mul_sub_one hd) (coprime_two_mul_sub_one hd) p i
  have hlt := i.isLt
  have hdiv_eq : i.val * (2 * d - 1) = d * (2 * i.val - 1) + (d - i.val) := by
    zify [show 1 ≤ 2 * d by omega, show 1 ≤ 2 * i.val by omega, show i.val ≤ d by omega]
    ring
  have hmod : i.val * (2 * d - 1) % d = d - i.val := by
    rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hq : i.val * (2 * d - 1) / d = 2 * i.val - 1 := by
    rw [hdiv_eq, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hidx : (⟨i.val * (2 * d - 1) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
      ⟨d - i.val, by omega⟩ := Fin.ext hmod
  rw [hidx, hq, (Nat.odd_iff.mpr (by omega) : Odd (2 * i.val - 1)).neg_one_pow,
    neg_one_mul] at hcj
  exact hcj

/-- Coefficientwise characterization of `IsConjInvariant`: `p` is fixed by `τ_{2d - 1}` if and
only if `p_{d - i} = -p_i` for every nonzero index `i` (so at `d = 2 * n`, `2 * p_n = 0`). -/
theorem isConjInvariant_iff_coeffs {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (p : Negacyclic R d) :
    IsConjInvariant hd p ↔
      ∀ (i : Fin d) (hi : i.val ≠ 0), p.coeffs ⟨d - i.val, by omega⟩ = -p.coeffs i := by
  constructor
  · intro hp i hi
    have h := congrArg (fun q : Negacyclic R d => q.coeffs ⟨d - i.val, by omega⟩) hp
    rw [coeffs_galoisAutomorph_conj hd p i hi] at h
    exact h.symm
  · intro hc
    ext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, Nat.pos_of_ne_zero hd⟩ := Fin.ext hj
      subst hj0
      simpa using coeffs_galoisAutomorph (odd_two_mul_sub_one hd) (coprime_two_mul_sub_one hd) p
        ⟨0, Nat.pos_of_ne_zero hd⟩
    · have hinv : d - (d - j.val) = j.val := by have := j.isLt; omega
      have h := coeffs_galoisAutomorph_conj hd p ⟨d - j.val, by have := j.isLt; omega⟩
        (by dsimp only; have := j.isLt; omega)
      have hfin : (⟨d - (d - j.val), by have := j.isLt; omega⟩ : Fin d) = j := Fin.ext hinv
      rw [hfin] at h
      rw [h, hc j hj, neg_neg]

/-- Materialized compact packing of `n` coefficients into a degree-`n * 2` conjugate-invariant
negacyclic polynomial (`0 ↦ c 0`, `1 ≤ i < n ↦ c i`, `n ↦ 0`, `n < i < n * 2 ↦ -c (n * 2 - i)`).
Since `2 ^ (m + 1)` is definitionally `2 ^ m * 2`, `ciPack (2 ^ m)` targets `Negacyclic R
(2 ^ (m + 1))` directly without casts. -/
@[expose] def ciPack {R : Type*} [Neg R] [Zero R] (n : ℕ) (c : Fin n → R) :
    Negacyclic R (n * 2) :=
  Negacyclic.ofCoeffs
    (Vector.ofFn fun i : Fin (n * 2) =>
      if h : i.val < n then c ⟨i.val, h⟩
      else if h2 : i.val = n then 0
      else -c ⟨n * 2 - i.val, by omega⟩).get

/-- Materialized unpacking of the first `n` coefficients of a degree-`n * 2` polynomial. -/
@[expose] def ciUnpack {R : Type*} (n : ℕ) (p : Negacyclic R (n * 2)) : Fin n → R :=
  (Vector.ofFn fun i : Fin n => p.coeffs ⟨i.val, by omega⟩).get

@[simp] theorem ciPack_coeffs {R : Type*} [Neg R] [Zero R] (n : ℕ) (c : Fin n → R)
    (i : Fin (n * 2)) :
    (ciPack n c).coeffs i =
      if h : i.val < n then c ⟨i.val, h⟩
      else if h2 : i.val = n then 0
      else -c ⟨n * 2 - i.val, by omega⟩ :=
  Vector.getElem_ofFn i.isLt

@[simp] theorem ciUnpack_apply {R : Type*} (n : ℕ) (p : Negacyclic R (n * 2)) (i : Fin n) :
    ciUnpack n p i = p.coeffs ⟨i.val, by omega⟩ :=
  Vector.getElem_ofFn i.isLt

theorem ciUnpack_ciPack {R : Type*} [Neg R] [Zero R] (n : ℕ) (c : Fin n → R) :
    ciUnpack n (ciPack n c) = c := by
  funext i
  simp [ciUnpack_apply, ciPack_coeffs, i.isLt]

theorem ciPack_coeffs_mid {R : Type*} [Neg R] [Zero R] {n : ℕ} (hn : n ≠ 0) (c : Fin n → R) :
    (ciPack n c).coeffs ⟨n, by omega⟩ = 0 := by
  simp [ciPack_coeffs]

theorem isConjInvariant_ciPack {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) (c : Fin n → R) :
    IsConjInvariant (by omega : n * 2 ≠ 0) (ciPack n c) := by
  rw [isConjInvariant_iff_coeffs]
  intro i hi
  have hil := i.isLt
  simp only [ciPack_coeffs]
  by_cases h1 : i.val < n
  · have h2 : ¬ n * 2 - i.val < n := by omega
    have h3 : ¬ n * 2 - i.val = n := by omega
    rw [dite_eq_right h2, dite_eq_right h3, dite_eq_left h1]
    exact congrArg Neg.neg (congrArg c (Fin.ext (Nat.sub_sub_self (by omega))))
  · by_cases h2 : i.val = n
    · have h3 : ¬ n * 2 - i.val < n := by omega
      have h4 : n * 2 - i.val = n := by omega
      rw [dite_eq_right h3, dite_eq_left h4, dite_eq_right h1, dite_eq_left h2, neg_zero]
    · have h3 : n * 2 - i.val < n := by omega
      rw [dite_eq_left h3, dite_eq_right h1, dite_eq_right h2, neg_neg]

/-- `ciPack` inverts `ciUnpack` on any conjugate-invariant polynomial with vanishing middle
coefficient (valid over arbitrary commutative rings, including `ZMod q` for even `q`). -/
theorem ciPack_ciUnpack_of_mid {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0)
    {p : Negacyclic R (n * 2)} (hp : IsConjInvariant (by omega : n * 2 ≠ 0) p)
    (hmid : p.coeffs ⟨n, by omega⟩ = 0) :
    ciPack n (ciUnpack n p) = p := by
  have hc := (isConjInvariant_iff_coeffs (by omega : n * 2 ≠ 0) p).mp hp
  ext i
  simp only [ciPack_coeffs, ciUnpack_apply]
  split_ifs with h1 h2
  · rfl
  · exact (Fin.ext h2 : i = ⟨n, by omega⟩) ▸ hmid.symm
  · have hil := i.isLt
    have hne : n * 2 - i.val ≠ 0 := by omega
    have h := hc ⟨n * 2 - i.val, by omega⟩ hne
    have hfin : (⟨n * 2 - (n * 2 - i.val), by omega⟩ : Fin (n * 2)) = i :=
      Fin.ext (Nat.sub_sub_self (by omega))
    rw [hfin] at h
    exact h.symm

/-- `ciPack` inverts `ciUnpack` on any conjugate-invariant polynomial over a ring without
nonzero `2`-torsion (such as `ℤ`, `ℝ`, `ℂ`, or `ZMod q` for odd `q`). -/
theorem ciPack_ciUnpack {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {p : Negacyclic R (n * 2)}
    (hp : IsConjInvariant (by omega : n * 2 ≠ 0) p) :
    ciPack n (ciUnpack n p) = p := by
  refine ciPack_ciUnpack_of_mid hn hp (h2 _ ?_)
  have hc := (isConjInvariant_iff_coeffs (by omega : n * 2 ≠ 0) p).mp hp ⟨n, by omega⟩ hn
  have hfin : (⟨n * 2 - n, by omega⟩ : Fin (n * 2)) = ⟨n, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin] at hc
  calc 2 * p.coeffs ⟨n, by omega⟩
      = p.coeffs ⟨n, by omega⟩ + p.coeffs ⟨n, by omega⟩ := two_mul _
    _ = -p.coeffs ⟨n, by omega⟩ + p.coeffs ⟨n, by omega⟩ := by rw [← hc]
    _ = 0 := neg_add_cancel _

/-- `ZMod q` specialization of `ciPack_ciUnpack` for odd moduli `q`. -/
theorem ciPack_ciUnpack_zmod_odd {n q : ℕ} (hn : n ≠ 0) (hq : Odd q)
    {p : Negacyclic (ZMod q) (n * 2)} (hp : IsConjInvariant (by omega : n * 2 ≠ 0) p) :
    ciPack n (ciUnpack n p) = p := by
  refine ciPack_ciUnpack hn (fun x hx => ?_) hp
  obtain ⟨k, rfl⟩ := hq
  have hmul : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * x) = 0 := by rw [hx, mul_zero]
  have hunit : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = 1 := by
    rw [show ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) by
      push_cast; ring, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rwa [← mul_assoc, hunit, one_mul] at hmul

/-- `ciPack` preserves vector addition. -/
theorem ciPack_add {R : Type*} [AddCommGroup R] (n : ℕ) (a b : Fin n → R) :
    ciPack n (a + b) = ciPack n a + ciPack n b := by
  apply Negacyclic.ext
  funext i
  simp only [ciPack_coeffs, coeffs_add, Pi.add_apply]
  split_ifs <;> abel

private theorem ciPack_sub {R : Type*} [AddCommGroup R] (n : ℕ) (a b : Fin n → R) :
    ciPack n (a - b) = ciPack n a - ciPack n b := by
  apply Negacyclic.ext
  funext i
  simp only [ciPack_coeffs, coeffs_sub, Pi.sub_apply]
  split_ifs <;> abel

private theorem ciPack_smul {R : Type*} [CommRing R] (n : ℕ) (r : R) (a : Fin n → R) :
    ciPack n (r • a) = r • ciPack n a := by
  apply Negacyclic.ext
  funext i
  simp only [ciPack_coeffs, coeffs_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `mapPoly` commutes with `ciPack`. -/
private theorem mapPoly_ciPack {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin n → R) :
    mapPoly f (ciPack n a) = ciPack n (fun i => f (a i)) := by
  apply Negacyclic.ext
  funext i
  simp only [coeffs_mapPoly, ciPack_coeffs]
  split_ifs <;> simp

private theorem ciPack_sum {R : Type*} [AddCommGroup R] {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → Fin n → R) :
    ∑ k ∈ s, ciPack n (f k) = ciPack n (fun i => ∑ k ∈ s, f k i) := by
  apply Negacyclic.ext
  funext i
  simp only [coeffs_sum, Finset.sum_apply, ciPack_coeffs]
  split_ifs <;> simp [Finset.sum_neg_distrib]

/-- Product of two conjugate-invariant polynomials with vanishing middle coefficient again has
vanishing middle coefficient over any commutative ring. -/
private theorem mul_mid_eq_zero {R : Type*} [CommRing R] (m : ℕ)
    {a b : Negacyclic R (2 ^ (m + 1))}
    (ha : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) a)
    (hb : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) b)
    (ham : a.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0)
    (hbm : b.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0) :
    (a * b).coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0 := by
  have hd : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hpos := Nat.two_pow_pos m
  have hca := (isConjInvariant_iff_coeffs (pow_ne_zero (m + 1) two_ne_zero) a).mp ha
  have hcb := (isConjInvariant_iff_coeffs (pow_ne_zero (m + 1) two_ne_zero) b).mp hb
  rw [coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  refine Finset.sum_involution
    (fun j _ => if hj : j.val = 0 then j else ⟨2 ^ (m + 1) - j.val, by omega⟩)
    ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro j _
    have hjl := j.isLt
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, rotMatrix, Matrix.of_apply, Nat.zero_le, Nat.sub_zero,
        ham, zero_mul, add_zero]
    · by_cases hjm : j.val = 2 ^ m
      · have hjf : j = ⟨2 ^ m, by omega⟩ := Fin.ext hjm
        simp only [hpos.ne', ↓reduceDIte, hjf, hbm, mul_zero]
        have hgf : (⟨2 ^ (m + 1) - 2 ^ m, by omega⟩ : Fin (2 ^ (m + 1))) = ⟨2 ^ m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hgf, hbm, mul_zero, add_zero]
      · simp only [hj0, ↓reduceDIte, rotMatrix, Matrix.of_apply]
        by_cases hlt : j.val < 2 ^ m
        · have ha' := hca ⟨2 ^ m - j.val, by omega⟩ (by dsimp only; omega)
          have hidxa : (⟨2 ^ (m + 1) - (2 ^ m - j.val), by omega⟩ : Fin (2 ^ (m + 1))) =
              ⟨2 ^ (m + 1) + 2 ^ m - (2 ^ (m + 1) - j.val), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidxa] at ha'
          simp only [hlt.le, show ¬ 2 ^ (m + 1) - j.val ≤ 2 ^ m by omega, ↓reduceDIte,
            ha', hcb j hj0, neg_neg, mul_neg, add_neg_cancel]
        · have ha' := hca ⟨2 ^ m - (2 ^ (m + 1) - j.val), by omega⟩ (by dsimp only; omega)
          have hidxa : (⟨2 ^ (m + 1) - (2 ^ m - (2 ^ (m + 1) - j.val)), by omega⟩ :
              Fin (2 ^ (m + 1))) = ⟨2 ^ (m + 1) + 2 ^ m - j.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidxa] at ha'
          simp only [show ¬ j.val ≤ 2 ^ m by omega, show 2 ^ (m + 1) - j.val ≤ 2 ^ m by omega,
            ↓reduceDIte, ha', hcb j hj0, neg_neg, mul_neg, add_neg_cancel]
  · intro j _ hnz hneq
    by_cases hj0 : j.val = 0
    · exact hnz (by simp [rotMatrix, hj0, ham, Fin.lt_def])
    · simp only [hj0, ↓reduceDIte] at hneq
      have hjm : j.val = 2 ^ m := by
        have := congrArg Fin.val hneq
        dsimp only at this
        omega
      exact hnz (by rw [(Fin.ext hjm : j = ⟨2 ^ m, by omega⟩), hbm, mul_zero])
  · intro j _
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceDIte, show 2 ^ (m + 1) - j.val ≠ 0 by omega]
      exact Fin.ext (by dsimp only; omega)

/-- Odd Galois automorphisms preserve vanishing middle coefficient in
`Negacyclic R (2 ^ (m + 1))`. -/
private theorem automorph_mid_eq_zero {R : Type*} [CommRing R] (m k : ℕ) (hk : Odd k)
    {p : Negacyclic R (2 ^ (m + 1))}
    (hmid : p.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0) :
    (galoisAutomorph k hk p).coeffs
      ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0 := by
  have hd : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hcop : Nat.Coprime k (2 ^ (m + 1)) :=
    (Nat.coprime_two_right.mpr hk).pow_right (m + 1)
  have hpos := Nat.two_pow_pos m
  have hidx : (2 ^ m * k) % 2 ^ (m + 1) = 2 ^ m := by
    obtain ⟨t, rfl⟩ := hk
    rw [show 2 ^ m * (2 * t + 1) = 2 ^ (m + 1) * t + 2 ^ m by rw [hd]; ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h := coeffs_galoisAutomorph hk hcop p ⟨2 ^ m, by omega⟩
  have hfin : (⟨2 ^ m * k % 2 ^ (m + 1), by omega⟩ : Fin (2 ^ (m + 1))) =
      ⟨2 ^ m, by omega⟩ := Fin.ext hidx
  rw [hfin, hmid, mul_zero] at h
  exact h

private theorem add_automorph_conj_mid {R : Type*} [CommRing R] (m : ℕ)
    (p : Negacyclic R (2 ^ (m + 1))) :
    (p + galoisAutomorph (2 * 2 ^ (m + 1) - 1)
      (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)) p).coeffs
        ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0 := by
  have hd : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hpos := Nat.two_pow_pos m
  have h := coeffs_galoisAutomorph_conj (pow_ne_zero (m + 1) two_ne_zero) p
    ⟨2 ^ m, by omega⟩ hpos.ne'
  have hfin : (⟨2 ^ (m + 1) - 2 ^ m, by omega⟩ : Fin (2 ^ (m + 1))) = ⟨2 ^ m, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin] at h
  rw [coeffs_add, Pi.add_apply, h, add_neg_cancel]

private theorem isConjInvariant_add_conj {R : Type*} [CommRing R] (m : ℕ)
    (p : Negacyclic R (2 ^ (m + 1))) :
    IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero)
      (p + galoisAutomorph (2 * 2 ^ (m + 1) - 1)
        (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)) p) := by
  have hd := pow_ne_zero (m + 1) two_ne_zero
  rw [IsConjInvariant, map_add,
    galoisAutomorph_comp (odd_two_mul_sub_one hd) (odd_two_mul_sub_one hd)]
  have hpos := Nat.two_pow_pos (m + 1)
  have hsq : (2 * 2 ^ (m + 1) - 1) * (2 * 2 ^ (m + 1) - 1) % (2 * 2 ^ (m + 1)) = 1 := by
    rw [show (2 * 2 ^ (m + 1) - 1) * (2 * 2 ^ (m + 1) - 1) =
        2 * 2 ^ (m + 1) * (2 * 2 ^ (m + 1) - 2) + 1 by
          zify [show 1 ≤ 2 * 2 ^ (m + 1) by omega, show 2 ≤ 2 * 2 ^ (m + 1) by omega]; ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hcongr := galoisAutomorph_congr (d := 2 ^ (m + 1))
    (hk₁ := (odd_two_mul_sub_one hd).mul (odd_two_mul_sub_one hd))
    (hk₂ := odd_one)
    (by rw [hsq, Nat.mod_eq_of_lt (by omega)]) p
  rw [hcongr, galoisAutomorph_one]
  exact add_comm _ _

/-! ### 2. Real Canonical Embedding and Symmetric Real Encoding -/

private theorem two_pow_succ_div_two (m : ℕ) : 2 ^ (m + 1) / 2 = 2 ^ m := by
  rw [pow_succ', Nat.mul_div_right _ (by decide)]

/-- `p : Negacyclic ℤ (2 ^ (m + 1))` is conjugate-invariant if and only if every slot of
`embedInt` has zero imaginary part. -/
theorem isConjInvariant_iff_embedInt_im_eq_zero {m : ℕ} (p : Negacyclic ℤ (2 ^ (m + 1))) :
    IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) p ↔
      ∀ j : Fin (2 ^ (m + 1) / 2),
        (embedInt (pow_ne_zero (m + 1) two_ne_zero) p j).im = 0 := by
  have hd := pow_ne_zero (m + 1) two_ne_zero
  constructor
  · intro hp j
    have h := embedInt_automorph_neg_one hd p j
    rw [hp] at h
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  · intro him
    have hstar : embedInt hd (galoisAutomorph (2 * 2 ^ (m + 1) - 1) (odd_two_mul_sub_one hd) p) =
        embedInt hd p := by
      funext j
      rw [embedInt_automorph_neg_one]
      apply Complex.ext
      · rw [Complex.star_def, Complex.conj_re]
      · rw [Complex.star_def, Complex.conj_im, him j, neg_zero]
    have hR : mapPoly (Int.castRingHom ℝ)
        (galoisAutomorph (2 * 2 ^ (m + 1) - 1) (odd_two_mul_sub_one hd) p) =
        mapPoly (Int.castRingHom ℝ) p :=
      canonicalEmbedReal_injective (Nat.succ_pos m) (by
        simpa only [embedInt_eq_canonicalEmbedReal] using hstar)
    ext i
    have hi := congrArg (fun q : Negacyclic ℝ (2 ^ (m + 1)) => q.coeffs i) hR
    simp only [coeffs_mapPoly, eq_intCast] at hi
    exact_mod_cast hi

/-- Symmetric conjugate-invariant encoding of `2 ^ m` real slots into `Negacyclic ℤ (2 ^ (m + 1))`
by rounding only the `2 ^ m` compact coefficients of `(canonicalEmbedRealEquiv (m + 1)).symm` and
packing via `ciPack`, guaranteeing exact `IsConjInvariant` even at half-integer ties. -/
noncomputable def ciEncode (m : ℕ) (Δ : ℝ) (x : Fin (2 ^ m) → ℝ) : Negacyclic ℤ (2 ^ (m + 1)) :=
  let z : Fin (2 ^ (m + 1) / 2) → ℂ := fun j =>
    (x ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (two_pow_succ_div_two m)⟩ : ℂ)
  let r : Negacyclic ℝ (2 ^ (m + 1)) := (canonicalEmbedRealEquiv (Nat.succ_pos m)).symm z
  ciPack (2 ^ m) fun i => round (Δ * r.coeffs ⟨i.val, by rw [pow_succ]; omega⟩)

/-- Conjugate-invariant real-part decoding of `2 ^ m` real slots from
`Negacyclic ℤ (2 ^ (m + 1))`. -/
noncomputable def ciDecode (m : ℕ) (Δ : ℝ) (p : Negacyclic ℤ (2 ^ (m + 1))) (j : Fin (2 ^ m)) : ℝ :=
  (decode (pow_ne_zero (m + 1) two_ne_zero) Δ p
    ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (two_pow_succ_div_two m).symm⟩).re

theorem isConjInvariant_ciEncode (m : ℕ) (Δ : ℝ) (x : Fin (2 ^ m) → ℝ) :
    IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) := by
  unfold ciEncode
  exact isConjInvariant_ciPack (Nat.two_pow_pos m).ne' _

/-- Unscaled `ciEncode` embedding error bound: `‖σ(ciEncode m Δ x) j - Δ * x j‖ ≤ (d - 1) / 2`,
strictly sharper than `d / 2` because the middle coefficient `2 ^ m` vanishes identically. -/
theorem abs_embedInt_ciEncode_sub_le (m : ℕ) (Δ : ℝ) (x : Fin (2 ^ m) → ℝ) (j : Fin (2 ^ m)) :
    let j' : Fin (2 ^ (m + 1) / 2) :=
      ⟨j.val, by rw [pow_succ', Nat.mul_div_right _ (by decide)]; exact j.isLt⟩
    |(embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) j').re - Δ * x j| ≤
      ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 := by
  have hd := pow_ne_zero (m + 1) two_ne_zero
  have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  let z : Fin (2 ^ (m + 1) / 2) → ℂ := fun k =>
    (x ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (two_pow_succ_div_two m)⟩ : ℂ)
  let r : Negacyclic ℝ (2 ^ (m + 1)) := (canonicalEmbedRealEquiv (Nat.succ_pos m)).symm z
  have hr_ev (k) : canonicalEmbedReal (2 ^ (m + 1)) hd r k = z k := by
    simpa only [r, canonicalEmbedRealEquiv_apply, canonicalEmbedReal_apply] using
      congrFun ((canonicalEmbedRealEquiv (Nat.succ_pos m)).apply_symm_apply z) k
  have hci := (isConjInvariant_iff_coeffs hd r).mp <| canonicalEmbedReal_injective (Nat.succ_pos m)
    <| funext fun k => by
      rw [canonicalEmbedReal_apply, canonicalEmbed_automorph_neg_one (2 ^ (m + 1)) hd r k,
        ← canonicalEmbedReal_apply, hr_ev k]
      simp [z]
  have hmid : r.coeffs ⟨2 ^ m, by omega⟩ = 0 := by
    have hc := hci ⟨2 ^ m, by omega⟩ (Nat.two_pow_pos m).ne'
    rw [(Fin.ext (by dsimp only; omega) :
      (⟨2 ^ (m + 1) - 2 ^ m, by omega⟩ : Fin (2 ^ (m + 1))) = ⟨2 ^ m, by omega⟩)] at hc
    linarith
  let err := mapPoly (Int.castRingHom ℝ) (ciEncode m Δ x) - Δ • r
  have hcoeff_bd (k : Fin (2 ^ (m + 1))) :
      |err.coeffs k| ≤ if k.val = 2 ^ m then 0 else (1 : ℝ) / 2 := by
    rw [show err.coeffs k =
      ((ciPack (2 ^ m) fun i => round (Δ * r.coeffs ⟨i.val, by omega⟩)).coeffs
        ⟨k.val, by rw [← pow_succ]; exact k.isLt⟩ : ℝ) - Δ * r.coeffs k from rfl, ciPack_coeffs]
    rcases lt_trichotomy k.val (2 ^ m) with h1 | h2' | h3
    · rw [dite_eq_left h1, ite_eq_right h1.ne, abs_sub_comm]
      exact abs_sub_round _
    · rw [dite_eq_right (not_lt.mpr h2'.ge), dite_eq_left h2', ite_eq_left h2',
        (Fin.ext h2' : k = ⟨2 ^ m, by omega⟩), hmid]
      simp
    · have hlt := k.isLt
      have hc := hci ⟨2 ^ (m + 1) - k.val, by omega⟩ (by dsimp only; omega)
      rw [(Fin.ext (by dsimp only; omega) :
        (⟨2 ^ (m + 1) - (2 ^ (m + 1) - k.val), by omega⟩ : Fin _) = k)] at hc
      let v := r.coeffs ⟨2 ^ (m + 1) - k.val, by omega⟩
      rw [dite_eq_right (not_lt.mpr h3.le), dite_eq_right h3.ne', ite_eq_right h3.ne', hc,
        congrArg r.coeffs (Fin.ext (by dsimp only; omega) :
          (⟨2 ^ m * 2 - k.val, by omega⟩ : Fin _) = ⟨2 ^ (m + 1) - k.val, by omega⟩),
        show ((-(round (Δ * v)) : ℤ) : ℝ) - Δ * -v = Δ * v - round (Δ * v) by push_cast; ring]
      exact abs_sub_round _
  let j' : Fin (2 ^ (m + 1) / 2) := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (two_pow_succ_div_two m).symm⟩
  let mid : Fin (2 ^ (m + 1)) := ⟨2 ^ m, by omega⟩
  have hsub : embedInt hd (ciEncode m Δ x) j' - (Δ : ℂ) * (x j : ℂ) =
      canonicalEmbed (2 ^ (m + 1)) hd (mapPoly Complex.ofRealHom err) j' := by
    rw [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply]
    simp only [err, map_sub, mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← canonicalEmbedReal_apply, hr_ev j', z, j']
  have hsum : ∑ k : Fin (2 ^ (m + 1)),
      ‖(mapPoly Complex.ofRealHom err).coeffs k‖ ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 :=
    (Finset.sum_le_sum fun k _ => by
      simpa only [coeffs_mapPoly, Complex.ofRealHom_eq_coe, Complex.norm_real,
        Real.norm_eq_abs] using hcoeff_bd k).trans_eq <| by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ mid), Finset.sum_congr rfl fun k hk =>
        ite_eq_right fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)]
      simp [mid, Finset.card_erase_of_mem (Finset.mem_univ mid), div_eq_mul_inv]
  dsimp only
  rw [show ((embedInt hd (ciEncode m Δ x) j').re - Δ * x j) =
    (embedInt hd (ciEncode m Δ x) j' - (Δ : ℂ) * (x j : ℂ)).re by simp]
  exact (Complex.abs_re_le_norm _).trans (hsub ▸ (norm_canonicalEmbed_le_sum _ hd _ j').trans hsum)

/-- Approximate encode-decode bound for `ciEncode` and `ciDecode`:
`|ciDecode m Δ (ciEncode m Δ x) j - x j| ≤ (2 ^ (m + 1) - 1) / (2 * Δ)` for `0 < Δ`. -/
theorem abs_ciDecode_ciEncode_sub_le (m : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin (2 ^ m) → ℝ)
    (j : Fin (2 ^ m)) :
    |ciDecode m Δ (ciEncode m Δ x) j - x j| ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / (2 * Δ) := by
  let j' : Fin (2 ^ (m + 1) / 2) :=
    ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (two_pow_succ_div_two m).symm⟩
  have hre : ciDecode m Δ (ciEncode m Δ x) j - x j =
      Δ⁻¹ * ((embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) j').re - Δ * x j) := by
    simp only [ciDecode, decode_apply, ← embedInt_apply, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hΔ.ne']
    ring
  rw [hre, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
  exact (mul_le_mul_of_nonneg_left (abs_embedInt_ciEncode_sub_le m Δ x j)
    (inv_nonneg.mpr hΔ.le)).trans_eq (by ring)

/-! ### 3. Compact Ciphertexts, Homomorphic Operations, and `stdToCI` -/

/-- Compact conjugate-invariant CKKS ciphertext storing `2 ^ m` mask and `2 ^ m` body coefficients
(`2 * 2 ^ m` elements of `ZMod q`) for `2 ^ m` real slots. -/
@[ext] structure CICiphertext (m q : ℕ) where
  /-- Compact mask coefficients `c_0, …, c_{2 ^ m - 1}`. -/
  mask : Fin (2 ^ m) → ZMod q
  /-- Compact body coefficients `c_0, …, c_{2 ^ m - 1}`. -/
  body : Fin (2 ^ m) → ZMod q

/-- Zero-noise lift of a compact `CICiphertext m q` to a conjugate-invariant
`Ciphertext (2 ^ (m + 1)) q` (materialized via `ciPack`). -/
@[expose] def ciToRLWE {m q : ℕ} (ct : CICiphertext m q) : Ciphertext (2 ^ (m + 1)) q :=
  ⟨ciPack (2 ^ m) ct.mask, ciPack (2 ^ m) ct.body⟩

private theorem ciPack_zero {R : Type*} [Ring R] (n : ℕ) : ciPack n (0 : Fin n → R) = 0 := by
  ext k
  rw [ciPack_coeffs]
  split_ifs <;> simp

/-- `ciToRLWE` maps the zero compact ciphertext `⟨0, 0⟩` to `0`. -/
theorem ciToRLWE_zero {m q' : ℕ} : ciToRLWE (⟨0, 0⟩ : CICiphertext m q') = 0 := by
  ext i <;> exact congrArg (fun p : Negacyclic (ZMod q') (2 ^ m * 2) => p.coeffs i)
    (ciPack_zero (R := ZMod q') (2 ^ m))

/-- Compact conjugate-invariant encryption of integer message `msg` with compact mask `a`,
compact secret `s`, and integer error `e`: computes `b := ciPack (2 ^ m) a * castPoly (ciPack
(2 ^ m) s) + castPoly (msg + e)` and returns `⟨a, ciUnpack (2 ^ m) b⟩`. -/
@[expose] def ciEncrypt {m q : ℕ} (s : Fin (2 ^ m) → ℤ) (a : Fin (2 ^ m) → ZMod q)
    (msg e : Negacyclic ℤ (2 ^ (m + 1))) : CICiphertext m q :=
  let aP : Negacyclic (ZMod q) (2 ^ (m + 1)) := ciPack (2 ^ m) a
  let sP : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let b : Negacyclic (ZMod q) (2 ^ (m + 1)) := aP * sP + castPoly (q := q) (msg + e)
  ⟨a, ciUnpack (2 ^ m) b⟩

/-- Compact conjugate-invariant approximate real decryption using secret `s : Fin (2 ^ m) → ℤ`. -/
noncomputable def ciDecrypt (m : ℕ) {q : ℕ} (Δ : ℝ) (s : Fin (2 ^ m) → ℤ)
    (ct : CICiphertext m q) (j : Fin (2 ^ m)) : ℝ :=
  (decrypt (pow_ne_zero (m + 1) two_ne_zero) Δ
    (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) (ciToRLWE ct)
    ⟨j.val, by rw [two_pow_succ_div_two]; exact j.isLt⟩).re

/-- Computable homomorphic addition of compact conjugate-invariant ciphertexts. -/
@[expose] def ciAdd {m q : ℕ} (ct₁ ct₂ : CICiphertext m q) : CICiphertext m q where
  mask := (Vector.ofFn fun i => ct₁.mask i + ct₂.mask i).get
  body := (Vector.ofFn fun i => ct₁.body i + ct₂.body i).get

/-- Computable homomorphic subtraction of compact conjugate-invariant ciphertexts. -/
@[expose] def ciSub {m q : ℕ} (ct₁ ct₂ : CICiphertext m q) : CICiphertext m q where
  mask := (Vector.ofFn fun i => ct₁.mask i - ct₂.mask i).get
  body := (Vector.ofFn fun i => ct₁.body i - ct₂.body i).get

/-- Computable compact rescaling from modulus `q` to `q'` via `ZMod.modulusSwitch` on the `2 ^ m`
compact coefficients only (preserving exact `IsConjInvariant` even at half-integer ties). -/
@[expose] def ciRescale {m : ℕ} (q q' : ℕ) (ct : CICiphertext m q) : CICiphertext m q' where
  mask := (Vector.ofFn fun i => ZMod.modulusSwitch q' (ct.mask i)).get
  body := (Vector.ofFn fun i => ZMod.modulusSwitch q' (ct.body i)).get

/-- Compact base-`2 ^ b` gadget decomposition packing the unsigned digits of a compact vector
into `ℓ` conjugate-invariant integer polynomials with vanishing middle coefficient. -/
@[expose] def ciDecomp {m q : ℕ} (b ℓ : ℕ) (c : Fin (2 ^ m) → ZMod q) :
    Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)) :=
  let maskB := 2 ^ b
  (Vector.ofFn fun j : Fin ℓ =>
    let basePow := 2 ^ (j.val * b)
    ciPack (2 ^ m) fun i => ((((c i).val / basePow) % maskB : ℕ) : ℤ)).get

/-- Coefficientwise unfolding lemma for `ciDecomp`. -/
@[simp] theorem ciDecomp_apply {m q : ℕ} (b ℓ : ℕ) (c : Fin (2 ^ m) → ZMod q)
    (j : Fin ℓ) :
    ciDecomp b ℓ c j =
      ciPack (2 ^ m) fun i => ((((c i).val / 2 ^ (j.val * b)) % 2 ^ b : ℕ) : ℤ) :=
  Vector.getElem_ofFn j.isLt

/-- Entrywise absolute-value bound on `ciPack n c` inherited from `c`. -/
theorem abs_ciPack_coeffs_le {n : ℕ} (c : Fin n → ℤ) (B : ℕ)
    (hc : ∀ k, |c k| ≤ (B : ℤ)) (i : Fin (n * 2)) :
    |(ciPack n c).coeffs i| ≤ (B : ℤ) := by
  rw [ciPack_coeffs]
  split_ifs
  · exact hc _
  · rw [abs_zero]
    exact Int.natCast_nonneg _
  · rw [abs_neg]
    exact hc _

/-- Every coefficient of every `ciDecomp` digit polynomial lies in `[-(2 ^ b - 1), 2 ^ b - 1]`. -/
theorem ciDecomp_abs_le {m q : ℕ} (b ℓ : ℕ) (c : Fin (2 ^ m) → ZMod q)
    (j : Fin ℓ) (i : Fin (2 ^ (m + 1))) :
    |(ciDecomp b ℓ c j).coeffs i| ≤ ((2 ^ b - 1 : ℕ) : ℤ) := by
  rw [ciDecomp_apply]
  refine abs_ciPack_coeffs_le _ (2 ^ b - 1) (fun k => ?_) ⟨i.val, by rw [← pow_succ]; exact i.isLt⟩
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast Nat.le_sub_one_of_lt (Nat.mod_lt _ (pow_pos two_pos b))

/-- Exact base-`2 ^ b` recomposition of `ciDecomp` into `ciPack (2 ^ m) c` when `q ≤ 2 ^ (ℓ * b)`.
-/
theorem ciDecomp_recompose {m q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (c : Fin (2 ^ m) → ZMod q) :
    ∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (ciDecomp b ℓ c j) =
      ciPack (2 ^ m) c := by
  have hrec := polyDecomp_recompose b ℓ hq (ciPack (2 ^ m) c)
  have hcast : ∀ j : Fin ℓ,
      (2 ^ (j.val * b) : ZMod q) • castPoly (d := 2 ^ m * 2) (ciDecomp b ℓ c j) =
        ciPack (2 ^ m) (fun i =>
          (2 ^ (j.val * b) : ZMod q) *
            ((((c i).val / 2 ^ (j.val * b)) % 2 ^ b : ℕ) : ZMod q)) :=
    fun j => by
      rw [ciDecomp_apply, castPoly, mapPoly_ciPack, ← ciPack_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_natCast]
  change ∑ j : Fin ℓ,
    (2 ^ (j.val * b) : ZMod q) • castPoly (d := 2 ^ m * 2) (ciDecomp b ℓ c j) =
    ciPack (2 ^ m) c
  simp_rw [hcast]
  rw [ciPack_sum]
  ext i
  simp only [ciPack_coeffs]
  have h2m : 2 ^ m * 2 = 2 * 2 ^ m := Nat.mul_comm _ _
  have hil := i.isLt
  split_ifs with h1 h2
  · have hi := congrArg (fun p => p.coeffs ⟨i.val, i.isLt⟩) hrec
    simpa only [ciPack_coeffs, h1, ↓reduceDIte, coeffs_sum, Finset.sum_apply, coeffs_smul,
      Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly, coeffs_polyDecomp,
      Int.coe_castRingHom, Int.cast_natCast] using hi
  · rfl
  · have hlt : 2 ^ m * 2 - i.val < 2 ^ m := by omega
    have hi := congrArg (fun p => p.coeffs ⟨2 ^ m * 2 - i.val, by omega⟩) hrec
    simpa only [ciPack_coeffs, hlt, ↓reduceDIte, coeffs_sum, Finset.sum_apply, coeffs_smul,
      Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly, coeffs_polyDecomp,
      Int.coe_castRingHom, Int.cast_natCast] using congrArg Neg.neg hi

private theorem ciKeySwitch_spec {m q ℓ : ℕ} [NeZero q] (b B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (ksk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (sP tP : Negacyclic (ZMod q) (2 ^ (m + 1)))
    (hksk : IsKSK b sP tP ksk e_ksk)
    (hksk_ci : ∀ j : Fin ℓ,
      IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ksk.entries j).mask ∧
      IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ksk.entries j).body ∧
      (ksk.entries j).mask.coeffs
        ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0 ∧
      (ksk.entries j).body.coeffs
        ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ (m + 1)) q)
    (hm_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) ct.mask)
    (hm_mid : ct.mask.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let mid : Fin (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩
    let dR : ℝ := (2 ^ (m + 1) : ℕ)
    let a := ciUnpack (2 ^ m) ct.mask
    let u := ciDecomp b ℓ a
    IsConjInvariant hd (∑ j, castPoly (q := q) (u j) * (ksk.entries j).mask) ∧
    IsConjInvariant hd (∑ j, castPoly (q := q) (u j) * (ksk.entries j).body) ∧
    (∑ j, castPoly (q := q) (u j) * (ksk.entries j).mask).coeffs mid = 0 ∧
    (∑ j, castPoly (q := q) (u j) * (ksk.entries j).body).coeffs mid = 0 ∧
    (keySwitchWith ksk u ct).phase sP = ct.phase tP - castPoly (q := q) (u ⬝ᵥ e_ksk) ∧
    (∀ j, ‖embedInt hd (u ⬝ᵥ e_ksk) j‖ ≤
      dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) := by
  let a := ciUnpack (2 ^ m) ct.mask
  let u := ciDecomp b ℓ a
  have hu_ci (j : Fin ℓ) : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (u j) :=
    Eq.mpr (congrArg (IsConjInvariant _) (ciDecomp_apply b ℓ a j))
      (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' _)
  have hu_mid (j : Fin ℓ) : (u j).coeffs
      ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0 := by
    rw [show u j = ciPack (2 ^ m) _ from ciDecomp_apply b ℓ a j]
    exact ciPack_coeffs_mid (Nat.two_pow_pos m).ne' _
  have hcm (j : Fin ℓ) : (castPoly (q := q) (u j)).coeffs
      ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0 := by
    simp only [castPoly, coeffs_mapPoly, hu_mid j, map_zero]
  have ha_pack : ciPack (2 ^ m) a = ct.mask :=
    ciPack_ciUnpack_of_mid (Nat.two_pow_pos m).ne' hm_ci hm_mid
  have hsw := phase_keySwitchWith (fun j : Fin ℓ => (2 ^ (j.val * b) : ZMod q))
    sP tP ksk u (fun j => castPoly (q := q) (e_ksk j)) hksk ct
  rw [show ∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (q := q) (u j) = ct.mask by
    rw [← ha_pack]; exact ciDecomp_recompose b ℓ hq a, sub_self, zero_mul, add_zero] at hsw
  have hks_bd (i : Fin (2 ^ (m + 1))) :
      |(u ⬝ᵥ e_ksk).coeffs i| ≤ (ℓ * 2 ^ (m + 1) * (2 ^ b - 1) * B_ksk : ℕ) :=
    abs_dotProduct_le (fun j k => ciDecomp_abs_le b ℓ a j k) he_ksk i
  refine ⟨?_, ?_, ?_, ?_, ?_, norm_embedInt_ks_le _ (u ⬝ᵥ e_ksk) hks_bd⟩
  · rw [IsConjInvariant, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      isConjInvariant_mul (isConjInvariant_castPoly (hu_ci j)) (hksk_ci j).1
  · rw [IsConjInvariant, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      isConjInvariant_mul (isConjInvariant_castPoly (hu_ci j)) (hksk_ci j).2.1
  · rw [coeffs_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ =>
      mul_mid_eq_zero m (isConjInvariant_castPoly (hu_ci j)) (hksk_ci j).1 (hcm j) (hksk_ci j).2.2.1
  · rw [coeffs_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ =>
      mul_mid_eq_zero m (isConjInvariant_castPoly (hu_ci j)) (hksk_ci j).2.1 (hcm j)
        (hksk_ci j).2.2.2
  · simpa only [castPoly, dotProduct, map_sum, map_mul] using hsw

/-- Computable compact multiplication with relinearization (via `ciDecomp` and `keySwitchWith`,
matching `Cslib.Crypto.RLWE.relin`) followed by compact rescaling from `q` to `q'`. -/
@[expose] def ciMulRescale {m : ℕ} (q q' b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (ct₁ ct₂ : CICiphertext m q) : CICiphertext m q' :=
  let t := tensorMul (ciToRLWE ct₁) (ciToRLWE ct₂)
  let c2 := ciUnpack (2 ^ m) t.c2
  let u := (Vector.ofFn (ciDecomp b ℓ c2)).get
  let rel := materializeCiphertext (⟨-t.c1, t.c0⟩ - keySwitchWith rlk u ⟨t.c2, 0⟩)
  ciRescale q q' ⟨ciUnpack (2 ^ m) rel.mask, ciUnpack (2 ^ m) rel.body⟩

/-- `ciMulRescale` collapses identically to `⟨0, 0⟩` whenever `q ≤ 1` or `q' ≤ 1`. -/
theorem ciMulRescale_eq_zero_of_le_one {m q q' ℓ : ℕ} (h : q ≤ 1 ∨ q' ≤ 1) (b : ℕ)
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (ct₁ ct₂ : CICiphertext m q) :
    ciMulRescale q q' b ℓ rlk ct₁ ct₂ = ⟨0, 0⟩ := by
  have hms (x : ZMod q) : ZMod.modulusSwitch q' x = 0 := by
    simpa only [polyModSwitch_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply,
      Negacyclic.ofCoeffs_coeffs] using
      congrArg (fun p => p.coeffs ⟨0, Nat.zero_lt_one⟩)
        (polyModSwitch_eq_zero_of_le_one h (Negacyclic.ofCoeffs fun _ : Fin 1 => x))
  dsimp only [ciMulRescale, ciRescale]
  ext i
  · change (Vector.ofFn fun j => ZMod.modulusSwitch q' _)[i.val] = 0
    simp [hms]
  · change (Vector.ofFn fun j => ZMod.modulusSwitch q' _)[i.val] = 0
    simp [hms]

/-- Computable compact rotation by `r` real slots (`τ_{5 ^ r}`) using compact `ciDecomp` gadget
decomposition and `keySwitchWith`. -/
@[expose] def ciRotate {m q : ℕ} (b ℓ r : ℕ) (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (ct : CICiphertext m q) : CICiphertext m q :=
  let aut := (ciToRLWE ct).mapAut (Nat.powMod 5 r (2 * 2 ^ (m + 1))) (odd_powMod_five (m + 1) r)
  let a := ciUnpack (2 ^ m) aut.mask
  let u := (Vector.ofFn (ciDecomp b ℓ a)).get
  let sw := materializeCiphertext (keySwitchWith rk u aut)
  ⟨ciUnpack (2 ^ m) sw.mask, ciUnpack (2 ^ m) sw.body⟩

/-- `ciRotate` fixes the zero compact ciphertext `⟨0, 0⟩` for all parameters. -/
theorem ciRotate_zero {m q' ℓ : ℕ} (b r : ℕ)
    (rk : KeySwitchKey (2 ^ (m + 1)) q' ℓ) :
    ciRotate b ℓ r rk (⟨0, 0⟩ : CICiphertext m q') = ⟨0, 0⟩ := by
  have hcd : ∀ j, ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j = 0 := fun j => by
    rw [ciDecomp_apply]
    ext k
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.zero_div, Nat.zero_mod, Nat.cast_zero,
      Negacyclic.coeffs_zero]
    exact congrArg (fun p : Negacyclic ℤ (2 ^ m * 2) => p.coeffs ⟨k.val, by omega⟩)
      (ciPack_zero (R := ℤ) (2 ^ m))
  have haut : (ciToRLWE (⟨0, 0⟩ : CICiphertext m q')).mapAut
      (Nat.powMod 5 r (2 * 2 ^ (m + 1))) (odd_powMod_five (m + 1) r) = 0 := by
    rw [ciToRLWE_zero]
    ext i <;> exact congrArg (fun p : Negacyclic (ZMod q') (2 ^ (m + 1)) => p.coeffs i)
      (map_zero _)
  have hunp0 : ciUnpack (2 ^ m) (0 : Negacyclic (ZMod q') (2 ^ (m + 1))) = 0 := by
    funext i
    change ciUnpack (2 ^ m) (0 : Negacyclic (ZMod q') (2 ^ m * 2)) i = 0
    rw [ciUnpack_apply]
    rfl
  dsimp only [ciRotate]
  rw [haut, show (Vector.ofFn (ciDecomp b ℓ
      (ciUnpack (2 ^ m) (0 : Ciphertext (2 ^ (m + 1)) q').mask))).get =
      fun j => ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j from funext fun j => by
    change (Vector.ofFn (ciDecomp b ℓ _))[j.val] = _
    rw [Vector.getElem_ofFn]
    exact congrArg (fun x => ciDecomp b ℓ x j) hunp0,
    show keySwitchWith rk (fun j => ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j) 0 = 0 from by
      have hc : ∀ j, castPoly (q := q') (ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j) = 0 :=
        fun j => by
          rw [hcd j]
          exact map_zero _
      ext i <;> simp only [keySwitchWith, hc] <;> simp,
    materializeCiphertext_eq]
  ext i <;> exact congrArg (fun f : Fin (2 ^ m) → ZMod q' => f i) hunp0

/-- Zero-noise conversion from a standard ciphertext (under a conjugate-invariant secret `s`) to a
compact `CICiphertext m q` encrypting `2 * Re(z)` at scale `Δ` (or `Re(z)` at scale `2 * Δ`). -/
@[expose] def stdToCI {m q : ℕ} (ct : Ciphertext (2 ^ (m + 1)) q) : CICiphertext m q :=
  let sym := materializeCiphertext
    (ct + ct.mapAut (2 * 2 ^ (m + 1) - 1) (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)))
  ⟨ciUnpack (2 ^ m) sym.mask, ciUnpack (2 ^ m) sym.body⟩

/-- Halved variant of `stdToCI` multiplying both compact vectors by `(2 : ZMod q)⁻¹` (intended
for odd moduli `q`). -/
@[expose] def stdToCIHalf {m q : ℕ} (ct : Ciphertext (2 ^ (m + 1)) q) : CICiphertext m q :=
  let ci := stdToCI ct
  let inv2 : ZMod q := (2 : ZMod q)⁻¹
  ⟨(Vector.ofFn fun i => inv2 * ci.mask i).get,
   (Vector.ofFn fun i => inv2 * ci.body i).get⟩

private theorem ciToRLWE_unpack_eq {m q : ℕ} (ct : Ciphertext (2 ^ (m + 1)) q)
    (hm_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) ct.mask)
    (hb_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) ct.body)
    (hm_mid : ct.mask.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0)
    (hb_mid : ct.body.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0) :
    ciToRLWE ⟨ciUnpack (2 ^ m) ct.mask, ciUnpack (2 ^ m) ct.body⟩ = ct := by
  apply Ciphertext.ext
  · exact ciPack_ciUnpack_of_mid (Nat.two_pow_pos m).ne' hm_ci hm_mid
  · exact ciPack_ciUnpack_of_mid (Nat.two_pow_pos m).ne' hb_ci hb_mid

private theorem ciToRLWE_stdToCI {m q : ℕ} (ct : Ciphertext (2 ^ (m + 1)) q) :
    ciToRLWE (stdToCI ct) =
      ct + ct.mapAut (2 * 2 ^ (m + 1) - 1)
        (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)) := by
  let sym := ct + ct.mapAut (2 * 2 ^ (m + 1) - 1)
    (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero))
  simpa only [stdToCI, materializeCiphertext_eq, sym] using
    ciToRLWE_unpack_eq sym (isConjInvariant_add_conj m ct.mask)
      (isConjInvariant_add_conj m ct.body) (add_automorph_conj_mid m ct.mask)
      (add_automorph_conj_mid m ct.body)

theorem ciToRLWE_ciAdd {m q : ℕ} (ct₁ ct₂ : CICiphertext m q) :
    ciToRLWE (ciAdd ct₁ ct₂) = ciToRLWE ct₁ + ciToRLWE ct₂ := by
  have hm : (ciAdd ct₁ ct₂).mask = ct₁.mask + ct₂.mask := funext fun i => Vector.getElem_ofFn i.isLt
  have hb : (ciAdd ct₁ ct₂).body = ct₁.body + ct₂.body := funext fun i => Vector.getElem_ofFn i.isLt
  simp only [ciToRLWE, hm, hb, ciPack_add]
  rfl

theorem ciToRLWE_ciSub {m q : ℕ} (ct₁ ct₂ : CICiphertext m q) :
    ciToRLWE (ciSub ct₁ ct₂) = ciToRLWE ct₁ - ciToRLWE ct₂ := by
  have hm : (ciSub ct₁ ct₂).mask = ct₁.mask - ct₂.mask := funext fun i => Vector.getElem_ofFn i.isLt
  have hb : (ciSub ct₁ ct₂).body = ct₁.body - ct₂.body := funext fun i => Vector.getElem_ofFn i.isLt
  simp only [ciToRLWE, hm, hb, ciPack_sub]
  rfl

/-- Phase and canonical-embedding error bound for compact addition `ciAdd`. -/
theorem ciAdd_phase_and_error_le {m q : ℕ} (s : Fin (2 ^ m) → ℤ)
    (ct₁ ct₂ : CICiphertext m q) (m₁ m₂ e₁ e₂ : Negacyclic ℤ (2 ^ (m + 1))) {B₁ B₂ : ℝ}
    (hph₁ : (ciToRLWE ct₁).phase (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) =
      castPoly (m₁ + e₁))
    (hph₂ : (ciToRLWE ct₂).phase (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) =
      castPoly (m₂ + e₂))
    (hB₁ : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) e₁ j‖ ≤ B₁)
    (hB₂ : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) e₂ j‖ ≤ B₂) :
    (ciToRLWE (ciAdd ct₁ ct₂)).phase (castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)) =
      castPoly ((m₁ + m₂) + (e₁ + e₂)) ∧
      ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) (e₁ + e₂) j‖ ≤ B₁ + B₂ := by
  rw [ciToRLWE_ciAdd]
  exact add_phase_and_error_le (pow_ne_zero (m + 1) two_ne_zero) _ _ _ _ _ _ _ hph₁ hph₂ hB₁ hB₂

private theorem ciModSwitch_pack_near {m q q' : ℕ} (c : Fin (2 ^ m) → ZMod q) :
    let a := ciPack (2 ^ m) (fun i => (c i).valMinAbs)
    let a' := ciPack (2 ^ m) (fun i => round ((q' : ℚ) / q * (c i).valMinAbs))
    castPoly (q := q) a = ciPack (2 ^ m) c ∧
    castPoly (q := q') a' = ciPack (2 ^ m) (fun i => ZMod.modulusSwitch q' (c i)) ∧
    (∀ i : Fin (2 ^ (m + 1)), |(a'.coeffs i : ℚ) - (q' : ℚ) / q * a.coeffs i| ≤ 1 / 2) := by
  refine ⟨(mapPoly_ciPack _ _ _).trans (congrArg (ciPack (2 ^ m)) (funext fun i =>
      ZMod.coe_valMinAbs (c i))), mapPoly_ciPack _ _ _, fun i => ?_⟩
  · have h1i : i.val < 2 ^ m * 2 := by rw [← pow_succ]; exact i.isLt
    change |((ciPack (2 ^ m) fun j => round ((q' : ℚ) / q * (c j).valMinAbs)).coeffs ⟨i.val, h1i⟩ :
      ℚ) - (q' : ℚ) / q * ((ciPack (2 ^ m) fun j => (c j).valMinAbs).coeffs ⟨i.val, h1i⟩ : ℚ)| ≤
      1 / 2
    simp only [ciPack_coeffs]
    split_ifs with h1 h2
    · rw [abs_sub_comm]
      exact abs_sub_round _
    · simp
    · let k : Fin (2 ^ m) := ⟨2 ^ m * 2 - i.val, by omega⟩
      rw [Int.cast_neg, Int.cast_neg, mul_neg, show -((round ((q' : ℚ) / q * (c k).valMinAbs) : ℤ) :
        ℚ) - -((q' : ℚ) / q * ((c k).valMinAbs : ℚ)) = (q' : ℚ) / q * ((c k).valMinAbs : ℚ) -
        ((round ((q' : ℚ) / q * (c k).valMinAbs) : ℤ) : ℚ) by ring]
      exact abs_sub_round _

private theorem ciRescale_phase_near {m q q' : ℕ} [NeZero q]
    (a b a' b' sP v k : Negacyclic ℤ (2 ^ (m + 1)))
    (ha_bd : ∀ l, |(a'.coeffs l : ℚ) - (q' : ℚ) / q * a.coeffs l| ≤ 1 / 2)
    (hb_bd : ∀ l, |(b'.coeffs l : ℚ) - (q' : ℚ) / q * b.coeffs l| ≤ 1 / 2)
    (hk : b - a * sP = v + (q : ℤ) • k) (i : Fin (2 ^ (m + 1))) :
    let v' := b' - a' * sP - (q' : ℤ) • k
    |(v'.coeffs i : ℚ) - (q' : ℚ) / q * v.coeffs i| ≤
      (1 + ∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℚ)|) / 2 := by
  intro v'
  have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsc (x x' : Negacyclic ℤ (2 ^ (m + 1))) (l) :
      ((((2 * (q : ℤ)) • x' - (2 * (q' : ℤ)) • x).coeffs l) : ℚ) =
        (2 * (q : ℚ)) * ((x'.coeffs l : ℚ) - (q' : ℚ) / q * x.coeffs l) := by
    simp only [coeffs_sub, coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hqpos.ne']
  have h2q (x x' : Negacyclic ℤ (2 ^ (m + 1)))
      (hx : ∀ l, |(x'.coeffs l : ℚ) - (q' : ℚ) / q * x.coeffs l| ≤ 1 / 2) (l) :
      |(((2 * (q : ℤ)) • x' - (2 * (q' : ℤ)) • x).coeffs l)| ≤ q := by
    exact_mod_cast (by
      rw [hsc, abs_mul, abs_of_pos (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (hx l) (by positivity : 0 ≤ 2 * (q : ℚ))] :
        |((((2 * (q : ℤ)) • x' - (2 * (q' : ℤ)) • x).coeffs l) : ℚ)| ≤ q)
  let Δ2a := (2 * (q : ℤ)) • a' - (2 * (q' : ℤ)) • a
  have hkq : (2 * (q : ℤ)) • v' - (2 * (q' : ℤ)) • v =
      ((2 * (q : ℤ)) • b' - (2 * (q' : ℤ)) • b) - sP * Δ2a := by
    have hk' : (q : ℤ) • k = b - a * sP - v := by rw [hk, add_sub_cancel_left]
    calc (2 * (q : ℤ)) • v' - (2 * (q' : ℤ)) • v
        = (2 * (q : ℤ)) • (b' - a' * sP) - (2 * (q' : ℤ)) • ((q : ℤ) • k) -
            (2 * (q' : ℤ)) • v := by
              simp only [v', smul_sub, smul_smul]
              ring_nf
      _ = (2 * (q : ℤ)) • b' - (2 * (q' : ℤ)) • b - sP * Δ2a := by
            simp only [hk', Δ2a, smul_sub, mul_sub, mul_smul_comm]
            ring_nf
  have htot := (abs_sub _ _).trans (add_le_add
    (by exact_mod_cast h2q b b' hb_bd i :
      |((((2 * (q : ℤ)) • b' - (2 * (q' : ℤ)) • b).coeffs i) : ℚ)| ≤ q)
    (by exact_mod_cast abs_negacyclicMul_le_sum_abs_mul (β := q) (h2q a a' ha_bd) i :
      |((sP * Δ2a).coeffs i : ℚ)| ≤ (∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℚ)|) * q))
  rw [show (((2 * (q : ℤ)) • b' - (2 * (q' : ℤ)) • b).coeffs i : ℚ) -
      ((sP * Δ2a).coeffs i : ℚ) = (((2 * (q : ℤ)) • v' - (2 * (q' : ℤ)) • v).coeffs i : ℚ) by
    exact_mod_cast congrArg (fun p => p.coeffs i) hkq.symm,
    hsc, abs_mul, abs_of_pos (by positivity)] at htot
  nlinarith

/-- Phase and error bound for compact rescaling `ciRescale`: preserves exact `IsConjInvariant` on
the new phase `v'` (and hence on the real rescaling error `e_rs`), with the same `ℓ₁`-sharp bound
`(1 + ∑ l, |s_l|) / 2` coefficientwise and `d * (1 + ∑ l, |s_l|) / 2` in the canonical embedding.
-/
theorem ciRescale_phase_and_error_le {m q q' : ℕ} [NeZero q] (s : Fin (2 ^ m) → ℤ)
    (ct : CICiphertext m q) (v : Negacyclic ℤ (2 ^ (m + 1)))
    (hv_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) v)
    (hph : (ciToRLWE ct).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let sP := ciPack (2 ^ m) s
    ∃ (v' : Negacyclic ℤ (2 ^ (m + 1))) (e_rs : Negacyclic ℝ (2 ^ (m + 1))),
      IsConjInvariant hd v' ∧
      (ciToRLWE (ciRescale q q' ct)).phase (castPoly (q := q') sP) = castPoly (q := q') v' ∧
      mapPoly (Int.castRingHom ℝ) v' =
        ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v + e_rs ∧
      (∀ i, |e_rs.coeffs i| ≤ (1 + ∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℝ)|) / 2) ∧
      (∀ j, ‖canonicalEmbed (2 ^ (m + 1)) hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤
        ((2 ^ (m + 1) : ℕ) : ℝ) *
          ((1 + ∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℝ)|) / 2)) := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let sP : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) s
  obtain ⟨haq, haq', ha_bd⟩ := ciModSwitch_pack_near (q' := q') ct.mask
  obtain ⟨hbq, hbq', hb_bd⟩ := ciModSwitch_pack_near (q' := q') ct.body
  let a : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) (fun i => (ct.mask i).valMinAbs)
  let b : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) (fun i => (ct.body i).valMinAbs)
  let a' : Negacyclic ℤ (2 ^ (m + 1)) :=
    ciPack (2 ^ m) (fun i => round ((q' : ℚ) / q * (ct.mask i).valMinAbs))
  let b' : Negacyclic ℤ (2 ^ (m + 1)) :=
    ciPack (2 ^ m) (fun i => round ((q' : ℚ) / q * (ct.body i).valMinAbs))
  obtain ⟨k, hk⟩ := exists_quot_of_castPoly_eq q (b - a * sP) v <| by
    rw [map_sub, map_mul, show castPoly b = ciPack (2 ^ m) ct.body from hbq,
      show castPoly a = ciPack (2 ^ m) ct.mask from haq]
    simpa only [ciToRLWE, Ciphertext.phase] using hph
  let v' : Negacyclic ℤ (2 ^ (m + 1)) := b' - a' * sP - (q' : ℤ) • k
  have hci := isConjInvariant_ciPack (R := ℤ) (Nat.two_pow_pos m).ne'
  have hk_ci : IsConjInvariant hd k := (isConjInvariant_iff_coeffs hd k).mpr fun i hi => by
    have heq := (isConjInvariant_iff_coeffs hd (b - a * sP - v)).mp
      (isConjInvariant_sub (isConjInvariant_sub (hci (fun j => (ct.body j).valMinAbs))
        (isConjInvariant_mul (hci (fun j => (ct.mask j).valMinAbs)) (hci s))) hv_ci) i hi
    rw [hk, add_sub_cancel_left] at heq
    simp only [coeffs_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg] at heq
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne q)) heq
  have hv'_ci := isConjInvariant_sub (isConjInvariant_sub
    (hci (fun j => round ((q' : ℚ) / q * (ct.body j).valMinAbs)))
    (isConjInvariant_mul (hci (fun j => round ((q' : ℚ) / q * (ct.mask j).valMinAbs))) (hci s)))
    (isConjInvariant_smul (q' : ℤ) hk_ci)
  obtain ⟨e_rs, hrs, hco, hemb⟩ := exists_rescale_real_error_le hd q q' v' v
    (ciRescale_phase_near a b a' b' sP v k ha_bd hb_bd hk)
  have hB : (((1 + ∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℚ)|) / 2 : ℚ) : ℝ) =
      (1 + ∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℝ)|) / 2 := by push_cast; rfl
  refine ⟨v', e_rs, hv'_ci, ?_, hrs, fun i => (hco i).trans_eq hB,
    fun j => (hemb j).trans_eq (by rw [hB])⟩
  dsimp only [ciToRLWE, Ciphertext.phase]
  rw [show (ciRescale q q' ct).mask = _ from funext fun i => Vector.getElem_ofFn i.isLt,
    show (ciRescale q q' ct).body = _ from funext fun i => Vector.getElem_ofFn i.isLt,
    ← show castPoly (d := 2 ^ (m + 1)) (q := q') a' = _ from haq',
    ← show castPoly (d := 2 ^ (m + 1)) (q := q') b' = _ from hbq',
    show v' = b' - a' * sP - (q' : ℤ) • k from rfl, map_sub, map_sub, map_mul,
    castPoly_smul_self, sub_zero]
  rfl

private theorem ciToRLWE_unpack_relin {m q ℓ : ℕ}
    (ct₁ ct₂ : CICiphertext m q) (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (u : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hkm_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero)
      (∑ j, castPoly (q := q) (u j) * (rlk.entries j).mask))
    (hkb_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero)
      (∑ j, castPoly (q := q) (u j) * (rlk.entries j).body))
    (hkm_mid : (∑ j, castPoly (q := q) (u j) * (rlk.entries j).mask).coeffs
      ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0)
    (hkb_mid : (∑ j, castPoly (q := q) (u j) * (rlk.entries j).body).coeffs
      ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0) :
    let t := tensorMul (ciToRLWE ct₁) (ciToRLWE ct₂)
    let rel : Ciphertext (2 ^ (m + 1)) q :=
      materializeCiphertext (⟨-t.c1, t.c0⟩ - keySwitchWith rlk u ⟨t.c2, 0⟩)
    ciToRLWE ⟨ciUnpack (2 ^ m) rel.mask, ciUnpack (2 ^ m) rel.body⟩ = rel := by
  intro t rel
  have hm1 := isConjInvariant_ciPack (R := ZMod q) (Nat.two_pow_pos m).ne' ct₁.mask
  have hb1 := isConjInvariant_ciPack (R := ZMod q) (Nat.two_pow_pos m).ne' ct₁.body
  have hm2 := isConjInvariant_ciPack (R := ZMod q) (Nat.two_pow_pos m).ne' ct₂.mask
  have hb2 := isConjInvariant_ciPack (R := ZMod q) (Nat.two_pow_pos m).ne' ct₂.body
  exact ciToRLWE_unpack_eq rel
    (by
      simp only [rel, materializeCiphertext_eq, Ciphertext.mask_sub, keySwitchWith, t, tensorMul,
        ciToRLWE]
      exact isConjInvariant_sub (isConjInvariant_neg (isConjInvariant_neg (isConjInvariant_add
        (isConjInvariant_mul hm1 hb2) (isConjInvariant_mul hm2 hb1)))) (isConjInvariant_neg hkm_ci))
    (by
      simp only [rel, materializeCiphertext_eq, Ciphertext.body_sub, keySwitchWith, t, tensorMul,
        ciToRLWE]
      exact isConjInvariant_sub (isConjInvariant_mul hb1 hb2)
        (isConjInvariant_sub (isConjInvariant_zero (pow_ne_zero (m + 1) two_ne_zero)) hkb_ci))
    (by
      simp only [rel, materializeCiphertext_eq, Ciphertext.mask_sub, keySwitchWith, t, tensorMul,
        ciToRLWE, coeffs_sub, Pi.sub_apply, coeffs_neg, Pi.neg_apply, coeffs_add, Pi.add_apply]
      have hmid := ciPack_coeffs_mid (R := ZMod q) (Nat.two_pow_pos m).ne'
      rw [mul_mid_eq_zero m hm1 hb2 (hmid _) (hmid _),
        mul_mid_eq_zero m hm2 hb1 (hmid _) (hmid _), hkm_mid]
      simp)
    (by
      simp only [rel, materializeCiphertext_eq, Ciphertext.body_sub, keySwitchWith, t, tensorMul,
        ciToRLWE, coeffs_sub, Pi.sub_apply, coeffs_zero, Pi.zero_apply]
      have hmid := ciPack_coeffs_mid (R := ZMod q) (Nat.two_pow_pos m).ne'
      rw [mul_mid_eq_zero m hb1 hb2 (hmid _) (hmid _), hkb_mid]
      simp)

private theorem ciKSK_full {m q ℓ b : ℕ} {s : Fin (2 ^ m) → ℤ}
    {sNew : Negacyclic (ZMod q) (2 ^ (m + 1))}
    {ksk : KeySwitchKey (2 ^ (m + 1)) q ℓ} {e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1))}
    (hksk : IsKSK b (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) sNew ksk e_ksk)
    (hksk_ci : ∀ j : Fin ℓ,
      IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ksk.entries j).mask ∧
      (ksk.entries j).mask.coeffs
        ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0)
    (he_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_ksk j))
    (hnew_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) sNew)
    (hnew_mid : sNew.coeffs ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0)
    (j : Fin ℓ) :
    IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ksk.entries j).mask ∧
    IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (ksk.entries j).body ∧
    (ksk.entries j).mask.coeffs
      ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0 ∧
    (ksk.entries j).body.coeffs
      ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0 := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let sP : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  have hsc : IsConjInvariant hd sP :=
    isConjInvariant_castPoly (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)
  have hsm : sP.coeffs ⟨2 ^ m, by rw [pow_succ]; omega⟩ = 0 := by
    change (Int.castRingHom (ZMod q)) ((ciPack (2 ^ m) s).coeffs ⟨2 ^ m, by omega⟩) = 0
    rw [ciPack_coeffs_mid (Nat.two_pow_pos m).ne' s, map_zero]
  have hbe : (ksk.entries j).body =
      (2 ^ (j.val * b) : ZMod q) • sNew + castPoly (e_ksk j) + (ksk.entries j).mask * sP :=
    eq_add_of_sub_eq (hksk j)
  have hem : (e_ksk j).coeffs ⟨2 ^ m, by rw [pow_succ]; omega⟩ = 0 := by
    have hc := (isConjInvariant_iff_coeffs hd _).mp (he_ci j)
      ⟨2 ^ m, by rw [pow_succ]; omega⟩ (Nat.two_pow_pos m).ne'
    have hfin : (⟨2 ^ (m + 1) - 2 ^ m, by rw [pow_succ]; omega⟩ : Fin (2 ^ (m + 1))) =
        ⟨2 ^ m, by rw [pow_succ]; omega⟩ := Fin.ext (by dsimp only; rw [pow_succ]; omega)
    rw [hfin] at hc
    omega
  refine ⟨(hksk_ci j).1, hbe ▸ isConjInvariant_add (isConjInvariant_add
      (isConjInvariant_smul _ hnew_ci) (isConjInvariant_castPoly (he_ci j)))
      (isConjInvariant_mul (hksk_ci j).1 hsc), (hksk_ci j).2, ?_⟩
  rw [hbe, coeffs_add, coeffs_add, coeffs_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_mid_eq_zero m (hksk_ci j).1 hsc (hksk_ci j).2 hsm, hnew_mid,
    show (castPoly (q := q) (e_ksk j)).coeffs ⟨2 ^ m, by rw [pow_succ]; omega⟩ = 0 by
      simp [castPoly, hem]]
  simp

/-- Phase and canonical-embedding error bound for compact multiplication, relinearization, and
rescaling (`ciMulRescale`), requiring conjugate-invariant relinearization key masks and error
polynomials (key body invariance and vanishing middle coefficient follow from `hrlk`). -/
theorem ciMulRescale_phase_and_error_le {m q q' : ℕ} [NeZero q] (b ℓ B_ksk B_s : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) {Δ₁ Δ' M₁ M₂ E₁ E₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁)
    (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (s : Fin (2 ^ m) → ℤ) (hs : ∀ i : Fin (2 ^ m), |s i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ)
    (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hrlk : IsKSK b (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))
      ((castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) ^ 2) rlk e_rlk)
    (hrlk_ci : ∀ j : Fin ℓ,
      IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rlk.entries j).mask ∧
      (rlk.entries j).mask.coeffs ⟨2 ^ m, by rw [pow_succ]; have := Nat.two_pow_pos m; omega⟩ = 0)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (he_rlk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rlk j))
    (ct₁ ct₂ : CICiphertext m q) (v₁ v₂ : Negacyclic ℤ (2 ^ (m + 1)))
    (z₁ z₂ : Fin (2 ^ (m + 1) / 2) → ℂ)
    (hph₁ : (ciToRLWE ct₁).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v₁)
    (hph₂ : (ciToRLWE ct₂).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v₂)
    (hv₁_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) v₁)
    (hv₂_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) v₂ j - (Δ₁ : ℂ) * z₂ j‖ ≤ E₂) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let dR : ℝ := (2 ^ (m + 1) : ℕ)
    ∃ v' : Negacyclic ℤ (2 ^ (m + 1)),
      IsConjInvariant hd v' ∧
      (ciToRLWE (ciMulRescale q q' b ℓ rlk ct₁ ct₂)).phase
        (castPoly (d := 2 ^ (m + 1)) (q := q') (ciPack (2 ^ m) s)) = castPoly (q := q') v' ∧
      ∀ j, ‖embedInt hd v' j - (Δ' : ℂ) * (z₁ j * z₂ j)‖ ≤
        ((q' : ℝ) / (q : ℝ)) *
          (Δ₁ * M₁ * E₂ + Δ₁ * M₂ * E₁ + E₁ * E₂ +
            dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
          (dR / 2) * (1 + dR * (B_s : ℝ)) := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let sP : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) s
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly sP
  have hci := isConjInvariant_ciPack (R := ZMod q) (Nat.two_pow_pos m).ne'
  have hmid := ciPack_coeffs_mid (R := ZMod q) (Nat.two_pow_pos m).ne'
  have hsc := isConjInvariant_castPoly (q := q) (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)
  have hsm : sQ.coeffs ⟨2 ^ m, by rw [pow_succ]; omega⟩ = 0 := (congrArg (Int.castRingHom (ZMod q))
    (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' s)).trans (Int.castRingHom (ZMod q)).map_zero
  let t := tensorMul (ciToRLWE ct₁) (ciToRLWE ct₂)
  let u := ciDecomp b ℓ (ciUnpack (2 ^ m) t.c2)
  let rel : Ciphertext (2 ^ (m + 1)) q :=
    materializeCiphertext (⟨-t.c1, t.c0⟩ - keySwitchWith rlk u ⟨t.c2, 0⟩)
  let relCI : CICiphertext m q := ⟨ciUnpack (2 ^ m) rel.mask, ciUnpack (2 ^ m) rel.body⟩
  have ⟨hkm_ci, hkb_ci, hkm_mid, hkb_mid, hsw_ph, hks_emb⟩ := ciKeySwitch_spec b B_ksk hq rlk
    e_rlk sQ (sQ ^ 2) hrlk (ciKSK_full hrlk hrlk_ci he_rlk_ci (sq sQ ▸ isConjInvariant_mul hsc hsc)
      (sq sQ ▸ mul_mid_eq_zero m hsc hsc hsm hsm)) he_rlk ⟨t.c2, 0⟩
    (isConjInvariant_mul (hci _) (hci _)) (mul_mid_eq_zero m (hci _) (hci _) (hmid _) (hmid _))
  have hrel_ph : (ciToRLWE relCI).phase sQ = castPoly (q := q) (v₁ * v₂ + u ⬝ᵥ e_rlk) := by
    have htp := phase_tensorMul sQ (ciToRLWE ct₁) (ciToRLWE ct₂)
    rw [hph₁, hph₂, ← map_mul] at htp
    rw [show ciToRLWE relCI = materializeCiphertext (⟨-t.c1, t.c0⟩ - keySwitchWith rlk u ⟨t.c2, 0⟩)
      from ciToRLWE_unpack_relin ct₁ ct₂ rlk u hkm_ci hkb_ci hkm_mid hkb_mid,
      materializeCiphertext_eq, Ciphertext.phase_sub, hsw_ph]
    simp only [Ciphertext.phase, QuadCiphertext.phase, map_add] at htp ⊢
    linear_combination htp
  obtain ⟨v', e_rs, hv'_ci, hrs_ph, hrs_eq, _, hrs_emb⟩ := ciRescale_phase_and_error_le
    (q' := q') s relCI (v₁ * v₂ + u ⬝ᵥ e_rlk)
    (isConjInvariant_add (isConjInvariant_mul hv₁_ci hv₂_ci) <| by
      rw [IsConjInvariant, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun j _ => isConjInvariant_mul
        (Eq.mpr (congrArg (IsConjInvariant hd) (ciDecomp_apply b ℓ _ j))
          (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' _)) (he_rlk_ci j)) hrel_ph
  rw [show ciMulRescale q q' b ℓ rlk ct₁ ct₂ = ciRescale q q' relCI by
    dsimp only [ciMulRescale, relCI, rel]
    rw [show (Vector.ofFn (ciDecomp b ℓ (ciUnpack (2 ^ m) (tensorMul (ciToRLWE ct₁)
      (ciToRLWE ct₂)).c2))).get = u from funext fun j => Vector.getElem_ofFn j.isLt]
    rfl]
  refine ⟨v', hv'_ci, hrs_ph, fun j => ?_⟩
  have hsum_s : ∑ l : Fin (2 ^ (m + 1)), |(sP.coeffs l : ℝ)| ≤ (2 ^ (m + 1) : ℕ) * (B_s : ℝ) :=
    (Finset.sum_le_sum (g := fun _ => (B_s : ℝ)) fun l _ => by exact_mod_cast
      (abs_ciPack_coeffs_le s B_s hs ⟨l.val, by rw [← pow_succ]; exact l.isLt⟩)).trans_eq (by simp)
  rw [show embedInt hd v' j - (Δ' : ℂ) * (z₁ j * z₂ j) = (((q' : ℝ) / q : ℝ) : ℂ) *
      (embedInt hd v₁ j * embedInt hd v₂ j + embedInt hd (u ⬝ᵥ e_rlk) j -
        ((Δ₁ : ℂ) * z₁ j) * ((Δ₁ : ℂ) * z₂ j)) +
      canonicalEmbed (2 ^ (m + 1)) hd (mapPoly Complex.ofRealHom e_rs) j by
    simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, hrs_eq, map_add,
      mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_mul, Pi.mul_apply,
      (by exact_mod_cast hstep : (Δ' : ℂ) = (((q' : ℝ) / q : ℝ) : ℂ) * (Δ₁ : ℂ) ^ 2)]
    ring]
  have hqnn : 0 ≤ (q' : ℝ) / q := by positivity
  refine (norm_add_le _ _).trans (add_le_add (by
    simpa [abs_of_nonneg hqnn] using mul_le_mul_of_nonneg_left (norm_mul_approx_add_le
      (by simpa [abs_of_nonneg hΔ₁] using mul_le_mul_of_nonneg_left (hM₁ j) hΔ₁)
      (by simpa [abs_of_nonneg hΔ₁] using mul_le_mul_of_nonneg_left (hM₂ j) hΔ₁)
      (hE₁ j) (hE₂ j) (hks_emb j)) hqnn)
    ((hrs_emb j).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (m + 1))])))

/-- Phase and canonical-embedding error bound for compact slot rotation `ciRotate`: rotates the
`2 ^ m` real slots by `+r mod 2 ^ m`, preserves exact ciphertext `IsConjInvariant`, and incurs
purely additive key-switching noise `d * ℓ * d * (2 ^ b - 1) * B_ksk` (key body invariance and
vanishing middle coefficient follow from `hrk`). -/
theorem ciRotate_phase_and_error_le {m q : ℕ} [NeZero q] (b ℓ r B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Fin (2 ^ m) → ℤ)
    (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (e_rk : Fin ℓ → Negacyclic ℤ (2 ^ (m + 1)))
    (hrk : IsKSK b (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))
      (galoisAutomorph (5 ^ r) (Odd.pow odd_five)
        (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s))) rk e_rk)
    (hrk_ci : ∀ j : Fin ℓ,
      IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (rk.entries j).mask ∧
      (rk.entries j).mask.coeffs ⟨2 ^ m, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩ = 0)
    (he_rk : ∀ j i, |(e_rk j).coeffs i| ≤ B_ksk)
    (he_rk_ci : ∀ j, IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) (e_rk j))
    (ct : CICiphertext m q) (msg err : Negacyclic ℤ (2 ^ (m + 1))) {B : ℝ}
    (hph : (ciToRLWE ct).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) (msg + err))
    (hB : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) err j‖ ≤ B) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let dR : ℝ := (2 ^ (m + 1) : ℕ)
    ∃ e_rot : Negacyclic ℤ (2 ^ (m + 1)),
      (ciToRLWE (ciRotate b ℓ r rk ct)).phase
        (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
        castPoly (q := q) (galoisAutomorph (5 ^ r) (Odd.pow odd_five) msg + e_rot) ∧
      (∀ j : Fin (2 ^ (m + 1) / 2),
        embedInt hd (galoisAutomorph (5 ^ r) (Odd.pow odd_five) msg) j =
          embedInt hd msg
            ⟨(j.val + r) % (2 ^ (m + 1) / 2), Nat.mod_lt _ (halfDim_pos (Nat.succ_pos m))⟩) ∧
      (∀ j, ‖embedInt hd e_rot j‖ ≤
        B + dR * (ℓ : ℝ) * dR * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let sP : Negacyclic ℤ (2 ^ (m + 1)) := ciPack (2 ^ m) s
  let aut := (ciToRLWE ct).mapAut (5 ^ r) (Odd.pow odd_five)
  let a := ciUnpack (2 ^ m) aut.mask
  let u := ciDecomp b ℓ a
  let sw := keySwitchWith rk u aut
  have haut_b : IsConjInvariant hd aut.body :=
    isConjInvariant_galoisAutomorph _ _ (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' ct.body)
  have haut_bm : aut.body.coeffs
      ⟨2 ^ m, Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self m)⟩ = 0 :=
    automorph_mid_eq_zero m _ _ (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' ct.body)
  have ⟨hkm_ci, hkb_ci, hkm_mid, hkb_mid, hks_ph, hks_emb⟩ :=
    ciKeySwitch_spec b B_ksk hq rk e_rk (castPoly (q := q) sP)
      (galoisAutomorph (5 ^ r) (Odd.pow odd_five) (castPoly (q := q) sP)) hrk
      (ciKSK_full hrk hrk_ci he_rk_ci
        (isConjInvariant_galoisAutomorph _ _
          (isConjInvariant_castPoly (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)))
        (automorph_mid_eq_zero m _ _
          ((congrArg (Int.castRingHom (ZMod q)) (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' s)).trans
            (Int.castRingHom (ZMod q)).map_zero)))
      he_rk aut
      (isConjInvariant_galoisAutomorph _ _ (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' ct.mask))
      (automorph_mid_eq_zero m _ _ (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' ct.mask))
  have haut_eq : (ciToRLWE ct).mapAut (Nat.powMod 5 r (2 * 2 ^ (m + 1)))
      (odd_powMod_five (m + 1) r) = aut := by
    apply Ciphertext.ext <;> exact galoisAutomorph_powMod_five r _
  have hsw_eq : ciToRLWE (ciRotate b ℓ r rk ct) = sw := by
    rw [ciRotate]
    dsimp only
    rw [haut_eq, show (Vector.ofFn (ciDecomp b ℓ a)).get = u from
      funext fun j => Vector.getElem_ofFn j.isLt]
    simpa only [materializeCiphertext_eq, sw] using
      ciToRLWE_unpack_eq sw (isConjInvariant_neg hkm_ci) (isConjInvariant_sub haut_b hkb_ci)
        (by simp only [sw, keySwitchWith, coeffs_neg, Pi.neg_apply, u, a, hkm_mid, neg_zero])
        (by simp only [sw, keySwitchWith, coeffs_sub, Pi.sub_apply, haut_bm, u, a, hkb_mid,
          sub_zero])
  rw [Ciphertext.phase_mapAut, hph, ← mapPoly_galoisAutomorph, map_add] at hks_ph
  refine ⟨galoisAutomorph (5 ^ r) (Odd.pow odd_five) err - u ⬝ᵥ e_rk, ?_, fun j => ?_, fun j => ?_⟩
  · rw [hsw_eq]
    change sw.phase (castPoly (q := q) sP) = _
    rw [hks_ph]
    simp only [castPoly, map_add, map_sub, add_sub_assoc]
    rfl
  · simp only [embedInt_apply, mapPoly_galoisAutomorph,
      canonicalEmbed_automorph_five_pow (Nat.succ_pos m)]
  · rw [map_sub, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add
      (by simpa only [embedInt_apply, mapPoly_galoisAutomorph,
        canonicalEmbed_automorph_five_pow (Nat.succ_pos m)] using hB _)
      (hks_emb j))

/-- Zero-noise phase and error bound for `stdToCI`: given any standard CKKS ciphertext encrypted
under a conjugate-invariant secret `s` with phase `msg + err`, `stdToCI ct` packs
`ct + ct.mapAut (2 * d - 1)` losslessly into a `CICiphertext m q` whose slot `j` encrypts
`2 * (embedInt msg j).re` (i.e. `Re(z_j)` at scale `2 * Δ`) with error at most `2 * B`. -/
theorem stdToCI_phase_and_error_le {m q : ℕ} (s : Fin (2 ^ m) → ℤ)
    (ct : Ciphertext (2 ^ (m + 1)) q) (msg err : Negacyclic ℤ (2 ^ (m + 1))) {B : ℝ}
    (hph : ct.phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) (msg + err))
    (hB : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) err j‖ ≤ B) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let g := 2 * 2 ^ (m + 1) - 1
    let hg := odd_two_mul_sub_one hd
    IsConjInvariant hd (msg + galoisAutomorph g hg msg) ∧
    (ciToRLWE (stdToCI ct)).phase
      (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) ((msg + galoisAutomorph g hg msg) + (err + galoisAutomorph g hg err)) ∧
    (∀ j, embedInt hd (msg + galoisAutomorph g hg msg) j =
      (2 * (embedInt hd msg j).re : ℂ)) ∧
    (∀ j, ‖embedInt hd (err + galoisAutomorph g hg err) j‖ ≤ 2 * B) := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let g := 2 * 2 ^ (m + 1) - 1
  let hg := odd_two_mul_sub_one hd
  refine ⟨isConjInvariant_add_conj m msg, ?_, fun j => ?_, fun j => ?_⟩
  · rw [ciToRLWE_stdToCI ct, Ciphertext.phase_add]
    have hfix : galoisAutomorph g hg
        (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
        castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s) :=
      isConjInvariant_castPoly (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)
    have hma := Ciphertext.phase_mapAut g hg
      (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) ct
    rw [hfix] at hma
    rw [hma, hph, ← mapPoly_galoisAutomorph]
    change castPoly (msg + err) + castPoly (galoisAutomorph g hg (msg + err)) = _
    rw [← map_add, map_add (galoisAutomorph g hg), add_add_add_comm]
  · simp only [map_add, Pi.add_apply, embedInt_automorph_neg_one hd msg j]
    apply Complex.ext
    · rw [Complex.add_re, Complex.star_def, Complex.conj_re]
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring
    · rw [Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  · simp only [map_add, Pi.add_apply, embedInt_automorph_neg_one hd err j]
    linarith [norm_add_le (embedInt hd err j) (star (embedInt hd err j)),
      norm_star (embedInt hd err j), hB j]

/-- Exact modular phase of `stdToCIHalf` (intended for odd moduli `q`, where
`(2 : ZMod q)⁻¹ * 2 = 1`). -/
theorem stdToCIHalf_phase {m q : ℕ} (s : Fin (2 ^ m) → ℤ)
    (ct : Ciphertext (2 ^ (m + 1)) q) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    let g := 2 * 2 ^ (m + 1) - 1
    let hg := odd_two_mul_sub_one hd
    (ciToRLWE (stdToCIHalf ct)).phase
      (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      (2 : ZMod q)⁻¹ • (ct.phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) +
        galoisAutomorph g hg (ct.phase
          (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)))) := by
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) :=
    castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  have hm : (stdToCIHalf ct).mask = (2 : ZMod q)⁻¹ • (stdToCI ct).mask :=
    funext fun i => Vector.getElem_ofFn i.isLt
  have hb : (stdToCIHalf ct).body = (2 : ZMod q)⁻¹ • (stdToCI ct).body :=
    funext fun i => Vector.getElem_ofFn i.isLt
  have hci : ciToRLWE (stdToCIHalf ct) =
      ⟨(2 : ZMod q)⁻¹ • (ciToRLWE (stdToCI ct)).mask,
       (2 : ZMod q)⁻¹ • (ciToRLWE (stdToCI ct)).body⟩ := by
    apply Ciphertext.ext
    · dsimp only [ciToRLWE]
      rw [hm]
      exact ciPack_smul (2 ^ m) (2 : ZMod q)⁻¹ (stdToCI ct).mask
    · dsimp only [ciToRLWE]
      rw [hb]
      exact ciPack_smul (2 ^ m) (2 : ZMod q)⁻¹ (stdToCI ct).body
  change (ciToRLWE (stdToCIHalf ct)).phase sQ = _
  rw [hci, Ciphertext.phase, smul_mul_assoc, ← smul_sub, ← Ciphertext.phase,
    ciToRLWE_stdToCI ct, Ciphertext.phase_add]
  have hfix : galoisAutomorph (2 * 2 ^ (m + 1) - 1)
      (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)) sQ = sQ :=
    isConjInvariant_castPoly (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)
  have hma := Ciphertext.phase_mapAut (2 * 2 ^ (m + 1) - 1)
    (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)) sQ ct
  rw [hfix] at hma
  rw [hma]

/-- When `v + τ_{2d - 1} v = 2 • w` (even symmetrized phase), `stdToCIHalf` over odd `q` recovers
a conjugate-invariant `w` with `embedInt w j = (embedInt v j).re`, encrypting `Re(z)` at scale `Δ`
with complex embedding error `≤ B`. -/
theorem stdToCIHalf_phase_and_error_le {m q : ℕ} (hq : Odd q) (s : Fin (2 ^ m) → ℤ)
    (ct : Ciphertext (2 ^ (m + 1)) q) (v w : Negacyclic ℤ (2 ^ (m + 1))) {Δ B : ℝ}
    (z : Fin (2 ^ (m + 1) / 2) → ℂ)
    (hph : ct.phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v)
    (h2w : v + galoisAutomorph (2 * 2 ^ (m + 1) - 1)
      (odd_two_mul_sub_one (pow_ne_zero (m + 1) two_ne_zero)) v = (2 : ℤ) • w)
    (hE : ∀ j, ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) v j - (Δ : ℂ) * z j‖ ≤ B) :
    let hd := pow_ne_zero (m + 1) two_ne_zero
    IsConjInvariant hd w ∧
    (ciToRLWE (stdToCIHalf ct)).phase
      (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) w ∧
    ∀ j, ‖embedInt hd w j - (Δ : ℂ) * ((z j).re : ℂ)‖ ≤ B := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  have hw_ci : IsConjInvariant hd w := (isConjInvariant_iff_coeffs hd w).mpr fun i hi => by
    have heq := (isConjInvariant_iff_coeffs hd _).mp (isConjInvariant_add_conj m v) i hi
    rw [h2w] at heq
    simp only [coeffs_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg] at heq
    exact mul_left_cancel₀ two_ne_zero heq
  have hunit : (2 : ZMod q)⁻¹ * 2 = 1 := by
    obtain ⟨k, rfl⟩ := hq
    exact ZMod.inv_mul_of_unit 2
      ((ZMod.isUnit_iff_coprime 2 (2 * k + 1)).mpr (Nat.coprime_two_left.mpr ⟨k, rfl⟩))
  refine ⟨hw_ci, ?_, fun j => ?_⟩
  · rw [stdToCIHalf_phase s ct, hph]
    dsimp only [castPoly]
    rw [← mapPoly_galoisAutomorph, ← map_add, h2w,
      mapPoly_smul, smul_smul, show (Int.castRingHom (ZMod q)) 2 = (2 : ZMod q) by simp,
      hunit, one_smul]
  · rw [two_zsmul] at h2w
    have hsum := congrArg (fun p => embedInt hd p j) h2w
    simp only [map_add, Pi.add_apply, embedInt_automorph_neg_one hd v j] at hsum
    have hre : (embedInt hd w j).re = (embedInt hd v j).re := by
      have hr := congrArg Complex.re hsum
      rw [Complex.add_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hr
      linarith
    have him := (isConjInvariant_iff_embedInt_im_eq_zero w).mp hw_ci j
    have hsub : embedInt hd w j - (Δ : ℂ) * ((z j).re : ℂ) =
        (((embedInt hd v j).re - Δ * (z j).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.sub_re, hre]
        simp
      · rw [Complex.sub_im, him]
        simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs,
      show (embedInt hd v j).re - Δ * (z j).re = (embedInt hd v j - (Δ : ℂ) * z j).re by simp]
    exact (Complex.abs_re_le_norm _).trans (hE j)

/-- Approximate real decryption error bound for `ciDecrypt`, using
`centerLiftPoly_castPoly_eq_of_real` and `norm_decode_sub_le`. -/
theorem ciDecrypt_error_le {m q : ℕ} {Δ B : ℝ} (hΔ : 0 < Δ) (s : Fin (2 ^ m) → ℤ)
    (ct : CICiphertext m q) (v : Negacyclic ℤ (2 ^ (m + 1))) (target : Fin (2 ^ m) → ℝ)
    (hph : (ciToRLWE ct).phase (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) v)
    (hnowrap : ∀ i, |(v.coeffs i : ℝ)| < (q : ℝ) / 2)
    (j : Fin (2 ^ m))
    (herr : ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) v
        ⟨j.val, by rw [pow_succ', Nat.mul_div_right _ (by decide)]; exact j.isLt⟩ -
      (Δ : ℂ) * (target j : ℂ)‖ ≤ B) :
    |ciDecrypt m Δ s ct j - target j| ≤ B / Δ := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let j' : Fin (2 ^ (m + 1) / 2) :=
    ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (two_pow_succ_div_two m).symm⟩
  let sQ : Negacyclic (ZMod q) (2 ^ (m + 1)) :=
    castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  have hph' : (ciToRLWE ct).phase sQ = castPoly (q := q) v := hph
  have hdec : ‖decrypt hd Δ sQ (ciToRLWE ct) j' - (target j : ℂ)‖ ≤ B / Δ := by
    rw [decrypt_apply, hph', centerLiftPoly_castPoly_eq_of_real hnowrap]
    exact norm_decode_sub_le hd hΔ v (fun _ => (target j : ℂ)) j' herr
  have hre : (decrypt hd Δ sQ (ciToRLWE ct) j' - (target j : ℂ)).re =
      ciDecrypt m Δ s ct j - target j := by
    simp [ciDecrypt, sQ, j']
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans hdec

/-! ### 4. Closed Concrete Witnesses -/

/-- Exact modular phase of `ciEncrypt` over arbitrary moduli `q` (including even `q`) whenever
`msg` and `e` are conjugate-invariant integer polynomials. -/
theorem phase_ciEncrypt {m q : ℕ} (s : Fin (2 ^ m) → ℤ) (a : Fin (2 ^ m) → ZMod q)
    (msg e : Negacyclic ℤ (2 ^ (m + 1)))
    (hm_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) msg)
    (he_ci : IsConjInvariant (pow_ne_zero (m + 1) two_ne_zero) e) :
    (ciToRLWE (ciEncrypt s a msg e)).phase
      (castPoly (d := 2 ^ (m + 1)) (q := q) (ciPack (2 ^ m) s)) =
      castPoly (q := q) (msg + e) := by
  let hd := pow_ne_zero (m + 1) two_ne_zero
  let aP : Negacyclic (ZMod q) (2 ^ (m + 1)) := ciPack (2 ^ m) a
  let sP : Negacyclic (ZMod q) (2 ^ (m + 1)) := castPoly (d := 2 ^ (m + 1)) (ciPack (2 ^ m) s)
  let b : Negacyclic (ZMod q) (2 ^ (m + 1)) := aP * sP + castPoly (q := q) (msg + e)
  have ha_ci : IsConjInvariant hd aP := isConjInvariant_ciPack (Nat.two_pow_pos m).ne' a
  have hs_ci : IsConjInvariant hd sP :=
    isConjInvariant_castPoly (isConjInvariant_ciPack (Nat.two_pow_pos m).ne' s)
  have hmid_int (p : Negacyclic ℤ (2 ^ (m + 1))) (hp : IsConjInvariant hd p) :
      p.coeffs ⟨2 ^ m, by
        rw [pow_succ']
        have := Nat.two_pow_pos m
        omega⟩ = 0 := by
    have hpk : (ciPack (2 ^ m) (ciUnpack (2 ^ m) p) : Negacyclic ℤ (2 ^ (m + 1))) = p :=
      ciPack_ciUnpack (R := ℤ) (n := 2 ^ m) (Nat.two_pow_pos m).ne' (fun _ hx => by omega) hp
    rw [← hpk]
    exact ciPack_coeffs_mid (Nat.two_pow_pos m).ne' _
  have hs_mid : sP.coeffs ⟨2 ^ m, by
      rw [pow_succ']
      have := Nat.two_pow_pos m
      omega⟩ = 0 := by
    change (Int.castRingHom (ZMod q))
      ((ciPack (2 ^ m) s).coeffs ⟨2 ^ m, by
        have := Nat.two_pow_pos m
        omega⟩) = 0
    rw [ciPack_coeffs_mid (Nat.two_pow_pos m).ne' s, map_zero]
  have hb_ci : IsConjInvariant hd b :=
    isConjInvariant_add (isConjInvariant_mul ha_ci hs_ci)
      (isConjInvariant_castPoly (isConjInvariant_add hm_ci he_ci))
  have hb_mid : b.coeffs ⟨2 ^ m, by
      rw [pow_succ']
      have := Nat.two_pow_pos m
      omega⟩ = 0 := by
    simp only [b, coeffs_add, Pi.add_apply]
    rw [mul_mid_eq_zero m ha_ci hs_ci (ciPack_coeffs_mid (Nat.two_pow_pos m).ne' a) hs_mid,
      zero_add, castPoly, coeffs_mapPoly, hmid_int (msg + e) (isConjInvariant_add hm_ci he_ci),
      map_zero]
  have hpack : (ciPack (2 ^ m) (ciUnpack (2 ^ m) b) : Negacyclic (ZMod q) (2 ^ (m + 1))) = b :=
    ciPack_ciUnpack_of_mid (Nat.two_pow_pos m).ne' hb_ci hb_mid
  dsimp only [ciEncrypt, ciToRLWE, Ciphertext.phase]
  rw [hpack, add_sub_cancel_left]

/-- Embedding error bound for `ciEncode m Δ x + e` from an embedding norm bound `B` on `e`. -/
theorem norm_embedInt_ciEncode_add_le {m : ℕ} (Δ : ℝ) (x : Fin (2 ^ m) → ℝ)
    (e : Negacyclic ℤ (2 ^ (m + 1))) {B : ℝ}
    (he : ∀ j : Fin (2 ^ (m + 1) / 2), ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) e j‖ ≤ B)
    (j : Fin (2 ^ (m + 1) / 2)) :
    ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x + e) j -
      (Δ : ℂ) * (x ⟨j.val, Nat.lt_of_lt_of_eq j.isLt
        (by rw [pow_succ', Nat.mul_div_right _ (by decide)])⟩ : ℂ)‖ ≤
      ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 + B := by
  let j0 : Fin (2 ^ m) := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (two_pow_succ_div_two m)⟩
  have him := (isConjInvariant_iff_embedInt_im_eq_zero _).mp (isConjInvariant_ciEncode m Δ x) j
  have hre := abs_embedInt_ciEncode_sub_le m Δ x j0
  have hemb : ‖embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) j -
      (Δ : ℂ) * (x j0 : ℂ)‖ ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) / 2 := by
    have hsub : embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) j -
        (Δ : ℂ) * (x j0 : ℂ) =
        (((embedInt (pow_ne_zero (m + 1) two_ne_zero) (ciEncode m Δ x) j).re -
          Δ * x j0 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, add_zero, sub_zero, him]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    exact hre
  rw [map_add, Pi.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hemb (he j))

-- W1a: Non-degenerate `m = 2` (degree `8`, `4` real slots) exercising `isConjInvariant_ciEncode`,
-- purely real embedding, `ciAdd`, and `ciDecrypt` with strict error `< 1`.
private example :
    let x₁ : Fin 4 → ℝ := ![1, -2, 3, -1]
    let x₂ : Fin 4 → ℝ := ![2, 1, -1, 3]
    let Δ : ℝ := 2048
    let q : ℕ := 2 ^ 28
    let s : Fin 4 → ℤ := ![1, 0, 1, 0]
    let a₁ : Fin 4 → ZMod q := ![1, 1, 0, 0]
    let a₂ : Fin 4 → ZMod q := ![0, 1, 1, 0]
    let e₁ : Negacyclic ℤ 8 := ciPack 4 ![1, 0, 0, 0]
    let e₂ : Negacyclic ℤ 8 := ciPack 4 ![0, 1, 0, 0]
    let m₁ := ciEncode 2 Δ x₁
    let m₂ := ciEncode 2 Δ x₂
    let ct₁ : CICiphertext 2 q := ciEncrypt s a₁ m₁ e₁
    let ct₂ : CICiphertext 2 q := ciEncrypt s a₂ m₂ e₂
    IsConjInvariant (pow_ne_zero 3 two_ne_zero) m₁ ∧
    (∀ j : Fin 4, (embedInt (pow_ne_zero 3 two_ne_zero) m₁
      ⟨j.val, by rw [two_pow_succ_div_two]; exact j.isLt⟩).im = 0) ∧
    (∀ j : Fin 4, |ciDecrypt 2 Δ s (ciAdd ct₁ ct₂) j - (x₁ j + x₂ j)| < 1) := by
  intro x₁ x₂ Δ q s a₁ a₂ e₁ e₂ m₁ m₂ ct₁ ct₂
  have he₁_bd : ∀ i : Fin 8, |e₁.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> simp [e₁]
  have he₂_bd : ∀ i : Fin 8, |e₂.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> simp [e₂]
  have he_emb (e : Negacyclic ℤ 8) (he : ∀ i, |e.coeffs i| ≤ (1 : ℕ)) (j : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) e j‖ ≤ 8 := by
    simpa using norm_embedInt_le (pow_ne_zero 3 two_ne_zero) e (B := 1)
      (fun i => by exact_mod_cast he i) j
  have hph₁ := phase_ciEncrypt s a₁ m₁ e₁ (isConjInvariant_ciEncode 2 Δ x₁)
    (isConjInvariant_ciPack (by decide) ![1, 0, 0, 0])
  have hph₂ := phase_ciEncrypt s a₂ m₂ e₂ (isConjInvariant_ciEncode 2 Δ x₂)
    (isConjInvariant_ciPack (by decide) ![0, 1, 0, 0])
  refine ⟨isConjInvariant_ciEncode 2 Δ x₁,
    fun j => (isConjInvariant_iff_embedInt_im_eq_zero m₁).mp (isConjInvariant_ciEncode 2 Δ x₁) _,
    fun j => ?_⟩
  have hadd_ph := (ciAdd_phase_and_error_le (m := 2) (q := q) (B₁ := 8) (B₂ := 8) s ct₁ ct₂ m₁ m₂
    e₁ e₂ hph₁ hph₂ (he_emb e₁ he₁_bd) (he_emb e₂ he₂_bd)).1
  have hE (k : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) ((m₁ + m₂) + (e₁ + e₂)) k -
        (Δ : ℂ) * ((x₁ ⟨k.val, by omega⟩ + x₂ ⟨k.val, by omega⟩ : ℝ) : ℂ)‖ ≤ 23 := by
    have h1 := norm_embedInt_ciEncode_add_le Δ x₁ e₁ (he_emb e₁ he₁_bd) k
    have h2 := norm_embedInt_ciEncode_add_le Δ x₂ e₂ (he_emb e₂ he₂_bd) k
    rw [show embedInt (pow_ne_zero 3 two_ne_zero) ((m₁ + m₂) + (e₁ + e₂)) k -
        (Δ : ℂ) * ((x₁ ⟨k.val, by omega⟩ + x₂ ⟨k.val, by omega⟩ : ℝ) : ℂ) =
        (embedInt (pow_ne_zero 3 two_ne_zero) (m₁ + e₁) k - (Δ : ℂ) * (x₁ ⟨k.val, by omega⟩ : ℂ)) +
        (embedInt (pow_ne_zero 3 two_ne_zero) (m₂ + e₂) k - (Δ : ℂ) * (x₂ ⟨k.val, by omega⟩ : ℂ)) by
      simp only [map_add, Pi.add_apply, Complex.ofReal_add]
      ring]
    linarith [norm_add_le
      (embedInt (pow_ne_zero 3 two_ne_zero) (m₁ + e₁) k - (Δ : ℂ) * (x₁ ⟨k.val, by omega⟩ : ℂ))
      (embedInt (pow_ne_zero 3 two_ne_zero) (m₂ + e₂) k - (Δ : ℂ) * (x₂ ⟨k.val, by omega⟩ : ℂ))]
  have hnw : ∀ i : Fin 8, |(((m₁ + m₂) + (e₁ + e₂)).coeffs i : ℝ)| < (q : ℝ) / 2 := fun i =>
    lt_of_le_of_lt (abs_coeffs_int_le_of_approx (m := 3) (by omega) (by norm_num [Δ]) _
      (fun k => ((x₁ ⟨k.val, by omega⟩ + x₂ ⟨k.val, by omega⟩ : ℝ) : ℂ)) (M := 6) (E := 23)
      (fun k => by rw [Complex.norm_real, Real.norm_eq_abs]; fin_cases k <;> norm_num [x₁, x₂])
      hE i) (by norm_num [Δ, q])
  generalize s = s₀ at hadd_ph ⊢
  generalize ct₁ = c₁ at hadd_ph ⊢
  generalize ct₂ = c₂ at hadd_ph ⊢
  have hdec := ciDecrypt_error_le (m := 2) (q := q) (B := 23) (by norm_num [Δ]) s₀ (ciAdd c₁ c₂)
    ((m₁ + m₂) + (e₁ + e₂)) (fun k => x₁ k + x₂ k) hadd_ph hnw j (hE ⟨j.val, by omega⟩)
  exact hdec.trans_lt (by norm_num [Δ])

-- W1b: Non-degenerate `m = 2` compact multiplication, relinearization, and rescaling
-- (`q = 2 ^ 28 → q' = 2 ^ 17`), decrypting all `4` slotwise products within error `< 1`.
private example :
    let x₁ : Fin 4 → ℝ := ![1, -2, 3, -1]
    let x₂ : Fin 4 → ℝ := ![2, 1, -1, 3]
    let Δ : ℝ := 2048
    let q : ℕ := 2 ^ 28
    let q' : ℕ := 2 ^ 17
    let s : Fin 4 → ℤ := ![1, 0, 1, 0]
    let sP : Negacyclic (ZMod q) 8 := castPoly (ciPack 4 s)
    let a₁ : Fin 4 → ZMod q := ![1, 1, 0, 0]
    let a₂ : Fin 4 → ZMod q := ![0, 1, 1, 0]
    let e₁ : Negacyclic ℤ 8 := ciPack 4 ![1, 0, 0, 0]
    let e₂ : Negacyclic ℤ 8 := ciPack 4 ![0, 1, 0, 0]
    let m₁ := ciEncode 2 Δ x₁
    let m₂ := ciEncode 2 Δ x₂
    let ct₁ : CICiphertext 2 q := ciEncrypt s a₁ m₁ e₁
    let ct₂ : CICiphertext 2 q := ciEncrypt s a₂ m₂ e₂
    let rlk := kskEncrypt 1 (ℓ := 28) sP (sP ^ 2)
      (fun _ => ciPack 4 ![1, 0, 0, 0]) (fun _ => e₁)
    ∀ j : Fin 4, |ciDecrypt 2 Δ s (ciMulRescale q q' 1 28 rlk ct₁ ct₂) j - (x₁ j * x₂ j)| < 1 := by
  intro x₁ x₂ Δ q q' s sP a₁ a₂ e₁ e₂ m₁ m₂ ct₁ ct₂ rlk j
  let hd := pow_ne_zero 3 two_ne_zero
  have hs1 (i : Fin 4) : |s i| ≤ (1 : ℕ) := by fin_cases i <;> simp [s]
  have he_bd (i : Fin 8) : |e₁.coeffs i| ≤ (1 : ℕ) ∧ |e₂.coeffs i| ≤ (1 : ℕ) := by
    fin_cases i <;> simp [e₁, e₂]
  have he_emb (e : Negacyclic ℤ 8) (h : ∀ i, |e.coeffs i| ≤ (1 : ℕ)) (k : Fin (2 ^ 3 / 2)) :
      ‖embedInt hd e k‖ ≤ 8 := by simpa using norm_embedInt_le hd e (B := 1) (by exact_mod_cast h) k
  have he₁_ci : IsConjInvariant hd e₁ := isConjInvariant_ciPack (by decide) _
  have hrlk_ci (k : Fin 28) : IsConjInvariant hd (rlk.entries k).mask ∧
      (rlk.entries k).mask.coeffs ⟨4, by omega⟩ = 0 :=
    ⟨isConjInvariant_ciPack (by decide) _, ciPack_coeffs_mid (by decide) _⟩
  have hph₁ := phase_ciEncrypt s a₁ m₁ e₁ (isConjInvariant_ciEncode 2 Δ x₁) he₁_ci
  have hph₂ := phase_ciEncrypt s a₂ m₂ e₂ (isConjInvariant_ciEncode 2 Δ x₂)
    (isConjInvariant_ciPack (by decide) _)
  have hE_of (x : Fin 4 → ℝ) (e : Negacyclic ℤ 8) (he : ∀ i, |e.coeffs i| ≤ (1 : ℕ)) k :=
    (norm_embedInt_ciEncode_add_le (m := 2) Δ x e (B := 8) (he_emb e he) k).trans
      (by norm_num : _ ≤ (23 / 2 : ℝ))
  obtain ⟨v', _, hv'_ph, hv'_bd⟩ := ciMulRescale_phase_and_error_le (m := 2) (q := q) (q' := q')
    (Δ₁ := Δ) (Δ' := Δ) 1 28 1 1 (by decide) (by norm_num [Δ]) (by norm_num [Δ, q, q']) s hs1 rlk
    (fun _ => e₁) (isKSK_kskEncrypt 1 sP (sP ^ 2) _ _) hrlk_ci (fun _ i => (he_bd i).1)
    (fun _ => he₁_ci) ct₁ ct₂ (m₁ + e₁) (m₂ + e₂) (fun k => (x₁ ⟨k.val, by omega⟩ : ℂ))
    (fun k => (x₂ ⟨k.val, by omega⟩ : ℂ)) hph₁ hph₂
    (isConjInvariant_add (isConjInvariant_ciEncode 2 Δ x₁) he₁_ci)
    (isConjInvariant_add (isConjInvariant_ciEncode 2 Δ x₂) (isConjInvariant_ciPack (by decide) _))
    (M₁ := 3) (M₂ := 3) (E₁ := 23 / 2) (E₂ := 23 / 2)
    (fun k => by rw [Complex.norm_real, Real.norm_eq_abs]; fin_cases k <;> norm_num [x₁])
    (fun k => by rw [Complex.norm_real, Real.norm_eq_abs]; fin_cases k <;> norm_num [x₂])
    (hE_of x₁ e₁ fun i => (he_bd i).1) (hE_of x₂ e₂ fun i => (he_bd i).2)
  have hE (k : Fin (2 ^ 3 / 2)) : ‖embedInt hd v' k -
      (Δ : ℂ) * ((x₁ ⟨k.val, by omega⟩ * x₂ ⟨k.val, by omega⟩ : ℝ) : ℂ)‖ ≤ 106 := by
    simpa only [Complex.ofReal_mul] using (hv'_bd k).trans (by norm_num [Δ, q, q'])
  have hnw : ∀ i : Fin 8, |(v'.coeffs i : ℝ)| < (q' : ℝ) / 2 := fun i =>
    lt_of_le_of_lt (abs_coeffs_int_le_of_approx (m := 3) (by omega) (by norm_num [Δ]) v'
      (fun k => ((x₁ ⟨k.val, by omega⟩ * x₂ ⟨k.val, by omega⟩ : ℝ) : ℂ)) (M := 9) (E := 106)
      (fun k => by rw [Complex.norm_real, Real.norm_eq_abs]; fin_cases k <;> norm_num [x₁, x₂])
      hE i) (by norm_num [Δ, q'])
  generalize s = s₀ at hv'_ph ⊢
  generalize ct₁ = c₁ at hv'_ph ⊢
  generalize ct₂ = c₂ at hv'_ph ⊢
  generalize rlk = rlk' at hv'_ph ⊢
  exact (ciDecrypt_error_le (m := 2) (q := q') (B := 106) (by norm_num [Δ]) s₀
    (ciMulRescale q q' 1 28 rlk' c₁ c₂) v' (fun k => x₁ k * x₂ k) hv'_ph hnw j
    (hE ⟨j.val, by omega⟩)).trans_lt (by norm_num [Δ])

-- W1c: Non-degenerate `m = 2` cyclic real-slot rotation `ciRotate` (`r = 1`), error `< 1`.
private example :
    let x : Fin 4 → ℝ := ![1, -2, 3, -1]
    let Δ : ℝ := 2048
    let q : ℕ := 2 ^ 28
    let s : Fin 4 → ℤ := ![1, 0, 1, 0]
    let sP : Negacyclic (ZMod q) 8 := castPoly (ciPack 4 s)
    let a : Fin 4 → ZMod q := ![1, 1, 0, 0]
    let e : Negacyclic ℤ 8 := ciPack 4 ![1, 0, 0, 0]
    let m := ciEncode 2 Δ x
    let ct : CICiphertext 2 q := ciEncrypt s a m e
    let rk := kskEncrypt 1 (ℓ := 28) sP (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) sP)
      (fun _ => ciPack 4 ![1, 0, 0, 0]) (fun _ => e)
    ∀ j : Fin 4, |ciDecrypt 2 Δ s (ciRotate 1 28 1 rk ct) j -
      x ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩| < 1 := by
  intro x Δ q s sP a e m ct rk j
  have he_bd : ∀ i : Fin 8, |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> simp [e]
  have he_emb (k : Fin (2 ^ 3 / 2)) : ‖embedInt (pow_ne_zero 3 two_ne_zero) e k‖ ≤ 8 := by
    simpa using norm_embedInt_le (pow_ne_zero 3 two_ne_zero) e (B := 1)
      (fun i => by exact_mod_cast he_bd i) k
  have hph := phase_ciEncrypt s a m e (isConjInvariant_ciEncode 2 Δ x)
    (isConjInvariant_ciPack (by decide) ![1, 0, 0, 0])
  obtain ⟨e_rot, hrot_ph, hrot_msg, hrot_bd⟩ := ciRotate_phase_and_error_le (m := 2) (q := q)
    (B := 8) 1 28 1 1 (by decide) s rk (fun _ => e) (isKSK_kskEncrypt 1 sP _ _ _)
    (fun _ => ⟨isConjInvariant_ciPack (by decide) _, ciPack_coeffs_mid (by decide) _⟩)
    (fun _ => he_bd) (fun _ => isConjInvariant_ciPack (by decide) _) ct m e hph he_emb
  have hE (k : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero)
          (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) m + e_rot) k -
        (Δ : ℂ) * (x ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : ℂ)‖ ≤ 1804 := by
    let kr : Fin (2 ^ 3 / 2) := ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    have hm_emb := norm_embedInt_ciEncode_add_le Δ x 0 (B := 0) (fun _ => by simp) kr
    simp only [add_zero] at hm_emb
    rw [map_add, Pi.add_apply, hrot_msg k, add_sub_right_comm]
    linarith [norm_add_le (embedInt (pow_ne_zero 3 two_ne_zero) m kr -
      (Δ : ℂ) * (x ⟨kr.val, by omega⟩ : ℂ)) (embedInt (pow_ne_zero 3 two_ne_zero) e_rot k),
      hrot_bd k]
  have hnw : ∀ i : Fin 8,
      |((galoisAutomorph (5 ^ 1) (Odd.pow odd_five) m + e_rot).coeffs i : ℝ)| < (q : ℝ) / 2 :=
    fun i => lt_of_le_of_lt (abs_coeffs_int_le_of_approx (m := 3) (by omega) (by norm_num [Δ]) _
      (fun k => (x ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : ℂ)) (M := 3) (E := 1804)
      (fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        fin_cases k <;> norm_num [x])
      hE i) (by norm_num [Δ, q])
  generalize s = s₀ at hrot_ph ⊢
  generalize ct = c at hrot_ph ⊢
  generalize rk = rk' at hrot_ph ⊢
  have hdec := ciDecrypt_error_le (m := 2) (q := q) (B := 1804) (by norm_num [Δ]) s₀
    (ciRotate 1 28 1 rk' c) (galoisAutomorph (5 ^ 1) (Odd.pow odd_five) m + e_rot)
    (fun k => x ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) hrot_ph hnw j
    (hE ⟨j.val, by omega⟩)
  exact hdec.trans_lt (by norm_num [Δ])

-- W1d: Non-degenerate `m = 2` zero-noise `stdToCI` on a standard ciphertext with nonzero
-- imaginary parts, recovering `Re(z)` at scale `2 * Δ` with error `< 1`.
private example :
    let z : Fin (2 ^ 3 / 2) → ℂ := ![1 + Complex.I, -2 + 3 * Complex.I, 3 - Complex.I,
      -1 + 2 * Complex.I]
    let Δ : ℝ := 2048
    let q : ℕ := 2 ^ 28
    let s : Fin 4 → ℤ := ![1, 0, 1, 0]
    let sP : Negacyclic (ZMod q) 8 := castPoly (ciPack 4 s)
    let ctStd : Ciphertext 8 q := ⟨1, sP + castPoly (encode (m := 3) (by omega) Δ z + 1)⟩
    ∀ j : Fin 4, |ciDecrypt 2 (2 * Δ) s (stdToCI ctStd) j - (z ⟨j.val, by omega⟩).re| < 1 := by
  intro z Δ q s sP ctStd j
  have h1_bd (k : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (1 : Negacyclic ℤ 8) k‖ ≤ 8 := by
    exact (norm_embedInt_le (pow_ne_zero 3 two_ne_zero) (1 : Negacyclic ℤ 8) (B := 1)
      (fun i => by exact_mod_cast Negacyclic.abs_one_coeffs_le i) k).trans_eq (by norm_num)
  let g := 2 * 2 ^ 3 - 1
  let hg := odd_two_mul_sub_one (pow_ne_zero 3 two_ne_zero)
  let mz := encode (m := 3) (by omega) Δ z
  obtain ⟨_, hstd_ph, hstd_msg, hstd_err⟩ := stdToCI_phase_and_error_le s ctStd mz 1
    (by
      dsimp only [ctStd, sP, Ciphertext.phase]
      rw [one_mul, show castPoly (d := 2 ^ 3) (q := q) (ciPack 4 s) =
        castPoly (d := 2 ^ 3) (q := q) (ciPack (2 ^ 2) s) from rfl, add_sub_cancel_left])
    h1_bd
  have hE (k : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero)
          ((mz + galoisAutomorph g hg mz) + (1 + galoisAutomorph g hg 1)) k -
        ((2 * Δ : ℝ) : ℂ) * ((z k).re : ℂ)‖ ≤ 24 := by
    have hre : |(embedInt (pow_ne_zero 3 two_ne_zero) mz k).re - Δ * (z k).re| ≤ 4 := by
      have h := (Complex.abs_re_le_norm _).trans (norm_embedInt_encode_sub_le (m := 3) (by omega)
        Δ z k)
      have hsub : (embedInt (pow_ne_zero 3 two_ne_zero) mz k - (Δ : ℂ) * z k).re =
          (embedInt (pow_ne_zero 3 two_ne_zero) mz k).re - Δ * (z k).re := by simp
      rw [hsub] at h
      exact h.trans_eq (by norm_num)
    rw [map_add, Pi.add_apply, hstd_msg k, add_sub_right_comm,
      show (2 * (embedInt (pow_ne_zero 3 two_ne_zero) mz k).re : ℂ) -
        ((2 * Δ : ℝ) : ℂ) * ((z k).re : ℂ) =
        ((2 * ((embedInt (pow_ne_zero 3 two_ne_zero) mz k).re - Δ * (z k).re) : ℝ) : ℂ) by
        push_cast; ring]
    have h1 := norm_add_le
      (((2 * ((embedInt (pow_ne_zero 3 two_ne_zero) mz k).re - Δ * (z k).re) : ℝ) : ℂ))
      (embedInt (pow_ne_zero 3 two_ne_zero) (1 + galoisAutomorph g hg 1) k)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h1
    linarith [h1, hstd_err k]
  have hnw : ∀ i : Fin 8,
      |(((mz + galoisAutomorph g hg mz) + (1 + galoisAutomorph g hg 1)).coeffs i : ℝ)| <
        (q : ℝ) / 2 := fun i =>
    lt_of_le_of_lt (abs_coeffs_int_le_of_approx (m := 3) (by omega) (by norm_num [Δ]) _
      (fun k => ((z k).re : ℂ)) (M := 3) (E := 24)
      (fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        fin_cases k <;> simp [z]
        norm_num)
      hE i) (by norm_num [Δ, q])
  generalize s = s₀ at hstd_ph ⊢
  generalize ctStd = c₀ at hstd_ph ⊢
  have hdec := ciDecrypt_error_le (m := 2) (q := q) (Δ := 2 * Δ) (B := 24) (by norm_num [Δ]) s₀
    (stdToCI c₀) ((mz + galoisAutomorph g hg mz) + (1 + galoisAutomorph g hg 1))
    (fun k => (z ⟨k.val, by omega⟩).re) hstd_ph hnw j (hE ⟨j.val, by omega⟩)
  exact hdec.trans_lt (by norm_num [Δ])

-- W2: Closed boundary witness at `m = 0` (degree `2`, `1` real slot `![3]`), `stdToCIHalf` at odd
-- modulus `q = 17` with nonzero odd middle coefficient and mask, and `ciPack_ciUnpack_zmod_odd`.
private example :
    let hd := pow_ne_zero 1 two_ne_zero
    let x : Fin 1 → ℝ := ![3]
    let s : Fin 1 → ℤ := ![1]
    let p : Negacyclic (ZMod 17) (1 * 2) := ciPack 1 ![5]
    let v : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![4, 3]
    let w : Negacyclic ℤ (2 ^ 1) := ciPack 1 ![4]
    let ct : Ciphertext (2 ^ 1) 17 :=
      ⟨1, castPoly (d := 2 ^ 1) (q := 17) (ciPack 1 s) + castPoly (q := 17) v⟩
    IsConjInvariant hd (ciEncode 0 8 x) ∧
    |ciDecode 0 8 (ciEncode 0 8 x) 0 - x 0| ≤ 1 / 16 ∧
    IsConjInvariant hd w ∧
    (ciToRLWE (stdToCIHalf ct)).phase (castPoly (d := 2 ^ 1) (q := 17) (ciPack 1 s)) =
      castPoly (q := 17) w ∧
    (∀ j, ‖embedInt hd w j - ((2 : ℝ) : ℂ) * (((3 / 2 : ℝ) : ℂ))‖ ≤ 11) ∧
    ciPack 1 (ciUnpack 1 p) = p ∧
    ciUnpack 1 (ciPack 1 s) = s := by
  intro hd x s p v w ct
  have hph : ct.phase (castPoly (d := 2 ^ 1) (q := 17) (ciPack 1 s)) =
      castPoly (q := 17) v := by
    dsimp only [ct, Ciphertext.phase]
    rw [one_mul, add_sub_cancel_left]
  have h2w : v + galoisAutomorph (2 * 2 ^ 1 - 1) (odd_two_mul_sub_one hd) v = (2 : ℤ) • w := by
    ext i
    rw [coeffs_add, Pi.add_apply, coeffs_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simpa [v, w, ciPack_coeffs] using congrArg (fun r => v.coeffs ⟨0, by decide⟩ + r)
        (coeffs_galoisAutomorph (odd_two_mul_sub_one hd) (coprime_two_mul_sub_one hd) v
          ⟨0, by decide⟩)
    · rw [show (⟨1, by decide⟩ : Fin (2 ^ 1)) = ⟨2 ^ 1 - 1, by decide⟩ from rfl,
        coeffs_galoisAutomorph_conj hd v ⟨1, by decide⟩ (by decide)]
      simp [v, w, ciPack_coeffs]
  have hE (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt hd v j - ((2 : ℝ) : ℂ) * ((3 / 2 : ℝ) : ℂ)‖ ≤ 11 := by
    have hv_bd : ‖embedInt hd v j‖ ≤ 8 :=
      (norm_embedInt_le hd v (B := 4) (fun i => by fin_cases i <;> norm_num [v]) j).trans_eq
        (by norm_num)
    have h23 : ‖((2 : ℝ) : ℂ) * ((3 / 2 : ℝ) : ℂ)‖ = 3 := by norm_num
    linarith [norm_sub_le (embedInt hd v j) (((2 : ℝ) : ℂ) * ((3 / 2 : ℝ) : ℂ)), hv_bd, h23]
  have hstd := stdToCIHalf_phase_and_error_le (Δ := 2) (B := 11) ⟨8, by decide⟩ s ct v w
    (fun _ => ((3 / 2 : ℝ) : ℂ)) hph h2w hE
  refine ⟨isConjInvariant_ciEncode 0 8 _, ?_, hstd.1, hstd.2.1, ?_,
    ciPack_ciUnpack_zmod_odd (by decide) ⟨8, by decide⟩ (isConjInvariant_ciPack (by decide) ![5]),
    ciUnpack_ciPack 1 _⟩
  · exact (abs_ciDecode_ciEncode_sub_le 0 (by norm_num : (0 : ℝ) < 8) ![3] 0).trans (by norm_num)
  · simpa only [Complex.ofReal_re] using hstd.2.2

end Cslib.Crypto.RLWE.CKKS
