/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Crypto.Protocols.PIR.SingleServer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unpacked Direct-RLWE HintlessPIR Core Protocol, Correctness, and Online Communication

Formalizes an unpacked direct-RLWE zero-hint PIR variant motivated by
[Li, Micciancio, Raykova, and Schultz-Wu][LiMicciancioRaykovaSchultzWu2024], eliminating
SimplePIR's offline hint `H = D * A` (`r * n * w` bits) by homomorphically evaluating the
hint-secret product `H *ᵥ s` over the negacyclic ring `R_Q = ℤ_Q[X] / (X^d + 1)`
(`d = 2^m`, `1 ≤ m`, odd `Q > 2^w`):

1. **Parameters** (`HintlessPIRParams`): bundles the outer SimplePIR dimensions `(r, c, n, B, w)`
   (`q = 2^w`) and inner RLWE parameters `(m, Q)` (`d = 2^m`); hint decoding uses
   `ZMod.modulusSwitch` and its scaled-message recovery lemma `ZMod.modulusSwitch_scale_add_eq`.
2. **Deterministic Unpacked Direct-RLWE Protocol & Exact Correctness** (`HintlessQuery`,
   `HintlessAnswer`, `hintBlockPoly`, `hintlessQuery`, `hintlessAnswer`, `hintlessDecodeHint`,
   `hintlessDecode`, `hintlessDecodeHint_eq`, `hintlessPIR_correct`): sends `n` separate unkeyed
   RLWE ciphertexts `ctS` (no key-switching keys) and recovers `D (i, j)` exactly without an
   offline client hint under explicit outer SimplePIR and inner RLWE worst-case noise bounds.
3. **Exact Online Communication & Sublinear IT-PIR Separation** (`serializeRLWECtVecFixed`,
   `serializeHintlessQueryFixed`, `serializeHintlessAnswerFixed`, `hintlessUploadBits`,
   `hintlessDownloadBits`, `hintlessOnlineCommBits`, `hintlessPIR_comm_bits`,
   `hintlessOnlineCommBits_le`, `hintlessPIR_beats_itpir`): proves exact unframed fixed-width online
   bit lengths, an explicit `c * w + r * (w + 2 * Q.size) + 2 * (n + 1) * d * Q.size` upper bound
   (`O((r + c)(w + log Q) + n * d * log Q)` vs `r * c * B` database bits), and strict communication
   separation against heterogeneous single-server IT-PIR (`Protocols.PIR.IndexedScheme`).

## Scope

This module formalizes an unpacked direct-RLWE variant motivated by
[LiMicciancioRaykovaSchultzWu2024], omitting three mechanisms from LMRSW24:

* **LinPIR packed-secret matrix-vector evaluation with Galois/automorphism key-switching keys:**
  `hintlessQuery` instead uploads `n` separate unkeyed RLWE ciphertexts `ctS` (each embedding a
  single scaled secret scalar `(Q / q) · s_k` in its constant coefficient, costing
  `2 * n * d * Q.size` upload bits).
* **CRT modulus splitting of the outer modulus `q = 2^w`:** this variant uses a single outer
  modulus `q = 2^w` and single inner RLWE modulus `Q` (so the inner RLWE noise condition requires
  `Q > q^2 * n * d * B_rlwe` when `w ≥ 1`).
* **Seeded/CRS compression of RLWE masks and public matrix `A`:** `serializeRLWECtVecFixed`
  serializes both masks and bodies in full.

It proves deterministic algebraic correctness under caller-supplied worst-case noise bounds and
exact unframed fixed-width wire sizes; it does not model sampled-noise decryption failure
probabilities or machine runtime certificates (tracked under #12909). No primary-source internal
theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.HintlessPIRParams`: parameter bundle with
  `q`, `d`, `numBlocks`, and `rlweScale`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.HintlessQuery`, `HintlessAnswer`,
  `hintBlockPoly`, `hintlessQuery`, `hintlessAnswerOfHint`, `hintlessAnswer`, `hintlessDecodeHint`,
  `hintlessDecode`: deterministic HintlessPIR protocol algorithms using `ZMod.modulusSwitch`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.serializeRLWECtVecFixed`,
  `serializeHintlessQueryFixed`, `serializeHintlessAnswerFixed`, `deserializeRLWECtVecFixed`,
  `deserializeHintlessQueryFixed`, `deserializeHintlessAnswerFixed`, `hintlessUploadBits`,
  `hintlessDownloadBits`, `hintlessOnlineCommBits`: fixed-width online serialization, total
  deserialization, and exact bit-length formulas.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessDecodeHint_eq`,
  `hintlessPIR_correct`: exact homomorphic hint-secret recovery and full database entry recovery.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.deserializeRLWECtVecFixed_serialize`,
  `deserializeHintlessQueryFixed_serialize`, `deserializeHintlessAnswerFixed_serialize`: exact
  fixed-width serialization round-trips under `[NeZero P.Q]`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPIR_comm_bits`,
  `hintlessOnlineCommBits_le`, `hintlessPIR_beats_itpir`: exact online wire lengths, sublinear
  parameter-regime bound, and separation against single-server IT-PIR (`IndexedScheme`).

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open scoped BigOperators _root_.Matrix

/-! ### 1. Parameters -/

/-- Parameter bundle for HintlessPIR: outer SimplePIR matrix dimensions `(r, c)`, LWE secret
dimension `n`, plaintext block bit-width `B`, LWE modulus bit-width `w` (`q = 2 ^ w`), inner RLWE
ring degree exponent `m` (`d = 2 ^ m`), and inner RLWE ciphertext modulus `Q`. -/
structure HintlessPIRParams where
  /-- Number of database rows `r`. -/
  r : ℕ
  /-- Number of database columns `c`. -/
  c : ℕ
  /-- Outer SimplePIR LWE secret dimension `n`. -/
  n : ℕ
  /-- Plaintext block bit-width `B` (entries live in `Fin (2 ^ B)`). -/
  B : ℕ
  /-- Outer SimplePIR modulus bit-width `w`, giving `q = 2 ^ w`. -/
  w : ℕ
  /-- Inner RLWE degree exponent `m`, giving `d = 2 ^ m`. -/
  m : ℕ
  /-- Inner RLWE ciphertext modulus `Q` (odd, `2 ^ w < Q`). -/
  Q : ℕ

/-- Outer SimplePIR LWE modulus `q = 2 ^ w`. -/
abbrev HintlessPIRParams.q (P : HintlessPIRParams) : ℕ := 2 ^ P.w

/-- Inner RLWE negacyclic ring degree `d = 2 ^ m`. -/
abbrev HintlessPIRParams.d (P : HintlessPIRParams) : ℕ := 2 ^ P.m

/-- Number of `d`-row RLWE ciphertext blocks needed to cover all `r` rows of `H = D * A`. -/
@[expose] def HintlessPIRParams.numBlocks (P : HintlessPIRParams) : ℕ := (P.r + P.d - 1) / P.d

/-- BFV plaintext scaling factor `Δ_Q = ⌊Q / q⌋` embedding `ZMod q` into `ZMod Q`. -/
@[expose] def HintlessPIRParams.rlweScale (P : HintlessPIRParams) : ℕ := P.Q / P.q

theorem HintlessPIRParams.d_pos (P : HintlessPIRParams) : 0 < P.d := Nat.two_pow_pos P.m

theorem HintlessPIRParams.row_div_lt_numBlocks (P : HintlessPIRParams) (i : Fin P.r) :
    i.val / P.d < P.numBlocks := by
  have hd : 0 < P.d := P.d_pos
  have h1 : i.val + P.d ≤ P.r + P.d - 1 := by omega
  have h2 := (Nat.add_div_right i.val hd).symm
  have h3 := Nat.div_le_div_right (c := P.d) h1
  unfold HintlessPIRParams.numBlocks
  omega

/-! ### 2. Deterministic HintlessPIR Protocol and Exact Correctness -/

/-- A HintlessPIR client query consisting of the SimplePIR LWE query vector `qVec` and `n` RLWE
ciphertexts `ctS` encrypting the scaled LWE secret coordinates `(Q / q) · s_k`. -/
structure HintlessQuery (P : HintlessPIRParams) where
  /-- Outer SimplePIR online query vector `q_vec = A *ᵥ s + e + Δ · e_{j*}`. -/
  qVec : Fin P.c → ZMod P.q
  /-- Inner RLWE encryptions of the `n` coordinates of the LWE secret `s`. -/
  ctS : Fin P.n → Ciphertext P.d P.Q

/-- A HintlessPIR server response consisting of the SimplePIR answer vector `ans = D *ᵥ q_vec`
and `numBlocks` packed RLWE ciphertexts encrypting the rows of `H *ᵥ s`. -/
structure HintlessAnswer (P : HintlessPIRParams) where
  /-- Outer SimplePIR answer vector `ans = D *ᵥ q_vec`. -/
  ans : Fin P.r → ZMod P.q
  /-- Inner homomorphic hint-secret RLWE ciphertexts covering `H *ᵥ s` in `d`-row blocks. -/
  ctH : Fin P.numBlocks → Ciphertext P.d P.Q

/-- Centered integer polynomial representing block `b : Fin P.numBlocks` of column `k : Fin P.n`
of the server-side SimplePIR hint `H : Matrix (Fin P.r) (Fin P.n) (ZMod P.q)`: slot `t : Fin P.d`
holds `(H (b * d + t) k).valMinAbs` (zero-padded past `P.r`). -/
@[expose] def hintBlockPoly (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (k : Fin P.n) : Negacyclic ℤ P.d :=
  Negacyclic.ofCoeffs fun t : Fin P.d =>
    if h : b.val * P.d + t.val < P.r then
      (H ⟨b.val * P.d + t.val, h⟩ k).valMinAbs
    else 0

/-- Every coefficient of `hintBlockPoly P H b k` has absolute value at most `P.q / 2`. -/
theorem abs_coeffs_hintBlockPoly_le (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (k : Fin P.n) (t : Fin P.d) :
    |(hintBlockPoly P H b k).coeffs t| ≤ (P.q / 2 : ℕ) := by
  simp only [hintBlockPoly, Negacyclic.coeffs_ofCoeffs]
  split_ifs with h
  · have hle : (H ⟨b.val * P.d + t.val, h⟩ k).valMinAbs.natAbs ≤ P.q / 2 :=
      ZMod.natAbs_valMinAbs_le _
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  · simp only [abs_zero]
    exact Int.natCast_nonneg _

/-- Dot-product magnitude bound for any integer vector `v` (`∀ k, |v k| ≤ B_v`) weighted by
`hintBlockPoly P H b` at slot `t`. -/
theorem abs_sum_hintBlockPoly_mul_le (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (t : Fin P.d) (v : Fin P.n → ℤ) {B_v : ℕ}
    (hv : ∀ k, |v k| ≤ B_v) :
    |∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * v k| ≤ (P.n * (P.q / 2) * B_v : ℕ) := by
  calc |∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * v k|
      ≤ ∑ k : Fin P.n, |(hintBlockPoly P H b k).coeffs t * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin P.n, ((P.q / 2 : ℕ) : ℤ) * (B_v : ℤ) :=
        Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_coeffs_hintBlockPoly_le P H b k t) (hv k) (abs_nonneg _)
            (Int.natCast_nonneg _)
    _ = (P.n * (P.q / 2) * B_v : ℕ) := by simp [Finset.sum_const, mul_assoc]

/-- At block `i / d` and slot `i % d` for any row `i : Fin P.r`, `hintBlockPoly` reduces modulo
`P.q` to `H i k`. -/
theorem hintBlockPoly_cast_eq (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q)) (i : Fin P.r) (k : Fin P.n) :
    ((hintBlockPoly P H ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩ k).coeffs
      ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩ : ZMod P.q) = H i k := by
  have hidx : i.val / P.d * P.d + i.val % P.d = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val P.d
  have hlt : i.val / P.d * P.d + i.val % P.d < P.r := by omega
  simp only [hintBlockPoly, Negacyclic.coeffs_ofCoeffs, dite_eq_left hlt]
  have hfin : (⟨i.val / P.d * P.d + i.val % P.d, hlt⟩ : Fin P.r) = i := Fin.ext hidx
  rw [hfin]
  exact ZMod.coe_valMinAbs (H i k)

/-- Reducing `∑ k, (hintBlockPoly P H (i / d) k).coeffs (i % d) * s_int k` modulo `P.q` recovers
`(H *ᵥ s) i` whenever `∀ k, (s_int k : ZMod P.q) = s k`. -/
theorem sum_hintBlockPoly_mul_cast_eq (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (i : Fin P.r)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k) :
    ((∑ k : Fin P.n, (hintBlockPoly P H ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩ k).coeffs
        ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩ * s_int k : ℤ) : ZMod P.q) = (H *ᵥ s) i := by
  rw [_root_.Matrix.mulVec, dotProduct]
  simp only [Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [hintBlockPoly_cast_eq P H i k, hs_cast k]

/-- Deterministic HintlessPIR query generator: pairs the SimplePIR online query vector
`simplePIROnlineQuery P.B A s e j` with `n` RLWE encryptions of the scaled secret coordinates
`(P.rlweScale : ZMod P.Q) · s_int k` under RLWE secret `s_rlwe`. -/
@[expose] def hintlessQuery (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d) : HintlessQuery P where
  qVec := simplePIROnlineQuery P.B A s e j
  ctS k :=
    { mask := a_rlwe k
      body := a_rlwe k * s_rlwe +
        algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
          ((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) +
        castPoly (e_rlwe k) }

/-- Deterministic HintlessPIR server answer generator taking a precomputed SimplePIR hint
`H = simplePIRHint D A` directly: evaluates `ans = D *ᵥ q_vec` and the packed homomorphic
hint-secret products `ct_H b = ∑_{k < n} H_block b k * ct_s k` over `R_Q`. -/
@[expose] def hintlessAnswerOfHint (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (query : HintlessQuery P) : HintlessAnswer P where
  ans := simplePIROnlineAnswer D query.qVec
  ctH b :=
    { mask := ∑ k : Fin P.n, ((query.ctS k).mulConst (castPoly (hintBlockPoly P H b k))).mask
      body := ∑ k : Fin P.n, ((query.ctS k).mulConst (castPoly (hintBlockPoly P H b k))).body }

/-- Deterministic HintlessPIR server answer generator: keeps `H = simplePIRHint D A` on the server
(no offline client hint), evaluates the SimplePIR answer `ans = D *ᵥ q_vec`, and homomorphically
computes the packed hint-secret products `ct_H b = ∑_{k < n} H_block b k * ct_s k` over `R_Q`. -/
@[expose] def hintlessAnswer (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (query : HintlessQuery P) : HintlessAnswer P :=
  hintlessAnswerOfHint P D (simplePIRHint D A) query

/-- Decrypt block `i / d` at slot `i % d` of the RLWE hint-product ciphertexts `ctH` via
`ZMod.modulusSwitch P.q` to recover `(H *ᵥ s) i : ZMod P.q`. -/
@[expose] def hintlessDecodeHint (P : HintlessPIRParams)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (ctH : Fin P.numBlocks → Ciphertext P.d P.Q) (i : Fin P.r) : ZMod P.q :=
  let b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  ZMod.modulusSwitch P.q (((ctH b).phase s_rlwe).coeffs t)

/-- Client-side HintlessPIR reconstruction: recovers `(H *ᵥ s) i` from `answer.ctH` via
`hintlessDecodeHint` (taking no offline hint `H`), subtracts it from `answer.ans i`, and rounds
with `lweDecodeBlock`. -/
@[expose] def hintlessDecode (P : HintlessPIRParams)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (answer : HintlessAnswer P) (i : Fin P.r) : Fin (2 ^ P.B) :=
  let res := (answer.ans i - hintlessDecodeHint P s_rlwe answer.ctH i).val
  ⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩

/-- Exact RLWE phase identity for block `b`, slot `t` of the server-computed hint-product
ciphertext `hintlessAnswer.ctH`. -/
private theorem phase_hintlessAnswer_ctH_coeffs (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d) (b : Fin P.numBlocks) (t : Fin P.d) :
    let H := simplePIRHint D A
    let ctH := (hintlessAnswer P D A
      (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b
    ((ctH.phase s_rlwe).coeffs t) =
      (((P.rlweScale : ℤ) * (∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k) +
        ((fun k => hintBlockPoly P H b k) ⬝ᵥ e_rlwe).coeffs t : ℤ) : ZMod P.Q) := by
  dsimp only
  set H := simplePIRHint D A
  have hphase_ctS (k : Fin P.n) :
      ((hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe).ctS k).phase s_rlwe =
        algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
          ((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) + castPoly (e_rlwe k) := by
    simp only [hintlessQuery, Ciphertext.phase]
    ring
  have hsum :
      ((hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b).phase s_rlwe =
      ∑ k : Fin P.n,
        (((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) • castPoly (hintBlockPoly P H b k) +
          castPoly (hintBlockPoly P H b k * e_rlwe k)) := by
    have hph :
        ((hintlessAnswer P D A
          (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b).phase s_rlwe =
        ∑ k : Fin P.n,
          (((hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe).ctS k).mulConst
            (castPoly (hintBlockPoly P H b k))).phase s_rlwe := by
      simp only [hintlessAnswer, hintlessAnswerOfHint, Ciphertext.phase, Finset.sum_mul,
        Finset.sum_sub_distrib]
      rfl
    rw [hph]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Ciphertext.phase_mulConst, hphase_ctS k, mul_add, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, map_mul]
  rw [hsum, Finset.sum_add_distrib, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
    dotProduct, Negacyclic.coeffs_sum, Finset.sum_apply]
  push_cast
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp only [Int.coe_castRingHom]; ring

/-- **Exact homomorphic hint-product recovery**: under the sharp RLWE noise bound
`2 * (q * (n * d * (q / 2) * B_rlwe) + (Q % q) * (n * (q / 2) * B_s)) < Q`, decrypting `ct_H`
via `ZMod.modulusSwitch` recovers `(simplePIRHint D A *ᵥ s) i` modulo `q`. -/
theorem hintlessDecodeHint_eq (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d)
    (i : Fin P.r) (B_s B_rlwe : ℕ)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_rlwe : ∀ k t, |(e_rlwe k).coeffs t| ≤ B_rlwe)
    (hQ_noise : 2 * (P.q * (P.n * P.d * (P.q / 2) * B_rlwe) +
        (P.Q % P.q) * (P.n * (P.q / 2) * B_s)) < P.Q) :
    hintlessDecodeHint P s_rlwe
      (hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH i =
      (simplePIRHint D A *ᵥ s) i := by
  set H := simplePIRHint D A
  set b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  set t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  set M : ℤ := ∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k
  set e_prod : ℤ := ((fun k => hintBlockPoly P H b k) ⬝ᵥ e_rlwe).coeffs t
  have he_prod_le : |e_prod| ≤ (P.n * P.d * (P.q / 2) * B_rlwe : ℕ) := by
    have h := abs_dotProduct_le (abs_coeffs_hintBlockPoly_le P H b) he_rlwe t
    simpa only [e_prod, Nat.cast_mul] using h
  have hM_le : |M| ≤ (P.n * (P.q / 2) * B_s : ℕ) :=
    abs_sum_hintBlockPoly_mul_le P H b t s_int hs_bound
  have hM_mod : (M : ZMod P.q) = (H *ᵥ s) i :=
    sum_hintBlockPoly_mul_cast_eq P H s s_int i hs_cast
  dsimp only [hintlessDecodeHint]
  rw [phase_hintlessAnswer_ctH_coeffs P D A s s_int e j s_rlwe a_rlwe e_rlwe b t]
  exact (ZMod.modulusSwitch_scale_add_eq hM_le he_prod_le hQ_noise).trans hM_mod

/-- Any `HintlessAnswer` whose SimplePIR component equals `simplePIROnlineAnswer D
(simplePIROnlineQuery P.B A s e j)` and whose hint ciphertext decrypts to
`(simplePIRHint D A *ᵥ s) i` decodes via `hintlessDecode` to `D (i, j)`. -/
theorem hintlessDecode_eq_of_decodeHint (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (e : Fin P.c → ℤ)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (answer : HintlessAnswer P) (i : Fin P.r) (j : Fin P.c) (B_e : ℕ)
    (hBw : P.B < P.w) (he : ∀ k, (e k).natAbs ≤ B_e)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hans : answer.ans = simplePIROnlineAnswer D (simplePIROnlineQuery P.B A s e j))
    (hhint : hintlessDecodeHint P s_rlwe answer.ctH i = (simplePIRHint D A *ᵥ s) i) :
    hintlessDecode P s_rlwe answer i = D (i, j) := by
  have hLWE_noise' : 2 ^ (P.B + 1) * (P.c * (2 ^ P.B - 1) * B_e) < 2 ^ P.w := by
    have hpow : 2 ^ (P.B + 1) = 2 * 2 ^ P.B := by rw [pow_succ, mul_comm]
    simpa [hpow] using hLWE_noise
  apply Fin.ext
  dsimp only [hintlessDecode]
  rw [hans, hhint]
  exact congrArg Fin.val (simplePIROnline_correct D A s e i j hBw he hLWE_noise')

/-- **Exact correctness of the unpacked direct-RLWE HintlessPIR variant (`hintlessPIR_correct`)**:
under the outer SimplePIR noise bound `2 * 2^B * (c * (2^B - 1) * B_e) < q` and the sharp inner
RLWE noise bound `2 * (q * (n * d * (q / 2) * B_rlwe) + (Q % q) * (n * (q / 2) * B_s)) < Q`, the
client recovers the exact database entry `D (i, j)` with no offline hint. -/
theorem hintlessPIR_correct (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d)
    (i : Fin P.r) (j : Fin P.c) (B_e B_s B_rlwe : ℕ)
    (hBw : P.B < P.w)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_rlwe : ∀ k t, |(e_rlwe k).coeffs t| ≤ B_rlwe)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hQ_noise : 2 * (P.q * (P.n * P.d * (P.q / 2) * B_rlwe) +
        (P.Q % P.q) * (P.n * (P.q / 2) * B_s)) < P.Q) :
    hintlessDecode P s_rlwe
      (hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)) i = D (i, j) :=
  hintlessDecode_eq_of_decodeHint P D A s e s_rlwe _ i j B_e hBw he hLWE_noise rfl
    (hintlessDecodeHint_eq P D A s s_int e j s_rlwe a_rlwe e_rlwe i B_s B_rlwe
      hs_cast hs_bound he_rlwe hQ_noise)

/-! ### 3. Online Communication and Sublinear Separation Against Single-Server IT-PIR -/

/-- Fixed-width binary serializer for a vector of `k` RLWE ciphertexts over `Negacyclic (ZMod Q) d`,
using `Q.size` bits per `ZMod Q` coefficient (`2 * k * d * Q.size` bits total). -/
@[expose] def serializeRLWECtVecFixed {k d Q : ℕ} (cts : Fin k → Ciphertext d Q) : List Bool :=
  (List.finRange k).flatMap fun r =>
    ((List.finRange d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((cts r).mask.coeffs t).val) ++
      ((List.finRange d).flatMap fun t =>
        Cslib.BitString.lowBits Q.size ((cts r).body.coeffs t).val)

theorem length_serializeRLWECtVecFixed {k d Q : ℕ} (cts : Fin k → Ciphertext d Q) :
    (serializeRLWECtVecFixed cts).length = 2 * k * d * Q.size := by
  simp only [serializeRLWECtVecFixed, List.length_flatMap, List.length_append,
    Cslib.BitString.length_lowBits, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]
  ring

/-- Fixed-width binary serializer for a HintlessPIR online query `(q_vec, ct_s)`. -/
@[expose] def serializeHintlessQueryFixed {P : HintlessPIRParams} (q : HintlessQuery P) :
    List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => q.qVec) ++
    serializeRLWECtVecFixed q.ctS

/-- Fixed-width binary serializer for a HintlessPIR online answer `(ans, ct_H)`. -/
@[expose] def serializeHintlessAnswerFixed {P : HintlessPIRParams} (a : HintlessAnswer P) :
    List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => a.ans) ++
    serializeRLWECtVecFixed a.ctH

/-- Exact unframed HintlessPIR online upload length in bits: `c * w + 2 * n * d * Q.size`. -/
@[expose] def hintlessUploadBits (P : HintlessPIRParams) : ℕ :=
  P.c * P.w + 2 * P.n * P.d * P.Q.size

/-- Exact unframed HintlessPIR online download length in bits:
`r * w + 2 * numBlocks * d * Q.size`. -/
@[expose] def hintlessDownloadBits (P : HintlessPIRParams) : ℕ :=
  P.r * P.w + 2 * P.numBlocks * P.d * P.Q.size

private def rlweCtVecToMatrix {k d Q : ℕ} (cts : Fin k → Ciphertext d Q) :
    _root_.Matrix (Fin k) (Fin (d + d)) (ZMod (2 ^ Q.size)) :=
  fun r col =>
    if h : col.val < d then
      (((cts r).mask.coeffs ⟨col.val, h⟩).val : ZMod (2 ^ Q.size))
    else
      (((cts r).body.coeffs ⟨col.val - d, by omega⟩).val : ZMod (2 ^ Q.size))

private theorem serializeRLWECtVecFixed_eq_toBinary {k d Q : ℕ} [NeZero Q]
    (cts : Fin k → Ciphertext d Q) :
    serializeRLWECtVecFixed cts = Cslib.Matrix.toBinary (rlweCtVecToMatrix cts) := by
  have hQ : Q < 2 ^ Q.size := Nat.size_le.mp le_rfl
  have hval (x : ZMod Q) : ((x.val : ZMod (2 ^ Q.size)).val) = x.val :=
    ZMod.val_natCast_of_lt ((ZMod.val_lt x).trans hQ)
  have hflat : ∀ {n : ℕ} (g : Fin n → List Bool),
      (List.finRange n).flatMap g = (List.ofFn g).flatten := fun g => by
    rw [List.flatMap_def, ← List.ofFn_eq_map]
  simp only [serializeRLWECtVecFixed, Cslib.Matrix.toBinary_eq, hflat]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun r => ?_))
  rw [List.ofFn_add, List.flatten_append]
  congr 1
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    rw [Cslib.BitString.lowBits_eq_ofFn]
    simp only [rlweCtVecToMatrix, Fin.val_castLE, t.isLt, ↓reduceDIte, hval]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    rw [Cslib.BitString.lowBits_eq_ofFn]
    have hge : ¬ (d + t.val < d) := by omega
    have hsub : d + t.val - d = t.val := by omega
    simp only [rlweCtVecToMatrix, Fin.val_natAdd, hge, ↓reduceDIte, hsub, Fin.eta, hval]

/-- Total fixed-width binary deserializer for `k` RLWE ciphertexts over `Negacyclic (ZMod Q) d`,
matching `serializeRLWECtVecFixed`. -/
@[expose] def deserializeRLWECtVecFixed (k d Q : ℕ) (word : List Bool) :
    Fin k → Ciphertext d Q :=
  fun r =>
    { mask := Negacyclic.ofCoeffs fun t : Fin d =>
        (Cslib.Matrix.binaryEntry (d + d) Q.size word r.val t.val : ZMod Q)
      body := Negacyclic.ofCoeffs fun t : Fin d =>
        (Cslib.Matrix.binaryEntry (d + d) Q.size word r.val (d + t.val) : ZMod Q) }

/-- Exact round-trip for fixed-width RLWE ciphertext-vector serialization under `[NeZero Q]`. -/
@[simp] theorem deserializeRLWECtVecFixed_serialize {k d Q : ℕ} [NeZero Q]
    (cts : Fin k → Ciphertext d Q) :
    deserializeRLWECtVecFixed k d Q (serializeRLWECtVecFixed cts) = cts := by
  have hQ : Q < 2 ^ Q.size := Nat.size_le.mp le_rfl
  rw [serializeRLWECtVecFixed_eq_toBinary]
  have hcoord (r : Fin k) (c : Fin (d + d)) :
      (Cslib.Matrix.binaryEntry (d + d) Q.size
        (Cslib.Matrix.toBinary (rlweCtVecToMatrix cts)) r.val c.val : ZMod Q) =
        ((rlweCtVecToMatrix cts r c).val : ZMod Q) := by
    have hlt := Cslib.Matrix.binaryEntry_lt (d + d) Q.size
      (Cslib.Matrix.toBinary (rlweCtVecToMatrix cts)) r.val c.val
    have hbin := congrArg ZMod.val (Cslib.Matrix.binaryEntry_toBinary (rlweCtVecToMatrix cts) r c)
    rw [ZMod.val_natCast_of_lt hlt] at hbin
    rw [hbin]
  funext r
  refine Ciphertext.ext (Negacyclic.ext (funext fun t => ?_)) (Negacyclic.ext (funext fun t => ?_))
  · have hc := hcoord r ⟨t.val, by omega⟩
    simp only [rlweCtVecToMatrix, t.isLt, ↓reduceDIte,
      ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans hQ), ZMod.natCast_zmod_val] at hc
    simpa only [deserializeRLWECtVecFixed, Negacyclic.coeffs_ofCoeffs] using hc
  · have hc := hcoord r ⟨d + t.val, by omega⟩
    have hge : ¬ (d + t.val < d) := by omega
    have hsub : d + t.val - d = t.val := by omega
    simp only [rlweCtVecToMatrix, hge, ↓reduceDIte, hsub, Fin.eta,
      ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans hQ), ZMod.natCast_zmod_val] at hc
    simpa only [deserializeRLWECtVecFixed, Negacyclic.coeffs_ofCoeffs] using hc

private theorem rowVec_ofBinary_take_drop {k w : ℕ} (v : Fin k → ZMod (2 ^ w)) (rest : List Bool) :
    Cslib.Matrix.ofBinary 1 k w
        ((Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v) ++ rest).take (k * w)) 0 =
        v ∧
      (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v) ++ rest).drop (k * w) =
        rest := by
  have hlen : (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v)).length = k * w := by
    simpa only [Nat.one_mul] using
      Cslib.Matrix.length_toBinary (_root_.Matrix.of fun _ : Fin 1 => v)
  refine ⟨?_, List.drop_left' hlen⟩
  rw [List.take_left' hlen]
  exact congrArg (fun M => M 0)
    (Cslib.Matrix.ofBinary_toBinary (_root_.Matrix.of fun _ : Fin 1 => v))

/-- Total fixed-width binary deserializer for a `HintlessQuery P`, matching
`serializeHintlessQueryFixed`. -/
@[expose] def deserializeHintlessQueryFixed (P : HintlessPIRParams) (word : List Bool) :
    HintlessQuery P where
  qVec := Cslib.Matrix.ofBinary 1 P.c P.w (word.take (P.c * P.w)) 0
  ctS := deserializeRLWECtVecFixed P.n P.d P.Q (word.drop (P.c * P.w))

/-- Exact round-trip for fixed-width HintlessPIR query serialization under `[NeZero P.Q]`. -/
@[simp] theorem deserializeHintlessQueryFixed_serialize {P : HintlessPIRParams} [NeZero P.Q]
    (q : HintlessQuery P) :
    deserializeHintlessQueryFixed P (serializeHintlessQueryFixed q) = q := by
  rcases q with ⟨qVec, ctS⟩
  have h := rowVec_ofBinary_take_drop qVec (serializeRLWECtVecFixed ctS)
  simp only [deserializeHintlessQueryFixed, serializeHintlessQueryFixed, h.1, h.2,
    deserializeRLWECtVecFixed_serialize]

/-- Total fixed-width binary deserializer for a `HintlessAnswer P`, matching
`serializeHintlessAnswerFixed`. -/
@[expose] def deserializeHintlessAnswerFixed (P : HintlessPIRParams) (word : List Bool) :
    HintlessAnswer P where
  ans := Cslib.Matrix.ofBinary 1 P.r P.w (word.take (P.r * P.w)) 0
  ctH := deserializeRLWECtVecFixed P.numBlocks P.d P.Q (word.drop (P.r * P.w))

/-- Exact round-trip for fixed-width HintlessPIR answer serialization under `[NeZero P.Q]`. -/
@[simp] theorem deserializeHintlessAnswerFixed_serialize {P : HintlessPIRParams} [NeZero P.Q]
    (a : HintlessAnswer P) :
    deserializeHintlessAnswerFixed P (serializeHintlessAnswerFixed a) = a := by
  rcases a with ⟨ans, ctH⟩
  have h := rowVec_ofBinary_take_drop ans (serializeRLWECtVecFixed ctH)
  simp only [deserializeHintlessAnswerFixed, serializeHintlessAnswerFixed, h.1, h.2,
    deserializeRLWECtVecFixed_serialize]

/-- Exact unframed total HintlessPIR online communication in bits. -/
@[expose] def hintlessOnlineCommBits (P : HintlessPIRParams) : ℕ :=
  (P.r + P.c) * P.w + 2 * (P.n + P.numBlocks) * P.d * P.Q.size

/-- **Exact online communication of the unpacked direct-RLWE HintlessPIR variant**: SimplePIR's
server-side hint `H = D * A` has serialized length `r * n * w` bits (never sent to the client),
while this unpacked direct-RLWE variant's unframed fixed-width online upload (with full unseeded
`2 * n * d * Q.size`-bit `ctS` ciphertexts), download, and total communication equal
`hintlessUploadBits P`, `hintlessDownloadBits P`, and `hintlessOnlineCommBits P`. -/
theorem hintlessPIR_comm_bits (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B)) (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (q : HintlessQuery P) :
    (Cslib.Matrix.toBinary (simplePIRHint D A)).length = P.r * P.n * P.w ∧
      (serializeHintlessQueryFixed q).length = hintlessUploadBits P ∧
      (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length = hintlessDownloadBits P ∧
      (serializeHintlessQueryFixed q).length +
        (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length =
        hintlessOnlineCommBits P := by
  refine ⟨Cslib.Matrix.length_toBinary (simplePIRHint D A), ?_, ?_, ?_⟩
  · simp only [serializeHintlessQueryFixed, List.length_append, Cslib.Matrix.length_toBinary,
      length_serializeRLWECtVecFixed, hintlessUploadBits, one_mul]
  · simp only [serializeHintlessAnswerFixed, List.length_append, Cslib.Matrix.length_toBinary,
      length_serializeRLWECtVecFixed, hintlessDownloadBits, one_mul]
  · simp only [serializeHintlessQueryFixed, serializeHintlessAnswerFixed, List.length_append,
      Cslib.Matrix.length_toBinary, length_serializeRLWECtVecFixed, hintlessOnlineCommBits,
      one_mul]
    ring

/-- **Sublinear upper bound on `hintlessOnlineCommBits`**: since `numBlocks * d ≤ r + d`,
total online communication is at most `c * w + r * (w + 2 * Q.size) + 2 * (n + 1) * d * Q.size`
(growing as `O((r + c)(w + log Q) + n * d * log Q)` vs `r * c * B` database bits, retaining the
additive `2 * (n + 1) * d * Q.size` unpacked RLWE ciphertext term). -/
theorem hintlessOnlineCommBits_le (P : HintlessPIRParams) :
    hintlessOnlineCommBits P ≤
      P.c * P.w + P.r * (P.w + 2 * P.Q.size) + 2 * (P.n + 1) * P.d * P.Q.size := by
  have hblk : P.numBlocks * P.d ≤ P.r + P.d := by
    unfold HintlessPIRParams.numBlocks
    exact (Nat.div_mul_le_self (P.r + P.d - 1) P.d).trans (Nat.sub_le _ 1)
  have hmul : 2 * P.numBlocks * P.d * P.Q.size ≤ 2 * (P.r + P.d) * P.Q.size := by
    have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right P.Q.size hblk)
    linarith
  unfold hintlessOnlineCommBits
  linarith

/-- **Sublinear zero-hint communication separation against single-server IT-PIR**: in the explicit
parameter regime `3 * w ≤ r * B`, `3 * (w + 2 * Q.size) ≤ c * B`, and
`3 * (2 * (n + 1) * d * Q.size) < r * c * B`, the unpacked direct-RLWE HintlessPIR variant's total
online communication is strictly smaller than `r * c * B` and hence strictly beats every perfectly
correct and perfectly private one-round single-server IT-PIR `IndexedScheme` over
`Fin r × Fin c × Fin B`. -/
theorem hintlessPIR_beats_itpir (P : HintlessPIRParams) {S R : Type} {QMsg A : S → Type}
    [Fintype S] [Unique S] [∀ s, Fintype (QMsg s)] [∀ s, Fintype (A s)]
    {P_pir : Protocols.PIR.IndexedScheme (Fin P.r × Fin P.c × Fin P.B) S R QMsg A}
    (hcorr : P_pir.IsCorrect) (hpriv : P_pir.IsPrivate)
    (hr : 3 * P.w ≤ P.r * P.B) (hc : 3 * (P.w + 2 * P.Q.size) ≤ P.c * P.B)
    (hnd : 3 * (2 * (P.n + 1) * P.d * P.Q.size) < P.r * P.c * P.B) :
    hintlessOnlineCommBits P < Protocols.PIR.indexedCommunication S QMsg A := by
  have hlt : hintlessOnlineCommBits P < P.r * P.c * P.B := by
    have h1 : 3 * (P.c * P.w) ≤ P.r * P.c * P.B := by nlinarith
    have h2 : 3 * (P.r * (P.w + 2 * P.Q.size)) ≤ P.r * P.c * P.B := by nlinarith
    have hle := hintlessOnlineCommBits_le P
    omega
  have hcard : Fintype.card (Fin P.r × Fin P.c × Fin P.B) = P.r * P.c * P.B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact hlt.trans_le (hcard ▸ P_pir.card_le_indexedCommunication hcorr hpriv)

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
