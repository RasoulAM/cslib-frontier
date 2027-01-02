/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING
public import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# ReInsPIRe (`t = 1`) Multi-Table Core: Asymmetric Switching, Protocol & Wire Codecs

Original 1D (`t = 1`) multi-table ReInsPIRe single-server cPIR core over
`Negacyclic (ZMod q) (2 ^ m)` using InspiRING 2-KSK ring packing (`Cslib.Crypto.RLWE.InspiRING`)
and asymmetric `(q_a, q_b)` modulus switching
(`CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch`: `AsymRLWECt`, `asymModSwitch`,
`asymModRescale`, with `asymModSwitch_eq_moduleLWEModulusSwitch` relating the symmetric case to
rank-`1` `moduleLWEModulusSwitch`):

1. **Parameters & `ZMod.modulusSwitch` decoding** (`ReInsPIReParams`,
   `modulusSwitch_scaled_add_eq`): parameter validity and exact recovery of `m : ZMod p` from
   `m.val * ⌊q / p⌋ + e`; the `q → (q_a, q_b) → q` rescaling bound
   `B_ms = err(q, q_b) + d * err(q, q_a) * B_s` is `asymModSwitch_phase_error_le`.
2. **Shared-KSK multi-table `t = 1` protocol, query switching & exact correctness**
   (`reinspireQuery`, `ReInsPIReUploadWire`, `reinspireSwitchUpload`, `reinspireRescaleUpload`,
   `reinspireBlockMasks`, `reinspireBlockBodies`, `reinspireAnswer`, `reinspireDecode`,
   `reinspireBlock_slot_phase`, `reinspireQuery_slot_phase`, `reinspireDecode_postPack_of_phase`,
   `reinspireDecode_answer_of_slot_phase`, `abs_rowError_le`, `reinspire_correct`): shares 1
   InspiRING 2-KSK bundle across `P` tables `N : Fin P → ℕ` of record width `W`, switches query
   bodies `q → q_req → q` (adding `B_req = asymModSwitchCoordErr q q_req` to per-row error), packs
   `P * W` slots across `⌈(P * W) / d⌉` response ciphertexts, and recovers every target row
   `D c (idx c)` via `ZMod.modulusSwitch prm.p` whenever
   `2 * p * (N_max * (p - 1) * (B_e + B_req) + B_pack + B_ms) + 2 * (p - 1) * (q % p) < q`.
3. **Fixed-width CRS-model wire serialization & exact bit accounting** (`encodeReInsPIReUpload`,
   `encodeReInsPIReUpload_eq`, `decodeReInsPIReUpload`, `decodeReInsPIReUpload_encode`,
   `decodeReInsPIReUpload_eq_some_iff`, `length_encodeReInsPIReUpload`, `encodeReInsPIReDownload`,
   `encodeReInsPIReDownload_eq`, `decodeReInsPIReDownload`, `decodeReInsPIReDownload_encode`,
   `decodeReInsPIReDownload_eq_some_iff`, `length_encodeReInsPIReDownload`,
   `reinspire_communication_bits_eq`): uses `BitString.lowBits` / `BitString.lsbValue` for strict
   canonical fixed-width serialization, exact wire-length and `< M` residue validation, and exact
   CRS-model bit counts `2 * ℓ * 2 * d * clog 2 q + totalRows * clog 2 q_req` (upload, omitting
   CRS-derived masks `a`) and `⌈P * W / d⌉ * d * (clog 2 q_a + clog 2 q_b)` (download).

## Scope and modeling boundaries

* **CRS-model upload wire & query switching**: `reinspireSwitchUpload` / `reinspireRescaleUpload`
  switch online query bodies `q → q_req → q` (with rounding error `asymModSwitchCoordErr q q_req`
  included in `reinspire_correct`), and `encodeReInsPIReUpload` serializes the CRS-model upload
  wire (1 shared 2-KSK bundle plus `totalRows` switched bodies, omitting CRS-derived masks `a`).
  `Valid` requires non-degenerate compressing moduli `1 < p` and `1 < q_a, q_b, q_req ≤ q` (so
  `3 ≤ q` and every wire field has positive bit width). Query privacy and `PartitionedCPIR`
  composition live in `ReInsPIRe.Security` (where `q_req = q`).
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## References

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped BigOperators

/-! ## Section 1: Parameters and `ZMod.modulusSwitch` Decoding -/

/-- Parameter bundle for `t = 1` multi-table ReInsPIRe over `Negacyclic (ZMod q) (2 ^ m)`. -/
structure ReInsPIReParams where
  /-- Ring degree exponent `m` (`d = 2 ^ m`, `1 ≤ m`). -/
  m : ℕ
  /-- Odd ciphertext modulus `q`. -/
  q : ℕ
  /-- Plaintext modulus `p` (`1 < p`). -/
  p : ℕ
  /-- Base-`2^b_dec` gadget bit-width for InspiRING key-switching. -/
  bDec : ℕ
  /-- Gadget length `ℓ` (`q ≤ 2 ^ (ℓ * b_dec)`). -/
  ℓ : ℕ
  /-- Response modulus-switch modulus `q_a` for `A` (`1 < q_a ≤ q`). -/
  qA : ℕ
  /-- Response modulus-switch modulus `q_b` for `B` (`1 < q_b ≤ q`). -/
  qB : ℕ
  /-- Query wire modulus `q_req` (`1 < q_req ≤ q`), active in `reinspire_correct` and online
  upload wire accounting. -/
  qReq : ℕ
  /-- Number of color partitions `P`. -/
  P : ℕ
  /-- Per-partition table height `N c` (`c : Fin P`). -/
  N : Fin P → ℕ
  /-- Number of `ZMod p` symbols per record. -/
  W : ℕ

namespace ReInsPIReParams

/-- Negacyclic ring degree `d = 2 ^ m`. -/
abbrev d (prm : ReInsPIReParams) : ℕ := 2 ^ prm.m

/-- Plaintext scaling factor `Δ = ⌊q / p⌋`. -/
@[expose] def delta (prm : ReInsPIReParams) : ℕ := prm.q / prm.p

/-- Number of packed RLWE response ciphertexts `⌈(P * W) / d⌉ = (P * W + d - 1) / d`. -/
@[expose] def numBlocks (prm : ReInsPIReParams) : ℕ := (prm.P * prm.W + prm.d - 1) / prm.d

/-- Total rows `∑ c, N c` across all `P` color partitions (sum of table heights). -/
@[expose] def totalRows (prm : ReInsPIReParams) : ℕ := ∑ c : Fin prm.P, prm.N c

/-- Maximum partition height `max_c N c`. -/
@[expose] def maxHeight (prm : ReInsPIReParams) : ℕ := Finset.univ.sup prm.N

/-- Well-formedness side conditions for `ReInsPIReParams` correctness and non-degenerate wire
sizing (`1 < p` and compressing moduli `1 < q_a, q_b, q_req ≤ q`, implying `3 ≤ q`). -/
structure Valid (prm : ReInsPIReParams) : Prop where
  /-- Ring degree exponent `m ≥ 1` (`d = 2^m ≥ 2`). -/
  mPos : 1 ≤ prm.m
  /-- Odd ciphertext modulus `q`. -/
  qOdd : Odd prm.q
  /-- Non-degenerate plaintext modulus `1 < p`. -/
  pGtOne : 1 < prm.p
  /-- Gadget covers `[0, q - 1]`. -/
  qDecomp : prm.q ≤ 2 ^ (prm.ℓ * prm.bDec)
  /-- Non-degenerate response mask modulus `1 < q_a`. -/
  qAGtOne : 1 < prm.qA
  /-- Response mask modulus does not exceed `q`. -/
  qALeQ : prm.qA ≤ prm.q
  /-- Non-degenerate response body modulus `1 < q_b`. -/
  qBGtOne : 1 < prm.qB
  /-- Response body modulus does not exceed `q`. -/
  qBLeQ : prm.qB ≤ prm.q
  /-- Non-degenerate query wire body modulus `1 < q_req`. -/
  qReqGtOne : 1 < prm.qReq
  /-- Query wire body modulus does not exceed `q`. -/
  qReqLeQ : prm.qReq ≤ prm.q

/-- Positive plaintext modulus derived from `Valid.pGtOne`. -/
theorem Valid.pPos {prm : ReInsPIReParams} (h : prm.Valid) : 0 < prm.p :=
  Nat.zero_lt_of_lt h.pGtOne

/-- Positive response mask modulus derived from `Valid.qAGtOne`. -/
theorem Valid.qAPos {prm : ReInsPIReParams} (h : prm.Valid) : 0 < prm.qA :=
  Nat.zero_lt_of_lt h.qAGtOne

/-- Positive response body modulus derived from `Valid.qBGtOne`. -/
theorem Valid.qBPos {prm : ReInsPIReParams} (h : prm.Valid) : 0 < prm.qB :=
  Nat.zero_lt_of_lt h.qBGtOne

/-- Positive query wire body modulus derived from `Valid.qReqGtOne`. -/
theorem Valid.qReqPos {prm : ReInsPIReParams} (h : prm.Valid) : 0 < prm.qReq :=
  Nat.zero_lt_of_lt h.qReqGtOne

theorem Valid.neZero_q {prm : ReInsPIReParams} (h : prm.Valid) : NeZero prm.q :=
  ⟨by rcases h.qOdd with ⟨k, hk⟩; omega⟩

theorem Valid.neZero_p {prm : ReInsPIReParams} (h : prm.Valid) : NeZero prm.p :=
  ⟨h.pPos.ne'⟩

theorem Valid.neZero_qReq {prm : ReInsPIReParams} (h : prm.Valid) : NeZero prm.qReq :=
  ⟨h.qReqPos.ne'⟩

theorem height_le_maxHeight (prm : ReInsPIReParams) (c : Fin prm.P) : prm.N c ≤ prm.maxHeight :=
  Finset.le_sup (f := prm.N) (Finset.mem_univ c)

end ReInsPIReParams

/-- Symmetric specialization: `asymModSwitch q' q'` agrees with rank-1 `moduleLWEModulusSwitch`. -/
theorem asymModSwitch_eq_moduleLWEModulusSwitch {d q : ℕ} (q' : ℕ) (ct : Ciphertext d q) :
    let mct : ModuleLWECiphertext 1 d q := (fun _ => ct.mask.coeffs, ct.body.coeffs)
    (asymModSwitch q' q' ct).mask.coeffs = (moduleLWEModulusSwitch q' mct).1 0 ∧
      (asymModSwitch q' q' ct).body.coeffs = (moduleLWEModulusSwitch q' mct).2 :=
  ⟨funext fun i => by simp only [asymModSwitch_mask, polyModSwitch_coeffs, moduleLWEModulusSwitch],
    funext fun i => by simp only [asymModSwitch_body, polyModSwitch_coeffs, moduleLWEModulusSwitch]⟩

/-- Exact `ZMod.modulusSwitch` recovery of `m : ZMod p` from `m.val * ⌊q / p⌋ + e (mod q)`
under `2 * p * e.natAbs + 2 * (p - 1) * (q % p) < q`. -/
theorem modulusSwitch_scaled_add_eq {q p : ℕ} [NeZero p] (m : ZMod p) (e : ℤ)
    (he : 2 * p * e.natAbs + 2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p (((m.val : ℤ) * (q / p : ℕ) + e : ℤ) : ZMod q) = m := by
  have hq : q ≠ 0 := by omega
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  let x : ℚ := (p : ℚ) / q * ((m.val : ℤ) * (q / p : ℕ) + e)
  have hdiv : (p : ℚ) * (q / p : ℕ) - q = -((q % p : ℕ) : ℚ) := by
    have h := (Nat.div_add_mod q p)
    have hq_rat : (p : ℚ) * (q / p : ℕ) + ((q % p : ℕ) : ℚ) = q := by exact_mod_cast h
    linarith
  have hdiff : x - (m.val : ℚ) = (p : ℚ) / q * e - (m.val : ℚ) * ((q % p : ℕ) : ℚ) / q := by
    dsimp only [x]
    calc
      (p : ℚ) / q * ((m.val : ℚ) * (q / p : ℕ) + e) - (m.val : ℚ)
          = (m.val : ℚ) * ((p : ℚ) * (q / p : ℕ) - q) / q + (p : ℚ) / q * e := by
            field_simp [hq_pos.ne']; ring
      _ = (p : ℚ) / q * e - (m.val : ℚ) * ((q % p : ℕ) : ℚ) / q := by rw [hdiv]; ring
  have hbound : |x - (m.val : ℚ)| < 1 / 2 := by
    have h1 : |x - (m.val : ℚ)| ≤ (p : ℚ) / q * |(e : ℚ)| +
        (m.val : ℚ) * ((q % p : ℕ) : ℚ) / q := by
      rw [hdiff]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (p : ℚ) / q),
        abs_of_nonneg (by positivity : (0 : ℚ) ≤ (m.val : ℚ) * ((q % p : ℕ) : ℚ) / q)]
    have hval : (m.val : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt m)
    have heq : |(e : ℚ)| = (e.natAbs : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h2 : (p : ℚ) / q * |(e : ℚ)| + (m.val : ℚ) * ((q % p : ℕ) : ℚ) / q ≤
        ((p : ℚ) * (e.natAbs : ℚ) + ((p - 1 : ℕ) : ℚ) * ((q % p : ℕ) : ℚ)) / q := by
      rw [heq, div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hval (by positivity))) hq_pos.le
    have hbudget : 2 * (p : ℚ) * (e.natAbs : ℚ) + 2 * ((p - 1 : ℕ) : ℚ) * ((q % p : ℕ) : ℚ) < q :=
      by exact_mod_cast he
    have h3 : ((p : ℚ) * (e.natAbs : ℚ) + ((p - 1 : ℕ) : ℚ) * ((q % p : ℕ) : ℚ)) / q < 1 / 2 := by
      rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℚ) < 2)]; linarith
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hround : round x = (m.val : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    rcases abs_lt.mp hbound with ⟨hlo, hhi⟩
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [ZMod.modulusSwitch_intCast hq]
  have hx_eq : (p : ℚ) / q * (((m.val : ℤ) * (q / p : ℕ) + e : ℤ) : ℚ) = x := by
    dsimp only [x]; push_cast; rfl
  rw [hx_eq, hround, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Exact rounding of `m.val * ⌊q / p⌋ + e_row + e_mid + e_ms (mod q)` from three separately
bounded integer noise terms. -/
private theorem modulusSwitch_scaled_add_three_eq {q p : ℕ} [NeZero p] (m : ZMod p)
    (e_row e_mid e_ms : ℤ) {B_row B_mid B_ms : ℕ} (hr : |e_row| ≤ B_row) (hmid : |e_mid| ≤ B_mid)
    (hms : |e_ms| ≤ B_ms) (hnoise : 2 * p * (B_row + B_mid + B_ms) + 2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p ((((m.val : ℤ) * (q / p : ℕ) + e_row : ℤ) : ZMod q) + (e_mid : ZMod q) +
      (e_ms : ZMod q)) = m := by
  have hnatAbs : (e_row + e_mid + e_ms).natAbs ≤ B_row + B_mid + B_ms := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    have h1 := abs_add_le (e_row + e_mid) e_ms
    have h2 := abs_add_le e_row e_mid
    push_cast
    linarith
  rw [show (((m.val : ℤ) * (q / p : ℕ) + e_row : ℤ) : ZMod q) + (e_mid : ZMod q) +
      (e_ms : ZMod q) = (((m.val : ℤ) * (q / p : ℕ) + (e_row + e_mid + e_ms) : ℤ) : ZMod q) by
    push_cast
    ring]
  exact modulusSwitch_scaled_add_eq m _ (by have := Nat.mul_le_mul_left (2 * p) hnatAbs; omega)

/-! ## Section 2: Multi-Table ReInsPIRe (`t = 1`) Protocol & Exact Correctness -/

/-- `P`-partition database: color `c : Fin P` holds an `N c × W` table over `ZMod p`. -/
abbrev ReInsPIReDB (prm : ReInsPIReParams) : Type :=
  PartitionedDB prm.P (fun c => Fin (prm.N c)) (Fin prm.W → ZMod prm.p)

/-- Online ReInsPIRe (`t = 1`) query: 1 shared InspiRING 2-KSK bundle plus per-partition bodies. -/
@[ext]
structure ReInsPIReQuery (prm : ReInsPIReParams) where
  /-- Shared 2-KSK InspiRING key bundle `(ksk5, kskNeg)` for packing all `P` tables. -/
  kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ
  /-- Per-partition encrypted selector bodies `b_c : Fin (N c) → ZMod q`. -/
  bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q

/-- Online CRS-model upload payload: 1 shared 2-KSK bundle over `ZMod q` plus `(∑ c, N c)`
modulus-switched bodies over `ZMod q_req` (CRS-derived masks `a` are omitted). -/
@[ext]
structure ReInsPIReUploadWire (prm : ReInsPIReParams) where
  /-- Shared 2-KSK key bundle over `ZMod q`. -/
  kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ
  /-- Per-partition online query bodies over `ZMod q_req`. -/
  bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.qReq

/-- Client-side `q → q_req` query-body modulus switching from `ReInsPIReQuery` to
`ReInsPIReUploadWire`. -/
@[expose] def reinspireSwitchUpload (prm : ReInsPIReParams) (qry : ReInsPIReQuery prm) :
    ReInsPIReUploadWire prm where
  kb := qry.kb
  bodies c r := ZMod.modulusSwitch prm.qReq (qry.bodies c r)

/-- Server-side `q_req → q` query-body rescaling from `ReInsPIReUploadWire` back to
`ReInsPIReQuery`. -/
@[expose] def reinspireRescaleUpload (prm : ReInsPIReParams) (u : ReInsPIReUploadWire prm) :
    ReInsPIReQuery prm where
  kb := u.kb
  bodies c r := ZMod.modulusSwitch prm.q (u.bodies c r)

private theorem modulusSwitch_roundTrip_err {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (x : ZMod q) :
    ∃ δ : ℤ, |δ| ≤ asymModSwitchCoordErr q q' ∧
      ZMod.modulusSwitch q (ZMod.modulusSwitch q' x) = x + (δ : ZMod q) := by
  let ct : Ciphertext 1 q := ⟨0, Negacyclic.ofCoeffs fun _ => x⟩
  obtain ⟨hph, hbd⟩ := asymModSwitch_phase_error_le (d := 1) (q := q) (qA := q) (qB := q')
    (B_s := 0) hq hq hq' 0 (fun _ => by simp) ct
  refine ⟨(asymModSwitchPhaseError q q' 0 ct).coeffs 0, ?_, ?_⟩
  · simpa [asymModSwitchNoiseBound] using hbd 0
  · have h0 := congrArg (fun p : Negacyclic (ZMod q) 1 => p.coeffs 0) hph
    simpa [ct, Ciphertext.phase, asymModRescale_body, asymModSwitch_body, polyModSwitch_coeffs,
      castPoly, map_zero, mul_zero, sub_zero, coeffs_mapPoly] using h0

/-- When `q_req = q` and `0 < q`, query-body switching and rescaling is the identity. -/
theorem reinspireRescaleUpload_switchUpload_of_eq (prm : ReInsPIReParams) (hq : 0 < prm.q)
    (heq : prm.qReq = prm.q) (qry : ReInsPIReQuery prm) :
    reinspireRescaleUpload prm (reinspireSwitchUpload prm qry) = qry := by
  refine ReInsPIReQuery.ext rfl (funext₂ fun c r => ?_)
  obtain ⟨δ, hδ, hrt⟩ := modulusSwitch_roundTrip_err hq (heq ▸ hq) (qry.bodies c r)
  have hδ0 : δ = 0 := by
    have : asymModSwitchCoordErr prm.q prm.qReq = 0 := by simp [asymModSwitchCoordErr, heq]
    rw [this] at hδ
    exact abs_nonpos_iff.mp (by simpa using hδ)
  simpa [reinspireRescaleUpload, reinspireSwitchUpload, hδ0] using hrt

/-- One-hot ReInsPIRe (`t = 1`) query for batch index `idx : (c : Fin P) → Fin (N c)`. -/
def reinspireQuery (prm : ReInsPIReParams)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) : ReInsPIReQuery prm where
  kb := kb
  bodies c r :=
    a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) + if r = idx c then (prm.delta : ZMod prm.q) else 0

/-- Unfolding equation for `reinspireQuery`. -/
theorem reinspireQuery_eq (prm : ReInsPIReParams)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) :
    reinspireQuery prm s kb a e idx =
      { kb := kb
        bodies := fun c r =>
          a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) +
            if r = idx c then (prm.delta : ZMod prm.q) else 0 } := by rfl

private def reinspireHintMask (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (c : Fin prm.P) (w : Fin prm.W) : Fin prm.d → ZMod prm.q :=
  fun j => ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * a c r j

private def reinspireRowInner (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q)
    (c : Fin prm.P) (w : Fin prm.W) : ZMod prm.q :=
  ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * bodies c r

private def reinspireSlotVal {β : Type*} (prm : ReInsPIReParams)
    (f : (c : Fin prm.P) → Fin prm.W → β) (zero : β)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) : β :=
  if h : blk.val * prm.d + j.val < prm.P * prm.W then
    have hW : 0 < prm.W := by
      by_contra h0
      simp [Nat.eq_zero_of_not_pos h0] at h
    f ⟨(blk.val * prm.d + j.val) / prm.W, Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
      ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
  else zero

/-- Cross-table packed offline hint masks for block `blk : Fin numBlocks` and slot `j : Fin d`. -/
def reinspireBlockMasks (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) : Fin prm.d → ZMod prm.q :=
  reinspireSlotVal prm (reinspireHintMask prm D a) 0 blk j

/-- Cross-table packed online inner-product bodies for block `blk` and slot `j`. -/
def reinspireBlockBodies (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) : ZMod prm.q :=
  reinspireSlotVal prm (reinspireRowInner prm D bodies) 0 blk j

/-- Unfolding equation for `reinspireBlockMasks`. -/
theorem reinspireBlockMasks_apply (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) :
    reinspireBlockMasks prm D a blk j =
      if h : blk.val * prm.d + j.val < prm.P * prm.W then
        have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
        let c : Fin prm.P := ⟨(blk.val * prm.d + j.val) / prm.W,
          Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
        let w : Fin prm.W := ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
        fun l => ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * a c r l
      else 0 := by rfl

/-- Unfolding equation for `reinspireBlockBodies`. -/
theorem reinspireBlockBodies_apply (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) :
    reinspireBlockBodies prm D bodies blk j =
      if h : blk.val * prm.d + j.val < prm.P * prm.W then
        have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
        let c : Fin prm.P := ⟨(blk.val * prm.d + j.val) / prm.W,
          Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
        let w : Fin prm.W := ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
        ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * bodies c r
      else 0 := by rfl

/-- **ReInsPIRe (`t = 1`) server answer**: row inner products + InspiRING packing +
`asymModSwitch qA qB`. -/
def reinspireAnswer (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB :=
  fun blk => asymModSwitch prm.qA prm.qB
    (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
      (reinspireBlockBodies prm D qry.bodies blk))

/-- Unfolding equation for `reinspireAnswer`. -/
theorem reinspireAnswer_apply (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) (blk : Fin prm.numBlocks) :
    reinspireAnswer prm D a qry blk = asymModSwitch prm.qA prm.qB
      (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
        (reinspireBlockBodies prm D qry.bodies blk)) := by rfl

/-- Linear slot `c * W + w` always maps to a valid block `< numBlocks`. -/
theorem linearSlot_div_d_lt_numBlocks (prm : ReInsPIReParams) (c : Fin prm.P) (w : Fin prm.W) :
    (c.val * prm.W + w.val) / prm.d < prm.numBlocks := by
  have hd : 0 < prm.d := Nat.two_pow_pos prm.m
  have hlin : c.val * prm.W + w.val < prm.P * prm.W := by
    have := Nat.mul_le_mul_right prm.W c.isLt; rw [Nat.succ_mul] at this; omega
  rw [ReInsPIReParams.numBlocks, Nat.div_lt_iff_lt_mul hd]
  have hmod := Nat.div_add_mod (prm.P * prm.W + prm.d - 1) prm.d
  have hrm := Nat.mod_lt (prm.P * prm.W + prm.d - 1) hd; rw [mul_comm] at hmod; omega

/-- **ReInsPIRe (`t = 1`) client decode**: rescales back to `ZMod q`, evaluates `Ciphertext.phase`,
unpacks `(c, w)`, and rounds to `ZMod p` via `ZMod.modulusSwitch prm.p`. -/
def reinspireDecode (prm : ReInsPIReParams) (s : Negacyclic (ZMod prm.q) prm.d)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    (c : Fin prm.P) → Fin prm.W → ZMod prm.p := fun c w =>
  let lin := c.val * prm.W + w.val
  let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
  ZMod.modulusSwitch prm.p (((asymModRescale prm.q (ans blk)).phase s).coeffs j)

/-- Unfolding equation for `reinspireDecode`. -/
theorem reinspireDecode_apply (prm : ReInsPIReParams) (s : Negacyclic (ZMod prm.q) prm.d)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB)
    (c : Fin prm.P) (w : Fin prm.W) :
    reinspireDecode prm s ans c w =
      let lin := c.val * prm.W + w.val
      let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
      let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
      ZMod.modulusSwitch prm.p (((asymModRescale prm.q (ans blk)).phase s).coeffs j) := by rfl

/-- Row-error bound: the `D`-weighted sum of per-row query errors at `(c, w)` has absolute value at
most `N_max * (p - 1) * B_e`. -/
theorem abs_rowError_le (prm : ReInsPIReParams) [NeZero prm.p] (D : ReInsPIReDB prm)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) {B_e : ℕ} (he : ∀ c r, |e c r| ≤ B_e)
    (c : Fin prm.P) (w : Fin prm.W) :
    |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r| ≤
      (prm.maxHeight * (prm.p - 1) * B_e : ℕ) := by
  have h1 : |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r| ≤
      (prm.N c * (prm.p - 1) * B_e : ℕ) :=
    calc |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r|
        ≤ ∑ r : Fin (prm.N c), |((D c r w).val : ℤ) * e c r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (prm.N c), (((prm.p - 1 : ℕ) : ℤ) * (B_e : ℤ)) :=
          Finset.sum_le_sum fun r _ => by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt _))) (he c r)
              (abs_nonneg _) (Int.natCast_nonneg _)
      _ = (prm.N c * (prm.p - 1) * B_e : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  exact h1.trans (Int.ofNat_le.mpr
    (Nat.mul_le_mul_right B_e (Nat.mul_le_mul_right (prm.p - 1) (prm.height_le_maxHeight c))))

private theorem reinspireSlotVal_lin {β : Type*} (prm : ReInsPIReParams)
    (f : (c : Fin prm.P) → Fin prm.W → β) (zero : β) (c : Fin prm.P) (w : Fin prm.W) :
    let lin := c.val * prm.W + w.val
    let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
    let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
    reinspireSlotVal prm f zero blk j = f c w := by
  dsimp only [reinspireSlotVal]
  have hslot : (c.val * prm.W + w.val) / prm.d * prm.d +
      (c.val * prm.W + w.val) % prm.d = c.val * prm.W + w.val := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hlin_lt : c.val * prm.W + w.val < prm.P * prm.W := by
    have := Nat.mul_le_mul_right prm.W c.isLt
    rw [Nat.succ_mul] at this
    omega
  have hc_div : (c.val * prm.W + w.val) / prm.W = c.val := by
    rw [show c.val * prm.W + w.val = w.val + prm.W * c.val by ring,
      Nat.add_mul_div_left _ _ w.pos, Nat.div_eq_of_lt w.isLt, zero_add]
  have hw_mod : (c.val * prm.W + w.val) % prm.W = w.val := by
    rw [show c.val * prm.W + w.val = w.val + prm.W * c.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
  simp only [hslot, hlin_lt, ↓reduceDIte]
  exact congr (congrArg f (Fin.ext hc_div)) (Fin.ext hw_mod)

/-- **Packed slot phase**: at the linear slot of `(c, w)`, the packed body minus the packed mask
applied to `s` is the `D`-weighted combination of the per-row phases
`bodies c r - a c r ⬝ᵥ s.coeffs`, for arbitrary query bodies. -/
theorem reinspireBlock_slot_phase (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q)
    (s : Negacyclic (ZMod prm.q) prm.d) (c : Fin prm.P) (w : Fin prm.W) :
    let lin := c.val * prm.W + w.val
    let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
    let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
    reinspireBlockBodies prm D bodies blk j - reinspireBlockMasks prm D a blk j ⬝ᵥ s.coeffs =
      ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * (bodies c r - a c r ⬝ᵥ s.coeffs) := by
  dsimp only [reinspireBlockBodies, reinspireBlockMasks]
  rw [reinspireSlotVal_lin, reinspireSlotVal_lin]
  have hmask : reinspireHintMask prm D a c w ⬝ᵥ s.coeffs =
      ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs) := by
    simp only [reinspireHintMask, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hmask, reinspireRowInner, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- **One-hot packed slot phase**: at the linear slot of `(c, w)`, the packed phase of the
one-hot ReInsPIRe query is `(D c (idx c) w).val * Δ` plus the `D`-weighted row error. -/
theorem reinspireQuery_slot_phase (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (idx : (c : Fin prm.P) → Fin (prm.N c))
    (c : Fin prm.P) (w : Fin prm.W) :
    let lin := c.val * prm.W + w.val
    let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
    let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
    reinspireBlockBodies prm D (reinspireQuery prm s kb a e idx).bodies blk j -
        reinspireBlockMasks prm D a blk j ⬝ᵥ s.coeffs =
      (((D c (idx c) w).val : ℤ) * (prm.delta : ℕ) +
        ∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r : ℤ) := by
  dsimp only
  rw [reinspireBlock_slot_phase]
  simp only [reinspireQuery_eq, add_assoc, add_sub_cancel_left, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  ring

/-- Generic post-pack slot decoding: any RLWE ciphertext `ct` whose phase at coefficient `j`
equals `m.val * Δ + E₁ + E₂` with `|E₁| ≤ B₁`, `|E₂| ≤ B₂`, and
`2 * p * (B₁ + B₂ + B_ms) + 2 * (p - 1) * (q % p) < q` modulus-switches after asymmetric
`(qA, qB)` switching and rescaling back to `m`. -/
theorem reinspireDecode_postPack_of_phase (prm : ReInsPIReParams) (hval : prm.Valid)
    (B_s B₁ B₂ : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext prm.d prm.q) (j : Fin prm.d) (m : ZMod prm.p) (E₁ E₂ : ℤ)
    (hE₁ : |E₁| ≤ B₁) (hE₂ : |E₂| ≤ B₂)
    (hphase : (ct.phase (castPoly (q := prm.q) s_int)).coeffs j =
      (((m.val : ℤ) * (prm.delta : ℕ) + E₁ : ℤ) : ZMod prm.q) + (E₂ : ZMod prm.q))
    (hnoise : 2 * prm.p * (B₁ + B₂ + asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s) +
      2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    ZMod.modulusSwitch prm.p (((asymModRescale prm.q (asymModSwitch prm.qA prm.qB ct)).phase
      (castPoly (q := prm.q) s_int)).coeffs j) = m := by
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  obtain ⟨hms_ph, hms_bd⟩ := asymModSwitch_phase_error_le (qA := prm.qA) (qB := prm.qB)
    (NeZero.pos prm.q) hval.qAPos hval.qBPos s_int hs ct
  rw [hms_ph]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom]
  rw [hphase]
  exact modulusSwitch_scaled_add_three_eq m E₁ E₂ _ hE₁ hE₂ (hms_bd j) hnoise

/-- Generic packed-answer decoding: if the packed phase at the linear slot of `(c, w)` is
`m.val * Δ + E` with `|E| ≤ B_E`, `reinspireDecode` returns `m` under
`2 * p * (B_E + B_pack + B_ms) + 2 * (p - 1) * (q % p) < q`. -/
theorem reinspireDecode_answer_of_slot_phase (prm : ReInsPIReParams) (hval : prm.Valid)
    (B_s B_ksk B_E : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) qry.kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (c : Fin prm.P) (w : Fin prm.W) (m : ZMod prm.p) (E : ℤ) (hE : |E| ≤ B_E)
    (hslot :
      let lin := c.val * prm.W + w.val
      let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
      let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
      reinspireBlockBodies prm D qry.bodies blk j -
          reinspireBlockMasks prm D a blk j ⬝ᵥ (castPoly (q := prm.q) s_int).coeffs =
        (((m.val : ℤ) * (prm.delta : ℕ) + E : ℤ) : ZMod prm.q))
    (hnoise : 2 * prm.p * (B_E + InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk +
      asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    reinspireDecode prm (castPoly (q := prm.q) s_int) (reinspireAnswer prm D a qry) c w = m := by
  let s := castPoly (q := prm.q) s_int
  rw [reinspireDecode_apply]
  dsimp only at hslot ⊢
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.two_pow_pos prm.m)⟩
  set packed := InspiRING.pack (InspiRING.preprocessPack prm.bDec
    (reinspireBlockMasks prm D a blk) qry.kb) (reinspireBlockBodies prm D qry.bodies blk)
  have hpack_ph := InspiRING.pack_phase hval.mPos hval.qOdd prm.bDec hval.qDecomp s qry.kb e5
    eNeg hkb (reinspireBlockMasks prm D a blk) (reinspireBlockBodies prm D qry.bodies blk)
  have hpack_bd := InspiRING.abs_packNoise_le hval.mPos prm.bDec
    (reinspireBlockMasks prm D a blk) qry.kb e5 eNeg he5 heNeg
  rw [reinspireAnswer_apply]
  refine reinspireDecode_postPack_of_phase prm hval B_s B_E
    (InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk) s_int hs packed j m E _ hE
    (hpack_bd j) ?_ hnoise
  rw [hpack_ph]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom]
  rw [hslot]

/-- **Exact multi-table ReInsPIRe (`t = 1`) correctness with `q → q_req → q` query-body switching**:
under valid parameters and
`2 * p * (N_max * (p - 1) * (B_e + B_req) + B_pack + B_ms) + 2 * (p - 1) * (q % p) < q` (where
`B_req = asymModSwitchCoordErr q q_req`), switching `reinspireQuery` to `ReInsPIReUploadWire`,
rescaling on the server, answering, and calling `reinspireDecode` returns the exact row
`D c (idx c)` for every color partition `c : Fin P`. -/
theorem reinspire_correct (prm : ReInsPIReParams) (hval : prm.Valid) (B_s B_ksk B_e : ℕ)
    (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : InspiRING.IsKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c))
    (hnoise :
      let B_req := asymModSwitchCoordErr prm.q prm.qReq
      let B_pack := InspiRING.packNoiseBound prm.m prm.bDec prm.ℓ B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * (B_e + B_req) + B_pack + B_ms) +
        2 * (prm.p - 1) * (prm.q % prm.p) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    let u := reinspireSwitchUpload prm (reinspireQuery prm s kb a e idx)
    reinspireDecode prm s (reinspireAnswer prm D a (reinspireRescaleUpload prm u)) =
      fun c => D c (idx c) := by
  let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.p := hval.neZero_p
  intro s u
  have hrt : ∀ c r, ∃ δ : ℤ, |δ| ≤ asymModSwitchCoordErr prm.q prm.qReq ∧
      (reinspireRescaleUpload prm u).bodies c r =
        (reinspireQuery prm s kb a e idx).bodies c r + (δ : ZMod prm.q) := fun c r =>
    modulusSwitch_roundTrip_err (NeZero.pos prm.q) hval.qReqPos _
  choose δ hδ_bd hδ_eq using hrt
  have hu_eq : reinspireRescaleUpload prm u =
      reinspireQuery prm s kb a (fun c r => e c r + δ c r) idx := by
    refine ReInsPIReQuery.ext rfl (funext₂ fun c r => ?_)
    rw [hδ_eq c r, reinspireQuery_eq, reinspireQuery_eq]
    dsimp only
    push_cast
    ring
  have he' : ∀ c r, |e c r + δ c r| ≤ (B_e + asymModSwitchCoordErr prm.q prm.qReq : ℕ) :=
    fun c r => by
      have h1 := he c r
      have h2 := hδ_bd c r
      push_cast
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [hu_eq]
  funext c w
  exact reinspireDecode_answer_of_slot_phase prm hval B_s B_ksk _ s_int hs D a _ e5 eNeg hkb he5
    heNeg c w (D c (idx c) w) _ (abs_rowError_le prm D _ he' c w)
    (reinspireQuery_slot_phase prm D s kb a _ idx c w) hnoise

/-! ## Section 3: Fixed-Width Wire Serialization & Exact Communication Accounting -/

private def encodeFixedZModVec {n M : ℕ} (v : Fin n → ZMod M) : List Bool :=
  (List.finRange n).flatMap fun i => BitString.lowBits (Nat.clog 2 M) (v i).val

@[simp] private theorem length_encodeFixedZModVec {n M : ℕ} (v : Fin n → ZMod M) :
    (encodeFixedZModVec v).length = n * Nat.clog 2 M := by
  simp [encodeFixedZModVec, List.length_flatMap]

private def decodeFixedZMod (M : ℕ) (bits : List Bool) : Option (ZMod M × List Bool) :=
  let w := Nat.clog 2 M
  let (chunk, rest) := bits.splitAt w
  if chunk.length = w then
    let v := BitString.lsbValue chunk
    if v < M then some ((v : ZMod M), rest) else none
  else none

private theorem decodeFixedZMod_eq_some_iff {M : ℕ} [NeZero M] (bits : List Bool)
    (x : ZMod M) (rem : List Bool) :
    decodeFixedZMod M bits = some (x, rem) ↔
      BitString.lowBits (Nat.clog 2 M) x.val ++ rem = bits := by
  simp only [decodeFixedZMod, List.splitAt_eq]
  constructor
  · intro h
    split_ifs at h with hlen hv
    · cases Option.some.inj h
      have hchunk := BitString.lowBits_lsbValue (bits.take (Nat.clog 2 M))
      rw [hlen] at hchunk
      rw [ZMod.val_natCast_of_lt hv, hchunk, List.take_append_drop]
  · rintro rfl
    have hlen : (BitString.lowBits (Nat.clog 2 M) x.val).length = Nat.clog 2 M :=
      BitString.length_lowBits _ _
    have hlt : x.val < 2 ^ Nat.clog 2 M :=
      lt_of_lt_of_le (ZMod.val_lt x) (Nat.le_pow_clog (by decide) M)
    rw [List.take_left' hlen, List.drop_left' hlen, hlen, BitString.lsbValue_lowBits hlt]
    simp [ZMod.val_lt x]

private def decodeStreamVec {α : Type*} (dec : List Bool → Option (α × List Bool)) :
    (n : ℕ) → List Bool → Option (List α × List Bool)
  | 0, bits => some ([], bits)
  | n + 1, bits =>
    (dec bits).bind fun ⟨a, rest⟩ =>
      (decodeStreamVec dec n rest).bind fun ⟨as, rem⟩ =>
        some (a :: as, rem)

private theorem decodeStreamVec_eq_some_iff {α : Type*} {enc : α → List Bool}
    {dec : List Bool → Option (α × List Bool)}
    (hdec : ∀ bits a rem, dec bits = some (a, rem) ↔ enc a ++ rem = bits) :
    ∀ (n : ℕ) (bits : List Bool) (as : List α) (rem : List Bool),
      decodeStreamVec dec n bits = some (as, rem) ↔
        as.length = n ∧ as.flatMap enc ++ rem = bits
  | 0, bits, as, rem => by
    cases as <;> simp [decodeStreamVec, eq_comm]
  | n + 1, bits, as, rem => by
    simp only [decodeStreamVec, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
      hdec, decodeStreamVec_eq_some_iff hdec n]
    constructor
    · rintro ⟨⟨a, rest⟩, hhead, ⟨bs, rem'⟩, ⟨hlen, htail⟩, rfl, rfl⟩
      exact ⟨by simp [hlen], by rw [List.flatMap_cons, List.append_assoc, htail, hhead]⟩
    · rintro ⟨hlen, hbits⟩
      cases as with
      | nil => simp at hlen
      | cons a bs =>
        refine ⟨(a, bs.flatMap enc ++ rem), ?_, (bs, rem), ⟨by simpa using hlen, rfl⟩, rfl, rfl⟩
        simpa [List.flatMap_cons, List.append_assoc] using hbits

private def decodeStreamFin {α : Type*} (dec : List Bool → Option (α × List Bool))
    (n : ℕ) (bits : List Bool) : Option ((Fin n → α) × List Bool) :=
  (decodeStreamVec dec n bits).bind fun ⟨as, rem⟩ =>
    if hlen : as.length = n then
      let arr := as.toArray
      some (fun i : Fin n => arr[i.val]'(by simp [arr, hlen]), rem)
    else none

private theorem decodeStreamFin_eq_some_iff {α : Type*} {enc : α → List Bool}
    {dec : List Bool → Option (α × List Bool)}
    (hdec : ∀ bits a rem, dec bits = some (a, rem) ↔ enc a ++ rem = bits)
    (n : ℕ) (bits : List Bool) (f : Fin n → α) (rem : List Bool) :
    decodeStreamFin dec n bits = some (f, rem) ↔
      (List.finRange n).flatMap (fun i => enc (f i)) ++ rem = bits := by
  have hflat : (List.ofFn f).flatMap enc = (List.finRange n).flatMap (fun i => enc (f i)) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
  simp only [decodeStreamFin, Option.bind_eq_some_iff, decodeStreamVec_eq_some_iff hdec]
  constructor
  · rintro ⟨⟨as, rem'⟩, ⟨hlen, hbits⟩, hsome⟩
    rw [dite_eq_left hlen, Option.some.injEq, Prod.mk.injEq] at hsome
    rcases hsome with ⟨hf, rfl⟩
    subst hf
    have has : List.ofFn (fun i : Fin n => as.toArray[i.val]'(by simp [hlen])) = as := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp
    rw [← hflat, has, hbits]
  · intro hbits
    refine ⟨(List.ofFn f, rem), ⟨List.length_ofFn, by rw [hflat, hbits]⟩, ?_⟩
    rw [dite_eq_left List.length_ofFn, Option.some.injEq, Prod.mk.injEq]
    exact ⟨funext fun i => by simp, rfl⟩

private def encodeFixedKeyBundle {d q ℓ : ℕ} (kb : InspiRING.KeyBundle d q ℓ) : List Bool :=
  (List.finRange 2).flatMap fun k => (List.finRange ℓ).flatMap fun j =>
    (List.finRange 2).flatMap fun c => encodeFixedZModVec (InspiRING.keyBundleArray kb k j c)

private theorem length_encodeFixedKeyBundle {d q ℓ : ℕ} (kb : InspiRING.KeyBundle d q ℓ) :
    (encodeFixedKeyBundle kb).length = 2 * ℓ * 2 * d * Nat.clog 2 q := by
  simp [encodeFixedKeyBundle, List.length_flatMap]
  ring

private def decodeFixedKeyBundleStream (d q ℓ : ℕ) (bits : List Bool) :
    Option (InspiRING.KeyBundle d q ℓ × List Bool) :=
  (decodeStreamFin
    (decodeStreamFin (decodeStreamFin (decodeStreamFin (decodeFixedZMod q) d) 2) ℓ) 2 bits).bind
    fun ⟨arr, rem⟩ => some ((InspiRING.keyBundleArrayEquiv d q ℓ).symm arr, rem)

private theorem decodeFixedKeyBundleStream_eq_some_iff {d q ℓ : ℕ} [NeZero q]
    (bits : List Bool) (kb : InspiRING.KeyBundle d q ℓ) (rem : List Bool) :
    decodeFixedKeyBundleStream d q ℓ bits = some (kb, rem) ↔
      encodeFixedKeyBundle kb ++ rem = bits := by
  have h1 := decodeStreamFin_eq_some_iff (decodeFixedZMod_eq_some_iff (M := q)) d
  have h2 := decodeStreamFin_eq_some_iff h1 2
  have h3 := decodeStreamFin_eq_some_iff h2 ℓ
  have h4 := decodeStreamFin_eq_some_iff h3 2
  simp only [decodeFixedKeyBundleStream, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨arr, rem'⟩, harr, rfl, rfl⟩
    have hkb := (h4 bits arr rem').mp harr
    have happ : InspiRING.keyBundleArray ((InspiRING.keyBundleArrayEquiv d q ℓ).symm arr) = arr :=
      (InspiRING.keyBundleArrayEquiv d q ℓ).apply_symm_apply arr
    simpa only [encodeFixedKeyBundle, encodeFixedZModVec, happ] using hkb
  · intro h
    refine ⟨(InspiRING.keyBundleArray kb, rem), (h4 bits _ rem).mpr h, ?_, rfl⟩
    exact (InspiRING.keyBundleArrayEquiv d q ℓ).symm_apply_apply kb

private def decodeBodiesStream (M : ℕ) :
    (P : ℕ) → (N : Fin P → ℕ) → List Bool →
      Option (((c : Fin P) → Fin (N c) → ZMod M) × List Bool)
  | 0, _, bits => some (fun c => Fin.elim0 c, bits)
  | P + 1, N, bits =>
    (decodeStreamFin (decodeFixedZMod M) (N 0) bits).bind fun ⟨head, r1⟩ =>
      (decodeBodiesStream M P (fun c => N c.succ) r1).bind fun ⟨tail, r2⟩ =>
        some (Fin.cons head tail, r2)

private theorem decodeBodiesStream_eq_some_iff {M : ℕ} [NeZero M] :
    ∀ (P : ℕ) (N : Fin P → ℕ) (bits : List Bool)
      (bodies : (c : Fin P) → Fin (N c) → ZMod M) (rem : List Bool),
      decodeBodiesStream M P N bits = some (bodies, rem) ↔
        ((List.finRange P).flatMap fun c => encodeFixedZModVec (bodies c)) ++ rem = bits
  | 0, N, bits, bodies, rem => by
    simp only [decodeBodiesStream, Option.some.injEq, Prod.mk.injEq, List.finRange_zero,
      List.flatMap_nil, List.nil_append]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨funext fun c => Fin.elim0 c, h.symm⟩⟩
  | P + 1, N, bits, bodies, rem => by
    have hhead := decodeStreamFin_eq_some_iff (decodeFixedZMod_eq_some_iff (M := M)) (N 0)
    simp only [decodeBodiesStream, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
      Prod.exists, hhead, decodeBodiesStream_eq_some_iff P (fun c => N c.succ), List.finRange_succ,
      List.flatMap_cons, List.flatMap_map]
    constructor
    · rintro ⟨hd, r1, h1, tl, r2, h2, rfl, rfl⟩
      rw [List.append_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [h2]
      exact h1
    · intro hbits
      refine ⟨bodies 0, ((List.finRange P).flatMap fun c =>
          encodeFixedZModVec (bodies c.succ)) ++ rem, ?_,
        fun c => bodies c.succ, rem, rfl, ?_, rfl⟩
      · simpa only [encodeFixedZModVec, List.append_assoc] using hbits
      · funext c
        cases c using Fin.cases <;> rfl

/-- Fixed-width serialization of a `ReInsPIReUploadWire`. -/
def encodeReInsPIReUpload (prm : ReInsPIReParams) (u : ReInsPIReUploadWire prm) : List Bool :=
  encodeFixedKeyBundle u.kb ++
    (List.finRange prm.P).flatMap fun c => encodeFixedZModVec (u.bodies c)

/-- Unfolding equation for `encodeReInsPIReUpload`. -/
theorem encodeReInsPIReUpload_eq (prm : ReInsPIReParams) (u : ReInsPIReUploadWire prm) :
    encodeReInsPIReUpload prm u =
      ((List.finRange 2).flatMap fun k => (List.finRange prm.ℓ).flatMap fun j =>
        (List.finRange 2).flatMap fun c => (List.finRange prm.d).flatMap fun i =>
          (List.range (Nat.clog 2 prm.q)).map
            (InspiRING.keyBundleArray u.kb k j c i).val.testBit) ++
      ((List.finRange prm.P).flatMap fun c => (List.finRange (prm.N c)).flatMap fun r =>
        (List.range (Nat.clog 2 prm.qReq)).map (u.bodies c r).val.testBit) := by rfl

/-- Strict canonical fixed-width deserialization of a `ReInsPIReUploadWire`: rejects short,
overlong, or trailing-bit bitstreams and any non-canonical residue `≥ q` or `≥ q_req`. -/
def decodeReInsPIReUpload (prm : ReInsPIReParams) (bits : List Bool) :
    Option (ReInsPIReUploadWire prm) :=
  (decodeFixedKeyBundleStream prm.d prm.q prm.ℓ bits).bind fun ⟨kb, r1⟩ =>
    (decodeBodiesStream prm.qReq prm.P prm.N r1).bind fun ⟨bodies, r2⟩ =>
      if r2.isEmpty then some ⟨kb, bodies⟩ else none

/-- Canonical bijection characterization for `decodeReInsPIReUpload`: decoding succeeds with
`some u` iff `bits` is the exact canonical encoding `encodeReInsPIReUpload prm u`. -/
theorem decodeReInsPIReUpload_eq_some_iff (prm : ReInsPIReParams) [NeZero prm.q] [NeZero prm.qReq]
    (bits : List Bool) (u : ReInsPIReUploadWire prm) :
    decodeReInsPIReUpload prm bits = some u ↔ encodeReInsPIReUpload prm u = bits := by
  simp only [decodeReInsPIReUpload, Option.bind_eq_some_iff, Prod.exists,
    decodeFixedKeyBundleStream_eq_some_iff, decodeBodiesStream_eq_some_iff, encodeReInsPIReUpload]
  constructor
  · rintro ⟨kb, r1, hkb, bodies, r2, hbod, hres⟩
    split_ifs at hres with hemp
    cases Option.some.inj hres
    rw [List.isEmpty_iff.mp hemp, List.append_nil] at hbod
    rw [hbod, hkb]
  · intro hbits
    refine ⟨u.kb, (List.finRange prm.P).flatMap fun c => encodeFixedZModVec (u.bodies c), hbits,
      u.bodies, [], by simp, by simp⟩

/-- Exact round-trip decoding for `encodeReInsPIReUpload`. -/
@[simp] theorem decodeReInsPIReUpload_encode (prm : ReInsPIReParams) [NeZero prm.q]
    [NeZero prm.qReq] (u : ReInsPIReUploadWire prm) :
    decodeReInsPIReUpload prm (encodeReInsPIReUpload prm u) = some u :=
  (decodeReInsPIReUpload_eq_some_iff prm _ u).mpr rfl

private def encodeAsymRLWECt {d qA qB : ℕ} (ct : AsymRLWECt d qA qB) : List Bool :=
  encodeFixedZModVec ct.mask.coeffs ++ encodeFixedZModVec ct.body.coeffs

private theorem length_encodeAsymRLWECt {d qA qB : ℕ} (ct : AsymRLWECt d qA qB) :
    (encodeAsymRLWECt ct).length = d * (Nat.clog 2 qA + Nat.clog 2 qB) := by
  simp only [encodeAsymRLWECt, List.length_append, length_encodeFixedZModVec]
  ring

private def decodeAsymRLWECtStream (d qA qB : ℕ) (bits : List Bool) :
    Option (AsymRLWECt d qA qB × List Bool) :=
  (decodeStreamFin (decodeFixedZMod qA) d bits).bind fun ⟨mask, r1⟩ =>
    (decodeStreamFin (decodeFixedZMod qB) d r1).bind fun ⟨body, r2⟩ =>
      some (⟨Negacyclic.ofCoeffs mask, Negacyclic.ofCoeffs body⟩, r2)

private theorem decodeAsymRLWECtStream_eq_some_iff {d qA qB : ℕ} [NeZero qA] [NeZero qB]
    (bits : List Bool) (ct : AsymRLWECt d qA qB) (rem : List Bool) :
    decodeAsymRLWECtStream d qA qB bits = some (ct, rem) ↔
      encodeAsymRLWECt ct ++ rem = bits := by
  have hm := decodeStreamFin_eq_some_iff (decodeFixedZMod_eq_some_iff (M := qA)) d
  have hb := decodeStreamFin_eq_some_iff (decodeFixedZMod_eq_some_iff (M := qB)) d
  simp only [decodeAsymRLWECtStream, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
    hm, hb, encodeAsymRLWECt, encodeFixedZModVec]
  constructor
  · rintro ⟨⟨mask, r1⟩, h1, ⟨body, r2⟩, h2, rfl, rfl⟩
    simpa only [List.append_assoc, Negacyclic.coeffs_ofCoeffs, h2] using h1
  · intro hbits
    refine ⟨(ct.mask.coeffs, (List.finRange d).flatMap
        (fun i => BitString.lowBits (Nat.clog 2 qB) (ct.body.coeffs i).val) ++ rem),
      by simpa only [List.append_assoc] using hbits,
      (ct.body.coeffs, rem), rfl,
      AsymRLWECt.ext (Negacyclic.ofCoeffs_coeffs _) (Negacyclic.ofCoeffs_coeffs _), rfl⟩

/-- Fixed-width serialization of a ReInsPIRe server response (`numBlocks` asymmetric RLWE cts). -/
def encodeReInsPIReDownload (prm : ReInsPIReParams)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) : List Bool :=
  (List.finRange prm.numBlocks).flatMap fun blk => encodeAsymRLWECt (ans blk)

/-- Unfolding equation for `encodeReInsPIReDownload`. -/
theorem encodeReInsPIReDownload_eq (prm : ReInsPIReParams)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    encodeReInsPIReDownload prm ans =
      (List.finRange prm.numBlocks).flatMap fun blk =>
        ((List.finRange prm.d).flatMap fun i =>
          (List.range (Nat.clog 2 prm.qA)).map ((ans blk).mask.coeffs i).val.testBit) ++
        ((List.finRange prm.d).flatMap fun i =>
          (List.range (Nat.clog 2 prm.qB)).map ((ans blk).body.coeffs i).val.testBit) := by rfl

/-- Strict canonical fixed-width deserialization of a ReInsPIRe server response: rejects short,
overlong, or trailing-bit bitstreams and any non-canonical residue `≥ q_a` or `≥ q_b`. -/
def decodeReInsPIReDownload (prm : ReInsPIReParams) (bits : List Bool) :
    Option (Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :=
  (decodeStreamFin (decodeAsymRLWECtStream prm.d prm.qA prm.qB) prm.numBlocks bits).bind
    fun ⟨ans, rem⟩ => if rem.isEmpty then some ans else none

/-- Canonical bijection characterization for `decodeReInsPIReDownload`: decoding succeeds with
`some ans` iff `bits` is the exact canonical encoding `encodeReInsPIReDownload prm ans`. -/
theorem decodeReInsPIReDownload_eq_some_iff (prm : ReInsPIReParams) [NeZero prm.qA]
    [NeZero prm.qB] (bits : List Bool)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    decodeReInsPIReDownload prm bits = some ans ↔ encodeReInsPIReDownload prm ans = bits := by
  have hdec := decodeStreamFin_eq_some_iff
    (decodeAsymRLWECtStream_eq_some_iff (d := prm.d) (qA := prm.qA) (qB := prm.qB)) prm.numBlocks
  simp only [decodeReInsPIReDownload, Option.bind_eq_some_iff, Prod.exists, hdec,
    encodeReInsPIReDownload]
  constructor
  · rintro ⟨a, rem, hbits, hres⟩
    split_ifs at hres with hemp
    cases Option.some.inj hres
    rw [List.isEmpty_iff.mp hemp, List.append_nil] at hbits
    exact hbits
  · intro hbits
    exact ⟨ans, [], by simpa using hbits, by simp⟩

/-- Exact round-trip decoding for `encodeReInsPIReDownload`. -/
@[simp] theorem decodeReInsPIReDownload_encode (prm : ReInsPIReParams) [NeZero prm.qA]
    [NeZero prm.qB] (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    decodeReInsPIReDownload prm (encodeReInsPIReDownload prm ans) = some ans :=
  (decodeReInsPIReDownload_eq_some_iff prm _ ans).mpr rfl

/-- Exact bit length of a CRS-model `encodeReInsPIReUpload` bitstream (1 shared 2-KSK bundle over
`ZMod q` plus `totalRows` bodies over `ZMod q_req`; CRS-derived masks `a` omitted). -/
@[simp] theorem length_encodeReInsPIReUpload (prm : ReInsPIReParams) (u : ReInsPIReUploadWire prm) :
    (encodeReInsPIReUpload prm u).length =
      2 * prm.ℓ * 2 * prm.d * Nat.clog 2 prm.q + prm.totalRows * Nat.clog 2 prm.qReq := by
  simp only [encodeReInsPIReUpload, length_encodeFixedKeyBundle, List.length_append,
    List.length_flatMap, length_encodeFixedZModVec, ReInsPIReParams.totalRows]
  rw [Finset.sum_mul, ← List.ofFn_eq_map, List.sum_ofFn]

/-- Exact bit length of an `encodeReInsPIReDownload` bitstream (`⌈P * W / d⌉` asymmetric RLWE
ciphertexts over `ZMod q_a × ZMod q_b`). -/
@[simp] theorem length_encodeReInsPIReDownload (prm : ReInsPIReParams)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    (encodeReInsPIReDownload prm ans).length =
      ((prm.P * prm.W + prm.d - 1) / prm.d) * prm.d *
        (Nat.clog 2 prm.qA + Nat.clog 2 prm.qB) := by
  simp only [encodeReInsPIReDownload, List.length_flatMap, length_encodeAsymRLWECt,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul,
    ReInsPIReParams.numBlocks]
  ring

/-- **Exact CRS-model ReInsPIRe wire-bit accounting** (omitting CRS-derived query masks `a` from
online upload): switching `qry` via `reinspireSwitchUpload` to `ZMod q_req` and answering the
rescaled upload `reinspireRescaleUpload` yields upload length
`2 * ℓ * 2 * d * clog 2 q + totalRows * clog 2 q_req` and download length
`⌈P * W / d⌉ * d * (clog 2 q_a + clog 2 q_b)`. -/
theorem reinspire_communication_bits_eq (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q) (qry : ReInsPIReQuery prm) :
    let u := reinspireSwitchUpload prm qry
    let ans := reinspireAnswer prm D a (reinspireRescaleUpload prm u)
    (encodeReInsPIReUpload prm u).length =
      2 * prm.ℓ * 2 * prm.d * Nat.clog 2 prm.q + prm.totalRows * Nat.clog 2 prm.qReq ∧
    (encodeReInsPIReDownload prm ans).length =
      ((prm.P * prm.W + prm.d - 1) / prm.d) * prm.d *
        (Nat.clog 2 prm.qA + Nat.clog 2 prm.qB) :=
  ⟨length_encodeReInsPIReUpload prm _, length_encodeReInsPIReDownload prm _⟩


end Cslib.Crypto.Protocols.PIR.Computational
