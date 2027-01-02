/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe

/-!
# Concrete Non-Vacuity Witnesses for ReInsPIRe (`t = 1`, `2D`, and `vReinsPIRe`)

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe` (`Core`, `TwoDim`, and `Verifiable`):

1. **Multi-table `d = 4, P = 2, N = ![2, 3], W = 2, p = 2, q = 65537` witnesses**: verifies
   `ReInsPIReParams.Valid`, `asymModSwitchNoiseBound = 64`, `InspiRING.packNoiseBound = 9072`,
   exact multi-table retrieval under nonzero KSK/query/modulus-switch noise at both lossless
   `qReq = 65537` (`901` upload, `88` download bits) and lossy `qReq = 4096 < q`
   (`B_req = 8`, budget `36654 < 65537`, compressed `876` upload bits), plus negative `Valid`
   rejections for `qReq = 1`, `qA > q`, `p = 1`, and all-ones parameters.
2. **Two-dimensional witness (`witness_reinspire2D_d4_p2`)**: exact end-to-end decoding on
   `reinspireWitnessParams` through a depth-1 RGSW CMux tree (`r₂* = 1`) and through monomial
   folding (`P = 2`, `W = d / P = 2`, `r₂* = 1`), all under nonzero KSK, query, RGSW, and
   modulus-switch noise.
3. **vReinsPIRe witnesses (`witness_vReinsPIRe_p7_k2`, `witness_vReinsPIRe_verify_boundary`)**:
   exact completeness of the honest protocol (`p = 7, κ = 2, N = 4, W = 3, q = 65541`) and
   concrete rejecting forgery / cheating-satisfiability witnesses for `vReinsPIReVerify`.
4. **Symmetric specialization & non-divisible `ZMod.modulusSwitch` wraparound witness**: exercises
   `asymModSwitch_eq_moduleLWEModulusSwitch` and `modulusSwitch_scaled_add_eq` on `p = 3, q = 257`
   with negative noise.
5. **External defining-equation check**: exercises all non-exposed defining equations without
   `import all`.
6. **Canonical wire decoding positive and negative regression checks**: verifies exact round-trip
   and canonical bijection characterizations (`decodeReInsPIReUpload_eq_some_iff`,
   `decodeReInsPIReDownload_eq_some_iff`) and rejects empty, truncated, overlong/trailing-bit,
   non-canonical `>= M` residue, and zero-modulus upload and download bitstreams.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRReInsPIRe

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open scoped BigOperators

/-- Concrete ReInsPIRe (`t = 1` / `2D`) witness parameters
(`d = 4, P = 2, N = ![2, 3], W = 2, p = 2, q = 65537`). -/
private def reinspireWitnessParams : ReInsPIReParams where
  m := 2; q := 65537; p := 2; bDec := 6; ℓ := 3
  qA := 4096; qB := 1024; qReq := 65537; P := 2; N := ![2, 3]; W := 2

private theorem reinspireWitnessParams_valid : reinspireWitnessParams.Valid :=
  ⟨by decide, ⟨32768, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private theorem reinspireWitnessParams_maxHeight : reinspireWitnessParams.maxHeight = 3 := by
  change Finset.univ.sup (![2, 3] : Fin 2 → ℕ) = 3
  decide

private def reinspireWitnessSInt : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private def reinspireWitnessE5 : Fin 3 → Negacyclic ℤ 4 :=
  fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]

private def reinspireWitnessENeg : Fin 3 → Negacyclic ℤ 4 :=
  fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]

private def reinspireWitnessKB
    (ksk5A kskNegA : Fin 3 → Negacyclic (ZMod 65537) 4)
    (s : Negacyclic (ZMod 65537) 4) : InspiRING.KeyBundle 4 65537 3 where
  ksk5 := ⟨fun j => ⟨ksk5A j, ksk5A j * s + (2 ^ (j.val * 6) : ZMod 65537) •
    galoisAutomorph 5 odd_five s + castPoly (reinspireWitnessE5 j)⟩⟩
  kskNeg := ⟨fun j => ⟨kskNegA j, kskNegA j * s + (2 ^ (j.val * 6) : ZMod 65537) •
    galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s +
      castPoly (reinspireWitnessENeg j)⟩⟩

private theorem reinspireWitness_isKB
    (ksk5A kskNegA : Fin 3 → Negacyclic (ZMod 65537) 4)
    (s : Negacyclic (ZMod 65537) 4) :
    InspiRING.IsKeyBundle (m := 2) (q := 65537) (ℓ := 3) 6 s
      (reinspireWitnessKB ksk5A kskNegA s) reinspireWitnessE5 reinspireWitnessENeg := by
  constructor <;> (intro _; simp only [reinspireWitnessKB, Ciphertext.phase]; rw [add_assoc,
    add_sub_cancel_left])

private theorem reinspireWitness_hs :
    ∀ i : Fin 4, |reinspireWitnessSInt.coeffs i| ≤ (1 : ℕ) := by
  intro i
  dsimp only [reinspireWitnessSInt]
  fin_cases i <;> decide

private theorem reinspireWitness_he5 :
    ∀ (j : Fin 3) (i : Fin 4), |(reinspireWitnessE5 j).coeffs i| ≤ (1 : ℕ) := by
  intro j i
  dsimp only [reinspireWitnessE5]
  fin_cases i <;> decide

private theorem reinspireWitness_heNeg :
    ∀ (j : Fin 3) (i : Fin 4), |(reinspireWitnessENeg j).coeffs i| ≤ (1 : ℕ) := by
  intro j i
  dsimp only [reinspireWitnessENeg]
  fin_cases i <;> decide

private theorem reinspireWitness_hms :
    asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 := by decide

private theorem reinspireWitness_hpk :
    InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide

/-- **Concrete non-vacuity witness (`witness_reinspire_d4_p2`)**: verifies exact multi-table
retrieval with `B_e = B_ksk = B_s = 1`, asymmetric `(4096, 1024)` switch (`B_ms = 64`),
`B_pack = 9072`, `4 * 9139 + 2 = 36558 < 65537`, and exact wire counts (`901` upload, `88`
download bits). -/
theorem witness_reinspire_d4_p2
    (D : ReInsPIReDB reinspireWitnessParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := reinspireWitnessParams
    let s : Negacyclic (ZMod 65537) 4 := castPoly reinspireWitnessSInt
    let kb := reinspireWitnessKB ksk5A kskNegA s
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    let u := reinspireSwitchUpload prm qry
    let ans := reinspireAnswer prm D a (reinspireRescaleUpload prm u)
    (prm.numBlocks = 1 ∧ prm.totalRows = 5 ∧ prm.maxHeight = 3 ∧
      asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 ∧
      InspiRING.packNoiseBound 2 6 3 1 = 9072) ∧
    (reinspireDecode prm s ans = fun c => D c (idx c)) ∧
    (decodeReInsPIReUpload prm (encodeReInsPIReUpload prm u) = some u ∧
      decodeReInsPIReDownload prm (encodeReInsPIReDownload prm ans) = some ans ∧
      (encodeReInsPIReUpload prm u).length = 901 ∧
      (encodeReInsPIReDownload prm ans).length = 88) := by
  extract_lets prm s kb qry u ans
  have htot : prm.totalRows = 5 := by change ∑ c : Fin 2, (![2, 3] : Fin 2 → ℕ) c = 5; decide
  have hclog_q : Nat.clog 2 65537 = 17 := le_antisymm (Nat.clog_le_of_le_pow (by decide)) (by
    by_contra hlt; have h16 : Nat.clog 2 65537 ≤ 16 := by omega
    have := (Nat.le_pow_clog (by decide) 65537).trans (Nat.pow_le_pow_right (by decide) h16); omega)
  have hclog_a : Nat.clog 2 4096 = 12 := Nat.clog_pow 2 12 (by decide)
  have hclog_b : Nat.clog 2 1024 = 10 := Nat.clog_pow 2 10 (by decide)
  refine ⟨⟨by decide, htot, reinspireWitnessParams_maxHeight,
    reinspireWitness_hms, reinspireWitness_hpk⟩, ?_, ?_⟩
  · refine reinspire_correct prm reinspireWitnessParams_valid 1 1 1 reinspireWitnessSInt
      (fun i => by fin_cases i <;> decide) kb reinspireWitnessE5 reinspireWitnessENeg
      (reinspireWitness_isKB ksk5A kskNegA s)
      reinspireWitness_he5 reinspireWitness_heNeg
      D a (fun _ _ => 1) (fun _ _ => by decide) idx ?_
    rw [reinspireWitnessParams_maxHeight]
    change 2 * 2 * (3 * (2 - 1) * (1 + asymModSwitchCoordErr 65537 65537) +
      InspiRING.packNoiseBound 2 6 3 1 + asymModSwitchNoiseBound 65537 4096 1024 4 1) +
        2 * (2 - 1) * (65537 % 2) < 65537
    rw [reinspireWitness_hms, reinspireWitness_hpk]
    decide
  · have : NeZero prm.q := ⟨by decide⟩
    have : NeZero prm.qReq := ⟨by decide⟩
    have : NeZero prm.qA := ⟨by decide⟩
    have : NeZero prm.qB := ⟨by decide⟩
    obtain ⟨hu, hd⟩ := reinspire_communication_bits_eq prm D a qry
    rw [hu, hd, htot]
    refine ⟨decodeReInsPIReUpload_encode prm u, decodeReInsPIReDownload_encode prm ans, ?_⟩
    dsimp only [prm, reinspireWitnessParams, ReInsPIReParams.d]
    rw [hclog_q, hclog_a, hclog_b]
    decide

/-- Concrete switched-query parameters with genuine upload compression `qReq = 4096 < 65537 = q`. -/
private def reinspireSwitchedParams : ReInsPIReParams :=
  { reinspireWitnessParams with qReq := 4096 }

/-- **Switched-query compression witness (`qReq = 4096 < q = 65537`)**: verifies `Valid`,
`asymModSwitchCoordErr 65537 4096 = 8`, exact decoding through `reinspireSwitchUpload` and
`reinspireRescaleUpload` (`4 * (3 * 9 + 9072 + 64) + 2 = 36654 < 65537`), and strictly smaller
CRS-model upload wire length (`876 < 901` bits). -/
theorem witness_reinspire_d4_p2_switched_qReq
    (D : ReInsPIReDB reinspireSwitchedParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := reinspireSwitchedParams
    let s : Negacyclic (ZMod 65537) 4 := castPoly reinspireWitnessSInt
    let kb := reinspireWitnessKB ksk5A kskNegA s
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    let u := reinspireSwitchUpload prm qry
    let ans := reinspireAnswer prm D a (reinspireRescaleUpload prm u)
    prm.Valid ∧ asymModSwitchCoordErr prm.q prm.qReq = 8 ∧
    (reinspireDecode prm s ans = fun c => D c (idx c)) ∧
    (decodeReInsPIReUpload prm (encodeReInsPIReUpload prm u) = some u ∧
      (encodeReInsPIReUpload prm u).length = 876 ∧
      (encodeReInsPIReDownload prm ans).length = 88) := by
  extract_lets prm s kb qry u ans
  have hval : prm.Valid :=
    ⟨by decide, ⟨32768, by decide⟩, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have htot : prm.totalRows = 5 := by
    change ∑ c : Fin 2, (![2, 3] : Fin 2 → ℕ) c = 5
    decide
  have hmax : prm.maxHeight = 3 := by
    change Finset.univ.sup (![2, 3] : Fin 2 → ℕ) = 3
    decide
  have hreq : asymModSwitchCoordErr 65537 4096 = 8 := by decide
  have hclog_q : Nat.clog 2 65537 = 17 := le_antisymm (Nat.clog_le_of_le_pow (by decide)) (by
    by_contra hlt
    have h16 : Nat.clog 2 65537 ≤ 16 := by omega
    have := (Nat.le_pow_clog (by decide) 65537).trans (Nat.pow_le_pow_right (by decide) h16)
    omega)
  have hclog_a : Nat.clog 2 4096 = 12 := Nat.clog_pow 2 12 (by decide)
  have hclog_b : Nat.clog 2 1024 = 10 := Nat.clog_pow 2 10 (by decide)
  refine ⟨hval, hreq, ?_, ?_⟩
  · refine reinspire_correct prm hval 1 1 1 reinspireWitnessSInt reinspireWitness_hs kb
      reinspireWitnessE5 reinspireWitnessENeg (reinspireWitness_isKB ksk5A kskNegA s)
      reinspireWitness_he5 reinspireWitness_heNeg D a (fun _ _ => 1) (fun _ _ => by decide) idx ?_
    rw [hmax]
    change 2 * 2 * (3 * (2 - 1) * (1 + asymModSwitchCoordErr 65537 4096) +
      InspiRING.packNoiseBound 2 6 3 1 + asymModSwitchNoiseBound 65537 4096 1024 4 1) +
        2 * (2 - 1) * (65537 % 2) < 65537
    rw [hreq, reinspireWitness_hms, reinspireWitness_hpk]
    decide
  · have : NeZero prm.q := ⟨by decide⟩
    have : NeZero prm.qReq := ⟨by decide⟩
    obtain ⟨hu, hd⟩ := reinspire_communication_bits_eq prm D a qry
    rw [hu, hd, htot]
    refine ⟨decodeReInsPIReUpload_encode prm u, ?_⟩
    dsimp only [prm, reinspireSwitchedParams, reinspireWitnessParams, ReInsPIReParams.d]
    rw [hclog_q, hclog_a, hclog_b]
    decide

/-- Negative `ReInsPIReParams.Valid` regressions: rejects degenerate `0`-bit moduli (`qReq = 1`,
`p = 1`, and the all-ones parameter bundle) and expanding switching moduli (`qA > q`). -/
theorem not_valid_reinspire_degenerate_moduli :
    ¬ ({ reinspireWitnessParams with qReq := 1 } : ReInsPIReParams).Valid ∧
    ¬ ({ reinspireWitnessParams with qA := 65538 } : ReInsPIReParams).Valid ∧
    ¬ ({ reinspireWitnessParams with p := 1 } : ReInsPIReParams).Valid ∧
    ¬ (⟨1, 1, 1, 0, 0, 1, 1, 1, 1, fun _ => 1, 1⟩ : ReInsPIReParams).Valid := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hq := h.qReqGtOne
    dsimp [reinspireWitnessParams] at hq
    omega
  · have hq := h.qALeQ
    dsimp [reinspireWitnessParams] at hq
    omega
  · have hp := h.pGtOne
    dsimp [reinspireWitnessParams] at hp
    omega
  · have hp := h.pGtOne
    dsimp only at hp
    omega

/-- Exercise `modulusSwitch_scaled_add_eq` on odd modulus `q = 257, p = 3` (`3 ∤ 257`) with
negative noise, plus `asymModSwitch_eq_moduleLWEModulusSwitch`. -/
example (ct : Ciphertext 4 257) :
    ZMod.modulusSwitch 3 (((((2 : ZMod 3).val : ℤ) * (257 / 3 : ℕ) + (-5 : ℤ) : ℤ)) : ZMod 257) =
      (2 : ZMod 3) ∧
    (asymModSwitch 64 64 ct).mask.coeffs =
      (moduleLWEModulusSwitch 64 (k := 1) (n := 4) (q := 257)
        (fun _ => ct.mask.coeffs, ct.body.coeffs)).1 0 ∧
    (asymModSwitch 64 64 ct).body.coeffs =
      (moduleLWEModulusSwitch 64 (k := 1) (n := 4) (q := 257)
        (fun _ => ct.mask.coeffs, ct.body.coeffs)).2 :=
  ⟨modulusSwitch_scaled_add_eq (q := 257) (2 : ZMod 3) (-5) (by decide),
   (asymModSwitch_eq_moduleLWEModulusSwitch 64 ct).1,
   (asymModSwitch_eq_moduleLWEModulusSwitch 64 ct).2⟩

/-- Exercise non-exposed defining-equation lemmas from an external `module` without `import all`. -/
example (prm : ReInsPIReParams) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (D : ReInsPIReDB prm)
    (qry : ReInsPIReQuery prm) (blk : Fin prm.numBlocks)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB)
    (c : Fin prm.P) (w : Fin prm.W) (ct : Ciphertext prm.d prm.q)
    (act : AsymRLWECt prm.d prm.qA prm.qB)
    (hm : Negacyclic (ZMod prm.q) prm.d) (j : Fin prm.d)
    (D2 : Fin (2 ^ 1) → ReInsPIReDB prm)
    (sel : Fin 1 → RGSWCiphertext prm.d prm.q prm.ℓ)
    (C_mono : RGSWCiphertext prm.d prm.q prm.ℓ) :
    (polyModSwitch prm.qA hm).coeffs j = ZMod.modulusSwitch prm.qA (hm.coeffs j) ∧
    (asymModSwitch prm.qA prm.qB ct).mask = polyModSwitch prm.qA ct.mask ∧
    (asymModSwitch prm.qA prm.qB ct).body = polyModSwitch prm.qB ct.body ∧
    (asymModRescale prm.q act).mask = polyModSwitch prm.q act.mask ∧
    (asymModRescale prm.q act).body = polyModSwitch prm.q act.body ∧
    (reinspireQuery prm s kb a e idx).kb = kb ∧
    (reinspireBlockMasks prm D a blk j =
      if h : blk.val * prm.d + j.val < prm.P * prm.W then
        have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
        let c : Fin prm.P := ⟨(blk.val * prm.d + j.val) / prm.W,
          Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
        let w : Fin prm.W := ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
        fun l => ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * a c r l
      else 0) ∧
    (reinspireBlockBodies prm D qry.bodies blk j =
      if h : blk.val * prm.d + j.val < prm.P * prm.W then
        have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
        let c : Fin prm.P := ⟨(blk.val * prm.d + j.val) / prm.W,
          Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
        let w : Fin prm.W := ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
        ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * qry.bodies c r
      else 0) ∧
    reinspireAnswer prm D a qry blk = asymModSwitch prm.qA prm.qB
      (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
        (reinspireBlockBodies prm D qry.bodies blk)) ∧
    (reinspireDecode prm s ans c w = ZMod.modulusSwitch prm.p
      (((asymModRescale prm.q (ans ⟨(c.val * prm.W + w.val) / prm.d,
        linearSlot_div_d_lt_numBlocks prm c w⟩)).phase s).coeffs
        ⟨(c.val * prm.W + w.val) % prm.d,
          Nat.mod_lt (c.val * prm.W + w.val) (Nat.two_pow_pos prm.m)⟩)) ∧
    (reinspire2DAnswer prm 1 D2 a sel qry blk = asymModSwitch prm.qA prm.qB
      (RLWE.cmuxTree prm.bDec prm.ℓ 1 sel fun r2 =>
        InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk)
          qry.kb) (reinspireBlockBodies prm (D2 r2) qry.bodies blk))) ∧
    (reinspireMonoAnswer prm D a C_mono qry blk = asymModSwitch prm.qA prm.qB
      (RLWE.rgswExternalProduct prm.bDec prm.ℓ C_mono
        (InspiRING.pack (InspiRING.preprocessPack prm.bDec (reinspireBlockMasks prm D a blk)
          qry.kb) (reinspireBlockBodies prm D qry.bodies blk)))) := by
  exact ⟨polyModSwitch_coeffs .., asymModSwitch_mask .., asymModSwitch_body ..,
    asymModRescale_mask .., asymModRescale_body ..,
    congrArg ReInsPIReQuery.kb (reinspireQuery_eq ..),
    reinspireBlockMasks_apply .., reinspireBlockBodies_apply ..,
    reinspireAnswer_apply .., reinspireDecode_apply ..,
    reinspire2DAnswer_apply .., reinspireMonoAnswer_apply ..⟩

/-- **Two-dimensional witness**: CMux-tree folding (`k = 1`, budget
`4 * (3 + 9072 + 1512 + 64) + 2 = 42606 < 65537`) and monomial folding (same budget with one
external product) both decode exactly on `reinspireWitnessParams`. -/
theorem witness_reinspire2D_d4_p2
    (D2 : Fin (2 ^ 1) → ReInsPIReDB reinspireWitnessParams)
    (D : ReInsPIReDB reinspireWitnessParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA selA₀ selA₁ monoA₀ monoA₁ : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := reinspireWitnessParams
    let s : Negacyclic (ZMod 65537) 4 := castPoly reinspireWitnessSInt
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let kb := reinspireWitnessKB ksk5A kskNegA s
    let r2Star : Fin 2 := ⟨1, by decide⟩
    let sel : Fin 1 → RGSWCiphertext 4 65537 3 := fun _ => rgswEncrypt 6 s 1 selA₀ selA₁ e₀ e₁
    let C_mono : RGSWCiphertext 4 65537 3 :=
      rgswEncrypt 6 s (negacyclicMonomial (2 * 4 - 1 * (4 / 2))) monoA₀ monoA₁ e₀ e₁
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    (reinspireDecode prm s (reinspire2DAnswer prm 1 D2 a sel qry) = fun c => D2 r2Star c (idx c)) ∧
    (reinspireDecode prm s (reinspireMonoAnswer prm D a C_mono qry) ⟨0, r2Star.pos⟩ =
      D r2Star (idx r2Star)) := by
  extract_lets prm s e₀ e₁ kb r2Star sel C_mono qry
  have he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by fin_cases i <;> decide
  have he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by fin_cases i <;> decide
  have hsel : ∀ lvl : Fin 1, IsRGSW 6 s (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl)
      e₀ e₁ := by
    intro lvl
    fin_cases lvl
    simp only [r2Star, sel, Fin.zero_eta, Nat.testBit_one_zero, ite_true]
    exact isRGSW_rgswEncrypt 6 s 1 selA₀ selA₁ e₀ e₁
  refine ⟨?_, ?_⟩
  · refine reinspire2D_correct prm reinspireWitnessParams_valid 1 1 1 1 1 reinspireWitnessSInt
      reinspireWitness_hs kb reinspireWitnessE5 reinspireWitnessENeg
      (reinspireWitness_isKB ksk5A kskNegA s)
      reinspireWitness_he5 reinspireWitness_heNeg D2 a
      (fun _ _ => 1) (fun _ _ => by decide) idx r2Star sel (fun _ => e₀) (fun _ => e₁)
      hsel (fun _ => he₀) (fun _ => he₁) ?_
    rw [reinspireWitnessParams_maxHeight]
    change 2 * 2 * (3 * (2 - 1) * 1 + InspiRING.packNoiseBound 2 6 3 1 +
      1 * (2 * 3 * 4 * (2 ^ 6 - 1) * 1) + asymModSwitchNoiseBound 65537 4096 1024 4 1) +
        2 * (2 - 1) * (65537 % 2) < 65537
    rw [reinspireWitness_hms, reinspireWitness_hpk]
    decide
  · refine reinspireMono_correct prm reinspireWitnessParams_valid (by decide) 1 1 1 1
      reinspireWitnessSInt reinspireWitness_hs kb reinspireWitnessE5 reinspireWitnessENeg
      (reinspireWitness_isKB ksk5A kskNegA s) reinspireWitness_he5 reinspireWitness_heNeg D a
      (fun _ _ => 1) (fun _ _ => by decide) idx r2Star C_mono e₀ e₁
      (isRGSW_rgswEncrypt 6 s _ monoA₀ monoA₁ e₀ e₁) he₀ he₁ ?_
    rw [reinspireWitnessParams_maxHeight]
    change 2 * 2 * (3 * (2 - 1) * 1 + InspiRING.packNoiseBound 2 6 3 1 +
      2 * 3 * 4 * (2 ^ 6 - 1) * 1 + asymModSwitchNoiseBound 65537 4096 1024 4 1) +
        2 * (2 - 1) * (65537 % 2) < 65537
    rw [reinspireWitness_hms, reinspireWitness_hpk]
    decide

/-- vReinsPIRe witness parameters (`p = 7, κ = 2, N = 4, W = 3, d = 4, q = 65541 = 7 * 9363`). -/
private def vParams : ReInsPIReParams where
  m := 2; q := 65541; p := 7; bDec := 2; ℓ := 10
  qA := 8192; qB := 4096; qReq := 65541; P := 3; N := fun _ => 4; W := 3

/-- **vReinsPIRe witness**: the honest protocol is complete (here `p ∣ q`, so the carry term
vanishes) under an explicit nonzero-noise budget. -/
theorem witness_vReinsPIRe_p7_k2 (a : (c : Fin 3) → Fin 4 → Fin 4 → ZMod 65541)
    (ksk5A kskNegA : Fin 10 → Negacyclic (ZMod 65541) 4) :
    let prm := vParams
    let D : Matrix (Fin 4) (Fin 3) (ZMod 7) := !![1, 2, 3; 4, 5, 6; 2, 0, 4; 3, 6, 1]
    let M : Matrix (Fin 2) (Fin 4) (ZMod 7) := !![2, 1, 5, 3; 6, 4, 0, 2]
    let γ : Fin 2 → ZMod 7 := ![3, 5]
    let iStar : Fin 4 := ⟨2, by decide⟩
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65541) 4 := castPoly s_int
    let e5 : Fin 10 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 10 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : InspiRING.KeyBundle 4 65541 10 :=
      { ksk5 := ⟨fun j => ⟨ksk5A j, ksk5A j * s + (2 ^ (j.val * 2) : ZMod 65541) •
          galoisAutomorph 5 odd_five s + castPoly (e5 j)⟩⟩
        kskNeg := ⟨fun j => ⟨kskNegA j, kskNegA j * s + (2 ^ (j.val * 2) : ZMod 65541) •
          galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s +
            castPoly (eNeg j)⟩⟩ }
    let H := vReinsPIReDigest M D
    let qry := vReinsPIReQuery prm rfl (fun _ => rfl) s kb a (fun _ _ => 1) M γ iStar
    let yz := vReinsPIReDecode prm rfl rfl s (vReinsPIReAnswer prm (fun _ => rfl) rfl D a qry)
    yz.1 = D iStar ∧ (∀ c : Fin 2, yz.2 c = H c + γ c • D iStar) ∧
      vReinsPIReVerify H γ yz.1 yz.2 = true := by
  extract_lets prm D M γ iStar s_int s e5 eNeg kb H qry yz
  have hval : prm.Valid :=
    ⟨by decide, ⟨32770, by decide⟩, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have hkb : InspiRING.IsKeyBundle (m := 2) (q := 65541) (ℓ := 10) 2 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left])
  have hmax : prm.maxHeight = 4 := by
    change Finset.univ.sup (fun _ : Fin 3 => 4) = 4
    decide
  have hms : asymModSwitchNoiseBound 65541 8192 4096 4 1 = 24 := by decide
  have hpk : InspiRING.packNoiseBound 2 2 10 1 = 1440 := by decide
  refine vReinsPIRe_complete prm hval rfl (fun _ => rfl) rfl 1 1 1 s_int
    (fun i => by fin_cases i <;> decide) kb e5 eNeg hkb (fun _ i => by fin_cases i <;> decide)
    (fun _ i => by fin_cases i <;> decide) D a (fun _ _ => 1) (fun _ _ => by decide) M γ iStar ?_
  rw [hmax]
  change 2 * 7 * (4 * (7 - 1) * 1 + 4 * (7 - 1) ^ 2 / 7 * (65541 % 7) +
    InspiRING.packNoiseBound 2 2 10 1 + asymModSwitchNoiseBound 65541 8192 4096 4 1) +
      2 * (7 - 1) * (65541 % 7) < 65541
  rw [hms, hpk]
  decide

/-- Concrete boundary witnesses for `vReinsPIReVerify` (`p = 7, κ = 2, N = 4, W = 3`):
1. A forged record `yBad ≠ D iStar` paired with honest tags fails verification (`= false`).
2. Adapting the tags for a fixed `(M, γ)` witnesses that the cheating predicate
   `y' ≠ D iStar ∧ vReinsPIReVerify (M * D) γ y' z' = true` is satisfiable (`= true`). -/
theorem witness_vReinsPIRe_verify_boundary :
    let D : Matrix (Fin 4) (Fin 3) (ZMod 7) := !![1, 2, 3; 4, 5, 6; 2, 0, 4; 3, 6, 1]
    let M : Matrix (Fin 2) (Fin 4) (ZMod 7) := !![2, 1, 5, 3; 6, 4, 0, 2]
    let γ : Fin 2 → ZMod 7 := ![3, 5]
    let iStar : Fin 4 := ⟨2, by decide⟩
    let H := vReinsPIReDigest M D
    let yBad : Fin 3 → ZMod 7 := ![2, 0, 5]
    let zHonest : Fin 2 → Fin 3 → ZMod 7 := fun c => H c + γ c • D iStar
    let zCheat : Fin 2 → Fin 3 → ZMod 7 := fun c => H c + γ c • yBad
    yBad ≠ D iStar ∧
      vReinsPIReVerify H γ yBad zHonest = false ∧
      vReinsPIReVerify H γ yBad zCheat = true := by
  extract_lets D M γ iStar H yBad zHonest zCheat
  exact ⟨by decide, by decide, by decide⟩

/-! ### Canonical Wire Validation Positive & Negative Regression Tests -/

/-- Small non-power-of-two parameter bundle (`q = qReq = qA = 5, qB = 3, d = 4, ℓ = 2, P = 1,
N = ![2], W = 2`) with `102`-bit upload wire (`96` KSK bits + `6` body bits) and `20`-bit download
wire (`12` mask bits + `8` body bits). -/
private def wireSmallParams : ReInsPIReParams where
  m := 2
  q := 5
  p := 2
  bDec := 2
  ℓ := 2
  qA := 5
  qB := 3
  qReq := 5
  P := 1
  N := fun _ => 2
  W := 2

/-- Universal canonical wire rejection: any upload or download bitstream whose length differs from
the exact canonical bit count (including `[]`, truncated, and trailing-bit bitstreams) is rejected
with `none`, and any accepted bitstream uniquely re-encodes to itself. -/
theorem witness_reinspire_wire_canonical_universal (prm : ReInsPIReParams)
    [NeZero prm.q] [NeZero prm.qReq] [NeZero prm.qA] [NeZero prm.qB]
    (u : ReInsPIReUploadWire prm) (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB)
    (extra : List Bool) (hextra : extra ≠ []) :
    (∀ bits u', decodeReInsPIReUpload prm bits = some u' →
      encodeReInsPIReUpload prm u' = bits) ∧
    (∀ bits ans', decodeReInsPIReDownload prm bits = some ans' →
      encodeReInsPIReDownload prm ans' = bits) ∧
    decodeReInsPIReUpload prm (encodeReInsPIReUpload prm u ++ extra) = none ∧
    decodeReInsPIReDownload prm (encodeReInsPIReDownload prm ans ++ extra) = none := by
  refine ⟨fun bits u' h => (decodeReInsPIReUpload_eq_some_iff prm bits u').mp h,
    fun bits ans' h => (decodeReInsPIReDownload_eq_some_iff prm bits ans').mp h, ?_, ?_⟩
  · rw [Option.eq_none_iff_forall_ne_some]
    intro u' hu'
    have heq := (decodeReInsPIReUpload_eq_some_iff prm _ u').mp hu'
    have hlen := congrArg List.length heq
    rw [length_encodeReInsPIReUpload, List.length_append, length_encodeReInsPIReUpload] at hlen
    exact hextra (List.eq_nil_of_length_eq_zero (by omega))
  · rw [Option.eq_none_iff_forall_ne_some]
    intro ans' hans'
    have heq := (decodeReInsPIReDownload_eq_some_iff prm _ ans').mp hans'
    have hlen := congrArg List.length heq
    rw [length_encodeReInsPIReDownload, List.length_append, length_encodeReInsPIReDownload] at hlen
    exact hextra (List.eq_nil_of_length_eq_zero (by omega))

/-- Concrete discriminating regression tests for `decodeReInsPIReUpload` at non-power-of-two
moduli (`q = qReq = 5`, `102`-bit upload wire): canonical all-zero upload decodes (`isSome = true`),
while empty (`[]`), 1-bit-truncated, 1-bit-overlong, non-canonical key-bundle chunk
`5 = [true, false, true] >= q`, and non-canonical body chunk `5 >= q_req` all decode to `none`. -/
theorem witness_reinspire_upload_wire_discriminating :
    let prm := wireSmallParams
    let zeroUp := List.replicate 102 false
    let badKbChunk := [true, false, true] ++ List.replicate 99 false
    let badBodyChunk := List.replicate 96 false ++ [true, false, true, false, false, false]
    (decodeReInsPIReUpload prm zeroUp).isSome = true ∧
    decodeReInsPIReUpload prm [] = none ∧
    decodeReInsPIReUpload prm (List.replicate 101 false) = none ∧
    decodeReInsPIReUpload prm (List.replicate 103 false) = none ∧
    decodeReInsPIReUpload prm badKbChunk = none ∧
    decodeReInsPIReUpload prm badBodyChunk = none := by
  extract_lets prm zeroUp badKbChunk badBodyChunk
  have : NeZero prm.q := ⟨by decide⟩
  have : NeZero prm.qReq := ⟨by decide⟩
  have hc5 : Nat.clog 2 5 = 3 := by decide
  have hupLen (bits : List Bool) (h : bits.length ≠ 102) : decodeReInsPIReUpload prm bits = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun u hu => h <| by
      have hlen := congrArg List.length ((decodeReInsPIReUpload_eq_some_iff prm bits u).mp hu)
      have hcomm := length_encodeReInsPIReUpload prm u
      have h102 : 2 * prm.ℓ * 2 * prm.d * Nat.clog 2 prm.q +
          prm.totalRows * Nat.clog 2 prm.qReq = 102 := by
        dsimp only [prm, wireSmallParams, ReInsPIReParams.d, ReInsPIReParams.totalRows]
        simp [hc5]
      omega
  have hno5 : ∀ x : ZMod 5, (List.range 3).map x.val.testBit ≠ [true, false, true] := by decide
  have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  have hfr4 : List.finRange (2 ^ 2) =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
  refine ⟨?_, hupLen _ (by decide), hupLen _ (by decide), hupLen _ (by decide), ?_, ?_⟩
  · have hzero : encodeReInsPIReUpload prm
        ⟨⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩, fun _ _ => 0⟩ = zeroUp := by
      rw [encodeReInsPIReUpload_eq]
      decide
    rw [← hzero, decodeReInsPIReUpload_encode]
    rfl
  · refine Option.eq_none_iff_forall_ne_some.mpr fun u hu => ?_
    have htake := congrArg (List.take 3)
      ((encodeReInsPIReUpload_eq prm u).symm.trans
        ((decodeReInsPIReUpload_eq_some_iff prm _ u).mp hu))
    simp only [prm, wireSmallParams, ReInsPIReParams.d, badKbChunk, hc5, hfr2, hfr4,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at htake
    rw [List.take_left' (by simp), List.take_left' (by decide)] at htake
    exact hno5 (InspiRING.keyBundleArray u.kb ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨0, by decide⟩) htake
  · refine Option.eq_none_iff_forall_ne_some.mpr fun u hu => ?_
    have hslice := congrArg (fun l => (l.drop 96).take 3)
      ((encodeReInsPIReUpload_eq prm u).symm.trans
        ((decodeReInsPIReUpload_eq_some_iff prm _ u).mp hu))
    have hkbLen : ((List.finRange 2).flatMap fun k => (List.finRange prm.ℓ).flatMap fun j =>
        (List.finRange 2).flatMap fun c => (List.finRange prm.d).flatMap fun i =>
          (List.range (Nat.clog 2 prm.q)).map
            (InspiRING.keyBundleArray u.kb k j c i).val.testBit).length = 96 := by
      dsimp only [prm, wireSmallParams, ReInsPIReParams.d]
      simp [hc5, List.length_flatMap]
    have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
    rw [List.drop_left' hkbLen] at hslice
    simp only [prm, wireSmallParams, badBodyChunk, hc5, hfr1, hfr2,
      List.drop_left' (List.length_replicate), List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hslice
    rw [List.take_left' (by simp)] at hslice
    exact hno5 (u.bodies ⟨0, by decide⟩ ⟨0, by decide⟩) hslice

/-- Concrete discriminating regression tests for `decodeReInsPIReDownload` at non-power-of-two
moduli (`qA = 5, qB = 3`, `20`-bit download wire): canonical all-zero download decodes
(`isSome = true`), while empty (`[]`), 1-bit-truncated, 1-bit-overlong, non-canonical mask chunk
`5 = [true, false, true] >= q_a`, and non-canonical body chunk `3 = [true, true] >= q_b` all
decode to `none`. -/
theorem witness_reinspire_download_wire_discriminating :
    let prm := wireSmallParams
    let zeroDown := List.replicate 20 false
    let badMaskChunk := [true, false, true] ++ List.replicate 17 false
    let badDlBodyChunk := List.replicate 12 false ++ [true, true] ++ List.replicate 6 false
    (decodeReInsPIReDownload prm zeroDown).isSome = true ∧
    decodeReInsPIReDownload prm [] = none ∧
    decodeReInsPIReDownload prm (List.replicate 19 false) = none ∧
    decodeReInsPIReDownload prm (List.replicate 21 false) = none ∧
    decodeReInsPIReDownload prm badMaskChunk = none ∧
    decodeReInsPIReDownload prm badDlBodyChunk = none := by
  extract_lets prm zeroDown badMaskChunk badDlBodyChunk
  have : NeZero prm.qA := ⟨by decide⟩
  have : NeZero prm.qB := ⟨by decide⟩
  have hc5 : Nat.clog 2 5 = 3 := by decide
  have hc3 : Nat.clog 2 3 = 2 := by decide
  have hdlLen (bits : List Bool) (h : bits.length ≠ 20) : decodeReInsPIReDownload prm bits = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun a ha => h <| by
      have hlen := congrArg List.length ((decodeReInsPIReDownload_eq_some_iff prm bits a).mp ha)
      have hcomm := length_encodeReInsPIReDownload prm a
      have h20 : ((prm.P * prm.W + prm.d - 1) / prm.d) * prm.d *
          (Nat.clog 2 prm.qA + Nat.clog 2 prm.qB) = 20 := by
        dsimp only [prm, wireSmallParams, ReInsPIReParams.d]
        simp [hc5, hc3]
      omega
  have hno5 : ∀ x : ZMod 5, (List.range 3).map x.val.testBit ≠ [true, false, true] := by decide
  have hno3 : ∀ x : ZMod 3, (List.range 2).map x.val.testBit ≠ [true, true] := by decide
  have hfrNb : List.finRange prm.numBlocks = [⟨0, by decide⟩] := by decide
  have hfr4 : List.finRange (2 ^ 2) =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
  refine ⟨?_, hdlLen _ (by decide), hdlLen _ (by decide), hdlLen _ (by decide), ?_, ?_⟩
  · have hzero : encodeReInsPIReDownload prm (fun _ => ⟨0, 0⟩) = zeroDown := by
      rw [encodeReInsPIReDownload_eq]
      decide
    rw [← hzero, decodeReInsPIReDownload_encode]
    rfl
  · refine Option.eq_none_iff_forall_ne_some.mpr fun a ha => ?_
    have htake := congrArg (List.take 3)
      ((encodeReInsPIReDownload_eq prm a).symm.trans
        ((decodeReInsPIReDownload_eq_some_iff prm _ a).mp ha))
    rw [hfrNb] at htake
    simp only [prm, wireSmallParams, ReInsPIReParams.d, badMaskChunk, hc5, hfr4,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at htake
    rw [List.take_left' (by simp), List.take_left' (by decide)] at htake
    exact hno5 ((a ⟨0, by decide⟩).mask.coeffs ⟨0, by decide⟩) htake
  · refine Option.eq_none_iff_forall_ne_some.mpr fun a ha => ?_
    have hslice := congrArg (fun l => (l.drop 12).take 2)
      ((encodeReInsPIReDownload_eq prm a).symm.trans
        ((decodeReInsPIReDownload_eq_some_iff prm _ a).mp ha))
    have hmaskLen : ((List.finRange prm.d).flatMap fun i =>
        (List.range (Nat.clog 2 prm.qA)).map
          ((a ⟨0, by decide⟩).mask.coeffs i).val.testBit).length = 12 := by
      dsimp only [prm, wireSmallParams, ReInsPIReParams.d]
      simp [hc5, List.length_flatMap]
    rw [hfrNb] at hslice
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hslice
    rw [List.drop_left' hmaskLen] at hslice
    simp only [prm, wireSmallParams, ReInsPIReParams.d, badDlBodyChunk, hc3, hfr4,
      List.append_assoc, List.drop_left' (List.length_replicate), List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hslice
    rw [List.take_left' (by simp), List.take_left' (by decide)] at hslice
    exact hno3 ((a ⟨0, by decide⟩).body.coeffs ⟨0, by decide⟩) hslice

end CslibFrontierTests.Crypto.ComputationalPIRReInsPIRe
