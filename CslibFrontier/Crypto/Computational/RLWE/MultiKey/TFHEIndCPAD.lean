/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEGates
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEKeyLaw
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noise-Flooded IND-CPA^D Security and Full-Corruption Separation for Multi-Key TFHE

Bridges arbitrary-depth `k`-party Multi-Key TFHE Boolean-circuit evaluation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/TFHEGates.lean`) and the shared evaluation-key
law (`CslibFrontier/Crypto/Computational/RLWE/MultiKey/TFHEKeyLaw.lean`) with scalar integer
smudging simulation inside the `IND-CPA^D` framework
(`CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`). Background: multi-key and
threshold decryption smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012], multi-key TFHE
bootstrapping [ChenChillottiSong2019] and [ChillottiGamaGeorgievaIzabachene2016], and `IND-CPA^D`
security [LiMicciancio2021].

1. **Scalar LWE smudging simulation** (`mkLWESmudgePMF`, `mkLWESmudgeRealPMF`,
   `mkLWESmudgeSimPMF`, `mkLWEDecBool_of_mem_support_mkLWESmudgeReal`,
   `closeTo_mkLWESmudge_ideal`): reuses `ThresholdFHE.polySmudging_sum_sub_closeTo_of_ne_univ` at
   `d = 1` so one honest party `h ∉ C` absorbs scalar error `|e| ≤ B_e` with `CloseTo` distance
   `B_e / (2 * B_sm + 1)` (independent of `d` and `k`), while keeping `C`'s exposed scalar smudging
   coins identical; under `B_e + k * B_sm < q / 8`, every supported output decodes to the exact
   Boolean plaintext.
2. **Arbitrary-depth Multi-Key TFHE `IND-CPA^D` scheme** (`MKTFHEFloodParams`,
   `MKTFHEFloodParams.maxErrBd`, `MKTFHEPublicKey`, `MKTFHESecretKey`, `MKTFHEOp`,
   `mkTFHEEvalPlain`, `mkTFHEEvalCt`, `mkTFHEScheme`, `mkTFHEIdealDec`, `ValidMKTFHEPair`,
   `validMKTFHEPair_eval`, `mkTFHEScheme_dec_exact_and_closeTo_ideal`,
   `indCPADAdvantage_mkTFHEScheme_le`): supports `.const`, `.not` (zero PBS), and bootstrapped
   `.and`, `.or`, and `.xor` binary gates via `mkBootBinGate` and `materializeMKLWECt`. Every
   bootstrapped gate refreshes noise to the depth-independent constant `mkFullPBSNoiseBound`, so
   arbitrary-depth Boolean circuits satisfy
   `indCPADAdvantage ≤ indCPADSimAdvantage + 2 * q_D * (P.maxErrBd / (2 * P.smudgeBd + 1))` under
   one fixed scalar smudging radius `P.smudgeBd` for every proper coalition `C ≠ Finset.univ`.
3. **Full-corruption necessity separation** (`mkTFHEFullCorruptAdv`,
   `decQueryBounded_mkTFHEFullCorruptAdv`, `indCPADAdvantage_mkTFHE_fullCorrupt_eq_one`): when
   `C = Finset.univ`, the adversary holds every binary LWE secret `s_in i`, computes `lct.phase s`
   directly on one challenge ciphertext `Enc(some false, some true)`, and achieves exact
   `indCPADAdvantage = 1` in `0` decryption queries for arbitrary `P.smudgeBd : ℕ`.

## Scope

* This module proves a concrete statistical-simulation step `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`,
  not an end-to-end computational `IND-CPA^D` theorem: `INDCPADAdversary` is unbounded, and
  bounding `indCPADSimAdvantage` requires an `IsOraclePPT` witness, restricting `Enc(m₀, m₁)`
  queries to matching `Option` tags (both `none` or both `some`), and LWE / RLWE / circular
  security assumptions on the CRS, evaluation keys, and fresh ciphertexts under honest parties'
  keys outside `C`.
* `enc` encrypts directly under the full binary secret vector `sk.lwe` (joint symmetric-key model
  matching `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean`). `MKTFHEPublicKey` exposes
  `C`'s secret keys (`corruptRLWE`, `corruptLWE`) but not `C`'s uni-encryption randomness `r` or
  key-generation error coins. `dec` exposes the combined scalar output `mkLWECombine` paired with
  `C`'s semi-honest scalar smudging coins rather than individual honest partial shares (which depend
  on honest secret keys outside `C`). Active or malicious corruptions are outside scope.
* `closeTo_mkLWESmudge_ideal` and `indCPADAdvantage_mkTFHEScheme_le` require only
  `C ≠ Finset.univ` (no modulus wrap-around guard). Exact Boolean decoding in
  `mkLWEDecBool_of_mem_support_mkLWESmudgeReal` and `mkTFHEScheme_dec_exact_and_closeTo_ideal`
  additionally requires `B_e + k * B_sm < q / 8`.
* `indCPADAdvantage_mkTFHE_fullCorrupt_eq_one` holds for `C = Finset.univ` (including `k = 0`) and
  arbitrary `P.smudgeBd : ℕ` whenever `encErrLaw` is supported in `[-P.freshErrBd, P.freshErrBd]`.
  `ValidMKEvalKeys` from `MultiKey.TFHEGates` and `MKTFHEEvalKey`/`mkTFHEEvalKeyLaw` from
  `MultiKey.TFHEKeyLaw` are reused directly without alias wrappers.
* `mkTFHEScheme_dec_exact_and_closeTo_ideal` pairs exact Boolean decoding with `CloseTo`
  simulation; the witness section includes a closed 2-party proper-coalition witness (`C = {0}`),
  a closed full-corruption witness (`C = Finset.univ`, arbitrary `B_sm`), and boundary witnesses
  (`k = 0` and `q_D = 0`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkLWESmudgePMF`,
  `Cslib.Crypto.RLWE.MultiKey.mem_support_mkLWESmudgePMF`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWESmudgeRealPMF`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWESmudgeSimPMF`: scalar integer smudging law, its support
  characterization, and real/ideal combined multi-key LWE decryption transcripts.
* `Cslib.Crypto.RLWE.MultiKey.MKTFHEFloodParams`,
  `Cslib.Crypto.RLWE.MultiKey.MKTFHEFloodParams.maxErrBd`,
  `Cslib.Crypto.RLWE.MultiKey.MKTFHEPublicKey`, `Cslib.Crypto.RLWE.MultiKey.MKTFHESecretKey`,
  `Cslib.Crypto.RLWE.MultiKey.MKTFHEOp`: parameters, depth-independent error budget, public/corrupt
  and secret key records, and Boolean gate operations.
* `Cslib.Crypto.RLWE.MultiKey.mkTFHEEvalPlain`, `Cslib.Crypto.RLWE.MultiKey.mkTFHEEvalCt`,
  `Cslib.Crypto.RLWE.MultiKey.mkTFHEScheme`, `Cslib.Crypto.RLWE.MultiKey.mkTFHEIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.ValidMKTFHEPair`: computable plaintext/ciphertext evaluators,
  multi-key TFHE `ApproxHEScheme`, ideal simulator, and phase-error pairing invariant.
* `Cslib.Crypto.RLWE.MultiKey.mkTFHEFullCorruptAdv`: `0`-decryption-query adversary for
  `C = Finset.univ`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkLWEDecBool_of_mem_support_mkLWESmudgeReal`,
  `Cslib.Crypto.RLWE.MultiKey.closeTo_mkLWESmudge_ideal`: exact Boolean decoding and scalar
  `B_e / (2 * B_sm + 1)` proper-coalition smudging simulation.
* `Cslib.Crypto.RLWE.MultiKey.validMKTFHEPair_eval`: preservation of `ValidMKTFHEPair` across
  every operation in `MKTFHEOp` under the depth-independent bound `P.maxErrBd`.
* `Cslib.Crypto.RLWE.MultiKey.mkTFHEScheme_dec_exact_and_closeTo_ideal`: exact Boolean decoding
  paired with `CloseTo` simulation against `mkTFHEIdealDec`.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkTFHEScheme_le`: depth-, dimension-, and
  party-count-independent scalar-flooding `IND-CPA^D` statistical-simulation bound for any proper
  coalition `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkTFHEFullCorruptAdv`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkTFHE_fullCorrupt_eq_one`: `0`-query bound and
  exact advantage `1` separation under full corruption `C = Finset.univ` for arbitrary `B_sm`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT
  2012, LNCS 7237, pp. 483–501, Springer, 2012.
* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], Advances in Cryptology – ASIACRYPT 2019, Part II, LNCS 11922,
  pp. 446–472, Springer, 2019.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Scalar LWE Multi-Key Smudging Simulation -/

/-- Uniform scalar integer smudging distribution on `[-B, B] ⊆ ℤ`, wrapping
`Cslib.Probability.sampleBox (Fin 1) B`. -/
@[expose] noncomputable def mkLWESmudgePMF (B : ℕ) : PMF ℤ :=
  (ProbComp.eval (sampleBox (Fin 1) B)).map fun f => f 0

/-- Support characterization of `mkLWESmudgePMF B`: `e ∈ supp ↔ |e| ≤ B`. -/
theorem mem_support_mkLWESmudgePMF (B : ℕ) (e : ℤ) :
    e ∈ (mkLWESmudgePMF B).support ↔ |e| ≤ (B : ℤ) := by
  simp only [mkLWESmudgePMF, _root_.PMF.mem_support_map_iff, mem_support_eval_sampleBox_iff]
  exact ⟨fun ⟨f, hf, h0⟩ => h0 ▸ hf 0, fun he => ⟨fun _ => e, fun _ => he, rfl⟩⟩

/-- Real 1-round scalar multi-key LWE combined decryption transcript paired with corrupt
coalition `C`'s exposed scalar smudging coins. -/
@[expose] noncomputable def mkLWESmudgeRealPMF {k n q : ℕ} (B_sm : ℕ)
    (ct : MKLWECiphertext k n q) (s : Fin k → Fin n → ZMod q) (C : Finset (Fin k)) :
    PMF (ZMod q × ((i : C) → ℤ)) :=
  (piFin fun _ : Fin k => mkLWESmudgePMF B_sm).map fun e_sm =>
    (mkLWECombine ct fun i => mkLWEPartial i ct (s i) (e_sm i), fun i : C => e_sm i.val)

/-- Ideal 1-round scalar multi-key LWE combined decryption transcript given only `msg` and `C`
(syntactically independent of `ct`, `s`, and ciphertext error). -/
@[expose] noncomputable def mkLWESmudgeSimPMF {k q : ℕ} (B_sm : ℕ)
    (msg : ZMod q) (C : Finset (Fin k)) : PMF (ZMod q × ((i : C) → ℤ)) :=
  (piFin fun _ : Fin k => mkLWESmudgePMF B_sm).map fun e_sm =>
    (msg - ∑ i : Fin k, (e_sm i : ZMod q), fun i : C => e_sm i.val)

/-- Exact Boolean decoding for every supported output of `mkLWESmudgeRealPMF` whenever
`B_e + k * B_sm < q / 8`. -/
theorem mkLWEDecBool_of_mem_support_mkLWESmudgeReal {k n q B_e B_sm : ℕ}
    (s_in : Fin k → Fin n → Bool) (ct : MKLWECiphertext k n q) (bit : Bool)
    (C : Finset (Fin k)) (hB : B_e + k * B_sm < q / 8) (hct : MKEncryptsBool q s_in B_e ct bit)
    {y : ZMod q × ((i : C) → ℤ)}
    (hy : y ∈ (mkLWESmudgeRealPMF B_sm ct (fun i => TFHE.binarySecret q (s_in i)) C).support) :
    decide (y.1.val < q / 2) = bit := by
  simp only [mkLWESmudgeRealPMF, _root_.PMF.mem_support_map_iff,
    mem_support_piFin_iff] at hy
  obtain ⟨e_sm, hsm, rfl⟩ := hy
  exact mkLWEDecodeBool_of_encryptsBool e_sm
    (fun i => (mem_support_mkLWESmudgePMF B_sm (e_sm i)).mp (hsm i)) hB hct

/-- Proper-coalition scalar LWE smudging simulation: for any `C ≠ Finset.univ` and `ct` with
`ct.phase s = msg + e` and `|e| ≤ B_e`, `mkLWESmudgeRealPMF` and `mkLWESmudgeSimPMF` satisfy
`CloseTo` within `B_e / (2 * B_sm + 1)` (independent of `d` and `k`, with no wrap-around guard). -/
theorem closeTo_mkLWESmudge_ideal {k n q B_e B_sm : ℕ}
    (ct : MKLWECiphertext k n q) (s : Fin k → Fin n → ZMod q)
    (msg : ZMod q) (e : ℤ) (hph : ct.phase s = msg + (e : ZMod q)) (he : |e| ≤ (B_e : ℤ))
    (C : Finset (Fin k)) (hC : C ≠ Finset.univ) :
    CloseTo (mkLWESmudgeRealPMF B_sm ct s C) (mkLWESmudgeSimPMF B_sm msg C)
      ((((B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  let proj : (Fin k → Negacyclic ℤ 1) → Fin k → ℤ := fun p i => (p i).coeffs 0
  have hpi : (piFin fun _ : Fin k => mkLWESmudgePMF B_sm) =
      (piFintype fun _ : Fin k => ThresholdFHE.polyUniformPMF 1 B_sm).map proj := by
    have hcoeff : mkLWESmudgePMF B_sm =
        (ThresholdFHE.polyUniformPMF 1 B_sm).map (fun p => p.coeffs 0) := by
      rw [ThresholdFHE.polyUniformPMF, _root_.PMF.map_comp]
      rfl
    rw [hcoeff, piFintype_eq_map_piFin _ (Equiv.refl (Fin k)), _root_.PMF.map_comp]
    exact piFin_map _ (fun _ (p : Negacyclic ℤ 1) => p.coeffs 0)
  let f : Negacyclic ℤ 1 × ((i : C) → Negacyclic ℤ 1) → ZMod q × ((i : C) → ℤ) :=
    fun p => (msg + ((p.1.coeffs 0 : ℤ) : ZMod q), fun i => (p.2 i).coeffs 0)
  let ep : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => e
  have hL : mkLWESmudgeRealPMF B_sm ct s C =
      ((piFintype fun _ : Fin k => ThresholdFHE.polyUniformPMF 1 B_sm).map fun e_sm =>
        (ep - ∑ i : Fin k, e_sm i, fun i : C => e_sm i.val)).map f := by
    rw [mkLWESmudgeRealPMF, hpi, _root_.PMF.map_comp, _root_.PMF.map_comp]
    refine congrArg (fun g => (piFintype _).map g) (funext fun e_sm => Prod.ext ?_ rfl)
    simp only [Function.comp_apply, f, proj, ep, mkLWECombine_eq, hph, Negacyclic.coeffs_sub,
      Negacyclic.coeffs_sum, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum]
    ring
  have hR : mkLWESmudgeSimPMF B_sm msg C =
      ((piFintype fun _ : Fin k => ThresholdFHE.polyUniformPMF 1 B_sm).map fun e_sm =>
        (-(∑ i : Fin k, e_sm i), fun i : C => e_sm i.val)).map f := by
    rw [mkLWESmudgeSimPMF, hpi, _root_.PMF.map_comp, _root_.PMF.map_comp]
    refine congrArg (fun g => (piFintype _).map g) (funext fun e_sm => Prod.ext ?_ rfl)
    simp only [Function.comp_apply, f, proj, Negacyclic.coeffs_neg, Negacyclic.coeffs_sum,
      Pi.neg_apply, Finset.sum_apply, Int.cast_neg, Int.cast_sum, sub_eq_add_neg]
  rw [hL, hR]
  refine ((ThresholdFHE.polySmudging_sum_sub_closeTo_of_ne_univ (d := 1) (B_e := B_e) (B_sm := B_sm)
    C hC ep fun _ => he).map f).mono (le_of_eq ?_)
  push_cast
  simp only [one_mul]

/-! ### 2. Multi-Key TFHE Parameters, Keys, Operations, and Scheme -/

/-- Parameters for an arbitrary-depth `k`-party noise-flooded Multi-Key TFHE Boolean-circuit
scheme with per-party LWE dimension `n`, RLWE ring dimension `d`, and modulus `q`. -/
structure MKTFHEFloodParams (k d q ℓ n ℓ_ks : ℕ) where
  /-- Divisibility `8 ∣ q` making Boolean phases `±(q / 8)` exact eighths of `q`. -/
  hq8 : 8 ∣ q
  /-- Base exponent `b` of the bootstrapping gadget. -/
  b : ℕ
  /-- Base exponent `bKs` of the LWE key-switching gadget. -/
  bKs : ℕ
  /-- Bootstrapping gadget completeness (required only when `k ≠ 0`). -/
  hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b)
  /-- Key-switching gadget completeness (required only when `k ≠ 0`). -/
  hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * bKs)
  /-- Coefficientwise `ℓ_∞` bound on per-party RLWE secret keys. -/
  sBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on uni-encryption auxiliary randomness. -/
  rBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on public-key and uni-encryption errors. -/
  keyErrBd : ℕ
  /-- Entrywise `ℓ_∞` bound on LWE key-switching errors. -/
  ksErrBd : ℕ
  /-- Magnitude bound on fresh scalar LWE encryption errors. -/
  freshErrBd : ℕ
  /-- Per-party uniform scalar integer smudging radius applied during combined decryption. -/
  smudgeBd : ℕ
  /-- Uniform bootstrapping noise-margin guard covering all binary gates and secret weights. -/
  hmargin : TFHE.BootBinGate.and.marginOK d q
    (max freshErrBd
      (mkFullPBSNoiseBound k n d b ℓ sBd rBd keyErrBd keyErrBd keyErrBd bKs ℓ_ks ksErrBd)) (k * n)

/-- Fixed, depth-independent `ℓ_∞` error bound maintained across fresh encryptions and
arbitrary-depth Boolean circuits. -/
@[expose] def MKTFHEFloodParams.maxErrBd {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) : ℕ :=
  max P.freshErrBd
    (mkFullPBSNoiseBound k n d P.b ℓ P.sBd P.rBd P.keyErrBd P.keyErrBd P.keyErrBd
      P.bKs ℓ_ks P.ksErrBd)

/-- Public-key view for corrupt coalition `C`: exposes `C`'s RLWE and binary LWE secret keys
alongside the shared evaluation key and per-party LWE key-switching keys. -/
structure MKTFHEPublicKey (k d q ℓ n ℓ_ks : ℕ) (C : Finset (Fin k)) where
  /-- RLWE secret keys of the corrupt coalition `C`. -/
  corruptRLWE : (i : C) → Negacyclic ℤ d
  /-- Binary LWE secret keys of the corrupt coalition `C`. -/
  corruptLWE : (i : C) → Fin n → Bool
  /-- Shared CRS vectors, per-party public keys, and uni-encryption bootstrapping keys. -/
  evalKey : MKTFHEEvalKey k d q ℓ n
  /-- Per-party LWE key-switching keys. -/
  ksk : Fin k → TFHE.LWEKeySwitchKey d n q ℓ_ks

/-- Full secret-key tuple held by the challenger: per-party RLWE and binary LWE secrets. -/
structure MKTFHESecretKey (k d n : ℕ) where
  /-- Per-party integer RLWE secret keys. -/
  rlwe : Fin k → Negacyclic ℤ d
  /-- Per-party binary LWE secret keys. -/
  lwe : Fin k → Fin n → Bool

/-- Homomorphic Boolean operations supported by `mkTFHEScheme`. -/
inductive MKTFHEOp : Type
  /-- Trivial constant Boolean ciphertext (zero bootstrapping). -/
  | const (bit : Bool)
  /-- Homomorphic negation (zero bootstrapping). -/
  | not
  /-- Bootstrapped binary AND gate (`mkBootBinGate ... .and`). -/
  | and
  /-- Bootstrapped binary OR gate (`mkBootBinGate ... .or`). -/
  | or
  /-- Bootstrapped binary XOR gate (`mkBootBinGate ... .xor`). -/
  | xor

/-- Plaintext semantics of `MKTFHEOp` on `Option Bool` (returning `none` on arity or `none`
input mismatch). -/
@[expose] def mkTFHEEvalPlain (op : MKTFHEOp) (inputs : List (Option Bool)) : Option Bool :=
  match op, inputs with
  | .const bit, [] => some bit
  | .not, [some x] => some (!x)
  | .and, [some x₁, some x₂] => some (x₁ && x₂)
  | .or, [some x₁, some x₂] => some (x₁ || x₂)
  | .xor, [some x₁, some x₂] => some (Bool.xor x₁ x₂)
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, materializing every `.not` and bootstrapped gate
output via `materializeMKLWECt`. -/
@[expose] def mkTFHEEvalCt {k d q ℓ n ℓ_ks : ℕ} {C : Finset (Fin k)}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (pk : MKTFHEPublicKey k d q ℓ n ℓ_ks C)
    (op : MKTFHEOp) (inputs : List (Option (MKLWECiphertext k n q))) :
    Option (MKLWECiphertext k n q) :=
  let _ : NeZero d := ⟨fun h => by simpa [h, TFHE.BootBinGate.marginOK] using P.hmargin⟩
  match op, inputs with
  | .const bit, [] => some ⟨0, (TFHE.boolPhase q bit : ZMod q)⟩
  | .not, [some ct] => some (materializeMKLWECt ⟨-ct.masks, -ct.body⟩)
  | .and, [some c₁, some c₂] =>
      some (mkBootBinGate P.b P.bKs pk.evalKey.crsA pk.evalKey.crsA'
        pk.evalKey.pk pk.evalKey.bk pk.ksk .and c₁ c₂)
  | .or, [some c₁, some c₂] =>
      some (mkBootBinGate P.b P.bKs pk.evalKey.crsA pk.evalKey.crsA'
        pk.evalKey.pk pk.evalKey.bk pk.ksk .or c₁ c₂)
  | .xor, [some c₁, some c₂] =>
      some (mkBootBinGate P.b P.bKs pk.evalKey.crsA pk.evalKey.crsA'
        pk.evalKey.pk pk.evalKey.bk pk.ksk .xor c₁ c₂)
  | _, _ => none

/-- Arbitrary-depth `k`-party noise-flooded Multi-Key TFHE `ApproxHEScheme` over `Option Bool`.
`PK` exposes corrupt coalition `C`'s secrets alongside the shared evaluation and key-switching keys;
`Out` pairs `mkLWECombine` with `C`'s semi-honest scalar smudging coins. -/
@[expose] noncomputable def mkTFHEScheme {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (C : Finset (Fin k))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (sLWELaw : PMF (Fin n → Bool))
    (rLaw keyErrLaw : PMF (Negacyclic ℤ d)) (kskErrLaw encErrLaw : PMF ℤ) :
    ApproxHEScheme (Option Bool) (Option (MKLWECiphertext k n q))
      (MKTFHEPublicKey k d q ℓ n ℓ_ks C) (MKTFHESecretKey k d n)
      MKTFHEOp (Option (ZMod q × ((i : C) → ℤ))) where
  keyGen :=
    letI : NeZero q := ⟨fun h => by simpa [h, TFHE.BootBinGate.marginOK] using P.hmargin⟩
    let rLawK := piFin fun _ : Fin k => piFin fun _ : Fin n => rLaw
    let ebLawK := piFin fun _ : Fin k => piFin fun _ : Fin ℓ => keyErrLaw
    let edLawK := piFin fun _ : Fin k => piFin fun _ : Fin n =>
      piFin fun _ : Fin ℓ => keyErrLaw
    let kskErrK := piFin fun _ : Fin k => piFin fun _ : Fin d =>
      piFin fun _ : Fin ℓ_ks => kskErrLaw
    (piFin fun _ : Fin k => sRLWELaw).bind fun s =>
      (piFin fun _ : Fin k => sLWELaw).bind fun s_in =>
        (mkTFHEEvalKeyLaw P.b s s_in rLawK ebLawK edLawK edLawK).bind fun ek =>
          (PMF.uniformOfFintype (Fin k → Fin d → Fin ℓ_ks → Fin n → ZMod q)).bind fun a_ks =>
            kskErrK.map fun e_ksk =>
              let ksk := fun i => ⟨fun j t =>
                TFHE.lweEncrypt (TFHE.binarySecret q (s_in i)) (a_ks i j t)
                  ((2 ^ (t.val * P.bKs) : ZMod q) * (castPoly (q := q) (s i)).coeffs j +
                    (e_ksk i j t : ZMod q))⟩
              ⟨⟨fun i => s i.val, fun i => s_in i.val, ek, ksk⟩, ⟨s, s_in⟩⟩
  enc _ sk msg :=
    match msg with
    | none => PMF.pure none
    | some bit =>
        letI : NeZero q := ⟨fun h => by simpa [h, TFHE.BootBinGate.marginOK] using P.hmargin⟩
        (PMF.uniformOfFintype (Fin k → Fin n → ZMod q)).bind fun a =>
          encErrLaw.map fun e =>
            some ⟨a, ∑ i : Fin k, a i ⬝ᵥ TFHE.binarySecret q (sk.lwe i) +
              ((TFHE.boolPhase q bit + e : ℤ) : ZMod q)⟩
  evalPlain := mkTFHEEvalPlain
  evalCt := mkTFHEEvalCt P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some lct =>
        (mkLWESmudgeRealPMF P.smudgeBd lct (fun i => TFHE.binarySecret q (sk.lwe i)) C).map some

/-- Plaintext-only ideal decryption simulator for `mkTFHEScheme`, reusing `mkLWESmudgeSimPMF`. -/
@[expose] noncomputable def mkTFHEIdealDec {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (C : Finset (Fin k))
    (_pk : MKTFHEPublicKey k d q ℓ n ℓ_ks C) (msg : Option Bool) :
    PMF (Option (ZMod q × ((i : C) → ℤ))) :=
  match msg with
  | none => PMF.pure none
  | some bit => (mkLWESmudgeSimPMF P.smudgeBd ((TFHE.boolPhase q bit : ℤ) : ZMod q) C).map some

/-- Phase-error invariant pairing an optional Boolean plaintext with an optional multi-key LWE
ciphertext under the depth-independent error bound `P.maxErrBd`. -/
@[expose] def ValidMKTFHEPair {k d q ℓ n ℓ_ks : ℕ} (P : MKTFHEFloodParams k d q ℓ n ℓ_ks)
    (s_in : Fin k → Fin n → Bool) (msg : Option Bool) (ct : Option (MKLWECiphertext k n q)) :
    Prop :=
  match msg, ct with
  | none, none => True
  | some bit, some lct => MKEncryptsBool q s_in P.maxErrBd lct bit
  | some _, none => False
  | none, some _ => False

private theorem validMKEvalKeys_of_mem_support {k d q ℓ n ℓ_ks : ℕ} {C : Finset (Fin k)}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks)
    {sRLWELaw : PMF (Negacyclic ℤ d)} {sLWELaw : PMF (Fin n → Bool)}
    {rLaw keyErrLaw : PMF (Negacyclic ℤ d)} {kskErrLaw encErrLaw : PMF ℤ}
    (hs : ∀ s ∈ sRLWELaw.support, ∀ p, |s.coeffs p| ≤ (P.sBd : ℤ))
    (hr : ∀ r ∈ rLaw.support, ∀ p, |r.coeffs p| ≤ (P.rBd : ℤ))
    (hkey : ∀ e ∈ keyErrLaw.support, ∀ p, |e.coeffs p| ≤ (P.keyErrBd : ℤ))
    (hksk : ∀ e ∈ kskErrLaw.support, |e| ≤ (P.ksErrBd : ℤ))
    {kp : KeyPair (MKTFHEPublicKey k d q ℓ n ℓ_ks C) (MKTFHESecretKey k d n)}
    (hkp : kp ∈
      (mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw).keyGen.support) :
    ValidMKEvalKeys P.b P.bKs P.sBd P.rBd P.keyErrBd P.keyErrBd P.keyErrBd P.ksErrBd
      kp.pk.evalKey.crsA kp.pk.evalKey.crsA' kp.sk.rlwe kp.sk.lwe
      kp.pk.evalKey.pk kp.pk.evalKey.bk kp.pk.ksk := by
  dsimp only [mkTFHEScheme] at hkp
  supp_cases hkp with ⟨s, hs_m, s_in, _, ek, hek_m, a_ks, e_ksk, hk_m, rfl⟩
  dsimp only [mkTFHEEvalKeyLaw] at hek_m
  supp_cases hek_m with ⟨a, a', r, hr_m, eb, heb_m, ed, hed_m, ef, hef_m, rfl⟩
  simp only [mem_support_piFin_iff] at hs_m hr_m heb_m hed_m hef_m hk_m
  exact ⟨P.hq_g, P.hq_ks, fun i => hs _ (hs_m i),
    ⟨eb, fun _ => isKSK_kskEncrypt _ _ _ _ _, fun i t => hkey _ (heb_m i t)⟩,
    ⟨r, ed, ef, fun _ _ => ⟨isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
      fun i j => hr _ (hr_m i j), fun i j t => hkey _ (hed_m i j t),
      fun i j t => hkey _ (hef_m i j t)⟩,
    ⟨e_ksk, fun _ _ _ => TFHE.phase_lweEncrypt _ _ _, fun i j t => hksk _ (hk_m i j t)⟩⟩

private theorem gate_margin_of_params {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (s_in : Fin k → Fin n → Bool) (op : TFHE.BootBinGate) :
    op.marginOK d q P.maxErrBd (∑ i : Fin k, BitString.weight (s_in i)) := by
  have hwt : ∑ i : Fin k, BitString.weight (s_in i) ≤ k * n := by
    calc ∑ i : Fin k, BitString.weight (s_in i)
        ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => BitString.weight_le_length _
      _ = k * n := by simp
  have h := P.hmargin
  unfold TFHE.BootBinGate.marginOK at h ⊢
  change 16 * d * P.maxErrBd + 2 * q * (1 + k * n) < d * q at h
  have hmul : q * (1 + ∑ i : Fin k, BitString.weight (s_in i)) ≤ q * (1 + k * n) :=
    Nat.mul_le_mul_left q (Nat.add_le_add_left hwt 1)
  simp only [mul_assoc] at h ⊢
  cases op <;> linarith [hmul, Nat.zero_le (q * (1 + k * n))]

/-! ### 3. Preservation, Exact Decryption, IND-CPA^D Bound, and Full-Corruption Separation -/

/-- Preservation of `ValidMKTFHEPair` across all operations in `MKTFHEOp` under the single
depth-independent error bound `P.maxErrBd`. -/
theorem validMKTFHEPair_eval {k d q ℓ n ℓ_ks : ℕ} {C : Finset (Fin k)}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) {pk : MKTFHEPublicKey k d q ℓ n ℓ_ks C}
    {sk : MKTFHESecretKey k d n}
    (op : MKTFHEOp)
    (hkeys : op = .and ∨ op = .or ∨ op = .xor →
      ValidMKEvalKeys P.b P.bKs P.sBd P.rBd P.keyErrBd P.keyErrBd P.keyErrBd P.ksErrBd
        pk.evalKey.crsA pk.evalKey.crsA' sk.rlwe sk.lwe pk.evalKey.pk pk.evalKey.bk pk.ksk)
    (ms : List (Option Bool)) (cts : List (Option (MKLWECiphertext k n q)))
    (h : List.Forall₂ (ValidMKTFHEPair P sk.lwe) ms cts) :
    ValidMKTFHEPair P sk.lwe (mkTFHEEvalPlain op ms) (mkTFHEEvalCt P pk op cts) := by
  let _ : NeZero d := ⟨fun h => by simpa [h, TFHE.BootBinGate.marginOK] using P.hmargin⟩
  have hgate (g : TFHE.BootBinGate) (hop : op = .and ∨ op = .or ∨ op = .xor)
      {b₁ b₂ : Bool} {c₁ c₂ : MKLWECiphertext k n q}
      (h₁ : MKEncryptsBool q sk.lwe P.maxErrBd c₁ b₁)
      (h₂ : MKEncryptsBool q sk.lwe P.maxErrBd c₂ b₂) :
      MKEncryptsBool q sk.lwe P.maxErrBd
        (mkBootBinGate P.b P.bKs pk.evalKey.crsA pk.evalKey.crsA'
          pk.evalKey.pk pk.evalKey.bk pk.ksk g c₁ c₂) (g.eval b₁ b₂) := by
    obtain ⟨e, hph, he⟩ := encryptsBool_mkBootBinGate P.hq8 (hkeys hop) g
      (gate_margin_of_params P sk.lwe g) h₁ h₂
    exact ⟨e, hph, he.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op with
    | const bit => exact ⟨0, by simp [MKLWECiphertext.phase, mkLWEPhase], by simp⟩
    | not | and | or | xor => trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    cases op with
    | not =>
      obtain ⟨e, hph, he⟩ := h1
      refine ⟨-e, ?_, by simpa only [abs_neg] using he⟩
      rw [materializeMKLWECt_eq]
      simp only [MKLWECiphertext.phase, mkLWEPhase, Pi.neg_apply, neg_dotProduct,
        Finset.sum_neg_distrib]
      rw [show -_ - -∑ i, _ = -(MKLWECiphertext.phase (fun i => TFHE.binarySecret q (sk.lwe i)) _)
        by simp only [MKLWECiphertext.phase, mkLWEPhase]; ring, hph]
      cases ‹Bool› <;> simp only [TFHE.boolPhase, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, Int.cast_add, Int.cast_neg] <;> ring
    | const _ | and | or | xor => trivial
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    cases op with
    | and => exact hgate .and (Or.inl rfl) h1 h2
    | or => exact hgate .or (Or.inr (Or.inl rfl)) h1 h2
    | xor => exact hgate .xor (Or.inr (Or.inr rfl)) h1 h2
    | const _ | not => trivial
  · cases op <;> simp only [mkTFHEEvalPlain, mkTFHEEvalCt, ValidMKTFHEPair]

/-- Combined exact Boolean decoding and proper-coalition scalar smudging simulation for
`mkTFHEScheme.dec`: under `P.maxErrBd + k * P.smudgeBd < q / 8`, every supported output decodes
to `bit`, and for any `C ≠ Finset.univ`, real and ideal distributions are `CloseTo` within
`P.maxErrBd / (2 * P.smudgeBd + 1)` (independent of `d`, `k`, and circuit depth). -/
theorem mkTFHEScheme_dec_exact_and_closeTo_ideal {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (C : Finset (Fin k))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (sLWELaw : PMF (Fin n → Bool))
    (rLaw keyErrLaw : PMF (Negacyclic ℤ d)) (kskErrLaw encErrLaw : PMF ℤ)
    (pk : MKTFHEPublicKey k d q ℓ n ℓ_ks C) (sk : MKTFHESecretKey k d n)
    (bit : Bool) (lct : MKLWECiphertext k n q) (hct : MKEncryptsBool q sk.lwe P.maxErrBd lct bit) :
    (P.maxErrBd + k * P.smudgeBd < q / 8 →
      ∀ y ∈ ((mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw).dec
        sk (some lct)).support,
        ∃ comb coins, y = some (comb, coins) ∧ decide (comb.val < q / 2) = bit) ∧
    (C ≠ Finset.univ →
      CloseTo ((mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw).dec
          sk (some lct))
        (mkTFHEIdealDec P C pk (some bit))
        ((((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  refine ⟨fun hdec y hy => ?_, fun hC => ?_⟩
  · dsimp only [mkTFHEScheme] at hy
    rw [_root_.PMF.mem_support_map_iff] at hy
    obtain ⟨⟨comb, coins⟩, hmem, rfl⟩ := hy
    exact ⟨comb, coins, rfl, mkLWEDecBool_of_mem_support_mkLWESmudgeReal
      sk.lwe lct bit C hdec hct hmem⟩
  · obtain ⟨e, hph, he⟩ := hct
    rw [Int.cast_add] at hph
    exact (closeTo_mkLWESmudge_ideal (B_sm := P.smudgeBd) lct
      (fun i => TFHE.binarySecret q (sk.lwe i)) ((TFHE.boolPhase q bit : ℤ) : ZMod q)
      e hph he C hC).map some

/-- Depth-, dimension-, and party-count-independent `IND-CPA^D` statistical-simulation bound for
arbitrary-depth Multi-Key TFHE Boolean circuits against any proper coalition `C ≠ Finset.univ`.
This is a statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_mkTFHEScheme_le {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (C : Finset (Fin k)) (hC : C ≠ Finset.univ)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (sLWELaw : PMF (Fin n → Bool))
    (rLaw keyErrLaw : PMF (Negacyclic ℤ d)) (kskErrLaw encErrLaw : PMF ℤ)
    (hs : ∀ s ∈ sRLWELaw.support, ∀ p, |s.coeffs p| ≤ (P.sBd : ℤ))
    (hr : ∀ r ∈ rLaw.support, ∀ p, |r.coeffs p| ≤ (P.rBd : ℤ))
    (hkey : ∀ e ∈ keyErrLaw.support, ∀ p, |e.coeffs p| ≤ (P.keyErrBd : ℤ))
    (hksk : ∀ e ∈ kskErrLaw.support, |e| ≤ (P.ksErrBd : ℤ))
    (henc : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ))
    (A : INDCPADAdversary (Option Bool) (Option (MKLWECiphertext k n q))
      (MKTFHEPublicKey k d q ℓ n ℓ_ks C) MKTFHEOp (Option (ZMod q × ((i : C) → ℤ))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw) A ≤
      indCPADSimAdvantage (mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw)
        (mkTFHEIdealDec P C) A +
      2 * (q_D : ℝ≥0) * ((P.maxErrBd : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  indCPADAdvantage_le_sim_add_two_mul
    (mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw) (mkTFHEIdealDec P C)
    (fun pk sk b st =>
      ValidMKEvalKeys P.b P.bKs P.sBd P.rBd P.keyErrBd P.keyErrBd P.keyErrBd P.ksErrBd
        pk.evalKey.crsA pk.evalKey.crsA' sk.rlwe sk.lwe pk.evalKey.pk pk.evalKey.bk pk.ksk ∧
      ∀ entry ∈ st.entries,
        ValidMKTFHEPair P sk.lwe (if b then entry.msg1 else entry.msg0) entry.ct)
    ((P.maxErrBd : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0))
    ⟨fun _ kp hkp => ⟨validMKEvalKeys_of_mem_support P hs hr hkey hksk hkp,
       fun _ hm => by simp at hm⟩,
     fun b kp _ st m₀ m₁ ct hst hct => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         match hm : (if b then m₁ else m₀) with
         | none =>
           rw [hm] at hct
           dsimp only [mkTFHEScheme] at hct
           exact (PMF.mem_support_pure_iff _ _).mp hct ▸ trivial
         | some bit =>
           rw [hm] at hct
           dsimp only [mkTFHEScheme] at hct
           supp_cases hct with ⟨a, e, he, rfl⟩
           exact ⟨e, by simp [MKLWECiphertext.phase, mkLWEPhase],
             (henc e he).trans (Nat.cast_le.mpr (le_max_left _ _))⟩⟩,
     fun b kp _ st op idxs es hst hmap => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         dsimp only [mkTFHEScheme]
         rw [show (if b then mkTFHEEvalPlain op (es.map INDCPADEntry.msg1)
             else mkTFHEEvalPlain op (es.map INDCPADEntry.msg0)) =
             mkTFHEEvalPlain op (es.map fun e => if b then e.msg1 else e.msg0) by
               cases b <;> rfl]
         exact validMKTFHEPair_eval P op (fun _ => hst.1) _ _ (List.forall₂_map_left_iff.mpr
           (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he =>
             hst.2 e (mem_of_mapM_getElem? hmap e he))))⟩,
     fun b kp _ st idx entry hst hidx heq => by
       have hvp := hst.2 entry (List.mem_of_getElem? hidx)
       rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]]
         at hvp
       match hm : entry.msg0, hc : entry.ct with
       | none, none =>
         dsimp only [mkTFHEScheme, mkTFHEIdealDec]
         exact (CloseTo.refl _).mono zero_le
       | some _, none | none, some _ => exact (hm ▸ hc ▸ hvp).elim
       | some bit, some lct =>
         exact ((mkTFHEScheme_dec_exact_and_closeTo_ideal P C sRLWELaw sLWELaw rLaw keyErrLaw
           kskErrLaw encErrLaw kp.pk kp.sk bit lct
           (by simpa only [hm, hc, ValidMKTFHEPair] using hvp)).2 hC)⟩ A hq

/-- Concrete `0`-decryption-query full-corruption adversary for `C = Finset.univ`: queries one
challenge ciphertext `Enc(some false, some true)` and directly evaluates the sign bit of its phase
using all `k` exposed binary LWE secrets. -/
@[expose] def mkTFHEFullCorruptAdv {k d q ℓ n ℓ_ks : ℕ} {C : Finset (Fin k)}
    (hC : C = Finset.univ) :
    INDCPADAdversary (Option Bool) (Option (MKLWECiphertext k n q))
      (MKTFHEPublicKey k d q ℓ n ℓ_ks C) MKTFHEOp (Option (ZMod q × ((i : C) → ℤ))) :=
  fun pk => do
    let ct ← ProbOracleComp.query (INDCPADQuery.enc (some false) (some true))
    return match ct with
      | some lct =>
          let s : Fin k → Fin n → ZMod q :=
            fun i => TFHE.binarySecret q (pk.corruptLWE ⟨i, hC ▸ Finset.mem_univ i⟩)
          decide ((lct.phase s).val < q / 2)
      | none => false

/-- `mkTFHEFullCorruptAdv` makes `0` decryption queries. -/
theorem decQueryBounded_mkTFHEFullCorruptAdv {k d q ℓ n ℓ_ks : ℕ} {C : Finset (Fin k)}
    (hC : C = Finset.univ) :
    DecQueryBounded (mkTFHEFullCorruptAdv (d := d) (q := q) (ℓ := ℓ) (n := n) (ℓ_ks := ℓ_ks) hC)
      0 := fun _ => by
  unfold mkTFHEFullCorruptAdv
  simpa only [decQueryCost_enc, add_zero] using
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some false) (some true))).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private theorem indCPADRealGame_mkTFHE_fullCorrupt {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (C : Finset (Fin k)) (hC : C = Finset.univ)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (sLWELaw : PMF (Fin n → Bool))
    (rLaw keyErrLaw : PMF (Negacyclic ℤ d)) (kskErrLaw encErrLaw : PMF ℤ)
    (henc : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ)) (b : Bool) :
    indCPADRealGame (mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw) b
      (mkTFHEFullCorruptAdv hC) = PMF.pure b := by
  have hB : P.freshErrBd + k * 0 < q / 8 := by
    have hm := P.hmargin
    unfold TFHE.BootBinGate.marginOK at hm
    have h1 : d * (16 * P.freshErrBd) < d * q := by
      have hle : P.freshErrBd ≤ P.maxErrBd := le_max_left _ _
      change 16 * d * P.maxErrBd + 2 * q * (1 + k * n) < d * q at hm
      have hmul : 16 * d * P.freshErrBd ≤ 16 * d * P.maxErrBd := Nat.mul_le_mul_left _ hle
      rw [show d * (16 * P.freshErrBd) = 16 * d * P.freshErrBd by ring]
      linarith [Nat.zero_le (2 * q * (1 + k * n))]
    have h2 : 16 * P.freshErrBd < q := Nat.lt_of_mul_lt_mul_left h1
    obtain ⟨Δ, hΔ⟩ := P.hq8
    omega
  unfold indCPADRealGame mkTFHEFullCorruptAdv
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    indCPADOracle, mkTFHEScheme, PMF.map, Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_).trans (PMF.bind_const _ _)
  supp_cases hkp with ⟨s, _, s_in, _, ek, _, a_ks, e_ksk, _, rfl⟩
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans (PMF.bind_const _ _)
  have hdec_bit (bit : Bool) (a : Fin k → Fin n → ZMod q) (e : ℤ) (he : e ∈ encErrLaw.support) :
      decide ((MKLWECiphertext.phase (fun i => TFHE.binarySecret q (s_in i))
        ⟨a, ∑ i : Fin k, a i ⬝ᵥ TFHE.binarySecret q (s_in i) +
          ((TFHE.boolPhase q bit + e : ℤ) : ZMod q)⟩).val < q / 2) = bit := by
    have hct' : MKEncryptsBool q s_in P.freshErrBd
        ⟨a, ∑ i : Fin k, a i ⬝ᵥ TFHE.binarySecret q (s_in i) +
          ((TFHE.boolPhase q bit + e : ℤ) : ZMod q)⟩ bit :=
      ⟨e, by simp [MKLWECiphertext.phase, mkLWEPhase], henc e he⟩
    simpa only [mkLWEDecodeBool, mkLWECombine_eq, Int.cast_zero, Finset.sum_const_zero,
      sub_zero] using mkLWEDecodeBool_of_encryptsBool (B_sm := 0) (fun _ => 0)
        (fun _ => by simp) hB hct'
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hct ⊢
  · supp_cases hct with ⟨a, e, he, rfl⟩
    exact congrArg PMF.pure (hdec_bit false a e he)
  · supp_cases hct with ⟨a, e, he, rfl⟩
    exact congrArg PMF.pure (hdec_bit true a e he)

/-- Full-corruption necessity separation: when `C = Finset.univ` (including `k = 0`),
`mkTFHEFullCorruptAdv` achieves exact `IND-CPA^D` advantage `1` in `0` decryption queries for
arbitrary `P.smudgeBd : ℕ`. -/
theorem indCPADAdvantage_mkTFHE_fullCorrupt_eq_one {k d q ℓ n ℓ_ks : ℕ}
    (P : MKTFHEFloodParams k d q ℓ n ℓ_ks) (C : Finset (Fin k)) (hC : C = Finset.univ)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (sLWELaw : PMF (Fin n → Bool))
    (rLaw keyErrLaw : PMF (Negacyclic ℤ d)) (kskErrLaw encErrLaw : PMF ℤ)
    (henc : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ)) :
    indCPADAdvantage (mkTFHEScheme P C sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw)
      (mkTFHEFullCorruptAdv hC) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_mkTFHE_fullCorrupt P C hC sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw
      henc false,
    indCPADRealGame_mkTFHE_fullCorrupt P C hC sRLWELaw sLWELaw rLaw keyErrLaw kskErrLaw encErrLaw
      henc true]
  simp [Game.advantage, Game.succProbability]

/-! ### 4. Closed Non-Vacuous and Boundary Witnesses -/

private def witTFHEParams (B_sm : ℕ) : MKTFHEFloodParams 2 8 1048576 20 1 20 where
  hq8 := by decide
  b := 1
  bKs := 1
  hq_g := fun _ => by decide
  hq_ks := fun _ => by decide
  sBd := 1
  rBd := 1
  keyErrBd := 1
  ksErrBd := 1
  freshErrBd := 1
  smudgeBd := B_sm
  hmargin := by
    simp only [TFHE.BootBinGate.marginOK, mkFullPBSNoiseBound, mkExtProdNoiseBound,
      mkLWEKSNoiseBound]
    norm_num

-- Witness W1a (Proper-coalition `C = {0}` arbitrary-depth Multi-Key TFHE): `k = 2, n = 1, d = 8`,
-- `q = 2 ^ 20 = 1048576, b = b_ks = 1, ℓ = ℓ_ks = 20, B_* = 1, freshErrBd = 1`,
-- `maxErrBd = 11200`, `smudgeBd = 44800`: distinct nonzero secrets, nonzero masks/errors,
-- bootstrapped `.and` and `.xor` gates refreshing noise to `11200`, exact Boolean decoding
-- (`100800 < 131072 = q / 8`), `CloseTo` slack `< 1 / 8`, and `2`-query `IND-CPA^D` statistical
-- slack `2 * 2 * (11200 / 89601) < 1 / 2 < 1`.
private example :
    let P := witTFHEParams 44800
    let C : Finset (Fin 2) := {0}
    let polyLaw := ThresholdFHE.polyUniformPMF 8 1
    let intLaw := mkLWESmudgePMF 1
    let sInLaw : PMF (Fin 1 → Bool) := PMF.uniformOfFintype (Fin 1 → Bool)
    let s : Fin 2 → Negacyclic ℤ 8 :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0],
        Negacyclic.ofCoeffs ![0, 1, 1, -1, 1, 0, 0, -1]]
    let s_in : Fin 2 → Fin 1 → Bool := ![![true], ![false]]
    let r : Fin 2 → Fin 1 → Negacyclic ℤ 8 :=
      fun _ _ => Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 1, -1]
    let e : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, 0, -1]
    let a : Fin 20 → Negacyclic (ZMod 1048576) 8 :=
      fun t => Negacyclic.ofCoeffs ![(t.val + 1 : ℕ), 0, 2, 0, 1, 0, 0, 3]
    let a' : Fin 20 → Negacyclic (ZMod 1048576) 8 :=
      fun t => Negacyclic.ofCoeffs ![3, (t.val + 1 : ℕ), 0, 1, 0, 2, 0, 0]
    let ek : MKTFHEEvalKey 2 8 1048576 20 1 :=
      ⟨a, a',
       fun i => mkPKOfErr 1 a (castPoly (s i)) (fun _ => e),
       fun i j => mkUniEncOfErr 1 a a' (castPoly (s i)) (castPoly (r i j))
         (if s_in i j then 1 else 0) (fun _ => e) (fun _ => e)⟩
    let a_ks (i : Fin 2) (j : Fin 8) (t : Fin 20) : Fin 1 → ZMod 1048576 :=
      fun _ => ((i.val + 1) * (j.val + 1) * (t.val + 1) : ℕ)
    let ksk : Fin 2 → TFHE.LWEKeySwitchKey 8 1 1048576 20 := fun i =>
      ⟨fun j t => TFHE.lweEncrypt (TFHE.binarySecret 1048576 (s_in i)) (a_ks i j t)
        ((2 ^ (t.val * 1) : ZMod 1048576) * (castPoly (q := 1048576) (s i)).coeffs j + 1)⟩
    let pk : MKTFHEPublicKey 2 8 1048576 20 1 20 C :=
      ⟨fun i => s i.val, fun i => s_in i.val, ek, ksk⟩
    let sk : MKTFHESecretKey 2 8 1 := ⟨s, s_in⟩
    let ct₁ : MKLWECiphertext 2 1 1048576 := ⟨![fun _ => 17, fun _ => 23], 131090⟩
    let ct₂ : MKLWECiphertext 2 1 1048576 := ⟨![fun _ => 29, fun _ => 31], 131100⟩
    let A : INDCPADAdversary (Option Bool) (Option (MKLWECiphertext 2 1 1048576))
        (MKTFHEPublicKey 2 8 1048576 20 1 20 C) MKTFHEOp
        (Option (ZMod 1048576 × ((i : C) → ℤ))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some true) (some false))
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some true) (some true))
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKTFHEOp.and [0, 1])
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKTFHEOp.xor [2, 1])
        let _ ← ProbOracleComp.query (INDCPADQuery.dec 2)
        let _ ← ProbOracleComp.query (INDCPADQuery.dec 3)
        return true
    s 0 ≠ s 1 ∧ s_in 0 ≠ s_in 1 ∧ P.maxErrBd = 11200 ∧
      (∃ ct_out, mkTFHEEvalCt P pk .xor [mkTFHEEvalCt P pk .and [some ct₁, some ct₂], some ct₂] =
          some ct_out ∧
        (∀ y ∈ ((mkTFHEScheme P C polyLaw sInLaw polyLaw polyLaw intLaw intLaw).dec
            sk (some ct_out)).support,
          ∃ comb coins, y = some (comb, coins) ∧ decide (comb.val < 1048576 / 2) = false) ∧
        CloseTo ((mkTFHEScheme P C polyLaw sInLaw polyLaw polyLaw intLaw intLaw).dec
            sk (some ct_out))
          (mkTFHEIdealDec P C pk (some false))
          ((((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) ∧
      2 * (2 : ℝ≥0) * ((P.maxErrBd : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) < 1 / 2 ∧
      indCPADAdvantage (mkTFHEScheme P C polyLaw sInLaw polyLaw polyLaw intLaw intLaw) A ≤
        indCPADSimAdvantage (mkTFHEScheme P C polyLaw sInLaw polyLaw polyLaw intLaw intLaw)
          (mkTFHEIdealDec P C) A +
        2 * (2 : ℝ≥0) * ((P.maxErrBd : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  intro P C polyLaw intLaw sInLaw s s_in r e a a' ek a_ks ksk pk sk ct₁ ct₂ A
  have hC : C ≠ Finset.univ := by decide
  have hmax : P.maxErrBd = 11200 := by
    simp [P, MKTFHEFloodParams.maxErrBd, witTFHEParams, mkFullPBSNoiseBound, mkExtProdNoiseBound,
      mkLWEKSNoiseBound]
  have he : ∀ p : Fin 8, |e.coeffs p| ≤ (1 : ℤ) := fun p => by fin_cases p <;> decide
  have hkeys : ValidMKEvalKeys 1 1 1 1 1 1 1 1 a a' s s_in ek.pk ek.bk ksk :=
    { hq_g := fun _ => by decide
      hq_ks := fun _ => by decide
      hs := fun i p => by fin_cases i <;> fin_cases p <;> decide
      hpk := ⟨fun _ _ => e, fun _ => isKSK_kskEncrypt _ _ _ _ _, fun _ _ => he⟩
      hbk := ⟨r, fun _ _ _ => e, fun _ _ _ => e,
        fun _ _ => ⟨isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
        fun _ _ p => by fin_cases p <;> decide, fun _ _ _ => he, fun _ _ _ => he⟩
      hksk := ⟨fun _ _ _ => 1, fun _ _ _ => TFHE.phase_lweEncrypt _ _ _, fun _ _ _ => by simp⟩ }
  have h1 : ValidMKTFHEPair P s_in (some true) (some ct₁) := ⟨1, by decide, by norm_num [hmax]⟩
  have h2 : ValidMKTFHEPair P s_in (some true) (some ct₂) := ⟨-1, by decide, by norm_num [hmax]⟩
  have hxor := validMKTFHEPair_eval P (pk := pk) (sk := sk) .xor (fun _ => hkeys)
    [some true, some true] [mkTFHEEvalCt P pk .and [some ct₁, some ct₂], some ct₂]
    (.cons (validMKTFHEPair_eval P (pk := pk) (sk := sk) .and (fun _ => hkeys)
      [some true, some true] [some ct₁, some ct₂] (.cons h1 (.cons h2 .nil))) (.cons h2 .nil))
  cases hct : mkTFHEEvalCt P pk .xor [mkTFHEEvalCt P pk .and [some ct₁, some ct₂], some ct₂] with
  | none =>
    rw [hct] at hxor
    exact hxor.elim
  | some ct_out =>
    rw [hct] at hxor
    have hdec := mkTFHEScheme_dec_exact_and_closeTo_ideal P C polyLaw sInLaw polyLaw polyLaw
      intLaw intLaw pk sk false ct_out hxor
    have hpoly : ∀ p ∈ polyLaw.support, ∀ i : Fin 8, |p.coeffs i| ≤ (1 : ℤ) :=
      fun p hp => (ThresholdFHE.mem_support_polyUniformPMF 8 1 p).mp hp
    have hint : ∀ x ∈ intLaw.support, |x| ≤ (1 : ℤ) :=
      fun x hx => (mem_support_mkLWESmudgePMF 1 x).mp hx
    have hq : DecQueryBounded A 2 := fun _ => by
      have hqt (q : INDCPADQuery (Option Bool) MKTFHEOp) :=
        ProbOracleComp.isCostBounded_query
          (spec := indCPADSpec (Option Bool) (Option (MKLWECiphertext 2 1 1048576)) MKTFHEOp
            (Option (ZMod 1048576 × ((i : C) → ℤ)))) decQueryCost q
      simpa only [decQueryCost_enc, decQueryCost_eval, decQueryCost_dec] using
        (hqt (INDCPADQuery.enc (some true) (some false))).bind fun _ =>
        (hqt (INDCPADQuery.enc (some true) (some true))).bind fun _ =>
        (hqt (INDCPADQuery.eval MKTFHEOp.and [0, 1])).bind fun _ =>
        (hqt (INDCPADQuery.eval MKTFHEOp.xor [2, 1])).bind fun _ =>
        (hqt (INDCPADQuery.dec 2)).bind fun _ =>
        (hqt (INDCPADQuery.dec 3)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    refine ⟨by decide, by decide, hmax,
      ⟨ct_out, rfl, hdec.1 (by rw [hmax]; norm_num [P, witTFHEParams]), hdec.2 hC⟩,
      by rw [hmax]; norm_num [P, witTFHEParams],
      by simpa only [Nat.cast_ofNat] using
        indCPADAdvantage_mkTFHEScheme_le P C hC polyLaw sInLaw polyLaw polyLaw intLaw intLaw
          hpoly hpoly hpoly hint hint A hq⟩

-- Witness W1b (Full-corruption separation `C = Finset.univ` for arbitrary `B_sm : ℕ`):
-- `0` decryption queries and exact `indCPADAdvantage = 1` under active random error laws.
private example (B_sm : ℕ) :
    let P := witTFHEParams B_sm
    let C : Finset (Fin 2) := Finset.univ
    let polyLaw := ThresholdFHE.polyUniformPMF 8 1
    let intLaw := mkLWESmudgePMF 1
    let sInLaw : PMF (Fin 1 → Bool) := PMF.uniformOfFintype (Fin 1 → Bool)
    DecQueryBounded (mkTFHEFullCorruptAdv (d := 8) (q := 1048576) (ℓ := 20) (n := 1)
      (ℓ_ks := 20) (C := C) rfl) 0 ∧
    indCPADAdvantage (mkTFHEScheme P C polyLaw sInLaw polyLaw polyLaw intLaw intLaw)
      (mkTFHEFullCorruptAdv rfl) = 1 :=
  ⟨decQueryBounded_mkTFHEFullCorruptAdv rfl,
   indCPADAdvantage_mkTFHE_fullCorrupt_eq_one _ _ rfl _ _ _ _ _ _
     fun x hx => (mem_support_mkLWESmudgePMF 1 x).mp hx⟩

-- Witness W2 (Degenerate boundaries `k = 0` and `q_D = 0, C = ∅`): zero PBS noise and exact
-- advantage `1` under `k = 0` (vacuous gadget guards), and zero statistical slack at `q_D = 0`.
private example :
    let P0 : MKTFHEFloodParams 0 8 16 0 1 0 :=
      ⟨by decide, 0, 0, fun h => (h rfl).elim, fun h => (h rfl).elim,
       0, 0, 0, 0, 0, 0, by simp [TFHE.BootBinGate.marginOK, mkFullPBSNoiseBound,
         mkLWEKSNoiseBound]⟩
    let P1 := witTFHEParams 44800
    let C1 : Finset (Fin 2) := ∅
    let polyLaw := ThresholdFHE.polyUniformPMF 8 1
    let intLaw := mkLWESmudgePMF 1
    let sInLaw : PMF (Fin 1 → Bool) := PMF.uniformOfFintype (Fin 1 → Bool)
    let A0 : INDCPADAdversary (Option Bool) (Option (MKLWECiphertext 2 1 1048576))
        (MKTFHEPublicKey 2 8 1048576 20 1 20 C1) MKTFHEOp
        (Option (ZMod 1048576 × ((i : C1) → ℤ))) := fun _ => pure true
    P0.maxErrBd = 0 ∧
    indCPADAdvantage (mkTFHEScheme P0 ∅ (PMF.pure 0) (PMF.pure fun _ => false)
        (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)) (mkTFHEFullCorruptAdv rfl) = 1 ∧
    indCPADAdvantage (mkTFHEScheme P1 C1 polyLaw sInLaw polyLaw polyLaw intLaw intLaw) A0 ≤
      indCPADSimAdvantage (mkTFHEScheme P1 C1 polyLaw sInLaw polyLaw polyLaw intLaw intLaw)
        (mkTFHEIdealDec P1 C1) A0 + 0 := by
  intro P0 P1 C1 polyLaw intLaw sInLaw A0
  have hpoly : ∀ p ∈ polyLaw.support, ∀ i : Fin 8, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (ThresholdFHE.mem_support_polyUniformPMF 8 1 p).mp hp
  have hint : ∀ x ∈ intLaw.support, |x| ≤ (1 : ℤ) :=
    fun x hx => (mem_support_mkLWESmudgePMF 1 x).mp hx
  have hq : DecQueryBounded A0 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  refine ⟨by simp [MKTFHEFloodParams.maxErrBd, P0, mkFullPBSNoiseBound, mkLWEKSNoiseBound],
    indCPADAdvantage_mkTFHE_fullCorrupt_eq_one P0 ∅ rfl _ _ _ _ _ _ fun x hx => by
      simp [(PMF.mem_support_pure_iff _ _).mp hx, P0], ?_⟩
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    indCPADAdvantage_mkTFHEScheme_le P1 C1 (by decide) polyLaw sInLaw polyLaw polyLaw
      intLaw intLaw hpoly hpoly hpoly hint hint A0 hq

end Cslib.Crypto.RLWE.MultiKey
