/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Native
import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Tests for Ring-LWE and Module-LWE Encryption, Native Codecs, and Secret Sampling

Concrete boundary and failure witnesses for:
1. Polynomial message encoding, threshold boundary, and RLWE/MLWE encryption round-trips and
   `(k + 1) × k` ciphertext embedding.
2. Certified native key generation and decryption edge dimensions (`k = 0`, `n = 0`, `q = 1`,
   128-bit modulus, strict threshold `7` vs `8`, and malformed `decodeIntBin` fallbacks).
3. Uniform-secret decryption success rate (`7/16` over `ZMod 16`, i.e., `9/16` failure rate),
   zero-noise column-space distinguishing (`56/81 > 2/3`), and simultaneous small-secret CBD
   bounded-noise correctness and `ModuleLWE` advantage bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ModuleEncryption

open Cslib Cslib.Crypto Cslib.Probability ProbComp Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### 1. Encoding thresholds, RLWE/MLWE round-trip, and ciphertext embedding -/

-- Over `ZMod 17` (`q / 4 = 4`), error 3 decodes cleanly while error 5 flips `false` to `true`.
example : encodePolyMsg 17 ![false, true, true, false] = (![0, 8, 8, 0] : Fin 4 → ZMod 17) ∧
    decodePolyMsg (encodePolyMsg 17 ![false] + ![5]) = ![true] := by decide

private abbrev mlweA : Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 41) :=
  !![![13, 4], ![7, 22]; ![5, 19], ![31, 2]]
private abbrev mlweS : Fin 2 → Fin 2 → ZMod 41 := ![![1, -1], ![1, 0]]
private abbrev mlweE : Fin 2 → Fin 2 → ZMod 41 := ![![0, 1], ![-1, 1]]
private abbrev mlweR : Fin 2 → Fin 2 → ZMod 41 := ![![1, 1], ![-1, 0]]
private abbrev mlweE₁ : Fin 2 → Fin 2 → ZMod 41 := ![![1, 0], ![0, -1]]
private abbrev mlweE₂ : Fin 2 → ZMod 41 := ![-1, 1]

example :
    let pk := moduleLWEKeyGen mlweA mlweS mlweE
    moduleLWEDecrypt mlweS (moduleLWEEncrypt pk mlweR mlweE₁ mlweE₂ ![true, false]) =
        ![true, false] ∧
      extendCiphertext (moduleLWEEncrypt pk mlweR mlweE₁ mlweE₂ ![true, false]) =
        ModuleLWE.sample (extendPublicKeyMatrix pk) mlweR (Fin.cons mlweE₂ mlweE₁) +
          Fin.cons (encodePolyMsg 41 ![true, false]) 0 := by decide

/-! ### 2. Native decryption and key-generation edge cases -/

example :
    ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool) → List Bool,
      ComputableInPolyTime run
        (encProd (encProd (encProd encUnary encUnary) encNat)
          (encProd encBits encBits)) encBits ∧
      run (((0, 2), 29), (ModuleSIS.encodeVec (0 : Fin 0 → Fin 2 → ℤ),
        SIS.encodeMatrix (extendCiphertext ((0, ![7, 8]) : ModuleLWECiphertext 0 2 29)))) =
        [false, true] ∧
      run (((1, 0), 29), (ModuleSIS.encodeVec (0 : Fin 1 → Fin 0 → ℤ),
        SIS.encodeMatrix (extendCiphertext ((0, 0) : ModuleLWECiphertext 1 0 29)))) = [] ∧
      run (((1, 2), 1), (ModuleSIS.encodeVec (![![0, 0]]),
        SIS.encodeMatrix (extendCiphertext ((0, 0) : ModuleLWECiphertext 1 2 1)))) =
        [false, false] := by
  obtain ⟨run, hnative, hrun⟩ := exists_computableInPolyTime_moduleLWEDecrypt
  refine ⟨run, hnative, ?_, ?_, ?_⟩
  · rw [hrun 0 2 29 (by decide)]; decide
  · rw [hrun 1 0 29 (by decide)]; rfl
  · rw [hrun 1 2 1 (by decide)]; decide

example : ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool,
    ComputableInPolyTime run
      (encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits (encProd encBits encBits))) encBits ∧
    run (((2, 2), 6),
      (ModuleSIS.encodeMatrix (!![![1, 2], ![3, 1]; ![2, 1], ![1, 1]] :
        Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 6)),
        (ModuleSIS.encodeVec (![![-1, 2], ![3, -2]]),
          ModuleSIS.encodeVec (![![1, -1], ![-2, 3]])))) =
      ModuleLWE.encodeSample
        ((!![![1, 2], ![3, 1]; ![2, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 6)),
          ![![1, 2], ![5, 1]]) ∧
    run (((1, 1), 2 ^ 128 + 1),
      (ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (2 ^ 128 + 1))),
        (ModuleSIS.encodeVec (![![2 ^ 128]]), ModuleSIS.encodeVec (![![-1]])))) =
      ModuleLWE.encodeSample
        ((0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (2 ^ 128 + 1))), ![![-1]]) := by
  obtain ⟨run, hnative, hrun⟩ := exists_computableInPolyTime_moduleLWEKeyGen
  refine ⟨run, hnative, ?_, ?_⟩
  · rw [hrun 2 2 6 (by decide)]; congr 1; decide
  · rw [hrun 1 1 (2 ^ 128 + 1) (by decide)]; congr 1; decide

example : decodeIntBin [] = 0 ∧ decodeIntBin [true] = 0 ∧
    decodeIntBin [true, false, false] = 0 := by decide

/-! ### 3. Uniform-secret success rate (`7/16`, `9/16` failure) vs small-secret CBD witnesses -/

example : (![![1, -1]] : Fin 1 → Fin 2 → ZMod 32) ∈
    (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 2 => LWE.noiseLaw 5 1).support := by
  rw [PMF.mem_support_pi_iff]; intro j
  rw [PMF.mem_support_pi_iff]; intro i
  fin_cases j; fin_cases i <;> apply (PMF.mem_support_map_iff _ _ _).mpr
  · exact ⟨1, (mem_support_sampleCenteredBinomial_iff 1 1).mpr (by decide), rfl⟩
  · exact ⟨-1, (mem_support_sampleCenteredBinomial_iff 1 (-1)).mpr (by decide), rfl⟩

private def outcome (a s r : ZMod 16) : Bool :=
  moduleLWEDecrypt (![![s]])
    (moduleLWEEncrypt (moduleLWEKeyGen (!![![a]]) (![![s]]) (![![1]]))
      (![![r]]) (![![1]]) (![1]) (![true])) 0

private theorem outcome_eq (a s r : ZMod 16) :
    outcome a s r = decide (4 < (9 + r - s).valMinAbs.natAbs) := by
  have hphase :
      (moduleLWEEncrypt (moduleLWEKeyGen (!![![a]]) (![![s]]) (![![1]]))
        (![![r]]) (![![1]]) (![1]) (![true])).2 -
        innerPoly (moduleLWEEncrypt (moduleLWEKeyGen (!![![a]]) (![![s]]) (![![1]]))
          (![![r]]) (![![1]]) (![1]) (![true])).1 (![![s]]) = ![9 + r - s] := by
    rw [moduleLWEDecrypt_phase_eq]
    ext i; fin_cases i
    simpa [encodePolyMsg, innerPoly, negacyclicMul, rotMatrix, Pi.smul_apply,
      smul_eq_mul, Function.comp_def, Matrix.vecHead] using
      (show (8 : ZMod 16) + (r - s + 1) = 9 + r - s by ring)
  unfold outcome moduleLWEDecrypt
  rw [hphase]
  rfl

-- With uniform secrets and errors 1 over `ZMod 16`, decryption of `true` succeeds only `7/16`.
example (a : ZMod 16) : (do
    let s ← PMF.uniformOfFintype (ZMod 16)
    let r ← PMF.uniformOfFintype (ZMod 16)
    pure (outcome a s r)) true = (7 / 16 : ℝ≥0∞) := by
  have hunif (s : ZMod 16) :
      (PMF.uniformOfFintype (ZMod 16)).map (outcome a s) =
        (PMF.uniformOfFintype (ZMod 16)).map (fun x => decide (4 < x.valMinAbs.natAbs)) := by
    calc
      _ = ((PMF.uniformOfFintype (ZMod 16)).map (· + (9 - s))).map
          (fun x => decide (4 < x.valMinAbs.natAbs)) := by
        rw [PMF.map_comp]
        congr 1 with r : 1
        rw [outcome_eq]; congr 4; change 9 + r - s = r + (9 - s); ring
      _ = _ := by rw [PMF.uniformOfFintype_map_add_right]
  have hlaw : (do
      let s ← PMF.uniformOfFintype (ZMod 16)
      let r ← PMF.uniformOfFintype (ZMod 16)
      pure (outcome a s r)) =
        (PMF.uniformOfFintype (ZMod 16)).map (fun x => decide (4 < x.valMinAbs.natAbs)) := by
    change (PMF.uniformOfFintype (ZMod 16)).bind
      (fun s => (PMF.uniformOfFintype (ZMod 16)).map (outcome a s)) = _
    simp only [hunif, PMF.bind_const]
  rw [hlaw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  change (PMF.uniformOfFintype (ZMod 16)).toOuterMeasure
    {x | decide (4 < x.valMinAbs.natAbs) = true} = _
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (fun x : ZMod 16 =>
      decide (4 < x.valMinAbs.natAbs) = true)).card = 7 := by decide
  simp only [Set.mem_ofPred_eq] at *
  rw [hcard]
  norm_num [div_eq_mul_inv]

-- Positive witness: on the same bounded-support CBD `secretLaw`/`ephemeralLaw` (`k = 1, n = 2,
-- q = 32, η = 1`), `moduleLWEDecrypt_moduleLWEEncrypt_eq_of_bounds` holds across the full support
-- while `advantage_realEncryptionView_uniform_le` and `advantage_realEncryptionView_msg_le`
-- instantiate simultaneously on the exact same laws.
example (A : Matrix (Fin 1) (Fin 1) (Fin 2 → ZMod 32))
    (m₀ m₁ : Fin 2 → Bool)
    (D : ModuleLWEPublicKey 1 2 32 × ModuleLWECiphertext 1 2 32 → Game) :
    let noise : PMF (Fin 2 → ZMod 32) := PMF.pi fun _ : Fin 2 => LWE.noiseLaw 5 1
    let cbdSecret : PMF (Fin 1 → Fin 2 → ZMod 32) := PMF.pi fun _ : Fin 1 => noise
    (∀ s ∈ cbdSecret.support, ∀ r ∈ cbdSecret.support,
      ∀ e ∈ cbdSecret.support, ∀ e₁ ∈ cbdSecret.support, ∀ e₂ ∈ noise.support,
        moduleLWEDecrypt s (moduleLWEEncrypt (moduleLWEKeyGen A s e) r e₁ e₂ m₀) = m₀) ∧
    Game.advantage ((realEncryptionView 1 2 32 noise m₀ cbdSecret cbdSecret).bind D)
        ((uniformEncryptionView 1 2 32).bind D) ≤
      Game.advantage
        ((ModuleLWE.sampleLaw cbdSecret (PMF.pi fun _ : Fin 1 => noise)).bind fun pk =>
          (encryptionViewOfKeyLaw (PMF.pure pk) noise m₀ cbdSecret).bind D)
        ((PMF.uniformOfFintype (ModuleLWEPublicKey 1 2 32)).bind fun pk =>
          (encryptionViewOfKeyLaw (PMF.pure pk) noise m₀ cbdSecret).bind D) +
      Game.advantage
        ((ModuleLWE.sampleLaw cbdSecret (PMF.pi fun _ : Fin 2 => noise)).bind
          (D ∘ unextendMaskedSample m₀))
        ((PMF.uniformOfFintype
          (Matrix (Fin 2) (Fin 1) (Fin 2 → ZMod 32) × (Fin 2 → Fin 2 → ZMod 32))).bind
          (D ∘ unextendMaskedSample m₀)) ∧
    Game.advantage ((realEncryptionView 1 2 32 noise m₀ cbdSecret cbdSecret).bind D)
        ((realEncryptionView 1 2 32 noise m₁ cbdSecret cbdSecret).bind D) ≤
      Game.advantage ((realEncryptionView 1 2 32 noise m₀ cbdSecret cbdSecret).bind D)
        ((uniformEncryptionView 1 2 32).bind D) +
      Game.advantage ((realEncryptionView 1 2 32 noise m₁ cbdSecret cbdSecret).bind D)
        ((uniformEncryptionView 1 2 32).bind D) := by
  intro noise cbdSecret
  have hsec {v : Fin 1 → Fin 2 → ZMod 32} (hv : v ∈ cbdSecret.support) :
      ModuleSIS.inInfNormBound 1 v :=
    moduleLWECenteredBinomial_inInfNormBound (by decide) hv
  have he₂ {v : Fin 2 → ZMod 32} (hv : v ∈ noise.support) : SIS.inInfNormBound 1 v := by
    have hpi : (fun _ : Fin 1 => v) ∈ cbdSecret.support := by
      rw [PMF.mem_support_pi_iff]
      intro _
      exact hv
    exact hsec hpi 0
  refine ⟨fun s hs r hr e he e₁ he₁ e₂ h2 =>
      moduleLWEDecrypt_moduleLWEEncrypt_eq_of_bounds (by decide) A (hsec hs) (hsec hr)
        (hsec he) (hsec he₁) (he₂ h2) m₀,
    advantage_realEncryptionView_uniform_le noise m₀ cbdSecret cbdSecret D,
    advantage_realEncryptionView_msg_le noise m₀ m₁ cbdSecret cbdSecret D⟩

-- Positive witness exercising generalized `publicKey_indistinguishable_of_decisionModuleLWE`
-- under `DecisionModuleLWEWith` with an explicit CBD secret law family.
example (k n w η : ℕ → ℕ)
    (h : DecisionModuleLWEWith k k n (fun s => 2 ^ w s)
      (fun s => PMF.pi fun _ : Fin (k s) => PMF.pi fun _ : Fin (n s) => LWE.noiseLaw (w s) (η s))
      (fun s => PMF.pi fun _ : Fin (k s) => PMF.pi fun _ : Fin (n s) =>
        LWE.noiseLaw (w s) (η s))) :
    ComputationallyIndistinguishable
      (fun s => (moduleLWEPublicKeyLaw (k s) (n s) (2 ^ w s)
        (PMF.pi fun _ : Fin (n s) => LWE.noiseLaw (w s) (η s))
        (PMF.pi fun _ : Fin (k s) => PMF.pi fun _ : Fin (n s) =>
          LWE.noiseLaw (w s) (η s))).map ModuleLWE.encodeSample)
      (ModuleLWE.uniformEnsemble k k n (fun s => 2 ^ w s)) :=
  publicKey_indistinguishable_of_decisionModuleLWE k n (fun s => 2 ^ w s)
    (fun s => PMF.pi fun _ : Fin (k s) => PMF.pi fun _ : Fin (n s) => LWE.noiseLaw (w s) (η s))
    (fun s => PMF.pi fun _ : Fin (n s) => LWE.noiseLaw (w s) (η s)) h

-- Negative witness (`B_e = 0` at `k = 1, n = 1, q = 3`): testing column-space membership
-- distinguishes Hop 2 (`hybridEncryptionView` with zero noise) from `uniformEncryptionView`
-- with exact advantage `56 / 81 > 2 / 3 = 1 - 3⁻¹`.
example (ephemeralLaw : PMF (Fin 1 → Fin 1 → ZMod 3)) :
    let colTest : ModuleLWEPublicKey 1 1 3 × ModuleLWECiphertext 1 1 3 → Bool :=
      fun p => decide (∃ r : ZMod 3, p.1.1 0 0 0 * r = p.2.1 0 0 ∧ p.1.2 0 0 * r = p.2.2 0)
    let D : ModuleLWEPublicKey 1 1 3 × ModuleLWECiphertext 1 1 3 → Game :=
      fun p => PMF.pure (colTest p)
    Game.advantage ((hybridEncryptionView 1 1 3 (PMF.pure 0) ![false] ephemeralLaw).bind D)
      ((uniformEncryptionView 1 1 3).bind D) = 56 / 81 := by
  intro colTest D
  have hpi0 : (PMF.pi fun _ : Fin 1 => (PMF.pure (0 : Fin 1 → ZMod 3))) = PMF.pure 0 := by
    ext v
    by_cases hv : v = 0
    · subst hv
      simp [PMF.pi_apply]
    · have h0 : v 0 ≠ 0 := by
        intro h
        exact hv (funext fun i => Fin.eq_zero i ▸ h)
      simp [PMF.pi_apply, hv, h0]
  have hhyb : (hybridEncryptionView 1 1 3 (PMF.pure 0) ![false] ephemeralLaw).bind D =
      PMF.pure true := by
    simp only [hybridEncryptionView, encryptionViewOfKeyLaw, hpi0, D,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_bind]
    have htrue (pk : ModuleLWEPublicKey 1 1 3) (r : Fin 1 → Fin 1 → ZMod 3) :
        colTest (pk, moduleLWEEncrypt pk r 0 0 ![false]) = true := by
      rw [decide_eq_true_iff]
      refine ⟨r 0 0, ?_, ?_⟩ <;>
        simp [moduleLWEEncrypt, moduleSISMap, innerPoly, negacyclicMul, rotMatrix, encodePolyMsg,
          Matrix.mulVec, dotProduct]
    simp [htrue, PMF.bind_const]
  have hunif : ((uniformEncryptionView 1 1 3).bind D) true = (25 / 81 : ℝ≥0∞) := by
    have hmap : (uniformEncryptionView 1 1 3).bind D =
        (PMF.uniformOfFintype (ModuleLWEPublicKey 1 1 3 × ModuleLWECiphertext 1 1 3)).map
          colTest := rfl
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    change (PMF.uniformOfFintype _).toOuterMeasure {p | colTest p = true} = _
    rw [PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter
        (fun p : ModuleLWEPublicKey 1 1 3 × ModuleLWECiphertext 1 1 3 =>
          colTest p = true)).card = 25 := by decide
    have htot : Fintype.card (ModuleLWEPublicKey 1 1 3 × ModuleLWECiphertext 1 1 3) = 81 := by
      decide
    simp only [Set.mem_ofPred_eq] at *
    rw [hcard, htot]
    norm_num [div_eq_mul_inv]
  have hs1 : Game.succProbability
      ((hybridEncryptionView 1 1 3 (PMF.pure 0) ![false] ephemeralLaw).bind D) = 1 := by
    simp [Game.succProbability, hhyb, PMF.pure_apply]
  have hs2 : Game.succProbability ((uniformEncryptionView 1 1 3).bind D) = (25 / 81 : ℝ≥0) := by
    rw [Game.succProbability, hunif]
    have h25 : (25 / 81 : ℝ≥0∞) = ((25 / 81 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [h25, ENNReal.toNNReal_coe]
  rw [← NNReal.coe_inj, Game.coe_advantage, hs1, hs2]
  norm_num

end CslibFrontierTests.Crypto.ModuleEncryption
