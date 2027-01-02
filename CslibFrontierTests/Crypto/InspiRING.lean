/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Concrete
import CslibFrontier.Crypto.Negligible.Basic
meta import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
meta import CslibFrontier.Foundations.Algebra.Negacyclic
meta import Mathlib.Data.ZMod.Basic

/-!
# Concrete Witnesses and Assumption Nonvacuity for InspiRING Ring Packing

External-module computable checks, multi-premise non-vacuity witnesses, and assumption nonvacuity
for `CslibFrontier.Crypto.Computational.RLWE.InspiRING` and `InspiRING.Concrete`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   negacyclic reversal inner-product embedding at `d = 4, q = 17` and algebraic phase recovery of
   unfused `preprocessPack` across two distinct online body vectors (algebraic-only check, not a
   multi-query privacy guarantee).
2. **Concrete multi-premise witnesses at `d = 4, q = 17, b = 2, ℓ = 3` and compiled `d = 16`
   runtime `#guard` checks** (`witness_d4_q17` and fused `preprocessMasks` +
   `evalPreprocessedMasks` witnesses): verifies `(2^2 : ZMod 17)⁻¹ = 13`, algebraic phase recovery
   via `pack_phase_encryptLWEQueries` (`432` bound for unfused `preprocessPack`) and
   `fusedPack_phase_encryptLWEQueries` (`kb`-free `preprocessMasks` with `4`-fold tighter `108`
   bound), a negative mask-reuse check showing `b₁ - b₂ = msg₁ - msg₂` on reused `(s, a)` with zero
   error, and compiled `d = 16` (`m = 4`) `#guard` checks exercising the `Vector`-backed `@[csimp]`
   implementations of `fiveChainHorner`, `preprocessMasks`, and `evalPreprocessedMasks`.
3. **Key-decoupling nonvacuity & finite-control witnesses**
   (`not_automorphCircularSecure_zeroNoise`, `inspiRINGKeyBundleSlack`, schedule-only existential
   overhead extraction from `clientView_controlWithin_hybrid` at nontrivial `ℓ = 1, q = 2` across
   uniform vs `1/4`-point-mass / `3/4`-uniform `kskError` laws inducing distinct
   `clientViewEnsemble` laws with threshold bound `ε_K < 1`, and zero-noise `ControlProfile`
   refutations): reuses `advantage_circularZeroNoise_firstKsk5BodyZeroDist` to prove
   `¬ AutomorphCircularSecure` at `m = 1` (`d = 2`), `Q = 1`, `q = 2`, `b = 1`, `ℓ = 1` with
   advantage `1 / 2`, and checks the `< 1` slack transition and uniform zero-noise breaks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.InspiRING

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING Probability
  Turing.MultiTapeTM
open scoped Matrix NNReal

/-! ### Concrete Multi-Premise Witness at `d = 4, q = 17, b = 2, ℓ = 3` -/

private def witnessS : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private def witnessA : Fin (2 ^ 2) → Fin (2 ^ 2) → ZMod 17 :=
  ![![3, 14, 5, 11], ![7, 2, 9, 1], ![4, 13, 6, 8], ![10, 15, 12, 3]]

private def witnessMsg₁ : Fin (2 ^ 2) → ZMod 17 := ![2, 5, 11, 14]
private def witnessMsg₂ : Fin (2 ^ 2) → ZMod 17 := ![9, 1, 16, 4]

private def witnessKsk5A : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![2, 3, 5, 7], Negacyclic.ofCoeffs ![11, 1, 4, 6],
    Negacyclic.ofCoeffs ![8, 9, 2, 13]]

private def witnessKskNegA : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![6, 12, 1, 4], Negacyclic.ofCoeffs ![3, 8, 15, 2],
    Negacyclic.ofCoeffs ![14, 5, 7, 10]]

private def witnessE5 : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, -1, 0, 1],
    Negacyclic.ofCoeffs ![1, -1, 1, 0]]

private def witnessENeg : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![0, 1, 0, -1], Negacyclic.ofCoeffs ![-1, 0, 1, 0],
    Negacyclic.ofCoeffs ![0, 1, -1, 1]]

private def witnessKeyBundle (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
    KeyBundle (2 ^ 2) 17 3 where
  ksk5 := ⟨fun j => ⟨witnessKsk5A j, witnessKsk5A j * witnessS +
    (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 odd_five witnessS + castPoly (e5 j)⟩⟩
  kskNeg := ⟨fun j => ⟨witnessKskNegA j, witnessKskNegA j * witnessS +
    (2 ^ (j.val * 2) : ZMod 17) •
      galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) witnessS +
      castPoly (eNeg j)⟩⟩

private theorem witnessInv4 : (2 ^ 2 : ZMod 17)⁻¹ = 13 := by
  have hmul : (2 ^ 2 : ZMod 17) * 13 = 1 := by decide
  have hinv : (2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨⟨2 ^ 2, 13, hmul, by decide⟩, rfl⟩
  calc (2 ^ 2 : ZMod 17)⁻¹ = (2 ^ 2 : ZMod 17)⁻¹ * ((2 ^ 2 : ZMod 17) * 13) := by
        rw [hmul, mul_one]
    _ = ((2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹) * 13 := by ring
    _ = 13 := by rw [hinv, one_mul]

/-- Direct computable checks (by `decide`, without theorem rewriting) of `negacyclicRev`
inner-product embedding, `traceChain2KSK` slot isolation, and algebraic phase recovery for unfused
per-slot `preprocessPack` across two distinct online LWE body vectors at
`d = 4, q = 17, b = 2, ℓ = 3` (reusing `(s, a)` here is an algebraic-only check, not a multi-query
privacy guarantee). -/
example :
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let pre₀ := preprocessPack 2 witnessA kb₀
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    (negacyclicRev (witnessA 0) * witnessS).coeffs ⟨0, by decide⟩ =
        witnessA 0 ⬝ᵥ witnessS.coeffs ∧
      (traceChain2KSK 2 kb₀ ⟨(13 : ZMod 17) • negacyclicRev (witnessA 0), 0⟩).phase witnessS =
        Negacyclic.ofCoeffs ![-(witnessA 0 ⬝ᵥ witnessS.coeffs), 0, 0, 0] ∧
      (pack pre₀ qs₁.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₁ ∧
      (pack pre₀ qs₂.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₂ := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;>
    (simp only [preprocessPack, witnessInv4]; decide)

/-- Concrete multi-premise witness at `d = 4 = 2^2`, odd prime `q = 17` (`4⁻¹ = 13`), `b = 2`,
`ℓ = 3` (`17 ≤ 64`): verifies algebraic phase recovery across two distinct online body vectors via
`pack_phase_encryptLWEQueries` (reusing `(s, a)` is an algebraic-only check, not a multi-query
privacy guarantee) and exercises nonzero KSK errors (`packNoise ≠ 0`) with unfused per-slot
`ℓ_∞` noise bound `‖e_pack‖_∞ ≤ 4 * 3 * 3 * 4 * (2^2 - 1) * 1 = 432`. -/
theorem witness_d4_q17 :
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let kb₁ := witnessKeyBundle witnessE5 witnessENeg
    let pre₀ := preprocessPack 2 witnessA kb₀
    let pre₁ := preprocessPack 2 witnessA kb₁
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    let e_pack := packNoise 2 witnessA kb₁ witnessE5 witnessENeg
    ((2 ^ 2 : ZMod 17)⁻¹ = 13 ∧ e_pack ≠ 0) ∧
      ((pack pre₀ qs₁.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₁ ∧
        (pack pre₀ qs₂.bodies).phase witnessS = Negacyclic.ofCoeffs witnessMsg₂) ∧
      ((pack pre₁ qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ + castPoly e_pack ∧
        ∀ i : Fin (2 ^ 2), |e_pack.coeffs i| ≤ 432) := by
  dsimp only
  have hkb (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
      IsKeyBundle 2 witnessS (witnessKeyBundle e5 eNeg) e5 eNeg :=
    ⟨fun j => by simp only [Ciphertext.phase, witnessKeyBundle]; abel,
     fun j => by simp only [Ciphertext.phase, witnessKeyBundle]; abel⟩
  have hzero :
      packNoise 2 witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0))
        (fun _ => 0) (fun _ => 0) = 0 := by
    have hbd := abs_packNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 0) (by decide) 2
      witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp)
    ext i
    simpa only [packNoiseBound, mul_zero, Nat.cast_zero, abs_nonpos_iff,
      Negacyclic.coeffs_zero, Pi.zero_apply] using hbd i
  have hph_clean (msg : Fin (2 ^ 2) → ZMod 17) :
      (pack (preprocessPack 2 witnessA (witnessKeyBundle (fun _ => 0) (fun _ => 0)))
        (encryptLWEQueries witnessS witnessA 0 msg).bodies).phase witnessS =
      Negacyclic.ofCoeffs msg := by
    have h := pack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide) ⟨8, rfl⟩ 2
      (by decide) witnessS (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (hkb _ _) witnessA 0 msg
    simpa only [encryptLWEQueries, hzero, map_zero, add_zero, Pi.zero_apply, zero_add] using h
  have he5 : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessE5 j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heNeg : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessENeg j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hnoisy_ph := pack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg
    (hkb _ _) witnessA 0 witnessMsg₁
  have hnoisy_bd := abs_packNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 1) (by decide) 2
    witnessA (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg he5 heNeg
  have hne : packNoise 2 witnessA (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg ≠
      0 := by
    simp only [packNoise, witnessInv4]
    decide
  refine ⟨⟨witnessInv4, hne⟩, ⟨hph_clean witnessMsg₁, hph_clean witnessMsg₂⟩,
    ⟨by simpa only [encryptLWEQueries, Pi.zero_apply, zero_add] using hnoisy_ph,
     fun i => (hnoisy_bd i).trans (by decide)⟩⟩

/-- Positive fused-packing witness at `d = 4, q = 17, b = 2, ℓ = 3` and negative mask-reuse check:
`preprocessMasks witnessA` is strictly `kb`-free (shared across `kb₀` and `kb₁`),
`evalPreprocessedMasks` recovers both plaintexts with `4`-fold tighter noise bound `108` vs `432`
(`fusedPackNoiseBound 2 2 3 1 = 108 < 432 = packNoiseBound 2 2 3 1`), and reusing `(s, a)` across
two zero-error `encryptLWEQueries` batches directly leaks `b₁ - b₂ = msg₁ - msg₂`. -/
example :
    let masks := preprocessMasks witnessA
    let kb₀ := witnessKeyBundle (fun _ => 0) (fun _ => 0)
    let kb₁ := witnessKeyBundle witnessE5 witnessENeg
    let qs₁ := encryptLWEQueries witnessS witnessA 0 witnessMsg₁
    let qs₂ := encryptLWEQueries witnessS witnessA 0 witnessMsg₂
    let e_fused := fusedPackNoise 2 kb₁ witnessE5 witnessENeg masks
    (fusedPackNoiseBound 2 2 3 1 = 108 ∧ packNoiseBound 2 2 3 1 = 432) ∧
      ((pack (evalPreprocessedMasks 2 kb₀ masks) qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ ∧
        (pack (evalPreprocessedMasks 2 kb₁ masks) qs₁.bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ + castPoly e_fused ∧
        e_fused ≠ 0 ∧ ∀ i : Fin (2 ^ 2), |e_fused.coeffs i| ≤ 108) ∧
      ((∀ i : Fin (2 ^ 2), qs₁.bodies i - qs₂.bodies i = witnessMsg₁ i - witnessMsg₂ i) ∧
        qs₁.bodies 0 - qs₂.bodies 0 ≠ 0) := by
  dsimp only
  have hkb (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) :
      IsKeyBundle 2 witnessS (witnessKeyBundle e5 eNeg) e5 eNeg :=
    ⟨fun j => by
        simp only [Ciphertext.phase, witnessKeyBundle]
        abel,
      fun j => by
        simp only [Ciphertext.phase, witnessKeyBundle]
        abel⟩
  have hzero :
      fusedPackNoise 2 (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
        (preprocessMasks witnessA) = 0 := by
    have hbd := abs_fusedPackNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 0) (by decide) 2
      (witnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp) (preprocessMasks witnessA)
    ext i
    simpa only [fusedPackNoiseBound, mul_zero, Nat.cast_zero, abs_nonpos_iff,
      Negacyclic.coeffs_zero, Pi.zero_apply] using hbd i
  have hph0 := fusedPack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle (fun _ => 0) (fun _ => 0))
    (fun _ => 0) (fun _ => 0) (hkb _ _) witnessA 0 witnessMsg₁
  have hph1 := fusedPack_phase_encryptLWEQueries (m := 2) (q := 17) (ℓ := 3) (by decide)
    ⟨8, rfl⟩ 2 (by decide) witnessS (witnessKeyBundle witnessE5 witnessENeg)
    witnessE5 witnessENeg (hkb _ _) witnessA 0 witnessMsg₁
  have he5 : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessE5 j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heNeg : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(witnessENeg j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hbd1 := abs_fusedPackNoise_le (m := 2) (q := 17) (ℓ := 3) (B_ksk := 1) (by decide) 2
    (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg he5 heNeg
    (preprocessMasks witnessA)
  have hne : fusedPackNoise 2 (witnessKeyBundle witnessE5 witnessENeg) witnessE5 witnessENeg
      (preprocessMasks witnessA) ≠ 0 := by
    intro h0
    have hph_eq :
        (pack (evalPreprocessedMasks 2 (witnessKeyBundle witnessE5 witnessENeg)
            (preprocessMasks witnessA))
          (encryptLWEQueries witnessS witnessA 0 witnessMsg₁).bodies).phase witnessS =
          Negacyclic.ofCoeffs witnessMsg₁ := by
      simpa only [encryptLWEQueries, h0, map_zero, add_zero, Pi.zero_apply, zero_add] using hph1
    have hneq :
        ((pack (evalPreprocessedMasks 2 (witnessKeyBundle witnessE5 witnessENeg)
            (preprocessMasks witnessA))
          (encryptLWEQueries witnessS witnessA 0 witnessMsg₁).bodies).phase witnessS).coeffs 0 ≠
          witnessMsg₁ 0 := by
      simp only [evalPreprocessedMasks, preprocessMasks, witnessInv4]
      decide
    have hc0 := congrArg (fun p : Negacyclic (ZMod 17) (2 ^ 2) => p.coeffs 0) hph_eq
    exact hneq (by simpa only [Negacyclic.coeffs_ofCoeffs] using hc0)
  refine ⟨⟨by decide, by decide⟩,
    ⟨by simpa only [encryptLWEQueries, hzero, map_zero, add_zero, Pi.zero_apply, zero_add] using
        hph0,
      by simpa only [encryptLWEQueries, Pi.zero_apply, zero_add] using hph1,
      hne, fun i => (hbd1 i).trans (by decide)⟩,
    ⟨fun i => by
        simp only [encryptLWEQueries, Pi.zero_apply, add_zero]
        ring,
      by decide⟩⟩

/-! ### Compiled `d = 16` Runtime `@[csimp]` Verification -/

private def runtimeS16 : Negacyclic (ZMod 17) (2 ^ 4) :=
  Negacyclic.ofCoeffs fun i => if i.val % 3 = 0 then 1 else if i.val % 3 = 1 then -1 else 0

private def runtimeA16 : Fin (2 ^ 4) → Fin (2 ^ 4) → ZMod 17 :=
  fun i j => ((3 * i.val + 5 * j.val + 1 : ℕ) : ZMod 17)

private def runtimeMsg16 : Fin (2 ^ 4) → ZMod 17 :=
  fun i => ((2 * i.val + 3 : ℕ) : ZMod 17)

private def runtimeKB16 : KeyBundle (2 ^ 4) 17 3 where
  ksk5 := ⟨fun j =>
    let a := Negacyclic.ofCoeffs fun i : Fin (2 ^ 4) => ((7 * j.val + i.val + 2 : ℕ) : ZMod 17)
    ⟨a, a * runtimeS16 + (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 odd_five runtimeS16⟩⟩
  kskNeg := ⟨fun j =>
    let a := Negacyclic.ofCoeffs fun i : Fin (2 ^ 4) => ((11 * j.val + 3 * i.val + 1 : ℕ) : ZMod 17)
    ⟨a, a * runtimeS16 +
      (2 ^ (j.val * 2) : ZMod 17) •
        galoisAutomorph (2 * 2 ^ 4 - 1) (odd_two_mul_two_pow_sub_one 4) runtimeS16⟩⟩

private def checkRuntimeFusedPack16 : Bool :=
  let masks := preprocessMasks runtimeA16
  let qs := encryptLWEQueries runtimeS16 runtimeA16 0 runtimeMsg16
  let packed := pack (evalPreprocessedMasks 2 runtimeKB16 masks) qs.bodies
  decide (packed.phase runtimeS16 = Negacyclic.ofCoeffs runtimeMsg16)

private def checkRuntimeFiveChainHorner16 : Bool :=
  let ct (k : ℕ) : Ciphertext (2 ^ 4) 17 :=
    ⟨Negacyclic.ofCoeffs fun i => ((k + i.val + 1 : ℕ) : ZMod 17), 0⟩
  let res := fiveChainHorner 2 3 runtimeKB16.ksk5 ct 7
  let expected :=
    ∑ e : Fin 8, galoisAutomorph (5 ^ e.val) odd_five.pow ((ct e.val).phase runtimeS16)
  decide (res.phase runtimeS16 = expected)

set_option linter.hashCommand false in
#guard checkRuntimeFusedPack16

set_option linter.hashCommand false in
#guard checkRuntimeFiveChainHorner16

/-! ### Nonvacuity of `InspiRING.AutomorphCircularSecure` -/

private noncomputable def zeroSecret : ℕ → PMF (Fin 1 → Fin (2 ^ 1) → ZMod 2) :=
  fun _ => PMF.pure 0

private noncomputable def zeroKskErr : ℕ → PMF (Negacyclic (ZMod 2) (2 ^ 1)) :=
  fun _ => PMF.pure 0

private noncomputable def zeroQueryErr : ℕ → PMF (Fin 1 → Fin (2 ^ 1) → ZMod 2) :=
  fun _ => PMF.pure 0

/-- `InspiRING.AutomorphCircularSecure` fails at `m = 1` (`d = 2`), `Q = 1`, `q = 2`, `b = 1`,
`ℓ = 1` when secret, KSK error, and query error are point-mass zero: inspecting the first body
coefficient of `ksk5` via `firstKsk5BodyZeroDist` achieves constant advantage `1 / 2`. -/
theorem not_automorphCircularSecure_zeroNoise :
    ¬ AutomorphCircularSecure (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
      zeroSecret zeroKskErr zeroQueryErr := by
  intro hcirc
  have hneg := hcirc firstKsk5BodyZeroDist isPPT_firstKsk5BodyZeroDist
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame
        (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
          zeroSecret zeroKskErr zeroQueryErr κ) (firstKsk5BodyZeroDist κ))
      (distinguishingGame
        (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
          zeroSecret zeroQueryErr κ) (firstKsk5BodyZeroDist κ)) = 2⁻¹ := by
    unfold zeroSecret zeroKskErr
    rw [advantage_circularZeroNoise_firstKsk5BodyZeroDist (b := fun _ => 1) (ℓ := fun _ => 1)
      zeroQueryErr (κ := κ) (by decide), ← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-! ### Finite-Control Concrete Slack Regime and Zero-Noise Refutations -/

example :
    1 < inspiRINGKeyBundleSlack 2 3 6 ∧ inspiRINGKeyBundleSlack 2 3 7 < 1 := by
  simp only [inspiRINGKeyBundleSlack]
  constructor
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num

example :
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr n) (W n))
          (fun W n => distinguishingGame
            (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              zeroSecret zeroQueryErr n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (uniformViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
        ¬ Game.IndistinguishableWithin
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 0) n) (W n))
          (fun W n => distinguishingGame
            (clientViewEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
              (fun _ => 1) zeroSecret zeroKskErr zeroQueryErr (fun _ _ => 1) n) (W n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) := by
  obtain ⟨B₁, hB₁, hcirc⟩ := exists_withinDistinguisherControl_circularZeroNoise
  obtain ⟨B₂, hB₂, hview⟩ := exists_withinDistinguisherControl_clientViewZeroNoise
  obtain ⟨B₃, hB₃, hfix⟩ := exists_withinDistinguisherControl_fixedQueries_zeroNoise
  have hlt : (1 / 4 : ℝ≥0) < 1 - ((2 : ℕ) : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
    norm_num
  refine ⟨⟨B₁, hB₁, hcirc zeroQueryErr 0 (by decide) hlt⟩,
    ⟨B₂, hB₂, hview zeroKskErr 0 (by decide) hlt⟩,
    ⟨B₃, hB₃, hfix zeroKskErr 0 (by decide) (by decide) (by norm_num)⟩⟩

private noncomputable def unifKskErr : ℕ → PMF (Negacyclic (ZMod 2) (2 ^ 1)) :=
  fun _ => PMF.uniformOfFintype _

private noncomputable def mixKskErr : ℕ → PMF (Negacyclic (ZMod 2) (2 ^ 1)) :=
  fun _ => (PMF.uniformOfFintype (Fin 4)).bind fun r =>
    if r = 0 then PMF.pure 0 else PMF.uniformOfFintype _

private theorem keyBundleLaw_zero_apply
    (err : PMF (Negacyclic (ZMod 2) (2 ^ 1))) (kb : KeyBundle (2 ^ 1) 2 1) :
    keyBundleLaw (m := 1) (q := 2) 1 1 err 0 kb =
      ((4 : ENNReal)⁻¹ * err (kb.ksk5.entries 0).body) *
        ((4 : ENNReal)⁻¹ * err (kb.kskNeg.entries 0).body) := by
  have hcard : (Fintype.card (Negacyclic (ZMod 2) 2) : ENNReal) = 4 := by
    rw [Fintype.card_congr (negacyclicRevEquiv (ZMod 2) 2).symm]
    norm_num
  have hksk (ksk : KeySwitchKey (2 ^ 1) 2 1) :
      kskLaw 1 1 err 0 0 ksk = (4 : ENNReal)⁻¹ * err (ksk.entries 0).body := by
    rw [kskLaw, PMF.map_apply,
      tsum_eq_single (fun j : Fin 1 => ((ksk.entries j).mask, (ksk.entries j).body)),
      ite_eq_left rfl]
    · simp [PMF.pi_apply, Bind.bind, Pure.pure, PMF.bind_apply, PMF.pure_apply, Prod.mk.injEq,
        PMF.uniformOfFintype_apply, hcard, ite_and]
    · intro f hf
      refine ite_eq_right fun heq => hf (funext fun j => ?_)
      have hj := congrArg (fun k : KeySwitchKey (2 ^ 1) 2 1 => k.entries j) heq
      exact Prod.ext (congrArg Ciphertext.mask hj).symm (congrArg Ciphertext.body hj).symm
  simp only [keyBundleLaw, map_zero, Bind.bind, Pure.pure, PMF.bind_apply, PMF.pure_apply, hksk,
    mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single kb.ksk5, tsum_eq_single kb.kskNeg, ite_eq_left rfl]
  · intro a ha
    exact ite_eq_right fun h => ha (congrArg KeyBundle.kskNeg h).symm
  · intro a ha
    simp [ite_eq_right (fun (h : kb = ⟨a, _⟩) => ha (congrArg KeyBundle.ksk5 h).symm)]

private theorem card_keyBundle_d2_q2_l1 :
    (Fintype.card (KeyBundle (2 ^ 1) 2 1) : ENNReal) = 256 := by
  rw [Fintype.card_congr (keyBundleArrayEquiv (2 ^ 1) 2 1)]
  norm_num

private theorem mixKskErr_apply (κ : ℕ) (x : Negacyclic (ZMod 2) (2 ^ 1)) :
    mixKskErr κ x = (4 : ENNReal)⁻¹ * PMF.pure 0 x +
      ((4 : ENNReal)⁻¹ * 4⁻¹ + ((4 : ENNReal)⁻¹ * 4⁻¹ + (4 : ENNReal)⁻¹ * 4⁻¹)) := by
  have hcard : (Fintype.card (Negacyclic (ZMod 2) 2) : ENNReal) = 4 := by
    rw [Fintype.card_congr (negacyclicRevEquiv (ZMod 2) 2).symm]
    norm_num
  simp only [mixKskErr, pow_one, PMF.bind_apply, tsum_fintype, Fin.sum_univ_four,
    PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, hcard, ↓reduceIte,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, add_assoc]

private theorem keyBundleLaw_unifKskErr (κ : ℕ) :
    keyBundleLaw (m := 1) (q := 2) 1 1 (unifKskErr κ) 0 =
      PMF.uniformOfFintype (KeyBundle (2 ^ 1) 2 1) := by
  have hcardP : (Fintype.card (Negacyclic (ZMod 2) 2) : ENNReal) = 4 := by
    rw [Fintype.card_congr (negacyclicRevEquiv (ZMod 2) 2).symm]
    norm_num
  ext kb
  rw [keyBundleLaw_zero_apply, PMF.uniformOfFintype_apply (α := KeyBundle (2 ^ 1) 2 1),
    card_keyBundle_d2_q2_l1]
  simp only [unifKskErr, pow_one, PMF.uniformOfFintype_apply, hcardP]
  simpa [ENNReal.coe_inv] using
    congrArg ((↑) : ℝ≥0 → ENNReal) (by norm_num : ((4 : ℝ≥0)⁻¹ * 4⁻¹) * (4⁻¹ * 4⁻¹) = 256⁻¹)

private theorem keyBundleLaw_mixKskErr_close (κ : ℕ) :
    CloseTo (keyBundleLaw (m := 1) (q := 2) 1 1 (mixKskErr κ) 0)
      (PMF.uniformOfFintype (KeyBundle (2 ^ 1) 2 1)) ((1 / 2 : ℝ≥0) : ENNReal) := by
  refine CloseTo.of_one_sub_mul_le fun kb => ?_
  rw [keyBundleLaw_zero_apply, mixKskErr_apply, mixKskErr_apply, PMF.uniformOfFintype_apply,
    card_keyBundle_d2_q2_l1]
  have hnn : (1 - (1 / 2 : ℝ≥0)) * 256⁻¹ ≤
      (4⁻¹ * (4⁻¹ * 4⁻¹ + (4⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹))) *
        (4⁻¹ * (4⁻¹ * 4⁻¹ + (4⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹))) := by
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
    norm_num
  calc (1 - ((1 / 2 : ℝ≥0) : ENNReal)) * (256 : ENNReal)⁻¹
      ≤ ((4 : ENNReal)⁻¹ * ((4 : ENNReal)⁻¹ * 4⁻¹ + ((4 : ENNReal)⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹))) *
          ((4 : ENNReal)⁻¹ * ((4 : ENNReal)⁻¹ * 4⁻¹ + ((4 : ENNReal)⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹))) := by
        simpa [ENNReal.coe_inv, ENNReal.coe_sub] using ENNReal.coe_le_coe.mpr hnn
    _ ≤ _ := mul_le_mul' (mul_le_mul_of_nonneg_left le_add_self zero_le)
      (mul_le_mul_of_nonneg_left le_add_self zero_le)

private theorem advantage_mixKskErr_le (κ : ℕ) (W : Distinguisher) :
    Game.advantage
      (distinguishingGame
        (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
          zeroSecret mixKskErr zeroQueryErr κ) (W κ))
      (distinguishingGame
        (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
          zeroSecret zeroQueryErr κ) (W κ)) ≤ 1 / 2 := by
  have hclose : CloseTo
      (distinguishingGame
        (circularRealEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
          zeroSecret mixKskErr zeroQueryErr κ) (W κ))
      (distinguishingGame
        (circularHybridEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
          zeroSecret zeroQueryErr κ) (W κ)) ((1 / 2 : ℝ≥0) : ENNReal) := by
    simp only [distinguishingGame_eq_bind, circularRealEnsemble, circularHybridEnsemble,
      realBaseLaw, hybridBaseLaw, ModuleLWE.sampleLaw, zeroSecret, Bind.bind, Pure.pure,
      PMF.pure_bind, PMF.bind_bind,
      show Negacyclic.ofCoeffs ((0 : Fin 1 → Fin (2 ^ 1) → ZMod 2) 0) = 0 from rfl]
    exact (((keyBundleLaw_mixKskErr_close κ).bind_left _).map encodeBase).bind_left _
  have hadv := Game.advantage_le_of_apply_le ENNReal.coe_ne_top
    (by simpa only [PMF.toOuterMeasure_apply_singleton] using hclose {true})
    (by simpa only [PMF.toOuterMeasure_apply_singleton] using hclose.symm {true})
  rwa [ENNReal.coe_toReal, NNReal.coe_le_coe] at hadv

/-- Schedule-only existential witness for `clientView_controlWithin_hybrid` at nontrivial
non-subsingleton `KeyBundle` (`m = 1, Q = 1, q = 2, b = 1, ℓ = 1`): extracts a single fixed
overhead tuple `(kC, sC, cC, dC)` ahead of the distribution and error-bound choices, then applies
that same tuple to two `kskError` laws (`unifKskErr` vs `1/4`-point-mass / `3/4`-uniform
`mixKskErr`, `TVD ≤ 1 / 2 < 1`) whose induced `clientViewEnsemble` laws are provably distinct (with
the mixture distinct from `hybridViewEnsemble`), and confirms
`ε_K 0 (prepareControlProfile kC sC cC dC B₀) = 1 / 2 < 1`. -/
example :
    let m : ℕ → ℕ := fun _ => 1
    let Q : ℕ → ℕ := fun _ => 1
    let q : ℕ → ℕ := fun _ => 2
    let b : ℕ → ℕ := fun _ => 1
    let ℓ : ℕ → ℕ := fun _ => 1
    let msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ) := fun _ _ => 0
    let B₀ : Probability.ControlTime.ControlProfile :=
      { tapes := 3, states := 5, profile := fun _ => 1 }
    clientViewEnsemble m Q q b ℓ zeroSecret unifKskErr zeroQueryErr msg 0 ≠
        clientViewEnsemble m Q q b ℓ zeroSecret mixKskErr zeroQueryErr msg 0 ∧
      clientViewEnsemble m Q q b ℓ zeroSecret mixKskErr zeroQueryErr msg 0 ≠
        hybridViewEnsemble m Q q ℓ zeroSecret zeroQueryErr msg 0 ∧
      ∃ kC sC cC dC : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧
        let K := B₀.tapes + kC + 1
        let ε_K : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
          fun _ B => if B.tapes < K then (1 / 2 : ℝ≥0) else 1
        ε_K 0 (Probability.ControlTime.prepareControlProfile kC sC cC dC B₀) < 1 ∧
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame
              (clientViewEnsemble m Q q b ℓ zeroSecret unifKskErr zeroQueryErr msg κ) (W κ))
            (fun W κ => distinguishingGame
              (hybridViewEnsemble m Q q ℓ zeroSecret zeroQueryErr msg κ) (W κ))
            WithinDistinguisherControl
            (fun κ B => ε_K κ (Probability.ControlTime.prepareControlProfile kC sC cC dC B)) ∧
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame
              (clientViewEnsemble m Q q b ℓ zeroSecret mixKskErr zeroQueryErr msg κ) (W κ))
            (fun W κ => distinguishingGame
              (hybridViewEnsemble m Q q ℓ zeroSecret zeroQueryErr msg κ) (W κ))
            WithinDistinguisherControl
            (fun κ B => ε_K κ (Probability.ControlTime.prepareControlProfile kC sC cC dC B)) := by
  intro m Q q b ℓ msg B₀
  have hbase_unif (κ : ℕ) :
      realBaseLaw (m := 1) (Q := 1) (q := 2) 1 1 (zeroSecret κ) (unifKskErr κ) (zeroQueryErr κ) =
        hybridBaseLaw (m := 1) (Q := 1) (q := 2) 1 (zeroSecret κ) (zeroQueryErr κ) := by
    simp only [realBaseLaw, hybridBaseLaw, ModuleLWE.sampleLaw, zeroSecret, Bind.bind, Pure.pure,
      PMF.pure_bind, show Negacyclic.ofCoeffs ((0 : Fin 1 → Fin (2 ^ 1) → ZMod 2) 0) = 0 from rfl,
      keyBundleLaw_unifKskErr κ, PMF.bind_bind]
  have hviews_ne :
      clientViewEnsemble m Q q b ℓ zeroSecret unifKskErr zeroQueryErr msg 0 ≠
        clientViewEnsemble m Q q b ℓ zeroSecret mixKskErr zeroQueryErr msg 0 := by
    let kb0 : KeyBundle (2 ^ 1) 2 1 := ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    intro heq
    have hmap := congrArg (fun p : PMF (List Bool) =>
      (p.map fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1)
        (encodeKeyBundle kb0)) heq
    simp only [clientViewEnsemble, encodeClientView, Decoder.decode_enc, clientViewLaw,
      zeroSecret, m, Q, q, b, ℓ, Bind.bind, Pure.pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
      PMF.bind_const, show Negacyclic.ofCoeffs ((0 : Fin 1 → Fin (2 ^ 1) → ZMod 2) 0) = 0 from rfl,
      PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero] at hmap
    have hzero_kb (err : PMF (Negacyclic (ZMod 2) (2 ^ 1))) (a : KeyBundle (2 ^ 1) 2 1)
        (ha : a ≠ kb0) :
        (if encodeKeyBundle kb0 = encodeKeyBundle a then keyBundleLaw 1 1 err 0 a else 0) = 0 :=
      ite_eq_right fun h => ha (encodeKeyBundle_injective h).symm
    rw [tsum_eq_single kb0 (hzero_kb _), tsum_eq_single kb0 (hzero_kb _), ite_eq_left rfl,
      ite_eq_left rfl, keyBundleLaw_unifKskErr 0, PMF.uniformOfFintype_apply,
      card_keyBundle_d2_q2_l1, keyBundleLaw_zero_apply, mixKskErr_apply] at hmap
    simp only [kb0, PMF.pure_apply_self, mul_one] at hmap
    exact (by norm_num : (256 : ℝ≥0)⁻¹ ≠
      (4⁻¹ * (4⁻¹ + (4⁻¹ * 4⁻¹ + (4⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹)))) *
      (4⁻¹ * (4⁻¹ + (4⁻¹ * 4⁻¹ + (4⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹)))))
      (ENNReal.coe_inj.mp (by simpa [ENNReal.coe_inv] using hmap))
  obtain ⟨kC, sC, cC, dC, hcC, hdC, hlift⟩ :=
    clientView_controlWithin_hybrid (m := m) (Q := Q) (q := q) (msg := msg)
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const [0])
  let ε_K : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
    fun _ B => if B.tapes < B₀.tapes + kC + 1 then (1 / 2 : ℝ≥0) else 1
  refine ⟨hviews_ne, ?_, kC, sC, cC, dC, hcC, hdC, ?_,
    hlift (εCirc := ε_K) fun κ B W _ => ?_, hlift (εCirc := ε_K) fun κ B W _ => ?_⟩
  · intro heq
    apply hviews_ne
    rw [← circularRealEnsemble_map_extractClientViewWord, circularRealEnsemble, hbase_unif 0,
      ← circularHybridEnsemble, circularHybridEnsemble_map_extractClientViewWord, heq]
  · simp only [Probability.ControlTime.prepareControlProfile]
    norm_num
  · simp only [circularRealEnsemble, circularHybridEnsemble, b, ℓ, hbase_unif κ,
      Game.advantage_self]
    exact bot_le
  · refine (advantage_mixKskErr_le κ W).trans ?_
    dsimp only [ε_K]
    split_ifs <;> norm_num

end CslibFrontierTests.Crypto.InspiRING
