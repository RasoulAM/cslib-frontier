/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtractChenHan
public import CslibFrontier.Crypto.Computational.RLWE.PrimePowerCRT
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Halevi–Shoup Packed SIMD BFV Bootstrapping over `PrimePowerCRT`

Packed SIMD BFV bootstrapping combining prime-power BSGS `CoeffToSlot` / `SlotToCoeff` linear
transforms over `primePowerBatchEquiv`, a single packed bootstrapping ciphertext encrypting `s_in`
under `s_out`, and simultaneous slotwise Hensel digit extraction with both Beigel–Tarui and
Chen–Han lifting polynomials (background: [ChenHan2018], [FanVercauteren2012],
[GentryHaleviSmart2012], [HaleviShoup2014], [HaleviShoup2018], [SmartVercauteren2014]):

1. **Prime-power BSGS linear transforms** (`bfvPrimePowerLinearNoise`,
   `bfvPrimePowerLinear_phase_and_noise_le`, `bfvPrimePowerLinear_coeffToSlot_phase_and_noise_le`,
   `bfvPrimePowerLinear_slotToCoeff_phase_and_noise_le`): directly reuses `primePowerDiagPoly`,
   `SlotBatching.fullLinear`, `SlotBatching.slotBlockMat`, `SlotBatching.slotBlockMat_mulVec`, and
   `SlotBatching.equiv_fullLinear_poly` over `ZMod (p ^ k)` (odd `p`, any `k`) with unscaled BFV
   rotation keys (`η = 1`) and zero wrap-around error under `p ^ k ∣ Q`.
2. **Packed homomorphic linear phase** (`bfvPackedHomPhase`,
   `bfvPackedHomPhase_phase_and_noise_le`): evaluates
   `(ct_ms.body + h) - ct_ms.mask * s_in` modulo `p ^ (e + r)` against a single bootstrapping
   ciphertext `bk_s` encrypting `s_in` mod `p ^ (e + r)` under `s_out`, reusing
   `bfvHomCoeffPhaseNoise` verbatim.
3. **Packed slotwise digit extraction** (`bfvPackedDigitExtractWith_phase_and_noise_le`,
   `bfvPackedDigitExtract_phase_and_noise_le`,
   `bfvPackedDigitExtractChenHan_phase_and_noise_le`): reuses `bfvDigitExtractWith`,
   `bfvDigitExtract`, and `bfvDigitExtractChenHan` (with `polyEvalCircuit` and `bfvDivPlain_phase`
   from `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractChenHan.lean`) simultaneously across
   all `2 × (2 ^ m / 2)` CRT slots, and reuses `bfvDigitExtractNoiseWith`, `bfvDigitExtractNoise`,
   and `bfvDigitExtractChenHanNoise` verbatim.
4. **End-to-end packed SIMD BFV bootstrapping** (`bfvPackedBootstrapNoiseWith`,
   `bfvPackedBootstrapNoise`, `bfvPackedBootstrapChenHanNoise`, `bfvPackedBootstrapWith`,
   `bfvPackedBootstrap`, `bfvPackedBootstrapChenHan`,
   `bfvPackedBootstrapWith_phase_and_noise_le`, `bfvPackedBootstrapWith_decrypt_eq`,
   `bfvPackedBootstrap_decrypt_eq`, `bfvPackedBootstrapChenHan_decrypt_eq`,
   `bfvPackedBootstrapChenHanNoise_le_beigelTarui`): runs `ciphertextModSwitch (p ^ (e + r))`,
   `bfvPackedHomPhase`, `CoeffToSlot` (`ZMod (p ^ (e + r))`), `bfvDigitExtractWith`
   (`p ^ (e + r) → p ^ e`), and `SlotToCoeff` (`ZMod (p ^ e)`, reusing the same unscaled
   `(babyKeys, giantKeys, swapKey)` tuple), recovering `msg` and its exact `primePowerBatchEquiv`
   slot vector.
5. **Packed key-sampling law** (`bfvPackedBootstrapKeyLaw`): joint sampling law over
   `Cslib.Crypto.RLWE.PackedBootstrapKeys` shared by
   `CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrapNoise.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrapINDCPAD.lean`.

## Scope

Deterministic algebraic and worst-case `ℓ_∞` noise bounds for power-of-two cyclotomic rings
`Negacyclic R (2 ^ m)` (`1 ≤ m`) with odd `p` and `ζ₀ : ZMod p` satisfying `ζ₀ ^ (2 ^ m) = -1`
(the fully splitting degree-1-slot power-of-two case, excluding `p = 2`, degree-`> 1` slots, and
non-power-of-two cyclotomics), plaintext modulus `p ^ e`, `r` noise-extraction digits, and target
modulus `Q` satisfying `p ^ (e + r) ∣ Q`. In `bfvPackedBootstrapWith_phase_and_noise_le` and the
decryption theorems, the modulus-switching margin `hmargin` forces `r ≠ 0` and `3 ≤ p` (for odd
`p`; matching `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean`, `hmargin` is
unsatisfiable at `r = 0`). Both self-bootstrapping (`s_in = s_out`) and key-switching bootstrapping
(`s_in ≠ s_out`) are covered. `bfvPackedHomPhase` reuses `bfvHomCoeffPhaseNoise` verbatim; packed
digit extraction reuses `bfvDigitExtractWith`, `bfvDigitExtract`, `bfvDigitExtractChenHan`,
`bfvDigitExtractNoiseWith`, `bfvDigitExtractNoise`, and `bfvDigitExtractChenHanNoise` verbatim.
Linear transforms call `SlotBatching.fullLinear` directly; in compiled code,
`CslibFrontier/Crypto/Computational/RLWE/BSGS.lean` replaces `bsgsDiag` with
`Vector`-materialized `bsgsDiagImpl` via `@[csimp] theorem bsgsDiag_eq_bsgsDiagImpl` (and
`rotStep` with `rotStepImpl` via `@[csimp] theorem rotStep_eq_rotStepImpl`). Hoisting, RNS/NTT
execution, probabilistic noise tails, and circular-security reductions are out of scope. (The joint
key-sampling law `bfvPackedBootstrapKeyLaw` lives here for reuse by
`CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrapNoise.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrapINDCPAD.lean`.)

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvPrimePowerLinearNoise`: computable `ℓ_∞` noise bound for
  `SlotBatching.fullLinear` with unscaled BFV rotation keys over `ZMod (p ^ k)`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedHomPhase`: packed homomorphic evaluation of
  `(ct_ms.body + h) - ct_ms.mask * s_in` modulo `p ^ (e + r)` against a single bootstrapping
  ciphertext `bk_s`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapNoiseWith`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapChenHanNoise`: generic, Beigel–Tarui, and Chen–Han
  computable `ℓ_∞` noise bounds for packed SIMD BFV bootstrapping.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWith`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrap`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapChenHan`: generic (unexposed) and `@[expose]`
  Beigel–Tarui and Chen–Han packed SIMD BFV bootstrapping pipelines sharing one unscaled
  rotation-key tuple across `C2S` and `S2C`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapKeyLaw`: joint sampling law over the shared
  `Cslib.Crypto.RLWE.PackedBootstrapKeys` bundle sampling `rlk`, the active baby/giant rotation
  keys, `swapKey`, and `bk` (filling unused slot-`0` rotation keys with zero).

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvPrimePowerLinear_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPrimePowerLinear_coeffToSlot_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPrimePowerLinear_slotToCoeff_phase_and_noise_le`: phase invariants and
  `ℓ_∞` noise bounds for prime-power BSGS linear maps, `CoeffToSlot`, and `SlotToCoeff`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedHomPhase_phase_and_noise_le`: `PhaseRel` invariant and
  `bfvHomCoeffPhaseNoise` bound for `bfvPackedHomPhase`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedDigitExtractWith_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedDigitExtract_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedDigitExtractChenHan_phase_and_noise_le`: slotwise phase/noise
  bounds for `bfvDigitExtractWith`, `bfvDigitExtract`, and `bfvDigitExtractChenHan`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWith_def`: explicit unfolding equation for unexposed
  `bfvPackedBootstrapWith`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWith_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWith_decrypt_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrap_decrypt_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapChenHan_decrypt_eq`: end-to-end `PhaseRel` invariants
  and exact decryption correctness for generic, Beigel–Tarui, and Chen–Han packed BFV bootstrapping.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapChenHanNoise_le_beigelTarui`: universal noise dominance
  of Chen–Han over Beigel–Tarui packed BFV bootstrapping.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337,
  Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, LNCS 8616, pp. 554–571, Springer, 2014.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], Advances in Cryptology – CRYPTO 2018, Part I, LNCS 10991, pp. 93–120,
  Springer, 2018.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial
open Cslib.Negacyclic

/-! ### 1. Prime-Power BFV BSGS Linear Transforms (`CoeffToSlot` and `SlotToCoeff`) -/

private theorem phaseRel_of_delta_castPoly {d T Q : ℕ} [NeZero T] (hdvd : T ∣ Q)
    {s : Negacyclic (ZMod Q) d} {ct : Ciphertext d Q}
    {M v : Negacyclic ℤ d} {msg : Negacyclic (ZMod T) d}
    (hph : ct.phase s = castPoly ((delta Q T : ℤ) • M + v))
    (hmod : castPoly (q := T) M = msg) :
    PhaseRel T s ct (plainLift msg) v := by
  obtain ⟨K, hK⟩ := exists_quot_of_castPoly_eq T M (plainLift msg)
    (by rw [hmod, castPoly_plainLift])
  have hkill : castPoly (q := Q) ((delta Q T : ℤ) • ((T : ℤ) • K)) = 0 := by
    rw [castPoly_delta_mul_t, Nat.mod_eq_zero_of_dvd hdvd]
    simp only [Nat.cast_zero, zero_smul, neg_zero, map_zero]
  rw [PhaseRel, hph, hK, smul_add, add_right_comm, map_add, hkill, add_zero]

/-- Computable `ℓ_∞` noise bound for `SlotBatching.fullLinear` on a BFV ciphertext with plaintext
modulus `T`, centered diagonals (`B_d = T / 2`), and unscaled rotation keys (`η = 1`). -/
@[expose] def bfvPrimePowerLinearNoise (m T n₁ n₂ b ksLen kskBd B_v : ℕ) : ℕ :=
  let d := 2 ^ m
  let B_d := T / 2
  2 * (n₂ * n₁ * d * B_d * B_v) +
    (2 * SlotBatching.bsgsKsFactor d n₁ n₂ B_d + n₂ * n₁ * d * B_d) *
      (ksLen * d * (2 ^ b - 1) * kskBd)

/-- Phase invariant and `ℓ_∞` noise bound `bfvPrimePowerLinearNoise` for `SlotBatching.fullLinear`
using center-lifted `primePowerDiagPoly` diagonals and unscaled BFV rotation keys with zero
wrap-around error under `p ^ k ∣ Q`. -/
theorem bfvPrimePowerLinear_phase_and_noise_le {m p k Q n₁ n₂ b ksLen kskBd B_v : ℕ}
    [NeZero Q] (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ k ∣ Q) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (he_baby : ∀ j l i, |(e_baby j l).coeffs i| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k)))
    (ct : Ciphertext (2 ^ m) Q) (msg : Negacyclic (ZMod (p ^ k)) (2 ^ m))
    (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (hph : PhaseRel (p ^ k) s ct (plainLift msg) v)
    (hslot : ∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ msg row col = u row col)
    (hv : ∀ idx, |v.coeffs idx| ≤ B_v) :
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    ∃ (msg' : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (v' : Negacyclic ℤ (2 ^ m)),
      PhaseRel (p ^ k) s
        (SlotBatching.fullLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSame dCross ct)
        (plainLift msg') v' ∧
      (∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ msg' row col =
        ∑ row' : Fin 2, (M row row').mulVec (u row') col) ∧
      ∀ idx, |v'.coeffs idx| ≤
        bfvPrimePowerLinearNoise m (p ^ k) n₁ n₂ b ksLen kskBd B_v := by
  intro dSame dCross
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := SlotBatching.fullLinear_phase_and_noise_le
    b ksLen n₁ n₂ 1 kskBd (p ^ k / 2) hQ_len s
    babyKeys e_baby (fun j hj => by simpa only [Nat.cast_one, one_smul] using hbaby j hj) he_baby
    giantKeys e_giant (fun i hi => by simpa only [Nat.cast_one, one_smul] using hgiant i hi)
    he_giant swapKey e_swap (by simpa only [Nat.cast_one, one_smul] using hswap) he_swap
    dSame dCross (fun _ _ => abs_centerLiftPoly_le _) (fun _ _ => abs_centerLiftPoly_le _)
    ct ((delta Q (p ^ k) : ℤ) • plainLift msg + v) hph
  let sw (x : Negacyclic ℤ (2 ^ m)) :=
    galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) x
  let M_int := bsgsPoly dSame (plainLift msg) + bsgsPoly dCross (sw (plainLift msg))
  let v' := bsgsPoly dSame v + bsgsPoly dCross (sw v) + e_ks
  refine ⟨castPoly (q := p ^ k) M_int, v', phaseRel_of_delta_castPoly hdvd ?_ rfl,
    ?_, fun idx => ?_⟩
  · rw [hph_out]
    congr 1
    simp only [M_int, v', sw, bsgsPoly_add, bsgsPoly_zsmul, map_add, map_zsmul, smul_add,
      Nat.cast_one, one_smul]
    abel
  · exact SlotBatching.equiv_fullLinear_poly (primePowerBatchEquiv hm hp ζ₀ hζ₀)
      (primePowerBatchEquiv_galois_five_pow hm hp ζ₀ hζ₀)
      (primePowerBatchEquiv_galois_swap hm hp ζ₀ hζ₀) hn M dSame dCross
      (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
      (plainLift msg) u
      (by
        rw [castPoly_plainLift]
        exact (primePowerBatchEquiv hm hp ζ₀ hζ₀).injective (by
          rw [RingEquiv.apply_symm_apply]
          exact funext fun row => funext fun col => hslot row col))
  · have h1 := SlotBatching.abs_bsgsPoly_le (m := m) (n₁ := n₁) (n₂ := n₂) (d := dSame)
      (B_d := p ^ k / 2) (fun _ _ => abs_centerLiftPoly_le _) hv idx
    have h2 := SlotBatching.abs_bsgsPoly_le (m := m) (n₁ := n₁) (n₂ := n₂) (d := dCross)
      (B_d := p ^ k / 2) (fun _ _ => abs_centerLiftPoly_le _)
      (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
        ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) hv) idx
    have htri : |v'.coeffs idx| ≤ |(bsgsPoly dSame v).coeffs idx| +
        |(bsgsPoly dCross (sw v)).coeffs idx| + |e_ks.coeffs idx| := by
      simp only [v', Negacyclic.coeffs_add, Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine (htri.trans (add_le_add (add_le_add h1 h2) (hbd_ks idx))).trans_eq ?_
    rw [← Nat.cast_add, ← Nat.cast_add]
    refine congrArg Nat.cast ?_
    dsimp only [bfvPrimePowerLinearNoise]
    ring

/-- `CoeffToSlot` specialization of `bfvPrimePowerLinear_phase_and_noise_le`: moves the
polynomial coefficients of `msg` modulo `p ^ k` into its `primePowerBatchEquiv` SIMD slots. -/
theorem bfvPrimePowerLinear_coeffToSlot_phase_and_noise_le
    {m p k Q n₁ n₂ b ksLen kskBd B_v : ℕ} [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ k ∣ Q) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (he_baby : ∀ j l i, |(e_baby j l).coeffs i| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (ct : Ciphertext (2 ^ m) Q) (msg : Negacyclic (ZMod (p ^ k)) (2 ^ m))
    (v : Negacyclic ℤ (2 ^ m)) (hph : PhaseRel (p ^ k) s ct (plainLift msg) v)
    (hv : ∀ idx, |v.coeffs idx| ≤ B_v) :
    let M := SlotBatching.slotBlockMat hm
      (negacyclicInvEvalMat (henselLiftRoot p k ζ₀) (twoPowInvMod m p k))
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    ∃ (msg' : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (v' : Negacyclic ℤ (2 ^ m)),
      PhaseRel (p ^ k) s
        (SlotBatching.fullLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSame dCross ct)
        (plainLift msg') v' ∧
      (∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ msg' row col =
        msg.coeffs (SlotBatching.slotIndex m row col)) ∧
      ∀ idx, |v'.coeffs idx| ≤
        bfvPrimePowerLinearNoise m (p ^ k) n₁ n₂ b ksLen kskBd B_v := by
  intro M dSame dCross
  let u := primePowerBatchEquiv hm hp ζ₀ hζ₀ msg
  obtain ⟨msg', v', hph', hslot', hbd'⟩ := bfvPrimePowerLinear_phase_and_noise_le hm hp ζ₀ hζ₀ hn
    hdvd hQ_len s babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap
    hswap he_swap M ct msg v u hph (fun _ _ => rfl) hv
  refine ⟨msg', v', hph', fun row col => (hslot' row col).trans ?_, hbd'⟩
  rw [SlotBatching.slotBlockMat_mulVec hm _ u row col]
  have hu_eq : (fun j => let q := (SlotBatching.slotIndexEquiv hm).symm j; u q.1 q.2) =
      primePowerCRTEquiv hp ζ₀ hζ₀ msg := funext fun j => by
    simp only [u, primePowerBatchEquiv_apply, ← SlotBatching.slotIndexEquiv_apply hm,
      Equiv.apply_symm_apply]
  rw [hu_eq, ← primePowerCRTEquiv_coeffToSlot hp ζ₀ hζ₀ msg, primePowerCoeffToSlot,
    RingEquiv.apply_symm_apply, SlotBatching.slotIndexEquiv_apply hm (row, col)]

/-- `SlotToCoeff` specialization of `bfvPrimePowerLinear_phase_and_noise_le`: maps a ciphertext
holding `target.coeffs (SlotBatching.slotIndex m row col)` in every SIMD slot back to a ciphertext
encrypting `target : Negacyclic (ZMod (p ^ k)) (2 ^ m)`. -/
theorem bfvPrimePowerLinear_slotToCoeff_phase_and_noise_le
    {m p k Q n₁ n₂ b ksLen kskBd B_v : ℕ} [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ k ∣ Q) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (he_baby : ∀ j l i, |(e_baby j l).coeffs i| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (ct : Ciphertext (2 ^ m) Q) (msg target : Negacyclic (ZMod (p ^ k)) (2 ^ m))
    (v : Negacyclic ℤ (2 ^ m)) (hph : PhaseRel (p ^ k) s ct (plainLift msg) v)
    (hslot : ∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ msg row col =
      target.coeffs (SlotBatching.slotIndex m row col))
    (hv : ∀ idx, |v.coeffs idx| ≤ B_v) :
    let M := SlotBatching.slotBlockMat hm (negacyclicEvalMat (henselLiftRoot p k ζ₀))
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    ∃ v' : Negacyclic ℤ (2 ^ m),
      PhaseRel (p ^ k) s
        (SlotBatching.fullLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSame dCross ct)
        (plainLift target) v' ∧
      ∀ idx, |v'.coeffs idx| ≤
        bfvPrimePowerLinearNoise m (p ^ k) n₁ n₂ b ksLen kskBd B_v := by
  intro M dSame dCross
  let u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k) :=
    fun row col => target.coeffs (SlotBatching.slotIndex m row col)
  obtain ⟨msg', v', hph', hslot', hbd'⟩ := bfvPrimePowerLinear_phase_and_noise_le hm hp ζ₀ hζ₀ hn
    hdvd hQ_len s babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap
    hswap he_swap M ct msg v u hph hslot hv
  have hmsg_eq : msg' = target := (primePowerBatchEquiv hm hp ζ₀ hζ₀).injective
    (funext fun row => funext fun col => (hslot' row col).trans (by
      rw [SlotBatching.slotBlockMat_mulVec hm _ u row col]
      have hu_eq : (fun j => let q := (SlotBatching.slotIndexEquiv hm).symm j; u q.1 q.2) =
          target.coeffs := funext fun j => by
        simp only [u, ← SlotBatching.slotIndexEquiv_apply hm, Equiv.apply_symm_apply]
      rw [hu_eq, negacyclicEvalMat_mulVec _ (henselLiftRoot_pow_eq_neg_one hp hζ₀)]
      simp only [primePowerBatchEquiv_apply, primePowerCRTEquiv_apply,
        SlotBatching.slotIndexEquiv_apply hm (row, col)]
      rfl))
  exact ⟨v', hmsg_eq ▸ hph', hbd'⟩

/-! ### 2. Packed Homomorphic Linear Phase -/

/-- Packed homomorphic evaluation of `(ct_ms.body + ⌊(p ^ r - 1) / 2⌋) - ct_ms.mask * s_in`
modulo `p ^ (e + r)` against a single bootstrapping ciphertext `bk_s` encrypting `s_in` mod
`p ^ (e + r)` under `s_out`, centering `ct_ms.mask` and `ct_ms.body + h` via `centerLiftPoly`. -/
@[expose] def bfvPackedHomPhase {d Q : ℕ} (p e r : ℕ) (bk_s : Ciphertext d Q)
    (ct_ms : Ciphertext d (p ^ (e + r))) : Ciphertext d Q :=
  let T := p ^ (e + r)
  let h : ℕ := (p ^ r - 1) / 2
  let b_shifted : Negacyclic ℤ d :=
    centerLiftPoly (ct_ms.body + Negacyclic.ofCoeffs fun _ => (h : ZMod T))
  let a_c : Negacyclic ℤ d := centerLiftPoly ct_ms.mask
  materializeCiphertext (trivialCt T b_shifted - Ciphertext.mulConst (castPoly a_c) bk_s)

/-- `PhaseRel` invariant and `bfvHomCoeffPhaseNoise` bound for `bfvPackedHomPhase`: under
`p ^ (e + r) ∣ Q`, a single bootstrapping ciphertext `bk_s` evaluates the shifted decryption phase
modulo `p ^ (e + r)` with noise at most `d * (p ^ (e + r) / 2) * B_bk`. -/
theorem bfvPackedHomPhase_phase_and_noise_le {d Q p e r B_bk : ℕ}
    (hp : 0 < p) (hdvd : p ^ (e + r) ∣ Q) (s_in s_out : Negacyclic ℤ d)
    (bk_s : Ciphertext d Q) (e_bk : Negacyclic ℤ d)
    (hbk : PhaseRel (p ^ (e + r)) (castPoly s_out) bk_s
      (plainLift (castPoly (q := p ^ (e + r)) s_in)) e_bk)
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_ms : Ciphertext d (p ^ (e + r))) :
    ∃ v_ip : Negacyclic ℤ d,
      PhaseRel (p ^ (e + r)) (castPoly s_out) (bfvPackedHomPhase p e r bk_s ct_ms)
        (plainLift (ct_ms.phase (castPoly s_in) +
          Negacyclic.ofCoeffs fun _ => (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r))))) v_ip ∧
      ∀ idx, |v_ip.coeffs idx| ≤ bfvHomCoeffPhaseNoise d p e r B_bk := by
  let T := p ^ (e + r)
  have : NeZero T := ⟨(pow_pos hp (e + r)).ne'⟩
  let h_poly : Negacyclic (ZMod T) d :=
    Negacyclic.ofCoeffs fun _ => (((p ^ r - 1) / 2 : ℕ) : ZMod T)
  let b_s : Negacyclic ℤ d := centerLiftPoly (ct_ms.body + h_poly)
  let a_c : Negacyclic ℤ d := centerLiftPoly ct_ms.mask
  let M_int : Negacyclic ℤ d := b_s - a_c * plainLift (castPoly (q := T) s_in)
  refine ⟨-(a_c * e_bk), phaseRel_of_delta_castPoly hdvd (M := M_int) ?_ ?_, fun idx => ?_⟩
  · rw [bfvPackedHomPhase, materializeCiphertext_eq, Ciphertext.phase_sub,
      phase_trivialCt, Ciphertext.phase_mulConst, hbk]
    simp only [M_int, b_s, a_c, h_poly, map_sub, map_add, map_mul, map_neg, smul_sub, mul_add,
      zsmul_eq_mul]
    ring
  · rw [show M_int = b_s - a_c * plainLift (castPoly (q := T) s_in) from rfl,
      map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly, castPoly_plainLift]
    simp only [Ciphertext.phase, h_poly]
    ring
  · rw [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
    exact (Negacyclic.abs_mul_coeffs_le (abs_centerLiftPoly_le ct_ms.mask) he_bk idx).trans_eq
      (by simp only [bfvHomCoeffPhaseNoise, Nat.cast_mul, mul_assoc])

/-! ### 3. Packed Slotwise Digit Extraction -/

private theorem slot_mul_p_plainLift_eq {m p k : ℕ} (hm : 1 ≤ m) (hpo : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ)
    (m' : Negacyclic (ZMod (p ^ k)) (2 ^ m))
    (hm'_slot : ∀ r0 c0, primePowerBatchEquiv hm hpo ζ₀ hζ₀ m' r0 c0 =
      ((u r0 c0 / p : ℕ) : ZMod (p ^ k))) :
    ((primePowerBatchEquiv hm hpo ζ₀ hζ₀).symm
        (fun r0 c0 => ((p * (u r0 c0 / p) : ℕ) : ZMod (p ^ (k + 1))))) =
      castPoly (q := p ^ (k + 1)) ((p : ℤ) • plainLift m') := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hpo.pos.ne'⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hpo.pos.ne'⟩
  refine (primePowerBatchEquiv hm hpo ζ₀ hζ₀).injective (funext fun r0 => funext fun c0 => ?_)
  have hmul : ((p * (u r0 c0 / p) : ℕ) : ZMod (p ^ (k + 1))) = (p : ZMod (p ^ (k + 1))) *
      primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (k + 1)) (plainLift m')) r0 c0 := by
    simpa only [Nat.cast_mul] using mul_p_eq_of_castHom_eq (k := k)
      (x := ((u r0 c0 / p : ℕ) : ZMod (p ^ (k + 1))))
      (y := primePowerBatchEquiv hm hpo ζ₀ hζ₀
        (castPoly (q := p ^ (k + 1)) (plainLift m')) r0 c0) (by
        rw [map_natCast, ← primePowerBatchEquiv_mapPoly_castHom hm hpo (Nat.le_succ k) ζ₀ hζ₀,
          show mapPoly (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)))
            (castPoly (q := p ^ (k + 1)) (plainLift m')) = m' from
            (Negacyclic.ext (funext fun _ => by simp only [castPoly, coeffs_mapPoly,
              Int.coe_castRingHom, map_intCast])).trans (castPoly_plainLift m'), hm'_slot r0 c0])
  rw [RingEquiv.apply_symm_apply, hmul, show castPoly (q := p ^ (k + 1)) ((p : ℤ) • plainLift m') =
      (p : Negacyclic (ZMod (p ^ (k + 1))) (2 ^ m)) * castPoly (q := p ^ (k + 1)) (plainLift m') by
        rw [show (p : ℤ) • plainLift m' = p • plainLift m' from natCast_zsmul _ p,
          map_nsmul, nsmul_eq_mul], map_mul, map_natCast, Pi.mul_apply, Pi.mul_apply]
  rfl

private theorem one_le_natDegree_of_lift {f : Polynomial ℤ} {p ℓ : ℕ}
    (hp : 2 ≤ p) (hℓ : 1 ≤ ℓ)
    (hf : ∀ x : ℤ, f.eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ]) : 1 ≤ f.natDegree := by
  by_contra h
  have hC : f = Polynomial.C (f.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have h0 := hf 0
  have h1 := hf 1
  rw [hC, Polynomial.eval_C, Int.zero_emod] at h0
  rw [hC, Polynomial.eval_C, Int.emod_eq_of_lt (by omega) (by omega)] at h1
  have h01 := h0.symm.trans h1
  have h2 : (2 : ℤ) ≤ (p : ℤ) ^ ℓ :=
    (by omega : (2 : ℤ) ≤ p).trans (le_self_pow₀ (by omega) (by omega))
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1 - 0) (Int.modEq_iff_dvd.mp h01)
  omega

/-- Generic slotwise `PhaseRel` invariant and `ℓ_∞` noise bound `bfvDigitExtractNoiseWith` for
`r`-step `bfvDigitExtractWith` (guarded on `r ≠ 0 →` for `hlift`, `hdeg`, `hp`, `hQ`, `hs`,
`hrlk`, `he_rlk`, and `hdvd`). -/
theorem bfvPackedDigitExtractWith_phase_and_noise_le
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m Q p e : ℕ} (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q) (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m)) :
    ∀ (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ) (B : ℕ)
      (ct : Ciphertext (2 ^ m) Q) (msg : Negacyclic (ZMod (p ^ (e + r))) (2 ^ m))
      (v : Negacyclic ℤ (2 ^ m)),
      (r ≠ 0 → ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ]) →
      (r ≠ 0 → ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ) →
      (r ≠ 0 → 2 ≤ p) → (r ≠ 0 → 0 < Q) →
      (r ≠ 0 → ∀ idx, |s.coeffs idx| ≤ P.secretBd) →
      (r ≠ 0 → IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk) →
      (r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd) →
      (r ≠ 0 → p ^ (e + r) ∣ Q) →
      PhaseRel (p ^ (e + r)) (castPoly s) ct (plainLift msg) v →
      (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ msg row col =
        (u row col : ZMod (p ^ (e + r)))) →
      (∀ idx, |v.coeffs idx| ≤ B) →
      ∃ (msg' : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (v' : Negacyclic ℤ (2 ^ m)),
        PhaseRel (p ^ e) (castPoly s)
          (bfvDigitExtractWith liftPoly (2 ^ m) Q p e r P rlk ct) (plainLift msg') v' ∧
        (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ msg' row col =
          ((u row col / p ^ r : ℕ) : ZMod (p ^ e))) ∧
        ∀ idx, |v'.coeffs idx| ≤ bfvDigitExtractNoiseWith degBd (2 ^ m) Q p e r P B
  | 0, _, _, _, msg, v, _, _, _, _, _, _, _, _, hph, hslot, hv =>
      ⟨msg, v, by simpa only [bfvDigitExtractWith_zero, add_zero] using hph,
        by simpa only [add_zero, pow_zero, Nat.div_one] using hslot, hv⟩
  | r + 1, u, B, ct, msg, v, hlift, hdeg, hp, hQ, hs, hrlk, he_rlk, hdvd, hph, hslot, hv => by
      have hr := Nat.succ_ne_zero r
      have hp2 := hp hr
      have : NeZero Q := ⟨(hQ hr).ne'⟩
      have : NeZero (p ^ (e + r + 1)) := ⟨pow_ne_zero _ hpo.pos.ne'⟩
      have : NeZero (p ^ (e + r)) := ⟨pow_ne_zero _ hpo.pos.ne'⟩
      let c_sub := polyEvalCircuit (2 ^ m) (p ^ (e + r + 1)) (Polynomial.X - liftPoly (e + r + 1))
      obtain ⟨v1, hp1, hv1⟩ := program_trace_phase_and_noise_le (t := p ^ (e + r + 1)) P Fin.elim0
        (e_aut := Fin.elim0) ⟨hs hr, hrlk hr, he_rlk hr, fun j => j.elim0, fun j => j.elim0⟩
        (inputs := ![msg]) (cts := ![ct]) (B := ![B]) (Fin.cases ⟨v, hph, hv⟩ fun j => j.elim0)
        c_sub.program (c_sub.outputs 0)
      let m' := (primePowerBatchEquiv hm hpo ζ₀ hζ₀).symm fun r0 c0 =>
        ((u r0 c0 / p : ℕ) : ZMod (p ^ (e + r)))
      have hm'_s : ∀ r0 c0, primePowerBatchEquiv hm hpo ζ₀ hζ₀ m' r0 c0 =
          ((u r0 c0 / p : ℕ) : ZMod (p ^ (e + r))) := fun r0 c0 =>
        congrFun (congrFun ((primePowerBatchEquiv hm hpo ζ₀ hζ₀).apply_symm_apply _) r0) c0
      have hev : c_sub.program.trace (plainInterpretation Fin.elim0) ![msg] (c_sub.outputs 0) =
          castPoly (q := p ^ (e + r + 1)) ((p : ℤ) • plainLift m') := by
        rw [show c_sub.program.trace (plainInterpretation Fin.elim0) ![msg] (c_sub.outputs 0) =
          _ from eval_polyEvalCircuit_plain _ _ _ _ 0, Matrix.cons_val_zero,
          ← slot_mul_p_plainLift_eq hm hpo ζ₀ hζ₀ u m' hm'_s]
        refine (primePowerBatchEquiv hm hpo ζ₀ hζ₀).injective (funext fun r0 => funext fun c0 => ?_)
        rw [RingEquiv.apply_symm_apply, Subsingleton.elim (Int.castRingHom _) (algebraMap ℤ _),
          ← Polynomial.aeval_def]
        simpa only [Int.cast_natCast] using (primePowerBatchEquiv_aeval_lift hm hpo ζ₀ hζ₀
          (Polynomial.X - liftPoly (e + r + 1)) (u r0 c0) (p * (u r0 c0 / p) : ℕ) (by
            have hdm := Nat.div_add_mod (u r0 c0) p
            rw [Polynomial.eval_sub, Polynomial.eval_X, ← Nat.cast_pow]
            exact (by omega : (u r0 c0 : ℤ) - (u r0 c0 : ℤ) % p = (p * (u r0 c0 / p) : ℕ)) ▸
              Int.ModEq.sub_left (u r0 c0 : ℤ) (hlift hr (e + r + 1) (by omega) (u r0 c0)))
          msg r0 c0 (by simpa only [Int.cast_natCast] using hslot r0 c0)).1
      have hpow : p ^ (e + r + 1) = p * p ^ (e + r) := pow_succ' p (e + r)
      have hml (n : ℕ) (hn : p * p ^ (e + r) = n) :
          plainLift (castPoly (q := n) ((p : ℤ) • plainLift m')) = (p : ℤ) • plainLift m' :=
        Negacyclic.ext (funext fun i => by
          have hlt := hn ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (m'.coeffs i)) hpo.pos
          simp only [coeffs_plainLift, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
            Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, ← Nat.cast_mul,
            Int.cast_natCast, ZMod.val_natCast_of_lt hlt])
      obtain ⟨msg', v', hph', hslot', hbd'⟩ := bfvPackedDigitExtractWith_phase_and_noise_le
        hm hpo ζ₀ hζ₀ P s rlk e_rlk r (fun r0 c0 => u r0 c0 / p)
        (hornerNoise (2 ^ m) (p ^ (e + r + 1)) Q P B (degBd (e + r + 1))) _ m' v1
        (fun _ => hlift hr) (fun _ => hdeg hr) (fun _ => hp2) (fun _ => hQ hr) (fun _ => hs hr)
        (fun _ => hrlk hr) (fun _ => he_rlk hr)
        (fun _ => dvd_trans (dvd_mul_left _ p) (hpow ▸ hdvd hr))
        (bfvDivPlain_phase (hpow ▸ hdvd hr) (castPoly s) _ m' v1 (by
          rw [PhaseRel, ← congrArg (delta Q) hpow, hml _ rfl, ← hml _ hpow.symm]
          exact hev ▸ hp1)) hm'_s fun i => (hv1 i).trans (Nat.cast_le.mpr <| by
          change c_sub.eval (noiseInterpretation P) ![B] 0 ≤ _
          rw [eval_polyEvalCircuit_noise, Matrix.cons_val_zero]
          exact hornerNoise_mono P B ((Polynomial.natDegree_sub_le _ _).trans (max_le
            (Polynomial.natDegree_X_le.trans <| (one_le_natDegree_of_lift hp2 (by omega)
              (hlift hr _ (by omega))).trans (hdeg hr _ (by omega))) (hdeg hr _ (by omega)))))
      exact ⟨msg', v', bfvDigitExtractWith_succ .. ▸ hph', fun r0 c0 => by
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hslot' r0 c0, hbd'⟩

/-- Slotwise `PhaseRel` invariant and `bfvDigitExtractNoise` bound for `bfvDigitExtract` (guarded
on `r ≠ 0 →`). -/
theorem bfvPackedDigitExtract_phase_and_noise_le {m Q p e : ℕ}
    (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q) (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ) (B : ℕ)
    (ct : Ciphertext (2 ^ m) Q) (msg : Negacyclic (ZMod (p ^ (e + r))) (2 ^ m))
    (v : Negacyclic ℤ (2 ^ m))
    (hp : r ≠ 0 → p.Prime) (hQ : r ≠ 0 → 0 < Q)
    (hs : r ≠ 0 → ∀ idx, |s.coeffs idx| ≤ P.secretBd)
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd)
    (hdvd : r ≠ 0 → p ^ (e + r) ∣ Q)
    (hph : PhaseRel (p ^ (e + r)) (castPoly s) ct (plainLift msg) v)
    (hslot : ∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ msg row col =
      (u row col : ZMod (p ^ (e + r))))
    (hv : ∀ idx, |v.coeffs idx| ≤ B) :
    ∃ (msg' : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (v' : Negacyclic ℤ (2 ^ m)),
      PhaseRel (p ^ e) (castPoly s)
        (bfvDigitExtract (2 ^ m) Q p e r P rlk ct) (plainLift msg') v' ∧
      (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ msg' row col =
        ((u row col / p ^ r : ℕ) : ZMod (p ^ e))) ∧
      ∀ idx, |v'.coeffs idx| ≤ bfvDigitExtractNoise (2 ^ m) Q p e r P B := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨msg, v, by simpa only [bfvDigitExtract_zero, add_zero] using hph,
      by simpa only [add_zero, pow_zero, Nat.div_one] using hslot,
      by simpa only [bfvDigitExtractNoise] using hv⟩
  · simpa only [bfvDigitExtract, ← bfvDigitExtractNoise_eq_with] using
      bfvPackedDigitExtractWith_phase_and_noise_le
        (degBd := fun ℓ => max 1 ((2 * ℓ - 1) * (p - 1))) hm hpo ζ₀ hζ₀
        P s rlk e_rlk r u B ct msg v
        (fun _ ℓ _ x => eval_digitLiftPoly_modEq (hp hr) ℓ x)
        (fun _ ℓ _ => (natDegree_digitLiftPoly_le p ℓ).trans (le_max_right 1 _))
        (fun h => (hp h).two_le) hQ hs hrlk he_rlk hdvd hph hslot hv

/-- Slotwise `PhaseRel` invariant and `bfvDigitExtractChenHanNoise` bound for
`bfvDigitExtractChenHan` (guarded on `r ≠ 0 →`). -/
theorem bfvPackedDigitExtractChenHan_phase_and_noise_le {m Q p e : ℕ}
    (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q) (s : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ) (B : ℕ)
    (ct : Ciphertext (2 ^ m) Q) (msg : Negacyclic (ZMod (p ^ (e + r))) (2 ^ m))
    (v : Negacyclic ℤ (2 ^ m))
    (hp : r ≠ 0 → p.Prime) (hQ : r ≠ 0 → 0 < Q)
    (hs : r ≠ 0 → ∀ idx, |s.coeffs idx| ≤ P.secretBd)
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd)
    (hdvd : r ≠ 0 → p ^ (e + r) ∣ Q)
    (hph : PhaseRel (p ^ (e + r)) (castPoly s) ct (plainLift msg) v)
    (hslot : ∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ msg row col =
      (u row col : ZMod (p ^ (e + r))))
    (hv : ∀ idx, |v.coeffs idx| ≤ B) :
    ∃ (msg' : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (v' : Negacyclic ℤ (2 ^ m)),
      PhaseRel (p ^ e) (castPoly s)
        (bfvDigitExtractChenHan (2 ^ m) Q p e r P rlk ct) (plainLift msg') v' ∧
      (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ msg' row col =
        ((u row col / p ^ r : ℕ) : ZMod (p ^ e))) ∧
      ∀ idx, |v'.coeffs idx| ≤ bfvDigitExtractChenHanNoise (2 ^ m) Q p e r P B := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨msg, v, by simpa only [bfvDigitExtractChenHan_zero, add_zero] using hph,
      by simpa only [add_zero, pow_zero, Nat.div_one] using hslot,
      by simpa only [bfvDigitExtractChenHanNoise, bfvDigitExtractNoiseWith] using hv⟩
  · exact bfvPackedDigitExtractWith_phase_and_noise_le hm hpo ζ₀ hζ₀
      P s rlk e_rlk r u B ct msg v
      (fun _ _ _ x => eval_chenHanLiftPoly_modEq (hp hr) x)
      (fun _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
      (fun h => (hp h).two_le) hQ hs hrlk he_rlk hdvd hph hslot hv

/-! ### 4. End-to-End Packed SIMD BFV Bootstrapping -/

/-- Generic computable worst-case `ℓ_∞` noise bound for packed SIMD BFV bootstrapping parameterized
by a lifting-polynomial degree-bound family `degBd : ℕ → ℕ`. -/
@[expose] def bfvPackedBootstrapNoiseWith (degBd : ℕ → ℕ)
    (m Q p e r n₁ n₂ B_bk : ℕ) (P : LeveledParams Q) : ℕ :=
  let d := 2 ^ m
  let T_bk := p ^ (e + r)
  let T_e := p ^ e
  let B_z' := bfvHomCoeffPhaseNoise d p e r B_bk
  let B_c2s := bfvPrimePowerLinearNoise m T_bk n₁ n₂ P.b P.ksLen P.kskBd B_z'
  let B_I := bfvDigitExtractNoiseWith degBd d Q p e r P B_c2s
  bfvPrimePowerLinearNoise m T_e n₁ n₂ P.b P.ksLen P.kskBd B_I

/-- Computable worst-case `ℓ_∞` noise bound for Beigel–Tarui packed SIMD BFV bootstrapping. -/
@[expose] def bfvPackedBootstrapNoise (m Q p e r n₁ n₂ B_bk : ℕ) (P : LeveledParams Q) : ℕ :=
  bfvPackedBootstrapNoiseWith (fun ℓ => max 1 ((2 * ℓ - 1) * (p - 1)))
    m Q p e r n₁ n₂ B_bk P

/-- Computable worst-case `ℓ_∞` noise bound for Chen–Han packed SIMD BFV bootstrapping. -/
@[expose] def bfvPackedBootstrapChenHanNoise
    (m Q p e r n₁ n₂ B_bk : ℕ) (P : LeveledParams Q) : ℕ :=
  bfvPackedBootstrapNoiseWith (fun ℓ => (ℓ - 1) * (p - 1) + 1)
    m Q p e r n₁ n₂ B_bk P

private theorem bfvPrimePowerLinearNoise_mono_input {m T n₁ n₂ b ksLen kskBd B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) :
    bfvPrimePowerLinearNoise m T n₁ n₂ b ksLen kskBd B₁ ≤
      bfvPrimePowerLinearNoise m T n₁ n₂ b ksLen kskBd B₂ := by
  dsimp only [bfvPrimePowerLinearNoise]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hB)) _

/-- For all parameters, Chen–Han packed SIMD BFV bootstrapping has a worst-case `ℓ_∞` noise bound
no larger than Beigel–Tarui `bfvPackedBootstrapNoise`. -/
theorem bfvPackedBootstrapChenHanNoise_le_beigelTarui
    {m Q p e r n₁ n₂ B_bk : ℕ} (P : LeveledParams Q) :
    bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ B_bk P ≤
      bfvPackedBootstrapNoise m Q p e r n₁ n₂ B_bk P := by
  have hdig := bfvDigitExtractChenHanNoise_le_beigelTarui (d := 2 ^ m) (q := Q) (p := p) (e := e)
    r P (bfvPrimePowerLinearNoise m (p ^ (e + r)) n₁ n₂ P.b P.ksLen P.kskBd
      (bfvHomCoeffPhaseNoise (2 ^ m) p e r B_bk))
  rw [bfvDigitExtractChenHanNoise, bfvDigitExtractNoise_eq_with] at hdig
  exact bfvPrimePowerLinearNoise_mono_input hdig

/-- Unexposed generic Halevi–Shoup packed SIMD BFV bootstrapping parameterized by
`liftPoly : ℕ → Polynomial ℤ`, sharing one unscaled `(babyKeys, giantKeys, swapKey)` tuple and
one bootstrapping ciphertext `bk_s` across `CoeffToSlot`, slotwise digit extraction, and
`SlotToCoeff`. -/
noncomputable def bfvPackedBootstrapWith (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) : Ciphertext (2 ^ m) Q :=
  let T_bk := p ^ (e + r)
  let ct_ms := ciphertextModSwitch T_bk ct_in
  let ct_z' := bfvPackedHomPhase p e r bk_s ct_ms
  let M_c2s := SlotBatching.slotBlockMat hm
    (negacyclicInvEvalMat (henselLiftRoot p (e + r) ζ₀) (twoPowInvMod m p (e + r)))
  let dSameC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_c2s row row))
  let dCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
      (fun row => M_c2s row row.rev))
  let ct_c2s := SlotBatching.fullLinear P.b P.ksLen n₁ n₂ babyKeys giantKeys swapKey
    dSameC2S dCrossC2S ct_z'
  let ct_I_slots := bfvDigitExtractWith liftPoly (2 ^ m) Q p e r P rlk ct_c2s
  let M_s2c := SlotBatching.slotBlockMat hm (negacyclicEvalMat (henselLiftRoot p e ζ₀))
  let dSameS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_s2c row row))
  let dCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
      (fun row => M_s2c row row.rev))
  SlotBatching.fullLinear P.b P.ksLen n₁ n₂ babyKeys giantKeys swapKey
    dSameS2C dCrossS2C ct_I_slots

/-- Explicit unfolding equation for `bfvPackedBootstrapWith`. -/
theorem bfvPackedBootstrapWith_def (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) :
    let T_bk := p ^ (e + r)
    let ct_ms := ciphertextModSwitch T_bk ct_in
    let ct_z' := bfvPackedHomPhase p e r bk_s ct_ms
    let M_c2s := SlotBatching.slotBlockMat hm
      (negacyclicInvEvalMat (henselLiftRoot p (e + r) ζ₀) (twoPowInvMod m p (e + r)))
    let dSameC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_c2s row row))
    let dCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_c2s row row.rev))
    let ct_c2s := SlotBatching.fullLinear P.b P.ksLen n₁ n₂ babyKeys giantKeys swapKey
      dSameC2S dCrossC2S ct_z'
    let ct_I_slots := bfvDigitExtractWith liftPoly (2 ^ m) Q p e r P rlk ct_c2s
    let M_s2c := SlotBatching.slotBlockMat hm (negacyclicEvalMat (henselLiftRoot p e ζ₀))
    let dSameS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_s2c row row))
    let dCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_s2c row row.rev))
    bfvPackedBootstrapWith liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ P
        rlk babyKeys giantKeys swapKey bk_s ct_in =
      SlotBatching.fullLinear P.b P.ksLen n₁ n₂ babyKeys giantKeys swapKey
        dSameS2C dCrossS2C ct_I_slots := by
  unfold bfvPackedBootstrapWith
  rfl

/-- Packed SIMD BFV bootstrapping instantiated with `digitLiftPoly`. -/
@[expose] noncomputable def bfvPackedBootstrap
    {m p q_in Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) : Ciphertext (2 ^ m) Q :=
  bfvPackedBootstrapWith (digitLiftPoly p) hm hp ζ₀ hζ₀ e r n₁ n₂ P
    rlk babyKeys giantKeys swapKey bk_s ct_in

/-- Packed SIMD BFV bootstrapping instantiated with `chenHanLiftPoly`. -/
@[expose] noncomputable def bfvPackedBootstrapChenHan
    {m p q_in Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) : Ciphertext (2 ^ m) Q :=
  bfvPackedBootstrapWith (chenHanLiftPoly p) hm hp ζ₀ hζ₀ e r n₁ n₂ P
    rlk babyKeys giantKeys swapKey bk_s ct_in

private theorem bfv_margin_forces_pos {m p q_in e r B_in : ℕ} {s_in : Negacyclic ℤ (2 ^ m)}
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    r ≠ 0 ∧ 2 ≤ p := by
  have hpos_lhs : (0 : ℚ) < (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 := by
    have : (0 : ℚ) ≤ ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have h1 : (0 : ℚ) ≤ (p ^ (e + r) : ℚ) / q_in * B_in := by positivity
  have h2 : (0 : ℚ) ≤ ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in := by positivity
  have hpr : 0 < (p ^ r - 1) / 2 := by
    exact_mod_cast (show (0 : ℚ) < ((p ^ r - 1) / 2 : ℕ) by linarith)
  have hge2 : 2 ≤ p ^ r := by omega
  refine ⟨fun hr0 => ?_, by
    by_contra hp1
    have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl
    · rcases eq_or_ne r 0 with rfl | hr
      · simp at hge2
      · rw [zero_pow hr] at hge2
        omega
    · simp at hge2⟩
  subst hr0
  simp at hge2

private theorem shifted_ms_phase_slots {m p q_in e r B_in : ℕ}
    (hq_in : 0 < q_in) (hp : Odd p) (s_in : Negacyclic ℤ (2 ^ m))
    (ct_in : Ciphertext (2 ^ m) q_in) (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (v_in : Negacyclic ℤ (2 ^ m))
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift msg) v_in)
    (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    ∃ u : Fin (2 ^ m) → ℕ,
      (∀ i, (u i : ZMod (p ^ (e + r))) =
        ((ciphertextModSwitch (p ^ (e + r)) ct_in).phase (castPoly s_in)).coeffs i +
          (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))) ∧
      (∀ i, ((u i / p ^ r : ℕ) : ZMod (p ^ e)) = msg.coeffs i) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.pos.ne'⟩
  obtain ⟨v_ms, hms_ph, hms_bd⟩ := bfvModSwitch_phase_le (r := r) hq_in hp.pos s_in ct_in msg
    v_in hphase
  set h : ℕ := (p ^ r - 1) / 2
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hv_le (i : Fin (2 ^ m)) : |v_ms.coeffs i| ≤ (h : ℤ) := by
    have hvq : |(v_in.coeffs i : ℚ)| ≤ B_in := by exact_mod_cast hv_in i
    have hc₁ : 0 ≤ (p ^ (e + r) : ℚ) / q_in := by positivity
    exact_mod_cast (show |(v_ms.coeffs i : ℚ)| ≤ (h : ℚ) by
      linarith [hms_bd i, mul_le_mul_of_nonneg_left hvq hc₁, hmargin])
  let sh (i : Fin (2 ^ m)) : ℕ := (v_ms.coeffs i + (h : ℤ)).toNat
  have hsh_z (i : Fin (2 ^ m)) : (sh i : ℤ) = v_ms.coeffs i + (h : ℤ) :=
    Int.toNat_of_nonneg (by linarith [neg_abs_le (v_ms.coeffs i), hv_le i])
  have hsh_lt (i : Fin (2 ^ m)) : sh i < p ^ r := by
    have := hsh_z i
    have := le_abs_self (v_ms.coeffs i)
    have := hv_le i
    have := Nat.div_mul_le_self (p ^ r - 1) 2
    omega
  refine ⟨fun i => (msg.coeffs i).val * p ^ r + sh i, fun i => ?_, fun i => ?_⟩
  · have hi := congrArg (fun x => x.coeffs i) hms_ph
    simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, coeffs_plainLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hi
    rw [hi]
    have hsz : (sh i : ZMod (p ^ (e + r))) = (v_ms.coeffs i : ZMod (p ^ (e + r))) + h := by
      simpa only [Int.cast_natCast, Int.cast_add] using
        congrArg (Int.cast (R := ZMod (p ^ (e + r)))) (hsh_z i)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hsz]
    ring
  · dsimp only
    rw [add_comm, Nat.add_mul_div_right _ _ hpr, Nat.div_eq_of_lt (hsh_lt i), zero_add,
      ZMod.natCast_zmod_val]

/-- Generic end-to-end `PhaseRel` invariant and `ℓ_∞` noise bound for `bfvPackedBootstrapWith`
(guarded on `r ≠ 0 →` for `hs_out`, `hrlk`, and `he_rlk`; `hmargin` forces `r ≠ 0` and `2 ≤ p`). -/
theorem bfvPackedBootstrapWith_phase_and_noise_le
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in Q e r n₁ n₂ B_in B_bk : ℕ} [NeZero Q]
    (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ (2 ^ m))
    (hs_out : r ≠ 0 → ∀ idx, |s_out.coeffs idx| ≤ P.secretBd)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_baby : Fin n₁ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK P.b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (e_baby j))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ P.kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_giant : Fin n₂ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK P.b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ P.kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen) (e_swap : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK P.b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ P.kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : PhaseRel (p ^ (e + r)) (castPoly s_out) bk_s
      (plainLift (castPoly (q := p ^ (e + r)) s_in)) e_bk)
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (v_in : Negacyclic ℤ (2 ^ m))
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift msg) v_in)
    (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      PhaseRel (p ^ e) (castPoly s_out)
        (bfvPackedBootstrapWith liftPoly hm hpo ζ₀ hζ₀ e r n₁ n₂ P
          rlk babyKeys giantKeys swapKey bk_s ct_in)
        (plainLift msg) v_out ∧
      ∀ idx, |v_out.coeffs idx| ≤
        bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ B_bk P := by
  obtain ⟨_, hp2⟩ := bfv_margin_forces_pos hmargin
  obtain ⟨u, hu_eq, hu_div⟩ := shifted_ms_phase_slots hq_in hpo s_in ct_in msg v_in hphase hv_in
    hmargin
  obtain ⟨v_z', hph_z', hbd_z'⟩ := bfvPackedHomPhase_phase_and_noise_le hpo.pos hdvd s_in s_out
    bk_s e_bk hbk he_bk (ciphertextModSwitch (p ^ (e + r)) ct_in)
  obtain ⟨msg_c2s, v_c2s, hph_c2s, hslot_c2s, hbd_c2s⟩ :=
    bfvPrimePowerLinear_coeffToSlot_phase_and_noise_le hm hpo ζ₀ hζ₀ hn hdvd P.hq_decomp
      (castPoly s_out) babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey
      e_swap hswap he_swap _ _ v_z' hph_z' hbd_z'
  obtain ⟨msg_Is, v_Is, hph_Is, hslot_Is, hbd_Is⟩ :=
    bfvPackedDigitExtractWith_phase_and_noise_le hm hpo ζ₀ hζ₀ P s_out rlk e_rlk r
      (fun row col => u (SlotBatching.slotIndex m row col)) _ _ msg_c2s v_c2s
      (fun _ => hlift) (fun _ => hdeg)
      (fun _ => hp2) (fun _ => NeZero.pos Q) hs_out hrlk he_rlk (fun _ => hdvd) hph_c2s
      (fun row col => by
        rw [hslot_c2s row col, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_ofCoeffs,
          ← hu_eq])
      hbd_c2s
  obtain ⟨v_out, hph_out, hbd_out⟩ := bfvPrimePowerLinear_slotToCoeff_phase_and_noise_le
    hm hpo ζ₀ hζ₀ hn (dvd_trans (pow_dvd_pow p (Nat.le_add_right e r)) hdvd) P.hq_decomp
    (castPoly s_out) babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey
    e_swap hswap he_swap _ msg_Is msg v_Is hph_Is
    (fun row col => (hslot_Is row col).trans (hu_div _)) hbd_Is
  exact ⟨v_out, hph_out, hbd_out⟩

/-- Generic exact decryption correctness for `bfvPackedBootstrapWith` (guarded on `r ≠ 0 →` for
`hs_out`, `hrlk`, and `he_rlk`; `hmargin` forces `r ≠ 0` and `2 ≤ p`). -/
theorem bfvPackedBootstrapWith_decrypt_eq
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in Q e r n₁ n₂ B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ (2 ^ m))
    (hs_out : r ≠ 0 → ∀ idx, |s_out.coeffs idx| ≤ P.secretBd)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_baby : Fin n₁ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK P.b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (e_baby j))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ P.kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_giant : Fin n₂ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK P.b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ P.kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen) (e_swap : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK P.b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ P.kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : PhaseRel (p ^ (e + r)) (castPoly s_out) bk_s
      (plainLift (castPoly (q := p ^ (e + r)) s_in)) e_bk)
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (v_in : Negacyclic ℤ (2 ^ m))
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift msg) v_in)
    (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ B_bk P < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bfvPackedBootstrapWith liftPoly hm hpo ζ₀ hζ₀ e r n₁ n₂ P
        rlk babyKeys giantKeys swapKey bk_s ct_in) = msg := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hpo.pos.ne'⟩
  obtain ⟨v_out, hph_out, hbd_out⟩ := bfvPackedBootstrapWith_phase_and_noise_le hm hpo ζ₀ hζ₀
    hq_in hn hlift hdeg hdvd P s_in s_out hs_out rlk e_rlk hrlk he_rlk babyKeys e_baby hbaby
    he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap bk_s e_bk hbk he_bk
    ct_in msg v_in hphase hv_in hmargin
  have hpe_dvd : p ^ e ∣ Q := dvd_trans (pow_dvd_pow p (Nat.le_add_right e r)) hdvd
  refine decrypt_correct_of_nat_bound (castPoly s_out) _ msg v_out hph_out hbd_out ?_
  rw [Nat.mod_eq_zero_of_dvd hpe_dvd]
  simpa only [zero_mul, add_zero, mul_assoc] using hQ

/-- Exact decryption correctness for Beigel–Tarui packed SIMD BFV bootstrapping
`bfvPackedBootstrap`. -/
theorem bfvPackedBootstrap_decrypt_eq
    {m p q_in Q e r n₁ n₂ B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ (2 ^ m))
    (hs_out : r ≠ 0 → ∀ idx, |s_out.coeffs idx| ≤ P.secretBd)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_baby : Fin n₁ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK P.b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (e_baby j))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ P.kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_giant : Fin n₂ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK P.b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ P.kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen) (e_swap : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK P.b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ P.kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : PhaseRel (p ^ (e + r)) (castPoly s_out) bk_s
      (plainLift (castPoly (q := p ^ (e + r)) s_in)) e_bk)
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (v_in : Negacyclic ℤ (2 ^ m))
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift msg) v_in)
    (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvPackedBootstrapNoise m Q p e r n₁ n₂ B_bk P < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bfvPackedBootstrap hm hpo ζ₀ hζ₀ e r n₁ n₂ P
        rlk babyKeys giantKeys swapKey bk_s ct_in) = msg :=
  bfvPackedBootstrapWith_decrypt_eq hm hpo ζ₀ hζ₀ hq_in hn
    (fun ℓ _ x => eval_digitLiftPoly_modEq hp ℓ x)
    (fun ℓ _ => (natDegree_digitLiftPoly_le p ℓ).trans (le_max_right _ _))
    hdvd P s_in s_out hs_out rlk e_rlk hrlk he_rlk babyKeys e_baby hbaby he_baby
    giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap bk_s e_bk hbk he_bk
    ct_in msg v_in hphase hv_in hmargin hQ

/-- Exact decryption correctness for Chen–Han packed SIMD BFV bootstrapping
`bfvPackedBootstrapChenHan`. -/
theorem bfvPackedBootstrapChenHan_decrypt_eq
    {m p q_in Q e r n₁ n₂ B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ (2 ^ m))
    (hs_out : r ≠ 0 → ∀ idx, |s_out.coeffs idx| ≤ P.secretBd)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ P.kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_baby : Fin n₁ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK P.b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (e_baby j))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ P.kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (e_giant : Fin n₂ → Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK P.b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (e_giant i))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ P.kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen) (e_swap : Fin P.ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK P.b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey e_swap)
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ P.kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : PhaseRel (p ^ (e + r)) (castPoly s_out) bk_s
      (plainLift (castPoly (q := p ^ (e + r)) s_in)) e_bk)
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (v_in : Negacyclic ℤ (2 ^ m))
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift msg) v_in)
    (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin (2 ^ m), |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ B_bk P < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bfvPackedBootstrapChenHan hm hpo ζ₀ hζ₀ e r n₁ n₂ P
        rlk babyKeys giantKeys swapKey bk_s ct_in) = msg :=
  bfvPackedBootstrapWith_decrypt_eq hm hpo ζ₀ hζ₀ hq_in hn
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd P s_in s_out hs_out rlk e_rlk hrlk he_rlk babyKeys e_baby hbaby he_baby
    giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap bk_s e_bk hbk he_bk
    ct_in msg v_in hphase hv_in hmargin hQ

/-- Joint sampling law of packed SIMD BFV bootstrapping keys (`PackedBootstrapKeys`) under
secrets `(s_in, s_out)` at target modulus `Q`, gadget parameters `P`, and extended plaintext
modulus `p ^ (e + r)`: samples unscaled `rlk`, the active baby-step (`j + 1` for `j : Fin (n₁ - 1)`)
and giant-step (`i + 1` for `i : Fin (n₂ - 1)`) rotation keys, and `swapKey` via `RLWE.kskLaw` and
`Probability.PMF.pi` (filling unused slot-`0` keys deterministically with `⟨fun _ => ⟨0, 0⟩⟩` and
ignoring `babyErrLaws 0` / `giantErrLaws 0`), and a single packed bootstrapping ciphertext `bk`
encrypting `castPoly (q := p ^ (e + r)) s_in` under `castPoly s_out` via `BFV.ciphertextLaw`. -/
@[expose] noncomputable def bfvPackedBootstrapKeyLaw {m : ℕ} (Q : ℕ) [NeZero Q]
    (p e r n₁ n₂ : ℕ) (P : LeveledParams Q) (s_in s_out : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (PackedBootstrapKeys m Q n₁ n₂ P.ksLen) := do
  let sOut : Negacyclic (ZMod Q) (2 ^ m) := castPoly s_out
  let rlk ← kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := Q))) sOut (sOut ^ 2)
  let babyAct ← Probability.PMF.pi fun j : Fin (n₁ - 1) =>
    kskLaw P.ksLen P.b ((babyErrLaws ⟨j.val + 1, by omega⟩).map (castPoly (q := Q)))
      sOut (galoisAutomorph (5 ^ (j.val + 1)) (Odd.pow odd_five) sOut)
  let giantAct ← Probability.PMF.pi fun i : Fin (n₂ - 1) =>
    kskLaw P.ksLen P.b ((giantErrLaws ⟨i.val + 1, by omega⟩).map (castPoly (q := Q)))
      sOut (galoisAutomorph (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) sOut)
  let swapKey ← kskLaw P.ksLen P.b (swapErrLaw.map (castPoly (q := Q))) sOut
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) sOut)
  let bk ← ciphertextLaw (PMF.pure sOut) (bkErrLaw.map (castPoly (q := Q)))
    (castPoly (q := p ^ (e + r)) s_in)
  return ⟨rlk,
    fun j : Fin n₁ => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩,
    fun i : Fin n₂ => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩,
    swapKey, bk⟩

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private theorem witBFV_horner_le_pow {Q : ℕ} (hQ : Q = 25 * 2 ^ 155)
    (hQ_hle : Q ≤ 2 ^ (10 * 16)) (B_in : ℕ) (hBin : B_in ≤ 2 ^ 25) :
    ∀ n : ℕ, hornerNoise 2 25 Q ⟨16, 10, 1, 1, hQ_hle⟩ B_in n ≤ 2 ^ (25 + 9 * n)
  | 0 => Nat.zero_le _
  | k + 1 => by
    set c := hornerNoise 2 25 Q ⟨16, 10, 1, 1, hQ_hle⟩ B_in k
    have hmod : Q % 25 = 0 := hQ ▸ Nat.mul_mod_right 25 (2 ^ 155)
    have hC : (c : ℚ) ≤ 2 ^ (25 + 9 * k) := by
      exact_mod_cast witBFV_horner_le_pow hQ hQ_hle B_in hBin k
    have hpow : (2 ^ 25 : ℚ) ≤ 2 ^ (25 + 9 * k) := by
      exact_mod_cast Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right 25 _)
    have hq_step : ((25 : ℚ) / Q) * (2 * B_in * c) ≤ 2 ^ (25 + 9 * k) := by
      rw [hQ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div,
        div_self (by norm_num), one_div_mul_eq_div, mul_div_right_comm]
      refine (mul_le_mul ((div_le_one (by positivity)).mpr ?_) hC (Nat.cast_nonneg _)
        (by norm_num)).trans_eq (one_mul _)
      exact_mod_cast ((Nat.mul_le_mul_left 2 hBin).trans_eq (pow_succ' 2 25).symm).trans
        (Nat.pow_le_pow_right Nat.two_pos (by decide : 26 ≤ 155))
    rw [hornerNoise]
    simp only [noiseInterpretation, mulNoise, hmod, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add, add_zero]
    exact (Nat.add_le_add (Nat.floor_le_of_le (n := 2 ^ (25 + 9 * k) * 510) (by
        simp only [tensorNoiseBound, scaledProdNoiseBound, hmod, Nat.cast_zero, mul_zero,
          zero_mul, add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith [(show (B_in : ℚ) ≤ 2 ^ 25 by exact_mod_cast hBin).trans hpow,
          (by norm_num : (4 : ℚ) ≤ 2 ^ 25).trans hpow,
          (by norm_num : (2 : ℚ) * ((25 : ℚ) * ((2 * 1 + 3) / 2 : ℕ) + (25 - 1 : ℕ)) = 148),
          (by norm_num : (1 / 2 : ℚ) * ((1 + 2 * 1 + 2 ^ 2 * 1 ^ 2 : ℕ) : ℚ) ≤ 4)]))
      ((by decide : 10 * 2 * (2 ^ 16 - 1) * 1 ≤ 2 ^ 25).trans
        (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right 25 _)))).trans
      ((Nat.mul_le_mul_left _ (by decide : 511 ≤ 2 ^ 9)).trans_eq' (Nat.mul_add_one _ 510)
        |>.trans_eq (by rw [← pow_add, show 25 + 9 * k + 9 = 25 + 9 * (k + 1) by omega]))

private theorem witBFV_h56 {Q : ℕ} (hQ_hle : Q ≤ 2 ^ (10 * 16)) (B_in : ℕ) (hpos : 0 < B_in) :
    hornerNoise 2 25 Q ⟨16, 10, 1, 1, hQ_hle⟩ B_in 5 <
      hornerNoise 2 25 Q ⟨16, 10, 1, 1, hQ_hle⟩ B_in 12 := by
  let P : LeveledParams Q := ⟨16, 10, 1, 1, hQ_hle⟩
  have h6 : hornerNoise 2 25 Q P B_in 6 = ⌊tensorNoiseBound 2 25 Q 1 B_in
      (hornerNoise 2 25 Q P B_in 5)⌋₊ + 10 * 2 * (2 ^ 16 - 1) * 1 + Q % 25 := by
    rw [hornerNoise]
    simp only [noiseInterpretation, mulNoise, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add]
    rfl
  exact (Nat.lt_add_of_pos_left hpos).trans_le <| (Nat.le_floor <| (add_le_tensorNoiseBound
    (by decide) (by decide) 1 B_in _).trans_eq' (Nat.cast_add _ _).symm).trans <|
    (h6 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans
      (hornerNoise_mono P B_in (by decide : 6 ≤ 12))

private theorem witBFV_hQ_and_lt {Q : ℕ} (hQ : Q = 25 * 2 ^ 155) (hQ_hle : Q ≤ 2 ^ (10 * 16)) :
    let P : LeveledParams Q := ⟨16, 10, 1, 1, hQ_hle⟩
    bfvPackedBootstrapChenHanNoise 1 Q 5 1 1 1 1 1 P <
        bfvPackedBootstrapNoise 1 Q 5 1 1 1 1 1 P ∧
      2 * 5 ^ 1 * bfvPackedBootstrapNoise 1 Q 5 1 1 1 1 1 P < Q := by
  intro P
  set B_in := bfvPrimePowerLinearNoise 1 25 1 1 16 10 1 (bfvHomCoeffPhaseNoise 2 5 1 1 1)
  have hBin : 0 < B_in ∧ B_in ≤ 2 ^ 25 := (show B_in = 31457952 by
    simp only [B_in, bfvPrimePowerLinearNoise, bfvHomCoeffPhaseNoise, SlotBatching.bsgsKsFactor]
    rfl) ▸ by decide
  refine ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (witBFV_h56 hQ_hle B_in hBin.1) (by decide)) (by decide)) _, ?_⟩
  rw [show bfvPackedBootstrapNoise 1 Q 5 1 1 1 1 1 P =
      bfvPrimePowerLinearNoise 1 5 1 1 16 10 1 (hornerNoise 2 25 Q P B_in 12) from rfl,
    show bfvPrimePowerLinearNoise 1 5 1 1 16 10 1 (hornerNoise 2 25 Q P B_in 12) =
      8 * hornerNoise 2 25 Q P B_in 12 + 5242800 by
      dsimp only [bfvPrimePowerLinearNoise]
      rw [show SlotBatching.bsgsKsFactor (2 ^ 1) 1 1 (5 / 2) = 0 by decide]
      ring]
  exact ((Nat.mul_le_mul_left 10 (Nat.add_le_add (Nat.mul_le_mul_left 8
    (witBFV_horner_le_pow hQ hQ_hle B_in hBin.2 12))
    (Nat.pow_le_pow_right Nat.two_pos (by decide : 23 ≤ 133) |>.trans' (by decide)))).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide : 10 * 9 < 25 * 2 ^ 22) (Nat.two_pow_pos 133)
      |>.trans_eq' (by rw [← Nat.succ_mul, ← mul_assoc]))).trans_eq
    (by rw [mul_assoc, ← pow_add, hQ])

-- W1: Non-degenerate key-switching packed SIMD BFV bootstrapping at `m = 1, d = 2, p = 5, ζ₀ = 2,`
-- `e = 1, r = 1, q_in = 1001, b = 16, ksLen = 10, Q = 25 * 2 ^ 155, n₁ = n₂ = 1`: distinct nonzero
-- ternary secrets `s_in = 1 - X ≠ s_out = X`, non-constant `msg = 2 + 3 * X` (distinct nonzero
-- slots `3, 1`), nonzero noise `e_in = -1 + X`, verifying exact decryption for both
-- `bfvPackedBootstrap` and `bfvPackedBootstrapChenHan`, exact slot preservation under
-- `primePowerBatchEquiv`, and strict noise dominance of Chen–Han over Beigel–Tarui.
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let s_in : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let s_out : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let msg : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 3]
    let e_in : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 1]
    let msk_in : Negacyclic (ZMod 1001) 2 := Negacyclic.ofCoeffs ![3, 7]
    let ct_in : Ciphertext 2 1001 := encrypt 5 (castPoly s_in) msk_in e_in msg
    let PropAt (Q : ℕ) (hQ_hle : Q ≤ 2 ^ (10 * 16)) : Prop :=
      let P : LeveledParams Q := ⟨16, 10, 1, 1, hQ_hle⟩
      let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
      let rlk : KeySwitchKey 2 Q 10 :=
        kskEncrypt 16 (castPoly s_out) (castPoly s_out ^ 2) (fun _ => msk) (fun _ => s_out)
      let swk : KeySwitchKey 2 Q 10 :=
        kskEncrypt 16 (castPoly s_out)
          (galoisAutomorph (2 * 2 ^ 1 - 1) (odd_two_mul_two_pow_sub_one 1) (castPoly s_out))
          (fun _ => msk) (fun _ => s_out)
      let bk_s : Ciphertext 2 Q := encrypt 25 (castPoly s_out) msk s_out (castPoly s_in)
      let ct_bt := bfvPackedBootstrap (by decide) hp 2 hζ5 1 1 1 1 P rlk
        (fun _ => rlk) (fun _ => rlk) swk bk_s ct_in
      let ct_ch := bfvPackedBootstrapChenHan (by decide) hp 2 hζ5 1 1 1 1 P rlk
        (fun _ => rlk) (fun _ => rlk) swk bk_s ct_in
      s_in ≠ s_out ∧
        bfvPackedBootstrapChenHanNoise 1 Q 5 1 1 1 1 1 P <
          bfvPackedBootstrapNoise 1 Q 5 1 1 1 1 1 P ∧
        decrypt 5 (castPoly s_out) ct_bt = msg ∧
        (∀ row col,
          primePowerBatchEquiv (m := 1) (p := 5) (k := 1) (by decide) hp 2 hζ5
            (decrypt 5 (castPoly s_out) ct_bt) row col =
          primePowerBatchEquiv (m := 1) (p := 5) (k := 1) (by decide) hp 2 hζ5 msg row col) ∧
        decrypt 5 (castPoly s_out) ct_ch = msg
    PropAt (25 * 2 ^ 155) (by
      rw [show 10 * 16 = 5 + 155 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (by decide)) := by
  intro hp hζ5 s_in s_out msg e_in msk_in ct_in PropAt
  suffices h : ∀ Q hQ_hle, Q = 25 * 2 ^ 155 → PropAt Q hQ_hle from h _ _ rfl
  intro Q hQ_hle hQ
  obtain ⟨hnoise_lt, hQ_bt⟩ := witBFV_hQ_and_lt hQ hQ_hle
  dsimp -zeta only [PropAt, bfvPackedBootstrap, bfvPackedBootstrapChenHan]
  intro P msk rlk swk bk_s
  have hs_out : ∀ i : Fin 2, |s_out.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrun (lp : ℕ → Polynomial ℤ) (db : ℕ → ℕ)
      (hl : ∀ ℓ, 1 < ℓ → ∀ x : ℤ, (lp ℓ).eval x ≡ x % 5 [ZMOD (5 : ℤ) ^ ℓ])
      (hd : ∀ ℓ, 1 < ℓ → (lp ℓ).natDegree ≤ db ℓ)
      (hq : 2 * 5 ^ 1 * bfvPackedBootstrapNoiseWith db 1 Q 5 1 1 1 1 1 P < Q) :
      decrypt 5 (castPoly s_out) (bfvPackedBootstrapWith lp (by decide) hp 2 hζ5 1 1 1 1
        P rlk (fun _ => rlk) (fun _ => rlk) swk bk_s ct_in) = msg :=
    bfvPackedBootstrapWith_decrypt_eq (Q := Q) (B_in := 1) (by decide) hp 2 hζ5
      (by decide) (by decide) hl hd ⟨2 ^ 155, hQ⟩ P s_in s_out (fun _ => hs_out) rlk
      (fun _ => s_out) (fun _ => isKSK_kskEncrypt 16 _ _ _ _) (fun _ _ => hs_out) (fun _ => rlk)
      (fun _ _ => s_out) (fun j hj => absurd (Nat.lt_one_iff.mp j.isLt) hj) (fun _ _ => hs_out)
      (fun _ => rlk) (fun _ _ => s_out) (fun i hi => absurd (by omega : i.val * 1 = 0) hi)
      (fun _ _ => hs_out) swk (fun _ => s_out) (isKSK_kskEncrypt 16 _ _ _ _) (fun _ => hs_out)
      bk_s s_out (phase_encrypt 25 _ msk s_out _) hs_out ct_in msg e_in
      (phase_encrypt 5 _ msk_in e_in msg) (fun i => by fin_cases i <;> decide) (by
        rw [show (∑ l : Fin (2 ^ 1), |(s_in.coeffs l : ℚ)|) = ∑ l : Fin 2, |(s_in.coeffs l : ℚ)|
          from rfl, Fin.sum_univ_two]
        norm_num [s_in]) hq
  have hbt := hrun (digitLiftPoly 5) _ (fun ℓ _ x => eval_digitLiftPoly_modEq (by decide) ℓ x)
    (fun ℓ _ => (natDegree_digitLiftPoly_le 5 ℓ).trans (le_max_right _ _)) hQ_bt
  exact ⟨by decide, hnoise_lt, hbt, fun _ _ => hbt ▸ rfl, hrun (chenHanLiftPoly 5) _
    (fun _ _ ↦ eval_chenHanLiftPoly_modEq (by decide)) (fun _ _ ↦ natDegree_chenHanLiftPoly_le _ _)
    ((Nat.mul_le_mul_left _ (bfvPackedBootstrapChenHanNoise_le_beigelTarui P)).trans_lt hQ_bt)⟩

-- W2: Closed boundary witness at `r = 0, Q = 0` (`bfvPackedDigitExtractWith_phase_and_noise_le`
-- holds with non-prime `p = 1`, `ζ₀ = 0`, and dummy `liftPoly := fun _ => 0`;
-- `bfvDigitExtractChenHan` is the identity and `bfvPackedDigitExtractChenHan_phase_and_noise_le`
-- holds without `p.Prime` or `0 < Q`) and `e = 0, r = 0` (`ZMod (5 ^ 0)` subsingleton check on
-- `bfvPackedHomPhase`, and `hmargin` fails at `r = 0`).
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let P0 : LeveledParams 0 := ⟨0, 0, 0, 0, by decide⟩
    let rlk : KeySwitchKey 2 0 0 := ⟨fun _ => 0⟩
    let ct : Ciphertext 2 0 := ⟨0, 0⟩
    let s0 : Negacyclic ℤ 2 := 0
    ¬ Nat.Prime 1 ∧
      (∃ (msg' : Negacyclic (ZMod (1 ^ 1)) (2 ^ 1)) (v' : Negacyclic ℤ (2 ^ 1)),
        PhaseRel (1 ^ 1) 0 (bfvDigitExtractWith (fun _ => 0) (2 ^ 1) 0 1 1 0 P0 rlk ct)
          (plainLift msg') v' ∧
        (∀ row col, primePowerBatchEquiv (m := 1) (p := 1) (k := 1) (by decide) (by decide) 0
          (Subsingleton.elim _ _) msg' row col = (0 : ZMod (1 ^ 1))) ∧
        ∀ idx, |v'.coeffs idx| ≤ bfvDigitExtractNoiseWith (fun _ => 0) (2 ^ 1) 0 1 1 0 P0 0) ∧
      bfvDigitExtractChenHan 2 0 5 0 0 P0 rlk ct = ct ∧
      (∃ (msg' : Negacyclic (ZMod (5 ^ 0)) (2 ^ 1)) (v' : Negacyclic ℤ (2 ^ 1)),
        PhaseRel (5 ^ 0) 0 (bfvDigitExtractChenHan (2 ^ 1) 0 5 0 0 P0 rlk ct)
          (plainLift msg') v' ∧
        (∀ row col, primePowerBatchEquiv (m := 1) (p := 5) (k := 0) (by decide) hp 2 hζ5
          msg' row col = (0 : ZMod (5 ^ 0))) ∧
        ∀ idx, |v'.coeffs idx| ≤ bfvDigitExtractChenHanNoise (2 ^ 1) 0 5 0 0 P0 0) ∧
      bfvPackedHomPhase (d := 2) (Q := 0) 5 0 0 ⟨0, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧
      ¬ ((5 ^ (0 + 0) : ℚ) / 1 * 0 +
          ((5 ^ 0 * (1 % 5 ^ 0) * (5 ^ 0 - 1) : ℕ) : ℚ) / 1 +
          (1 + ∑ l : Fin (2 ^ 1), |(s0.coeffs l : ℚ)|) / 2 ≤ ((5 ^ 0 - 1) / 2 : ℕ)) := by
  intro hp hζ5 P0 rlk ct s0
  have hsub : Subsingleton (ZMod (5 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  refine ⟨Nat.not_prime_one, ?_, bfvDigitExtractChenHan_zero 2 0 5 0 P0 rlk ct, ?_, ?_, fun hm =>
    (bfv_margin_forces_pos hm).1 rfl⟩
  · exact bfvPackedDigitExtractWith_phase_and_noise_le
      (liftPoly := fun _ => 0) (degBd := fun _ => 0)
      (m := 1) (Q := 0) (p := 1) (e := 1) (by decide) (by decide) 0 (Subsingleton.elim _ _)
      P0 0 rlk Fin.elim0 0 (fun _ _ => 0) 0 ct 0 0
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (by
        simp only [PhaseRel, ct, Ciphertext.phase, zero_mul, sub_zero, plainLift,
          show (0 : Negacyclic (ZMod (1 ^ 1)) 2) = 0 from rfl, map_zero, add_zero]
        rfl)
      (fun _ _ => Subsingleton.elim _ _)
      (fun _ => by
        simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero, Nat.cast_zero, le_rfl])
  · exact bfvPackedDigitExtractChenHan_phase_and_noise_le (m := 1) (Q := 0) (p := 5) (e := 0)
      (by decide) hp 2 hζ5 P0 0 rlk Fin.elim0 0 (fun _ _ => 0) 0 ct 0 0
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (by
        simp only [PhaseRel, ct, Ciphertext.phase, zero_mul, sub_zero, plainLift,
          show (0 : Negacyclic (ZMod (5 ^ 0)) 2) = 0 from rfl, map_zero, add_zero]
        rfl)
      (fun _ _ => Subsingleton.elim _ _)
      (fun _ => by
        simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero, Nat.cast_zero, le_rfl])
  · simp only [bfvPackedHomPhase, materializeCiphertext_eq, Ciphertext.mulConst, mul_zero]
    rfl

end Cslib.Crypto.RLWE.BFV
