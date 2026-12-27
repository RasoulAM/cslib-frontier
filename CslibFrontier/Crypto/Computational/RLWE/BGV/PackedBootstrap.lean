/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapChenHan
public import CslibFrontier.Crypto.Computational.RLWE.PrimePowerCRT
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Halevi–Shoup Packed SIMD BGV Bootstrapping over `PrimePowerCRT`

Packed SIMD BGV bootstrapping combining prime-power BSGS `CoeffToSlot` / `SlotToCoeff` linear
transforms over `primePowerBatchEquiv`, a single packed bootstrapping ciphertext encrypting `s_in`
under `s_out`, and simultaneous slotwise Hensel digit extraction with both Beigel–Tarui and
Chen–Han lifting polynomials (background: [BrakerskiGentryVaikuntanathan2014], [ChenHan2018],
[GentryHaleviSmart2012], [HaleviShoup2014], [HaleviShoup2018], [SmartVercauteren2014]):

1. **Prime-power BSGS linear transforms** (`primePowerDiagPoly`, `primePowerBlockMat`,
   `bgvPrimePowerLinearNoise`, `bgvPrimePowerLinear`,
   `bgvPrimePowerLinear_phase_and_noise_le`,
   `bgvPrimePowerLinear_coeffToSlot_phase_and_noise_le`,
   `bgvPrimePowerLinear_slotToCoeff_phase_and_noise_le`): generalizes `SlotBatching.diagPoly`
   from prime `t` to `ZMod (p ^ k)` (odd `p`, any `k`), wraps `SlotBatching.fullLinear` with
   `materializeCiphertext`, and proves phase/noise bounds for arbitrary `T_max`-scaled rotation
   keys (`p ^ k ∣ T_max`), including `CoeffToSlot` (`negacyclicInvEvalMat`) and `SlotToCoeff`
   (`negacyclicEvalMat`).
2. **Packed slotwise digit extraction** (`bgvPackedDigitExtractWith_phase_and_noise_le`,
   `bgvPackedDigitExtract_phase_and_noise_le`, `bgvPackedDigitExtractChenHan_phase_and_noise_le`):
   reuses `bgvDigitExtractWith`, `bgvDigitExtract`, and `bgvDigitExtractChenHan` (with materialized
   Horner evaluation `bgvHornerCt`) from
   `CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapChenHan.lean`
   simultaneously across all `2 × (2 ^ m / 2)` CRT slots, and reuses `bgvDigitExtractNoiseWith`,
   `bgvDigitExtractNoise`, and `bgvDigitExtractChenHanNoise` verbatim.
3. **Packed homomorphic linear phase and end-to-end bootstrapping** (`bgvPackedHomPhase`,
   `bgvPackedHomPhase_phase_and_noise_le`, `bgvPackedBootstrapNoiseWith`,
   `bgvPackedBootstrapNoise`, `bgvPackedBootstrapChenHanNoise`, `bgvPackedBootstrapWith`,
   `bgvPackedBootstrap`, `bgvPackedBootstrapChenHan`,
   `bgvPackedBootstrapWith_phase_and_noise_le`, `bgvPackedBootstrapWith_decrypt_eq`,
   `bgvPackedBootstrap_decrypt_eq`, `bgvPackedBootstrapChenHan_decrypt_eq`,
   `bgvPackedBootstrapChenHanNoise_le_beigelTarui`): uses a single bootstrapping ciphertext `bk_s`
   encrypting `s_in` mod `p ^ (e + r)` under `s_out` and a single shared
   `(rlk, babyKeys, giantKeys, swapKey)` tuple scaled by `p ^ (e + r)` across `CoeffToSlot`, digit
   extraction, and `SlotToCoeff` (with `S2C` reusing the `C2S` rotation keys via `p ^ e ∣
   p ^ (e + r)`), recovering `m` and its exact `primePowerBatchEquiv` slot vector.

## Scope

Deterministic algebraic and worst-case `ℓ_∞` noise bounds for power-of-two cyclotomic rings
`Negacyclic R (2 ^ m)` (`1 ≤ m`) with odd `p`, root `ζ₀ : ZMod p` satisfying `ζ₀ ^ (2 ^ m) = -1`,
plaintext modulus `p ^ e`, `r` noise-extraction digits, `0 < q₀`, `q₀ ≡ q_in [MOD p ^ e]`, BSGS
factorization `n₂ * n₁ = 2 ^ m / 2`, and target modulus `Q` (`Nat.Coprime p Q` when `r ≠ 0`).
In `bgvPackedBootstrapWith_phase_and_noise_le` and the decryption theorems, the modulus-switching
margin `hmargin` forces `r ≠ 0` and `2 ≤ p` (matching
`CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean`; `hmargin` is unsatisfiable at `r = 0`
when `0 < q₀`, and at `p = 1`).
Both self-bootstrapping (`s_in = s_out`) and key-switching bootstrapping (`s_in ≠ s_out`) are
covered. `bgvPackedHomPhase` reuses `bgvHomLinearPhaseNoise` verbatim; packed digit extraction
reuses `bgvHornerCt`, `bgvDigitExtractWith`, `bgvDigitExtract`, `bgvDigitExtractChenHan`,
`bgvHornerNoise`, `bgvDigitExtractNoiseWith`, `bgvDigitExtractNoise`, and
`bgvDigitExtractChenHanNoise` verbatim. `bgvPrimePowerLinear` wraps `SlotBatching.fullLinear` in a
single outer `materializeCiphertext` (its internal `bsgsDiag` is not itself materialized).
Hoisting, RNS/NTT execution, probabilistic noise tails, and circular-security reductions are out of
scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.primePowerDiagPoly`: pre-rotated BSGS diagonal over `ZMod (p ^ k)` via
  `primePowerBatchEquiv`.
* `Cslib.Crypto.RLWE.BGV.primePowerBlockMat`: `2 × 2` block view of a `2 ^ m × 2 ^ m` matrix under
  `slotIndexEquiv`.
* `Cslib.Crypto.RLWE.BGV.bgvPrimePowerLinearNoise`, `Cslib.Crypto.RLWE.BGV.bgvPrimePowerLinear`:
  computable `ℓ_∞` noise bound and materialized wrapper around `SlotBatching.fullLinear`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedHomPhase`: packed homomorphic evaluation of `b_poly - a * s_in`
  modulo `T` against a single bootstrapping ciphertext `bk_s`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapNoiseWith`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapNoise`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapChenHanNoise`: generic, Beigel–Tarui, and Chen–Han
  computable `ℓ_∞` noise bounds for packed BGV bootstrapping.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapWith`, `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrap`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapChenHan`: generic (`bgvPackedBootstrapWith`, unexposed)
  and `@[expose]` Beigel–Tarui (`bgvPackedBootstrap`) and Chen–Han (`bgvPackedBootstrapChenHan`)
  packed SIMD BGV bootstrapping pipelines sharing one rotation-key tuple across `C2S` and `S2C`.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvPrimePowerLinear_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvPrimePowerLinear_coeffToSlot_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvPrimePowerLinear_slotToCoeff_phase_and_noise_le`: phase invariants and
  `ℓ_∞` noise bounds for prime-power BSGS linear maps, `CoeffToSlot`, and `SlotToCoeff`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedDigitExtractWith_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedDigitExtract_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedDigitExtractChenHan_phase_and_noise_le`: slotwise phase/noise
  bounds for `bgvDigitExtractWith`, `bgvDigitExtract`, and `bgvDigitExtractChenHan`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedHomPhase_phase_and_noise_le`: phase invariant and
  `bgvHomLinearPhaseNoise` bound for `bgvPackedHomPhase`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapWith_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapWith_decrypt_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrap_decrypt_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapChenHan_decrypt_eq`: end-to-end phase invariants and
  exact decryption correctness for generic, Beigel–Tarui, and Chen–Han packed BGV bootstrapping.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapChenHanNoise_le_beigelTarui`: universal noise dominance
  of Chen–Han over Beigel–Tarui packed BGV bootstrapping.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT, vol. 6, no. 3, pp. 1–36, 2014.
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337,
  Springer, 2018.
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

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial Cslib.Negacyclic

/-! ### 1. Prime-Power BSGS Linear Transforms (`CoeffToSlot` and `SlotToCoeff`) -/

/-- Pre-rotated `(i, j)` plaintext diagonal over `ZMod (p ^ k)` for a per-row matrix pair `M`,
generalizing `SlotBatching.diagPoly` to prime-power moduli via `primePowerBatchEquiv`. -/
@[expose] def primePowerDiagPoly {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (n₁ i j : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k))) :
    Negacyclic (ZMod (p ^ k)) (2 ^ m) :=
  (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm fun row col =>
    M row (SlotBatching.rotCol (2 ^ m / 2 - (i * n₁) % (2 ^ m / 2)) col)
      (SlotBatching.rotCol j col)

/-- `2 × 2` block view of a `2 ^ m × 2 ^ m` matrix under `SlotBatching.slotIndexEquiv`. -/
@[expose] def primePowerBlockMat {R : Type*} {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) :
    Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) R :=
  fun row row' => Matrix.of fun col col' =>
    A (SlotBatching.slotIndexEquiv hm (row, col)) (SlotBatching.slotIndexEquiv hm (row', col'))

/-- Computable `ℓ_∞` noise bound for `bgvPrimePowerLinear` with plaintext modulus `T`, centered
diagonals (`B_d = T / 2`), and rotation keys scaled by `T_max` (`T ∣ T_max`). -/
@[expose] def bgvPrimePowerLinearNoise (m T T_max n₁ n₂ b ksLen kskBd B_v : ℕ) : ℕ :=
  let d := 2 ^ m
  let B_d := T / 2
  2 * (n₂ * n₁ * d * B_d * B_v) +
    T_max * (2 * SlotBatching.bsgsKsFactor d n₁ n₂ B_d + n₂ * n₁ * d * B_d) *
      (ksLen * d * (2 ^ b - 1) * kskBd)

/-- Materialized wrapper around `SlotBatching.fullLinear` for prime-power slot transforms. -/
@[expose] def bgvPrimePowerLinear {m q : ℕ} (b ksLen n₁ n₂ : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ksLen)
    (swapKey : KeySwitchKey (2 ^ m) q ksLen)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  materializeCiphertext
    (SlotBatching.fullLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct)

private theorem primePowerBatchEquiv_bsgsPoly {m p k n₁ n₂ : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k)))
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (bsgsPoly (fun (i : Fin n₂) (j : Fin n₁) =>
          primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val M) a) row col =
      (M row).mulVec (fun c => primePowerBatchEquiv hm hp ζ₀ hζ₀ a row c) col := by
  have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (halfDim_pos hm)⟩
  have hterm (i : Fin n₂) (j : Fin n₁) :
      primePowerBatchEquiv hm hp ζ₀ hζ₀
          (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five)
              (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val M) *
            galoisAutomorph (5 ^ (i.val * n₁ + j.val)) (Odd.pow odd_five) a) row col =
        M row col (SlotBatching.rotCol (i.val * n₁ + j.val) col) *
          primePowerBatchEquiv hm hp ζ₀ hζ₀ a row
            (SlotBatching.rotCol (i.val * n₁ + j.val) col) := by
    simp only [map_mul, Pi.mul_apply, primePowerBatchEquiv_galois_five_pow, primePowerDiagPoly,
      RingEquiv.apply_symm_apply, SlotBatching.rotCol_add]
    congr 2
    apply Fin.ext
    rw [SlotBatching.rotCol_val]
    have hdiv : i.val * n₁ + (2 ^ m / 2 - (i.val * n₁) % (2 ^ m / 2)) =
        (i.val * n₁ / (2 ^ m / 2) + 1) * (2 ^ m / 2) := by
      have := Nat.div_add_mod (i.val * n₁) (2 ^ m / 2)
      have := Nat.mod_lt (i.val * n₁) (halfDim_pos hm)
      rw [add_mul, one_mul, mul_comm (i.val * n₁ / (2 ^ m / 2))]
      omega
    rw [← Nat.add_assoc, Nat.add_assoc col.val, hdiv, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt col.isLt]
  rw [bsgsPoly, map_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [galoisAutomorph_powMod_five, map_sum, Finset.sum_apply, hterm,
    ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (finProdFinEquiv.trans (finCongr hn)) _
    (fun c : Fin (2 ^ m / 2) =>
      M row col (col + c) * primePowerBatchEquiv hm hp ζ₀ hζ₀ a row (col + c)) fun q => by
      have hcol : SlotBatching.rotCol (q.1.val * n₁ + q.2.val) col =
          col + (finProdFinEquiv.trans (finCongr hn)) q := Fin.ext (by
        simp only [SlotBatching.rotCol_val, Fin.val_add, Equiv.trans_apply, finCongr_apply,
          Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
        exact congrArg (· % _) (by ring))
      rw [hcol]).trans ?_
  rw [Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv (Equiv.addLeft col) _ _ fun _ => rfl

private theorem primePowerBatchEquiv_fullLinear_poly {m p k n₁ n₂ : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k)))
    (a : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (hu : castPoly (q := p ^ k) a = (primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    primePowerBatchEquiv hm hp ζ₀ hζ₀
        (castPoly (q := p ^ k) (bsgsPoly dSame a +
          bsgsPoly dCross (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) a)))
        row col =
      ∑ row' : Fin 2, (M row row').mulVec (u row') col := by
  intro dSame dCross
  rw [map_add, castPoly, mapPoly_bsgsPoly, mapPoly_bsgsPoly, mapPoly_galoisAutomorph, hu,
    map_add, Pi.add_apply, Pi.add_apply]
  have hd (N : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k))) :
      (fun (i : Fin n₂) (j : Fin n₁) =>
        mapPoly (Int.castRingHom (ZMod (p ^ k)))
          (centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val N))) =
        fun i j => primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val N :=
    funext fun _ => funext fun _ => castPoly_centerLiftPoly _
  rw [hd, hd, primePowerBatchEquiv_bsgsPoly hm hp ζ₀ hζ₀ hn,
    primePowerBatchEquiv_bsgsPoly hm hp ζ₀ hζ₀ hn]
  simp only [primePowerBatchEquiv_galois_swap, RingEquiv.apply_symm_apply]
  fin_cases row <;> simp [Fin.sum_univ_two, Fin.rev, add_comm]

private theorem primePowerBlockMat_mulVec {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R)
    (u : Fin 2 → Fin (2 ^ m / 2) → R) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    ∑ row' : Fin 2, (primePowerBlockMat hm A row row').mulVec (u row') col =
      A.mulVec (fun j =>
        let q := (SlotBatching.slotIndexEquiv hm).symm j
        u q.1 q.2) (SlotBatching.slotIndexEquiv hm (row, col)) := by
  simp only [primePowerBlockMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (SlotBatching.slotIndexEquiv hm) _ _ fun q => by
    simp only [Equiv.symm_apply_apply]

/-- Phase invariant and `ℓ_∞` noise bound `bgvPrimePowerLinearNoise` for `bgvPrimePowerLinear`
using center-lifted `primePowerDiagPoly` diagonals and `T_max`-scaled rotation keys
(`p ^ k ∣ T_max`). -/
theorem bgvPrimePowerLinear_phase_and_noise_le {m p k T_max Q n₁ n₂ b ksLen kskBd B_v : ℕ}
    [NeZero Q] (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ k ∣ T_max) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun l => (T_max : ℤ) • e_baby j l))
    (he_baby : ∀ j l i, |(e_baby j l).coeffs i| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun l => (T_max : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey (fun l => (T_max : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k)))
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k))
    (hph : ct.phase s = castPoly v)
    (hslot : ∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ k) v) row col =
      u row col)
    (hv : ∀ idx, |v.coeffs idx| ≤ B_v) :
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (bgvPrimePowerLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSame dCross ct).phase s =
        castPoly v' ∧
      (∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ k) v') row col =
        ∑ row' : Fin 2, (M row row').mulVec (u row') col) ∧
      ∀ idx, |v'.coeffs idx| ≤
        bgvPrimePowerLinearNoise m (p ^ k) T_max n₁ n₂ b ksLen kskBd B_v := by
  intro dSame dCross
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  obtain ⟨m_div, hm_div⟩ := hdvd
  have hscale (f : Fin ksLen → Negacyclic ℤ (2 ^ m)) :
      (fun l => (p ^ k : ℤ) • ((m_div : ℤ) • f l)) = fun l => (T_max : ℤ) • f l :=
    funext fun l => by rw [smul_smul, ← Nat.cast_pow, ← Nat.cast_mul, ← hm_div]
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := SlotBatching.fullLinear_phase_and_noise_le
    b ksLen n₁ n₂ (p ^ k) (m_div * kskBd) (p ^ k / 2) hQ_len s
    babyKeys (fun j l => (m_div : ℤ) • e_baby j l) (fun j hj => hscale (e_baby j) ▸ hbaby j hj)
    (fun j l => abs_natSmul_coeffs_le (he_baby j l))
    giantKeys (fun i l => (m_div : ℤ) • e_giant i l) (fun i hi => hscale (e_giant i) ▸ hgiant i hi)
    (fun i l => abs_natSmul_coeffs_le (he_giant i l))
    swapKey (fun l => (m_div : ℤ) • e_swap l) (hscale e_swap ▸ hswap)
    (fun l => abs_natSmul_coeffs_le (he_swap l))
    dSame dCross (fun _ _ => abs_centerLiftPoly_le _) (fun _ _ => abs_centerLiftPoly_le _)
    ct v hph
  let sw (x : Negacyclic ℤ (2 ^ m)) :=
    galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) x
  refine ⟨bsgsPoly dSame v + bsgsPoly dCross (sw v) + (p ^ k : ℤ) • e_ks,
    by rw [bgvPrimePowerLinear, materializeCiphertext_eq]; exact hph_out, ?_, fun idx => ?_⟩
  · rw [map_add, ← Nat.cast_pow, castPoly_smul_self, add_zero]
    exact primePowerBatchEquiv_fullLinear_poly hm hp ζ₀ hζ₀ hn M v u
      ((primePowerBatchEquiv hm hp ζ₀ hζ₀).injective (by
        rw [RingEquiv.apply_symm_apply]
        exact funext fun row => funext fun col => hslot row col))
  · have h1 := SlotBatching.abs_bsgsPoly_le (m := m) (n₁ := n₁) (n₂ := n₂) (d := dSame)
      (B_d := p ^ k / 2) (fun _ _ => abs_centerLiftPoly_le _) hv idx
    have h2 := SlotBatching.abs_bsgsPoly_le (m := m) (n₁ := n₁) (n₂ := n₂) (d := dCross)
      (B_d := p ^ k / 2) (fun _ _ => abs_centerLiftPoly_le _)
      (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
        ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m) hv) idx
    have h3 : |((p ^ k : ℤ) • e_ks).coeffs idx| ≤
        ((T_max * (2 * SlotBatching.bsgsKsFactor (2 ^ m) n₁ n₂ (p ^ k / 2) +
            n₂ * n₁ * 2 ^ m * (p ^ k / 2)) * (ksLen * 2 ^ m * (2 ^ b - 1) * kskBd) : ℕ) : ℤ) := by
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) k)]
      refine (mul_le_mul_of_nonneg_left (hbd_ks idx)
        (pow_nonneg (Int.natCast_nonneg _) k)).trans_eq ?_
      rw [← Nat.cast_pow, ← Nat.cast_mul, hm_div]
      exact congrArg Nat.cast (by ring)
    refine ((show |(bsgsPoly dSame v + bsgsPoly dCross (sw v) + (p ^ k : ℤ) • e_ks).coeffs idx| ≤
        |(bsgsPoly dSame v).coeffs idx| + |(bsgsPoly dCross (sw v)).coeffs idx| +
          |((p ^ k : ℤ) • e_ks).coeffs idx| by
        simp only [Negacyclic.coeffs_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add h1 h2) h3)).trans_eq ?_
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact congrArg Nat.cast (by dsimp only [bgvPrimePowerLinearNoise]; ring)

/-- `CoeffToSlot` specialization of `bgvPrimePowerLinear_phase_and_noise_le`: maps the input
phase's polynomial coefficients modulo `p ^ k` into its `primePowerBatchEquiv` SIMD slots. -/
theorem bgvPrimePowerLinear_coeffToSlot_phase_and_noise_le
    {m p k T_max Q n₁ n₂ b ksLen kskBd B_v : ℕ} [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ k ∣ T_max) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun l => (T_max : ℤ) • e_baby j l))
    (he_baby : ∀ j l i, |(e_baby j l).coeffs i| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun l => (T_max : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey (fun l => (T_max : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v) (hv : ∀ idx, |v.coeffs idx| ≤ B_v) :
    let M := primePowerBlockMat hm
      (negacyclicInvEvalMat (henselLiftRoot p k ζ₀) (twoPowInvMod m p k))
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (bgvPrimePowerLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSame dCross ct).phase s =
        castPoly v' ∧
      (∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ k) v') row col =
        (v.coeffs (SlotBatching.slotIndex m row col) : ZMod (p ^ k))) ∧
      ∀ idx, |v'.coeffs idx| ≤
        bgvPrimePowerLinearNoise m (p ^ k) T_max n₁ n₂ b ksLen kskBd B_v := by
  intro M dSame dCross
  let u := primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ k) v)
  obtain ⟨v', hph', hslot', hbd'⟩ := bgvPrimePowerLinear_phase_and_noise_le hm hp ζ₀ hζ₀ hn hdvd
    hQ_len s babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap
    he_swap M ct v u hph (fun _ _ => rfl) hv
  refine ⟨v', hph', fun row col => (hslot' row col).trans ?_, hbd'⟩
  rw [primePowerBlockMat_mulVec hm _ u row col]
  have hu_eq : (fun j => let q := (SlotBatching.slotIndexEquiv hm).symm j; u q.1 q.2) =
      primePowerCRTEquiv hp ζ₀ hζ₀ (castPoly (q := p ^ k) v) := funext fun j => by
    simp only [u, primePowerBatchEquiv_apply, ← SlotBatching.slotIndexEquiv_apply hm,
      Equiv.apply_symm_apply]
  rw [hu_eq, ← primePowerCRTEquiv_coeffToSlot hp ζ₀ hζ₀ (castPoly (q := p ^ k) v),
    primePowerCoeffToSlot, RingEquiv.apply_symm_apply,
    SlotBatching.slotIndexEquiv_apply hm (row, col),
    castPoly, coeffs_mapPoly, Int.coe_castRingHom]

/-- `SlotToCoeff` specialization of `bgvPrimePowerLinear_phase_and_noise_le`: maps a ciphertext
holding `(target.coeffs (SlotBatching.slotIndex m row col) : ZMod (p ^ k))` in every SIMD slot
back to a ciphertext with phase `castPoly (q := p ^ k) target`. -/
theorem bgvPrimePowerLinear_slotToCoeff_phase_and_noise_le
    {m p k T_max Q n₁ n₂ b ksLen kskBd B_v : ℕ} [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ k ∣ T_max) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun l => (T_max : ℤ) • e_baby j l))
    (he_baby : ∀ j l i, |(e_baby j l).coeffs i| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun l => (T_max : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
      swapKey (fun l => (T_max : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (ct : Ciphertext (2 ^ m) Q) (v target : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hslot : ∀ row col, primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ k) v) row col =
      (target.coeffs (SlotBatching.slotIndex m row col) : ZMod (p ^ k)))
    (hv : ∀ idx, |v.coeffs idx| ≤ B_v) :
    let M := primePowerBlockMat hm (negacyclicEvalMat (henselLiftRoot p k ζ₀))
    let dSame : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r))
    let dCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
      centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun r => M r r.rev))
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (bgvPrimePowerLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSame dCross ct).phase s =
        castPoly v' ∧
      castPoly (q := p ^ k) v' = castPoly (q := p ^ k) target ∧
      ∀ idx, |v'.coeffs idx| ≤
        bgvPrimePowerLinearNoise m (p ^ k) T_max n₁ n₂ b ksLen kskBd B_v := by
  intro M dSame dCross
  let u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k) :=
    fun row col => (target.coeffs (SlotBatching.slotIndex m row col) : ZMod (p ^ k))
  obtain ⟨v', hph', hslot', hbd'⟩ := bgvPrimePowerLinear_phase_and_noise_le hm hp ζ₀ hζ₀ hn hdvd
    hQ_len s babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap
    he_swap M ct v u hph hslot hv
  refine ⟨v', hph', (primePowerBatchEquiv hm hp ζ₀ hζ₀).injective
    (funext fun row => funext fun col => (hslot' row col).trans ?_), hbd'⟩
  rw [primePowerBlockMat_mulVec hm _ u row col]
  have hu_eq : (fun j => let q := (SlotBatching.slotIndexEquiv hm).symm j; u q.1 q.2) =
      (castPoly (q := p ^ k) target).coeffs := funext fun j => by
    simp only [u, ← SlotBatching.slotIndexEquiv_apply hm, Equiv.apply_symm_apply, castPoly,
      coeffs_mapPoly, Int.coe_castRingHom]
  rw [hu_eq, negacyclicEvalMat_mulVec _ (henselLiftRoot_pow_eq_neg_one hp hζ₀)]
  simp only [primePowerBatchEquiv_apply, primePowerCRTEquiv_apply,
    SlotBatching.slotIndexEquiv_apply hm (row, col)]
  rfl

/-! ### 2. Packed Slotwise Digit Extraction -/

private theorem mul_p_eq_of_castHom_eq {p k : ℕ} (hp : 0 < p) {x y : ZMod (p ^ (k + 1))}
    (h : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) x =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) y) :
    (p : ZMod (p ^ (k + 1))) * x = (p : ZMod (p ^ (k + 1))) * y := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have hcast (z : ZMod (p ^ (k + 1))) : ((z.val : ℤ) : ZMod (p ^ k)) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) z := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (y.val : ℤ) (x.val : ℤ) (p ^ k)).mp
    (by rw [hcast x, hcast y, h])
  have hpk : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
    rw [pow_succ', Nat.cast_mul]
  have heq := (ZMod.intCast_eq_intCast_iff_dvd_sub ((p : ℤ) * (y.val : ℤ))
    ((p : ℤ) * (x.val : ℤ)) (p ^ (k + 1))).mpr
    ⟨c, by rw [hpk, ← mul_sub, hc]; ring⟩
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using heq.symm

private theorem slot_sub_digit_modEq {m p k : ℕ} (hm : 1 ≤ m) (hpo : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (hp : 0 < p) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ)
    (v w_d m' : Negacyclic ℤ (2 ^ m))
    (hslot : ∀ r0 c0, primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (k + 1)) v) r0 c0 =
      (u r0 c0 : ZMod (p ^ (k + 1))))
    (hslot_d : ∀ r0 c0, primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (k + 1)) w_d) r0 c0 =
      ((u r0 c0 % p : ℕ) : ZMod (p ^ (k + 1))))
    (hm'_slot : ∀ r0 c0, primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ k) m') r0 c0 =
      ((u r0 c0 / p : ℕ) : ZMod (p ^ k))) :
    castPoly (q := p * p ^ k) (v - w_d) = castPoly (q := p * p ^ k) ((p : ℤ) • m') := by
  rw [show p * p ^ k = p ^ (k + 1) by rw [pow_succ]; ring]
  refine (primePowerBatchEquiv hm hpo ζ₀ hζ₀).injective (funext fun r0 => funext fun c0 => ?_)
  have hred : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
      (primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (k + 1)) m') r0 c0) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
        ((u r0 c0 / p : ℕ) : ZMod (p ^ (k + 1))) := by
    rw [← primePowerBatchEquiv_mapPoly_castHom hm hpo (Nat.le_succ k) ζ₀ hζ₀,
      show mapPoly (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)))
        (castPoly (q := p ^ (k + 1)) m') = castPoly (q := p ^ k) m' from
        Negacyclic.ext (funext fun _ => by simp only [castPoly, coeffs_mapPoly,
          Int.coe_castRingHom, map_intCast]), hm'_slot r0 c0, map_natCast]
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, hslot r0 c0, hslot_d r0 c0,
    show castPoly (q := p ^ (k + 1)) ((p : ℤ) • m') = (p : Negacyclic (ZMod (p ^ (k + 1))) (2 ^ m))
      * castPoly (q := p ^ (k + 1)) m' by
        rw [show (p : ℤ) • m' = p • m' from natCast_zsmul m' p, map_nsmul, nsmul_eq_mul],
    map_mul, map_natCast, Pi.mul_apply, Pi.mul_apply,
    show (p : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ (k + 1))) r0 c0 = (p : ZMod (p ^ (k + 1)))
      from rfl, mul_p_eq_of_castHom_eq hp hred, ← Nat.cast_mul, ← Nat.cast_sub (Nat.mod_le _ p),
    show u r0 c0 - u r0 c0 % p = p * (u r0 c0 / p) by have := Nat.div_add_mod (u r0 c0) p; omega]

private theorem primePowerBatchEquiv_horner_foldr {m p k : ℕ} (hm : 1 ≤ m) (hpo : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (v : Negacyclic ℤ (2 ^ m)) (u : ℕ)
    (r0 : Fin 2) (c0 : Fin (2 ^ m / 2))
    (hslot : primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ k) v) r0 c0 =
      (u : ZMod (p ^ k))) :
    ∀ cs : List ℤ,
      primePowerBatchEquiv hm hpo ζ₀ hζ₀
        (cs.foldr (fun a acc => castPoly (q := p ^ k) (a • (1 : Negacyclic ℤ (2 ^ m))) +
          castPoly (q := p ^ k) v * acc) 0) r0 c0 =
        ((cs.foldr (fun a acc => a + (u : ℤ) * acc) 0 : ℤ) : ZMod (p ^ k))
  | [] => by simp only [List.foldr_nil, map_zero, Pi.zero_apply, Int.cast_zero]
  | a :: cs => by
    rw [List.foldr_cons, map_add, map_mul, Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
      primePowerBatchEquiv_horner_foldr hm hpo ζ₀ hζ₀ v u r0 c0 hslot cs, hslot, List.foldr_cons,
      Int.cast_add, Int.cast_mul, Int.cast_natCast,
      show castPoly (q := p ^ k) (a • (1 : Negacyclic ℤ (2 ^ m))) = a • 1 by
        rw [map_zsmul, map_one], map_zsmul, map_one, Pi.smul_apply, Pi.smul_apply, Pi.one_apply,
      Pi.one_apply, zsmul_eq_mul, mul_one]

/-- Generic slotwise phase invariant and `ℓ_∞` noise bound `bgvDigitExtractNoiseWith` for
`r`-step `bgvDigitExtractWith` (guarded on `r ≠ 0 →` for `hp`, `hcop`, `hq`, `hrlk`, `he_rlk`,
and `hdvd`). -/
theorem bgvPackedDigitExtractWith_phase_and_noise_le
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m Q p e T_max b ksLen kskBd : ℕ} (hm : 1 ≤ m) (hpo : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (s : Negacyclic (ZMod Q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) Q ksLen)
    (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m)) :
    ∀ (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ) (B : ℕ)
      (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m)),
      (r ≠ 0 → 2 ≤ p) →
      (r ≠ 0 → Nat.Coprime p Q) →
      (r ≠ 0 → Q ≤ 2 ^ (ksLen * b)) →
      (r ≠ 0 → IsKSK b s (s ^ 2) rlk fun j => (T_max : ℤ) • e_rlk j) →
      (r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd) →
      (r ≠ 0 → p ^ (e + r) ∣ T_max) →
      ct.phase s = castPoly v →
      (∀ row col,
        primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (e + r)) v) row col =
          (u row col : ZMod (p ^ (e + r)))) →
      (∀ idx, |v.coeffs idx| ≤ B) →
      ∃ v' : Negacyclic ℤ (2 ^ m),
        (bgvDigitExtractWith liftPoly p e b ksLen rlk r ct).phase s = castPoly v' ∧
        (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ e) v') row col =
          ((u row col / p ^ r : ℕ) : ZMod (p ^ e))) ∧
        ∀ idx, |v'.coeffs idx| ≤
          bgvDigitExtractNoiseWith degBd (2 ^ m) p e T_max b ksLen kskBd r B
  | 0, _, _, _, v, _, _, _, _, _, _, hph, hslot, hv =>
      ⟨v, by simpa only [bgvDigitExtractWith_zero] using hph,
        by simpa using hslot, by simpa [bgvDigitExtractNoiseWith] using hv⟩
  | r + 1, u, B, ct, v, hp, hcop, hq, hrlk, he_rlk, hdvd, hph, hslot, hv => by
      let T := p ^ (e + r + 1)
      let T' := p ^ (e + r)
      have hr := Nat.succ_ne_zero r
      have hp2 : 2 ≤ p := hp hr
      have hT : NeZero T := ⟨pow_ne_zero _ (by omega)⟩
      have hQ : NeZero Q := ⟨fun h0 => by
        have hc := hcop hr
        rw [h0, Nat.coprime_zero_right] at hc
        omega⟩
      let f := liftPoly (e + r + 1)
      let cs := (List.range (f.natDegree + 1)).map f.coeff
      obtain ⟨w_d, hph_d, hm_d, hbd_d⟩ := bgvHornerCt_phase_and_noise_le (T := T) (T_max := T_max)
        (hdvd hr) (hq hr) s rlk e_rlk (hrlk hr) (he_rlk hr) ct v hph hv cs
      have hslot_v (r0 : Fin 2) (c0 : Fin (2 ^ m / 2)) :
          primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := T) v) r0 c0 = (u r0 c0 : ZMod T) := by
        cases (show p ^ (e + (r + 1)) = T by congr 1)
        exact hslot r0 c0
      have hslot_d' (r0 : Fin 2) (c0 : Fin (2 ^ m / 2)) :
          primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := T) w_d) r0 c0 =
            ((u r0 c0 % p : ℕ) : ZMod T) := by
        rw [hm_d, primePowerBatchEquiv_horner_foldr hm hpo ζ₀ hζ₀ v (u r0 c0) r0 c0
            (hslot_v r0 c0) cs,
          show cs.foldr (fun a acc => a + (u r0 c0 : ℤ) * acc) 0 = f.eval (u r0 c0 : ℤ) from
            (Polynomial.eval_ofCoeffList (u r0 c0 : ℤ) cs).symm.trans (congrArg (Polynomial.eval _)
              (Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self f.natDegree)))]
        simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ T).mpr (by
          simpa only [T, f, Int.natCast_emod, Nat.cast_pow] using
            hlift (e + r + 1) (by omega) (u r0 c0 : ℤ) :
          f.eval (u r0 c0 : ℤ) ≡ ((u r0 c0 % p : ℕ) : ℤ) [ZMOD (T : ℤ)])
      let m' : Negacyclic ℤ (2 ^ m) := centerLiftPoly
        ((primePowerBatchEquiv hm hpo ζ₀ hζ₀).symm fun r0 c0 => ((u r0 c0 / p : ℕ) : ZMod T'))
      have hm'_slot (r0 : Fin 2) (c0 : Fin (2 ^ m / 2)) :
          primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := T') m') r0 c0 =
            ((u r0 c0 / p : ℕ) : ZMod T') := by
        simp only [m', castPoly_centerLiftPoly, RingEquiv.apply_symm_apply]
      obtain ⟨w_next, _, hph_n, hm_n, hbd_n⟩ := bgvDivPlain_phase_and_noise_le
        (by omega) (hcop hr) s (materializeCiphertext (ct - bgvHornerCt T b ksLen rlk ct cs))
        (v - w_d) m'
        (by rw [materializeCiphertext_eq, Ciphertext.phase_sub, hph, hph_d, ← map_sub])
        (slot_sub_digit_modEq (k := e + r) hm hpo ζ₀ hζ₀ (by omega) u v w_d m'
          hslot_v hslot_d' hm'_slot)
        (fun idx => (abs_sub _ _).trans (add_le_add (hv idx) ((hbd_d idx).trans (Int.ofNat_le.mpr
          (bgvHornerNoise_mono (n₂ := degBd (e + r + 1) + 1) (by
            simpa [cs] using Nat.succ_le_succ (hdeg (e + r + 1) (by omega))))))))
      obtain ⟨v', hph', hslot', hbd'⟩ := bgvPackedDigitExtractWith_phase_and_noise_le hm hpo ζ₀ hζ₀
        hlift hdeg s rlk e_rlk r (fun r0 c0 => u r0 c0 / p)
        ((B + bgvHornerNoise (2 ^ m) T T_max b ksLen kskBd B (degBd (e + r + 1) + 1)) / p)
        _ w_next (fun _ => hp2) (fun _ => hcop hr) (fun _ => hq hr) (fun _ => hrlk hr)
        (fun _ => he_rlk hr) (fun _ => dvd_trans (pow_dvd_pow p (Nat.le_succ (e + r))) (hdvd hr))
        hph_n (fun r0 c0 => by rw [hm_n, hm'_slot r0 c0]) hbd_n
      rw [bgvDigitExtractWith_succ]
      exact ⟨v', hph', fun r0 c0 => by
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hslot' r0 c0, hbd'⟩

/-- Slotwise phase invariant and `bgvDigitExtractNoise` bound for `bgvDigitExtract` (guarded on
`r ≠ 0 →` for `hp`, `hcop`, `hq`, `hrlk`, `he_rlk`, and `hdvd`). -/
theorem bgvPackedDigitExtract_phase_and_noise_le {m Q p e T_max b ksLen kskBd : ℕ}
    (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (s : Negacyclic (ZMod Q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) Q ksLen)
    (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ) (B : ℕ)
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hp : r ≠ 0 → p.Prime) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hq : r ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (hrlk : r ≠ 0 → IsKSK b s (s ^ 2) rlk fun j => (T_max : ℤ) • e_rlk j)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd)
    (hdvd : r ≠ 0 → p ^ (e + r) ∣ T_max) (hph : ct.phase s = castPoly v)
    (hslot : ∀ row col,
      primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (e + r)) v) row col =
        (u row col : ZMod (p ^ (e + r))))
    (hv : ∀ idx, |v.coeffs idx| ≤ B) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (bgvDigitExtract p e b ksLen rlk r ct).phase s = castPoly v' ∧
      (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ e) v') row col =
        ((u row col / p ^ r : ℕ) : ZMod (p ^ e))) ∧
      ∀ idx, |v'.coeffs idx| ≤ bgvDigitExtractNoise (2 ^ m) p e T_max b ksLen kskBd r B := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨v, by simpa only [bgvDigitExtract, bgvDigitExtractWith_zero] using hph,
      by simpa using hslot, by simpa [bgvDigitExtractNoise] using hv⟩
  · simpa only [bgvDigitExtract, ← bgvDigitExtractNoise_eq_with] using
      bgvPackedDigitExtractWith_phase_and_noise_le hm hpo ζ₀ hζ₀
        (fun ℓ _ x => BFV.eval_digitLiftPoly_modEq (hp hr) ℓ x)
        (fun ℓ _ => BFV.natDegree_digitLiftPoly_le p ℓ)
        s rlk e_rlk r u B ct v (fun _ => (hp hr).two_le) hcop hq hrlk he_rlk hdvd hph hslot hv

/-- Slotwise phase invariant and `bgvDigitExtractChenHanNoise` bound for `bgvDigitExtractChenHan`
(guarded on `r ≠ 0 →`). -/
theorem bgvPackedDigitExtractChenHan_phase_and_noise_le {m Q p e T_max b ksLen kskBd : ℕ}
    (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (s : Negacyclic (ZMod Q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) Q ksLen)
    (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (r : ℕ) (u : Fin 2 → Fin (2 ^ m / 2) → ℕ) (B : ℕ)
    (ct : Ciphertext (2 ^ m) Q) (v : Negacyclic ℤ (2 ^ m))
    (hp : r ≠ 0 → p.Prime) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hq : r ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (hrlk : r ≠ 0 → IsKSK b s (s ^ 2) rlk fun j => (T_max : ℤ) • e_rlk j)
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd)
    (hdvd : r ≠ 0 → p ^ (e + r) ∣ T_max)
    (hph : ct.phase s = castPoly v)
    (hslot : ∀ row col,
      primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ (e + r)) v) row col =
        (u row col : ZMod (p ^ (e + r))))
    (hv : ∀ idx, |v.coeffs idx| ≤ B) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (bgvDigitExtractChenHan p e b ksLen rlk r ct).phase s = castPoly v' ∧
      (∀ row col, primePowerBatchEquiv hm hpo ζ₀ hζ₀ (castPoly (q := p ^ e) v') row col =
        ((u row col / p ^ r : ℕ) : ZMod (p ^ e))) ∧
      ∀ idx, |v'.coeffs idx| ≤
        bgvDigitExtractChenHanNoise (2 ^ m) p e T_max b ksLen kskBd r B := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨v, by simpa only [bgvDigitExtractChenHan_zero] using hph,
      by simpa using hslot,
      by simpa [bgvDigitExtractChenHanNoise, bgvDigitExtractNoiseWith] using hv⟩
  · exact bgvPackedDigitExtractWith_phase_and_noise_le hm hpo ζ₀ hζ₀
      (fun _ _ x => eval_chenHanLiftPoly_modEq (hp hr) x)
      (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
      s rlk e_rlk r u B ct v (fun _ => (hp hr).two_le) hcop hq hrlk he_rlk hdvd hph hslot hv

/-! ### 3. Packed Homomorphic Linear Phase and End-to-End Bootstrapping -/

/-- Packed homomorphic evaluation of `b_poly - a * s_in` modulo `T` against a single bootstrapping
ciphertext `bk_s` encrypting `s_in` mod `T_bk` under `s_out`, centering `a` and `b_poly` modulo
`T` via `centerLiftPoly`. -/
@[expose] def bgvPackedHomPhase {d Q : ℕ} (T : ℕ) (bk_s : Ciphertext d Q)
    (a b_poly : Negacyclic ℤ d) : Ciphertext d Q :=
  materializeCiphertext
    (⟨0, castPoly (centerLiftPoly (castPoly (q := T) b_poly))⟩ -
      Ciphertext.mulConst (castPoly (centerLiftPoly (castPoly (q := T) a))) bk_s)

/-- Phase invariant and `bgvHomLinearPhaseNoise` bound for `bgvPackedHomPhase`: holds modulo any
divisor `T` of `T_bk` using a single bootstrapping ciphertext `bk_s`. -/
theorem bgvPackedHomPhase_phase_and_noise_le {d Q T T_bk B_bk : ℕ} [NeZero T_bk]
    (hdvd : T ∣ T_bk) (s_in s_out : Negacyclic ℤ d)
    (bk_s : Ciphertext d Q) (e_bk : Negacyclic ℤ d)
    (hbk : bk_s.phase (castPoly s_out) =
      castPoly (centerLiftPoly (castPoly (q := T_bk) s_in) + (T_bk : ℤ) • e_bk))
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (a b_poly : Negacyclic ℤ d) :
    ∃ v : Negacyclic ℤ d,
      (bgvPackedHomPhase T bk_s a b_poly).phase (castPoly s_out) = castPoly v ∧
      castPoly (q := T) v = castPoly (q := T) (b_poly - a * s_in) ∧
      ∀ idx, |v.coeffs idx| ≤ bgvHomLinearPhaseNoise d T T_bk B_bk := by
  have : NeZero T := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne T_bk) hdvd⟩
  obtain ⟨q_div, hq_div⟩ := hdvd
  let a_c := centerLiftPoly (castPoly (q := T) a)
  let b_c := centerLiftPoly (castPoly (q := T) b_poly)
  let w_bk := centerLiftPoly (castPoly (q := T_bk) s_in) + (T_bk : ℤ) • e_bk
  let v := b_c - a_c * w_bk
  refine ⟨v, ?_, ?_, fun idx => ?_⟩
  · rw [bgvPackedHomPhase, materializeCiphertext_eq, Ciphertext.phase_sub,
      Ciphertext.phase_mulConst, hbk]
    simp only [Ciphertext.phase, zero_mul, sub_zero, v, w_bk, a_c, b_c, map_sub, map_mul]
  · have hw_mod : castPoly (q := T) w_bk = castPoly (q := T) s_in := by
      have h0 : castPoly (q := T) ((T_bk : ℤ) • e_bk) = 0 := by
        rw [hq_div, Nat.cast_mul, mul_smul, castPoly_smul_self]
      rw [show w_bk = _ from rfl, map_add, h0, add_zero]
      ext idx
      simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr ⟨q_div, hq_div⟩)
          ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (ZMod.coe_valMinAbs _)))
    rw [show v = b_c - a_c * w_bk from rfl, map_sub, map_mul, castPoly_centerLiftPoly,
      castPoly_centerLiftPoly, hw_mod, map_sub, map_mul]
  · have hmul : |(a_c * w_bk).coeffs idx| ≤
        ((d * (T / 2) * (T_bk / 2 + T_bk * B_bk) : ℕ) : ℤ) :=
      (Negacyclic.abs_mul_coeffs_le (abs_centerLiftPoly_le _)
        (abs_encrypt_phase_le _ he_bk) idx).trans_eq (by
          push_cast
          ring)
    exact (abs_sub _ _).trans (by
      simpa only [v, Negacyclic.coeffs_sub, Pi.sub_apply, bgvHomLinearPhaseNoise,
        Nat.cast_add] using add_le_add (abs_centerLiftPoly_le _ idx) hmul)

/-- Generic computable worst-case `ℓ_∞` noise bound for packed BGV bootstrapping parameterized by
a lifting-polynomial degree-bound family `degBd : ℕ → ℕ`. -/
@[expose] def bgvPackedBootstrapNoiseWith (degBd : ℕ → ℕ)
    (m p e r n₁ n₂ b ksLen kskBd B_bk q₀ : ℕ) : ℕ :=
  let d := 2 ^ m
  let T_bk := p ^ (e + r)
  let T_e := p ^ e
  let B_z' := bgvHomLinearPhaseNoise d T_bk T_bk B_bk
  let B_c2s := bgvPrimePowerLinearNoise m T_bk T_bk n₁ n₂ b ksLen kskBd B_z'
  let B_I := bgvDigitExtractNoiseWith degBd d p e T_bk b ksLen kskBd r B_c2s
  let B_s2c := bgvPrimePowerLinearNoise m T_e T_bk n₁ n₂ b ksLen kskBd B_I
  let B_z := bgvHomLinearPhaseNoise d T_e T_bk B_bk
  B_z + (q₀ : ZMod T_e).valMinAbs.natAbs * B_s2c

/-- Computable worst-case `ℓ_∞` noise bound for Beigel–Tarui packed BGV bootstrapping. -/
@[expose] def bgvPackedBootstrapNoise (m p e r n₁ n₂ b ksLen kskBd B_bk q₀ : ℕ) : ℕ :=
  bgvPackedBootstrapNoiseWith (fun ℓ => (2 * ℓ - 1) * (p - 1))
    m p e r n₁ n₂ b ksLen kskBd B_bk q₀

/-- Computable worst-case `ℓ_∞` noise bound for Chen–Han packed BGV bootstrapping. -/
@[expose] def bgvPackedBootstrapChenHanNoise (m p e r n₁ n₂ b ksLen kskBd B_bk q₀ : ℕ) : ℕ :=
  bgvPackedBootstrapNoiseWith (fun ℓ => (ℓ - 1) * (p - 1) + 1)
    m p e r n₁ n₂ b ksLen kskBd B_bk q₀

private theorem bgvPrimePowerLinearNoise_mono_input {m T T_max n₁ n₂ b ksLen kskBd B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) :
    bgvPrimePowerLinearNoise m T T_max n₁ n₂ b ksLen kskBd B₁ ≤
      bgvPrimePowerLinearNoise m T T_max n₁ n₂ b ksLen kskBd B₂ := by
  dsimp only [bgvPrimePowerLinearNoise]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hB)) _

/-- For all `p, e, r`, Chen–Han packed BGV bootstrapping has a worst-case `ℓ_∞` noise bound no
larger than `bgvPackedBootstrapNoise`. -/
theorem bgvPackedBootstrapChenHanNoise_le_beigelTarui
    {m p e r n₁ n₂ b ksLen kskBd B_bk q₀ : ℕ} :
    bgvPackedBootstrapChenHanNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ ≤
      bgvPackedBootstrapNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ := by
  by_cases hp : p = 1
  · subst hp
    have h0 : (q₀ : ZMod (1 ^ e)).valMinAbs = 0 := by
      have : Subsingleton (ZMod (1 ^ e)) := by rw [one_pow]; infer_instance
      rw [Subsingleton.elim (q₀ : ZMod (1 ^ e)) 0, ZMod.valMinAbs_zero]
    simp only [bgvPackedBootstrapChenHanNoise, bgvPackedBootstrapNoise,
      bgvPackedBootstrapNoiseWith, h0, Int.natAbs_zero, zero_mul, add_zero, le_refl]
  · have hdig := bgvDigitExtractChenHanNoise_le_beigelTarui (d := 2 ^ m) (e := e)
      (T_max := p ^ (e + r)) (b := b) (ksLen := ksLen) (kskBd := kskBd) hp r
      (bgvPrimePowerLinearNoise m (p ^ (e + r)) (p ^ (e + r)) n₁ n₂ b ksLen kskBd
        (bgvHomLinearPhaseNoise (2 ^ m) (p ^ (e + r)) (p ^ (e + r)) B_bk))
    rw [bgvDigitExtractChenHanNoise, bgvDigitExtractNoise_eq_with] at hdig
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (bgvPrimePowerLinearNoise_mono_input hdig)) _

/-- Unexposed generic Halevi–Shoup packed SIMD BGV bootstrapping parameterized by
`liftPoly : ℕ → Polynomial ℤ`, sharing one `p ^ (e + r)`-scaled `(rlk, babyKeys, giantKeys,
swapKey)` tuple and one bootstrapping ciphertext `bk_s` across `CoeffToSlot`, slotwise digit
extraction, and `SlotToCoeff`. -/
noncomputable def bgvPackedBootstrapWith (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in q₀ Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ksLen : ℕ)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) : Ciphertext (2 ^ m) Q :=
  let T_bk := p ^ (e + r)
  let T_e := p ^ e
  let ct_ms := modSwitch T_e q_in q₀ ct_in
  let a_ms := centerLiftPoly ct_ms.mask
  let b_ms := centerLiftPoly ct_ms.body
  let a_sc := roundScalePoly (p ^ r) q₀ a_ms
  let b_sc := roundScalePoly (p ^ r) q₀ b_ms
  let h_poly : Negacyclic ℤ (2 ^ m) := Negacyclic.ofCoeffs fun _ => (((p ^ r - 1) / 2 : ℕ) : ℤ)
  let ct_z' := bgvPackedHomPhase T_bk bk_s a_sc (b_sc + h_poly)
  let M_c2s := primePowerBlockMat hm
    (negacyclicInvEvalMat (henselLiftRoot p (e + r) ζ₀) (twoPowInvMod m p (e + r)))
  let dSameC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_c2s row row))
  let dCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_c2s row row.rev))
  let ct_c2s := bgvPrimePowerLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSameC2S dCrossC2S
    ct_z'
  let ct_I_slots := bgvDigitExtractWith liftPoly p e b ksLen rlk r ct_c2s
  let M_s2c := primePowerBlockMat hm (negacyclicEvalMat (henselLiftRoot p e ζ₀))
  let dSameS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_s2c row row))
  let dCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m) := fun i j =>
    centerLiftPoly (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M_s2c row row.rev))
  let ct_I := bgvPrimePowerLinear b ksLen n₁ n₂ babyKeys giantKeys swapKey dSameS2C dCrossS2C
    ct_I_slots
  let ct_z := bgvPackedHomPhase T_e bk_s a_ms b_ms
  let q₀_c : ℤ := (q₀ : ZMod T_e).valMinAbs
  materializeCiphertext (ct_z - (q₀_c : ZMod Q) • ct_I)

/-- Packed SIMD BGV bootstrapping instantiated with `BFV.digitLiftPoly`. -/
@[expose] noncomputable def bgvPackedBootstrap
    {m p q_in q₀ Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ksLen : ℕ)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) : Ciphertext (2 ^ m) Q :=
  bgvPackedBootstrapWith (q₀ := q₀) (BFV.digitLiftPoly p) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
    rlk babyKeys giantKeys swapKey bk_s ct_in

/-- Packed SIMD BGV bootstrapping instantiated with `chenHanLiftPoly`. -/
@[expose] noncomputable def bgvPackedBootstrapChenHan
    {m p q_in q₀ Q : ℕ} (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ksLen : ℕ)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen)
    (bk_s : Ciphertext (2 ^ m) Q)
    (ct_in : Ciphertext (2 ^ m) q_in) : Ciphertext (2 ^ m) Q :=
  bgvPackedBootstrapWith (q₀ := q₀) (chenHanLiftPoly p) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
    rlk babyKeys giantKeys swapKey bk_s ct_in

private theorem packedBootstrap_c2s_slot_eq {m p e r : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a_sc b_sc s_in I δ v_z' v_c2s : Negacyclic ℤ (2 ^ m))
    (hI' : b_sc - a_sc * s_in = (p ^ r : ℤ) • I + δ)
    (hm_z' : castPoly (q := p ^ (e + r)) v_z' =
      castPoly (q := p ^ (e + r))
        (b_sc + Negacyclic.ofCoeffs (fun _ => (((p ^ r - 1) / 2 : ℕ) : ℤ)) - a_sc * s_in))
    (hslot_c2s : ∀ row col,
      primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ (e + r)) v_c2s) row col =
        (v_z'.coeffs (SlotBatching.slotIndex m row col) : ZMod (p ^ (e + r))))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let h : ℕ := (p ^ r - 1) / 2
    let w : ℕ := (((p ^ r : ℤ) * I.coeffs (SlotBatching.slotIndex m row col) +
      δ.coeffs (SlotBatching.slotIndex m row col) + (h : ℤ)) % (p ^ (e + r) : ℤ)).toNat
    primePowerBatchEquiv hm hp ζ₀ hζ₀ (castPoly (q := p ^ (e + r)) v_c2s) row col =
      (w : ZMod (p ^ (e + r))) := by
  intro h w
  rw [hslot_c2s row col]
  have hcoef := congrArg (fun x : Negacyclic (ZMod (p ^ (e + r))) (2 ^ m) =>
    x.coeffs (SlotBatching.slotIndex m row col)) hm_z'
  have hlin := congrArg (fun x : Negacyclic ℤ (2 ^ m) =>
    (x.coeffs (SlotBatching.slotIndex m row col) : ZMod (p ^ (e + r)))) hI'
  have hwm : (w : ZMod (p ^ (e + r))) =
      (((p ^ r : ℤ) * I.coeffs (SlotBatching.slotIndex m row col) +
        δ.coeffs (SlotBatching.slotIndex m row col) + (h : ℤ) : ℤ) : ZMod (p ^ (e + r))) := by
    rw [← Int.cast_natCast, show (w : ℤ) = _ % (p ^ (e + r) : ℤ) from Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos (e + r)).ne'))]
    exact (ZMod.intCast_eq_intCast_iff _ _ (p ^ (e + r))).mpr (Int.mod_modEq _ _)
  simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub,
    Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast] at hcoef hlin ⊢
  rw [hcoef, hwm]
  have hcast_h : (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r))) = (h : ZMod (p ^ (e + r))) := rfl
  rw [hcast_h]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  linear_combination hlin

private theorem margin_forces_pos {m p q_in q₀ e r B_s B_in : ℕ} {s_in : Negacyclic ℤ (2 ^ m)}
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀)
    (hmargin : 2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin (2 ^ m), |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ)) : r ≠ 0 ∧ 2 ≤ p := by
  have h0 := Int.ediv_nonneg (by positivity : (0 : ℤ) ≤ 2 * q₀ * B_in +
      q_in * p ^ e * (1 + 2 ^ m * B_s)) (by positivity : (0 : ℤ) ≤ 2 * q_in)
  have hs : (0 : ℤ) ≤ ∑ l : Fin (2 ^ m), |s_in.coeffs l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : (q₀ : ℤ) ≤ 2 * q₀ * ((p ^ r - 1) / 2 : ℕ) :=
    (le_mul_of_one_le_right (Int.natCast_nonneg q₀)
      (show (1 : ℤ) ≤ 1 + ∑ l : Fin (2 ^ m), |s_in.coeffs l| by linarith)).trans
      (by linarith [mul_nonneg (show (0 : ℤ) ≤ 2 * p ^ r by positivity) h0])
  have hge : 3 ≤ p ^ r := by
    have : 1 ≤ (p ^ r - 1) / 2 := by
      by_contra hlt
      simp only [show (p ^ r - 1) / 2 = 0 by omega, Nat.cast_zero, mul_zero] at h1
      omega
    omega
  refine ⟨fun h0 => by simp [h0] at hge, ?_⟩
  by_contra hlt
  have hle := Nat.pow_le_pow_left (show p ≤ 1 by omega) r
  rw [one_pow] at hle
  omega

/-- Generic end-to-end phase invariant and `ℓ_∞` noise bound for `bgvPackedBootstrapWith` (guarded
on `r ≠ 0 →` for `hcop`, `hrlk`, and `he_rlk`; `hmargin` forces `r ≠ 0` and `2 ≤ p`). -/
theorem bgvPackedBootstrapWith_phase_and_noise_le
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in q₀ Q e r n₁ n₂ b ksLen kskBd B_s B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ (2 ^ m)) (hs_in : ∀ idx, |s_in.coeffs idx| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (fun l => (p ^ (e + r) : ℤ) • e_baby j l))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (fun l => (p ^ (e + r) : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey (fun l => (p ^ (e + r) : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : bk_s.phase (castPoly s_out) =
      castPoly (centerLiftPoly (castPoly (q := p ^ (e + r)) s_in) + (p ^ (e + r) : ℤ) • e_bk))
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (v_in : Negacyclic ℤ (2 ^ m))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm_eq : castPoly (q := p ^ e) v_in = msg) (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin (2 ^ m), |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
        rlk babyKeys giantKeys swapKey bk_s ct_in).phase (castPoly s_out) = castPoly v_out ∧
      castPoly (q := p ^ e) v_out = msg ∧
      ∀ idx, |v_out.coeffs idx| ≤
        bgvPackedBootstrapNoiseWith degBd m p e r n₁ n₂ b ksLen kskBd B_bk q₀ := by
  obtain ⟨hr, hp2⟩ := margin_forces_pos hq_in hq₀ hmargin
  have : NeZero Q := ⟨fun h0 => by
    have hc := hcop hr
    rw [h0, Nat.coprime_zero_right] at hc
    omega⟩
  have : NeZero (p ^ (e + r)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  let ct_ms := modSwitch (p ^ e) q_in q₀ ct_in
  let a_ms := centerLiftPoly ct_ms.mask
  let b_ms := centerLiftPoly ct_ms.body
  let a_sc := roundScalePoly (p ^ r) q₀ a_ms
  let b_sc := roundScalePoly (p ^ r) q₀ b_ms
  let h : ℕ := (p ^ r - 1) / 2
  obtain ⟨u, I, δ, -, hu_mod, hu_bd, hI, hI', hδ_bd⟩ := bgvModSwitchQuotient_exists (r := r)
    hq_in hq₀ hp.pos hmod s_in hs_in ct_in v_in msg hph hm_eq hv_in
  have hδ_i (i : Fin (2 ^ m)) : |δ.coeffs i| ≤ (h : ℕ) := by
    have hu_i : |u.coeffs i| ≤ (2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ)) :=
      Int.le_ediv_of_mul_le (by positivity) (by have hbi := hu_bd i; push_cast at hbi ⊢; linarith)
    exact le_of_mul_le_mul_left (by
      have hm := mul_le_mul_of_nonneg_left hu_i (show (0 : ℤ) ≤ 2 * (p ^ r : ℤ) by positivity)
      linarith [hδ_bd i, hm, hmargin]) (by positivity : (0 : ℤ) < 2 * q₀)
  obtain ⟨v_z', hph_z', hm_z', hbd_z'⟩ := bgvPackedHomPhase_phase_and_noise_le (dvd_refl _)
    s_in s_out bk_s e_bk hbk he_bk a_sc (b_sc + Negacyclic.ofCoeffs fun _ => (h : ℤ))
  obtain ⟨v_c2s, hph_c2s, hslot_c2s, hbd_c2s⟩ :=
    bgvPrimePowerLinear_coeffToSlot_phase_and_noise_le hm hp ζ₀ hζ₀ hn (dvd_refl _) hQ_len
      (castPoly s_out) babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey
      e_swap hswap he_swap _ v_z' hph_z' hbd_z'
  obtain ⟨v_Is, hph_Is, hslot_Is, hbd_Is⟩ := bgvPackedDigitExtractWith_phase_and_noise_le
    hm hp ζ₀ hζ₀ hlift hdeg (castPoly s_out) rlk e_rlk r
    (fun row col => (((p ^ r : ℤ) * I.coeffs (SlotBatching.slotIndex m row col) +
      δ.coeffs (SlotBatching.slotIndex m row col) + (h : ℤ)) % (p ^ (e + r) : ℤ)).toNat)
    _ _ v_c2s (fun _ => hp2) hcop (fun _ => hQ_len) hrlk he_rlk (fun _ => dvd_refl _) hph_c2s
    (packedBootstrap_c2s_slot_eq hm hp ζ₀ hζ₀ a_sc b_sc s_in I δ v_z' v_c2s hI' hm_z' hslot_c2s)
    hbd_c2s
  obtain ⟨v_I, hph_I, hm_I, hbd_I⟩ := bgvPrimePowerLinear_slotToCoeff_phase_and_noise_le
    hm hp ζ₀ hζ₀ hn (pow_dvd_pow p (Nat.le_add_right e r)) hQ_len (castPoly s_out)
    babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap
    _ v_Is I hph_Is (fun r0 c0 => (hslot_Is r0 c0).trans (quotient_digit_modEq hp.pos _ _ (hδ_i _)))
    hbd_Is
  obtain ⟨v_z, hph_z, hm_z, hbd_z⟩ := bgvPackedHomPhase_phase_and_noise_le
    (pow_dvd_pow p (Nat.le_add_right e r)) s_in s_out bk_s e_bk hbk he_bk a_ms b_ms
  let q₀_c : ℤ := (q₀ : ZMod (p ^ e)).valMinAbs
  refine ⟨v_z - q₀_c • v_I, ?_, ?_, fun idx => (abs_sub _ _).trans (by
    simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, bgvPackedBootstrapNoiseWith, Nat.cast_add, Nat.cast_mul, abs_mul,
      Int.abs_eq_natAbs] using
      add_le_add (hbd_z idx) (mul_le_mul_of_nonneg_left (hbd_I idx) (Int.natCast_nonneg _)))⟩
  · rw [bgvPackedBootstrapWith, materializeCiphertext_eq, Ciphertext.phase_sub,
      Ciphertext.phase_smul, hph_z, hph_I, map_sub, mapPoly_smul (Int.castRingHom (ZMod Q)),
      Int.coe_castRingHom]
  · rw [map_sub, hm_z, mapPoly_smul (Int.castRingHom (ZMod (p ^ e))), Int.coe_castRingHom, hm_I,
      hI, map_add, show ((q₀_c : ZMod (p ^ e)) • castPoly (q := p ^ e) I) =
        castPoly (q := p ^ e) ((q₀ : ℤ) • I) from Negacyclic.ext (funext fun _ => by
          simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul,
            Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, q₀_c, ZMod.coe_valMinAbs]),
      add_sub_cancel_right, hu_mod]

/-- Generic exact decryption correctness for `bgvPackedBootstrapWith` (guarded on `r ≠ 0 →` for
`hcop`, `hrlk`, and `he_rlk`; `hmargin` forces `r ≠ 0` and `2 ≤ p`). -/
theorem bgvPackedBootstrapWith_decrypt_eq
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in q₀ Q e r n₁ n₂ b ksLen kskBd B_s B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ (2 ^ m)) (hs_in : ∀ idx, |s_in.coeffs idx| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (fun l => (p ^ (e + r) : ℤ) • e_baby j l))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (fun l => (p ^ (e + r) : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey (fun l => (p ^ (e + r) : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : bk_s.phase (castPoly s_out) =
      castPoly (centerLiftPoly (castPoly (q := p ^ (e + r)) s_in) + (p ^ (e + r) : ℤ) • e_bk))
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (v_in : Negacyclic ℤ (2 ^ m))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm_eq : castPoly (q := p ^ e) v_in = msg) (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin (2 ^ m), |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvPackedBootstrapNoiseWith degBd m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
        rlk babyKeys giantKeys swapKey bk_s ct_in) = msg := by
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨v_out, hph_out, hm_out, hbd_out⟩ := bgvPackedBootstrapWith_phase_and_noise_le
    hm hp ζ₀ hζ₀ hq_in hq₀ hn hlift hdeg hmod hcop hQ_len s_in s_out hs_in rlk e_rlk hrlk
    he_rlk babyKeys e_baby hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap
    he_swap bk_s e_bk hbk he_bk ct_in v_in msg hph hm_eq hv_in hmargin
  exact decrypt_of_phase (castPoly s_out) _ v_out msg hph_out hm_out fun idx => by
    linarith [hbd_out idx]

/-- Exact decryption correctness for Beigel–Tarui packed SIMD BGV bootstrapping
`bgvPackedBootstrap`. -/
theorem bgvPackedBootstrap_decrypt_eq
    {m p q_in q₀ Q e r n₁ n₂ b ksLen kskBd B_s B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ (2 ^ m)) (hs_in : ∀ idx, |s_in.coeffs idx| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (fun l => (p ^ (e + r) : ℤ) • e_baby j l))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (fun l => (p ^ (e + r) : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey (fun l => (p ^ (e + r) : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : bk_s.phase (castPoly s_out) =
      castPoly (centerLiftPoly (castPoly (q := p ^ (e + r)) s_in) + (p ^ (e + r) : ℤ) • e_bk))
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (v_in : Negacyclic ℤ (2 ^ m))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm_eq : castPoly (q := p ^ e) v_in = msg) (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin (2 ^ m), |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvPackedBootstrapNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bgvPackedBootstrap (q₀ := q₀) hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
        rlk babyKeys giantKeys swapKey bk_s ct_in) = msg :=
  bgvPackedBootstrapWith_decrypt_eq hm hpo ζ₀ hζ₀ hq_in hq₀ hn
    (fun ℓ _ x => BFV.eval_digitLiftPoly_modEq hp ℓ x)
    (fun ℓ _ => BFV.natDegree_digitLiftPoly_le p ℓ)
    hmod hcop hQ_len s_in s_out hs_in rlk e_rlk hrlk he_rlk babyKeys e_baby hbaby he_baby
    giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap bk_s e_bk hbk he_bk
    ct_in v_in msg hph hm_eq hv_in hmargin hQ

/-- Exact decryption correctness for Chen–Han packed SIMD BGV bootstrapping
`bgvPackedBootstrapChenHan`. -/
theorem bgvPackedBootstrapChenHan_decrypt_eq
    {m p q_in q₀ Q e r n₁ n₂ b ksLen kskBd B_s B_in B_bk : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ (2 ^ m)) (hs_in : ∀ idx, |s_in.coeffs idx| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hrlk : r ≠ 0 → IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : r ≠ 0 → ∀ j idx, |(e_rlk j).coeffs idx| ≤ kskBd)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_baby : Fin n₁ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
        (babyKeys j) (fun l => (p ^ (e + r) : ℤ) • e_baby j l))
    (he_baby : ∀ j l idx, |(e_baby j l).coeffs idx| ≤ kskBd)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen)
    (e_giant : Fin n₂ → Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b (castPoly s_out)
        (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
        (giantKeys i) (fun l => (p ^ (e + r) : ℤ) • e_giant i l))
    (he_giant : ∀ i l idx, |(e_giant i l).coeffs idx| ≤ kskBd)
    (swapKey : KeySwitchKey (2 ^ m) Q ksLen) (e_swap : Fin ksLen → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b (castPoly s_out)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
      swapKey (fun l => (p ^ (e + r) : ℤ) • e_swap l))
    (he_swap : ∀ l idx, |(e_swap l).coeffs idx| ≤ kskBd)
    (bk_s : Ciphertext (2 ^ m) Q) (e_bk : Negacyclic ℤ (2 ^ m))
    (hbk : bk_s.phase (castPoly s_out) =
      castPoly (centerLiftPoly (castPoly (q := p ^ (e + r)) s_in) + (p ^ (e + r) : ℤ) • e_bk))
    (he_bk : ∀ idx, |e_bk.coeffs idx| ≤ B_bk)
    (ct_in : Ciphertext (2 ^ m) q_in) (v_in : Negacyclic ℤ (2 ^ m))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm_eq : castPoly (q := p ^ e) v_in = msg) (hv_in : ∀ idx, |v_in.coeffs idx| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin (2 ^ m), |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvPackedBootstrapChenHanNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bgvPackedBootstrapChenHan (q₀ := q₀) hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
        rlk babyKeys giantKeys swapKey bk_s ct_in) = msg :=
  bgvPackedBootstrapWith_decrypt_eq hm hpo ζ₀ hζ₀ hq_in hq₀ hn
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len s_in s_out hs_in rlk e_rlk hrlk he_rlk babyKeys e_baby hbaby he_baby
    giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap bk_s e_bk hbk he_bk
    ct_in v_in msg hph hm_eq hv_in hmargin hQ

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private theorem witP_c2s_lt :
    bgvPrimePowerLinearNoise 1 25 25 1 1 32 21 1 (bgvHomLinearPhaseNoise 2 25 25 1) ≤ 2 ^ 47 := by
  norm_num [bgvPrimePowerLinearNoise, bgvHomLinearPhaseNoise, SlotBatching.bsgsKsFactor]

private theorem witP_hQ_ok :
    2 * bgvPackedBootstrapNoise 1 5 1 1 1 1 32 21 1 1 81 < 2 ^ 669 - 1 := by
  let B_c2s := bgvPrimePowerLinearNoise 1 25 25 1 1 32 21 1 (bgvHomLinearPhaseNoise 2 25 25 1)
  have hB_d : bgvHornerNoise 2 25 25 32 21 1 B_c2s 13 ≤ 2 ^ 640 := by
    simpa only [show 52 + (13 - 1) * 49 = 640 by decide] using bgvHornerNoise_le_pow
      (d := 2) (T := 25) (T_max := 25) (b := 32) (ksLen := 21) (kskBd := 1) (B := B_c2s)
      (a := 52) (c := 49) (by linarith [witP_c2s_lt, (by norm_num :
        2 * 2 ^ 47 * (25 / 2) + (25 * 21 * 2 * (2 ^ 32 - 1) * 1 + 25 / 2) ≤ 2 ^ 52)])
      (by linarith [witP_c2s_lt, (by norm_num : 2 * 2 ^ 47 + 1 ≤ 2 ^ 49)]) 13
  have hB_I : (B_c2s + bgvHornerNoise 2 25 25 32 21 1 B_c2s 13) / 5 ≤ 2 ^ 640 := by
    have hs : B_c2s + bgvHornerNoise 2 25 25 32 21 1 B_c2s 13 ≤ 2 * 2 ^ 640 := by
      rw [two_mul]
      exact Nat.add_le_add (witP_c2s_lt.trans (pow_le_pow_right₀ (by decide) (by decide))) hB_d
    exact Nat.div_le_of_le_mul (hs.trans (Nat.mul_le_mul_right (2 ^ 640) (by decide : 2 ≤ 5)))
  have hB_s2c := (bgvPrimePowerLinearNoise_mono_input hB_I).trans (show
      bgvPrimePowerLinearNoise 1 5 25 1 1 32 21 1 (2 ^ 640) ≤ 2 ^ 644 by
    dsimp only [bgvPrimePowerLinearNoise]
    rw [show 2 ^ 1 = 2 from rfl, show 5 / 2 = 2 from rfl, show 2 * (1 * 1 * 2 * 2 * 2 ^ 640) =
      2 ^ 643 by rw [← mul_assoc, show 2 * (1 * 1 * 2 * 2) = 2 ^ 3 by decide, ← pow_add]]
    exact (Nat.add_le_add_left ((by norm_num [SlotBatching.bsgsKsFactor] : 25 * (2 *
      SlotBatching.bsgsKsFactor 2 1 1 2 + 1 * 1 * 2 * 2) * (21 * 2 * (2 ^ 32 - 1) * 1) ≤ 2 ^ 45
      ).trans (pow_le_pow_right₀ (by decide) (by decide : 45 ≤ 643))) _).trans_eq
      (by rw [← two_mul, ← pow_succ']))
  dsimp only [bgvPackedBootstrapNoise, bgvPackedBootstrapNoiseWith, bgvDigitExtractNoiseWith]
  rw [show (2 : ℕ) ^ 1 = 2 from rfl, show (1 : ℕ) + 1 = 2 from rfl, show 5 ^ 2 = 25 from rfl,
    show 5 ^ 1 = 5 from rfl, show (2 * 2 - 1) * (5 - 1) + 1 = 13 from rfl,
    show ((81 : ℕ) : ZMod 5).valMinAbs.natAbs = 1 by decide, one_mul,
    show bgvHomLinearPhaseNoise 2 5 25 1 = 150 by norm_num [bgvHomLinearPhaseNoise]]
  refine lt_of_le_of_lt ((Nat.mul_le_mul_left 2 (Nat.add_le_add ((by decide : 150 ≤ 2 ^ 8).trans
    (pow_le_pow_right₀ (by decide) (by decide : 8 ≤ 644))) hB_s2c)).trans_eq
    (by rw [← two_mul, ← pow_succ', ← pow_succ', show 644 + 1 + 1 = 646 by decide]))
    (Nat.lt_sub_of_add_lt ?_)
  exact (fun n hn hle => Nat.lt_of_lt_of_le (lt_of_lt_of_eq (Nat.add_lt_add_left
    (Nat.one_lt_two_pow (n := n) hn) (2 ^ n)) (by rw [← two_mul, ← pow_succ']))
    (pow_le_pow_right₀ (by decide : 1 ≤ 2) hle)) 646 (by decide) (by decide)

private theorem witP_noise_lt :
    bgvPackedBootstrapChenHanNoise 1 5 1 1 1 1 32 21 1 1 81 <
      bgvPackedBootstrapNoise 1 5 1 1 1 1 32 21 1 1 81 := by
  let B_c2s := bgvPrimePowerLinearNoise 1 25 25 1 1 32 21 1 (bgvHomLinearPhaseNoise 2 25 25 1)
  have hdiv : (B_c2s + bgvHornerNoise 2 25 25 32 21 1 B_c2s 6) / 5 <
      (B_c2s + bgvHornerNoise 2 25 25 32 21 1 B_c2s 13) / 5 := by
    have h13 := bgvHornerNoise_mono (d := 2) (T := 25) (T_max := 25) (b := 32) (ksLen := 21)
      (kskBd := 1) (B := B_c2s) (by decide : 7 ≤ 13)
    rw [bgvHornerNoise] at h13
    have hle := Nat.le_mul_of_pos_left (bgvHornerNoise 2 25 25 32 21 1 B_c2s 6)
      (by norm_num [B_c2s, bgvPrimePowerLinearNoise, bgvHomLinearPhaseNoise,
        SlotBatching.bsgsKsFactor] : 0 < 2 * B_c2s)
    omega
  dsimp only [bgvPackedBootstrapChenHanNoise, bgvPackedBootstrapNoise,
    bgvPackedBootstrapNoiseWith, bgvDigitExtractNoiseWith, bgvPrimePowerLinearNoise]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow]
  rw [show (81 : ZMod 5).valMinAbs.natAbs = 1 by decide, one_mul, one_mul]
  exact Nat.add_lt_add_left (Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hdiv (by decide)) (by decide)) _) _

-- W1: Non-degenerate key-switching packed BGV bootstrapping at `m = 1, d = 2, p = 5, ζ₀ = 2,`
-- `e = 1, r = 1, q_in = 1001, q₀ = 81, b = 32, ksLen = 21, Q = 2 ^ 669 - 1, n₁ = n₂ = 1`:
-- distinct nonzero ternary secrets `s_in = 1 - X ≠ s_out = X`, non-constant `msg = 2 + 3 * X`
-- (distinct nonzero slots `3, 1`), nonzero noise `e_in = -1 + X`, verifying both
-- `bgvPackedBootstrap` and `bgvPackedBootstrapChenHan` decryption, exact slot preservation under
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
    let P (Q : ℕ) : Prop :=
      let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
      let rlk : KeySwitchKey 2 Q 21 :=
        kskEncrypt 32 (castPoly s_out) (castPoly s_out ^ 2) (fun _ => msk)
          (fun _ => (25 : ℤ) • s_out)
      let swk : KeySwitchKey 2 Q 21 :=
        kskEncrypt 32 (castPoly s_out)
          (galoisAutomorph (2 * 2 ^ 1 - 1) (odd_two_mul_two_pow_sub_one 1) (castPoly s_out))
          (fun _ => msk) (fun _ => (25 : ℤ) • s_out)
      let bk_s : Ciphertext 2 Q := encrypt 25 (castPoly s_out) msk s_out (castPoly s_in)
      let ct_bt := bgvPackedBootstrap (q₀ := 81) (by decide) hp 2 hζ5 1 1 1 1 32 21
        rlk (fun _ => rlk) (fun _ => rlk) swk bk_s ct_in
      let ct_ch := bgvPackedBootstrapChenHan (q₀ := 81) (by decide) hp 2 hζ5 1 1 1 1 32 21
        rlk (fun _ => rlk) (fun _ => rlk) swk bk_s ct_in
      s_in ≠ s_out ∧
        bgvPackedBootstrapChenHanNoise 1 5 1 1 1 1 32 21 1 1 81 <
          bgvPackedBootstrapNoise 1 5 1 1 1 1 32 21 1 1 81 ∧
        decrypt 5 (castPoly s_out) ct_bt = msg ∧
        (∀ row col,
          primePowerBatchEquiv (m := 1) (p := 5) (k := 1) (by decide) hp 2 hζ5
            (decrypt 5 (castPoly s_out) ct_bt) row col =
          primePowerBatchEquiv (m := 1) (p := 5) (k := 1) (by decide) hp 2 hζ5
            msg row col) ∧
        decrypt 5 (castPoly s_out) ct_ch = msg
    P (2 ^ 669 - 1) := by
  intro hp hζ5 s_in s_out msg e_in msk_in ct_in P
  have hcop : Nat.Coprime 5 (2 ^ 669 - 1) := by
    have h2 : 2 ^ 669 % 5 = 2 := by
      rw [show (669 : ℕ) = 4 * 167 + 1 by decide, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
        show 2 ^ 4 % 5 = 1 by decide, one_pow]
      decide
    exact Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [Nat.gcd_rec, show (2 ^ 669 - 1) % 5 = 1 by have := Nat.one_le_two_pow (n := 669); omega]
      rfl)
  have hQ_len : 2 ^ 669 - 1 ≤ 2 ^ (21 * 32) :=
    (Nat.sub_le (2 ^ 669) 1).trans (pow_le_pow_right₀ (by decide) (by decide : 669 ≤ 21 * 32))
  suffices h : ∀ Q : ℕ, 2 * bgvPackedBootstrapNoise 1 5 1 1 1 1 32 21 1 1 81 < Q →
      Nat.Coprime 5 Q → Q ≤ 2 ^ (21 * 32) → P Q from h (2 ^ 669 - 1) witP_hQ_ok hcop hQ_len
  intro Q hQ_ok hcopQ hQ_lenQ
  dsimp -zeta only [P, bgvPackedBootstrap, bgvPackedBootstrapChenHan]
  intro msk rlk swk bk_s
  have hs_out : ∀ idx : Fin 2, |s_out.coeffs idx| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrun (liftPoly : ℕ → Polynomial ℤ) (degBd : ℕ → ℕ)
      (hlift : ∀ ℓ, 1 < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % 5 [ZMOD (5 : ℤ) ^ ℓ])
      (hdeg : ∀ ℓ, 1 < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
      (hQ' : 2 * bgvPackedBootstrapNoiseWith degBd 1 5 1 1 1 1 32 21 1 1 81 < Q) :
      decrypt 5 (castPoly s_out) (bgvPackedBootstrapWith liftPoly (q₀ := 81) (by decide) hp
        2 hζ5 1 1 1 1 32 21 rlk (fun _ => rlk) (fun _ => rlk) swk bk_s ct_in) = msg :=
    bgvPackedBootstrapWith_decrypt_eq (m := 1) (p := 5) (q_in := 1001) (q₀ := 81) (Q := Q)
      (e := 1) (r := 1) (n₁ := 1) (n₂ := 1) (b := 32) (ksLen := 21) (kskBd := 1) (B_s := 1)
      (B_in := 3) (B_bk := 1) (by decide) hp 2 hζ5 (by decide) (by decide) (by decide) hlift hdeg
      (by decide) (fun _ => hcopQ) hQ_lenQ s_in s_out (fun i => by fin_cases i <;> decide)
      rlk (fun _ => s_out) (fun _ => isKSK_kskEncrypt 32 (castPoly s_out) (castPoly s_out ^ 2) _ _)
      (fun _ _ => hs_out) (fun _ => rlk) (fun _ _ => s_out)
      (fun j hj => absurd (Nat.lt_one_iff.mp j.isLt) hj) (fun _ _ => hs_out) (fun _ => rlk)
      (fun _ _ => s_out) (fun i hi => absurd (by simp) hi) (fun _ _ => hs_out) swk (fun _ => s_out)
      (isKSK_kskEncrypt 32 (castPoly s_out) _ _ _) (fun _ => hs_out) bk_s s_out
      (phase_encrypt 25 (castPoly s_out) msk s_out (castPoly s_in)) hs_out ct_in
      (centerLiftPoly msg + (5 : ℤ) • e_in) msg (phase_encrypt 5 (castPoly s_in) msk_in e_in msg)
      (by rw [map_add, castPoly_centerLiftPoly]; ext idx; fin_cases idx <;> decide)
      (fun idx => by fin_cases idx <;> decide)
      (by rw [show (∑ l : Fin (2 ^ 1), |s_in.coeffs l|) = 2 by decide]; norm_num) hQ'
  have hbt := hrun (BFV.digitLiftPoly 5) (fun ℓ => (2 * ℓ - 1) * (5 - 1))
    (fun ℓ _ x => BFV.eval_digitLiftPoly_modEq (by decide) ℓ x)
    (fun ℓ _ => BFV.natDegree_digitLiftPoly_le 5 ℓ) hQ_ok
  have hch := hrun (chenHanLiftPoly 5) (fun ℓ => (ℓ - 1) * (5 - 1) + 1)
    (fun _ _ x => eval_chenHanLiftPoly_modEq (by decide) x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le 5 ℓ)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 bgvPackedBootstrapChenHanNoise_le_beigelTarui) hQ_ok)
  exact ⟨by decide, witP_noise_lt, hbt, fun row col => congrArg (fun x =>
      primePowerBatchEquiv (m := 1) (p := 5) (k := 1) (by decide) hp 2 hζ5 x row col) hbt, hch⟩

-- W2: Closed boundary witness at `r = 0, Q = 0` (`bgvDigitExtractChenHan` is the identity
-- and `bgvPackedDigitExtractChenHan_phase_and_noise_le` holds without `p.Prime` or
-- `Nat.Coprime p Q`) and `e = 0, r = 0` (`ZMod (5 ^ 0)` subsingleton check on `primePowerDiagPoly`
-- and `bgvPackedHomPhase`).
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let rlk : KeySwitchKey 2 0 0 := ⟨fun _ => 0⟩
    let ct : Ciphertext 2 0 := ⟨0, 0⟩
    bgvDigitExtractChenHan 5 0 0 0 rlk 0 ct = ct ∧
      (∃ v' : Negacyclic ℤ (2 ^ 1),
        (bgvDigitExtractChenHan 5 0 0 0 rlk 0 ct).phase 0 = castPoly v' ∧
        (∀ row col, primePowerBatchEquiv (m := 1) (p := 5) (k := 0) (by decide) hp 2 hζ5
          (castPoly (q := 5 ^ 0) v') row col = (0 : ZMod (5 ^ 0))) ∧
        ∀ idx, |v'.coeffs idx| ≤ bgvDigitExtractChenHanNoise (2 ^ 1) 5 0 1 0 0 0 0 0) ∧
      primePowerDiagPoly (m := 1) (p := 5) (k := 0) (by decide) hp 2 hζ5 1 0 0 (fun _ => 0) = 0 ∧
      bgvPackedHomPhase (d := 2) (Q := 0) (5 ^ 0) ⟨0, 0⟩ 0 0 = ⟨0, 0⟩ := by
  intro hp hζ5 rlk ct
  have hsub : Subsingleton (ZMod (5 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  refine ⟨bgvDigitExtractChenHan_zero 5 0 0 0 rlk ct, ?_,
    Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), ?_⟩
  · simpa only [add_zero, pow_zero, Nat.div_one, show (2 : ℕ) ^ 1 = 2 from rfl,
      Nat.cast_zero] using
      bgvPackedDigitExtractChenHan_phase_and_noise_le (m := 1) (Q := 0) (p := 5) (e := 0)
        (T_max := 1) (b := 0) (ksLen := 0) (kskBd := 0) (by decide) hp 2 hζ5
        0 rlk Fin.elim0 0 (fun _ _ => 0) 0 ct 0
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (by simp only [ct, Ciphertext.phase, zero_mul, sub_zero, map_zero])
        (fun _ _ => Subsingleton.elim _ _) (fun _ => by simp only [Negacyclic.coeffs_zero,
          Pi.zero_apply, abs_zero, Nat.cast_zero, le_refl])
  · simp only [bgvPackedHomPhase, materializeCiphertext_eq, Ciphertext.mulConst,
      map_zero, mul_zero]
    rfl

end Cslib.Crypto.RLWE.BGV
