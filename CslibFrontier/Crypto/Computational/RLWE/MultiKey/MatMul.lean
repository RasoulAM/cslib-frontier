/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinear
public import CslibFrontier.Init

import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Key Packed CKKS Homomorphic Matrix Multiplication

Formalizes non-interactive `n`-party multi-key packed CKKS square matrix multiplication following
the Jiang–Kim–Lauter–Song four-permutation depth-3 schedule ([JiangKimLauterSong2018], §3.1,
Eq. (2), §3.2, and §§3.3.1–3.3.2, Algorithm 2) composed with multi-key CKKS rescaling,
relinearization, 1-round partial decryption, and proper-coalition smudging simulation
([AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [CheonKimKimSong2017]).

This module directly reuses the row-major matrix encoding, selection matrices, diagonal support
sets, plaintext diagonal bundles, and Hadamard-sum identity (`matToVec`, `matSigma`, `matTau`,
`matPhi`, `matPsi`, `sigmaDiags`, `tauDiags`, `phiDiags`, `psiDiags`, `castMat`, `castDiags`,
`MatMulDiags`, `ValidMatMulDiags`, `encodeMatMulDiags`, `diagMatMul_eq_mul`) from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean`, the shift-`0`-skipping multi-key
rotation step (`mkRotStep`) from `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean`,
the multi-key CKKS primitives (`mkRescale`, `mkCKKSMulRescale`, `mkCKKSDecrypt`,
`abs_coeffs_sub_encode_le`) from `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean`, and
the multi-query smudging theorem (`mkMultiCombine_closeTo_of_ne_univ`) from
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`:

1. **Multi-key sparse diagonal linear transform (`mkSparseDiagLinear`,
   `mkSparseDiagLinear_phase_and_error_le`, `mkSparseDiagLinearRescale`,
   `mkSparseDiagLinearRescaleErr`, `mkSparseDiagLinearRescale_phase_and_error_le`)**: guards `S = ∅`
   upfront, iterates only over `S.sort (· ≤ ·)` (no dense `2 ^ m / 2` table), applies `mkRotStep`
   (skipping key switching at `k = 0`), multiplies by materialized plaintext diagonals `diagPt k`,
   tabulates summed masks in a `Vector`, and rescales from `q` to `q'` with materialized output.
   Only nonzero active shifts `k ∈ S` with `k.val ≠ 0` incur key-switching noise or require rotation
   keys; modulus, key, secret, and phase hypotheses are guarded accordingly.
2. **Depth-3 multi-key homomorphic matrix multiplication (`MKMatMulKeys`, `ValidMKMatMulKeys`,
   `MatMulDiagsBound`, `matMulDiagsBound_of_validMatMulDiags`, `matMulDiagsBound_encodeMatMulDiags`,
   `mkMatMul`, `mkMatMulErr`, `mkMatMul_phase_and_error_le`, `mkCKKSDecrypt_matMul_error_le`)**:
   runs `σ`/`τ` at `ℓ + 3 → ℓ + 2`, then per `k : Fin r` applies `φ_k`/`ψ_k` at `ℓ + 2 → ℓ + 1` and
   `mkCKKSMulRescale` at `ℓ + 1 → ℓ`, and sums the `Vector`-tabulated materialized products over
   `k : Fin r`. All secret, relinearization, and no-wrap premises are guarded on `0 < r`, all
   rotation-key premises are guarded on nonzero offsets inside
   `castDiags hr (sigmaDiags r ∪ tauDiags r)`, diagonal coefficient-bound premises on
   `matMulDiagsBound_*` are guarded on `1 < r →`, `hdiags_bd` is guarded on `n ≠ 0 →`, and the
   decryption no-wrap guard uses a tight entrywise bound `M_AB` on `A * B`.
3. **Multi-query proper-coalition smudging simulation
   (`mkMatMul_multiCombine_closeTo_of_ne_univ`)**: composes `mkMatMul_phase_and_error_le`,
   `abs_coeffs_sub_encode_le`, and `mkMultiCombine_closeTo_of_ne_univ` (`η = 1`) for any proper
   corrupt coalition `C ≠ Finset.univ` across `Q` matrix-multiplication queries (exact distance `0`
   at `Q = 0`, with keys, diagonals, and `hC` guarded on `Q ≠ 0 →`).

## Scope

* Deterministic worst-case base-`2 ^ b` gadget `ℓ_∞` canonical-embedding error bounds and
  non-adaptive statistical smudging simulation over `MKCiphertext n (2 ^ m) q` for fully packed
  square matrices (`hr : r * r = 2 ^ m / 2`, so `r = 2 ^ ((m - 1) / 2)` for odd `m`, or
  `r = m = 0`).
* Active shifts `k = 0` skip key switching via `mkRotStep`, so the `r = 1` (`m = 1`) case requires
  no rotation keys and incurs zero rotation key-switching noise.
* Two schedule deviations from `[JiangKimLauterSong2018]`, Algorithm 2 / §3.3.2 (inherited from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean`): (a) the `k = 0` branch still
  multiplies by encoded identity diagonals (`diagPhi 0`, `diagPsi 0`) and rescales
  `ℓ + 2 → ℓ + 1` (skipping only key switching via `mkRotStep`) rather than reusing the step-1
  ciphertexts directly; and (b) each nonzero `ψ_k` (`W_k`) branch multiplies by an encoded all-ones
  diagonal and rescales rather than rotating alone.
* Smudging simulation (`mkMatMul_multiCombine_closeTo_of_ne_univ`) covers the combined `mkCombine`
  output paired with `C`'s smudging coins rather than individual honest partial shares.
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean` (single-key CKKS
  matrix multiplication), `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean`
  (single-level multi-key BSGS linear transforms), and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean` (single multiplication-rescale).
* Non-degenerate `2 × 2` (`m = 3`) and `r = 1` (`m = 1`) rotation-free / `Q = 0` concrete witnesses
  live in `CslibFrontierTests.Crypto.CKKS` (`section MultiKeyMatMulWitnesses`); this module
  retains the fixture-free `n = 0, r = 2, m = 3` boundary witness (with the full `mkMatMulErr`
  bound) and the closed negative full-corruption witness (`q = 97, B_sm = 200`, admitted `CloseTo`
  bound `254 / 401 < 1`, `Game.advantage = 1`).
* Rectangular or zero-padded packing, RNS decompositions, bootstrapping, adaptive corruptions, and
  computational RLWE security are out of scope. No asymptotic runtime claim is proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinear`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescale`,
  `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescaleErr`: `|S|`-term materialized unrescaled
  and rescaled multi-key diagonal linear transforms (skipping key switching at offset `0` and
  guarding `S = ∅`; no asymptotic runtime claim is proved) and the canonical-embedding error bound.
* `Cslib.Crypto.RLWE.MultiKey.MKMatMulKeys`, `Cslib.Crypto.RLWE.MultiKey.ValidMKMatMulKeys`,
  `Cslib.Crypto.RLWE.MultiKey.MatMulDiagsBound`: multi-key evaluation-key bundle, validity
  predicate (rotation keys only on nonzero offsets in `sigmaDiags r ∪ tauDiags r`), and
  coefficient-bound predicate on `CKKS.MatMulDiags`.
* `Cslib.Crypto.RLWE.MultiKey.mkMatMul`, `Cslib.Crypto.RLWE.MultiKey.mkMatMulErr`: depth-3
  `Vector`-tabulated multi-key CKKS matrix multiplication and its closed-form worst-case
  canonical-embedding error bound.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinear_phase_and_error_le`: exact phase identity and
  key-switching `ℓ_∞` noise bound for `mkSparseDiagLinear`.
* `Cslib.Crypto.RLWE.MultiKey.mkSparseDiagLinearRescale_phase_and_error_le`: phase and slotwise
  canonical-embedding error bound for `mkSparseDiagLinearRescale`.
* `Cslib.Crypto.RLWE.MultiKey.matMulDiagsBound_of_validMatMulDiags`,
  `Cslib.Crypto.RLWE.MultiKey.matMulDiagsBound_encodeMatMulDiags`: coefficient bounds for any
  `ValidMatMulDiags` bundle and for `CKKS.encodeMatMulDiags`.
* `Cslib.Crypto.RLWE.MultiKey.mkMatMul_phase_and_error_le`: depth-3 phase and canonical-embedding
  error bound for `mkMatMul`.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSDecrypt_matMul_error_le`: end-to-end 1-round smudged
  multi-key CKKS decryption error bound against `A * B`.
* `Cslib.Crypto.RLWE.MultiKey.mkMatMul_multiCombine_closeTo_of_ne_univ`: multi-query
  proper-coalition smudging simulation for `mkMatMul`.

## References

Background references only (primary algorithm schedule from [JiangKimLauterSong2018]).

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222, ACM, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open scoped NNReal

/-! ### Private Materialization and Summation Helpers -/

private theorem mkMat_id {n d q : ℕ} (ct : MKCiphertext n d q) :
    ({ masks := fun i => materializePoly (ct.masks i)
       body := materializePoly ct.body } : MKCiphertext n d q) = ct := by
  ext i p
  · simp [materializePoly_eq]
  · simp [materializePoly_eq]

private theorem phase_mkFinsetSum {ι : Type*} {n d q : ℕ} (S : Finset ι)
    (s : Fin n → Negacyclic (ZMod q) d) (f : ι → MKCiphertext n d q) :
    MKCiphertext.phase s
      { masks := fun p => materializePoly (∑ k ∈ S, (f k).masks p)
        body := materializePoly (∑ k ∈ S, (f k).body) } =
      ∑ k ∈ S, (f k).phase s := by
  simp only [MKCiphertext.phase, materializePoly_eq, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]

/-! ### 1. Sparse Multi-Key Diagonal Linear Transforms and Rescaling -/

/-- Unrescaled multi-key sparse diagonal homomorphic linear transform: guards `S = ∅` upfront,
materializes `ct` once, iterates only over `S.sort (· ≤ ·)` (skipping key switching at offset `0`),
multiplies by materialized plaintext diagonals `diagPt k`, and returns `Vector`-tabulated
materialized summed masks and body. -/
@[expose] def mkSparseDiagLinear {n m q : ℕ} (b ℓ : ℕ)
    (S : Finset (Fin (2 ^ m / 2)))
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : MKCiphertext n (2 ^ m) q) : MKCiphertext n (2 ^ m) q :=
  if S = ∅ then ⟨fun _ => 0, 0⟩
  else
    let ctMasks : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
      Vector.ofFn fun p => materializePoly (ct.masks p)
    let ctMat : MKCiphertext n (2 ^ m) q :=
      { masks := fun p => ctMasks[p.val], body := materializePoly ct.body }
    let terms : List (MKCiphertext n (2 ^ m) q) := (S.sort (· ≤ ·)).map fun k =>
      let dp := materializePoly (castPoly (q := q) (diagPt k))
      let r := (mkRotStep b ℓ k.val (rotPow k) ctMat).mulConst dp
      let mv : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
        Vector.ofFn fun p => materializePoly (r.masks p)
      { masks := fun p => mv[p.val], body := materializePoly r.body }
    let sumMasks : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
      Vector.ofFn fun p => materializePoly ((terms.map fun t => t.masks p).sum)
    { masks := fun p => sumMasks[p.val]
      body := materializePoly ((terms.map fun t => t.body).sum) }

/-- Rescaled multi-key sparse diagonal homomorphic linear transform: guards `S = ∅` upfront,
applies `mkRescale q q' ∘ mkSparseDiagLinear`, and materializes the output masks in a `Vector`
and body. -/
@[expose] def mkSparseDiagLinearRescale {n m : ℕ} (q q' b ℓ : ℕ)
    (S : Finset (Fin (2 ^ m / 2)))
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : MKCiphertext n (2 ^ m) q) : MKCiphertext n (2 ^ m) q' :=
  if S = ∅ then ⟨fun _ => 0, 0⟩
  else
    let rs := mkRescale q q' (mkSparseDiagLinear b ℓ S rotPow diagPt ct)
    let outMasks : Vector (Negacyclic (ZMod q') (2 ^ m)) n :=
      Vector.ofFn fun p => materializePoly (rs.masks p)
    { masks := fun p => outMasks[p.val], body := materializePoly rs.body }

/-- Closed-form worst-case canonical-embedding error bound for `mkSparseDiagLinearRescale`,
charging key-switching noise only for the `S_nz` nonzero active offsets in `S`. -/
@[expose] noncomputable def mkSparseDiagLinearRescaleErr
    (n d q q' b ℓ B_ksk B_s B_diag S_card S_nz : ℕ) (Δ₁ R_M M_z E_in ε_diag : ℝ) : ℝ :=
  ((q' : ℝ) / (q : ℝ)) *
    (R_M * Δ₁ * E_in + (S_card : ℝ) * ε_diag * (Δ₁ * M_z + E_in) +
      (d : ℝ) * ((S_nz * d * B_diag * mkAutomorphNoiseBound n d b ℓ B_ksk : ℕ) : ℝ)) +
    mkRescaleNoise n d B_s

/-- Exact phase identity and `ℓ_∞` key-switching noise bound for `mkSparseDiagLinear`, charging
key-switching noise only for nonzero active offsets `k ∈ S` with `k.val ≠ 0`. -/
theorem mkSparseDiagLinear_phase_and_error_le {n m q : ℕ} (b ℓ B_ksk B_diag : ℕ)
    (S : Finset (Fin (2 ^ m / 2)))
    (hq_pos : n ≠ 0 → (∃ k ∈ S, k.val ≠ 0) → 0 < q)
    (hq_decomp : n ≠ 0 → (∃ k ∈ S, k.val ≠ 0) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrk : ∀ k ∈ S, k.val ≠ 0 → ∀ p : Fin n,
      ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (s p) (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (s p)) (rotPow k p) e ∧
        ∀ j i, |(e j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : n ≠ 0 → ∀ k ∈ S, k.val ≠ 0 → ∀ l, |(diagPt k).coeffs l| ≤ B_diag)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (hph : S.Nonempty → ct.phase s = castPoly (q := q) v) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (mkSparseDiagLinear b ℓ S rotPow diagPt ct).phase s =
        castPoly (q := q)
          ((∑ k ∈ S, diagPt k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) v) - e_ks) ∧
      ∀ l : Fin (2 ^ m), |e_ks.coeffs l| ≤
        ((S.filter fun k => k.val ≠ 0).card * 2 ^ m * B_diag *
          mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℕ) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, by simp [mkSparseDiagLinear, MKCiphertext.phase], fun _ => by simp⟩
  have hsort_sum (f : Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) :
      ((S.sort (· ≤ ·)).map f).sum = ∑ k ∈ S, f k := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sum_eq_multiset_sum]
  have hlin_eq : mkSparseDiagLinear b ℓ S rotPow diagPt ct =
      { masks := fun p => materializePoly (∑ k ∈ S,
          ((mkRotStep b ℓ k.val (rotPow k) ct).mulConst (castPoly (diagPt k))).masks p)
        body := materializePoly (∑ k ∈ S,
          ((mkRotStep b ℓ k.val (rotPow k) ct).mulConst (castPoly (diagPt k))).body) } := by
    simp only [mkSparseDiagLinear, hSne.ne_empty, ↓reduceIte, Vector.getElem_ofFn, Fin.eta,
      materializePoly_eq, List.map_map, Function.comp_def]
    rw [hsort_sum]
    congr 1
    funext p
    exact hsort_sum _
  rw [hlin_eq]
  have hrot_k (k : Fin (2 ^ m / 2)) (hk : k ∈ S) : ∃ e_k : Negacyclic ℤ (2 ^ m),
      (mkRotStep b ℓ k.val (rotPow k) ct).phase s =
        galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly v) - castPoly e_k ∧
      (n = 0 ∨ k.val = 0 → e_k = 0) ∧
      ∀ l, |e_k.coeffs l| ≤ if k.val = 0 then 0 else mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk := by
    let e_p (p : Fin n) : Fin ℓ → Negacyclic ℤ (2 ^ m) :=
      if hkz : k.val = 0 then 0 else (hrk k hk hkz p).choose
    obtain ⟨e_k, hph_k, hzero_k, hbd_k⟩ := mkRotStep_phase_eq b ℓ 1 B_ksk k.val
      (fun hn hkz => hq_pos hn ⟨k, hk, hkz⟩) (fun hn hkz => hq_decomp hn ⟨k, hk, hkz⟩)
      s (rotPow k) e_p (fun hkz p => by simpa [e_p, hkz] using (hrk k hk hkz p).choose_spec.1)
      (fun hkz p => by simpa [e_p, hkz] using (hrk k hk hkz p).choose_spec.2) ct
    exact ⟨e_k, by simpa only [hph hSne, Nat.cast_one, one_smul] using hph_k, hzero_k, hbd_k⟩
  choose e_k he_ph he_zero he_bd using hrot_k
  let e_fn (k : Fin (2 ^ m / 2)) := if hk : k ∈ S then e_k k hk else 0
  refine ⟨∑ k ∈ S, diagPt k * e_fn k, by
    rw [phase_mkFinsetSum, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => by
      simp only [e_fn, hk, ↓reduceDIte, MKCiphertext.phase_mulConst, he_ph k hk,
        ← mapPoly_galoisAutomorph, ← map_sub, ← map_mul, mul_sub], fun l => ?_⟩
  refine (Negacyclic.abs_sum_coeffs_le S (fun k => diagPt k * e_fn k) l
      (B := fun k => if k.val = 0 then (0 : ℤ)
        else ((2 ^ m * B_diag * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℕ) : ℤ))
      fun k hk => ?_).trans_eq (by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring)
  by_cases h0 : n = 0 ∨ k.val = 0
  · simp only [e_fn, hk, ↓reduceDIte, he_zero k hk h0, mul_zero, Negacyclic.coeffs_zero,
      Pi.zero_apply, abs_zero]
    split_ifs <;> positivity
  push Not at h0
  simpa only [e_fn, hk, ↓reduceDIte, h0.2, ↓reduceIte] using Negacyclic.abs_mul_coeffs_le
    (hdiag_bd h0.1 k hk h0.2) (fun r => by simpa [h0.2] using he_bd k hk r) l

/-- Phase identity and canonical-embedding error bound for `mkSparseDiagLinearRescale`, reusing
`mkSparseDiagLinear_phase_and_error_le` and `mkRescale_phase_and_error_le` and charging
key-switching noise only for nonzero offsets in `S`. All rotation-key, modulus, secret,
diagonal-bound, and input premises are guarded on the active conditions actually exercised. -/
theorem mkSparseDiagLinearRescale_phase_and_error_le {n m q q' : ℕ}
    (b ℓ B_ksk B_s B_diag : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (hq_pos : S.Nonempty → 0 < q)
    (hq_decomp : n ≠ 0 → (∃ k ∈ S, k.val ≠ 0) → q ≤ 2 ^ (ℓ * b))
    {Δ₁ Δ' M_z E_in ε_diag : ℝ} (hΔ₁ : S.Nonempty → 0 ≤ Δ₁)
    (hstep : S.Nonempty → Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (s : Fin n → Negacyclic ℤ (2 ^ m))
    (hs : S.Nonempty → ∀ p : Fin n, ∀ i : Fin (2 ^ m), |(s p).coeffs i| ≤ B_s)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrk : ∀ k ∈ S, k.val ≠ 0 → ∀ p : Fin n,
      ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly (q := q) (s p))
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := q) (s p)))
          (rotPow k p) e ∧
        ∀ j i, |(e j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : n ≠ 0 → ∀ k ∈ S, k.val ≠ 0 → ∀ l, |(diagPt k).coeffs l| ≤ B_diag)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hzero : ∀ j k : Fin (2 ^ m / 2), k ∉ S → M j (j + k) = 0)
    (happrox : ∀ k ∈ S, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j - (Δ₁ : ℂ) * M j (j + k)‖ ≤ ε_diag)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : S.Nonempty → ct.phase (fun p => castPoly (q := q) (s p)) = castPoly (q := q) v)
    (hM_z : S.Nonempty → ∀ j : Fin (2 ^ m / 2), ‖z j‖ ≤ M_z)
    (hE_in : S.Nonempty → ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ₁ : ℂ) * z j‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (mkSparseDiagLinearRescale q q' b ℓ S rotPow diagPt ct).phase
          (fun p => castPoly (q := q') (s p)) = castPoly (q := q') v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (Δ' : ℂ) * M.mulVec z j‖ ≤
          mkSparseDiagLinearRescaleErr n (2 ^ m) q q' b ℓ B_ksk B_s B_diag
            S.card (S.filter fun k => k.val ≠ 0).card Δ₁
            (∑ i : Fin (2 ^ m / 2), ‖M j i‖) M_z E_in ε_diag := by
  let hd := pow_ne_zero m two_ne_zero
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨0, by simp [mkSparseDiagLinearRescale, MKCiphertext.phase], fun j => ?_⟩
    have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt j.pos⟩
    have : ∀ i, M j i = 0 := fun i => by simpa using hzero j (i - j) (Finset.notMem_empty _)
    simp only [map_zero, Pi.zero_apply, Matrix.mulVec, dotProduct, this, zero_mul, norm_zero,
      Finset.sum_const_zero, mul_zero, sub_self, mkSparseDiagLinearRescaleErr, Finset.card_empty,
      Finset.filter_empty, Nat.cast_zero, add_zero, mkRescaleNoise]
    positivity
  have hm : 1 ≤ m := one_le_of_fin_half hSne.choose
  have : NeZero q := ⟨(hq_pos hSne).ne'⟩
  obtain ⟨e_ks, hph_lin, hbd_ks⟩ := mkSparseDiagLinear_phase_and_error_le b ℓ B_ksk B_diag S
    (fun _ _ => hq_pos hSne) hq_decomp (fun p => castPoly (q := q) (s p)) rotPow hrk diagPt
    hdiag_bd ct v hph
  obtain ⟨v', e_rs, hrs_ph, hrs_eq, _, hrs_emb⟩ :=
    mkRescale_phase_and_error_le (q' := q') hd s _ _ hph_lin
  refine ⟨v', by
    simpa only [mkSparseDiagLinearRescale, hSne.ne_empty, ↓reduceIte, Vector.getElem_ofFn,
      Fin.eta, mkMat_id] using hrs_ph, fun j => ?_⟩
  let w := ∑ k ∈ S, diagPt k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) v
  let rQ : ℝ := (q' : ℝ) / (q : ℝ)
  have hsum_s : ∑ p : Fin n, ∑ l : Fin (2 ^ m), |((s p).coeffs l : ℝ)| ≤ n * (2 ^ m : ℕ) * B_s :=
    (Finset.sum_le_sum (g := fun _ => ((2 ^ m : ℕ) : ℝ) * B_s) fun p _ => (Finset.sum_le_sum
      (g := fun _ => (B_s : ℝ)) fun l _ => by exact_mod_cast hs hSne p l).trans_eq
      (by simp)).trans_eq (by simp [mul_assoc])
  have hlin_err := (norm_sub_le (embedInt hd w j - ((Δ₁ ^ 2 : ℝ) : ℂ) * M.mulVec z j)
    (embedInt hd e_ks j)).trans (add_le_add (norm_embedInt_diagSum_sub_le S diagPt
      (fun k => galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) v) M hzero
      (hΔ₁ hSne) happrox z (hM_z hSne) (fun k _ j' => by
        simpa only [embedInt_apply, mapPoly_galoisAutomorph,
          canonicalEmbed_automorph_five_pow hm, Fin.add_def] using hE_in hSne (j' + k)) j)
    (norm_embedInt_le hd e_ks (B := (((S.filter fun k => k.val ≠ 0).card * 2 ^ m * B_diag *
      mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℕ) : ℝ)) (fun l => by exact_mod_cast hbd_ks l) j))
  rw [show embedInt hd v' j - (Δ' : ℂ) * M.mulVec z j =
      (rQ : ℂ) * ((embedInt hd w j - ((Δ₁ ^ 2 : ℝ) : ℂ) * M.mulVec z j) - embedInt hd e_ks j) +
        canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j by
    simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, hrs_eq, map_add, map_sub,
      mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, (by exact_mod_cast hstep hSne : (Δ' : ℂ) = rQ * Δ₁ ^ 2),
      rQ, w, Complex.ofReal_pow]
    ring]
  exact (norm_add_le _ _).trans (add_le_add (by
    simpa [rQ, abs_of_nonneg (by positivity : 0 ≤ rQ)] using
      mul_le_mul_of_nonneg_left hlin_err (by positivity : 0 ≤ rQ))
    ((hrs_emb j).trans (by
      dsimp only [mkRescaleNoise]
      nlinarith)))

/-! ### 2. Depth-3 Multi-Key Packed CKKS Matrix Multiplication -/

/-- Multi-key evaluation keys for depth-3 homomorphic matrix multiplication from level `ℓ + 3` down
to level `ℓ`: per-party rotation keys at levels `ℓ + 3` and `ℓ + 2`, plus the level-`ℓ + 1` CRS
vector `a'` and per-party relinearization keys `rks`. -/
structure MKMatMulKeys (n : ℕ) {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) where
  /-- Per-party rotation keys at level `ℓ + 3` (used on nonzero `sigmaDiags r ∪ tauDiags r`). -/
  rotTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3))
  /-- Per-party rotation keys at level `ℓ + 2` (used on nonzero `sigmaDiags r ∪ tauDiags r`). -/
  rotMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2))
  /-- Common random polynomial vector `a'` for level-`ℓ + 1` multi-key relinearization. -/
  a' : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m)
  /-- Per-party multi-key relinearization keys at level `ℓ + 1`. -/
  rks : Fin n → MKRelinKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1))

/-- Sharp validity predicate for `MKMatMulKeys`: guards secret and relinearization validity on
`0 < r`, and requires rotation-key validity only on nonzero active offsets in
`castDiags hr (sigmaDiags r ∪ tauDiags r)` (vacuous at `r = 0`, `r = 1`, and `n = 0`). -/
structure ValidMKMatMulKeys {n m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Fin n → Negacyclic ℤ (2 ^ m))
    (keys : MKMatMulKeys n P ℓ) (B_r B_b B_d B_f : ℕ) : Prop where
  /-- Every party's secret coefficients are bounded by `P.secretBound` when `0 < r`. -/
  secret_le : 0 < r → ∀ p : Fin n, ∀ i : Fin (2 ^ m), |(s p).coeffs i| ≤ P.secretBound
  /-- Active nonzero rotation keys at level `ℓ + 3` are valid with noise at most `P.kskBound`. -/
  rotTop_valid : ∀ k ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), k.val ≠ 0 → ∀ p : Fin n,
    ∃ e : Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q (ℓ + 3)) (s p))
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 3)) (s p)))
        (keys.rotTop k p) e ∧
      ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Active nonzero rotation keys at level `ℓ + 2` are valid with noise at most `P.kskBound`. -/
  rotMid_valid : ∀ k ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), k.val ≠ 0 → ∀ p : Fin n,
    ∃ e : Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2)) (s p))
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 2)) (s p)))
        (keys.rotMid k p) e ∧
      ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Level-`ℓ + 1` multi-key relinearization keys are valid with given auxiliary bounds. -/
  relin_valid : 0 < r →
    ∃ (a : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
      (r_aux : Fin n → Negacyclic ℤ (2 ^ m))
      (eb ed ef : Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)),
      (∀ p, IsMKRelinKey 1 P.b a keys.a' (castPoly (s p)) (castPoly (r_aux p))
        (keys.rks p) (eb p) (ed p) (ef p)) ∧
      (∀ p i, |(r_aux p).coeffs i| ≤ B_r) ∧
      (∀ p j i, |(eb p j).coeffs i| ≤ B_b) ∧
      (∀ p j i, |(ed p j).coeffs i| ≤ B_d) ∧
      (∀ p j i, |(ef p j).coeffs i| ≤ B_f)

/-- Coefficient-magnitude bounds on the nonzero active diagonals of `CKKS.MatMulDiags`
(vacuous at `r = 0` and `r = 1`; call sites guard this predicate on `n ≠ 0 →`). -/
structure MatMulDiagsBound {m r : ℕ} (hr : r * r = 2 ^ m / 2) (B_diag : ℕ)
    (diags : MatMulDiags m r) : Prop where
  /-- Bound on nonzero active diagonals of `diagSigma`. -/
  sigma_bd : ∀ δ ∈ castDiags hr (sigmaDiags r), δ.val ≠ 0 →
    ∀ l, |(diags.diagSigma δ).coeffs l| ≤ B_diag
  /-- Bound on nonzero active diagonals of `diagTau`. -/
  tau_bd : ∀ δ ∈ castDiags hr (tauDiags r), δ.val ≠ 0 →
    ∀ l, |(diags.diagTau δ).coeffs l| ≤ B_diag
  /-- Bound on nonzero active diagonals of `diagPhi k`. -/
  phi_bd : ∀ k : Fin r, ∀ δ ∈ castDiags hr (phiDiags r k), δ.val ≠ 0 →
    ∀ l, |(diags.diagPhi k δ).coeffs l| ≤ B_diag
  /-- Bound on nonzero active diagonals of `diagPsi k`. -/
  psi_bd : ∀ k : Fin r, ∀ δ ∈ castDiags hr (psiDiags r k), δ.val ≠ 0 →
    ∀ l, |(diags.diagPsi k δ).coeffs l| ≤ B_diag

private theorem abs_coeffs_sel_of_approx {m r B_diag : ℕ} (hm : 1 ≤ m)
    (hr : r * r = 2 ^ m / 2) {Δ ε_diag : ℝ} (hΔ : 0 ≤ Δ) (π : Fin (r * r) → Fin (r * r))
    (p : Negacyclic ℤ (2 ^ m)) (δ : Fin (2 ^ m / 2))
    (happrox : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) p j -
        (Δ : ℂ) * castMat hr (rowSelectMatrix (R := ℂ) π) j (j + δ)‖ ≤ ε_diag)
    (hB : Δ + ε_diag ≤ (B_diag : ℝ)) (l : Fin (2 ^ m)) :
    |p.coeffs l| ≤ (B_diag : ℤ) := by
  have hreal : |(p.coeffs l : ℝ)| ≤ (B_diag : ℝ) := by
    refine (abs_coeffs_int_le_of_approx hm hΔ p
      (fun j => castMat hr (rowSelectMatrix (R := ℂ) π) j (j + δ)) (M := 1)
      (fun j => by
        simp only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, rowSelectMatrix,
          Matrix.one_apply]
        split_ifs <;> norm_num) happrox l).trans (by linarith)
  exact_mod_cast hreal

private theorem one_lt_of_fin_half_nz {m r : ℕ} (hr : r * r = 2 ^ m / 2)
    (δ : Fin (2 ^ m / 2)) (hδ : δ.val ≠ 0) : 1 < r := by
  have h1 : 1 < r * r := by
    have hδpos : 0 < δ.val := Nat.pos_of_ne_zero hδ
    have hδlt : δ.val < 2 ^ m / 2 := δ.isLt
    omega
  nlinarith

/-- Any `ValidMatMulDiags` bundle satisfies `MatMulDiagsBound` for any `B_diag` clearing
`max (P.Δ (ℓ + 3)) (P.Δ (ℓ + 2)) + ε_diag` (guarded on `1 < r →`). -/
theorem matMulDiagsBound_of_validMatMulDiags {m r B_diag : ℕ}
    (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2) {ε_diag : ℝ}
    {diags : MatMulDiags m r} (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hB3 : 1 < r → P.Δ (ℓ + 3) + ε_diag ≤ (B_diag : ℝ))
    (hB2 : 1 < r → P.Δ (ℓ + 2) + ε_diag ≤ (B_diag : ℝ)) :
    MatMulDiagsBound hr B_diag diags where
  sigma_bd δ hδ hδ0 := abs_coeffs_sel_of_approx (one_le_of_fin_half δ) hr (P.Δ_pos _).le
    (sigmaPerm r) _ δ (hdiags.sigma_approx δ hδ) (hB3 (one_lt_of_fin_half_nz hr δ hδ0))
  tau_bd δ hδ hδ0 := abs_coeffs_sel_of_approx (one_le_of_fin_half δ) hr (P.Δ_pos _).le
    (tauPerm r) _ δ (hdiags.tau_approx δ hδ) (hB3 (one_lt_of_fin_half_nz hr δ hδ0))
  phi_bd k δ hδ hδ0 := abs_coeffs_sel_of_approx (one_le_of_fin_half δ) hr (P.Δ_pos _).le
    (phiPerm r k) _ δ (hdiags.phi_approx k δ hδ) (hB2 (one_lt_of_fin_half_nz hr δ hδ0))
  psi_bd k δ hδ hδ0 := abs_coeffs_sel_of_approx (one_le_of_fin_half δ) hr (P.Δ_pos _).le
    (psiPerm r k) _ δ (hdiags.psi_approx k δ hδ) (hB2 (one_lt_of_fin_half_nz hr δ hδ0))

/-- `encodeMatMulDiags` satisfies `MatMulDiagsBound` for any `B_diag` clearing
`max (P.Δ (ℓ + 3)) (P.Δ (ℓ + 2)) + 2 ^ m / 2` (guarded on `1 < r →`). -/
theorem matMulDiagsBound_encodeMatMulDiags {m r B_diag : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (hB3 : 1 < r → P.Δ (ℓ + 3) + ((2 ^ m : ℕ) : ℝ) / 2 ≤ (B_diag : ℝ))
    (hB2 : 1 < r → P.Δ (ℓ + 2) + ((2 ^ m : ℕ) : ℝ) / 2 ≤ (B_diag : ℝ)) :
    MatMulDiagsBound hr B_diag (encodeMatMulDiags hm P ℓ hr) :=
  matMulDiagsBound_of_validMatMulDiags P ℓ hr (validMatMulDiags_encodeMatMulDiags hm P ℓ hr)
    hB3 hB2

/-- Depth-3 multi-key packed CKKS matrix multiplication from level `ℓ + 3` down to level `ℓ`,
reusing `CKKS.MatMulDiags` and `mkSparseDiagLinearRescale` with `Vector`-tabulated materialized
products and output masks. -/
@[expose] def mkMatMul {n m r : ℕ} (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (keys : MKMatMulKeys n P ℓ) (diags : MatMulDiags m r)
    (ct_A ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3))) : MKCiphertext n (2 ^ m) (P.q ℓ) :=
  let ct_A0 := mkSparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
    (P.ksLen (ℓ + 3)) (castDiags hr (sigmaDiags r)) keys.rotTop diags.diagSigma ct_A
  let ct_B0 := mkSparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
    (P.ksLen (ℓ + 3)) (castDiags hr (tauDiags r)) keys.rotTop diags.diagTau ct_B
  let prods : Vector (MKCiphertext n (2 ^ m) (P.q ℓ)) r :=
    Vector.ofFn fun k =>
      let ct_Ak := mkSparseDiagLinearRescale (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
        (P.ksLen (ℓ + 2)) (castDiags hr (phiDiags r k)) keys.rotMid (diags.diagPhi k) ct_A0
      let ct_Bk := mkSparseDiagLinearRescale (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
        (P.ksLen (ℓ + 2)) (castDiags hr (psiDiags r k)) keys.rotMid (diags.diagPsi k) ct_B0
      let rs := mkCKKSMulRescale (P.q (ℓ + 1)) (P.q ℓ) P.b keys.a' keys.rks ct_Ak ct_Bk
      let mv : Vector (Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) n :=
        Vector.ofFn fun p => materializePoly (rs.masks p)
      { masks := fun p => mv[p.val], body := materializePoly rs.body }
  let outMasks : Vector (Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) n :=
    Vector.ofFn fun p => materializePoly (∑ k : Fin r, prods[k.val].masks p)
  { masks := fun p => outMasks[p.val]
    body := materializePoly (∑ k : Fin r, prods[k.val].body) }

/-- Closed-form worst-case canonical-embedding error bound for `mkMatMul` at level `ℓ`, charging
key-switching noise only for nonzero active offsets (`2 * r - 2`, `r - 1`, `if r ≤ 1 then 0 else 2`,
and `if r ≤ 1 then 0 else 1`; for `r ≥ 2`, the `k = 0` summand uses the uniform `k ≠ 0` counts `2`
and `1`). -/
@[expose] noncomputable def mkMatMulErr (n : ℕ) {m : ℕ} (P : LeveledParams m) (ℓ r : ℕ)
    (B_diag B_r B_b B_d B_f : ℕ) (M_A M_B E_A E_B ε_diag : ℝ) : ℝ :=
  let E_A0 := mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
    (P.ksLen (ℓ + 3)) P.kskBound P.secretBound B_diag (2 * r - 1) (2 * r - 2)
    (P.Δ (ℓ + 3)) 1 M_A E_A ε_diag
  let E_B0 := mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
    (P.ksLen (ℓ + 3)) P.kskBound P.secretBound B_diag r (r - 1)
    (P.Δ (ℓ + 3)) 1 M_B E_B ε_diag
  let E_A1 := mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
    (P.ksLen (ℓ + 2)) P.kskBound P.secretBound B_diag (min r 2) (if r ≤ 1 then 0 else 2)
    (P.Δ (ℓ + 2)) 1 M_A E_A0 ε_diag
  let E_B1 := mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
    (P.ksLen (ℓ + 2)) P.kskBound P.secretBound B_diag 1 (if r ≤ 1 then 0 else 1)
    (P.Δ (ℓ + 2)) 1 M_B E_B0 ε_diag
  (r : ℝ) * mkCKKSMulRescaleErr n (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
    P.secretBound B_r B_b B_d B_f (P.Δ (ℓ + 1)) (P.Δ (ℓ + 1)) M_A M_B E_A1 E_B1

private theorem card_filter_nz_of_zero_mem {N : ℕ} (S : Finset (Fin N)) (hpos : 0 < N)
    (h0 : ⟨0, hpos⟩ ∈ S) : (S.filter fun k => k.val ≠ 0).card = S.card - 1 := by
  rw [show S.filter (fun k => k.val ≠ 0) = S.erase ⟨0, hpos⟩ by
    ext k
    simp [Fin.ext_iff, and_comm], Finset.card_erase_of_mem h0]

private theorem mkSparseDiagLinearRescale_sel_phase_and_error_le {n m r : ℕ}
    (P : LeveledParams m) (k : ℕ) (hr : r * r = 2 ^ m / 2) (B_diag : ℕ)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (hs : ∀ p : Fin n, ∀ i : Fin (2 ^ m), |(s p).coeffs i| ≤
      P.secretBound)
    (π : Fin (r * r) → Fin (r * r)) (S : Finset (Fin (r * r))) (c c_nz : ℕ)
    (hc : S.card ≤ c) (hc_nz : (S.filter fun δ => δ.val ≠ 0).card ≤ c_nz)
    (hzero : ∀ idx δ : Fin (r * r), δ ∉ S → rowSelectMatrix (R := ℂ) π idx (idx + δ) = 0)
    (rotPow : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (k + 1)) (P.ksLen (k + 1)))
    (hrk : ∀ δ ∈ castDiags hr S, δ.val ≠ 0 → ∀ p : Fin n,
      ∃ e : Fin (P.ksLen (k + 1)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (k + 1)) (s p))
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (k + 1)) (s p)))
          (rotPow δ p) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : n ≠ 0 → ∀ δ ∈ castDiags hr S, δ.val ≠ 0 → ∀ l, |(diagPt δ).coeffs l| ≤ B_diag)
    {M_z E_in ε_diag : ℝ}
    (happrox : ∀ δ ∈ castDiags hr S, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt δ) j -
        (P.Δ (k + 1) : ℂ) * castMat hr (rowSelectMatrix (R := ℂ) π) j (j + δ)‖ ≤ ε_diag)
    (hε : S.card < c → ∀ _ : Fin (2 ^ m / 2), 0 ≤ ε_diag)
    (ct : MKCiphertext n (2 ^ m) (P.q (k + 1))) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (r * r) → ℂ)
    (hph : ct.phase (fun p => castPoly (q := P.q (k + 1)) (s p)) = castPoly (q := P.q (k + 1)) v)
    (hM_z : ∀ idx : Fin (r * r), ‖z idx‖ ≤ M_z)
    (hE_in : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (P.Δ (k + 1) : ℂ) * z ((finCongr hr).symm j)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (mkSparseDiagLinearRescale (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1))
        (castDiags hr S) rotPow diagPt ct).phase (fun p => castPoly (q := P.q k) (s p)) =
        castPoly (q := P.q k) v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ k : ℂ) * ((rowSelectMatrix (R := ℂ) π).mulVec z) ((finCongr hr).symm j)‖ ≤
          mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1))
            P.kskBound P.secretBound B_diag c c_nz (P.Δ (k + 1)) 1 M_z E_in ε_diag := by
  obtain ⟨v', hph', hE'⟩ := mkSparseDiagLinearRescale_phase_and_error_le P.b (P.ksLen (k + 1))
    P.kskBound P.secretBound B_diag (castDiags hr S) (fun _ => P.q_pos (k + 1))
    (fun _ _ => P.q_le_gadget (k + 1)) (fun _ => (P.Δ_pos (k + 1)).le)
    (fun _ => by simpa [pow_two] using P.scale_step k) s (fun _ => hs) rotPow hrk diagPt hdiag_bd
    (castMat hr (rowSelectMatrix (R := ℂ) π))
    (fun j δ hδ => by
      have hne : (finCongr hr).symm δ ∉ S := fun hm =>
        hδ (Finset.mem_map.mpr ⟨_, hm, (finCongr hr).apply_symm_apply δ⟩)
      have hadd : (finCongr hr).symm (j + δ) = (finCongr hr).symm j + (finCongr hr).symm δ :=
        Fin.ext (by
          change (j.val + δ.val) % (2 ^ m / 2) = (j.val + δ.val) % (r * r)
          rw [hr])
      simpa only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, hadd] using
        hzero _ _ hne)
    happrox ct v (z ∘ (finCongr hr).symm) (fun _ => hph) (fun _ j => hM_z ((finCongr hr).symm j))
    (fun _ => hE_in)
  refine ⟨v', hph', fun j => ?_⟩
  have hEj := hE' j
  rw [show ∑ i : Fin (2 ^ m / 2), ‖castMat hr (rowSelectMatrix (R := ℂ) π) j i‖ = 1 by
      rw [← (finCongr hr).sum_comp]
      simpa only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        using rowSelectMatrix_row_l1_norm π ((finCongr hr).symm j),
    castMat, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
    Function.comp_apply, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    show (castDiags hr S).card = S.card by simp [castDiags]] at hEj
  have hnz' : ((castDiags hr S).filter fun k => k.val ≠ 0).card ≤ c_nz := by
    rw [castDiags, Finset.filter_map, Finset.card_map]
    exact hc_nz
  have hε0 : (S.card : ℝ) * ε_diag * (P.Δ (k + 1) * M_z + E_in) ≤
      (c : ℝ) * ε_diag * (P.Δ (k + 1) * M_z + E_in) := by
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hε hlt j))
        (add_nonneg
          (mul_nonneg (P.Δ_pos _).le ((norm_nonneg _).trans (hM_z ((finCongr hr).symm j))))
          ((norm_nonneg _).trans (hE_in j)))
  refine hEj.trans ?_
  dsimp only [mkSparseDiagLinearRescaleErr]
  gcongr

private theorem mkMatMulStep_phase_and_error_le {n m r B_diag B_r B_b B_d B_f : ℕ}
    (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (keys : MKMatMulKeys n P ℓ)
    (diags : MatMulDiags m r) {ε_diag M_A M_B E_A0 E_B0 : ℝ}
    (hs : ∀ p : Fin n, ∀ i : Fin (2 ^ m), |(s p).coeffs i| ≤ P.secretBound)
    (hrotMid : ∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 → ∀ p : Fin n,
      ∃ e : Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + 2)) (s p))
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 2)) (s p)))
          (keys.rotMid δ p) e ∧
        ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (hrelin : ∃ (a : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
      (r_aux : Fin n → Negacyclic ℤ (2 ^ m))
      (eb ed ef : Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)),
      (∀ p, IsMKRelinKey 1 P.b a keys.a' (castPoly (s p)) (castPoly (r_aux p))
        (keys.rks p) (eb p) (ed p) (ef p)) ∧
      (∀ p i, |(r_aux p).coeffs i| ≤ B_r) ∧
      (∀ p j i, |(eb p j).coeffs i| ≤ B_b) ∧
      (∀ p j i, |(ed p j).coeffs i| ≤ B_d) ∧
      (∀ p j i, |(ef p j).coeffs i| ≤ B_f))
    (k : Fin r)
    (hphi_ap : ∀ δ ∈ castDiags hr (phiDiags r k), ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagPhi k δ) j -
        (P.Δ (ℓ + 2) : ℂ) * castMat hr (matPhi (R := ℂ) r k) j (j + δ)‖ ≤ ε_diag)
    (hpsi_ap : ∀ δ ∈ castDiags hr (psiDiags r k), ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagPsi k δ) j -
        (P.Δ (ℓ + 2) : ℂ) * castMat hr (matPsi (R := ℂ) r k) j (j + δ)‖ ≤ ε_diag)
    (hphi_bd : n ≠ 0 → ∀ δ ∈ castDiags hr (phiDiags r k), δ.val ≠ 0 →
      ∀ l, |(diags.diagPhi k δ).coeffs l| ≤ B_diag)
    (hpsi_bd : n ≠ 0 → ∀ δ ∈ castDiags hr (psiDiags r k), δ.val ≠ 0 →
      ∀ l, |(diags.diagPsi k δ).coeffs l| ≤ B_diag)
    (ct_A0 ct_B0 : MKCiphertext n (2 ^ m) (P.q (ℓ + 2))) (v_A0 v_B0 : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℂ)
    (hph_A0 : ct_A0.phase (fun p => castPoly (q := P.q (ℓ + 2)) (s p)) =
      castPoly (q := P.q (ℓ + 2)) v_A0)
    (hph_B0 : ct_B0.phase (fun p => castPoly (q := P.q (ℓ + 2)) (s p)) =
      castPoly (q := P.q (ℓ + 2)) v_B0)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hE_A0 : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_A0 j -
        (P.Δ (ℓ + 2) : ℂ) * ((matSigma (R := ℂ) r).mulVec (matToVec A))
          ((finCongr hr).symm j)‖ ≤ E_A0)
    (hE_B0 : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_B0 j -
        (P.Δ (ℓ + 2) : ℂ) * ((matTau (R := ℂ) r).mulVec (matToVec B))
          ((finCongr hr).symm j)‖ ≤ E_B0) :
    let E_A1 := mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
      (P.ksLen (ℓ + 2)) P.kskBound P.secretBound B_diag (min r 2) (if r ≤ 1 then 0 else 2)
      (P.Δ (ℓ + 2)) 1 M_A E_A0 ε_diag
    let E_B1 := mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
      (P.ksLen (ℓ + 2)) P.kskBound P.secretBound B_diag 1 (if r ≤ 1 then 0 else 1)
      (P.Δ (ℓ + 2)) 1 M_B E_B0 ε_diag
    let ct_Ak := mkSparseDiagLinearRescale (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
      (P.ksLen (ℓ + 2)) (castDiags hr (phiDiags r k)) keys.rotMid (diags.diagPhi k) ct_A0
    let ct_Bk := mkSparseDiagLinearRescale (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
      (P.ksLen (ℓ + 2)) (castDiags hr (psiDiags r k)) keys.rotMid (diags.diagPsi k) ct_B0
    ∃ v_k : Negacyclic ℤ (2 ^ m),
      (mkCKKSMulRescale (P.q (ℓ + 1)) (P.q ℓ) P.b keys.a' keys.rks ct_Ak ct_Bk).phase
        (fun p => castPoly (q := P.q ℓ) (s p)) = castPoly (q := P.q ℓ) v_k ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_k j -
          (P.Δ ℓ : ℂ) * (((matPhi (R := ℂ) r k).mulVec ((matSigma (R := ℂ) r).mulVec
            (matToVec A))) * ((matPsi (R := ℂ) r k).mulVec ((matTau (R := ℂ) r).mulVec
            (matToVec B)))) ((finCongr hr).symm j)‖ ≤
          mkCKKSMulRescaleErr n (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1))
            P.secretBound B_r B_b B_d B_f (P.Δ (ℓ + 1)) (P.Δ (ℓ + 1)) M_A M_B E_A1 E_B1 := by
  have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  obtain ⟨v_Ak, hph_Ak, hE_Ak⟩ := mkSparseDiagLinearRescale_sel_phase_and_error_le
    (M_z := M_A) P (ℓ + 1) hr B_diag s hs (phiPerm r k) (phiDiags r k)
    (min r 2) (if r ≤ 1 then 0 else 2) (card_phiDiags_le r k)
    (by split_ifs with h1
        · simp [phiDiags, Nat.le_zero.mp (Nat.lt_succ_iff.mp (k.isLt.trans_le h1))]
        · refine (Finset.card_filter_le _ _).trans ?_
          rw [card_phiDiags]
          split_ifs <;> omega)
    (matPhi_diag_eq_zero k) keys.rotMid
    (fun δ h => hrotMid δ (Finset.map_subset_map.mpr
      ((phiDiags_subset_sigmaDiags r k).trans Finset.subset_union_left) h))
    (diags.diagPhi k) hphi_bd hphi_ap
    (fun _ j => (norm_nonneg _).trans
      (hpsi_ap _ (Finset.mem_map.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩) j))
    ct_A0 v_A0 _ hph_A0 (fun _ => by simpa [matSigma, matToVec, Matrix.vec] using hM_A _ _) hE_A0
  obtain ⟨v_Bk, hph_Bk, hE_Bk⟩ := mkSparseDiagLinearRescale_sel_phase_and_error_le
    (M_z := M_B) P (ℓ + 1) hr B_diag s hs (psiPerm r k) (psiDiags r k)
    1 (if r ≤ 1 then 0 else 1) (card_psiDiags r k).le
    (by split_ifs with h1
        · simp [psiDiags, Nat.le_zero.mp (Nat.lt_succ_iff.mp (k.isLt.trans_le h1))]
        · exact (Finset.card_filter_le _ _).trans (card_psiDiags r k).le)
    (matPsi_diag_eq_zero k) keys.rotMid
    (fun δ h => hrotMid δ (Finset.map_subset_map.mpr
      ((psiDiags_subset_tauDiags r k).trans Finset.subset_union_right) h))
    (diags.diagPsi k) hpsi_bd hpsi_ap
    (fun hlt _ => (lt_irrefl _ (card_psiDiags r k ▸ hlt)).elim)
    ct_B0 v_B0 _ hph_B0 (fun _ => by simpa [matTau, matToVec, Matrix.vec] using hM_B _ _) hE_B0
  obtain ⟨a, r_aux, eb, ed, ef, hrk, hr_bd, heb, hed, hef⟩ := hrelin
  exact mkCKKSMulRescale_phase_and_error_le (pow_ne_zero m two_ne_zero)
    (P.q_le_gadget (ℓ + 1)) (P.Δ_pos (ℓ + 1)) (P.Δ_pos (ℓ + 1))
    (by simpa [pow_two] using P.scale_step ℓ) a keys.a' s r_aux keys.rks eb ed ef hrk
    hs hr_bd heb hed hef _ _ v_Ak v_Bk _ _ hph_Ak hph_Bk
    (fun _ => by simpa [matPhi, matSigma, matToVec, Matrix.vec] using hM_A _ _)
    (fun _ => by simpa [matPsi, matTau, matToVec, Matrix.vec] using hM_B _ _) hE_Ak hE_Bk

/-- End-to-end depth-3 phase identity and canonical-embedding error bound for `mkMatMul`: given
level-`ℓ + 3` ciphertexts approximating `matToVec A` and `matToVec B` within `E_A, E_B` under
entry bounds `M_A, M_B` (with input phase premises gated on `0 < r` and diagonal bounds gated on
`n ≠ 0`), `mkMatMul` yields a level-`ℓ` ciphertext approximating `matToVec (A * B)` within
`mkMatMulErr`. -/
theorem mkMatMul_phase_and_error_le {n m r B_diag B_r B_b B_d B_f : ℕ}
    (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (keys : MKMatMulKeys n P ℓ)
    (diags : MatMulDiags m r) {ε_diag M_A M_B E_A E_B : ℝ}
    (hkeys : ValidMKMatMulKeys P ℓ hr s keys B_r B_b B_d B_f)
    (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (ct_A ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3))) (v_A v_B : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℂ)
    (hph_A : 0 < r → ct_A.phase (fun p => castPoly (q := P.q (ℓ + 3)) (s p)) =
      castPoly (q := P.q (ℓ + 3)) v_A)
    (hph_B : 0 < r → ct_B.phase (fun p => castPoly (q := P.q (ℓ + 3)) (s p)) =
      castPoly (q := P.q (ℓ + 3)) v_B)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hE_A : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_A j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec A ((finCongr hr).symm j)‖ ≤ E_A)
    (hE_B : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_B j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec B ((finCongr hr).symm j)‖ ≤ E_B) :
    ∃ v_C : Negacyclic ℤ (2 ^ m),
      (mkMatMul P ℓ hr keys diags ct_A ct_B).phase (fun p => castPoly (q := P.q ℓ) (s p)) =
        castPoly (q := P.q ℓ) v_C ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_C j -
          (P.Δ ℓ : ℂ) * matToVec (A * B) ((finCongr hr).symm j)‖ ≤
          mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B E_A E_B ε_diag := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨0, by simp [mkMatMul, MKCiphertext.phase, materializePoly_eq],
      fun j => ((finCongr hr).symm j).elim0⟩
  have htop (π) (S : Finset (Fin (r * r))) (hsub : S ⊆ sigmaDiags r ∪ tauDiags r) (c c_nz : ℕ)
      (hc : S.card = c) (hnz : (S.filter fun δ => δ.val ≠ 0).card ≤ c_nz)
      (hzero : ∀ idx δ, δ ∉ S → rowSelectMatrix (R := ℂ) π idx (idx + δ) = 0)
      (dp : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
      (hbd : n ≠ 0 → ∀ δ ∈ castDiags hr S, δ.val ≠ 0 → ∀ l, |(dp δ).coeffs l| ≤ (B_diag : ℤ))
      (hap : ∀ δ ∈ castDiags hr S, ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (dp δ) j -
        (P.Δ (ℓ + 3) : ℂ) * castMat hr (rowSelectMatrix (R := ℂ) π) j (j + δ)‖ ≤ ε_diag)
      (ct v) (M : Matrix (Fin r) (Fin r) ℂ) (Mb E : ℝ)
      (hph : ct.phase (fun p => castPoly (s p)) = castPoly v) (hM : ∀ i j, ‖M i j‖ ≤ Mb)
      (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec M ((finCongr hr).symm j)‖ ≤ E) :=
    mkSparseDiagLinearRescale_sel_phase_and_error_le P (ℓ + 2) hr B_diag s
      (hkeys.secret_le hr_pos) π S c c_nz hc.le hnz hzero keys.rotTop
      (fun δ h => hkeys.rotTop_valid δ (Finset.map_subset_map.mpr hsub h))
      dp hbd hap (fun hlt _ => (lt_irrefl c (hc ▸ hlt)).elim) ct v (matToVec M) hph
      (fun _ => hM _ _) hE
  obtain ⟨v_A0, hph_A0, hE_A0⟩ := htop (sigmaPerm r) (sigmaDiags r) Finset.subset_union_left
    (2 * r - 1) (2 * r - 2) (card_sigmaDiags r)
    (by
      rw [card_filter_nz_of_zero_mem (sigmaDiags r) (Nat.mul_pos hr_pos hr_pos)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hr_pos⟩, Finset.mem_univ _, rfl⟩)),
        card_sigmaDiags]
      omega)
    matSigma_diag_eq_zero diags.diagSigma (fun hn => (hdiags_bd hn).sigma_bd) hdiags.sigma_approx
    ct_A v_A A M_A E_A (hph_A hr_pos) hM_A hE_A
  obtain ⟨v_B0, hph_B0, hE_B0⟩ := htop (tauPerm r) (tauDiags r) Finset.subset_union_right
    r (r - 1) (card_tauDiags r)
    (by rw [card_filter_nz_of_zero_mem (tauDiags r) (Nat.mul_pos hr_pos hr_pos)
          (Finset.mem_image.mpr ⟨⟨0, hr_pos⟩, Finset.mem_univ _, Fin.ext (Nat.zero_mul r)⟩),
        card_tauDiags])
    matTau_diag_eq_zero diags.diagTau (fun hn => (hdiags_bd hn).tau_bd) hdiags.tau_approx
    ct_B v_B B M_B E_B (hph_B hr_pos) hM_B hE_B
  choose v_k hv_ph hv_E using fun k : Fin r =>
    mkMatMulStep_phase_and_error_le P ℓ hr s keys diags (hkeys.secret_le hr_pos)
      hkeys.rotMid_valid (hkeys.relin_valid hr_pos) k (hdiags.phi_approx k) (hdiags.psi_approx k)
      (fun hn => (hdiags_bd hn).phi_bd k) (fun hn => (hdiags_bd hn).psi_bd k)
      _ _ v_A0 v_B0 A B hph_A0 hph_B0 hM_A hM_B hE_A0 hE_B0
  refine ⟨∑ k : Fin r, v_k k, ?_, fun j => ?_⟩
  · simp only [mkMatMul, Vector.getElem_ofFn, Fin.eta, MKCiphertext.phase, materializePoly_eq,
      Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, map_sum]
    exact Finset.sum_congr rfl fun k _ => hv_ph k
  · rw [← congrFun (diagMatMul_eq_mul A B) ((finCongr hr).symm j), Finset.sum_apply, map_sum,
      Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hv_E k j).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl))

/-- End-to-end 1-round smudged multi-key CKKS decryption error bound for `mkMatMul`: given a tight
entrywise bound `M_AB` on `A * B` and level-`ℓ` no-wrap guard
`P.Δ ℓ * M_AB + mkMatMulErr ... + n * B_sm < P.q ℓ / 2` (guarded on `0 < r`), combining the `n`
partial decryption shares approximates `(A * B) i j` within
`(mkMatMulErr ... + 2 ^ m * n * B_sm) / P.Δ ℓ`. -/
theorem mkCKKSDecrypt_matMul_error_le {n m r B_diag B_r B_b B_d B_f B_sm : ℕ}
    (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (keys : MKMatMulKeys n P ℓ)
    (diags : MatMulDiags m r) {ε_diag M_A M_B M_AB E_A E_B : ℝ}
    (hkeys : ValidMKMatMulKeys P ℓ hr s keys B_r B_b B_d B_f)
    (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (ct_A ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3))) (v_A v_B : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph_A : 0 < r → ct_A.phase (fun p => castPoly (q := P.q (ℓ + 3)) (s p)) =
      castPoly (q := P.q (ℓ + 3)) v_A)
    (hph_B : 0 < r → ct_B.phase (fun p => castPoly (q := P.q (ℓ + 3)) (s p)) =
      castPoly (q := P.q (ℓ + 3)) v_B)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hM_AB : ∀ i j : Fin r, ‖(A * B) i j‖ ≤ M_AB)
    (hE_A : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_A j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec A ((finCongr hr).symm j)‖ ≤ E_A)
    (hE_B : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_B j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec B ((finCongr hr).symm j)‖ ≤ E_B)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hnowrap : 0 < r → P.Δ ℓ * M_AB +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B E_A E_B ε_diag +
        (n : ℝ) * (B_sm : ℝ) < (P.q ℓ : ℝ) / 2)
    (i j : Fin r) :
    let ct_C := mkMatMul P ℓ hr keys diags ct_A ct_B
    let E_C := mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B E_A E_B ε_diag
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) ct_C
        (fun p => mkPartial 1 ct_C p (castPoly (q := P.q ℓ) (s p)) (e_sm p))
        (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖ ≤
      (E_C + ((2 ^ m : ℕ) : ℝ) * (n : ℝ) * (B_sm : ℝ)) / P.Δ ℓ := by
  have hm : 1 ≤ m := one_le_of_fin_half (finCongr hr (finProdFinEquiv (i, j)))
  obtain ⟨v_C, hph_C, hE_C⟩ := mkMatMul_phase_and_error_le P ℓ hr s keys diags hkeys hdiags
    hdiags_bd ct_A ct_B v_A v_B A B hph_A hph_B hM_A hM_B hE_A hE_B
  have hM_vec : ∀ idx : Fin (2 ^ m / 2),
      ‖matToVec (A * B) ((finCongr hr).symm idx)‖ ≤ M_AB := fun idx => by
    obtain ⟨⟨i', j'⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm idx)
    rw [← heq, matToVec_finProdFinEquiv]
    exact hM_AB i' j'
  simpa only [Equiv.symm_apply_apply, matToVec_finProdFinEquiv] using
    mkCKKSDecrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
      (fun p => castPoly (q := P.q ℓ) (s p)) _ v_C e_sm
      (fun idx => matToVec (A * B) ((finCongr hr).symm idx)) hph_C hsm
      (fun l => by
        linarith [abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v_C _ hM_vec hE_C l,
          hnowrap i.pos])
      (finCongr hr (finProdFinEquiv (i, j))) (hE_C _)

/-! ### 3. Multi-Query Proper-Coalition Smudging Simulation -/

/-- Multi-query proper-coalition smudging simulation for `mkMatMul`: for any proper corrupt
coalition `C ≠ Finset.univ` and `Q` input pairs approximating `matToVec (A q)` and `matToVec (B q)`,
the real combined partial-decryption transcript (`η = 1`) is `CloseTo` the ideal transcript around
`encode hm (P.Δ ℓ) (matToVec (A q * B q))` within
`∑ q : Fin Q, (2 ^ m * B_v q) / (2 * B_sm + 1)`. Active key, diagonal, and `hC` premises are
guarded on `Q ≠ 0 →` (exact distance `0` at `Q = 0`). -/
theorem mkMatMul_multiCombine_closeTo_of_ne_univ {n m r Q B_diag B_r B_b B_d B_f B_sm : ℕ}
    (hm : 1 ≤ m) (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (keys : MKMatMulKeys n P ℓ)
    (diags : MatMulDiags m r) {ε_diag : ℝ}
    (hkeys : Q ≠ 0 → ValidMKMatMulKeys P ℓ hr s keys B_r B_b B_d B_f)
    (hdiags : Q ≠ 0 → ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : Q ≠ 0 → n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (cts_A cts_B : Fin Q → MKCiphertext n (2 ^ m) (P.q (ℓ + 3)))
    (v_A v_B : Fin Q → Negacyclic ℤ (2 ^ m))
    (A B : Fin Q → Matrix (Fin r) (Fin r) ℂ) (M_A M_B E_A E_B : Fin Q → ℝ) (B_v : Fin Q → ℕ)
    (hph_A : ∀ q, (cts_A q).phase (fun p => castPoly (q := P.q (ℓ + 3)) (s p)) =
      castPoly (q := P.q (ℓ + 3)) (v_A q))
    (hph_B : ∀ q, (cts_B q).phase (fun p => castPoly (q := P.q (ℓ + 3)) (s p)) =
      castPoly (q := P.q (ℓ + 3)) (v_B q))
    (hM_A : ∀ q i j, ‖A q i j‖ ≤ M_A q) (hM_B : ∀ q i j, ‖B q i j‖ ≤ M_B q)
    (hE_A : ∀ q j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_A q) j -
      (P.Δ (ℓ + 3) : ℂ) * matToVec (A q) ((finCongr hr).symm j)‖ ≤ E_A q)
    (hE_B : ∀ q j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_B q) j -
      (P.Δ (ℓ + 3) : ℂ) * matToVec (B q) ((finCongr hr).symm j)‖ ≤ E_B q)
    (hBv : ∀ q, ((2 ^ m : ℕ) : ℝ) / 2 +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f (M_A q) (M_B q) (E_A q) (E_B q) ε_diag ≤
      (B_v q : ℝ))
    (C : Finset (Fin n)) (hC : Q ≠ 0 → C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal 1 B_sm (fun q => mkMatMul P ℓ hr keys diags (cts_A q) (cts_B q))
        (fun p => castPoly (q := P.q ℓ) (s p)) C)
      (mkMultiCombineSim 1 B_sm
        (fun q => castPoly (q := P.q ℓ) (encode hm (P.Δ ℓ)
          fun idx => matToVec (A q * B q) ((finCongr hr).symm idx))) C)
      ((∑ q : Fin Q,
        (((2 ^ m * B_v q : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mkMultiCombineReal, mkMultiCombineSim]
    exact CloseTo.piFin_sum (δ := fun _ : Fin 0 => (0 : ℝ≥0)) fun q => q.elim0
  · have hQ0 : Q ≠ 0 := hQ.ne'
    choose v_C hv_ph hv_E using fun q : Fin Q =>
      mkMatMul_phase_and_error_le P ℓ hr s keys diags (hkeys hQ0) (hdiags hQ0) (hdiags_bd hQ0)
        (cts_A q) (cts_B q) (v_A q) (v_B q) (A q) (B q) (fun _ => hph_A q) (fun _ => hph_B q)
        (hM_A q) (hM_B q) (hE_A q) (hE_B q)
    refine mkMultiCombine_closeTo_of_ne_univ (B_sm := B_sm) 1 _ _ _
      (fun q => v_C q - encode hm (P.Δ ℓ)
        fun idx => matToVec (A q * B q) ((finCongr hr).symm idx))
      B_v (fun q => ?_) (fun q p => ?_) C (hC hQ0)
    · rw [hv_ph q, Nat.cast_one, one_smul, ← map_add, add_sub_cancel]
    · exact abs_coeffs_sub_encode_le hm (v_C q) _ (hv_E q) (hBv q) p

/-! ### 4. Boundary and Full-Corruption Negative Witnesses -/

-- W2b: Fixture-free `n = 0, r = 2, m = 3` (`1 < r`) zero-party matrix multiplication over
-- arbitrary `LeveledParams 3`, keys (exercising vacuous `rotTop_valid`/`rotMid_valid`), and
-- inputs, retaining the full `mkMatMulErr` bound (with `B_diag = 0`, exercising `n ≠ 0 →`).
private example (P : LeveledParams 3) (keys0 : MKMatMulKeys 0 P 0)
    (c0A c0B : MKCiphertext 0 (2 ^ 3) (P.q 3)) :
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let diags := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    let v0A : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs fun l => (c0A.body.coeffs l).valMinAbs
    let v0B : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs fun l => (c0B.body.coeffs l).valMinAbs
    let EA : ℝ := ((2 ^ 3 : ℕ) : ℝ) * ∑ l : Fin (2 ^ 3), |(v0A.coeffs l : ℝ)|
    let EB : ℝ := ((2 ^ 3 : ℕ) : ℝ) * ∑ l : Fin (2 ^ 3), |(v0B.coeffs l : ℝ)|
    ∃ v_C, (mkMatMul P 0 hr keys0 diags c0A c0B).phase Fin.elim0 = castPoly v_C ∧
      ∀ j : Fin (2 ^ 3 / 2),
        ‖embedInt (pow_ne_zero 3 two_ne_zero) v_C j -
          (P.Δ 0 : ℂ) * matToVec (0 : Matrix (Fin 2) (Fin 2) ℂ) ((finCongr hr).symm j)‖ ≤
          mkMatMulErr 0 P 0 2 0 0 0 0 0 0 0 EA EB (((2 ^ 3 : ℕ) : ℝ) / 2) := by
  intro hr diags v0A v0B EA EB
  have hv0 (c : MKCiphertext 0 (2 ^ 3) (P.q 3)) :
      c.phase (fun p => castPoly (q := P.q 3) (Fin.elim0 p)) =
        castPoly (Negacyclic.ofCoeffs fun l => (c.body.coeffs l).valMinAbs) := by
    ext l
    simp only [MKCiphertext.phase, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      castPoly, Negacyclic.coeffs_mapPoly, eq_intCast, ZMod.coe_valMinAbs]
  have hE0 (v : Negacyclic ℤ (2 ^ 3)) (j : Fin (2 ^ 3 / 2)) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) v j -
        (P.Δ 3 : ℂ) * matToVec (0 : Matrix (Fin 2) (Fin 2) ℂ) ((finCongr hr).symm j)‖ ≤
        ((2 ^ 3 : ℕ) : ℝ) * ∑ l : Fin (2 ^ 3), |(v.coeffs l : ℝ)| := by
    rw [show matToVec (0 : Matrix (Fin 2) (Fin 2) ℂ) ((finCongr hr).symm j) = 0 by
      simp [matToVec], mul_zero, sub_zero]
    exact norm_embedInt_le _ v
      (fun l => Finset.single_le_sum (f := fun l => |(v.coeffs l : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)) j
  obtain ⟨v_C, hv_C, hE_C⟩ := mkMatMul_phase_and_error_le (n := 0) (B_diag := 0) (B_r := 0)
    (B_b := 0) (B_d := 0) (B_f := 0) (M_A := 0) (M_B := 0) (E_A := EA) (E_B := EB)
    P 0 hr Fin.elim0 keys0 diags
    ⟨fun _ p => p.elim0, fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0,
      fun _ => ⟨fun _ => 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
        fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0⟩⟩
    (validMatMulDiags_encodeMatMulDiags (by decide) P 0 hr)
    (fun h => (h rfl).elim)
    c0A c0B v0A v0B 0 0 (fun _ => hv0 c0A) (fun _ => hv0 c0B)
    (fun _ _ => by simp) (fun _ _ => by simp) (hE0 v0A) (hE0 v0B)
  exact ⟨v_C, by simpa only [show (fun p : Fin 0 => castPoly (q := P.q 0) (Fin.elim0 p)) =
    Fin.elim0 from funext fun p => p.elim0] using hv_C,
    by simpa only [zero_mul] using hE_C⟩

private theorem witW3_mkRescale_id (x : MKCiphertext 2 (2 ^ 1) 97) : mkRescale 97 97 x = x := by
  have hms (y : ZMod 97) : ZMod.modulusSwitch 97 y = y := by
    rw [← ZMod.coe_valMinAbs y, ZMod.modulusSwitch_intCast (by decide)]
    simp
  ext i l <;> simp [mkRescale, hms]

private theorem witW3_sparse_phase_one (s : Fin 2 → Negacyclic ℤ (2 ^ 1))
    (x : MKCiphertext 2 (2 ^ 1) 97) (hx : x.phase (fun p => castPoly (s p)) = 1)
    (S : Finset (Fin (2 ^ 1 / 2))) (hS : S = {⟨0, by decide⟩}) (rp) :
    (mkSparseDiagLinearRescale 97 97 1 7 S rp (fun _ => 1) x).phase
      (fun p => castPoly (s p)) = 1 := by
  subst hS
  simp only [mkSparseDiagLinearRescale, (Finset.singleton_nonempty _).ne_empty, ↓reduceIte,
    Vector.getElem_ofFn, Fin.eta, witW3_mkRescale_id, mkSparseDiagLinear, Finset.sort_singleton,
    List.map_singleton, List.sum_singleton, mkRotStep_zero, materializePoly_eq, map_one,
    MKCiphertext.phase, MKCiphertext.mulConst, one_mul] at hx ⊢
  exact hx

-- W3: Closed negative full-corruption witness (`n = 2, C = Finset.univ, m = 1, r = 1, q = 97,
-- Q = 1, B_sm = 200`): nonzero distinct secrets and nonzero masks satisfy every premise of
-- `mkMatMul_multiCombine_closeTo_of_ne_univ` except `hC` with admitted `CloseTo` bound
-- `254 / 401 < 1` (ideal `encode hm 1 0 = 0`), while `mkMatMul` outputs exact phase `1` and
-- adding back exposed smudging coins achieves exact `Game.advantage = 1`.
private example :
    let P : LeveledParams 1 :=
      { q := fun _ => 97, q_pos := fun _ => by decide, Δ := fun _ => 1,
        Δ_pos := fun _ => by norm_num, scale_step := fun _ => by norm_num,
        b := 1, ksLen := fun _ => 7, q_le_gadget := fun _ => by decide,
        kskBound := 0, secretBound := 1, freshBound := 0 }
    let hr : 1 * 1 = 2 ^ 1 / 2 := rfl
    let s : Fin 2 → Negacyclic ℤ (2 ^ 1) := ![1, -1]
    let masks : Fin 2 → Negacyclic (ZMod 97) (2 ^ 1) :=
      ![Negacyclic.ofCoeffs fun i => (i.val + 3 : ZMod 97),
        Negacyclic.ofCoeffs fun i => (2 * i.val + 5 : ZMod 97)]
    let ct : MKCiphertext 2 (2 ^ 1) 97 :=
      ⟨masks, 1 + ∑ p : Fin 2, masks p * castPoly (q := 97) (s p)⟩
    let keys : MKMatMulKeys 2 P 0 :=
      { rotTop := fun k p => kskEncrypt P.b (castPoly (s p))
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (s p)))
          (fun _ => masks 0) (fun _ => 0)
        rotMid := fun k p => kskEncrypt P.b (castPoly (s p))
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (s p)))
          (fun _ => masks 1) (fun _ => 0)
        a' := fun _ => 2
        rks := fun p =>
          { bVec := fun k => ((kskEncrypt P.b (castPoly (s p)) 0 (fun _ => 1) fun _ => 0).entries
              k).body
            dVec := fun k => ((kskEncrypt P.b (castPoly (s p)) (castPoly (s p)) (fun _ => 1)
              fun _ => 0).entries k).body
            fVec := fun k => ((kskEncrypt P.b (castPoly (s p)) (castPoly (s p)) (fun _ => 2)
              fun _ => 0).entries k).body } }
    let diags : MatMulDiags 1 1 := ⟨fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ _ => 1⟩
    let ct_C := mkMatMul P 0 hr keys diags ct ct
    let ε : ℝ≥0 := ((2 ^ 1 * 127 : ℕ) : ℝ≥0) / (2 * 200 + 1 : ℝ≥0)
    let test : MultiCombineView 2 (2 ^ 1) 97 1 Finset.univ → Bool := fun view =>
      decide ((view 0).1 + castPoly (∑ i : Fin 2, (view 0).2 ⟨i, Finset.mem_univ i⟩) = 0)
    s 0 ≠ s 1 ∧ ε < 1 ∧
      ValidMKMatMulKeys P 0 hr s keys 1 0 0 0 ∧
      ValidMatMulDiags P 0 hr 0 diags ∧
      MatMulDiagsBound hr 0 diags ∧
      ((2 ^ 1 : ℕ) : ℝ) / 2 + mkMatMulErr 2 P 0 1 0 1 0 0 0 0 0 1 1 0 ≤ (127 : ℕ) ∧
      Cslib.Crypto.Game.advantage
        ((mkMultiCombineReal 1 200 (fun _ : Fin 1 => ct_C) (fun p => castPoly (s p))
          Finset.univ).map test)
        ((mkMultiCombineSim 1 200 (fun _ : Fin 1 => castPoly (encode (m := 1) (by decide) (P.Δ 0)
          fun idx => matToVec (0 * 0 : Matrix (Fin 1) (Fin 1) ℂ) ((finCongr hr).symm idx)))
          Finset.univ).map test) = 1 := by
  intro P hr s masks ct keys diags ct_C ε test
  have hs_le : ∀ p i, |(s p).coeffs i| ≤ (1 : ℕ) := fun p i => by
    fin_cases p <;> by_cases hi : i.val = 0 <;>
      simp [s, Negacyclic.coeffs_neg, Negacyclic.coeffs_one, hi]
  have hne : s 0 ≠ s 1 := fun h => by
    simpa [s, Negacyclic.coeffs_neg, Negacyclic.coeffs_one] using
      congrFun (congrArg Negacyclic.coeffs h) 0
  have hrel (p : Fin 2) : IsMKRelinKey 1 P.b (fun _ => 1) keys.a' (castPoly (s p)) (castPoly (s p))
      (keys.rks p) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    dsimp only [keys, IsMKRelinKey]
    refine ⟨?_, ?_, ?_⟩ <;>
      simpa only [kskEncrypt, Nat.cast_one, one_smul] using isKSK_kskEncrypt _ _ _ _ _
  have hrot_vac : ∀ k ∈ castDiags hr (sigmaDiags 1 ∪ tauDiags 1), k.val ≠ 0 → False := by
    intro k hk hkz
    simp only [castDiags, sigmaDiags, tauDiags, Finset.mem_map, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding] at hk
    obtain ⟨x, _, rfl⟩ := hk
    exact hkz (Nat.lt_one_iff.mp x.isLt)
  have hkeys : ValidMKMatMulKeys P 0 hr s keys 1 0 0 0 :=
    ⟨fun _ => hs_le, fun k hk hkz => (hrot_vac k hk hkz).elim,
      fun k hk hkz => (hrot_vac k hk hkz).elim,
      fun _ => ⟨fun _ => 1, s, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, hrel, hs_le,
        fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp⟩⟩
  have hdiags : ValidMatMulDiags P 0 hr 0 diags := by
    have h1 (x : Fin (1 * 1)) : x = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    refine ⟨fun δ _ j => ?_, fun δ _ j => ?_, fun k δ _ j => ?_, fun k δ _ j => ?_⟩ <;>
      (simp only [diags, castMat, Matrix.reindex_apply, Matrix.submatrix_apply, rowSelectMatrix,
          matSigma, matTau, matPhi, matPsi, P, map_one, Pi.one_apply, one_mul, Matrix.one_apply,
          id_eq]
       simp [h1])
  have hdbd : MatMulDiagsBound hr 0 diags :=
    matMulDiagsBound_of_validMatMulDiags P 0 hr hdiags
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hBv : ((2 ^ 1 : ℕ) : ℝ) / 2 + mkMatMulErr 2 P 0 1 0 1 0 0 0 0 0 1 1 0 ≤ (127 : ℕ) := by
    dsimp only [mkMatMulErr, mkSparseDiagLinearRescaleErr, mkCKKSMulRescaleErr,
      mkAutomorphNoiseBound, mkRelinNoiseBound, mkRescaleNoise, P]
    norm_num
  have hct : ct.phase (fun p => castPoly (s p)) = 1 := by simp [ct, MKCiphertext.phase]
  have hA0 := witW3_sparse_phase_one s ct hct (castDiags hr (sigmaDiags 1)) (by decide) keys.rotTop
  have hB0 := witW3_sparse_phase_one s ct hct (castDiags hr (tauDiags 1)) (by decide) keys.rotTop
  let xA := mkSparseDiagLinearRescale 97 97 1 7 (castDiags hr (phiDiags 1 0)) keys.rotMid
    (fun _ => 1) (mkSparseDiagLinearRescale 97 97 1 7 (castDiags hr (sigmaDiags 1))
      keys.rotTop (fun _ => 1) ct)
  let xB := mkSparseDiagLinearRescale 97 97 1 7 (castDiags hr (psiDiags 1 0)) keys.rotMid
    (fun _ => 1) (mkSparseDiagLinearRescale 97 97 1 7 (castDiags hr (tauDiags 1))
      keys.rotTop (fun _ => 1) ct)
  have hph1 : ct_C.phase (fun p => castPoly (s p)) = 1 := by
    simp only [ct_C, mkMatMul, Vector.getElem_ofFn, Fin.eta, mkMat_id,
      mkCKKSMulRescale, P, witW3_mkRescale_id]
    rw [phase_mkFinsetSum]
    simp only [Fin.sum_univ_one]
    obtain ⟨e_ks, hrel_ph, hbd⟩ := mkRelin_phase_and_noise_le (n := 2) (d := 2) (q := 97) (ℓ := 7)
      (η := 1) (b := 1) (B_s := 1) (B_r := 1) (B_b := 0) (B_d := 0) (B_f := 0) (by decide)
      (fun _ => 1) (fun _ => 2) s s keys.rks (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) hrel
      hs_le hs_le (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (tensorMul xA xB)
    rw [hrel_ph, (show e_ks = 0 from Negacyclic.ext (funext fun l => by
      simpa [mkRelinNoiseBound] using hbd l)), smul_zero, map_zero, add_zero, phase_tensorMul,
      witW3_sparse_phase_one s _ hA0 _ (by decide), witW3_sparse_phase_one s _ hB0 _ (by decide),
      mul_one]
  let test₁ : Negacyclic (ZMod 97) (2 ^ 1) × ((i : Finset.univ) → Negacyclic ℤ (2 ^ 1)) → Bool :=
    fun p => decide (p.1 + castPoly (∑ i : Fin 2, p.2 ⟨i, Finset.mem_univ i⟩) = 0)
  have hmc (g : (Fin 2 → Negacyclic ℤ (2 ^ 1)) → _) (b : Bool) (hg : test₁ ∘ g = fun _ => b) :
      ((PMF.piFin fun _ : Fin 1 =>
        (PMF.piFintype fun _ : Fin 2 => ThresholdFHE.polyUniformPMF (2 ^ 1) 200).map g).map test) =
        _root_.PMF.pure b := by
    rw [show test = test₁ ∘ fun v => v 0 from rfl, ← _root_.PMF.map_comp, PMF.piFin_map_eval,
      _root_.PMF.map_comp, hg]
    exact _root_.PMF.map_const _ _
  have hreal := hmc (fun e_sm => (mkCombine ct_C fun i =>
    mkPartial 1 ct_C i (castPoly (s i)) (e_sm i), fun i => e_sm i.val)) false (funext fun _ => by
      simp only [Function.comp_apply, test₁, mkCombine_eq, Nat.cast_one, one_smul, sub_add_cancel]
      exact decide_eq_false fun h => (by decide : (1 : ZMod 97) ≠ 0) (by
        simpa only [Negacyclic.coeffs_one, Negacyclic.coeffs_zero, Fin.val_zero, ↓reduceIte,
          Pi.zero_apply] using congrFun (congrArg Negacyclic.coeffs (hph1.symm.trans h)) 0))
  have hsim := hmc (fun e_sm => (0 - castPoly (((1 : ℕ) : ℤ) • ∑ i : Fin 2, e_sm i),
    fun i => e_sm i.val)) true (funext fun _ => by simp [test₁])
  have henc0 : castPoly (q := 97) (encode (m := 1) (by decide) (P.Δ 0)
      fun idx => matToVec (0 * 0 : Matrix (Fin 1) (Fin 1) ℂ) ((finCongr hr).symm idx)) = 0 := by
    ext l
    simp only [castPoly, Negacyclic.coeffs_mapPoly, coeffs_encode]
    rw [show (fun idx => matToVec (0 * 0 : Matrix (Fin 1) (Fin 1) ℂ) ((finCongr hr).symm idx)) = 0
      from funext fun _ => by simp [matToVec], map_zero]
    simp
  refine ⟨hne, by norm_num [ε], hkeys, hdiags, hdbd, hBv, ?_⟩
  rw [mkMultiCombineReal, mkMultiCombineSim]
  simp only [henc0]
  rw [hreal, hsim]
  simp [Cslib.Crypto.Game.advantage, Cslib.Crypto.Game.succProbability]

end Cslib.Crypto.RLWE.MultiKey
