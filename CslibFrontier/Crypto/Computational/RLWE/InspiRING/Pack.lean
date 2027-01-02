/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Vec
import CslibFrontier.Foundations.Data.Fin.FoldSum

/-!
# InspiRING Negacyclic Reversal, 2-KSK Galois Trace Chain, and Ring Packing

Core algebraic primitives, `kb`-free mask-only CRS preprocessing with fused `(d - 1)`-KSK
evaluation, the retained client-specific unfused per-slot variant (`preprocessPack`),
single-addition online packing (`pack`), and deterministic `ℓ_∞` noise bounds for the
two-key-switching-key InspiRING LWE-to-RLWE ring-packing construction over
`R_q = ℤ_q[X] / (X^d + 1)` (`d = 2^m`, `1 ≤ m`, odd modulus `q`), stacked on
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

1. **Negacyclic reversal & LWE inner-product embedding** (`negacyclicRev`, `negacyclicRevInv`,
   `negacyclicRevEquiv`, `rotMatrix_zero_eq_negacyclicRevInv`, `coeffs_zero_negacyclicRev_mul`):
   maps a coefficient vector `a : Fin d → R` to `coeffs 0 = a 0`, `coeffs j = -a (d - j)` for
   `1 ≤ j < d`, matching row `0` of `rotMatrix` and realizing
   `(negacyclicRev a * s).coeffs 0 = a ⬝ᵥ s.coeffs`.
2. **2-KSK key bundle & Horner Galois trace chains** (`KeyBundle`, `IsKeyBundle`,
   `fiveChainHorner`, `fiveChainHornerNoise`, `fiveChainHorner_phase`,
   `abs_fiveChainHornerNoise_le`, `fiveChainSteps`, `fiveChainNoise`, `fiveChainSteps_phase`,
   `abs_fiveChainNoise_le`, `traceChain2KSK`, `traceChain2KSKNoise`, `traceChain2KSK_phase`,
   `abs_traceChain2KSKNoise_le`): uses only two automorphism key-switching keys `(ksk5, kskNeg)`
   for `τ_5` and `τ_{2d - 1}` generating `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`), evaluating the
   full Galois trace `(2^m : ZMod q) • p_0` with sharp linear-in-`d` key-switching noise
   `(2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk`.
3. **Shared LWE query format, client-specific unfused per-slot packing, and single-addition online
   packing** (`LWEQueries`, `encryptLWEQueries`, `preprocessPack`, `pack`, `phase_pack`,
   `packNoise`, `packNoiseBound`, `pack_phase`, `pack_phase_encryptLWEQueries`, `abs_packNoise_le`):
   `preprocessPack` is a `kb`-dependent, client-specific, unfused per-slot (`d^2 / 2` key-switches,
   `Θ(d^3 ℓ 2^b B_ksk)` noise) 2-KSK trace-packing variant running `traceChain2KSK` independently
   per slot `i : Fin (2^m)` (retained for downstream callers); for `1 ≤ m`, odd `q`, and
   `q ≤ 2 ^ (ℓ * b)`, `pack (preprocessPack b a kb) b_vec` recovers
   `ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) + castPoly (packNoise b a kb e5 eNeg)` with
   `‖packNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` using one online polynomial
   addition once `preprocessPack b a kb` has been computed for a given client `kb`.
4. **`kb`-free mask-only CRS preprocessing and fused `(d - 1)`-KSK evaluation** (`preprocessMasks`,
   `evalPreprocessedMasks`, `fusedPackNoise`, `fusedPackNoiseBound`, `fusedPack_phase`,
   `fusedPack_phase_encryptLWEQueries`, `abs_fusedPackNoise_le`): separates client-independent,
   `kb`-free mask aggregation `preprocessMasks a` from a fused `(2^m - 1)`-KSK two-chain evaluation
   `evalPreprocessedMasks b kb`, recovering the same packed phase with `2^m`-fold tighter
   `ℓ_∞` noise bound `(2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` (`Θ(d^2 ℓ 2^b B_ksk)`).

## Scope

This module proves deterministic algebraic phase recovery and worst-case `ℓ_∞` noise bounds for the
InspiRING 2-KSK trace chains, `kb`-free mask-only CRS aggregation (`preprocessMasks`) with fused
`(d - 1)`-KSK evaluation (`evalPreprocessedMasks`), the retained client-specific unfused per-slot
variant (`preprocessPack`), and single-addition online packing (`pack`) given caller-supplied
`IsKeyBundle` parameters (`1 ≤ m`, odd `q`, `q ≤ 2 ^ (ℓ * b)`). Two modeling distinctions are
tracked explicitly:

* `preprocessPack` is **not** client-independent or `kb`-free CRS preprocessing: it consumes the
  client's secret-dependent key bundle `kb : KeyBundle (2 ^ m) q ℓ` and runs `traceChain2KSK`
  independently on each of the `2^m` slots (`d^2 / 2` key-switches total and
  `packNoiseBound = 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk = Θ(d^3 ℓ 2^b B_ksk)`). Callers
  that receive a client key bundle `kb` online execute `preprocessPack` per client; client-free
  mask aggregation and `(d - 1)`-KSK evaluation (`Θ(d^2 ℓ 2^b B_ksk)` noise) are provided
  separately by `preprocessMasks` and `evalPreprocessedMasks`.
* Reusing a single `(s, a)` across two `encryptLWEQueries` batches is only an algebraic
  phase-recovery check and is **not** a multi-query privacy guarantee: two batches with identical
  `(s, a)` reveal `(e₁ - e₂) + (msg₁ - msg₂)` directly from `b₁ - b₂`.

Fixed-query pseudorandomness lives in `CslibFrontier.Crypto.Computational.RLWE.InspiRING`. This
module does not construct a full PIR protocol, sampled-noise decryption failure bounds, or uniform
polynomial runtime certificates; full PIR/FHE scheme objectives are tracked in
[roadmap/cryptography.md](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.negacyclicRev`, `Cslib.Crypto.RLWE.InspiRING.negacyclicRevInv`,
  `Cslib.Crypto.RLWE.InspiRING.negacyclicRevEquiv`,
  `Cslib.Crypto.RLWE.InspiRING.negacyclicRevFinEquiv`: negacyclic reversal, its inverse bijection,
  and its index involution on `Fin d`.
* `Cslib.Crypto.RLWE.InspiRING.KeyBundle`, `Cslib.Crypto.RLWE.InspiRING.IsKeyBundle`: two-key
  InspiRING automorphism key bundle `(ksk5, kskNeg)` and its integer-error invariant.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainHorner`,
  `Cslib.Crypto.RLWE.InspiRING.fiveChainHornerImpl`,
  `Cslib.Crypto.RLWE.InspiRING.fiveChainHornerNoise`,
  `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps`,
  `Cslib.Crypto.RLWE.InspiRING.fiveChainStepsImpl`, `Cslib.Crypto.RLWE.InspiRING.fiveChainNoise`,
  `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK`, `Cslib.Crypto.RLWE.InspiRING.traceChain2KSKImpl`,
  `Cslib.Crypto.RLWE.InspiRING.traceChain2KSKNoise`:
  Horner `⟨5⟩`-accumulation chains (general sequence and constant-input), full two-KSK Galois
  trace chain, their `Vector`-materialized `@[csimp]` compiler implementations, and exact integer
  noise.
* `Cslib.Crypto.RLWE.InspiRING.LWEQueries`, `Cslib.Crypto.RLWE.InspiRING.encryptLWEQueries`:
  structured batch of `Q` scalar LWE ciphertexts and modular-error encryption.
* `Cslib.Crypto.RLWE.InspiRING.preprocessPack`,
  `Cslib.Crypto.RLWE.InspiRING.preprocessPackImpl`, `Cslib.Crypto.RLWE.InspiRING.pack`,
  `Cslib.Crypto.RLWE.InspiRING.packImpl`: `kb`-dependent, client-specific, unfused per-slot
  (`d^2 / 2`-KSK) preprocessing variant, single-addition online packing, and their
  `Vector`-materialized `@[csimp]` compiler implementations.
* `Cslib.Crypto.RLWE.InspiRING.packNoise`, `Cslib.Crypto.RLWE.InspiRING.packNoiseBound`: exact
  integer packing noise polynomial and closed-form `Θ(d^3)` `ℓ_∞` bound for unfused
  `preprocessPack`.
* `Cslib.Crypto.RLWE.InspiRING.preprocessMasks`,
  `Cslib.Crypto.RLWE.InspiRING.preprocessMasksImpl`,
  `Cslib.Crypto.RLWE.InspiRING.evalPreprocessedMasks`,
  `Cslib.Crypto.RLWE.InspiRING.evalPreprocessedMasksImpl`,
  `Cslib.Crypto.RLWE.InspiRING.fusedPackNoise`,
  `Cslib.Crypto.RLWE.InspiRING.fusedPackNoiseBound`: `kb`-free mask-only CRS aggregation, fused
  `(d - 1)`-KSK two-chain evaluation, their `Vector`-materialized `@[csimp]` compiler
  implementations, exact integer noise polynomial, and `Θ(d^2)` `ℓ_∞` bound.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.rotMatrix_zero_eq_negacyclicRevInv`,
  `Cslib.Crypto.RLWE.InspiRING.rotMatrix_negacyclicRev_eq_transpose`,
  `Cslib.Crypto.RLWE.InspiRING.coeffs_negacyclicRev_revFin`,
  `Cslib.Crypto.RLWE.InspiRING.coeffs_zero_negacyclicRev_mul`: `rotMatrix` transpose/row-`0`
  identities and LWE inner-product embedding.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps_eq_fiveChainStepsImpl`,
  `Cslib.Crypto.RLWE.InspiRING.fiveChainHorner_eq_fiveChainHornerImpl`,
  `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK_eq_traceChain2KSKImpl`,
  `Cslib.Crypto.RLWE.InspiRING.preprocessPack_eq_preprocessPackImpl`,
  `Cslib.Crypto.RLWE.InspiRING.pack_eq_packImpl`,
  `Cslib.Crypto.RLWE.InspiRING.preprocessMasks_eq_preprocessMasksImpl`,
  `Cslib.Crypto.RLWE.InspiRING.evalPreprocessedMasks_eq_evalPreprocessedMasksImpl`:
  unconditional `@[csimp]` compiler-replacement theorems for `fiveChainSteps`, `fiveChainHorner`,
  `traceChain2KSK`, `preprocessPack`, `pack`, `preprocessMasks`, and `evalPreprocessedMasks`.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainHorner_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_fiveChainHornerNoise_le`,
  `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_fiveChainNoise_le`: exact phase and linear-in-`steps` `ℓ_∞`
  noise bounds for the general and constant-input Horner `⟨5⟩`-chains.
* `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_traceChain2KSKNoise_le`: exact full Galois trace phase and
  sharp linear-in-`d` `ℓ_∞` noise bound for `1 ≤ m`.
* `Cslib.Crypto.RLWE.InspiRING.phase_pack`: additive online phase update of `pack`.
* `Cslib.Crypto.RLWE.InspiRING.pack_phase`,
  `Cslib.Crypto.RLWE.InspiRING.pack_phase_encryptLWEQueries`,
  `Cslib.Crypto.RLWE.InspiRING.abs_packNoise_le`: exact packed-phase identities and `Θ(d^3)`
  `ℓ_∞` noise bound for unfused per-slot `preprocessPack`.
* `Cslib.Crypto.RLWE.InspiRING.evalPreprocessedMasks_phase`,
  `Cslib.Crypto.RLWE.InspiRING.fusedPack_phase`,
  `Cslib.Crypto.RLWE.InspiRING.fusedPack_phase_encryptLWEQueries`,
  `Cslib.Crypto.RLWE.InspiRING.abs_fusedPackNoise_le`: exact two-chain and packed-phase identities
  and `Θ(d^2)` `ℓ_∞` noise bound for `kb`-free `preprocessMasks` with fused `(d - 1)`-KSK
  evaluation `evalPreprocessedMasks`.

## References

Background references for InspiRING 2-KSK ring packing and RLWE trace conversion (primary PDFs were
not locally inspected for internal theorem/section locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

/-! ## Negacyclic Reversal and 2-KSK Galois Trace Chain -/

section

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Negacyclic Reversal and LWE Inner-Product Embedding -/

/-- Inverse reversal on coefficient vectors `Fin d → R`: sends `p` to `0 ↦ p 0` and
`j ↦ -p (d - j)` for `1 ≤ j < d`. Matches row `0` of `rotMatrix p`. -/
@[expose] def negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (p : Fin d → R) : Fin d → R :=
  fun j => if h : j.val = 0 then p j else -p ⟨d - j.val, by omega⟩

/-- Negacyclic reversal of a coefficient vector `a : Fin d → R` into `Negacyclic R d`:
`coeffs 0 = a 0` and `coeffs j = -a (d - j)` for `1 ≤ j < d`. -/
@[expose] def negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) : Negacyclic R d :=
  Negacyclic.ofCoeffs (negacyclicRevInv a)

@[simp] theorem coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (j : Fin d) :
    (negacyclicRev a).coeffs j =
      if h : j.val = 0 then a j else -a ⟨d - j.val, by omega⟩ := rfl

/-- `negacyclicRevInv` is an involution on coefficient vectors `Fin d → R`. -/
theorem negacyclicRevInv_involutive {R : Type*} [Ring R] {d : ℕ} :
    Function.Involutive (negacyclicRevInv (R := R) (d := d)) := by
  intro a
  funext j
  simp only [negacyclicRevInv]
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hsub : d - j.val ≠ 0 := by omega
    simp only [dite_eq_right h0, dite_eq_right hsub, neg_neg]
    exact congrArg a (Fin.ext (by dsimp; omega))

@[simp] theorem negacyclicRevInv_coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ}
    (a : Fin d → R) :
    negacyclicRevInv (negacyclicRev a).coeffs = a :=
  negacyclicRevInv_involutive a

@[simp] theorem negacyclicRev_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ}
    (p : Negacyclic R d) :
    negacyclicRev (negacyclicRevInv p.coeffs) = p :=
  Negacyclic.ext_iff.mpr (negacyclicRevInv_involutive p.coeffs)

/-- Bijection `(Fin d → R) ≃ Negacyclic R d` given by negacyclic reversal. -/
@[expose] def negacyclicRevEquiv (R : Type*) [Ring R] (d : ℕ) :
    (Fin d → R) ≃ Negacyclic R d where
  toFun := negacyclicRev
  invFun p := negacyclicRevInv p.coeffs
  left_inv := negacyclicRevInv_coeffs_negacyclicRev
  right_inv := negacyclicRev_negacyclicRevInv

@[simp] theorem negacyclicRev_zero {R : Type*} [Ring R] {d : ℕ} :
    negacyclicRev (0 : Fin d → R) = 0 := by
  ext j
  simp [negacyclicRev, negacyclicRevInv]

theorem negacyclicRev_add {R : Type*} [Ring R] {d : ℕ} (a b : Fin d → R) :
    negacyclicRev (a + b) = negacyclicRev a + negacyclicRev b := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_add, Pi.add_apply]
  split_ifs <;> abel

theorem negacyclicRev_neg {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    negacyclicRev (-a) = -negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_neg, Pi.neg_apply]
  split_ifs <;> abel

theorem negacyclicRev_smul {R : Type*} [Ring R] {d : ℕ} (c : R) (a : Fin d → R) :
    negacyclicRev (c • a) = c • negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_neg]

/-- Row `0` of `rotMatrix p` equals `negacyclicRevInv p`. -/
theorem rotMatrix_zero_eq_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (p : Fin d → R) (j : Fin d) :
    rotMatrix p ⟨0, Nat.pos_of_ne_zero hd⟩ j = negacyclicRevInv p j := by
  simp only [rotMatrix, Matrix.of_apply, negacyclicRevInv]
  by_cases h0 : j.val = 0
  · rw [dite_eq_left (by omega : j.val ≤ 0), dite_eq_left h0]
    exact congrArg p (Fin.ext (by simp [h0]))
  · rw [dite_eq_right (by omega : ¬ j.val ≤ 0), dite_eq_right h0]
    exact congrArg (fun x => -p x) (Fin.ext (by simp))

/-- Canonical index involution `i ↦ (if i = 0 then 0 else d - i)` on `Fin d` (coinciding with
`Equiv.neg (Fin d)` when `[NeZero d]` without requiring `NeZero d`). -/
def negacyclicRevFinEquiv (d : ℕ) : Fin d ≃ Fin d :=
  let f : Fin d → Fin d := fun i => if h : i.val = 0 then i else ⟨d - i.val, by omega⟩
  have hinv : Function.Involutive f := fun i => by
    by_cases h0 : i.val = 0
    · simp [f, h0]
    · have hne : d - i.val ≠ 0 := by omega
      simp only [f, dite_eq_right h0, dite_eq_right hne]
      refine Fin.ext ?_
      dsimp
      omega
  ⟨f, f, hinv, hinv⟩

/-- At index `0`, `negacyclicRevFinEquiv` fixes `0`. -/
@[simp] theorem negacyclicRevFinEquiv_val_zero {d : ℕ} {i : Fin d} (h0 : i.val = 0) :
    negacyclicRevFinEquiv d i = i := by
  simp [negacyclicRevFinEquiv, h0]

/-- At nonzero index `i`, `(negacyclicRevFinEquiv d i).val = d - i.val`. -/
theorem negacyclicRevFinEquiv_val_ne_zero {d : ℕ} {i : Fin d} (h0 : i.val ≠ 0) :
    (negacyclicRevFinEquiv d i).val = d - i.val := by
  simp [negacyclicRevFinEquiv, h0]

/-- `negacyclicRevFinEquiv d` is an involution. -/
theorem negacyclicRevFinEquiv_involutive (d : ℕ) :
    Function.Involutive (negacyclicRevFinEquiv d) := by
  exact (negacyclicRevFinEquiv d).left_inv

/-- `negacyclicRevFinEquiv d` is its own inverse. -/
@[simp] theorem negacyclicRevFinEquiv_symm (d : ℕ) :
    (negacyclicRevFinEquiv d).symm = negacyclicRevFinEquiv d := by
  rfl

/-- Evaluating `(negacyclicRev a).coeffs` at `negacyclicRevFinEquiv d i` yields `a i` for `i = 0`
and `-a i` for `i ≠ 0`. -/
theorem coeffs_negacyclicRev_revFin {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (i : Fin d) :
    (negacyclicRev a).coeffs (negacyclicRevFinEquiv d i) =
      if i.val = 0 then a i else -a i := by
  by_cases h0 : i.val = 0
  · rw [negacyclicRevFinEquiv_val_zero h0, coeffs_negacyclicRev, dite_eq_left h0, ite_eq_left h0]
  · have hne : (negacyclicRevFinEquiv d i).val ≠ 0 := by
      rw [negacyclicRevFinEquiv_val_ne_zero h0]
      omega
    have hidx : (⟨d - (negacyclicRevFinEquiv d i).val, by omega⟩ : Fin d) = i := by
      ext
      simp only [negacyclicRevFinEquiv_val_ne_zero h0]
      omega
    rw [coeffs_negacyclicRev, dite_eq_right hne, hidx, ite_eq_right h0]

/-- `rotMatrix (negacyclicRev a).coeffs` is the matrix transpose `(rotMatrix a)ᵀ` for any
coefficient ring `R`. -/
theorem rotMatrix_negacyclicRev_eq_transpose {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    rotMatrix (negacyclicRev a).coeffs = (rotMatrix a)ᵀ := by
  ext k j
  simp only [Matrix.transpose_apply, rotMatrix, Matrix.of_apply, coeffs_negacyclicRev]
  by_cases hjk : j.val ≤ k.val
  · rw [dite_eq_left hjk]
    by_cases hkj : k.val ≤ j.val
    · have h0 : k.val - j.val = 0 := by omega
      rw [dite_eq_left h0, dite_eq_left hkj]
      refine congrArg a (Fin.ext ?_)
      dsimp
      omega
    · have hne0 : k.val - j.val ≠ 0 := by omega
      rw [dite_eq_right hne0, dite_eq_right hkj]
      refine congrArg (fun x => -a x) (Fin.ext ?_)
      dsimp
      omega
  · have hkj : k.val ≤ j.val := by omega
    have hne0 : d + k.val - j.val ≠ 0 := by omega
    rw [dite_eq_right hjk, dite_eq_right hne0, dite_eq_left hkj, neg_neg]
    refine congrArg a (Fin.ext ?_)
    dsimp
    omega

/-- Negacyclic inner-product embedding: the constant coefficient of `negacyclicRev a * s` equals
the LWE dot product `a ⬝ᵥ s.coeffs`. -/
theorem coeffs_zero_negacyclicRev_mul {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (a : Fin d → R) (s : Negacyclic R d) :
    (negacyclicRev a * s).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ = a ⬝ᵥ s.coeffs := by
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_zero_eq_negacyclicRevInv hd (negacyclicRev a).coeffs j,
    negacyclicRevInv_coeffs_negacyclicRev]

/-! ### 2-KSK Key Bundle and Galois Trace Chain -/

/-- Two-key-switching-key InspiRING key bundle: stores only `ksk5` (for `τ_5`) and `kskNeg`
(for `τ_{2d - 1}`), which generate `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`). -/
@[ext]
structure KeyBundle (d q ℓ : ℕ) where
  /-- Key-switching key from `τ_5(s)` back to `s`. -/
  ksk5 : KeySwitchKey d q ℓ
  /-- Key-switching key from `τ_{2d - 1}(s)` back to `s`. -/
  kskNeg : KeySwitchKey d q ℓ

/-- Valid base-`2^b` InspiRING 2-KSK key bundle invariant for secret `s` with integer KSK error
polynomials `(e5, eNeg)`. -/
@[expose] def IsKeyBundle {m q ℓ : ℕ} (b : ℕ) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ j : Fin ℓ,
    (kb.ksk5.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j)) ∧
  (∀ j : Fin ℓ,
    (kb.kskNeg.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) •
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s + castPoly (eNeg j))

private def fiveChainStepsVec {d q ℓ : ℕ} (b : ℕ)
    (ksk5 : Vector (CtVec d q) ℓ) (ct : CtVec d q) (steps : ℕ) : CtVec d q :=
  Fin.foldl steps (fun acc _ => ctVecAdd ct (automorphKeySwitchVec b 5 ksk5 acc)) ct

/-- Horner `⟨5⟩`-automorphism accumulation chain of depth `steps`: applies `automorphKeySwitch`
for `τ_5` sequentially `steps` times, accumulating `∑_{e=0}^{steps} τ_{5^e}(ct)` with only `steps`
key-switching noise terms. -/
@[expose] def fiveChainSteps {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => ct
  | n + 1 =>
      ct + automorphKeySwitch b ℓ 5 odd_five ksk5 (fiveChainSteps b ℓ ksk5 ct n)

private theorem vecToCt_fiveChainStepsVec {d q ℓ : ℕ} (b : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : CtVec d q) (steps : ℕ) :
    vecToCt (fiveChainStepsVec b (kskToVec ksk5) ct steps) =
      fiveChainSteps b ℓ ksk5 (vecToCt ct) steps := by
  induction steps with
  | zero => simp only [fiveChainStepsVec, Fin.foldl_zero, fiveChainSteps]
  | succ n ih =>
    rw [fiveChainStepsVec, Fin.foldl_succ_last, vecToCt_ctVecAdd,
      vecToCt_automorphKeySwitchVec b 5 odd_five, fiveChainSteps]
    exact congrArg (fun x => vecToCt ct + automorphKeySwitch b ℓ 5 odd_five ksk5 x) ih

/-- Materialized `Vector`-backed compiler implementation of `fiveChainSteps`: tabulates `ct` and
`ksk5` once into flat `Vector (ZMod q) d` buffers and iterates the `steps` Horner `τ_5`
key-switching steps without closure nesting. -/
def fiveChainStepsImpl {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) (steps : ℕ) : Ciphertext d q :=
  if steps = 0 then vecToCt (ctToVec ct)
  else vecToCt (fiveChainStepsVec b (kskToVec ksk5) (ctToVec ct) steps)

/-- Compiled code replaces `fiveChainSteps` with `fiveChainStepsImpl`, eliminating exponential
`Negacyclic` closure blowup across chained `automorphKeySwitch` steps. -/
@[csimp] theorem fiveChainSteps_eq_fiveChainStepsImpl :
    @fiveChainSteps = @fiveChainStepsImpl := by
  funext d q b ℓ ksk5 ct steps
  unfold fiveChainStepsImpl
  split_ifs with h0
  · subst h0
    rw [fiveChainSteps, vecToCt_ctToVec]
  · rw [vecToCt_fiveChainStepsVec, vecToCt_ctToVec]

/-- Exact integer key-switching noise accumulated by `fiveChainSteps` over `ℤ`. -/
@[expose] def fiveChainNoise {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d) (ct : Ciphertext d q) : ℕ → Negacyclic ℤ d
  | 0 => 0
  | n + 1 =>
      let prevCt := fiveChainSteps b ℓ ksk5 ct n
      let prevErr := fiveChainNoise b ℓ ksk5 e5 ct n
      galoisAutomorph 5 odd_five prevErr +
        polyDecomp b ℓ (galoisAutomorph 5 odd_five prevCt.mask) ⬝ᵥ e5

private def fiveChainHornerVec {d q ℓ : ℕ} (b : ℕ)
    (ksk5 : Vector (CtVec d q) ℓ) (cts : ℕ → CtVec d q) (steps : ℕ) : CtVec d q :=
  Fin.foldl steps
    (fun acc i => ctVecAdd (cts (steps - 1 - i.val)) (automorphKeySwitchVec b 5 ksk5 acc))
    (cts steps)

/-- General Horner `⟨5⟩`-automorphism accumulation chain over a ciphertext sequence `cts`:
applies `automorphKeySwitch` for `τ_5` sequentially `steps` times to evaluate
`∑_{e=0}^{steps} τ_{5^e}(cts e)` with only `steps` key-switches. -/
@[expose] def fiveChainHorner {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (cts : ℕ → Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => cts 0
  | n + 1 =>
      cts 0 + automorphKeySwitch b ℓ 5 odd_five ksk5
        (fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n)

private theorem vecToCt_fiveChainHornerVec {d q ℓ : ℕ} (b : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (cts : ℕ → CtVec d q) (steps : ℕ) :
    vecToCt (fiveChainHornerVec b (kskToVec ksk5) cts steps) =
      fiveChainHorner b ℓ ksk5 (fun k => vecToCt (cts k)) steps := by
  induction steps generalizing cts with
  | zero => simp only [fiveChainHornerVec, Fin.foldl_zero, fiveChainHorner]
  | succ n ih =>
    rw [fiveChainHornerVec, Fin.foldl_succ_last]
    have hinner :
        Fin.foldl n
          (fun acc i => ctVecAdd (cts (n + 1 - 1 - i.castSucc.val))
            (automorphKeySwitchVec b 5 (kskToVec ksk5) acc))
          (cts (n + 1)) =
        fiveChainHornerVec b (kskToVec ksk5) (fun k => cts (k + 1)) n := by
      unfold fiveChainHornerVec
      congr 1
      funext acc i
      have hidx : n + 1 - 1 - i.val = n - 1 - i.val + 1 := by omega
      simp only [Fin.val_castSucc, hidx]
    rw [hinner, vecToCt_ctVecAdd, vecToCt_automorphKeySwitchVec b 5 odd_five,
      show n + 1 - 1 - (Fin.last n).val = 0 by simp, ih, fiveChainHorner]

/-- Materialized `Vector`-backed compiler implementation of `fiveChainHorner`: tabulates `ksk5`
once into flat `Vector (ZMod q) d` buffers and iterates the `steps` Horner `τ_5` key-switching
steps without closure nesting. -/
def fiveChainHornerImpl {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (cts : ℕ → Ciphertext d q) (steps : ℕ) : Ciphertext d q :=
  if steps = 0 then vecToCt (ctToVec (cts 0))
  else vecToCt (fiveChainHornerVec b (kskToVec ksk5) (fun k => ctToVec (cts k)) steps)

/-- Compiled code replaces `fiveChainHorner` with `fiveChainHornerImpl`, eliminating exponential
`Negacyclic` closure blowup across chained `automorphKeySwitch` steps. -/
@[csimp] theorem fiveChainHorner_eq_fiveChainHornerImpl :
    @fiveChainHorner = @fiveChainHornerImpl := by
  funext d q b ℓ ksk5 cts steps
  unfold fiveChainHornerImpl
  split_ifs with h0
  · subst h0
    rw [fiveChainHorner, vecToCt_ctToVec]
  · rw [vecToCt_fiveChainHornerVec]
    simp only [vecToCt_ctToVec]

/-- Exact integer key-switching noise polynomial accumulated by `fiveChainHorner` over `ℤ`. -/
@[expose] noncomputable def fiveChainHornerNoise {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d) (cts : ℕ → Ciphertext d q) : ℕ → Negacyclic ℤ d
  | 0 => 0
  | n + 1 =>
      let tail := fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n
      let tailErr := fiveChainHornerNoise b ℓ ksk5 e5 (fun k => cts (k + 1)) n
      galoisAutomorph 5 odd_five tailErr +
        polyDecomp b ℓ (galoisAutomorph 5 odd_five tail.mask) ⬝ᵥ e5

/-- Exact decryption phase of `fiveChainHorner` after `steps` iterations. -/
theorem fiveChainHorner_phase {d q ℓ : ℕ} [NeZero q] (b : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d)
    (hksk5 : ∀ j : Fin ℓ,
      (ksk5.entries j).phase s =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j))
    (cts : ℕ → Ciphertext d q) (steps : ℕ) :
    (fiveChainHorner b ℓ ksk5 cts steps).phase s =
      (∑ e : Fin (steps + 1),
        galoisAutomorph (5 ^ e.val) odd_five.pow ((cts e.val).phase s)) -
        castPoly (fiveChainHornerNoise b ℓ ksk5 e5 cts steps) := by
  induction steps generalizing cts with
  | zero =>
    simp [fiveChainHorner, fiveChainHornerNoise]
  | succ n ih =>
    simp only [fiveChainHorner, fiveChainHornerNoise, Ciphertext.phase_add]
    have hks :
        (automorphKeySwitch b ℓ 5 odd_five ksk5
            (fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n)).phase s =
          galoisAutomorph 5 odd_five
              ((fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n).phase s) -
            castPoly (polyDecomp b ℓ
              (galoisAutomorph 5 odd_five
                (fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n).mask) ⬝ᵥ e5) := by
      rw [phase_automorphKeySwitch b ℓ hq 5 odd_five s ksk5 (fun j => castPoly (e5 j)) hksk5]
      simp only [dotProduct, map_sum, map_mul]
    rw [hks, ih, map_sub, map_sum, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)), map_add]
    have hsum :
        (∑ e : Fin (n + 2), galoisAutomorph (5 ^ e.val) odd_five.pow ((cts e.val).phase s)) =
        (cts 0).phase s +
          ∑ e : Fin (n + 1),
            galoisAutomorph 5 odd_five
              (galoisAutomorph (5 ^ e.val) odd_five.pow ((cts (e.val + 1)).phase s)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, galoisAutomorph_one, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr _ _ (by rw [pow_succ']) _
    rw [hsum]
    ring

/-- Sharp linear-in-`steps` `ℓ_∞` noise bound for `fiveChainHornerNoise` using base-`2^b` digit
bound `2^b - 1` and the `ℓ_∞` isometry of `τ_5`. -/
theorem abs_fiveChainHornerNoise_le {m q ℓ B_ksk : ℕ} (b : ℕ) (ksk5 : KeySwitchKey (2 ^ m) q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ (2 ^ m)) (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk)
    (cts : ℕ → Ciphertext (2 ^ m) q) (steps : ℕ) (i : Fin (2 ^ m)) :
    |(fiveChainHornerNoise b ℓ ksk5 e5 cts steps).coeffs i| ≤
      steps * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  have hcop5 : Nat.Coprime 5 (2 ^ m) := (Nat.coprime_two_right.mpr odd_five).pow_right m
  induction steps generalizing cts i with
  | zero =>
    simp [fiveChainHornerNoise]
  | succ n ih =>
    simp only [fiveChainHornerNoise, Negacyclic.coeffs_add, Pi.add_apply]
    have hrot :
        |(galoisAutomorph 5 odd_five
            (fiveChainHornerNoise b ℓ ksk5 e5 (fun k => cts (k + 1)) n)).coeffs i| ≤
        (n : ℤ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) :=
      abs_galoisAutomorph_le odd_five hcop5 (ih (fun k => cts (k + 1))) i
    have hks :
        |(polyDecomp b ℓ (galoisAutomorph 5 odd_five
            (fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n).mask) ⬝ᵥ
            e5).coeffs i| ≤ ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk :=
      abs_dotProduct_le (abs_polyDecomp_le b ℓ _) he5 i
    have htri := abs_add_le
      ((galoisAutomorph 5 odd_five
        (fiveChainHornerNoise b ℓ ksk5 e5 (fun k => cts (k + 1)) n)).coeffs i)
      ((polyDecomp b ℓ (galoisAutomorph 5 odd_five
        (fiveChainHorner b ℓ ksk5 (fun k => cts (k + 1)) n).mask) ⬝ᵥ e5).coeffs i)
    have hcast : (((n + 1 : ℕ) : ℤ) * (ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk)) =
        (n : ℤ) * (ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk) +
          ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk := by
      push_cast
      ring
    linarith

private theorem fiveChainSteps_eq_fiveChainHorner {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) (steps : ℕ) :
    fiveChainSteps b ℓ ksk5 ct steps = fiveChainHorner b ℓ ksk5 (fun _ => ct) steps := by
  induction steps with
  | zero => rfl
  | succ n ih => simp only [fiveChainSteps, fiveChainHorner, ih]

private theorem fiveChainNoise_eq_fiveChainHornerNoise {d q : ℕ} (b ℓ : ℕ)
    (ksk5 : KeySwitchKey d q ℓ) (e5 : Fin ℓ → Negacyclic ℤ d) (ct : Ciphertext d q) (steps : ℕ) :
    fiveChainNoise b ℓ ksk5 e5 ct steps = fiveChainHornerNoise b ℓ ksk5 e5 (fun _ => ct) steps := by
  induction steps with
  | zero => rfl
  | succ n ih =>
    simp only [fiveChainNoise, fiveChainHornerNoise, ih, fiveChainSteps_eq_fiveChainHorner]

/-- Exact decryption phase of `fiveChainSteps` after `steps` iterations. -/
theorem fiveChainSteps_phase {d q ℓ : ℕ} [NeZero q] (b : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d)
    (hksk5 : ∀ j : Fin ℓ,
      (ksk5.entries j).phase s =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j))
    (ct : Ciphertext d q) (steps : ℕ) :
    (fiveChainSteps b ℓ ksk5 ct steps).phase s =
      (∑ e : Fin (steps + 1),
        galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) -
        castPoly (fiveChainNoise b ℓ ksk5 e5 ct steps) := by
  rw [fiveChainSteps_eq_fiveChainHorner, fiveChainNoise_eq_fiveChainHornerNoise]
  exact fiveChainHorner_phase b hq s ksk5 e5 hksk5 (fun _ => ct) steps

/-- Sharp linear-in-`steps` `ℓ_∞` noise bound for `fiveChainNoise` using base-`2^b` digit bound
`2^b - 1` and the `ℓ_∞` isometry of `τ_5`. -/
theorem abs_fiveChainNoise_le {m q ℓ B_ksk : ℕ} (b : ℕ) (ksk5 : KeySwitchKey (2 ^ m) q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ (2 ^ m)) (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (steps : ℕ) (i : Fin (2 ^ m)) :
    |(fiveChainNoise b ℓ ksk5 e5 ct steps).coeffs i| ≤
      steps * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  rw [fiveChainNoise_eq_fiveChainHornerNoise]
  exact abs_fiveChainHornerNoise_le b ksk5 e5 he5 (fun _ => ct) steps i

private def traceChain2KSKVec {m q ℓ : ℕ} (b : ℕ)
    (ksk5 kskNeg : Vector (CtVec (2 ^ m) q) ℓ) (ct : CtVec (2 ^ m) q) : CtVec (2 ^ m) q :=
  let sum5 := fiveChainStepsVec b ksk5 ct (2 ^ m / 2 - 1)
  ctVecAdd sum5 (conjKeySwitchVec b kskNeg sum5)

/-- Two-KSK Galois trace chain: applies `automorphKeySwitch` for `τ_5` `(2^m / 2 - 1)` times
sequentially to form the `⟨5⟩`-sum, then adds `automorphKeySwitch` for `τ_{2d - 1}` using only
`kb.ksk5` and `kb.kskNeg`. -/
@[expose] def traceChain2KSK {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  sum5 + automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) kb.kskNeg sum5

private theorem vecToCt_traceChain2KSKVec {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (ct : CtVec (2 ^ m) q) :
    vecToCt (traceChain2KSKVec b (kskToVec kb.ksk5) (kskToVec kb.kskNeg) ct) =
      traceChain2KSK b kb (vecToCt ct) := by
  simp only [traceChain2KSKVec, traceChain2KSK, vecToCt_ctVecAdd,
    vecToCt_conjKeySwitchVec b (odd_two_mul_two_pow_sub_one m),
    vecToCt_fiveChainStepsVec]

/-- Materialized `Vector`-backed compiler implementation of `traceChain2KSK`: tabulates `kb.ksk5`,
`kb.kskNeg`, and `ct` once into flat `Vector (ZMod q) (2 ^ m)` buffers and materializes every
intermediate ciphertext across the `⟨5⟩`-chain and `τ_{2d - 1}` step. -/
def traceChain2KSKImpl {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  vecToCt (traceChain2KSKVec b (kskToVec kb.ksk5) (kskToVec kb.kskNeg) (ctToVec ct))

/-- Compiled code replaces `traceChain2KSK` with `traceChain2KSKImpl`, eliminating exponential
`Negacyclic` closure blowup across the 2-KSK Galois trace chain. -/
@[csimp] theorem traceChain2KSK_eq_traceChain2KSKImpl :
    @traceChain2KSK = @traceChain2KSKImpl := by
  funext m q ℓ b kb ct
  rw [traceChain2KSKImpl, vecToCt_traceChain2KSKVec, vecToCt_ctToVec]

/-- Exact integer key-switching noise polynomial accumulated by `traceChain2KSK`. -/
@[expose] def traceChain2KSKNoise {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    Negacyclic ℤ (2 ^ m) :=
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let hneg := odd_two_mul_two_pow_sub_one m
  err5 + galoisAutomorph (2 * 2 ^ m - 1) hneg err5 +
    polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg

private theorem two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m / 2 - 1 + 1 = 2 ^ m / 2 := by
  have hge : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  omega

private theorem two_mul_two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ m / 2 - 1) + (2 ^ m / 2 - 1) + 1 = 2 ^ m - 1 := by
  have hge : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  omega

private theorem sum_five_add_conj_eq_sum_five_neg {R : Type*} [CommRing R] {m : ℕ}
    (f : Fin 2 → Fin (2 ^ m / 2) → Negacyclic R (2 ^ m)) :
    (∑ e : Fin (2 ^ m / 2), galoisAutomorph (5 ^ e.val) odd_five.pow (f 0 e)) +
      galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
        (∑ e : Fin (2 ^ m / 2), galoisAutomorph (5 ^ e.val) odd_five.pow (f 1 e)) =
    ∑ σ : Fin 2, ∑ e : Fin (2 ^ m / 2),
      galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
        (odd_five_pow_mul_neg_pow m e.val σ.val) (f σ e) := by
  rw [Fin.sum_univ_two, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => galoisAutomorph_congr _ _ (by simp) _
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [galoisAutomorph_comp]
    exact galoisAutomorph_congr _ _ (by simp [mul_comm]) _

private theorem abs_twoChainNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (err0 err1 : Negacyclic ℤ (2 ^ m)) (mask1 : Negacyclic (ZMod q) (2 ^ m))
    (herr0 : ∀ r, |err0.coeffs r| ≤
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk))
    (herr1 : ∀ r, |err1.coeffs r| ≤
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk))
    (i : Fin (2 ^ m)) :
    |(err0 + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) err1 +
      polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) mask1) ⬝ᵥ
        eNeg).coeffs i| ≤
      (2 ^ m - 1 : ℕ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  have hcopNeg : Nat.Coprime (2 * 2 ^ m - 1) (2 ^ m) :=
    (Nat.coprime_two_right.mpr hneg).pow_right m
  let Bks : ℤ := ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk
  let errNeg := polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg mask1) ⬝ᵥ eNeg
  have hrot : |(galoisAutomorph (2 * 2 ^ m - 1) hneg err1).coeffs i| ≤
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks := abs_galoisAutomorph_le hneg hcopNeg herr1 i
  have hks : |errNeg.coeffs i| ≤ Bks := abs_dotProduct_le (abs_polyDecomp_le b ℓ _) heNeg i
  have hcount :
      (((2 ^ m / 2 - 1 : ℕ) + (2 ^ m / 2 - 1 : ℕ) + 1 : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ) :=
    congrArg Nat.cast (two_mul_two_pow_div_two_sub_one_add_one hm)
  have hsum_eq :
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + Bks =
        ((2 ^ m - 1 : ℕ) : ℤ) * Bks := by
    rw [← hcount]
    push_cast
    ring
  simp only [Negacyclic.coeffs_add, Pi.add_apply]
  linarith [abs_add_le (err0.coeffs i + (galoisAutomorph (2 * 2 ^ m - 1) hneg err1).coeffs i)
      (errNeg.coeffs i),
    abs_add_le (err0.coeffs i) ((galoisAutomorph (2 * 2 ^ m - 1) hneg err1).coeffs i), herr0 i]

/-- Exact phase identity for `traceChain2KSK`: for `d = 2^m` (`1 ≤ m`) and `q ≤ 2 ^ (ℓ * b)`,
`traceChain2KSK` evaluates the full Galois trace `(2^m : ZMod q) • (ct.phase s)_0` minus
`castPoly (traceChain2KSKNoise ...)`. -/
theorem traceChain2KSK_phase {m q ℓ : ℕ} [NeZero q] (hm : 1 ≤ m) (b : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg) (ct : Ciphertext (2 ^ m) q) :
    (traceChain2KSK b kb ct).phase s =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((ct.phase s).coeffs ⟨0, Nat.two_pow_pos m⟩) -
        castPoly (traceChain2KSKNoise b kb e5 eNeg ct) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  have hsum5_phase :
      sum5.phase s =
        (∑ e : Fin (2 ^ m / 2),
          galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) - castPoly err5 := by
    rw [fiveChainSteps_phase b hq s kb.ksk5 e5 hkb.1 ct (2 ^ m / 2 - 1)]
    congr 1
    exact Fin.sum_congr'
      (fun e : Fin (2 ^ m / 2) => galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s))
      (two_pow_div_two_sub_one_add_one hm)
  have hks_neg :
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5).phase s =
        galoisAutomorph (2 * 2 ^ m - 1) hneg (sum5.phase s) -
          castPoly (polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg) := by
    rw [phase_automorphKeySwitch b ℓ hq (2 * 2 ^ m - 1) hneg s kb.kskNeg
      (fun j => castPoly (eNeg j)) hkb.2]
    simp only [dotProduct, map_sum, map_mul]
  have htrace_eq := (sum_five_add_conj_eq_sum_five_neg (fun _ _ => ct.phase s)).trans
    (sum_galoisAutomorph_five_neg_eq_const hm (ct.phase s))
  simp only [traceChain2KSK, traceChain2KSKNoise, Ciphertext.phase_add]
  change sum5.phase s +
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5).phase s = _
  rw [hks_neg, hsum5_phase, map_sub, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)),
    map_add, map_add, ← htrace_eq]
  ring

/-- Sharp linear-in-`d` `ℓ_∞` noise bound for `traceChain2KSK`:
`‖traceChain2KSKNoise‖_∞ ≤ (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` for `1 ≤ m`. -/
theorem abs_traceChain2KSKNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (i : Fin (2 ^ m)) :
    |(traceChain2KSKNoise b kb e5 eNeg ct).coeffs i| ≤
      (2 ^ m - 1 : ℕ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) :=
  abs_twoChainNoise_le hm b eNeg heNeg _ _ _
    (abs_fiveChainNoise_le b kb.ksk5 e5 he5 ct (2 ^ m / 2 - 1))
    (abs_fiveChainNoise_le b kb.ksk5 e5 he5 ct (2 ^ m / 2 - 1)) i

end

/-! ## Unfused Client-Specific Preprocessing, Fused CRS Packing, and Online Packing -/

section

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Shared LWE Query Ciphertexts -/

/-- A batch of `Q` scalar LWE ciphertexts `(masks, bodies)` in dimension `d` modulo `q`. -/
@[ext]
structure LWEQueries (Q d q : ℕ) where
  /-- Public LWE mask vectors `a_r ∈ (ZMod q)^d`. -/
  masks : Fin Q → Fin d → ZMod q
  /-- Ciphertext bodies `b_r ∈ ZMod q`. -/
  bodies : Fin Q → ZMod q

/-- Encrypt `Q` modular plaintexts `msg : Fin Q → ZMod q` under secret `s`, masks `a`, and modular
errors `e`: produces `{ masks := a, bodies := fun r => a r ⬝ᵥ s.coeffs + e r + msg r }`. Shared
between packing correctness here and fixed-query pseudorandomness in
`CslibFrontier.Crypto.Computational.RLWE.InspiRING`. -/
@[expose] def encryptLWEQueries {Q d q : ℕ} (s : Negacyclic (ZMod q) d)
    (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) : LWEQueries Q d q where
  masks := a
  bodies := fun r => a r ⬝ᵥ s.coeffs + e r + msg r

/-! ### Client-Specific Unfused Per-Slot Preprocessing and Single-Addition Online Packing -/

/-- Client-specific, `kb`-dependent, unfused per-slot 2-KSK preprocessing (body-independent, but
**not** `kb`-free CRS preprocessing): consumes the LWE masks `a : Fin (2^m) → Fin (2^m) → ZMod q`
and the client's secret-dependent key bundle `kb`, runs `traceChain2KSK` independently on each of
the `2^m` slots (`d^2 / 2` key-switches total and `Θ(d^3 ℓ 2^b B_ksk)` noise), scales slot `i` by
`X^i`, and sums mask and body components into a single preprocessed RLWE ciphertext. For
client-independent `kb`-free mask aggregation with fused `(d - 1)`-KSK evaluation
(`Θ(d^2 ℓ 2^b B_ksk)` noise), see `preprocessMasks` and `evalPreprocessedMasks`. -/
@[expose] def preprocessPack {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) : Ciphertext (2 ^ m) q :=
  let slot (i : Fin (2 ^ m)) : Ciphertext (2 ^ m) q :=
    (traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
      (negacyclicMonomial i.val)
  { mask := ∑ i : Fin (2 ^ m), (slot i).mask
    body := ∑ i : Fin (2 ^ m), (slot i).body }

/-- Materialized `Vector`-backed compiler implementation of `preprocessPack`: tabulates `kb.ksk5`,
`kb.kskNeg`, and `(2 ^ m : ZMod q)⁻¹` once, computes each slot's 2-KSK trace chain once, shifts by
`X^i` in `O(2 ^ m)` time, and accumulates mask and body in flat `Vector (ZMod q) (2 ^ m)` buffers.
-/
def preprocessPackImpl {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) : Ciphertext (2 ^ m) q :=
  let d := 2 ^ m
  let ksk5V := kskToVec kb.ksk5
  let kskNegV := kskToVec kb.kskNeg
  let invD : ZMod q := (2 ^ m : ZMod q)⁻¹
  let zeroPoly : Vector (ZMod q) d := Vector.replicate d 0
  let acc := Fin.foldl d (fun acc i =>
    let revMask : Vector (ZMod q) d := Vector.ofFn fun j : Fin d =>
      invD * (if h : j.val = 0 then a i j else -a i ⟨d - j.val, by omega⟩)
    let traced := traceChain2KSKVec b ksk5V kskNegV (revMask, zeroPoly)
    ctVecAdd acc (ctVecMulMonomial i.val traced)) (ctVecZero d q)
  vecToCt acc

/-- Compiled code replaces `preprocessPack` with `preprocessPackImpl`, sharing each slot's trace
chain across mask and body and eliminating closure blowup. -/
@[csimp] theorem preprocessPack_eq_preprocessPackImpl :
    @preprocessPack = @preprocessPackImpl := by
  funext m q ℓ b a kb
  let d := 2 ^ m
  let invD : ZMod q := (2 ^ m : ZMod q)⁻¹
  let zeroPoly : Vector (ZMod q) d := Vector.replicate d 0
  have hrev (i : Fin d) :
      vecToCt (Vector.ofFn fun j : Fin d =>
          invD * (if h : j.val = 0 then a i j else -a i ⟨d - j.val, by omega⟩), zeroPoly) =
      ⟨invD • negacyclicRev (a i), 0⟩ := by
    apply Ciphertext.ext
    · ext j
      simp only [vecToCt, vecToPoly, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply,
        Vector.getElem_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
        coeffs_negacyclicRev]
    · exact vecToPoly_replicate_zero
  have hfold := Cslib.ForMathlib.Fin.map_foldl_add
    (M := Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
    (fun c : CtVec d q => ((vecToCt c).mask, (vecToCt c).body))
    (fun acc (i : Fin d) =>
      let revMask : Vector (ZMod q) d := Vector.ofFn fun j : Fin d =>
        invD * (if h : j.val = 0 then a i j else -a i ⟨d - j.val, by omega⟩)
      let traced := traceChain2KSKVec b (kskToVec kb.ksk5) (kskToVec kb.kskNeg)
        (revMask, zeroPoly)
      ctVecAdd acc (ctVecMulMonomial i.val traced))
    (fun i : Fin d =>
      let slot := (traceChain2KSK b kb ⟨invD • negacyclicRev (a i), 0⟩).mulConst
        (negacyclicMonomial i.val)
      (slot.mask, slot.body))
    (fun acc i => by
      dsimp only
      rw [vecToCt_ctVecAdd, vecToCt_ctVecMulMonomial, vecToCt_traceChain2KSKVec, hrev]
      simp only [Ciphertext.mask_add, Ciphertext.body_add, Prod.mk_add_mk])
    (ctVecZero d q)
  apply Ciphertext.ext
  · simpa only [preprocessPack, preprocessPackImpl, vecToCt_ctVecZero, Ciphertext.mask_zero,
      Prod.fst_add, Prod.fst_sum, zero_add] using (congrArg Prod.fst hfold).symm
  · simpa only [preprocessPack, preprocessPackImpl, vecToCt_ctVecZero, Ciphertext.body_zero,
      Prod.snd_add, Prod.snd_sum, zero_add] using (congrArg Prod.snd hfold).symm

/-- Single-addition online InspiRING packing: given a body-independent preprocessed RLWE
ciphertext `pre` (produced either by `evalPreprocessedMasks b kb (preprocessMasks a)` or by the
unfused per-slot `preprocessPack b a kb`), adds `Negacyclic.ofCoeffs b_vec` to `pre.body` using one
polynomial addition (zero NTTs, multiplications, or key-switches inside `pack` itself; key-switches
occur during `evalPreprocessedMasks` or `preprocessPack` once the client's `kb` is supplied). -/
@[expose] def pack {d q : ℕ} (pre : Ciphertext d q) (b_vec : Fin d → ZMod q) : Ciphertext d q where
  mask := pre.mask
  body := Negacyclic.ofCoeffs b_vec + pre.body

/-- Materialized `Vector`-backed compiler implementation of `pack`: materializes `pre.mask` and
the online body sum `Negacyclic.ofCoeffs b_vec + pre.body` into flat `Vector (ZMod q) d` buffers
once. -/
def packImpl {d q : ℕ} (pre : Ciphertext d q) (b_vec : Fin d → ZMod q) : Ciphertext d q :=
  ⟨vecToPoly (polyToVec pre.mask),
   vecToPoly (Vector.ofFn fun i : Fin d => b_vec i + pre.body.coeffs i)⟩

/-- Compiled code replaces `pack` with `packImpl`, ensuring downstream consumers read a
materialized `Vector`-backed ciphertext instead of stacking online body closures. -/
@[csimp] theorem pack_eq_packImpl : @pack = @packImpl := by
  funext d q pre b_vec
  apply Ciphertext.ext
  · exact (vecToPoly_polyToVec pre.mask).symm
  · ext i
    simp only [pack, packImpl, vecToPoly, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn]

/-- Online `pack` adds `Negacyclic.ofCoeffs b_vec` to `pre.phase s`. -/
theorem phase_pack {d q : ℕ} (s : Negacyclic (ZMod q) d) (pre : Ciphertext d q)
    (b_vec : Fin d → ZMod q) :
    (pack pre b_vec).phase s = Negacyclic.ofCoeffs b_vec + pre.phase s := by
  simp only [Ciphertext.phase, pack]
  ring

/-- Exact integer packing noise polynomial over `Negacyclic ℤ (2^m)` induced by `preprocessPack`
(independent of the online bodies `b_vec`). -/
@[expose] def packNoise {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) :
    Negacyclic ℤ (2 ^ m) :=
  -∑ i : Fin (2 ^ m),
    negacyclicMonomial i.val *
      traceChain2KSKNoise b kb e5 eNeg ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩

/-- Closed-form `ℓ_∞` packing noise bound for the unfused per-slot `preprocessPack` variant:
`2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk = Θ(d^3 ℓ 2^b B_ksk)` (`2^m`-fold larger than
`fusedPackNoiseBound` because `preprocessPack` runs `traceChain2KSK` separately on each slot). -/
@[expose] def packNoiseBound (m b ℓ B_ksk : ℕ) : ℕ :=
  2 ^ m * (2 ^ m - 1) * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk

private theorem two_pow_mul_inv_eq_one_of_odd {m q : ℕ} (hq : Odd q) :
    (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := by
  have hunit : IsUnit (2 ^ m : ZMod q) := by
    have hcop : Nat.Coprime (2 ^ m) q := (Nat.coprime_two_left.mpr hq).pow_left m
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime (2 ^ m) q).mpr hcop
  exact ZMod.mul_inv_of_unit (2 ^ m : ZMod q) hunit

/-- Exact InspiRING packed-phase identity: for `d = 2^m` (`1 ≤ m`), odd modulus `q`, and
`q ≤ 2 ^ (ℓ * b)`, packing `(a, b_vec)` via `preprocessPack` and `pack` yields decryption phase
`Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) + castPoly (packNoise ...)`. -/
theorem pack_phase {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q) (b : ℕ)
    (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (b_vec : Fin (2 ^ m) → ZMod q) :
    (pack (preprocessPack b a kb) b_vec).phase s =
      Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) +
        castPoly (packNoise b a kb e5 eNeg) := by
  have : NeZero q := ⟨by rcases hq_odd with ⟨k, rfl⟩; omega⟩
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hinv : (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := two_pow_mul_inv_eq_one_of_odd hq_odd
  have hpre :
      (preprocessPack b a kb).phase s =
        Negacyclic.ofCoeffs (fun i => -(a i ⬝ᵥ s.coeffs)) +
          castPoly (packNoise b a kb e5 eNeg) := by
    have hsum_ph :
        (preprocessPack b a kb).phase s =
          ∑ i : Fin (2 ^ m),
            ((traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
              (negacyclicMonomial i.val)).phase s := by
      simp only [Ciphertext.phase, preprocessPack, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hsum_ph]
    have hterm (i : Fin (2 ^ m)) :
        ((traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
          (negacyclicMonomial i.val)).phase s =
        (-(a i ⬝ᵥ s.coeffs)) • negacyclicMonomial i.val -
          castPoly (negacyclicMonomial i.val *
            traceChain2KSKNoise b kb e5 eNeg ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩) := by
      rw [Ciphertext.phase_mulConst, traceChain2KSK_phase hm b hq_decomp s kb e5 eNeg hkb]
      have hct0 :
          (Ciphertext.phase s ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).coeffs
              ⟨0, Nat.two_pow_pos m⟩ =
            -((2 ^ m : ZMod q)⁻¹ * (a i ⬝ᵥ s.coeffs)) := by
        simp only [Ciphertext.phase, zero_sub, smul_mul_assoc, Negacyclic.coeffs_neg,
          Negacyclic.coeffs_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          coeffs_zero_negacyclicRev_mul hd]
      have hcast_mon :
          castPoly (q := q) (negacyclicMonomial (d := 2 ^ m) i.val) = negacyclicMonomial i.val :=
        mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) i.val
      rw [hct0, mul_sub, map_mul, hcast_mon]
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, ← mul_assoc, hinv, one_mul,
        mul_smul_comm, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, packNoise, map_neg, map_sum, sub_eq_add_neg]
    congr 1
    simpa only [Negacyclic.coeffs_ofCoeffs] using
      (eq_sum_coeffs_smul_negacyclicMonomial
        (Negacyclic.ofCoeffs (fun i : Fin (2 ^ m) => -(a i ⬝ᵥ s.coeffs)))).symm
  rw [phase_pack, hpre, ← add_assoc]
  congr 1
  ext i
  simp [sub_eq_add_neg]

/-- Packing `qs := encryptLWEQueries s a e msg` recovers `Negacyclic.ofCoeffs (e + msg)` plus
`castPoly (packNoise b a kb e5 eNeg)`. -/
theorem pack_phase_encryptLWEQueries {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (b : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (e msg : Fin (2 ^ m) → ZMod q) :
    let qs := encryptLWEQueries s a e msg
    (pack (preprocessPack b qs.masks kb) qs.bodies).phase s =
      Negacyclic.ofCoeffs (fun i => e i + msg i) + castPoly (packNoise b a kb e5 eNeg) := by
  dsimp only [encryptLWEQueries]
  rw [pack_phase hm hq_odd b hq_decomp s kb e5 eNeg hkb]
  congr 2
  funext i
  ring

/-- Worst-case `ℓ_∞` noise bound for unfused per-slot `preprocessPack`:
`‖packNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` whenever `1 ≤ m` and both KSK
error vectors are bounded by `B_ksk`. -/
theorem abs_packNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (i : Fin (2 ^ m)) :
    |(packNoise b a kb e5 eNeg).coeffs i| ≤ packNoiseBound m b ℓ B_ksk := by
  simp only [packNoise, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg,
    Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    abs_negacyclicMonomial_mul_le j.val
      (abs_traceChain2KSKNoise_le hm b kb e5 eNeg he5 heNeg _) i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, packNoiseBound]
  push_cast
  exact le_of_eq (by ring)

/-! ### `kb`-Free Mask-Only CRS Preprocessing and Fused `(d - 1)`-KSK Evaluation -/

/-- `kb`-free mask-only offline CRS preprocessing: aggregates the `2^m` LWE mask vectors
`a : Fin (2^m) → Fin (2^m) → ZMod q` into `2 × (2^m / 2)` ring polynomials
`y_{σ, e} = (2^m)⁻¹ • ∑_i τ_{5^(d/2 - e)}(τ_{2d - 1}^σ(X^i)) * negacyclicRev (a i)`,
strictly independent of any client secret `s` or key bundle `kb`. -/
@[expose] def preprocessMasks {m q : ℕ} (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (σ : Fin 2) (e : Fin (2 ^ m / 2)) : Negacyclic (ZMod q) (2 ^ m) :=
  (2 ^ m : ZMod q)⁻¹ • ∑ i : Fin (2 ^ m),
    galoisAutomorph (Nat.powMod 5 (2 ^ m / 2 - e.val) (2 * 2 ^ m))
      (odd_powMod_five m (2 ^ m / 2 - e.val))
      (galoisAutomorph ((2 * 2 ^ m - 1) ^ σ.val)
        (odd_two_mul_two_pow_sub_one m).pow (negacyclicMonomial i.val)) *
      negacyclicRev (a i)

/-- Materialized `Vector`-backed compiler implementation of `preprocessMasks`: shifts each
negacyclic-reversed mask `a i` by `negacyclicMulMonomialVec` in `O(2 ^ m)` time and accumulates
the scaled sum into a flat `Vector (ZMod q) (2 ^ m)` buffer. -/
def preprocessMasksImpl {m q : ℕ} (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (σ : Fin 2) (e : Fin (2 ^ m / 2)) : Negacyclic (ZMod q) (2 ^ m) :=
  let d := 2 ^ m
  let invD : ZMod q := (2 ^ m : ZMod q)⁻¹
  let k1 := Nat.powMod 5 (d / 2 - e.val) (2 * d)
  let k2 := (2 * d - 1) ^ σ.val
  let sumV := Fin.foldl d (fun acc i =>
    let revA : Vector (ZMod q) d := Vector.ofFn fun j : Fin d =>
      if h : j.val = 0 then a i j else -a i ⟨d - j.val, by omega⟩
    let shifted := negacyclicMulMonomialVec (i.val * k2 * k1) revA
    Vector.ofFn fun j : Fin d => acc[j.val] + shifted[j.val]) (Vector.replicate d 0)
  vecToPoly (Vector.ofFn fun j : Fin d => invD * sumV[j.val])

/-- Compiled code replaces `preprocessMasks` with `preprocessMasksImpl`, evaluating each
preprocessed mask polynomial via `negacyclicMulMonomialVec` into a flat `Vector` buffer. -/
@[csimp] theorem preprocessMasks_eq_preprocessMasksImpl :
    @preprocessMasks = @preprocessMasksImpl := by
  funext m q a σ e
  let d := 2 ^ m
  let invD : ZMod q := (2 ^ m : ZMod q)⁻¹
  let k1 := Nat.powMod 5 (d / 2 - e.val) (2 * d)
  let k2 := (2 * d - 1) ^ σ.val
  have hrev (i : Fin d) :
      vecToPoly (Vector.ofFn fun j : Fin d =>
          if h : j.val = 0 then a i j else -a i ⟨d - j.val, by omega⟩) =
        negacyclicRev (a i) := by
    ext j
    simp only [vecToPoly, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn,
      coeffs_negacyclicRev]
  have hadd (u v : Vector (ZMod q) d) :
      vecToPoly (Vector.ofFn fun j : Fin d => u[j.val] + v[j.val]) =
        vecToPoly u + vecToPoly v := by
    ext j
    simp only [vecToPoly, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn,
      Negacyclic.coeffs_add, Pi.add_apply]
  have hfold := Cslib.ForMathlib.Fin.map_foldl_add (M := Negacyclic (ZMod q) d)
    vecToPoly
    (fun acc (i : Fin d) =>
      let revA : Vector (ZMod q) d := Vector.ofFn fun j : Fin d =>
        if h : j.val = 0 then a i j else -a i ⟨d - j.val, by omega⟩
      let shifted := negacyclicMulMonomialVec (i.val * k2 * k1) revA
      Vector.ofFn fun j : Fin d => acc[j.val] + shifted[j.val])
    (fun i =>
      galoisAutomorph k1 (odd_powMod_five m (d / 2 - e.val))
        (galoisAutomorph k2 (odd_two_mul_two_pow_sub_one m).pow (negacyclicMonomial i.val)) *
        negacyclicRev (a i))
    (fun acc i => by
      rw [hadd, vecToPoly_negacyclicMulMonomialVec, hrev, galoisAutomorph_monomial,
        galoisAutomorph_monomial])
    (Vector.replicate d 0)
  have hsmul (v : Vector (ZMod q) d) :
      vecToPoly (Vector.ofFn fun j : Fin d => invD * v[j.val]) = invD • vecToPoly v := by
    ext j
    simp only [vecToPoly, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  rw [preprocessMasks, preprocessMasksImpl, hsmul, hfold, vecToPoly_replicate_zero, zero_add]

private def evalPreprocessedMasksVec {m q ℓ : ℕ} (b : ℕ)
    (ksk5 kskNeg : Vector (CtVec (2 ^ m) q) ℓ)
    (y : Fin 2 → Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) : CtVec (2 ^ m) q :=
  let zeroPoly : Vector (ZMod q) (2 ^ m) := Vector.replicate (2 ^ m) 0
  let slotVec (σ : Fin 2) (e : ℕ) : CtVec (2 ^ m) q :=
    (if h : e < 2 ^ m / 2 then polyToVec (y σ ⟨e, h⟩) else zeroPoly, zeroPoly)
  let c0 := fiveChainHornerVec b ksk5 (slotVec 0) (2 ^ m / 2 - 1)
  let c1 := fiveChainHornerVec b ksk5 (slotVec 1) (2 ^ m / 2 - 1)
  ctVecAdd c0 (conjKeySwitchVec b kskNeg c1)

/-- Fused `(2^m - 1)`-KSK two-chain evaluation of `kb`-free preprocessed masks `y`: runs two
Horner `⟨5⟩`-chains of depth `2^m / 2 - 1` (one per `σ ∈ {0, 1}`) and one final `τ_{2d - 1}`
key-switch, using `2 * (2^m / 2 - 1) + 1 = 2^m - 1` key-switches in total. -/
@[expose] def evalPreprocessedMasks {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (y : Fin 2 → Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) :
    Ciphertext (2 ^ m) q :=
  let slotCt (σ : Fin 2) (e : ℕ) : Ciphertext (2 ^ m) q :=
    ⟨if h : e < 2 ^ m / 2 then y σ ⟨e, h⟩ else 0, 0⟩
  let c0 := fiveChainHorner b ℓ kb.ksk5 (slotCt 0) (2 ^ m / 2 - 1)
  let c1 := fiveChainHorner b ℓ kb.ksk5 (slotCt 1) (2 ^ m / 2 - 1)
  c0 + automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) kb.kskNeg c1

/-- Materialized `Vector`-backed compiler implementation of `evalPreprocessedMasks`: tabulates
`kb.ksk5`, `kb.kskNeg`, and each input mask polynomial `y σ e` once into flat
`Vector (ZMod q) (2 ^ m)` buffers and evaluates both `⟨5⟩`-Horner chains and the final
`τ_{2d - 1}` key-switch without closure nesting. -/
def evalPreprocessedMasksImpl {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (y : Fin 2 → Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) :
    Ciphertext (2 ^ m) q :=
  vecToCt (evalPreprocessedMasksVec b (kskToVec kb.ksk5) (kskToVec kb.kskNeg) y)

/-- Compiled code replaces `evalPreprocessedMasks` with `evalPreprocessedMasksImpl`, sharing the
tabulated key bundle across both Horner chains and eliminating exponential `Negacyclic` closure
blowup. -/
@[csimp] theorem evalPreprocessedMasks_eq_evalPreprocessedMasksImpl :
    @evalPreprocessedMasks = @evalPreprocessedMasksImpl := by
  funext m q ℓ b kb y
  have hslot (σ : Fin 2) (e : ℕ) :
      vecToCt (if h : e < 2 ^ m / 2 then polyToVec (y σ ⟨e, h⟩) else Vector.replicate (2 ^ m) 0,
        Vector.replicate (2 ^ m) 0) =
      ⟨if h : e < 2 ^ m / 2 then y σ ⟨e, h⟩ else 0, 0⟩ := by
    apply Ciphertext.ext
    · split_ifs with h
      · exact vecToPoly_polyToVec (y σ ⟨e, h⟩)
      · exact vecToPoly_replicate_zero
    · exact vecToPoly_replicate_zero
  simp only [evalPreprocessedMasksImpl, evalPreprocessedMasksVec, evalPreprocessedMasks,
    vecToCt_ctVecAdd, vecToCt_conjKeySwitchVec b (odd_two_mul_two_pow_sub_one m),
    vecToCt_fiveChainHornerVec, hslot]

/-- Exact integer packing noise polynomial over `Negacyclic ℤ (2^m)` induced by
`evalPreprocessedMasks b kb y` (independent of online bodies `b_vec`). -/
@[expose] noncomputable def fusedPackNoise {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (y : Fin 2 → Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) :
    Negacyclic ℤ (2 ^ m) :=
  let slotCt (σ : Fin 2) (e : ℕ) : Ciphertext (2 ^ m) q :=
    ⟨if h : e < 2 ^ m / 2 then y σ ⟨e, h⟩ else 0, 0⟩
  let err0 := fiveChainHornerNoise b ℓ kb.ksk5 e5 (slotCt 0) (2 ^ m / 2 - 1)
  let err1 := fiveChainHornerNoise b ℓ kb.ksk5 e5 (slotCt 1) (2 ^ m / 2 - 1)
  let c1 := fiveChainHorner b ℓ kb.ksk5 (slotCt 1) (2 ^ m / 2 - 1)
  let hneg := odd_two_mul_two_pow_sub_one m
  Neg.neg (err0 + galoisAutomorph (2 * 2 ^ m - 1) hneg err1 +
    polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg c1.mask) ⬝ᵥ eNeg)

/-- Closed-form sharp `ℓ_∞` noise bound for fused `(2^m - 1)`-KSK packing:
`(2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` (`2^m`-fold tighter than `packNoiseBound`). -/
@[expose] def fusedPackNoiseBound (m b ℓ B_ksk : ℕ) : ℕ :=
  (2 ^ m - 1) * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk

private theorem galoisAutomorph_cancel_preprocess {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (σ : Fin 2) (e : Fin (2 ^ m / 2)) (p : Negacyclic R (2 ^ m)) :
    galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
      (odd_five_pow_mul_neg_pow m e.val σ.val)
      (galoisAutomorph (Nat.powMod 5 (2 ^ m / 2 - e.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ m / 2 - e.val))
        (galoisAutomorph ((2 * 2 ^ m - 1) ^ σ.val)
          (odd_two_mul_two_pow_sub_one m).pow p)) = p := by
  rw [galoisAutomorph_powMod_five, galoisAutomorph_comp, galoisAutomorph_comp]
  have h2d : 0 < 2 * 2 ^ m := by positivity
  have : NeZero (2 * 2 ^ m) := ⟨h2d.ne'⟩
  have hneg1 : ((2 * 2 ^ m - 1 : ℕ) : ZMod (2 * 2 ^ m)) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hz : (((5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val *
      5 ^ (2 ^ m / 2 - e.val) * (2 * 2 ^ m - 1) ^ σ.val : ℕ) : ZMod (2 * 2 ^ m))) =
      ((1 : ℕ) : ZMod (2 * 2 ^ m)) := by
    push_cast
    rw [hneg1, mul_right_comm _ ((-1 : ZMod _) ^ σ.val), ← pow_add, Nat.add_sub_of_le e.isLt.le,
      zmod_five_pow_halfDim_eq_one hm, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  exact (galoisAutomorph_congr _ odd_one
    (by simpa only [ZMod.natCast_eq_natCast_iff'] using hz) p).trans (galoisAutomorph_one p)

/-- Exact phase identity for `evalPreprocessedMasks`: evaluates the full Galois-weighted sum
`∑ σ, ∑ e, τ_{5^e * (2d - 1)^σ}(-(y σ e * s))` plus `castPoly (fusedPackNoise ...)` using only
`2^m - 1` key-switches. -/
theorem evalPreprocessedMasks_phase {m q ℓ : ℕ} [NeZero q] (hm : 1 ≤ m) (b : ℕ)
    (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (y : Fin 2 → Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) :
    (evalPreprocessedMasks b kb y).phase s =
      (∑ σ : Fin 2, ∑ e : Fin (2 ^ m / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
          (odd_five_pow_mul_neg_pow m e.val σ.val) (-(y σ e * s))) +
        castPoly (fusedPackNoise b kb e5 eNeg y) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  let slotCt (σ : Fin 2) (e : ℕ) : Ciphertext (2 ^ m) q :=
    ⟨if h : e < 2 ^ m / 2 then y σ ⟨e, h⟩ else 0, 0⟩
  have hchain (σ : Fin 2) :
      (fiveChainHorner b ℓ kb.ksk5 (slotCt σ) (2 ^ m / 2 - 1)).phase s =
        (∑ e : Fin (2 ^ m / 2),
          galoisAutomorph (5 ^ e.val) odd_five.pow (-(y σ e * s))) -
          castPoly (fiveChainHornerNoise b ℓ kb.ksk5 e5 (slotCt σ) (2 ^ m / 2 - 1)) := by
    rw [fiveChainHorner_phase b hq_decomp s kb.ksk5 e5 hkb.1]
    congr 1
    refine (Fin.sum_congr' (fun e : Fin (2 ^ m / 2) =>
      galoisAutomorph (5 ^ e.val) odd_five.pow ((slotCt σ e.val).phase s))
        (two_pow_div_two_sub_one_add_one hm)).trans ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [slotCt, dite_eq_left e.isLt, Ciphertext.phase, zero_sub]
  have hks_neg :
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg
          (fiveChainHorner b ℓ kb.ksk5 (slotCt 1) (2 ^ m / 2 - 1))).phase s =
        galoisAutomorph (2 * 2 ^ m - 1) hneg
            ((fiveChainHorner b ℓ kb.ksk5 (slotCt 1) (2 ^ m / 2 - 1)).phase s) -
          castPoly (polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg
            (fiveChainHorner b ℓ kb.ksk5 (slotCt 1) (2 ^ m / 2 - 1)).mask) ⬝ᵥ eNeg) := by
    rw [phase_automorphKeySwitch b ℓ hq_decomp (2 * 2 ^ m - 1) hneg s kb.kskNeg
      (fun j => castPoly (eNeg j)) hkb.2]
    simp only [dotProduct, map_sum, map_mul]
  simp only [evalPreprocessedMasks, fusedPackNoise, Ciphertext.phase_add]
  change (fiveChainHorner b ℓ kb.ksk5 (slotCt 0) (2 ^ m / 2 - 1)).phase s +
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg
        (fiveChainHorner b ℓ kb.ksk5 (slotCt 1) (2 ^ m / 2 - 1))).phase s = _
  rw [hks_neg, hchain 0, hchain 1, map_sub, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)),
    map_neg, map_add, map_add, ← sum_five_add_conj_eq_sum_five_neg (fun σ e => -(y σ e * s))]
  ring

/-- Exact packed-phase identity for `kb`-free `preprocessMasks` paired with fused `(2^m - 1)`-KSK
evaluation `evalPreprocessedMasks` and single-addition online `pack`. -/
theorem fusedPack_phase {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q) (b : ℕ)
    (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (b_vec : Fin (2 ^ m) → ZMod q) :
    (pack (evalPreprocessedMasks b kb (preprocessMasks a)) b_vec).phase s =
      Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) +
        castPoly (fusedPackNoise b kb e5 eNeg (preprocessMasks a)) := by
  have : NeZero q := ⟨by
    rcases hq_odd with ⟨k, rfl⟩
    omega⟩
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hinv : (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := two_pow_mul_inv_eq_one_of_odd hq_odd
  have hsum :
      (∑ σ : Fin 2, ∑ e : Fin (2 ^ m / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
          (odd_five_pow_mul_neg_pow m e.val σ.val) (-(preprocessMasks a σ e * s))) =
      Negacyclic.ofCoeffs (fun i => -(a i ⬝ᵥ s.coeffs)) := by
    have hterm (σ : Fin 2) (e : Fin (2 ^ m / 2)) :
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
            (odd_five_pow_mul_neg_pow m e.val σ.val) (-(preprocessMasks a σ e * s)) =
          ∑ i : Fin (2 ^ m),
            (2 ^ m : ZMod q)⁻¹ • (negacyclicMonomial i.val *
              galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
                (odd_five_pow_mul_neg_pow m e.val σ.val) (-(negacyclicRev (a i) * s))) := by
      simp only [preprocessMasks, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum,
        ← Finset.sum_neg_distrib, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_neg, galoisAutomorph_smul, ← smul_neg, mul_assoc, map_mul,
        galoisAutomorph_cancel_preprocess hm σ e, map_neg, mul_neg]
    simp_rw [hterm]
    conv_lhs =>
      arg 2
      ext σ
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hslot (i : Fin (2 ^ m)) :
        (∑ σ : Fin 2, ∑ e : Fin (2 ^ m / 2),
          (2 ^ m : ZMod q)⁻¹ • (negacyclicMonomial i.val *
            galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ σ.val)
              (odd_five_pow_mul_neg_pow m e.val σ.val) (-(negacyclicRev (a i) * s)))) =
          (-(a i ⬝ᵥ s.coeffs)) • negacyclicMonomial i.val := by
      simp_rw [← Finset.smul_sum, ← Finset.mul_sum]
      rw [sum_galoisAutomorph_five_neg_eq_const hm, Negacyclic.coeffs_neg, Pi.neg_apply,
        coeffs_zero_negacyclicRev_mul hd, Algebra.algebraMap_eq_smul_one, smul_smul,
        mul_smul_comm, mul_one, smul_smul]
      congr 1
      rw [← mul_assoc, mul_comm (2 ^ m : ZMod q)⁻¹, hinv, one_mul]
    simp_rw [hslot]
    exact (eq_sum_coeffs_smul_negacyclicMonomial
      (Negacyclic.ofCoeffs (fun i : Fin (2 ^ m) => -(a i ⬝ᵥ s.coeffs)))).symm
  rw [phase_pack, evalPreprocessedMasks_phase hm b hq_decomp s kb e5 eNeg hkb, hsum, ← add_assoc]
  congr 1
  ext i
  simp [sub_eq_add_neg]

/-- Packing `qs := encryptLWEQueries s a e msg` via `kb`-free `preprocessMasks` and fused
`(2^m - 1)`-KSK `evalPreprocessedMasks` recovers `Negacyclic.ofCoeffs (e + msg)` plus
`castPoly (fusedPackNoise ...)`. -/
theorem fusedPack_phase_encryptLWEQueries {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (b : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (e msg : Fin (2 ^ m) → ZMod q) :
    let qs := encryptLWEQueries s a e msg
    (pack (evalPreprocessedMasks b kb (preprocessMasks qs.masks)) qs.bodies).phase s =
      Negacyclic.ofCoeffs (fun i => e i + msg i) +
        castPoly (fusedPackNoise b kb e5 eNeg (preprocessMasks a)) := by
  dsimp only [encryptLWEQueries]
  rw [fusedPack_phase hm hq_odd b hq_decomp s kb e5 eNeg hkb]
  congr 2
  funext i
  ring

/-- Quadratic-in-`d` (`Θ(d^2 ℓ 2^b B_ksk)`, linear in the `2^m - 1` key-switch count times `d`)
`ℓ_∞` noise bound for fused `(2^m - 1)`-KSK packing:
`‖fusedPackNoise‖_∞ ≤ (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` whenever `1 ≤ m` and both KSK
error vectors are bounded by `B_ksk` (`2^m`-fold sharper than `abs_packNoise_le`). -/
theorem abs_fusedPackNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (y : Fin 2 → Fin (2 ^ m / 2) → Negacyclic (ZMod q) (2 ^ m)) (i : Fin (2 ^ m)) :
    |(fusedPackNoise b kb e5 eNeg y).coeffs i| ≤ fusedPackNoiseBound m b ℓ B_ksk := by
  simp only [fusedPackNoise, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
  refine (abs_twoChainNoise_le hm b eNeg heNeg _ _ _
    (abs_fiveChainHornerNoise_le b kb.ksk5 e5 he5 _ (2 ^ m / 2 - 1))
    (abs_fiveChainHornerNoise_le b kb.ksk5 e5 he5 _ (2 ^ m / 2 - 1)) i).trans_eq ?_
  simp only [fusedPackNoiseBound]
  push_cast
  ring

end

end Cslib.Crypto.RLWE.InspiRING
