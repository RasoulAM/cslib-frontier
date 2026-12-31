/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Semi-Classical FO-QROM IND-CCA and OW-CPA Bridge Steps for Finite McEliece (`δ = 0`)

This module records a **concrete finite, uncertified query-complexity bridge step** wrapping any
fixed dual binary code package `code : FiniteCode k r n` (`code.t ≤ n`) into the finite textbook
McEliece `ExplicitCoinPKE` (`m ᵥ* pk + e` with `hammingNorm e = code.t`), proving zero decryption
failure (`δ = 0`), and applying the semi-classical O2H `FO-notbot` QROM IND-CCA bound from
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`, after
[HofheinzHoevelmannsKiltz2017] and [AHU2019]:

1. **Zero decryption-failure correctness (`deltaCorrect_mcEliecePKE_zero`)**: bounded-distance
   decoding of `code` inverts every fixed-weight error vector
   `e ∈ {e : Fin n → ZMod 2 // hammingNorm e = code.t}` with certainty (`mcElieceDecrypt_encrypt`),
   so `δ = 0` and the `8 · q · √δ` correctness-loss term vanishes identically in
   `mcEliece_foQrom_advantage_le_semiclassical`.
2. **OW-CPA extraction bridge (`mcEliece_foQrom_advantage_le_owCpa`)**:
   composes `mcEliece_foQrom_advantage_le_semiclassical` with
   `FujisakiOkamoto.QROM.foQromFindProb_le_four_mul_owCpaExtractProb`, reducing the FO-QROM IND-CCA
   advantage directly to the unpunctured keyless OW-CPA extraction probability
   `FujisakiOkamoto.QROM.foQromOwCpaExtractProb`
   (`4 · q / √(2^k) + 4 · q · √(foQromOwCpaExtractProb ...)`).
3. **IND-CPA non-security witness (`mcEliecePKE_indCpa_advantage_one`)**: for every `k ≥ 1`
   (`0 < k`), finite textbook McEliece `mcEliecePKE` is unconditionally **not** IND-CPA secure:
   testing `hammingNorm (c - m₁ ᵥ* pk) = code.t` on `(m₀ = 0, m₁ = Pi.single ⟨0, hk⟩ 1)` achieves
   exact `Experiment.advantage = 1`. Thus FO-QROM reductions for `mcElieceFOScheme` must proceed
   through OW-CPA extraction rather than IND-CPA security of `mcEliecePKE`.

## Scope and model notes

* **Intermediate uncertified bridge step**: This file is not a full certified Classic McEliece
  endpoint (tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`; Classic McEliece uses
  Niederreiter over freshly sampled Goppa codes). It models fixed-code key masking
  `(S, P) ← GL(k, F₂) × Sₙ`, public key `S · code.G · P`, finite textbook McEliece encryption
  `m ᵥ* pk + e` using fixed-weight error coins `hammingNorm e = code.t`, and bounded-distance
  decryption `mcElieceDecrypt S.val P code.decode` (without Goppa-code sampling, Niederreiter
  encodings, or asymptotic syndrome-decoding hardness).
* **Adversary model**: As in `FujisakiOkamoto.QROMTight`, `A : FOQromAdversary` is a
  query-bounded sequential unitary QROM algorithm with coherent post-challenge access to
  `(G, H, Decaps_≠c*)`. Every theorem is an exact concrete finite inequality in canonical
  `Game.advantage` (`ℝ≥0`) spelling with no PPT or quantum-circuit runtime certificate.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.McElieceError`: fixed-weight binary error-vector coin space.
* `Cslib.Crypto.Protocols.McEliece.McEliecePK`,
  `Cslib.Crypto.Protocols.McEliece.McElieceSK`: masked generator public and secret key types.
* `Cslib.Crypto.Protocols.McEliece.mcEliecePKE`: explicit-coin finite textbook McEliece PKE over
  `FiniteCode`.
* `Cslib.Crypto.Protocols.McEliece.mcElieceFOScheme`: implicit-rejection `FO-notbot` KEM over
  `mcEliecePKE`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.nonempty_mcElieceError`: canonical weight-`t` error vector
  witnessing `Nonempty (McElieceError n t)` whenever `t ≤ n`.
* `Cslib.Crypto.Protocols.McEliece.deltaCorrect_mcEliecePKE_zero`: exact zero-failure correctness
  (`DeltaCorrect 0`).
* `Cslib.Crypto.Protocols.McEliece.mcEliece_foQrom_advantage_le_semiclassical`: zero-failure
  FO-QROM IND-CCA bound `Adv ≤ 4 · q / √(2^k) + 2 · √(q · foQromFindProb)`.
* `Cslib.Crypto.Protocols.McEliece.mcEliece_foQrom_advantage_le_owCpa`: OW-CPA extraction bridge
  bounding `Adv ≤ 4 · q / √(2^k) + 4 · q · √(FujisakiOkamoto.QROM.foQromOwCpaExtractProb ...)`.
* `Cslib.Crypto.Protocols.McEliece.mcEliecePKE_indCpa_advantage_one`: exact IND-CPA advantage `1`
  attack witness against `mcEliecePKE` for every `k ≥ 1`.

## References

* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], Sections 3.1-3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Crypto.QROM Cslib.Probability _root_.Matrix
open scoped NNReal

/-- Fixed-weight binary error vectors `{e : Fin n → ZMod 2 // hammingNorm e = t}` serving as the
explicit encryption coin space for finite textbook McEliece (and message space for finite
Niederreiter). -/
abbrev McElieceError (n t : ℕ) : Type :=
  {e : Fin n → ZMod 2 // hammingNorm e = t}

/-- Explicit canonical weight-`t` error vector whenever `t ≤ n`, witnessing `Nonempty`. -/
theorem nonempty_mcElieceError {n t : ℕ} (ht : t ≤ n) : Nonempty (McElieceError n t) := by
  refine ⟨⟨fun i => if i.val < t then 1 else 0, ?_⟩⟩
  have hcard : (Finset.univ.filter fun i : Fin n => i.val < t).card = t := by
    have hbij : (Finset.univ.filter fun i : Fin n => i.val < t).card = (Finset.range t).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (by simpa using hi))
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_range.mp hj).trans_le ht⟩,
          by simp [Finset.mem_range.mp hj], rfl⟩)
    simpa using hbij
  have hnorm : hammingNorm (fun i : Fin n => if i.val < t then (1 : ZMod 2) else 0) =
      (Finset.univ.filter fun i : Fin n => i.val < t).card := by
    simp only [hammingNorm]
    congr 1
    ext i
    by_cases hi : i.val < t <;> simp [hi]
  rw [hnorm, hcard]

/-- Public key type for finite McEliece: masked generator matrix `G' : F₂^{k × n}`. -/
abbrev McEliecePK (k n : ℕ) : Type := Matrix (Fin k) (Fin n) (ZMod 2)

/-- Secret key type for finite McEliece: invertible scrambler and coordinate permutation
`(S, P) : GL(k, F₂) × Sₙ`. -/
abbrev McElieceSK (k n : ℕ) : Type := GL (Fin k) (ZMod 2) × Equiv.Perm (Fin n)

/-- Explicit-coin finite textbook McEliece PKE instantiated over `code : FiniteCode k r n`
(`code.t ≤ n`; uncertified fixed-code step tracking `#5293`). Because `mcEliecePKE` is not IND-CPA
secure (`mcEliecePKE_indCpa_advantage_one`), FO-QROM security for `mcElieceFOScheme` reduces
through OW-CPA extraction (`mcEliece_foQrom_advantage_le_owCpa`). -/
@[expose] noncomputable def mcEliecePKE {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) :
    ExplicitCoinPKE (McEliecePK k n) (McElieceSK k n) (Fin k → ZMod 2)
      (McElieceError n code.t) (Fin n → ZMod 2) where
  keyGen :=
    letI : Nonempty (McElieceSK k n) := ⟨(1, 1)⟩
    do
      let sk ← ProbComp.uniform (McElieceSK k n)
      return (mcEliecePubKey sk.1.val code.G sk.2, sk)
  sampleCoins :=
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    ProbComp.uniform (McElieceError n code.t)
  encDet pk m e := mcElieceEncrypt pk m e.val
  dec sk c := mcElieceDecrypt sk.1.val sk.2 code.decode c

/-- Implicit-rejection `FO-notbot` KEM over `mcEliecePKE code ht` with uniform messages
`Fin k → ZMod 2` and uniform shared keys `K`. -/
@[expose] noncomputable def mcElieceFOScheme {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (McEliecePK k n) (McElieceSK k n) (Fin k → ZMod 2)
      (McElieceError n code.t) (Fin n → ZMod 2) K where
  pke := mcEliecePKE code ht
  sampleMsg := ProbComp.uniform (Fin k → ZMod 2)
  sampleKey := ProbComp.uniform K

/-- **Perfect (`δ = 0`) correctness of `mcEliecePKE`**: every supported key pair `(pk, (S, P))`,
message `m`, and fixed-weight error coin `e` decrypts deterministically to `some m`, yielding
`ExplicitCoinPKE.DeltaCorrect 0`. -/
theorem deltaCorrect_mcEliecePKE_zero {k r n : ℕ} (code : FiniteCode k r n) (ht : code.t ≤ n) :
    (mcEliecePKE code ht).DeltaCorrect 0 := by
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect (mcEliecePKE code ht)
    fun pk sk hsupp m e _ => ?_
  dsimp only [mcEliecePKE] at hsupp ⊢
  supp_cases hsupp
  exact mcElieceDecrypt_encrypt ((Matrix.isUnit_iff_isUnit_det sk.1.val).mp sk.1.isUnit)
    code.hdec e.property.le

/-- **Concrete Finite Textbook McEliece FO-QROM IND-CCA Bridge Step (zero decryption-failure loss)**
(after [HofheinzHoevelmannsKiltz2017], [AHU2019]; uncertified fixed-code step, tracking `#5293`):
for any `code : FiniteCode k r n` (`code.t ≤ n`), any `q`-query quantum IND-CCA adversary `A` with
coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 · q / √(2^k) + 2 · √(q · foQromFindProb)` with **zero** `δ`-correctness
penalty. -/
theorem mcEliece_foQrom_advantage_le_semiclassical {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (McElieceError n code.t) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (McEliecePK k n) (Fin k → ZMod 2) (Fin n → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme code ht K) step A)
      (foQromIdealGame (mcElieceFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ k) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (mcElieceFOScheme code ht K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (mcElieceFOScheme code ht K)
    (by simp [mcElieceFOScheme]) (deltaCorrect_mcEliecePKE_zero code ht) step A
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_zero, mul_zero, add_zero] using hbound

/-- **Concrete Finite Textbook McEliece FO-QROM IND-CCA bound via OW-CPA extraction** (`δ = 0`;
after [HofheinzHoevelmannsKiltz2017], [AHU2019]; uncertified fixed-code query-complexity step,
tracking `#5293`): composes `mcEliece_foQrom_advantage_le_semiclassical` with
`FujisakiOkamoto.QROM.foQromFindProb_le_four_mul_owCpaExtractProb` to bound the FO-QROM IND-CCA
advantage of any `q`-query adversary `A` directly by
`4 · q / √(2^k) + 4 · q · √(FujisakiOkamoto.QROM.foQromOwCpaExtractProb ...)` without invoking
IND-CPA security of `mcEliecePKE` (which fails with advantage `1` by
`mcEliecePKE_indCpa_advantage_one`). -/
theorem mcEliece_foQrom_advantage_le_owCpa {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (McElieceError n code.t) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (McEliecePK k n) (Fin k → ZMod 2) (Fin n → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme code ht K) step A)
      (foQromIdealGame (mcElieceFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ k) +
        4 * (A.queryBound : ℝ) *
          Real.sqrt (FujisakiOkamoto.QROM.foQromOwCpaExtractProb
            (mcElieceFOScheme code ht K) step A) := by
  have hfo := mcEliece_foQrom_advantage_le_semiclassical code ht step A
  have how := FujisakiOkamoto.QROM.foQromFindProb_le_four_mul_owCpaExtractProb
    (mcElieceFOScheme code ht K) step A
  have hsqrt :
      2 * Real.sqrt ((A.queryBound : ℝ) * (4 * (A.queryBound : ℝ) *
        FujisakiOkamoto.QROM.foQromOwCpaExtractProb (mcElieceFOScheme code ht K) step A)) =
      4 * (A.queryBound : ℝ) *
        Real.sqrt (FujisakiOkamoto.QROM.foQromOwCpaExtractProb
          (mcElieceFOScheme code ht K) step A) := by
    rw [show (A.queryBound : ℝ) * (4 * (A.queryBound : ℝ) *
          FujisakiOkamoto.QROM.foQromOwCpaExtractProb (mcElieceFOScheme code ht K) step A) =
        (2 * (A.queryBound : ℝ)) ^ 2 *
          FujisakiOkamoto.QROM.foQromOwCpaExtractProb (mcElieceFOScheme code ht K) step A by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  refine hfo.trans ?_
  rw [← hsqrt]
  gcongr

/-- **Finite textbook McEliece IND-CPA attack witness**: for every code dimension `k ≥ 1`
(`0 < k`), `mcEliecePKE code ht` is unconditionally **not** IND-CPA secure. The explicit
deterministic `TwoStage` distinguisher choosing `(0, m₁)` (where `m₁ = Pi.single ⟨0, hk⟩ 1`) and
testing `hammingNorm (c - m₁ ᵥ* pk) = code.t` outputs `true` with probability `1` under `b = true`
and `false` with probability `1` under `b = false` (by `mcElieceDecrypt_encrypt`), achieving exact
`Experiment.advantage = 1`. This confirms that FO-QROM reductions for `mcElieceFOScheme` must use
OW-CPA (`mcEliece_foQrom_advantage_le_owCpa`) rather than IND-CPA of `mcEliecePKE`. -/
theorem mcEliecePKE_indCpa_advantage_one {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) (hk : 0 < k) :
    let m₁ : Fin k → ZMod 2 := Pi.single ⟨0, hk⟩ 1
    let B : TwoStage (McEliecePK k n) (MessagePair (Fin k → ZMod 2))
        (Fin n → ZMod 2) Bool (McEliecePK k n) :=
      { choose pk := pure (⟨0, m₁⟩, pk)
        guess pk c := pure (decide (hammingNorm (c - m₁ ᵥ* pk) = code.t)) }
    Experiment.advantage
      ((mcEliecePKE code ht).toPKE.cpaExperiment (fun _ _ _ => true) B false)
      ((mcEliecePKE code ht).toPKE.cpaExperiment (fun _ _ _ => true) B true) = 1 := by
  intro m₁ B
  have hmne : (0 : Fin k → ZMod 2) ≠ m₁ := fun h => by
    have h0 := congrFun h ⟨0, hk⟩
    simp [m₁] at h0
  have hwt_ne (sk : McElieceSK k n) (e : McElieceError n code.t) :
      let pk := mcEliecePubKey sk.1.val code.G sk.2
      hammingNorm (mcElieceEncrypt pk 0 e.val - m₁ ᵥ* pk) ≠ code.t := by
    intro pk hwt
    have hS : IsUnit sk.1.val.det := (Matrix.isUnit_iff_isUnit_det sk.1.val).mp sk.1.isUnit
    have h0 := mcElieceDecrypt_encrypt (P := sk.2) hS code.hdec e.property.le
      (m := (0 : Fin k → ZMod 2))
    have h1 := mcElieceDecrypt_encrypt (P := sk.2) hS code.hdec hwt.le (m := m₁)
    have hc : mcElieceEncrypt pk m₁ (mcElieceEncrypt pk 0 e.val - m₁ ᵥ* pk) =
        mcElieceEncrypt pk 0 e.val := by
      simp only [mcElieceEncrypt, add_sub_cancel]
    rw [hc, h0] at h1
    exact hmne (Option.some.inj h1)
  have hwt_eq (pk : McEliecePK k n) (e : McElieceError n code.t) :
      hammingNorm (mcElieceEncrypt pk m₁ e.val - m₁ ᵥ* pk) = code.t := by
    simpa only [mcElieceEncrypt, add_sub_cancel_left] using e.property
  refine Game.advantage_eq_one_of_support Bool.false_ne_true (fun b hb => ?_) (fun b hb => ?_)
  · dsimp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      mcEliecePKE, B, MessagePair.select, Bool.cond_false] at hb
    supp_cases hb
    simp [hwt_ne]
  · dsimp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      mcEliecePKE, B, MessagePair.select, Bool.cond_true] at hb
    supp_cases hb
    simp [hwt_eq]

/-! ### Inline full-RHS `< 1` non-vacuity witness -/

private def blockRepG (k : ℕ) : Matrix (Fin k) (Fin (3 * k)) (ZMod 2) :=
  Matrix.of fun i j => if j.val / 3 = i.val then 1 else 0

private def blockRepH (k : ℕ) : Matrix (Fin (2 * k)) (Fin (3 * k)) (ZMod 2) :=
  Matrix.of fun a j =>
    if j.val = 3 * (a.val / 2) ∨ j.val = 3 * (a.val / 2) + 1 + a.val % 2 then 1 else 0

private def blockRepDecode (k : ℕ) (v : Fin (3 * k) → ZMod 2) : Option (Fin k → ZMod 2) :=
  some fun i =>
    let a := v ⟨3 * i.val, by omega⟩
    let b := v ⟨3 * i.val + 1, by omega⟩
    if a = b then a else v ⟨3 * i.val + 2, by omega⟩

private def blockRepSynDecode (k : ℕ) (s : Fin (2 * k) → ZMod 2) : Option (Fin (3 * k) → ZMod 2) :=
  some fun j =>
    let s0 := s ⟨2 * (j.val / 3), by omega⟩
    let s1 := s ⟨2 * (j.val / 3) + 1, by omega⟩
    if j.val % 3 = 0 then (if s0 = 1 ∧ s1 = 1 then 1 else 0)
    else if j.val % 3 = 1 then (if s0 = 1 ∧ s1 = 0 then 1 else 0)
    else (if s0 = 0 ∧ s1 = 1 then 1 else 0)

private theorem sum_blockRepH_row {k : ℕ} (a : Fin (2 * k)) (v : Fin (3 * k) → ZMod 2) :
    ∑ j : Fin (3 * k), blockRepH k a j * v j =
      v ⟨3 * (a.val / 2), by omega⟩ + v ⟨3 * (a.val / 2) + 1 + a.val % 2, by omega⟩ := by
  let j₀ : Fin (3 * k) := ⟨3 * (a.val / 2), by omega⟩
  let j₁ : Fin (3 * k) := ⟨3 * (a.val / 2) + 1 + a.val % 2, by omega⟩
  have hne : j₀ ≠ j₁ := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [j₀, j₁] at hv
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁} : Finset (Fin (3 * k))))]
  · rw [Finset.sum_pair hne]
    simp [blockRepH, j₀, j₁]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h0 : j.val ≠ 3 * (a.val / 2) := fun h => hj.1 (Fin.ext h)
    have h1 : j.val ≠ 3 * (a.val / 2) + 1 + a.val % 2 := fun h => hj.2 (Fin.ext h)
    simp [blockRepH, h0, h1]

private theorem eq_zero_or_eq_zero_of_hammingNorm_le_one {n : ℕ} {e : Fin n → ZMod 2}
    (he : hammingNorm e ≤ 1) {i j : Fin n} (hij : i ≠ j) : e i = 0 ∨ e j = 0 :=
  or_iff_not_imp_left.mpr fun hi => not_not.mp fun hj =>
    hij (Finset.card_le_one.mp he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))

private theorem blockRep_synDecode_bit (e0 e1 e2 : ZMod 2) (r : ℕ)
    (h01 : e0 = 0 ∨ e1 = 0) (h02 : e0 = 0 ∨ e2 = 0) (h12 : e1 = 0 ∨ e2 = 0) :
    (if r = 0 then (if e0 + e1 = 1 ∧ e0 + e2 = 1 then (1 : ZMod 2) else 0)
     else if r = 1 then (if e0 + e1 = 1 ∧ e0 + e2 = 0 then 1 else 0)
     else (if e0 + e1 = 0 ∧ e0 + e2 = 1 then 1 else 0)) =
      if r = 0 then e0 else if r = 1 then e1 else e2 := by
  have h : ∀ (a b c : ZMod 2) (m : Fin 3),
      (a = 0 ∨ b = 0) → (a = 0 ∨ c = 0) → (b = 0 ∨ c = 0) →
      (if m.val = 0 then (if a + b = 1 ∧ a + c = 1 then (1 : ZMod 2) else 0)
       else if m.val = 1 then (if a + b = 1 ∧ a + c = 0 then 1 else 0)
       else (if a + b = 0 ∧ a + c = 1 then 1 else 0)) =
        if m.val = 0 then a else if m.val = 1 then b else c := by decide
  by_cases hr0 : r = 0
  · subst hr0; exact h e0 e1 e2 0 h01 h02 h12
  · by_cases hr1 : r = 1
    · subst hr1; exact h e0 e1 e2 1 h01 h02 h12
    · simpa [hr0, hr1] using h e0 e1 e2 2 h01 h02 h12

private theorem blockRepCode_orth (k : ℕ) : blockRepG k * (blockRepH k)ᵀ = 0 := by
  ext i a
  rw [Matrix.mul_apply]
  have hrow := sum_blockRepH_row a (fun j => blockRepG k i j)
  have hswap : ∑ j : Fin (3 * k), blockRepG k i j * (blockRepH k)ᵀ j a =
      ∑ j : Fin (3 * k), blockRepH k a j * blockRepG k i j :=
    Finset.sum_congr rfl fun j _ => mul_comm ..
  rw [hswap, hrow, Matrix.zero_apply]
  have hdiv : (3 * (a.val / 2) + 1 + a.val % 2) / 3 = a.val / 2 := by omega
  simp only [blockRepG, Matrix.of_apply, Nat.mul_div_right _ (by decide : 0 < 3), hdiv]
  exact CharTwo.add_self_eq_zero _

private theorem blockRepCode_rankH (k : ℕ) : (blockRepH k).rank = 2 * k := by
  let Q : Matrix (Fin (3 * k)) (Fin (2 * k)) (ZMod 2) :=
    Matrix.of fun j b => if j.val = 3 * (b.val / 2) + 1 + b.val % 2 then 1 else 0
  have hHQ : blockRepH k * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, sum_blockRepH_row, Matrix.one_apply]
    have h0 : 3 * (a.val / 2) ≠ 3 * (b.val / 2) + 1 + b.val % 2 := by omega
    have h1 : 3 * (a.val / 2) + 1 + a.val % 2 = 3 * (b.val / 2) + 1 + b.val % 2 ↔ a = b := by
      constructor
      · intro h; exact Fin.ext (by omega)
      · intro h; subst h; rfl
    simp [Q, h0, h1]
  refine le_antisymm ((blockRepH k).rank_le_card_height.trans (by simp)) ?_
  simpa [hHQ, Matrix.rank_one] using Matrix.rank_mul_le_left (blockRepH k) Q

private theorem blockRepCode_hdec (k : ℕ) :
    IsBoundedDecoder (blockRepG k) 1 (blockRepDecode k) := by
  intro m e he
  have hmul (j : Fin (3 * k)) : (Matrix.vecMul m (blockRepG k)) j = m ⟨j.val / 3, by omega⟩ := by
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨j.val / 3, by omega⟩]
    · simp [blockRepG]
    · intro i _ hi
      have hne : j.val / 3 ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [blockRepG, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply congrArg some
  funext i
  let j0 : Fin (3 * k) := ⟨3 * i.val, by omega⟩
  let j1 : Fin (3 * k) := ⟨3 * i.val + 1, by omega⟩
  let j2 : Fin (3 * k) := ⟨3 * i.val + 2, by omega⟩
  have h01 := eq_zero_or_eq_zero_of_hammingNorm_le_one he (i := j0) (j := j1)
    (fun h => by have hv := congrArg Fin.val h; dsimp only [j0, j1] at hv; omega)
  have h02 := eq_zero_or_eq_zero_of_hammingNorm_le_one he (i := j0) (j := j2)
    (fun h => by have hv := congrArg Fin.val h; dsimp only [j0, j2] at hv; omega)
  have h12 := eq_zero_or_eq_zero_of_hammingNorm_le_one he (i := j1) (j := j2)
    (fun h => by have hv := congrArg Fin.val h; dsimp only [j1, j2] at hv; omega)
  have hm0 : (Matrix.vecMul m (blockRepG k)) j0 = m i := by
    simpa [j0, Nat.mul_div_right _ (by decide : 0 < 3)] using hmul j0
  have hm1 : (Matrix.vecMul m (blockRepG k)) j1 = m i := by
    have : (3 * i.val + 1) / 3 = i.val := by omega
    simpa [j1, this] using hmul j1
  have hm2 : (Matrix.vecMul m (blockRepG k)) j2 = m i := by
    have : (3 * i.val + 2) / 3 = i.val := by omega
    simpa [j2, this] using hmul j2
  change (if (m ᵥ* blockRepG k) j0 + e j0 = (m ᵥ* blockRepG k) j1 + e j1
    then (m ᵥ* blockRepG k) j0 + e j0 else (m ᵥ* blockRepG k) j2 + e j2) = m i
  rw [hm0, hm1, hm2]
  rcases h01 with h0 | h1 <;> rcases h02 with h0' | h2 <;> rcases h12 with h1' | h2' <;>
    simp_all

private theorem blockRepCode_hsyn (k : ℕ) :
    IsSyndromeDecoder (blockRepH k) 1 (blockRepSynDecode k) := by
  intro e he
  apply congrArg some
  funext j
  let j0 : Fin (3 * k) := ⟨3 * (j.val / 3), by omega⟩
  let j1 : Fin (3 * k) := ⟨3 * (j.val / 3) + 1, by omega⟩
  let j2 : Fin (3 * k) := ⟨3 * (j.val / 3) + 2, by omega⟩
  have hs0 : Cslib.Code.syndrome (blockRepH k) e ⟨2 * (j.val / 3), by omega⟩ = e j0 + e j1 := by
    rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, sum_blockRepH_row]
    congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [j0, j1] <;> omega
  have hs1 : Cslib.Code.syndrome (blockRepH k) e ⟨2 * (j.val / 3) + 1, by omega⟩ =
      e j0 + e j2 := by
    rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, sum_blockRepH_row]
    congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [j0, j2] <;> omega
  have h01 := eq_zero_or_eq_zero_of_hammingNorm_le_one he (i := j0) (j := j1)
    (fun h => by have hv := congrArg Fin.val h; dsimp only [j0, j1] at hv; omega)
  have h02 := eq_zero_or_eq_zero_of_hammingNorm_le_one he (i := j0) (j := j2)
    (fun h => by have hv := congrArg Fin.val h; dsimp only [j0, j2] at hv; omega)
  have h12 := eq_zero_or_eq_zero_of_hammingNorm_le_one he (i := j1) (j := j2)
    (fun h => by have hv := congrArg Fin.val h; dsimp only [j1, j2] at hv; omega)
  dsimp only
  rw [hs0, hs1, blockRep_synDecode_bit (e j0) (e j1) (e j2) (j.val % 3) h01 h02 h12]
  have hmod : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · rw [ite_eq_left hm]; exact congrArg e (Fin.ext (by dsimp only [j0]; omega))
  · rw [ite_eq_right (by omega), ite_eq_left hm]
    exact congrArg e (Fin.ext (by dsimp only [j1]; omega))
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg e (Fin.ext (by dsimp only [j2]; omega))

private def blockRepCode (k : ℕ) : FiniteCode k (2 * k) (3 * k) where
  G := blockRepG k
  H := blockRepH k
  t := 1
  decode := blockRepDecode k
  synDecode := blockRepSynDecode k
  orth := blockRepCode_orth k
  rankH := blockRepCode_rankH k
  dim_add := by omega
  hdec := blockRepCode_hdec k
  hsyn := blockRepCode_hsyn k

private noncomputable def respMcElieceBoolEquivZMod (n t : ℕ) :
    FOQromResp (McElieceError n t) Bool ≃
      ZMod (Fintype.card (FOQromResp (McElieceError n t) Bool)) :=
  letI : Nonempty (FOQromResp (McElieceError n t) Bool) := ⟨.respH false⟩
  letI : NeZero (Fintype.card (FOQromResp (McElieceError n t) Bool)) :=
    ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin (FOQromResp (McElieceError n t) Bool)).trans
    (ZMod.finEquiv (Fintype.card (FOQromResp (McElieceError n t) Bool))).toEquiv

private noncomputable local instance (n t : ℕ) :
    AddGroup (FOQromResp (McElieceError n t) Bool) :=
  letI : Nonempty (FOQromResp (McElieceError n t) Bool) := ⟨.respH false⟩
  letI : NeZero (Fintype.card (FOQromResp (McElieceError n t) Bool)) :=
    ⟨Fintype.card_ne_zero⟩
  Equiv.addGroup (respMcElieceBoolEquivZMod n t)

private theorem advantage_foQrom_hashH_zero {PK SK M R CT : Type}
    [Fintype M] [Nonempty M] [Fintype CT] [DecidableEq M] [DecidableEq CT]
    [Fintype R] [DecidableEq R] [AddGroup (FOQromResp R Bool)]
    (S : Scheme PK SK M R CT Bool) (m₀ : M)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M)
    (hkey : ProbComp.eval S.sampleKey = PMF.uniformOfFintype Bool) :
    let A : FOQromAdversary PK M CT (FOQromResp R Bool) Unit Bool :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH m₀ ch.ct, (0 : FOQromResp R Bool), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch => {(FOQromQuery.hashH m₀ ch.ct, FOQromResp.respH ch.key, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) =
      (2 * (Fintype.card M : ℝ))⁻¹ := by
  intro A
  have hpeel {α : Type} (p : PMF α) (f : α → Game) (c : ℝ) (hc : 0 ≤ c)
      (hf : ∀ a, (f a true).toReal = c) : ((p.bind f) true).toReal = c := by
    have hconst : ∀ a, f a true = ENNReal.ofReal c := fun a => by
      rw [← hf a, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp only [PMF.bind_apply, hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      ENNReal.toReal_ofReal hc]
  have hstep (ch : KEM.Challenge PK CT Bool) (O : FOQromQuery M CT → FOQromResp R Bool) :
      (fixedOracleGame addStep (A.alg ch) (A.norm_init ch).le O (A.acc ch) true).toReal =
        if O (FOQromQuery.hashH m₀ ch.ct) = FOQromResp.respH ch.key then 1 else 0 := by
    simp only [← Game.coe_succProbability, fixedOracleGame, succProbability_stateQromGame,
      QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
      valueOracle_addStep_ket, zero_add, measureProb, Finset.sum_singleton, ket_apply,
      Prod.mk.injEq, true_and, and_true, eq_comm]
    split_ifs <;> simp
  have hpair (m : M) (c : CT) (hm : m ≠ m₀) :
      ∑ H : M × CT → Bool, (PMF.uniformOfFintype (M × CT → Bool) H).toReal *
        (if H (m₀, c) = H (m, c) then (1 : ℝ) else 0) = 1 / 2 := by
    have hupd := (congrArg (fun p : PMF Bool => (p true).toReal)
      ((Cslib.Probability.PMF.bind_uniformOfFintype_update (m₀, c)
        (fun H : M × CT → Bool => PMF.pure (decide (H (m₀, c) = H (m, c))))).trans
        (PMF.bind_comm ..))).trans (hpeel _ _ (1 / 2) (by positivity) fun H => by
          simp [Function.update_self, Function.update_of_ne (show (m, c) ≠ (m₀, c) by simp [hm]),
            PMF.pure_apply, Cslib.Probability.PMF.uniformOfFintype_apply, eq_comm (a := true)])
    simpa only [Cslib.Probability.PMF.bind_apply_toReal, PMF.pure_apply, eq_comm (a := true),
      decide_eq_true_eq, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
      using hupd
  have hreal : (Game.succProbability (foQromRealGame S addStep A) : ℝ) =
      1 / 2 + (2 * (Fintype.card M : ℝ))⁻¹ := by
    rw [Game.coe_succProbability]
    refine hpeel _ _ _ (by positivity) fun ⟨pk, dk⟩ => hpeel _ _ _ (by positivity) fun G => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Probability.PMF.bind_apply_toReal, hstep,
      foRealOracle, FOQromResp.respH.injEq, hmsg, Scheme.keyTable, hkey,
      Cslib.Probability.PMF.pi_uniformOfFintype, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
      one_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ m₀),
      Finset.sum_congr (g := fun m => (PMF.uniformOfFintype M m).toReal * (1 / 2)) rfl fun m hm =>
        by simp_rw [mul_left_comm (PMF.uniformOfFintype (M × CT → Bool) _).toReal, ← Finset.mul_sum,
          hpair m _ (Finset.ne_of_mem_erase hm)]]
    simp only [↓reduceIte, mul_one, ← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ m₀),
      Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    ring
  have hideal : (Game.succProbability (foQromIdealGame S addStep A) : ℝ) = 1 / 2 := by
    rw [Game.coe_succProbability]
    refine hpeel _ _ _ (by positivity) fun ⟨pk, dk⟩ => hpeel _ _ _ (by positivity) fun G =>
      hpeel _ _ _ (by positivity) fun H => hpeel _ _ _ (by positivity) fun mStar => ?_
    simp only [↓reduceIte, Cslib.Probability.PMF.bind_apply_toReal, hstep, foRealOracle,
      FOQromResp.respH.injEq, hkey, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
    norm_num
  rw [Game.coe_advantage, hreal, hideal, add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- Inline `q = 1` `addStep` non-vacuity witness on the `[24, 8, 3]` binary code `blockRepCode 8`
(`k = 8, t = 1, 2^k = 256`): for a `1`-query adversary querying `FOQromQuery.hashH 0 ch.ct` via
`step := addStep` on `V = FOQromResp (McElieceError 24 code.t) Bool` and testing `respH ch.key`,
the real/ideal `Game.advantage` is strictly positive (`1 / 512 > 0`), both `foQromFindProb` and
`foQromOwCpaExtractProb` equal `1 / 256 > 0`, the semi-classical bound RHS equals `3 / 8 < 1`, the
OW-CPA extraction bound RHS equals `1 / 2 < 1`, and `mcEliecePKE_indCpa_advantage_one`
simultaneously exhibits IND-CPA advantage `1` on the same code. -/
private example :
    let code : FiniteCode 8 16 24 := blockRepCode 8
    have ht : code.t ≤ 24 := by decide
    let S := mcElieceFOScheme code ht Bool
    let A : FOQromAdversary (McEliecePK 8 24) (Fin 8 → ZMod 2) (Fin 24 → ZMod 2)
        (FOQromResp (McElieceError 24 code.t) Bool) Unit Bool :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH (0 : Fin 8 → ZMod 2) ch.ct,
              (0 : FOQromResp (McElieceError 24 code.t) Bool), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch =>
          {(FOQromQuery.hashH (0 : Fin 8 → ZMod 2) ch.ct, FOQromResp.respH ch.key, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    let rhsSC :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (8 : ℕ)) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S addStep A)
    let rhsOW :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (8 : ℕ)) +
        4 * (A.queryBound : ℝ) * Real.sqrt (foQromOwCpaExtractProb S addStep A)
    (0 < (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) ∧
      (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) =
        (512 : ℝ)⁻¹) ∧
    ((Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) ≤ rhsSC ∧
      rhsSC = 3 / 8 ∧ rhsSC < 1) ∧
    ((Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) ≤ rhsOW ∧
      rhsOW = 1 / 2 ∧ rhsOW < 1) ∧
    foQromOwCpaExtractProb S addStep A = (256 : ℝ)⁻¹ ∧
    (let m₁ : Fin 8 → ZMod 2 := Pi.single ⟨0, by decide⟩ 1
     let B : TwoStage (McEliecePK 8 24) (MessagePair (Fin 8 → ZMod 2))
         (Fin 24 → ZMod 2) Bool (McEliecePK 8 24) :=
       { choose pk := pure (⟨0, m₁⟩, pk)
         guess pk c := pure (decide (hammingNorm (c - m₁ ᵥ* pk) = code.t)) }
     Experiment.advantage
       ((mcEliecePKE code ht).toPKE.cpaExperiment (fun _ _ _ => true) B false)
       ((mcEliecePKE code ht).toPKE.cpaExperiment (fun _ _ _ => true) B true) = 1) := by
  intro code ht S A rhsSC rhsOW
  have hadv : (Game.advantage (foQromRealGame S addStep A) (foQromIdealGame S addStep A) : ℝ) =
      (512 : ℝ)⁻¹ := by
    have h := advantage_foQrom_hashH_zero S 0 (by simp [S, mcElieceFOScheme])
      (by simp [S, mcElieceFOScheme])
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    exact h.trans (by norm_num)
  have hproj (c : Fin 24 → ZMod 2) (m : Fin 8 → ZMod 2) :
      ‖setQueryProj (foTargetSet (CT := Fin 24 → ZMod 2) m)
        (ket (FOQromQuery.hashH (0 : Fin 8 → ZMod 2) c,
          (0 : FOQromResp (McElieceError 24 code.t) Bool), ()))‖ ^ 2 =
      if m = 0 then (1 : ℝ) else 0 := by
    rw [norm_sq_setQueryProj_eq_measureProb, measureProb_ket]
    simp [eq_comm]
  have hsum_zero : ∑ m : Fin 8 → ZMod 2,
      (ProbComp.eval S.sampleMsg m).toReal * (if m = 0 then (1 : ℝ) else 0) = (256 : ℝ)⁻¹ := by
    simp [S, mcElieceFOScheme, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hfind : foQromFindProb S addStep A = (256 : ℝ)⁻¹ := by
    simp only [foQromFindProb, foQromKeylessFindProbAt, semiClassicalFindProb, A, Finset.range_one,
      Finset.sum_singleton, runPunctured, LinearIsometry.id_apply, hproj, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul, hsum_zero]
  have how : foQromOwCpaExtractProb S addStep A = (256 : ℝ)⁻¹ := by
    simp only [foQromOwCpaExtractProb, extractProb, A, one_ne_zero, ↓reduceIte, Nat.cast_one,
      inv_one, one_mul, Finset.range_one, Finset.sum_singleton, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, hproj, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
      hsum_zero]
  have h16 : Real.sqrt (256 : ℝ) = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhsSC : rhsSC = 3 / 8 := by norm_num [rhsSC, A, hfind, h16]
  have hrhsOW : rhsOW = 1 / 2 := by norm_num [rhsOW, A, how, h16]
  exact ⟨⟨by norm_num [hadv], hadv⟩,
    ⟨mcEliece_foQrom_advantage_le_semiclassical code ht addStep A, hrhsSC, by norm_num [hrhsSC]⟩,
    ⟨mcEliece_foQrom_advantage_le_owCpa code ht addStep A, hrhsOW, by norm_num [hrhsOW]⟩, how,
    mcEliecePKE_indCpa_advantage_one code ht (by decide)⟩

end Cslib.Crypto.Protocols.McEliece
