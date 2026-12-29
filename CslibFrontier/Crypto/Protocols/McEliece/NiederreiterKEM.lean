/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
public import CslibFrontier.Crypto.Protocols.McEliece.Goppa.FiniteCode
public import CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Semi-Classical FO-QROM IND-CCA and OW-CPA Bridge Steps for Finite Niederreiter (`δ = 0`)

This module records a **concrete finite, uncertified query-complexity bridge step** wrapping any
fixed dual binary code package `code : FiniteCode k r n` (`code.t ≤ n`) into the deterministic
zero-failure Niederreiter `ExplicitCoinPKE` (`e ↦ H' *ᵥ e` over `McElieceError n code.t`) and
applying the semi-classical O2H `FO-notbot` QROM IND-CCA bound from
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`, after
[HofheinzHoevelmannsKiltz2017] and [AHU2019]:

1. **Exact message-space cardinality (`card_mcElieceError`)**: `Fintype.card (McElieceError n t) =
   n.choose t` (via `Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow`).
2. **Deterministic Niederreiter `ExplicitCoinPKE` and `δ = 0` correctness (`niederreiterPKE`,
   `niederreiterFOScheme`, `deltaCorrect_niederreiterPKE_zero`)**: every supported masked key pair
   `(M * H * P, (M, P))` and fixed-weight error `e : McElieceError n code.t` decrypts
   deterministically to `some e` via `niederreiterDecrypt_isSyndromeDecoder`, giving
   `ExplicitCoinPKE.DeltaCorrect 0`.
3. **Concrete finite FO-QROM IND-CCA and OW-CPA extraction bridge steps
   (`niederreiter_foQrom_advantage_le_semiclassical`, `niederreiter_foQrom_advantage_le_owCpa`,
   `goppaNiederreiterFOScheme`, `goppaNiederreiter_foQrom_advantage_le_semiclassical`,
   `goppaNiederreiter_foQrom_advantage_le_owCpa`)**: applies
   `FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical` with `δ = 0`, yielding
   `Adv^{FO-QROM}(A) ≤ 4 * q / √(n.choose t) + 2 * √(q * foQromFindProb)` with zero
   decryption-failure penalty, composes it with
   `FujisakiOkamoto.QROM.foQromFindProb_le_four_mul_owCpaExtractProb` to reduce FO-QROM IND-CCA
   advantage directly to the unpunctured keyless OW-CPA extraction probability
   `FujisakiOkamoto.QROM.foQromOwCpaExtractProb`
   (`4 * q / √(n.choose t) + 4 * q * √(foQromOwCpaExtractProb ...)`), and instantiates both bounds
   directly on any binary irreducible Goppa code `(L, g)` over a perfect characteristic-`2` field.
4. **Defensive attack witnesses (`niederreiter_unmasked_inversion`,
   `niederreiterPKE_indCpa_advantage_one`)**: an unmasked parity-check matrix `pk = code.H` is
   deterministically inverted by `code.synDecode` on every weight-`t` error, and deterministic
   `niederreiterPKE` has IND-CPA advantage `1` whenever two distinct weight-`t` errors exist
   (confirming that FO-QROM reductions for `niederreiterFOScheme` must proceed through OW-CPA
   extraction rather than IND-CPA security of `niederreiterPKE`).

## Scope and model notes

* **Intermediate uncertified bridge step** (tracking `#5293`, `#4987`, `#5280`): as in
  `CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA`, `niederreiterPKE` masks a fixed
  `FiniteCode` with `(M, P)` rather than sampling a fresh secret Goppa code per key; `A` is a
  query-bounded sequential unitary QROM algorithm with no quantum-circuit or PPT runtime
  certificate; and no asymptotic syndrome-decoding or Goppa-indistinguishability hardness
  assumption is invoked. Because `niederreiterPKE` is deterministic (`Coins = Unit`), it is
  unconditionally not IND-CPA secure (`niederreiterPKE_indCpa_advantage_one`), so FO-QROM
  reductions proceed via OW-CPA extraction (`niederreiter_foQrom_advantage_le_owCpa`).

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.NiederreiterPK`, `.NiederreiterSK`: masked parity-check public
  and secret key types.
* `Cslib.Crypto.Protocols.McEliece.niederreiterPKE`: deterministic explicit-coin Niederreiter PKE.
* `Cslib.Crypto.Protocols.McEliece.niederreiterFOScheme`: implicit-rejection `FO-notbot` KEM over
  `niederreiterPKE`.
* `Cslib.Crypto.Protocols.McEliece.goppaNiederreiterFOScheme`: `niederreiterFOScheme` instantiated
  directly from any binary irreducible Goppa code `(L, g)`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.card_mcElieceError`:
  `Fintype.card (McElieceError n t) = n.choose t`.
* `Cslib.Crypto.Protocols.McEliece.deltaCorrect_niederreiterPKE_zero`: exact `DeltaCorrect 0`.
* `Cslib.Crypto.Protocols.McEliece.niederreiter_foQrom_advantage_le_semiclassical`: concrete finite
  zero-failure FO-QROM IND-CCA bridge step
  `Adv ≤ 4 * q / √(n.choose code.t) + 2 * √(q * foQromFindProb)`.
* `Cslib.Crypto.Protocols.McEliece.niederreiter_foQrom_advantage_le_owCpa`: OW-CPA extraction
  bridge bounding
  `Adv ≤ 4 * q / √(n.choose code.t) + 4 * q * √(FujisakiOkamoto.QROM.foQromOwCpaExtractProb ...)`.
* `Cslib.Crypto.Protocols.McEliece.goppaNiederreiter_foQrom_advantage_le_semiclassical`,
  `.goppaNiederreiter_foQrom_advantage_le_owCpa`: concrete finite binary irreducible Goppa
  Niederreiter FO-QROM semi-classical and OW-CPA bridge steps.
* `Cslib.Crypto.Protocols.McEliece.niederreiter_unmasked_inversion`,
  `.niederreiterPKE_indCpa_advantage_one`: unmasked-syndrome and deterministic-PKE attack witnesses.

## References

* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], Sections 3.1-3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Crypto.QROM Cslib.Probability
open Cslib.Crypto.Protocols.McEliece.Goppa
open scoped NNReal

/-! ### 1. Exact cardinality of fixed-weight binary error vectors -/

/-- The message space `McElieceError n t` has exact cardinality `n.choose t`. -/
@[simp]
theorem card_mcElieceError (n t : ℕ) : Fintype.card (McElieceError n t) = n.choose t := by
  have h := Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow
    (β := fun _ : Fin n => ZMod 2) (q := 2) (fun _ => ZMod.card 2) 0 t
  simp only [hammingDist_zero_left, Fintype.card_fin, Nat.add_one_sub_one, one_pow, mul_one] at h
  rw [Fintype.card_subtype, h]

/-! ### 2. Deterministic Niederreiter `ExplicitCoinPKE` and `FO-notbot` KEM -/

/-- Public key type for finite Niederreiter: masked parity-check matrix `H' : F₂^{r × n}`. -/
abbrev NiederreiterPK (r n : ℕ) : Type := Matrix (Fin r) (Fin n) (ZMod 2)

/-- Secret key type for finite Niederreiter: invertible syndrome scrambler and coordinate
permutation `(M, P) : GL(r, F₂) × Sₙ`. -/
abbrev NiederreiterSK (r n : ℕ) : Type := GL (Fin r) (ZMod 2) × Equiv.Perm (Fin n)

/-- Deterministic explicit-coin Niederreiter PKE over `code : FiniteCode k r n`
(uncertified fixed-code step tracking `#5293`). Encryption maps a fixed-weight error vector
`e : McElieceError n code.t` deterministically to its syndrome `Cslib.Code.syndrome pk e.val`, and
decryption verifies exact weight `code.t`. Because `niederreiterPKE` is deterministic and not
IND-CPA secure (`niederreiterPKE_indCpa_advantage_one`), FO-QROM security for
`niederreiterFOScheme` reduces through OW-CPA extraction
(`niederreiter_foQrom_advantage_le_owCpa`). -/
@[expose] noncomputable def niederreiterPKE {k r n : ℕ} (code : FiniteCode k r n) :
    ExplicitCoinPKE (NiederreiterPK r n) (NiederreiterSK r n) (McElieceError n code.t)
      Unit (Fin r → ZMod 2) where
  keyGen :=
    letI : Nonempty (NiederreiterSK r n) := ⟨(1, 1)⟩
    do
      let sk ← ProbComp.uniform (NiederreiterSK r n)
      return (niederreiterPubKey sk.fst.val code.H sk.snd, sk)
  sampleCoins := pure ()
  encDet pk e _ := Cslib.Code.syndrome pk e.val
  dec sk s :=
    (niederreiterDecrypt sk.fst.val sk.snd code.synDecode s).bind fun e =>
      if h : hammingNorm e = code.t then some ⟨e, h⟩ else none

/-- Implicit-rejection `FO-notbot` KEM over `niederreiterPKE code` with uniform weight-`t`
messages `McElieceError n code.t` and uniform shared keys `K`. -/
@[expose] noncomputable def niederreiterFOScheme {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (NiederreiterPK r n) (NiederreiterSK r n) (McElieceError n code.t)
      Unit (Fin r → ZMod 2) K where
  pke := niederreiterPKE code
  sampleMsg :=
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    ProbComp.uniform (McElieceError n code.t)
  sampleKey := ProbComp.uniform K

/-- Perfect (`δ = 0`) correctness of `niederreiterPKE`: every supported masked parity-check key
pair `(M * H * P, (M, P))` and weight-`t` plaintext `e` decrypts deterministically to `some e`,
giving `ExplicitCoinPKE.DeltaCorrect 0`. -/
theorem deltaCorrect_niederreiterPKE_zero {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) :
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    (niederreiterPKE code).DeltaCorrect 0 := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect (niederreiterPKE code)
    fun pk sk hsupp e _ _ => ?_
  dsimp only [niederreiterPKE] at hsupp ⊢
  supp_cases hsupp
  have hM : IsUnit sk.fst.val.det := (Matrix.isUnit_iff_isUnit_det sk.fst.val).mp sk.fst.isUnit
  have hdec := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e.val e.property.le
  rw [hdec, Option.bind_some, dite_eq_left e.property]

/-- Concrete finite Niederreiter FO-QROM IND-CCA bridge step (zero decryption-failure loss;
uncertified fixed-code query-complexity step, after [HofheinzHoevelmannsKiltz2017] and [AHU2019];
tracking `#5293`): for any `code : FiniteCode k r n` (`code.t ≤ n`), any `q`-query quantum
IND-CCA adversary `A` with coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 * q / √(n.choose code.t) + 2 * √(q * foQromFindProb)`. -/
theorem niederreiter_foQrom_advantage_le_semiclassical {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK r n) (McElieceError n code.t) (Fin r → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (niederreiterFOScheme code ht K) step A)
      (foQromIdealGame (niederreiterFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose code.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (niederreiterFOScheme code ht K) step A) := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  have hbound := advantage_foQrom_le_semiclassical (niederreiterFOScheme code ht K)
    (by simp only [niederreiterFOScheme, ProbComp.eval_uniform])
    (deltaCorrect_niederreiterPKE_zero code ht) step A
  simpa only [card_mcElieceError, Real.sqrt_zero, mul_zero, add_zero] using hbound

/-- **Concrete Finite Niederreiter FO-QROM IND-CCA bound via OW-CPA extraction** (`δ = 0`;
after [HofheinzHoevelmannsKiltz2017], [AHU2019]; uncertified fixed-code query-complexity step,
tracking `#5293`): composes `niederreiter_foQrom_advantage_le_semiclassical` with
`FujisakiOkamoto.QROM.foQromFindProb_le_four_mul_owCpaExtractProb` to bound the FO-QROM IND-CCA
advantage of any `q`-query adversary `A` directly by
`4 * q / √(n.choose code.t) + 4 * q * √(FujisakiOkamoto.QROM.foQromOwCpaExtractProb ...)` without
invoking IND-CPA security of `niederreiterPKE` (which fails with advantage `1` by
`niederreiterPKE_indCpa_advantage_one`). -/
theorem niederreiter_foQrom_advantage_le_owCpa {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK r n) (McElieceError n code.t) (Fin r → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (niederreiterFOScheme code ht K) step A)
      (foQromIdealGame (niederreiterFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose code.t : ℝ) +
        4 * (A.queryBound : ℝ) *
          Real.sqrt (FujisakiOkamoto.QROM.foQromOwCpaExtractProb
            (niederreiterFOScheme code ht K) step A) := by
  have hfo := niederreiter_foQrom_advantage_le_semiclassical code ht step A
  have how := FujisakiOkamoto.QROM.foQromFindProb_le_four_mul_owCpaExtractProb
    (niederreiterFOScheme code ht K) step A
  set P := FujisakiOkamoto.QROM.foQromOwCpaExtractProb (niederreiterFOScheme code ht K) step A
  have hstep : 2 * Real.sqrt ((A.queryBound : ℝ) *
        foQromFindProb (niederreiterFOScheme code ht K) step A) ≤
      4 * (A.queryBound : ℝ) * Real.sqrt P := by
    calc 2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (niederreiterFOScheme code ht K) step A)
        ≤ 2 * Real.sqrt ((A.queryBound : ℝ) * (4 * (A.queryBound : ℝ) * P)) := by gcongr
      _ = 2 * Real.sqrt ((2 * (A.queryBound : ℝ)) ^ 2 * P) := by
            congr 2
            ring
      _ = 2 * (2 * (A.queryBound : ℝ) * Real.sqrt P) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ = 4 * (A.queryBound : ℝ) * Real.sqrt P := by ring
  linarith

/-! ### 3. Binary irreducible Goppa instantiation -/

/-- Implicit-rejection `FO-notbot` Niederreiter KEM instantiated directly from a binary
irreducible Goppa code `(L, g)` over a perfect characteristic-`2` field `F`. -/
@[expose] noncomputable def goppaNiederreiterFOScheme {F : Type*} [Field F] [PerfectField F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (NiederreiterPK (goppaCodim P) n) (NiederreiterSK (goppaCodim P) n)
      (McElieceError n P.poly.natDegree) Unit (Fin (goppaCodim P) → ZMod 2) K :=
  niederreiterFOScheme (goppaFiniteCodeOfIrreducible P hirr) ht K

/-- Concrete finite binary irreducible Goppa Niederreiter FO-QROM IND-CCA bridge step (`δ = 0`;
uncertified fixed-code query-complexity step, tracking `#5293`): every binary irreducible Goppa
code `(L, g)` over a perfect characteristic-`2` field yields a zero-failure `FO-notbot` KEM
satisfying the semi-classical QROM bound. -/
theorem goppaNiederreiter_foQrom_advantage_le_semiclassical {F : Type*} [Field F] [PerfectField F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK (goppaCodim P) n) (McElieceError n P.poly.natDegree)
      (Fin (goppaCodim P) → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (goppaNiederreiterFOScheme P hirr ht K) step A)
      (foQromIdealGame (goppaNiederreiterFOScheme P hirr ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose P.poly.natDegree : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (goppaNiederreiterFOScheme P hirr ht K) step A) :=
  niederreiter_foQrom_advantage_le_semiclassical (goppaFiniteCodeOfIrreducible P hirr) ht step A

/-- Concrete finite binary irreducible Goppa Niederreiter FO-QROM IND-CCA bound via OW-CPA
extraction (`δ = 0`; uncertified fixed-code query-complexity step, tracking `#5293`): every
binary irreducible Goppa code `(L, g)` over a perfect characteristic-`2` field yields a
zero-failure `FO-notbot` KEM whose FO-QROM IND-CCA advantage is bounded directly by
`4 * q / √(n.choose P.poly.natDegree) + 4 * q * √(FujisakiOkamoto.QROM.foQromOwCpaExtractProb ...)`
without assuming IND-CPA security of `niederreiterPKE`. -/
theorem goppaNiederreiter_foQrom_advantage_le_owCpa {F : Type*} [Field F] [PerfectField F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK (goppaCodim P) n) (McElieceError n P.poly.natDegree)
      (Fin (goppaCodim P) → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (goppaNiederreiterFOScheme P hirr ht K) step A)
      (foQromIdealGame (goppaNiederreiterFOScheme P hirr ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose P.poly.natDegree : ℝ) +
        4 * (A.queryBound : ℝ) *
          Real.sqrt (FujisakiOkamoto.QROM.foQromOwCpaExtractProb
            (goppaNiederreiterFOScheme P hirr ht K) step A) :=
  niederreiter_foQrom_advantage_le_owCpa (goppaFiniteCodeOfIrreducible P hirr) ht step A

/-! ### 4. Defensive attack witnesses (unmasked syndrome & deterministic PKE) -/

/-- **Defensive unmasked-syndrome attack witness**: if the parity-check matrix is published without
scrambling or permutation (`M = 1, P = 1`), `code.synDecode` deterministically recovers every
weight-`t` plaintext `e` from its public syndrome `Cslib.Code.syndrome code.H e.val`. -/
theorem niederreiter_unmasked_inversion {k r n : ℕ} (code : FiniteCode k r n)
    (e : McElieceError n code.t) :
    code.synDecode (Cslib.Code.syndrome (niederreiterPubKey 1 code.H 1) e.val) = some e.val := by
  have hpub : niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H 1 = code.H := by
    simp [niederreiterPubKey]
  rw [hpub]
  exact code.hsyn e.val e.property.le

/-- **Defensive deterministic-PKE IND-CPA attack witness**: because `niederreiterPKE code` encrypts
deterministically (`Coins = Unit`) and `Cslib.Code.syndrome pk` is injective on weight-`t` errors
for every supported key `(pk, sk)`, any two distinct messages `e₀ ≠ e₁` are distinguished in the
IND-CPA experiment with exact `Experiment.advantage = 1`. This confirms that FO-QROM reductions
for `niederreiterFOScheme` must use OW-CPA extraction (`niederreiter_foQrom_advantage_le_owCpa`)
rather than IND-CPA of `niederreiterPKE`. -/
theorem niederreiterPKE_indCpa_advantage_one {k r n : ℕ} (code : FiniteCode k r n)
    (e₀ e₁ : McElieceError n code.t) (hne : e₀ ≠ e₁) :
    let B : TwoStage (NiederreiterPK r n) (MessagePair (McElieceError n code.t))
        (Fin r → ZMod 2) Bool (NiederreiterPK r n) :=
      { choose pk := pure (⟨e₀, e₁⟩, pk)
        guess pk s := pure (decide (s = Cslib.Code.syndrome pk e₁.val)) }
    Experiment.advantage
      ((niederreiterPKE code).toPKE.cpaExperiment (fun _ _ _ => true) B false)
      ((niederreiterPKE code).toPKE.cpaExperiment (fun _ _ _ => true) B true) = 1 := by
  intro B
  have hsyn_ne : ∀ sk : NiederreiterSK r n,
      Cslib.Code.syndrome (niederreiterPubKey sk.fst.val code.H sk.snd) e₀.val ≠
        Cslib.Code.syndrome (niederreiterPubKey sk.fst.val code.H sk.snd) e₁.val := by
    intro sk h
    apply hne
    have hM : IsUnit sk.fst.val.det := (Matrix.isUnit_iff_isUnit_det sk.fst.val).mp sk.fst.isUnit
    have h0 := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e₀.val
      e₀.property.le
    have h1 := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e₁.val
      e₁.property.le
    rw [h] at h0
    exact Subtype.ext (Option.some.inj (h0.symm.trans h1))
  refine Game.advantage_eq_one_of_support Bool.false_ne_true ?_ ?_ <;>
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      niederreiterPKE, B, MessagePair.select, cond_eq_ite, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, hsyn_ne, decide_false, decide_true,
      forall_exists_index, and_imp, imp_self, implies_true]

/-! ### 5. Inline full-RHS `< 1` non-vacuity witness -/

private def repG9 : Matrix (Fin 1) (Fin 9) (ZMod 2) :=
  Matrix.of fun _ _ => 1

private def repH9 : Matrix (Fin 8) (Fin 9) (ZMod 2) :=
  Matrix.of fun a j => if j = 0 ∨ j = a.succ then 1 else 0

private def repDecode9 (v : Fin 9 → ZMod 2) : Option (Fin 1 → ZMod 2) :=
  some (if hammingNorm v ≤ 4 then 0 else fun _ => 1)

private def repSynDecode9 (s : Fin 8 → ZMod 2) : Option (Fin 9 → ZMod 2) :=
  let e₀ : Fin 9 → ZMod 2 := Fin.cases 0 s
  some (if hammingNorm e₀ ≤ 4 then e₀ else (fun _ => 1) + e₀)

private theorem hammingNorm_one_add {n : ℕ} (v : Fin n → ZMod 2) :
    hammingNorm ((fun _ => (1 : ZMod 2)) + v) + hammingNorm v = n := by
  have hne : ∀ x : ZMod 2, (1 + x ≠ 0) ↔ ¬ (x ≠ 0) := by decide
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => v i ≠ 0)
  rw [add_comm]
  simpa only [hammingNorm, Pi.add_apply, hne, Finset.card_univ, Fintype.card_fin] using h

private theorem sum_repH9_row (a : Fin 8) (v : Fin 9 → ZMod 2) :
    ∑ j : Fin 9, repH9 a j * v j = v 0 + v a.succ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({0, a.succ} : Finset (Fin 9)))]
  · rw [Finset.sum_pair (Fin.succ_ne_zero a).symm]
    simp [repH9]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [repH9, hj.1, hj.2]

private theorem repCode9_orth : repG9 * repH9.transpose = 0 := by
  ext i a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hswap : ∑ j : Fin 9, repG9 i j * repH9.transpose j a =
      ∑ j : Fin 9, repH9 a j * repG9 i j :=
    Finset.sum_congr rfl fun j _ => mul_comm ..
  rw [hswap, sum_repH9_row]
  simp only [repG9, Matrix.of_apply]
  exact CharTwo.add_self_eq_zero 1

private theorem repCode9_rankH : repH9.rank = 8 := by
  let Q : Matrix (Fin 9) (Fin 8) (ZMod 2) :=
    Matrix.of fun j b => if j = b.succ then 1 else 0
  have hHQ : repH9 * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, sum_repH9_row, Matrix.one_apply]
    simp [Q, (Fin.succ_ne_zero b).symm, Fin.succ_inj]
  refine le_antisymm (repH9.rank_le_card_height.trans (by simp)) ?_
  simpa [hHQ, Matrix.rank_one] using Matrix.rank_mul_le_left repH9 Q

private theorem repCode9_hdec : IsBoundedDecoder repG9 4 repDecode9 := by
  intro m e he
  have hmul : Matrix.vecMul m repG9 = fun _ => m 0 := by
    ext j
    simp [Matrix.vecMul, dotProduct, repG9]
  rw [repDecode9, hmul]
  apply congrArg some
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (m 0) with hm | hm
  · have hm0 : m = 0 := by
      ext i
      fin_cases i
      exact hm
    rw [hm, hm0]
    change (if hammingNorm (0 + e) ≤ 4 then 0 else fun _ => 1) = 0
    rw [zero_add, ite_eq_left he]
  · have hm1 : m = fun _ => 1 := by
      ext i
      fin_cases i
      exact hm
    have hcomp := hammingNorm_one_add e
    have hgt : ¬ hammingNorm ((fun _ => (1 : ZMod 2)) + e) ≤ 4 := by omega
    rw [hm, hm1, ite_eq_right hgt]

private theorem repCode9_hsyn : IsSyndromeDecoder repH9 4 repSynDecode9 := by
  intro e he
  have hcand : Fin.cases (0 : ZMod 2) (Cslib.Code.syndrome repH9 e) =
      (fun _ => e 0) + e := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [CharTwo.add_self_eq_zero]
    · intro a
      simp only [Fin.cases_succ, Pi.add_apply, Cslib.Code.syndrome_eq, Matrix.mulVec,
        dotProduct, sum_repH9_row]
  rw [repSynDecode9]
  dsimp only
  rw [hcand]
  apply congrArg some
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e 0) with h0 | h1
  · have hz : ((fun _ : Fin 9 => e 0) + e) = e := by
      ext j
      simp [h0]
    rw [hz, ite_eq_left he]
  · have ho : (fun _ : Fin 9 => e 0) = fun _ => 1 := funext fun _ => h1
    have hcomp := hammingNorm_one_add e
    have hgt : ¬ hammingNorm ((fun _ => (1 : ZMod 2)) + e) ≤ 4 := by omega
    rw [ho, ite_eq_right hgt]
    ext j
    simp [← add_assoc, CharTwo.add_self_eq_zero]

private def repCode9 : FiniteCode 1 8 9 where
  G := repG9
  H := repH9
  t := 4
  decode := repDecode9
  synDecode := repSynDecode9
  orth := repCode9_orth
  rankH := repCode9_rankH
  dim_add := rfl
  hdec := repCode9_hdec
  hsyn := repCode9_hsyn

/-- Inline `q = 1` full-RHS `< 1` non-vacuity witness on the `[9, 1, 9]` binary repetition code
`repCode9` (`k = 1, r = 8, n = 9, t = 4`, `9.choose 4 = 126`): for a `1`-query adversary querying
`FOQromQuery.hashG e₀`, both `foQromFindProb` and `foQromOwCpaExtractProb` equal `126⁻¹ > 0`, the
semi-classical bound RHS equals `6 / √126 < 1`, the OW-CPA extraction bound RHS equals
`8 / √126 < 1`, and `niederreiterPKE_indCpa_advantage_one` simultaneously exhibits IND-CPA
advantage `1` on the same code. -/
private example :
    let e₀ : McElieceError 9 repCode9.t := ⟨fun i => if i.val < 4 then 1 else 0, by decide⟩
    let e₁ : McElieceError 9 repCode9.t := ⟨fun i => if 5 ≤ i.val then 1 else 0, by decide⟩
    let S := niederreiterFOScheme repCode9 (by decide) Bool
    let step : FOQromResp Unit Bool → (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (NiederreiterPK 8 9) (McElieceError 9 repCode9.t) (Fin 8 → ZMod 2)
        Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.hashG e₀, (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => {(FOQromQuery.hashG e₀, (), ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    let rhsSC :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((9 : ℕ).choose repCode9.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A)
    let rhsOW :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((9 : ℕ).choose repCode9.t : ℝ) +
        4 * (A.queryBound : ℝ) * Real.sqrt (foQromOwCpaExtractProb S step A)
    ((Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤ rhsSC ∧
      rhsSC = 6 / Real.sqrt 126 ∧ rhsSC < 1) ∧
    ((Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤ rhsOW ∧
      rhsOW = 8 / Real.sqrt 126 ∧ rhsOW < 1) ∧
    foQromOwCpaExtractProb S step A = (126 : ℝ)⁻¹ ∧
    (let B : TwoStage (NiederreiterPK 8 9) (MessagePair (McElieceError 9 repCode9.t))
         (Fin 8 → ZMod 2) Bool (NiederreiterPK 8 9) :=
       { choose pk := pure (⟨e₀, e₁⟩, pk)
         guess pk s := pure (decide (s = Cslib.Code.syndrome pk e₁.val)) }
     Experiment.advantage
       ((niederreiterPKE repCode9).toPKE.cpaExperiment (fun _ _ _ => true) B false)
       ((niederreiterPKE repCode9).toPKE.cpaExperiment (fun _ _ _ => true) B true) = 1) := by
  intro e₀ e₁ S step A rhsSC rhsOW
  have hproj (e : McElieceError 9 repCode9.t) :
      ‖setQueryProj (foTargetSet (CT := Fin 8 → ZMod 2) e)
        (ket (FOQromQuery.hashG e₀, (), ()))‖ ^ 2 =
      if e = e₀ then (1 : ℝ) else 0 := by
    rw [norm_sq_setQueryProj_eq_measureProb, measureProb_ket]
    simp [eq_comm]
  have hsc (ch) (O) (e : McElieceError 9 repCode9.t) :
      semiClassicalFindProb step (A.alg ch) O (foTargetSet e) =
        if e = e₀ then (1 : ℝ) else 0 := by
    simp only [semiClassicalFindProb, A, Finset.range_one, Finset.sum_singleton, runPunctured,
      LinearIsometry.id_apply, hproj]
  have hext (ch) (O) (e : McElieceError 9 repCode9.t) :
      extractProb step (A.alg ch) O (foTargetSet e) = if e = e₀ then (1 : ℝ) else 0 := by
    simp only [extractProb, A, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul,
      Finset.range_one, Finset.sum_singleton, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, hproj]
  have hchoose : (9 : ℕ).choose repCode9.t = 126 := by decide
  have hsum_e₀ :
      ∑ e : McElieceError 9 repCode9.t,
        (ProbComp.eval S.sampleMsg e).toReal * (if e = e₀ then (1 : ℝ) else 0) = (126 : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single e₀ (fun _ _ he => by simp [he])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [S, niederreiterFOScheme, Cslib.Probability.PMF.uniformOfFintype_apply, hchoose]
  have hfind : foQromFindProb S step A = (126 : ℝ)⁻¹ := by
    unfold foQromFindProb foQromKeylessFindProbAt
    simp_rw [hsc, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, hsum_e₀]
  have how : foQromOwCpaExtractProb S step A = (126 : ℝ)⁻¹ := by
    unfold foQromOwCpaExtractProb
    simp_rw [hext, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, hsum_e₀]
  have hrhsSC : rhsSC = 6 / Real.sqrt 126 := by
    simp only [rhsSC, A, hfind, hchoose, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul,
      Real.sqrt_inv]
    ring
  have hrhsOW : rhsOW = 8 / Real.sqrt 126 := by
    simp only [rhsOW, A, how, hchoose, Nat.cast_one, Nat.cast_ofNat, mul_one, Real.sqrt_inv]
    ring
  have hltSC : 6 / Real.sqrt 126 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [show (6 : ℝ) = Real.sqrt (6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hltOW : 8 / Real.sqrt 126 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨⟨niederreiter_foQrom_advantage_le_semiclassical repCode9 (by decide) step A, hrhsSC,
      hrhsSC ▸ hltSC⟩,
    ⟨niederreiter_foQrom_advantage_le_owCpa repCode9 (by decide) step A, hrhsOW, hrhsOW ▸ hltOW⟩,
    how, niederreiterPKE_indCpa_advantage_one repCode9 e₀ e₁ (by decide)⟩

end Cslib.Crypto.Protocols.McEliece
