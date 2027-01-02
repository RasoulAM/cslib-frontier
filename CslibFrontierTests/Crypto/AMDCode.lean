/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.AMDCode
import CslibFrontier.Crypto.Protocols.SecretSharing.AMD
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Subsingleton
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for AMD Codes and Cheater-Detecting / Robust Secret Sharing

Concrete non-vacuity, regime (`δ < 1`), tightness, weakened-hypothesis (`|I| + t < n`), and negative
boundary witnesses for `CslibFrontier.Crypto.Primitives.AMDCode` and
`CslibFrontier.Crypto.Protocols.SecretSharing.AMD`, using ordinary module imports (no `import all`).
-/

set_option linter.privateModule false

open scoped ENNReal
open Cslib.Probability.PMF
open Cslib.Crypto.Primitives.AMDCode
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.AMD
open Cslib.Circuits

private lemma div_lt_one_nat {a b : ℕ} (hb : 0 < b) (hab : a < b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hb.ne')) (Or.inl (ENNReal.natCast_ne_top b))]
  simpa using (Nat.cast_lt (α := ℝ≥0∞)).mpr hab

/-- Non-vacuity and non-trivial regime: over `ZMod 5`, `cdfpwCubicAMD` achieves strong AMD error
at most `2 / 5 < 1`. -/
example :
    (cdfpwCubicAMD (ZMod 5)).toAMDCode.IsStrongAMD ((2 : ℝ≥0∞) / 5) ∧
      ((2 : ℝ≥0∞) / 5) < 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (cdfpwCubicAMD_isStrongAMDNonBot (F := ZMod 5) (by decide)).isStrongAMD
  exact ⟨by simpa [ZMod.card] using h,
    div_lt_one_nat (a := 2) (b := 5) (by decide) (by decide)⟩

/-- Exact tightness over `ZMod 5`: for `s = 1` and `Δ = (1, 1, 2)`, exactly `2` of the `5`
randomness values escape detection, matching the upper bound `2 / 5`. -/
example :
    (Finset.univ.filter fun x : ZMod 5 =>
      (cdfpwCubicAMD (ZMod 5)).tag (1 + 1) (x + 1) =
        (cdfpwCubicAMD (ZMod 5)).tag 1 x + 2).card = 2 := by
  decide

/-- Negative characteristic boundary: over `ZMod 3` where `(3 : ZMod 3) = 0`, `cdfpwCubicAMD`
fails `IsStrongAMDNonBot δ` for every `δ < 1` because `(x + 1)^3 + 0 = x^3 + 1` for all `x`. -/
example {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ (cdfpwCubicAMD (ZMod 3)).toAMDCode.IsStrongAMDNonBot δ := by
  intro h
  have hbound := (SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff _ _).mp h
    (0 : ZMod 3) 0 1 1 (by decide)
  have huniv :
      {x : ZMod 3 | (cdfpwCubicAMD (ZMod 3)).tag (0 + 0) (x + 1) =
        (cdfpwCubicAMD (ZMod 3)).tag 0 x + 1} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases x <;> decide
  rw [huniv] at hbound
  simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe] at hbound
  exact not_le_of_gt hδ hbound

/-- Weak-vs-strong separation over `ZMod 5` with `1 / 5 < 1`. -/
example :
    (weakQuadraticAMD (ZMod 5)).toAMDCode.IsWeakAMD ((1 : ℝ≥0∞) / 5) ∧
      ¬ (weakQuadraticAMD (ZMod 5)).toAMDCode.IsStrongAMD ((1 : ℝ≥0∞) / 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by simpa [ZMod.card] using weakQuadraticAMD_isWeakAMD (ZMod 5) (by decide),
    not_isStrongAMD_weakQuadraticAMD (ZMod 5) (by simp)⟩

/-- Negative characteristic-2 boundary for `weakQuadraticAMD`: over `ZMod 2` (`(2 : ZMod 2) = 0`),
`(s + 1)^2 = s^2 + 1` for every `s`, so `weakQuadraticAMD (ZMod 2)` fails `IsWeakAMD δ` for every
`δ < 1`. -/
example {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ (weakQuadraticAMD (ZMod 2)).toAMDCode.IsWeakAMD δ := by
  intro h
  have hunit : uniformOfFintype Unit = PMF.pure () := eq_of_subsingleton _ _
  have hbound := h (1, (), 1)
  have hmap :
      ((uniformOfFintype (ZMod 2)).bind fun s =>
          ((weakQuadraticAMD (ZMod 2)).toAMDCode.encode s).map fun c => (s, c)) =
        (uniformOfFintype (ZMod 2)).map fun s => (s, (s, (), s ^ 2)) := by
    simp only [SystematicAMDCode.toAMDCode_encode, weakQuadraticAMD, hunit,
      PMF.map, Function.comp_def, PMF.pure_bind]
  rw [hmap, PMF.toOuterMeasure_map_apply] at hbound
  have huniv :
      (fun s : ZMod 2 => (s, (s, (), s ^ 2))) ⁻¹'
        {sc | (weakQuadraticAMD (ZMod 2)).toAMDCode.decode (sc.2 + (1, (), 1)) ≠ none ∧
          (weakQuadraticAMD (ZMod 2)).toAMDCode.decode (sc.2 + (1, (), 1)) ≠ some sc.1} =
        Set.univ := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      SystematicAMDCode.toAMDCode_decode, SystematicAMDCode.decode, weakQuadraticAMD]
    fin_cases s <;> decide
  rw [huniv] at hbound
  simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe] at hbound
  exact not_le_of_gt hδ hbound

/-- Binary extension field `GF(8) = GaloisField 2 3` (characteristic `2`): `cdfpwCubicAMD`
achieves strict non-`⊥` tamper-detection error at most `2 / 8 = 1 / 4 < 1`. -/
example [Fintype (GaloisField 2 3)] [DecidableEq (GaloisField 2 3)] :
    (cdfpwCubicAMD (GaloisField 2 3)).toAMDCode.IsStrongAMDNonBot ((1 : ℝ≥0∞) / 4) := by
  have h3 : (3 : GaloisField 2 3) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : GaloisField 2 3) = 0 := by exact_mod_cast h
    have hdvd := (CharP.cast_eq_zero_iff (GaloisField 2 3) 2 3).mp h'
    omega
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]
    norm_num
  have h := cdfpwCubicAMD_isStrongAMDNonBot h3
  rw [hcard] at h
  refine h.mono (le_of_eq ?_)
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- `d = 0` boundary: `cdfpwAMD (ZMod 5) 0` achieves strict non-`⊥` error at most `1 / 5 < 1`. -/
example : (cdfpwAMD (ZMod 5) 0).toAMDCode.IsStrongAMDNonBot ((1 : ℝ≥0∞) / 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwAMD_isStrongAMDNonBot (F := ZMod 5) 0 (by decide)

private def zmod5ThreePartyParams : Shamir.Params (ZMod 5) (Fin 3) :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  { threshold := 1
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 5)
    point_injective := by decide
    point_nonzero := by decide }

/-- Cheater-detecting Shamir + `cdfpwVecAMD` over `ZMod 5` (`n = 3, t = 1, d = 1`): forgery
probability at most `2 / 5 < 1`. -/
example (I : Finset (Fin 3)) (hI : I.card ≤ 1) (s : Fin 1 → ZMod 5)
    (adv : (I → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5) → PMF (I → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ((cdfpwVecAMD (ZMod 5) 1 |>.encode s).bind fun c =>
      (uniformOfFintype ((Fin 1 ⊕ Unit ⊕ Unit) →
        Shamir.Randomness zmod5ThreePartyParams)).bind fun r =>
          (adv (fun j : I => shamirVecShare zmod5ThreePartyParams r c j.val)).map fun v' =>
            shamirAMDReconstruct zmod5ThreePartyParams (cdfpwVecAMD (ZMod 5) 1) Finset.univ
              (fun i => tamperShares I (shamirVecShare zmod5ThreePartyParams r c) v'
                i.val)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ (2 : ℝ≥0∞) / 5 := by
  have hchar : ((1 + 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hA : Shamir.authorized zmod5ThreePartyParams Finset.univ := by
    simp [Shamir.authorized, zmod5ThreePartyParams]
  have h := shamirCdfpwAMD_cheaterDetecting zmod5ThreePartyParams 1 hchar hA hI s adv
  simpa [ZMod.card] using h

/-- Honest-majority robust Shamir + `cdfpwVecAMD` over `ZMod 5` (`n = 3, t = 1, d = 1`):
`robustShamirCdfpw_security_sharp` yields failure probability `≤ (3 - 1) * (2 / 5) = 4 / 5 < 1`. -/
example (I : Finset (Fin 3)) (hI : I.card ≤ 1) (s : Fin 1 → ZMod 5)
    (adv : (I → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5) → PMF (I → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (tamperedShamirAMDDist zmod5ThreePartyParams (cdfpwVecAMD (ZMod 5) 1) I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique zmod5ThreePartyParams
        (cdfpwVecAMD (ZMod 5) 1) σ ≠ some s} ≤ (4 : ℝ≥0∞) / 5 := by
  have hchar : ((1 + 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2t : 2 * zmod5ThreePartyParams.threshold < Fintype.card (Fin 3) := by decide
  have h := robustShamirCdfpw_security_sharp zmod5ThreePartyParams 1 hchar h2t hI s adv
  have hcalc :
      (((Fintype.card (Fin 3)).choose (zmod5ThreePartyParams.threshold + 1) -
        (Fintype.card (Fin 3) - zmod5ThreePartyParams.threshold).choose
          (zmod5ThreePartyParams.threshold + 1) : ℕ) : ℝ≥0∞) *
        (((1 + 1 : ℕ) : ℝ≥0∞) / Fintype.card (ZMod 5)) = (4 : ℝ≥0∞) / 5 := by
    have hc : (Fintype.card (Fin 3)).choose (zmod5ThreePartyParams.threshold + 1) -
        (Fintype.card (Fin 3) - zmod5ThreePartyParams.threshold).choose
          (zmod5ThreePartyParams.threshold + 1) = 2 := by decide
    rw [hc, ZMod.card 5]
    norm_num
    rw [← mul_div_assoc]
    norm_num
  exact h.trans_eq hcalc

/-- Empty-coalition boundary (`I = ∅`): `robustShamir_security_exact` collapses to `0`. -/
example (s : Fin 1 → ZMod 5)
    (adv : ((∅ : Finset (Fin 3)) → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5) →
      PMF ((∅ : Finset (Fin 3)) → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (tamperedShamirAMDDist zmod5ThreePartyParams (cdfpwVecAMD (ZMod 5) 1) ∅ s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique zmod5ThreePartyParams
        (cdfpwVecAMD (ZMod 5) 1) σ ≠ some s} = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hI : (∅ : Finset (Fin 3)).card ≤ zmod5ThreePartyParams.threshold := by decide
  have hHon : (∅ : Finset (Fin 3)).card + zmod5ThreePartyParams.threshold <
      Fintype.card (Fin 3) := by decide
  have h := robustShamir_security_exact zmod5ThreePartyParams (cdfpwVecAMD (ZMod 5) 1)
    (cdfpwVecAMD_isStrongAMDNonBot 1 (by decide)).isStrongAMD hI hHon s adv
  simpa using h

private def zmod5FourPartyParams : Shamir.Params (ZMod 5) (Fin 4) :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  { threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 5)
    point_injective := by decide
    point_nonzero := by decide }

/-- Beyond `2t < n` (`n = 4, t = 2, |I| = 1`): `|I| + t = 3 < 4` suffices for both
`robustShamir_wrong_secret_immune` and `robustShamir_security_exact`. -/
example (s : Fin 1 → ZMod 5)
    (adv : (({0} : Finset (Fin 4)) → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5) →
      PMF (({0} : Finset (Fin 4)) → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ 2 * zmod5FourPartyParams.threshold < Fintype.card (Fin 4) ∧
      (∀ σ ∈ (tamperedShamirAMDDist zmod5FourPartyParams (cdfpwVecAMD (ZMod 5) 1)
          {0} s adv).support,
        robustShamirReconstructUnique zmod5FourPartyParams (cdfpwVecAMD (ZMod 5) 1) σ = none ∨
          robustShamirReconstructUnique zmod5FourPartyParams
            (cdfpwVecAMD (ZMod 5) 1) σ = some s) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hHon : ({0} : Finset (Fin 4)).card + zmod5FourPartyParams.threshold <
      Fintype.card (Fin 4) := by decide
  exact ⟨by decide, fun σ hσ =>
    robustShamir_wrong_secret_immune zmod5FourPartyParams (cdfpwVecAMD (ZMod 5) 1)
      hHon s adv hσ⟩

private def zmod5TwoPartyParams : Shamir.Params (ZMod 5) (Fin 2) :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  { threshold := 1
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 5)
    point_injective := by decide
    point_nonzero := by decide }

/-- Negative honest-majority boundary (`n = 2, t = 1`, where `¬ |I| + t < n` for `I = {0}`):
tampering party `0`'s tag coordinate in the all-zero sharing causes the unique `2`-subset to reject,
so `robustShamirReconstructUnique` returns `none`. -/
example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let c := cdfpwCoordEquiv (ZMod 5) 1 (0, 0, 0)
    let r : (Fin 1 ⊕ Unit ⊕ Unit) → Shamir.Randomness zmod5TwoPartyParams := 0
    let forged : ({0} : Finset (Fin 2)) → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5 :=
      fun _ k => match k with | .inr (.inr ()) => 1 | _ => 0
    ¬ 2 * zmod5TwoPartyParams.threshold < Fintype.card (Fin 2) ∧
      robustShamirReconstructUnique zmod5TwoPartyParams (cdfpwVecAMD (ZMod 5) 1)
        (tamperShares {0} (shamirVecShare zmod5TwoPartyParams r c) forged) = none := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, ?_⟩
  let c := cdfpwCoordEquiv (ZMod 5) 1 (0, 0, 0)
  let r : (Fin 1 ⊕ Unit ⊕ Unit) → Shamir.Randomness zmod5TwoPartyParams := 0
  let forged : ({0} : Finset (Fin 2)) → (Fin 1 ⊕ Unit ⊕ Unit) → ZMod 5 :=
    fun _ k => match k with | .inr (.inr ()) => 1 | _ => 0
  let σ := tamperShares {0} (shamirVecShare zmod5TwoPartyParams r c) forged
  cases hrec : robustShamirReconstructUnique zmod5TwoPartyParams (cdfpwVecAMD (ZMod 5) 1) σ with
  | none => rfl
  | some s' =>
    exfalso
    have hsing := (robustShamirReconstructUnique_eq_some_iff _ _ _ _).mp hrec
    rcases (hsing ▸ Set.mem_singleton_self s' : s' ∈ candidateSecrets _ _ σ) with ⟨B, hB, hdec⟩
    obtain rfl : B = Finset.univ :=
      Finset.eq_univ_of_card B
        (by simpa [zmod5TwoPartyParams] using (Finset.mem_powersetCard.mp hB).2)
    have hcoord0 : ∀ k : Fin 1 ⊕ Unit ⊕ Unit, k ≠ .inr (.inr ()) →
        shamirVecReconstruct zmod5TwoPartyParams Finset.univ (fun i => σ i.val) k = 0 := by
      intro k hk
      have hfun : (fun i : (Finset.univ : Finset (Fin 2)) => σ i.val k) =
          fun i => Shamir.share zmod5TwoPartyParams 0 0 i.val := by
        ext i
        rcases k with j | (⟨⟩ | ⟨⟩)
        · fin_cases i <;> simp [σ, tamperShares, shamirVecShare, forged, c, r]
        · fin_cases i <;> simp [σ, tamperShares, shamirVecShare, forged, c, r]
        · exact (hk rfl).elim
      simpa [shamirVecReconstruct, hfun] using Shamir.reconstruct_share_eq_secret
        zmod5TwoPartyParams 0 0 (by simp [Shamir.authorized, zmod5TwoPartyParams])
    have htag : shamirVecReconstruct zmod5TwoPartyParams Finset.univ
        (fun i => σ i.val) (.inr (.inr ())) ≠ 0 := by
      have hfun : (fun i : (Finset.univ : Finset (Fin 2)) => σ i.val (.inr (.inr ()))) =
          Pi.single ⟨0, Finset.mem_univ 0⟩ 1 := by
        ext i
        fin_cases i
        · simp [σ, tamperShares, forged]
        · simp [σ, shamirVecShare, c, r]
      rw [shamirVecReconstruct, hfun, Shamir.reconstruct, Shamir.Polynomial.reconstruct_single]
      simpa using Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
        (x := fun i : (Finset.univ : Finset (Fin 2)) => zmod5TwoPartyParams.point i.val)
        (fun i j hij => Subtype.ext (zmod5TwoPartyParams.point_injective hij))
        (fun i => zmod5TwoPartyParams.point_nonzero i.val)
        ⟨0, Finset.mem_univ 0⟩
    simp only [shamirAMDReconstruct, cdfpwVecAMD_decode, cdfpwCoordEquiv_symm_apply,
      SystematicAMDCode.decode, cdfpwAMD, cdfpwTag] at hdec
    simp [hcoord0 (.inr (.inl ())) (by simp), htag] at hdec

/-- `2`-out-of-`2` monotone span program over `ZMod 5` with rows `(1, 1)` and `(0, -1)`. -/
private def zmod5TwoOfTwoMSP : MonotoneSpanProgram (ZMod 5) (Fin 2) where
  tailDim := 1
  rowDim := fun _ => 1
  matrix
    | 0 => !![1, 1]
    | 1 => !![0, -1]

section MSPTest

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem zmod5TwoOfTwoMSP_accepts_univ : zmod5TwoOfTwoMSP.Accepts Finset.univ := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun _ => ![1], ?_⟩
  ext j
  fin_cases j <;> decide

private theorem zmod5TwoOfTwoMSP_not_accepts_zero : ¬ zmod5TwoOfTwoMSP.Accepts {0} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector zmod5TwoOfTwoMSP ![1, -1] rfl ?_
  intro i hi
  fin_cases i <;> first | exact absurd hi (by decide) | decide

/-- Non-vacuity of `mspAMD_cheaterDetecting` (`2`-of-`2` MSP over `ZMod 5`, deterministic
adversary wrapped via `PMF.pure`): forgery probability at most `2 / 5 < 1`. -/
example (s : Fin 1 → ZMod 5)
    (adv : ((i : ({0} : Finset (Fin 2))) → (Fin 1 ⊕ Unit ⊕ Unit) →
        LinearShare zmod5TwoOfTwoMSP i.val) →
      ((i : ({0} : Finset (Fin 2))) → (Fin 1 ⊕ Unit ⊕ Unit) →
        LinearShare zmod5TwoOfTwoMSP i.val)) :
    (((cdfpwVecAMD (ZMod 5) 1).encode s).bind fun c =>
      (uniformOfFintype ((Fin 1 ⊕ Unit ⊕ Unit) → LinearKey zmod5TwoOfTwoMSP)).map fun r =>
        mspAMDReconstruct zmod5TwoOfTwoMSP (cdfpwVecAMD (ZMod 5) 1) Finset.univ
          (fun i => tamperShares {0} (mspVecShare zmod5TwoOfTwoMSP r c)
            (adv (fun j => mspVecShare zmod5TwoOfTwoMSP r c j.val)) i.val)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ (2 : ℝ≥0∞) / 5 := by
  have h := mspAMD_cheaterDetecting zmod5TwoOfTwoMSP (cdfpwVecAMD (ZMod 5) 1)
    (cdfpwVecAMD_isStrongAMDNonBot 1 (by decide)).isStrongAMD
    zmod5TwoOfTwoMSP_accepts_univ zmod5TwoOfTwoMSP_not_accepts_zero s
    (fun v => PMF.pure (adv v))
  rw [ZMod.card 5] at h
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind, Nat.reduceAdd, Nat.cast_ofNat] using h

end MSPTest

/-- Non-vacuity of `accessSchemeAMD_cheaterDetecting` on the `2`-of-`2` additive `AccessScheme`
over `ZMod 5 × ZMod 5 × ZMod 5` with uniform pads (`A = {0, 1}`, `I = {0}`): forgery probability
at most `2 / 5 < 1`. -/
example (s : ZMod 5)
    (adv : ((i : ({0} : Finset (Fin 2))) → ZMod 5 × ZMod 5 × ZMod 5) →
      PMF ((i : ({0} : Finset (Fin 2))) → ZMod 5 × ZMod 5 × ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let sch := additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)
    (((cdfpwCubicAMD (ZMod 5)).toAMDCode.encode s).bind fun c =>
      (uniformOfFintype (Fin 1 → ZMod 5 × ZMod 5 × ZMod 5)).bind fun k =>
        (adv (sch.view {0} k c)).map fun v' =>
          (cdfpwCubicAMD (ZMod 5)).toAMDCode.decode
            (sch.reconstruct Finset.univ
              (fun i => tamperShares {0} (sch.share k c) v' i.val))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ (2 : ℝ≥0∞) / 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let sch := additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)
  have hA : sch.access.authorized Finset.univ := by simp [sch]
  have hI : ¬ sch.access.authorized {0} := by
    simp only [sch, additiveUniformAccessScheme_access, additiveAccessStructure_authorized_iff]
    decide
  have hadd : ∀ v₁ v₂ : (i : (Finset.univ : Finset (Fin 2))) → ZMod 5 × ZMod 5 × ZMod 5,
      sch.reconstruct Finset.univ (v₁ + v₂) =
        sch.reconstruct Finset.univ v₁ + sch.reconstruct Finset.univ v₂ := by
    intro v₁ v₂
    simp only [sch, additiveUniformAccessScheme, AccessScheme.monoSources, additiveAccessScheme,
      additiveReconstruct, Finset.mem_univ, implies_true, ↓reduceDIte, Pi.add_apply,
      Finset.sum_add_distrib]
  have h := accessSchemeAMD_cheaterDetecting sch (cdfpwCubicAMD (ZMod 5)).toAMDCode
    (cdfpwCubicAMD_isStrongAMDNonBot (by decide)).isStrongAMD
    (P := uniformOfFintype (Fin 1 → ZMod 5 × ZMod 5 × ZMod 5)) rfl hA hI hadd s adv
  rwa [ZMod.card 5] at h
