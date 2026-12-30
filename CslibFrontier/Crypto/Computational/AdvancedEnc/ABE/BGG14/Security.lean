/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.Reduction

import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# BGG+14 KP-ABE Static Selective Security from `SubExpPrimeDecisionLWE`

This module completes the static (non-adaptive) selective multi-key IND-CPA security proof for the
BGG+14 Key-Policy Attribute-Based Encryption scheme
(`CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Construction.lean`) from
`PrimeLWE.SubExpPrimeDecisionLWE`, establishing:
* Explicit-exponent and schedule-uniform sub-exponential De Morgan circuit indistinguishability
  (`staticSelectiveINDCPA_subExpWithExp_of_subExpPrimeDecisionLWE`,
  `staticSelectiveINDCPA_uniform_subExpWithExp_of_subExpPrimeDecisionLWE`),
* Sub-exponential De Morgan circuit indistinguishability
  (`staticSelectiveINDCPA_subExp_of_subExpPrimeDecisionLWE`),
* Nonuniform PPT indistinguishability under only negligible statistical error
  (`staticSelectiveINDCPA_nonuniform_of_subExpPrimeDecisionLWE`), and
* Uniform strict-PPT computational indistinguishability under only negligible statistical error
  (`staticSelectiveINDCPA_computational_of_subExpPrimeDecisionLWE`).

The concrete 5-hop statistical bound (`staticSelectiveINDCPA_concrete_stat_closeTo`) and ideal
message hiding (`hybrid6_false_eq_true`) live in
`CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Hybrids.lean`; the transcript length
bounds and LWE hop (`subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE`) live in
`CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Reduction.lean`.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BGG14.selectiveEnsemble`: encoded bitstring ensemble of
  `selectiveViewReal` for a security-parameter schedule with non-adaptively fixed challenge
  attribute and policy-circuit list.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.staticSelectiveINDCPA_subExpWithExp_of_subExpPrimeDecisionLWE`,
  `staticSelectiveINDCPA_uniform_subExpWithExp_of_subExpPrimeDecisionLWE`:
  explicit-exponent and schedule-uniform sub-exponential De Morgan circuit static selective
  multi-key IND-CPA security steps lifting a single-query (`Q = 1`) statistical bound at `dStat`
  across all polynomially bounded queried circuit lists.
* `Cslib.Crypto.AdvancedEnc.BGG14.staticSelectiveINDCPA_subExp_of_subExpPrimeDecisionLWE`:
  sub-exponential De Morgan circuit static selective multi-key IND-CPA security from
  `PrimeLWE.SubExpPrimeDecisionLWE` when `bgg14StatErr` decays sub-exponentially.
* `Cslib.Crypto.AdvancedEnc.BGG14.staticSelectiveINDCPA_nonuniform_of_subExpPrimeDecisionLWE`:
  nonuniform PPT static selective multi-key IND-CPA security from
  `PrimeLWE.SubExpPrimeDecisionLWE` requiring only `Negligible` `bgg14StatErr`.
* `Cslib.Crypto.AdvancedEnc.BGG14.staticSelectiveINDCPA_computational_of_subExpPrimeDecisionLWE`:
  uniform strict-PPT static selective multi-key IND-CPA security requiring only `Negligible`
  `bgg14StatErr`.

## Scope

* Proves static (non-adaptive) selective multi-key IND-CPA security where both the challenge
  attribute `x^*` and the entire queried list of depth-`<= D` circuits (each satisfying
  `C(x^*) = false`) are fixed prior to `setup`. This model is strictly weaker than
  adaptive-`KeyGen` selective IND-CPA (where key queries may depend on `mpk` and earlier secret
  keys).

## References

* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan,
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
  (EUROCRYPT 2014; bibliographic background; exact section/lemma locators are not audited here).
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customary Sections 5.2 and 5.4; exact paper locators are not
  audited here).
* Builds natively on `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Hybrids.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Reduction.lean`,
  `CslibFrontier/Crypto/Computational/LWE/SubExp.lean`,
  `CslibFrontier/Crypto/Computational/SubExp/CloseToHybrid.lean` (Samuel Schlesinger), and
  `CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean` (Samuel Schlesinger, Olivia Daniels) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0, commit
  `f2029186ac5cd2e15adf7808db57d4a43da22c89`).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra Cslib.Probability
open Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Cslib.ForMathlib.ZLattice
open Turing.MultiTapeTM Filter
open scoped ENNReal NNReal
open scoped BGG14Params SelectiveView

/-- Encoded bitstring ensemble of `selectiveViewReal` for a security-parameter schedule where both
`xStar κ` and `circuits κ` are fixed non-adaptively before `setup`. -/
@[expose] noncomputable def selectiveEnsemble (P : ℕ → BGG14Params)
    (sampleNoise : (κ : ℕ) → ProbComp (ZMod (P κ).modulus))
    (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
    (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1))
    (msg : Bool) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (selectiveViewReal (P κ) (sampleNoise κ) (xStar κ) (circuits κ) msg)).map
    SelectiveView.enc

private theorem nonuniformlyIndistinguishable_of_closeTo_negligible
    {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (X κ) (Y κ) (ε κ)) (hneg : Negligible ε) :
    NonuniformlyIndistinguishable X Y :=
  fun advice _ test _ => negligible_of_le hneg fun κ => by
    simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
      Game.advantage_bind_le_of_closeTo (hclose κ) fun w => ProbComp.eval (test ((κ, advice κ), w))

section StaticSelectiveSecurity

variable (P : ℕ → BGG14Params) [∀ κ, Fact (Nat.Prime (P κ).modulus)]
  (noise : PrimeLWE.BoundedPrimeNoise fun κ => (P κ).modulus)
  (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
  (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1))
  (hP_poly : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
  (hC_poly : PolynomiallyBounded fun κ =>
    (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
  (hC_valid : ∀ κ, ∀ C ∈ circuits κ,
    C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false)
  {εG : ℕ → ℝ} (hreg : ∀ κ, BGG14GaussianRegime (P κ) (εG κ))

include hP_poly hC_poly hC_valid hreg

private theorem staticSelectiveINDCPA_subExpWithExp_of_stat_bound
    {dLWE : ℕ} {wIn : ℕ → ℕ} (hwIn : PolynomiallyBounded wIn)
    (hLWE : SubExpCircuitIndistinguishableWithExp dLWE wIn
      (PrimeLWE.realEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus) noise.law)
      (PrimeLWE.uniformEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus)))
    {dStat : ℕ} (hdStat : 0 < dStat)
    (hstat : ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ dStat ≤ κ →
      bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ) ≤
        ((2 : ℝ≥0) ^ m)⁻¹) :
    SubExpCircuitIndistinguishableWithExp (max dStat (dLWE + 1) + 2)
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (selectiveEnsemble P noise.sample xStar circuits false)
      (selectiveEnsemble P noise.sample xStar circuits true) := by
  have hstat_hop (msg : Bool) :
      SubExpCircuitIndistinguishableWithExp dStat
        (fun κ => viewMaxLen (P κ)
          (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
        (selectiveEnsemble P noise.sample xStar circuits msg)
        (fun κ => (hybrid5 (P κ) (noise.law κ) (xStar κ) (circuits κ) msg).map
          SelectiveView.enc) := by
    refine ⟨hdStat,
      fun κ bs hbs => length_enc_selectiveViewReal_le (hreg κ).hqw (hreg κ).htb (hreg κ).hsG5
        (hreg κ).hdouble (noise.sample κ) (xStar κ) (circuits κ) msg hbs,
      fun κ bs hbs => length_enc_hybrid5_le (hreg κ).hqw (hreg κ).hsG5 (hreg κ).hdouble
        (noise.law κ) (xStar κ) (circuits κ) (hC_valid κ) msg hbs, ?_⟩
    filter_upwards [hstat] with κ hκ m hm
    have hclose := (staticSelectiveINDCPA_concrete_stat_closeTo (hreg κ) (noise.sample_closeTo κ)
      (noise.support_bounded κ) (xStar κ) (circuits κ) (hC_valid κ) msg).map SelectiveView.enc
    exact (SubExp.circuitIndistinguishableAt_of_closeTo
      (fun bs hbs => length_enc_selectiveViewReal_le (hreg κ).hqw (hreg κ).htb (hreg κ).hsG5
        (hreg κ).hdouble (noise.sample κ) (xStar κ) (circuits κ) msg hbs)
      (fun bs hbs => length_enc_hybrid5_le (hreg κ).hqw (hreg κ).hsG5 (hreg κ).hdouble
        (noise.law κ) (xStar κ) (circuits κ) (hC_valid κ) msg hbs)
      hclose).mono le_rfl (hκ m hm)
  have h56 (msg : Bool) := subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE
    hwIn hLWE xStar circuits hP_poly hC_poly hC_valid (fun κ => (hreg κ).hqw)
    (fun κ => (hreg κ).hsG5) (fun κ => (hreg κ).hdouble) msg
  have h6eq : (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) false).map SelectiveView.enc) =
      (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) true).map SelectiveView.enc) :=
    funext fun κ => congrArg (PMF.map SelectiveView.enc)
      (hybrid6_false_eq_true (P κ) (xStar κ) (circuits κ))
  have h06_false := (hstat_hop false).trans (h56 false)
  have h06_true := (hstat_hop true).trans (h56 true)
  rw [h6eq] at h06_false
  exact (h06_false.trans h06_true.symm).mono_exp (by omega)

/-- Static (non-adaptive) explicit-exponent selective multi-key IND-CPA security under an
explicit-exponent `PrimeLWE` indistinguishability premise at reciprocal exponent `dLWE` (not
adaptive-`KeyGen` selective IND-CPA; both `x^*` and `circuits` are fixed prior to `setup`): lifts
a single-query (`Q = 1`) sub-exponential statistical bound at reciprocal exponent `dStat` uniformly
across any polynomially bounded queried circuit list `circuits` via `bgg14StatErr_le_mul_one` to
`SubExpCircuitIndistinguishableWithExp (max (dStat + 1) (dLWE + 1) + 2)`. -/
theorem staticSelectiveINDCPA_subExpWithExp_of_subExpPrimeDecisionLWE
    {dLWE : ℕ} {wIn : ℕ → ℕ} (hwIn : PolynomiallyBounded wIn)
    (hLWE : SubExpCircuitIndistinguishableWithExp dLWE wIn
      (PrimeLWE.realEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus) noise.law)
      (PrimeLWE.uniformEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus)))
    {dStat : ℕ}
    (hstat : ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ dStat ≤ κ →
      bgg14StatErr (P κ) 1 (noise.bound κ) (noise.tvErr κ) (εG κ) ≤ ((2 : ℝ≥0) ^ m)⁻¹) :
    SubExpCircuitIndistinguishableWithExp (max (dStat + 1) (dLWE + 1) + 2)
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (selectiveEnsemble P noise.sample xStar circuits false)
      (selectiveEnsemble P noise.sample xStar circuits true) := by
  have hQ_poly : PolynomiallyBounded fun κ => (circuits κ).length + 1 := by
    have hle (κ : ℕ) : (circuits κ).length + 1 ≤
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length + 1 := by
      have hlen := Cslib.Encoding.length_le_length_encList boolCircuit1Enc
        ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)
      rw [List.length_map] at hlen
      omega
    obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.mp (by fun_prop : PolynomiallyBounded fun κ =>
      (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length + 1)
    exact polynomiallyBounded_iff_le.mpr ⟨c, e, fun κ => (hle κ).trans (hce κ)⟩
  obtain ⟨C, K, hCK⟩ := polynomiallyBounded_iff_le.mp hQ_poly
  have hstatQ : ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ (dStat + 1) ≤ κ →
      bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ) ≤
        ((2 : ℝ≥0) ^ m)⁻¹ := by
    filter_upwards [hstat, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le dStat 2 0,
      Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos dStat) C K]
      with κ hκ hsh hbig m hm
    set r := Nat.nthRoot (dStat + 1) κ
    have hmr : m ≤ r := (Nat.le_nthRoot_iff dStat.succ_ne_zero).2 hm
    have h2r : (2 * r) ^ dStat ≤ κ := by
      simpa only [add_zero] using hsh r (Nat.pow_nthRoot_le (Or.inl dStat.succ_ne_zero))
    have hQle : (((circuits κ).length + 1 : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by
      exact_mod_cast (hCK κ).trans hbig
    have h2m : ((2 : ℝ≥0) ^ r)⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ :=
      inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hmr)
    calc bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ)
        ≤ (((circuits κ).length + 1 : ℕ) : ℝ≥0) *
            bgg14StatErr (P κ) 1 (noise.bound κ) (noise.tvErr κ) (εG κ) :=
          bgg14StatErr_le_mul_one _ _ _ _ _
      _ ≤ (2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ (2 * r))⁻¹ := by
          gcongr
          exact hκ (2 * r) h2r
      _ = ((2 : ℝ≥0) ^ r)⁻¹ := by
          rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := h2m
  exact staticSelectiveINDCPA_subExpWithExp_of_stat_bound P noise xStar circuits hP_poly hC_poly
    hC_valid hreg hwIn hLWE (Nat.succ_pos dStat) hstatQ

/-- Static (non-adaptive) selective multi-key IND-CPA security under
`PrimeLWE.SubExpPrimeDecisionLWE` (not adaptive-`KeyGen` selective IND-CPA; both the challenge
attribute `x^*` and the entire queried policy-circuit list `circuits` are fixed prior to `setup`):
whenever `bgg14StatErr` decays sub-exponentially (`<= (2 ^ m)⁻¹` for `m ^ dStat <= κ`) and every
queried circuit satisfies `C.depth <= maxDepth` and `C(x^*) = false`, the real static selective
multi-key IND-CPA ensembles for challenge bits `false` and `true` are
`SubExpCircuitIndistinguishable` against De Morgan circuits. -/
theorem staticSelectiveINDCPA_subExp_of_subExpPrimeDecisionLWE {εLWE : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    {dStat : ℕ}
    (hstat : ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ dStat ≤ κ →
      bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ) ≤
        ((2 : ℝ≥0) ^ m)⁻¹) :
    SubExpCircuitIndistinguishable
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (selectiveEnsemble P noise.sample xStar circuits false)
      (selectiveEnsemble P noise.sample xStar circuits true) := by
  obtain ⟨_, _, _, _, _, _, hLWEsec⟩ := hLWE
  obtain ⟨_, hwIn, hinner⟩ :=
    hLWEsec (fun κ => (P κ).mA + 1) (polynomiallyBounded_mA_succ hP_poly)
  rcases Nat.eq_zero_or_pos dStat with rfl | hdStat
  · have hstat1 : ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ 1 ≤ κ →
        bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ) ≤
          ((2 : ℝ≥0) ^ m)⁻¹ := by
      filter_upwards [hstat, eventually_ge_atTop 1] with κ hκ hκ1 m _
      exact hκ m (by simpa only [pow_zero] using hκ1)
    exact (staticSelectiveINDCPA_subExpWithExp_of_stat_bound P noise xStar circuits hP_poly hC_poly
      hC_valid hreg hwIn hinner Nat.one_pos hstat1).subExp
  · exact (staticSelectiveINDCPA_subExpWithExp_of_stat_bound P noise xStar circuits hP_poly hC_poly
      hC_valid hreg hwIn hinner hdStat hstat).subExp

/-- Nonuniform PPT static (non-adaptive) selective multi-key IND-CPA security under
`PrimeLWE.SubExpPrimeDecisionLWE` (not adaptive-`KeyGen` selective IND-CPA; both `x^*` and
`circuits` are fixed prior to `setup`): requires only `Negligible` decay of `bgg14StatErr`
(strictly weaker than the sub-exponential statistical decay required for circuit security). -/
theorem staticSelectiveINDCPA_nonuniform_of_subExpPrimeDecisionLWE {εLWE : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    (hstat : Negligible fun κ =>
      bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ)) :
    NonuniformlyIndistinguishable
      (selectiveEnsemble P noise.sample xStar circuits false)
      (selectiveEnsemble P noise.sample xStar circuits true) := by
  have hw := polynomiallyBounded_viewMaxLen hP_poly hC_poly
  have h05 (msg : Bool) : NonuniformlyIndistinguishable
      (selectiveEnsemble P noise.sample xStar circuits msg)
      (fun κ => (hybrid5 (P κ) (noise.law κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc) :=
    nonuniformlyIndistinguishable_of_closeTo_negligible
      (fun κ => (staticSelectiveINDCPA_concrete_stat_closeTo (hreg κ) (noise.sample_closeTo κ)
        (noise.support_bounded κ) (xStar κ) (circuits κ) (hC_valid κ) msg).map SelectiveView.enc)
      hstat
  have h56 (msg : Bool) : NonuniformlyIndistinguishable
      (fun κ => (hybrid5 (P κ) (noise.law κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc)
      (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc) :=
    SubExpCircuitIndistinguishable.nonuniformlyIndistinguishable
      (subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE hLWE xStar circuits hP_poly hC_poly
        hC_valid (fun κ => (hreg κ).hqw) (fun κ => (hreg κ).hsG5) (fun κ => (hreg κ).hdouble) msg)
      hw
  have h6eq : (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) false).map SelectiveView.enc) =
      (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) true).map SelectiveView.enc) :=
    funext fun κ => congrArg (PMF.map SelectiveView.enc)
      (hybrid6_false_eq_true (P κ) (xStar κ) (circuits κ))
  have h06_false := (h05 false).trans (h56 false)
  rw [h6eq] at h06_false
  exact h06_false.trans ((h05 true).trans (h56 true)).symm

/-- Uniform strict-PPT static (non-adaptive) selective multi-key IND-CPA security under
`PrimeLWE.SubExpPrimeDecisionLWE` (not adaptive-`KeyGen` selective IND-CPA; both `x^*` and
`circuits` are fixed prior to `setup`): requires only `Negligible` decay of `bgg14StatErr`. -/
theorem staticSelectiveINDCPA_computational_of_subExpPrimeDecisionLWE {εLWE : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    (hstat : Negligible fun κ =>
      bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ)) :
    ComputationallyIndistinguishable
      (selectiveEnsemble P noise.sample xStar circuits false)
      (selectiveEnsemble P noise.sample xStar circuits true) :=
  (staticSelectiveINDCPA_nonuniform_of_subExpPrimeDecisionLWE P noise xStar circuits
    hP_poly hC_poly hC_valid hreg hLWE hstat).computationallyIndistinguishable

end StaticSelectiveSecurity

/-- Schedule-uniform static (non-adaptive) selective multi-key IND-CPA security under
`PrimeLWE.SubExpPrimeDecisionLWE` (not adaptive-`KeyGen` selective IND-CPA; both `x^*` and
`circuits` are fixed prior to `setup`): exports a single reciprocal exponent `dBGG > 0` holding
across every valid polynomially bounded `(xStar, circuits)` schedule from a `Q = 1` statistical
bound at `dStat` and `PrimeLWE.SubExpPrimeDecisionLWE`. -/
theorem staticSelectiveINDCPA_uniform_subExpWithExp_of_subExpPrimeDecisionLWE
    (P : ℕ → BGG14Params) [∀ κ, Fact (Nat.Prime (P κ).modulus)]
    (noise : PrimeLWE.BoundedPrimeNoise fun κ => (P κ).modulus)
    (hP_poly : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    {εG : ℕ → ℝ} (hreg : ∀ κ, BGG14GaussianRegime (P κ) (εG κ))
    {εLWE : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    {dStat : ℕ}
    (hstat : ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ dStat ≤ κ →
      bgg14StatErr (P κ) 1 (noise.bound κ) (noise.tvErr κ) (εG κ) ≤ ((2 : ℝ≥0) ^ m)⁻¹) :
    ∃ dBGG : ℕ, 0 < dBGG ∧
      ∀ (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
        (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1)),
        PolynomiallyBounded (fun κ =>
          (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length) →
        (∀ κ, ∀ C ∈ circuits κ,
          C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false) →
        SubExpCircuitIndistinguishableWithExp dBGG
          (fun κ => viewMaxLen (P κ)
            (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
          (selectiveEnsemble P noise.sample xStar circuits false)
          (selectiveEnsemble P noise.sample xStar circuits true) := by
  obtain ⟨_, _, _, _, dLWE, _, hLWEsec⟩ := hLWE
  obtain ⟨_, hwIn, hinner⟩ :=
    hLWEsec (fun κ => (P κ).mA + 1) (polynomiallyBounded_mA_succ hP_poly)
  exact ⟨max (dStat + 1) (dLWE + 1) + 2, by omega, fun xStar circuits hC_poly hC_valid =>
    staticSelectiveINDCPA_subExpWithExp_of_subExpPrimeDecisionLWE P noise xStar circuits hP_poly
      hC_poly hC_valid hreg hwIn hinner hstat⟩

end Cslib.Crypto.AdvancedEnc.BGG14
