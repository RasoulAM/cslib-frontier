/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.FromPPT
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase
public import CslibFrontier.Crypto.Computational.Quantum
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample

import CslibFrontier.Computability.Circuit.Quantum.DeferredRoundsHadamard
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.QuantumCompiler
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.PolyTime

/-!
# Post-Quantum Prime-Modulus Decision-LWE and Worst-Case Quantum Search-to-Decision

Independent, unregistered rule-2 intermediate step toward `#23186` (background: [Regev2009],
Section 2 and Lemmas 4.1-4.2), defining `PrimeLWE.QuantumPrimeDecisionLWE` against native uniform
quantum distinguishers (`Cslib.Crypto.NativeQuantum.ComputationallyIndistinguishable`) and lifting
the prime-modulus search-to-decision and good-secret amplification reductions of
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase` to native uniform quantum
distinguishers (`UniformOracleCircuitFamily`, covering unitary `UniformCircuitFamily` and
mid-circuit `UniformChannelCircuitFamily` distinguishers via `ofCircuitFamily` and
`toCircuitFamily`).

This module reuses all Hoeffding, Markov averaging, secret re-randomization, and approximate
sampling total-variation bounds from `SearchToDecision.WorstCase` without duplication, combining
them with the Hadamard-coin deferred-measurement compiler in `SearchToDecision.QuantumCompiler` to
output a fixed-width unitary `UniformCircuitFamily` search-LWE solver achieving worst-case
all-secret success probability `1 - 2 ^ (-t κ)` on independent `ProbabilityTheory.discreteLWESample`
draws.

## Scope and model boundaries

* **Native uniform quantum distinguishers (`QuantumPrimeDecisionLWE`):** Quantifies over every
  `UniformOracleCircuitFamily` evaluated against the all-zero XOR oracle on zero quantum input
  (`NativeQuantum.test`). Unitary `UniformCircuitFamily` distinguishers embed directly via
  `UniformOracleCircuitFamily.ofCircuitFamily`, general mid-circuit measurement/reset/feed-forward
  channels (`UniformChannelCircuitFamily`) embed via `F.toCircuitFamily`, and classical uniform
  strict-PPT distinguishers (`IsPPT encBool`) embed with exact output law via
  `IsPPTOn.exists_uniformOracleCircuitFamily` (`QuantumPrimeDecisionLWE.toPrimeDecisionLWE`).
* **Prime unary polynomial-time moduli (`q ≤ poly(κ)`):** Inherited from the
  coordinate-by-coordinate prime search-to-decision reduction in `SearchToDecision.WorstCase`.
* **Fixed-width search solver output (`quantumTorusLWESolverPMF` at depth `g = 0`):** Every
  asymptotic reduction produces a `UniformCircuitFamily` compatible directly with
  `RegevQuantumOracleReduction.exists_hybridQPT_*_of_singleWidth_quantumAvgSearchLWE`.

## Main definitions

* `Cslib.Crypto.PrimeLWE.quantumDistinguisherLaw`,
  `Cslib.Crypto.PrimeLWE.channelDistinguisherLaw`: Boolean decision laws of `UniformCircuitFamily`
  and `UniformChannelCircuitFamily` distinguishers on `(κ, x)`.
* `Cslib.Crypto.PrimeLWE.QuantumPrimeDecisionLWE`: post-quantum prime-modulus Decision-LWE
  indistinguishability against native uniform quantum distinguishers.
* `Cslib.Crypto.PrimeLWE.quantumGoodSecretSet`: finite set of secrets on which a quantum
  distinguisher achieves per-secret advantage at least `θ`.

## Main results

* `Cslib.Crypto.PrimeLWE.QuantumPrimeDecisionLWE.toPrimeDecisionLWE`,
  `Cslib.Crypto.PrimeLWE.QuantumPrimeDecisionLWE.negligible_uniformCircuitFamily`,
  `Cslib.Crypto.PrimeLWE.QuantumPrimeDecisionLWE.negligible_channelCircuitFamily`: classical
  strict-PPT, unitary circuit-family, and channel circuit-family recovery.
* `Cslib.Crypto.PrimeLWE.exists_quantumWorstCaseSolver_of_nonnegl_advantage`,
  `Cslib.Crypto.PrimeLWE.exists_quantumWorstCaseSearchSolver_of_not_quantumPrimeDecisionLWE`,
  `Cslib.Crypto.PrimeLWE.quantumPrimeDecisionLWE_of_quantumWorstCaseSearch`: asymptotic worst-case
  all-secret `1 - 2 ^ (-t κ)` quantum search-to-decision reductions from average-case advantage.
* `Cslib.Crypto.PrimeLWE.exists_quantumWorstCaseSolver_of_nonnegl_goodFraction`: asymptotic
  worst-case all-secret `1 - 2 ^ (-t κ)` quantum search-to-decision reduction from good-secret-
  fraction distinguishers (even with arbitrary sign cancellations across secrets).

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF, `https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Section 2 (p. 15),
  Lemma 4.1 (p. 30), and Lemma 4.2 (p. 31), for the prime-modulus search-to-decision and
  good-secret amplification structure lifted here to quantum distinguishers.
* [M. A. Nielsen and I. L. Chuang,
  *Quantum Computation and Quantum Information*][NielsenChuang2010], Section 4.4 (deferred
  measurement), via `DeferredMeasurementPolyTime` and `QuantumCompiler`.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Quantum Filter ProbabilityTheory
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped ENNReal NNReal Real

/-! ### 1. Post-Quantum Decision-LWE Definition and Adversary-Class Embeddings -/

/-- Exact Boolean decision law of a fixed-width unitary `UniformCircuitFamily` on `(κ, x)`. -/
@[expose] noncomputable def quantumDistinguisherLaw (F : UniformCircuitFamily) (κ : ℕ)
    (x : List Bool) : PMF Bool :=
  Probability.PMF.coin ⟨F.acceptProb (encProd encUnary encBits (κ, x)),
    F.acceptProb_nonneg _, F.acceptProb_le_one _⟩

/-- Exact Boolean decision law of a general mid-circuit measurement/reset/feed-forward
`UniformChannelCircuitFamily` on `(κ, x)`. -/
@[expose] noncomputable def channelDistinguisherLaw (F : UniformChannelCircuitFamily) (κ : ℕ)
    (x : List Bool) : PMF Bool :=
  Probability.PMF.coin ⟨F.acceptProb (encProd encUnary encBits (κ, x)),
    F.acceptProb_nonneg _, F.acceptProb_le_one _⟩

/-- Deferred-measurement compilation preserves `channelDistinguisherLaw` identically. -/
@[simp, scoped grind =]
theorem channelDistinguisherLaw_eq_toCircuitFamily (F : UniformChannelCircuitFamily) (κ : ℕ)
    (x : List Bool) :
    channelDistinguisherLaw F κ x = quantumDistinguisherLaw F.toCircuitFamily κ x := by
  simp only [channelDistinguisherLaw, quantumDistinguisherLaw,
    UniformChannelCircuitFamily.acceptProb_toCircuitFamily]

/-- Wrapping a `UniformCircuitFamily` via `ofCircuitFamily` yields `quantumDistinguisherLaw`. -/
@[simp, scoped grind =]
theorem nativeQuantum_test_ofCircuitFamily (F : UniformCircuitFamily) (κ : ℕ) (x : List Bool) :
    NativeQuantum.test (UniformOracleCircuitFamily.ofCircuitFamily F) κ x =
      quantumDistinguisherLaw F κ x :=
  UniformOracleCircuitFamily.decisionLaw_ofCircuitFamily F κ x _

/-- Post-quantum prime-modulus decision LWE ([Regev2009], Section 2, `A_{s,χ}` and `LWE_{p,χ}`,
p. 15, and Section 4, Lemma 4.1, p. 30, May 2, 2009 author PDF): `realEnsemble` and
`uniformEnsemble` are computationally indistinguishable against every native uniform quantum
distinguisher (`UniformOracleCircuitFamily` on zero quantum input and the all-zero XOR oracle).

Deviations from `[Regev2009]`: restricts the modulus to prime `q κ` (`Fact (Nat.Prime (q κ))`,
matching Lemma 4.2, p. 31), fixes exact sample count `m κ` encoded by `encMatrix`, allows any
noise law `noise κ`, averages advantage over a uniform secret `s : Fin (n κ) → ZMod (q κ)`, and
quantifies over native uniform quantum distinguishers without advice or a useful oracle
(`NativeQuantum.ComputationallyIndistinguishable`). -/
def QuantumPrimeDecisionLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  NativeQuantum.ComputationallyIndistinguishable (realEnsemble n m q noise)
    (uniformEnsemble n m q)

/-- Characterization of `QuantumPrimeDecisionLWE` by negligible native-quantum distinguishing
advantage for every `UniformOracleCircuitFamily`. -/
theorem quantumPrimeDecisionLWE_iff {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    {noise : (κ : ℕ) → PMF (ZMod (q κ))} :
    QuantumPrimeDecisionLWE n m q noise ↔
      ∀ F : UniformOracleCircuitFamily, Negligible fun κ =>
        Game.advantage
          (NativeQuantum.distinguishingGame (realEnsemble n m q noise) F κ)
          (NativeQuantum.distinguishingGame (uniformEnsemble n m q) F κ) :=
  NativeQuantum.computationallyIndistinguishable_iff

/-- Unconditional classical recovery: post-quantum `QuantumPrimeDecisionLWE` implies classical
strict-PPT `PrimeDecisionLWE` via `IsPPTOn.exists_uniformOracleCircuitFamily`. -/
theorem QuantumPrimeDecisionLWE.toPrimeDecisionLWE {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    {noise : (κ : ℕ) → PMF (ZMod (q κ))} (h : QuantumPrimeDecisionLWE n m q noise) :
    PrimeDecisionLWE n m q noise := by
  intro D hD
  let dec : Decoder (encProd encUnary encBits) := Decoder.pair Decoder.unary Decoder.bits
  have hprog : IsPPTOn encBits encBool (fun w => let p := dec.decode w; D p.1 p.2) :=
    IsPPTOn.preprocess hD (prepare := dec.decode) dec.computableInPolyTime
  obtain ⟨F, _, hF, -⟩ := hprog.exists_uniformOracleCircuitFamily
  have heq (X : ℕ → PMF (List Bool)) (κ : ℕ) :
      distinguishingGame (X κ) (D κ) = NativeQuantum.distinguishingGame X F κ := by
    rw [distinguishingGame_eq_bind, NativeQuantum.distinguishingGame_eq_bind]
    refine congrArg (PMF.bind (X κ)) (funext fun x => ?_)
    have hFx := hF κ x
    rw [dec.decode_enc] at hFx
    exact hFx.symm
  simpa only [heq] using quantumPrimeDecisionLWE_iff.mp h F

/-- `QuantumPrimeDecisionLWE` implies negligible advantage for every unitary
`UniformCircuitFamily` distinguisher. -/
theorem QuantumPrimeDecisionLWE.negligible_uniformCircuitFamily {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (h : QuantumPrimeDecisionLWE n m q noise) (F : UniformCircuitFamily) :
    Negligible fun κ => Game.advantage
      ((realEnsemble n m q noise κ).bind (quantumDistinguisherLaw F κ))
      ((uniformEnsemble n m q κ).bind (quantumDistinguisherLaw F κ)) := by
  have hfun (κ : ℕ) : NativeQuantum.test (UniformOracleCircuitFamily.ofCircuitFamily F) κ =
      quantumDistinguisherLaw F κ := funext (nativeQuantum_test_ofCircuitFamily F κ)
  simpa only [NativeQuantum.distinguishingGame_eq_bind, hfun]
    using quantumPrimeDecisionLWE_iff.mp h (UniformOracleCircuitFamily.ofCircuitFamily F)

/-- `QuantumPrimeDecisionLWE` implies negligible advantage for every general
`UniformChannelCircuitFamily` distinguisher (with mid-circuit measurements, resets, and classically
controlled feed-forward). -/
theorem QuantumPrimeDecisionLWE.negligible_channelCircuitFamily {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (h : QuantumPrimeDecisionLWE n m q noise) (F : UniformChannelCircuitFamily) :
    Negligible fun κ => Game.advantage
      ((realEnsemble n m q noise κ).bind (channelDistinguisherLaw F κ))
      ((uniformEnsemble n m q κ).bind (channelDistinguisherLaw F κ)) := by
  have hfun (κ : ℕ) : channelDistinguisherLaw F κ = quantumDistinguisherLaw F.toCircuitFamily κ :=
    funext (channelDistinguisherLaw_eq_toCircuitFamily F κ)
  simpa only [hfun] using h.negligible_uniformCircuitFamily F.toCircuitFamily

open Classical in
/-- Finite set of secrets `s : Fin n → ZMod q` on which native quantum distinguisher `F` at
security parameter `κ` distinguishes `fixedSecretEnsemble` from `uniformEnsemble` with advantage
at least `θ`. -/
@[expose] noncomputable def quantumGoodSecretSet (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (F : UniformOracleCircuitFamily) (κ : ℕ) (θ : ℝ) :
    Finset (Fin n → ZMod q) :=
  Finset.univ.filter fun s =>
    θ ≤ (Game.advantage
      ((fixedSecretEnsemble n m q noise s).bind (NativeQuantum.test F κ))
      ((uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0).bind
        (NativeQuantum.test F κ)) : ℝ)

/-! ### 2. Internal `discreteLWESample` Bridge -/

private theorem sampleLaw_eq_map_pi_discreteLWESample {n M q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (s : Fin n → ZMod q) :
    sampleLaw n M q noise s =
      (PMF.pi fun _ : Fin M => discreteLWESample q s noise).map
        fun X => Matrix.of fun i => Fin.cons (X i).2 (X i).1 := by
  have hpi : (PMF.pi fun _ : Fin M => discreteLWESample q s noise) =
      (PMF.uniformOfFintype (Fin M → Fin n → ZMod q)).bind fun A =>
        (PMF.pi fun _ : Fin M => noise).bind fun e =>
          PMF.pure fun i => (A i, (∑ j, A i j * s j) + e i) := by
    simp only [discreteLWESample, Probability.PMF.pi_bind, PMF.pi_pure,
      Probability.PMF.pi_uniformOfFintype, PMF.map, Function.comp_def]
  rw [hpi, PMF.map_bind]
  change (PMF.uniformOfFintype (Fin M → Fin n → ZMod q)).bind _ = _
  refine congrArg (PMF.bind _) (funext fun A => ?_)
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  rw [PMF.pure_map]
  rfl

private theorem fixedSecretSearchGame_succProb_le_quantumTorusLWESolverPMF {n m q N width : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) (κ : ℕ) (D : ℕ → List Bool → ProbComp Bool)
    (F : UniformCircuitFamily) (s : Fin n → ZMod q)
    (hdom : ∀ P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q),
      ((ProbComp.eval (reduceSearchToDecisionWord κ n m q N width D
          (encMatrix (searchSamples n q N m) (n + 1) q P))).map
            fun w => decide (w = encZModVec n q s)) true ≤
        ((quantumTorusLWESolverPMF F κ n q 0 (searchSamples n q N m)
            (List.ofFn fun i => lweSampleToList (fun c => P i c.succ, P i 0))).map
          fun raw => decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true) :
    (Game.succProbability (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (reduceSearchToDecisionWord κ n m q N width D)) : ℝ) ≤
      (((PMF.pi fun _ : Fin (searchSamples n q N m) => discreteLWESample q s noise).bind fun X =>
        (quantumTorusLWESolverPMF F κ n q 0 (searchSamples n q N m)
          (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true).toReal := by
  rw [Game.coe_succProbability]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [fixedSecretSearchGame, sampleLaw_eq_map_pi_discreteLWESample, PMF.bind_map, PMF.bind_apply,
    PMF.bind_apply]
  refine tsum_le_tsum fun X => ?_
  gcongr
  simpa only [Function.comp_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, Prod.eta] using
    hdom (Matrix.of fun i => Fin.cons (X i).2 (X i).1)

/-! ### 3. Asymptotic Worst-Case Quantum Search-to-Decision Reductions -/

/-- Unregistered asymptotic constructive worst-case quantum search-to-decision reduction
(background: [Regev2009], Lemma 4.2, p. 31): for unary polynomial-time `n, m, q, t` (`q` prime),
any native uniform quantum distinguisher `F : UniformOracleCircuitFamily` with non-negligible
`QuantumPrimeDecisionLWE` advantage yields a unary polynomial-time sample schedule `M` and a
fixed-width unitary `UniformCircuitFamily` search solver recovering every fixed secret
`s : Fin (n κ) → ZMod (q κ)` with probability at least `1 - 2 ^ (-t κ)` on `M κ` independent
`discreteLWESample` draws for infinitely many `κ`. -/
theorem exists_quantumWorstCaseSolver_of_nonnegl_advantage (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (NativeQuantum.distinguishingGame (realEnsemble n m q noise) F κ)
      (NativeQuantum.distinguishingGame (uniformEnsemble n m q) F κ)) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ F_search : UniformCircuitFamily,
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (t κ))⁻¹ ≤
            (((PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal := by
  obtain ⟨D, hD⟩ := exists_probComp_eval_eq_zeroOracleHeadBit F
  have hq_bin := unary_to_binary.comp' hq
  obtain ⟨O, hO⟩ := exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily hn hq_bin hm F
  obtain ⟨c, d, hc_pos, hfreq⟩ := exists_poly_upper_pos hnonnegl
  let C (κ : ℕ) : ℕ := c * (κ + 1) ^ d
  let N (κ : ℕ) : ℕ := searchAmpTrials (n κ) (q κ) (t κ) (C κ)
  let width (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m κ) (q κ) (t κ) (N κ)
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N κ) (m κ)
  have hN : ComputableInPolyTime N encUnary encUnary :=
    computableInPolyTime_searchAmpTrials hn hq ht (by fun_prop)
  have hM : ComputableInPolyTime M encUnary encUnary :=
    computableInPolyTime_searchSamples hn hq hN hm
  obtain ⟨O_s, h0, hdom⟩ := exists_quantumLWESolverCircuit_reduceSearchToDecision hn hm hq hN
    (computableInPolyTime_searchAmpWidth hn hm hq ht hN)
    O (fun κ rows hl hr => (hO κ rows hl hr).trans (hD κ _).symm)
  obtain ⟨F_search, hF⟩ := exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver hn hq_bin hM
    O_s h0
  refine ⟨M, hM, F_search, hfreq.mono fun κ hadv s => ?_⟩
  have hgame (X : ℕ → PMF (List Bool)) :
      distinguishingGame (X κ) (D κ) = NativeQuantum.distinguishingGame X F κ := by
    rw [distinguishingGame_eq_bind, NativeQuantum.distinguishingGame_eq_bind]
    exact congrArg (PMF.bind (X κ)) (funext fun x => hD κ x)
  have hadvD : ((C κ : ℕ) : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ)
        (fun _ => noise κ) 0) (D κ))
      (distinguishingGame (uniformEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ) 0)
        (D κ)) : ℝ) := by
    change ((C κ : ℕ) : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble n m q noise κ) (D κ))
      (distinguishingGame (uniformEnsemble n m q κ) (D κ)) : ℝ)
    rw [hgame, hgame]
    exact hadv.le
  exact (one_sub_inv_two_pow_le_reduceSearchToDecisionWord (noise κ) D (by positivity)
      hadvD s).trans
    (fixedSecretSearchGame_succProb_le_quantumTorusLWESolverPMF (noise κ) κ D F_search s fun P =>
      (hdom κ P s).trans_eq (by rw [hF]))

/-- Unfolding `¬ QuantumPrimeDecisionLWE n m q noise` into a worst-case `UniformCircuitFamily`
search solver achieving `1 - 2 ^ (-t κ)` success for every fixed secret `s` infinitely often. -/
theorem exists_quantumWorstCaseSearchSolver_of_not_quantumPrimeDecisionLWE (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hnot : ¬ QuantumPrimeDecisionLWE n m q noise) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ F_search : UniformCircuitFamily,
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (t κ))⁻¹ ≤
            (((PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal := by
  by_contra hnone
  apply hnot
  rw [quantumPrimeDecisionLWE_iff]
  intro F
  by_contra hnonnegl
  exact hnone (exists_quantumWorstCaseSolver_of_nonnegl_advantage n m q t noise hn hm hq ht F
    hnonnegl)

/-- Contrapositive `QuantumPrimeDecisionLWE` hardness from worst-case quantum search-LWE hardness:
if no unary polynomial-time `M` and fixed-width `UniformCircuitFamily` solver can recover every
fixed secret with probability at least `1 - 2 ^ (-t κ)` infinitely often, then
`QuantumPrimeDecisionLWE n m q noise` holds. -/
theorem quantumPrimeDecisionLWE_of_quantumWorstCaseSearch (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hhard : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      ∀ F_search : UniformCircuitFamily,
        ∀ᶠ κ : ℕ in atTop, ∃ s : Fin (n κ) → ZMod (q κ),
          (((PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
            (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
              (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
              decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal <
            1 - ((2 : ℝ) ^ (t κ))⁻¹) :
    QuantumPrimeDecisionLWE n m q noise := by
  by_contra hnot
  obtain ⟨M, hM, F_search, hfreq⟩ :=
    exists_quantumWorstCaseSearchSolver_of_not_quantumPrimeDecisionLWE
      n m q t noise hn hm hq ht hnot
  obtain ⟨κ, hwin, ⟨s, hfail⟩⟩ := (hfreq.and_eventually (hhard M hM F_search)).exists
  exact (hwin s).not_gt hfail

/-- Unregistered asymptotic good-secret-fraction quantum search-to-decision reduction
(background: [Regev2009], Lemmas 4.1 + 4.2, pp. 30-31): for unary polynomial-time `n, m, q, t`
(`q` prime), any native uniform quantum distinguisher `F : UniformOracleCircuitFamily` achieving
inverse-polynomial per-secret advantage on an inverse-polynomial fraction of secrets infinitely
often (even with arbitrary sign cancellations across secrets) yields a unary polynomial-time sample
schedule `M` and a fixed-width unitary `UniformCircuitFamily` search solver recovering every fixed
secret `s : Fin (n κ) → ZMod (q κ)` with probability at least `1 - 2 ^ (-t κ)` infinitely often. -/
theorem exists_quantumWorstCaseSolver_of_nonnegl_goodFraction (n m q t : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ κ, 0 < p_gap κ)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ κ, 0 < p_frac κ)
    (hfreq : ∃ᶠ κ : ℕ in atTop,
      (p_frac κ : ℝ)⁻¹ ≤
        ((quantumGoodSecretSet (n κ) (m κ) (q κ) (noise κ) F κ (p_gap κ : ℝ)⁻¹).card : ℝ) /
          ((q κ : ℝ) ^ (n κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ F_search : UniformCircuitFamily,
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin (n κ) → ZMod (q κ),
          1 - ((2 : ℝ) ^ (t κ))⁻¹ ≤
            (((PMF.pi fun _ : Fin (M κ) => discreteLWESample (q κ) s (noise κ)).bind fun X =>
              (quantumTorusLWESolverPMF F_search κ (n κ) (q κ) 0 (M κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true).toReal := by
  obtain ⟨D, hD⟩ := exists_probComp_eval_eq_zeroOracleHeadBit F
  have hq_bin := unary_to_binary.comp' hq
  obtain ⟨O, hO⟩ := exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily hn hq_bin hm F
  obtain ⟨c₁, d₁, hcd₁⟩ := polynomiallyBounded_iff_le.mp hp_gap
  obtain ⟨c₂, d₂, hcd₂⟩ := polynomiallyBounded_iff_le.mp hp_frac
  let C_gap (κ : ℕ) := c₁ * (κ + 1) ^ d₁
  let C_frac (κ : ℕ) := c₂ * (κ + 1) ^ d₂
  let t₁ (κ : ℕ) := C_frac κ + 2
  let N₁ (κ : ℕ) := ampDistTrials (C_gap κ) (t₁ κ)
  let w₁ (κ : ℕ) := ampDistWidth (n κ) (m κ) (q κ) (N₁ κ) (t₁ κ)
  let m₁ (κ : ℕ) := N₁ κ * m κ
  let N₂ (κ : ℕ) := searchAmpTrials (n κ) (q κ) (t κ) (2 * C_frac κ)
  let w₂ (κ : ℕ) := searchAmpWidth (n κ) (m₁ κ) (q κ) (t κ) (N₂ κ)
  let M (κ : ℕ) := searchSamples (n κ) (q κ) (N₂ κ) (m₁ κ)
  let D₁ (κ : ℕ) (w : List Bool) : ProbComp Bool :=
    amplifyDistinguisherWord κ (n κ) (m κ) (q κ) (N₁ κ) (w₁ κ) (C_gap κ) D w
  have hC_gap : ComputableInPolyTime C_gap encUnary encUnary := by fun_prop
  have hC_frac : ComputableInPolyTime C_frac encUnary encUnary := by fun_prop
  have ht₁ : ComputableInPolyTime t₁ encUnary encUnary := by fun_prop
  have hN₁ : ComputableInPolyTime N₁ encUnary encUnary := by
    dsimp only [N₁, ampDistTrials]
    fun_prop
  have hw₁ : ComputableInPolyTime w₁ encUnary encUnary := by
    dsimp only [w₁, ampDistWidth]
    fun_prop
  have hm₁ : ComputableInPolyTime m₁ encUnary encUnary := by fun_prop
  have hN₂ : ComputableInPolyTime N₂ encUnary encUnary :=
    computableInPolyTime_searchAmpTrials hn hq ht (by fun_prop)
  have hM : ComputableInPolyTime M encUnary encUnary :=
    computableInPolyTime_searchSamples hn hq hN₂ hm₁
  obtain ⟨O₁, hO₁⟩ := exists_zeroCoinBoolCircuit_amplify hn hm hq_bin hN₁ hw₁ hC_gap O
    (fun κ rows hl hr => (hO κ rows hl hr).trans (hD κ _).symm)
  obtain ⟨O_s, h0, hdom⟩ := exists_quantumLWESolverCircuit_reduceSearchToDecision hn hm₁ hq hN₂
    (computableInPolyTime_searchAmpWidth hn hm₁ hq ht hN₂) O₁ hO₁
  obtain ⟨F_search, hF⟩ := exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver hn hq_bin hM
    O_s h0
  refine ⟨M, hM, F_search, hfreq.mono fun κ hκ s => ?_⟩
  have hsub : quantumGoodSecretSet (n κ) (m κ) (q κ) (noise κ) F κ (p_gap κ : ℝ)⁻¹ ⊆
      goodSecretSet (n κ) (m κ) (q κ) (noise κ) (D κ) (C_gap κ : ℝ)⁻¹ := fun s' hs' => by
    simp only [quantumGoodSecretSet, goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and,
      distinguishingGame_eq_bind, fun x => (hD κ x)] at hs' ⊢
    exact (inv_anti₀ (by exact_mod_cast hp_gap_pos κ) (by exact_mod_cast hcd₁ κ)).trans hs'
  have hfrac : (C_frac κ : ℝ)⁻¹ ≤
      ((goodSecretSet (n κ) (m κ) (q κ) (noise κ) (D κ) (C_gap κ : ℝ)⁻¹).card : ℝ) /
        ((q κ : ℝ) ^ (n κ)) :=
    ((inv_anti₀ (by exact_mod_cast hp_frac_pos κ) (by exact_mod_cast hcd₂ κ)).trans hκ).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity))
  exact (one_sub_inv_two_pow_le_reduceSearchFromGoodFractionWord (noise κ) D
    ((hp_gap_pos κ).trans_le (hcd₁ κ)) ((hp_frac_pos κ).trans_le (hcd₂ κ))
    hfrac D₁ (fun _ => rfl) s).trans
    (fixedSecretSearchGame_succProb_le_quantumTorusLWESolverPMF (noise κ) κ D₁ F_search s fun P =>
      (hdom κ P s).trans_eq (by rw [hF]))

end Cslib.Crypto.PrimeLWE
