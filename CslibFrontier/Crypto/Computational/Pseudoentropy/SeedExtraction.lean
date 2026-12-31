/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Seed
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Seed-realization schedule and statistical extraction of observations and retained seeds

This module names the repetition schedule for a `SeedRealization`, proves the abstract statistical
extraction theorems for public observations and retained sampler seeds, and implements both
components as executable Boolean-matrix word extractors.

The first component pads and hashes public observations; the third concatenates and hashes the
original sampler seeds while revealing every observation and hidden label. Its conditional entropy
is exactly the seed length minus the two visible entropy terms. Statistical transitions quantify
over every randomized test of the complete output, including the full public matrix seed, with no
efficiency restriction on the test.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.sampleCount`,
  `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.sampleSlack`: the repetition count and
  entropy slack of the extraction schedule for a seed realization.
* `Cslib.Crypto.Pseudoentropy.extractWordObservations`: pad and hash observations, returning the
  matrix seed and digest.
* `Cslib.Crypto.Pseudoentropy.extractWordSeeds`: hash retained sampler seeds while preserving all
  observations and labels.

## Main results

* `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.isPolyTime_sampleCount`: the
  repetition count is available in unary with polynomial cost.
* `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.observation_extraction`,
  `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.observation_word_extraction`,
  `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.remainingSeed_extraction`,
  `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.remainingSeed_word_extraction`:
  abstract statistical extraction bounds for observations and remaining sampler seeds.
* `Cslib.Crypto.Pseudoentropy.isPPTOn_extractWordObservations`,
  `Cslib.Crypto.Pseudoentropy.isPPTOn_extractWordSeeds`: strict PPT certificates.
* `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.extract_word_observations`,
  `Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization.extract_word_seeds`: statistical
  transitions for the executable word programs, including their full public seeds.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 5, the first and third extractors and Games 0--1.
  [Holenstein2006].

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization

open Turing.MultiTapeTM

variable {pair : SamplablePair} (seed : SeedRealization pair)

/-- The number of samples extraction draws at parameter `n` with slack parameter
`inverseSlack n`: `ExtractionSchedule.count` at the seed length. -/
abbrev sampleCount (inverseSlack : ℕ → ℕ) (n : ℕ) : ℕ :=
  ExtractionSchedule.count n (seed.length n) (inverseSlack n)

/-- The entropy slack extraction reserves (twice) at parameter `n` with slack parameter
`inverseSlack n`: `ExtractionSchedule.slack` at the seed length. -/
abbrev sampleSlack (inverseSlack : ℕ → ℕ) (n : ℕ) : ℕ :=
  ExtractionSchedule.slack n (seed.length n) (inverseSlack n)

/-- The repetition count is available in unary with polynomial cost. -/
theorem isPolyTime_sampleCount {inverseSlack : ℕ → ℕ}
    (hslack : ComputableInPolyTime inverseSlack encUnary encUnary) :
    ComputableInPolyTime (seed.sampleCount inverseSlack) encUnary encUnary :=
  ExtractionSchedule.isPolyTime_count .id' seed.length_isPolyTime hslack

end Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization

end

public section

namespace Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization

open Probability Probability.PMF BitString Filter

/-- Repeated public observations supply their Shannon entropy to the first extractor. -/
theorem observation_extraction {pair : SamplablePair} (saved : pair.SeedRealization)
    (inverseSlack outputBits : ℕ → ℕ) {Key : ℕ → Type} [∀ n, Finite (Key n)]
    (key : ∀ n, ProbComp (Key n))
    (hash : ∀ n, Key n → List (pair.Observation n) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (key n))
      (fun key (values : Fin (saved.sampleCount inverseSlack n) →
        pair.Observation n) => hash n key (List.ofFn values)))
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst)) :
    Game.Indistinguishable
      (fun (test : ∀ n, Key n × BitString (outputBits n) → Game) n =>
        (seededHash (ProbComp.eval (key n))
          (ProbComp.eval (OracleComp.replicate
            (saved.sampleCount inverseSlack n)
              (Prod.fst <$> pair.latentSample n))) (hash n)).bind (test n))
      (fun test n => do
        let result ← do
          let k ← ProbComp.eval (key n)
          (PMF.uniformOfFintype (BitString (outputBits n))).map (k, ·)
        test n result)
      (fun _ => True) := by
  apply seededHash_replicate_indistinguishable
    (fun n => Prod.fst <$> pair.latentSample n) saved.length inverseSlack outputBits
    ?_ key hash hhash (by simpa only [ProbComp.eval_map, pair.eval_latentSample] using hbudget)
  intro n value hvalue
  simp only [pmf_norm, pair.eval_latentSample, ← saved.output_distribution] at hvalue ⊢
  simpa [BitString, Real.logb_pow] using
    uniform_map_mass_ge (fun bits => (saved.output n bits).1) value hvalue

/-- The first statistical transition on ordinary sampled observation words. Its hash's finite
two-universality premise includes the public encoding; no observation is sampled conditionally. -/
theorem observation_word_extraction {pair : SamplablePair} (saved : pair.SeedRealization)
    (inverseSlack outputBits : ℕ → ℕ) {Key : ℕ → Type} [∀ n, Finite (Key n)]
    (key : ∀ n, ProbComp (Key n))
    (hash : ∀ n, Key n → List (List Bool) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (key n))
      (fun key (values : Fin (saved.sampleCount inverseSlack n) →
        pair.Observation n) => hash n key ((List.ofFn values).map (pair.encode n))))
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst)) :
    Game.Indistinguishable
      (fun (test : ∀ n, Key n × BitString (outputBits n) → Game) n =>
        (seededHash (ProbComp.eval (key n))
          (ProbComp.eval (OracleComp.replicate
            (saved.sampleCount inverseSlack n)
              (Prod.fst <$> pair.sample n))) (hash n)).bind (test n))
      (fun test n => do
        let result ← do
          let k ← ProbComp.eval (key n)
          (PMF.uniformOfFintype (BitString (outputBits n))).map (k, ·)
        test n result)
      (fun _ => True) := by
  intro test _
  refine (saved.observation_extraction inverseSlack outputBits key
    (fun n k values => hash n k (values.map (pair.encode n))) hhash hbudget test trivial).congr
    fun n => ?_
  have hpublic : ProbComp.eval (Prod.fst <$> pair.sample n) =
      (ProbComp.eval (Prod.fst <$> pair.latentSample n)).map (pair.encode n) := by
    simp only [pmf_norm, pair.eval_latentSample, pair.eval_sample]
  dsimp only
  rw [ProbComp.eval_replicate_map hpublic
    (saved.sampleCount inverseSlack n)]
  simp only [seededHash_eq_bind, PMF.bind_map, Function.comp_def]

/-- Extract the unused seed entropy, preserving the complete pair output and hash seed.
The entropy chain rule pays for both the public observations and the labels already revealed. -/
theorem remainingSeed_extraction {pair : SamplablePair} (saved : pair.SeedRealization)
    (inverseSlack outputBits : ℕ → ℕ) {Key : ℕ → Type} [∀ n, Finite (Key n)]
    (key : ∀ n, ProbComp (Key n))
    (hash : ∀ n, Key n → List (BitString (saved.length n)) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (key n))
      (fun key (values : Fin (saved.sampleCount inverseSlack n) →
        BitString (saved.length n)) => hash n key (List.ofFn values)))
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n))) :
    Game.Indistinguishable
      (fun (test : ∀ n,
          ExtractionOutput (List (pair.Observation n × Bool)) (Key n)
            (BitString (outputBits n)) → Game) n =>
        (ProbComp.eval (extractLabelsReal (saved.latentSampleWithSeed n)
          (saved.sampleCount inverseSlack n) (key n) (hash n))).bind (test n))
      (fun test n => (extractLabelsIdeal (Output := BitString (outputBits n))
        (pair.latentSample n) (saved.sampleCount inverseSlack n)
          (key n)).bind (test n)) (fun _ => True) := by
  intro test _
  refine (extractLabels_indistinguishable (fun n => saved.latentSampleWithSeed n) saved.length
    inverseSlack outputBits
    (by simpa only [saved.eval_latentSampleWithSeed] using saved.jointWithSeed_mass_ge) key hash
    hhash (by
      filter_upwards [hbudget] with n hn
      have hcond : conditionalEntropy (saved.jointWithSeed n) =
          saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n) := by
        linarith [saved.entropy_chain_rule n]
      simpa only [saved.eval_latentSampleWithSeed, hcond] using hn)
    test trivial).congr fun n => ?_
  have hpublic : ProbComp.eval (Prod.fst <$> saved.latentSampleWithSeed n) =
      ProbComp.eval (pair.latentSample n) := by
    simp only [ProbComp.eval_map, pair.eval_latentSample, saved.eval_latentSampleWithSeed,
      saved.jointWithSeed_map_fst]
  simp only [extractLabelsIdeal,
    ProbComp.eval_replicate_congr hpublic (saved.sampleCount inverseSlack n)]

/-- The remaining-seed transition for the actual word sampler. Every observation and label
stays public; finite representations are confined to the two-universality hypothesis. -/
theorem remainingSeed_word_extraction {pair : SamplablePair} (saved : pair.SeedRealization)
    (inverseSlack outputBits : ℕ → ℕ) {Key : ℕ → Type} [∀ n, Finite (Key n)]
    (key : ∀ n, ProbComp (Key n))
    (hash : ∀ n, Key n → List (List Bool) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (key n))
      (fun key (values : Fin (saved.sampleCount inverseSlack n) →
        BitString (saved.length n)) => hash n key ((List.ofFn values).map List.ofFn)))
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n))) :
    Game.Indistinguishable
      (fun (test : ∀ n,
          ExtractionOutput (List (List Bool × Bool)) (Key n) (BitString (outputBits n)) → Game) n =>
        (ProbComp.eval (extractLabelsReal (saved.sampleWithSeed n)
          (saved.sampleCount inverseSlack n) (key n) (hash n))).bind (test n))
      (fun test n => (extractLabelsIdeal (Output := BitString (outputBits n)) (pair.sample n)
        (saved.sampleCount inverseSlack n) (key n)).bind (test n))
      (fun _ => True) := by
  intro test _
  let observe (n : ℕ) (value : pair.Observation n × Bool) := (pair.encode n value.1, value.2)
  refine (saved.remainingSeed_extraction inverseSlack outputBits key
    (fun n k values => hash n k (values.map List.ofFn)) hhash hbudget
    (fun n result => test n ⟨result.observations.map (observe n), result.seed, result.digest⟩)
    trivial).congr fun n => ?_
  have hreal := eval_replicate_extractLabels_map_pair (observe n) List.ofFn
    (saved.latentSampleWithSeed n) (saved.sampleCount inverseSlack n) (key n) (hash n)
    (by simpa only [saved.eval_latentSampleWithSeed] using saved.eval_sampleWithSeed n)
  have hpublic : ProbComp.eval (pair.sample n) =
      (ProbComp.eval (pair.latentSample n)).map (observe n) := by
    simp only [pair.eval_latentSample, pair.eval_sample, observe]
  have hideal := extractLabelsIdeal_map_observation (Output := BitString (outputBits n))
    (observe n) (pair.latentSample n) (saved.sampleCount inverseSlack n) (key n) hpublic
  simpa only [pmf_norm, observe] using congrArg₂ Game.advantage
    (congrArg (·.bind (test n)) hreal.symm) (congrArg (·.bind (test n)) hideal)

end Cslib.Crypto.Pseudoentropy.SamplablePair.SeedRealization

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM

/-- Pad observations injectively, concatenate their blocks, and return a fresh hash seed and
digest as one word. The seed is part of the output, as in the strong extractor. -/
noncomputable def extractWordObservations (bound outputBits : ℕ)
    (observations : List (List Bool)) : ProbComp (List Bool) :=
  LinearHash.extract outputBits ((observations.map (padWord bound)).flatten)

/-- Bounded observations give a fixed output length, including the complete public seed. -/
theorem length_extractWordObservations (bound outputBits : ℕ) (observations : List (List Bool))
    (hbound : ∀ observation ∈ observations, observation.length ≤ bound) {output : List Bool}
    (houtput : output ∈ (ProbComp.eval
      (extractWordObservations bound outputBits observations)).support) :
    output.length = outputBits * (observations.length * (2 * bound + 1)) + outputBits := by
  simpa only [length_flatten_padWord bound observations hbound] using
    LinearHash.length_extract outputBits
    ((observations.map (padWord bound)).flatten) houtput

/-- Observation padding and concatenation compose with the matrix extractor. -/
theorem isPPTOn_extractWordObservations {α : Type} {input : α ↪ List Bool}
    {bound outputBits : α → ℕ} {observations : α → List (List Bool)}
    (hbound : ComputableInPolyTime bound input encUnary)
    (houtput : ComputableInPolyTime outputBits input encUnary)
    (hobservations : ComputableInPolyTime observations input (encList encBits)) :
    IsPPTOn input encBits
      (fun a => extractWordObservations (bound a) (outputBits a) (observations a)) :=
  LinearHash.isPPTOn_extract houtput (by realize_ppt)

attribute [program_certificate] isPPTOn_extractWordObservations

/-- Matrix hashing of `count` concatenated fixed-width blocks is two-universal: the flat hash
precomposed with the injective block concatenation. Both statistical transitions hash this way. -/
private theorem isTwoUniversal_hash_flatten_blocks (count width outputBits : ℕ) :
    IsTwoUniversal (ProbComp.eval (ProbComp.uniform (BitString (outputBits * (count * width)))))
      (fun key (values : Fin count → BitString width) =>
        LinearHash.hash (blocksEquiv (m := outputBits) (k := count * width) key)
          (ofList (count * width) ((List.ofFn values).map List.ofFn).flatten)) := by
  simpa only [ProbComp.eval_uniform, List.map_ofFn, Function.comp_def, ← ofFn_blocksEquiv_symm,
    ofList_ofFn] using
    (LinearHash.isTwoUniversal_flat (count * width) outputBits).precompose
      (blocksEquiv (m := count) (k := width)).symm.injective

/-- The first statistical transition with an executable hash and self-delimiting padding.
Only supported observations need to fit the bound; `exists_observationBound` supplies an efficient
bound for every PPT sampler. The uniform comparison includes the entire matrix seed. -/
theorem SamplablePair.SeedRealization.extract_word_observations {pair : SamplablePair}
    (saved : pair.SeedRealization) (bound inverseSlack outputBits : ℕ → ℕ)
    (hbound : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ bound n)
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst)) :
    let count := saved.sampleCount inverseSlack
    Game.Indistinguishable
      (fun (test : ℕ → List Bool → Game) n =>
        (ProbComp.eval (OracleComp.replicate (count n) (Prod.fst <$> pair.sample n) >>=
          extractWordObservations (bound n) (outputBits n))).bind (test n))
      (fun test n => (uniformList
        (outputBits n * (count n * (2 * bound n + 1)) + outputBits n)).bind (test n))
      (fun _ => True) := by
  dsimp only
  intro test _
  let count := saved.sampleCount inverseSlack
  let observe (n : ℕ) (value : pair.Observation n) : BitString (2 * bound n + 1) :=
    ofList (2 * bound n + 1) (padWord (bound n) (pair.encode n value))
  let source (n : ℕ) := (fun value => observe n value.1) <$> pair.latentSample n
  have hentropy (n : ℕ) : entropy (ProbComp.eval (source n)) =
      entropy ((pair.joint n).map Prod.fst) := by
    rw [show ProbComp.eval (source n) = ((pair.joint n).map Prod.fst).map (observe n) by
      simp only [pmf_norm, source, pair.eval_latentSample]]
    apply (entropy_map_eq_iff _ _).2
    intro x hx y hy hxy
    exact (pair.encode n).injective
      (word_eq_of_paddedBits_eq (hbound n x hx) (hbound n y hy) hxy)
  have h := seededHash_replicate_indistinguishable source saved.length inverseSlack outputBits
    (by
      intro n value hvalue
      simp only [pmf_norm, source, pair.eval_latentSample, ← saved.output_distribution] at hvalue ⊢
      simpa [BitString, Real.logb_pow] using
        uniform_map_mass_ge (fun bits => observe n (saved.output n bits).1) value hvalue)
    (fun n => ProbComp.uniform (BitString (outputBits n * (count n * (2 * bound n + 1)))))
    (fun n key values =>
      LinearHash.hash (blocksEquiv (m := outputBits n) (k := count n * (2 * bound n + 1)) key)
        (ofList (count n * (2 * bound n + 1)) (values.map List.ofFn).flatten))
    (fun n => isTwoUniversal_hash_flatten_blocks (count n) (2 * bound n + 1) (outputBits n))
    (by simpa only [hentropy] using hbudget)
    (fun n result => test n (List.ofFn result.1 ++ List.ofFn result.2)) trivial
  apply h.congr
  intro n
  have hpublic : ProbComp.eval (padWord (bound n) <$> (Prod.fst <$> pair.sample n)) =
      ProbComp.eval (List.ofFn <$> source n) := by
    simp only [pmf_norm, pair.eval_sample, source, pair.eval_latentSample]
    apply map_congr_on_support
    intro result hresult
    exact (ofFn_ofList (length_padWord (hbound n result.1
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨result, hresult, rfl⟩)))).symm
  have hreal := LinearHash.eval_extract_replicate (source n) (count n) (outputBits n)
  rw [ProbComp.eval_bind, ← ProbComp.eval_replicate_congr hpublic] at hreal
  simp only [pmf_norm, OracleComp.replicate_map] at hreal
  have hrealTest := congrArg (fun law => law.bind (test n)) hreal
  simp only [PMF.bind_map, Function.comp_def] at hrealTest
  dsimp only
  simp only [ProbComp.eval_uniform]
  rw [← hrealTest, uniformList_add]
  simp only [count, extractWordObservations, OracleComp.replicate_map, uniformList, pmf_norm]

/-- Hash complete sampler seeds while retaining every sampled observation and label. -/
noncomputable def extractWordSeeds (count seedBits outputBits : ℕ)
    (samples : List ((List Bool × Bool) × List Bool)) :
    ProbComp (ExtractionOutput (List (List Bool × Bool)) (List Bool) (List Bool)) :=
  extractMatrixLabels (count * seedBits) outputBits List.flatten samples

/-- Seed-block concatenation composes with the shared matrix extractor's PPT certificate. -/
theorem isPPTOn_extractWordSeeds {α : Type} {input : α ↪ List Bool}
    {count seedBits outputBits : α → ℕ} {samples : α → List ((List Bool × Bool) × List Bool)}
    (hcount : ComputableInPolyTime count input encUnary)
    (hseed : ComputableInPolyTime seedBits input encUnary)
    (houtput : ComputableInPolyTime outputBits input encUnary)
    (hsamples : ComputableInPolyTime samples input
      (encList (encProd (encProd encBits encBool) encBits))) :
    IsPPTOn input (encExtractionOutput encLabeledSamples encBits encBits)
      (fun a => extractWordSeeds (count a) (seedBits a) (outputBits a) (samples a)) := by
  realize_ppt [extractWordSeeds]

attribute [program_certificate] isPPTOn_extractWordSeeds

/-- The third statistical transition for ordinary programs, with matrix universality discharged.
The ideal program preserves the complete pair output and independently samples seed and bits. -/
theorem SamplablePair.SeedRealization.extract_word_seeds {pair : SamplablePair}
    (saved : pair.SeedRealization) (inverseSlack outputBits : ℕ → ℕ)
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n))) :
    let count := saved.sampleCount inverseSlack
    Game.Indistinguishable
      (fun (test : ℕ →
          ExtractionOutput (List (List Bool × Bool)) (List Bool) (List Bool) → Game) n =>
        (ProbComp.eval (OracleComp.replicate (count n) (saved.sampleWithSeed n) >>=
          extractWordSeeds (count n) (saved.length n) (outputBits n))).bind (test n))
      (fun test n => (ProbComp.eval (extractMatrixLabelsIdeal (pair.sample n) (count n)
        (count n * saved.length n) (outputBits n))).bind (test n)) (fun _ => True) := by
  dsimp only
  intro test _
  let count := saved.sampleCount inverseSlack
  have h := saved.remainingSeed_word_extraction inverseSlack outputBits
    (fun n => ProbComp.uniform (BitString (outputBits n * (count n * saved.length n))))
    (fun n key values => LinearHash.hash
      (blocksEquiv (m := outputBits n) (k := count n * saved.length n) key)
        (ofList (count n * saved.length n) values.flatten))
    (fun n => isTwoUniversal_hash_flatten_blocks (count n) (saved.length n) (outputBits n)) hbudget
    (fun n result => test n ⟨result.observations, List.ofFn result.seed, List.ofFn result.digest⟩)
    trivial
  apply h.congr
  intro n
  simp only [pmf_norm, count, extractWordSeeds, eval_extractMatrixLabels,
    eval_extractMatrixLabelsIdeal]

end Cslib.Crypto.Pseudoentropy

end
