/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.MCSP.SuccinctNP.Words

/-!
# Tests: Succinct MCSP and binary NP language membership

Concrete boundary checks for `SuccinctMCSP`: empty samples, 0-gate identity, contradictory
samples, valid/malformed/under-budget certificates, threshold `0` vs `1` separation, and binary
NP language acceptance/rejection.
-/

namespace CslibFrontierTests.SuccinctMCSP

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

private def notSamples : Finset (BitString 1 × Bool) :=
  {(![false], true), (![true], false)}

-- `sampleFunction`, canonical `rawSamples`, and `verifier` (accept / self-loop / 0-gate reject).
example :
    SuccinctMCSP.sampleFunction notSamples ![false] = true ∧
    SuccinctMCSP.sampleFunction notSamples ![true] = false ∧
    SuccinctMCSP.rawSamples ⟨1, notSamples, 1⟩ = [([false], true), ([true], false)] ∧
    SuccinctMCSP.verifier (⟨1, notSamples, 1⟩, certificate 1 1 [(.not, [0])] 1) = true ∧
    SuccinctMCSP.verifier (⟨1, notSamples, 1⟩, certificate 1 1 [(.not, [1])] 1) = false ∧
    SuccinctMCSP.verifier (⟨1, notSamples, 0⟩, certificate 1 0 [] 0) = false := by
  decide

-- Empty samples (0 gates), single sample (0 gates), threshold-1 yes vs threshold-0 no.
example :
    (⟨1, ∅, 0⟩ : SuccinctMCSP.Instance) ∈ SuccinctMCSP ∧
    (⟨1, {(![false], false)}, 0⟩ : SuccinctMCSP.Instance) ∈ SuccinctMCSP ∧
    (⟨1, notSamples, 1⟩ : SuccinctMCSP.Instance) ∈ SuccinctMCSP ∧
    (⟨1, notSamples, 0⟩ : SuccinctMCSP.Instance) ∉ SuccinctMCSP := by
  refine ⟨⟨⟨.empty, fun _ => Wire.input 0⟩, le_rfl, fun _ h => by simp at h⟩,
    ⟨⟨.empty, fun _ => Wire.input 0⟩, le_rfl,
      fun p hp => by rw [Finset.mem_singleton] at hp; subst hp; rfl⟩,
    SuccinctMCSP.mem_of_verifier_eq_true (w := certificate 1 1 [(.not, [0])] 1) (by decide), ?_⟩
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := SuccinctMCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.sampleBudget] at hu

-- Binary NP language accepts 0-gate identity and rejects contradictory instance on all words.
private def identityInstance : SuccinctMCSP.Instance :=
  ⟨1, {(![false], false), (![true], true)}, 0⟩

private def contradictoryInstance : SuccinctMCSP.Instance :=
  ⟨1, {(![false], false), (![false], true)}, 0⟩

private theorem contradictory_not_mem : contradictoryInstance ∉ SuccinctMCSP :=
  SuccinctMCSP.notMem_of_mem_samples (y := ![false]) (by decide) (by decide)

example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ NP encBits ∧
    SuccinctMCSP.enc identityInstance ∈ L ∧
    SuccinctMCSP.enc contradictoryInstance ∉ L := by
  obtain ⟨L, hL, hagree⟩ := SuccinctMCSP.exists_language_mem_NP
  refine ⟨L, hL, (hagree _).mp ?_, fun h => contradictory_not_mem ((hagree _).mpr h)⟩
  exact SuccinctMCSP.mem_of_verifier_eq_true (w := certificate 1 0 [] 0) (by decide)

example (w : List Bool) : SuccinctMCSP.verifier (contradictoryInstance, w) = false :=
  Bool.eq_false_iff.mpr fun hw =>
    contradictory_not_mem (SuccinctMCSP.mem_of_verifier_eq_true hw)

-- `rawVerifier` enforces sample input-length parity `p.1.length == n`: accepts empty sample lists
-- and exact-length inputs, and rejects truncated or oversized sample inputs.
example :
    SuccinctMCSP.rawVerifier (((0, []), 1), certificate 0 1 [(.const false, [])] 0) = true ∧
    SuccinctMCSP.rawVerifier (((0, [([], false)]), 1),
      certificate 0 1 [(.const false, [])] 0) = true ∧
    SuccinctMCSP.rawVerifier (((0, [([false], false)]), 1),
      certificate 0 1 [(.const false, [])] 0) = false ∧
    SuccinctMCSP.rawVerifier (((2, []), 1), certificate 2 1 [(.const false, [])] 2) = true ∧
    SuccinctMCSP.rawVerifier (((2, [([false, true], false)]), 1),
      certificate 2 1 [(.const false, [])] 2) = true ∧
    SuccinctMCSP.rawVerifier (((2, [([], false)]), 1),
      certificate 2 1 [(.const false, [])] 2) = false ∧
    SuccinctMCSP.rawVerifier (((2, [([false], false)]), 1),
      certificate 2 1 [(.const false, [])] 2) = false ∧
    SuccinctMCSP.rawVerifier (((1, [([false, true, true], false), ([true, true, true], true)]), 1),
      certificate 1 1 [] 0) = false := by
  decide

end CslibFrontierTests.SuccinctMCSP
