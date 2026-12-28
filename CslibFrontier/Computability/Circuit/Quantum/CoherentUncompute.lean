/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurementPolyTime
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Staged
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.StatisticalDistance.QuantumMeasurement
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Coherent quantum-circuit uncomputation and staged deferred measurement

This module develops coherent uncomputation and multi-bit oracle-composition primitives over the
native real quantum gate set `Cslib.Quantum.GateCode` (`{H, NOT, CNOT, Toffoli}`):

1. **Sharp `√2 * √δ` coherent `GateCode` uncomputation (`coherentUncomputeCodes`).** Given an
   arbitrary unitary `GateCode` circuit `gs` on `wU` qubits whose output wires
   `outOff .. outOff + ℓ - 1` recover `enc i` from `f i` up to failure probability `δ_i`, the
   five-stage circuit `(uncopy y) · U† · XOR · U · (copy y)` keeps `|f i⟩_Y` strictly read-only.
   On any domain `B` where `f` is injective, the bad-branch errors stay pairwise orthogonal, giving
   `‖U_uncomp (∑ α_i |enc i⟩|f i⟩|0⟩) - ∑ α_i |0⟩|f i⟩|0⟩‖ = √2 * √(∑ ‖α_i‖² δ_i)`
   (`norm_eval_coherentUncomputeCodes_sub_eq`), plus `CloseTo`, event-probability, density-operator
   (`traceDistance`), and polynomial-time generation bounds.
2. **Multi-bit `UniformCircuitFamily` and `UniformChannelCircuitFamily` readout.** Builds on
   `UniformChannelCircuitFamily.measureProb_toCircuitFamily` for multi-bit `failProbOut` and
   polynomial-time coherent uncomputation.
3. **Sequential classical-quantum deferred-measurement composition (`DeferredRound`,
   `deferredRoundsCodes`).** Lifts `Cslib.Quantum.Circuit.measureProb_stage` to exact `PMF`
   equality for multi-round classical control querying quantum circuit oracles on fresh disjoint
   blocks while keeping every intermediate output register `O_1, …, O_R` strictly read-only until
   final uncomputation (`measure_run_deferredRoundsCodes`,
   `norm_eval_coherentUncompute_deferredRounds_eq`).

## Main definitions

* `Cslib.Quantum.copyBlockCodes`, `Cslib.Quantum.coherentUncomputeCodes`,
  `Cslib.Quantum.uncomputeFailProb`
* `Cslib.Quantum.UniformCircuitFamily.failProbOut`,
  `Cslib.Quantum.UniformChannelCircuitFamily.failProbOut`,
  `Cslib.Quantum.UniformCircuitFamily.coherentUncomputeCodes`,
  `Cslib.Quantum.UniformChannelCircuitFamily.coherentUncomputeCodes`
* `Cslib.Quantum.DeferredRound`, `Cslib.Quantum.deferredRoundsWidth`,
  `Cslib.Quantum.deferredRoundsCodes`, `Cslib.Quantum.evalDeferredRoundsPMF`

## Main results

* `Cslib.Quantum.classicalRun_copyBlockCodes_self`,
  `Cslib.Quantum.norm_eval_coherentUncomputeCodes_sub_eq`,
  `Cslib.Quantum.norm_eval_coherentUncomputeCodes_sub_le`,
  `Cslib.Quantum.norm_eval_forward_coherentUncomputeCodes_sub_eq`
* `Cslib.Quantum.closeTo_measureOut_coherentUncomputeCodes`,
  `Cslib.Quantum.abs_measureProb_coherentUncomputeCodes_sub_le`,
  `Cslib.Quantum.traceDistance_pureState_coherentUncomputeCodes_le`,
  `Cslib.Quantum.traceDistance_partialTraceRight_coherentUncomputeCodes_le`
* `Cslib.Quantum.UniformChannelCircuitFamily.failProbOut_toCircuitFamily`
* `Cslib.Quantum.measure_eval_stage_eq_bind`, `Cslib.Quantum.measure_run_deferredRoundsCodes`,
  `Cslib.Quantum.norm_eval_coherentUncompute_deferredRounds_eq`

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  Section 4.4
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Section 3.2
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Cslib.Probability Finset GateCode Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Coherent `GateCode` uncomputation and sharp `√2 * √δ` `L²` identity -/

/-- A `k`-qubit CNOT block copy XORing wires `src .. src + k - 1` into `dst .. dst + k - 1`. -/
@[expose] def copyBlockCodes (src dst k : ℕ) : List GateCode :=
  (List.range k).map fun j => ⟨false, dst + j, [src + j]⟩

/-- Gate count of `copyBlockCodes`. -/
@[simp, scoped grind =] theorem length_copyBlockCodes (src dst k : ℕ) :
    (copyBlockCodes src dst k).length = k := by
  simp [copyBlockCodes]

/-- `copyBlockCodes` is a well-formed classical circuit on disjoint wire blocks below `W`. -/
theorem isClassical_copyBlockCodes {src dst k W : ℕ}
    (hsrc : src + k ≤ W) (hdst : dst + k ≤ W) (hdisj : dst + k ≤ src ∨ src + k ≤ dst) :
    IsClassical W (copyBlockCodes src dst k) :=
  isClassical_cnotCopy (fun j => dst + j) (fun j => src + j)
    (fun _ hj => by omega) (fun _ hj => by omega) (fun _ hj => by omega)

/-- Bitwise action of `copyBlockCodes`: wires `dst + j` (`j < k`) receive `dst + j ⊕ src + j`,
and all other wires are unchanged. -/
theorem readBit_classicalRun_copyBlockCodes {src dst k W : ℕ}
    (hdst : dst + k ≤ W) (hdisj : dst + k ≤ src ∨ src + k ≤ dst) (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (copyBlockCodes src dst k) X) p =
      if dst ≤ p ∧ p < dst + k then readBit X p ^^ readBit X (src + (p - dst))
      else readBit X p := by
  unfold copyBlockCodes
  obtain ⟨h1, h2⟩ := readBit_classicalRun_cnotCopy (m := W) (k := k)
    (fun j => dst + j) (fun j => src + j) (fun _ hj => by omega)
    (fun _ _ _ _ h => by omega) (fun _ hi _ hj => by omega) X
  split_ifs with hp
  · have := h1 (p - dst) (by omega)
    simpa only [Nat.add_sub_cancel' hp.1] using this
  · exact h2 p fun j hj => by omega

/-- `copyBlockCodes` is an involution on disjoint wire blocks: XORing `src` into `dst` twice
restores every qubit. -/
theorem classicalRun_copyBlockCodes_self {src dst k W : ℕ}
    (hdst : dst + k ≤ W) (hdisj : dst + k ≤ src ∨ src + k ≤ dst) (X : Fin W → Bool) :
    classicalRun (copyBlockCodes src dst k) (classicalRun (copyBlockCodes src dst k) X) = X := by
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_copyBlockCodes hdst hdisj]
  by_cases hp : dst ≤ p ∧ p < dst + k
  · rw [ite_eq_left hp, readBit_classicalRun_copyBlockCodes hdst hdisj, ite_eq_left hp,
      readBit_classicalRun_copyBlockCodes hdst hdisj, ite_eq_right (by omega),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [ite_eq_right hp, readBit_classicalRun_copyBlockCodes hdst hdisj, ite_eq_right hp]

/-- Five-stage coherent quantum uncomputation circuit `(uncopy y) · U† · XOR · U · (copy y)` on
wires `0 .. ℓ - 1` (`X`), `ℓ .. ℓ + m - 1` (`Y`, strictly read-only), and `uOff .. uOff + wU - 1`
(workspace for `gs`), reading the `ℓ`-bit answer from `gs`'s output wires
`outOff .. outOff + ℓ - 1`. -/
@[expose] def coherentUncomputeCodes (ℓ m uOff outOff : ℕ) (gs : List GateCode) : List GateCode :=
  copyBlockCodes ℓ uOff m ++
    gs.map (GateCode.shift uOff) ++
    copyBlockCodes (uOff + outOff) 0 ℓ ++
    (gs.map (GateCode.shift uOff)).reverse ++
    copyBlockCodes ℓ uOff m

/-- Exact gate count of `coherentUncomputeCodes`. -/
@[simp, scoped grind =] theorem length_coherentUncomputeCodes (ℓ m uOff outOff : ℕ)
    (gs : List GateCode) :
    (coherentUncomputeCodes ℓ m uOff outOff gs).length = 2 * gs.length + 2 * m + ℓ := by
  simp only [coherentUncomputeCodes, List.length_append, length_copyBlockCodes,
    List.length_reverse, List.length_map]
  omega

/-- Every gate of `coherentUncomputeCodes` is well formed on `W` qubits when the `X`, `Y`, and
`U` blocks are disjoint and fit below `W`. -/
theorem wellFormed_coherentUncomputeCodes {ℓ m uOff outOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) :
    ∀ g ∈ coherentUncomputeCodes ℓ m uOff outOff gs, g.WellFormed W := by
  have hcopy := isClassical_copyBlockCodes (W := W) (src := ℓ) (dst := uOff) (k := m)
    (by omega) (by omega) (Or.inr hu)
  have hxor := isClassical_copyBlockCodes (W := W) (src := uOff + outOff) (dst := 0) (k := ℓ)
    (by omega) (by omega) (Or.inl (by omega))
  have hsh : ∀ g ∈ gs.map (GateCode.shift uOff), g.WellFormed W := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact (hgs g₀ hg₀).shift hW
  intro g hg
  simp only [coherentUncomputeCodes, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact (hcopy g hg).2
  · exact hsh g hg
  · exact (hxor g hg).2
  · exact hsh g hg
  · exact (hcopy g hg).2

/-- Polynomial-time generation of `copyBlockCodes`. -/
@[fun_prop]
theorem computableInPolyTime_copyBlockCodes {γ : Type} {enc : γ ↪ List Bool}
    {src dst k : γ → ℕ} (hsrc : ComputableInPolyTime src enc encUnary)
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => copyBlockCodes (src c) (dst c) (k c))
      enc (encList encGateCode) := by
  polytime [copyBlockCodes]

/-- Polynomial-time generation of `coherentUncomputeCodes`. -/
@[fun_prop]
theorem computableInPolyTime_coherentUncomputeCodes {γ : Type} {enc : γ ↪ List Bool}
    {ℓ m uOff outOff : γ → ℕ} {gs : γ → List GateCode}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hu : ComputableInPolyTime uOff enc encUnary) (hout : ComputableInPolyTime outOff enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime
      (fun c => coherentUncomputeCodes (ℓ c) (m c) (uOff c) (outOff c) (gs c))
      enc (encList encGateCode) := by
  polytime [coherentUncomputeCodes, GateCode.shift, GateCode.relabel]

/-- Failure probability of a `wU`-qubit unitary `GateCode` circuit `gs` on input word `y`: the
probability that measuring output wires `outOff .. outOff + ℓ - 1` disagrees with `target`. -/
@[expose] noncomputable def uncomputeFailProb (wU ℓ outOff : ℕ) (hout : outOff + ℓ ≤ wU)
    (gs : List GateCode) (y : List Bool) (target : BitString ℓ) : ℝ :=
  measureProb (Circuit.run (Circuit.ofCodes wU gs) (inputState wU y))
    (Finset.univ.filter fun z => z ∘ blockEmb outOff hout ≠ target)

/-- `uncomputeFailProb` is nonnegative. -/
theorem uncomputeFailProb_nonneg (wU ℓ outOff : ℕ) (hout : outOff + ℓ ≤ wU)
    (gs : List GateCode) (y : List Bool) (target : BitString ℓ) :
    0 ≤ uncomputeFailProb wU ℓ outOff hout gs y target :=
  measureProb_nonneg _ _

/-- `uncomputeFailProb` is at most `1`. -/
theorem uncomputeFailProb_le_one (wU ℓ outOff : ℕ) (hout : outOff + ℓ ≤ wU)
    (gs : List GateCode) (y : List Bool) (target : BitString ℓ) :
    uncomputeFailProb wU ℓ outOff hout gs y target ≤ 1 := by
  refine (measureProb_le_measureProb_univ _ _).trans ?_
  rw [measureProb_univ, Circuit.norm_run, one_pow]

/-- `uncomputeFailProb` equals `1` minus the probability of measuring `target` on the output
block. -/
theorem uncomputeFailProb_eq_one_sub (wU ℓ outOff : ℕ) (hout : outOff + ℓ ≤ wU)
    (gs : List GateCode) (y : List Bool) (target : BitString ℓ) :
    uncomputeFailProb wU ℓ outOff hout gs y target =
      1 - measureProb (Circuit.run (Circuit.ofCodes wU gs) (inputState wU y))
        (Finset.univ.filter fun z => z ∘ blockEmb outOff hout = target) := by
  have hcompl : (Finset.univ.filter fun z : Fin wU → Bool => z ∘ blockEmb outOff hout ≠ target) =
      (Finset.univ.filter fun z : Fin wU → Bool => z ∘ blockEmb outOff hout = target)ᶜ := by
    ext z
    simp
  rw [uncomputeFailProb, hcompl, measureProb_compl, Circuit.norm_run, one_pow]

private theorem classicalRun_copyBlockCodes_inputXY {ℓ m uOff wU W : ℕ}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hW : uOff + wU ≤ W)
    (x : BitString ℓ) (y : BitString m) :
    classicalRun (copyBlockCodes ℓ uOff m)
        (inputState W (List.ofFn x ++ List.ofFn y)) =
      glue (blockEmb uOff hW) (inputState wU (List.ofFn y))
        (inputState W (List.ofFn x ++ List.ofFn y)) := by
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_copyBlockCodes (by omega) (Or.inr hu), readBit_glue_blockEmb hW]
  by_cases h1 : uOff ≤ p ∧ p < uOff + m
  · have h2 : uOff ≤ p ∧ p < uOff + wU := ⟨h1.1, by omega⟩
    rw [ite_eq_left h1, dite_eq_left h2,
      readBit_inputState_append (by omega : ℓ + m ≤ W),
      dite_eq_right (by omega), dite_eq_right (by omega),
      readBit_inputState_append (by omega : ℓ + m ≤ W),
      dite_eq_right (by omega), dite_eq_left (by omega), Bool.false_xor]
    simp [inputState, List.getD_eq_getElem?_getD, show p - uOff < m by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : uOff ≤ p ∧ p < uOff + wU
    · rw [dite_eq_left h2, readBit_inputState_append (by omega : ℓ + m ≤ W),
        dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : (List.ofFn y).length ≤ p - uOff), Option.getD_none]
    · rw [dite_eq_right h2]

private theorem classicalRun_copyBlockCodes_xorOut {ℓ m uOff outOff wU W : ℕ}
    (hu : ℓ + m ≤ uOff) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (x : BitString ℓ) (y : BitString m) (z : BitString wU) :
    classicalRun (copyBlockCodes (uOff + outOff) 0 ℓ)
        (glue (blockEmb uOff hW) z (inputState W (List.ofFn x ++ List.ofFn y))) =
      glue (blockEmb uOff hW) z
        (inputState W (List.ofFn (x + z ∘ blockEmb outOff hout) ++ List.ofFn y)) := by
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_copyBlockCodes (by omega) (Or.inl (by omega))]
  by_cases hp : p < ℓ
  · rw [ite_eq_left ⟨Nat.zero_le p, by omega⟩]
    simp only [readBit_glue_blockEmb hW, show ¬(uOff ≤ p ∧ p < uOff + wU) by omega,
      show uOff ≤ uOff + outOff + (p - 0) ∧ uOff + outOff + (p - 0) < uOff + wU by omega,
      ↓reduceDIte, readBit_inputState_append (by omega : ℓ + m ≤ W), hp]
    exact congrArg (x ⟨p, hp⟩ ^^ z ·) (Fin.ext (by simp; omega))
  · rw [ite_eq_right (by omega), readBit_glue_blockEmb hW, readBit_glue_blockEmb hW]
    split_ifs
    · rfl
    · simp only [readBit_inputState_append (by omega : ℓ + m ≤ W), hp, ↓reduceDIte]

private theorem eval_coherentUncompute_suffix_ideal {ℓ m uOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (y : BitString m) :
    (Circuit.ofCodes W ((gs.map (GateCode.shift uOff)).reverse ++ copyBlockCodes ℓ uOff m)).eval
        (embedState (blockEmb uOff hW) (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn y))
          (Circuit.run (Circuit.ofCodes wU gs) (inputState wU (List.ofFn y)))) =
      ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn y)) := by
  have hsh : ∀ g ∈ gs.map (GateCode.shift uOff), g.WellFormed W := fun _ hg =>
    let ⟨g₀, hg₀, heq⟩ := List.mem_map.mp hg
    heq ▸ (hgs g₀ hg₀).shift hW
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.run, ← Circuit.eval_mapWires_embedState,
    ← Circuit.ofCodes_map_shift hW hgs, Circuit.eval_ofCodes_reverse hsh, embedState_ket,
    Circuit.eval_ofCodes_ket (isClassical_copyBlockCodes (by omega) (by omega) (Or.inr hu)),
    ← classicalRun_copyBlockCodes_inputXY hu hm hW 0 y,
    classicalRun_copyBlockCodes_self (by omega) (Or.inr hu)]

private theorem eval_coherentUncompute_branch_diff {ℓ m uOff outOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (x : BitString ℓ) (y : BitString m) :
    (Circuit.ofCodes W (copyBlockCodes ℓ uOff m ++ gs.map (GateCode.shift uOff) ++
        copyBlockCodes (uOff + outOff) 0 ℓ)).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) -
      embedState (blockEmb uOff hW) (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn y))
        (Circuit.run (Circuit.ofCodes wU gs) (inputState wU (List.ofFn y))) =
      ∑ z ∈ Finset.univ.filter (fun z : BitString wU => z ∘ blockEmb outOff hout ≠ x),
        (Circuit.run (Circuit.ofCodes wU gs) (inputState wU (List.ofFn y))).ofLp z •
          (ket (glue (blockEmb uOff hW) z
              (inputState W (List.ofFn (x + z ∘ blockEmb outOff hout) ++ List.ofFn y))) -
            ket (glue (blockEmb uOff hW) z
              (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn y)))) := by
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_copyBlockCodes (by omega) (by omega) (Or.inr hu)),
    classicalRun_copyBlockCodes_inputXY hu hm hW x y, ← embedState_ket (blockEmb uOff hW),
    Circuit.ofCodes_map_shift hW hgs, Circuit.eval_mapWires_embedState, ← Circuit.run,
    embedState_eq_sum, embedState_eq_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, Circuit.eval_ofCodes_ket
      (isClassical_copyBlockCodes (by omega) (by omega) (Or.inl (by omega))),
    classicalRun_copyBlockCodes_xorOut hu hout hW x y z, ← smul_sub]
  split_ifs with hz
  · rfl
  · rw [not_not.mp hz, BitString.add_self, sub_self, smul_zero]

private theorem injOn_coherentUncompute_errBasis {ι : Type*} {ℓ m uOff outOff wU W : ℕ}
    (hu : ℓ + m ≤ uOff) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (B : Finset ι) (enc : ι → BitString ℓ) (f : ι → BitString m) (hf_inj : Set.InjOn f B) :
    Set.InjOn (fun ⟨⟨i, z⟩, s⟩ =>
      glue (blockEmb uOff hW) z (inputState W
        (List.ofFn (if s then enc i + z ∘ blockEmb outOff hout else 0) ++ List.ofFn (f i))) :
        (ι × BitString wU) × Bool → BitString W)
      ((((B ×ˢ Finset.univ).filter fun ⟨i, z⟩ => z ∘ blockEmb outOff hout ≠ enc i) ×ˢ
        (Finset.univ : Finset Bool) : Finset _) : Set _) := by
  rintro ⟨⟨i₁, z₁⟩, s₁⟩ h₁ ⟨⟨i₂, z₂⟩, s₂⟩ h₂ heq
  obtain ⟨h1m, h1ne⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h₁).1
  have h2m := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).1
  obtain rfl : z₁ = z₂ := by simpa only [glue_comp] using congrArg (· ∘ blockEmb uOff hW) heq
  have hbit (p : ℕ) (hp : p < ℓ + m) := by
    have h := congrArg (readBit · p) heq
    simpa only [readBit_glue_blockEmb hW, show ¬(uOff ≤ p ∧ p < uOff + wU) by omega, ↓reduceDIte,
      readBit_inputState_append (by omega : ℓ + m ≤ W), hp] using h
  obtain rfl : i₁ = i₂ := hf_inj (Finset.mem_product.mp h1m).1 (Finset.mem_product.mp h2m).1 <|
    funext fun j => by simpa [show ¬ℓ + j.val < ℓ by omega] using hbit (ℓ + j.val) (by omega)
  have hx : (if s₁ then enc i₁ + z₁ ∘ blockEmb outOff hout else 0) =
      (if s₂ then enc i₁ + z₁ ∘ blockEmb outOff hout else 0) :=
    funext fun j => by simpa [j.isLt] using hbit j.val (by omega)
  have hne0 : enc i₁ + z₁ ∘ blockEmb outOff hout ≠ 0 := fun h0 => h1ne <| by
    simpa [← add_assoc] using congrArg (enc i₁ + ·) h0
  cases s₁ <;> cases s₂ <;> first | rfl | exact absurd hx hne0 | exact absurd hx.symm hne0

/-- **Sharp `√2 * √δ` coherent quantum-circuit uncomputation identity**: for any well-formed
unitary `GateCode` circuit `gs` on `wU` qubits, any index finset `B`, any target words
`enc : ι → BitString ℓ`, and any key map `f : ι → BitString m` injective on `B`, running
`coherentUncomputeCodes ℓ m uOff outOff gs` on `∑ i ∈ B, α i |enc i⟩|f i⟩|0⟩` lands at exact `L²`
distance `√2 * √(∑ i ∈ B, ‖α i‖² * uncomputeFailProb ...)` from the clean uncomputed state
`∑ i ∈ B, α i |0⟩|f i⟩|0⟩`. -/
theorem norm_eval_coherentUncomputeCodes_sub_eq {ι : Type*}
    {ℓ m uOff outOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B) (α : ι → ℂ) :
    ‖(Circuit.ofCodes W (coherentUncomputeCodes ℓ m uOff outOff gs)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i)))) -
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))‖ =
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)) := by
  let φ (i : ι) : Qubits wU := Circuit.run (Circuit.ofCodes wU gs) (inputState wU (List.ofFn (f i)))
  let pre := copyBlockCodes ℓ uOff m ++ gs.map (GateCode.shift uOff) ++
    copyBlockCodes (uOff + outOff) 0 ℓ
  let suf := (gs.map (GateCode.shift uOff)).reverse ++ copyBlockCodes ℓ uOff m
  have hideal :
      (∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))) =
      (Circuit.ofCodes W suf).eval (∑ i ∈ B, α i • embedState (blockEmb uOff hW)
        (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i))) (φ i)) :=
    (map_sum (Circuit.ofCodes W suf).eval _ B).symm ▸ Finset.sum_congr rfl fun i _ => by
      rw [map_smul, eval_coherentUncompute_suffix_ideal hu hm hW hgs (f i)]
  rw [show coherentUncomputeCodes ℓ m uOff outOff gs = pre ++ suf by
      simp [coherentUncomputeCodes, pre, suf, List.append_assoc],
    Circuit.ofCodes_append, Circuit.eval_append, hideal, ← map_sub, Circuit.norm_eval,
    map_sum, ← Finset.sum_sub_distrib]
  let c : (ι × BitString wU) × Bool → ℂ := fun ⟨⟨i, z⟩, s⟩ =>
    if s then α i * (φ i).ofLp z else -(α i * (φ i).ofLp z)
  trans ‖∑ q ∈ ((B ×ˢ Finset.univ).filter fun ⟨i, z⟩ => z ∘ blockEmb outOff hout ≠ enc i) ×ˢ
      (Finset.univ : Finset Bool), c q • ket (glue (blockEmb uOff hW) q.1.2
      (inputState W (List.ofFn (if q.2 then enc q.1.1 + q.1.2 ∘ blockEmb outOff hout else 0) ++
        List.ofFn (f q.1.1))))‖
  · congr 1
    rw [Finset.sum_product, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← smul_sub, eval_coherentUncompute_branch_diff hu hm hout hW hgs (enc i) (f i),
      Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · rw [smul_smul, smul_sub, Fintype.sum_bool]
      simp only [c, φ, ↓reduceIte, Bool.false_eq_true, neg_smul, sub_eq_add_neg]
    · rfl
  rw [norm_sum_smul_ket_of_injOn (injOn_coherentUncompute_errBasis hu hout hW B enc f hf_inj) c,
    Finset.sum_product, ← Real.sqrt_mul zero_le_two]
  congr 1
  rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [uncomputeFailProb, measureProb, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∘ blockEmb outOff hout ≠ enc i
  · rw [ite_eq_left hz, ite_eq_left hz]
    simp only [Fintype.sum_bool, c, ↓reduceIte, Bool.false_eq_true, norm_neg, norm_mul,
      mul_pow, φ]
    ring
  · simp [hz]

/-- **Uniform-failure `√2 * √δ` bound**: when a unitary `GateCode` circuit fails with probability
at most `δ` on every `f i` (`i ∈ B`) and the superposition has squared norm at most `1`, the
coherent uncomputation error is at most `√2 * √δ`. -/
theorem norm_eval_coherentUncomputeCodes_sub_le {ι : Type*}
    {ℓ m uOff outOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B) (α : ι → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnorm : ∑ i ∈ B, ‖α i‖ ^ 2 ≤ 1)
    (hfail : ∀ i ∈ B, uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i) ≤ δ) :
    ‖(Circuit.ofCodes W (coherentUncomputeCodes ℓ m uOff outOff gs)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i)))) -
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))‖ ≤
      Real.sqrt 2 * Real.sqrt δ := by
  rw [norm_eval_coherentUncomputeCodes_sub_eq hu hm hout hW hgs B enc f hf_inj α]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg 2)
  calc ∑ i ∈ B, ‖α i‖ ^ 2 * uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)
      ≤ ∑ i ∈ B, ‖α i‖ ^ 2 * δ :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfail i hi) (sq_nonneg _)
    _ = (∑ i ∈ B, ‖α i‖ ^ 2) * δ := (Finset.sum_mul B _ δ).symm
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hnorm hδ
    _ = δ := one_mul δ

/-- **Forward computation followed by coherent quantum uncomputation**: composing a forward circuit
`F` mapping `|enc i⟩|0⟩|0⟩ ↦ |enc i⟩|f i⟩|0⟩` with `coherentUncomputeCodes` achieves the exact
same sharp `√2 * √(∑ ‖α i‖² δ_i)` `L²` distance from `∑ α i |0⟩|f i⟩|0⟩`. -/
theorem norm_eval_forward_coherentUncomputeCodes_sub_eq {ι : Type*}
    {ℓ m uOff outOff wU W : ℕ} {F gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B)
    (hF : ∀ i ∈ B, (Circuit.ofCodes W F).eval
        (ket (inputState W (List.ofFn (enc i) ++ List.ofFn (0 : BitString m)))) =
      ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i))))
    (α : ι → ℂ) :
    ‖(Circuit.ofCodes W (F ++ coherentUncomputeCodes ℓ m uOff outOff gs)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (0 : BitString m)))) -
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))‖ =
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)) := by
  have hstep : (Circuit.ofCodes W F).eval
      (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (0 : BitString m)))) =
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul, hF i hi]
  rw [Circuit.ofCodes_append, Circuit.eval_append, hstep]
  exact norm_eval_coherentUncomputeCodes_sub_eq hu hm hout hW hgs B enc f hf_inj α

/-! ### 2. `CloseTo`, measurement-distribution, and density-operator bounds -/

private theorem norm_sum_inputXY_of_injOn {ι : Type*} {ℓ m W : ℕ} (hW : ℓ + m ≤ W)
    {B : Finset ι} (enc : ι → BitString ℓ) {f : ι → BitString m} (hf_inj : Set.InjOn f B)
    {α : ι → ℂ} (hunit : ∑ i ∈ B, ‖α i‖ ^ 2 = 1) :
    ‖∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i)))‖ = 1 := by
  have hinj : Set.InjOn
      (fun i => inputState W (List.ofFn (enc i) ++ List.ofFn (f i))) B := by
    intro i₁ h₁ i₂ h₂ heq
    refine hf_inj h₁ h₂ (funext fun j => ?_)
    have hj := congrArg (fun X => readBit X (ℓ + j.val)) heq
    simp only [readBit_inputState_append hW, dite_eq_right (by omega : ¬ℓ + j.val < ℓ),
      dite_eq_left (by omega : ℓ + j.val < ℓ + m), Nat.add_sub_cancel_left] at hj
    exact hj
  rw [norm_sum_smul_ket_of_injOn hinj α, hunit, Real.sqrt_one]

/-- **`CloseTo` measurement-distribution bound for coherent quantum uncomputation**: for any unit
superposition over an injective domain `B`, any post-uncomputation unitary circuit `post`, and any
classical readout `out`, measuring after `coherentUncomputeCodes ++ post` lies within `CloseTo`
distance `√2 * √(∑ i ∈ B, ‖α i‖² * uncomputeFailProb ...)` of measuring `post` on the ideal
clean uncomputed state. -/
theorem closeTo_measureOut_coherentUncomputeCodes {ι β : Type*}
    {ℓ m uOff outOff wU W : ℕ} {gs post : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B) (α : ι → ℂ)
    (hunit : ∑ i ∈ B, ‖α i‖ ^ 2 = 1) (out : (Fin W → Bool) → β) :
    ∃ (hψ : ‖(Circuit.ofCodes W (coherentUncomputeCodes ℓ m uOff outOff gs ++ post)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i))))‖ = 1)
      (hφ : ‖(Circuit.ofCodes W post).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i))))‖ =
        1),
      CloseTo (measureOut _ hψ out) (measureOut _ hφ out)
        (ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
          uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)))) := by
  have hψ0 := norm_sum_inputXY_of_injOn (by omega : ℓ + m ≤ W) enc hf_inj hunit
  have hφ0 := norm_sum_inputXY_of_injOn (by omega : ℓ + m ≤ W) (fun _ => 0) hf_inj hunit
  refine ⟨by rw [Circuit.norm_eval, hψ0], by rw [Circuit.norm_eval, hφ0],
    closeTo_measureOut_of_norm_sub_le _ _ out ?_⟩
  rw [Circuit.ofCodes_append, Circuit.eval_append, ← map_sub, Circuit.norm_eval,
    norm_eval_coherentUncomputeCodes_sub_eq hu hm hout hW hgs B enc f hf_inj α]

/-- **Event-probability bound for coherent quantum uncomputation**: every computational-basis
measurement event `S` shifts by at most `√2 * √(∑ i ∈ B, ‖α i‖² * uncomputeFailProb ...)`. -/
theorem abs_measureProb_coherentUncomputeCodes_sub_le {ι : Type*}
    {ℓ m uOff outOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B) (α : ι → ℂ)
    (hunit : ∑ i ∈ B, ‖α i‖ ^ 2 = 1) (S : Finset (Fin W → Bool)) :
    |measureProb ((Circuit.ofCodes W (coherentUncomputeCodes ℓ m uOff outOff gs)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i))))) S -
      measureProb
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))) S| ≤
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)) :=
  (abs_measureProb_sub_le_norm_sub
    (by rw [Circuit.norm_eval, norm_sum_inputXY_of_injOn (by omega : ℓ + m ≤ W) enc hf_inj hunit])
    (norm_sum_inputXY_of_injOn (by omega : ℓ + m ≤ W) (fun _ => 0) hf_inj hunit) S).trans_eq
    (norm_eval_coherentUncomputeCodes_sub_eq hu hm hout hW hgs B enc f hf_inj α)

/-- **Density-operator trace-distance bound for coherent quantum uncomputation**: the pure-state
density matrix after `coherentUncomputeCodes` lies within trace distance
`√2 * √(∑ i ∈ B, ‖α i‖² * uncomputeFailProb ...)` of the ideal clean pure state. -/
theorem traceDistance_pureState_coherentUncomputeCodes_le {ι : Type*}
    {ℓ m uOff outOff wU W : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B) (α : ι → ℂ)
    (hunit : ∑ i ∈ B, ‖α i‖ ^ 2 = 1) :
    traceDistance
        (pureState ((Circuit.ofCodes W (coherentUncomputeCodes ℓ m uOff outOff gs)).eval
          (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i))))))
        (pureState
          (∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i))))) ≤
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)) := by
  refine (traceDistance_pureState_le_norm_sub_smul (z := (1 : ℂ))
    (by rw [Circuit.norm_eval, norm_sum_inputXY_of_injOn (by omega : ℓ + m ≤ W) enc hf_inj hunit])
    (norm_sum_inputXY_of_injOn (by omega : ℓ + m ≤ W) (fun _ => 0) hf_inj hunit)
    norm_one).trans_eq ?_
  rw [one_smul, norm_eval_coherentUncomputeCodes_sub_eq hu hm hout hW hgs B enc f hf_inj α]

/-- **Reduced density-operator trace-distance bound**: tracing out the trailing ancilla register
`Fin a` preserves the `√2 * √(∑ i ∈ B, ‖α i‖² * uncomputeFailProb ...)` bound by
data processing for `traceDistance`. -/
theorem traceDistance_partialTraceRight_coherentUncomputeCodes_le {ι : Type*}
    {ℓ m uOff outOff wU k a : ℕ} {gs : List GateCode}
    (hu : ℓ + m ≤ uOff) (hm : m ≤ wU) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ k + a)
    (hgs : ∀ g ∈ gs, g.WellFormed wU) (B : Finset ι) (enc : ι → BitString ℓ)
    (f : ι → BitString m) (hf_inj : Set.InjOn f B) (α : ι → ℂ)
    (hunit : ∑ i ∈ B, ‖α i‖ ^ 2 = 1) :
    let e := Fin.appendEquiv k a
    let ρ := (pureState ((Circuit.ofCodes (k + a) (coherentUncomputeCodes ℓ m uOff outOff gs)).eval
      (∑ i ∈ B, α i • ket (inputState (k + a) (List.ofFn (enc i) ++ List.ofFn (f i)))))).submatrix
      e e
    let σ := (pureState
      (∑ i ∈ B, α i • ket (inputState (k + a) (List.ofFn (0 : BitString ℓ) ++
        List.ofFn (f i))))).submatrix e e
    traceDistance (partialTraceRight ρ) (partialTraceRight σ) ≤
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        uncomputeFailProb wU ℓ outOff hout gs (List.ofFn (f i)) (enc i)) := by
  intro e ρ σ
  refine (traceDistance_partialTraceRight_le ρ σ).trans ?_
  rw [traceDistance_submatrix_equiv]
  exact traceDistance_pureState_coherentUncomputeCodes_le hu hm hout hW hgs B enc f hf_inj α hunit

/-! ### 3. Multi-bit `UniformCircuitFamily` and `UniformChannelCircuitFamily` readout -/

namespace UniformCircuitFamily

/-- Multi-bit output failure probability of `F` on `x` against `target`. -/
@[expose] noncomputable def failProbOut (F : UniformCircuitFamily) (outLen : ℕ)
    (x : List Bool) (hout : outLen ≤ F.width x.length) (target : BitString outLen) : ℝ :=
  uncomputeFailProb (F.width x.length) outLen 0 (by simpa using hout) (F.gates x.length) x target

/-- Coherent uncomputation circuit built from a fixed-input-width `UniformCircuitFamily` `F`. -/
@[expose] def coherentUncomputeCodes (F : UniformCircuitFamily) (ℓ m uOff : ℕ) : List GateCode :=
  Quantum.coherentUncomputeCodes ℓ m uOff 0 (F.gates m)

/-- Well-formedness of `UniformCircuitFamily.coherentUncomputeCodes`. -/
theorem wellFormed_coherentUncomputeCodes (F : UniformCircuitFamily) {ℓ m uOff W : ℕ}
    (hu : ℓ + m ≤ uOff) (hℓ : ℓ ≤ F.width m) (hW : uOff + F.width m ≤ W) :
    ∀ g ∈ F.coherentUncomputeCodes ℓ m uOff, g.WellFormed W :=
  Quantum.wellFormed_coherentUncomputeCodes hu (F.le_width m) (by simpa using hℓ) hW
    (F.wellFormed m)

/-- Polynomial-time generation of `UniformCircuitFamily.coherentUncomputeCodes`. -/
@[fun_prop]
theorem computableInPolyTime_coherentUncomputeCodes (F : UniformCircuitFamily)
    {γ : Type} {enc : γ ↪ List Bool} {ℓ m uOff : γ → ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hu : ComputableInPolyTime uOff enc encUnary) :
    ComputableInPolyTime (fun c => F.coherentUncomputeCodes (ℓ c) (m c) (uOff c))
      enc (encList encGateCode) :=
  Quantum.computableInPolyTime_coherentUncomputeCodes hℓ hm hu (const 0)
    (F.computableInPolyTime_gates.comp hm)

/-- Sharp `√2 * √δ` coherent uncomputation identity for a fixed-width `UniformCircuitFamily`. -/
theorem norm_eval_coherentUncomputeCodes_sub_eq {ι : Type*}
    (F : UniformCircuitFamily) {ℓ m uOff W : ℕ}
    (hu : ℓ + m ≤ uOff) (hℓ : ℓ ≤ F.width m) (hW : uOff + F.width m ≤ W)
    (B : Finset ι) (enc : ι → BitString ℓ) (f : ι → BitString m) (hf_inj : Set.InjOn f B)
    (α : ι → ℂ) :
    ‖(Circuit.ofCodes W (F.coherentUncomputeCodes ℓ m uOff)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i)))) -
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))‖ =
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        F.failProbOut ℓ (List.ofFn (f i)) (by simpa using hℓ) (enc i)) := by
  have h := Quantum.norm_eval_coherentUncomputeCodes_sub_eq hu (F.le_width m)
    (by simpa using hℓ : 0 + ℓ ≤ F.width m) hW (F.wellFormed m) B enc f hf_inj α
  simpa [coherentUncomputeCodes, failProbOut, List.length_ofFn] using h

end UniformCircuitFamily

namespace UniformChannelCircuitFamily

/-- Multi-bit output failure probability of a channel circuit family `F` on `x`. -/
@[expose] noncomputable def failProbOut (F : UniformChannelCircuitFamily) (outLen : ℕ)
    (x : List Bool) (hout : outLen ≤ F.width x.length) (target : BitString outLen) : ℝ :=
  F.measureProb x (Finset.univ.filter fun y => y ∘ Fin.castLE hout ≠ target)

/-- **Exact multi-bit failure probability preservation under `toCircuitFamily`**: compiling a
`UniformChannelCircuitFamily` via deferred measurement and real-encoding lowering preserves its
multi-bit output failure probability identically. -/
theorem failProbOut_toCircuitFamily (F : UniformChannelCircuitFamily) (outLen : ℕ)
    (x : List Bool) (hout : outLen ≤ F.width x.length) (target : BitString outLen) :
    F.toCircuitFamily.failProbOut outLen x (hout.trans (F.width_le_toCircuitFamily x.length))
        target =
      F.failProbOut outLen x hout target := by
  let S : Finset (Fin (F.width x.length) → Bool) :=
    Finset.univ.filter fun y => y ∘ Fin.castLE hout ≠ target
  have hset :
      (Finset.univ.filter fun z : Fin (F.toCircuitFamily.width x.length) → Bool =>
        z ∘ blockEmb 0 (by simpa using hout.trans (F.width_le_toCircuitFamily x.length)) ≠
          target) =
      Finset.univ.filter fun z : Fin (F.toCircuitFamily.width x.length) → Bool =>
        z ∘ Fin.castLE (F.width_le_toCircuitFamily x.length) ∈ S := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcomp : z ∘ blockEmb 0 (by simpa using hout.trans (F.width_le_toCircuitFamily x.length)) =
        (z ∘ Fin.castLE (F.width_le_toCircuitFamily x.length)) ∘ Fin.castLE hout :=
      funext fun i => congrArg z (Fin.ext (by simp [blockEmb]))
    rw [hcomp]
  rw [UniformCircuitFamily.failProbOut, uncomputeFailProb, hset, failProbOut]
  exact F.measureProb_toCircuitFamily x S

/-- Coherent uncomputation circuit for a `UniformChannelCircuitFamily` via `toCircuitFamily`. -/
@[expose] def coherentUncomputeCodes (F : UniformChannelCircuitFamily) (ℓ m uOff : ℕ) :
    List GateCode :=
  F.toCircuitFamily.coherentUncomputeCodes ℓ m uOff

/-- Sharp `√2 * √δ` coherent uncomputation identity for a `UniformChannelCircuitFamily`, expressed
directly in terms of its density-matrix multi-bit failure probability `failProbOut`. -/
theorem norm_eval_coherentUncomputeCodes_sub_eq {ι : Type*}
    (F : UniformChannelCircuitFamily) {ℓ m uOff W : ℕ}
    (hu : ℓ + m ≤ uOff) (hℓ : ℓ ≤ F.width m) (hW : uOff + F.toCircuitFamily.width m ≤ W)
    (B : Finset ι) (enc : ι → BitString ℓ) (f : ι → BitString m) (hf_inj : Set.InjOn f B)
    (α : ι → ℂ) :
    ‖(Circuit.ofCodes W (F.coherentUncomputeCodes ℓ m uOff)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i)))) -
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))‖ =
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        F.failProbOut ℓ (List.ofFn (f i)) (by simpa using hℓ) (enc i)) := by
  have hℓ' : ℓ ≤ F.toCircuitFamily.width m := hℓ.trans (F.width_le_toCircuitFamily m)
  rw [coherentUncomputeCodes,
    F.toCircuitFamily.norm_eval_coherentUncomputeCodes_sub_eq hu hℓ' hW B enc f hf_inj α]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.failProbOut_toCircuitFamily ℓ (List.ofFn (f i)) (by simpa using hℓ) (enc i)]

end UniformChannelCircuitFamily

/-! ### 4. Sequential classical-quantum deferred-measurement composition -/

/-- **Exact `PMF` semantics of one deferred-measurement stage**: preparing a fresh block
`ℓ .. ℓ + m - 1` via classical reversible codes `R` (reading prefix wires `0 .. ℓ - 1` strictly
read-only) and running a quantum circuit `D` on that block yields the exact `PMF.bind` of the
pre-stage measurement with `Circuit.measure D (g X)`. -/
theorem measure_eval_stage_eq_bind {V ℓ m : ℕ} (h : ℓ + m ≤ V) {R : List GateCode}
    (hR : IsClassical V R) {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ‖ψ‖ = 1) (hsupp : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X)
    (hψ' : ‖Circuit.eval (Circuit.mapWires (blockEmb ℓ h) D)
        (Circuit.eval (Circuit.ofCodes V R) ψ)‖ = 1) :
    measure (Circuit.eval (Circuit.mapWires (blockEmb ℓ h) D)
        (Circuit.eval (Circuit.ofCodes V R) ψ)) hψ' =
      (measure ψ hψ).bind fun X =>
        (Circuit.measure D (g X)).map fun z => glue (blockEmb ℓ h) z X := by
  ext Y
  rw [measure_apply, PMF.bind_apply, tsum_fintype]
  have hmp := Circuit.measureProb_stage h hR hRg D hsupp {Y}
  simp only [measureProb, Finset.sum_singleton, Finset.mem_singleton] at hmp
  rw [hmp, ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun z _ => by split_ifs <;> positivity)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [measure_apply, PMF.map_apply, tsum_fintype,
    ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> positivity]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hY : glue (blockEmb ℓ h) z X = Y
  · simp [hY, Circuit.measure_apply, Circuit.run, Circuit.eval_ket_apply]
  · simp [hY, Ne.symm hY]

/-- One sequential round of classical-quantum deferred measurement: classical reversible query
preparation `prepCodes` writes the round's oracle input onto a fresh block of `width` qubits
(leaving all earlier transcript blocks read-only), and `oracleCodes` runs on that fresh block. -/
structure DeferredRound where
  /-- Width of the fresh quantum oracle register allocated for this round. -/
  width : ℕ
  /-- Classical reversible circuit writing the round's query onto the fresh block. -/
  prepCodes : List GateCode
  /-- Well-formed quantum oracle circuit on `width` qubits. -/
  oracleCodes : List GateCode
  deriving DecidableEq, Inhabited

/-- Length-framed encoding and total polynomial-time decoder for `DeferredRound`. -/
dec_structure encDeferredRound decDeferredRound : DeferredRound where
  width : Decoder.unary,
  prepCodes : decGateCode.list,
  oracleCodes : decGateCode.list

/-- Total qubit offset reached after allocating fresh blocks for deferred rounds from `off`. -/
@[expose] def deferredRoundsWidth (off : ℕ) : List DeferredRound → ℕ
  | [] => off
  | r :: rs => deferredRoundsWidth (off + r.width) rs

/-- Purely unitary `GateCode` circuit implementing sequential deferred-measurement rounds. -/
@[expose] def deferredRoundsCodes (off : ℕ) : List DeferredRound → List GateCode
  | [] => []
  | r :: rs =>
    r.prepCodes ++ r.oracleCodes.map (GateCode.shift off) ++
      deferredRoundsCodes (off + r.width) rs

@[simp, scoped grind =] theorem deferredRoundsWidth_nil (off : ℕ) :
    deferredRoundsWidth off [] = off := rfl

@[simp, scoped grind =] theorem deferredRoundsWidth_cons (off : ℕ) (r : DeferredRound)
    (rs : List DeferredRound) :
    deferredRoundsWidth off (r :: rs) = deferredRoundsWidth (off + r.width) rs := rfl

@[simp, scoped grind =] theorem deferredRoundsCodes_nil (off : ℕ) :
    deferredRoundsCodes off [] = [] := rfl

@[simp, scoped grind =] theorem deferredRoundsCodes_cons (off : ℕ) (r : DeferredRound)
    (rs : List DeferredRound) :
    deferredRoundsCodes off (r :: rs) =
      r.prepCodes ++ r.oracleCodes.map (GateCode.shift off) ++
        deferredRoundsCodes (off + r.width) rs := rfl

/-- `deferredRoundsWidth off rs` is additive in `off`. -/
theorem deferredRoundsWidth_add (a b : ℕ) (rs : List DeferredRound) :
    deferredRoundsWidth (a + b) rs = a + deferredRoundsWidth b rs := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [deferredRoundsWidth_cons, Nat.add_assoc, ih]

/-- Specification that a list of `DeferredRound`s uses disjoint fresh blocks inside `V` qubits,
leaves earlier registers read-only, and runs well-formed oracle circuits. -/
@[expose] def DeferredRoundsValid (V : ℕ) :
    (off : ℕ) → (rs : List DeferredRound) →
      ((i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool) → Prop
  | off, [], _ => off ≤ V
  | off, r :: rs, q =>
    (off + r.width ≤ V) ∧
    IsClassical V r.prepCodes ∧
    (∀ h : off + r.width ≤ V, ∀ X, ZeroFrom off X →
      classicalRun r.prepCodes X = glue (blockEmb off h) (q ⟨0, by simp⟩ X) X) ∧
    (∀ g ∈ r.oracleCodes, g.WellFormed r.width) ∧
    DeferredRoundsValid V (off + r.width) rs fun i => q i.succ

/-- Exact sequential classical-hybrid `PMF` semantics of a list of deferred-measurement rounds
starting from an initial distribution `μ` over basis states. -/
@[expose] noncomputable def evalDeferredRoundsPMF (V : ℕ) :
    (off : ℕ) → (rs : List DeferredRound) →
      (q : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool) →
      DeferredRoundsValid V off rs q → PMF (Fin V → Bool) → PMF (Fin V → Bool)
  | _, [], _, _, μ => μ
  | off, r :: rs, q, hv, μ =>
    evalDeferredRoundsPMF V (off + r.width) rs (fun i => q i.succ) hv.2.2.2.2 <|
      μ.bind fun X =>
        (Circuit.measure (Circuit.ofCodes r.width r.oracleCodes) (q ⟨0, by simp⟩ X)).map fun z =>
          glue (blockEmb off hv.1) z X

/-- Every gate in `deferredRoundsCodes off rs` is well formed on `V` qubits whenever
`DeferredRoundsValid V off rs q` holds. -/
theorem wellFormed_deferredRoundsCodes {V off : ℕ} {rs : List DeferredRound}
    {q : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid V off rs q) :
    ∀ g ∈ deferredRoundsCodes off rs, g.WellFormed V := by
  induction rs generalizing off with
  | nil => intro g hg; simp at hg
  | cons r rs ih =>
    obtain ⟨h, hcls, _, horc, hrest⟩ := hv
    intro g hg
    simp only [deferredRoundsCodes_cons, List.mem_append, List.mem_map] at hg
    rcases hg with (hg | ⟨g₀, hg₀, rfl⟩) | hg
    · exact (hcls g hg).2
    · exact (horc g₀ hg₀).shift h
    · exact ih hrest g hg

private theorem measure_eval_deferredRoundsCodes_aux {V off : ℕ} {rs : List DeferredRound}
    {q : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid V off rs q) {ψ : Qubits V} (hψ : ‖ψ‖ = 1)
    (hsupp : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom off X) :
    ∀ hψ' : ‖(Circuit.ofCodes V (deferredRoundsCodes off rs)).eval ψ‖ = 1,
      measure ((Circuit.ofCodes V (deferredRoundsCodes off rs)).eval ψ) hψ' =
        evalDeferredRoundsPMF V off rs q hv (measure ψ hψ) := by
  induction rs generalizing off ψ with
  | nil =>
    intro hψ'
    simp [deferredRoundsCodes_nil, evalDeferredRoundsPMF]
  | cons r rs ih =>
    obtain ⟨h, hcls, hprep, horc, hrest⟩ := hv
    intro hψ'
    set ψ₁ : Qubits V := Circuit.eval (Circuit.mapWires (blockEmb off h)
      (Circuit.ofCodes r.width r.oracleCodes)) (Circuit.eval (Circuit.ofCodes V r.prepCodes) ψ)
    have hψ₁ : ‖ψ₁‖ = 1 := by simp [ψ₁, hψ]
    have hsupp₁ : ∀ Y, ψ₁.ofLp Y ≠ 0 → ZeroFrom (off + r.width) Y := fun Y hY =>
      Circuit.zeroFrom_of_eval_stage h hcls (hprep h) _ hsupp Y hY
    have heq : (Circuit.ofCodes V (deferredRoundsCodes off (r :: rs))).eval ψ =
        (Circuit.ofCodes V (deferredRoundsCodes (off + r.width) rs)).eval ψ₁ := by
      simp only [deferredRoundsCodes_cons, Circuit.ofCodes_append, Circuit.eval_append,
        Circuit.ofCodes_map_shift h horc, ψ₁]
    have h1 := measure_eval_stage_eq_bind h hcls (hprep h) (Circuit.ofCodes r.width r.oracleCodes)
      hψ hsupp hψ₁
    have h2 := ih hrest hψ₁ hsupp₁ (heq ▸ hψ')
    simpa only [evalDeferredRoundsPMF, ← h1, ← heq] using h2

/-- **Exact multi-round deferred-measurement `PMF` identity**: running `deferredRoundsCodes off rs`
on a basis state `|X₀⟩` with `ZeroFrom off X₀` produces the exact same measurement distribution as
the sequential classical-hybrid `PMF.bind` chain `evalDeferredRoundsPMF`. -/
theorem measure_run_deferredRoundsCodes {V off : ℕ} {rs : List DeferredRound}
    {q : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid V off rs q) {X₀ : Fin V → Bool} (hX₀ : ZeroFrom off X₀) :
    Circuit.measure (Circuit.ofCodes V (deferredRoundsCodes off rs)) X₀ =
      evalDeferredRoundsPMF V off rs q hv (PMF.pure X₀) := by
  have h := measure_eval_deferredRoundsCodes_aux hv (ψ := ket X₀) (norm_ket X₀)
    (fun X hX => by
      have hEq : X = X₀ := by
        by_contra hne
        exact hX (by simp [ket_apply, hne])
      exact hEq ▸ hX₀) (Circuit.norm_run _ _)
  simpa only [Circuit.measure, Circuit.run, measure_ket] using h

/-- Exact `ZeroFrom` support preservation across sequential deferred-measurement rounds. -/
theorem zeroFrom_of_eval_deferredRoundsCodes {V off : ℕ} {rs : List DeferredRound}
    {q : (i : Fin rs.length) → (Fin V → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid V off rs q) {ψ : Qubits V}
    (hsupp : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom off X) (Y : Fin V → Bool)
    (hY : ((Circuit.ofCodes V (deferredRoundsCodes off rs)).eval ψ).ofLp Y ≠ 0) :
    ZeroFrom (deferredRoundsWidth off rs) Y := by
  induction rs generalizing off ψ with
  | nil =>
    simp only [deferredRoundsCodes_nil, Circuit.ofCodes_nil, Circuit.eval_nil] at hY
    exact hsupp Y hY
  | cons r rs ih =>
    obtain ⟨h, hcls, hprep, horc, hrest⟩ := hv
    have hY' : ((Circuit.ofCodes V (deferredRoundsCodes (off + r.width) rs)).eval
        (Circuit.eval (Circuit.mapWires (blockEmb off h) (Circuit.ofCodes r.width r.oracleCodes))
          (Circuit.eval (Circuit.ofCodes V r.prepCodes) ψ))).ofLp Y ≠ 0 := by
      simpa only [deferredRoundsCodes_cons, Circuit.ofCodes_append, Circuit.eval_append,
        Circuit.ofCodes_map_shift h horc] using hY
    exact ih hrest (fun Z hZ => Circuit.zeroFrom_of_eval_stage h hcls (hprep h) _ hsupp Z hZ) hY'

/-- **Coherent uncomputation of a sequential multi-round deferred-measurement solver**: when the
unitary circuit `U` consists of `deferredRoundsCodes m rs` (keeping every intermediate oracle
output block `O_1, …, O_R` strictly read-only) followed by classical postprocessing `postCodes`
writing `postOut` onto output wires `outOff .. outOff + ℓ - 1`, coherent uncomputation achieves
exact `L²` error `√2 * √(∑ i ∈ B, ‖α i‖² * P_{evalDeferredRoundsPMF}[postOut ≠ enc i])`. -/
theorem norm_eval_coherentUncompute_deferredRounds_eq {ι : Type*}
    {ℓ m uOff outOff wU W : ℕ} {rs : List DeferredRound} {postCodes : List GateCode}
    (hu : ℓ + m ≤ uOff) (hout : outOff + ℓ ≤ wU) (hW : uOff + wU ≤ W)
    {q : (i : Fin rs.length) → (Fin wU → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid wU m rs q) (hpost : IsClassical wU postCodes)
    (postOut : (Fin wU → Bool) → BitString ℓ)
    (hpost_out : ∀ Y, ZeroFrom (deferredRoundsWidth m rs) Y →
      classicalRun postCodes Y ∘ blockEmb outOff hout = postOut Y)
    (B : Finset ι) (enc : ι → BitString ℓ) (f : ι → BitString m) (hf_inj : Set.InjOn f B)
    (α : ι → ℂ) :
    let U := deferredRoundsCodes m rs ++ postCodes
    ‖(Circuit.ofCodes W (coherentUncomputeCodes ℓ m uOff outOff U)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (f i)))) -
      ∑ i ∈ B, α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f i)))‖ =
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B, ‖α i‖ ^ 2 *
        ((evalDeferredRoundsPMF wU m rs q hv
          (PMF.pure (inputState wU (List.ofFn (f i))))).toOuterMeasure
            {Y | postOut Y ≠ enc i}).toReal) := by
  intro U
  have hm : m ≤ wU := match rs, q, hv with
    | [], _, hv => hv
    | _ :: _, _, ⟨h, _⟩ => Nat.le_of_add_right_le h
  have hUwf : ∀ g ∈ U, g.WellFormed wU := List.forall_mem_append.mpr
    ⟨wellFormed_deferredRoundsCodes hv, fun g hg => (hpost g hg).2⟩
  rw [norm_eval_coherentUncomputeCodes_sub_eq hu hm hout hW hUwf B enc f hf_inj α]
  congr 2
  refine Finset.sum_congr rfl fun i _ => congrArg (‖α i‖ ^ 2 * ·) ?_
  have hzero : ZeroFrom m (inputState wU (List.ofFn (f i))) :=
    zeroFrom_iff_readBit.mpr fun j hj => readBit_inputState_of_le (by simp [hj])
  set ψ := Circuit.run (Circuit.ofCodes wU (deferredRoundsCodes m rs))
    (inputState wU (List.ofFn (f i)))
  have hprob : uncomputeFailProb wU ℓ outOff hout U (List.ofFn (f i)) (enc i) =
      measureProb ψ (Finset.univ.filter fun Y => postOut Y ≠ enc i) := by
    rw [uncomputeFailProb, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.measureProb_eval_ofCodes hpost, measureProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (Circuit.ofCodes wU (deferredRoundsCodes m rs)).eval
        (ket (inputState wU (List.ofFn (f i)))) = ψ from rfl]
    by_cases h0 : ψ.ofLp Y = 0
    · simp [h0]
    · have hYz := zeroFrom_of_eval_deferredRoundsCodes hv
        (fun X hX => by
          have hEq : X = inputState wU (List.ofFn (f i)) := by
            by_contra hne
            exact hX (by simp [ket_apply, hne])
          exact hEq ▸ hzero) Y h0
      simp [hpost_out Y hYz]
  rw [hprob, ← measure_run_deferredRoundsCodes hv hzero]
  have hmeas := measure_toOuterMeasure_apply ψ (Circuit.norm_run _ _)
    (Finset.univ.filter fun Y => postOut Y ≠ enc i)
  have hcoe : (↑(Finset.univ.filter fun Y : Fin wU → Bool => postOut Y ≠ enc i) :
      Set (Fin wU → Bool)) = {Y | postOut Y ≠ enc i} := by
    ext Y
    simp
  rw [hcoe] at hmeas
  change _ = ((measure ψ (Circuit.norm_run _ _)).toOuterMeasure {Y | postOut Y ≠ enc i}).toReal
  rw [hmeas, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- Polynomial-time computation of `deferredRoundsWidth`. -/
@[fun_prop]
theorem computableInPolyTime_deferredRoundsWidth :
    ComputableInPolyTime (fun p : ℕ × List DeferredRound => deferredRoundsWidth p.1 p.2)
      (encProd encUnary (encList encDeferredRound)) encUnary := by
  have hfold_eq (off : ℕ) (rs : List DeferredRound) :
      deferredRoundsWidth off rs = rs.foldl (fun acc r => acc + r.width) off := by
    induction rs generalizing off with
    | nil => rfl
    | cons r rs ih => simp [ih]
  have hbound : PolyBounded (fun p : ℕ × List DeferredRound =>
      (encProd encUnary (encList encDeferredRound) p).length)
      (fun p => p.1 + (encList encDeferredRound p.2).length) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (fst encUnary (encList encDeferredRound)).polyBounded_length.add
        (snd encUnary (encList encDeferredRound)).polyBounded_length
  have hstep : ComputableInPolyTime (fun p : ℕ × DeferredRound => p.1 + p.2.width)
      (encProd encUnary encDeferredRound) encUnary := by
    polytime
  have hfold := foldl' (encA := encDeferredRound) (encL := encList encDeferredRound)
    (encB := encUnary) (list := Prod.snd) (init := Prod.fst) (step := fun acc r => acc + r.width)
    (snd encUnary (encList encDeferredRound)) (fst encUnary (encList encDeferredRound)) hstep
    hbound (fun p i _ => by
      simp only [encUnary_apply, List.length_replicate]
      have hle : ∀ l : List DeferredRound, ∀ init,
          l.foldl (fun acc r => acc + r.width) init ≤
            init + (encList encDeferredRound l).length := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons r l ih =>
          intro init
          have hrw := encDeferredRound_width_length_le r
          have h1 := ih (init + r.width)
          rw [List.foldl_cons]
          enc_len at hrw h1 ⊢
      have hsub : (encList encDeferredRound (p.2.take i)).length ≤
          (encList encDeferredRound p.2).length := by
        have hcat := List.take_append_drop i p.2
        conv_rhs => rw [← hcat, encList_append, List.length_append]
        exact Nat.le_add_right _ _
      exact (hle (p.2.take i) p.1).trans (Nat.add_le_add_left hsub p.1))
  exact hfold.of_enc_eq fun p => congrArg encUnary (hfold_eq p.1 p.2)

/-- Compositional polynomial-time rule for `deferredRoundsWidth`. -/
@[fun_prop]
theorem computableInPolyTime_deferredRoundsWidth_comp {γ : Type} {enc : γ ↪ List Bool}
    {off : γ → ℕ} {rs : γ → List DeferredRound}
    (hoff : ComputableInPolyTime off enc encUnary)
    (hrs : ComputableInPolyTime rs enc (encList encDeferredRound)) :
    ComputableInPolyTime (fun c => deferredRoundsWidth (off c) (rs c)) enc encUnary :=
  computableInPolyTime_deferredRoundsWidth.comp (hoff.prod hrs)

/-- Polynomial-time compilation of `deferredRoundsCodes`. -/
@[fun_prop]
theorem computableInPolyTime_deferredRoundsCodes :
    ComputableInPolyTime (fun p : ℕ × List DeferredRound => deferredRoundsCodes p.1 p.2)
      (encProd encUnary (encList encDeferredRound)) (encList encGateCode) := by
  let body (p : ℕ × List DeferredRound) (i : ℕ) : List GateCode :=
    let r := p.2.getD i default
    r.prepCodes ++ r.oracleCodes.map (GateCode.shift (deferredRoundsWidth p.1 (p.2.take i)))
  have hflat (off : ℕ) (rs : List DeferredRound) :
      deferredRoundsCodes off rs = (List.range rs.length).flatMap (body (off, rs)) := by
    induction rs generalizing off with
    | nil => rfl
    | cons r rs ih =>
      rw [deferredRoundsCodes_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      simp only [body, List.getD_cons_zero, List.take_zero, deferredRoundsWidth_nil]
      refine congrArg (r.prepCodes ++ r.oracleCodes.map (GateCode.shift off) ++ ·) ?_
      rw [ih (off + r.width)]
      refine List.flatMap_congr fun i _ => ?_
      simp only [body, List.getD_cons_succ, List.take_succ_cons, deferredRoundsWidth_cons]
  have hrange : ComputableInPolyTime (fun p : ℕ × List DeferredRound => List.range p.2.length)
      (encProd encUnary (encList encDeferredRound)) (encList encUnary) := by
    polytime
  have hbody : ComputableInPolyTime (fun q : (ℕ × List DeferredRound) × ℕ => body q.1 q.2)
      (encProd (encProd encUnary (encList encDeferredRound)) encUnary)
      (encList encGateCode) := by
    polytime [body, GateCode.shift, GateCode.relabel]
  exact (flatMapWithInput (encA := encUnary) (encB := encGateCode) hrange hbody).of_enc_eq
    fun p => congrArg (encList encGateCode) (hflat p.1 p.2)

/-- Compositional polynomial-time rule for `deferredRoundsCodes`. -/
@[fun_prop]
theorem computableInPolyTime_deferredRoundsCodes_comp {γ : Type} {enc : γ ↪ List Bool}
    {off : γ → ℕ} {rs : γ → List DeferredRound}
    (hoff : ComputableInPolyTime off enc encUnary)
    (hrs : ComputableInPolyTime rs enc (encList encDeferredRound)) :
    ComputableInPolyTime (fun c => deferredRoundsCodes (off c) (rs c))
      enc (encList encGateCode) :=
  computableInPolyTime_deferredRoundsCodes.comp (hoff.prod hrs)

/-! ### 5. Concrete small-qubit non-vacuity witnesses -/

section Witnesses

/-- `n = 1` zero-error witness: `gs = []` uncomputes `(|0⟩|0⟩ + |1⟩|1⟩) / √2` with error `0`. -/
private example :
    let α : BitString 1 → ℂ := fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ‖(Circuit.ofCodes 3 (coherentUncomputeCodes 1 1 2 0 [])).eval
        (∑ x : BitString 1, α x • ket (inputState 3 (List.ofFn x ++ List.ofFn x))) -
      ∑ x : BitString 1,
        α x • ket (inputState 3 (List.ofFn (0 : BitString 1) ++ List.ofFn x))‖ = 0 := by
  intro α
  rw [norm_eval_coherentUncomputeCodes_sub_eq (wU := 1) (by omega) le_rfl (by omega) (by omega)
    (by simp) Finset.univ (fun x => x) (fun x => x) (Set.injOn_id _) α]
  have h0 (x : BitString 1) : uncomputeFailProb 1 1 0 (by omega) [] (List.ofFn x) x = 0 := by
    rw [uncomputeFailProb, Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
      ite_eq_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact funext fun i => by fin_cases i; simp [blockEmb, inputState]
  simp only [h0, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]

/-- `n = 1` sharp nonzero-error witness: Hadamard has `δ = 1/2` and attains `√2 * √(1/2) = 1`. -/
private example :
    let gs : List GateCode := [⟨true, 0, []⟩]
    let α : BitString 1 → ℂ := fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    (∀ x : BitString 1, uncomputeFailProb 1 1 0 (by omega) gs (List.ofFn x) x = 1 / 2) ∧
    ‖(Circuit.ofCodes 3 (coherentUncomputeCodes 1 1 2 0 gs)).eval
        (∑ x : BitString 1, α x • ket (inputState 3 (List.ofFn x ++ List.ofFn x))) -
      ∑ x : BitString 1,
        α x • ket (inputState 3 (List.ofFn (0 : BitString 1) ++ List.ofFn x))‖ = 1 := by
  intro gs α
  have hwf : ∀ g ∈ gs, g.WellFormed 1 := by simp [gs, GateCode.WellFormed]
  have hfail (x : BitString 1) : uncomputeFailProb 1 1 0 (by omega) gs (List.ofFn x) x = 1 / 2 := by
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
      (GateCode.isSome_toPlacedGate?_iff.mpr (hwf _ List.mem_cons_self))
    have hrun : Circuit.run (Circuit.ofCodes 1 gs) (inputState 1 (List.ofFn x)) =
        ∑ c : Bool, ((if x 0 && c then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x 0 c) := by
      have hin : inputState 1 (List.ofFn x) = x := funext fun i => by fin_cases i; simp [inputState]
      dsimp only [gs]
      rw [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
        Circuit.eval_cons, Circuit.eval_nil, hin]
      exact GateCode.eval_toPlacedGate_hadamard_ket hpg (by omega) x
    have hfilt : (Finset.univ.filter fun z : BitString 1 =>
        z ∘ blockEmb 0 (by omega) ≠ x) = {Function.update x 0 (!x 0)} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hne => funext fun i => ?_, ?_⟩
      · fin_cases i
        have h0 : z 0 ≠ x 0 := fun h => hne (funext fun j => by fin_cases j; exact h)
        cases hz : z 0 <;> cases hx : x 0 <;> simp_all
      · rintro rfl hEq
        have := congrFun hEq 0
        cases hx : x 0 <;> simp [blockEmb, hx] at this
    rw [uncomputeFailProb, hrun, hfilt, measureProb, Finset.sum_singleton]
    have htf : Function.update x 0 true ≠ Function.update x 0 false := fun h => by
      simpa using congrFun h 0
    cases hx : x 0 <;> simp [htf, htf.symm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hfail, ?_⟩
  rw [norm_eval_coherentUncomputeCodes_sub_eq (wU := 1) (by omega) le_rfl (by omega) (by omega)
    hwf Finset.univ (fun x => x) (fun x => x) (Set.injOn_id _) α]
  have hα : ∑ x : BitString 1, ‖α x‖ ^ 2 = 1 := by
    rw [Fintype.sum_eq_add (fun _ => false) (fun _ => true) (by decide) (fun x hx => by
      exfalso
      cases h0 : x 0
      · exact hx.1 (funext fun i => by fin_cases i; exact h0)
      · exact hx.2 (funext fun i => by fin_cases i; exact h0))]
    simp [α, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [hfail, ← Finset.sum_mul, hα, one_mul, ← Real.sqrt_mul zero_le_two]
  norm_num

/-- `n = 2` qubits witness with genuine `δ = 1/2 < 1`: Hadamard on qubit `1` leaves qubit `0`
exact and flips qubit `1` with probability `1/2`, satisfying
`norm_eval_coherentUncomputeCodes_sub_le` with `δ = 1/2` on `{(false, false), (true, true)}`. -/
private example :
    let gs : List GateCode := [⟨true, 1, []⟩]
    let B : Finset (BitString 2) := {0, fun _ => true}
    let α : BitString 2 → ℂ := fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    (∀ x ∈ B, uncomputeFailProb 2 2 0 (by omega) gs (List.ofFn x) x = 1 / 2) ∧
    ‖(Circuit.ofCodes 6 (coherentUncomputeCodes 2 2 4 0 gs)).eval
        (∑ x ∈ B, α x • ket (inputState 6 (List.ofFn x ++ List.ofFn x))) -
      ∑ x ∈ B, α x • ket (inputState 6 (List.ofFn (0 : BitString 2) ++ List.ofFn x))‖ ≤
      Real.sqrt 2 * Real.sqrt (1 / 2) := by
  intro gs B α
  have hwf : ∀ g ∈ gs, g.WellFormed 2 := by simp [gs, GateCode.WellFormed]
  have hfail (x : BitString 2) : uncomputeFailProb 2 2 0 (by omega) gs (List.ofFn x) x = 1 / 2 := by
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
      (GateCode.isSome_toPlacedGate?_iff.mpr (hwf _ List.mem_cons_self))
    have hrun : Circuit.run (Circuit.ofCodes 2 gs) (inputState 2 (List.ofFn x)) =
        ∑ c : Bool, ((if x 1 && c then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x 1 c) := by
      have hin : inputState 2 (List.ofFn x) = x :=
        funext fun i => by fin_cases i <;> simp [inputState]
      dsimp only [gs]
      rw [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
        Circuit.eval_cons, Circuit.eval_nil, hin]
      exact GateCode.eval_toPlacedGate_hadamard_ket hpg (by omega) x
    have hsucc : measureProb (Circuit.run (Circuit.ofCodes 2 gs) (inputState 2 (List.ofFn x)))
        (Finset.univ.filter fun z : BitString 2 => z ∘ blockEmb 0 (by omega) = x) = 1 / 2 := by
      have hfilt : (Finset.univ.filter fun z : BitString 2 =>
          z ∘ blockEmb 0 (by omega) = x) = {x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun i => congrFun h i, fun h => h ▸ funext fun _ => rfl⟩
      have hupd : Function.update x 1 (x 1) = x := Function.update_eq_self 1 x
      rw [hrun, hfilt, measureProb, Finset.sum_singleton]
      cases hx : x 1
      · simp only [hx] at hupd
        simp [hx, hupd, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · simp only [hx] at hupd
        simp [hx, hupd, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [uncomputeFailProb_eq_one_sub, hsucc]
    norm_num
  have hnorm : ∑ x ∈ B, ‖α x‖ ^ 2 ≤ 1 := by
    have hne : (0 : BitString 2) ≠ fun _ => true := fun h => by simpa using congrFun h 0
    rw [Finset.sum_pair hne]
    simp [α, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨fun x _ => hfail x, norm_eval_coherentUncomputeCodes_sub_le (wU := 2) (by omega) le_rfl
    (by omega) (by omega) hwf B (fun x => x) (fun x => x) (Set.injOn_id _) α
    (by norm_num) hnorm fun x _ => (hfail x).le⟩

/-- Concrete adaptive 2-round deferred-measurement witness: round `0` runs Hadamard on qubit `0`,
and round `1` copies round `0`'s output into qubit `1` via CNOT before running NOT, so round `1`'s
query `q 1 X _ = X 0` genuinely reads round `0`. -/
private example :
    let r0 : DeferredRound := ⟨1, [], [⟨true, 0, []⟩]⟩
    let r1 : DeferredRound := ⟨1, [⟨false, 1, [0]⟩], [⟨false, 0, []⟩]⟩
    let q : (i : Fin 2) → (Fin 2 → Bool) → Fin ([r0, r1][i]).width → Bool :=
      fun i X _ => if i.val = 0 then false else X 0
    have hv : DeferredRoundsValid 2 0 [r0, r1] q :=
      ⟨by decide, fun _ h => by simp [r0] at h,
       fun _ X hX => funext fun i => by
         have h0 : X 0 = false := by
           rw [← readBit_fin X 0]
           exact zeroFrom_iff_readBit.mp hX 0 (Nat.zero_le 0)
         fin_cases i <;> simp [r0, q, glue_blockEmb_apply, h0],
       fun g hg => by simp only [r0, List.mem_singleton] at hg; subst hg; decide,
       ⟨by decide, fun g hg => by
          simp only [r1, List.mem_singleton] at hg
          subst hg
          exact ⟨rfl, by decide⟩,
        fun _ X hX => funext fun i => by
          have h1 : X 1 = false := by
            rw [← readBit_fin X 1]
            exact zeroFrom_iff_readBit.mp hX 1 (by dsimp [r0]; omega)
          fin_cases i <;>
            simp [r0, r1, q, classicalRun, GateCode.classicalStep, glue_blockEmb_apply,
              readBit_of_lt, h1],
        fun g hg => by simp only [r1, List.mem_singleton] at hg; subst hg; decide,
        le_rfl⟩⟩
    Circuit.measure (Circuit.ofCodes 2 (deferredRoundsCodes 0 [r0, r1])) (fun _ => false) =
      evalDeferredRoundsPMF 2 0 [r0, r1] q hv (PMF.pure (fun _ => false)) :=
  measure_run_deferredRoundsCodes _ (zeroFrom_iff_readBit.mpr fun j _ => by
    by_cases hj : j < 2
    · rw [readBit_of_lt _ hj]
    · rw [readBit_of_le _ (not_lt.mp hj)])

end Witnesses

end Cslib.Quantum
