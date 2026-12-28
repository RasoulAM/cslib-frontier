/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurementPolyTime
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Foundations.Data.BitString.List.Single

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.PolyTime

/-!
# Pure-`GateCode` Fredkin length multiplexing for quantum circuit families

Constructs a pure-`GateCode` (`{H, NOT, CNOT, Toffoli}`) length multiplexer over input lengths
`ℓ ∈ [0, L_max]` reusing `GateCode.fredkinCodes` and the parallel disjoint-block marginalization
lemma `Cslib.Quantum.measureProb_eval_flatMap_mapWires_block`:

1. **Controlled block swap (`fredkinSwapBlockCodes`)**: swaps two disjoint `width`-qubit blocks
   controlled on a selector qubit `ctrl` in `3 * width` classical gates.
2. **Fredkin length multiplexer (`fredkinLengthMuxCodes`)**: routes the `blockW`-qubit data
   register into execution block `ℓ` under a one-hot length selector on wires `0 .. L_max`,
   evaluates `gs 0, …, gs L_max` in parallel on disjoint blocks, and routes the selected block
   back to the data register.
3. **Uniform family wrappers**: lifts `fredkinLengthMuxCodes` to `UniformCircuitFamily` and
   `UniformChannelCircuitFamily` with polynomial-time circuit generation and exact multi-bit
   marginal and acceptance-probability preservation.

## Main definitions

* `Cslib.Quantum.fredkinSwapBlockCodes`, `Cslib.Quantum.fredkinLengthMuxWidth`,
  `Cslib.Quantum.fredkinMuxRouteCodes`, `Cslib.Quantum.fredkinMuxParCodes`,
  `Cslib.Quantum.fredkinLengthMuxCodes`
* `Cslib.Quantum.UniformCircuitFamily.maxWidthUpTo`,
  `Cslib.Quantum.UniformCircuitFamily.fredkinLengthMuxWidth`,
  `Cslib.Quantum.UniformCircuitFamily.fredkinLengthMuxCodes`
* `Cslib.Quantum.UniformChannelCircuitFamily.fredkinLengthMuxWidth`,
  `Cslib.Quantum.UniformChannelCircuitFamily.fredkinLengthMuxCodes`

## Main results

* `Cslib.Quantum.length_fredkinLengthMuxCodes`, `Cslib.Quantum.wellFormed_fredkinLengthMuxCodes`,
  `Cslib.Quantum.readBit_classicalRun_fredkinMuxRouteCodes`
* `Cslib.Quantum.measureProb_fredkinLengthMuxCodes`,
  `Cslib.Quantum.computableInPolyTime_fredkinLengthMuxCodes`
* `Cslib.Quantum.UniformCircuitFamily.measureProb_fredkinLengthMuxCodes`,
  `Cslib.Quantum.UniformCircuitFamily.acceptProb_fredkinLengthMuxCodes`,
  `Cslib.Quantum.UniformChannelCircuitFamily.acceptProb_fredkinLengthMuxCodes`
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Finset GateCode Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- `width`-qubit controlled-SWAP block built purely from `GateCode.fredkinCodes`: when control
qubit `ctrl` is `1`, swaps blocks `aOff .. aOff + width - 1` and `bOff .. bOff + width - 1`. -/
@[expose] def fredkinSwapBlockCodes (ctrl aOff bOff width : ℕ) : List GateCode :=
  (List.range width).flatMap fun j => GateCode.fredkinCodes ctrl (aOff + j) (bOff + j)

/-- Exact gate count of `fredkinSwapBlockCodes`: `3 * width` classical gates. -/
@[simp, scoped grind =] theorem length_fredkinSwapBlockCodes (ctrl aOff bOff width : ℕ) :
    (fredkinSwapBlockCodes ctrl aOff bOff width).length = 3 * width := by
  simp only [fredkinSwapBlockCodes, List.length_flatMap, List.map_const',
    GateCode.length_fredkinCodes, List.sum_replicate, List.length_range, smul_eq_mul, mul_comm]

/-- `fredkinSwapBlockCodes` is a well-formed classical circuit when `ctrl` and the two `width`-qubit
blocks are pairwise disjoint below `W`. -/
theorem isClassical_fredkinSwapBlockCodes {ctrl aOff bOff width W : ℕ}
    (hc : ctrl < W) (ha : aOff + width ≤ W) (hb : bOff + width ≤ W)
    (hca : ctrl < aOff ∨ aOff + width ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + width ≤ ctrl)
    (hab : aOff + width ≤ bOff ∨ bOff + width ≤ aOff) :
    IsClassical W (fredkinSwapBlockCodes ctrl aOff bOff width) :=
  IsClassical.flatMap fun j hj =>
    have hj' := List.mem_range.mp hj
    GateCode.isClassical_fredkinCodes hc (by omega) (by omega)
      (by omega) (by omega) (by omega)

/-- Bitwise action of `fredkinSwapBlockCodes`: when `readBit X ctrl = true`, exchanges blocks
`[aOff, aOff + width)` and `[bOff, bOff + width)`; when `false`, acts as identity. -/
theorem readBit_classicalRun_fredkinSwapBlockCodes {ctrl aOff bOff width W : ℕ}
    (ha : aOff + width ≤ W) (hb : bOff + width ≤ W)
    (hca : ctrl < aOff ∨ aOff + width ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + width ≤ ctrl)
    (hab : aOff + width ≤ bOff ∨ bOff + width ≤ aOff) (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (fredkinSwapBlockCodes ctrl aOff bOff width) X) p =
      if readBit X ctrl then
        if aOff ≤ p ∧ p < aOff + width then readBit X (bOff + (p - aOff))
        else if bOff ≤ p ∧ p < bOff + width then readBit X (aOff + (p - bOff))
        else readBit X p
      else readBit X p := by
  induction width generalizing p with
  | zero =>
    simp only [fredkinSwapBlockCodes, List.range_zero, List.flatMap_nil, classicalRun_nil]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    have hsplit : fredkinSwapBlockCodes ctrl aOff bOff (k + 1) =
        fredkinSwapBlockCodes ctrl aOff bOff k ++
          GateCode.fredkinCodes ctrl (aOff + k) (bOff + k) := by
      simp [fredkinSwapBlockCodes, List.range_succ]
    rw [hsplit, classicalRun_append,
      GateCode.readBit_classicalRun_fredkinCodes (by omega) (by omega) (by omega) (by omega)]
    have hctrl : readBit (classicalRun (fredkinSwapBlockCodes ctrl aOff bOff k) X) ctrl =
        readBit X ctrl := by
      rw [ih (by omega) (by omega) (by omega) (by omega) (by omega) ctrl]
      split_ifs <;> first | rfl | omega
    rw [hctrl]
    by_cases hc : readBit X ctrl = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      by_cases hpa : p = aOff + k
      · subst hpa
        rw [ite_eq_left rfl, ih (by omega) (by omega) (by omega) (by omega) (by omega),
          ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · by_cases hpb : p = bOff + k
        · subst hpb
          rw [ite_eq_right (by omega), ite_eq_left rfl,
            ih (by omega) (by omega) (by omega) (by omega) (by omega), ite_eq_left hc,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), Nat.add_sub_cancel_left]
        · rw [ite_eq_right hpa, ite_eq_right hpb,
            ih (by omega) (by omega) (by omega) (by omega) (by omega), ite_eq_left hc]
          split_ifs <;> first | rfl | omega
    · rw [ite_eq_right hc, ite_eq_right hc,
        ih (by omega) (by omega) (by omega) (by omega) (by omega), ite_eq_right hc]

/-- Total register width of the pure-`GateCode` Fredkin length multiplexer for lengths
`0 .. L_max` and common circuit width `blockW`: `L_max + 1` one-hot length flags on
`0 .. L_max`, the `blockW`-qubit data register on `L_max + 1 .. L_max + 1 + blockW - 1`, and
`L_max + 1` disjoint `blockW`-qubit execution blocks. -/
@[expose] def fredkinLengthMuxWidth (L_max blockW : ℕ) : ℕ :=
  (L_max + 1) + blockW + (L_max + 1) * blockW

/-- Routing layer of `fredkinLengthMuxCodes`: swaps the data register with execution block `ℓ`
controlled on one-hot flag `ℓ`, for each `ℓ ∈ 0 .. L_max`. -/
@[expose] def fredkinMuxRouteCodes (L_max blockW : ℕ) : List GateCode :=
  (List.range (L_max + 1)).flatMap fun ℓ =>
    fredkinSwapBlockCodes ℓ (L_max + 1) (L_max + 1 + blockW + ℓ * blockW) blockW

/-- Parallel evaluation layer of `fredkinLengthMuxCodes`: executes `gs ℓ` on disjoint block `ℓ`
for each `ℓ ∈ 0 .. L_max`. -/
@[expose] def fredkinMuxParCodes (L_max blockW : ℕ) (gs : ℕ → List GateCode) : List GateCode :=
  (List.range (L_max + 1)).flatMap fun ℓ =>
    (gs ℓ).map (GateCode.shift (L_max + 1 + blockW + ℓ * blockW))

/-- Pure-`GateCode` Fredkin length multiplexer over `ℓ ∈ [0, L_max]`:
1. Fredkin-routes the data register into block `ℓ` when one-hot flag `ℓ` is `1`;
2. runs `gs ℓ` in parallel on each disjoint block `ℓ` (`0 ≤ ℓ ≤ L_max`);
3. Fredkin-routes the selected block back into the data register. -/
@[expose] def fredkinLengthMuxCodes (L_max blockW : ℕ) (gs : ℕ → List GateCode) : List GateCode :=
  fredkinMuxRouteCodes L_max blockW ++
    fredkinMuxParCodes L_max blockW gs ++
    fredkinMuxRouteCodes L_max blockW

private def fredkinMuxBlockEmb (L_max blockW : ℕ) (ℓ : Fin (L_max + 1)) :
    Fin blockW ↪ Fin (fredkinLengthMuxWidth L_max blockW) :=
  blockEmb (L_max + 1 + blockW + ℓ.val * blockW) (by
    have hmul : (ℓ.val + 1) * blockW ≤ (L_max + 1) * blockW := Nat.mul_le_mul_right blockW ℓ.isLt
    rw [Nat.succ_mul] at hmul
    unfold fredkinLengthMuxWidth
    omega)

/-- Exact gate count of `fredkinLengthMuxCodes`. -/
theorem length_fredkinLengthMuxCodes (L_max blockW : ℕ) (gs : ℕ → List GateCode) :
    (fredkinLengthMuxCodes L_max blockW gs).length =
      6 * (L_max + 1) * blockW + ((List.range (L_max + 1)).map fun ℓ => (gs ℓ).length).sum := by
  have hroute : (fredkinMuxRouteCodes L_max blockW).length = (L_max + 1) * (3 * blockW) := by
    simp only [fredkinMuxRouteCodes, List.length_flatMap, length_fredkinSwapBlockCodes,
      List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  have hpar : (fredkinMuxParCodes L_max blockW gs).length =
      ((List.range (L_max + 1)).map fun ℓ => (gs ℓ).length).sum := by
    simp [fredkinMuxParCodes, List.length_flatMap]
  simp only [fredkinLengthMuxCodes, List.length_append, hroute, hpar]
  ring

/-- `fredkinMuxRouteCodes` is a well-formed classical circuit on `fredkinLengthMuxWidth` qubits. -/
theorem isClassical_fredkinMuxRouteCodes (L_max blockW : ℕ) :
    IsClassical (fredkinLengthMuxWidth L_max blockW) (fredkinMuxRouteCodes L_max blockW) := by
  refine IsClassical.flatMap fun ℓ hℓ => ?_
  have hℓ' := List.mem_range.mp hℓ
  have hmul : (ℓ + 1) * blockW ≤ (L_max + 1) * blockW := Nat.mul_le_mul_right blockW hℓ'
  rw [Nat.succ_mul] at hmul
  exact isClassical_fredkinSwapBlockCodes (by unfold fredkinLengthMuxWidth; omega)
    (by unfold fredkinLengthMuxWidth; omega) (by unfold fredkinLengthMuxWidth; omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

/-- Every gate in `fredkinLengthMuxCodes L_max blockW gs` is well formed on
`fredkinLengthMuxWidth L_max blockW` qubits whenever each `gs ℓ` (`ℓ ≤ L_max`) is well formed on
`blockW` qubits. -/
theorem wellFormed_fredkinLengthMuxCodes {L_max blockW : ℕ} {gs : ℕ → List GateCode}
    (hgs : ∀ ℓ ≤ L_max, ∀ g ∈ gs ℓ, g.WellFormed blockW) :
    ∀ g ∈ fredkinLengthMuxCodes L_max blockW gs,
      g.WellFormed (fredkinLengthMuxWidth L_max blockW) := by
  have hroute := isClassical_fredkinMuxRouteCodes L_max blockW
  intro g hg
  simp only [fredkinLengthMuxCodes, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact (hroute g hg).2
  · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hℓ' := List.mem_range.mp hℓ
    have hmul : (ℓ + 1) * blockW ≤ (L_max + 1) * blockW := Nat.mul_le_mul_right blockW hℓ'
    rw [Nat.succ_mul] at hmul
    exact (hgs ℓ (by omega) g₀ hg₀).shift (by unfold fredkinLengthMuxWidth; omega)
  · exact (hroute g hg).2

/-- Bitwise action of `fredkinMuxRouteCodes` on any state carrying one-hot selector `ℓ₀ ≤ L_max`:
swaps the data register `[L_max + 1, L_max + 1 + blockW)` with block `ℓ₀` and fixes all other
wires. -/
theorem readBit_classicalRun_fredkinMuxRouteCodes {L_max blockW ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ L_max)
    (X : Fin (fredkinLengthMuxWidth L_max blockW) → Bool)
    (hflags : ∀ ℓ ≤ L_max, readBit X ℓ = decide (ℓ = ℓ₀)) (p : ℕ) :
    let dataOff := L_max + 1
    let blkOff := dataOff + blockW + ℓ₀ * blockW
    readBit (classicalRun (fredkinMuxRouteCodes L_max blockW) X) p =
      if dataOff ≤ p ∧ p < dataOff + blockW then readBit X (blkOff + (p - dataOff))
      else if blkOff ≤ p ∧ p < blkOff + blockW then readBit X (dataOff + (p - blkOff))
      else readBit X p := by
  intro dataOff blkOff
  have hprefix (k : ℕ) (hk : k ≤ L_max + 1) (p : ℕ) :
      readBit (classicalRun ((List.range k).flatMap fun ℓ =>
          fredkinSwapBlockCodes ℓ dataOff (dataOff + blockW + ℓ * blockW) blockW) X) p =
        if ℓ₀ < k then
          if dataOff ≤ p ∧ p < dataOff + blockW then readBit X (blkOff + (p - dataOff))
          else if blkOff ≤ p ∧ p < blkOff + blockW then readBit X (dataOff + (p - blkOff))
          else readBit X p
        else readBit X p := by
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * blockW ≤ (L_max + 1) * blockW := Nat.mul_le_mul_right blockW hk
      rw [Nat.succ_mul] at hmul
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append,
        readBit_classicalRun_fredkinSwapBlockCodes
          (by unfold fredkinLengthMuxWidth; omega) (by unfold fredkinLengthMuxWidth; omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      have hflag_k : readBit (classicalRun ((List.range k).flatMap fun ℓ =>
          fredkinSwapBlockCodes ℓ dataOff (dataOff + blockW + ℓ * blockW) blockW) X) k =
          decide (k = ℓ₀) := by
        rw [ih (by omega) k]
        split_ifs <;> first | exact hflags k (by omega) | omega
      rw [hflag_k]
      by_cases hkeq : k = ℓ₀
      · subst hkeq
        simp only [decide_true, ↓reduceIte, Nat.lt_succ_self, blkOff]
        split_ifs <;> (rw [ih (by omega)]; simp)
      · simp only [decide_eq_false hkeq, Bool.false_eq_true, ↓reduceIte,
          show ℓ₀ < k + 1 ↔ ℓ₀ < k by omega]
        exact ih (by omega) p
  simpa only [fredkinMuxRouteCodes, Nat.lt_succ_of_le hℓ₀, ↓reduceIte] using
    hprefix (L_max + 1) le_rfl p

private theorem readBit_fredkinMuxInput_flag {L_max blockW ℓ₀ ℓ : ℕ} (hℓ : ℓ ≤ L_max)
    (dataIn : Fin blockW → Bool) :
    readBit (inputState (fredkinLengthMuxWidth L_max blockW)
        (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn)) ℓ =
      decide (ℓ = ℓ₀) := by
  have hlen : (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn).length ≤
      fredkinLengthMuxWidth L_max blockW := by
    simp only [List.length_append, BitString.listSingle, List.length_map, List.length_range,
      List.length_ofFn, fredkinLengthMuxWidth]
    omega
  rw [readBit_inputState hlen, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [BitString.listSingle]; omega)]
  simp [BitString.listSingle, Nat.lt_succ_of_le hℓ, eq_comm]

private theorem comp_fredkinMuxBlockEmb_classicalRun_route {L_max blockW ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ L_max)
    (dataIn : Fin blockW → Bool) :
    let W := fredkinLengthMuxWidth L_max blockW
    let X₀ : Fin W → Bool :=
      inputState W (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn)
    classicalRun (fredkinMuxRouteCodes L_max blockW) X₀ ∘
        fredkinMuxBlockEmb L_max blockW ⟨ℓ₀, Nat.lt_succ_of_le hℓ₀⟩ =
      dataIn := by
  intro W X₀
  have hlen : (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn).length ≤ W := by
    simp only [List.length_append, BitString.listSingle, List.length_map, List.length_range,
      List.length_ofFn, W, fredkinLengthMuxWidth]
    omega
  funext j
  rw [Function.comp_apply, ← readBit_fin (classicalRun (fredkinMuxRouteCodes L_max blockW) X₀)]
  dsimp only [fredkinMuxBlockEmb]
  rw [blockEmb_apply_val, readBit_classicalRun_fredkinMuxRouteCodes hℓ₀ X₀
      (fun ℓ hℓ => readBit_fredkinMuxInput_flag hℓ dataIn),
    ite_eq_right (by omega), ite_eq_left (by omega), readBit_inputState hlen,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [BitString.listSingle])]
  simp [BitString.listSingle, j.isLt]

private theorem comp_dataEmb_classicalRun_route_of_agreeOff {L_max blockW ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ L_max)
    (dataIn : Fin blockW → Bool) {Y : Fin (fredkinLengthMuxWidth L_max blockW) → Bool}
    (hY : ∀ q, (∀ ℓ i, fredkinMuxBlockEmb L_max blockW ℓ i ≠ q) →
      Y q = classicalRun (fredkinMuxRouteCodes L_max blockW)
        (inputState (fredkinLengthMuxWidth L_max blockW)
          (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn)) q) :
    let W := fredkinLengthMuxWidth L_max blockW
    let dataEmb : Fin blockW ↪ Fin W :=
      blockEmb (L_max + 1) (by unfold W fredkinLengthMuxWidth; omega)
    classicalRun (fredkinMuxRouteCodes L_max blockW) Y ∘ dataEmb =
      Y ∘ fredkinMuxBlockEmb L_max blockW ⟨ℓ₀, Nat.lt_succ_of_le hℓ₀⟩ := by
  intro W dataEmb
  set X₀ : Fin W → Bool := inputState W (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn)
  set X₁ := classicalRun (fredkinMuxRouteCodes L_max blockW) X₀
  have hY_flags (ℓ : ℕ) (hℓ : ℓ ≤ L_max) : readBit Y ℓ = decide (ℓ = ℓ₀) := by
    have hlt : ℓ < W := by unfold W fredkinLengthMuxWidth; omega
    have h1 : Y ⟨ℓ, hlt⟩ = X₁ ⟨ℓ, hlt⟩ := hY ⟨ℓ, hlt⟩ fun k i hi => by
      have hv := congrArg Fin.val hi
      simp only [fredkinMuxBlockEmb, blockEmb_apply_val] at hv
      omega
    rw [readBit_of_lt Y hlt, h1, ← readBit_of_lt X₁ hlt,
      show X₁ = classicalRun (fredkinMuxRouteCodes L_max blockW) X₀ from rfl,
      readBit_classicalRun_fredkinMuxRouteCodes hℓ₀ X₀
        (fun k hk => readBit_fredkinMuxInput_flag hk dataIn),
      ite_eq_right (by omega), ite_eq_right (by omega), readBit_fredkinMuxInput_flag hℓ dataIn]
  funext j
  rw [Function.comp_apply, Function.comp_apply,
    ← readBit_fin (classicalRun (fredkinMuxRouteCodes L_max blockW) Y), ← readBit_fin Y]
  dsimp only [dataEmb, fredkinMuxBlockEmb]
  rw [blockEmb_apply_val, blockEmb_apply_val,
    readBit_classicalRun_fredkinMuxRouteCodes hℓ₀ Y hY_flags, ite_eq_left (by omega)]
  exact congrArg (readBit Y) (by omega)

/-- **Exact multi-bit marginal equivalence of `fredkinLengthMuxCodes`**: when initialized with
one-hot length selector `listSingle (L_max + 1) ℓ₀` (`ℓ₀ ≤ L_max`) on wires `0 .. L_max`,
`dataIn : Fin blockW → Bool` on the data block `L_max + 1 .. L_max + 1 + blockW - 1`, and zeros on
all scratch blocks, measuring the data block after `fredkinLengthMuxCodes L_max blockW gs` yields
every event `S : Finset (Fin blockW → Bool)` with the exact same probability as running `gs ℓ₀` on
`dataIn`. -/
theorem measureProb_fredkinLengthMuxCodes {L_max blockW ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ L_max)
    {gs : ℕ → List GateCode} (hgs : ∀ ℓ ≤ L_max, ∀ g ∈ gs ℓ, g.WellFormed blockW)
    (dataIn : Fin blockW → Bool) (S : Finset (Fin blockW → Bool)) :
    let W := fredkinLengthMuxWidth L_max blockW
    let dataEmb : Fin blockW ↪ Fin W :=
      blockEmb (L_max + 1) (by unfold W fredkinLengthMuxWidth; omega)
    let X₀ : Fin W → Bool :=
      inputState W (BitString.listSingle (L_max + 1) ℓ₀ ++ List.ofFn dataIn)
    measureProb (Circuit.run (Circuit.ofCodes W (fredkinLengthMuxCodes L_max blockW gs)) X₀)
        (Finset.univ.filter fun Z => Z ∘ dataEmb ∈ S) =
      measureProb (Circuit.run (Circuit.ofCodes blockW (gs ℓ₀)) dataIn) S := by
  intro W dataEmb X₀
  let blkEmb := fredkinMuxBlockEmb L_max blockW
  have hblk_inj {ℓ₁ ℓ₂ : Fin (L_max + 1)} {i₁ i₂ : Fin blockW} (h : blkEmb ℓ₁ i₁ = blkEmb ℓ₂ i₂) :
      ℓ₁ = ℓ₂ ∧ i₁ = i₂ := by
    have hv := congrArg Fin.val h
    simp only [blkEmb, fredkinMuxBlockEmb, blockEmb_apply_val] at hv
    have ⟨h1, h2⟩ := Nat.mul_add_inj_right i₁.isLt i₂.isLt (by omega :
      ℓ₁.val * blockW + i₁.val = ℓ₂.val * blockW + i₂.val)
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  have hroute_cl := isClassical_fredkinMuxRouteCodes L_max blockW
  set X₁ := classicalRun (fredkinMuxRouteCodes L_max blockW) X₀
  let ℓ₀Fin : Fin (L_max + 1) := ⟨ℓ₀, Nat.lt_succ_of_le hℓ₀⟩
  have hpar_eq : Circuit.ofCodes W (fredkinMuxParCodes L_max blockW gs) =
      (List.finRange (L_max + 1)).flatMap fun ℓ =>
        (Circuit.ofCodes blockW (gs ℓ.val)).mapWires (blkEmb ℓ) := by
    have hrg : (List.finRange (L_max + 1)).map Fin.val = List.range (L_max + 1) := by simp
    have hfin : fredkinMuxParCodes L_max blockW gs =
        (List.finRange (L_max + 1)).flatMap fun ℓ =>
          (gs ℓ.val).map (GateCode.shift (L_max + 1 + blockW + ℓ.val * blockW)) := by
      unfold fredkinMuxParCodes
      rw [← hrg, List.flatMap_map]
    rw [hfin, Circuit.ofCodes_flatMap]
    exact List.flatMap_congr fun ℓ _ =>
      Circuit.ofCodes_map_shift _ (hgs ℓ.val (Nat.lt_succ_iff.mp ℓ.isLt))
  rw [Circuit.run, fredkinLengthMuxCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hroute_cl,
    Circuit.measureProb_eval_ofCodes hroute_cl, ← sum_filter, ← measureProb,
    show classicalRun (fredkinMuxRouteCodes L_max blockW) X₀ = X₁ from rfl, hpar_eq]
  refine (measureProb_eval_flatMap_mapWires_block blkEmb hblk_inj
    (fun ℓ => Circuit.ofCodes blockW (gs ℓ.val)) X₁ ℓ₀Fin S _ fun Y hY => ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [comp_dataEmb_classicalRun_route_of_agreeOff hℓ₀ dataIn hY]
  · rw [comp_fredkinMuxBlockEmb_classicalRun_route hℓ₀ dataIn]

/-- Polynomial-time generation of `fredkinSwapBlockCodes`. -/
@[fun_prop]
theorem computableInPolyTime_fredkinSwapBlockCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrl aOff bOff width : γ → ℕ}
    (hc : ComputableInPolyTime ctrl enc encUnary)
    (ha : ComputableInPolyTime aOff enc encUnary)
    (hb : ComputableInPolyTime bOff enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun c => fredkinSwapBlockCodes (ctrl c) (aOff c) (bOff c) (width c))
      enc (encList encGateCode) := by
  polytime [fredkinSwapBlockCodes, GateCode.fredkinCodes]

/-- Polynomial-time generation of `fredkinLengthMuxCodes` for any polynomial-time circuit table
`gs`. -/
@[fun_prop]
theorem computableInPolyTime_fredkinLengthMuxCodes {γ : Type} {enc : γ ↪ List Bool}
    {L_max blockW : γ → ℕ} {gs : γ → ℕ → List GateCode}
    (hL : ComputableInPolyTime L_max enc encUnary)
    (hb : ComputableInPolyTime blockW enc encUnary)
    (hgs : ComputableInPolyTime (fun p : γ × ℕ => gs p.1 p.2)
      (encProd enc encUnary) (encList encGateCode)) :
    ComputableInPolyTime (fun c => fredkinLengthMuxCodes (L_max c) (blockW c) (gs c))
      enc (encList encGateCode) := by
  polytime [fredkinLengthMuxCodes, fredkinMuxRouteCodes, fredkinMuxParCodes,
    GateCode.shift, GateCode.relabel]

namespace UniformCircuitFamily

/-- Uniform upper bound `max (1, F.width 0, …, F.width L_max)` on the register width of `F` over
all input lengths `ℓ ≤ L_max`. -/
@[expose] def maxWidthUpTo (F : UniformCircuitFamily) (L_max : ℕ) : ℕ :=
  ((List.range (L_max + 1)).map F.width).foldl max 1

/-- Every length `ℓ ≤ L_max` has `F.width ℓ ≤ F.maxWidthUpTo L_max`. -/
theorem width_le_maxWidthUpTo (F : UniformCircuitFamily) {L_max ℓ : ℕ} (hℓ : ℓ ≤ L_max) :
    F.width ℓ ≤ F.maxWidthUpTo L_max :=
  List.mem_le_foldl_max (List.mem_map.mpr ⟨ℓ, List.mem_range.mpr (Nat.lt_succ_of_le hℓ), rfl⟩)

/-- `F.maxWidthUpTo L_max` is positive. -/
theorem maxWidthUpTo_pos (F : UniformCircuitFamily) (L_max : ℕ) :
    0 < F.maxWidthUpTo L_max :=
  lt_of_lt_of_le (F.width_pos 0) (F.width_le_maxWidthUpTo (Nat.zero_le L_max))

/-- `F.maxWidthUpTo` is computable in polynomial time (in unary). -/
@[fun_prop]
theorem computableInPolyTime_maxWidthUpTo (F : UniformCircuitFamily) :
    ComputableInPolyTime F.maxWidthUpTo encUnary encUnary := by
  have hlist : ComputableInPolyTime (fun L => (List.range (L + 1)).map F.width)
      encUnary (encList encUnary) := by
    have hw := F.computableInPolyTime_width
    polytime
  exact (unary_foldl_max 1).comp hlist

/-- Pure-`GateCode` Fredkin length-multiplexer width for `F` over lengths `0 .. L_max`. -/
@[expose] def fredkinLengthMuxWidth (F : UniformCircuitFamily) (L_max : ℕ) : ℕ :=
  Quantum.fredkinLengthMuxWidth L_max (F.maxWidthUpTo L_max)

/-- Pure-`GateCode` Fredkin length-multiplexer circuit for `F` over lengths `0 .. L_max`. -/
@[expose] def fredkinLengthMuxCodes (F : UniformCircuitFamily) (L_max : ℕ) : List GateCode :=
  Quantum.fredkinLengthMuxCodes L_max (F.maxWidthUpTo L_max) F.gates

/-- Well-formedness of `UniformCircuitFamily.fredkinLengthMuxCodes`. -/
theorem wellFormed_fredkinLengthMuxCodes (F : UniformCircuitFamily) (L_max : ℕ) :
    ∀ g ∈ F.fredkinLengthMuxCodes L_max, g.WellFormed (F.fredkinLengthMuxWidth L_max) :=
  Quantum.wellFormed_fredkinLengthMuxCodes fun ℓ hℓ g hg =>
    (F.wellFormed ℓ g hg).mono (F.width_le_maxWidthUpTo hℓ)

/-- Polynomial-time generation of `UniformCircuitFamily.fredkinLengthMuxCodes` from `L_max` in
unary. -/
@[fun_prop]
theorem computableInPolyTime_fredkinLengthMuxCodes (F : UniformCircuitFamily) :
    ComputableInPolyTime F.fredkinLengthMuxCodes encUnary (encList encGateCode) :=
  Quantum.computableInPolyTime_fredkinLengthMuxCodes id' F.computableInPolyTime_maxWidthUpTo
    (F.computableInPolyTime_gates.comp (snd' id'))

/-- **Exact multi-bit marginal equivalence of `UniformCircuitFamily.fredkinLengthMuxCodes`**: for
every variable-length word `x` with `x.length ≤ L_max` and every event `S` on the `F.width x.length`
qubits of `F`, measuring the leading `F.width x.length` qubits of the data block
(`L_max + 1 .. L_max + F.width x.length`) matches running `F` on `x` identically. -/
theorem measureProb_fredkinLengthMuxCodes (F : UniformCircuitFamily) {L_max : ℕ}
    {x : List Bool} (hx : x.length ≤ L_max) (S : Finset (Fin (F.width x.length) → Bool)) :
    let W := F.fredkinLengthMuxWidth L_max
    let B := F.maxWidthUpTo L_max
    let hB : F.width x.length ≤ B := F.width_le_maxWidthUpTo hx
    let outEmb : Fin (F.width x.length) ↪ Fin W :=
      blockEmb (L_max + 1) (by unfold W fredkinLengthMuxWidth Quantum.fredkinLengthMuxWidth; omega)
    let X₀ : Fin W → Bool :=
      inputState W (BitString.listSingle (L_max + 1) x.length ++ List.ofFn (inputState B x))
    measureProb (Circuit.run (Circuit.ofCodes W (F.fredkinLengthMuxCodes L_max)) X₀)
        (Finset.univ.filter fun Z => Z ∘ outEmb ∈ S) =
      measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
        (inputState (F.width x.length) x)) S := by
  intro W B hB outEmb X₀
  let dataEmb : Fin B ↪ Fin W :=
    blockEmb (L_max + 1) (by unfold W fredkinLengthMuxWidth Quantum.fredkinLengthMuxWidth; omega)
  let emb0 : Fin (F.width x.length) ↪ Fin B := blockEmb 0 (by omega)
  let S_B : Finset (Fin B → Bool) := Finset.univ.filter fun u => u ∘ emb0 ∈ S
  have hS_eq : (Finset.univ.filter fun Z : Fin W → Bool => Z ∘ outEmb ∈ S) =
      Finset.univ.filter fun Z : Fin W → Bool => Z ∘ dataEmb ∈ S_B := by
    ext Z
    simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc : Z ∘ outEmb = (Z ∘ dataEmb) ∘ emb0 :=
      funext fun i => congrArg Z (Fin.ext (by simp [outEmb, dataEmb, emb0]))
    rw [hc]
  have hmux := Quantum.measureProb_fredkinLengthMuxCodes (L_max := L_max) (blockW := B) hx
    (fun ℓ hℓ g hg => (F.wellFormed ℓ g hg).mono (F.width_le_maxWidthUpTo hℓ))
    (inputState B x) S_B
  rw [hS_eq]
  refine hmux.trans ?_
  have hshift : Circuit.ofCodes B (F.gates x.length) =
      (Circuit.ofCodes (F.width x.length) (F.gates x.length)).mapWires emb0 := by
    have h0 := Circuit.ofCodes_map_shift (o := 0) (m := F.width x.length) (N := B) (by omega)
      (F.wellFormed x.length)
    rwa [List.map_id'' GateCode.shift_zero] at h0
  have hin : inputState B x = glue emb0 (inputState (F.width x.length) x) (fun _ => false) := by
    funext i
    rw [glue_blockEmb_apply (by omega)]
    by_cases hi : i.val < F.width x.length
    · rw [dite_eq_left (by omega)]
      simp [inputState]
    · rw [dite_eq_right (by omega)]
      have hlen : x.length ≤ i.val := (F.le_width x.length).trans (not_lt.mp hi)
      simp [inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  rw [Circuit.run, hshift, hin, ← embedState_ket emb0, Circuit.eval_mapWires_embedState,
    measureProb_embedState]
  congr 1
  ext z
  simp [S_B, glue_comp]

/-- **Exact acceptance-probability equivalence of `UniformCircuitFamily.fredkinLengthMuxCodes`**:
for every variable-length word `x` with `x.length ≤ L_max`, qubit `L_max + 1` of the Fredkin
length multiplexer measures `1` with probability `F.acceptProb x`. -/
theorem acceptProb_fredkinLengthMuxCodes (F : UniformCircuitFamily) {L_max : ℕ}
    {x : List Bool} (hx : x.length ≤ L_max) :
    let W := F.fredkinLengthMuxWidth L_max
    let B := F.maxWidthUpTo L_max
    let X₀ : Fin W → Bool :=
      inputState W (BitString.listSingle (L_max + 1) x.length ++ List.ofFn (inputState B x))
    measureProb (Circuit.run (Circuit.ofCodes W (F.fredkinLengthMuxCodes L_max)) X₀)
        (Finset.univ.filter fun Z => readBit Z (L_max + 1) = true) =
      F.acceptProb x := by
  intro W B X₀
  have h := F.measureProb_fredkinLengthMuxCodes hx (accepting (F.width x.length))
  dsimp only at h
  have hset : (Finset.univ.filter fun Z : Fin W → Bool => readBit Z (L_max + 1) = true) =
      Finset.univ.filter fun Z : Fin W → Bool =>
        Z ∘ blockEmb (L_max + 1)
          (by unfold W fredkinLengthMuxWidth Quantum.fredkinLengthMuxWidth;
              have := F.width_le_maxWidthUpTo hx; omega) ∈ accepting (F.width x.length) := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_accepting (F.width_pos x.length),
      Function.comp_apply]
    have hlt : L_max + 1 < W := by
      have := F.maxWidthUpTo_pos L_max
      unfold W fredkinLengthMuxWidth Quantum.fredkinLengthMuxWidth
      omega
    have hblk : L_max + 1 + F.width x.length ≤ W := by
      have := F.width_le_maxWidthUpTo hx
      unfold W fredkinLengthMuxWidth Quantum.fredkinLengthMuxWidth
      omega
    rw [readBit_of_lt Z hlt,
      show (⟨L_max + 1, hlt⟩ : Fin W) = blockEmb (L_max + 1) hblk ⟨0, F.width_pos x.length⟩ from
        Fin.ext (by rw [blockEmb_apply_val]; simp)]
  rw [hset]
  exact h

end UniformCircuitFamily

namespace UniformChannelCircuitFamily

/-- `F.fredkinLengthMuxWidth L_max` via `toCircuitFamily`. -/
@[expose] def fredkinLengthMuxWidth (F : UniformChannelCircuitFamily) (L_max : ℕ) : ℕ :=
  F.toCircuitFamily.fredkinLengthMuxWidth L_max

/-- `F.fredkinLengthMuxCodes L_max` via `toCircuitFamily`. -/
@[expose] def fredkinLengthMuxCodes (F : UniformChannelCircuitFamily) (L_max : ℕ) : List GateCode :=
  F.toCircuitFamily.fredkinLengthMuxCodes L_max

/-- Exact acceptance-probability equivalence for a variable-length `UniformChannelCircuitFamily`
distinguisher under Fredkin length multiplexing. -/
theorem acceptProb_fredkinLengthMuxCodes (F : UniformChannelCircuitFamily) {L_max : ℕ}
    {x : List Bool} (hx : x.length ≤ L_max) :
    let W := F.fredkinLengthMuxWidth L_max
    let B := F.toCircuitFamily.maxWidthUpTo L_max
    let X₀ : Fin W → Bool :=
      inputState W (BitString.listSingle (L_max + 1) x.length ++ List.ofFn (inputState B x))
    Quantum.measureProb (Circuit.run (Circuit.ofCodes W (F.fredkinLengthMuxCodes L_max)) X₀)
        (Finset.univ.filter fun Z => readBit Z (L_max + 1) = true) =
      F.acceptProb x :=
  (F.toCircuitFamily.acceptProb_fredkinLengthMuxCodes hx).trans (F.acceptProb_toCircuitFamily x)

end UniformChannelCircuitFamily

section Witnesses

/-- Concrete 2-length Fredkin multiplexer witness (`L_max = 1, blockW = 1`). -/
private example :
    let gs : ℕ → List GateCode := fun ℓ => if ℓ = 0 then [] else [⟨false, 0, []⟩]
    let dataEmb : Fin 1 ↪ Fin (fredkinLengthMuxWidth 1 1) := blockEmb 2 (by decide)
    measureProb (Circuit.run (Circuit.ofCodes (fredkinLengthMuxWidth 1 1)
        (fredkinLengthMuxCodes 1 1 gs))
        (inputState (fredkinLengthMuxWidth 1 1) (BitString.listSingle 2 0 ++ [false])))
        (Finset.univ.filter fun Z =>
          Z ∘ dataEmb ∈ ({fun _ => true} : Finset (Fin 1 → Bool))) = 0 ∧
    measureProb (Circuit.run (Circuit.ofCodes (fredkinLengthMuxWidth 1 1)
        (fredkinLengthMuxCodes 1 1 gs))
        (inputState (fredkinLengthMuxWidth 1 1) (BitString.listSingle 2 1 ++ [false])))
        (Finset.univ.filter fun Z =>
          Z ∘ dataEmb ∈ ({fun _ => true} : Finset (Fin 1 → Bool))) = 1 := by
  intro gs dataEmb
  have hwf : ∀ ℓ ≤ 1, ∀ g ∈ gs ℓ, g.WellFormed 1 := fun ℓ _ g hg => by
    by_cases h0 : ℓ = 0
    · simp [gs, h0] at hg
    · simp only [gs, h0, ↓reduceIte, List.mem_singleton] at hg
      subst hg
      decide
  refine ⟨?_, ?_⟩
  · have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := by decide
    simpa [gs, Circuit.run, measureProb_ket, hne] using
      measureProb_fredkinLengthMuxCodes (L_max := 1) (blockW := 1) (ℓ₀ := 0) (by decide)
        hwf (fun _ => false) {fun _ => true}
  · have hnot : Circuit.run (Circuit.ofCodes 1 [⟨false, 0, []⟩]) (fun _ => false) =
        ket (fun _ => true) := by
      rw [Circuit.run_ofCodes (by
        intro g hg
        rw [List.mem_singleton.mp hg]
        exact ⟨rfl, by decide⟩)]
      exact congrArg ket (funext fun i => by fin_cases i; decide)
    simpa [gs, hnot, measureProb_ket] using
      measureProb_fredkinLengthMuxCodes (L_max := 1) (blockW := 1) (ℓ₀ := 1) (by decide)
        hwf (fun _ => false) {fun _ => true}

end Witnesses

end Cslib.Quantum
