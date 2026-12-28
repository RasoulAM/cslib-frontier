/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Complexity.Classes.QIP.UniformBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Full-Input-Generated Quantum Interactive Verifiers

This module defines polynomial-time quantum interactive verifiers whose register widths and
`Cslib.Quantum.PhaseGateCode` circuit turns are generated directly from the **full binary input**
`x : List Bool` (encoded with `encBits`) rather than from the unary input length `x.length`,
starting every register in the all-zero basis state `|0…0⟩` with no `x.length ≤ privateWidth x`
requirement. Full-word polynomial-time circuit generation follows
[JainJiUpadhyayWatrous2011, §2.4] (see also §1.2) over the `PhaseGateCode` gate set (Hadamard, NOT,
CNOT, Toffoli, `S = diag(1, i)`, controlled-`S`, and their inverses, which contains Toffoli,
Hadamard, and `S`); by contrast, [Watrous2008, §VI.1] describes the length-indexed convention with
an output qubit, formalized by `Cslib.Quantum.UniformInteractiveVerifier` in
`CslibFrontier.Computability.Circuit.Quantum.Interactive`.

Both verifier models share the fixed-instance wire embeddings, alternating circuit, measurement
semantics, and turn unitaries (`Cslib.Quantum.interactionVerifierWires`,
`Cslib.Quantum.interactionProverWires`, `Cslib.Quantum.interactionCircuit`,
`Cslib.Quantum.interactionAcceptProb`, and `Cslib.Quantum.turnUnitary`) from
`CslibFrontier.Computability.Circuit.Quantum.Interactive`, instantiated here at the all-zero
initial basis state `fun _ => false`. Each turn in `exchangeTurns x` is followed by an arbitrary
finite-dimensional prover unitary on the shared message register and the prover's private register,
a prover-first (odd-message) protocol uses an empty initial verifier turn, and the final verifier
turn ends by measuring qubit `0` of the verifier's private register.

* **Single-instance `QIPVerifier` bridge.** Fixing any input `x`, `V.toQIPVerifier x` delegates
  directly to `Cslib.Quantum.UniformInteractiveVerifier.toQIPVerifier` on the empty input `[]`
  (whose `inputState` is `fun _ => false`), transferring optimal-value attainment and the
  equivalence between qubit-width unitary strategies, arbitrary finite-dimensional unitary provers,
  and general finite-dimensional CPTP-channel provers ([KitaevWatrous2000], [Watrous2008]) without
  duplicating the simulation proofs of `QIP.UniformBridge`.
* **Length-uniform embedding.** `Cslib.Quantum.UniformInteractiveVerifier.toInputUniform` prepends
  `Cslib.Quantum.inputPrepCodes x` (a NOT gate on every wire `i < x.length` with `x[i] = true`,
  built from `Cslib.Quantum.GateCode.flipCodes`) to the first verifier turn, preserving acceptance
  probability exactly against every finite-dimensional prover strategy and giving
  `PromiseQIP enc ⊆ PromiseQIPInput enc`.

The direct upper bound `PromiseQIPInput enc ⊆ promiseClass (PSPACE enc)` and the four class
equalities `PromiseQIPInput enc = promiseClass (PSPACE enc)`, `QIPInput enc = PSPACE enc`,
`PromiseQIP enc = promiseClass (PSPACE enc)`, and `QIP enc = PSPACE enc` are proved in
`CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE`.

## Main definitions

* `Cslib.Quantum.InputUniformInteractiveVerifier`: full-input-generated polynomial-time uniform
  quantum interactive verifier over `PhaseGateCode`.
* `Cslib.Quantum.InputUniformInteractiveVerifier.interaction`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.acceptProb`: alternating verifier/prover circuit
  and acceptance probability starting from the all-zero basis state.
* `Cslib.Quantum.InputUniformInteractiveVerifier.toQIPVerifier`: per-instance compilation to an
  even-message `Cslib.Quantum.QIPVerifier`.
* `Cslib.Quantum.inputPrepCodes`: `PhaseGateCode` list preparing `|x 0^{m - |x|}⟩` from `|0^m⟩`.
* `Cslib.Quantum.UniformInteractiveVerifier.toInputUniform`: exact embedding of a length-uniform
  verifier into `InputUniformInteractiveVerifier`.
* `Cslib.Complexity.PromiseQIPInput`, `Cslib.Complexity.QIPInput`: promise and language classes for
  full-input-generated quantum interactive proofs (completeness `2 / 3`, soundness `1 / 3`).

## Main results

* `Cslib.Quantum.InputUniformInteractiveVerifier.qipUnitaryValue_toQIPVerifier`,
  `Cslib.Quantum.InputUniformInteractiveVerifier.qipChannelValue_toQIPVerifier`: equality of the
  optimal unitary and CPTP-channel values with the supremum of `acceptProb` over `Strategy`.
* `Cslib.Quantum.eval_ofPhaseCodes_inputPrepCodes`: `inputPrepCodes x` maps `ket (fun _ => false)`
  to `ket (inputState m x)` whenever `x.length ≤ m`.
* `Cslib.Quantum.UniformInteractiveVerifier.acceptProb_toInputUniform`: exact preservation of
  acceptance probability against every finite-dimensional prover strategy.
* `Cslib.Complexity.mem_PromiseQIPInput_iff_qipUnitaryValue`,
  `Cslib.Complexity.mem_PromiseQIPInput_iff_qipChannelValue`: unitary-value and CPTP-channel-value
  characterizations of `PromiseQIPInput` (and, definitionally via `PromiseProblem.ofSet`, of
  `QIPInput`).
* `Cslib.Complexity.PromiseQIP_subset_PromiseQIPInput`: length-uniform `PromiseQIP` embeds into
  full-input-generated `PromiseQIPInput`.

## References

* [R. Jain, Z. Ji, S. Upadhyay, J. Watrous, *QIP = PSPACE*][JainJiUpadhyayWatrous2011]
* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM

/-- Full-input-generated uniform quantum interactive verifier: register widths (in unary) and all
`PhaseGateCode` circuit turns are computed in polynomial time from the full binary input
`x : List Bool` (so widths, gate counts, and turn counts are polynomially bounded in `x.length`).
All registers start in the all-zero basis state, and qubit `0` belongs to the verifier's private
register. -/
structure InputUniformInteractiveVerifier where
  /-- Verifier-private qubits (including the output qubit `0` and any ancillas) on input `x`. -/
  privateWidth : List Bool → ℕ
  /-- Qubits exchanged between the parties on every turn on input `x`. -/
  messageWidth : List Bool → ℕ
  /-- Verifier turns on input `x` that are each followed by a prover response, in order. -/
  exchangeTurns : List Bool → List (List PhaseGateCode)
  /-- Final verifier turn on input `x`, after the last prover response. -/
  finalTurn : List Bool → List PhaseGateCode
  computableInPolyTime_privateWidth : ComputableInPolyTime privateWidth encBits encUnary
  computableInPolyTime_messageWidth : ComputableInPolyTime messageWidth encBits encUnary
  computableInPolyTime_exchangeTurns :
    ComputableInPolyTime exchangeTurns encBits (encList (encList encPhaseGateCode))
  computableInPolyTime_finalTurn :
    ComputableInPolyTime finalTurn encBits (encList encPhaseGateCode)
  privateWidth_pos : ∀ x, 0 < privateWidth x
  wellFormed : ∀ x, ∀ gates ∈ exchangeTurns x ++ [finalTurn x],
    ∀ g ∈ gates, g.WellFormed (privateWidth x + messageWidth x)

namespace InputUniformInteractiveVerifier

variable (V : InputUniformInteractiveVerifier)

/-- A prover strategy on input `x` consists of a unitary for each response, acting only on the
message register and the prover's own `p` private qubits. -/
abbrev Strategy (x : List Bool) (p : ℕ) :=
  Fin (V.exchangeTurns x).length → Gate (V.messageWidth x + p)

/-- Execute the protocol on input `x` using one shared message register. Each exchange turn is
followed by the corresponding prover response; the final verifier turn comes last. -/
@[expose] noncomputable def interaction (x : List Bool) {p : ℕ} (strategy : V.Strategy x p) :
    Circuit (V.privateWidth x + V.messageWidth x + p) :=
  interactionCircuit (V.privateWidth x) (V.messageWidth x) (V.exchangeTurns x) (V.finalTurn x)
    strategy

/-- Acceptance probability on input `x` against `strategy`: run `V.interaction x strategy` from the
all-zero basis state and measure qubit `0` of the verifier's private register. -/
@[expose] noncomputable def acceptProb (x : List Bool) {p : ℕ} (strategy : V.Strategy x p) : ℝ :=
  interactionAcceptProb (V.privateWidth x) (V.messageWidth x) (V.privateWidth_pos x)
    (V.exchangeTurns x) (V.finalTurn x) (fun _ => false) strategy

/-- The acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (x : List Bool) {p : ℕ} (strategy : V.Strategy x p) :
    0 ≤ V.acceptProb x strategy :=
  interactionAcceptProb_nonneg _ _ _ _ _ _ _

/-- The acceptance probability is at most `1`. -/
theorem acceptProb_le_one (x : List Bool) {p : ℕ} (strategy : V.Strategy x p) :
    V.acceptProb x strategy ≤ 1 :=
  interactionAcceptProb_le_one _ _ _ _ _ _ _

/-! ### Per-instance bridge to `QIPVerifier` -/

private theorem wellFormed_mono {m n : ℕ} {g : PhaseGateCode} (hg : g.WellFormed m) (hmn : m ≤ n) :
    g.WellFormed n := by
  rcases g with ⟨_ | _, gc⟩
  · exact hg.mono hmn
  · exact ⟨hg.1, hg.2.1, fun i hi => (hg.2.2 i hi).trans_le hmn⟩

/-- Freeze a single fixed input `x` into a `UniformInteractiveVerifier` whose length-`0` instance
(on the empty word `[]`, starting in the all-zero state) coincides with `V` on `x`. Used solely for
single-instance semantic transport from `QIP.UniformBridge`, never for uniformity across `x`. -/
private def freeze (x : List Bool) : UniformInteractiveVerifier where
  privateWidth n := V.privateWidth x + n
  messageWidth _ := V.messageWidth x
  exchangeTurns _ := V.exchangeTurns x
  finalTurn _ := V.finalTurn x
  computableInPolyTime_privateWidth :=
    ComputableInPolyTime.unary_add' (.const (V.privateWidth x)) (.of_eq fun _ => rfl)
  computableInPolyTime_messageWidth := .const (V.messageWidth x)
  computableInPolyTime_exchangeTurns := .const (V.exchangeTurns x)
  computableInPolyTime_finalTurn := .const (V.finalTurn x)
  le_privateWidth n := Nat.le_add_left n _
  privateWidth_pos n := Nat.lt_of_lt_of_le (V.privateWidth_pos x) (Nat.le_add_right _ n)
  wellFormed n gs hgs g hg :=
    wellFormed_mono (V.wellFormed x gs hgs g hg) (by omega)

private theorem inputState_nil (m : ℕ) : inputState m [] = fun _ => false :=
  funext fun i => by simp [inputState]

private theorem freeze_acceptProb (x : List Bool) {p : ℕ} (strategy : V.Strategy x p) :
    (V.freeze x).acceptProb [] strategy = V.acceptProb x strategy := by
  dsimp only [UniformInteractiveVerifier.acceptProb, acceptProb, freeze, List.length_nil]
  rw [inputState_nil]
  rfl

/-- Compile a full-input-generated verifier `V` on a fixed input word `x` into an even-message
finite-dimensional `QIPVerifier (2 * (V.exchangeTurns x).length)` starting in the all-zero basis
state. -/
noncomputable def toQIPVerifier (x : List Bool) :
    QIPVerifier (2 * (V.exchangeTurns x).length)
      (Fin (V.privateWidth x) → Bool) (Fin (V.messageWidth x) → Bool) :=
  (V.freeze x).toQIPVerifier []

/-- Initial private-register state of `V.toQIPVerifier x` is all zeros. -/
@[simp] theorem toQIPVerifier_v0 (x : List Bool) :
    (V.toQIPVerifier x).v0 = fun _ => false := by
  exact ((V.freeze x).toQIPVerifier_v0 []).trans (inputState_nil _)

/-- Initial message-register state of `V.toQIPVerifier x` is all zeros. -/
@[simp] theorem toQIPVerifier_m0 (x : List Bool) :
    (V.toQIPVerifier x).m0 = fun _ => false := by
  exact (V.freeze x).toQIPVerifier_m0 []

/-- Accepting private-register set of `V.toQIPVerifier x` is `accepting (V.privateWidth x)`. -/
@[simp] theorem toQIPVerifier_acc (x : List Bool) :
    (V.toQIPVerifier x).acc = accepting (V.privateWidth x) := by
  exact (V.freeze x).toQIPVerifier_acc []

/-- Exchange-turn step unitary of `V.toQIPVerifier x`. -/
theorem toQIPVerifier_step_lt (x : List Bool)
    (i : Fin (2 * (V.exchangeTurns x).length / 2 + 1))
    (hi : i.val < (V.exchangeTurns x).length) :
    (V.toQIPVerifier x).step i =
      turnUnitary (V.privateWidth x) (V.messageWidth x) ((V.exchangeTurns x)[i.val]'hi) := by
  exact (V.freeze x).toQIPVerifier_step_lt [] i hi

/-- Final-turn step unitary of `V.toQIPVerifier x`. -/
theorem toQIPVerifier_step_last (x : List Bool) :
    (V.toQIPVerifier x).step
        ⟨(V.exchangeTurns x).length,
          by rw [Nat.mul_div_right _ two_pos]; exact lt_add_one _⟩ =
      turnUnitary (V.privateWidth x) (V.messageWidth x) (V.finalTurn x) := by
  exact (V.freeze x).toQIPVerifier_step_last []

/-- `qipUnitaryValue (V.toQIPVerifier x)` equals the supremum of `V.acceptProb x strategy` over all
finite-width prover strategies. -/
theorem qipUnitaryValue_toQIPVerifier (x : List Bool) :
    qipUnitaryValue (V.toQIPVerifier x) =
      sSup {q | ∃ (p : ℕ) (strategy : V.Strategy x p), V.acceptProb x strategy = q} := by
  refine ((V.freeze x).qipUnitaryValue_toQIPVerifier []).trans (congrArg sSup ?_)
  ext q
  exact exists_congr fun p => exists_congr fun s => by rw [V.freeze_acceptProb x s]

/-- `qipChannelValue (V.toQIPVerifier x)` equals the supremum of `V.acceptProb x strategy` over all
finite-width prover strategies (general finite-dimensional CPTP-channel provers are no stronger than
unitary strategies). -/
theorem qipChannelValue_toQIPVerifier (x : List Bool) :
    qipChannelValue (V.toQIPVerifier x) =
      sSup {q | ∃ (p : ℕ) (strategy : V.Strategy x p), V.acceptProb x strategy = q} :=
  (qipValue_channel_eq_unitary (V.toQIPVerifier x)).trans (V.qipUnitaryValue_toQIPVerifier x)

private theorem le_qipUnitaryValue_iff (x : List Bool) {c : ℝ} :
    c ≤ qipUnitaryValue (V.toQIPVerifier x) ↔
      ∃ (p : ℕ) (strategy : V.Strategy x p), c ≤ V.acceptProb x strategy := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (V.freeze x).exists_optimal_strategy []
    refine ⟨_, s, ?_⟩
    rw [← V.freeze_acceptProb x s, hs]
    exact h
  · rintro ⟨p, s, hs⟩
    rw [← V.freeze_acceptProb x s] at hs
    exact hs.trans ((V.freeze x).acceptProb_le_qipUnitaryValue_toQIPVerifier [] s)

private theorem qipUnitaryValue_le_iff_strategy (x : List Bool) {s : ℝ} :
    qipUnitaryValue (V.toQIPVerifier x) ≤ s ↔
      ∀ (p : ℕ) (strategy : V.Strategy x p), V.acceptProb x strategy ≤ s := by
  refine ((V.freeze x).qipUnitaryValue_toQIPVerifier_le_iff []).trans ?_
  exact forall_congr' fun p => forall_congr' fun st => by rw [V.freeze_acceptProb x st]

end InputUniformInteractiveVerifier

/-! ### Input-preparation circuit and embedding of `UniformInteractiveVerifier` -/

/-- `PhaseGateCode` list preparing `|x 0^{m - |x|}⟩` from `|0^m⟩` by applying a NOT gate to every
wire `i < x.length` with `x.getD i false = true` (characterized by
`eval_ofPhaseCodes_inputPrepCodes`). -/
def inputPrepCodes (x : List Bool) : List PhaseGateCode :=
  (GateCode.flipCodes ((List.range x.length).filter fun i => x.getD i false)).map
    fun g => ⟨false, g⟩

private theorem isClassical_inputPrepFlip {m : ℕ} {x : List Bool} (hx : x.length ≤ m) :
    GateCode.IsClassical m
      (GateCode.flipCodes ((List.range x.length).filter fun i => x.getD i false)) :=
  GateCode.isClassical_flipCodes fun _ hj =>
    (List.mem_range.mp (List.mem_filter.mp hj).1).trans_le hx

private theorem wellFormed_inputPrepCodes {m : ℕ} {x : List Bool} (hx : x.length ≤ m) :
    ∀ g ∈ inputPrepCodes x, g.WellFormed m := by
  intro g hg
  obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
  exact (isClassical_inputPrepFlip hx gc hgc).2

/-- Running `inputPrepCodes x` on `m ≥ x.length` qubits maps the all-zero basis state
`ket (fun _ => false)` to `ket (inputState m x)`. -/
theorem eval_ofPhaseCodes_inputPrepCodes {m : ℕ} {x : List Bool} (hx : x.length ≤ m) :
    (Circuit.ofPhaseCodes m (inputPrepCodes x)).eval (ket fun _ => false) =
      ket (inputState m x) := by
  rw [inputPrepCodes, Circuit.ofPhaseCodes_map,
    Circuit.eval_ofCodes_ket (isClassical_inputPrepFlip hx)]
  congr 1
  refine funext_readBit fun c => ?_
  have hlt : ∀ j ∈ (List.range x.length).filter (fun i => x.getD i false), j < m := fun j hj =>
    (List.mem_range.mp (List.mem_filter.mp hj).1).trans_le hx
  have hzero : readBit (fun _ : Fin m => false) c = false := by
    by_cases hc : c < m
    · rw [readBit_of_lt _ hc]
    · rw [readBit_of_le _ (not_lt.mp hc)]
  rw [GateCode.readBit_classicalRun_flipCodes (List.nodup_range.filter _) hlt, hzero,
    Bool.false_xor, readBit_inputState hx]
  by_cases hc : c < x.length
  · simp [List.mem_filter, List.mem_range, hc]
  · simp [List.mem_filter, List.mem_range, hc]

private theorem eval_mapWires_inputPrepCodes {m : ℕ} (p : ℕ) {x : List Bool} (hx : x.length ≤ m) :
    ((Circuit.ofPhaseCodes m (inputPrepCodes x)).mapWires (Fin.castAddEmb p)).eval
        (ket fun _ => false) =
      ket (inputState (m + p) x) := by
  have h0 : ket (fun _ : Fin (m + p) => false) =
      embedState (Fin.castAddEmb p) (fun _ => false) (ket fun _ => false) := by
    rw [embedState_ket]
    exact congrArg ket (glue_self (Fin.castAddEmb p) (fun _ => false)).symm
  rw [h0, Circuit.eval_mapWires_embedState, eval_ofPhaseCodes_inputPrepCodes hx, embedState_ket]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · exact glue_apply_emb (Fin.castAddEmb p) (inputState m x) (fun _ => false) i
  · rw [glue_of_not _ _ _ fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
      omega]
    exact (List.getD_eq_default x false (by dsimp only [Fin.val_natAdd]; omega)).symm

private theorem computableInPolyTime_inputPrepCodes :
    ComputableInPolyTime inputPrepCodes encBits (encList encPhaseGateCode) := by
  have hfilt : ComputableInPolyTime
      (fun x : List Bool => (List.range x.length).filter fun i => x.getD i false)
      encBits (encList encUnary) := by
    polytime
  have hgate : ComputableInPolyTime
      (fun j : ℕ => (⟨false, ⟨false, j, []⟩⟩ : PhaseGateCode))
      encUnary encPhaseGateCode := by
    polytime
  refine ((ComputableInPolyTime.map hgate).comp hfilt).of_enc_eq fun x => ?_
  simp [inputPrepCodes, GateCode.flipCodes, List.map_map, Function.comp_def]

namespace UniformInteractiveVerifier

private theorem computableInPolyTime_toInputUniform_exchangeTurns
    (V : UniformInteractiveVerifier) :
    ComputableInPolyTime
      (fun x : List Bool =>
        let ts := V.exchangeTurns x.length
        if ts.isEmpty then [] else (inputPrepCodes x ++ ts.headD []) :: ts.tail)
      encBits (encList (encList encPhaseGateCode)) := by
  have hts := V.computableInPolyTime_exchangeTurns.comp ComputableInPolyTime.length_bits
  have hprep := computableInPolyTime_inputPrepCodes
  polytime

private theorem computableInPolyTime_toInputUniform_finalTurn
    (V : UniformInteractiveVerifier) :
    ComputableInPolyTime
      (fun x : List Bool =>
        if (V.exchangeTurns x.length).isEmpty then inputPrepCodes x ++ V.finalTurn x.length
        else V.finalTurn x.length)
      encBits (encList encPhaseGateCode) := by
  have hts := V.computableInPolyTime_exchangeTurns.comp ComputableInPolyTime.length_bits
  have hfin := V.computableInPolyTime_finalTurn.comp ComputableInPolyTime.length_bits
  have hprep := computableInPolyTime_inputPrepCodes
  polytime

private theorem wellFormed_toInputUniform (V : UniformInteractiveVerifier) (x : List Bool) :
    ∀ gs ∈ (let ts := V.exchangeTurns x.length
        if ts.isEmpty then [] else (inputPrepCodes x ++ ts.headD []) :: ts.tail) ++
      [if (V.exchangeTurns x.length).isEmpty then inputPrepCodes x ++ V.finalTurn x.length
        else V.finalTurn x.length],
      ∀ g ∈ gs, g.WellFormed (V.privateWidth x.length + V.messageWidth x.length) := by
  intro gs hgs g hg
  have hprep : ∀ c ∈ inputPrepCodes x,
      c.WellFormed (V.privateWidth x.length + V.messageWidth x.length) :=
    wellFormed_inputPrepCodes ((V.le_privateWidth x.length).trans (Nat.le_add_right _ _))
  cases hts : V.exchangeTurns x.length with
  | nil =>
    simp only [hts, List.isEmpty_nil, ↓reduceIte, List.nil_append, List.mem_singleton] at hgs
    subst hgs
    rcases List.mem_append.mp hg with hp | hf
    · exact hprep g hp
    · exact V.wellFormed x.length _ (List.mem_append_right _ (List.mem_singleton_self _)) g hf
  | cons g₀ rest =>
    simp only [hts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, List.cons_append, List.mem_cons] at hgs
    rcases hgs with rfl | hrest
    · rcases List.mem_append.mp hg with hp | h0
      · exact hprep g hp
      · exact V.wellFormed x.length g₀ (by simp [hts]) g h0
    · exact V.wellFormed x.length gs (by simp [hts, hrest]) g hg

/-- Embed a length-uniform interactive verifier `V` as a full-input-generated verifier starting
from the all-zero basis state by prepending `inputPrepCodes x` to the first verifier turn (the head
of `exchangeTurns x.length` when nonempty, or `finalTurn x.length` when empty). Exposed so
`privateWidth` and `messageWidth` reduce definitionally for external `module` callers. -/
@[expose] def toInputUniform (V : UniformInteractiveVerifier) :
    InputUniformInteractiveVerifier where
  privateWidth x := V.privateWidth x.length
  messageWidth x := V.messageWidth x.length
  exchangeTurns x :=
    let ts := V.exchangeTurns x.length
    if ts.isEmpty then [] else (inputPrepCodes x ++ ts.headD []) :: ts.tail
  finalTurn x :=
    if (V.exchangeTurns x.length).isEmpty then inputPrepCodes x ++ V.finalTurn x.length
    else V.finalTurn x.length
  computableInPolyTime_privateWidth := by
    exact V.computableInPolyTime_privateWidth.comp ComputableInPolyTime.length_bits
  computableInPolyTime_messageWidth := by
    exact V.computableInPolyTime_messageWidth.comp ComputableInPolyTime.length_bits
  computableInPolyTime_exchangeTurns := by
    exact V.computableInPolyTime_toInputUniform_exchangeTurns
  computableInPolyTime_finalTurn := by
    exact V.computableInPolyTime_toInputUniform_finalTurn
  privateWidth_pos x := V.privateWidth_pos x.length
  wellFormed x := by
    exact V.wellFormed_toInputUniform x

/-- `toInputUniform` preserves the number of exchange turns on every input `x`. -/
@[simp] theorem length_toInputUniform_exchangeTurns (V : UniformInteractiveVerifier)
    (x : List Bool) :
    (V.toInputUniform.exchangeTurns x).length = (V.exchangeTurns x.length).length := by
  cases h : V.exchangeTurns x.length <;> simp [toInputUniform, h]

private theorem interactionCircuit_prepend_first (v w : ℕ) {p : ℕ} (prep : List PhaseGateCode)
    (ts : List (List PhaseGateCode)) (fin : List PhaseGateCode)
    (strategy : Fin ts.length → Gate (w + p)) :
    let ts' := if ts.isEmpty then [] else (prep ++ ts.headD []) :: ts.tail
    let fin' := if ts.isEmpty then prep ++ fin else fin
    have hlen : ts'.length = ts.length := by cases ts <;> simp [ts']
    interactionCircuit v w ts' fin' (fun i => strategy (i.cast hlen)) =
      (Circuit.ofPhaseCodes (v + w) prep).mapWires (interactionVerifierWires v w p) ++
        interactionCircuit v w ts fin strategy := by
  intro ts' fin' hlen
  have hvApp (a b : List PhaseGateCode) :
      (Circuit.ofPhaseCodes (v + w) (a ++ b)).mapWires (interactionVerifierWires v w p) =
        (Circuit.ofPhaseCodes (v + w) a).mapWires (interactionVerifierWires v w p) ++
          (Circuit.ofPhaseCodes (v + w) b).mapWires (interactionVerifierWires v w p) := by
    simp only [Circuit.ofPhaseCodes, List.filterMap_append, Circuit.mapWires_append]
  cases ts with
  | nil =>
    simp only [interactionCircuit, ts', fin', List.isEmpty_nil, ↓reduceIte, List.length_nil,
      List.ofFn_zero, List.flatten_nil, List.nil_append, hvApp]
  | cons g₀ rest =>
    simp only [interactionCircuit, ts', fin', List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, List.length_cons, List.ofFn_succ, List.flatten_cons,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.append_assoc]
    exact (congrArg (· ++ _) (hvApp prep g₀)).trans (List.append_assoc _ _ _)

/-- **Exact embedding into full-input-generated verifiers**: `V.toInputUniform` accepts with the
exact same probability as `V` on every input `x` and against every finite-dimensional prover
strategy. -/
theorem acceptProb_toInputUniform (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p) :
    V.toInputUniform.acceptProb x
        (fun i => strategy (i.cast (V.length_toInputUniform_exchangeTurns x))) =
      V.acceptProb x strategy := by
  have hint := interactionCircuit_prepend_first (V.privateWidth x.length) (V.messageWidth x.length)
    (inputPrepCodes x) (V.exchangeTurns x.length) (V.finalTurn x.length) strategy
  have hle : x.length ≤ V.privateWidth x.length + V.messageWidth x.length :=
    (V.le_privateWidth x.length).trans (Nat.le_add_right _ _)
  dsimp only [InputUniformInteractiveVerifier.acceptProb, UniformInteractiveVerifier.acceptProb,
    interactionAcceptProb, Circuit.run, toInputUniform]
  dsimp only at hint
  rw [hint, Circuit.eval_append, interactionVerifierWires, eval_mapWires_inputPrepCodes p hle]

end UniformInteractiveVerifier

end Cslib.Quantum

/-! ### Full-input-generated `PromiseQIPInput` and `QIPInput` -/

namespace Cslib.Complexity

open Cslib.Quantum

/-- Polynomial-round quantum interactive proofs for promise problems with a full-input-generated
polynomial-time verifier (`Cslib.Quantum.InputUniformInteractiveVerifier`) starting in the all-zero
basis state, completeness `2 / 3`, and soundness `1 / 3` against every finite-dimensional prover
strategy ([JainJiUpadhyayWatrous2011, §1.2 and §2.4]). -/
@[expose] def PromiseQIPInput {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ V : InputUniformInteractiveVerifier,
    (∀ a ∈ X.yes, ∃ (p : ℕ) (strategy : V.Strategy (enc a) p),
      2 / 3 ≤ V.acceptProb (enc a) strategy) ∧
    (∀ a ∈ X.no, ∀ (p : ℕ) (strategy : V.Strategy (enc a) p),
      V.acceptProb (enc a) strategy ≤ 1 / 3)}

/-- Full-input-generated quantum interactive proofs for languages, with soundness on the
complement. -/
@[expose] def QIPInput {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQIPInput enc}

variable {α : Type} {enc : α ↪ List Bool}

/-- Exact characterization of `PromiseQIPInput` in terms of
`qipUnitaryValue (V.toQIPVerifier (enc a))` (using optimal-strategy attainment on yes-instances). -/
theorem mem_PromiseQIPInput_iff_qipUnitaryValue {X : PromiseProblem α} :
    X ∈ PromiseQIPInput enc ↔
      ∃ V : InputUniformInteractiveVerifier,
        (∀ a ∈ X.yes, 2 / 3 ≤ qipUnitaryValue (V.toQIPVerifier (enc a))) ∧
        (∀ a ∈ X.no, qipUnitaryValue (V.toQIPVerifier (enc a)) ≤ 1 / 3) := by
  refine exists_congr fun V => and_congr ?_ ?_
  · exact forall₂_congr fun a _ => (V.le_qipUnitaryValue_iff (enc a)).symm
  · exact forall₂_congr fun a _ => (V.qipUnitaryValue_le_iff_strategy (enc a)).symm

/-- Exact characterization of `PromiseQIPInput` in terms of general finite-dimensional CPTP-channel
prover optimal values `qipChannelValue (V.toQIPVerifier (enc a))`. -/
theorem mem_PromiseQIPInput_iff_qipChannelValue {X : PromiseProblem α} :
    X ∈ PromiseQIPInput enc ↔
      ∃ V : InputUniformInteractiveVerifier,
        (∀ a ∈ X.yes, 2 / 3 ≤ qipChannelValue (V.toQIPVerifier (enc a))) ∧
        (∀ a ∈ X.no, qipChannelValue (V.toQIPVerifier (enc a)) ≤ 1 / 3) := by
  rw [mem_PromiseQIPInput_iff_qipUnitaryValue]
  simp_rw [qipValue_channel_eq_unitary]

/-- Every length-uniform promise quantum interactive proof is a full-input-generated promise quantum
interactive proof, via `UniformInteractiveVerifier.toInputUniform`. -/
theorem PromiseQIP_subset_PromiseQIPInput : PromiseQIP enc ⊆ PromiseQIPInput enc := by
  rintro X ⟨V, hyes, hno⟩
  refine ⟨V.toInputUniform, fun a ha => ?_, fun a ha p s => ?_⟩
  · obtain ⟨p, s, hs⟩ := hyes a ha
    exact ⟨p, fun i => s (i.cast (V.length_toInputUniform_exchangeTurns (enc a))),
      (V.acceptProb_toInputUniform (enc a) s).symm ▸ hs⟩
  · exact (V.acceptProb_toInputUniform (enc a)
      (fun i => s (i.cast (V.length_toInputUniform_exchangeTurns (enc a)).symm))).trans_le
      (hno a ha p _)

end Cslib.Complexity
