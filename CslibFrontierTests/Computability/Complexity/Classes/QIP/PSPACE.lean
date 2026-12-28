/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import Mathlib.Tactic.NormNum

/-!
# External-module witnesses for `QIP = PSPACE`

Concrete positive, negative, and boundary witnesses exercising the exported API of
`CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE` (and the newly exposed entry lemmas of
`QIP.PerfectCompleteness` and `QIP.ExactEntry`) without `import all`:

* executable `decide` checks of oracle metadata and accepting-state indices across `0`-message
  (padded to `2` then `4` messages) and `4`-message (lifted to `6` messages, past `QIP(3)`)
  full-input-generated verifiers via `InputUniformInteractiveVerifier.toMultiRoundOracle`, plus
  nonzero initial-index packing under `toPerfectCompletenessHalf`;
* positive and negative exact matrix-entry checks for early, middle (flag-XOR and `v`/`w` swap), and
  final (`±1 / √2` Hadamard rotation) steps of `toPerfectCompletenessHalf`, plus `0`-message
  identity padding and `PhaseGateCode.matrix_apply_eq_entryNum`;
* positive class-membership witnesses (`TQBF ∈ QIP encQBF`, a direct `4`-message uniform verifier
  for first-bit acceptance lifted to `PSPACE`, and a strict promise problem with an off-promise
  instance);
* full-input-generated verifier witnesses (`InputUniformInteractiveVerifier`): a genuinely
  input-dependent `1`-private-qubit verifier (emitting a NOT gate on qubit `0` iff
  `x.headD false = true`, with `privateWidth x = 1 < x.length` on length-`2` inputs) tested at `0`,
  `2`, and `4` messages on same-length yes/no instances (including executable `decide` oracle
  metadata, exact step entries, and `QIPInput` / `PromiseQIPInput` membership), plus
  `toInputUniform` agreement on `0`-message and `4`-message `UniformInteractiveVerifier` instances;
* negative class-membership witnesses: languages outside `QIP encBits` and `QIPInput encBits` (and
  their promise problems outside `PromiseQIP encBits` and `PromiseQIPInput encBits`) via
  `QIP_eq_PSPACE`, `QIPInput_eq_PSPACE`, `PromiseQIP_eq_promiseClass_PSPACE`,
  `PromiseQIPInput_eq_promiseClass_PSPACE`, and countability of decidable sets.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.PSPACE

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM

/-- Uniform verifier with `r` empty exchange turns, an empty final turn, `n + 1` private qubits, and
`w` message qubits; it accepts iff input bit `0` is `true`, regardless of the prover's strategy. -/
private def idleVerifier (r w : ℕ) : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := w
  exchangeTurns _ := List.replicate r []
  finalTurn _ := []
  computableInPolyTime_privateWidth :=
    ComputableInPolyTime.unary_add' (.of_eq fun _ => rfl) (.const 1)
  computableInPolyTime_messageWidth := .const w
  computableInPolyTime_exchangeTurns := .const (List.replicate r [])
  computableInPolyTime_finalTurn := .const []
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed _ gs hgs g hg := by
    rcases List.mem_append.mp hgs with hmem | hmem
    · simp [List.eq_of_mem_replicate hmem] at hg
    · simp [List.mem_singleton.mp hmem] at hg

/-- Full-input-generated verifier with `r` empty exchange turns, an empty final turn, `v + 1`
private qubits, and `w` message qubits, used to exercise the direct `toMultiRoundOracle` and
`toPerfectCompletenessHalf` surfaces with distinct private and message dimensions. -/
private def idleInputVerifier (r v w : ℕ) : InputUniformInteractiveVerifier where
  privateWidth _ := v + 1
  messageWidth _ := w
  exchangeTurns _ := List.replicate r []
  finalTurn _ := []
  computableInPolyTime_privateWidth := .const (v + 1)
  computableInPolyTime_messageWidth := .const w
  computableInPolyTime_exchangeTurns := .const (List.replicate r [])
  computableInPolyTime_finalTurn := .const []
  privateWidth_pos _ := Nat.succ_pos v
  wellFormed _ gs hgs g hg := by
    rcases List.mem_append.mp hgs with hmem | hmem
    · simp [List.eq_of_mem_replicate hmem] at hg
    · simp [List.mem_singleton.mp hmem] at hg

private theorem idleInputVerifier_toPadded_step_apply (r v w : ℕ) (x : List Bool)
    (t : Fin (2 * (idleInputVerifier r v w).paddedRounds x / 2 + 1))
    (u c : Fin (2 ^ (idleInputVerifier r v w).privateWidth x) ×
      Fin (2 ^ (idleInputVerifier r v w).messageWidth x)) :
    (((idleInputVerifier r v w).toPaddedVerifierFin x).step t : Matrix _ _ ℂ) u c =
      if u = c then 1 else 0 := by
  have hget : ((idleInputVerifier r v w).exchangeTurns x ++
      [(idleInputVerifier r v w).finalTurn x]).getD t.val [] = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases h : ((idleInputVerifier r v w).exchangeTurns x ++
        [(idleInputVerifier r v w).finalTurn x])[t.val]? with
    | none => rfl
    | some gs =>
      have hmem := List.mem_of_getElem? h
      rcases List.mem_append.mp hmem with hm | hm
      · exact List.eq_of_mem_replicate hm
      · exact List.mem_singleton.mp hm
  rw [InputUniformInteractiveVerifier.toPaddedVerifierFin_step_apply, hget]
  simp only [Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.matrix_nil, OneMemClass.coe_one,
    Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    have h1 : (Cslib.BitString.equivFin _).symm u.1 = (Cslib.BitString.equivFin _).symm c.1 :=
      funext fun i => by simpa [Fin.append_left] using congrFun h (Fin.castAdd _ i)
    have h2 : (Cslib.BitString.equivFin _).symm u.2 = (Cslib.BitString.equivFin _).symm c.2 :=
      funext fun j => by simpa [Fin.append_right] using congrFun h (Fin.natAdd _ j)
    exact Prod.ext (Equiv.injective _ h1) (Equiv.injective _ h2)
  · rintro rfl
    rfl

private theorem measureProb_eval_proverOnly {v w p : ℕ} (hv : 0 < v)
    (C : Circuit (v + w + p))
    (hC : ∀ g ∈ C, ∃ U : Gate (w + p), g = ⟨w + p, U, blockEmb v (Nat.add_assoc v w p).ge⟩)
    (φ : Qubits (v + w + p)) :
    measureProb (Circuit.eval C φ) (accepting (v + w + p)) =
      measureProb φ (accepting (v + w + p)) := by
  let e : Fin (w + p) ↪ Fin (v + w + p) := blockEmb v (Nat.add_assoc v w p).ge
  induction C generalizing φ with
  | nil => rw [Circuit.eval_nil]
  | cons g C ih =>
    obtain ⟨U, rfl⟩ := hC g List.mem_cons_self
    rw [Circuit.eval_cons, ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg'))]
    refine measureProb_unitaryEquiv_place_of_agreeOff e U φ fun y z hyz => ?_
    have h0 : 0 < v + w + p := by omega
    rw [mem_accepting h0, mem_accepting h0]
    have hne : ∀ i : Fin (w + p), e i ≠ ⟨0, h0⟩ := fun i hi => by
      have hval := congrArg Fin.val hi
      simp only [e, blockEmb_apply_val] at hval
      omega
    rw [hyz ⟨0, h0⟩ hne]

private theorem mem_emptyRounds_proverOnly {v w p r : ℕ}
    (ts : List (List PhaseGateCode)) (hts : ts = List.replicate r [])
    (strategy : Fin ts.length → Gate (w + p)) :
    let eV : Fin (v + w) ↪ Fin (v + w + p) := Fin.castAddEmb p
    let eP : Fin (w + p) ↪ Fin (v + w + p) := blockEmb v (Nat.add_assoc v w p).ge
    ∀ g ∈ (List.ofFn fun i : Fin ts.length =>
        (Circuit.ofPhaseCodes (v + w) ts[i]).mapWires eV ++ [⟨w + p, strategy i, eP⟩]).flatten,
      ∃ U : Gate (w + p), g = ⟨w + p, U, eP⟩ := by
  subst hts
  intro eV eP g hg
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  have hi : (List.replicate r [])[i] = [] := List.eq_of_mem_replicate (List.getElem_mem i.isLt)
  rw [hi] at hgl
  simp only [Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.mapWires, List.map_nil,
    List.nil_append, List.mem_singleton] at hgl
  exact ⟨strategy i, hgl⟩

private theorem idleVerifier_acceptProb (r w : ℕ) (x : List Bool) {p : ℕ}
    (strategy : (idleVerifier r w).Strategy x.length p) :
    (idleVerifier r w).acceptProb x strategy = if x.getD 0 false then 1 else 0 := by
  let N := x.length + 1 + w + p
  have hmem : ∀ g ∈ (idleVerifier r w).interaction x.length strategy,
      ∃ U : Gate (w + p),
        g = ⟨w + p, U, blockEmb (x.length + 1) (Nat.add_assoc _ w p).ge⟩ := by
    intro g hg
    unfold UniformInteractiveVerifier.interaction interactionCircuit at hg
    rcases List.mem_append.mp hg with hfl | hfin
    · exact mem_emptyRounds_proverOnly _ rfl strategy g hfl
    · simp only [idleVerifier, Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.mapWires,
        List.map_nil] at hfin
      exact absurd hfin List.not_mem_nil
  rw [UniformInteractiveVerifier.acceptProb_eq_measureProb]
  refine (measureProb_eval_proverOnly (v := x.length + 1) (w := w) (p := p)
    (Nat.succ_pos x.length) ((idleVerifier r w).interaction x.length strategy) hmem
    (ket (inputState N x))).trans ?_
  change measureProb (ket (inputState N x)) (accepting N) = _
  rw [measureProb_ket]
  simp only [mem_accepting (show 0 < N by omega), inputState]

/-- Executable metadata and accepting-predicate checks for `0`-message (padded) and `4`-message
(unpadded, above `QIP(3)`) full-input-generated verifiers under
`InputUniformInteractiveVerifier.toMultiRoundOracle` and `toPerfectCompletenessHalf`, including
nonzero `v0` / `m0` packing on a shifted `QIPMultiRoundOracle`. -/
example :
    let O0 := (idleInputVerifier 0 0 0).toMultiRoundOracle encBits
    let P0 := O0.toPerfectCompletenessHalf
    let O2 := (idleInputVerifier 2 1 1).toMultiRoundOracle encBits
    let P2 := O2.toPerfectCompletenessHalf
    let O2' : QIPMultiRoundOracle encBits :=
      { O2 with
        v0 := fun _ => 1
        m0 := fun _ => 1
        v0_lt := fun _ => show 1 < 4 by decide
        m0_lt := fun _ => show 1 < 2 by decide
        computableInPolySpace_v0 := .of_polyTime (.const 1)
        computableInPolySpace_m0 := .of_polyTime (.const 1) }
    let P2' := O2'.toPerfectCompletenessHalf
    O0.messages [] = 2 ∧ P0.messages [] = 4 ∧
    P0.dimV [] = 8 ∧ P0.dimM [] = 4 ∧
    P0.v0 [true] = 0 ∧ P0.m0 [true] = 0 ∧
    O2.messages [true] = 4 ∧ P2.messages [true] = 6 ∧
    P2.dimV [true] = 16 ∧ P2.dimM [true] = 16 ∧
    P2.v0 [true] = 0 ∧ P2.m0 [true] = 0 ∧
    P2'.v0 [true] = 4 ∧ P2'.m0 [true] = 10 ∧
    P2.acc [true] 0 = true ∧ P2.acc [true] 4 = true ∧
    P2.acc [true] 1 = false ∧ P2.acc [true] 2 = false ∧ P2.acc [true] 3 = false := by
  decide

/-- Positive and negative exact oracle-entry checks on the `0`-message padded identity step
(`t = 1`) and on the `6`-message `toPerfectCompletenessHalf` oracle (lifted from the direct
`4`-message `InputUniformInteractiveVerifier.toMultiRoundOracle`) across early (`t = 0`), middle
(`t = 2`, flag-XOR and `v`/`w` swap), and final (`t = 3`, `±1 / √2` Hadamard rotation) steps. -/
example :
    let O0 := (idleInputVerifier 0 0 0).toMultiRoundOracle encBits
    let P2 := ((idleInputVerifier 2 1 1).toMultiRoundOracle encBits).toPerfectCompletenessHalf
    (O0.step [] ⟨1, 0, 0, 0, 0⟩).toComplex = 1 ∧
    (O0.step [] ⟨1, 1, 0, 0, 0⟩).toComplex = 0 ∧
    (P2.step [true] ⟨0, 4, 9, 4, 9⟩).toComplex = 1 ∧
    (P2.step [true] ⟨0, 5, 9, 4, 9⟩).toComplex = 0 ∧
    (P2.step [true] ⟨2, 1, 11, 4, 9⟩).toComplex = 1 ∧
    (P2.step [true] ⟨2, 0, 11, 4, 9⟩).toComplex = 0 ∧
    (P2.step [true] ⟨3, 1, 8, 1, 9⟩).toComplex = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) ∧
    (P2.step [true] ⟨3, 0, 8, 1, 9⟩).toComplex = 1 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
    (P2.step [true] ⟨3, 2, 8, 1, 9⟩).toComplex = 0 := by
  have h0 := (idleInputVerifier 0 0 0).toMultiRoundOracle_represents encBits []
  have h2base := (idleInputVerifier 2 1 1).toMultiRoundOracle_represents encBits [true]
  have h2 := QIPMultiRoundOracle.toPerfectCompletenessHalf_represents _ h2base
  let V2 : QIPVerifier 4 (Fin 4) (Fin 2) := (idleInputVerifier 2 1 1).toPaddedVerifierFin [true]
  have hV2_step (t : Fin (4 / 2 + 1)) (u c : Fin 4 × Fin 2) :
      (V2.step t : Matrix _ _ ℂ) u c = if u = c then 1 else 0 :=
    idleInputVerifier_toPadded_step_apply 2 1 1 [true] t u c
  have hacc1 : (1 : Fin 4) ∈ V2.acc := by
    have ha := h2base.acc_eq ⟨1, by decide⟩
    have ht : ((idleInputVerifier 2 1 1).toMultiRoundOracle encBits).acc [true] 1 = true := by
      decide
    dsimp only at ha
    rw [ht] at ha
    exact @of_decide_eq_true _ _ ha.symm
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsqrt : ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [one_div, Real.sqrt_inv, Complex.ofReal_inv, one_div]
  have hle (t : Fin ((4 + 2) / 2 + 1)) (ht : t.val ≤ 4 / 2)
      (rV : Fin (4 * 4)) (rM : Fin (2 * (4 * 2)))
      (cV : Fin (4 * 4)) (cM : Fin (2 * (4 * 2))) :=
    (h2.step_eq t (rV, rM) (cV, cM)).trans <| by
      change ((toPerfectCompletenessHalfFin V2).step t : Matrix _ _ ℂ) (rV, rM) (cV, cM) = _
      simp only [toPerfectCompletenessHalfFin, QIPVerifier.reindex, reindexUnitary_coe,
        Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        packTwoLowBits_symm_apply, packLowBitProd_symm_apply, Equiv.refl_symm,
        Equiv.refl_apply]
      exact toPerfectCompleteness_step_le_apply V2 (1 / 2) _ _ t ht _ _ _ _ _ _ _ _ _ _ _ _
  have hlast (rV : Fin (4 * 4)) (rM : Fin (2 * (4 * 2)))
      (cV : Fin (4 * 4)) (cM : Fin (2 * (4 * 2))) :=
    (h2.step_eq ⟨3, by decide⟩ (rV, rM) (cV, cM)).trans <| by
      change ((toPerfectCompletenessHalfFin V2).step ⟨3, by decide⟩ : Matrix _ _ ℂ)
        (rV, rM) (cV, cM) = _
      simp only [toPerfectCompletenessHalfFin, QIPVerifier.reindex, reindexUnitary_coe,
        Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        packTwoLowBits_symm_apply, packLowBitProd_symm_apply, Equiv.refl_symm,
        Equiv.refl_apply]
      exact toPerfectCompleteness_step_last_apply V2 (1 / 2) _ _ ⟨3, by decide⟩ (by decide)
        _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h0.step_eq ⟨1, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
      ((idleInputVerifier_toPadded_step_apply 0 0 0 [] ⟨1, by decide⟩
        (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
        (ite_eq_left rfl))
  · exact (h0.step_eq ⟨1, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
      ((idleInputVerifier_toPadded_step_apply 0 0 0 [] ⟨1, by decide⟩
        (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨0, by decide⟩)).trans
        (ite_eq_right fun h => absurd (congrArg (fun p => p.1.val) h) (by decide)))
  · exact (hle 0 (by decide) 4 9 4 9).trans (by simp [hV2_step])
  · exact (hle 0 (by decide) 5 9 4 9).trans (by simp)
  · exact (hle 2 (by decide) 1 11 4 9).trans (by simp [hacc1, hV2_step])
  · exact (hle 2 (by decide) 0 11 4 9).trans (by simp [hacc1])
  · refine (hlast 1 8 1 9).trans ?_
    rw [hsub, hsqrt]
    simp
  · refine (hlast 0 8 1 9).trans ?_
    rw [hsub, hsqrt]
    simp
  · exact (hlast 2 8 1 9).trans (by simp)

/-- External-module check of `PhaseGateCode.matrix_apply_eq_entryNum` on diagonal and off-diagonal
entries of the 1-qubit empty circuit. -/
example :
    (PhaseGateCode.entryNum 1 [] [false] [false] : ℂ) /
        ((Real.sqrt 2 : ℝ) : ℂ) ^ PhaseGateCode.entrySqrt2Exp 1 [] = 1 ∧
    (PhaseGateCode.entryNum 1 [] [true] [false] : ℂ) /
        ((Real.sqrt 2 : ℝ) : ℂ) ^ PhaseGateCode.entrySqrt2Exp 1 [] = 0 := by
  have hd := (PhaseGateCode.matrix_apply_eq_entryNum (m := 1) (gs := []) (by simp)
    (fun _ => false) (fun _ => false)).symm
  have ho := (PhaseGateCode.matrix_apply_eq_entryNum (m := 1) (gs := []) (by simp)
    (fun _ => true) (fun _ => false)).symm
  refine ⟨by simpa [Circuit.ofPhaseCodes] using hd, ?_⟩
  have hne : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h =>
    Bool.noConfusion (congrFun h 0)
  simpa [Circuit.ofPhaseCodes, hne] using ho

/-- External-module check of `QIP.ExactEntry` exports (`PhaseGateCode.entryNum`, `entrySqrt2Exp`,
`matrix_apply_eq_entryNum`, `QIPSqrt2Entry.toComplex`, and `QIPSqrt2Entry.roundToFp_eq`) on
1-qubit `S` and `H` gates without `import all`. -/
example :
    let s0 : PhaseGateCode := ⟨true, ⟨false, 0, []⟩⟩
    let h0 : PhaseGateCode := ⟨false, ⟨true, 0, []⟩⟩
    let eS : QIPSqrt2Entry :=
      ⟨PhaseGateCode.entryNum 1 [s0] [true] [true], PhaseGateCode.entrySqrt2Exp 1 [s0]⟩
    let eH : QIPSqrt2Entry :=
      ⟨PhaseGateCode.entryNum 1 [h0] [true] [true], PhaseGateCode.entrySqrt2Exp 1 [h0]⟩
    eS = ⟨⟨0, 2⟩, 2⟩ ∧
    eH = ⟨⟨-1, 0⟩, 1⟩ ∧
    eS.toComplex = Complex.I ∧
    eH.roundToFp 4 = ⟨-12, 0⟩ := by
  intro s0 h0 eS eH
  have hs : eS = ⟨⟨0, 2⟩, 2⟩ := by decide
  have hh : eH = ⟨⟨-1, 0⟩, 1⟩ := by decide
  refine ⟨hs, hh, ?_, ?_⟩
  · have hwf : ∀ g ∈ [s0], g.WellFormed 1 := fun g hg => by
      rw [List.mem_singleton.mp hg]
      decide
    let x1 : Fin 1 → Bool := fun _ => true
    have hm := (PhaseGateCode.matrix_apply_eq_entryNum hwf x1 x1).symm
    have heval : ((Circuit.ofPhaseCodes 1 [s0]).matrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        x1 x1 = Complex.I := by
      simp [s0, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?,
        PlacedGate.ctrlPhase_matrix_apply, x1]
    have hof : List.ofFn x1 = [true] := by decide
    dsimp only [eS]
    rw [QIPSqrt2Entry.toComplex]
    dsimp only
    rw [← hof, hm, heval]
  · have hmul : (11 : ℝ) * Real.sqrt 2 < 16 := by
      have hsq : 11 / 8 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      nlinarith [Real.sq_sqrt zero_le_two]
    have hhi : -16 / Real.sqrt 2 < -11 := by
      have hdiv : 11 < 16 / Real.sqrt 2 := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr hmul
      rw [neg_div]
      linarith
    have hlo : (-12 : ℝ) ≤ -16 / Real.sqrt 2 := by
      have hsq : 4 / 3 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hdiv : 16 / Real.sqrt 2 ≤ 12 := (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
        (by linarith)
      rw [neg_div]
      linarith
    rw [hh, QIPSqrt2Entry.roundToFp_eq, QIPSqrt2Entry.toComplex, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.div_ofReal_im, GaussianInt.re_toComplex,
      GaussianInt.im_toComplex]
    congr 1
    · rw [Int.floor_eq_iff]
      push_cast
      rw [pow_one]
      have hre : (-1 : ℝ) / Real.sqrt 2 * 16 = -16 / Real.sqrt 2 := by ring
      exact ⟨by linarith, by linarith⟩
    · simp

/-- Positive witnesses: `TQBF ∈ QIP encQBF`, a `4`-message uniform verifier for first-bit acceptance
placed in `PSPACE encBits` via `QIP_eq_PSPACE`, and a strict promise problem with an off-promise
instance (`[]`) in both `PromiseQIP encBits` and `promiseClass (PSPACE encBits)`. -/
example :
    let firstBit : Set (List Bool) := {x | x.getD 0 false = true}
    let X : PromiseProblem (List Bool) :=
      ⟨{[true]}, {[false]}, Set.disjoint_singleton.mpr (by decide)⟩
    TQBF ∈ QIP encQBF ∧
    firstBit ∈ QIP encBits ∧
    firstBit ∈ PSPACE encBits ∧
    ([] : List Bool) ∉ X.promise ∧
    X ∈ PromiseQIP encBits ∧
    X ∈ promiseClass (PSPACE encBits) := by
  intro firstBit X
  have hfb_qip : firstBit ∈ QIP encBits := by
    refine ⟨idleVerifier 2 1, fun x hx => ⟨0, fun _ => 1, ?_⟩, fun x hx _ s => ?_⟩
    · change x.getD 0 false = true at hx
      rw [encBits_apply, idleVerifier_acceptProb, hx]
      norm_num
    · have hf : x.getD 0 false = false := Bool.eq_false_iff.mpr hx
      rw [idleVerifier_acceptProb, encBits_apply, hf]
      norm_num
  have hfb_ps : firstBit ∈ PSPACE encBits := QIP_eq_PSPACE.subset hfb_qip
  have hX_ps : X ∈ promiseClass (PSPACE encBits) :=
    ⟨firstBit, hfb_ps, by simp [X, firstBit], by simp [X, firstBit]⟩
  exact ⟨QIP_eq_PSPACE.symm ▸ TQBF_mem_PSPACE, hfb_qip, hfb_ps,
    by simp [X, PromiseProblem.promise],
    PromiseQIP_eq_promiseClass_PSPACE.symm ▸ hX_ps, hX_ps⟩

/-- Genuinely input-dependent full-input-generated verifier on a single private qubit (even when
`x.length > 1`), `w` message qubits, and `r` empty exchange turns: its final turn emits a NOT gate
on qubit `0` iff `x.headD false = true`, and is empty otherwise. -/
private def headFlipVerifier (r w : ℕ) : InputUniformInteractiveVerifier where
  privateWidth _ := 1
  messageWidth _ := w
  exchangeTurns _ := List.replicate r []
  finalTurn x := if x.headD false then [⟨false, ⟨false, 0, []⟩⟩] else []
  computableInPolyTime_privateWidth := .const 1
  computableInPolyTime_messageWidth := .const w
  computableInPolyTime_exchangeTurns := .const (List.replicate r [])
  computableInPolyTime_finalTurn := by
    have hbit : ComputableInPolyTime (fun x : List Bool => x.headD false) encBits encBool :=
      (ComputableInPolyTime.bitsGetDWithInput (.of_eq fun _ => rfl) (.const 0) false).of_enc_eq
        fun x => by cases x <;> rfl
    exact ComputableInPolyTime.ite hbit
      (.const ([⟨false, ⟨false, 0, []⟩⟩] : List PhaseGateCode)) (.const [])
  privateWidth_pos _ := Nat.one_pos
  wellFormed x gs hgs g hg := by
    rcases List.mem_append.mp hgs with hmem | hmem
    · simp [List.eq_of_mem_replicate hmem] at hg
    · rw [List.mem_singleton.mp hmem] at hg
      by_cases h : x.headD false = true
      · rw [ite_eq_left h, List.mem_singleton] at hg
        subst hg
        simp [PhaseGateCode.WellFormed, GateCode.WellFormed]
      · rw [ite_eq_right h] at hg
        exact absurd hg List.not_mem_nil

private theorem headFlipVerifier_acceptProb (r w : ℕ) (x : List Bool) {p : ℕ}
    (strategy : (headFlipVerifier r w).Strategy x p) :
    (headFlipVerifier r w).acceptProb x strategy = if x.headD false then 1 else 0 := by
  let N := 1 + w + p
  let rounds : Circuit N :=
    (List.ofFn fun i : Fin ((headFlipVerifier r w).exchangeTurns x).length =>
      (Circuit.ofPhaseCodes (1 + w) ((headFlipVerifier r w).exchangeTurns x)[i]).mapWires
        (interactionVerifierWires 1 w p) ++
        [⟨w + p, strategy i, interactionProverWires 1 w p⟩]).flatten
  let ψ : Qubits N := Circuit.eval rounds (ket fun _ => false)
  have hψ0 : measureProb ψ (accepting N) = 0 := by
    refine (measureProb_eval_proverOnly Nat.one_pos rounds
      (mem_emptyRounds_proverOnly _ rfl strategy) (ket fun _ => false)).trans ?_
    rw [measureProb_ket]
    simp [mem_accepting (show 0 < 1 + w + p by omega)]
  have hnorm : ‖ψ‖ = 1 := Circuit.norm_run rounds (fun _ => false)
  rw [InputUniformInteractiveVerifier.acceptProb, interactionAcceptProb_eq_accepting]
  change measureProb (Circuit.eval (rounds ++
    (Circuit.ofPhaseCodes (1 + w) ((headFlipVerifier r w).finalTurn x)).mapWires
      (Fin.castAddEmb p)) (ket fun _ => false)) (accepting N) = _
  rw [Circuit.eval_append]
  cases h : x.headD false
  · simp only [headFlipVerifier, h, Bool.false_eq_true, ↓reduceIte, Circuit.ofPhaseCodes,
      List.filterMap_nil, Circuit.mapWires_nil, Circuit.eval_nil]
    exact hψ0
  · have hwf1 : ∀ g ∈ ([⟨false, 0, []⟩] : List GateCode), g.WellFormed (1 + w) := by
      simp [GateCode.WellFormed]
    have hmap :
        (Circuit.ofPhaseCodes (1 + w) [⟨false, ⟨false, 0, []⟩⟩]).mapWires (Fin.castAddEmb p) =
          Circuit.ofCodes N [⟨false, 0, []⟩] := by
      have hsh := Circuit.ofCodes_map_shift (o := 0) (N := N) (by omega : 0 + (1 + w) ≤ N) hwf1
      rw [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at hsh
      have hemb : blockEmb 0 (by omega : 0 + (1 + w) ≤ N) = Fin.castAddEmb p :=
        Function.Embedding.ext fun i => Fin.ext (by rw [blockEmb_apply_val]; rfl)
      rw [hemb] at hsh
      exact hsh.symm
    have hcl : GateCode.IsClassical N [⟨false, 0, []⟩] := by
      intro g hg
      rw [List.mem_singleton.mp hg]
      exact ⟨rfl, by simp [GateCode.WellFormed, N]⟩
    simp only [headFlipVerifier, h, ↓reduceIte, hmap]
    rw [Circuit.measureProb_eval_ofCodes hcl]
    have hflip :
        (∑ y : Fin N → Bool,
          if GateCode.classicalRun [⟨false, 0, []⟩] y ∈ accepting N then ‖ψ.ofLp y‖ ^ 2 else 0) =
        measureProb ψ (accepting N)ᶜ := by
      rw [measureProb, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
      have h0 : 0 < N := by omega
      simp [mem_accepting h0, GateCode.classicalStep, h0]
    change (∑ y : Fin N → Bool, _) = 1
    rw [hflip, measureProb_compl, hnorm, one_pow, hψ0, sub_zero]

/-- Executable `decide` checks for `headFlipVerifier` at `0`, `2`, and `4` messages: its generated
gate list genuinely depends on the bits of `x` (not just `x.length`), uses `privateWidth = 1 < 2` on
length-`2` inputs, and starts `toMultiRoundOracle` at `v0 = 0`, `m0 = 0`. -/
example :
    let V0 := headFlipVerifier 0 0
    let V1 := headFlipVerifier 1 1
    let V2 := headFlipVerifier 2 1
    let O0 := V0.toMultiRoundOracle encBits
    let O1 := V1.toMultiRoundOracle encBits
    let O2 := V2.toMultiRoundOracle encBits
    V0.finalTurn [true, false] ≠ V0.finalTurn [false, false] ∧
    V1.finalTurn [true, false] ≠ V1.finalTurn [false, false] ∧
    V2.finalTurn [true, false] ≠ V2.finalTurn [false, false] ∧
    V0.privateWidth [true, false] < ([true, false] : List Bool).length ∧
    O0.messages [true, false] = 2 ∧ O0.dimV [true, false] = 2 ∧ O0.dimM [true, false] = 1 ∧
    O0.v0 [true, false] = 0 ∧ O0.m0 [true, false] = 0 ∧
    O1.messages [false, false] = 2 ∧ O1.dimV [false, false] = 2 ∧ O1.dimM [false, false] = 2 ∧
    O1.v0 [true, false] = 0 ∧ O1.acc [true, false] 1 = true ∧ O1.acc [true, false] 0 = false ∧
    O2.messages [true, false] = 4 ∧ O2.toPerfectCompletenessHalf.messages [true, false] = 6 := by
  decide

/-- Exact oracle-entry checks for `headFlipVerifier 0 0` on same-length inputs `[true, false]` (NOT
gate on qubit `0`, off-diagonal entry `1`) and `[false, false]` (empty turn, off-diagonal entry
`0`). -/
example :
    let V0 := headFlipVerifier 0 0
    let O0 := V0.toMultiRoundOracle encBits
    (O0.step [true, false] ⟨0, 1, 0, 0, 0⟩).toComplex = 1 ∧
    (O0.step [false, false] ⟨0, 1, 0, 0, 0⟩).toComplex = 0 := by
  intro V0 O0
  have hne : (Cslib.BitString.equivFin 1).symm 1 0 ≠ (Cslib.BitString.equivFin 1).symm 0 0 := by
    intro heq
    have hfun : (Cslib.BitString.equivFin 1).symm 1 = (Cslib.BitString.equivFin 1).symm 0 :=
      funext fun j => by
        fin_cases j
        exact heq
    exact absurd (Equiv.injective _ hfun) (by decide)
  constructor
  · refine ((V0.toMultiRoundOracle_represents encBits [true, false]).step_eq
      ⟨0, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨0, by decide⟩)).trans ?_
    refine (V0.toPaddedVerifierFin_step_apply (encBits [true, false]) ⟨0, by decide⟩
      (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨0, by decide⟩)).trans ?_
    have hcl : GateCode.IsClassical 1 [⟨false, 0, []⟩] := by
      intro g hg
      rw [List.mem_singleton.mp hg]
      exact ⟨rfl, by simp [GateCode.WellFormed]⟩
    let r1 : Fin 1 → Bool :=
      Fin.append ((Cslib.BitString.equivFin 1).symm 1) ((Cslib.BitString.equivFin 0).symm 0)
    let c0 : Fin 1 → Bool :=
      Fin.append ((Cslib.BitString.equivFin 1).symm 0) ((Cslib.BitString.equivFin 0).symm 0)
    refine (Circuit.eval_ket_apply (Circuit.ofCodes 1 [⟨false, 0, []⟩]) c0 r1).symm.trans ?_
    rw [Circuit.eval_ofCodes_ket hcl, ket_apply]
    refine ite_eq_left (funext fun i => ?_)
    fin_cases i
    have hr1 : r1 0 = (Cslib.BitString.equivFin 1).symm 1 0 := Fin.append_left _ _ 0
    have hc0 : c0 0 = (Cslib.BitString.equivFin 1).symm 0 0 := Fin.append_left _ _ 0
    have hstep : GateCode.classicalRun [⟨false, 0, []⟩] c0 0 = !c0 0 := by
      simp [GateCode.classicalStep]
    change r1 0 = GateCode.classicalRun [⟨false, 0, []⟩] c0 0
    rw [hstep, hr1, hc0]
    cases h1 : (Cslib.BitString.equivFin 1).symm 1 0 <;>
      cases h2 : (Cslib.BitString.equivFin 1).symm 0 0 <;> simp_all
  · refine ((V0.toMultiRoundOracle_represents encBits [false, false]).step_eq
      ⟨0, by decide⟩ (⟨1, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨0, by decide⟩)).trans ?_
    refine (V0.toPaddedVerifierFin_step_apply (encBits [false, false]) ⟨0, by decide⟩
      (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨0, by decide⟩)).trans ?_
    simp only [V0, headFlipVerifier, encBits_apply, List.replicate_zero, List.nil_append,
      List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
      Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply]
    refine ite_eq_right fun h => hne ?_
    exact (Fin.append_left _ _ (0 : Fin 1)).symm.trans
      ((congrFun h (Fin.castAdd 0 0)).trans (Fin.append_left _ _ (0 : Fin 1)))

/-- Semantic checks for `headFlipVerifier` at `0` and `2` messages on same-length yes
(`[true, false]`) and no (`[false, false]`) instances, plus `QIPInput` / `PromiseQIPInput`
membership and `toInputUniform` agreement on `0`-message and `4`-message `idleVerifier`s. -/
example :
    let V0 := headFlipVerifier 0 0
    let V1 := headFlipVerifier 1 1
    let firstBit : Set (List Bool) := {x | x.headD false = true}
    let X : PromiseProblem (List Bool) :=
      ⟨{[true, false]}, {[false, false]}, Set.disjoint_singleton.mpr (by decide)⟩
    V0.acceptProb [true, false] (p := 0) Fin.elim0 = 1 ∧
    V0.acceptProb [false, false] (p := 0) Fin.elim0 = 0 ∧
    (∀ (p : ℕ) (s : V1.Strategy [true, false] p), V1.acceptProb [true, false] s = 1) ∧
    (∀ (p : ℕ) (s : V1.Strategy [false, false] p), V1.acceptProb [false, false] s = 0) ∧
    firstBit ∈ QIPInput encBits ∧
    X ∈ PromiseQIPInput encBits ∧
    TQBF ∈ QIPInput encQBF ∧
    (idleVerifier 0 0).toInputUniform.acceptProb [true, false] (p := 0)
      (fun i => Fin.elim0 (i.cast ((idleVerifier 0 0).length_toInputUniform_exchangeTurns _))) = 1 ∧
    (∀ (p : ℕ) (s : (idleVerifier 2 1).Strategy 2 p),
      (idleVerifier 2 1).toInputUniform.acceptProb [true, false]
        (fun i => s (i.cast ((idleVerifier 2 1).length_toInputUniform_exchangeTurns _))) = 1 ∧
      (idleVerifier 2 1).toInputUniform.acceptProb [false, true]
        (fun i => s (i.cast ((idleVerifier 2 1).length_toInputUniform_exchangeTurns _))) = 0) := by
  intro V0 V1 firstBit X
  have hfb : firstBit ∈ QIPInput encBits := by
    refine ⟨headFlipVerifier 1 1, fun x hx => ⟨0, fun _ => 1, ?_⟩, fun x hx _ s => ?_⟩
    · change x.headD false = true at hx
      rw [encBits_apply, headFlipVerifier_acceptProb, hx]
      norm_num
    · have hf : x.headD false = false := Bool.eq_false_iff.mpr hx
      rw [headFlipVerifier_acceptProb, encBits_apply, hf]
      norm_num
  have hX : X ∈ PromiseQIPInput encBits := by
    rw [PromiseQIPInput_eq_promiseClass_PSPACE]
    exact ⟨firstBit, QIPInput_eq_PSPACE.subset hfb, by simp [X, firstBit], by simp [X, firstBit]⟩
  refine ⟨headFlipVerifier_acceptProb 0 0 [true, false] (p := 0) Fin.elim0,
    headFlipVerifier_acceptProb 0 0 [false, false] (p := 0) Fin.elim0,
    fun _ s => headFlipVerifier_acceptProb 1 1 [true, false] s,
    fun _ s => headFlipVerifier_acceptProb 1 1 [false, false] s,
    hfb, hX, QIPInput_eq_PSPACE.symm ▸ TQBF_mem_PSPACE, ?_, fun _ s => ⟨?_, ?_⟩⟩
  · exact ((idleVerifier 0 0).acceptProb_toInputUniform [true, false] (p := 0) Fin.elim0).trans
      (idleVerifier_acceptProb 0 0 [true, false] (p := 0) Fin.elim0)
  · rw [(idleVerifier 2 1).acceptProb_toInputUniform [true, false] s, idleVerifier_acceptProb]
    rfl
  · rw [(idleVerifier 2 1).acceptProb_toInputUniform [false, true] s, idleVerifier_acceptProb]
    rfl

private theorem exists_not_mem_QIP :
    ∃ A : Set (List Bool), A ∉ QIP encBits ∧ PromiseProblem.ofSet A ∉ PromiseQIP encBits := by
  have hcnt : (QIP encBits).Countable := by
    refine (countable_setOf_isDecidable encBits).mono fun A hA => ?_
    obtain ⟨f, ⟨_, _, _, hf, _⟩, hAf⟩ := QIP_eq_PSPACE.subset hA
    exact isDecidable_iff.mpr ⟨f, hf.isComputable, hAf⟩
  have hempty : (∅ : Set (List Bool)) ∈ QIP encBits := by
    rw [QIP_eq_PSPACE]
    exact ⟨fun _ => false, .of_polyTime (.const false), fun _ => by simp⟩
  obtain ⟨g, hg⟩ := hcnt.exists_eq_range ⟨∅, hempty⟩
  let D : Set (List Bool) := {w | w ∉ g w.length}
  have hD : D ∉ QIP encBits := by
    intro hmem
    rw [hg] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hiff : List.replicate n false ∈ D ↔ List.replicate n false ∉ D := by
      conv_lhs => change List.replicate n false ∉ g (List.replicate n false).length
      rw [List.length_replicate, hn]
    exact iff_not_self hiff
  exact ⟨D, hD, hD⟩

/-- Negative witness: `QIP encBits` is countable (via `QIP_eq_PSPACE` and countability of decidable
sets), so some language lies outside `QIP encBits` and its promise problem lies outside
`PromiseQIP encBits`. -/
example :
    ∃ A : Set (List Bool), A ∉ QIP encBits ∧ PromiseProblem.ofSet A ∉ PromiseQIP encBits :=
  exists_not_mem_QIP

/-- Negative witness for full-input-generated verifiers: some language lies outside
`QIPInput encBits` and its promise problem lies outside `PromiseQIPInput encBits`. -/
example :
    ∃ A : Set (List Bool),
      A ∉ QIPInput encBits ∧ PromiseProblem.ofSet A ∉ PromiseQIPInput encBits := by
  rw [PromiseQIPInput_eq_promiseClass_PSPACE, ← PromiseQIP_eq_promiseClass_PSPACE,
    QIPInput_eq_PSPACE, ← QIP_eq_PSPACE]
  exact exists_not_mem_QIP

end CslibFrontierTests.Computability.Complexity.Classes.QIP.PSPACE
