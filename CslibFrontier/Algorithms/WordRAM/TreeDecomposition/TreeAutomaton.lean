/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.TreeAutomaton.Model
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.PrefixFrame
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Data.List.GetD

/-!
# Linear-time Word-RAM evaluator for bottom-up binary tree automata

This module certifies one fixed exact-basis Word-RAM (`Cslib.WordRAM.Program .exact r`) program
evaluating any serialized bottom-up deterministic finite binary tree automaton on a post-order
serialized binary ranked tree (`BinaryDFTAInstance.encode`) in `O(inst.numNodes)` instructions,
with constant factor independent of the automaton state count `Q` and symbol counts.

## Computational model and scope

* **External preprocessing (uncharged by the Word-RAM):**
  - Materializing the flat transition tables (`delta0`, `delta1`, `delta2`, `accept`) and the
    4-word-per-node post-order tree array (`encodeBinaryTreeNodes`) in `BinaryDFTAInstance.encode`
    (or `BinaryDFTAInstance.ofTreeAutomaton`) happens before `State.init inst.encode`.
* **Charged Word-RAM evaluation pass:**
  - Reads the 5-word header (`numStates`, `numSym0`, `numSym1`, `numSym2`, `numNodes`), computes
    the flat table pointers in `O(1)` exact-basis arithmetic, and allocates a `numNodes`-word
    state array via `Memory.allocDirty`.
  - Runs a single bottom-up pass `0 .. numNodes - 1` (`forRangeFoldProg`) dispatching on node
    arity `0`, `1`, or `2` with `O(1)` flat-table indexing (`delta0[sym]`,
    `delta1[sym * Q + s0]`, `delta2[(sym * Q + s0) * Q + s1]`), writing each node's state into
    `state[i]` and returning the root state as the fold accumulator.
  - Reads `accept[rootState]` and returns `1` for acceptance or `0` for rejection.
* **Word-width and step bounds:**
  - Every run takes at most `C * (inst.numNodes + 1) + 1` exact-basis instructions (`C`
    independent of `Q` and symbol counts) whenever `Fits w inst.wordBound` holds.
  - By `BinaryDFTAInstance.wordBound_le`, logarithmic word width
    `w = O(log(numNodes + numSym0 + numSym1 * Q + numSym2 * Q ^ 2 + Q))` suffices.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.inputFits_encode`:
  `Fits w inst.wordBound` implies `InputFits w inst.encode` for every valid `BinaryDFTAInstance`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_evalBinaryDFTA`: fixed
  `Program .exact r` deciding `BinaryDFTAInstance.result` in `≤ C * (inst.numNodes + 1) + 1`
  instructions at every fitting word width `Fits w inst.wordBound`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.uniformComputableInTime_evalBinaryDFTA`:
  `UniformComputableInTime .exact` certificate over valid binary DFTA instances.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_treeAutomaton_linear`: `O(t.size)`
  Word-RAM membership decision for any bottom-up `Cslib.Automata.Tree.TreeAutomaton` over a
  ranked alphabet with `A.maxRank ≤ 2`.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008] (bottom-up deterministic finite
  tree automata and linear-time evaluation).
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968] (classical foundation for finite
  tree automata and monadic second-order decision procedures, motivating linear-time evaluation
  subroutines for bounded-treewidth graph model checking).
* Builds directly and transitively on in-repo modules authored by Edward Lockhart
  (`CslibFrontier/Computability/Automata/Tree/Basic.lean`), Renfei Zhou
  (`CslibFrontier/Computability/WordRAM/Realization/BoundedTactic.lean`), vvauted
  (`CslibFrontier/DataStructure/Memory/TripleFrame.lean`), and Samuel Schlesinger
  (`CslibFrontier/Algorithms/WordRAM/TreeDecomposition/TreeAutomaton/Model.lean`,
  `CslibFrontier/Computability/WordRAM/Function.lean`,
  `CslibFrontier/Computability/WordRAM/Realization/*`,
  `CslibFrontier/Tactic/*`).
-/

public section

universe u

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Automata.Tree
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Bottom-up pass environment and `Memory.Prog` implementation -/

/-- Memory-layout environment threaded through the bottom-up binary DFTA evaluation pass. -/
private structure BinaryDFTAEvalEnv where
  /-- Number of automaton states `Q`. -/
  numStates : ℕ
  /-- Base address of the flat rank-`0` transition table `delta0`. -/
  delta0Ptr : ℕ
  /-- Base address of the flat rank-`1` transition table `delta1`. -/
  delta1Ptr : ℕ
  /-- Base address of the flat rank-`2` transition table `delta2`. -/
  delta2Ptr : ℕ
  /-- Base address of the 4-word-per-node post-order tree array. -/
  nodesPtr : ℕ
  /-- Base address of the allocated `numNodes`-word bottom-up state array. -/
  stateBase : ℕ

/-- Tuple equivalence giving the 6-word register encoding of `BinaryDFTAEvalEnv`. -/
private def BinaryDFTAEvalEnv.equiv : BinaryDFTAEvalEnv ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun e := (e.numStates, e.delta0Ptr, e.delta1Ptr, e.delta2Ptr, e.nodesPtr, e.stateBase)
  invFun := fun (q, d0, d1, d2, nd, st) => ⟨q, d0, d1, d2, nd, st⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding BinaryDFTAEvalEnv := .ofEquiv BinaryDFTAEvalEnv.equiv

/-- Evaluate one post-order binary tree node `i`, write its state to `env.stateBase + i`, and
return that state as the fold accumulator. -/
private def evalNodeStep (p : (BinaryDFTAEvalEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((env, i), _) := p
  let base := env.nodesPtr + 4 * i
  let arity ← Memory.read base
  let sym ← Memory.read (base + 1)
  let q ←
    if arity = 0 then
      Memory.read (env.delta0Ptr + sym)
    else if arity = 1 then do
      let ch0 ← Memory.read (base + 2)
      let st0 ← Memory.read (env.stateBase + ch0)
      Memory.read (env.delta1Ptr + (sym * env.numStates + st0))
    else do
      let ch0 ← Memory.read (base + 2)
      let ch1 ← Memory.read (base + 3)
      let st0 ← Memory.read (env.stateBase + ch0)
      let st1 ← Memory.read (env.stateBase + ch1)
      Memory.read (env.delta2Ptr + ((sym * env.numStates + st0) * env.numStates + st1))
  Memory.write (env.stateBase + i) q
  pure q

/-- Word-width safety predicate guarding one iteration of `evalNodeStep`. -/
private def evalNodeStepSafe (w : ℕ) (p : (BinaryDFTAEvalEnv × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  let ((env, i), _) := p
  let base := env.nodesPtr + 4 * i
  let arity := s.mem base
  let sym := s.mem (base + 1)
  Fits w 4 ∧
  Fits w (base + 3) ∧
  Fits w (env.stateBase + i) ∧
  if arity = 0 then
    Fits w (env.delta0Ptr + sym)
  else if arity = 1 then
    let ch0 := s.mem (base + 2)
    let st0 := s.mem (env.stateBase + ch0)
    Fits w (env.stateBase + ch0) ∧
    Fits w (env.delta1Ptr + (sym * env.numStates + st0))
  else
    let ch0 := s.mem (base + 2)
    let ch1 := s.mem (base + 3)
    let st0 := s.mem (env.stateBase + ch0)
    let st1 := s.mem (env.stateBase + ch1)
    Fits w (env.stateBase + ch0) ∧
    Fits w (env.stateBase + ch1) ∧
    Fits w (sym * env.numStates + st0) ∧
    Fits w (env.delta2Ptr + ((sym * env.numStates + st0) * env.numStates + st1))

private theorem realizesBounded_evalNodeStep :
    RealizesBounded .exact evalNodeStep WordEncoding.encode WordEncoding.encode
      evalNodeStepSafe (fun _ _ => 0) := by
  unfold evalNodeStep
  realize cases ⟨⟨env, i⟩, acc⟩
  all_goals
    obtain ⟨h4, hbase3, hst, hbr⟩ := h
    fits

private def evalPassProg (d : (BinaryDFTAEvalEnv × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((env, n), init) := d
  forRangeFoldProg evalNodeStep env n init

private theorem realizesBounded_evalPassProg :
    RealizesBounded .exact evalPassProg WordEncoding.encode WordEncoding.encode
      (fun w d s =>
        let ((env, n), init) := d
        forRangeFoldSafe evalNodeStep evalNodeStepSafe w env n init s)
      (fun _ _ => 0) :=
  realizesBounded_forRangeFoldProg realizesBounded_evalNodeStep fun ⟨⟨_, _⟩, _⟩ _ => by
    unfold evalNodeStep
    prog_cost

/-- Top-level exact-basis Word-RAM program evaluating a serialized `BinaryDFTAInstance` loaded at
`Memory.State.init inst.encode` in a single bottom-up pass of `O(inst.numNodes)` instructions. -/
private def runBinaryDFTAProg (_ : Unit) : Memory.Prog ℕ := do
  let numStates ← Memory.read 1
  let numSym0 ← Memory.read 2
  let numSym1 ← Memory.read 3
  let numSym2 ← Memory.read 4
  let numNodes ← Memory.read 5
  let delta0Ptr := 6
  let delta1Ptr := delta0Ptr + numSym0
  let delta2Ptr := delta1Ptr + numSym1 * numStates
  let acceptPtr := delta2Ptr + numSym2 * numStates * numStates
  let nodesPtr := acceptPtr + numStates
  let stateBase ← Memory.allocDirty numNodes
  let env : BinaryDFTAEvalEnv :=
    ⟨numStates, delta0Ptr, delta1Ptr, delta2Ptr, nodesPtr, stateBase⟩
  let rootState ← evalPassProg ((env, numNodes), 0)
  Memory.read (acceptPtr + rootState)

/-! ### Initial layout, input fit, and bottom-up pass verification -/

/-- Every word of `inst.encode` (and its length) fits within `w` bits when `inst.Valid` and
`Fits w inst.wordBound`. -/
theorem BinaryDFTAInstance.inputFits_encode {w : ℕ} (inst : BinaryDFTAInstance) (hval : inst.Valid)
    (hw : Fits w inst.wordBound) : InputFits w inst.encode := by
  refine ⟨hw.of_le ?_, fun x hx => hw.of_le (inst.mem_encode_le_wordBound hval x hx)⟩
  unfold BinaryDFTAInstance.wordBound
  omega

private abbrev dftaEnv (inst : BinaryDFTAInstance) : BinaryDFTAEvalEnv :=
  let d1 := 6 + inst.numSym0
  let d2 := d1 + inst.numSym1 * inst.numStates
  let acc := d2 + inst.numSym2 * inst.numStates * inst.numStates
  ⟨inst.numStates, 6, d1, d2, acc + inst.numStates, inst.encode.length + 1⟩

private theorem holdsIn_encode_decode {inst : BinaryDFTAInstance} {t : Memory.State}
    (hval : inst.Valid) (ht : HoldsIn 1 inst.encode t) :
    let env := dftaEnv inst
    let acceptPtr := env.delta2Ptr + inst.numSym2 * inst.numStates * inst.numStates
    t.mem 1 = inst.numStates ∧ t.mem 2 = inst.numSym0 ∧ t.mem 3 = inst.numSym1 ∧
    t.mem 4 = inst.numSym2 ∧ t.mem 5 = inst.numNodes ∧
    HoldsIn env.delta0Ptr inst.delta0 t ∧
    HoldsIn env.delta1Ptr inst.delta1 t ∧
    HoldsIn env.delta2Ptr inst.delta2 t ∧
    HoldsIn acceptPtr (inst.accept.map fun b => if b then 1 else 0) t ∧
    HoldsIn env.nodesPtr (encodeBinaryTreeNodes inst.nodes) t := by
  simp only [BinaryDFTAInstance.encode, HoldsIn.append_iff, HoldsIn.cons_iff, List.length_append,
    List.length_cons, List.length_nil, List.length_map, hval.delta0_len, hval.delta1_len,
    hval.delta2_len, hval.accept_len, ← Nat.add_assoc, Nat.reduceAdd] at ht
  obtain ⟨⟨⟨⟨⟨⟨_, hm1, _, hm2, _, hm3, _, hm4, _, hm5, _⟩, hd0⟩, hd1⟩, hd2⟩, hacc⟩, hnd⟩ := ht
  exact ⟨hm1, hm2, hm3, hm4, hm5, hd0, hd1, hd2, hacc, by simpa [dftaEnv, Nat.add_assoc] using hnd⟩

private theorem holdsIn_nodes_get {inst : BinaryDFTAInstance} {t : Memory.State}
    (hnd : HoldsIn (dftaEnv inst).nodesPtr (encodeBinaryTreeNodes inst.nodes) t)
    {k : ℕ} (hk : k < inst.nodes.length) :
    let base := (dftaEnv inst).nodesPtr + 4 * k
    let node := inst.nodes[k]'hk
    base + 3 < t.frontier ∧ t.mem base = node.arity ∧ t.mem (base + 1) = node.sym ∧
    t.mem (base + 2) = node.left ∧ t.mem (base + 3) = node.right := by
  have hfr := length_encodeBinaryTreeNodes inst.nodes ▸ hnd.1
  have hg (o : Fin 4) : t.mem ((dftaEnv inst).nodesPtr + 4 * k + o.val) =
      (inst.nodes[k]'hk).encode[o.val]'o.isLt := by
    rw [Nat.add_assoc, hnd.get (4 * k + o.val) (length_encodeBinaryTreeNodes _ ▸ by omega)]
    exact encodeBinaryTreeNodes_getElem _ hk o.isLt
  exact ⟨by omega, Nat.add_zero _ ▸ hg 0, hg 1, hg 2, hg 3⟩

private theorem post_update_prefix {inst : BinaryDFTAInstance} {k : ℕ} {mem : ℕ → ℕ}
    (hprev : ∀ j < k, mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0) :
    ∀ j < k + 1, Function.update mem ((dftaEnv inst).stateBase + k) (inst.evalStates.getD k 0)
      ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0 :=
  Nat.forall_lt_succ_right.2 ⟨fun j hj => by
    update_simp
    exact hprev j hj, by update_simp⟩

private theorem evalNodeStep_spec {w : ℕ} {inst : BinaryDFTAInstance} (hval : inst.Valid)
    (hw : Fits w inst.wordBound) {k acc : ℕ} (hk : k < inst.numNodes) {t : Memory.State}
    (hfr : t.frontier = inst.encode.length + 1 + inst.numNodes) (ht : HoldsIn 1 inst.encode t)
    (hprev : ∀ j < k, t.mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0) :
    evalNodeStepSafe w ((dftaEnv inst, k), acc) t ∧
    Memory.FramedTriple w t (evalNodeStep ((dftaEnv inst, k), acc)) 8
      (Set.Ico (dftaEnv inst).stateBase ((dftaEnv inst).stateBase + inst.numNodes)) fun r t' =>
        t'.frontier = inst.encode.length + 1 + inst.numNodes ∧
        (0 < k + 1 → r = inst.evalStates.getD k 0) ∧
        ∀ j < k + 1, t'.mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0 := by
  obtain ⟨-, -, -, -, -, hd0, hd1, hd2, -, hnd⟩ := holdsIn_encode_decode hval ht
  have hlen := inst.length_encode_of_valid hval
  unfold BinaryDFTAInstance.wordBound at hw
  obtain ⟨hbase_lt, hm0, hm1, hm2, hm3⟩ := holdsIn_nodes_get hnd hk
  have hfit_q : Fits w (inst.evalStates.getD k 0) := by fits [inst.evalStates_lt hval hk]
  have hstep := inst.evalStates_getD_step hval hk
  have slt {a b n q : ℕ} (ha : a < n) (hb : b < q) : a * q + b < n * q := by stride_omega
  dsimp only [evalNodeStepSafe, evalNodeStep, dftaEnv] at hbase_lt hm0 hm1 hm2 hm3 ⊢
  simp only [hm0, hm1, hm2, hm3]
  rcases hval.nodes_valid k hk with ⟨ha0, hsym, _, _⟩ | ⟨ha1, hsym, hl, _⟩ | ⟨ha2, hsym, hl, hr⟩
  · simp only [ha0, ↓reduceIte] at hstep ⊢
    refine ⟨⟨by fits, by fits, by fits, by fits⟩, ?_⟩
    framed_triple [hm0, hm1, ha0, hd0.getD _ (hval.delta0_len.symm ▸ hsym) 0, ← hstep]
    exact ⟨hfr, fun _ => rfl, post_update_prefix hprev⟩
  · have hst0 := hprev _ hl
    have hidx := slt hsym (inst.evalStates_lt hval (hl.trans hk))
    simp only [hst0, ha1, Nat.one_ne_zero, ↓reduceIte] at hstep ⊢
    refine ⟨⟨by fits, by fits, by fits, by fits, by fits⟩, ?_⟩
    framed_triple [hm0, hm1, hm2, ha1, hst0, hd1.getD _ (hval.delta1_len.symm ▸ hidx) 0, ← hstep]
    exact ⟨hfr, fun _ => rfl, post_update_prefix hprev⟩
  · obtain ⟨hst0, hst1⟩ : _ ∧ _ := ⟨hprev _ hl, hprev _ hr⟩
    have hmid := slt hsym (inst.evalStates_lt hval (hl.trans hk))
    have hidx := slt hmid (inst.evalStates_lt hval (hr.trans hk))
    have hq := Nat.le_mul_of_pos_right (inst.numSym2 * inst.numStates) hval.numStates_pos
    simp only [hst0, hst1, ha2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hstep ⊢
    refine ⟨⟨by fits, by fits, by fits, by fits, by fits, by fits, by fits⟩, ?_⟩
    framed_triple [hm0, hm1, hm2, hm3, ha2, hst0, hst1,
      hd2.getD _ (hval.delta2_len.symm ▸ hidx) 0, ← hstep]
    exact ⟨hfr, fun _ => rfl, post_update_prefix hprev⟩

private theorem evalPassProg_spec {w : ℕ} {inst : BinaryDFTAInstance} (hval : inst.Valid)
    (hw : Fits w inst.wordBound) :
    let env := dftaEnv inst
    let s₀ := Memory.State.init inst.encode
    let s₁ : Memory.State := ⟨s₀.mem, s₀.frontier + inst.numNodes⟩
    let S := Set.Ico env.stateBase (env.stateBase + inst.numNodes)
    forRangeFoldSafe evalNodeStep evalNodeStepSafe w env inst.numNodes 0 s₁ ∧
    Memory.FramedTriple w s₁ (evalPassProg ((env, inst.numNodes), 0)) (8 * inst.numNodes) S
      fun rootState s₂ =>
        rootState = inst.evalStates.getD (inst.numNodes - 1) 0 ∧
        HoldsIn (env.delta2Ptr + inst.numSym2 * inst.numStates * inst.numStates)
          (inst.accept.map fun b => if b then 1 else 0) s₂ := by
  have henc {t hi} (hm : Memory.Modifies (Set.Ico (inst.encode.length + 1) hi)
      ⟨(Memory.State.init inst.encode).mem, inst.encode.length + 1 + inst.numNodes⟩ t) :=
    ((holdsIn_init _).of_modifies (Memory.Modifies.allocDirty _ _) (by simp)).of_modifies hm
      fun _ _ hlt hmem => absurd hmem.1 (not_le.mpr (by omega))
  exact forRangeFoldProg_framed
    (fun k acc t => t.frontier = inst.encode.length + 1 + inst.numNodes ∧
      (0 < k → acc = inst.evalStates.getD (k - 1) 0) ∧
      ∀ j < k, t.mem ((dftaEnv inst).stateBase + j) = inst.evalStates.getD j 0)
    ⟨rfl, by simp, by simp⟩
    (fun k hk _ _ ⟨htfr, _, hprev⟩ hm => evalNodeStep_spec hval hw hk htfr (henc hm) hprev)
    fun _ _ h hm => ⟨h.2.1 hval.nodes_pos, (holdsIn_encode_decode hval (henc hm)).2.2.2.2.2.2.2.2.1⟩

/-- End-to-end framed specification for `runBinaryDFTAProg`: admissible history, output agreement
with `inst.result`, and linear memory-cost bound `8 * (inst.numNodes + 1)`. -/
private theorem runBinaryDFTAProg_spec {w : ℕ} (inst : BinaryDFTAInstance) (hval : inst.Valid)
    (hw : Fits w inst.wordBound) :
    Memory.FramedTriple w (Memory.State.init inst.encode) (runBinaryDFTAProg ())
      (8 * (inst.numNodes + 1)) Set.univ fun r _ => r = inst.result := by
  obtain ⟨hm1, hm2, hm3, hm4, hm5, -⟩ := holdsIn_encode_decode hval (holdsIn_init inst.encode)
  have hfr₀ : (Memory.State.init inst.encode).frontier = inst.encode.length + 1 := rfl
  have hlen := inst.length_encode_of_valid hval
  unfold BinaryDFTAInstance.wordBound at hw
  obtain ⟨r, s₂, -, -, hpass, -, ⟨hr, hacc₂⟩⟩ := (evalPassProg_spec hval hw).2.exists_eq
  have hlt := hr ▸ inst.evalStates_lt hval (Nat.sub_lt hval.nodes_pos Nat.zero_lt_one)
  have hacc_lt := (Nat.add_lt_add_left hlt _).trans_le (by simpa [hval.accept_len] using hacc₂.1)
  framed_triple [runBinaryDFTAProg, hm1, hm2, hm3, hm4, hm5, hfr₀]
  simpa only [dftaEnv, BinaryDFTAInstance.result, ← hr, List.getD_eq_getElem _ false
    (hval.accept_len.symm ▸ hlt)] using
    (hacc₂.get r (by simpa [hval.accept_len] using hlt)).trans (List.getElem_map ..)

/-- Frontier-bounded exact-basis Word-RAM realization certificate for `runBinaryDFTAProg`. -/
private theorem runBinaryDFTAProg_realizesBounded :
    RealizesBounded .exact runBinaryDFTAProg WordEncoding.encode WordEncoding.encode
      (fun w _ s =>
        ∃ inst : BinaryDFTAInstance,
          s = Memory.State.init inst.encode ∧
          inst.Valid ∧
          Fits w inst.wordBound)
      (fun _ _ => 0) := by
  unfold runBinaryDFTAProg
  realize [realizesBounded_evalPassProg]
  all_goals
    obtain ⟨inst, rfl, hval, hw⟩ := h
    obtain ⟨hm1, hm2, hm3, hm4, hm5, -⟩ := holdsIn_encode_decode hval (holdsIn_init inst.encode)
    have hlen := inst.length_encode_of_valid hval
    unfold BinaryDFTAInstance.wordBound at hw
  all_goals try simp only [hm1, hm2, hm3, hm4, hm5]
  all_goals try exact (evalPassProg_spec hval hw).1
  all_goals try fits [Nat.le_mul_of_pos_right (inst.numSym2 * inst.numStates) hval.numStates_pos]
  change Fits w (_ + (Memory.spec 0).clientResult _ (evalPassProg ((dftaEnv inst, _), 0)))
  rw [(framedTriple_iff_realization.mp (evalPassProg_spec hval hw).2).2.2.2.1]
  fits [inst.evalStates_lt hval (Nat.sub_lt hval.nodes_pos Nat.zero_lt_one)]

/-! ### Top-level Word-RAM linear-time evaluator theorems -/

/-- One fixed exact-basis Word-RAM program evaluates any valid serialized `BinaryDFTAInstance`
in `≤ C * (inst.numNodes + 1) + 1` instructions (with constant `C` independent of `numStates` and
symbol counts) at every word width `w` satisfying `Fits w inst.wordBound` and
`InputFits w inst.encode`. -/
theorem exists_program_evalBinaryDFTA :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      prog.ComputesInTime
        (fun _ inst => inst.encode)
        (fun inst _ => C * (inst.numNodes + 1) + 1)
        (fun inst w => inst.Valid ∧ Fits w inst.wordBound)
        BinaryDFTAInstance.result := by
  obtain ⟨r, C, pc, prog, _, _, hexec⟩ :=
    runBinaryDFTAProg_realizesBounded.toRealizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, C * 9, prog, fun inst w ⟨hval, hw⟩ hin => ?_⟩
  obtain ⟨hv, hc, -, hr⟩ := framedTriple_iff_realization.mp (runBinaryDFTAProg_spec inst hval hw)
  unfold BinaryDFTAInstance.wordBound at hw
  obtain ⟨y, n, hrun, hhalt, _, _, hle⟩ :=
    hexec w () inst.encode (·.elim0) (Nat.zero_le _) (by fits) hin ⟨inst, rfl, hval, hw⟩ hv
  rw [clientResult_width, hr] at hhalt
  refine ⟨n + 1, ⟨⟨pc, y⟩, n, hrun, hhalt, rfl⟩, hle.trans ?_⟩
  simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_left C (by omega)) 1

/-- Uniform exact-basis Word-RAM computability certificate for valid `BinaryDFTAInstance`
evaluation in linear time `O(inst.numNodes)`. -/
theorem uniformComputableInTime_evalBinaryDFTA :
    ∃ C : ℕ,
      UniformComputableInTime .exact
        (fun inst : { inst : BinaryDFTAInstance // inst.Valid } => inst.val.result)
        (fun _ inst => inst.val.encode)
        (fun inst _ => C * (inst.val.numNodes + 1) + 1)
        (fun inst w => Fits w inst.val.wordBound) := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_evalBinaryDFTA
  refine ⟨C, r, prog, fun inst w hw hin => hcomp inst.val w ⟨inst.property, hw⟩ hin, fun inst => ?_⟩
  obtain ⟨w, hw_le, hin⟩ := InputFits.exists_width inst.val.encode inst.val.wordBound
  exact ⟨w, (fits_self inst.val.wordBound).mono hw_le, hin⟩

/-- **Linear-time Word-RAM membership for bottom-up binary tree automata** (see
[Comon et al.][ComonEtAl2008] and [Thatcher and Wright][ThatcherWright1968] for deterministic
bottom-up tree automata; used as background infrastructure for linear-time MSO evaluation on
parse trees): one fixed exact-basis Word-RAM program decides `t ∈ M.language` (returning `1` if
`M.eval t ∈ M.accept`, else `0`) from the pre-serialized instance
`BinaryDFTAInstance.ofTreeAutomaton E M eQ t` in `≤ C * (t.size + 1) + 1` instructions (`C`
independent of `M`, `A`, and `Q`) at every word width `w` satisfying `Fits w inst.wordBound`. -/
theorem exists_program_treeAutomaton_linear :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {A : RankedAlphabet.{u}}, A.maxRank ≤ 2 → ∀ {Q : ℕ}
        (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q)
        (t : RTree A) (w : ℕ),
        let inst := BinaryDFTAInstance.ofTreeAutomaton E M eQ t
        Fits w inst.wordBound →
        ∃ steps,
          Executes w prog (.init inst.encode) (if M.eval t ∈ M.accept then 1 else 0) steps ∧
          steps ≤ C * (t.size + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_evalBinaryDFTA
  refine ⟨r, C, prog, fun {A} hmax {Q} E M eQ t w hw => ?_⟩
  let inst := BinaryDFTAInstance.ofTreeAutomaton E M eQ t
  have hval := BinaryDFTAInstance.valid_ofTreeAutomaton hmax E M eQ t
  obtain ⟨steps, hexec, hsteps⟩ := hcomp inst w ⟨hval, hw⟩ (inst.inputFits_encode hval hw)
  dsimp only [inst] at hexec hsteps
  rw [BinaryDFTAInstance.result_ofTreeAutomaton hmax] at hexec
  rw [BinaryDFTAInstance.numNodes_ofTreeAutomaton hmax] at hsteps
  exact ⟨steps, hexec, hsteps⟩

/-! ### Inline accepting, rejecting, and single-leaf boundary witnesses -/

/-- A 2-state parity DFTA over a binary alphabet (1 leaf symbol `0` with value `1`, 1 unary
negation symbol, 1 binary XOR symbol): accepts a tree iff its bottom-up parity is `1`. -/
private def parityInst (nodes : List BinaryTreeNode) : BinaryDFTAInstance where
  numStates := 2
  numSym0 := 1
  numSym1 := 1
  numSym2 := 1
  delta0 := [1]
  delta1 := [1, 0]
  delta2 := [0, 1, 1, 0]
  accept := [false, true]
  nodes := nodes

/-- Single-leaf accepting witness (`arity = 0`, 1 node -> state `1`, accepted). -/
private example :
    let inst := parityInst [⟨0, 0, 0, 0⟩]
    inst.Valid ∧ inst.result = 1 ∧ inst.numNodes = 1 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst],
    by simp [parityInst], ?_⟩, rfl, rfl⟩
  intro i hi
  have hi0 : i = 0 := by
    simp only [parityInst, List.length_singleton] at hi
    omega
  subst hi0
  exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩

/-- Rejecting binary-tree witness (`XOR(leaf, leaf)` -> state `0`, rejected). -/
private example :
    let inst := parityInst [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 1⟩]
    inst.Valid ∧ inst.result = 0 ∧ inst.numNodes = 3 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst],
    by simp [parityInst], ?_⟩, rfl, rfl⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [parityInst, List.length_cons, List.length_nil] at hi
    omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst]⟩)

/-- Accepting unary-over-binary witness (`NOT(XOR(leaf, leaf))` -> state `1`, accepted). -/
private example :
    let inst := parityInst [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 1⟩, ⟨1, 0, 2, 0⟩]
    inst.Valid ∧ inst.result = 1 ∧ inst.numNodes = 4 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst],
    by simp [parityInst], ?_⟩, rfl, rfl⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [parityInst, List.length_cons, List.length_nil] at hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inl ⟨rfl, by simp [parityInst], rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, by simp [parityInst], by simp [parityInst], by simp [parityInst]⟩)
  · exact Or.inr (Or.inl ⟨rfl, by simp [parityInst], by simp [parityInst], rfl⟩)

end Cslib.Algorithms.WordRAM.TreeDecomposition
