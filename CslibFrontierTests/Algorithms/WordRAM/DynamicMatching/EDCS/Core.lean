/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core
import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance
import CslibFrontier.Computability.WordRAM.SymbolicExec

set_option linter.privateModule false

/-!
# Tests for EDCS Core and Maintenance modules

Tests instantiation of `balancedParams`, extremal graph parameters, `spec.valid` and
`AbstractState` handle-invariant boundary witnesses, a concrete Word-RAM execution trace on a 2x2
graph (`allocSpanCode -> initSetupCode -> allocAndLinkGCode -> addToHCode -> maintainCode ->
removeFromHCode -> unlinkAndFreeGCode`), and the two-sided EDCS degree invariants established upon
draining all work stacks with `maintainCode`.
-/

namespace CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.EDCS
open Cslib.Algorithms.WordRAM.DynamicMatching.EDCS
open Cslib.DataStructure
open Cslib.WordRAM

/-- Test parameter instantiation for balancedParams. -/
example : (balancedParams 100 100 10 10 (by decide)).nL = 100 := by rfl

/-- Test extremal graph evaluation. -/
example : extremalGraph 3 (⟨0, by decide⟩, ⟨0, by decide⟩) = false := by decide

/-! ### 1. Concrete 2x2 Parameters, `spec.valid`, and `AbstractState` Boundary Witnesses -/

/-- Family of concrete 2x2 bipartite EDCS parameters parameterized by handle capacity `maxE`
(`beta = 4`, `betaScan = 3`, `gamma = 1`, `betaLo = 1`). -/
private abbrev mkSampleParams (maxE : ℕ) : Params where
  nL := 2
  nR := 2
  maxEdges := maxE
  beta := 4
  betaScan := 3
  gamma := 1
  phasesK := 1
  epochR := 2
  hBetaScan := by decide
  hBeta := by decide
  hGamma := by decide
  hK := by decide
  hR := by decide

/-- Concrete 2x2 EDCS parameter bundle with capacity `4`. -/
private abbrev sampleParams : Params := mkSampleParams 4

/-- Concrete 2x2 EDCS parameter bundle with capacity `1` to witness handle-pool exhaustion. -/
private abbrev capOneParams : Params := mkSampleParams 1

/-- Single-edge graph `(0, 0)` on `Fin 2 × Fin 2`. -/
private def singleEdgeGraph : Fin 2 × Fin 2 → Bool :=
  fun e => decide (e = (0, 0))

/-- Construct a single-edge `AbstractState (mkSampleParams maxE)` with `(0, 0)` at handle `0`
and matched. -/
private def singleEdgeState (maxE : ℕ) (hmax : 0 < maxE) :
    AbstractState (mkSampleParams maxE) where
  graph := singleEdgeGraph
  handleEdge h := if h.val = 0 then some (0, 0) else none
  handles_inj := fun h₁ h₂ _ hh₁ hh₂ => by
    split_ifs at hh₁ with h1
    split_ifs at hh₂ with h2
    exact Fin.ext (h1.trans h2.symm)
  graph_iff_handle := fun ⟨u, v⟩ => by
    simp only [singleEdgeGraph, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨0, hmax⟩, by simp⟩
    · rintro ⟨h, hh⟩
      split_ifs at hh with h0
      cases hh
      exact ⟨rfl, rfl⟩
  matching := {(0, 0)}
  isMatching := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_singleton] at he
      subst he
      rfl
    · intro _ _ _ h₁ h₂
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
    · intro _ _ _ h₁ h₂
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm
  approx_bound := fun M' hM' => by
    have hsub : M' ⊆ {((0 : Fin 2), (0 : Fin 2))} := by
      intro e he
      have hg := hM'.1 e he
      simp only [singleEdgeGraph, decide_eq_true_eq] at hg
      exact Finset.mem_singleton.mpr hg
    have hcard : M'.card ≤ 1 := Finset.card_le_card hsub
    have hnum_le : (mkSampleParams maxE).approxNum ≤ (mkSampleParams maxE).approxDen := by
      dsimp only [mkSampleParams, Params.approxNum, Params.approxDen, Params.betaLo]
      decide
    have hmul := Nat.mul_le_mul_left (mkSampleParams maxE).approxNum hcard
    simpa only [Finset.card_singleton, Nat.mul_one] using hmul.trans hnum_le

/-- Failing and passing boundary witnesses for `spec.valid` and the `AbstractState` handle
invariants (`handles_inj` and `graph_iff_handle`). -/
theorem test_edcs_spec_boundaries :
    let s0 := initState sampleParams
    let s1 := singleEdgeState 4 (by decide)
    let sFull := singleEdgeState 1 (by decide)
    (spec sampleParams).valid s0 (.insertEdge 0 0) ∧
    ¬(spec sampleParams).valid s0 (.deleteEdge 0) ∧
    ¬(spec sampleParams).valid s1 (.insertEdge 0 0) ∧
    ¬(spec sampleParams).valid s1 (.deleteEdge 1) ∧
    ¬(spec capOneParams).valid sFull (.insertEdge 1 1) ∧
    (∀ s : AbstractState sampleParams,
      ¬(s.handleEdge 0 = some (0, 0) ∧ s.handleEdge 1 = some (0, 0))) ∧
    (∀ s : AbstractState sampleParams,
      s.graph (0, 0) = false → s.handleEdge 0 ≠ some (0, 0)) := by
  intro s0 s1 sFull
  refine ⟨⟨rfl, ⟨0, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, he⟩
    cases he
  · rintro ⟨hfalse, _⟩
    cases hfalse
  · rintro ⟨_, he⟩
    cases he
  · rintro ⟨_, h, hh⟩
    have h0 : h = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.isLt))
    subst h0
    cases hh
  · intro s ⟨h0, h1⟩
    exact absurd (s.handles_inj 0 1 (0, 0) h0 h1) (by decide)
  · intro s hfalse h0
    exact Bool.false_ne_true (hfalse.symm.trans ((s.graph_iff_handle (0, 0)).mpr ⟨0, h0⟩))

/-! ### 2. Concrete 2x2 Word-RAM Trace (`allocSpan -> init -> link -> addToH -> maintain ->
removeFromH -> unlink`) -/

/-- Execute a single register immediate load `r ← #v` in 1 step. -/
private theorem exec_setReg {w : ℕ} {x : Data 48} (r : Fin 48) {v : ℕ} (hv : Fits w v) :
    ExecWithin w (ram[ r ← #v ] : Code .standard 48) x (x.set r v) 1 := by
  refine WP.execWithin ?_
  wram_exec [hv]
  rfl

/-- `MaintFrame` preserves `MatchInv` because maintenance never writes to matching arrays. -/
private theorem maintFrame_matchInv {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hm : MatchInv P base mem) :
    MatchInv P base mem' := by
  have hkeep {a : ℕ} (ha : ¬MaintMod P base a) : mem' a = mem a := hf a ha
  refine hm.of_eq ?_ (fun h => ?_) (fun h _ => ?_) (fun i hi => ?_) (fun u => ?_) (fun v => ?_)
  · exact hkeep (by
      unfold MaintMod
      dsimp only [sMatchCard, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL, aRightBase,
        aDegHR, aMatchR, aOvStackR, aLeftBase]
      omega)
  · have := h.isLt
    exact hkeep (by
      unfold MaintMod
      dsimp only [aInM, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL, aRightBase,
        aDegHR, aMatchR, aOvStackR, aLeftBase]
      omega)
  · have := h.isLt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact hkeep (by
      unfold MaintMod
      dsimp only [aAlive, aUEnd, aVEnd, aPosM, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL,
        aRightBase, aDegHR, aMatchR, aOvStackR, aLeftBase]
      omega)
  · have := hm.matchCard_le
    exact hkeep (by
      unfold MaintMod
      dsimp only [aMatchEdges, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL, aRightBase,
        aDegHR, aMatchR, aOvStackR, aLeftBase]
      omega)
  · have := u.isLt
    exact hkeep (by
      unfold MaintMod
      dsimp only [aMatchL, aInH, aPosHL, aPosHR, aDegHL, aOvStackL, aRightBase,
        aDegHR, aMatchR, aOvStackR, aLeftBase]
      omega)
  · have := v.isLt
    exact hkeep (by
      unfold MaintMod
      dsimp only [aMatchR, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL, aRightBase,
        aDegHR, aOvStackR, aLeftBase]
      omega)

/-- Initial zeroed 48-register Word-RAM state holding `encodeParams sampleParams` in `0..7` and
`rFrontier = 0`. -/
private def sampleInitData : Data 48 where
  regs r := if h : r.val < 8 then encodeParams sampleParams ⟨r.val, h⟩ else 0
  mem _ := 0

/-- If `memPotMaint` equals the bare `G \ H` cost on a 1-edge graph with `numG = 1` and `numH = 0`,
then all `degH` and `scanDeg` entries vanish. -/
private theorem zero_deg_of_pot_eq {mem : ℕ → ℕ}
    (hnumG : mem (0 + sNumG) = 1) (hnumH : mem (0 + sNumH) = 0)
    (hpot : memPotMaint sampleParams 0 mem =
      sampleParams.kFlip * (sampleParams.beta + sampleParams.betaScan)) :
    (∀ u : Fin 2, mem (aDegHL sampleParams 0 + u.val) = 0 ∧
      mem (aScanDegL sampleParams 0 + u.val) = 0) ∧
    (∀ v : Fin 2, mem (aDegHR sampleParams 0 + v.val) = 0 ∧
      mem (aScanDegR sampleParams 0 + v.val) = 0) := by
  unfold memPotMaint at hpot
  rw [hnumG, hnumH] at hpot
  simp only [Nat.sub_zero, Nat.mul_one, Nat.mul_add] at hpot
  have hkf : sampleParams.kFlip ≠ 0 := Nat.succ_ne_zero _
  have hcsc : sampleParams.cSc ≠ 0 := Nat.succ_ne_zero _
  have hDL0 : ∑ u : Fin 2, (mem (aDegHL sampleParams 0 + u.val)) ^ 2 = 0 :=
    (Nat.mul_eq_zero.mp (by omega)).resolve_left hkf
  have hDR0 : ∑ v : Fin 2, (mem (aDegHR sampleParams 0 + v.val)) ^ 2 = 0 :=
    (Nat.mul_eq_zero.mp (by omega)).resolve_left hkf
  have hSL0 : ∑ u : Fin 2, (mem (aScanDegL sampleParams 0 + u.val) -
      mem (aDegHL sampleParams 0 + u.val)) = 0 :=
    (Nat.mul_eq_zero.mp (by omega)).resolve_left hcsc
  have hSR0 : ∑ v : Fin 2, (mem (aScanDegR sampleParams 0 + v.val) -
      mem (aDegHR sampleParams 0 + v.val)) = 0 :=
    (Nat.mul_eq_zero.mp (by omega)).resolve_left hcsc
  have hDL : ∀ u : Fin 2, mem (aDegHL sampleParams 0 + u.val) = 0 := fun u =>
    (Nat.pow_eq_zero.mp (Finset.sum_eq_zero_iff.mp hDL0 u (Finset.mem_univ u))).1
  have hDR : ∀ v : Fin 2, mem (aDegHR sampleParams 0 + v.val) = 0 := fun v =>
    (Nat.pow_eq_zero.mp (Finset.sum_eq_zero_iff.mp hDR0 v (Finset.mem_univ v))).1
  refine ⟨fun u => ⟨hDL u, ?_⟩, fun v => ⟨hDR v, ?_⟩⟩
  · have hs := Finset.sum_eq_zero_iff.mp hSL0 u (Finset.mem_univ u)
    have := hDL u
    omega
  · have hs := Finset.sum_eq_zero_iff.mp hSR0 v (Finset.mem_univ v)
    have := hDR v
    omega

/-- Stage 1 of the concrete 2x2 Word-RAM EDCS trace: runs `allocSpanCode`, `initSetupCode`, and
`allocAndLinkGCode` on edge `(0, 0)` from `sampleInitData` at `w = 16, base = 0`. -/
private theorem edcs_trace_stage1 :
    ∃ (x1 x2 x3 : Data 48) (h : Fin 4),
      ExecWithin 16 allocSpanCode sampleInitData x1 17 ∧
      ExecWithin 16 initSetupCode x1 x2 260 ∧
      Rep sampleParams 16 0 (initState sampleParams) x2 ∧
      ExecWithin 16
        (.seq (ram[ rZero ← #0; rOne ← #1; rU ← #0; rV ← #0 ]) allocAndLinkGCode)
        x2 x3 129 ∧
      x3.regs rBase = 0 ∧ x3.regs rH = h.val ∧ x3.regs rU = 0 ∧ x3.regs rV = 0 ∧
      x3.regs rZero = 0 ∧ x3.regs rOne = 1 ∧
      HdrInv sampleParams 0 x3.mem ∧ PoolInv sampleParams 0 x3.mem ∧
      SubgraphInv sampleParams 0 x3.mem ∧ MatchInv sampleParams 0 x3.mem ∧
      memHandleEdge sampleParams 0 x3.mem = Function.update (fun _ => none) h (some (0, 0)) ∧
      memGraph sampleParams 0 x3.mem = Function.update (fun _ => false) (0, 0) true ∧
      memMatching sampleParams 0 x3.mem = ∅ ∧
      x3.mem (aInH sampleParams 0 + h.val) = 0 ∧
      x3.mem (0 + sNumG) = 1 ∧
      x3.mem (0 + sNumH) = 0 ∧
      memPotMaint sampleParams 0 x3.mem =
        sampleParams.kFlip * (sampleParams.beta + sampleParams.betaScan) := by
  have hw : Fits 16 (sampleParams.wordBound 0) := by decide
  have hbdd0 : sampleInitData.Bounded 16 := by
    have henc : ∀ j : Fin 8, Fits 16 (encodeParams sampleParams j) := by decide
    refine ⟨fun r => ?_, fun _ => by dsimp only [sampleInitData]; decide⟩
    dsimp only [sampleInitData]
    split_ifs with hr
    · exact henc ⟨r.val, hr⟩
    · decide
  have hpar0 : ∀ j : Fin 8, sampleInitData.regs (initParamMap j) = encodeParams sampleParams j := by
    intro ⟨j, hj⟩
    dsimp only [sampleInitData, initParamMap, Fin.castLE]
    simp only [hj, ↓reduceDIte]
  obtain ⟨x1, e1, hm1, hb1, hfr1, hpar1⟩ :=
    exec_allocSpanCode (P := sampleParams) (w := 16) (base := 0) hw rfl hpar0
  obtain ⟨x2, e2, _, hrep2, hpot2, _⟩ :=
    exec_initSetupCode (P := sampleParams) (w := 16) (base := 0) hw (e1.bounded hbdd0)
      hb1 hfr1 hpar1 (fun _ _ => hm1 ▸ rfl)
  let x2' := (((x2.set rZero 0).set rOne 1).set rU 0).set rV 0
  have e2' : ExecWithin 16 (ram[ rZero ← #0; rOne ← #1; rU ← #0; rV ← #0 ] : Code .standard 48)
      x2 x2' 4 :=
    (exec_setReg rZero (by decide)).seq
      ((exec_setReg rOne (by decide)).seq
        ((exec_setReg rU (by decide)).seq (exec_setReg rV (by decide))))
  have hal0_2 : ∀ k : Fin 4, x2.mem (aAlive sampleParams 0 + k.val) = 0 := fun k =>
    (hrep2.quiescent.pool.alive_bool k).resolve_right fun ha1 => by
      obtain ⟨hu, hv⟩ := hrep2.quiescent.pool.ends_lt k ha1
      have hs := (memHandleEdge_eq_some_iff k ⟨_, hu⟩ ⟨_, hv⟩).mpr ⟨ha1, rfl, rfl⟩
      have hnone : memHandleEdge sampleParams 0 x2.mem k = none :=
        congrFun hrep2.handle_eq.symm k
      rw [hs] at hnone
      cases hnone
  obtain ⟨x3, h, e3, hb3, hh3, hu3, hv3, h03, h13, _, hhdr3, hp3, hs3, hm3,
      hhe3, hgr3, hmt3, hinH3, hng3, hpot3, _, _⟩ :=
    exec_allocAndLinkGCode (P := sampleParams) (w := 16) (base := 0) (x := x2') (u := 0) (v := 0)
      hw (by wram_simp [x2', hrep2.base_eq]) (by wram_simp [x2']) (by wram_simp [x2'])
      (by wram_simp [x2']; rfl) (by wram_simp [x2']; rfl)
      hrep2.quiescent.hdr hrep2.quiescent.pool hrep2.quiescent.sub hrep2.quiescent.matchInv
      (congrFun hrep2.graph_eq.symm (0, 0)) ⟨0, hal0_2 0⟩
  have hpot2_m : memPotMaint sampleParams 0 x2.mem = 0 := by unfold memPot at hpot2; omega
  have hng2 : x2.mem (0 + sNumG) = 0 := by
    rw [hrep2.quiescent.pool.numG_eq]
    simp [hal0_2]
  have hnh3 : x3.mem (0 + sNumH) = 0 := by
    rw [hs3.numH_eq]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ hk1 => ?_)
    have hal := hs3.inH_alive k hk1
    obtain ⟨hu, hv⟩ := hp3.ends_lt k hal
    have hsome := (memHandleEdge_eq_some_iff k ⟨_, hu⟩ ⟨_, hv⟩).mpr ⟨hal, rfl, rfl⟩
    rcases eq_or_ne k h with rfl | hne
    · omega
    · rw [hhe3, Function.update_of_ne hne] at hsome
      have hnone : memHandleEdge sampleParams 0 x2'.mem k = none :=
        congrFun hrep2.handle_eq.symm k
      rw [hnone] at hsome
      cases hsome
  have hhe3' : memHandleEdge sampleParams 0 x3.mem =
      Function.update (fun _ => none) h (some (0, 0)) := by
    rw [hhe3]
    exact congrArg (fun f => Function.update f h (some (0, 0))) hrep2.handle_eq.symm
  have hgr3' : memGraph sampleParams 0 x3.mem =
      Function.update (fun _ => false) (0, 0) true := by
    rw [hgr3]
    exact congrArg (fun f => Function.update f (0, 0) true) hrep2.graph_eq.symm
  change x3.mem (0 + sNumG) = x2.mem (0 + sNumG) + 1 at hng3
  change memPotMaint sampleParams 0 x3.mem =
    memPotMaint sampleParams 0 x2.mem +
      sampleParams.kFlip * (sampleParams.beta + sampleParams.betaScan) at hpot3
  exact ⟨x1, x2, x3, h, e1, e2, hrep2, (e2'.seq e3).mono (by decide), hb3, hh3, hu3, hv3, h03, h13,
    hhdr3, hp3, hs3, hm3, hhe3', hgr3', hmt3.trans hrep2.matching_eq.symm, hinH3,
    by rw [hng3, hng2], hnh3, by rw [hpot3, hpot2_m]; omega⟩

/-- Stage 2 of the concrete 2x2 Word-RAM EDCS trace: given a post-link 1-edge state, executes
`addToHCode` followed by `maintainCode`, proving that all four work stacks drain while the sole
edge `h` remains in `H` (forced by the EDCS lower degree-sum invariant). -/
private theorem edcs_trace_stage2 {x3 : Data 48} {h : Fin 4}
    (hb3 : x3.regs rBase = 0) (hh3 : x3.regs rH = h.val)
    (hu3 : x3.regs rU = 0) (hv3 : x3.regs rV = 0)
    (h03 : x3.regs rZero = 0) (h13 : x3.regs rOne = 1)
    (hhdr3 : HdrInv sampleParams 0 x3.mem) (hp3 : PoolInv sampleParams 0 x3.mem)
    (hs3 : SubgraphInv sampleParams 0 x3.mem)
    (hhe3 : memHandleEdge sampleParams 0 x3.mem = Function.update (fun _ => none) h (some (0, 0)))
    (hinH3 : x3.mem (aInH sampleParams 0 + h.val) = 0)
    (hng3 : x3.mem (0 + sNumG) = 1) (hnh3 : x3.mem (0 + sNumH) = 0)
    (hpot3 : memPotMaint sampleParams 0 x3.mem =
      sampleParams.kFlip * (sampleParams.beta + sampleParams.betaScan)) :
    ∃ (x4 x5 : Data 48) (Tm : ℕ),
      ExecWithin 16 (.seq (ram[ rBetaScan ← #3 ]) addToHCode) x3 x4 201 ∧
      ExecWithin 16 maintainCode x4 x5 Tm ∧
      x5.regs rBase = 0 ∧ x5.regs rZero = 0 ∧ x5.regs rOne = 1 ∧
      MaintFrame sampleParams 0 x3.mem x5.mem ∧
      SubgraphInv sampleParams 0 x5.mem ∧
      x5.mem (aInH sampleParams 0 + h.val) = 1 ∧
      x5.mem (0 + sOvLLen) = 0 ∧ x5.mem (0 + sOvRLen) = 0 ∧
      x5.mem (0 + sScLLen) = 0 ∧ x5.mem (0 + sScRLen) = 0 := by
  have hw : Fits 16 (sampleParams.wordBound 0) := by decide
  obtain ⟨hdegL3, hdegR3⟩ := zero_deg_of_pot_eq hng3 hnh3 hpot3
  have hh_some : memHandleEdge sampleParams 0 x3.mem h = some (0, 0) := by
    rw [hhe3, Function.update_self]
  have hal3 := (memHandleEdge_eq_some_iff (P := sampleParams) h 0 0).mp hh_some
  have e3' := exec_setReg (x := x3) rBetaScan (v := 3) (w := 16) (by decide)
  obtain ⟨x4, e4, hb4, hregs4, hmf4, hs4, _, _, _, _, _, _, hscL4, hscR4, hovL4, _⟩ :=
    exec_addToHCode (P := sampleParams) (w := 16) (base := 0) (x := x3.set rBetaScan 3)
      (h := h.val) (u := 0) (v := 0) hw (by wram_simp [hb3]) (by wram_simp [h03])
      (by wram_simp [h13]) (by wram_simp [hh3]) (by wram_simp [hu3])
      (by wram_simp [hv3]) (by wram_simp) hhdr3 hp3 hs3 h.isLt hal3.1 hinH3
      hal3.2.1 hal3.2.2
      (by change x3.mem (aDegHL sampleParams 0 + (0 : Fin 2).val) < sampleParams.betaScan
          rw [(hdegL3 0).1]; decide)
      (by change x3.mem (aDegHR sampleParams 0 + (0 : Fin 2).val) < sampleParams.betaScan
          rw [(hdegR3 0).1]; decide)
  dsimp only [Data.set] at hmf4 hscL4 hscR4
  have huniq : ∀ (mem : ℕ → ℕ), MaintFrame sampleParams 0 x3.mem mem →
      ∀ k : Fin 4, mem (aAlive sampleParams 0 + k.val) = 1 →
        k = h ∧ mem (aUEnd sampleParams 0 + k.val) = 0 ∧ mem (aVEnd sampleParams 0 + k.val) = 0 :=
    fun mem hmf k hak => by
      obtain ⟨ka, ku, kv⟩ := hmf.keep_edge k.isLt
      obtain ⟨hu, hv⟩ := hp3.ends_lt k (ka.symm.trans hak)
      have hsome := (memHandleEdge_eq_some_iff k ⟨_, hu⟩ ⟨_, hv⟩).mpr ⟨ka.symm.trans hak, rfl, rfl⟩
      rcases eq_or_ne k h with rfl | hne
      · exact ⟨rfl, ku.trans hal3.2.1, kv.trans hal3.2.2⟩
      · rw [hhe3, Function.update_of_ne hne] at hsome
        cases hsome
  have hmaint4 : EDCSMaintInv sampleParams 0 x4.mem := by
    refine ⟨fun k hak _ _ => ?_, fun u hgt => ?_, fun v hgt => ?_, fun k hak hin0 => ?_⟩
    · obtain ⟨rfl, hu, _⟩ := huniq x4.mem hmf4 k hak
      exact Or.inl (hu.symm ▸ hovL4)
    · have := (hscL4 u.val u.isLt).2; have := hdegL3 u; omega
    · have := (hscR4 v.val v.isLt).2; have := hdegR3 v; omega
    · obtain ⟨rfl, _, _⟩ := huniq x4.mem hmf4 k hak; omega
  obtain ⟨x5, Tm, e5, hb5, h05, h15, hmf5, hs5, hmaint5, hovL5, hovR5, hscL5, hscR5, _⟩ :=
    exec_maintainCode hw hb4
      (by rw [hregs4 rZero (by decide) (by decide) (by decide) (by decide)]; wram_simp [h03])
      (by rw [hregs4 rOne (by decide) (by decide) (by decide) (by decide)]; wram_simp [h13])
      (hmf4.hdr hhdr3) (hmf4.pool hp3) hs4 hmaint4
  have hmf35 := hmf4.trans hmf5
  obtain ⟨hal5, hu5, hv5⟩ := hmf35.keep_edge h.isLt
  have hinH5 : x5.mem (aInH sampleParams 0 + h.val) = 1 :=
    (hs5.inH_bool h).resolve_left fun h0 => by
      have hno : ∀ k : Fin 4, x5.mem (aInH sampleParams 0 + k.val) = 0 := fun k =>
        (hs5.inH_bool k).resolve_right fun hk1 => by
          obtain ⟨rfl, _, _⟩ := huniq x5.mem hmf35 k (hs5.inH_alive k hk1); omega
      have hdL5 : x5.mem (aDegHL sampleParams 0 + 0) = 0 := by
        by_contra hne
        have hpos : 0 < x5.mem (aDegHL sampleParams 0 + (0 : Fin 2).val) :=
          Nat.pos_of_ne_zero hne
        obtain ⟨k, _, hk1, _, _⟩ := hs5.adjHL_valid 0 0 hpos
        exact absurd hk1 (by rw [hno k]; decide)
      have hdR5 : x5.mem (aDegHR sampleParams 0 + 0) = 0 := by
        by_contra hne
        have hpos : 0 < x5.mem (aDegHR sampleParams 0 + (0 : Fin 2).val) :=
          Nat.pos_of_ne_zero hne
        obtain ⟨k, _, hk1, _, _⟩ := hs5.adjHR_valid 0 0 hpos
        exact absurd hk1 (by rw [hno k]; decide)
      have hsc0L : x5.mem (aScanDegL sampleParams 0 + 0) ≤ 1 := by
        by_contra hgt
        have hq : 1 < x5.mem (aScanDegL sampleParams 0 + (0 : Fin 2).val) -
            x5.mem (aDegHL sampleParams 0 + (0 : Fin 2).val) := by
          simp only [Fin.val_zero]; omega
        obtain ⟨i, hi, _⟩ := (hs5.inScL_iff 0).2.mp (hmaint5.l1_queuedL 0 hq); omega
      have hsc0R : x5.mem (aScanDegR sampleParams 0 + 0) ≤ 1 := by
        by_contra hgt
        have hq : 1 < x5.mem (aScanDegR sampleParams 0 + (0 : Fin 2).val) -
            x5.mem (aDegHR sampleParams 0 + (0 : Fin 2).val) := by
          simp only [Fin.val_zero]; omega
        obtain ⟨i, hi, _⟩ := (hs5.inScR_iff 0).2.mp (hmaint5.l1_queuedR 0 hq); omega
      have hl2 := hmaint5.l2_scan h (hal5.trans hal3.1) h0
      rw [hu5.trans hal3.2.1, hv5.trans hal3.2.2] at hl2
      simp only [Fin.val_zero] at hl2
      have hbetaScan : sampleParams.betaScan = 3 := rfl
      omega
  exact ⟨x4, x5, Tm, e3'.seq e4, e5, hb5, h05, h15, hmf35, hs5, hinH5, hovL5, hovR5, hscL5, hscR5⟩

/-- Stage 3 of the concrete 2x2 Word-RAM EDCS trace: executes `removeFromHCode` followed by
`unlinkAndFreeGCode`, returning to the empty graph with `numG = 0`. -/
private theorem edcs_trace_stage3 {x3 x5 : Data 48} {h : Fin 4}
    (hhdr3 : HdrInv sampleParams 0 x3.mem) (hp3 : PoolInv sampleParams 0 x3.mem)
    (hm3 : MatchInv sampleParams 0 x3.mem)
    (hhe3 : memHandleEdge sampleParams 0 x3.mem = Function.update (fun _ => none) h (some (0, 0)))
    (hgr3 : memGraph sampleParams 0 x3.mem = Function.update (fun _ => false) (0, 0) true)
    (hmt3 : memMatching sampleParams 0 x3.mem = ∅) (hng3 : x3.mem (0 + sNumG) = 1)
    (hb5 : x5.regs rBase = 0) (h05 : x5.regs rZero = 0) (h15 : x5.regs rOne = 1)
    (hmf35 : MaintFrame sampleParams 0 x3.mem x5.mem)
    (hs5 : SubgraphInv sampleParams 0 x5.mem)
    (hinH5 : x5.mem (aInH sampleParams 0 + h.val) = 1) :
    let hv := h.val
    ∃ x6 x7 : Data 48,
      ExecWithin 16
        (.seq (ram[ rH ← #hv; rU ← #0; rV ← #0; rBetaScan ← #3; rGamma ← #1 ])
          removeFromHCode) x5 x6 260 ∧
      ExecWithin 16 unlinkAndFreeGCode x6 x7 105 ∧
      memHandleEdge sampleParams 0 x7.mem = (fun _ => none) ∧
      memGraph sampleParams 0 x7.mem = (fun _ => false) ∧
      x7.mem (0 + sNumG) = 0 := by
  intro hv
  have hw : Fits 16 (sampleParams.wordBound 0) := by decide
  have hh_some : memHandleEdge sampleParams 0 x3.mem h = some (0, 0) := by
    rw [hhe3, Function.update_self]
  have hal3 := (memHandleEdge_eq_some_iff (P := sampleParams) h 0 0).mp hh_some
  obtain ⟨_, hu5, hv5⟩ := hmf35.keep_edge h.isLt
  let x5' := ((((x5.set rH hv).set rU 0).set rV 0).set rBetaScan 3).set rGamma 1
  have e5' : ExecWithin 16
      (ram[ rH ← #hv; rU ← #0; rV ← #0; rBetaScan ← #3; rGamma ← #1 ] : Code .standard 48)
      x5 x5' 5 :=
    (exec_setReg rH (hw.of_le (by have := h.isLt; unfold Params.wordBound Params.space; omega))).seq
      ((exec_setReg rU (by decide)).seq ((exec_setReg rV (by decide)).seq
        ((exec_setReg rBetaScan (by decide)).seq (exec_setReg rGamma (by decide)))))
  obtain ⟨x6, e6, hb6, hregs6, hmf6, hs6, hinH6, _⟩ :=
    exec_removeFromHCode (P := sampleParams) (w := 16) (base := 0) (x := x5') (h := hv)
      (u := 0) (v := 0) hw (by wram_simp [x5', hb5]) (by wram_simp [x5', h05])
      (by wram_simp [x5', h15]) (by wram_simp [x5']) (by wram_simp [x5'])
      (by wram_simp [x5']) (by wram_simp [x5']) (by wram_simp [x5'])
      (hmf35.hdr hhdr3) (hmf35.pool hp3) hs5 h.isLt hinH5
      (hu5.trans hal3.2.1) (hv5.trans hal3.2.2)
  have hmf36 := hmf35.trans hmf6
  have hm6 := maintFrame_matchInv hmf36 hm3
  obtain ⟨hal6, hu6, hv6⟩ := hmf36.keep_edge h.isLt
  have hinM6 : x6.mem (aInM sampleParams 0 + h.val) = 0 :=
    (hm6.inM_bool h).resolve_right fun h1 => by
      have hml := hmf36 (aMatchL sampleParams 0 + 0) (by
        unfold MaintMod
        dsimp only [aMatchL, aInH, aPosHL, aPosHR, aDegHL, aOvStackL, aRightBase, aDegHR,
          aMatchR, aOvStackR, aLeftBase]
        omega)
      have hmem3 : ((0 : Fin 2), (0 : Fin 2)) ∈ memMatching sampleParams 0 x3.mem := by
        simp only [memMatching, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hml.symm.trans
          ((hm6.matchL_iff 0 0).mpr ⟨h, h1, hu6.trans hal3.2.1, hv6.trans hal3.2.2⟩)
      rw [hmt3] at hmem3
      exact Finset.notMem_empty _ hmem3
  obtain ⟨x7, e7, _, _, _, _, _, _, _, hhe7, hgr7, _, hng7, _⟩ :=
    exec_unlinkAndFreeGCode (P := sampleParams) (w := 16) (base := 0) (h := h) (u := 0) (v := 0)
      hw hb6
      (by rw [hregs6 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          wram_simp [x5', h05])
      (by rw [hregs6 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          wram_simp [x5', h15])
      (by rw [hregs6 rH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          wram_simp [x5', hv])
      (by rw [hregs6 rU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          wram_simp [x5']; rfl)
      (by rw [hregs6 rV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          wram_simp [x5']; rfl)
      (hmf36.hdr hhdr3) (hmf36.pool hp3) hs6 hm6 (hal6.trans hal3.1)
      (hu6.trans hal3.2.1) (hv6.trans hal3.2.2) hinH6 hinM6
  have hhe6 : memHandleEdge sampleParams 0 x6.mem = memHandleEdge sampleParams 0 x3.mem := by
    funext k; obtain ⟨ka, ku, kv⟩ := hmf36.keep_edge k.isLt; simp only [memHandleEdge, ka, ku, kv]
  have hgr6 : memGraph sampleParams 0 x6.mem = memGraph sampleParams 0 x3.mem := by
    funext e; simp only [memGraph, hhe6]
  have hng6 : x6.mem (0 + sNumG) = 1 :=
    (hmf36 (0 + sNumG) (by
      unfold MaintMod
      dsimp only [sNumG, aInH, aPosHL, aPosHR, aDegHL, aMatchL, aOvStackL, aRightBase, aDegHR,
        aMatchR, aOvStackR, aLeftBase]
      omega)).trans hng3
  refine ⟨x6, x7, (e5'.seq e6).mono (by decide), e7, ?_, ?_, by omega⟩
  · funext k; rw [hhe7, hhe6, hhe3]; by_cases hkh : k = h <;> simp [hkh]
  · funext e; rw [hgr7, hgr6, hgr3]; by_cases he : e = (0, 0) <;> simp [he]

/-- End-to-end concrete Word-RAM execution witness on `sampleParams` (2x2 graph, `w = 16`,
`base = 0`), composing `allocSpanCode -> initSetupCode -> allocAndLinkGCode -> addToHCode ->
maintainCode -> removeFromHCode -> unlinkAndFreeGCode`. -/
theorem test_edcs_concrete_wordram_trace :
    ∃ (x1 x2 x3 x4 x5 x6 x7 : Data 48) (h : Fin 4) (Tm : ℕ),
      let hv := h.val
      ExecWithin 16 allocSpanCode sampleInitData x1 17 ∧
      ExecWithin 16 initSetupCode x1 x2 260 ∧
      Rep sampleParams 16 0 (initState sampleParams) x2 ∧
      ExecWithin 16
        (.seq (ram[ rZero ← #0; rOne ← #1; rU ← #0; rV ← #0 ]) allocAndLinkGCode)
        x2 x3 129 ∧
      ExecWithin 16 (.seq (ram[ rBetaScan ← #3 ]) addToHCode) x3 x4 201 ∧
      ExecWithin 16 maintainCode x4 x5 Tm ∧
      x5.mem (aInH sampleParams 0 + h.val) = 1 ∧
      x5.mem (0 + sOvLLen) = 0 ∧ x5.mem (0 + sOvRLen) = 0 ∧
      x5.mem (0 + sScLLen) = 0 ∧ x5.mem (0 + sScRLen) = 0 ∧
      ExecWithin 16
        (.seq (ram[ rH ← #hv; rU ← #0; rV ← #0; rBetaScan ← #3; rGamma ← #1 ])
          removeFromHCode) x5 x6 260 ∧
      ExecWithin 16 unlinkAndFreeGCode x6 x7 105 ∧
      memHandleEdge sampleParams 0 x7.mem = (fun _ => none) ∧
      memGraph sampleParams 0 x7.mem = (fun _ => false) ∧
      x7.mem (0 + sNumG) = 0 := by
  obtain ⟨x1, x2, x3, h, e1, e2, hrep2, e3, hb3, hh3, hu3, hv3, h03, h13,
      hhdr3, hp3, hs3, hm3, hhe3, hgr3, hmt3, hinH3, hng3, hnh3, hpot3⟩ := edcs_trace_stage1
  obtain ⟨x4, x5, Tm, e4, e5, hb5, h05, h15, hmf35, hs5, hinH5, hovL5, hovR5, hscL5, hscR5⟩ :=
    edcs_trace_stage2 hb3 hh3 hu3 hv3 h03 h13 hhdr3 hp3 hs3 hhe3 hinH3 hng3 hnh3 hpot3
  obtain ⟨x6, x7, e6, e7, hhe7, hgr7, hng7⟩ :=
    edcs_trace_stage3 hhdr3 hp3 hm3 hhe3 hgr3 hmt3 hng3 hb5 h05 h15 hmf35 hs5 hinH5
  exact ⟨x1, x2, x3, x4, x5, x6, x7, h, Tm, e1, e2, hrep2, e3, e4, e5,
    hinH5, hovL5, hovR5, hscL5, hscR5, e6, e7, hhe7, hgr7, hng7⟩

/-! ### 3. Abstract Two-Sided EDCS Invariant Witness on `maintainCode` -/

/-- Running `maintainCode` from any valid EDCS maintenance state establishes the two-sided EDCS
edge degree-sum bounds (`≤ P.beta` inside `H`, `≥ P.betaLo` outside `H`) for every alive edge
(using the drained-stack postconditions of `exec_maintainCode`). -/
example {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hm : EDCSMaintInv P base x.mem) :
    ∃ y T, ExecWithin w maintainCode x y T ∧
      (∀ h : Fin P.maxEdges, y.mem (aAlive P base + h.val) = 1 →
        (y.mem (aInH P base + h.val) = 1 →
          y.mem (aDegHL P base + y.mem (aUEnd P base + h.val)) +
            y.mem (aDegHR P base + y.mem (aVEnd P base + h.val)) ≤ P.beta) ∧
        (y.mem (aInH P base + h.val) = 0 →
          P.betaLo ≤ y.mem (aDegHL P base + y.mem (aUEnd P base + h.val)) +
            y.mem (aDegHR P base + y.mem (aVEnd P base + h.val)))) := by
  obtain ⟨y, T, he, _, _, _, hmf, hsy, hmy, hovL, hovR, hscL, hscR, _⟩ :=
    exec_maintainCode hw hb h0 h1 hhdr hp hs hm
  have hpy := hmf.pool hp
  refine ⟨y, T, he, fun h hal => ?_⟩
  obtain ⟨hu, hv⟩ := hpy.ends_lt h hal
  refine ⟨fun hin => ?_, fun hin => ?_⟩
  · by_contra hgt
    rcases hmy.p1_queued h hal hin (by omega) with hL | hR
    · obtain ⟨i, hi, _⟩ := (hsy.inOvL_iff ⟨_, hu⟩).2.mp hL
      omega
    · obtain ⟨i, hi, _⟩ := (hsy.inOvR_iff ⟨_, hv⟩).2.mp hR
      omega
  · have hscan := hmy.l2_scan h hal hin
    have hL : y.mem (aScanDegL P base + y.mem (aUEnd P base + h.val)) -
        y.mem (aDegHL P base + y.mem (aUEnd P base + h.val)) ≤ P.gamma := by
      by_contra hgt
      obtain ⟨i, hi, _⟩ :=
        (hsy.inScL_iff ⟨_, hu⟩).2.mp (hmy.l1_queuedL ⟨_, hu⟩ (Nat.lt_of_not_ge hgt))
      omega
    have hR : y.mem (aScanDegR P base + y.mem (aVEnd P base + h.val)) -
        y.mem (aDegHR P base + y.mem (aVEnd P base + h.val)) ≤ P.gamma := by
      by_contra hgt
      obtain ⟨i, hi, _⟩ :=
        (hsy.inScR_iff ⟨_, hv⟩).2.mp (hmy.l1_queuedR ⟨_, hv⟩ (Nat.lt_of_not_ge hgt))
      omega
    unfold Params.betaLo
    omega

end CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core
