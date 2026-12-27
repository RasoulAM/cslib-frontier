/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: local-only (tests for OptimalMSF Word-RAM edge subroutines)

import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps
import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.GraphOpsTestSupport

/-!
# Tests for Word-RAM Optimal MSF Base Subroutines

Exercises all six Word-RAM subroutines from
`CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps` across empty (`m = 0`)
and multigraph (self-loop, parallel edges, non-injective `lift`) boundary witnesses, plus
`module`-encapsulated composite `realize` pipelines (`prepPipelineProg` and `liftPipelineProg`)
with concrete non-vacuity and execution witnesses.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSFBaseOps

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.WordRAM.MinimumSpanningForest
open CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.GraphOpsTestSupport

/-! ## Private test setup and decode helpers -/

private def encodeLifts {nLoc nGlob : ℕ} (lift : Fin nLoc → Fin nGlob) : List ℕ :=
  (List.finRange nLoc).map fun k => (lift k).val

private theorem holdsList_get {base : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base xs mem) :
    ∀ i (hi : i < xs.length), mem (base + i) = xs[i] := by
  induction xs generalizing base with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := Block.holdsList_cons_iff.mp h
    intro i hi
    cases i with
    | zero => exact hx
    | succ k =>
      rw [show base + (k + 1) = base + 1 + k by omega]
      exact ih hrest k (Nat.lt_of_succ_lt_succ hi)

private theorem holdsIndexedEdges_of_initTail {n : ℕ} (es : List (IndexedEdge n))
    (tail : List ℕ) {s : Memory.State}
    (h : Block.HoldsList 0 (encodeIndexedEdges es ++ tail) s.mem) :
    HoldsIndexedEdges 0 es s.mem :=
  holdsIndexedEdges_of_holdsList 0 es (Block.holdsList_append_iff.mp h).1

private theorem fits32_of_lt {v : ℕ} (hv : v < 256) : Fits 32 v :=
  Nat.lt_trans hv (by decide)

private theorem wf_empty_32 : Memory.WellFormed 32 ⟨fun _ => 0, 0⟩ :=
  ⟨fits32_of_lt (by decide), fun _ => fits32_of_lt (by dsimp only; decide)⟩

/-! ## Section 1: Boundary Witnesses (`m = 0` and Multigraph) -/

-- Empty (`m = 0`) boundary witness for all six subroutines.
example :
    let s₀ : Memory.State := ⟨fun _ => 0, 0⟩
    (Memory.spec 0).clientResult s₀ (retagIndexedProg ⟨0, 0⟩) = 0 ∧
    (Memory.spec 0).clientResult s₀ (appendSelIdsProg ⟨0, 0, 0, 0⟩) = 0 ∧
    (Memory.spec 0).clientResult s₀ (copyStride4Prog ⟨0, 0, 0, 0⟩) = 0 ∧
    (Memory.spec 0).clientResult s₀ (concatThreeProg ⟨0, 0, 0, 0, 0, 0⟩) = ⟨0, 0⟩ ∧
    (Memory.spec 0).clientResult s₀ (liftEdgesProg ⟨0, 0, 0, 0, 0⟩) = 0 ∧
    (Memory.spec 0).clientResult s₀ (liftHRemProg ⟨0, 0, 0⟩) = 0 := by
  let s₀ : Memory.State := ⟨fun _ => 0, 0⟩
  have h0 : ∀ {n}, HoldsIndexedEdges 0 ([] : List (IndexedEdge n)) s₀.mem :=
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  have hr := framedTriple_iff_realization.mp
    (retagIndexedProg_spec (w := 32) (srcBase := 0) (es := ([] : List (IndexedEdge 1))) (s := s₀)
      (fits32_of_lt (by decide)) wf_empty_32 h0 (by decide) (fits32_of_lt (by decide)))
  have ha := framedTriple_iff_realization.mp
    (appendSelIdsProg_spec (w := 32) (srcBase := 0) (dstBase := 0) (dstOff := 0)
      (srcEs := ([] : List (IndexedEdge 1))) (s := s₀) (fits32_of_lt (by decide)) wf_empty_32 h0
      (by decide) (by decide) (Or.inl (by decide)))
  have hc := framedTriple_iff_realization.mp
    (copyStride4Prog_spec (w := 32) (srcBase := 0) (dstBase := 0) (dstOff := 0)
      (srcEs := ([] : List (IndexedEdge 1))) (s := s₀) wf_empty_32 h0 (by decide) (by decide)
      (Or.inl (by decide)))
  have hcat := framedTriple_iff_realization.mp
    (concatThreeProg_spec (w := 32) (n := 1) (base1 := 0) (base2 := 0) (base3 := 0)
      (L1 := []) (L2 := []) (L3 := []) wf_empty_32 h0 (by decide) h0 (by decide) h0 (by decide)
      (fits32_of_lt (by decide)))
  have hl := framedTriple_iff_realization.mp
    (liftEdgesProg_spec (w := 32) (srcBase := 0) (liftBase := 0) (dstBase := 0) (dstOff := 0)
      (C := ([] : List (IndexedEdge 0))) (lift := (Fin.elim0 : Fin 0 → Fin 1)) (s := s₀)
      (fits32_of_lt (by decide)) wf_empty_32 h0 (by decide) (fun k => k.elim0)
      (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide)))
  have hrem := framedTriple_iff_realization.mp
    (liftHRemProg_spec (w := 32) (hRemBase := 0) (msfBase := 0)
      (H_rem := ([] : List (IndexedEdge 1))) (H_msf := ([] : List (IndexedEdge 1))) (s := s₀)
      (fits32_of_lt (by decide)) wf_empty_32 h0 (by decide) h0 (by decide)
      (fun _ he => absurd he List.not_mem_nil) (fits32_of_lt (by decide)))
  exact ⟨hr.2.2.2.1, ha.2.2.2.1, hc.2.2.2.1, hcat.2.2.2.1, hl.2.2.2.1, hrem.2.2.2.1⟩

-- Multigraph boundary witness for `liftEdgesProg_spec`: self-loop, parallel edges, and
-- non-injective `lift` (`lift 0 = lift 1 = 2`).
example :
    let C : List (IndexedEdge 3) :=
      [⟨0, 0, 5, 10⟩, ⟨0, 1, 7, 11⟩, ⟨0, 1, 9, 12⟩]
    let lift : Fin 3 → Fin 4 := ![2, 2, 3]
    let words := encodeIndexedEdges C ++ encodeLifts lift ++ List.replicate 12 0
    let s₁ := (Memory.spec 0).clientState ⟨fun _ => 0, 0⟩ (initFromWordsProg words)
    let res := (Memory.spec 0).clientResult s₁ (liftEdgesProg ⟨0, 12, 15, 0, C.length⟩)
    let s₂ := (Memory.spec 0).clientState s₁ (liftEdgesProg ⟨0, 12, 15, 0, C.length⟩)
    res = 3 ∧ s₂.frontier = 27 ∧
    HoldsIndexedEdges 15
      ([⟨2, 2, 5, 10⟩, ⟨2, 2, 7, 11⟩, ⟨2, 2, 9, 12⟩] : List (IndexedEdge 4)) s₂.mem := by
  let C : List (IndexedEdge 3) := [⟨0, 0, 5, 10⟩, ⟨0, 1, 7, 11⟩, ⟨0, 1, 9, 12⟩]
  let lift : Fin 3 → Fin 4 := ![2, 2, 3]
  let words := encodeIndexedEdges C ++ encodeLifts lift ++ List.replicate 12 0
  have hlenW : words.length = 27 := rfl
  have hinit := framedTriple_iff_realization.mp
    (initFromWordsProg_spec (w := 32) (words := words) wf_empty_32
      (fits32_of_lt (by change 0 + words.length < 256; omega))
      (fun v hv => fits32_of_lt (by
        simp [words, C, encodeIndexedEdges, encodeLifts, lift] at hv; omega)))
  obtain ⟨_, _, _, hb1, hfr1, hbl1, hwf1⟩ := hinit
  rw [hb1] at hbl1; dsimp only at hbl1
  set s₁ := (Memory.spec 0).clientState ⟨fun _ => 0, 0⟩ (initFromWordsProg words)
  have hfr1' : s₁.frontier = 27 := by rw [hfr1]; exact hlenW
  have hin : HoldsIndexedEdges 0 C s₁.mem := holdsIndexedEdges_of_initTail C
    (encodeLifts lift ++ List.replicate 12 0) (by simpa [words] using hbl1)
  have hg := holdsList_get hbl1
  have hlift : ∀ k : Fin 3, s₁.mem (12 + k.val) = (lift k).val := fun k => by
    fin_cases k
    · simpa [words, C, encodeIndexedEdges, encodeLifts, lift] using hg 12 (by decide)
    · simpa [words, C, encodeIndexedEdges, encodeLifts, lift] using hg 13 (by decide)
    · simpa [words, C, encodeIndexedEdges, encodeLifts, lift] using hg 14 (by decide)
  have hft := framedTriple_iff_realization.mp
    (liftEdgesProg_spec (w := 32) (srcBase := 0) (liftBase := 12) (dstBase := 15) (dstOff := 0)
      (C := C) (lift := lift) (s := s₁) (fits32_of_lt (by decide)) hwf1 hin
      (by rw [hfr1']; decide) hlift (by rw [hfr1']; decide) (by rw [hfr1']; decide)
      (Or.inl (by decide)) (Or.inl (by decide)))
  obtain ⟨_, _, _, hres, hfr2, _, hlifted⟩ := hft
  refine ⟨hres, by rw [hfr2, hfr1'], fun i hi => ?_⟩
  rcases i with _ | _ | _ | k
  · exact hlifted 0 (by decide)
  · exact hlifted 1 (by decide)
  · exact hlifted 2 (by decide)
  · simp at hi; omega

/-! ## Section 2: Composite `realize` Pipelines Exercising All Six `BaseOps` + `NatLog` -/

private def prepPipelineProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ × ℕ) := do
  let k1 ← natLog2Prog d.2.2
  let k3 ← iterLogProg 3 d.2.2
  let ob ← retagIndexedProg ⟨d.1.1, d.1.2⟩
  let cat ← concatThreeProg ⟨d.1.1, d.1.2, ob, d.1.2, d.1.1, 0⟩
  let endOff ← appendSelIdsProg ⟨ob, d.2.1, 0, d.1.2⟩
  pure (k1, k3, cat.base, endOff)

private def prepPipelineRawPre (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (natLog2Prog d.2.2)
  let s2 := (Memory.spec 0).clientState s1 (iterLogProg 3 d.2.2)
  let ob := (Memory.spec 0).clientResult s2 (retagIndexedProg ⟨d.1.1, d.1.2⟩)
  let s3 := (Memory.spec 0).clientState s2 (retagIndexedProg ⟨d.1.1, d.1.2⟩)
  let s4 := (Memory.spec 0).clientState s3
    (concatThreeProg ⟨d.1.1, d.1.2, ob, d.1.2, d.1.1, 0⟩)
  Fits w 16 ∧
    retagIndexedProgSafe w ⟨d.1.1, d.1.2⟩ s2 ∧
    concatThreeProgSafe w ⟨d.1.1, d.1.2, ob, d.1.2, d.1.1, 0⟩ s3 ∧
    appendSelIdsProgSafe w ⟨ob, d.2.1, 0, d.1.2⟩ s4

private theorem realizes_prepPipelineProg : Realizes .exact
    prepPipelineProg
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
    (fun w d s =>
      Fits w 16 ∧ d.1.1 + 4 * d.1.2 ≤ s.frontier ∧ d.2.1 + d.1.2 ≤ s.frontier ∧
      Fits w (s.frontier + 12 * d.1.2))
    (fun d _ => 4 * Nat.log 2 d.2.2 + 20) := by
  have hraw : Realizes .exact prepPipelineProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
      prepPipelineRawPre (fun d _ => 4 * Nat.log 2 d.2.2 + 20) := by
    unfold prepPipelineProg
    realize [realizesBounded_natLog2Prog.toRealizes, realizes_iterLogProg,
      realizes_retagIndexedProg, realizes_concatThreeProg, realizes_appendSelIdsProg]
    all_goals
      rcases h with ⟨h16, h3, h4, h5⟩
      first
      | exact h3 | exact h4 | exact h5
      | (have h16' := h16; fits)
      | omega
  refine hraw.consequence
    (fun w d s _ hmem ⟨h16, hsrc, hdst, hfit12⟩ => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨srcBase, count⟩, ⟨dstBase, n₀⟩⟩
  dsimp only [prepPipelineRawPre]
  dsimp only at hsrc hdst hfit12 ⊢
  obtain ⟨_, _, _, hs1, _⟩ := framedTriple_iff_realization.mp (natLog2Prog_spec w n₀ s)
  obtain ⟨_, _, _, hs2, _⟩ := framedTriple_iff_realization.mp
    (iterLogProg_spec w 3 n₀ ((Memory.spec 0).clientState s (natLog2Prog n₀)))
  set s2 := (Memory.spec 0).clientState ((Memory.spec 0).clientState s (natLog2Prog n₀))
    (iterLogProg 3 n₀)
  have hs2_eq : s2 = s := hs2.trans hs1
  let es : List (IndexedEdge (2 ^ w)) := List.ofFn fun i : Fin count =>
    ⟨⟨s.mem (srcBase + 4 * i.val), hmem.mem_fits _⟩,
      ⟨s.mem (srcBase + 4 * i.val + 1), hmem.mem_fits _⟩,
      s.mem (srcBase + 4 * i.val + 2), s.mem (srcBase + 4 * i.val + 3)⟩
  have hlen : es.length = count := List.length_ofFn
  have hes : HoldsIndexedEdges srcBase es s2.mem := fun i hi => by
    have hi' : i < count := hlen ▸ hi
    simp [es, hs2_eq]
  have h3 := framedTriple_iff_realization.mp
    (retagIndexedProg_spec (s := s2) h16 (hs2_eq ▸ hmem) hes
      (by rw [hs2_eq, hlen]; exact hsrc) (by rw [hs2_eq, hlen]; exact hfit12.of_le (by omega)))
  rw [hlen] at h3
  obtain ⟨_, _, hmod3, hob, hs3_fr, hwf3, hret3⟩ := h3
  set ob := (Memory.spec 0).clientResult s2 (retagIndexedProg ⟨srcBase, count⟩)
  set s3 := (Memory.spec 0).clientState s2 (retagIndexedProg ⟨srcBase, count⟩)
  have hes3 : HoldsIndexedEdges srcBase es s3.mem := hes.congr fun a _ ha2 =>
    hmod3.mem_eq_of_not_mem (by rw [hs2_eq]; rw [hlen] at ha2; omega) (Set.notMem_empty _)
  let es' := es.mapIdx fun i e => (⟨e.u, e.v, e.weight, i⟩ : IndexedEdge (2 ^ w))
  have hlen' : es'.length = count := by simp [es', hlen]
  have h4 := framedTriple_iff_realization.mp
    (concatThreeProg_spec (base1 := srcBase) (base2 := ob) (base3 := srcBase)
      (L1 := es) (L2 := es') (L3 := ([] : List (IndexedEdge (2 ^ w))))
      hwf3 hes3 (by rw [hlen, hs3_fr, hs2_eq]; omega)
      hret3 (by rw [hlen', hob, hs3_fr])
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (by rw [List.length_nil, hs3_fr, hs2_eq]; omega)
      (by rw [hlen, hlen', List.length_nil, hs3_fr, hs2_eq]; exact hfit12.of_le (by omega)))
  rw [hlen, hlen', List.length_nil] at h4
  obtain ⟨_, _, _, _, _, hs4_fr, _, _⟩ := h4
  refine ⟨h16,
    ⟨h16, by dsimp only; rw [hs2_eq]; exact hsrc,
      by dsimp only; rw [hs2_eq]; exact hfit12.of_le (by omega)⟩,
    ⟨h16, by dsimp only; rw [hs3_fr, hs2_eq]; exact hfit12.of_le (by omega),
      by dsimp only; rw [hs3_fr, hs2_eq]; omega, by dsimp only; rw [hob, hs3_fr],
      by dsimp only; rw [hs3_fr, hs2_eq]; omega⟩,
    ⟨h16, by dsimp only; rw [hs4_fr, hob, hs3_fr]; omega,
      by dsimp only; rw [hs4_fr, hs3_fr, hs2_eq]; omega⟩⟩

private def liftPipelineProg (d : CopyStride4Args × LiftEdgesArgs) : Memory.Prog ℕ := do
  let _ ← copyStride4Prog d.1
  let _ ← liftEdgesProg d.2
  liftHRemProg ⟨d.2.dstBase, d.1.dstBase, d.1.count⟩

private def liftPipelinePre (w : ℕ) (d : CopyStride4Args × LiftEdgesArgs)
    (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (copyStride4Prog d.1)
  let s2 := (Memory.spec 0).clientState s1 (liftEdgesProg d.2)
  copyStride4ProgSafe w d.1 s ∧
  liftEdgesProgSafe w d.2 s1 ∧
  liftHRemProgSafe w ⟨d.2.dstBase, d.1.dstBase, d.1.count⟩ s2

private theorem realizes_liftPipelineProg : Realizes .exact
    liftPipelineProg
    (WordEncoding.encode (α := CopyStride4Args × LiftEdgesArgs))
    (WordEncoding.encode (α := ℕ))
    liftPipelinePre (fun _ _ => 0) := by
  unfold liftPipelineProg
  realize [realizes_copyStride4Prog, realizes_liftEdgesProg, realizes_liftHRemProg]
  all_goals
    rcases h with ⟨h1, h2, h3⟩
    first | exact h1 | exact h2 | exact h3

-- Concrete execution witness for `prepPipelineProg` and non-vacuity of `realizes_prepPipelineProg`.
example :
    let es : List (IndexedEdge 4) := [⟨0, 1, 5, 10⟩]
    let words := encodeIndexedEdges es ++ [0]
    let s₁ := (Memory.spec 0).clientState ⟨fun _ => 0, 0⟩ (initFromWordsProg words)
    (Fits 32 16 ∧ 0 + 4 * 1 ≤ s₁.frontier ∧ 4 + 1 ≤ s₁.frontier ∧ Fits 32 (s₁.frontier + 12 * 1)) ∧
    (Memory.spec 0).clientResult s₁ (prepPipelineProg ((0, 1), (4, 16))) = (4, 1, 9, 1) := by
  let es : List (IndexedEdge 4) := [⟨0, 1, 5, 10⟩]
  let words := encodeIndexedEdges es ++ [0]
  have hlenW : words.length = 5 := rfl
  have hinit := framedTriple_iff_realization.mp
    (initFromWordsProg_spec (w := 32) (words := words) wf_empty_32
      (fits32_of_lt (by dsimp only; omega))
      (fun v hv => fits32_of_lt (by simp [words, es, encodeIndexedEdges] at hv; omega)))
  obtain ⟨_, _, _, hb1, hfr1, hbl1, hwf1⟩ := hinit
  rw [hb1] at hbl1
  dsimp only at hbl1
  set s₁ := (Memory.spec 0).clientState ⟨fun _ => 0, 0⟩ (initFromWordsProg words)
  have hfr1' : s₁.frontier = 5 := hfr1.trans hlenW
  have hin : HoldsIndexedEdges 0 es s₁.mem := holdsIndexedEdges_of_initTail es [0] hbl1
  obtain ⟨_, _, _, hs1, hk1⟩ := framedTriple_iff_realization.mp (natLog2Prog_spec 32 16 s₁)
  obtain ⟨_, _, _, hs2, hk3⟩ := framedTriple_iff_realization.mp
    (iterLogProg_spec 32 3 16 ((Memory.spec 0).clientState s₁ (natLog2Prog 16)))
  set s2 := (Memory.spec 0).clientState ((Memory.spec 0).clientState s₁ (natLog2Prog 16))
    (iterLogProg 3 16)
  have hs2_eq : s2 = s₁ := hs2.trans hs1
  have hs2_fr : s2.frontier = 5 := by rw [hs2_eq, hfr1']
  have hlen1 : es.length = 1 := rfl
  have h3 := framedTriple_iff_realization.mp
    (retagIndexedProg_spec (s := s2) (fits32_of_lt (by decide)) (hs2_eq ▸ hwf1) (hs2_eq ▸ hin)
      (by omega) (fits32_of_lt (by omega)))
  rw [hlen1] at h3
  obtain ⟨_, _, hmod3, hob, hs3_fr, hwf3, hret3⟩ := h3
  set ob := (Memory.spec 0).clientResult s2 (retagIndexedProg ⟨0, 1⟩)
  set s3 := (Memory.spec 0).clientState s2 (retagIndexedProg ⟨0, 1⟩)
  have hob' : ob = 5 := by rw [hob, hs2_eq, hfr1']
  have hs3_fr' : s3.frontier = 9 := by rw [hs3_fr, hs2_eq, hfr1']
  have hin3 : HoldsIndexedEdges 0 es s3.mem := hin.congr fun a _ ha2 =>
    (hmod3.mem_eq_of_not_mem (by omega) (Set.notMem_empty _)).trans (by rw [hs2_eq])
  let es' := es.mapIdx fun i e => (⟨e.u, e.v, e.weight, i⟩ : IndexedEdge 4)
  have hlen1' : es'.length = 1 := rfl
  have h4 := framedTriple_iff_realization.mp
    (concatThreeProg_spec (base1 := 0) (base2 := ob) (base3 := 0)
      (L1 := es) (L2 := es') (L3 := ([] : List (IndexedEdge 4)))
      hwf3 hin3 (by omega) hret3 (by omega)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (by simp only [List.length_nil]; omega)
      (fits32_of_lt (by simp only [List.length_nil]; omega)))
  rw [hlen1, hlen1', List.length_nil] at h4
  obtain ⟨_, _, hmod4, hcat, _, hs4_fr, hwf4, _⟩ := h4
  set s4 := (Memory.spec 0).clientState s3 (concatThreeProg ⟨0, 1, ob, 1, 0, 0⟩)
  have hs4_fr' : s4.frontier = 17 := by rw [hs4_fr, hs3_fr']
  have hret4 : HoldsIndexedEdges ob es' s4.mem := hret3.congr fun a _ ha2 =>
    hmod4.mem_eq_of_not_mem (by omega) (Set.notMem_empty _)
  have h5 := framedTriple_iff_realization.mp
    (appendSelIdsProg_spec (srcBase := ob) (dstBase := 4) (dstOff := 0) (srcEs := es')
      (s := s4) (fits32_of_lt (by decide)) hwf4 hret4
      (by omega) (by omega) (Or.inr (by omega)))
  obtain ⟨_, _, _, hend, _, _, _⟩ := h5
  rw [hlen1'] at hend
  have hprog : (Memory.spec 0).clientResult s₁ (prepPipelineProg ((0, 1), (4, 16))) =
      ((Memory.spec 0).clientResult s₁ (natLog2Prog 16),
       (Memory.spec 0).clientResult ((Memory.spec 0).clientState s₁ (natLog2Prog 16))
         (iterLogProg 3 16),
       ((Memory.spec 0).clientResult s3 (concatThreeProg ⟨0, 1, ob, 1, 0, 0⟩)).base,
       (Memory.spec 0).clientResult s4 (appendSelIdsProg ⟨ob, 4, 0, 1⟩)) := by
    simp only [prepPipelineProg, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
    rfl
  change (Fits 32 16 ∧ 0 + 4 * 1 ≤ s₁.frontier ∧ 4 + 1 ≤ s₁.frontier ∧
      Fits 32 (s₁.frontier + 12 * 1)) ∧
      (Memory.spec 0).clientResult s₁ (prepPipelineProg ((0, 1), (4, 16))) = (4, 1, 9, 1)
  refine ⟨⟨fits32_of_lt (by decide), by omega, by omega, fits32_of_lt (by omega)⟩, ?_⟩
  rw [hprog, hk1, hk3, hcat, hs3_fr', hend]
  have hl1 : Nat.log 2 16 = 4 := by decide
  have hl3 : Nat.iterLog 3 16 = 1 := by
    rw [Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero]
    decide
  rw [hl1, hl3]

-- Concrete non-vacuity and execution witness for `liftPipelineProg` (2-edge swap gather `[1, 0]`).
example :
    let msfSrc : List (IndexedEdge 4) := [⟨0, 1, 5, 1⟩, ⟨1, 2, 7, 0⟩]
    let remSrc : List (IndexedEdge 3) := [⟨0, 1, 10, 4⟩, ⟨1, 2, 20, 8⟩]
    let lift : Fin 3 → Fin 5 := ![1, 3, 4]
    let words := encodeIndexedEdges msfSrc ++ List.replicate 8 0 ++
      encodeIndexedEdges remSrc ++ encodeLifts lift ++ List.replicate 8 0
    let s₁ := (Memory.spec 0).clientState ⟨fun _ => 0, 0⟩ (initFromWordsProg words)
    let arg : CopyStride4Args × LiftEdgesArgs := (⟨0, 8, 0, 2⟩, ⟨16, 24, 27, 0, 2⟩)
    let outBase := (Memory.spec 0).clientResult s₁ (liftPipelineProg arg)
    let s₂ := (Memory.spec 0).clientState s₁ (liftPipelineProg arg)
    liftPipelinePre 32 arg s₁ ∧
    outBase = 35 ∧ s₂.frontier = 43 ∧
    HoldsIndexedEdges outBase
      ([⟨3, 4, 20, 8⟩, ⟨1, 3, 10, 4⟩] : List (IndexedEdge 5)) s₂.mem := by
  let msfSrc : List (IndexedEdge 4) := [⟨0, 1, 5, 1⟩, ⟨1, 2, 7, 0⟩]
  let remSrc : List (IndexedEdge 3) := [⟨0, 1, 10, 4⟩, ⟨1, 2, 20, 8⟩]
  let lift : Fin 3 → Fin 5 := ![1, 3, 4]
  let words := encodeIndexedEdges msfSrc ++ List.replicate 8 0 ++
    encodeIndexedEdges remSrc ++ encodeLifts lift ++ List.replicate 8 0
  have hlenW : words.length = 35 := rfl
  have hinit := framedTriple_iff_realization.mp
    (initFromWordsProg_spec (w := 32) (words := words) wf_empty_32
      (fits32_of_lt (by dsimp only; omega))
      (fun v hv => fits32_of_lt (by
        simp [words, msfSrc, remSrc, encodeIndexedEdges, encodeLifts, lift] at hv; omega)))
  obtain ⟨_, _, _, hb1, hfr1, hbl1, hwf1⟩ := hinit
  rw [hb1] at hbl1
  dsimp only at hbl1
  set s₁ := (Memory.spec 0).clientState ⟨fun _ => 0, 0⟩ (initFromWordsProg words)
  have hfr1' : s₁.frontier = 35 := hfr1.trans hlenW
  have hmsf : HoldsIndexedEdges 0 msfSrc s₁.mem := holdsIndexedEdges_of_initTail msfSrc
    (List.replicate 8 0 ++ encodeIndexedEdges remSrc ++ encodeLifts lift ++ List.replicate 8 0)
    (by simpa [words, List.append_assoc] using hbl1)
  have hg := holdsList_get hbl1
  have hrem : HoldsIndexedEdges 16 remSrc s₁.mem := fun i hi => by
    rcases i with _ | _ | k
    · exact ⟨hg 16 (by decide), hg 17 (by decide), hg 18 (by decide), hg 19 (by decide)⟩
    · exact ⟨hg 20 (by decide), hg 21 (by decide), hg 22 (by decide), hg 23 (by decide)⟩
    · simp [remSrc] at hi
  have hlift : ∀ k : Fin 3, s₁.mem (24 + k.val) = (lift k).val := fun k => by
    fin_cases k
    · exact hg 24 (by decide)
    · exact hg 25 (by decide)
    · exact hg 26 (by decide)
  have hlenM : msfSrc.length = 2 := rfl
  have hlenR : remSrc.length = 2 := rfl
  have hc := framedTriple_iff_realization.mp
    (copyStride4Prog_spec (w := 32) (srcBase := 0) (dstBase := 8) (dstOff := 0) (srcEs := msfSrc)
      (s := s₁) hwf1 hmsf (by omega) (by omega) (Or.inl (by omega)))
  rw [hlenM] at hc
  obtain ⟨_, _, hmodC, _, hfrC, hwfC, hcopyC⟩ := hc
  set sC := (Memory.spec 0).clientState s₁ (copyStride4Prog ⟨0, 8, 0, 2⟩)
  have hfrC' : sC.frontier = 35 := by rw [hfrC, hfr1']
  have hremC : HoldsIndexedEdges 16 remSrc sC.mem := hrem.congr fun a _ ha2 =>
    hmodC.mem_eq_of_not_mem (by omega) (fun hm => by simp [Set.mem_Ico] at hm; omega)
  have hliftC : ∀ k : Fin 3, sC.mem (24 + k.val) = (lift k).val := fun k =>
    (hmodC.mem_eq_of_not_mem (by omega)
      (fun hm => by simp [Set.mem_Ico] at hm; omega)).trans (hlift k)
  have hl := framedTriple_iff_realization.mp
    (liftEdgesProg_spec (w := 32) (srcBase := 16) (liftBase := 24) (dstBase := 27) (dstOff := 0)
      (C := remSrc) (lift := lift) (s := sC) (fits32_of_lt (by decide)) hwfC hremC
      (by omega) hliftC (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by decide)))
  rw [hlenR] at hl
  obtain ⟨_, _, hmodL, _, hfrL, hwfL, hremL⟩ := hl
  set sL := (Memory.spec 0).clientState sC (liftEdgesProg ⟨16, 24, 27, 0, 2⟩)
  have hfrL' : sL.frontier = 35 := by rw [hfrL, hfrC']
  have hmsfL : HoldsIndexedEdges 8 msfSrc sL.mem := hcopyC.congr fun a _ ha2 =>
    hmodL.mem_eq_of_not_mem (by omega) (fun hm => by simp [Set.mem_Ico] at hm; omega)
  let remLifted : List (IndexedEdge 5) :=
    remSrc.map fun x => ⟨lift x.u, lift x.v, x.weight, x.id⟩
  have hids : ∀ e ∈ msfSrc, e.id < remLifted.length := fun e he => by
    simp only [msfSrc, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  have hh := framedTriple_iff_realization.mp
    (liftHRemProg_spec (w := 32) (hRemBase := 27) (msfBase := 8) (H_rem := remLifted)
      (H_msf := msfSrc) (s := sL) (fits32_of_lt (by decide)) hwfL
      (by simpa [remLifted] using hremL) (by simp only [remLifted, List.length_map]; omega) hmsfL
      (by omega) hids (fits32_of_lt (by omega)))
  rw [hlenM] at hh
  obtain ⟨_, _, _, hout, hfr2, _, hgath⟩ := hh
  have hpre : liftPipelinePre 32 (⟨0, 8, 0, 2⟩, ⟨16, 24, 27, 0, 2⟩) s₁ := by
    change copyStride4ProgSafe 32 ⟨0, 8, 0, 2⟩ s₁ ∧
      liftEdgesProgSafe 32 ⟨16, 24, 27, 0, 2⟩ sC ∧
      liftHRemProgSafe 32 ⟨27, 8, 2⟩ sL
    dsimp only [copyStride4ProgSafe, liftEdgesProgSafe, liftHRemProgSafe]
    refine ⟨⟨fits32_of_lt (by decide), by omega, by omega⟩,
      ⟨fits32_of_lt (by decide), by omega, Or.inl (by decide), fun k hk => ?_, by omega⟩,
      ⟨fits32_of_lt (by decide), by omega, fun k hk => ?_, fits32_of_lt (by omega)⟩⟩
    · obtain ⟨hu, hv, _, _⟩ := hremC k (by simpa [remSrc] using hk)
      have h1 := remSrc[k].u.isLt
      have h2 := remSrc[k].v.isLt
      rw [hu, hv, hfrC']
      omega
    · obtain ⟨_, _, _, hid⟩ := hmsfL k (by simpa [msfSrc] using hk)
      have hlt := hids msfSrc[k] (List.getElem_mem (by simpa [msfSrc] using hk))
      rw [hid, hfrL']
      simp [remLifted, remSrc] at hlt
      omega
  have hres_eq : (Memory.spec 0).clientResult s₁
      (liftPipelineProg (⟨0, 8, 0, 2⟩, ⟨16, 24, 27, 0, 2⟩)) =
      (Memory.spec 0).clientResult sL (liftHRemProg ⟨27, 8, 2⟩) := by
    unfold liftPipelineProg
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
  have hst_eq : (Memory.spec 0).clientState s₁
      (liftPipelineProg (⟨0, 8, 0, 2⟩, ⟨16, 24, 27, 0, 2⟩)) =
      (Memory.spec 0).clientState sL (liftHRemProg ⟨27, 8, 2⟩) := by
    unfold liftPipelineProg
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
  refine ⟨hpre, by rw [hres_eq, hout, hfrL'], by rw [hst_eq, hfr2, hfrL'], fun i hi => ?_⟩
  rw [hres_eq, hst_eq]
  rcases i with _ | _ | k
  · have h0 := hgath 0 (by simp [msfSrc])
    have hv0 : (msfSrc.pmap (fun e he => remLifted[e.id]'(hids e he)) (fun _ he => he))[0]'(by
        simp [msfSrc]) = ⟨3, 4, 20, 8⟩ := by
      simp only [remLifted, remSrc, msfSrc, List.getElem_pmap]
      rfl
    rw [hv0] at h0
    exact h0
  · have h1 := hgath 1 (by simp [msfSrc])
    have hv1 : (msfSrc.pmap (fun e he => remLifted[e.id]'(hids e he)) (fun _ he => he))[1]'(by
        simp [msfSrc]) = ⟨1, 3, 10, 4⟩ := by
      simp only [remLifted, remSrc, msfSrc, List.getElem_pmap]
      rfl
    rw [hv1] at h1
    exact h1
  · simp at hi

end CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSFBaseOps
