/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.DistanceMatrix
import CslibFrontier.Tactic.Realize

/-!
# The entry-removal program as a whole

`shrinkProg` allocates the workspace, runs all phases (`solve`) and writes the output. It compiles
to a fixed word-RAM program (`realizes_shrinkProg`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

/-- Flattens the network, computes the tables and tests every entry. -/
def solve (l : Lay) : Memory.Prog Unit := do
  flattenProg l
  forRangeProg initP l l.n
  allPairs l
  forRangeProg round l l.n
  forRangeProg testReqRow l l.n
  forRangeProg testWaitRow l l.n

/-- Writes the length of the output, the requirements and the waits. -/
def writeOut (l : Lay) : Memory.Prog ℕ := do
  Memory.write l.out (l.n * l.n + l.n * l.m)
  Memory.copy l.req (l.out + 1) (l.n * l.n)
  Memory.copy l.wait (l.out + 1 + l.n * l.n) (l.n * l.m)
  pure l.out

/-- The program. Its arguments are the numbers of time-points and links. The rest of the input is in
memory. The workspace starts with zeros, so all values that the program reads are bounded. -/
def shrinkProg (q : ℕ × ℕ) : Memory.Prog ℕ := do
  let ws ← Memory.allocBlock (wsSize q.1 q.2)
  solve ⟨q.1, q.2, ws.base⟩
  writeOut ⟨q.1, q.2, ws.base⟩

/-- What the machine code of `solve` needs. -/
def solveSafe (w : ℕ) (l : Lay) (s : Memory.State) : Prop :=
  Fits w 4 ∧ allPairsSafe w l ((Memory.spec 0).clientState
    ((Memory.spec 0).clientState s (flattenProg l)) (forRangeProg initP l l.n))

/-- What the machine code of `shrinkProg` needs. -/
def shrinkSafe (w : ℕ) (q : ℕ × ℕ) (s : Memory.State) : Prop :=
  let p := Memory.allocBlock (wsSize q.1 q.2)
  Fits w 4 ∧ Fits w (s.frontier + wsSize q.1 q.2) ∧
    3 + q.1 * q.1 + 4 * q.2 + q.1 * q.2 ≤ s.frontier ∧
    solveSafe w ⟨q.1, q.2, ((Memory.spec 0).clientResult s p).base⟩
      ((Memory.spec 0).clientState s p)

private theorem realizes_solve : Realizes .exact solve
    WordEncoding.encode WordEncoding.encode solveSafe (fun _ _ => 0) := by
  unfold solve
  realize [realizes_flattenProg, realizes_initP_loop, realizes_allPairs,
    realizes_round_loop, realizes_testReqRow_loop, realizes_testWaitRow_loop]
  all_goals first | exact h.1 | exact h.2

private theorem realizes_writeOut : Realizes .exact writeOut
    WordEncoding.encode WordEncoding.encode
    (fun w l s => Fits w 4 ∧ l.out + 1 + l.n * l.n + l.n * l.m ≤ s.frontier ∧
      l.wait + l.n * l.m ≤ s.frontier)
    (fun _ _ => 0) := by
  unfold writeOut
  realize [realizes_copy] with hv
  all_goals
    obtain ⟨h4, h5, h6⟩ := h
    have hf := hmem.frontier_fits
    first
    | exact h4.of_le (by omega)
    | exact hf.of_le (by grind)
    | exact le_trans (by grind) (Memory.frontier_le_clientState _ _)
    | grind

theorem realizes_shrinkProg : Realizes .exact shrinkProg
    WordEncoding.encode WordEncoding.encode
    shrinkSafe (fun _ _ => 0) := by
  unfold shrinkProg
  realize [realizes_allocBlock, realizes_solve, realizes_writeOut] with hv
  all_goals
    obtain ⟨h4, h5, h6, h7⟩ := h
    first
    | exact h4
    | exact h7
    | exact h5.of_le (by grind)
    | refine le_trans ?_ (Memory.frontier_le_clientState _ _)
      first
      | change (⟨d.1, d.2, s.frontier⟩ : Lay).out + 1 + d.1 * d.1 + d.1 * d.2 ≤
          s.frontier + wsSize d.1 d.2
        grind
      | change (⟨d.1, d.2, s.frontier⟩ : Lay).wait + d.1 * d.2 ≤ s.frontier + wsSize d.1 d.2
        grind

end Cslib.Algorithms.WordRAM.EntryRemoval
