/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchIndex
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Wiring
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SegmentIndex
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Detecting exhaustion of the signature slots

Compare the requested signature lengths with the slot capacity,
then take the disjunction. The reduction reuses the flag array vacated
by the marking loop. Even a capacity larger than the address space can
be handled by capping the comparison at the graph size.

## Main results

* `Kernel.check_spec` detects overflow and preserves all the data needed
  for making the next set of instances.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph

namespace Kernel

universe u

variable {rule : WriteRule} {m n b : ℕ} (k : Kernel rule n) (net : Wiring m n b)

private def over (i : Fin n) : PRAM.Expr :=
  match net.route i with
  | none => .literal 0
  | some wire =>
    .less (.literal (min (b + 1) (3 * n)))
      ((net.segment wire.source).lengthCode k.marking.index)

/-- Each wired row checks the size of its own source. -/
def check : Program k.workers :=
  reduceFlags k.marking.flags (k.over net)

variable {k net} {d : Directory m n} {Base : Type u} {mem out : Memory k.memory k.width}
  {roots : Fin m → Fin (3 * n)} {edges : Arrows (3 * n)} {keep : Fin (3 * n) → Bool}

private theorem Indexed.after_test (h : k.Indexed d Base mem roots edges keep)
    (frame : Modifies (Set.range k.marking.flags.cell) mem out) :
    k.Indexed d Base out roots edges keep := by
  have safe := frame.mono k.marking.flags_in
  have same := frame.eqOn k.marking.sep_flags
  refine ⟨⟨?_, ?_⟩, h.generic, fun j =>
    Marking.Source.keep (h.reads j) safe (k.safe (d.entry j)), h.localMask, fun j => ?_⟩
  · intro i
    rw [same (show k.marking.index.ranks.cell i ∈ Set.range k.marking.arena.cell from
      k.marking.in_arena (.inr ⟨i, rfl⟩))]
    exact h.maps.ranks i
  · intro i hi
    have sub : Set.range k.marking.index.origin.cell ⊆ Set.range k.marking.arena.cell :=
      Block.cells_subset_of_bounds (Nat.le_add_right _ _)
        (by dsimp only [Marking.Layout.index, Marking.Layout.arena]; omega)
    rw [same (sub (Set.mem_range_self _))]
    exact h.maps.origin i hi
  · rw [keeps_output safe]
    exact h.result j

variable {rs : List Region} {net : Wiring rs.length n b} {input : Fin n → ScopedRow n}
  {roots : Fin rs.length → Fin (3 * n)}

theorem check_spec (wiring : Wiring.Realizes rs net input)
    (h : k.Indexed net.toDirectory Base mem roots edges keep) :
    (k.check net).FramedSpec rule mem k.marking.cells
      (reduceFlagsLimit k.memory (Nat.clog 2 (3 * n)) 13 4)
      (fun out => k.Indexed net.toDirectory Base out roots edges keep ∧
        ((out k.marking.flag).val = 0 ↔ RoundTable.Fits rs b (view roots edges))) := by
  have lanes := k.capacity_solver
  have width := k.solver.width
  have fit := Block.fits_length_of_disjoint width k.marking.index.disjoint
  let lim := min (b + 1) (3 * n)
  let val (i : Fin n) := match net.route i with
    | none => 0
    | some w => if lim < (view roots edges w.source).trim.size then 1 else 0
  have eval (i : Fin n) : Evaluates mem (k.over net i) (val i) 13 4 := by
    unfold over val
    cases net.route i with
    | none => exact (Evaluates.literal mem (WordRAM.fits_zero _)).mono (by decide) (by decide)
    | some w =>
      exact (Evaluates.literal mem (fit.of_le (show lim ≤ 3 * n from min_le_right _ _))).less
        ((net.segment w.source).length_eval (s := view roots edges w.source)
          width h.maps (h.localMask w.source))
  have jobs : n ≤ 3 * n := by omega
  have test := reduceFlags_spec k.marking.flags
    (show 2 ^ Nat.clog 2 (3 * n) ≤ k.workers from
      (Nat.two_pow_clog_two_le _).trans (by omega))
    (jobs.trans (Nat.le_pow_clog Nat.one_lt_two _)) mem (k.marking.flags.bounds.trans width)
    eval (fun i => by
      unfold val
      cases net.route i with
      | none => exact Nat.zero_le _
      | some _ => simp only; split <;> decide) rule
  refine test.withFrame.mono k.marking.flags_in le_rfl ?_
  rintro out ⟨frame, _, _, eq⟩
  refine ⟨h.after_test frame, eq.trans ?_⟩
  have small (j) : (view roots edges j).trim.size ≤ 3 * n := Signature.trim_size_le _
  constructor
  · rintro all j ⟨l, read⟩
    obtain ⟨i, w, _, route, same⟩ := (wiring.uses _ _).mp read
    have hit : w.source = j := Fin.ext same
    simpa [val, route, hit, lim, small j] using all i
  · intro all i
    cases route : net.route i with
    | none => simp [val, route]
    | some w =>
      have used : RoundTable.Demanded rs w.source :=
        ⟨net.owner i, (wiring.uses _ _).mpr ⟨i, w, rfl, route, rfl⟩⟩
      simp [val, route, lim, small _, all _ used]

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
