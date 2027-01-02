/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CountMin.WordRAM.Spec
public import CslibFrontier.DataStructure.CellProbe.OfWordRAM
import CslibFrontier.Tactic.Fits

/-!
# Cell-probe bridge for the deterministic Word-RAM Count-Min sketch

This module lifts the deterministic standard-basis Word-RAM Count-Min implementation
(`Cslib.DataStructure.CountMin.WordRAM.implStandard`) to a deterministic adaptive cell-probe
scheme via `Cslib.DataStructure.WordRAM.StateTransitionImpl.toCellProbe`.

Because `subroutineCode` stores `(d, w₀, M)` in the 3-word header and maintains only `1`
persistent register (`rBase`), the lifted cell-probe scheme uses `sketchSpace d M + 1 =
4 + d * (1 + 2 ^ M)` cells of width `w` (`O(d * 2 ^ M)` cells) and incurs at most `opCharge d o + 2`
cell probes per operation (`≤ 17 * d + 21` per `update`, `≤ 20 * d + 21` per `query`, i.e., `O(d)`
probes per operation).

**Deterministic initialization scope:** `cellProbeScheme` starts from `SketchState.empty d w₀ M`
(fixed all-zero row seeds `0` in every row, obtained via fresh zeroed-memory initialization without
seed sampling). Consequently, `cellProbeScheme` realizes exact `spec` transitions for that fixed
deterministic seed bank with `O(d)` probes/op, and makes no randomized accuracy claim; randomized
seed initialization and the fixed-query error bound live in `CountMin.WordRAM.Randomized`.
Similarly, `cellProbe_init_probes` (`≤ 15` probes) counts only the fresh header writes (`initFresh`)
plus `rBase` spill on pre-zeroed cell memory (not seed sampling or dirty-memory counter clearing).

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.initData`: zeroed-memory initial Word-RAM data carrying
  `(base, d, w₀, M)`.
* `Cslib.DataStructure.CountMin.WordRAM.cellProbeScheme`: fixed deterministic cell-probe scheme on
  `sketchSpace d M + 1` cells of width `w`, initialized at fixed all-zero seeds
  (`SketchState.empty d w₀ M`).
* `Cslib.DataStructure.CountMin.WordRAM.cellProbeImpl`: certified
  `Cslib.DataStructure.CellProbe.StateTransitionImpl` realizing `spec w d w₀ M hM` from
  `SketchState.empty d w₀ M`.

## Main results

* `Cslib.DataStructure.CountMin.WordRAM.persistentRegCount_subroutineCode`:
  `subroutineCode.toStandard` has `1` persistent register (`rBase`).
* `Cslib.DataStructure.CountMin.WordRAM.cellProbeImpl_initPotential`,
  `Cslib.DataStructure.CountMin.WordRAM.cellProbeImpl_charge`: zero initial potential and
  amortized charge `opCharge d o + 2`.
* `Cslib.DataStructure.CountMin.WordRAM.cellProbe_worstCase_bound`: each admissible operation
  on represented memory uses at most `opCharge d o + 2` probes, even after prior updates.
* `Cslib.DataStructure.CountMin.WordRAM.cellProbe_seq_bound`: for any admissible operation
  sequence `ops`, `cellProbeScheme.runSeq ops` matches `spec` from `SketchState.empty d w₀ M`
  (fixed all-zero seeds) in at most `ops.length * (20 * d + 21)` total cell probes.
* `Cslib.DataStructure.CountMin.WordRAM.cellProbe_client_bound`: adaptive-client total
  probe bound from `SketchState.empty d w₀ M` (fixed all-zero seeds).
* `Cslib.DataStructure.CountMin.WordRAM.cellProbe_init_probes`: fresh header setup plus `rBase`
  spill from pre-zeroed cell memory (`initFresh`) takes at most `15` cell probes (no seed sampling
  or counter clearing).

## References

* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch and its
  Applications*, Sections 3 and 4.1][CormodeMuthukrishnan2005]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
-/

public section

namespace Cslib.DataStructure.CountMin.WordRAM

open Cslib.WordRAM Cslib.CellProbe

/-- Canonical zeroed-memory initial Word-RAM data carrying runtime parameters `(d, w₀, M)` and
frontier `base`. -/
def initData (base d w₀ M : ℕ) : Data rCM where
  regs i :=
    if i = rFrontier then base
    else if i = rKey then d
    else if i = rVal then w₀
    else if i = rAns then M
    else 0
  mem _ := 0

private theorem initData_bounded {w base d w₀ M : ℕ}
    (_hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    (initData base d w₀ M).Bounded w := by
  rw [sketchSpace_eq] at hfit
  refine ⟨fun i => ?_, fun _ => fits_zero w⟩
  dsimp only [initData]
  split_ifs <;> fits [Nat.le_mul_of_pos_right d (Nat.succ_pos (2 ^ M))]

private theorem initData_frontier (base d w₀ M : ℕ) :
    (initData base d w₀ M).regs subroutineCode.toStandard.frontierReg = base := by
  simp [initData, subroutineCode, SubroutineCode.toStandard, SubroutineCode.mapSimulates]

private theorem initData_params (base d w₀ M : ℕ) (j : Fin 3) :
    (initData base d w₀ M).regs (subroutineCode.toStandard.initParams j) = ![d, w₀, M] j := by
  fin_cases j <;>
    simp +decide [initData, subroutineCode, SubroutineCode.toStandard, SubroutineCode.mapSimulates]

/-- `subroutineCode.toStandard` has exactly `1` persistent register (`rBase`). -/
theorem persistentRegCount_subroutineCode :
    Cslib.CellProbe.persistentRegCount subroutineCode.toStandard = 1 := by
  decide

private noncomputable def cellProbePair {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :=
  (implStandard hw₀ hM hw hfit).toCellProbe
    (initData_bounded hw₀ hM hw hfit)
    (initData_frontier base d w₀ M)
    (initData_params base d w₀ M)

/-- Single fixed deterministic cell-probe scheme realizing the Count-Min sketch on
`sketchSpace d M + 1` cells of width `w` (`4 + d * (1 + 2 ^ M)` cells), initialized at the fixed
all-zero seed bank `SketchState.empty d w₀ M` (no seed sampling or randomized accuracy claim). -/
noncomputable def cellProbeScheme {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    Scheme CountMinOp CountMinOp.Result
      (sketchSpace d M + persistentRegCount subroutineCode.toStandard) w :=
  (cellProbePair hw₀ hM hw hfit).1

/-- Certified deterministic `CellProbe.StateTransitionImpl` for `cellProbeScheme`. -/
noncomputable def cellProbeImpl {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl (spec w d w₀ M hM)
      (cellProbeScheme hw₀ hM hw hfit) (SketchState.empty d w₀ M) :=
  (cellProbePair hw₀ hM hw hfit).2.val

theorem cellProbeImpl_initPotential {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    (cellProbeImpl hw₀ hM hw hfit).initPotential = 0 :=
  (cellProbePair hw₀ hM hw hfit).2.property.1

theorem cellProbeImpl_charge {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    (s : SketchState d w₀ M) (o : CountMinOp) :
    (cellProbeImpl hw₀ hM hw hfit).charge s o = opCharge d o + 2 := by
  dsimp only [cellProbeImpl]
  refine ((cellProbePair hw₀ hM hw hfit).2.property.2 s o).trans ?_
  rw [persistentRegCount_subroutineCode]
  rfl

/-- Worst-case probes for a single admissible step on any represented memory, including the
register spill and reload. Updates use at most `17 * d + 21` and queries `20 * d + 21`. -/
theorem cellProbe_worstCase_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    DataStructure.Bound (cellProbeImpl hw₀ hM hw hfit).toBaseImpl
      DataStructure.CellProbe.OperationTrace.probes (fun _ o => opCharge d o + 2) := by
  intro s m o a m' tr hr hv he
  have hzero : ∀ mem, (cellProbeImpl hw₀ hM hw hfit).potential mem = 0 :=
    DataStructure.WordRAM.StateTransitionImpl.toCellProbe_potential_eq_zero
      (implStandard hw₀ hM hw hfit) (fun _ => rfl) (initData_bounded hw₀ hM hw hfit)
      (initData_frontier base d w₀ M) (initData_params base d w₀ M)
  exact ((cellProbeImpl hw₀ hM hw hfit).toBound hzero hr hv he).trans_eq
    (cellProbeImpl_charge hw₀ hM hw hfit s o)

/-- **Multi-operation deterministic cell-probe Count-Min theorem**: starting from the fixed all-zero
seed bank `SketchState.empty d w₀ M` (deterministic, without seed sampling), `cellProbeScheme` on
`sketchSpace d M + 1` cells serves every admissible sequence `ops` matching `spec` identically in
at most `ops.length * (20 * d + 21)` total cell probes (`O(d)` probes per operation). -/
theorem cellProbe_seq_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    (ops : List CountMinOp)
    (hv : (spec w d w₀ M hM).ValidHistory (SketchState.empty d w₀ M) ops) :
    ((cellProbeScheme hw₀ hM hw hfit).runSeq ops).1 =
        ((spec w d w₀ M hM).run (SketchState.empty d w₀ M) ops).2 ∧
      (cellProbeScheme hw₀ hM hw hfit).seqProbes ops ≤ ops.length * (20 * d + 21) := by
  obtain ⟨htr, -, hpr⟩ := (cellProbeImpl hw₀ hM hw hfit).runSeq_ofFn ops hv
  have hinit := cellProbeImpl_initPotential hw₀ hM hw hfit
  have hcost := (spec w d w₀ M hM).totalCost_le_length_mul (cellProbeImpl hw₀ hM hw hfit).charge
    (20 * d + 21) (fun s o _ => by
      rw [cellProbeImpl_charge]; cases o <;> (simp only [opCharge]; omega)) hv
  exact ⟨htr, by omega⟩

/-- **Adaptive-client deterministic cell-probe Count-Min theorem**: starting from the fixed all-zero
seed bank `SketchState.empty d w₀ M` (deterministic, without seed sampling), every admissible
adaptive client executes on `cellProbeScheme` with exact specification answers and at most
`history.length * (20 * d + 21)` total cell probes. -/
theorem cellProbe_client_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {β : Type*} (p : (spec w d w₀ M hM).Client β)
    (hv : (spec w d w₀ M hM).ValidHistory (SketchState.empty d w₀ M)
      ((spec w d w₀ M hM).clientHistory (SketchState.empty d w₀ M) p)) :
    ∃ m' traces,
      DataStructure.Executes (Cslib.DataStructure.CellProbe.ExecOp (cellProbeScheme hw₀ hM hw hfit))
        p (cellProbeScheme hw₀ hM hw hfit).init
        ((spec w d w₀ M hM).clientResult (SketchState.empty d w₀ M) p) m' traces ∧
      DataStructure.total Cslib.DataStructure.CellProbe.OperationTrace.probes traces ≤
        ((spec w d w₀ M hM).clientHistory (SketchState.empty d w₀ M) p).length * (20 * d + 21) := by
  obtain ⟨m', traces, hexec, -, htot⟩ :=
    (cellProbeImpl hw₀ hM hw hfit).run_client_amortized p hv
  have hinit := cellProbeImpl_initPotential hw₀ hM hw hfit
  have hcost := (spec w d w₀ M hM).totalCost_le_length_mul (cellProbeImpl hw₀ hM hw hfit).charge
    (20 * d + 21) (fun s o _ => by
      rw [cellProbeImpl_charge]; cases o <;> (simp only [opCharge]; omega)) hv
  exact ⟨m', traces, hexec, by omega⟩

/-- Fresh zeroed-memory initialization (`initFresh`: 3-word header setup plus `rBase` spill, with no
seed sampling or counter clearing, leaving all `d` row seeds at `0`) takes at most `15` cell
probes. -/
theorem cellProbe_init_probes {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    ((implStandard hw₀ hM hw hfit).simInit (initData base d w₀ M)).run (fun _ => 0) =
        (PUnit.unit, (cellProbeScheme hw₀ hM hw hfit).init) ∧
      ((implStandard hw₀ hM hw hfit).simInit (initData base d w₀ M)).probes (fun _ => 0) ≤ 15 := by
  have h := (implStandard hw₀ hM hw hfit).simInit_spec
    (initData_bounded hw₀ hM hw hfit)
    (initData_frontier base d w₀ M)
    (initData_params base d w₀ M)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [persistentRegCount_subroutineCode]
  exact Nat.le_refl 15

end Cslib.DataStructure.CountMin.WordRAM
