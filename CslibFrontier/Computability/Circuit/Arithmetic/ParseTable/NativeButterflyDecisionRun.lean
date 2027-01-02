/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionRoot
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTable

/-!
# Deciding a weighted iteration from the butterfly root

The native decision of a weighted iteration runs three programs one after another over one
memory. The root program `BinaryLane.ButterflyRoot.DecisionRoot.code` installs the shape grid and
the incoming graph of the first visit on the padded butterfly. A preparation program
(`NativeDecidingGraph.Block.PrepProgram`) writes the packing configurations and the rows of the
iteration. The charged decision (`NativeDecidingGraph.Block.chargedCode`) unpacks the bit string
and runs the rows. All addresses are public: the packing configurations, the bit string, the
rows, the guess words, the raw refresh indices and the shape grid follow each other in this
order, and the cursor of the root follows the shape grid.

## Main definitions

* `BinaryLane.ButterflyRoot.DecisionRoot.stateAt`: the visit state of the first visit, with the
  memory layout after a bit string at a given address.
* `BinaryLane.ButterflyRoot.DecisionRoot.program`, `BinaryLane.ButterflyRoot.DecisionRoot.flag`:
  the three programs one after another, and the register that holds the verdict.
* `BinaryLane.ButterflyRoot.DecisionRoot.programInitial`,
  `BinaryLane.ButterflyRoot.DecisionRoot.programTime`: the initial registers and the step budget
  of `program`.

## Main results

* `BinaryLane.ButterflyRoot.DecisionRoot.initial_bounded`,
  `BinaryLane.ButterflyRoot.DecisionRoot.prepareState_bounded`: the initial states of the root
  program and of the preparation are bounded when the memory, the base of the root's cursor and,
  respectively, the arc count and `W` or `W + 1` and the field growth fit (the preparation also
  needs its configurations below `src`).
* `BinaryLane.ButterflyRoot.DecisionRoot.base_fits`: the base of the root's cursor fits when the
  table bound of the iteration does.
* `BinaryLane.ButterflyRoot.DecisionRoot.program_exec`: on every charged bit string, `program`
  returns the iteration decoder's verdict on the candidate that the bit string encodes, keeps the
  memory below the packing configurations, and on acceptance leaves `IterationRetained`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock NativeDecidingGraph.Block

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The visit state of the first visit of an iteration of `d` visits with `r` final lanes, initial
width bound `W` and the bit string at `src`. The rows start right after the bit string, followed
by the guess words, the raw refresh indices and the shape grid; the cursor is the root's cursor
after the shape grid. -/
@[expose] def stateAt (i t : Params) (src r d W : ℕ) : Visit.State :=
  let h := T.inputLanes r d
  let base := src + guessBitCharge T T.fieldGrowth r d h W
  let g := base + rowSize T i t * d
  let raw := g + guessSize T r d h
  let shapes := raw + indexSize T r d h
  ⟨h, r, d, cursor T.grid.resolution h (T.degrees.headD T.port) shapes g W, raw, shapes, base⟩

/-- The shape grid at `shapes` starts at or below the base of the root's cursor. -/
theorem shapes_le_cursor (R h j shapes g W : ℕ) : shapes ≤ (cursor R h j shapes g W).base :=
  (Nat.le_add_right ..).trans (entryCursor_allocated _ _ _ _ _ _
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).widths

/-- The base of the root's cursor fits when the table bound of the iteration from
`stateAt T i t src r (k + 1) W` does. -/
theorem base_fits {i t : Params} {src r k W w : ℕ}
    (table : Fits w (tableBound T r (stateAt T i t src r (k + 1) W).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T i t src r (k + 1) W).cursor
      (stateAt T i t src r (k + 1) W).raw)) :
    Fits w (stateAt T i t src r (k + 1) W).cursor.base :=
  table.of_le ((FrameLayout.base_le_frontier ⟨T.inputLanes r (k + 1), T.inputLanes r k,
    (stateAt T i t src r (k + 1) W).cursor, (stateAt T i t src r (k + 1) W).raw,
    (stateAt T i t src r (k + 1) W).shapes⟩ T).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))

/-- The root program, then the preparation `prep`, then the charged decision of `chargedCode`. -/
def program (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra : ℕ}
    (prep : Code .exact (23 + ((14 + extra) + 2)))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :=
  Code.followedBy (code T.grid (T.degrees.headD T.port))
    (Code.followedBy prep (chargedCode T e shrink))

/-- The initial registers of `program` for the iteration from `stateAt T i t src r (k + 1) W`,
with the packing configurations at `cfg`, over memory `mem`: those of the root program, of the
preparation (`prepareState`) and of the charged decision. -/
@[expose] def programInitial (i t : Params) (extra cfg src r k W : ℕ) (mem : ℕ → ℕ) :=
  let s := stateAt T i t src r (k + 1) W
  Data.banks (initial T.grid.resolution s.n (T.degrees.headD T.port)
      (laneBits T.port (T.inputLanes r k) T.degrees.tail) s.shapes W mem)
    (Data.banks (prepareState T extra s W cfg src mem)
      (Data.banks (RegisterLoop.initial (r := 28) cfg (k + 1) mem)
        (RegisterLoop.Decision.initial (r := rowSize T i t) s.address (k + 1) mem).regs).regs).regs

/-- The step budget of `program` for the iteration from `stateAt T i t src r (k + 1) W`: that of
the root program, of a preparation that spends `per` steps per row, of the bit unpacker and of
the table driver. -/
@[expose] def programTime (i t : Params) (per src r k W : ℕ) : ℕ :=
  let s := stateAt T i t src r (k + 1) W
  time T.grid.resolution s.n (T.degrees.headD T.port) + (prepareClock T per s W +
    ((BitInput.cost T T.fieldGrowth r (k + 1) s.n W + 61 * (k + 1) + 2) +
      (iterationClock T i t r s.shapes (k + 1) s.n s.cursor s.raw +
        (2 * rowSize T i t + 7) * (k + 1) + 2)))

/-- The register count of `program`: the root program, the preparation and the charged decision. -/
@[expose] def regCount (i t : Params) (extra : ℕ) : ℕ :=
  84 + ((23 + ((14 + extra) + 2)) + (31 + (rowSize T i t + 3)))

/-- The register of `program` that holds the verdict of the charged decision. -/
def flag (i t : Params) (extra : ℕ) : Fin (regCount T i t extra) :=
  Fin.natAdd 84 (Fin.natAdd (23 + ((14 + extra) + 2))
    (Fin.natAdd 31 (RegisterLoop.bank (rowFlag T i t))))

private theorem banks_le {r s M : ℕ} {x : Data r} {regs : Fin s → ℕ} (low : ∀ i, x.regs i ≤ M)
    (high : ∀ i, regs i ≤ M) : ∀ i, (x.banks regs).regs i ≤ M :=
  Fin.addCases (fun i => by simpa [Data.banks] using low i) fun i => by
    simpa [Data.banks] using high i

private theorem append_le {m n M : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ} (low : ∀ i, a i ≤ M)
    (high : ∀ i, b i ≤ M) : ∀ i, Fin.append a b i ≤ M :=
  Fin.addCases (fun i => by simpa using low i) fun i => by simpa using high i

/-- The initial state of the root program is bounded when the base of the root's cursor, the arc
count `2 ^ shrinkBits j tail` of its shrinking step, `W` and the memory fit: each register is an
address below that base, a count or a constant below that base or the arc count, or `W`. -/
theorem initial_bounded {R h j tail w : ℕ} {shapes g W : ℕ} {mem : ℕ → ℕ}
    (room : Fits w (cursor R h j shapes g W).base) (arcs : Fits w (2 ^ shrinkBits j tail))
    (width : Fits w W) (fit : ∀ a, Fits w (mem a)) :
    (initial R h j tail shapes W mem).Bounded w := by
  suffices le : ∀ a, (initial R h j tail shapes W mem).regs a ≤
      max (max (cursor R h j shapes g W).base W) (2 ^ shrinkBits j tail) from
    ⟨fun a => Fits.of_le (max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨room, width⟩, arcs⟩) (le a), fit⟩
  have bits : shrinkBits j tail = (2 * 2 ^ j + 1) + (j + (tagBits (2 ^ j) + tail)) := rfl
  have tags : 2 ^ tagBits (2 ^ j) ≤ 2 ^ shrinkBits j tail :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have count : shrinkBits j tail < 2 ^ shrinkBits j tail := Nat.lt_two_pow_self
  have degree : 2 ^ j ≤ 2 ^ shrinkBits j tail := Nat.pow_le_pow_right (by norm_num) (by omega)
  dsimp only [initial, rootInitial, ForbiddenRows.NativeNextLabels.routeRegs,
    ForbiddenRows.NativeNextLabels.initial]
  refine banks_le ?shape (banks_le ?_ (banks_le ?_ fun i =>
    banks_le (r := 10) (s := 17 + 23) ?_ (banks_le ?_ ?_) i))
  case shape =>
    have one : 1 ≤ 2 ^ shrinkBits j tail := Nat.one_le_two_pow
    intro i
    fin_cases i <;> simp [NativeShapeGrid.initial, LayoutExpression.Row.initial, Fin.append,
      Fin.addCases, shapes_le_cursor, le_max_iff, one]
  all_goals
    simp only [ButterflyRoot.initial, ForbiddenRows.NativeRoutedBase.initial,
      NativeIncidences.initial, NativeBaseColors.initial, ForbiddenRows.NativeOffsets.initial,
      ForbiddenRows.NativeNextLabels.coloring, ForbiddenRows.NativeNextLabels.output,
      ForbiddenRows.NativeNextLabels.scratchBase, ForbiddenRows.NativeNextLabels.labelBase,
      NativeChildGraph.rawGraph, widthBase, rootBase, cursor, entryCursor,
      ForbiddenRows.NativeNextLabels.frontier, Fintype.card_sum, Fintype.card_fin,
      Fin.forall_fin_succ, IsEmpty.forall_iff, Matrix.cons_val_zero, Matrix.cons_val_succ,
      and_true]
  all_goals
    generalize 2 ^ shrinkBits j tail = A at tags count degree ⊢
    generalize shrinkBits j tail = S at bits count ⊢
  all_goals
    have lanes : 2 ^ h ≤ max (h * 2 ^ j * 2 ^ h) 1 := by
      rcases Nat.eq_zero_or_pos h with rfl | pos
      · simp
      · exact le_max_of_le_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (by positivity)))
    omega

/-- The initial state of the preparation at `stateAt` is bounded when the base of the root's
cursor, `W + 1`, the field growth and the memory fit and the packing configurations end at or
below `src`: each register is an address below that base, a size of the iteration's arrays, or at
most `W + 1` or the field growth. -/
theorem prepareState_bounded {i t : Params} {extra cfg src r k W w : ℕ}
    {mem : ℕ → ℕ} (configuration : cfg + 28 * (k + 1) ≤ src)
    (width : Fits w (W + 1)) (growth : Fits w T.fieldGrowth)
    (base : Fits w (stateAt T i t src r (k + 1) W).cursor.base) (fit : ∀ a, Fits w (mem a)) :
    (prepareState T extra (stateAt T i t src r (k + 1) W) W cfg src mem).Bounded w := by
  suffices le : ∀ a, (prepareState T extra (stateAt T i t src r (k + 1) W) W cfg src
      mem).regs a ≤ max (stateAt T i t src r (k + 1) W).cursor.base
        (max (W + 1) T.fieldGrowth) from
    ⟨fun a => Fits.of_le (max_lt_iff.mpr ⟨base, max_lt_iff.mpr ⟨width, growth⟩⟩) (le a), fit⟩
  have clog : Nat.clog 2 (T.fieldGrowth + 1) ≤ T.fieldGrowth :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have two := T.depth_le_inputLanes r (k + 1)
  have lanes : laneBits T.port 0 T.degrees ≤ T.inputLanes r (k + 1) := by
    rw [T.inputLanes_eq]
    nlinarith
  have suffix : r ≤ T.inputLanes r (k + 1) := by
    rw [T.inputLanes_eq]
    omega
  have block : 2 ^ laneBits T.port 0 T.degrees ≤ 2 ^ T.inputLanes r (k + 1) :=
    Nat.pow_le_pow_right (by norm_num) lanes
  have divide : divisor T.degrees ≤ 2 ^ T.inputLanes r (k + 1) :=
    (Nat.le_of_dvd (Nat.two_pow_pos _)
      (Dvd.intro_left _ ((T.positions_eq 1 0).symm.trans (one_mul _)))).trans block
  have copies : 1 ≤ T.inputLanes r (k + 1) * 2 ^ T.inputLanes r k :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have guesses : guessRows T.port 0 T.degrees 1 * 8 ≤
      guessSize T r (k + 1) (T.inputLanes r (k + 1)) := by
    have scale := guessRows_scale T.port (T.inputLanes r k) (T.inputLanes r (k + 1)) T.degrees 1
    rw [Nat.mul_one] at scale
    simp only [guessSize, scale]
    nlinarith
  have indices : T.nextBases 1 * Fintype.card D ≤
      indexSize T r (k + 1) (T.inputLanes r (k + 1)) := by
    simp only [indexSize, T.nextBases_eq_mul_one (T.inputLanes r (k + 1))]
    refine le_trans ?_ (Nat.le_add_right _ _)
    calc T.nextBases 1 * Fintype.card D = 1 * (T.nextBases 1 * Fintype.card D) := (one_mul _).symm
      _ ≤ T.inputLanes r (k + 1) * 2 ^ T.inputLanes r k * (T.nextBases 1 * Fintype.card D) :=
        Nat.mul_le_mul_right _ copies
      _ = _ := by ring
  have wide : T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) ≤
      T.inputLanes r (k + 1) * 2 ^ T.degrees.headD T.port * 2 ^ T.inputLanes r (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have lanesPow : 2 ^ T.inputLanes r (k + 1) ≤
      T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [prepareState, writerRegs, PackedFieldStream.Rows.initial,
    PackedFieldStream.Row.initial]
  refine banks_le (fun i => banks_le (r := 18) (s := 5)
      (fun i => banks_le (r := 3) (s := 15) ?_ ?_ i) ?_ i)
    (append_le (append_le ?_ fun _ => Nat.zero_le _) ?_)
  all_goals
    simp only [PackedFieldStream.Rows.controls, Visit.inputs, stateAt, cursor, entryCursor,
      widthBase, rootBase, ForbiddenRows.NativeNextLabels.frontier,
      ForbiddenRows.NativeNextLabels.output, ForbiddenRows.NativeNextLabels.scratchBase,
      ForbiddenRows.NativeNextLabels.labelBase, NativeChildGraph.rawGraph, Fin.forall_fin_succ,
      IsEmpty.forall_iff, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true]
    omega

/-- The root program `code` establishes the incoming graph of the first visit of an iteration of
`k + 1` visits at the root's cursor, provided the guess words at `g` end below the shape grid at
`shapes`, keeps the memory below the shape grid, and leaves a bounded final state when `W` and
the memory fit. -/
private theorem root_exec (ne : T.degrees ≠ []) (r k W w g shapes : ℕ)
    (N : (paddedButterflyLevel (T.inputLanes_two_le ne r (k + 1) (Nat.zero_lt_succ k))
      (2 ^ T.degrees.headD T.port)).Network K) (mem : ℕ → ℕ)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    (grid : ∀ z, Fits w (T.grid.shape z).bound) (width : Fits w W)
    (fit : ∀ a, Fits w (mem a)) :
    let h := T.inputLanes r (k + 1)
    let j := T.degrees.headD T.port
    let c := cursor T.grid.resolution h j shapes g W
    g + guessSize T r (k + 1) h ≤ shapes → Fits w c.base →
    ∃ y, ExecWithin w (code T.grid j)
        (initial T.grid.resolution h j (laneBits T.port (T.inputLanes r k) T.degrees.tail)
          shapes W mem) y (time T.grid.resolution h j) ∧
      Starts T r shapes y.mem c (k + 1) _ N ∧ (∀ a < shapes, y.mem a = mem a) ∧
      y.Bounded w := by
  cases T with
  | mk ds port graph slot₀ slots S resolution power table rate charge portRate portCharge =>
    cases ds with
    | nil => exact absurd rfl ne
    | cons j js =>
      let T : BlockTables K D := ⟨j :: js, port, graph, slot₀, slots, S, resolution, power,
        table, rate, charge, portRate, portCharge⟩
      intro h _ _ lower room
      have guesses : g + bundleCount h j (laneBits port (T.inputLanes r k) js) *
          (3 * quarter (2 ^ j)) * 8 ≤ (cursor S.resolution h j shapes g W).base := by
        have first := shapes_le_cursor S.resolution h j shapes g W
        have rows : g + guessRows port (T.inputLanes r k) (j :: js) h * 8 ≤ shapes :=
          (Nat.add_le_add_left (Nat.le_add_right ..) g).trans lower
        dsimp only [guessRows] at rows
        omega
      obtain ⟨y, run, started, kept⟩ := exec S port (T.inputLanes r k) j js
        (T.inputLanes_two_le ne r (k + 1) (Nat.zero_lt_succ k)) N W shapes g w mem widths grid
        guesses room
      have arcs : 2 ^ h ≤ (cursor S.resolution h j shapes g W).base := by
        have pos : 0 < h := Nat.zero_lt_two.trans_le (T.inputLanes_two_le ne r (k + 1) k.succ_pos)
        have := Nat.le_mul_of_pos_left (2 ^ h) (Nat.mul_pos pos (Nat.two_pow_pos j))
        simp only [cursor, entryCursor, rootBase, ForbiddenRows.NativeNextLabels.frontier,
          ForbiddenRows.NativeNextLabels.scratchBase, ForbiddenRows.NativeNextLabels.labelBase,
          NativeChildGraph.rawGraph]
        omega
      exact ⟨y, run, started, kept, run.bounded (initial_bounded room (room.of_le arcs) width fit)⟩

variable [CommSemiring K] [DecidableEq D]

/-- On every charged bit string `tape` stored at `src`, `program` returns in register `flag` the
iteration decoder's verdict on the candidate that `tape` encodes. It runs within `programTime`,
keeps every address below the packing configurations at `cfg`, and on acceptance leaves
`IterationRetained` at the root's cursor. The incoming network `N` is on the padded butterfly
with widths `paddedButterflyWidth W`, the selector width is positive, and the packing
configurations end at or below `src`. The word size `w` bounds the bit widths of the unpacker
(`width`) and the seed of the packing rows (`seed`), and fits the shape grid, `writerCapacity`,
`tableBound` and the memory. -/
theorem program_exec (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params}
    {extra per : ℕ} {prep : Code .exact (23 + ((14 + extra) + 2))}
    (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (power : 0 < T.grid.power)
    {cfg src r k W w : ℕ}
    (N : (paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
      (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)).Network K)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a) {I : Type}
    {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1)))
      (2 ^ T.degrees.headD T.port) r}
    {M : (idx : I) → (F idx).Network K}
    {paths : (idx : I) → BlockTables.VertexIteration T r (k + 1) _ (F idx)}
    {decoder : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
    (decision : T.IterationDecision v r (k + 1) _ N I F M paths decoder)
    (configuration : cfg + 28 * (k + 1) ≤ src)
    (width : Nat.clog 2 (W + 1) + (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) ≤ w)
    (seed : Fits w ((W + 2) * (T.fieldGrowth + 1) ^ (k + 1)))
    (grid : ∀ z, Fits w (T.grid.shape z).bound)
    (writer : Fits w (writerCapacity T i t (stateAt T i t src r (k + 1) W)))
    (table : Fits w (tableBound T r (stateAt T i t src r (k + 1) W).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T i t src r (k + 1) W).cursor
      (stateAt T i t src r (k + 1) W).raw))
    (tape : BitString (guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W))
    (mem : ℕ → ℕ) (fit : ∀ a, Fits w (mem a))
    (bits : ∀ q, mem (src + q.val) = (tape q).toNat) :
    let candidate := ((iterationBits T e T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W).symm
      tape).val
    ∃ y, ExecWithin w (program T e prep shrink) (programInitial T i t extra cfg src r k W mem) y
        (programTime T i t per src r k W) ∧
      y.regs (flag T i t extra) = (decoder.read candidate).isSome.toNat ∧
      (∀ a < cfg, y.mem a = mem a) ∧
      ∀ idx, decoder.read candidate = some idx →
        IterationRetained T v r y.mem (paths idx) N (M idx)
          (stateAt T i t src r (k + 1) W).cursor := by
  intro candidate
  let s := stateAt T i t src r (k + 1) W
  have literal : src + guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W ≤
      s.address := le_rfl
  have rowsEnd : s.address + rowSize T i t * s.remaining ≤ s.cursor.guesses := le_rfl
  have rowsEnd' : s.address + rowSize T i t * (k + 1) ≤ s.cursor.guesses := le_rfl
  have guessEnd : s.cursor.guesses + guessSize T r (k + 1) (T.inputLanes r (k + 1)) ≤ s.raw :=
    le_rfl
  have indexEnd : s.raw + indexSize T r (k + 1) (T.inputLanes r (k + 1)) ≤ s.shapes :=
    le_rfl
  have depth : s.remaining = k + 1 := rfl
  have allocated : s.shapes ≤ s.cursor.base := shapes_le_cursor ..
  have base : Fits w s.cursor.base := base_fits T table
  have room : Fits w s.shapes := base.of_le allocated
  have roots := tables T.grid.resolution s.n (T.degrees.headD T.port) s.shapes s.cursor.guesses W
    (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))
  have stage : W + 2 ≤ (W + 2) * (T.fieldGrowth + 1) ^ (k + 1) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have growth : T.fieldGrowth + 1 ≤ (W + 2) * (T.fieldGrowth + 1) ^ (k + 1) :=
    ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨a, rootRun, started, keepRoot, rootFit⟩ := root_exec T v.degrees_ne_nil r k W w
    s.cursor.guesses s.shapes N mem widths grid (seed.of_le ((Nat.le_add_right W 2).trans stage))
    fit (Nat.le_add_right ..) base
  obtain ⟨p, prepRun, pack, rows, kept⟩ := generate s W cfg src a.mem w
    ⟨configuration, le_rfl, le_rfl, le_rfl⟩ seed room writer
  have below (z : ℕ) (hc : z < cfg ∨ cfg + 28 * s.remaining ≤ z) (hz : z < s.address) :
      p.mem z = mem z := by
    rw [kept z hc (.inl hz), keepRoot z (by omega)]
  obtain ⟨z, chargedRun, verdict, chargedFrame, retained⟩ :=
    charged_exec_retained T v e machine decision s.cursor s.shapes w s.shapes s.raw s.address
      cfg src tape p.mem (prepRun.bounded
        (prepareState_bounded T configuration
        (seed.of_le ((Nat.le_succ _).trans stage)) (seed.of_le ((Nat.le_succ _).trans growth)) base
        rootFit.2)).2
      (seed.of_le (Nat.one_le_iff_ne_zero.mpr (by positivity))) pack
      (fun q => (below _ (.inr (by omega)) (by
        have := q.isLt
        omega)).trans (bits q))
      (fun _ => width)
      (by omega) (by omega) guessEnd room
      (schedule_of_rows T v.degrees_ne_nil power (by omega) (by omega) indexEnd allocated table
        rows)
      rowsEnd (started.of_frame (fun z hz => kept z (.inr (by omega)) (.inr (by omega))) roots)
      (roots.mono fun z hz => ⟨.inr (by omega), .inr (by omega)⟩)
  obtain ⟨body, bodyRun, rfl⟩ := ExecWithin.followedBy
    (u := ⟨((RegisterLoop.initial (r := 28) cfg (k + 1) a.mem).banks
      (RegisterLoop.Decision.initial (r := rowSize T i t) s.address (k + 1) a.mem).regs).regs,
      _⟩) prepRun chargedRun rfl
  obtain ⟨y, run, rfl⟩ := ExecWithin.followedBy
    (u := ⟨((prepareState T extra s W cfg src mem).banks
      ((RegisterLoop.initial (r := 28) cfg (k + 1) mem).banks
        (RegisterLoop.Decision.initial (r := rowSize T i t) s.address (k + 1) mem).regs).regs).regs,
      _⟩) rootRun bodyRun rfl
  simp only [Data.comap_regs, Data.comap_mem] at verdict chargedFrame retained
  refine ⟨y, run, verdict, fun z hz => ?_, retained⟩
  rw [chargedFrame z (by omega) (.inl (by omega)) (.inl (by omega)), below z (.inl hz) (by omega)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot
