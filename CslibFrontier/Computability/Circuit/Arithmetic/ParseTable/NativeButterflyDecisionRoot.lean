/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRoot
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid

/-!
# The root of the native butterfly decision

The first visit of the native decision starts on the padded cyclic butterfly
(`BinaryLane.paddedButterflyLevel`). Before it, a fixed program installs everything that visit
reads: the shape grid of the shrinking stages, the width and route arrays of the butterfly,
written by `BinaryLane.ButterflyRoot.code`, and the graph and owner labels of the first
shrinking step, computed from the route array as after an accepted decision
(`BinaryLane.ForbiddenRows.NativeNextLabels.link_exec`). Its registers and its step count
depend only on the public dimensions.

## Main definitions

* `BinaryLane.ButterflyRoot.rootBase`, `BinaryLane.ButterflyRoot.rootInitial`,
  `BinaryLane.ButterflyRoot.rootTime`: the graph address, the registers and the step budget of
  the butterfly writer followed by the graph and label passes.
* `BinaryLane.ButterflyRoot.DecisionRoot.widthBase` and
  `BinaryLane.ButterflyRoot.DecisionRoot.cursor`: the width array after the shape grid, and the
  cursor of the first visit.
* `BinaryLane.ButterflyRoot.DecisionRoot.code`, `BinaryLane.ButterflyRoot.DecisionRoot.initial`,
  `BinaryLane.ButterflyRoot.DecisionRoot.time`: the shape grid followed by the root program.

## Main results

* `BinaryLane.ButterflyRoot.DecisionRoot.exec`: within `DecisionRoot.time` steps the root
  program establishes `NativeDecidingGraph.Block.Root` for the padded butterfly with given
  widths at the cursor `DecisionRoot.cursor`, and keeps the memory below the shape grid.
* `BinaryLane.ButterflyRoot.DecisionRoot.tables`: the arrays read at the start of the first
  visit lie at or above the shape grid.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §14.3,
  proof of Theorem 14.1(2), “Choosing the shared bits” (p. 62)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep ForbiddenRows PlacementTable NativeBlock

/-- The start of the graph arrays. They follow the width array at `wb` and the route array,
each with one word per arc of the butterfly with `h` cursors, degree `d` and `2 ^ h` lanes. -/
@[expose] def rootBase (h d wb : ℕ) := wb + h * d * 2 ^ h + h * d * 2 ^ h

/-- The registers of the butterfly writer with port width `W`, the width array at `wb` and
the route array after it, followed by the registers of the graph and label passes over that
route array, with the graph at `rootBase h (2 ^ j) wb`. -/
@[expose] def rootInitial (h j r W wb : ℕ) (mem : ℕ → ℕ) :=
  let rb := wb + h * 2 ^ j * 2 ^ h
  (initial h (2 ^ j) W wb rb mem).banks
    (NativeNextLabels.routeRegs (NativeChildGraph.rawGraph (rootBase h (2 ^ j) wb) (h * 2 ^ j))
      h j r rb)

/-- The step budget of the butterfly writer plus that of the graph and label passes. -/
@[expose] def rootTime (h j : ℕ) :=
  (26 * (h * 2 ^ j * 2 ^ h) + 2) + NativeNextLabels.linkTime h j

namespace DecisionRoot

variable {K : Type}

/-- The width array starts after the shape grid at `shapes`, which has `(R + 1) * (R + 1)` words
for the resolution `R`. -/
@[expose] def widthBase (R shapes : ℕ) := shapes + (R + 1) * (R + 1)

/-- The cursor of the first visit: the graph and label arrays of the root program, the width
array, the guesses at `g` and the width bound `W`. -/
@[expose] def cursor (R h j shapes g W : ℕ) :=
  entryCursor h j (rootBase h (2 ^ j) (widthBase R shapes)) (widthBase R shapes) g W

/-- Install the shape grid, then write the butterfly and initialize its graph and labels. -/
def code (S : ShrinkGrid K) (j : ℕ) := Code.followedBy
  (NativeShapeGrid.code (fun z => (S.shape z).bound))
  (ButterflyRoot.code.followedBy (NativeRoutedBase.code.followedBy (NativeNextLabels.code j)))

/-- The registers of `code` with the shape grid of resolution `R` at `shapes`. -/
@[expose] def initial (R h j tail shapes W : ℕ) (mem : ℕ → ℕ) :=
  Data.banks (NativeShapeGrid.initial shapes mem)
    (rootInitial h j tail W (widthBase R shapes) mem).regs

/-- The step budget of `code` for a shape grid of resolution `R`. -/
@[expose] def time (R h j : ℕ) :=
  3 * ((R + 1) * (R + 1)) + 1 + rootTime h j

open NativeDecidingGraph.Block in
/-- Every address of the arrays that the first visit reads is at least `shapes`, the start of
the shape grid. -/
theorem tables (R h j shapes g W degree bits : ℕ) :
    RootTables (shapes ≤ ·) (cursor R h j shapes g W) shapes h degree bits R := by
  constructor <;> intros <;>
    (try dsimp only [cursor, widthBase, rootBase, entryCursor, NativeChildGraph.rawGraph,
      NativeNextLabels.output, NativeNextLabels.labelBase, Arrays.toTables]) <;> omega

/-- After the shape grid, the root program writes the widths of the butterfly at `wb` and
installs the graph and labels of a first shrinking step. The memory below `wb` is kept. -/
private theorem entry_exec {port suffix j w : ℕ} {js : List ℕ}
    (hh : 2 ≤ laneBits port suffix (j :: js)) (W wb : ℕ) (mem : ℕ → ℕ) :
    let h := laneBits port suffix (j :: js)
    let tail := laneBits port suffix js
    let base := rootBase h (2 ^ j) wb
    let labels := (NativeChildGraph.rawGraph base (h * 2 ^ j)).inverse + h * 2 ^ j
    Fits w (NativeNextLabels.frontier h j labels) →
    ∃ (y : Data (17 + (14 + 50))) (out : ℕ) (F : Level (h * 2 ^ tagBits (2 ^ j)) out tail)
      (source : ShrinkVertexStep (paddedButterflyLevel hh (2 ^ j)) F),
      ExecWithin w (ButterflyRoot.code.followedBy
        (NativeRoutedBase.code.followedBy (NativeNextLabels.code j)))
        (rootInitial h j tail W wb mem) y (rootTime h j) ∧
      (NativeNextLabels.output (NativeChildGraph.rawGraph base (h * 2 ^ j)) h j
        labels).toTables.Allocated h (2 ^ j) (NativeNextLabels.frontier h j labels) ∧
      (NativeNextLabels.output (NativeChildGraph.rawGraph base (h * 2 ^ j)) h j
        labels).toTables.Holds source y.mem ∧
      (∀ a : Arc h (2 ^ j) h, y.mem (wb + (arcNumber _ _ _ a).val) = paddedButterflyWidth W a) ∧
      ∀ a < wb, y.mem a = mem a := by
  intro h tail base labels room
  let rb := wb + h * 2 ^ j * 2 ^ h
  let G := NativeChildGraph.rawGraph base (h * 2 ^ j)
  have lim : base ≤ NativeNextLabels.frontier h j labels := by
    change base ≤ (base + h * 2 ^ j + h * 2 ^ j + h * 2 ^ j) + 2 * (h * 2 ^ j) +
      h + h + length (2 ^ j)
    omega
  obtain ⟨b, scan, values, routes, early⟩ := ButterflyRoot.exec hh (2 ^ j) W wb rb mem
    (le_refl _) (room.of_le lim)
  obtain ⟨F, ⟨source⟩⟩ := NativeDecidingGraph.Block.source_exists (out := 2 ^ js.headD port)
    (r := tail) (paddedButterflyLevel hh (2 ^ j))
  obtain ⟨u, link, saved, allocated, held, _⟩ := NativeNextLabels.link_exec source G b.mem
    (rb := rb) (fun a => by rw [← Level.arcNumber_zero]; exact routes _) (le_refl _)
    (le_refl _) (le_refl _) room
  obtain ⟨y, run, view⟩ := scan.followedBy link rfl
  have same : y.mem = u.mem := congrArg Data.mem view
  refine ⟨y, _, F, source, run, allocated, same ▸ held, fun a => ?_, fun a ha => ?_⟩
  · have lt : wb + (arcNumber _ _ _ a).val < G.targets :=
      (Nat.add_lt_add_left (arcNumber _ _ _ a).isLt wb).trans_le (Nat.le_add_right ..)
    exact (congrFun same _).trans ((saved _ lt).trans (values a))
  · exact (congrFun same a).trans ((saved a (ha.trans_le
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans (early a ha))

/-- The root program establishes `Root` at the cursor `cursor S.resolution h j shapes g W` for a
network `N` on the padded butterfly whose widths are `paddedButterflyWidth W`: the shape grid
at `shapes`, the widths after it, and the graph and owner labels of a first shrinking step.
The guess words of that step at `g` must end below the cursor base. The memory below `shapes`
is kept. -/
theorem exec (S : ShrinkGrid K) (port suffix j : ℕ) (js : List ℕ)
    (hh : 2 ≤ laneBits port suffix (j :: js))
    (N : (paddedButterflyLevel hh (2 ^ j)).Network K) (W shapes g w : ℕ) (mem : ℕ → ℕ)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    (gridFits : ∀ z, Fits w (S.shape z).bound) :
    let h := laneBits port suffix (j :: js)
    let tail := laneBits port suffix js
    let c := cursor S.resolution h j shapes g W
    g + bundleCount h j tail * (3 * quarter (2 ^ j)) * 8 ≤ c.base → Fits w c.base →
    ∃ y, ExecWithin w (code S j) (initial S.resolution h j tail shapes W mem) y
      (time S.resolution h j) ∧
      NativeDecidingGraph.Block.Root S c shapes port suffix h y.mem (j :: js)
        (paddedButterflyLevel hh (2 ^ j)) N ∧ ∀ a < shapes, y.mem a = mem a := by
  intro h tail c guesses room
  let wb := widthBase S.resolution shapes
  have wbBase : wb ≤ rootBase h (2 ^ j) wb := by dsimp only [rootBase]; omega
  have cursorAt := entryCursor_allocated h j _ wb g W wbBase
  obtain ⟨a, grid, installed, outside⟩ := NativeShapeGrid.exec (fun z => (S.shape z).bound)
    shapes mem (room.of_le cursorAt.widths) gridFits
  obtain ⟨u, _, F, source, body, allocated, held, values, saved⟩ :=
    entry_exec hh W wb a.mem room
  obtain ⟨y, run, view⟩ := grid.followedBy body rfl
  have same : y.mem = u.mem := congrArg Data.mem view
  refine ⟨y, run, ⟨_, F, source, allocated, same ▸ held,
    (Nat.le_add_right ..).trans cursorAt.targets, fun e => ?_,
    fun e => (widths e).trans_le (paddedButterflyWidth_le W e), guesses, cursorAt.widths,
    installed.of_frame le_rfl fun b hb => (congrFun same b).trans (saved b hb)⟩, fun z hz => ?_⟩
  · exact (congrFun same _).trans ((values e).trans (widths e).symm)
  · exact (congrFun same z).trans ((saved z (hz.trans_le (Nat.le_add_right ..))).trans
      (outside z (.inl hz)))

end DecisionRoot

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
