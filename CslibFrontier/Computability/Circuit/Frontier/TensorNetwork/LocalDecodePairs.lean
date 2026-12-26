/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeBlockKeys
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeDeps

/-!
# Halo values and matching bundles of a selected iteration

A selected iteration (`NativeOwnerSchedule.SelectedBlocks`) reads halo quantities
(`BlockTables.HaloQuantity`): the words of its tape, and the widths of numbered arcs at the
stages of its blocks. A stage is a pair `(b, s)`, the level after `s` shrinking steps of block
`b`; stage `(b + 1, 0)` is the level after the refresh of block `b`. This file gives the values
of these quantities in a selection, and the values of the quantities of the first block.

The bundle of a selected iteration at a terminal position
(`NativeOwnerSchedule.SelectedBlocks.bundle`) is the bundle of the remaining blocks, followed by
the bundles of the first block at the owners below. Two selections of one iteration have
matching bundles: the same skeleton, and the same address and owner orders.

The two halves serve one argument: a program compiled from the bundle of one selection is
sound for another selection of the same iteration. The matching bundles align the leaves of the
two selections, and the values are what the leaves of the other selection read.

## Main definitions

* `NativeOwnerSchedule.SelectedBlocks.widthAt`: the width of a numbered arc at a stage.
* `NativeOwnerSchedule.SelectedBlocks.value`: the value of a halo quantity in a selection.

## Main results

* `NativeOwnerSchedule.SelectedBlocks.value_shrinkQuantity`,
  `NativeOwnerSchedule.SelectedBlocks.value_refreshWord`: the values of the quantities of the
  first block are those of its shrinking summand and of its refresh.
* `NativeOwnerSchedule.SelectedBlocks.bundle_match`: two selections of one iteration have
  matching bundles at every terminal position, in any banks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables PlacementTable.NativeBlock

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ}

/-! ### Values of a selected iteration -/

/-- **The width of the arc numbered `a` at stage `(b, s)`** of a selected iteration, `0` past
the last stage. -/
@[expose] noncomputable def widthAt : {k n : ℕ} →
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r k)} →
    {F : Level (B.outputBases k n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r k A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r k n} → SelectedBlocks valid r history input output tape →
    ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, _, _, .nil N _, b, s, a => if b = 0 ∧ s = 0 then widthNum N a else 0
  | _ + 1, _, _, _, _, _, _, _, .cons _ _ shrinking _, 0, s, a => shrinking.widthAt s a
  | _ + 1, _, _, _, _, _, _, _, .cons _ _ _ later, b + 1, s, a => widthAt later b s a

variable (e : D ≃ Fin (Fintype.card D)) {k n : ℕ}
  {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {F : Level (B.outputBases k n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r k A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r k n}

/-- **The value of a halo quantity** in a selected iteration: the word of its tape, or the width
at the stage. -/
@[expose] noncomputable def value (sel : SelectedBlocks valid r history input output tape) :
    B.HaloQuantity r k n → ℕ
  | .word q => tapeWord e tape q
  | .width b s a => sel.widthAt b s a

/-- At stage `(0, 0)`, the widths are those of the input. -/
theorem widthAt_zero_zero (sel : SelectedBlocks valid r history input output tape) (a : ℕ) :
    sel.widthAt 0 0 a = widthNum input a := by
  cases sel with
  | nil N tape => exact ite_eq_left ⟨rfl, rfl⟩
  | cons choice words shrinking later => exact shrinking.widthAt_zero a

section Cons

variable {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) (2 ^ B.degrees.headD B.port) r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F}
  {input : L.Network K} {mid : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r (k + 1) n}
  (choice : B.BlockSelection valid block input mid)
  (words : choice.words B = tape.1)
  (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k)
    block.shrinking input choice.middle choice.tape)
  (later : SelectedBlocks valid r rest mid output tape.2)

/-- A quantity of the shrinking summand of the first block has its value there. -/
theorem value_shrinkQuantity
    (p : ShrinkVertexHistory.StageQuantity B.port (B.inputLanes r k) B.degrees n) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (shrinkQuantity B p) = shrinking.stageValue p := by
  rcases p with p | ⟨i, c⟩
  · rfl
  · change visitOrder B e _ n tape.1 (shrinkWord B _ n i c) = choice.tape i c
    rw [visitOrder_shrinkWord, ← words]
    rfl

/-- A refresh word of the first block has the raw refresh index of its selection. -/
theorem value_refreshWord (y : Fin (beforeRefresh B.degrees n) × BitString (B.inputLanes r k))
    (p : Fin (2 ^ B.port)) (d : D) :
    (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
      (.word (Sum.inl (refreshWord B e (B.inputLanes r k) n y p d))) =
      (choice.words B).2 y (p, d) := by
  change visitOrder B e _ n tape.1 (refreshWord B e _ n y p d) = _
  rw [visitOrder_refreshWord, ← words]

end Cons

/-! ### Matching bundles -/

variable {m : ℕ} {scalar : Fin m → K} {t : ℕ}
  {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r t A F} {input input' : A.Network K}
  {output output' : F.Network K} {tape tape' : B.IterationTape r t n}

/-- **Two selections of one iteration have matching bundles** at every terminal position, in any
banks. -/
theorem bundle_match (orders : StageOrders)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (ord : AddrOrder old)
    (v : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared old).ScalarBank v scalar)
    (bank' : (sel'.prepared old).ScalarBank v scalar) :
    Bundle.Match (sel.bundle orders old ord v bank) (sel'.bundle orders old ord v bank') := by
  induction sel with
  | nil => cases sel' with | nil => exact Bundle.Match.identity _ _ _ _ _ _ _
  | @cons k n L A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with | cons choice' words' shrinking' later' =>
    exact Bundle.Match.append _ _ (ih later' _ _ v bank.upper bank'.upper) fun w =>
      BlockSelection.bundle_match orders choice choice' shrinking shrinking' old ord w.val _ _

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
