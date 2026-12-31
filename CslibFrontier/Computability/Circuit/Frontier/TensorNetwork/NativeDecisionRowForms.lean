/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionVisit
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartAddressForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeInteriorForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePortForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalAdmissionForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkForms

/-!
# Layout expressions for the rows of a weighted iteration

A weighted iteration runs each visit in one register row, `NativeDecidingGraph.Block.rowState`.
The row of a visit depends only on the fourteen public registers `NativeBlock.Visit.inputs` of
the row writer: the base count, the countdown, the shape table, the cursor, the next refresh
index, the row address and the terminal suffix. This file shows that every word of such a row is
a layout expression in those fourteen registers. That is the premise under which
`NativeBlock.Visit.write_linked` and `LayoutExpression.Bank.write_counted` give a fixed program
writing the row.

The registers of a visit are the banks of its levels, then the refresh admission and the writer
of the refreshed network. The child bank of a terminal level is an expression in the volume in its
lanes, the lane span, the graph addresses and the cursor base, and
`NativeBlock.RegisterForms.interiorBank` extends it to an interior level. The refresh banks are
`NativeBlock.RegisterForms.terminalAdmissionBank` and `NativeBlock.RegisterForms.portBank`. A
linked row adds the banks of the graph link into the next block,
`NativeBlock.RegisterForms.routeBank`.

## Main definitions

* `NativeDecidingGraph.Block.visitWords`: the row of a visit, as a function of the row writer's
  registers: the linked row at the visit's depth, or the last row.

## Main results

* `NativeDecidingGraph.Block.laneSpan`, `NativeDecidingGraph.Block.shrinkSpan`: the lane span of
  a block, and of one shrink, is a fixed multiple of the span of its suffix.
* `NativeDecidingGraph.Block.initialState_forms`: the registers of a visit are words of any
  `WordModule R A` closed under addition, once its base count, its volume in the suffix lanes and
  its other inputs are words of `A`.
* `NativeDecidingGraph.Block.visit_forms`: every word of `visitWords` is a layout expression in
  `NativeBlock.Visit.inputs`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock RegisterForms LayoutExpression

section Forms

variable {α σ : Type*} [SetLike σ (α → ℕ)] {R : Subsemiring (α → ℕ)} {A : σ}

/-- The lane span of a block with remaining degrees `js` is a fixed multiple of the span of
its `r` suffix bits. -/
theorem laneSpan [WordModule R A] (port : ℕ) (js : List ℕ) {r : α → ℕ}
    (hr : Word A fun x => 2 ^ r x) :
    Word A fun x => 2 ^ laneBits port (r x) js := by
  rw [show (fun x => 2 ^ laneBits port (r x) js) = fun x => 2 ^ laneBits port 0 js * 2 ^ r x from
    funext fun _ => by rw [laneBits_eq, pow_add]]
  exact (Word.literal _).mul_left hr

/-- One shrink by degree `2 ^ next` multiplies the lane span by a fixed factor. -/
theorem shrinkSpan [WordModule R A] (next : ℕ) {tail : α → ℕ}
    (ht : Word A fun x => 2 ^ tail x) :
    Word A fun x => 2 ^ shrinkBits next (tail x) := by
  simp only [shrinkBits, pow_add]
  exact (Word.literal _).mul_left ((Word.literal _).mul_left ((Word.literal _).mul_left ht))

/-- A fixed multiple of the volume `n * 2 ^ r` is a word. -/
private theorem volume_mul [WordModule R A] {n r f : α → ℕ} (hv : Word A fun x => n x * 2 ^ r x)
    (k : ℕ) (hf : ∀ x, f x = n x * 2 ^ r x * k) : Word A f := by
  rw [funext hf]
  exact hv.mul_right (Word.literal k)

/-- The child bank of a terminal level, both dart passes and both scatters, is an expression in
the volume `n * 2 ^ r`, the lane span, the graph addresses and the cursor base. -/
private theorem terminalChild [AddMemClass σ (α → ℕ)] [WordModule R A]
    (k₁ k₂ j out : ℕ) (flag : Bool) {G : α → Tables}
    {n r base : α → ℕ} (hg : GraphData (A := A) G) (hv : Word A fun x => n x * 2 ^ r x)
    (lanes : Word A fun x => 2 ^ r x) (hb : Word A base) :
    Columns A fun x =>
      NativeTerminalChild.arenaRegs k₁ k₂ (n x) j (r x) out (base x) (G x) flag := by
  have a := arenaData j out (n := n) (r := r) hv hb
  have count : Word A _ := a.count
  have widths : Word A _ := a.widths
  have routes : Word A _ := a.routes
  have slots : Word A _ := a.slots
  have v : Word A fun x => n x * 2 ^ tagBits (2 ^ j) * 2 ^ r x :=
    volume_mul hv _ fun _ => Nat.mul_right_comm ..
  have src := (dartAddresses a.ranks v count).2
  have second := src.add count
  have dst := (dartAddresses second v count).2
  have field := slots.add (Word.literal 5)
  dsimp only [NativeTerminalChild.arenaRegs, Data.banks]
  refine Columns.append (Columns.append ?_ ?_) (Columns.append ?_ ?_)
  · exact dartBank k₁ j out flag (fun _ _ => 0) hg hv lanes v count slots a.desc a.ranks
  · exact dartBank k₂ j out flag (fun _ _ => 0) hg hv lanes v count slots a.desc second
  all_goals
    dsimp only [StridedScatter.initial]
    repeat' first | assumption | apply Word.literal | apply Columns.constant | apply Columns.cons

/-- The arguments of one slot orientation are expressions in the volume `n * 2 ^ r` and the three
table addresses. -/
private theorem slotBank [AddMemClass σ (α → ℕ)] [WordModule R A]
    (j out : ℕ) (first : Bool) {n r wb table dst : α → ℕ}
    (hv : Word A fun x => n x * 2 ^ r x) (hw : Word A wb) (ht : Word A table)
    (hd : Word A dst) :
    Columns A fun x =>
      NativeSlotTable.arguments (n x) j (r x) out first (wb x) (table x) (dst x) := by
  have m : Word A fun x => bundleCount (n x) j (r x) * (3 * quarter (2 ^ j)) :=
    volume_mul hv (2 ^ j * 2 ^ tagBits (2 ^ j) * (3 * quarter (2 ^ j))) fun _ => by ring
  have v : Word A fun x => n x * 2 ^ tagBits (2 ^ j) * 2 ^ r x :=
    volume_mul hv _ fun _ => Nat.mul_right_comm ..
  intro i
  by_cases inside : i.val - 29 < 9
  · simp only [NativeSlotTable.arguments, inside, ↓reduceDIte]
    generalize (⟨i.val - 29, inside⟩ : Fin 9) = col
    fin_cases col <;> first
      | exact Word.literal _
      | exact (m.mul_right (Word.literal _)).add (v.mul_right (Word.literal _))
      | exact m.mul_right (Word.literal _)
      | exact ht.add (Word.literal _)
      | exact hw
      | exact ht
      | exact hd
  · simp only [NativeSlotTable.arguments, inside, ↓reduceDIte]
    exact Word.literal _

/-- The deciding bank of a level, before its child banks. It reads every address of the cursor
but the width cap. -/
private theorem prefix_forms [AddMemClass σ (α → ℕ)] [WordModule R A]
    {K : Type} (S : ShrinkGrid K) (k j out : ℕ) {c : α → Cursor}
    {n r shapes : α → ℕ} (hg : GraphData (A := A) fun x => (c x).graph)
    (hb : Word A fun x => (c x).base) (hw : Word A fun x => (c x).widths)
    (hq : Word A fun x => (c x).guesses) (hv : Word A fun x => n x * 2 ^ r x)
    (lanes : Word A fun x => 2 ^ r x) (hs : Word A shapes) :
    Columns A fun x => (initial k S (c x) (n x) j (r x) out (shapes x) (fun _ => 0)).regs := by
  have a := arenaData j out (n := n) (r := r) hv hb
  have motifs : Word A _ := a.motifs
  have wb := Word.add a.desc (motifs.mul_right (Word.literal 4))
  have table := wb.add (motifs.mul_right (Word.literal 8))
  have m : Word A fun x => bundleCount (n x) j (r x) * (3 * quarter (2 ^ j)) :=
    volume_mul hv (2 ^ j * 2 ^ tagBits (2 ^ j) * (3 * quarter (2 ^ j))) fun _ => by ring
  dsimp only [initial, NativeDecidingSlots.start, NativeSelectedSlots.initial, Data.banks]
  refine Columns.append (graphAdmissionBank S k j out (fun _ _ => 0) hg hv lanes hb hw hq hs)
    (Columns.append (Columns.append (Columns.append ?_ ?_) ?_)
      (Columns.append (a := 39) (b := 39) ?_ ?_))
  · exact Columns.constant _
  · exact Columns.cons wb (Columns.cons m (Columns.constant _))
  · exact Columns.cons table (Columns.constant _)
  all_goals exact slotBank j out _ hv wb table a.slots

/-- The banks of all levels of a block are expressions in the node count, the span of the suffix
lanes, the volume in those lanes, the shape table and the cursor. -/
private theorem args_forms [AddMemClass σ (α → ℕ)] [WordModule R A]
    {K : Type} (S : ShrinkGrid K) (i t : Params) (port : ℕ)
    (js : List ℕ) (j : ℕ) {c : α → Cursor} {n suffix shapes : α → ℕ}
    (hc : CursorData (A := A) c) (hn : Word A n) (hv : Word A fun x => n x * 2 ^ suffix x)
    (lanes : Word A fun x => 2 ^ suffix x) (hs : Word A shapes) :
    Columns A fun x => args S i t port (suffix x) (shapes x) js (n x) j (c x) := by
  induction js generalizing c n j with
  | nil =>
    have span : Word A fun x => 2 ^ (port + suffix x) := by
      simp only [pow_add]
      exact (Word.literal _).mul_left lanes
    have volume : Word A fun x => n x * 2 ^ (port + suffix x) :=
      volume_mul hv (2 ^ port) fun _ => by
        rw [pow_add]
        ring
    have bank (flag : Bool) := terminalChild t.left t.right j (2 ^ port) flag hc.graph volume span
      hc.base
    simp only [args, Terminal.state, Data.banks]
    exact Columns.append
      (prefix_forms S t.k j _ hc.graph hc.base hc.widths hc.guesses volume span hs)
      (Columns.append (bank false) (bank true))
  | cons next js ih =>
    have span := shrinkSpan next (laneSpan port js lanes)
    have volume : Word A fun x => n x * 2 ^ shrinkBits next (laneBits port (suffix x) js) :=
      volume_mul hv (2 ^ shrinkBits next (laneBits port 0 js)) fun x => by
        rw [laneBits_eq port (suffix x)]
        simp only [shrinkBits, pow_add]
        ring
    have adv := advanceData S.fieldFactor j next hn volume hc.base hc.guesses hc.widthBound
    have bank (flag : Bool) := interiorBank i.left i.right j next (fun x => (c x).graph)
      (fun _ => flag) (hn.mul_right (Word.literal _))
      (terminalChild i.left i.right j (2 ^ next) flag hc.graph volume span hc.base)
    simp only [args, Interior.state, Data.banks]
    exact Columns.append (Columns.append
      (prefix_forms S i.k j _ hc.graph hc.base hc.widths hc.guesses volume span hs)
      (Columns.append (bank false) (bank true))) (ih next adv (hn.mul_right (Word.literal _))
        (volume_mul hv (2 ^ tagBits (2 ^ j)) fun _ => Nat.mul_right_comm ..))

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The registers of a visit with empty memory are expressions in the frame's base count, span of
the suffix lanes, volume in those lanes, refresh index, shape table and cursor. -/
theorem initialState_forms [AddMemClass σ (α → ℕ)] [WordModule R A]
    (i t : Params) {f : α → FrameLayout}
    (n : Word A fun x => (f x).n) (volume : Word A fun x => (f x).n * 2 ^ (f x).suffix)
    (lanes : Word A fun x => 2 ^ (f x).suffix)
    (raw : Word A fun x => (f x).raw) (shapes : Word A fun x => (f x).shapes)
    (c : CursorData (A := A) fun x => (f x).cursor) :
    Columns A fun x => (initialState T i t (f x) (fun _ => 0)).regs := by
  obtain ⟨-, regions, arena⟩ := finalArenaData T.port (T.degrees.headD T.port) T.degrees.tail n
    volume c.base
  have limit : Word A fun x => middleBound T (f x) := by
    dsimp only [middleBound]
    exact (Word.literal _).mul_left (c.widthBound.add (Word.literal 1))
  dsimp only [initialState, Data.banks]
  refine Columns.append (Columns.append (args_forms T.grid i t T.port T.degrees.tail
    (T.degrees.headD T.port) c n volume lanes shapes) ?_) ?_
  · exact terminalAdmissionBank T.port (T.degrees.headD T.port) T.degrees.tail T.resolution
      T.power (2 ^ T.degrees.headD T.port) T.portCharge (Fintype.card D) T.portRate
      (fun _ _ => 0) n volume lanes c.base limit raw
  · exact portBank T.port (2 ^ T.degrees.headD T.port) (Fintype.card D) T.resolution T.power
      (T.slots (.inl ())).val (fun _ _ => 0) regions lanes arena.widths
      arena.routes raw

end Forms

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The lanes after the block of a visit followed by `k s` further visits. -/
private theorem inputLanes_forms (k : Visit.State → ℕ) (h : Scalar Visit.inputs k) :
    Scalar Visit.inputs fun s => T.inputLanes s.suffix (k s) := by
  simp_rw [BlockTables.inputLanes_eq]
  exact (h.mul (Scalar.literal _)).add (Scalar.input 13)

/-- The row of a visit, from the registers `Visit.inputs s` of the row writer. With `link` it is
the row of a visit followed by `s.remaining + 1` further visits, whose link banks hold the
arguments of the graph link into the next block. Without `link` it is the last row, whose link
banks are zero. -/
@[expose] def visitWords (i t : Params) (link : Bool) (s : Visit.State) :
    Fin (rowSize T i t) → ℕ :=
  if link then (rowState T i t (Visit.layout T s (s.remaining + 1))
    (some (T.inputLanes s.suffix s.remaining)) (fun _ => 0)).regs
  else (rowState T i t (Visit.layout T s 0) none (fun _ => 0)).regs

/-- Every word of a linked or last row is a layout expression in the fourteen registers of the
row writer. -/
theorem visit_forms (i t : Params) (link : Bool) : Bank Visit.inputs (visitWords T i t link) := by
  have read (j : Fin 14) := Scalar.input (env := Visit.inputs) j
  have n : Scalar Visit.inputs Visit.State.n := read 0
  have c : CursorData (A := scalars Visit.inputs) Visit.State.cursor :=
    ⟨⟨read 7, read 8, read 9, read 10⟩, read 3, read 4, read 5, read 6⟩
  have core (h : Visit.State → ℕ) (hs : Scalar Visit.inputs h) : Bank Visit.inputs
      fun s => (initialState T i t (Visit.layout T s (h s)) (fun _ => 0)).regs :=
    initialState_forms (A := scalars Visit.inputs) (f := fun s => Visit.layout T s (h s)) T i t n
      (n.mul (inputLanes_forms T h hs).pow2) (inputLanes_forms T h hs).pow2 (read 11) (read 2) c
  unfold visitWords
  cases link with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, rowState, Data.banks]
    exact Bank.append (core _ (Scalar.literal 0)) (Bank.constant _)
  | true =>
    simp only [↓reduceIte, rowState, Data.banks]
    let f (s : Visit.State) := Visit.layout T s (s.remaining + 1)
    have suffix : Scalar Visit.inputs fun s => (f s).suffix :=
      inputLanes_forms T _ ((read 1).add (Scalar.literal 1))
    obtain ⟨-, work, -, -⟩ := linkedData (A := scalars Visit.inputs) T.port
      (T.degrees.headD T.port) (T.degrees.headD T.port) (Fintype.card D) T.degrees.tail
      (fun s => (f s).raw) n (n.mul suffix.pow2) (read 3)
    have next : Scalar Visit.inputs fun s => T.nextBases s.n := by
      rw [show (fun s : Visit.State => T.nextBases s.n) = fun s => s.n * T.nextBases 1 from
        funext fun s => T.nextBases_eq_mul_one s.n]
      exact n.mul (Scalar.literal _)
    have tail := laneSpan (A := scalars Visit.inputs) T.port T.degrees.tail
      (inputLanes_forms T Visit.State.remaining (read 1)).pow2
    have darts := next.mul (Scalar.literal (2 ^ T.degrees.headD T.port))
    have frontier : Scalar Visit.inputs fun s => (f s).frontier T := work.frontier
    refine Bank.append (core _ ((read 1).add (Scalar.literal 1))) ?_
    exact routeBank (T.degrees.headD T.port) next
      (shrinkSpan (T.degrees.headD T.port) tail) work.route frontier
      (frontier.add darts) ((frontier.add darts).add darts)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
