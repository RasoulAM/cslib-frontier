/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRefreshLeaf
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHistoryLeaf
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeQuantities
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodePairs

/-!
# Compact leaf compiler of a selected iteration

The bundle of a selected iteration at a terminal position
(`BinaryLane.NativeOwnerSchedule.SelectedBlocks.bundle`) is a tree of local data. If the iteration
has a first block, child `0` of the root is the bundle of the remaining blocks and child `i + 1` is
the bundle of the first block at the owner with number `i`, read in a scalar bank; otherwise the
whole tree is an identity leaf. The bundle of a block has its refresh leaf at child `0` and the
bundle of its selected shrinking history, at the pre-refresh position below, at every child
`i + 1` that exists (`BinaryLane.BlockTables.blockKeys` reads the keys of these leaves).

This file compiles the leaf at a path of that tree into a compact operation (`Recipe.CompactOp`),
reading every width and word of the iteration from a register map on the halo quantities
(`BinaryLane.BlockTables.HaloQuantity`). A refresh leaf is compiled by
`BinaryLane.RefreshNumbering.compileRefreshLeafAt`, and a leaf of a shrinking history by
`BinaryLane.NativeOwnerSchedule.SelectedShrinks.compileLeafAt`. The identity leaf of an iteration
without blocks sums constant registers holding its input widths; the identity leaf after the last
block sums the restored widths of the refresh of that block
(`BinaryLane.RefreshNumbering.emitRefreshRecvRegs`). At the root of the bundle of a nonempty
iteration, at a child `i + 1` with no scalar bank or no owner with number `i`, and at the root of
the bundle of a block, the compiler emits the empty identity operation. Like `blockKeys`, it
ignores the number of a child `i + 1` of the bundle of a block, and the rest of the path below a
refresh leaf or an identity leaf.

The compiler only appends to the program, at most `BinaryLane.blocksMaxRegCount` registers. Its
instructions satisfy `Recipe.CompactReg.Bounded M L B_bits` and its operation satisfies
`Recipe.CompactOp.Bounded M L` when the registers of the halo quantities of the terminal position,
the number of terminal records there, the final program length and three grid and port constants
are at most `M`, `BinaryLane.blocksMaxL` is at most `L`, and, in an iteration without blocks, the
input widths have bit length at most `B_bits`. This file does not prove that the operation
materializes to the recipe of the leaf.

## Main definitions

* `BinaryLane.blocksMaxRegCount`, `BinaryLane.blocksMaxL`: caps on the registers a leaf of a
  selected iteration appends and on the lists it names.
* `BinaryLane.BlockTables.compileBlockLeaf`: the compiler of the leaf at a path of the bundle of a
  block.
* `BinaryLane.NativeOwnerSchedule.SelectedBlocks.compileLeafAt`: the compiler of the leaf at a
  path of the bundle of a selected iteration.

## Main results

* `SelectedBlocks.compileLeafAt_cons_nil`: the root of the bundle of a nonempty iteration
  compiles the empty identity operation.
* `SelectedBlocks.compileLeafAt_cons_succ`, `SelectedBlocks.compileLeafAt_cons_owner`: a lower
  child compiles the block leaf of its owner, in any scalar bank.
* `SelectedBlocks.compileLeafAt_prefix`, `SelectedBlocks.compileLeafAt_length_le`: the compiler
  only appends, at most `blocksMaxRegCount` registers.
* `SelectedBlocks.compileLeafAt_bounded`: the appended instructions and the operation are bounded
  by `(M, L)`.
* `SelectedBlocks.compileLeafAt_congr`: two selections of one iteration compile alike when both
  have scalar banks and, without blocks, their input networks have the same widths.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PreparedContraction RefreshNumbering NativeOwnerSchedule RotationMap
open PortRefresh.BundlePlan.NativeRegionAdmission (tieEnum)

/-! ### Caps -/

section Caps

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- A cap on the registers a leaf of a selected iteration of the blocks of `T` appends: the cap
of a leaf of the shrinking schedule, and the registers of a refresh leaf, which also cap those of
an identity leaf. -/
def blocksMaxRegCount : ℕ :=
  max (shrinksMaxRegCount T.port T.degrees)
    (refreshLeafRegCount T.port (2 ^ T.degrees.headD T.port))

/-- A cap on the lists a leaf of a selected iteration of the blocks of `T` names: the lists of a
leaf of the shrinking schedule, and the ties, the records and `2 ^ port` times the directions of a
refresh leaf. The record count also caps the half-wires of an identity leaf. -/
def blocksMaxL : ℕ :=
  max (shrinksMaxL T.port T.degrees)
    (max (tieEnum (2 ^ T.port)).length
      (max (refreshRecordCount (2 ^ T.port) (2 ^ T.degrees.headD T.port) (Fintype.card D))
        (2 ^ T.port * Fintype.card D)))

end Caps

/-- A record transfer embeds the records of a position into the records of its owner. -/
private theorem RecordTransfer.card_le {V W : Type} {R : RecordFamily V} {S : RecordFamily W}
    {place : V → W} (tr : RecordTransfer R S place) (u : V) : R.card u ≤ S.card (place u) := by
  have := S.finite (place u)
  refine Nat.card_le_card_of_injective (tr.embed u) fun a a' h => ?_
  have same := (tr.recover_embed u a).symm.trans
    ((congrArg (tr.recover (place u)) h).trans (tr.recover_embed u a'))
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj same)).2

/-! ### Block leaves -/

namespace BlockTables

open PlacementTable.NativeBlock ShrinkVertexStep

section BlockLeaf

variable {K D : Type} [CommSemiring K] [Fintype D] {B : BlockTables K D}
  (e : D ≃ Fin (Fintype.card D)) (orders : StageOrders) {m : ℕ} (scalar : Fin m → K)
  {r k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {hn : 2 ≤ 2 ^ B.port} {nl : ∀ j i, B.graph.neighbor j i ≠ j}
  {block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A}
  {input : L.Network K} {middle : block.middle.Network K}
  {tape : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
  (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
    tape)
  (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
  (u : NumberedPosition (B.nextBases n) (B.inputLanes r k))
  (qMap : B.HaloQuantity r (k + 1) n → ℕ)

/-- Compile the leaf at a path of the bundle of a block at the restored position `u` (see
`blockKeys` for the paths), reading the halo quantities from the registers `qMap`: the refresh
leaf at child `0`, the leaf of the selected shrinking history at the pre-refresh position below
`u` at every child `i + 1`, and the empty identity operation at the root. -/
@[expose] noncomputable def compileBlockLeaf :
    List ℕ → List CompactReg → CompactOp × List CompactReg
  | [], prog => (.identity 0 0, prog)
  | 0 :: _, prog =>
    compileRefreshLeafAt block.middle B.graph hn nl B.slots B.resolution B.power B.slot₀ u
      (orders.refresh B.graph _ u)
      (fun a => qMap (.width 0 B.degrees.length (arcNumber _ _ _ a)))
      (fun p d => qMap (.word (.inl (refreshWord B e (B.inputLanes r k) n
        ((output block.middle B.graph hn nl B.slots).nodes.symm u).1 p d)))) prog
  | (_ + 1) :: q, prog =>
    shrinking.compileLeafAt orders scalar old ord
      ((vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k)).symm u)
      (qMap ∘ shrinkQuantity B) q prog

variable (prog : List CompactReg)

/-- `compileBlockLeaf` only appends to the program. -/
private theorem compileBlockLeaf_prefix (p : List ℕ) :
    prog <+: (compileBlockLeaf e orders scalar shrinking old ord u qMap p prog).2 := by
  rcases p with _ | ⟨_ | _, q⟩
  exacts [List.prefix_refl prog, compileRefreshLeafAt_prefix ..,
    SelectedShrinks.compileLeafAt_prefix ..]

/-- `compileBlockLeaf` appends at most `blocksMaxRegCount B` registers. -/
private theorem compileBlockLeaf_length_le (p : List ℕ) :
    (compileBlockLeaf e orders scalar shrinking old ord u qMap p prog).2.length ≤
      prog.length + blocksMaxRegCount B := by
  rcases p with _ | ⟨_ | _, q⟩
  · exact Nat.le_add_right ..
  · exact (compileRefreshLeafAt_length ..).trans_le (Nat.add_le_add_left (le_max_right ..) _)
  · exact (SelectedShrinks.compileLeafAt_length_le ..).trans
      (Nat.add_le_add_left (le_max_left ..) _)

/-- `compileBlockLeaf` is bounded when the registers of the keys of the leaf, the number of
records at `u`, the final program length and the constants are at most `M`, the refresh
resolution is positive, and `blocksMaxL B` is at most `L`. -/
private theorem compileBlockLeaf_bounded {M L B_bits : ℕ} (p : List ℕ)
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hq : ∀ q ∈ blockKeys e orders scalar shrinking old ord u p, qMap q ≤ M)
    (hcnt : (block.terminalRecords old).card u ≤ M) (hL : blocksMaxL B ≤ L)
    (hM_prog : (compileBlockLeaf e orders scalar shrinking old ord u qMap p prog).2.length ≤ M)
    (hM_pr : B.grid.power * B.grid.resolution ≤ M) (hM_p : B.grid.power ≤ M)
    (hM_cop : B.resolution * B.power ≤ M) (hres : 0 < B.resolution) :
    (∀ g ∈ (compileBlockLeaf e orders scalar shrinking old ord u qMap p prog).2,
      g.Bounded M L B_bits) ∧
      (compileBlockLeaf e orders scalar shrinking old ord u qMap p prog).1.Bounded M L := by
  simp only [blocksMaxL, max_le_iff] at hL
  obtain ⟨hL_sh, hL_tie, hL_rec, hL_dir⟩ := hL
  rcases p with _ | ⟨_ | _, q⟩
  · exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
  · let O := orders.refresh B.graph (2 ^ B.degrees.headD B.port - (1 + Fintype.card D)) u
    have count : O.count = refreshRecordCount (2 ^ B.port) (2 ^ B.degrees.headD B.port)
        (Fintype.card D) :=
      Fin.equiv_iff_eq.mp ⟨O.order.symm.trans
        (B.graph.refreshRecordOrder _ (nl _) B.slots (Fintype.equivFin D))⟩
    have dirs : O.dirCount = Fintype.card D :=
      ((Fintype.card_congr O.dirs).trans (Fintype.card_fin _)).symm
    obtain ⟨widths, words⟩ := (forall_refreshKeys e).mp hq
    exact compileRefreshLeafAt_bounded block.middle B.graph hn nl B.slots B.resolution B.power
      B.slot₀ u O _ _ prog hp widths (fun _ _ => words _ _) hL_tie (count.trans_le hL_rec)
      (by rw [dirs]; exact hL_dir) hM_cop ((Nat.le_mul_of_pos_left _ hres).trans hM_cop)
      ((compileRefreshLeafAt_length ..).symm.trans_le (hM_prog.trans (Nat.le_succ _)))
  · set y := (vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k)).symm u
    have hy : vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k) y = u :=
      Equiv.apply_symm_apply _ u
    exact shrinking.compileLeafAt_bounded orders scalar old ord y _ q prog hp
      (fun _ h => hq _ (List.mem_map_of_mem h))
      ((Nat.card_eq_of_equiv_fin (AddrOrder.order _ y)).symm.trans_le
        (((block.refreshTransfer old).card_le y).trans
        (hy ▸ hcnt)))
      hL_sh hM_prog hM_pr hM_p

end BlockLeaf

end BlockTables

/-! ### The compiler -/

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} (e : D ≃ Fin (Fintype.card D)) (orders : StageOrders) {m : ℕ}
  (scalar : Fin m → K)

/-- Compile the leaf at a path of the bundle of a selected iteration at the terminal position `x`,
reading the halo quantities from the registers `qMap` and the owner numbers in a bank into
`scalar`: child `0` is the remaining blocks, child `i + 1` is the block leaf
(`BlockTables.compileBlockLeaf`) of the owner with number `i`, the end of the iteration is an
identity leaf, on constant input widths without blocks and on the restored widths of the last
refresh after the last block, and the root of a nonempty iteration and a child with no bank or no
owner of its number are the empty identity operation. -/
@[expose] noncomputable def compileLeafAt :
    {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) → (ord : AddrOrder old) →
    (x : NumberedPosition (B.outputBases t n) r) → (qMap : B.HaloQuantity r t n → ℕ) →
    List ℕ → List CompactReg → CompactOp × List CompactReg
  | 0, _, A, _, _, input, _, _, .nil .., _, ord, x, _, _, prog =>
    let rW := emitFinRegs (fun i : Fin (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) =>
      CompactReg.const (input.width (A.halfArc x (finSumFinEquiv.symm i)))) prog
    compileIdentityLeaf (ord.count x) rW.1 rW.2
  | _ + 1, _, _, _, _, _, _, _, .cons _ _ _ _, _, _, _, _, [], prog => (.identity 0 0, prog)
  | 1, n, _, _, _, _, _, _, .cons (block := block) _ _ _ _, _, ord, x, qMap, 0 :: _, prog =>
    let rcv := emitRefreshRecvRegs block.middle B.graph valid.portOrder valid.loopless B.slots
      B.resolution B.power x (fun a => qMap (.width 0 B.degrees.length
        (ShrinkVertexStep.arcNumber _ _ _ a)))
      (fun p d => qMap (.word (.inl (PlacementTable.NativeBlock.refreshWord B e (B.inputLanes r 0)
        n ((output block.middle B.graph valid.portOrder valid.loopless B.slots).nodes.symm x).1
        p d)))) prog
    compileIdentityLeaf ((block.addrOrder orders ord).count x) rcv.restoredW rcv.prog
  | _ + 2, _, _, _, _, _, _, _, .cons (block := block) _ _ _ later, old, ord, x, qMap, 0 :: q,
      prog =>
    compileLeafAt later (block.terminalRecords old) (block.addrOrder orders ord) x
      (qMap ∘ HaloQuantity.lift) q prog
  | _ + 1, _, _, _, _, _, _, _, .cons (block := block) _ _ shrinking later, old, ord, x, qMap,
      (i + 1) :: q, prog =>
    ScalarBank.withBank (fun b : (later.prepared (block.terminalRecords old)).ScalarBank x scalar =>
      let ub := later.bundle orders (block.terminalRecords old) (block.addrOrder orders ord) x b
      if h : i < ub.data.recipe.oldOut.length then
        compileBlockLeaf e orders scalar shrinking old ord (ub.owners.symm ⟨i, h⟩).val qMap q prog
      else (.identity 0 0, prog)) (.identity 0 0, prog)
termination_by structural sel => sel

section Cons

variable {k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) (2 ^ B.degrees.headD B.port) r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F} {input : L.Network K} {mid : A.Network K}
  {output : F.Network K} {tape : B.IterationTape r (k + 1) n}
  {choice : B.BlockSelection valid block input mid} {words : choice.words B = tape.1}
  {shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input
    choice.middle choice.tape}
  {later : SelectedBlocks valid r rest mid output tape.2}
  (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
  (x : NumberedPosition (B.outputBases (k + 1) n) r) (qMap : B.HaloQuantity r (k + 1) n → ℕ)
  (prog : List CompactReg)

local notation "selCons" => SelectedBlocks.cons choice words shrinking later
local notation "laterBun " b:max =>
  later.bundle orders (block.terminalRecords old) (block.addrOrder orders ord) x b
local notation "blockLeaf " u:max q:max =>
  compileBlockLeaf e orders scalar shrinking old ord u qMap q prog

/-- The root of the bundle of a nonempty iteration compiles the empty identity operation. -/
theorem compileLeafAt_cons_nil :
    compileLeafAt e orders scalar selCons old ord x qMap [] prog = (.identity 0 0, prog) := by
  cases k <;> rfl

-- The compiler at a lower child, as defined.
private theorem compileLeafAt_cons_succ_eq (i : ℕ) (q : List ℕ) :
    compileLeafAt e orders scalar selCons old ord x qMap ((i + 1) :: q) prog =
      ScalarBank.withBank
        (fun b : (later.prepared (block.terminalRecords old)).ScalarBank x scalar =>
          if h : i < (laterBun b).data.recipe.oldOut.length then
            blockLeaf ((laterBun b).owners.symm ⟨i, h⟩).val q
          else (CompactOp.identity 0 0, prog)) (CompactOp.identity 0 0, prog) := by
  cases k <;> rfl

/-- A lower child compiles the block leaf of the owner with that number, in the bundle of the
remaining blocks in any bank, or the empty identity operation when there is no such owner. -/
theorem compileLeafAt_cons_succ
    (b : (later.prepared (block.terminalRecords old)).ScalarBank x scalar) (i : ℕ) (q : List ℕ) :
    compileLeafAt e orders scalar selCons old ord x qMap ((i + 1) :: q) prog =
      if h : i < (laterBun b).data.recipe.oldOut.length then
        blockLeaf ((laterBun b).owners.symm ⟨i, h⟩).val q
      else (CompactOp.identity 0 0, prog) := by
  rw [compileLeafAt_cons_succ_eq]
  unfold ScalarBank.withBank
  rw [dite_eq_left ⟨b⟩]
  exact (SelectedBlocks.bundle_match orders later later _ _ x _ b).dite_owners_eq
    (fun u => blockLeaf u.val q) _ i

/-- A lower child compiles the block leaf of its owner. -/
theorem compileLeafAt_cons_owner
    (b : (later.prepared (block.terminalRecords old)).ScalarBank x scalar)
    (w : {z // rest.place z = x}) (q : List ℕ) :
    compileLeafAt e orders scalar selCons old ord x qMap
      ((((laterBun b).owners w : ℕ) + 1) :: q) prog = blockLeaf w.val q := by
  rw [compileLeafAt_cons_succ e orders scalar old ord x qMap prog b,
    dite_eq_left ((laterBun b).owners w).isLt]
  simp only [Fin.eta]
  rw [Equiv.symm_apply_apply]

/-- A lower child either compiles the empty identity operation or the block leaf of an owner,
with its keys. -/
private theorem compileLeafAt_cons_succ_cases (i : ℕ) (q : List ℕ) :
    compileLeafAt e orders scalar selCons old ord x qMap ((i + 1) :: q) prog =
        (CompactOp.identity 0 0, prog) ∨
      ∃ w : {z // rest.place z = x},
        compileLeafAt e orders scalar selCons old ord x qMap ((i + 1) :: q) prog =
          blockLeaf w.val q := by
  by_cases hb : Nonempty ((later.prepared (block.terminalRecords old)).ScalarBank x scalar)
  · obtain ⟨b⟩ := hb
    by_cases hi : i < (laterBun b).data.recipe.oldOut.length
    · obtain ⟨w, rfl⟩ : ∃ w, ((laterBun b).owners w : ℕ) = i :=
        ⟨(laterBun b).owners.symm ⟨i, hi⟩, by simp⟩
      exact .inr ⟨w, compileLeafAt_cons_owner e orders scalar old ord x qMap prog b w q⟩
    · exact .inl ((compileLeafAt_cons_succ e orders scalar old ord x qMap prog b i q).trans
        (dite_eq_right hi))
  · rw [compileLeafAt_cons_succ_eq]
    unfold ScalarBank.withBank
    exact .inl (dite_eq_right hb)

end Cons

section Leaf

variable {t n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r t n} (sel : SelectedBlocks valid r history input output tape)
  (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (ord : AddrOrder old)
  (x : NumberedPosition (B.outputBases t n) r) (qMap : B.HaloQuantity r t n → ℕ) (p : List ℕ)
  (prog : List CompactReg)

/-- `compileLeafAt` only appends to the program. -/
theorem compileLeafAt_prefix :
    prog <+: (sel.compileLeafAt e orders scalar old ord x qMap p prog).2 := by
  induction sel generalizing p with
  | nil => exact (emitFinRegs_prefix ..).trans (compileIdentityLeaf_prefix ..)
  | @cons k _ _ _ _ _ _ _ _ _ _ choice words shrinking later ih =>
    rcases p with _ | ⟨_ | i, q⟩
    · rw [compileLeafAt_cons_nil]
    · cases k with
      | zero => exact (emitRefreshRecvRegs_prefix ..).trans (compileIdentityLeaf_prefix ..)
      | succ => exact ih ..
    · rcases compileLeafAt_cons_succ_cases e orders scalar (choice := choice) (words := words)
        (shrinking := shrinking) (later := later) old ord x qMap prog i q with h | ⟨w, h⟩
      · rw [h]
      · rw [h]
        exact compileBlockLeaf_prefix ..

/-- `compileLeafAt` appends at most `blocksMaxRegCount B` registers. -/
theorem compileLeafAt_length_le :
    (sel.compileLeafAt e orders scalar old ord x qMap p prog).2.length ≤
      prog.length + blocksMaxRegCount B := by
  have hrecv : refreshRecvRegCount B.port (2 ^ B.degrees.headD B.port) + 1 ≤
      blocksMaxRegCount B := by
    refine le_trans ?_ (le_max_right ..)
    unfold refreshLeafRegCount refreshHidRegCount
    generalize 2 ^ B.port = P
    omega
  induction sel generalizing p with
  | nil =>
    refine ((compileIdentityLeaf_length ..).trans
      (congrArg (· + 1) (emitFinRegs_length ..))).le.trans ?_
    unfold refreshRecvRegCount at hrecv
    generalize 2 ^ B.port = P at hrecv
    omega
  | @cons k _ _ _ _ _ _ _ _ _ _ choice words shrinking later ih =>
    rcases p with _ | ⟨_ | i, q⟩
    · rw [compileLeafAt_cons_nil]
      exact Nat.le_add_right ..
    · cases k with
      | zero =>
        refine ((compileIdentityLeaf_length ..).trans
          (congrArg (· + 1) (emitRefreshRecvRegs_length ..))).le.trans ?_
        omega
      | succ => exact ih ..
    · rcases compileLeafAt_cons_succ_cases e orders scalar (choice := choice) (words := words)
        (shrinking := shrinking) (later := later) old ord x qMap prog i q with h | ⟨w, h⟩ <;>
        rw [h]
      · exact Nat.le_add_right ..
      · exact compileBlockLeaf_length_le ..

/-- The instructions appended by `compileLeafAt` satisfy `CompactReg.Bounded M L B_bits`, and its
operation satisfies `CompactOp.Bounded M L`, if the instructions of `prog` do, the registers of
the quantities of the halo of `∅` and `{x}` (`VertexIteration.quantities`) are at most `M`, the
input widths have bit-length at most `B_bits` when there are no blocks, the number of terminal
records at `x`, the final program length, `grid.power * grid.resolution`, `grid.power` and
`resolution * power` are at most `M`, and `blocksMaxL B` is at most `L`. -/
theorem compileLeafAt_bounded {M L B_bits : ℕ} (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : t = 0 → ∀ a, (input.width a).size ≤ B_bits)
    (hq : ∀ q ∈ history.quantities e ∅ {x}, qMap q ≤ M)
    (hcnt : (history.terminalRecords old).card x ≤ M) (hL : blocksMaxL B ≤ L)
    (hM_prog : (sel.compileLeafAt e orders scalar old ord x qMap p prog).2.length ≤ M)
    (hM_pr : B.grid.power * B.grid.resolution ≤ M) (hM_p : B.grid.power ≤ M)
    (hM_cop : B.resolution * B.power ≤ M) :
    (∀ g ∈ (sel.compileLeafAt e orders scalar old ord x qMap p prog).2,
      g.Bounded M L B_bits) ∧
      (sel.compileLeafAt e orders scalar old ord x qMap p prog).1.Bounded M L := by
  have hLs := hL
  simp only [blocksMaxL, max_le_iff, refreshRecordCount] at hLs
  obtain ⟨-, hL_tie, hL_rec, -⟩ := hLs
  have hd : 2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port ≤ L := by omega
  induction sel generalizing p with
  | nil =>
    have hlen := (compileIdentityLeaf_length ..).symm.trans_le hM_prog
    exact compileIdentityLeaf_bounded _ _ _ (emitFinRegs_bounded _ prog hp fun _ => hin rfl _)
      (fun i => (emitFinRegs_lt ..).le.trans (by omega))
      ((Nat.card_eq_of_equiv_fin (ord.order x)).symm.trans_le hcnt) hd (by omega)
  | @cons k _ _ _ _ block _ _ _ _ _ choice words shrinking later ih =>
    rcases p with _ | ⟨_ | i, q⟩
    · rw [compileLeafAt_cons_nil]
      exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
    · cases k with
      | zero =>
        cases later with | nil =>
        have hlen := (compileIdentityLeaf_length ..).symm.trans_le hM_prog
        obtain ⟨widths, words⟩ := (forall_refreshKeys e).mp fun q hmem =>
          hq q (VertexIteration.refreshKeys_mem_quantities hmem (Or.inl ⟨x, rfl, rfl⟩))
        have hrcv := emitRefreshRecvRegs_bounded block.middle B.graph valid.portOrder
          valid.loopless B.slots B.resolution B.power x _ _ prog hp widths
          (fun k d _ => words k d) hL_tie (hd.trans (Nat.le_succ _)) hM_cop
          ((Nat.le_mul_of_pos_left _
            (Nat.pos_of_mul_pos_right valid.resolution_mul_power_pos)).trans hM_cop)
          ((emitRefreshRecvRegs_length ..).symm.trans_le
            ((Nat.le_succ _).trans (hlen.trans (Nat.le_succ _))))
        exact compileIdentityLeaf_bounded _ _ _ hrcv.1 hrcv.2.2.2.1
          ((Nat.card_eq_of_equiv_fin (AddrOrder.order _ x)).symm.trans_le hcnt) hd
          ((Nat.le_succ _).trans hlen)
      | succ =>
        exact ih (hin := fun h => absurd h (Nat.succ_ne_zero _))
          (hq := fun q h => hq _ (VertexIteration.lift_mem_quantities_iff.mpr h)) (hcnt := hcnt)
          (hM_prog := hM_prog)
    · rcases compileLeafAt_cons_succ_cases e orders scalar (choice := choice) (words := words)
        (shrinking := shrinking) (later := later) old ord x qMap prog i q with h | ⟨w, h⟩ <;>
        rw [h] at hM_prog ⊢
      · exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
      · exact compileBlockLeaf_bounded e orders scalar shrinking old ord w.val qMap prog q hp
          (fun _ h => hq _ (VertexIteration.blockKeys_mem_quantities
            (show _ ∈ ({x} : Set _) from w.property) h))
          ((((VertexIteration.recordTransfer _ _).card_le w.val).trans_eq
            (congrArg _ w.property)).trans hcnt)
          hL hM_prog hM_pr hM_p hM_cop (Nat.pos_of_mul_pos_right valid.resolution_mul_power_pos)

end Leaf

/-- Two selections of one block compile every block leaf at `u` alike when both have scalar banks
at `u`. -/
private theorem compileBlockLeaf_congr {k n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
    {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
    {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
    {input input' : L.Network K} {mid mid' : A.Network K}
    {choice : B.BlockSelection valid block input mid}
    {choice' : B.BlockSelection valid block input' mid'}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input
      choice.middle choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input'
      choice'.middle choice'.tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (u : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (bank : (choice.prepared shrinking old).ScalarBank u scalar)
    (bank' : (choice'.prepared shrinking' old).ScalarBank u scalar)
    (qMap : B.HaloQuantity r (k + 1) n → ℕ) (q : List ℕ) (prog : List CompactReg) :
    compileBlockLeaf e orders scalar shrinking old ord u qMap q prog =
      compileBlockLeaf e orders scalar shrinking' old ord u qMap q prog := by
  rcases q with _ | ⟨_ | _, q⟩
  · rfl
  · rfl
  cases block with | mk middle shrink restored =>
  cases restored
  obtain ⟨bk⟩ := ScalarBank.nonempty_of_heq (eq_of_heq choice.output).symm
    (BlockSelection.prepared_heq choice shrinking old) bank
  obtain ⟨bk'⟩ := ScalarBank.nonempty_of_heq (eq_of_heq choice'.output).symm
    (BlockSelection.prepared_heq choice' shrinking' old) bank'
  exact SelectedShrinks.compileLeafAt_congr orders scalar shrinking shrinking' old ord _
    (bk.lower ⟨_, Equiv.apply_symm_apply _ u⟩) (bk'.lower ⟨_, Equiv.apply_symm_apply _ u⟩) _ q
    prog

/-- **Two selections of one iteration compile every leaf alike**, on any networks and tapes, when
both have scalar banks at `x` and, in an iteration without blocks, their input networks have the
same widths. -/
theorem compileLeafAt_congr {t n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {history : VertexIteration B r t A F} {input input' : A.Network K}
    {output output' : F.Network K} {tape tape' : B.IterationTape r t n}
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (hw : t = 0 → ∀ a, input.width a = input'.width a)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (ord : AddrOrder old)
    (x : NumberedPosition (B.outputBases t n) r) (bank : (sel.prepared old).ScalarBank x scalar)
    (bank' : (sel'.prepared old).ScalarBank x scalar) (qMap : B.HaloQuantity r t n → ℕ)
    (p : List ℕ) (prog : List CompactReg) :
    sel.compileLeafAt e orders scalar old ord x qMap p prog =
      sel'.compileLeafAt e orders scalar old ord x qMap p prog := by
  induction sel generalizing p with
  | nil => cases sel' with | nil => simp only [compileLeafAt, hw rfl]
  | @cons k n L A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with | @cons _ _ _ _ _ _ _ _ mid' _ _ choice' words' shrinking' later' =>
    rcases p with _ | ⟨_ | i, q⟩
    · exact (compileLeafAt_cons_nil ..).trans (compileLeafAt_cons_nil ..).symm
    · cases k with
      | zero => rfl
      | succ k =>
        exact ih later' (fun h => absurd h k.succ_ne_zero) _ _ x bank.upper bank'.upper ..
    · rw [compileLeafAt_cons_succ e orders scalar old ord x qMap prog bank.upper,
        compileLeafAt_cons_succ e orders scalar old ord x qMap prog bank'.upper]
      have hleaf (u : {z // rest.place z = x}) :
          compileBlockLeaf e orders scalar shrinking old ord u.val qMap q prog =
            compileBlockLeaf e orders scalar shrinking' old ord u.val qMap q prog :=
        compileBlockLeaf_congr e orders scalar shrinking shrinking' old ord u.val (bank.lower u)
          (bank'.lower u) qMap q prog
      simp only [hleaf]
      exact (bundle_match orders later later' _ _ x _ _).dite_owners_eq
        (fun u => compileBlockLeaf e orders scalar shrinking' old ord u.val qMap q prog) _ i

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
