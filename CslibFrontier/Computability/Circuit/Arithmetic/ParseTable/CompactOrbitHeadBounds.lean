/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactBundleBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactLocalDecode
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactOrbitHead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactQuantityBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeHaloSizes
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordCounts

/-!
# The size of the compact local head of a summand

The compact local head `BlockTables.summandCompactHead` of a summand of an iteration of `t`
blocks (`CompactOrbitHead`) is a register program and a list of compact operations. This file
bounds its encoding `Recipe.eCompactHead` by `compactHeadSizeBound B t Wd * (w + 1)`, when every
input width has at most `w` bits. The factor depends only on the tables `B`, the number of blocks
`t` and the public widths from `Wd`: not on `n`, `r`, the summand or the base.

Main's `Recipe.length_eCompactHead_le` bounds the encoding by the number of registers, the number
of operations and three caps: `M` on the naturals in the registers and operations, `L` on their
lists and `w` on the bits of a binary constant. The program of the head has at most
`compactHeadRegLenBound B t` registers: the halo program (`VertexIteration.length_quantities_le`),
at most `blocksMaxRegCount B` registers per leaf (`SelectedBlocks.compileLeafAt_length_le`) for at
most `iterLeafCountBound B.degrees t` leaves (`SelectedBlocks.bundle_counts_le`), and six registers
per departure port. The head has at most `iterOpsCountBound B.degrees t` operations. The caps
`compactHeadConstBound` and `compactHeadListBound` are the maxima of the caps that main's
`VertexIteration.compileQuantities_bounded`, `SelectedBlocks.compileLeafAt_bounded`,
`SelectedBlocks.routesBounded_bundle` and `VertexIteration.appendDepartureWidths_bounded` take.
Without a scalar bank of the summand at the base, the head has no operations and its program is
the halo program followed by the departure widths, within the same bounds.

## Main definitions

* `BlockTables.compactHeadRegLenBound`: the bound on the number of registers of the head.
* `BlockTables.compactHeadConstBound`: the bound on the naturals in the head.
* `BlockTables.compactHeadListBound`: the bound on the lengths of the lists in the head.
* `BlockTables.compactHeadSizeBound`: the factor of the bound on the encoding of the head.

## Main results

* `BlockTables.ops_length_summandCompactHead_le`: the head has at most
  `iterOpsCountBound B.degrees t` operations.
* `BlockTables.length_eCompactHead_summandCompactHead_le`: the encoding of the head has length at
  most `compactHeadSizeBound B t Wd * (w + 1)`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Recipe PreparedContraction NativeOwnerSchedule PlacementTable.NativeBlock SixPartyLayout

section Bounds

variable {K D : Type} [Fintype D] (B : BlockTables K D) (t Wd : ℕ)

/-- **A bound on the number of registers of a compact head** of `t` blocks: register `0` and five
registers for each of at most `qtyListLenBound B t` halo quantities, `blocksMaxRegCount B`
registers for each of at most `iterLeafCountBound B.degrees t` leaves, and six registers for each
departure port. -/
@[expose] def compactHeadRegLenBound : ℕ :=
  1 + 5 * qtyListLenBound B t + iterLeafCountBound B.degrees t * blocksMaxRegCount B +
    6 * 2 ^ B.degrees.headD B.port

/-- **A bound on the naturals in a compact head** of `t` blocks at public widths from `Wd`: register
indices (at most `compactHeadRegLenBound B t`), union halo positions (`unionLengthBound`), the
constants of the tables (`qtyConstBound`) and the records of a terminal position (at most
`B.blockRecordFactor ^ t`). -/
@[expose] def compactHeadConstBound : ℕ :=
  max (compactHeadRegLenBound B t)
    (max (unionLengthBound B B.fieldGrowth t Wd) (max (qtyConstBound B) (B.blockRecordFactor ^ t)))

/-- **A bound on the lengths of the lists in a compact head** of `t` blocks at public widths from
`Wd`: the bits of a tape word, the register lists of a stage width (`qtyListBound`), the lists of a
leaf (`blocksMaxL`) and the records of a terminal position (at most `B.blockRecordFactor ^ t`). -/
@[expose] def compactHeadListBound : ℕ :=
  max (stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1))
    (max (qtyListBound B) (max (blocksMaxL B) (B.blockRecordFactor ^ t)))

/-- **The size factor of a compact head** of `t` blocks at public widths from `Wd`: the bound of
`Recipe.length_eCompactHead_le` at `compactHeadRegLenBound B t` registers,
`iterOpsCountBound B.degrees t` operations, the caps `compactHeadConstBound B t Wd` and
`compactHeadListBound B t Wd`, operations of at most `compactOpEncBound` bits at these caps
(`Recipe.length_eCompactOp_le`), and binary constants of no bits.
`length_eCompactHead_summandCompactHead_le` multiplies it by `w + 1` for constants of at most `w`
bits. -/
@[expose] def compactHeadSizeBound : ℕ :=
  let R := compactHeadRegLenBound B t
  let M := compactHeadConstBound B t Wd
  let L := compactHeadListBound B t Wd
  2 * (R * (2 * (2 * (L * (2 * M + 1)) + 5 * M + 16) + 1)) + 1 +
    iterOpsCountBound B.degrees t * (2 * compactOpEncBound M L + 1)

/-- The caps that make up `compactHeadConstBound`. -/
private theorem le_compactHeadConstBound :
    compactHeadRegLenBound B t ≤ compactHeadConstBound B t Wd ∧
      unionLengthBound B B.fieldGrowth t Wd ≤ compactHeadConstBound B t Wd ∧
      qtyConstBound B ≤ compactHeadConstBound B t Wd ∧
      B.blockRecordFactor ^ t ≤ compactHeadConstBound B t Wd :=
  ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))⟩

/-- The caps that make up `compactHeadListBound`. -/
private theorem le_compactHeadListBound :
    stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1) ≤
        compactHeadListBound B t Wd ∧
      qtyListBound B ≤ compactHeadListBound B t Wd ∧
      blocksMaxL B ≤ compactHeadListBound B t Wd ∧
      B.blockRecordFactor ^ t ≤ compactHeadListBound B t Wd :=
  ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))⟩

/-- The bound of `Recipe.length_eCompactHead_le` at `len ≤ R` registers, `ops ≤ O` operations
and `w` bits per binary constant is at most the size factor at `R` and `O` times `w + 1`. -/
private theorem length_bound_le {R O len ops M L w : ℕ} (hlen : len ≤ R) (hops : ops ≤ O) :
    2 * (len * (2 * (2 * (L * (2 * M + 1)) + 5 * M + w + 16) + 1)) + 1 +
        ops * (2 * compactOpEncBound M L + 1) ≤
      (2 * (R * (2 * (2 * (L * (2 * M + 1)) + 5 * M + 16) + 1)) + 1 +
        O * (2 * compactOpEncBound M L + 1)) * (w + 1) := by
  generalize 2 * (L * (2 * M + 1)) + 5 * M = X
  generalize 2 * compactOpEncBound M L + 1 = C
  have h1 : len * (2 * (X + w + 16) + 1) ≤ R * (2 * (X + 16) + 1) * (w + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hlen (by nlinarith)
  have h2 : ops * C ≤ O * C * (w + 1) :=
    (Nat.mul_le_mul_right C hops).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
  omega

end Bounds

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} (e : D ≃ Fin (Fintype.card D)) (orders : StageOrders) {m : ℕ}
  (scalar : Fin m → K) {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {N : L.Network K} {I : Type} {F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration B r t L (F i)}
  {dec : SelectionDecoder (B.IterationTape r t n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords B valid N (M i) (dec.write i))

local notation "sel " i:max => SelectedBlocks.ofMatchesGridWords (fixed i)

/-- A property of every branch of `ScalarBank.withBank` holds of it. -/
private theorem withBank_of_forall {α : Type} {j : I} {b : Fin (B.outputBases t n)}
    {p : α → Prop} (f : ((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar → α)
    (fallback : α) (hf : ∀ bank, p (f bank)) (hfallback : p fallback) :
    p (ScalarBank.withBank f fallback) := by
  unfold ScalarBank.withBank
  split
  exacts [hf _, hfallback]

/-- **The operations of the head of a summand.** The compact head of any summand at any base has
at most `iterOpsCountBound B.degrees t` operations. -/
theorem ops_length_summandCompactHead_le (Wd : ℕ) (j : I) (b : Fin (B.outputBases t n)) :
    (summandCompactHead e orders scalar fixed Wd j b).2.length ≤ iterOpsCountBound B.degrees t :=
  withBank_of_forall scalar fixed
    (p := fun leaves : List CompactOp × List CompactReg => leaves.1.length ≤ _) _ _
    (fun bank => (LocalData.length_compileWith_fst _ _ _).trans_le
      ((sel j).bundle_counts_le orders _ (AddrOrder.original _) _ bank).2)
    (Nat.zero_le _)

/-- The leaves of the head of a summand `j` at the base `b` extend the halo program by at most
`blocksMaxRegCount B` registers per leaf, for at most `iterLeafCountBound B.degrees t` leaves, and
their registers and operations are bounded by the caps of the head, if the halo program is. -/
private theorem leaves_bounded {w Wd : ℕ} (hN : ∀ a, (N.width a).size ≤ w) (j : I)
    (b : Fin (B.outputBases t n))
    (hQ : ∀ g ∈ ((paths j).compileQuantities e N Wd (b, 0)).1,
      g.Bounded (compactHeadConstBound B t Wd) (compactHeadListBound B t Wd) w)
    (hQ_len : ((paths j).compileQuantities e N Wd (b, 0)).1.length ≤
      1 + 5 * qtyListLenBound B t) :
    let qty := (paths j).compileQuantities e N Wd (b, 0)
    let leaves := ScalarBank.withBank
      (fun bank : ((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar =>
        ((sel j).extract orders (b, 0) bank).compileWith
          ((sel j).compileLeafAt e orders scalar (RecordFamily.original _) (AddrOrder.original _)
            (b, 0) qty.2) qty.1)
      ([], qty.1)
    leaves.2.length ≤ qty.1.length + iterLeafCountBound B.degrees t * blocksMaxRegCount B ∧
      (∀ g ∈ leaves.2, g.Bounded (compactHeadConstBound B t Wd) (compactHeadListBound B t Wd) w) ∧
      ∀ op ∈ leaves.1, op.Bounded (compactHeadConstBound B t Wd) (compactHeadListBound B t Wd) := by
  intro qty leaves
  replace hQ_len : qty.1.length ≤ 1 + 5 * qtyListLenBound B t := hQ_len
  obtain ⟨hR, -, hconst, hrec_M⟩ := le_compactHeadConstBound B t Wd
  obtain ⟨-, -, hleaf, hrec_L⟩ := le_compactHeadListBound B t Wd
  have horig (u : NumberedPosition n (B.inputLanes r t)) :
      (RecordFamily.original (NumberedPosition n (B.inputLanes r t))).card u ≤ 1 :=
    (Nat.card_unique (α := Unit)).le
  refine withBank_of_forall scalar fixed (p := fun leaves : List CompactOp × List CompactReg =>
      leaves.2.length ≤ _ ∧ (∀ g ∈ leaves.2, g.Bounded _ _ w) ∧ ∀ op ∈ leaves.1, op.Bounded _ _)
    _ _ (fun bank => ?_) ⟨Nat.le_add_right .., hQ, fun _ h => nomatch h⟩
  have hcount : ((sel j).extract orders (b, 0) bank).leafCount ≤ iterLeafCountBound B.degrees t :=
    ((sel j).bundle_counts_le orders _ (AddrOrder.original _) (b, 0) bank).1
  have hlen : qty.1.length + ((sel j).extract orders (b, 0) bank).leafCount *
      blocksMaxRegCount B ≤ compactHeadConstBound B t Wd := by
    have := Nat.mul_le_mul_right (blocksMaxRegCount B) hcount
    refine le_trans ?_ hR
    unfold compactHeadRegLenBound
    omega
  have hleafLen := (sel j).compileLeafAt_length_le e orders scalar (RecordFamily.original _)
    (AddrOrder.original _) (b, 0) qty.2
  refine ⟨(LocalData.length_compileWith_snd_le _ _ hleafLen _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _), ?_⟩
  exact LocalData.compileWith_bounded _ hleafLen
    (fun p prog hp hplen => (sel j).compileLeafAt_bounded e orders scalar _ _ (b, 0) qty.2 p prog
      hp (fun _ a => hN a)
      (fun q _ => ((paths j).compileQuantities_snd_lt_length e N Wd (b, 0) q).le.trans
        (Nat.le_of_add_right_le hlen))
      (((paths j).card_terminalRecords_le _ Nat.one_pos horig (b, 0)).trans
        ((Nat.mul_one _).trans_le hrec_M))
      hleaf ((hleafLen p prog).trans hplen)
      ((grid_power_mul_resolution_le_qtyConstBound B).trans hconst)
      ((grid_power_le_qtyConstBound B).trans hconst)
      ((resolution_mul_power_le_qtyConstBound B).trans hconst))
    _ qty.1
    ((sel j).routesBounded_bundle orders _ _ (b, 0) bank Nat.one_pos horig
      ((Nat.mul_one _).trans_le hrec_M) ((Nat.mul_one _).trans_le hrec_L))
    hQ hlen

/-- **The encoding of the head of a summand is linear in the bits of the input widths.** If every
input width of `N` has at most `w` bits, the encoded compact head of any summand `j` at any base
`b`, at public widths from `Wd`, has length at most `compactHeadSizeBound B t Wd * (w + 1)`. -/
theorem length_eCompactHead_summandCompactHead_le {w : ℕ} (hN : ∀ a, (N.width a).size ≤ w)
    (Wd : ℕ) (j : I) (b : Fin (B.outputBases t n)) :
    (eCompactHead (summandCompactHead e orders scalar fixed Wd j b)).length ≤
      compactHeadSizeBound B t Wd * (w + 1) := by
  let qty := (paths j).compileQuantities e N Wd (b, 0)
  obtain ⟨hR, hunion, hconst, -⟩ := le_compactHeadConstBound B t Wd
  obtain ⟨hbits, hlist, -, -⟩ := le_compactHeadListBound B t Wd
  have hQ_len : qty.1.length ≤ 1 + 5 * qtyListLenBound B t :=
    ((paths j).length_compileQuantities_le e N Wd (b, 0)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 5 (((paths j).length_quantities_le e ∅ {(b, 0)}).trans_eq (by simp))) 1)
  have hnum (a : ℕ) : (widthNum N a).size ≤ w :=
    Nat.size_le.2 (Nat.lt_of_le_sub_one (Nat.two_pow_pos w)
      (widthNum_le (fun a => Nat.le_sub_one_of_lt (Nat.size_le.1 (hN a))) a))
  have hQ := (paths j).compileQuantities_bounded e N Wd (b, 0) (fun a _ => hnum a)
    ((unionLength_le e L (b, 0)).trans hunion) hconst hbits hlist (by
      have := Nat.one_le_two_pow (n := B.degrees.headD B.port)
      refine le_trans (show qty.1.length + 3 ≤ _ by unfold compactHeadRegLenBound; omega) hR)
  obtain ⟨hlen, hregs, hops⟩ := leaves_bounded e orders scalar fixed hN j b hQ hQ_len
  replace hlen : _ ≤ qty.1.length + _ := hlen
  have hF_len := ((paths j).appendDepartureWidths_length_le e N (b, 0) qty.2 _).trans
    (Nat.add_le_add_right hlen _)
  have hF := (paths j).appendDepartureWidths_bounded e N (b, 0) qty.2 hN
    (fun q _ => ((paths j).compileQuantities_snd_lt_length e N Wd (b, 0) q).le.trans
      (hQ_len.trans (by unfold compactHeadRegLenBound at hR; omega)))
    ((resolution_mul_power_le_qtyConstBound B).trans hconst)
    ((power_le_qtyConstBound B).trans hconst)
    ((length_tieEnum_le_qtyListBound B).trans hlist) hregs
    (hF_len.trans ((le_trans (by unfold compactHeadRegLenBound; omega) hR).trans
      (Nat.le_add_right ..)))
  exact (length_eCompactHead_le _ hF fun op hop => length_eCompactOp_le (hops op hop)).trans
    (length_bound_le (hF_len.trans (by unfold compactHeadRegLenBound; omega))
      (ops_length_summandCompactHead_le e orders scalar fixed Wd j b))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
