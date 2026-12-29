/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerPlan
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrbitOwners
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLayoutTable
import CslibFrontier.Foundations.Data.BitString.List.Operations

/-!
# The owner seeds of a lane orbit

The owner plan of a local job (`Recipe.ownerLeads`) reads one seed `Recipe.OwnerSeed` per owner,
in owner order: the cursor of the owner, and a lane base as raw bits whose bitwise exclusive or
with the shift bits is the lane of the owner.
`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.getD_ownerLeads_bucketLeadC` shows that the leads
are the port leads when the seeds fit the owners.

This file supplies the seeds of the summands of a family. In stage orders that transport the
shrinking owner orders, the owners of a summand at a terminal position `x` are the owner row of
its layout bits at the base `x.1` (`BlockTables.orbitOwnerRow`), with their lanes translated by the
input lane of `x.2` (`BlockTables.ofFn_owners_eq_orbitOwnerRow`), when some summand with these
layout bits has a bank at `(x.1, 0)`. So a head that knows only the base `x.1` and the layout bits
of a summand reads the seeds of its owners at every position `x` of the orbit from one table per
base, indexed by the value of the layout bits (`BlockTables.layoutTable`), with the input lane of
`x.2`, as raw bits, as the shift.

## Main definitions

* `BlockTables.orbitSeedTable`: the owner rows of a base, as seeds, per value of the layout bits.

## Main results

* `BlockTables.owner_eq_orbitSeedTable`: in stage orders that transport the shrinking owner
  orders, when some summand with the layout bits of a summand has a bank at `(x.1, 0)`, the row of
  these layout bits at `x.1` has an `i`-th seed for the `i`-th owner of the summand at `x`, with
  the cursor of that owner, and its lane base exclusive-or the input lane of `x.2` is the lane of
  that owner. When the input level is the butterfly level (`n = B.inputLanes r t`), the first two
  are the premises `hi` and `hcursor` of
  `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.getD_ownerLeads_bucketLeadC`, and the third gives
  its `hlane` after `BitString.lsbValue` (`BitString.lsbValue_ofFn`).
* `BlockTables.getD_orbitSeedTable`: the row of the seed table at the value of the layout bits of a
  summand is the owner row of these layout bits, as seeds.
* `BlockTables.orbitSeedTable_congr`: the seed table reads neither the networks nor the guess
  tapes, when for the layout bits of every summand either both selections or neither have a
  summand with these layout bits and a scalar bank at the base.
* `BlockTables.length_getD_orbitSeedTable_le`, `BlockTables.cursor_lt_of_mem_getD_orbitSeedTable`,
  `BlockTables.length_laneBase_of_mem_getD_orbitSeedTable`: bounds on every row of the table.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Recipe PreparedContraction PlacementTable.NativeBlock NativeOwnerSchedule

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r m : ℕ} (orders : StageOrders) (scalar : Fin m → K)
  {t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {N : L.Network K} {I : Type} {F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration B r t L (F i)}
  {dec : SelectionDecoder (B.IterationTape r t n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords B valid N (M i) (dec.write i))

local notation "sel " i:max => SelectedBlocks.ofMatchesGridWords (fixed i)

/-- **The seed table of the base `b` of an orbit**: for every value of the layout bits, the owner
row of these layout bits at `b` (`orbitOwnerRow`), each owner written as a seed with its cursor
and its lane as raw bits, least significant bit first; empty where no summand has the value. -/
@[expose] noncomputable def orbitSeedTable (b : Fin (B.outputBases t n)) : List (List OwnerSeed) :=
  layoutTable paths (fun lam => (orbitOwnerRow orders scalar fixed lam b).map fun u =>
    ⟨u.1, List.ofFn u.2⟩) []

/-- **The row of the layout bits of a summand**: the row of the seed table at the value of the
layout bits of a summand is the owner row of its layout bits, as seeds. -/
theorem getD_orbitSeedTable (j : I) (b : Fin (B.outputBases t n)) :
    (orbitSeedTable orders scalar fixed b).getD (BitString.lsbValue (paths j).layouts.flatten) [] =
      (orbitOwnerRow orders scalar fixed (paths j).layouts b).map fun u =>
        (⟨u.1, List.ofFn u.2⟩ : OwnerSeed) := by
  rw [List.getD_eq_getElem?_getD, orbitSeedTable, layoutTable_getElem?, Option.getD_some]

/-- **The seed table reads neither the networks nor the guess tapes.** Let `fixed'` select the
summands `paths` on the fixed grid from any input network `N'`, with any output networks and guess
tapes. If for the layout bits of every summand some summand with these layout bits has a scalar bank
at `(b, 0)` in `fixed` exactly when some has one in `fixed'` (`hb`), then the seed table of the base
`b` is the same for `fixed` and `fixed'`. Where neither has one, both rows are empty. -/
theorem orbitSeedTable_congr {N' : L.Network K} {M' : (i : I) → (F i).Network K}
    {dec' : SelectionDecoder (B.IterationTape r t n) I}
    (fixed' : ∀ i, (paths i).MatchesGridWords B valid N' (M' i) (dec'.write i))
    (b : Fin (B.outputBases t n))
    (hb : ∀ j, (∃ i, (paths i).layouts = (paths j).layouts ∧
      Nonempty (((sel i).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar)) ↔
      ∃ i, (paths i).layouts = (paths j).layouts ∧
        Nonempty (((SelectedBlocks.ofMatchesGridWords (fixed' i)).prepared
          (RecordFamily.original _)).ScalarBank (b, 0) scalar)) :
    orbitSeedTable orders scalar fixed b = orbitSeedTable orders scalar fixed' b := by
  refine layoutTable_congr fun j => ?_
  by_cases h : ∃ i, (paths i).layouts = (paths j).layouts ∧
      Nonempty (((sel i).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar)
  swap
  · rw [orbitOwnerRow_eq_nil orders scalar fixed _ b h,
      orbitOwnerRow_eq_nil orders scalar fixed' _ b (mt (hb j).mpr h)]
  obtain ⟨i, hi, hbi⟩ := h
  obtain ⟨i', hi', hbi'⟩ := (hb j).mp ⟨i, hi, hbi⟩
  rw [← hi, orbitOwnerRow_eq orders scalar fixed i b hbi, hi, ← hi',
    orbitOwnerRow_eq orders scalar fixed' i' b hbi',
    ownerList_eq_of_layouts orders scalar (hi.trans hi'.symm) _ _ _ hbi hbi']

/-- A row of the seed table is the empty row or the owner row of the layout bits of a summand,
as seeds. -/
private theorem getD_orbitSeedTable_eq (b : Fin (B.outputBases t n)) (l : ℕ) :
    (orbitSeedTable orders scalar fixed b).getD l [] = [] ∨
      ∃ j, (orbitSeedTable orders scalar fixed b).getD l [] =
        (orbitOwnerRow orders scalar fixed (paths j).layouts b).map fun u =>
          (⟨u.1, List.ofFn u.2⟩ : OwnerSeed) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (orbitSeedTable orders scalar fixed b)[l]? with
  | none => exact .inl rfl
  | some row => exact mem_layoutTable (List.mem_of_getElem? h)

/-- **A row of the seed table has at most `divisor B.degrees ^ t` seeds**, one per owner of the
base. -/
theorem length_getD_orbitSeedTable_le (b : Fin (B.outputBases t n)) (l : ℕ) :
    ((orbitSeedTable orders scalar fixed b).getD l []).length ≤ divisor B.degrees ^ t := by
  rcases getD_orbitSeedTable_eq orders scalar fixed b l with h | ⟨j, h⟩ <;> rw [h]
  · exact Nat.zero_le _
  · exact (List.length_map ..).trans_le (length_orbitOwnerRow_le orders scalar fixed _ b)

/-- **Every seed of the seed table has a cursor below the size `n` of the input level.** -/
theorem cursor_lt_of_mem_getD_orbitSeedTable {b : Fin (B.outputBases t n)} {l : ℕ}
    {p : OwnerSeed} (hp : p ∈ (orbitSeedTable orders scalar fixed b).getD l []) : p.cursor < n := by
  rcases getD_orbitSeedTable_eq orders scalar fixed b l with h | ⟨j, h⟩ <;> rw [h] at hp
  · cases hp
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    exact u.1.isLt

/-- **Every seed of the seed table has a lane base of `B.inputLanes r t` bits.** -/
theorem length_laneBase_of_mem_getD_orbitSeedTable {b : Fin (B.outputBases t n)} {l : ℕ}
    {p : OwnerSeed} (hp : p ∈ (orbitSeedTable orders scalar fixed b).getD l []) :
    p.laneBase.length = B.inputLanes r t := by
  rcases getD_orbitSeedTable_eq orders scalar fixed b l with h | ⟨j, h⟩ <;> rw [h] at hp
  · cases hp
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    exact List.length_ofFn

/-- **The seeds of the owners of a summand.** In stage orders that transport the shrinking owner
orders, let `u` be an owner of the bundle of a summand `j` at a terminal position `x`, in a bank
into `scalar`, numbered `i` by the bundle, and let some summand with the layout bits of `j` have a
bank at the base `(x.1, 0)`. Then the row of the seed table of `x.1` at the value of the layout
bits of `j` has an `i`-th seed, its cursor is the cursor of `u`, and the bitwise exclusive or of
its lane base with the input lane of `x.2` lists the lane of `u`. -/
theorem owner_eq_orbitSeedTable (hown : orders.ShrinkOwnersShift) (j : I)
    (x : NumberedPosition (B.outputBases t n) r)
    (hb : ∃ i, (paths i).layouts = (paths j).layouts ∧
      Nonempty (((sel i).prepared (RecordFamily.original _)).ScalarBank (x.1, 0) scalar))
    (bank : ((sel j).prepared (RecordFamily.original _)).ScalarBank x scalar)
    (u : {u // (paths j).place u = x}) :
    let seeds := (orbitSeedTable orders scalar fixed x.1).getD
      (BitString.lsbValue (paths j).layouts.flatten) []
    let i : ℕ := ((sel j).bundle orders _ (AddrOrder.original _) x bank).owners u
    i < seeds.length ∧ (seeds.getD i ⟨0, []⟩).cursor = u.val.1 ∧
      List.zipWith xor (seeds.getD i ⟨0, []⟩).laneBase
          (List.ofFn (B.iterationLaneEmbed r t x.2)) = List.ofFn u.val.2 := by
  intro seeds i
  set row := orbitOwnerRow orders scalar fixed (paths j).layouts x.1
  have hs : seeds = row.map fun u => (⟨u.1, List.ofFn u.2⟩ : OwnerSeed) :=
    getD_orbitSeedTable orders scalar fixed j x.1
  have h := ofFn_owners_eq_orbitOwnerRow orders scalar fixed hown j x hb bank
  have hlt := (((sel j).bundle orders _ (AddrOrder.original _) x bank).owners u).isLt
  have hrow : i < row.length := by
    have hlen := congrArg List.length h
    rw [List.length_ofFn, List.length_map] at hlen
    exact hlen ▸ hlt
  have hu := List.getElem_of_eq h (by rwa [List.length_ofFn])
  rw [List.getElem_ofFn, List.getElem_map] at hu
  simp only [Fin.eta, Equiv.symm_apply_apply] at hu
  have hseed : seeds.getD i ⟨0, []⟩ = ⟨row[i].1, List.ofFn row[i].2⟩ := by
    rw [hs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrow,
      Option.map_some, Option.getD_some]
  refine ⟨by rwa [hs, List.length_map], ?_, ?_⟩
  · rw [hseed, hu]
    rfl
  · rw [hseed, ← BitString.ofFn_add, hu]
    rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
