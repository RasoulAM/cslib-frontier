/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.NatFarkas

/-!
# Shared Word-RAM B-Tree Scratch Registers, Inner Loops, and Node-Header Scanner

Internal infrastructure shared privately across the B-tree lookup, split, and insertion modules
(never re-exported publicly by `CslibFrontier.DataStructure.BTree.WordRAM`):

* Scratch register indices `rZero..rTmp2` (`Fin 20` slots `5..19`).
* Arena address and frame helpers (`stride_le_arena`, `nodeAddr_add_le_arena`, `nodeAddr_eq_add`,
  `nodeAddr_add_le_of_lt`, `outside_node_of_not_mem_arena`, `mem_and_modifies`) and slot-count
  order helpers (`slotCount_le`, `keyAt_gt_of_slotCount_not_hit`).
* Bounded array-copy wrapper `copyArrayCode` (`copyArrayCode_preserves`, `copyArrayCode_spec`),
  backward-shift loop `shiftLoop` (`shiftLoop_spec`), `advanceSrc` for moving between node arrays,
  within-node key scan `slotScanLoop` (`slotScanLoop_spec`), and combined node-header + key-scan
  routine `loadAndScan` (`loadAndScan_spec`).
* Shared pieces of the root-to-leaf queries: the root setup `loadRoot` (`loadRoot_spec`), the
  descend-or-stop step `lookupDescendOrStop` (`lookupDescendOrStop_spec`,
  `lookupDescendOrStop_preserves`), and the empty answer `Rep.query_none`.
* The root-to-leaf descent loop `descendLoop` (`descendLoop_exit`, `descendLoop_iter`) of lookup
  and insertion.
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

/-- Scratch register holding constant `0`. -/
abbrev rZero : Fin 20 := 5
/-- Scratch register holding constant `1`. -/
abbrev rOne : Fin 20 := 6
/-- Scratch register holding `nodeStride t = 6 * t`. -/
abbrev rStride : Fin 20 := 7
/-- Scratch register holding the current node index `u`. -/
abbrev rCur : Fin 20 := 8
/-- Scratch register holding the child node index `c`. -/
abbrev rChild : Fin 20 := 9
/-- Scratch register holding the allocated node count `cnt`. -/
abbrev rCnt : Fin 20 := 10
/-- Scratch register holding the scanned key slot `slot`. -/
abbrev rSlot : Fin 20 := 11
/-- Scratch register holding the current node's key count `m`. -/
abbrev rNumK : Fin 20 := 12
/-- Scratch register holding a source array address. -/
abbrev rSrc : Fin 20 := 13
/-- Scratch register holding a destination array address or upper bound. -/
abbrev rDst : Fin 20 := 14
/-- Scratch register holding a loop limit `N`. -/
abbrev rLim : Fin 20 := 15
/-- Scratch register holding a loop counter `j`. -/
abbrev rIdx : Fin 20 := 16
/-- Scratch register holding the loop-continuation flag (`1` active, `0` done). -/
abbrev rActive : Fin 20 := 17
/-- Temporary arithmetic/address scratch register 1. -/
abbrev rTmp1 : Fin 20 := 18
/-- Temporary arithmetic/address scratch register 2. -/
abbrev rTmp2 : Fin 20 := 19

/-- One node stride `6 * t` fits inside any non-empty arena capacity `1 ≤ capNodes`. -/
theorem stride_le_arena {base capNodes t : ℕ} (hcap : 1 ≤ capNodes) :
    6 * t ≤ base + arenaWords t capNodes := by
  have hmul : 6 * t ≤ capNodes * nodeStride t := Nat.le_mul_of_pos_left (6 * t) hcap
  nat_farkas [show arenaWords t capNodes = 2 + capNodes * nodeStride t from rfl]

/-- Every offset `o ≤ 6 * t` within node `u < capNodes` lies within `base + arenaWords t capNodes`.
-/
theorem nodeAddr_add_le_arena {base capNodes t u o : ℕ}
    (hu : u < capNodes) (ho : o ≤ 6 * t) :
    nodeAddr base t u + o ≤ base + arenaWords t capNodes := by
  have hmul : u * nodeStride t + nodeStride t ≤ capNodes * nodeStride t := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (nodeStride t) hu
  nat_farkas [show nodeStride t = 6 * t from rfl,
    show nodeAddr base t u = base + 2 + u * nodeStride t from rfl,
    show arenaWords t capNodes = 2 + capNodes * nodeStride t from rfl]

/-- Expanding `base + u * (6 * t) + 1 + 1` to `nodeAddr base t u` for Word-RAM arithmetic. -/
theorem nodeAddr_eq_add (base t u : ℕ) :
    base + u * (6 * t) + 1 + 1 = nodeAddr base t u := by
  nat_farkas [show nodeAddr base t u = base + 2 + u * (6 * t) from rfl]

/-- Strictly smaller node indices occupy disjoint prefixes (`nodeAddr u + 6 * t ≤ nodeAddr v`). -/
theorem nodeAddr_add_le_of_lt {base t u v : ℕ} (huv : u < v) :
    nodeAddr base t u + 6 * t ≤ nodeAddr base t v := by
  have hmul : u * nodeStride t + nodeStride t ≤ v * nodeStride t := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (nodeStride t) huv
  nat_farkas [show nodeStride t = 6 * t from rfl,
    show nodeAddr base t u = base + 2 + u * nodeStride t from rfl,
    show nodeAddr base t v = base + 2 + v * nodeStride t from rfl]

/-- Any address outside the arena footprint lies outside node `u < capNodes`. -/
theorem outside_node_of_not_mem_arena {base capNodes t u a : ℕ} (hu : u < capNodes)
    (ha : a ∉ (Block.mk base (arenaWords t capNodes)).footprint) :
    a < nodeAddr base t u ∨ nodeAddr base t u + nodeStride t ≤ a := by
  have hlo := base_lt_nodeAddr base t u 0
  have hhi := nodeAddr_add_le_arena (base := base) hu (o := 6 * t) le_rfl
  have hst : nodeStride t = 6 * t := rfl
  simp only [Block.mem_footprint, Block.Owns, not_and_or, not_le, not_lt] at ha
  exact ha.imp (fun _ => by nat_farkas) fun _ => by nat_farkas

/-- Transport a `Modifies` proof across a memory equality `m₁ = f` inside a postcondition. -/
theorem mem_and_modifies {s : Finset ℕ} {m₀ m₁ f : ℕ → ℕ} {P : Prop}
    (heq : m₁ = f) (hmod : Modifies s m₀ f) (hP : P) :
    m₁ = f ∧ Modifies s m₀ m₁ ∧ P :=
  ⟨heq, heq ▸ hmod, hP⟩

/-- `slotCount base t mem u k j` never exceeds the scan length `j`. -/
theorem slotCount_le (base t : ℕ) (mem : ℕ → ℕ) (u k j : ℕ) :
    slotCount base t mem u k j ≤ j := by
  induction j with
  | zero => simp [slotCount]
  | succ n ihn => dsimp only [slotCount]; split_ifs <;> nat_farkas

/-- When `slot = slotCount base t mem u k m` is not an exact hit on a strictly sorted node, every
key at index `i ≥ slot` (`i < m`) is strictly greater than `k`. -/
theorem keyAt_gt_of_slotCount_not_hit {base t u k m : ℕ} {mem : ℕ → ℕ}
    (hstrict : ∀ ⦃i j⦄, i < j → j < m → keyAt base t mem u i < keyAt base t mem u j)
    (hhit : ¬(slotCount base t mem u k m < m ∧
      keyAt base t mem u (slotCount base t mem u k m) = k)) :
    ∀ i, slotCount base t mem u k m ≤ i → i < m → k < keyAt base t mem u i := by
  set slot := slotCount base t mem u k m
  have hsc := slotCount_spec (k := k) (fun _ _ h1 h2 => hstrict h1 h2) m le_rfl
  intro i hge hi
  have hsl_lt : slot < m := lt_of_le_of_lt hge hi
  have hlt_s : k < keyAt base t mem u slot :=
    Nat.lt_of_le_of_ne (hsc.2.2 slot le_rfl hsl_lt) fun heq => hhit ⟨hsl_lt, heq.symm⟩
  exact (eq_or_lt_of_le hge).elim (fun h => h ▸ hlt_s) fun h => hlt_s.trans (hstrict h hi)

private abbrev copyRegMap : Fin 7 → Fin 20 :=
  ![rSrc, rDst, rLim, rIdx, rTmp1, rTmp2, rOne]

private theorem copyRegMap_injective : Function.Injective copyRegMap := by decide

/-- Copy `rLim` words from `rSrc` to `rDst` via `ArrayCopy.program`, restoring `rOne = 1`. -/
def copyArrayCode : Code .standard 20 := ram[
  ⟪ArrayCopy.program.rename copyRegMap⟫;
  rOne ← #1 ]

/-- `copyArrayCode` preserves every register outside `rIdx`, `rTmp1`, `rTmp2`, `rOne`. -/
theorem copyArrayCode_preserves :
    ∀ reg : Fin 20, reg ∉ ([rIdx, rTmp1, rTmp2, rOne] : List (Fin 20)) →
      copyArrayCode.Preserves reg := by
  decide

/-- Specification of `copyArrayCode` on separated or identical ranges of length `N`. -/
theorem copyArrayCode_spec {w srcBase dstBase N : ℕ} {x : Data 20}
    (hbdd : x.Bounded w)
    (ho : x.regs rOne = 1) (hsrc : x.regs rSrc = srcBase)
    (hdst : x.regs rDst = dstBase) (hlim : x.regs rLim = N)
    (hf_src : Fits w (srcBase + N)) (hf_dst : Fits w (dstBase + N))
    (hdisj : srcBase + N ≤ dstBase ∨ dstBase + N ≤ srcBase ∨ srcBase = dstBase) :
    ∃ y, ExecWithin w copyArrayCode x y (7 * N + 5) ∧
      y.Bounded w ∧
      y.mem = ArrayCopy.copyPrefix x.mem srcBase dstBase N ∧
      ∀ reg : Fin 20, reg ∉ ([rIdx, rTmp1, rTmp2] : List (Fin 20)) → y.regs reg = x.regs reg := by
  have h1 : Fits w 1 := ho ▸ hbdd.1 rOne
  apply WP.exists_execWithin_preserves copyArrayCode_preserves
  refine WP.bounded hbdd ?_
  unfold copyArrayCode
  wram_call (ArrayCopy.exec_of_separated_or_eq (x.comap copyRegMap) h1
      (hsrc.symm ▸ hlim.symm ▸ hf_src) (hdst.symm ▸ hlim.symm ▸ hf_dst)
      (hsrc.symm ▸ hdst.symm ▸ hlim.symm ▸ hdisj))
    renamed copyRegMap_injective with z ⟨⟨hzm, -⟩, -⟩
  have hlen : x.regs (copyRegMap ArrayCopy.len) = N := hlim
  change z.mem = ArrayCopy.copyPrefix x.mem (x.regs rSrc) (x.regs rDst) (x.regs rLim) at hzm
  rw [hsrc, hdst, hlim] at hzm
  wram_exec * (disch := nat_farkas_disch) []
  exact fun hb => ⟨by nat_farkas, fun hkeep => ⟨hb, hzm, fun reg hnot =>
    (eq_or_ne reg rOne).elim (fun h => by wram_simp [h, ho]) fun hor =>
      hkeep reg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                    exact ⟨hnot.1, hnot.2.1, hnot.2.2, hor⟩)⟩⟩

private def shiftBody : Code .standard 20 := ram[
  rTmp1 ← rDst - rIdx;
  rTmp2 ← rTmp1 - rOne;
  rTmp2 ← rSrc + rTmp2;
  rTmp2 ← *rTmp2;
  rTmp1 ← rSrc + rTmp1;
  *rTmp1 ← rTmp2;
  rIdx ← rIdx + rOne ]

/-- Advance `rSrc` by `2 * rDeg - 1` words to the next array in a node. -/
@[expose] def advanceSrc : Code .standard 20 := ram[
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc + rDeg;
  rSrc ← rSrc - rOne ]

/-- Backward-shift `rLim` elements inside the array at `rSrc` from upper index `rDst`. -/
def shiftLoop : Code .standard 20 := ram[
  rIdx ← #0;
  while rIdx < rLim do [⟪shiftBody⟫] ]

/-- Specification of `shiftLoop`, matching `shiftArrRight arrBase upper count`. -/
theorem shiftLoop_spec {w arrBase upper count : ℕ} {x : Data 20}
    (hbdd : x.Bounded w)
    (ho : x.regs rOne = 1) (hsrc : x.regs rSrc = arrBase)
    (hdst : x.regs rDst = upper) (hlim : x.regs rLim = count)
    (hcount : count ≤ upper)
    (hf_arr : Fits w (arrBase + upper)) :
    ∃ y, ExecWithin w shiftLoop x y (9 * count + 3) ∧
      y.Bounded w ∧
      y.mem = shiftArrRight arrBase upper count x.mem ∧
      ∀ reg : Fin 20, reg ∉ ([rIdx, rTmp1, rTmp2] : List (Fin 20)) → y.regs reg = x.regs reg := by
  apply WP.exists_execWithin_preserves
    (P := fun reg => reg ∉ ([rIdx, rTmp1, rTmp2] : List (Fin 20))) (by decide)
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [shiftLoop]
  wram_loop_count (fun j z => z.mem = shiftArrRight arrBase upper j x.mem) limit count cost 7 [hlim]
  · rfl
  · intro k hk v m hidx hmem_z
    wram_exec * (disch := nat_farkas_disch) [shiftBody, ho, hsrc, hdst, hidx]
    wram_simp (disch := nat_farkas_disch) [Data.set_mem, Data.write_mem, shiftArrRight, hmem_z,
      show upper - k - 1 = upper - 1 - k by nat_farkas]
  · exact fun v m _ hymem hb => ⟨by nat_farkas, fun hkeep => ⟨hb, hymem, hkeep⟩⟩

private def slotScanBody : Code .standard 20 := ram[
  rTmp1 ← rSrc + rIdx;
  rTmp2 ← *rTmp1;
  if rTmp2 < rKey then [
    rSlot ← rSlot + rOne
  ] else [
    rZero ← #0
  ];
  rIdx ← rIdx + rOne ]

/-- Scan `rLim` keys starting at `rSrc`, counting keys strictly less than `rKey` into `rSlot`. -/
def slotScanLoop : Code .standard 20 := ram[
  rSlot ← #0;
  rIdx ← #0;
  while rIdx < rLim do [⟪slotScanBody⟫] ]

/-- Specification of `slotScanLoop`, computing `slotCount base t x.mem u k m` in `rSlot`. -/
theorem slotScanLoop_spec {w base t u k m : ℕ} {x : Data 20}
    (hbdd : x.Bounded w)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hkey : x.regs rKey = k)
    (hsrc : x.regs rSrc = nodeAddr base t u + 2)
    (hlim : x.regs rLim = m)
    (hf_keys : Fits w (nodeAddr base t u + 2 + m)) :
    ∃ y, ExecWithin w slotScanLoop x y (8 * m + 4) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rSlot = slotCount base t x.mem u k m ∧
      y.regs rZero = 0 ∧
      ∀ reg : Fin 20, reg ∉ ([rSlot, rIdx, rTmp1, rTmp2, rZero] : List (Fin 20)) →
        y.regs reg = x.regs reg := by
  apply WP.exists_execWithin_preserves
    (P := fun reg => reg ∉ ([rSlot, rIdx, rTmp1, rTmp2, rZero] : List (Fin 20))) (by decide)
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [slotScanLoop]
  wram_loop_count
    (fun j z => z.mem = x.mem ∧ z.regs rSlot = slotCount base t x.mem u k j ∧ z.regs rZero = 0)
    limit m cost 6 [hlim, slotCount, hz]
  · intro j hj v m' hidx ⟨hmem_z, hslot_z, hz_z⟩
    have := slotCount_le base t x.mem u k j
    have hkj : m' (nodeAddr base t u + 2 + j) = keyAt base t x.mem u j := congrFun hmem_z _
    wram_exec * (disch := nat_farkas_disch) [slotScanBody, ho, hkey, hsrc, hidx, hslot_z, hkj]
    all_goals wram_simp (disch := nat_farkas_disch) [hmem_z, hslot_z, hz_z, slotCount, hc]
  · exact fun v m' _ ⟨hymem, hyslot, hyz⟩ hb =>
      ⟨by nat_farkas, fun hkeep => ⟨hb, hymem, hyslot, hyz, hkeep⟩⟩

private def loadNodeHeader : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rTmp1 ← rSrc + rOne;
  rNumK ← *rTmp1;
  rSrc ← rTmp1 + rOne;
  rLim ← rNumK ]

/-- Load `rNumK = numKeys u` and `rSrc = nodeAddr u + 2` for `rCur = u`, then scan `rSlot`. -/
def loadAndScan : Code .standard 20 := ram[
  ⟪loadNodeHeader⟫;
  ⟪slotScanLoop⟫ ]

/-- Specification of `loadAndScan` on node `u < capNodes`. -/
theorem loadAndScan_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k) (hcur : x.regs rCur = u) :
    let m := numKeys base t x.mem u
    ∃ y, ExecWithin w loadAndScan x y (8 * m + 12) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧ y.regs rCur = u ∧
      y.regs rSrc = nodeAddr base t u + 2 ∧
      y.regs rNumK = m ∧
      y.regs rSlot = slotCount base t x.mem u k m ∧
      ∀ reg : Fin 20,
        reg ∉ ([rSrc, rNumK, rLim, rSlot, rIdx, rTmp1, rTmp2, rZero] : List (Fin 20)) →
          y.regs reg = x.regs reg := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hna := nodeAddr_eq_add base t u
  have hnk : x.mem (nodeAddr base t u + 1) = numKeys base t x.mem u := rfl
  have hf_keys : Fits w (nodeAddr base t u + 2 + numKeys base t x.mem u) := by nat_farkas
  apply WP.exists_execWithin_preserves
    (P := fun reg => reg ∉ ([rSrc, rNumK, rLim, rSlot, rIdx, rTmp1, rTmp2, rZero] : List (Fin 20)))
    (by decide)
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [loadAndScan, loadNodeHeader, hna]
  wram_call (slotScanLoop_spec (base := base) (t := t) (u := u) (k := k) (hf_keys := hf_keys))
    with y ⟨-, hymem, hyslot, hyz, hreg⟩
  case hbdd =>
    have := hnk ▸ hbdd.2 _
    wram_bounded <;> nat_farkas
  simp only [Data.set_mem] at hymem hyslot
  refine fun hb => ⟨by nat_farkas, fun hkeep =>
    ⟨hb, hymem, hyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hyslot, hkeep⟩⟩
  all_goals regs_frame

/-- With `rSrc = nodeAddr u + 2`, move `rCur` to child `rSlot` of an interior node `u`, or clear
`rActive` at a leaf. -/
def lookupDescendOrStop : Code .standard 20 := ram[
  rTmp1 ← rSrc - rOne;
  rTmp1 ← rTmp1 - rOne;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rSlot;
    rCur ← *rTmp1
  ] else [
    rActive ← #0
  ] ]

/-- `lookupDescendOrStop` writes only `rTmp1`, `rTmp2`, `rCur` and `rActive`. -/
theorem lookupDescendOrStop_preserves :
    ∀ reg : Fin 20, reg ∉ ([rTmp1, rTmp2, rCur, rActive] : List (Fin 20)) →
      lookupDescendOrStop.Preserves reg := by
  decide

/-- Specification of `lookupDescendOrStop` on node `u < capNodes` and child slot `slot`. -/
theorem lookupDescendOrStop_spec {w base capNodes t u slot : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hslot : slot ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hdeg : x.regs rDeg = t)
    (hsrc : x.regs rSrc = nodeAddr base t u + 2) (hslot_reg : x.regs rSlot = slot) :
    ∃ y, ExecWithin w lookupDescendOrStop x y 10 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rBase = x.regs rBase ∧
      y.regs rDeg = t ∧ y.regs rStride = x.regs rStride ∧ y.regs rKey = x.regs rKey ∧
      y.regs rFound = x.regs rFound ∧ y.regs rVal = x.regs rVal ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u slot ∧ y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  set au := nodeAddr base t u
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [lookupDescendOrStop,
    id (by nat_farkas : au + 2 - 1 - 1 = au), id (by nat_farkas : au + t + t + t + t = au + 4 * t)]
  all_goals refine fun hb => ⟨by nat_farkas, hb, rfl, ?_⟩
  all_goals wram_simp * (disch := nat_farkas_disch) [leafFlag, childAt, hc, au]

/-- Load the root: set `rZero = 0`, `rOne = 1` and `rCnt` to the node count, and for a nonempty
arena set `rStride = 6 * rDeg`, `rCur` to the root and `rActive = 1`; clear `rActive` for the
empty arena. -/
def loadRoot : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rTmp1 ← rBase + rOne;
  rCnt ← *rTmp1;
  if rCnt = rZero then [
    rActive ← #0
  ] else [
    rStride ← rDeg + rDeg;
    rTmp1 ← rStride + rStride;
    rStride ← rStride + rTmp1;
    rCur ← *rBase;
    rActive ← #1
  ] ]

/-- Specification of `loadRoot` on a represented tree. -/
theorem loadRoot_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w loadRoot x y 11 ∧
      y.Bounded w ∧ y.mem = x.mem ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      (tr = .leaf ∧ y.regs rActive = 0 ∨
        y.regs rStride = 6 * t ∧ y.regs rCur = x.mem base ∧ y.regs rActive = 1 ∧
          ∃ l, tr = readTree l base t x.mem (x.mem base) ∧
            ValidNode l base t x.mem (x.mem base) ∧ SortedNode l base t x.mem (x.mem base) ∧
            readNodeSet l base t x.mem (x.mem base) ⊆ Finset.range capNodes) ∧
      ∀ reg : Fin 20,
        reg ∉ ([rZero, rOne, rTmp1, rCnt, rStride, rCur, rActive] : List (Fin 20)) →
          y.regs reg = x.regs reg := by
  have ⟨hbdd, ht, hbase, hdeg, hfit, hcnt_le, hspec⟩ := hr
  have h2 : 2 ≤ arenaWords t capNodes := Nat.le_add_right 2 _
  apply WP.exists_execWithin_preserves
    (P := fun reg => reg ∉ ([rZero, rOne, rTmp1, rCnt, rStride, rCur, rActive] : List (Fin 20)))
    (by decide)
  refine WP.bounded hbdd ?_
  rcases hspec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · wram_exec * (disch := nat_farkas_disch) [loadRoot, hcnt0]
    refine fun hb => ⟨by nat_farkas, fun hkeep => ⟨hb, rfl, ?_, ?_, Or.inl ⟨rfl, ?_⟩, hkeep⟩⟩
    all_goals regs_frame
  · have hst_le := stride_le_arena (base := base) (t := t) (by nat_farkas : 1 ≤ capNodes)
    wram_exec * (disch := nat_farkas_disch) [loadRoot,
      id (by nat_farkas : x.mem (base + 1) ≠ 0),
      id (by nat_farkas : t + t + (t + t + (t + t)) = 6 * t)]
    refine fun hb => ⟨by nat_farkas, fun hkeep => ⟨hb, rfl, ?_, ?_, Or.inr ⟨?_, ?_, ?_, l, rfl,
      hv, hs, hrange.trans (Finset.range_mono hcnt_le)⟩, hkeep⟩⟩
    all_goals regs_frame

/-- The outcome of an order query with no answer: `Rep` and memory are kept, and the result
registers `rFound`, `rKey` and `rVal` are `0`. -/
theorem Rep.query_none {base capNodes t w : ℕ} {tr : BTree ℕ ℕ} {x y : Data 20}
    {q : Option (ℕ × ℕ)} (hr : Rep base capNodes t w tr x) (hq : q = none)
    (hb : y.Bounded w) (hmem : y.mem = x.mem)
    (hbase : y.regs rBase = x.regs rBase) (hdeg : y.regs rDeg = x.regs rDeg)
    (hf : y.regs rFound = 0) (hk : y.regs rKey = 0) (hv : y.regs rVal = 0) :
    Rep base capNodes t w tr y ∧ y.mem = x.mem ∧
      y.regs rFound = (if q.isSome then 1 else 0) ∧
      y.regs rKey = (q.map Prod.fst).getD 0 ∧ y.regs rVal = (q.map Prod.snd).getD 0 := by
  subst hq
  exact ⟨hr.of_frame hb hmem hbase hdeg, hmem, hf, hk, hv⟩

/-- `lookupDescendOrStop` does not read the runtime word width `w`. -/
theorem not_readsWidth_lookupDescendOrStop : ¬lookupDescendOrStop.ReadsWidth := by decide

/-- `lookupDescendOrStop` is deterministic (`rand`-free). -/
theorem isRandFree_lookupDescendOrStop : lookupDescendOrStop.IsRandFree := by decide

/-- `loadRoot` does not read the runtime word width `w`. -/
theorem not_readsWidth_loadRoot : ¬loadRoot.ReadsWidth := by decide

/-- `loadRoot` is deterministic (`rand`-free). -/
theorem isRandFree_loadRoot : loadRoot.IsRandFree := by decide

theorem not_readsWidth_copyArrayCode : ¬copyArrayCode.ReadsWidth := by decide
theorem isRandFree_copyArrayCode : copyArrayCode.IsRandFree := by decide
theorem not_readsWidth_shiftLoop : ¬shiftLoop.ReadsWidth := by decide
theorem isRandFree_shiftLoop : shiftLoop.IsRandFree := by decide
theorem not_readsWidth_loadAndScan : ¬loadAndScan.ReadsWidth := by decide
theorem isRandFree_loadAndScan : loadAndScan.IsRandFree := by decide

/-- The root-to-leaf descent loop shared by lookup and insertion: run `stp` while `rActive` is
set (`while rZero < rActive`). -/
@[expose] def descendLoop (stp : Code .standard 20) : Code .standard 20 := ram[
  while rZero < rActive do [⟪stp⟫] ]

/-- With `rActive = 0` the descent loop exits at once. -/
theorem descendLoop_exit {w : ℕ} {stp : Code .standard 20} {x : Data 20}
    (hact : x.regs rActive = 0) : ExecWithin w (descendLoop stp) x x 2 :=
  ExecWithin.loop_exit (by simp only [Cond.holds_lt, hact, Nat.not_lt_zero, not_false_eq_true])

/-- From `rActive = 1` the descent loop runs `stp` once and then the rest of the loop, for `2`
more instructions. -/
theorem descendLoop_iter {w T₁ T₂ : ℕ} {stp : Code .standard 20} {x y z : Data 20}
    (hz : x.regs rZero = 0) (hact : x.regs rActive = 1) (hstep : ExecWithin w stp x y T₁)
    (hrest : ExecWithin w (descendLoop stp) y z T₂) :
    ExecWithin w (descendLoop stp) x z (T₁ + T₂ + 2) :=
  hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one]) hrest

end Cslib.DataStructure.BTree.WordRAM
