/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Push
public import CslibFrontier.DataStructure.Succinct.WordRAM.BitTable
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.RealizeStore
import CslibFrontier.Tactic.StrideOmega

/-!
# Port-Polymorphic Per-Root Overflow Stacks and Four-Field Slot Accessors

Intermediate building block toward `#5349` (original Word-RAM formalization infrastructure).
Implements `numRoots` bounded per-root LIFO overflow stacks backed by a bit-packed counter and slot
slice on a writable metadata port `pReh` together with the upper half `[numRoots, 2 * numRoots)` of
a shared `RootPool` on a distinct writable value-pool port `pPool`, supporting in-place global
rehashing of the small-redundancy dynamic dictionary ([LiLiangYuZhou2024, Section 5.5 and
Appendix C], `arXiv:2310.20536v1`, PDF pp. 34–35 / printed pp. 33–34 and PDF pp. 44–45 / printed
pp. 43–44). Appendix C (PDF p. 45 / printed p. 44) states immediate whole-dictionary reconstruction
on overflow or underflow without specifying per-root LIFO overflow stacks; these stacks are this
formalization's in-place staging mechanism.

Each slot packs four fields `(xL, q, kv, isNew)` of widths `(xLBits, qBits, kvBits, 1)` read and
written individually so every field stays within `w` bits even when the combined `slotBits` exceeds
`w`. The flat `readOvSlotProg` and `writeOvSlotProg` helpers also serve standalone per-root
departure staging buffers in follow-up global-rehash code under `#5349`.

## Main definitions

* `OvSlot`, `encOvSlot`, `OvEntry`, `encOvEntry`: `4`-word packed metadata slot `(xL, q, kv, isNew)`
  and `5`-word full overflow entry `(xL, q, kv, isNew, mv)` with their encodings.
* `OvEnv`, `encOvEnv`, `OvEnv.cntEndBit`, `OvEnv.slotsEndBit`, `OvEnv.slotPos`, `OvEnv.Valid`:
  `19`-word runtime descriptor wrapping `RootPoolEnv`, encoding, bit-offset helpers, and validity.
* `readOvSlot`, `OvSlotFits`, `readOvSlotProg`, `writeOvSlotProg`, `OvSlotAccessPre`: pure
  four-field slot reader, field-width bound, flat `Memory.Prog` slot accessors, and safety domain.
* `OvStackRep`, `OvPortsReady`, `OvRehFrame`: per-root overflow-stack invariant, two-port readiness,
  and metadata-port framing predicate.
* `initOvCntsProg`, `InitOvCntsPre`, `ovPushProg`, `OvPushPre`, `ovPopProg`, `OvPopPre`:
  port-polymorphic `Store.Prog` zero-initialization, push, and pop operations and safety domains.

## Main results

* `readOvSlot_congr`, `OvStackRep.congr_bits`, `OvStackRep.congr_pool`: bitstream and pool-bucket
  framing for `readOvSlot` and `OvStackRep`.
* `readOvSlotProg_framedTriple`, `one_le_memoryCost_readOvSlotProg`, `realizesBounded_readOvSlot`,
  `writeOvSlotProg_framedTriple`, `realizesBounded_writeOvSlot`: `8`- and `16`-step framed triples,
  positive read-cost bound, and zero-work realizations.
* `initOvCntsProg_storeTriple`, `realizes_initOvCnts`, `ovPushProg_storeTriple`, `realizes_ovPush`,
  `ovPopProg_storeTriple`, `realizes_ovPop`: paired safety, `StoreTriple` specifications, and
  zero-work exact-basis realizations for overflow-stack operations.

## Implementation notes

* Keeping this module polymorphic over `(pReh, pPool)` avoids depending on any concrete outer
  layout or adapter-tree module, so it elaborates directly above `RootPool` and `BitTable`.
* All stack writes preserve bits outside `[cntOff, slotsEndBit)` and words at or above
  `packedWords rehBits 1 w` on `pReh`, leaving sibling prefix-count and staging slices untouched
  (any gap inside `[cntEndBit, slotsOff)` is not separately framed).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.GlobalRehash

open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Succinct.WordRAM
  (PreservesBitsOutside fillBitsProg fillBitsProg_framedTriple readBitsRO readBitsROPre_of_packed
    readBitsRO_storeTriple realizesBounded_fillBits realizes_readBitsRO clientResult_readBitsRO
    clientState_readBitsRO)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple)
open scoped BigOperators

/-! ## Records, environment, and four-field slot accessors -/

/-- Four-word metadata record `(xL, q, kv, isNew)` packed into one overflow or staging slot. -/
structure OvSlot where
  /-- Left component `xL` of the level-`1` primitive identifier. -/
  xL : ℕ
  /-- Quotient component `q` of the level-`1` primitive identifier. -/
  q : ℕ
  /-- Value spillover tag `k_v`. -/
  kv : ℕ
  /-- Single-bit marker (`1` for entries already routed under the new level-`0` seed). -/
  isNew : ℕ
  deriving DecidableEq

/-- Faithful four-word encoding of `OvSlot`. -/
word_enc_structure encOvSlot : OvSlot where
  xL : wordWords, q : wordWords, kv : wordWords, isNew : wordWords

instance : WordEncoding OvSlot := ⟨4, encOvSlot⟩

/-- Five-word full overflow entry pairing `(xL, q, kv, isNew)` with its raw value word `mv`. -/
structure OvEntry where
  /-- Left component `xL` of the level-`1` primitive identifier. -/
  xL : ℕ
  /-- Quotient component `q` of the level-`1` primitive identifier. -/
  q : ℕ
  /-- Value spillover tag `k_v`. -/
  kv : ℕ
  /-- Single-bit marker (`1` for entries already routed under the new level-`0` seed). -/
  isNew : ℕ
  /-- Raw `valBits`-bit value word stored in the overflow `RootPool` bucket. -/
  mv : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `OvEntry`. -/
word_enc_structure encOvEntry : OvEntry where
  xL : wordWords, q : wordWords, kv : wordWords, isNew : wordWords, mv : wordWords

instance : WordEncoding OvEntry := ⟨5, encOvEntry⟩

/-- Nineteen-word runtime descriptor for `numRoots` bounded overflow stacks paired with the upper
half `[numRoots, 2 * numRoots)` of `pool`. -/
structure OvEnv where
  /-- Shared `2 * numRoots`-bucket `RootPool` descriptor (`10` words). -/
  pool : RootPoolEnv
  /-- Number of level-`1` roots (overflow bucket `u` lives at `numRoots + u`). -/
  numRoots : ℕ
  /-- Starting bit offset of the `numRoots` stack-length counters on `pReh` (base `0`). -/
  cntOff : ℕ
  /-- Starting bit offset of the `numRoots * cap` packed slots on `pReh` (base `0`). -/
  slotsOff : ℕ
  /-- Bit stride `xLBits + qBits + kvBits + 1` of one packed slot. -/
  slotBits : ℕ
  /-- Maximum number of entries per root overflow stack. -/
  cap : ℕ
  /-- Positive bit width of each stack-length counter. -/
  cntBits : ℕ
  /-- Bit width of the `xL` field (zero allowed). -/
  xLBits : ℕ
  /-- Bit width of the `q` field (zero allowed). -/
  qBits : ℕ
  /-- Bit width of the `kv` field (zero allowed). -/
  kvBits : ℕ
  deriving DecidableEq

/-- Faithful nineteen-word encoding of `OvEnv`. -/
word_enc_structure encOvEnv : OvEnv where
  pool : encRootPoolEnv, numRoots : wordWords, cntOff : wordWords, slotsOff : wordWords,
  slotBits : wordWords, cap : wordWords, cntBits : wordWords, xLBits : wordWords,
  qBits : wordWords, kvBits : wordWords

instance : WordEncoding OvEnv := ⟨19, encOvEnv⟩

namespace OvEnv

/-- Exclusive ending bit offset of the overflow-counter slice. -/
@[expose] def cntEndBit (e : OvEnv) : ℕ :=
  e.cntOff + e.numRoots * e.cntBits

/-- Exclusive ending bit offset of the overflow-slot slice. -/
@[expose] def slotsEndBit (e : OvEnv) : ℕ :=
  e.slotsOff + e.numRoots * e.cap * e.slotBits

/-- Starting bit offset of slot `j` in root `u`'s overflow stack. -/
@[expose] def slotPos (e : OvEnv) (u j : ℕ) : ℕ :=
  e.slotsOff + (u * e.cap + j) * e.slotBits

/-- Validity of `OvEnv` inside a `rehBits`-bit metadata stream and a `poolBits`-bit value pool. -/
structure Valid (e : OvEnv) (w rehBits poolBits valCap rehFr poolFr : ℕ) : Prop where
  /-- Shared pool has `2 * numRoots` buckets. -/
  pool_roots : e.pool.numRoots = 2 * e.numRoots
  /-- Per-root overflow capacity fits in one `RootPool` bucket. -/
  cap_le_table : e.cap ≤ e.pool.tableCap1
  /-- Per-root overflow capacity fits in a `cntBits`-bit counter. -/
  cap_lt_cnt : e.cap < 2 ^ e.cntBits
  /-- Positive counter bit width. -/
  cntBits_pos : 0 < e.cntBits
  /-- Counter bit width fits in one word. -/
  cntBits_le_w : e.cntBits ≤ w
  /-- `xL` field width fits in one word. -/
  xLBits_le_w : e.xLBits ≤ w
  /-- `q` field width fits in one word. -/
  qBits_le_w : e.qBits ≤ w
  /-- `kv` field width fits in one word. -/
  kvBits_le_w : e.kvBits ≤ w
  /-- Slot stride equals the sum of the four field widths. -/
  slotBits_eq : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1
  /-- Counter slice ends at or before the slot slice. -/
  cnt_le_slots : e.cntEndBit ≤ e.slotsOff
  /-- Slot slice ends within `rehBits`. -/
  slots_le_total : e.slotsEndBit ≤ rehBits
  /-- Metadata bitstream length fits in one word. -/
  rehBits_fits : Fits w rehBits
  /-- Metadata bitstream fits below `rehFr`. -/
  reh_fr : packedWords rehBits 1 w ≤ rehFr
  /-- Embedded `RootPoolEnv` is valid at value bound `valCap`. -/
  pool_valid : RootPoolEnvValid w poolBits valCap e.pool
  /-- Embedded `RootPoolEnv` satisfies `RootPoolPtrBounds`. -/
  pool_ptr : RootPoolPtrBounds e.pool
  /-- Value-pool bitstream fits below `poolFr`. -/
  pool_fr : e.pool.streamBase + packedWords poolBits 1 w ≤ poolFr

private theorem Valid.w_eq {e : OvEnv} {w rehBits poolBits valCap rehFr poolFr : ℕ}
    (hv : e.Valid w rehBits poolBits valCap rehFr poolFr) : e.pool.w = w :=
  hv.pool_valid.hw

private theorem Valid.w_pos {e : OvEnv} {w rehBits poolBits valCap rehFr poolFr : ℕ}
    (hv : e.Valid w rehBits poolBits valCap rehFr poolFr) : 0 < w :=
  lt_of_lt_of_le hv.cntBits_pos hv.cntBits_le_w

end OvEnv

/-- Pure four-field read of an `OvSlot` starting at bit offset `pos` (base `0`). -/
@[expose] def readOvSlot (e : OvEnv) (mem : ℕ → ℕ) (pos : ℕ) : OvSlot :=
  let w := e.pool.w
  let p1 := pos + e.xLBits
  let p2 := p1 + e.qBits
  let p3 := p2 + e.kvBits
  ⟨readBitsAt 0 pos e.xLBits w mem,
   readBitsAt 0 p1 e.qBits w mem,
   readBitsAt 0 p2 e.kvBits w mem,
   readBitsAt 0 p3 1 w mem⟩

/-- Every field of `sl` fits strictly within its configured bit width in `e`. -/
@[expose] def OvSlotFits (e : OvEnv) (sl : OvSlot) : Prop :=
  sl.xL < 2 ^ e.xLBits ∧ sl.q < 2 ^ e.qBits ∧ sl.kv < 2 ^ e.kvBits ∧ sl.isNew < 2

/-- `readOvSlot` depends only on bit slices inside `[pos, pos + e.slotBits)`. -/
theorem readOvSlot_congr {e : OvEnv} {mem mem' : ℕ → ℕ} {pos : ℕ}
    (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1)
    (heq : ∀ off width, pos ≤ off → off + width ≤ pos + e.slotBits →
      readBitsAt 0 off width e.pool.w mem' = readBitsAt 0 off width e.pool.w mem) :
    readOvSlot e mem' pos = readOvSlot e mem pos := by
  dsimp only [readOvSlot]
  congr 1
  · exact heq _ _ (by omega) (by omega)
  · exact heq _ _ (by omega) (by omega)
  · exact heq _ _ (by omega) (by omega)
  · exact heq _ _ (by omega) (by omega)

/-- Flat `Memory.Prog` reading a four-field `OvSlot` at bit offset `pos` (`8` memory ops). -/
def readOvSlotProg : OvEnv × ℕ → Memory.Prog OvSlot
  | (e, pos) => do
    let w ← pure e.pool.w
    let p1 ← pure (pos + e.xLBits)
    let p2 ← pure (p1 + e.qBits)
    let p3 ← pure (p2 + e.kvBits)
    let xL ← readBitsAtGenProg ⟨0, pos, e.xLBits, w⟩
    let q ← readBitsAtGenProg ⟨0, p1, e.qBits, w⟩
    let kv ← readBitsAtGenProg ⟨0, p2, e.kvBits, w⟩
    let isNew ← readBitsAtGenProg ⟨0, p3, 1, w⟩
    pure ⟨xL, q, kv, isNew⟩

/-- Flat `Memory.Prog` writing a four-field `OvSlot` at bit offset `pos` (`16` memory ops). -/
def writeOvSlotProg : (OvEnv × ℕ) × OvSlot → Memory.Prog Unit
  | ((e, pos), sl) => do
    let w ← pure e.pool.w
    let p1 ← pure (pos + e.xLBits)
    let p2 ← pure (p1 + e.qBits)
    let p3 ← pure (p2 + e.kvBits)
    writeBitsAtGenProg (⟨0, pos, e.xLBits, w⟩, sl.xL)
    writeBitsAtGenProg (⟨0, p1, e.qBits, w⟩, sl.q)
    writeBitsAtGenProg (⟨0, p2, e.kvBits, w⟩, sl.kv)
    writeBitsAtGenProg (⟨0, p3, 1, w⟩, sl.isNew)

/-- Shared exact-basis safety domain for reading or writing one `OvSlot` at `pos`. -/
@[expose] def OvSlotAccessPre (w : ℕ) : OvEnv × ℕ → Memory.State → Prop
  | (e, pos), s =>
    ∃ rehBits,
      e.pool.w = w ∧ 0 < w ∧
        e.xLBits ≤ w ∧ e.qBits ≤ w ∧ e.kvBits ≤ w ∧
        e.slotBits = e.xLBits + e.qBits + e.kvBits + 1 ∧
        pos + e.slotBits ≤ rehBits ∧ Fits w rehBits ∧
        packedWords rehBits 1 w ≤ s.frontier

/-- Paired safety and `8`-step framed triple for `readOvSlotProg`. -/
theorem readOvSlotProg_framedTriple {w rehBits pos : ℕ} {e : OvEnv} {s : Memory.State}
    (hw_eq : e.pool.w = w)
    (hx : e.xLBits ≤ w) (hq : e.qBits ≤ w) (hk : e.kvBits ≤ w)
    (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1)
    (hbd : pos + e.slotBits ≤ rehBits) (hfit : Fits w rehBits)
    (hfr : packedWords rehBits 1 w ≤ s.frontier) :
    OvSlotAccessPre w (e, pos) s ∧
      Memory.FramedTriple w s (readOvSlotProg (e, pos)) 8 ∅ fun sl s' =>
        sl = readOvSlot e s.mem pos ∧ s' = s := by
  have hw_pos : 0 < w := hfit.lt_of_pow_le (by omega)
  refine ⟨⟨rehBits, hw_eq, hw_pos, hx, hq, hk, hsb, hbd, hfit, hfr⟩, ?_⟩
  dsimp only [readOvSlotProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, hw_eq]
  have hfr0 : 0 + packedWords rehBits 1 w ≤ s.frontier := (Nat.zero_add _).symm ▸ hfr
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 6) hw_pos 0 pos e.xLBits (by omega) hfr0 ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos 0 (pos + e.xLBits) e.qBits
    (by omega) hfr0 ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hw_pos 0 (pos + e.xLBits + e.qBits) e.kvBits
    (by omega) hfr0 ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw_pos 0
    (pos + e.xLBits + e.qBits + e.kvBits) 1 (by omega) hfr0 ?_
  refine Memory.FramedTriple.pure ⟨?_, rfl⟩
  dsimp only [readOvSlot]
  rw [hw_eq]

/-- Every execution of `readOvSlotProg` performs at least one memory operation. -/
theorem one_le_memoryCost_readOvSlotProg (x : OvEnv × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (readOvSlotProg x) s := by
  rcases x with ⟨e, pos⟩
  dsimp only [readOvSlotProg]
  simp only [memoryCost_bind', memoryCost_pure, memoryCost_readBitsAtGenProg, zero_add]
  omega

private theorem bitAccessPre_of_le {w totalBits pos width : ℕ} {s : Memory.State}
    (hw_pos : 0 < w) (hkw : width ≤ w) (hpos : pos < totalBits)
    (hfr : packedWords totalBits 1 w ≤ s.frontier) :
    BitAccessPre w ⟨0, pos, width, w⟩ s :=
  ⟨totalBits, rfl, hw_pos, hkw, hpos, (Nat.zero_add _).symm ▸ hfr⟩

private theorem readBitsROPre_base0 {w totalBits pos width : ℕ}
    (hw_pos : 0 < w) (hkw : width ≤ w) (hpos : pos ≤ totalBits)
    (hpow : packedWords totalBits 1 w ≤ 2 ^ w) :
    Succinct.WordRAM.ReadBitsROPre w ⟨0, pos, width, w⟩ := by
  refine Succinct.WordRAM.readBitsROPre_of_packed (totalBits := totalBits) hw_pos hkw hpos ?_
  dsimp only
  omega

/-- Zero-work exact-basis realization of `readOvSlotProg`. -/
theorem realizesBounded_readOvSlot :
    RealizesBounded .exact readOvSlotProg WordEncoding.encode WordEncoding.encode
      OvSlotAccessPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    rcases d with ⟨e, pos⟩
    obtain ⟨rehBits, hw_eq, hw_pos, hx, hq, hk, hsb, hbd, hfit, hfr⟩ := h
    rw [hw_eq] at *
    simp only [clientState_readBitsAtGenProg] at *
    first
    | exact bitAccessPre_of_le hw_pos hx (by omega) hfr
    | exact bitAccessPre_of_le hw_pos hq (by omega) hfr
    | exact bitAccessPre_of_le hw_pos hk (by omega) hfr
    | exact bitAccessPre_of_le hw_pos (by omega) (by omega) hfr
    | exact Nat.lt_of_le_of_lt (by omega) hfit

private theorem writeBits_step_bind {w totalBits pos k val c₂ : ℕ} {s : Memory.State}
    {α : Type} {next : Unit → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hkw : k ≤ w) (hpos : pos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : packedWords totalBits 1 w ≤ s.frontier)
    (hk : Memory.FramedTriple w ⟨writeBitsAt 0 pos k w s.mem val, s.frontier⟩ (next ()) c₂
      (Set.Ico 0 (packedWords totalBits 1 w)) Q) :
    Memory.FramedTriple w s (writeBitsAtGenProg (⟨0, pos, k, w⟩, val) >>= next) (4 + c₂)
      (Set.Ico 0 (packedWords totalBits 1 w)) Q := by
  have h1 := writeBitsAtGenProg_framedTriple (a := ⟨0, pos, k, w⟩) (val := val)
    rfl hkw hpos hwf ((Nat.zero_add _).symm ▸ hfr)
  rw [Nat.zero_add] at h1
  exact Memory.FramedTriple.bind_same (h1.mono le_rfl fun _ t ht => ht ▸ hk)

private theorem writeBitsAtGenProg_base0 {w totalBits pos k val : ℕ} {s : Memory.State}
    (hkw : k ≤ w) (hpos : pos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeBitsAtGenProg (⟨0, pos, k, w⟩, val)) 4
      (Set.Ico 0 (packedWords totalBits 1 w)) fun _ t =>
        t = ⟨writeBitsAt 0 pos k w s.mem val, s.frontier⟩ := by
  have h1 := writeBitsAtGenProg_framedTriple (totalBits := totalBits) (a := ⟨0, pos, k, w⟩)
    (val := val) rfl hkw hpos hwf (by
      dsimp only
      rw [Nat.zero_add]
      exact hfr)
  dsimp only at h1
  rw [Nat.zero_add] at h1
  exact h1

/-- Paired safety and `16`-step framed triple for `writeOvSlotProg`. -/
theorem writeOvSlotProg_framedTriple {w rehBits pos : ℕ} {e : OvEnv} {sl : OvSlot}
    {s : Memory.State} (hw_eq : e.pool.w = w)
    (hx : e.xLBits ≤ w) (hq : e.qBits ≤ w) (hk : e.kvBits ≤ w)
    (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1)
    (hbd : pos + e.slotBits ≤ rehBits) (hfit : Fits w rehBits)
    (hfr : packedWords rehBits 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hsl : OvSlotFits e sl) :
    OvSlotAccessPre w (e, pos) s ∧
      Memory.FramedTriple w s (writeOvSlotProg ((e, pos), sl)) 16
        (Set.Ico 0 (packedWords rehBits 1 w)) fun _ s' =>
          s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
            readOvSlot e s'.mem pos = sl ∧
            PreservesBitsOutside 0 w pos (pos + e.slotBits) s.mem s'.mem := by
  have hw_pos : 0 < w := hfit.lt_of_pow_le (by omega)
  refine ⟨⟨rehBits, hw_eq, hw_pos, hx, hq, hk, hsb, hbd, hfit, hfr⟩, ?_⟩
  dsimp only [writeOvSlotProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, hw_eq]
  let p1 := pos + e.xLBits
  let p2 := p1 + e.qBits
  let p3 := p2 + e.kvBits
  let m1 := writeBitsAt 0 pos e.xLBits w s.mem sl.xL
  let m2 := writeBitsAt 0 p1 e.qBits w m1 sl.q
  let m3 := writeBitsAt 0 p2 e.kvBits w m2 sl.kv
  let m4 := writeBitsAt 0 p3 1 w m3 sl.isNew
  have hwf1 : Memory.WellFormed w ⟨m1, s.frontier⟩ := hwf.writeBitsAt hx sl.xL
  have hwf2 : Memory.WellFormed w ⟨m2, s.frontier⟩ := hwf1.writeBitsAt hq sl.q
  have hwf3 : Memory.WellFormed w ⟨m3, s.frontier⟩ := hwf2.writeBitsAt hk sl.kv
  have hwf4 : Memory.WellFormed w ⟨m4, s.frontier⟩ := hwf3.writeBitsAt hw_pos sl.isNew
  refine writeBits_step_bind (totalBits := rehBits) (pos := pos) (val := sl.xL) (c₂ := 12)
    hx (by omega) hwf hfr ?_
  refine writeBits_step_bind (totalBits := rehBits) (pos := p1) (val := sl.q) (c₂ := 8)
    hq (by omega) hwf1 hfr ?_
  refine writeBits_step_bind (totalBits := rehBits) (pos := p2) (val := sl.kv) (c₂ := 4)
    hk (by omega) hwf2 hfr ?_
  have h4 := writeBitsAtGenProg_base0 (totalBits := rehBits) (pos := p3) (val := sl.isNew)
    hw_pos (by omega) hwf3 hfr
  refine h4.mono le_rfl fun _ t ht => ?_
  subst ht
  refine ⟨rfl, hwf4, ?_, ?_⟩
  · dsimp only [readOvSlot]
    rw [hw_eq]
    congr 1
    · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr (by omega)),
        readBitsAt_writeBitsAt_self _ _ _ _ _ hsl.1]
    · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr (by omega)),
        readBitsAt_writeBitsAt_self _ _ _ _ _ hsl.2.1]
    · rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (.inr (by omega)),
        readBitsAt_writeBitsAt_self _ _ _ _ _ hsl.2.2.1]
    · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hsl.2.2.2
  · exact (((PreservesBitsOutside.writeBitsAt hw_pos (by omega) (by omega) s.mem sl.xL).trans
      (PreservesBitsOutside.writeBitsAt hw_pos (by omega) (by omega) m1 sl.q)).trans
      (PreservesBitsOutside.writeBitsAt hw_pos (by omega) (by omega) m2 sl.kv)).trans
      (PreservesBitsOutside.writeBitsAt hw_pos (by omega) (by omega) m3 sl.isNew)

/-- Zero-work exact-basis realization of `writeOvSlotProg`. -/
theorem realizesBounded_writeOvSlot :
    RealizesBounded .exact writeOvSlotProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, pos), _) s => OvSlotAccessPre w (e, pos) s) (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, pos⟩, sl⟩
    obtain ⟨rehBits, hw_eq, hw_pos, hx, hq, hk, hsb, hbd, hfit, hfr⟩ := h
    rw [hw_eq] at *
    simp only [clientState_writeBitsAtGenProg] at *
    first
    | exact bitAccessPre_of_le hw_pos hx (by omega) hfr
    | exact bitAccessPre_of_le hw_pos hq (by omega) hfr
    | exact bitAccessPre_of_le hw_pos hk (by omega) hfr
    | exact bitAccessPre_of_le hw_pos (by omega) (by omega) hfr
    | exact Nat.lt_of_le_of_lt (by omega) hfit

/-! ## Overflow-stack invariant and port-polymorphic operations -/

/-- Representation invariant linking `numRoots` logical overflow stacks `ovf` to the counter and
slot slices in `rehMem` and the overflow buckets `[numRoots, 2 * numRoots)` of `(counts, vals)`. -/
@[expose] def OvStackRep (e : OvEnv) (ovf : ℕ → List OvEntry)
    (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (rehMem : ℕ → ℕ) : Prop :=
  ∀ u < e.numRoots,
    (ovf u).length ≤ e.cap ∧
      readBitsAt 0 (e.cntOff + u * e.cntBits) e.cntBits e.pool.w rehMem = (ovf u).length ∧
      counts (e.numRoots + u) = (ovf u).length ∧
      ∀ (j : ℕ) (hj : j < (ovf u).length),
        let ent := (ovf u)[j]
        OvSlotFits e ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩ ∧
          readOvSlot e rehMem (e.slotPos u j) = ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩ ∧
          vals (e.numRoots + u) j = ent.mv

/-- `OvStackRep` is preserved when all bit slices inside `[e.cntOff, e.slotsEndBit)` agree. -/
theorem OvStackRep.congr_bits {e : OvEnv} {ovf : ℕ → List OvEntry}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hrep : OvStackRep e ovf counts vals mem)
    (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1)
    (hcs : e.cntEndBit ≤ e.slotsOff)
    (heq : ∀ off width, e.cntOff ≤ off → off + width ≤ e.slotsEndBit →
      readBitsAt 0 off width e.pool.w mem' = readBitsAt 0 off width e.pool.w mem) :
    OvStackRep e ovf counts vals mem' := by
  intro u hu
  obtain ⟨hlen, hrd, hc, hslot⟩ := hrep u hu
  have hu_cnt : e.cntOff + u * e.cntBits + e.cntBits ≤ e.slotsEndBit := by
    have hmul : (u + 1) * e.cntBits ≤ e.numRoots * e.cntBits := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have h1 : e.cntOff + u * e.cntBits + e.cntBits ≤ e.cntEndBit := by
      dsimp only [OvEnv.cntEndBit]
      omega
    have h2 : e.slotsOff ≤ e.slotsEndBit := Nat.le_add_right _ _
    omega
  refine ⟨hlen, (heq _ _ (Nat.le_add_right _ _) hu_cnt).trans hrd, hc, fun j hj => ?_⟩
  obtain ⟨hf, hs, hv⟩ := hslot j hj
  have hslot_bd : e.slotPos u j + e.slotBits ≤ e.slotsEndBit := by
    have h1 : u * e.cap + j + 1 ≤ u * e.cap + e.cap := by omega
    have h2 : (u + 1) * e.cap ≤ e.numRoots * e.cap := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : (u * e.cap + j + 1) * e.slotBits ≤ e.numRoots * e.cap * e.slotBits :=
      Nat.mul_le_mul_right _ (h1.trans h2)
    rw [Nat.add_mul, Nat.one_mul] at h3
    dsimp only [OvEnv.slotPos, OvEnv.slotsEndBit]
    omega
  refine ⟨hf, ?_, hv⟩
  exact (readOvSlot_congr hsb fun off width ho1 ho2 => by
    dsimp only [OvEnv.slotPos, OvEnv.cntEndBit] at ho1 ho2 hslot_bd hcs
    exact heq off width (by omega) (by omega)).trans hs

/-- `OvStackRep` is preserved across pool updates that keep overflow buckets' counts and live
values unchanged. -/
theorem OvStackRep.congr_pool {e : OvEnv} {ovf : ℕ → List OvEntry}
    {counts counts' : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hrep : OvStackRep e ovf counts vals mem)
    (hcnt : ∀ u < e.numRoots, counts' (e.numRoots + u) = counts (e.numRoots + u))
    (hval : ∀ u < e.numRoots, ∀ j < counts (e.numRoots + u),
      vals' (e.numRoots + u) j = vals (e.numRoots + u) j) :
    OvStackRep e ovf counts' vals' mem := by
  intro u hu
  obtain ⟨hlen, hrd, hc, hslot⟩ := hrep u hu
  refine ⟨hlen, hrd, (hcnt u hu).trans hc, fun j hj => ?_⟩
  obtain ⟨hf, hs, hv⟩ := hslot j hj
  exact ⟨hf, hs, (hval u hu j (hj.trans_eq hc.symm)).trans hv⟩

/-- Metadata-port framing preserving width, well-formedness, frontier, all bits outside
`[e.cntOff, e.slotsEndBit)`, and all words at or above `packedWords rehBits 1 w`. -/
@[expose] def OvRehFrame (e : OvEnv) (w rehBits : ℕ) (b b' : AddressSpace) : Prop :=
  b'.width = w ∧ Memory.WellFormed w ⟨b'.mem, b'.frontier⟩ ∧ b'.frontier = b.frontier ∧
    PreservesBitsOutside 0 w e.cntOff e.slotsEndBit b.mem b'.mem ∧
    ∀ addr, packedWords rehBits 1 w ≤ addr → b'.mem addr = b.mem addr

section Ops

universe u

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}

/-- Two-port well-formedness and `OvEnv.Valid` readiness on `(pReh, pPool)`. -/
@[expose] def OvPortsReady (pReh pPool : ι) (e : OvEnv) (w rehBits poolBits valCap : ℕ)
    (s : AddressSpaceStore ι) : Prop :=
  (s pReh).width = w ∧ Memory.WellFormed w ⟨(s pReh).mem, (s pReh).frontier⟩ ∧
    (s pPool).width = w ∧ Memory.WellFormed w ⟨(s pPool).mem, (s pPool).frontier⟩ ∧
    e.Valid w rehBits poolBits valCap (s pReh).frontier (s pPool).frontier

/-- Zero all `e.numRoots` overflow-stack counters on `pReh` (`4 * e.numRoots` store ops). -/
def initOvCntsProg (pReh : ι) (hReh : (σ pReh).canWrite = true)
    (e : OvEnv) : Store.Prog σ Unit :=
  Store.onPort pReh hReh (fillBitsProg ((⟨0, e.cntOff, e.cntBits, e.pool.w⟩, 0), e.numRoots))

/-- Exact-basis precondition for `initOvCntsProg`. -/
@[expose] def InitOvCntsPre (pReh : ι) (w : ℕ) (e : OvEnv) (s : AddressSpaceStore ι) : Prop :=
  ∃ rehBits,
    (s pReh).width = w ∧ Memory.WellFormed w ⟨(s pReh).mem, (s pReh).frontier⟩ ∧
      e.pool.w = w ∧ 0 < e.cntBits ∧ e.cntBits ≤ w ∧
      e.cntEndBit ≤ e.slotsOff ∧ e.slotsEndBit ≤ rehBits ∧ Fits w rehBits ∧
      packedWords rehBits 1 w ≤ (s pReh).frontier

private theorem ovRehFrame_trans {e : OvEnv} {w rehBits : ℕ} {b₁ b₂ b₃ : AddressSpace}
    (h₁ : OvRehFrame e w rehBits b₁ b₂) (h₂ : OvRehFrame e w rehBits b₂ b₃) :
    OvRehFrame e w rehBits b₁ b₃ :=
  ⟨h₂.1, h₂.2.1, h₂.2.2.1.trans h₁.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
    fun addr haddr => (h₂.2.2.2.2 addr haddr).trans (h₁.2.2.2.2 addr haddr)⟩

private theorem readOvSlot_eq_of_preserves {e : OvEnv} {w lo hi pos : ℕ} {mem mem' : ℕ → ℕ}
    (hw_eq : e.pool.w = w) (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1)
    (hdisj : pos + e.slotBits ≤ lo ∨ hi ≤ pos)
    (hpres : PreservesBitsOutside 0 w lo hi mem mem') :
    readOvSlot e mem' pos = readOvSlot e mem pos := by
  refine readOvSlot_congr hsb fun off width ho1 ho2 => ?_
  rw [hw_eq]
  exact hpres off width (hdisj.elim (fun hl => .inl (ho2.trans hl)) (fun hr => .inr (hr.trans ho1)))

private theorem slot_disjoint_of_ne {e : OvEnv} {u v j k : ℕ} (hne : v ≠ u)
    (hj : j < e.cap) (hk : k < e.cap) :
    e.slotPos v j + e.slotBits ≤ e.slotPos u k ∨ e.slotPos u k + e.slotBits ≤ e.slotPos v j := by
  wlog hlt : v < u generalizing v u j k
  · exact (this hne.symm hk hj ((lt_or_gt_of_ne hne).resolve_left hlt)).symm
  left
  have h2 : (v + 1) * e.cap ≤ u * e.cap := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hmul : (v * e.cap + j + 1) * e.slotBits ≤ (u * e.cap + k) * e.slotBits :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [OvEnv.slotPos]
  omega

private theorem ovStackRep_of_push {e : OvEnv} {w u : ℕ} {ent : OvEntry}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (hrep : OvStackRep e ovf counts vals mem₀) (hw_eq : e.pool.w = w)
    (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1) (hcs : e.cntEndBit ≤ e.slotsOff)
    (hu : u < e.numRoots) (hcap : (ovf u).length + 1 ≤ e.cap)
    (hsl : OvSlotFits e ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩)
    (hslot : readOvSlot e mem₁ (e.slotPos u (ovf u).length) = ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩)
    (hpres_slot : PreservesBitsOutside 0 w (e.slotPos u (ovf u).length)
      (e.slotPos u (ovf u).length + e.slotBits) mem₀ mem₁)
    (hcnt : readBitsAt 0 (e.cntOff + u * e.cntBits) e.cntBits w mem₂ = (ovf u).length + 1)
    (hpres_cnt : PreservesBitsOutside 0 w (e.cntOff + u * e.cntBits)
      (e.cntOff + u * e.cntBits + e.cntBits) mem₁ mem₂) :
    OvStackRep e (Function.update ovf u (ovf u ++ [ent]))
      (Function.update counts (e.numRoots + u) ((ovf u).length + 1))
      (Function.update vals (e.numRoots + u)
        (Function.update (vals (e.numRoots + u)) (ovf u).length ent.mv)) mem₂ := by
  have hcnt_bd : ∀ v < e.numRoots, e.cntOff + v * e.cntBits + e.cntBits ≤ e.slotsOff := by
    intro v hv
    have hmul : (v + 1) * e.cntBits ≤ e.numRoots * e.cntBits := Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [OvEnv.cntEndBit] at hcs
    omega
  intro v hv
  rcases eq_or_ne v u with rfl | hne
  · rw [Function.update_self, Function.update_self]
    refine ⟨by simpa only [List.length_append, List.length_singleton] using hcap,
      by simpa only [List.length_append, List.length_singleton] using hw_eq ▸ hcnt,
      by simp only [List.length_append, List.length_singleton], fun j hj => ?_⟩
    have hj' : j < (ovf v).length + 1 := by
      simpa only [List.length_append, List.length_singleton] using hj
    rcases (Nat.lt_add_one_iff.mp hj').eq_or_lt with rfl | hj_lt
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      exact ⟨hsl, (readOvSlot_eq_of_preserves hw_eq hsb (.inr ((hcnt_bd v hv).trans
        (Nat.le_add_right _ _))) hpres_cnt).trans hslot,
        by
          rw [Function.update_self, Function.update_self]⟩
    · simp only [List.getElem_append_left hj_lt]
      obtain ⟨hf, hs, hval⟩ := (hrep v hv).2.2.2 j hj_lt
      have hdisj : e.slotPos v j + e.slotBits ≤ e.slotPos v (ovf v).length := by
        have hmul : (v * e.cap + j + 1) * e.slotBits ≤ (v * e.cap + (ovf v).length) * e.slotBits :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [OvEnv.slotPos]
        omega
      refine ⟨hf, ?_, ?_⟩
      · rw [readOvSlot_eq_of_preserves hw_eq hsb (.inr ((hcnt_bd v hv).trans
          (show e.slotsOff ≤ e.slotPos v j from Nat.le_add_right _ _))) hpres_cnt,
          readOvSlot_eq_of_preserves hw_eq hsb (.inl hdisj) hpres_slot, hs]
      · rw [Function.update_self, Function.update_of_ne hj_lt.ne]
        exact hval
  · obtain ⟨hlen, hrd, hc, hslots⟩ := hrep v hv
    rw [Function.update_of_ne hne, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    refine ⟨hlen, ?_, hc, fun j hj => ?_⟩
    · rw [hw_eq, hpres_cnt (e.cntOff + v * e.cntBits) e.cntBits
          ((lt_or_gt_of_ne hne).imp (fun _ => by stride_omega) (fun _ => by stride_omega)),
        hpres_slot _ _ (.inl ((hcnt_bd v hv).trans (Nat.le_add_right _ _)))]
      exact hw_eq ▸ hrd
    · obtain ⟨hf, hs, hval⟩ := hslots j hj
      refine ⟨hf, ?_, hval⟩
      rw [readOvSlot_eq_of_preserves hw_eq hsb (.inr ((hcnt_bd u hu).trans
        (show e.slotsOff ≤ e.slotPos v j from Nat.le_add_right _ _))) hpres_cnt,
        readOvSlot_eq_of_preserves hw_eq hsb
          (slot_disjoint_of_ne hne (hj.trans_le hlen) (by omega)) hpres_slot, hs]

private theorem ovStackRep_of_pop {e : OvEnv} {w u : ℕ}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : OvStackRep e ovf counts vals mem₀) (hw_eq : e.pool.w = w)
    (hsb : e.slotBits = e.xLBits + e.qBits + e.kvBits + 1) (hcs : e.cntEndBit ≤ e.slotsOff)
    (hu : u < e.numRoots)
    (hcnt : readBitsAt 0 (e.cntOff + u * e.cntBits) e.cntBits w mem₁ = (ovf u).length - 1)
    (hpres_cnt : PreservesBitsOutside 0 w (e.cntOff + u * e.cntBits)
      (e.cntOff + u * e.cntBits + e.cntBits) mem₀ mem₁) :
    OvStackRep e (Function.update ovf u (ovf u).dropLast)
      (Function.update counts (e.numRoots + u) ((ovf u).length - 1)) vals mem₁ := by
  have hcnt_bd : ∀ v < e.numRoots, e.cntOff + v * e.cntBits + e.cntBits ≤ e.slotsOff := by
    intro v hv
    have hmul : (v + 1) * e.cntBits ≤ e.numRoots * e.cntBits := Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [OvEnv.cntEndBit] at hcs
    omega
  intro v hv
  rcases eq_or_ne v u with rfl | hne
  · rw [Function.update_self, Function.update_self]
    refine ⟨by simpa only [List.length_dropLast] using (Nat.sub_le _ 1).trans (hrep v hv).1,
      by simpa only [List.length_dropLast] using hw_eq ▸ hcnt,
      by simp only [List.length_dropLast], fun j hj => ?_⟩
    rw [List.getElem_dropLast]
    have hj' : j < (ovf v).length - 1 := by simpa only [List.length_dropLast] using hj
    obtain ⟨hf, hs, hval⟩ := (hrep v hv).2.2.2 j (Nat.lt_of_lt_of_le hj' (Nat.sub_le _ 1))
    exact ⟨hf, (readOvSlot_eq_of_preserves hw_eq hsb (.inr ((hcnt_bd v hv).trans
      (show e.slotsOff ≤ e.slotPos v j from Nat.le_add_right _ _))) hpres_cnt).trans hs, hval⟩
  · obtain ⟨hlen, hrd, hc, hslots⟩ := hrep v hv
    rw [Function.update_of_ne hne, Function.update_of_ne (by omega)]
    refine ⟨hlen, ?_, hc, fun j hj => ?_⟩
    · rw [hw_eq, hpres_cnt (e.cntOff + v * e.cntBits) e.cntBits
          ((lt_or_gt_of_ne hne).imp (fun _ => by stride_omega) (fun _ => by stride_omega))]
      exact hw_eq ▸ hrd
    · obtain ⟨hf, hs, hval⟩ := hslots j hj
      exact ⟨hf, (readOvSlot_eq_of_preserves hw_eq hsb (.inr ((hcnt_bd u hu).trans
        (show e.slotsOff ≤ e.slotPos v j from Nat.le_add_right _ _))) hpres_cnt).trans hs, hval⟩

private theorem fillBits_initOv_spec {w rehBits : ℕ} {e : OvEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hw_eq : e.pool.w = w) (hpos : 0 < e.cntBits)
    (hkw : e.cntBits ≤ w) (hcs : e.cntEndBit ≤ e.slotsOff) (hse : e.slotsEndBit ≤ rehBits)
    (hfr : packedWords rehBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (fillBitsProg ((⟨0, e.cntOff, e.cntBits, e.pool.w⟩, 0), e.numRoots))
      (4 * e.numRoots) (Set.Ico 0 (packedWords rehBits 1 w)) fun _ s' =>
      Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
        (∀ u < e.numRoots, readBitsAt 0 (e.cntOff + u * e.cntBits) e.cntBits w s'.mem = 0) ∧
        PreservesBitsOutside 0 w e.cntOff e.cntEndBit s.mem s'.mem := by
  have hbd : e.cntOff + e.numRoots * e.cntBits ≤ rehBits := by
    dsimp only [OvEnv.cntEndBit] at hcs
    have hle : e.slotsOff ≤ e.slotsEndBit := Nat.le_add_right _ _
    omega
  have hft := fillBitsProg_framedTriple (a := ⟨0, e.cntOff, e.cntBits, e.pool.w⟩)
    (totalBits := rehBits) (val := 0) (count := e.numRoots) hw_eq hkw (fun _ => hpos)
    hbd (Nat.two_pow_pos _) hwf ((Nat.zero_add _).symm ▸ hfr)
  rw [Nat.zero_add] at hft
  exact hft

private theorem ovRehFrame_of_framedTriple {α : Type} {e : OvEnv} {w rehBits : ℕ} {pReh : ι}
    (hReh : (σ pReh).canWrite = true) {s : AddressSpaceStore ι} {p : Memory.Prog α} {c : ℕ}
    {Q : α → Memory.State → Prop}
    (hw_r : (s pReh).width = w) (hwf_r : Memory.WellFormed w ⟨(s pReh).mem, (s pReh).frontier⟩)
    (hft : Memory.FramedTriple w ⟨(s pReh).mem, (s pReh).frontier⟩ p c
      (Set.Ico 0 (packedWords rehBits 1 w)) Q)
    (hfr : ∀ a m', Q a m' → m'.frontier ≤ (s pReh).frontier)
    (hwf' : ∀ a m', Q a m' → Memory.WellFormed w m')
    (hpres : ∀ a m', Q a m' → PreservesBitsOutside 0 w e.cntOff e.slotsEndBit (s pReh).mem m'.mem) :
    let s' := (Store.spec σ 0).clientState s (Store.onPort pReh hReh p)
    OvRehFrame e w rehBits (s pReh) (s' pReh) := by
  obtain ⟨-, -, hw', hfe', -, -, hm'⟩ := StoreTriple.onPort_step (σ := σ) (s := s) pReh
    hReh rfl p (fun _ => True) hw_r hwf_r trivial hft hfr
  refine ⟨hw', hwf' _ _ hm', hfe', hpres _ _ hm', fun addr haddr => ?_⟩
  have hfr_m : ((Memory.spec w).clientState ⟨(s pReh).mem, (s pReh).frontier⟩ p).frontier =
      (s pReh).frontier := Nat.le_antisymm (hfr _ _ hft.post) hft.frontier_le
  have hcs := Store.clientState_onPort (σ := σ) pReh hReh w p s hw_r.ge hft.validHistory
    (hfr _ _ hft.post)
  rw [← Store.clientState_width w, hcs, Function.update_self]
  exact hft.mem_eq_of_frontier_eq hfr_m addr fun hm => by
    simp only [Set.mem_Ico] at hm
    omega

/-- Paired safety and framed triple for `initOvCntsProg`, establishing empty `OvStackRep` when all
overflow `RootPool` buckets are empty. -/
theorem initOvCntsProg_storeTriple {pReh : ι} (hReh : (σ pReh).canWrite = true)
    {w rehBits : ℕ} {e : OvEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {s : AddressSpaceStore ι}
    (hpre : (s pReh).width = w ∧ Memory.WellFormed w ⟨(s pReh).mem, (s pReh).frontier⟩ ∧
      e.pool.w = w ∧ 0 < e.cntBits ∧ e.cntBits ≤ w ∧
      e.cntEndBit ≤ e.slotsOff ∧ e.slotsEndBit ≤ rehBits ∧ Fits w rehBits ∧
      packedWords rehBits 1 w ≤ (s pReh).frontier)
    (hzero : ∀ u < e.numRoots, counts (e.numRoots + u) = 0) :
    InitOvCntsPre pReh w e s ∧
      StoreTriple (σ := σ) w s (initOvCntsProg pReh hReh e) (4 * e.numRoots)
        (StoreFootprint.only {pReh}) fun _ s' =>
          (∀ q, q ≠ pReh → s' q = s q) ∧
            OvRehFrame e w rehBits (s pReh) (s' pReh) ∧
            OvStackRep e (fun _ => []) counts vals (s' pReh).mem := by
  rcases hpre with ⟨hw_s, hwf, hw_eq, hpos, hkw, hcs, hse, hfit, hfr⟩
  have hft := fillBits_initOv_spec hwf hw_eq hpos hkw hcs hse hfr
  obtain ⟨_, htr, _, _, hoth, _, _, _, hz, _⟩ := StoreTriple.onPort_step (σ := σ)
    (s := s) pReh hReh rfl _ (fun _ => True) hw_s hwf trivial hft (fun _ _ hq => hq.2.1.le)
  have hfrm := ovRehFrame_of_framedTriple hReh hw_s hwf hft (fun _ _ hq => hq.2.1.le)
    (fun _ _ hq => hq.1) (fun _ _ hq => hq.2.2.2.mono le_rfl (hcs.trans (Nat.le_add_right _ _)))
  refine ⟨⟨rehBits, hw_s, hwf, hw_eq, hpos, hkw, hcs, hse, hfit, hfr⟩,
    htr.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ s' _ ⟨_, hs'⟩ => ?_⟩
  subst hs'
  exact ⟨hoth, hfrm, fun u hu => ⟨Nat.zero_le _, hw_eq ▸ hz u hu, hzero u hu,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- Zero-work exact-basis realization of `initOvCntsProg`. -/
theorem realizes_initOvCnts (pReh : ι) (hReh : (σ pReh).canWrite = true) :
    Store.Realizes σ .exact (initOvCntsProg pReh hReh)
      WordEncoding.encode WordEncoding.encode
      (InitOvCntsPre pReh) (fun _ _ => 0) := by
  have hfb := realizesBounded_fillBits
  realize
  all_goals
    obtain ⟨rehBits, hw_s, hwf, hw_eq, hpos, hkw, hcs, hse, hfit, hfr⟩ := h
    have hbd : d.cntOff + d.numRoots * d.cntBits ≤ rehBits := by
      dsimp only [OvEnv.cntEndBit] at hcs
      have hle : d.slotsOff ≤ d.slotsEndBit := Nat.le_add_right _ _
      omega
    have hft := fillBits_initOv_spec hwf hw_eq hpos hkw hcs hse hfr
    first
    | exact hw_s
    | exact hwf.frontier_fits
    | exact ⟨rehBits, hw_eq, hkw, fun _ => hpos, hbd, hfit, (Nat.zero_add _).symm ▸ hfr⟩
    | exact (Cslib.WordRAM.Realization.clientState_width w _ _ ▸ hft.post.2.1).le

/-- Push `ent` onto root `u`'s overflow stack and append `ent.mv` to `RootPool` bucket
`e.numRoots + u`. -/
def ovPushProg (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) : OvEnv × (ℕ × OvEntry) → Store.Prog σ Unit
  | (e, (u, ent)) => do
    let w ← pure e.pool.w
    let cPos ← pure (e.cntOff + u * e.cntBits)
    let c ← readBitsRO pReh ⟨0, cPos, e.cntBits, w⟩
    let sPos ← pure (e.slotsOff + (u * e.cap + c) * e.slotBits)
    Store.onPort pReh hReh (writeOvSlotProg ((e, sPos), ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩))
    Store.onPort pReh hReh (writeBitsAtGenProg (⟨0, cPos, e.cntBits, w⟩, c + 1))
    Store.onPort pPool hPool (poolPushBackGenProg (e.pool, (e.numRoots + u, (c, ent.mv))))

/-- Exact-basis precondition for `ovPushProg`. -/
@[expose] def OvPushPre (pReh pPool : ι) (w : ℕ) :
    OvEnv × (ℕ × OvEntry) → AddressSpaceStore ι → Prop
  | (e, (u, ent)), s =>
    ∃ (rehBits poolBits valCap : ℕ) (ovf : ℕ → List OvEntry)
      (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      OvPortsReady pReh pPool e w rehBits poolBits valCap s ∧
        RootPoolRep valCap e.pool counts vals (s pPool).mem ∧
        OvStackRep e ovf counts vals (s pReh).mem ∧
        u < e.numRoots ∧ (ovf u).length + 1 ≤ e.cap ∧
        (∑ b ∈ Finset.range (2 * e.numRoots), counts b) + 1 ≤ e.pool.poolCap ∧
        OvSlotFits e ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩ ∧ ent.mv < valCap

omit [DecidableEq ι] in
private theorem ovOp_bounds {pReh pPool : ι} {w rehBits poolBits valCap u idx : ℕ} {e : OvEnv}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : AddressSpaceStore ι}
    (hrdy : OvPortsReady pReh pPool e w rehBits poolBits valCap s)
    (hov : OvStackRep e ovf counts vals (s pReh).mem)
    (hu : u < e.numRoots) (hidx : idx < e.cap) :
    let cPos := e.cntOff + u * e.cntBits
    let sPos := e.slotsOff + (u * e.cap + idx) * e.slotBits
    0 < w ∧ e.pool.w = w ∧
      cPos + e.cntBits ≤ rehBits ∧ sPos + e.slotBits ≤ rehBits ∧
      e.numRoots + u < e.pool.numRoots ∧ e.pool.numRoots < 2 ^ w ∧
      readBitsAt 0 cPos e.cntBits w (s pReh).mem = (ovf u).length ∧
      u * e.cap + idx < 2 ^ w ∧ (u * e.cap + idx) * e.slotBits < 2 ^ w := by
  obtain ⟨_, _, _, _, hv⟩ := hrdy
  have h1 : e.cntOff + u * e.cntBits + e.cntBits ≤ e.cntEndBit := by
    have hmul : (u + 1) * e.cntBits ≤ e.numRoots * e.cntBits := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [OvEnv.cntEndBit]
    omega
  have h2 : e.slotsOff ≤ e.slotsEndBit := Nat.le_add_right _ _
  have h3 : u * e.cap + idx + 1 ≤ e.numRoots * e.cap := by
    have hmul : (u + 1) * e.cap ≤ e.numRoots * e.cap := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h4 : (u * e.cap + idx + 1) * e.slotBits ≤ e.numRoots * e.cap * e.slotBits :=
    Nat.mul_le_mul_right _ h3
  rw [Nat.add_mul, Nat.one_mul] at h4
  have hsb_pos : 0 < e.slotBits := by
    rw [hv.slotBits_eq]
    omega
  have hnr_lt := (rootPool_numRoots_lt_pow hv.pool_valid.hslab hv.pool_ptr.tailDir_le).trans_le
    (Nat.pow_le_pow_right Nat.two_pos hv.pool_valid.hptr_w)
  have hs_lt : e.slotsOff + (u * e.cap + idx) * e.slotBits + e.slotBits ≤ rehBits := by
    have hse := hv.slots_le_total
    dsimp only [OvEnv.slotsEndBit] at hse
    omega
  have hfit := hv.rehBits_fits
  have huc : u * e.cap + idx < 2 ^ w :=
    Nat.lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ hsb_pos).trans (by omega)) hfit
  have hucs : (u * e.cap + idx) * e.slotBits < 2 ^ w := Nat.lt_of_le_of_lt (by omega) hfit
  have hcs := hv.cnt_le_slots
  have hse := hv.slots_le_total
  have hpr : e.pool.numRoots = 2 * e.numRoots := hv.pool_roots
  exact ⟨hv.w_pos, hv.w_eq, by omega, hs_lt, by omega, hv.w_eq ▸ hnr_lt,
    hv.w_eq ▸ (hov u hu).2.1, huc, hucs⟩

private theorem ovRehFrame_writeCnt {pReh : ι} (hReh : (σ pReh).canWrite = true)
    {w rehBits u : ℕ} (newVal : ℕ) {e : OvEnv} {s : AddressSpaceStore ι}
    (hw_r : (s pReh).width = w) (hwf_r : Memory.WellFormed w ⟨(s pReh).mem, (s pReh).frontier⟩)
    (hw_pos : 0 < w) (hc_pos : 0 < e.cntBits) (hkw : e.cntBits ≤ w)
    (hcs : e.cntEndBit ≤ e.slotsOff) (hse : e.slotsEndBit ≤ rehBits)
    (hfr : packedWords rehBits 1 w ≤ (s pReh).frontier)
    (hu : u < e.numRoots) (hval : newVal < 2 ^ e.cntBits) :
    let cPos := e.cntOff + u * e.cntBits
    let p := Store.onPort (σ := σ) pReh hReh (writeBitsAtGenProg (⟨0, cPos, e.cntBits, w⟩, newVal))
    let s' := (Store.spec σ 0).clientState s p
    StoreTriple (σ := σ) w s p 4 (StoreFootprint.only {pReh}) (fun _ s₁ => s₁ = s') ∧
      (s' pReh).width = w ∧ (s' pReh).frontier = (s pReh).frontier ∧
      (∀ q, q ≠ pReh → s' q = s q) ∧ OvRehFrame e w rehBits (s pReh) (s' pReh) ∧
      PreservesBitsOutside 0 w cPos (cPos + e.cntBits) (s pReh).mem (s' pReh).mem ∧
      readBitsAt 0 cPos e.cntBits w (s' pReh).mem = newVal := by
  have hmul : (u + 1) * e.cntBits ≤ e.numRoots * e.cntBits := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hle1 : e.cntOff + u * e.cntBits + e.cntBits ≤ e.cntEndBit := by
    dsimp only [OvEnv.cntEndBit]
    omega
  have hle2 : e.slotsOff ≤ e.slotsEndBit := Nat.le_add_right _ _
  have hft := writeBitsAtGenProg_base0 (totalBits := rehBits) (pos := e.cntOff + u * e.cntBits)
    (val := newVal) hkw (by omega) hwf_r hfr
  obtain ⟨_, htr, hw', hfe', hoth, _, hm⟩ := StoreTriple.onPort_step (σ := σ) (s := s) pReh
    hReh rfl _ (fun _ => True) hw_r hwf_r trivial hft
    (fun _ _ hq => (congrArg Memory.State.frontier hq).le)
  let sp := Store.onPort (σ := σ) pReh hReh
    (writeBitsAtGenProg (⟨0, e.cntOff + u * e.cntBits, e.cntBits, w⟩, newVal))
  have hm_mem : ((Store.spec σ 0).clientState s sp pReh).mem =
      writeBitsAt 0 (e.cntOff + u * e.cntBits) e.cntBits w (s pReh).mem newVal :=
    congrArg Memory.State.mem hm
  have hpres : PreservesBitsOutside 0 w (e.cntOff + u * e.cntBits)
      (e.cntOff + u * e.cntBits + e.cntBits) (s pReh).mem
      ((Store.spec σ 0).clientState s sp pReh).mem := by
    rw [hm_mem]
    exact PreservesBitsOutside.writeBitsAt hw_pos le_rfl le_rfl (s pReh).mem newVal
  have hcnt : readBitsAt 0 (e.cntOff + u * e.cntBits) e.cntBits w
      ((Store.spec σ 0).clientState s sp pReh).mem = newVal := by
    rw [hm_mem]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval
  have hfrm := ovRehFrame_of_framedTriple hReh hw_r hwf_r hft
    (fun _ _ hq => (congrArg Memory.State.frontier hq).le)
    (fun _ _ hq => by
      rw [hq]
      exact hwf_r.writeBitsAt hkw newVal)
    (fun _ _ hq => by
      rw [hq]
      exact (PreservesBitsOutside.writeBitsAt hw_pos le_rfl le_rfl
        (s pReh).mem newVal).mono (Nat.le_add_right _ _) (hle1.trans (hcs.trans hle2)))
  refine ⟨htr.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ _ _ h => h.2, hw', hfe',
    hoth, hfrm, hpres, hcnt⟩

private theorem readOvCnt_storeTriple {pReh : ι} {w rehBits cPos width c : ℕ}
    {s : AddressSpaceStore ι} (hw_pos : 0 < w) (hc_le : cPos ≤ rehBits)
    (hfr : packedWords rehBits 1 w ≤ (s pReh).frontier)
    (hwf_r : Memory.WellFormed w ⟨(s pReh).mem, (s pReh).frontier⟩)
    (hc_read : readBitsAt 0 cPos width w (s pReh).mem = c) :
    StoreTriple (σ := σ) w s (readBitsRO pReh ⟨0, cPos, width, w⟩) 2
      (StoreFootprint.only ∅) fun r s' => r = c ∧ s' = s :=
  (readBitsRO_storeTriple (σ := σ) (w := w) (totalBits := rehBits) pReh
    (a := ⟨0, cPos, width, w⟩) hw_pos hc_le
    ((Nat.zero_add _).symm ▸ hfr) (fun addr _ => hwf_r.mem_fits addr)).mono
    le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun _ _ _ ⟨hr, hs'⟩ => ⟨hr.trans hc_read, hs'⟩

private theorem ovPush_mid {pReh pPool : ι} (hReh : (σ pReh).canWrite = true)
    {w rehBits poolBits valCap u : ℕ} {e : OvEnv} {ent : OvEntry}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {s : AddressSpaceStore ι}
    (hrdy : OvPortsReady pReh pPool e w rehBits poolBits valCap s)
    (hov : OvStackRep e ovf counts vals (s pReh).mem)
    (hu : u < e.numRoots) (hcap : (ovf u).length + 1 ≤ e.cap)
    (hsl : OvSlotFits e ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩) :
    let c := (ovf u).length
    let cPos := e.cntOff + u * e.cntBits
    let sPos := e.slotsOff + (u * e.cap + c) * e.slotBits
    let p1 := Store.onPort (σ := σ) pReh hReh
      (writeOvSlotProg ((e, sPos), ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩))
    let s1 := (Store.spec σ 0).clientState s p1
    let p2 := Store.onPort (σ := σ) pReh hReh
      (writeBitsAtGenProg (⟨0, cPos, e.cntBits, w⟩, c + 1))
    let s2 := (Store.spec σ 0).clientState s1 p2
    (s1 pReh).width = w ∧ Fits w (s1 pReh).frontier ∧ (s1 pReh).frontier = (s pReh).frontier ∧
      ((Memory.spec 0).clientState ⟨(s pReh).mem, (s pReh).frontier⟩
        (writeOvSlotProg ((e, sPos), ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩))).frontier ≤
        (s pReh).frontier ∧
      (s2 pReh).width = w ∧ (s2 pReh).frontier = (s pReh).frontier ∧
      (∀ q, q ≠ pReh → s2 q = s q) ∧
      OvRehFrame e w rehBits (s pReh) (s2 pReh) ∧
      OvStackRep e (Function.update ovf u (ovf u ++ [ent]))
        (Function.update counts (e.numRoots + u) (c + 1))
        (Function.update vals (e.numRoots + u)
          (Function.update (vals (e.numRoots + u)) c ent.mv)) (s2 pReh).mem ∧
      StoreTriple (σ := σ) w s (readBitsRO pReh ⟨0, cPos, e.cntBits, w⟩) 2
        (StoreFootprint.only ∅) (fun r s' => r = c ∧ s' = s) ∧
      StoreTriple (σ := σ) w s p1 16
        (StoreFootprint.only {pReh}) (fun r s' => r = () ∧ s' = s1) ∧
      StoreTriple (σ := σ) w s1 p2 4
        (StoreFootprint.only {pReh}) (fun _ s' => s' = s2) := by
  obtain ⟨hw_pos, hw_eq, hc_bd, hs_bd, _, _, hc_read, _, _⟩ :=
    ovOp_bounds hrdy hov hu (by omega : (ovf u).length < e.cap)
  obtain ⟨hw_r, hwf_r, _, _, hv⟩ := hrdy
  let c := (ovf u).length
  let cPos := e.cntOff + u * e.cntBits
  let sPos := e.slotsOff + (u * e.cap + c) * e.slotBits
  have hro : StoreTriple (σ := σ) w s (readBitsRO pReh ⟨0, cPos, e.cntBits, w⟩) 2
      (StoreFootprint.only ∅) fun r s' => r = c ∧ s' = s :=
    readOvCnt_storeTriple hw_pos (by omega) hv.reh_fr hwf_r hc_read
  obtain ⟨_, hft1⟩ := writeOvSlotProg_framedTriple hv.w_eq hv.xLBits_le_w hv.qBits_le_w
    hv.kvBits_le_w hv.slotBits_eq hs_bd hv.rehBits_fits hv.reh_fr hwf_r hsl
  obtain ⟨⟨_, _, _, hfr1_0⟩, htr1, hw1, hfe1, hoth1, _, _, hwf1, hslot1, hpres1⟩ :=
    StoreTriple.onPort_step (σ := σ) (s := s) pReh hReh rfl _ (fun _ => True) hw_r hwf_r
      trivial hft1 (fun _ _ hq => hq.1.le)
  have hsPos_lo : e.cntOff ≤ sPos := by
    have hcs := hv.cnt_le_slots
    dsimp only [OvEnv.cntEndBit, sPos] at hcs ⊢
    omega
  have hsPos_hi : sPos + e.slotBits ≤ e.slotsEndBit := by
    have h1 : (u * e.cap + c + 1) * e.slotBits ≤ e.numRoots * e.cap * e.slotBits := by
      have hmul : (u + 1) * e.cap ≤ e.numRoots * e.cap := Nat.mul_le_mul_right _ hu
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [OvEnv.slotsEndBit, sPos]
    omega
  have hfrm1 := ovRehFrame_of_framedTriple hReh hw_r hwf_r hft1 (fun _ _ hq => hq.1.le)
    (fun _ _ hq => hq.2.1) (fun _ _ hq => hq.2.2.2.mono hsPos_lo hsPos_hi)
  obtain ⟨htr2, hw2, hfe2, hoth2, hfrm2, hpres2, hcnt2⟩ := ovRehFrame_writeCnt hReh (c + 1) hw1
    hwf1 hw_pos hv.cntBits_pos hv.cntBits_le_w hv.cnt_le_slots hv.slots_le_total
    (hfe1 ▸ hv.reh_fr) hu (hcap.trans_lt hv.cap_lt_cnt)
  exact ⟨hw1, hwf1.frontier_fits, hfe1, hfr1_0, hw2, hfe2.trans hfe1,
    fun q hq => (hoth2 q hq).trans (hoth1 q hq), ovRehFrame_trans hfrm1 hfrm2,
    ovStackRep_of_push hov hw_eq hv.slotBits_eq hv.cnt_le_slots hu hcap hsl hslot1
      hpres1 hcnt2 hpres2, hro, htr1, htr2⟩

/-- Paired safety and framed triple for `ovPushProg`. -/
theorem ovPushProg_storeTriple {pReh pPool : ι} (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) (hne : pReh ≠ pPool)
    {w rehBits poolBits valCap u : ℕ} {e : OvEnv} {ent : OvEntry}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {s : AddressSpaceStore ι}
    (hrdy : OvPortsReady pReh pPool e w rehBits poolBits valCap s)
    (hpool : RootPoolRep valCap e.pool counts vals (s pPool).mem)
    (hov : OvStackRep e ovf counts vals (s pReh).mem)
    (hu : u < e.numRoots) (hcap : (ovf u).length + 1 ≤ e.cap)
    (hsum : (∑ b ∈ Finset.range (2 * e.numRoots), counts b) + 1 ≤ e.pool.poolCap)
    (hsl : OvSlotFits e ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩) (hmv : ent.mv < valCap) :
    let c := (ovf u).length
    let counts' := Function.update counts (e.numRoots + u) (c + 1)
    let vals' := Function.update vals (e.numRoots + u)
      (Function.update (vals (e.numRoots + u)) c ent.mv)
    let ovf' := Function.update ovf u (ovf u ++ [ent])
    OvPushPre pReh pPool w (e, (u, ent)) s ∧
      StoreTriple (σ := σ) w s (ovPushProg pReh pPool hReh hPool (e, (u, ent)))
        (46 * e.pool.slabSize + 68) (StoreFootprint.only {pReh, pPool}) fun _ s' =>
          (∀ q, q ≠ pReh → q ≠ pPool → s' q = s q) ∧
            OvRehFrame e w rehBits (s pReh) (s' pReh) ∧
            (s' pPool).width = w ∧
            Memory.WellFormed w ⟨(s' pPool).mem, (s' pPool).frontier⟩ ∧
            (s' pPool).frontier = (s pPool).frontier ∧
            RootPoolRep valCap e.pool counts' vals' (s' pPool).mem ∧
            OvStackRep e ovf' counts' vals' (s' pReh).mem := by
  refine ⟨⟨rehBits, poolBits, valCap, ovf, counts, vals,
    hrdy, hpool, hov, hu, hcap, hsum, hsl, hmv⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, hoth2, hfrm, hov', hro, htr1, htr2⟩ :=
    ovPush_mid hReh hrdy hov hu hcap hsl
  obtain ⟨_, hw_eq, _, _, hu_pool, _, _, _, _⟩ :=
    ovOp_bounds hrdy hov hu (by omega : (ovf u).length < e.cap)
  obtain ⟨_, _, hw_p, hwf_p, hv⟩ := hrdy
  let c := (ovf u).length
  let cPos := e.cntOff + u * e.cntBits
  let sPos := e.slotsOff + (u * e.cap + c) * e.slotBits
  let s1 := (Store.spec σ 0).clientState s
    (Store.onPort pReh hReh (writeOvSlotProg ((e, sPos), ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩)))
  let s2 := (Store.spec σ 0).clientState s1
    (Store.onPort pReh hReh (writeBitsAtGenProg (⟨0, cPos, e.cntBits, w⟩, c + 1)))
  let p3 := Store.onPort pPool hPool (poolPushBackGenProg (e.pool, (e.numRoots + u, (c, ent.mv))))
  let s3 := (Store.spec σ 0).clientState s2 p3
  have hs2_pool : s2 pPool = s pPool := hoth2 pPool hne.symm
  have hft3 := poolPushBack_framedTriple hv.pool_valid hwf_p hv.pool_fr hv.pool_ptr hpool
    hu_pool (hov u hu).2.2.1.symm (hcap.trans hv.cap_le_table) (hv.pool_roots.symm ▸ hsum) hmv
  obtain ⟨_, htr3, hw3, hfe3, hoth3, _, _, hwf3, _, hpool3, _⟩ :=
    StoreTriple.onPort_step (σ := σ) pPool hPool hs2_pool _ (fun _ => True) hw_p hwf_p
      trivial hft3 (fun _ _ hq => hq.1.le)
  have htr3' : StoreTriple (σ := σ) w s2 p3 (46 * e.pool.slabSize + 46)
      (StoreFootprint.only {pReh, pPool}) (fun a s' => a = () ∧ s' = s3) :=
    htr3.mono le_rfl
      (fun _ _ hm => by
        simp only [StoreFootprint.only, Set.mem_ofPred_eq] at hm ⊢
        subst hm
        exact Set.mem_insert_of_mem _ (Set.mem_singleton_self _))
      Set.Subset.rfl fun _ _ _ h => ⟨rfl, h.2⟩
  have hcomp : StoreTriple (σ := σ) w s (ovPushProg pReh pPool hReh hPool (e, (u, ent)))
      (46 * e.pool.slabSize + 68) (StoreFootprint.only {pReh, pPool}) fun _ s' => s' = s3 := by
    dsimp only [ovPushProg]
    rw [pure_bind, pure_bind, hw_eq]
    refine StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 46 * e.pool.slabSize + 66)
      (Set.empty_subset _) hro ?_ (by omega)
    rw [pure_bind]
    refine StoreTriple.bind_eq_only (c₁ := 16) (c₂ := 46 * e.pool.slabSize + 50)
      (Set.singleton_subset_iff.mpr (Set.mem_insert_self _ _)) htr1 ?_ (by omega)
    exact StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 46 * e.pool.slabSize + 46)
      (Set.singleton_subset_iff.mpr (Set.mem_insert_self _ _))
      (htr2.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
        fun (a : Unit) _ _ h => ⟨Subsingleton.elim a (), h⟩)
      (htr3'.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ _ _ h => h.2) (by omega)
  refine hcomp.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ s' _ hs' => ?_
  subst hs'
  have hreh_eq : s3 pReh = s2 pReh := hoth3 pReh hne
  have hfrm' : OvRehFrame e w rehBits (s pReh) (s3 pReh) := by
    rw [hreh_eq]
    exact hfrm
  have hov'' : OvStackRep e (Function.update ovf u (ovf u ++ [ent]))
      (Function.update counts (e.numRoots + u) (c + 1))
      (Function.update vals (e.numRoots + u)
        (Function.update (vals (e.numRoots + u)) c ent.mv)) (s3 pReh).mem := by
    rw [hreh_eq]
    exact hov'
  refine ⟨fun q hqr hqp => (hoth3 q hqp).trans (hoth2 q hqr), hfrm', hw3, hwf3, hfe3,
    hpool3, hov''⟩

private def ovPushProgAux (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) : OvEnv × (ℕ × OvEntry) → Store.Prog σ Unit
  | (e, (u, ent)) => do
    let w ← pure e.pool.w
    let cPos ← pure (e.cntOff + u * e.cntBits)
    let z ← pure 0
    let c ← readBitsRO pReh ⟨z, cPos, e.cntBits, w⟩
    let sPos ← pure (e.slotsOff + (u * e.cap + c) * e.slotBits)
    Store.onPort pReh hReh (writeOvSlotProg ((e, sPos), ⟨ent.xL, ent.q, ent.kv, ent.isNew⟩))
    Store.onPort pReh hReh (writeBitsAtGenProg (⟨z, cPos, e.cntBits, w⟩, c + 1))
    Store.onPort pPool hPool (poolPushBackGenProg (e.pool, (e.numRoots + u, (c, ent.mv))))

omit [DecidableEq ι] in
private theorem ovPushProgAux_eq (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) (x : OvEnv × (ℕ × OvEntry)) :
    ovPushProgAux pReh pPool hReh hPool x = ovPushProg pReh pPool hReh hPool x := by
  rcases x with ⟨e, u, ent⟩
  dsimp only [ovPushProgAux, ovPushProg]
  simp only [pure_bind]

/-- Zero-work exact-basis realization of `ovPushProg`. -/
theorem realizes_ovPush (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) (hne : pReh ≠ pPool) :
    Store.Realizes σ .exact (ovPushProg pReh pPool hReh hPool)
      WordEncoding.encode WordEncoding.encode
      (OvPushPre pReh pPool) (fun _ _ => 0) := by
  refine Store.Realizes.congr ?_ (ovPushProgAux_eq pReh pPool hReh hPool)
  have hro := realizes_readBitsRO (σ := σ) pReh
  realize [hro, realizesBounded_writeOvSlot, realizesBounded_writeBitsAtGen,
    realizesBounded_poolPushBackGen]
  all_goals
    rcases d with ⟨e, ⟨u, ent⟩⟩
    dsimp only at *
    obtain ⟨rehBits, poolBits, valCap, ovf, counts, vals, hrdy, hpool, hov, hu, hcap, hsum,
      hsl, hmv⟩ := h
    obtain ⟨hw_pos, hw_eq, hc_bd, hs_bd, hu_pool, hnr_w, hc_read, huc, hucs⟩ :=
      ovOp_bounds hrdy hov hu (by omega : (ovf u).length < e.cap)
    obtain ⟨hw1, hff1, hfe1, hfr1_0, hw2, hfe2, hoth2, _, _, _, _, _⟩ :=
      ovPush_mid hReh hrdy hov hu hcap hsl
    obtain ⟨hw_r, hwf_r, hw_p, hwf_p, hv⟩ := hrdy
    have hcp := hv.cntBits_pos
    have hc1_cnt := hcap.trans_lt hv.cap_lt_cnt
    have hc1_tc := hcap.trans hv.cap_le_table
    try rw [hw_eq]
    try rw [clientResult_readBitsRO]
    try rw [clientState_readBitsRO]
    try rw [hc_read]
    first
    | exact readBitsROPre_base0 hw_pos hv.cntBits_le_w (by omega)
        (hv.reh_fr.trans_lt hwf_r.frontier_fits).le
    | exact ⟨rehBits, hv.w_eq, hw_pos, hv.xLBits_le_w, hv.qBits_le_w, hv.kvBits_le_w,
        hv.slotBits_eq, hs_bd, hv.rehBits_fits, hv.reh_fr⟩
    | exact bitAccessPre_of_le hw_pos hv.cntBits_le_w (by omega)
        (Nat.le_trans hv.reh_fr hfe1.symm.le)
    | exact ⟨poolBits, valCap, counts, vals, hv.pool_valid,
        (hoth2 pPool hne.symm).symm ▸ hv.pool_fr, hv.pool_ptr,
        (hoth2 pPool hne.symm).symm ▸ hpool, hu_pool, (hov u hu).2.2.1.symm, hc1_tc,
        hv.pool_roots ▸ hsum, hmv⟩
    | exact hw_r
    | exact hwf_r.frontier_fits
    | exact hfr1_0
    | exact hw1
    | exact hff1
    | exact (clientState_writeBitsAtGenProg _ _ _ ▸ le_rfl)
    | exact (hoth2 pPool hne.symm).symm ▸ hw_p
    | exact (hoth2 pPool hne.symm).symm ▸ hwf_p.frontier_fits
    | exact (by
        rw [hoth2 pPool hne.symm, ← Cslib.WordRAM.Realization.clientState_width w]
        exact (poolPushBack_framedTriple hv.pool_valid hwf_p hv.pool_fr hv.pool_ptr hpool
          hu_pool (hov u hu).2.2.1.symm hc1_tc (hv.pool_roots ▸ hsum) hmv).post.1.le)
    | exact Nat.lt_of_le_of_lt (by omega) hv.rehBits_fits
    | exact hc1_cnt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.cntBits_le_w)
    | omega
    | fits

/-- Pop and return the top `OvEntry` from root `u`'s non-empty overflow stack, popping its raw
value word from `RootPool` bucket `e.numRoots + u`. -/
def ovPopProg (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) : OvEnv × ℕ → Store.Prog σ OvEntry
  | (e, u) => do
    let w ← pure e.pool.w
    let cPos ← pure (e.cntOff + u * e.cntBits)
    let c ← readBitsRO pReh ⟨0, cPos, e.cntBits, w⟩
    let j ← pure (c - 1)
    let sPos ← pure (e.slotsOff + (u * e.cap + j) * e.slotBits)
    let sl ← Store.onPort pReh hReh (readOvSlotProg (e, sPos))
    Store.onPort pReh hReh (writeBitsAtGenProg (⟨0, cPos, e.cntBits, w⟩, j))
    let mv ← Store.onPort pPool hPool (poolPopBackGenProg (e.pool, (e.numRoots + u, c)))
    pure ⟨sl.xL, sl.q, sl.kv, sl.isNew, mv⟩

/-- Exact-basis precondition for `ovPopProg`. -/
@[expose] def OvPopPre (pReh pPool : ι) (w : ℕ) :
    OvEnv × ℕ → AddressSpaceStore ι → Prop
  | (e, u), s =>
    ∃ (rehBits poolBits valCap : ℕ) (ovf : ℕ → List OvEntry)
      (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      OvPortsReady pReh pPool e w rehBits poolBits valCap s ∧
        RootPoolRep valCap e.pool counts vals (s pPool).mem ∧
        OvStackRep e ovf counts vals (s pReh).mem ∧
        u < e.numRoots ∧ 0 < (ovf u).length

private theorem ovPop_mid {pReh pPool : ι} (hReh : (σ pReh).canWrite = true)
    {w rehBits poolBits valCap u : ℕ} {e : OvEnv}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {s : AddressSpaceStore ι}
    (hrdy : OvPortsReady pReh pPool e w rehBits poolBits valCap s)
    (hov : OvStackRep e ovf counts vals (s pReh).mem)
    (hu : u < e.numRoots) (hpos : 0 < (ovf u).length) :
    let c := (ovf u).length
    let j := c - 1
    let top := (ovf u)[j]'(Nat.sub_lt hpos Nat.one_pos)
    let cPos := e.cntOff + u * e.cntBits
    let sPos := e.slotsOff + (u * e.cap + j) * e.slotBits
    let sl : OvSlot := ⟨top.xL, top.q, top.kv, top.isNew⟩
    let p2 := Store.onPort (σ := σ) pReh hReh (writeBitsAtGenProg (⟨0, cPos, e.cntBits, w⟩, j))
    let s1 := (Store.spec σ 0).clientState s p2
    (s1 pReh).width = w ∧ (s1 pReh).frontier = (s pReh).frontier ∧
      (∀ q, q ≠ pReh → s1 q = s q) ∧
      OvRehFrame e w rehBits (s pReh) (s1 pReh) ∧
      OvStackRep e (Function.update ovf u (ovf u).dropLast)
        (Function.update counts (e.numRoots + u) j) vals (s1 pReh).mem ∧
      ((Memory.spec 0).clientState ⟨(s pReh).mem, (s pReh).frontier⟩
        (readOvSlotProg (e, sPos))).frontier ≤ (s pReh).frontier ∧
      StoreTriple (σ := σ) w s (readBitsRO pReh ⟨0, cPos, e.cntBits, w⟩) 2
        (StoreFootprint.only ∅) (fun r s' => r = c ∧ s' = s) ∧
      StoreTriple (σ := σ) w s (Store.onPort pReh hReh (readOvSlotProg (e, sPos))) 8
        (StoreFootprint.only ∅) (fun r s' => r = sl ∧ s' = s) ∧
      StoreTriple (σ := σ) w s p2 4
        (StoreFootprint.only {pReh}) (fun _ s' => s' = s1) := by
  obtain ⟨hw_pos, hw_eq, hc_bd, hs_bd, _, _, hc_read, _, _⟩ :=
    ovOp_bounds hrdy hov hu (by
      have hlen := (hov u hu).1
      omega : (ovf u).length - 1 < e.cap)
  obtain ⟨hw_r, hwf_r, _, _, hv⟩ := hrdy
  let c := (ovf u).length
  let j := c - 1
  let top := (ovf u)[j]'(Nat.sub_lt hpos Nat.one_pos)
  let cPos := e.cntOff + u * e.cntBits
  let sPos := e.slotsOff + (u * e.cap + j) * e.slotBits
  let sl : OvSlot := ⟨top.xL, top.q, top.kv, top.isNew⟩
  have hro : StoreTriple (σ := σ) w s (readBitsRO pReh ⟨0, cPos, e.cntBits, w⟩) 2
      (StoreFootprint.only ∅) fun r s' => r = c ∧ s' = s :=
    readOvCnt_storeTriple hw_pos (by omega) hv.reh_fr hwf_r hc_read
  obtain ⟨_, hft1⟩ := readOvSlotProg_framedTriple (s := ⟨(s pReh).mem, (s pReh).frontier⟩)
    hv.w_eq hv.xLBits_le_w hv.qBits_le_w hv.kvBits_le_w hv.slotBits_eq hs_bd
    hv.rehBits_fits hv.reh_fr
  have hslot_eq : readOvSlot e (s pReh).mem sPos = sl :=
    ((hov u hu).2.2.2 j (Nat.sub_lt hpos Nat.one_pos)).2.1
  obtain ⟨⟨_, _, _, hfr1_0⟩, htr1, _, _⟩ := StoreTriple.onPort_read_step (σ := σ) (s := s) pReh
    hReh rfl (readOvSlotProg (e, sPos)) (fun _ => True) hw_r hwf_r trivial (hslot_eq ▸ hft1)
  obtain ⟨htr2, hw1, hfe1, hoth1, hfrm1, hpres1, hcnt1⟩ := ovRehFrame_writeCnt hReh j hw_r hwf_r
    hw_pos hv.cntBits_pos hv.cntBits_le_w hv.cnt_le_slots hv.slots_le_total hv.reh_fr hu
    (by
      have hlen := (hov u hu).1
      have hcl := hv.cap_lt_cnt
      omega)
  exact ⟨hw1, hfe1, hoth1, hfrm1,
    ovStackRep_of_pop hov hw_eq hv.slotBits_eq hv.cnt_le_slots hu hcnt1 hpres1, hfr1_0,
    hro, htr1, htr2⟩

/-- Paired safety and framed triple for `ovPopProg`. -/
theorem ovPopProg_storeTriple {pReh pPool : ι} (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) (hne : pReh ≠ pPool)
    {w rehBits poolBits valCap u : ℕ} {e : OvEnv}
    {ovf : ℕ → List OvEntry} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {s : AddressSpaceStore ι}
    (hrdy : OvPortsReady pReh pPool e w rehBits poolBits valCap s)
    (hpool : RootPoolRep valCap e.pool counts vals (s pPool).mem)
    (hov : OvStackRep e ovf counts vals (s pReh).mem)
    (hu : u < e.numRoots) (hpos : 0 < (ovf u).length) :
    let c := (ovf u).length
    let top := (ovf u)[c - 1]'(Nat.sub_lt hpos Nat.one_pos)
    let counts' := Function.update counts (e.numRoots + u) (c - 1)
    let ovf' := Function.update ovf u (ovf u).dropLast
    OvPopPre pReh pPool w (e, u) s ∧
      StoreTriple (σ := σ) w s (ovPopProg pReh pPool hReh hPool (e, u))
        (36 * e.pool.slabSize + 22) (StoreFootprint.only {pReh, pPool}) fun res s' =>
          res = top ∧
            (∀ q, q ≠ pReh → q ≠ pPool → s' q = s q) ∧
            OvRehFrame e w rehBits (s pReh) (s' pReh) ∧
            (s' pPool).width = w ∧
            Memory.WellFormed w ⟨(s' pPool).mem, (s' pPool).frontier⟩ ∧
            (s' pPool).frontier = (s pPool).frontier ∧
            RootPoolRep valCap e.pool counts' vals (s' pPool).mem ∧
            OvStackRep e ovf' counts' vals (s' pReh).mem := by
  refine ⟨⟨rehBits, poolBits, valCap, ovf, counts, vals, hrdy, hpool, hov, hu, hpos⟩, ?_⟩
  obtain ⟨_, _, hoth1, hfrm, hov', _, hro, htr1, htr2⟩ := ovPop_mid hReh hrdy hov hu hpos
  obtain ⟨_, hw_eq, _, _, hu_pool, _, _, _, _⟩ :=
    ovOp_bounds hrdy hov hu (by
      have hlen := (hov u hu).1
      omega : (ovf u).length - 1 < e.cap)
  obtain ⟨_, _, hw_p, hwf_p, hv⟩ := hrdy
  let c := (ovf u).length
  let top := (ovf u)[c - 1]'(Nat.sub_lt hpos Nat.one_pos)
  let s1 := (Store.spec σ 0).clientState s (Store.onPort pReh hReh
    (writeBitsAtGenProg (⟨0, e.cntOff + u * e.cntBits, e.cntBits, w⟩, c - 1)))
  let p3 := Store.onPort pPool hPool (poolPopBackGenProg (e.pool, (e.numRoots + u, c)))
  let s2 := (Store.spec σ 0).clientState s1 p3
  have hs1_pool : s1 pPool = s pPool := hoth1 pPool hne.symm
  have hft3 := poolPopBack_framedTriple hv.pool_valid hwf_p hv.pool_fr hv.pool_ptr hpool
    hu_pool (hov u hu).2.2.1.symm hpos
  obtain ⟨_, htr3, hw2, hfe2, hoth2, _, hr3, _, hwf2, _, hpool2, _⟩ :=
    StoreTriple.onPort_step (σ := σ) pPool hPool hs1_pool _ (fun _ => True) hw_p hwf_p
      trivial hft3 (fun _ _ hq => hq.2.1.le)
  have hmv_eq : (Store.spec σ 0).clientResult s1 p3 = top.mv :=
    hr3.trans ((hov u hu).2.2.2 _ (Nat.sub_lt hpos Nat.one_pos)).2.2
  have htr3' : StoreTriple (σ := σ) w s1 p3 (36 * e.pool.slabSize + 8)
      (StoreFootprint.only {pReh, pPool}) (fun res s' => res = top.mv ∧ s' = s2) :=
    htr3.mono le_rfl
      (fun _ _ hm => by
        simp only [StoreFootprint.only, Set.mem_ofPred_eq] at hm ⊢
        subst hm
        exact Set.mem_insert_of_mem _ (Set.mem_singleton_self _))
      Set.Subset.rfl fun _ _ _ h => ⟨h.1.trans hmv_eq, h.2⟩
  have hcomp : StoreTriple (σ := σ) w s (ovPopProg pReh pPool hReh hPool (e, u))
      (36 * e.pool.slabSize + 22) (StoreFootprint.only {pReh, pPool}) fun res s' =>
        res = top ∧ s' = s2 := by
    dsimp only [ovPopProg]
    rw [pure_bind, pure_bind, hw_eq]
    refine StoreTriple.bind_eq_only (c₁ := 2) (c₂ := 36 * e.pool.slabSize + 20)
      (Set.empty_subset _) hro ?_ (by omega)
    rw [pure_bind, pure_bind]
    refine StoreTriple.bind_eq_only (c₁ := 8) (c₂ := 36 * e.pool.slabSize + 12)
      (Set.empty_subset _) htr1 ?_ (by omega)
    refine StoreTriple.bind_eq_only (c₁ := 4) (c₂ := 36 * e.pool.slabSize + 8)
      (Set.singleton_subset_iff.mpr (Set.mem_insert_self _ _))
      (htr2.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
        fun (a : Unit) _ _ h => ⟨Subsingleton.elim a (), h⟩)
      ?_ (by omega)
    exact StoreTriple.bind_eq_only (c₁ := 36 * e.pool.slabSize + 8) (c₂ := 0)
      (c := 36 * e.pool.slabSize + 8) Set.Subset.rfl
      htr3' (StoreTriple.pure ⟨rfl, rfl⟩) le_rfl
  refine hcomp.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun res s' _ ⟨hres, hs'⟩ => ?_
  subst hres hs'
  have hreh_eq : s2 pReh = s1 pReh := hoth2 pReh hne
  have hfrm' : OvRehFrame e w rehBits (s pReh) (s2 pReh) := by
    rw [hreh_eq]
    exact hfrm
  have hov'' : OvStackRep e (Function.update ovf u (ovf u).dropLast)
      (Function.update counts (e.numRoots + u) (c - 1)) vals (s2 pReh).mem := by
    rw [hreh_eq]
    exact hov'
  refine ⟨rfl, fun q hqr hqp => (hoth2 q hqp).trans (hoth1 q hqr), hfrm',
    hw2, hwf2, hfe2, hpool2, hov''⟩

private def ovPopProgAux (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) : OvEnv × ℕ → Store.Prog σ OvEntry
  | (e, u) => do
    let w ← pure e.pool.w
    let cPos ← pure (e.cntOff + u * e.cntBits)
    let z ← pure 0
    let c ← readBitsRO pReh ⟨z, cPos, e.cntBits, w⟩
    let j ← pure (c - 1)
    let sPos ← pure (e.slotsOff + (u * e.cap + j) * e.slotBits)
    let sl ← Store.onPort pReh hReh (readOvSlotProg (e, sPos))
    Store.onPort pReh hReh (writeBitsAtGenProg (⟨z, cPos, e.cntBits, w⟩, j))
    let mv ← Store.onPort pPool hPool (poolPopBackGenProg (e.pool, (e.numRoots + u, c)))
    pure ⟨sl.xL, sl.q, sl.kv, sl.isNew, mv⟩

omit [DecidableEq ι] in
private theorem ovPopProgAux_eq (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) (x : OvEnv × ℕ) :
    ovPopProgAux pReh pPool hReh hPool x = ovPopProg pReh pPool hReh hPool x := by
  rcases x with ⟨e, u⟩
  dsimp only [ovPopProgAux, ovPopProg]
  simp only [pure_bind]

/-- Zero-work exact-basis realization of `ovPopProg`. -/
theorem realizes_ovPop (pReh pPool : ι) (hReh : (σ pReh).canWrite = true)
    (hPool : (σ pPool).canWrite = true) (hne : pReh ≠ pPool) :
    Store.Realizes σ .exact (ovPopProg pReh pPool hReh hPool)
      WordEncoding.encode WordEncoding.encode
      (OvPopPre pReh pPool) (fun _ _ => 0) := by
  refine Store.Realizes.congr ?_ (ovPopProgAux_eq pReh pPool hReh hPool)
  have hro := realizes_readBitsRO (σ := σ) pReh
  realize [hro, realizesBounded_readOvSlot, realizesBounded_writeBitsAtGen,
    realizesBounded_poolPopBackGen]
  all_goals
    rcases d with ⟨e, u⟩
    dsimp only at *
    obtain ⟨rehBits, poolBits, valCap, ovf, counts, vals, hrdy, hpool, hov, hu, hpos⟩ := h
    obtain ⟨hw_pos, hw_eq, hc_bd, hs_bd, hu_pool, hnr_w, hc_read, huc, hucs⟩ :=
      ovOp_bounds hrdy hov hu (by
        have hlen := (hov u hu).1
        omega : (ovf u).length - 1 < e.cap)
    obtain ⟨hw1, hfe1, hoth1, _, _, hfr1_0, _, _, _⟩ := ovPop_mid hReh hrdy hov hu hpos
    obtain ⟨hw_r, hwf_r, hw_p, hwf_p, hv⟩ := hrdy
    have hcp := hv.cntBits_pos
    let sPos := e.slotsOff + (u * e.cap + ((ovf u).length - 1)) * e.slotBits
    have hft_rd := (readOvSlotProg_framedTriple (s := ⟨(s pReh).mem, (s pReh).frontier⟩)
      hv.w_eq hv.xLBits_le_w hv.qBits_le_w hv.kvBits_le_w hv.slotBits_eq hs_bd
      hv.rehBits_fits hv.reh_fr).2
    have hread_st : (Store.spec σ 0).clientState s
        (Store.onPort pReh hReh (readOvSlotProg (e, sPos))) = s :=
      (StoreTriple.onPort_read_step (σ := σ) (s := s) pReh hReh rfl
        (readOvSlotProg (e, sPos)) (fun _ => True) hw_r hwf_r trivial hft_rd).2.2.2
    try rw [hw_eq]
    try rw [clientResult_readBitsRO]
    try rw [clientState_readBitsRO]
    try rw [hc_read]
    try rw [hread_st]
    first
    | exact readBitsROPre_base0 hw_pos hv.cntBits_le_w (by omega)
        (hv.reh_fr.trans_lt hwf_r.frontier_fits).le
    | exact ⟨rehBits, hv.w_eq, hw_pos, hv.xLBits_le_w, hv.qBits_le_w, hv.kvBits_le_w,
        hv.slotBits_eq, hs_bd, hv.rehBits_fits, hv.reh_fr⟩
    | exact bitAccessPre_of_le hw_pos hv.cntBits_le_w (by omega) hv.reh_fr
    | exact ⟨poolBits, valCap, counts, vals, hv.pool_valid,
        (hoth1 pPool hne.symm).symm ▸ hv.pool_fr, hv.pool_ptr,
        (hoth1 pPool hne.symm).symm ▸ hpool, hu_pool, (hov u hu).2.2.1.symm, hpos⟩
    | exact hw_r
    | exact hwf_r.frontier_fits
    | exact hfr1_0
    | exact (clientState_writeBitsAtGenProg _ _ _ ▸ le_rfl)
    | exact (hoth1 pPool hne.symm).symm ▸ hw_p
    | exact (hoth1 pPool hne.symm).symm ▸ hwf_p.frontier_fits
    | exact (by
        rw [hoth1 pPool hne.symm, ← Cslib.WordRAM.Realization.clientState_width w]
        exact (poolPopBack_framedTriple hv.pool_valid hwf_p hv.pool_fr hv.pool_ptr hpool
          hu_pool (hov u hu).2.2.1.symm hpos).post.2.1.le)
    | exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hv.cntBits_pos) (by omega)
    | exact Nat.lt_of_le_of_lt (by omega) hv.rehBits_fits
    | omega
    | fits

end Ops

/-! ## Boundary witnesses -/

private def witnessPool : RootPoolEnv where
  w := 10
  streamBase := 0
  dirBitOff := 0
  valPoolBitOff := 224
  numRoots := 4
  tableCap1 := 2
  poolCap := 4
  slabSize := 1
  ptrBits := 4
  valBits := 10

private def witnessEnv : OvEnv where
  pool := witnessPool
  numRoots := 2
  cntOff := 3
  slotsOff := 9
  slotBits := 31
  cap := 2
  cntBits := 2
  xLBits := 10
  qBits := 10
  kvBits := 10

/-- Non-vacuity and boundary witness: `OvEnv.Valid` holds at `w = 10` with unaligned offsets and
`slotBits = 31 > w` (`valCap = 2 ^ w`), and with zero-width metadata and value fields
(`xLBits = qBits = kvBits = valBits = 0`, `slotBits = 1`, `valCap = 1`), and rejects `cap = 4`
at `cntBits = 2`. -/
private example :
    witnessEnv.Valid 10 140 264 1024 18 29 ∧
      ({ witnessEnv with
          pool := { witnessPool with valBits := 0 }
          xLBits := 0, qBits := 0, kvBits := 0, slotBits := 1 }).Valid 10 140 225 1 18 29 ∧
      ¬ ({ witnessEnv with cap := 4 }).Valid 10 140 264 1024 18 29 := by
  refine ⟨?_, ?_, fun h => absurd h.cap_lt_cnt (by decide)⟩
  all_goals exact
      { pool_roots := rfl, cap_le_table := by decide, cap_lt_cnt := by decide,
        cntBits_pos := by decide, cntBits_le_w := by decide, xLBits_le_w := by decide,
        qBits_le_w := by decide, kvBits_le_w := by decide, slotBits_eq := rfl,
        cnt_le_slots := by decide, slots_le_total := by decide, rehBits_fits := by decide,
        reh_fr := by decide,
        pool_valid :=
          { hw := rfl, hslab := by decide, hptr_pos := by decide, hptr_w := by decide,
            hV_vb := by decide, hval_w := by decide, hdir_val := by decide,
            hval_pos := by decide, hval_tot := by decide, htotal_pow := by decide },
        pool_ptr :=
          { maxRootSlabs_le := by decide, maxPoolSlabs_le := by decide, tailDir_le := by decide },
        pool_fr := by decide }

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.GlobalRehash

end
