/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobProcessor
public import CslibFrontier.Computability.WordRAM.TableRows
public import CslibFrontier.Computability.WordRAM.Trace.JobRawArrayEmitter
import CslibFrontier.Computability.WordRAM.LayoutPacking
import CslibFrontier.Foundations.Data.List.Counting

/-!
# The base table of a layout

The base `LocalJobBase` of a local job is shared by a whole lane orbit. This file lays out the
bases of a layout in memory, each with three tables: the seed table, two words per row, the halo
table, three words per row, and the table of received blocks, two words per row. A base is stored
as the bits `WordEmitter.stream true (delimit (eLocalJobBase base))`, one `0`/`1` word per bit.

The base table of a layout with `outB` bases, placed at `baseTbl0`, starts with one seven-word
entry `BaseEntry` per base: the address and number of the base's bits, the addresses and numbers
of rows of the seed and halo tables, and the address of the table of received blocks. The words
of the bases follow, base after base: the bits, then the seed, halo and received-block tables.
`packOneLayout` computes the entries and the words. Placed at `baseTbl0`, the words hold every
entry at `baseTbl0 + 7 * b` and every base's bits and tables at the addresses of its entry, and
all of these end within the words.

The gather program `LocalDirectoryGather` reads entry words `0` to `3` in this layout:
`LocalDirectoryGather.stepCopyPre_exec` takes the address of a base's bits in entry word `0`, their
number in word `1`, and the bits as `0`/`1` words at that address, which is what
`packOneLayout_entry`, `packOneLayout_baseTagLen` and `packOneLayout_blobs` give.

## Main definitions

* `BaseEntry`, `BaseEntry.toList`: the entry of a base and its seven stored words.
* `packOneLayout`: the entries and the words of the base table of a layout.

## Main results

* `packOneLayout_entry`: the words hold the entry of base `b` at `baseTbl0 + 7 * b`.
* `packOneLayout_blobs`: the words hold each base's bits and tables at its entry's addresses.
* `packOneLayout_end`: these bits and tables end within the words.
* `packOneLayout_length`: the number of words.
* `packOneLayout_fits`: every word fits in `w` bits once the end address and the table rows do.
* `packOneLayout_baseTagLen`, `packOneLayout_seedCount`, `packOneLayout_haloLen`: the counts stored
  in an entry.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.Encoding

/-- The entry of a base in the base table of a layout. -/
structure BaseEntry where
  /-- Address of the base's bits. -/
  baseTagPtr : ℕ
  /-- Number of the base's bits. -/
  baseTagLen : ℕ
  /-- Address of the seed table, two words per row. -/
  seedTblPtr : ℕ
  /-- Number of rows of the seed table. -/
  seedCount : ℕ
  /-- Address of the halo table, three words per row. -/
  haloTblPtr : ℕ
  /-- Number of rows of the halo table. -/
  haloLen : ℕ
  /-- Address of the table of received blocks, two words per row. -/
  recvTblPtr : ℕ

/-- The entry as stored, one word per field. -/
@[expose] def BaseEntry.toList (e : BaseEntry) : List ℕ :=
  [e.baseTagPtr, e.baseTagLen, e.seedTblPtr, e.seedCount, e.haloTblPtr, e.haloLen, e.recvTblPtr]

private theorem BaseEntry.length_toList (e : BaseEntry) : e.toList.length = 7 :=
  rfl

/-- The words of one base: its bits, then its seed, halo and received-block tables. -/
private def baseWords (base : LocalJobBase) (seeds : List (ℕ × ℕ)) (halos : List (ℕ × ℕ × ℕ))
    (recvs : List (ℕ × ℕ)) : List ℕ :=
  (WordEmitter.stream true (delimit (eLocalJobBase base))).map Bool.toNat ++
    Block.pairWords seeds ++ Block.tripleWords halos ++ Block.pairWords recvs

/-- The words of the bases, placed after the `outB` entries: the start addresses of the bases and
the words. -/
private def basesPacked {outB : ℕ} (baseTbl0 : ℕ) (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ)) (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ)) : List ℕ × List ℕ :=
  Block.packBlocks (baseTbl0 + 7 * outB)
    (List.ofFn fun b => baseWords (baseObjs b) (seeds b) (halos b) (recvs b))

/-- The entry of base `b`. -/
private def entryAt {outB : ℕ} (baseTbl0 : ℕ) (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ)) (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ)) (b : Fin outB) : BaseEntry :=
  let p := (basesPacked baseTbl0 baseObjs seeds halos recvs).1[b.val]?.getD 0
  let tagLen := (WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))).length
  { baseTagPtr := p
    baseTagLen := tagLen
    seedTblPtr := p + tagLen
    seedCount := (seeds b).length
    haloTblPtr := p + tagLen + 2 * (seeds b).length
    haloLen := (halos b).length
    recvTblPtr := p + tagLen + 2 * (seeds b).length + 3 * (halos b).length }

/-- The base table of a layout with `outB` bases, placed at `baseTbl0`: the entries of the bases
and the words to store. The words are the `outB` entries, seven words each, then for every base
`b` in order its bits `WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))` as `0`/`1`
words, its seed table `Block.pairWords (seeds b)`, its halo table `Block.tripleWords (halos b)`
and its table of received blocks `Block.pairWords (recvs b)`. -/
def packOneLayout {outB : ℕ} (baseTbl0 : ℕ) (baseObjs : Fin outB → LocalJobBase)
    (seeds : Fin outB → List (ℕ × ℕ)) (halos : Fin outB → List (ℕ × ℕ × ℕ))
    (recvs : Fin outB → List (ℕ × ℕ)) : (Fin outB → BaseEntry) × List ℕ :=
  let entries := entryAt baseTbl0 baseObjs seeds halos recvs
  (entries, (List.finRange outB).flatMap (fun b => (entries b).toList) ++
    (basesPacked baseTbl0 baseObjs seeds halos recvs).2)

variable {outB baseTbl0 : ℕ} {baseObjs : Fin outB → LocalJobBase}
  {seeds : Fin outB → List (ℕ × ℕ)} {halos : Fin outB → List (ℕ × ℕ × ℕ)}
  {recvs : Fin outB → List (ℕ × ℕ)} {mem : ℕ → ℕ}

private theorem baseWords_length (base : LocalJobBase) (seeds : List (ℕ × ℕ))
    (halos : List (ℕ × ℕ × ℕ)) (recvs : List (ℕ × ℕ)) :
    (baseWords base seeds halos recvs).length =
      (WordEmitter.stream true (delimit (eLocalJobBase base))).length + 2 * seeds.length +
        3 * halos.length + 2 * recvs.length := by
  simp only [baseWords, List.length_append, List.length_map, Block.pairWords_length,
    Block.tripleWords_length]

/-- The entries take seven words each. -/
private theorem entries_length (entries : Fin outB → BaseEntry) :
    ((List.finRange outB).flatMap fun b => (entries b).toList).length = 7 * outB := by
  rw [List.length_flatMap_of_forall_length_eq (k := 7) fun _ _ => BaseEntry.length_toList _,
    List.length_finRange, Nat.mul_comm]

private theorem packOneLayout_fst :
    (packOneLayout baseTbl0 baseObjs seeds halos recvs).1 =
      entryAt baseTbl0 baseObjs seeds halos recvs :=
  rfl

private theorem packOneLayout_snd :
    (packOneLayout baseTbl0 baseObjs seeds halos recvs).2 =
      (List.finRange outB).flatMap
          (fun b => (entryAt baseTbl0 baseObjs seeds halos recvs b).toList) ++
        (basesPacked baseTbl0 baseObjs seeds halos recvs).2 :=
  rfl

/-- The words end where the words of the bases end. -/
private theorem packOneLayout_stop :
    baseTbl0 + (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length =
      baseTbl0 + 7 * outB + (basesPacked baseTbl0 baseObjs seeds halos recvs).2.length := by
  rw [packOneLayout_snd, List.length_append, entries_length, Nat.add_assoc]

/-! ### The entries -/

/-- The number of bits of base `b` stored in its entry. -/
@[simp] theorem packOneLayout_baseTagLen (b : Fin outB) :
    ((packOneLayout baseTbl0 baseObjs seeds halos recvs).1 b).baseTagLen =
      (WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))).length := by
  rw [packOneLayout_fst]; rfl

/-- The number of rows of the seed table of base `b` stored in its entry. -/
@[simp] theorem packOneLayout_seedCount (b : Fin outB) :
    ((packOneLayout baseTbl0 baseObjs seeds halos recvs).1 b).seedCount = (seeds b).length := by
  rw [packOneLayout_fst]; rfl

/-- The number of rows of the halo table of base `b` stored in its entry. -/
@[simp] theorem packOneLayout_haloLen (b : Fin outB) :
    ((packOneLayout baseTbl0 baseObjs seeds halos recvs).1 b).haloLen = (halos b).length := by
  rw [packOneLayout_fst]; rfl

/-! ### Reading the base table back -/

/-- Placed at `baseTbl0`, the words of `packOneLayout` hold the entry of base `b` at
`baseTbl0 + 7 * b`. -/
theorem packOneLayout_entry
    (image : Block.HoldsList baseTbl0 (packOneLayout baseTbl0 baseObjs seeds halos recvs).2 mem)
    (b : Fin outB) :
    Block.HoldsList (baseTbl0 + 7 * b.val)
      ((packOneLayout baseTbl0 baseObjs seeds halos recvs).1 b).toList mem := by
  rw [packOneLayout_snd, Block.holdsList_append_iff] at image
  have h := image.1
  rw [Block.holdsList_flatMap_iff (width := 7) fun x _ => BaseEntry.length_toList _] at h
  have hb := h b.val (by simp)
  rw [packOneLayout_fst]
  rwa [List.getElem_finRange,
    show Fin.cast List.length_finRange ⟨b.val, by simp⟩ = b from Fin.ext rfl] at hb

/-- Placed at `baseTbl0`, the words of `packOneLayout` hold the bits of base `b`, as `0`/`1`
words, and its seed, halo and received-block tables at the addresses of its entry. -/
theorem packOneLayout_blobs
    (image : Block.HoldsList baseTbl0 (packOneLayout baseTbl0 baseObjs seeds halos recvs).2 mem)
    (b : Fin outB) :
    let e := (packOneLayout baseTbl0 baseObjs seeds halos recvs).1 b
    Block.HoldsList e.baseTagPtr
        ((WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))).map Bool.toNat) mem ∧
      Block.HoldsList e.seedTblPtr (Block.pairWords (seeds b)) mem ∧
      Block.HoldsList e.haloTblPtr (Block.tripleWords (halos b)) mem ∧
      Block.HoldsList e.recvTblPtr (Block.pairWords (recvs b)) mem := by
  rw [packOneLayout_snd, Block.holdsList_append_iff, entries_length] at image
  have hb := Block.packBlocks_read_getD image.2 (i := b.val) (by simp)
  simp only [List.getElem_ofFn, Fin.eta, baseWords, Block.holdsList_append_iff, List.length_append,
    List.length_map, Block.pairWords_length, Block.tripleWords_length, ← Nat.add_assoc] at hb
  exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

/-- The bits and the tables of base `b` end within the words of `packOneLayout`. -/
theorem packOneLayout_end (b : Fin outB) :
    let e := (packOneLayout baseTbl0 baseObjs seeds halos recvs).1 b
    let stop := baseTbl0 + (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length
    e.baseTagPtr + e.baseTagLen ≤ stop ∧ e.seedTblPtr + 2 * (seeds b).length ≤ stop ∧
      e.haloTblPtr + 3 * (halos b).length ≤ stop ∧ e.recvTblPtr + 2 * (recvs b).length ≤ stop := by
  have h := Block.packBlocks_getD_add_le (baseTbl0 + 7 * outB)
    (List.ofFn fun b => baseWords (baseObjs b) (seeds b) (halos b) (recvs b)) (i := b.val)
    (by simp)
  simp only [List.getElem_ofFn, Fin.eta, baseWords_length] at h
  simp only [packOneLayout_stop, packOneLayout_fst, entryAt, basesPacked]
  omega

/-- The base table of a layout takes seven words per base, plus the bits and the table words of
every base. -/
theorem packOneLayout_length :
    (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length =
      7 * outB +
        ∑ b : Fin outB,
          ((WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))).length +
            2 * (seeds b).length + 3 * (halos b).length + 2 * (recvs b).length) := by
  simp only [packOneLayout_snd, List.length_append, entries_length, basesPacked,
    Block.packBlocks_words_length, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    baseWords_length]

/-- Every word of the base table of a layout fits in `w` bits when the address just past it does
and the rows of every seed, halo and received-block table do. -/
theorem packOneLayout_fits {w : ℕ}
    (hEnd : Fits w (baseTbl0 + (packOneLayout baseTbl0 baseObjs seeds halos recvs).2.length))
    (hSeeds : ∀ b, ∀ e ∈ seeds b, Fits w e.1 ∧ Fits w e.2)
    (hHalos : ∀ b o m s, (o, m, s) ∈ halos b → Fits w o ∧ Fits w m ∧ Fits w s)
    (hRecvs : ∀ b, ∀ e ∈ recvs b, Fits w e.1 ∧ Fits w e.2) :
    ∀ x ∈ (packOneLayout baseTbl0 baseObjs seeds halos recvs).2, Fits w x := by
  intro x hx
  have hBit : x ≤ 1 → Fits w x := fun h1 =>
    hEnd.of_le (h1.trans (by have := List.length_pos_of_mem hx; omega))
  rw [packOneLayout_snd, List.mem_append, List.mem_flatMap, basesPacked,
    Block.packBlocks_words, List.mem_flatten] at hx
  rcases hx with ⟨b, -, hb⟩ | ⟨_, hl, hb⟩
  · have e := packOneLayout_end (baseTbl0 := baseTbl0) (baseObjs := baseObjs) (seeds := seeds)
      (halos := halos) (recvs := recvs) b
    rw [packOneLayout_fst] at e
    simp only [BaseEntry.toList, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hEnd.of_le (by simp only [entryAt] at e ⊢; omega)
  · obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hl
    simp only [baseWords, List.mem_append, List.mem_map, Block.pairWords, Block.tripleWords,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((⟨bit, -, rfl⟩ | ⟨e, he, rfl | rfl⟩) | ⟨⟨o, m, s⟩, he, rfl | rfl | rfl⟩) |
        ⟨e, he, rfl | rfl⟩
    · exact hBit (Bool.toNat_le bit)
    · exact (hSeeds b e he).1
    · exact (hSeeds b e he).2
    · exact (hHalos b _ _ _ he).1
    · exact (hHalos b _ _ _ he).2.1
    · exact (hHalos b _ _ _ he).2.2
    · exact (hRecvs b e he).1
    · exact (hRecvs b e he).2

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
