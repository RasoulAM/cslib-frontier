/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Disjoint Bitwise Bitstream Copy Loop on the Word RAM

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5). Provides a parameter-free, width-blind `Memory.Prog` loop `copyBitsLoopProg` over
`Bitstream` that copies `len` bits (including `len = 0` and `len > w`) from `[src, src + len)` to
a disjoint slice `[dst, dst + len)` inside a single `tot`-bit bitstream in `6 * len` memory
operations, placed in a sibling module of `Bitstream` so `Bitstream` stays free of `ForRange`.

## Main definitions

* `CopyBitsEnv`, `encCopyBitsEnv`: `4`-word runtime environment `(w, sb, srcOff, dstOff)` and its
  faithful `WordEncoding`.
* `copyBitsLoopProg`, `CopyBitsLoopPre`: non-exposed bitwise copy loop and its realization safety
  domain.

## Main results

* `realizesBounded_copyBitsLoop`: uniform `RealizesBounded .exact` (`work = 0`) certificate for
  `copyBitsLoopProg`.
* `copyBitsLoop_spec`: paired safety precondition and `6 * len` `Memory.FramedTriple` for copying
  between any two disjoint bit slices (`dst + len ≤ src ∨ src + len ≤ dst`) inside `[0, tot)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamCopy

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.WordRAM.Realization.WordEncoding (encode)
open BitPackedArray Bitstream

/-- Four-word runtime environment `(w, sb, srcOff, dstOff)` for `copyBitsLoopProg`. -/
structure CopyBitsEnv where
  /-- Word width of the packed bitstream. -/
  w : ℕ
  /-- Base word address of the packed bitstream. -/
  sb : ℕ
  /-- Starting bit offset of the source slice. -/
  srcOff : ℕ
  /-- Starting bit offset of the destination slice. -/
  dstOff : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `CopyBitsEnv`. -/
word_enc_structure encCopyBitsEnv : CopyBitsEnv where
  w : wordWords, sb : wordWords, srcOff : wordWords, dstOff : wordWords

instance : WordEncoding CopyBitsEnv := ⟨4, encCopyBitsEnv⟩

private def copyBitProg : CopyBitsEnv × ℕ → Memory.Prog Unit
  | (e, i) => do
    let b ← readBitsAtGenProg ⟨e.sb, e.srcOff + i, 1, e.w⟩
    writeBitsAtGenProg (⟨e.sb, e.dstOff + i, 1, e.w⟩, b)

private def CopyBitPre (w : ℕ) : CopyBitsEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    let aS : BitAccess := ⟨e.sb, e.srcOff + i, 1, e.w⟩
    let aD : BitAccess := ⟨e.sb, e.dstOff + i, 1, e.w⟩
    1 ≤ w ∧ Fits w (e.srcOff + i) ∧ Fits w (e.dstOff + i) ∧
      BitAccessPre w aS s ∧
      BitAccessPre w aD ((Memory.spec 0).clientState s (readBitsAtGenProg aS))

private theorem realizesBounded_copyBit :
    RealizesBounded .exact copyBitProg encode encode CopyBitPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨_, _⟩
    obtain ⟨hw1, _, _, _, _⟩ := h
    have _ : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    assumption

/-- Copy `len` bits one at a time from `[e.srcOff, e.srcOff + len)` to `[e.dstOff, e.dstOff + len)`
in the bitstream at base `e.sb` (`6 * len` memory operations). -/
def copyBitsLoopProg : CopyBitsEnv × ℕ → Memory.Prog Unit
  | (e, len) => forRangeProg copyBitProg e len

/-- Non-exposed safety domain for `copyBitsLoopProg`, discharged by `copyBitsLoop_spec`. -/
def CopyBitsLoopPre (w : ℕ) : CopyBitsEnv × ℕ → Memory.State → Prop
  | (e, len), s => forRangeSafe copyBitProg CopyBitPre w e len s

/-- Uniform frontier-bounded `RealizesBounded .exact` (`work = 0`) certificate for
`copyBitsLoopProg`. -/
theorem realizesBounded_copyBitsLoop :
    RealizesBounded .exact copyBitsLoopProg encode encode CopyBitsLoopPre (fun _ _ => 0) :=
  realizesBounded_forRangeProg realizesBounded_copyBit fun ⟨_, _⟩ _ => by
    dsimp only [copyBitProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Paired safety precondition and `6 * len` `Memory.FramedTriple` for `copyBitsLoopProg` copying
between any two disjoint bit slices `[src, src + len)` and `[dst, dst + len)` inside `[0, tot)`,
preserving the frontier, `Memory.WellFormed`, and every single bit outside `[dst, dst + len)`. -/
theorem copyBitsLoop_spec {w sb src dst len tot : ℕ} {s : Memory.State}
    (htot : tot < 2 ^ w) (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (hsrc : src + len ≤ tot) (hdst : dst + len ≤ tot)
    (hfr : sb + packedWords tot 1 w ≤ s.frontier) (hwf : Memory.WellFormed w s) :
    let e : CopyBitsEnv := ⟨w, sb, src, dst⟩
    CopyBitsLoopPre w (e, len) s ∧
    Memory.FramedTriple w s (copyBitsLoopProg (e, len)) (6 * len)
      (Set.Ico sb (sb + packedWords tot 1 w)) fun () t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        (∀ i < len, readBitsAt sb (dst + i) 1 w t.mem = readBitsAt sb (src + i) 1 w s.mem) ∧
        (∀ o, (o + 1 ≤ dst ∨ dst + len ≤ o) →
          readBitsAt sb o 1 w t.mem = readBitsAt sb o 1 w s.mem) := by
  intro e
  refine forRangeProg_framed
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ i < k, readBitsAt sb (dst + i) 1 w t.mem = readBitsAt sb (src + i) 1 w s.mem) ∧
      (∀ o, (o + 1 ≤ dst ∨ dst + len ≤ o) →
        readBitsAt sb o 1 w t.mem = readBitsAt sb o 1 w s.mem))
    ⟨rfl, hwf, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun k hk t ⟨hfrt, hwft, hcp, hout⟩ _ => ?_) (fun _ hI _ => hI)
  have hfr_t := hfr.trans_eq hfrt.symm
  have hs_lt : src + k < tot := by omega
  have hd_lt : dst + k < tot := by omega
  have hw : 0 < w := Nat.pos_of_ne_zero fun hw0 => by
    rw [hw0, pow_zero] at htot
    omega
  have hw1 : 1 ≤ w := hw
  refine ⟨?_, ?_⟩
  · dsimp only [CopyBitPre, e]
    rw [clientState_readBitsAtGenProg]
    exact ⟨hw1, hs_lt.trans htot, hd_lt.trans htot,
      ⟨tot, rfl, hw, hw1, hs_lt, hfr_t⟩, ⟨tot, rfl, hw, hw1, hd_lt, hfr_t⟩⟩
  · dsimp only [copyBitProg, e]
    refine (readBitsAtGenProg_framedTriple (w := w) (a := ⟨sb, src + k, 1, w⟩)
      rfl hw hs_lt hfr_t).call_eq (c₂ := 4) (Set.empty_subset _) ?_
    let bv := readBitsAt sb (src + k) 1 w t.mem
    refine (writeBitsAtGenProg_framedTriple (w := w) (a := ⟨sb, dst + k, 1, w⟩) (val := bv)
      rfl hw1 hd_lt hwft hfr_t).mono le_rfl fun _ t' ht' => ?_
    dsimp only at ht'
    subst ht'
    refine ⟨hfrt, hwft.writeBitsAt hw1 bv, fun i hi => ?_, fun o ho => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)) t.mem bv).trans (hcp i hlt)
      · exact (readBitsAt_writeBitsAt_self _ _ _ _ _ (readBitsAt_lt _ _ 1 _ _)).trans
          (hout (src + i) (by omega))
    · exact (readBitsAt_writeBitsAt_of_disjoint hw
        (ho.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega))) t.mem bv).trans
        (hout o ho)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamCopy

end
