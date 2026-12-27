/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Segment
public import CslibFrontier.Computability.PRAM.IndexedRead

/-!
# Reading a job's addresses from one joint index

The prefix sums run over the original physical order. For each job, four
fixed positions delimit its result and helper vertices. Locate a compact
row and redirect a descriptor edge using the same two global maps as in
the single-root case. Only the chosen branch of a read must be in bounds.

## Main results

* `Segment.length_eval` reads the space required by a fresh instance.
* `Segment.old_eval` finds a descriptor in the original solver table.
* `Segment.address_eval` reads the local compact address of a live vertex.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.StableIndex

namespace Segment

variable {n M w t r : ℕ} (seg : Segment n) (idx : LiveIndex n M)

private def firstCount : PRAM.Expr :=
  .bin .sub (idx.ranks.countBefore seg.mid) (idx.ranks.countBefore seg.lo)

/-- Number of live vertices of this job. -/
def lengthCode : PRAM.Expr :=
  .bin .add (seg.firstCount idx)
    (.bin .sub (idx.ranks.countBefore seg.hi) (idx.ranks.countBefore seg.aux))

/-- Map a local offset to the corresponding original descriptor. -/
def old (i : PRAM.Expr) : PRAM.Expr :=
  .readIndexed idx.origin.base <|
    .select (.less i (seg.firstCount idx))
      (.bin .add (idx.ranks.countBefore seg.lo) i)
      (.bin .add (idx.ranks.countBefore seg.aux) (.bin .sub i (seg.firstCount idx)))

/-- Redirect a physical index in either interval to its compact index. -/
def address (i : PRAM.Expr) : PRAM.Expr :=
  let rank := PRAM.Expr.readIndexed idx.ranks.base i
  .bin .sub
    (.select (.less (idx.ranks.countBefore seg.mid) rank)
      (.bin .add (seg.firstCount idx) (.bin .sub rank (idx.ranks.countBefore seg.aux)))
      (.bin .sub rank (idx.ranks.countBefore seg.lo)))
    (.literal 1)

variable {mem : Memory M w} {mask : Fin n → Bool} {idx : LiveIndex n M}

private theorem first_eval (width : M ≤ 2 ^ w) (maps : idx.Maps mask mem)
    (fit : WordRAM.Fits w n) :
    Evaluates mem (seg.firstCount idx) (count mask seg.mid - count mask seg.lo) 5 2 := by
  have le := seg.apart.trans (seg.second.trans seg.fits)
  exact (maps.ranks.countBefore width le).bin (op := .sub)
    (maps.ranks.countBefore width (seg.first.trans le))
    (fit.of_le ((Nat.sub_le ..).trans (count_le ..)))

variable {s : Signature} (q : Segment s.size) {ix : LiveIndex s.size M}
  {keep : Fin s.size → Bool} {e : PRAM.Expr}

theorem length_eval (width : M ≤ 2 ^ w) (maps : ix.Maps keep mem)
    (ok : q.Restricts keep s.mask.get) :
    Evaluates mem (q.lengthCode ix) s.trim.size 11 3 := by
  have fit := Block.fits_length_of_disjoint width ix.disjoint
  have size := q.size_eq ok
  have lo := q.apart.trans (q.second.trans q.fits)
  rw [withinCount, min_eq_right lo, min_eq_right q.fits] at size
  rw [← size]
  exact (q.first_eval width maps fit).bin (op := .add)
    ((maps.ranks.countBefore width q.fits).bin (op := .sub)
      (maps.ranks.countBefore width (q.second.trans q.fits))
      (fit.of_le ((Nat.sub_le ..).trans (count_le ..))))
    (fit.of_le (size.trans_le s.trim_size_le))

theorem old_eval (width : M ≤ 2 ^ w) (maps : ix.Maps keep mem)
    (ok : q.Restricts keep s.mask.get) {i : Fin s.trim.size}
    (ev : Evaluates mem e i.val t r) :
    Evaluates mem (q.old ix e) (s.origin i).val (2 * t + 19) (max 4 (r + 1)) := by
  have fit := Block.fits_length_of_disjoint width ix.disjoint
  have first := q.first_eval width maps fit
  have test := ev.less first
  have rank := q.position_eq ok i
  have here := (q.contains_origin ok i).1
  let j : Fin s.size := ⟨count keep (s.origin i).val, count_lt keep (s.origin i)⟩
  have valid := j.isLt.trans_le fit.le
  have locate : Evaluates mem
      (.select (.less e (q.firstCount ix))
        (.bin .add (ix.ranks.countBefore q.lo) e)
        (.bin .add (ix.ranks.countBefore q.aux) (.bin .sub e (q.firstCount ix)))) j.val
      (t + 6 + 1 + (t + 9)) (max (max r 3) (max 1 (max r 3 + 1))) := by
    apply test.select (t₂ := t + 9) (r₂ := max 1 (max r 3 + 1))
    dsimp only [position] at rank
    dsimp only [j] at valid ⊢
    rw [← rank] at valid ⊢
    split at rank
    · rename_i lower
      rw [ite_eq_left lower, ite_eq_right (by decide), ite_eq_left lower]
      rw [ite_eq_left lower] at valid
      have small := q.first.trans (q.apart.trans (q.second.trans q.fits))
      exact ((maps.ranks.countBefore width small).bin (op := .add) ev valid).mono
        (by omega) (by omega)
    · rename_i higher
      rw [ite_eq_right higher, ite_eq_left rfl, ite_eq_right higher]
      rw [ite_eq_right higher] at valid
      exact ((maps.ranks.countBefore width (q.second.trans q.fits)).bin (op := .add)
        (ev.bin (op := .sub) first
          (fit.of_le ((Nat.sub_le ..).trans (i.isLt.le.trans s.trim_size_le)))) valid).mono
        (by omega) (by omega)
  have read := locate.readIndexed (base := ix.origin.base) (addr := ix.origin.cell j) rfl
    (Fin.val_lt_of_le _ width)
  rw [show (mem (ix.origin.cell j)).val = (s.origin i).val from maps.origin _ here] at read
  exact read.mono (by omega) (by omega)

theorem address_eval (width : M ≤ 2 ^ w) (maps : ix.Maps keep mem)
    (ok : q.Restricts keep s.mask.get) {i : Fin s.trim.size}
    (ev : Evaluates mem e (s.origin i).val t r) :
    Evaluates mem (q.address ix e) i.val (2 * t + 21) (max r 2 + 1) := by
  have fit := Block.fits_length_of_disjoint width ix.disjoint
  have one := fit.of_le (show 1 ≤ s.size from Nat.zero_lt_of_lt s.root.isLt)
  have mid := q.apart.trans (q.second.trans q.fits)
  have key := ev.readIndexed (base := ix.ranks.base) (addr := ix.ranks.cell (s.origin i))
    rfl (Fin.val_lt_of_le _ width)
  rw [maps.ranks] at key
  have test := (maps.ranks.countBefore width mid).less key
  have back := q.redirect_eq ok i
  let k := count keep ((s.origin i).val + 1)
  have least : k ≤ s.size := count_le ..
  have first := q.first_eval width maps fit
  have both := q.first.trans mid
  have rank : Evaluates mem
      (.select (.less (ix.ranks.countBefore q.mid) (.readIndexed ix.ranks.base e))
        (.bin .add (q.firstCount ix)
          (.bin .sub (.readIndexed ix.ranks.base e) (ix.ranks.countBefore q.aux)))
        (.bin .sub (.readIndexed ix.ranks.base e) (ix.ranks.countBefore q.lo)))
      (if k ≤ count keep q.mid then k - count keep q.lo
        else (count keep q.mid - count keep q.lo) + (k - count keep q.aux))
      (2 + (t + 3) + 1 + 1 + (t + 12))
      (max (max 1 (max r 2 + 1)) (max r 2 + 1)) := by
    have lower := q.second.trans q.fits
    have lhs := maps.ranks.countBefore width both
    have rhs := maps.ranks.countBefore width lower
    apply test.select (t₂ := t + 12) (r₂ := max r 2 + 1)
    by_cases h : k ≤ count keep q.mid
    · rw [ite_eq_right (Nat.not_lt.mpr h), ite_eq_left rfl, ite_eq_left h]
      exact (key.bin (op := .sub) lhs (fit.of_le ((Nat.sub_le ..).trans least))).mono
        (by omega) (by omega)
    · rw [ite_eq_left (Nat.lt_of_not_le h), ite_eq_right (by decide), ite_eq_right h]
      have le := count_mono keep q.apart
      have sum : count keep q.mid - count keep q.lo + (k - count keep q.aux) ≤ s.size :=
        by omega
      exact (first.bin (op := .add)
        (key.bin (op := .sub) rhs (fit.of_le ((Nat.sub_le ..).trans least)))
        (fit.of_le sum)).mono (by omega) (by omega)
  have small := fit.of_le (i.isLt.le.trans s.trim_size_le)
  rw [← back] at small ⊢
  exact (rank.bin (op := .sub) (.literal mem one) small).mono (by omega) (by omega)

theorem root_eval (width : M ≤ 2 ^ w) (maps : ix.Maps keep mem)
    (ok : q.Restricts keep s.mask.get) (ev : Evaluates mem e s.root.val t r) :
    Evaluates mem (q.address ix e) s.trim.root.val (2 * t + 21) (max r 2 + 1) :=
  q.address_eval width maps ok (by rwa [s.origin_root])

end Segment

end Cslib.LambdaCalculus.HindleyMilner
