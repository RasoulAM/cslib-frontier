/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.BlockWrite
public import Mathlib.Data.Nat.Log

/-!
# Work-efficient prefix sums on shared words

Form the sums of consecutive pairs in the first half of the scratch block.
A recursive inclusive scan of those sums gives all odd-indexed prefixes.
Even-indexed prefixes need one more addition. The two stages at each level
have disjoint destinations within each stage. The same program therefore
works under either write rule, including for odd lengths and unpadded arrays.

## Main results

* `Block.prefixSum_spec` charges at most `16 * clog₂ n` steps, `24 * n` work
  and `M + 3 * n` live words with `n` processors. The caller supplies `n`
  scratch words and an upper bound on every prefix. The input block is
  overwritten with the inclusive sums.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits)

namespace Block

variable {n M P w : ℕ}

/-- The first half of the scratch array holds the contracted input. -/
private def pairs (work : Block n M) : Block (n / 2) M :=
  ⟨work.base, (Nat.add_le_add_left (Nat.div_le_self _ _) _).trans work.bounds⟩

/-- Next level's scratch, placed just after the totals of pairs. -/
private def rest (work : Block n M) : Block (n / 2) M :=
  ⟨work.base + n / 2, by have := work.bounds; omega⟩

private def pair (b : Block n M) (i : Fin (n / 2)) : Expr :=
  .bin .add (.readAt (b.cell ⟨2 * i.val, by omega⟩))
    (.readAt (b.cell ⟨2 * i.val + 1, by omega⟩))

private def spread (b work : Block n M) (i : Fin n) : Expr :=
  if odd : i.val % 2 = 1 then .readAt (work.pairs.cell ⟨i.val / 2, by omega⟩)
  else if first : i.val = 0 then .readAt (b.cell i)
  else .bin .add (.readAt (work.pairs.cell ⟨i.val / 2 - 1, by omega⟩)) (.readAt (b.cell i))

private def scan : (e : ℕ) → {n : ℕ} → Block n M → Block n M → Program P
  | 0, _, _, _ => .skip
  | e + 1, n, b, work =>
    if n ≤ 1 then .skip else
      (Program.stage (work.pairs.write b.pair)).seq
        ((scan e work.pairs work.rest).seq (.stage (b.write (b.spread work))))

/-- Inclusive prefix sums using one scratch cell per input word. -/
def prefixSum (b work : Block n M) : Program P :=
  scan (Nat.clog 2 n) b work

/-- An abstract prefix function before scanning. The first `n+1` values
matter. Fitting prefix totals imply that every intermediate sum fits too. -/
@[expose] def HasSums (b : Block n M) (memory : Memory M w) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ ∀ i : Fin n, f (i.val + 1) = f i.val + (memory (b.cell i)).val ∧
    Fits w (f (i.val + 1))

variable {mem mid : Memory M w} {b work : Block n M} {f : ℕ → ℕ}

private theorem pair_eq (h : b.HasSums mem f) (i : Fin (n / 2)) :
    f (2 * (i.val + 1)) = f (2 * i.val) +
      ((mem (b.cell ⟨2 * i.val, by omega⟩)).val +
        (mem (b.cell ⟨2 * i.val + 1, by omega⟩)).val) ∧ Fits w (f (2 * (i.val + 1))) := by
  have lo := h.2 ⟨2 * i.val, by omega⟩
  have hi := h.2 ⟨2 * i.val + 1, by omega⟩
  rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega]
  exact ⟨hi.1.trans (by rw [lo.1, Nat.add_assoc]), hi.2⟩

private theorem pair_eval (width : M ≤ 2 ^ w) (h : b.HasSums mem f) (i : Fin (n / 2)) :
    Evaluates mem (b.pair i) ((mem (b.cell ⟨2 * i.val, by omega⟩)).val +
      (mem (b.cell ⟨2 * i.val + 1, by omega⟩)).val) 5 2 := by
  obtain ⟨eq, fit⟩ := pair_eq h i
  rw [eq] at fit
  exact Evaluates.bin (op := .add)
    (Evaluates.readAt mem _ (Fin.val_lt_of_le _ width))
    (Evaluates.readAt mem _ (Fin.val_lt_of_le _ width)) (fit.of_le (Nat.le_add_left _ _))

private theorem spread_eval (width : M ≤ 2 ^ w) (h : b.HasSums mem f)
    (same : ∀ i, mid (b.cell i) = mem (b.cell i))
    (scanned : ∀ j, (mid (work.pairs.cell j)).val = f (2 * (j.val + 1))) (i : Fin n) :
    Evaluates mid (b.spread work i) (f (i.val + 1)) 5 2 := by
  have atCell (a : Fin M) := Evaluates.readAt mid a (a.isLt.trans_le width)
  rw [spread]
  split
  · rename_i odd
    let j : Fin (n / 2) := ⟨i.val / 2, by omega⟩
    rw [show i.val + 1 = 2 * (j.val + 1) by dsimp [j]; omega, ← scanned]
    exact (atCell _).mono (by decide) (by decide)
  · split
    · rename_i zero
      rw [(h.2 i).1, ← same, zero, h.1, Nat.zero_add]
      exact (atCell _).mono (by decide) (by decide)
    · let j : Fin (n / 2) := ⟨i.val / 2 - 1, by omega⟩
      have eq : f (i.val + 1) = (mid (work.pairs.cell j)).val + (mid (b.cell i)).val := by
        rw [scanned, same, (h.2 i).1, show 2 * (j.val + 1) = i.val by dsimp [j]; omega]
      have fit := (h.2 i).2
      rw [eq] at fit ⊢
      exact Evaluates.bin (op := .add) (atCell _) (atCell _) fit

private theorem work_sub (work : Block n M) :
    Set.range work.pairs.cell ⊆ Set.range work.cell ∧
    Set.range work.rest.cell ⊆ Set.range work.cell := by
  constructor <;> apply cells_subset_of_bounds <;> simp only [pairs, rest] <;> omega

private theorem scan_short {e : ℕ} {rule : WriteRule} (h : b.HasSums mem f) (small : n ≤ 1)
    (eq : (scan e b work : Program P) = .skip) :
    (scan e b work : Program P).FramedSpec rule mem (Set.range b.cell ∪ Set.range work.cell)
      ⟨16 * e, 24 * n, M + 3 * n⟩
      (fun m => ∀ i, (m (b.cell i)).val = f (i.val + 1)) := by
  rw [eq]
  refine ⟨_, Program.run_skip .., Modifies.refl _ _, ⟨Nat.zero_le _, Nat.zero_le _,
    Nat.le_add_right _ _⟩, fun i => ?_⟩
  rw [(h.2 i).1, show i.val = 0 by omega, h.1, Nat.zero_add]

private theorem scan_spec (e : ℕ) (size : n ≤ 2 ^ e) (lanes : n ≤ P) (width : M ≤ 2 ^ w)
    (apart : Disjoint (Set.range b.cell) (Set.range work.cell)) (h : b.HasSums mem f)
    (rule : WriteRule) :
    (scan e b work : Program P).FramedSpec rule mem (Set.range b.cell ∪ Set.range work.cell)
      ⟨16 * e, 24 * n, M + 3 * n⟩ (fun m => ∀ i, (m (b.cell i)).val = f (i.val + 1)) := by
  induction e generalizing n b work mem f with
  | zero => exact scan_short h (by simpa using size) rfl
  | succ e ih =>
    by_cases small : n ≤ 1
    · exact scan_short h small (by simp [scan, small])
    rw [scan, ite_eq_right small]
    have half : n / 2 ≤ P := by omega
    have sub := work.work_sub
    have sep : Disjoint (Set.range work.pairs.cell) (Set.range work.rest.cell) :=
      cells_disjoint_of_before le_rfl
    have up := work.pairs.write_spec half (fun _ => Fin.val_lt_of_le _ width)
      (pair_eval width h) rule
    obtain ⟨top, computed, frame, upCost, totals⟩ := up
    have pairsOK : work.pairs.HasSums top.memory (fun j => f (2 * j)) := by
      refine ⟨by simpa using h.1, fun j => ?_⟩
      rw [totals]
      exact pair_eq h j
    rw [pow_succ] at size
    obtain ⟨middle, recur, keep, midCost, result⟩ := ih (by omega) half sep pairsOK
    have kept := (frame.mono sub.1).trans (keep.mono (Set.union_subset sub.1 sub.2))
    have read (i) := kept.eqOn apart.symm (Set.mem_range_self i (f := b.cell))
    obtain ⟨out, run, change, downCost, done⟩ := b.write_spec lanes
      (fun _ => Fin.val_lt_of_le _ width) (spread_eval width h read result) rule
    exact ⟨_, Program.run_seq computed (Program.run_seq recur run),
      (kept.union change).mono (Set.union_comm ..).subset,
      (Usage.thenDo_mono upCost (Usage.thenDo_mono midCost downCost)).trans
        (by simp only [Usage.le_iff, Usage.thenDo]; omega), done⟩

/-- The same run works with either write rule. A singleton or empty array
uses no instructions, and no cell outside the two blocks can change. -/
theorem prefixSum_spec (b work : Block n M) (lanes : n ≤ P) (width : M ≤ 2 ^ w)
    (apart : Disjoint (Set.range b.cell) (Set.range work.cell)) (h : b.HasSums mem f)
    (rule : WriteRule) :
    (b.prefixSum work : Program P).FramedSpec rule mem (Set.range b.cell ∪ Set.range work.cell)
      ⟨16 * Nat.clog 2 n, 24 * n, M + 3 * n⟩
      (fun m => ∀ i, (m (b.cell i)).val = f (i.val + 1)) :=
  scan_spec _ (Nat.le_pow_clog Nat.one_lt_two n) lanes width apart h rule

end Block

end Cslib.PRAM
