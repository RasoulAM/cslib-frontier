/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.Transfers
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.Digits

/-!
# One weighted CREW computation

Both digit sorts, the endpoint transfers, reduction of parallel edges,
component and forest computation, and the two output writes are in the
same machine run. No information about the permutation occurs in the code.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Weighted

open Ranked (bits workers radix logSize)

variable {n m M P w : ℕ} {memory : Memory M w} {T : Layout n m M}
  {lv rv : Fin m → Fin n} {wt : Fin m → ℕ} {ends : Fin m → Sym2 (Fin n)}

/-- The program up to the final transfer from rank order. -/
private def solve (T : Layout n m M) (w : ℕ) : Program P :=
  (digits T w).seq ((arrange T).seq (Ranked.allEdges (core T)))

/-- A complete program determined by the layout and word width. -/
def program (T : Layout n m M) (w : ℕ) : Program P := (solve T w).seq (deliver T)

/-- Combined cost up to the output transfer. -/
private def solveLimit (n m M : ℕ) : Usage :=
  (digitLimit m M).thenDo ((arrangeLimit m M).thenDo (Ranked.allLimit n m M))

/-- Combined cost, including the output transfer. -/
def limit (n m M : ℕ) : Usage := (solveLimit n m M).thenDo (deliverLimit n m M)

variable (hw : bits n m ≤ w) (hp : workers n m ≤ P) (addr : M ≤ 2 ^ w)
  (edge : ∀ e, ends e = s(lv e, rv e)) (data : Input T memory lv rv wt)

include hw hp addr edge data in
private theorem solve_spec :
    let p := order (radix n m) wt
    (solve T w : Program P).FramedSpec .crew memory (temporary T) (solveLimit n m M)
      (fun out => IDs T out p ∧ Ranked.Output (core T) (ends ∘ p) Finset.univ out) := by
  intro p
  have digits := digits_spec hw (Ranked.edge_workers hp) addr data.weight
  refine digits.withFrame.seqWithin subset_rfl ?_
  rintro mem ⟨frame, ids⟩
  have left := data.left.keep frame (untouched T (by decide) (by decide))
  have right := data.right.keep frame (untouched T (by decide) (by decide))
  have ranked := (arrange_spec (Ranked.enough hp).2.2 addr ids left right).seqWithin
    (Set.Subset.refl _) fun _ input =>
      Ranked.allEdges_spec hw hp addr (core_subset T) (ends := ends ∘ p)
        (fun i => edge (p i)) input
  exact ranked.withFrame.mono Set.subset_union_left le_rfl fun _ done =>
    ⟨Block.Has.keep ids done.1 (T.disjoint (by decide)), done.2⟩

include hw hp addr edge data in
/-- All three input blocks are preserved. The mark and label blocks in
the same final memory describe the input graph with its original weights. -/
theorem program_spec :
    (program T w : Program P).FramedSpec .crew memory (written T) (limit n m M)
      (Output T ends wt) := by
  refine (solve_spec hw hp addr edge data).seq ?_
  rintro mem ⟨ids, result⟩
  obtain ⟨_, hn, hm⟩ := Ranked.enough hp
  exact deliver_spec hm addr ids hn (strict_order data.distinct) result

theorem limit_time (n m M : ℕ) : (limit n m M).time ≤ 656000 * logSize n m := by
  have edge : Nat.clog 2 m ≤ logSize n m := Nat.clog_mono_right _ (by omega)
  have := Ranked.log_pos n m
  have := Ranked.allLimit_time n m M
  simp only [limit, solveLimit, digitLimit, lowLimit, arrangeLimit,
    deliverLimit, Usage.thenDo, Cole.permutationLimit_time, Cole.recordLimit_time]
  omega

theorem limit_space (n m M : ℕ) : (limit n m M).liveWords ≤ M + Ranked.registers n m := by
  have := Ranked.allLimit_space n m M
  have := Ranked.permutation_space n m M 4
  have := Ranked.permutation_space n m M 7
  have := Ranked.linear_le n m
  simp only [limit, solveLimit, digitLimit, lowLimit, arrangeLimit,
    deliverLimit, Cole.recordLimit, one_mul, Usage.thenDo, max_le_iff]
  omega

end Cslib.PRAM.ComponentLabeling.Weighted
