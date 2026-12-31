/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.Transfers
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.WeightedProgram
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.SortSpace

/-!
# Minimum spanning forests and component labels in logarithmic CREW time

One bounded-word program per pair of dimensions takes arbitrary undirected
edge records with distinct unsigned weights. It accepts loops, parallel
edges and isolated vertices. In the same execution it marks the input
records of the minimum spanning forest and returns a flat component map.

For `S = n + m + 2` and `L = ⌈log₂ S⌉`, the time and word width are
`O(L)`, while processors and live words are `O(S L)`. The time includes
sorting full words, reducing the multigraph, building lists, a dyadic
variant of the overlapping stages in [ChongHanLam2001], §§3–5, and both
output transfers. The live bound includes shared memory and the maximum
simultaneous register use.

For simple graphs the time and processor orders match Corollary 6.1
(p. 318). This implementation uses bounded words and its own schedule.
The linear-processor EREW result of Theorem 6.1 (p. 320) is separate.

* `encode_input` allows every unsigned word as a weight, including the maximum.
* `program_spec` applies to every memory containing the records. It charges
  work against the actual time of the same run.
-/

public section

namespace Cslib.PRAM.MinimumSpanningForest

open ComponentLabeling Multigraph
open ComponentLabeling.Ranked (logSize bits workers)
open ComponentLabeling.Weighted (Column lengths)

variable {n m : ℕ}

/-- Inputs, outputs, and scratch in physical order. -/
@[expose] def columns : List Column := [.left, .right, .weight, .mark, .label, .perm, .work]

/-- Exact shared allocation. -/
@[expose] def words (n m : ℕ) := (columns.map (lengths n m)).sum

/-- The endpoint columns begin at 0 and `m`, the weights at `2m`, the
binary edge marks at `3m` and the representatives at `4m`. -/
@[expose] def layout (n m : ℕ) : Weighted.Layout n m (words n m) :=
  Tables.packed (names := columns) _ (fun c => by cases c <;> decide) ⟨0, (Nat.zero_add _).le⟩

/-- One program for all inputs of the same dimensions. -/
def program (n m : ℕ) : Program (workers n m) :=
  Weighted.program (layout n m) (bits n m)

/-- Memory for this program. -/
abbrev Store (n m : ℕ) := Memory (words n m) (bits n m)

theorem words_le (n m : ℕ) : words n m ≤ 186 * (n + m + 2) * logSize n m := by
  have h := Ranked.words_le n m
  have low := Nat.le_mul_of_pos_right (5 * (n + m + 2)) (Ranked.log_pos n m)
  simp only [Nat.mul_assoc] at h low
  rw [Nat.mul_assoc]
  simp only [words, columns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lengths]
  omega

theorem fits (n m : ℕ) : words n m ≤ 2 ^ bits n m :=
  Ranked.address_le le_rfl ((words_le n m).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

private theorem vertex_fits (m : ℕ) (v : Fin n) : WordRAM.Fits (bits n m) v.val :=
  (Ranked.radix_fit (n := n) (m := m) le_rfl).of_le
    ((show v.val ≤ n + m + 2 by omega).trans (Ranked.size_le n m))

/-- Write the three input columns, leaving all other words arbitrary. -/
def encode (lv rv : Fin m → Fin n) (wt : Fin m → Word (bits n m)) (other : Store n m) :
    Store n m := fun a =>
  if l : a.val < m then ⟨lv ⟨a.val, l⟩, vertex_fits m _⟩
  else if r : a.val - m < m then ⟨rv ⟨a.val - m, r⟩, vertex_fits m _⟩
  else if e : a.val - 2 * m < m then wt ⟨a.val - 2 * m, e⟩ else other a

theorem encode_input (lv rv : Fin m → Fin n) (wt : Fin m → Word (bits n m))
    (distinct : Function.Injective wt) (other : Store n m) :
    Weighted.Input (layout n m) (encode lv rv wt other) lv rv (fun e => (wt e).val) := by
  have left (i : Fin m) : ((layout n m).block .left).base + i.val = i.val := by
    change 0 + i.val = _
    omega
  have right (i : Fin m) : ((layout n m).block .right).base + i.val = m + i.val := by
    change 0 + (m + 0) + i.val = _
    omega
  have weight (i : Fin m) : ((layout n m).block .weight).base + i.val = 2 * m + i.val := by
    change 0 + (m + (m + 0)) + i.val = _
    omega
  constructor
  · intro (i : Fin m)
    simp only [encode, Block.cell, left i, dite_eq_left i.isLt]
  · intro (i : Fin m)
    simp only [encode, Block.cell, right i, dite_eq_right (show ¬m + i.val < m by omega),
      Nat.add_sub_cancel_left, dite_eq_left i.isLt]
  · intro (i : Fin m)
    simp only [encode, Block.cell, weight i, dite_eq_right (show ¬2 * m + i.val < m by omega),
      dite_eq_right (show ¬2 * m + i.val - m < m by omega), Nat.add_sub_cancel_left,
      dite_eq_left i.isLt]
  · exact fun _ _ eq => distinct (Subtype.ext eq)

/-- Joint bounds for one execution. The live count includes both the
entire shared allocation and local registers. -/
structure Costs (n m : ℕ) (cost : Usage) : Prop where
  /-- Bits of every word, including input weights. -/
  width : bits n m ≤ 9 * logSize n m
  /-- Processor capacity fixed before the input is known. -/
  processors : workers n m ≤ 30 * (n + m + 2) * logSize n m
  /-- Total synchronous steps. -/
  time : cost.time ≤ 656000 * logSize n m
  /-- Work is charged against the elapsed time of this execution. -/
  work : cost.work ≤ workers n m * cost.time
  /-- Peak shared and local storage. -/
  live : cost.liveWords ≤ 306 * (n + m + 2) * logSize n m

private theorem keep_input {memory after : Store n m} {lv rv : Fin m → Fin n}
    {wt : Fin m → ℕ} (data : Weighted.Input (layout n m) memory lv rv wt)
    (frame : Modifies (Weighted.written (layout n m)) memory after) :
    Weighted.Input (layout n m) after lv rv wt := by
  refine ⟨data.left.keep frame ?_, data.right.keep frame ?_, data.weight.keep frame ?_,
    data.distinct⟩
  all_goals
    rw [Weighted.written, Weighted.temporary]
    repeat' first | apply Disjoint.union_left | exact (layout n m).disjoint (by decide)

/-- **Logarithmic CREW forest and labels.** Original record flags, flat
labels, weight optimality, input preservation and all costs hold together.
No simplicity or connectedness assumption is needed. -/
theorem program_spec {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
    {wt : Fin m → ℕ} {memory : Store n m} (edge : ∀ e, ends e = s(lv e, rv e))
    (data : Weighted.Input (layout n m) memory lv rv wt) :
    ∃ out, (program n m).run .crew memory = some out ∧ Costs n m out.usage ∧
      Weighted.Input (layout n m) out.memory lv rv wt ∧
      Weighted.Output (layout n m) ends wt out.memory ∧
      IsSpanningForest ends Finset.univ (msf ends wt Finset.univ) ∧
      ∀ F, IsSpanningForest ends Finset.univ F →
        ∑ e ∈ msf ends wt Finset.univ, wt e ≤ ∑ e ∈ F, wt e := by
  have hp := le_refl (workers n m)
  obtain ⟨out, run, frame, cost, done⟩ :=
    Weighted.program_spec le_rfl hp (fits n m) edge data
  refine ⟨out, run, ?_, keep_input data frame, done, isSpanningForest_msf wt data.distinct,
    fun _ h => sum_msf_le wt data.distinct h⟩
  have work := (Program.work_bounds run).2
  rw [max_eq_right (Ranked.enough hp).1] at work
  refine ⟨Ranked.bits_le n m, Ranked.workers_le n m, cost.1.trans (Weighted.limit_time ..),
    work, ?_⟩
  have live := cost.2.2.trans (Weighted.limit_space n m _)
  have pool := Ranked.registers_le n m
  have mem := words_le n m
  simp only [Nat.mul_assoc] at pool mem ⊢
  omega

end Cslib.PRAM.MinimumSpanningForest
