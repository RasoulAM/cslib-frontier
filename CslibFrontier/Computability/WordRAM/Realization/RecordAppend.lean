/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
public import CslibFrontier.Computability.WordRAM.Realization.RecordOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import Mathlib.Data.List.Flatten

/-!
# Loops that append records

A loop that filters or maps a list of records writes, in step `k`, the records `f k` behind those
already written, and carries their number. `forRangeFoldProg_append` reduces such a loop to one
step.

## Main results

* `Cslib.WordRAM.Realization.forRangeFoldProg_append`: the loop appends `f 0`, …, `f (n - 1)`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-- **Appending in a loop.** The records `rows` are stored at `out`, and the accumulator is their
number. If step `k` writes the records `f k` behind the ones there and adds their number, then the
loop appends `f 0`, …, `f (n - 1)`. A step may use that nothing but the new records has changed. -/
theorem forRangeFoldProg_append {Env : Type} {body : (Env × ℕ) × ℕ → Memory.Prog ℕ}
    {bodySafe : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop} {w c stride out n : ℕ} {env : Env}
    {rows : List (Fin stride → ℕ)} {f : ℕ → List (Fin stride → ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hrows : HoldsRecords stride out rows s.mem)
    (hout : out + stride * (rows ++ (List.range n).flatMap f).length ≤ s.frontier)
    (hstep : ∀ k < n, ∀ t : Memory.State, t.frontier = s.frontier → Memory.WellFormed w t →
      let acc := (rows ++ (List.range k).flatMap f).length
      Memory.Modifies (Set.Ico (out + stride * rows.length)
        (out + stride * (rows ++ (List.range n).flatMap f).length)) s t →
      acc + (f k).length ≤ (rows ++ (List.range n).flatMap f).length →
      bodySafe w ((env, k), acc) t ∧
        Memory.FramedTriple w t (body ((env, k), acc)) c
          (Set.Ico (out + stride * acc) (out + stride * (acc + (f k).length))) fun acc' t' =>
            acc' = acc + (f k).length ∧ t'.frontier = t.frontier ∧
              HoldsRecords stride (out + stride * acc) (f k) t'.mem) :
    let all := rows ++ (List.range n).flatMap f
    forRangeFoldSafe body bodySafe w env n rows.length s ∧
      Memory.FramedTriple w s (forRangeFoldProg body env n rows.length) (c * n)
        (Set.Ico (out + stride * rows.length) (out + stride * all.length)) fun acc t =>
          acc = all.length ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
            HoldsRecords stride out all t.mem := by
  intro all
  refine forRangeFoldProg_framed (fun k acc t =>
      acc = (rows ++ (List.range k).flatMap f).length ∧ t.frontier = s.frontier ∧
        Memory.WellFormed w t ∧ HoldsRecords stride out (rows ++ (List.range k).flatMap f) t.mem)
    ⟨by simp, rfl, hwf, by simpa using hrows⟩ (fun k hk acc t ⟨hacc, hfr, hwt, hh⟩ hmod => ?_)
    fun acc t h _ => h
  subst hacc
  have hnext : rows ++ (List.range (k + 1)).flatMap f =
      (rows ++ (List.range k).flatMap f) ++ f k := by
    simp [List.range_succ]
  have hle : (rows ++ (List.range k).flatMap f).length + (f k).length ≤ all.length := by
    rw [← List.length_append, ← hnext]
    exact (((List.range_sublist.mpr hk).flatMap f).append_left rows).length_le
  obtain ⟨hs, ht⟩ := hstep k hk t hfr hwt hmod hle
  refine ⟨hs, (ht.wellFormed hwt).weaken (Set.Ico_subset_Ico ?_ ?_)
    fun acc' t' ⟨⟨hacc, hfr', hnew⟩, hwt'⟩ hm => ⟨?_, hfr'.trans hfr, hwt', ?_⟩⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simp)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
  · rw [hnext, List.length_append, hacc]
  · rw [hnext, HoldsRecords.append_iff]
    refine ⟨hh.congr fun x _ hx => ?_, hnew⟩
    have := Nat.mul_le_mul_left stride hle
    rw [Nat.mul_add] at this
    dsimp only [all] at this
    exact hm.2 x (by omega) fun h => absurd h.1 (by omega)

end Cslib.WordRAM.Realization
