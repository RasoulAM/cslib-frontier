/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.DyadicTables
public import CslibFrontier.Algorithms.PRAM.Sort.ColeHeads
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Reducing parallel edges in weight order

An array slot is its edge's rank, starting at zero. Give loops the
inactive key zero. Positive keys name unordered pairs, so the first
member of each positive run is the lightest edge between its endpoints.
Every edge of the minimum spanning forest survives the reduction.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open Multigraph

variable {m n : ℕ} {lv rv : Fin m → Fin n} {ends : Fin m → Sym2 (Fin n)}

/-- Canonical unordered pair with an offset for the inactive key. -/
@[expose] def pair (n x y : ℕ) : ℕ :=
  if x = y then 0 else min x y * n + max x y + 1

/-- Key assigned to an edge slot. -/
@[expose] def key (lv rv : Fin m → Fin n) (e : Fin m) : ℕ := pair n (lv e) (rv e)

theorem key_le (lv rv : Fin m → Fin n) (e : Fin m) : key lv rv e ≤ n * n := by
  rw [key, pair]
  split
  · exact Nat.zero_le _
  · exact List.mul_add_lt_sq ((min_le_left ..).trans_lt (lv e).isLt)
      (max_lt (lv e).isLt (rv e).isLt)

private theorem pair_symm (n x y : ℕ) : pair n x y = pair n y x := by
  simp only [pair, eq_comm (a := x) (b := y), min_comm x y, max_comm x y]

private theorem same_of_pair {x y u v : Fin n} (pos : 0 < pair n x y)
    (eq : pair n x y = pair n u v) : s(x, y) = s(u, v) := by
  have eq' : min x.val y.val * n + max x.val y.val = min u.val v.val * n + max u.val v.val := by
    unfold pair at pos eq
    split_ifs at pos eq <;> omega
  obtain ⟨lo, hi⟩ := Nat.mul_add_inj_right (max_lt x.isLt y.isLt) (max_lt u.isLt v.isLt) eq'
  rw [Sym2.eq_iff]
  simp only [Fin.ext_iff]
  omega

variable (edge : ∀ e, ends e = s(lv e, rv e))
include edge

theorem key_pos (e : Fin m) : 0 < key lv rv e ↔ ¬(ends e).IsDiag := by
  rw [edge, Sym2.mk_isDiag_iff, key, pair, Fin.ext_iff]
  split <;> omega

theorem key_eq_of_ends {e f : Fin m} (same : ends e = ends f) : key lv rv e = key lv rv f := by
  rw [edge, edge, Sym2.eq_iff] at same
  unfold key
  rcases same with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h']
  · rw [h, h', pair_symm]

/-- A single stable pass is sufficient to meet the simple graph interface. -/
theorem graph_heads : DyadicTables.Graph ends lv rv (Cole.heads (key lv rv)) m id := by
  refine ⟨edge, Fin.val_injective, fun e _ => e.isLt, ?_, ?_⟩
  · intro e he
    exact (key_pos edge e).1 (Cole.mem_heads.1 he).1
  · intro e he f hf same
    exact Cole.heads_injective _ he hf (key_eq_of_ends edge same)

private theorem forest_subset_heads :
    msf ends (fun j : Fin m => j.val) Finset.univ ⊆ Cole.heads (key lv rv) := by
  intro e he
  have pos : 0 < key lv rv e := (key_pos edge e).2 fun loop =>
    notMem_msf_of_isDiag _ loop he
  by_contra skip
  obtain ⟨j, hj, eq⟩ := Cole.earlier_of_notMem_heads pos skip
  have same : ends j = s(lv e, rv e) := (edge j).trans (same_of_pair pos eq.symm).symm
  exact ((mem_msf_iff _ (edge e)).1 he).2 (Joins.of_mem ⟨Finset.mem_univ j, hj⟩ same)

theorem forest_heads :
    msf ends (fun j : Fin m => j.val) (Cole.heads (key lv rv)) =
      msf ends (fun j : Fin m => j.val) Finset.univ :=
  msf_eq_of_subset _ (forest_subset_heads edge) (Finset.subset_univ _)

theorem joins_heads {x y : Fin n} :
    Joins ends (Cole.heads (key lv rv)) x y ↔ Joins ends (Finset.univ : Finset (Fin m)) x y := by
  have span : IsSpanningForest ends Finset.univ (msf ends (fun j : Fin m => j.val) Finset.univ) :=
    isSpanningForest_msf _ Fin.val_injective
  exact ⟨fun h => h.mono (Finset.subset_univ _), fun h =>
    (h.of_forall span.joins).mono (forest_subset_heads edge)⟩

-- A loop followed by the two orientations of the same edge. Only the earlier copy survives.
example :
    let left : Fin 3 → Fin 2 := fun e => if e = 2 then 1 else 0
    let right : Fin 3 → Fin 2 := fun e => if e = 1 then 1 else 0
    Cole.heads (key left right) = {1} := by
  intro left right
  let k := key left right
  have first : 1 ∈ Cole.heads k := by
    by_contra skip
    obtain ⟨j, hj, same⟩ := Cole.earlier_of_notMem_heads (by decide : 0 < k 1) skip
    exact (show ∀ i < 1, k i ≠ k 1 by decide) j hj same
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨first, fun i hi => ?_⟩
  apply Cole.heads_injective k hi first
  exact (show ∀ j, 0 < k j → k j = k 1 by decide) i (Cole.mem_heads.mp hi).1

end Cslib.PRAM.ComponentLabeling.Ranked
