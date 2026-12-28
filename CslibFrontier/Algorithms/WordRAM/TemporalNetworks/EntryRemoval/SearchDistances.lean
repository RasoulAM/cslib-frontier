/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci.EdgeList
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Values

/-!
# The searches of the entry-removal program

A search on the nonnegative entries of a network finds the distances from one time-point. The
search leaves a time-point only below a bound. With a bound above all finite distances, these are
the values of `ExtendedSTNU.nonnegDist` (`elim_eq_nonnegDist`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra Cslib.DataStructure
variable {n m : ℕ}

/-- The finite entries of a row as arcs. -/
def rowArcs (f : Fin n → WithTop ℤ) : List (Fin n × ℕ) :=
  ((List.finRange n).filter fun j => f j ≠ ⊤).map fun j => (j, (f j).untopD 0 |>.toNat)

/-- The edges of the search: a loop with the bound `B` at each vertex, then the finite entries. -/
def searchEdges (E : Fin n → Fin n → WithTop ℤ) (B : ℕ) : List (Fin n × Fin n × ℕ) :=
  (List.finRange n).map (fun u => (u, u, B)) ++
    (List.finRange n).flatMap fun i => (rowArcs (E i)).map fun a => (i, a)

theorem edgeAdjacency_searchEdges (E : Fin n → Fin n → WithTop ℤ) (B : ℕ) (u : Fin n) :
    edgeAdjacency (searchEdges E B) u = (u, B) :: rowArcs (E u) := by
  have h₁ : ((List.finRange n).map fun u => (u, u, B)).filter (fun e => decide (e.1 = u)) =
      [(u, u, B)] := by
    rw [List.filter_map]
    simp only [Function.comp_def]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange u)]
    rfl
  have h₂ (l : List (Fin n)) (hl : l.Nodup) :
      (l.flatMap fun i => (rowArcs (E i)).map fun a => (i, a)).filter
        (fun e => decide (e.1 = u)) =
          if u ∈ l then (rowArcs (E u)).map fun a => (u, a) else [] := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.filter_append, ih hl.2, List.filter_map]
      by_cases h : i = u
      · subst h; simp [hl.1, Function.comp_def]
      · simp [h, Ne.symm h, Function.comp_def]
  unfold edgeAdjacency searchEdges
  rw [List.filter_append, h₁, h₂ _ (List.nodup_finRange n)]
  simp [Function.comp_def]

theorem mem_rowArcs {f : Fin n → WithTop ℤ} {j : Fin n} (hf : 0 ≤ f j) {c : ℕ} :
    (j, c) ∈ rowArcs f ↔ f j = ((c : ℤ) : WithTop ℤ) := by
  simp only [rowArcs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, hj, rfl, rfl⟩
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hj
    rw [← hz] at hf ⊢
    simp [Int.toNat_of_nonneg (WithTop.coe_nonneg.mp hf)]
  · intro hj
    exact ⟨j, by rw [hj]; exact WithTop.coe_ne_top, rfl, by rw [hj]; exact Int.toNat_natCast c⟩

/-- The search finds the distances along nonnegative entries. The hypotheses on `dist` are what
`edgeListSearchProg_spec` gives. -/
theorem elim_eq_nonnegDist {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {B : ℕ} {x : Fin n}
    {dist : Dictionary.State n}
    (hB : ∀ y (d : ℤ), N.nonnegDist (List.finRange n) x y = d → d < B) (h₀ : dist x = some 0)
    (h₁ : ∀ v d, dist v = some d →
      Passes (edgeAdjacency (searchEdges N.nonnegPart B)) (fun _ => B) [(x, 0)] v d)
    (h₂ : ∀ u v d c, dist u = some d → d < B →
      (v, c) ∈ edgeAdjacency (searchEdges N.nonnegPart B) u → ∃ d' ≤ d + c, dist v = some d')
    (y : Fin n) :
    (dist y).elim ⊤ (fun d => ((d : ℤ) : WithTop ℤ)) = N.nonnegDist (List.finRange n) x y := by
  have hE := ExtendedSTNU.zero_le_nonnegPart (N := N)
  simp only [edgeAdjacency_searchEdges] at h₂
  have hle : N.nonnegDist (List.finRange n) x y ≤
      (dist y).elim ⊤ fun d => ((d : ℤ) : WithTop ℤ) := by
    cases hy : dist y with
    | none => exact le_top
    | some d =>
      have h := h₁ y d hy
      clear hy
      induction h with
      | seed h =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        simp [ExtendedSTNU.nonnegDist]
      | @edge u v d c _ _ hc ih =>
        rw [edgeAdjacency_searchEdges] at hc
        have hc := (mem_rowArcs (hE u _)).mp hc
        refine (nonnegDist_le_add_nonnegPart N x v u).trans ((add_le_add ih hc.le).trans_eq ?_)
        simp
  refine le_antisymm ?_ hle
  cases hy : N.nonnegDist (List.finRange n) x y with
  | top => exact le_top
  | coe w =>
    obtain ⟨b, hb, hw⟩ := ExtendedSTNU.exists_walk_of_nonnegDist hy.le
    have hbB : b < B := hb.trans_lt (hB y w hy)
    suffices h : ∃ d : ℕ, dist y = some d ∧ (d : ℤ) ≤ b by
      obtain ⟨d, hd, hle⟩ := h
      rw [hd]; exact WithTop.coe_le_coe.mpr (hle.trans hb)
    clear hy hle hb
    induction hw with
    | nil => exact ⟨0, h₀, le_rfl⟩
    | @cons _ z _ c b hc h0 _ ih =>
      obtain ⟨d, hd, hle⟩ := ih hB h₀ h₁ (by omega)
      obtain ⟨d', hd', h⟩ := h₂ z _ d c.toNat hd (by omega) (List.mem_cons_of_mem _
        ((mem_rowArcs (hE z _)).mpr (by rw [Int.toNat_of_nonneg h0]; exact hc)))
      exact ⟨d', h, by omega⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
