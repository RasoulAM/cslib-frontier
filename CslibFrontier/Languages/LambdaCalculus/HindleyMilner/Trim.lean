/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Signature
import CslibFrontier.Algorithms.Reachability.WorklistBFS

/-!
# Retaining only the reachable part of a signature

Follow ordered arrow descriptors with the worklist search, starting at the
root. Retain the marked entries in their original order and redirect both
child indices. The characterization of instances uses only local equations.

## Main results

* `visible_iff` identifies precisely the addresses retained.
* `trim_admits_iff` preserves the root instances of any signature.
* `origin_edges` and `reachable_iff` identify the compact rows and their edges.
* `trim_size_le` bounds the compact table by the size of the original.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Signature

universe u v

variable (s : Signature)

private def children (i : Fin s.size) : List (Fin s.size) :=
  match s.edges i with
  | none => []
  | some (j, k) => [j, k]

/-- One bit per descriptor. A worklist follows each reachable arrow once,
including in graphs with cycles or shared children. -/
def mask : Vector Bool s.size :=
  let seen := Reachability.worklistBFS s.children s.size [s.root] [s.root]
  Vector.ofFn fun i => seen.contains i

theorem mask_iff (i : Fin s.size) : s.mask.get i ↔ s.Reachable i := by
  change s.mask[i.val] = true ↔ _
  rw [mask, Vector.getElem_ofFn, List.contains_iff_mem]
  refine Iff.trans (b := Relation.ReflTransGen (fun x y => y ∈ s.children x) s.root i) ?_ ?_
  · simpa using Reachability.mem_worklistBFS_iff s.children [s.root]
      (fuel := s.size) (by simp) i
  constructor
  · intro h
    induction h with
    | refl => exact .root
    | tail _ edge ih =>
      simp only [children] at edge
      split at edge
      · contradiction
      · exact .child ih (by assumption) (by simpa using edge)
  · intro h
    induction h with
    | root => exact .refl
    | child _ eq member ih => exact ih.tail (by simpa [children, eq] using member)

/-- Preserve original order. The compact address is the number of earlier marks. -/
@[expose] def visible := (List.finRange s.size).filter s.mask.get

theorem visible_iff (i : Fin s.size) : i ∈ s.visible ↔ s.Reachable i := by
  simp [visible, mask_iff]

theorem visible_nodup : s.visible.Nodup :=
  (List.nodup_finRange _).filter _

private theorem kept : s.root ∈ s.visible := (s.visible_iff _).mpr .root

private def index (xs : List (Fin s.size)) (root : s.root ∈ xs)
    (i : Fin s.size) : Fin xs.length :=
  if h : i ∈ xs then ⟨xs.idxOf i, List.idxOf_lt_length_iff.mpr h⟩
  else ⟨xs.idxOf s.root, List.idxOf_lt_length_iff.mpr root⟩

private abbrev renumber := s.index s.visible s.kept

private theorem back (i : Fin s.size) (hi : s.Reachable i) :
    s.visible.get (s.renumber i) = i := by
  rw [renumber, index, dite_eq_left ((s.visible_iff _).mpr hi)]
  exact List.idxOf_get _

/-- Store just the reachable descriptors, with both children reindexed. -/
def trim : Signature :=
  let xs := s.visible
  let addr := s.index xs s.kept
  let data := Array.ofFn fun i => (s.edges (xs.get i)).map (Prod.map addr addr)
  ⟨xs.length, addr s.root, fun i => data[i.val]'(by simp [data])⟩

theorem trim_size_eq : s.trim.size = s.visible.length := by unfold trim; rfl

/-- The embedding of the compact table into its original descriptors. -/
def origin : Fin s.trim.size ↪ Fin s.size :=
  ⟨s.visible.get, fun _ _ => s.visible_nodup.get_inj_iff.mp⟩

theorem origin_get (j : Fin s.trim.size) : s.origin j =
    s.visible.get (j.cast s.trim_size_eq) := by rfl

theorem origin_root : s.origin s.trim.root = s.root := s.back _ .root

theorem origin_edges (i : Fin s.trim.size) :
    (s.trim.edges i).map (Prod.map s.origin s.origin) = s.edges (s.origin i) := by
  change (s.trim.edges i).map (Prod.map s.visible.get s.visible.get) = s.edges (s.visible.get i)
  obtain ⟨i, hi⟩ := i
  simp only [trim, Array.getElem_ofFn]
  have live := (s.visible_iff _).mp (List.get_mem _ ⟨i, hi⟩)
  cases eq : s.edges (s.visible.get ⟨i, hi⟩) with
  | none => rfl
  | some pair =>
    obtain ⟨a, b⟩ := pair
    exact congrArg some (Prod.ext (s.back a (.child live eq (.inl rfl)))
      (s.back b (.child live eq (.inr rfl))))

theorem reachable_iff (i : Fin s.size) : s.Reachable i ↔ ∃ j, s.origin j = i := by
  refine ⟨fun h => ⟨s.renumber i, s.back i h⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact (s.visible_iff _).mp (List.get_mem _ j)

theorem trim_size_le : s.trim.size ≤ s.size := by
  simpa only [List.length_finRange] using! s.visible_nodup.length_le_of_subset
    (l₂ := List.finRange s.size) (fun _ _ => List.mem_finRange _)

/-- Every descriptor in the trimmed signature is reachable from its root. -/
theorem trim_reachable (i : Fin s.trim.size) : s.trim.Reachable i := by
  have reachable := (s.reachable_iff _).mpr ⟨i, rfl⟩
  generalize eq : s.origin i = v at reachable
  induction reachable generalizing i with
  | root =>
    rw [s.origin.injective (eq.trans s.origin_root.symm)]
    exact .root
  | @child j _ _ _ hj edge choice ih =>
    obtain ⟨k, rfl⟩ := (s.reachable_iff _).mp hj
    rw [← s.origin_edges] at edge
    obtain ⟨⟨x, y⟩, e, pair⟩ := Option.map_eq_some_iff.mp edge
    cases pair
    rw [← eq] at choice
    exact .child (ih k rfl) e (choice.imp (fun h => s.origin.injective h)
      (fun h => s.origin.injective h))

/-- The trimmed signature has no unreachable arrow descriptors. -/
theorem trim_live : s.trim.Live :=
  fun i _ => s.trim_reachable i

variable {s} {Base : Type u} {X : Type v}

/-- Trimming discards only unreachable descriptors and therefore preserves
the exact root instances of every signature, without requiring a global
generic valuation or acyclicity of unreachable rows. -/
theorem trim_admits_iff {a : Mono Base X} : s.trim.Admits a ↔ s.Admits a := by
  constructor
  · rintro ⟨σ, valid, eq⟩
    refine ⟨fun i => σ (s.renumber i), ?_, ?_⟩
    · intro i hi j k edge
      have backI := s.back i hi
      have backJ := s.back j (.child hi edge (.inl rfl))
      have backK := s.back k (.child hi edge (.inr rfl))
      have mapped := s.origin_edges (s.renumber i)
      rw [show s.origin (s.renumber i) = i from backI, edge] at mapped
      obtain ⟨⟨a', c'⟩, htrim, hmap⟩ := Option.map_eq_some_iff.mp mapped
      obtain ⟨ha, hc⟩ := Prod.mk.inj hmap
      have hj : a' = s.renumber j := s.origin.injective (ha.trans backJ.symm)
      have hk : c' = s.renumber k := s.origin.injective (hc.trans backK.symm)
      subst hj hk
      exact valid _ (s.trim_reachable _) _ _ htrim
    · have hroot : s.renumber s.root = s.trim.root :=
        s.origin.injective ((s.back _ .root).trans s.origin_root.symm)
      exact (congrArg σ hroot).trans eq
  · rintro ⟨σ, valid, rfl⟩
    refine ⟨σ ∘ s.origin, ?_, congrArg σ s.origin_root⟩
    intro i _ j k eq
    exact valid _ ((s.reachable_iff _).mpr ⟨i, rfl⟩) _ _ (by rw [← s.origin_edges, eq]; rfl)

end Signature

end Cslib.LambdaCalculus.HindleyMilner
