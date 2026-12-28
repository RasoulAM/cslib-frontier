/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
import CslibFrontier.Algorithms.Lean.Matching.Blossom.Algorithm

/-!
# Maximum-weight matching with optional unmatched vertices

[Edmonds1965], p. 125 (abstract), describes ordinary maximum-weight matching with real edge
weights and no shared endpoints. For integer weights on `Fin n`, readers can compute a solution
with `edmondsMaxWeightMatching` by supplying symmetric pair permissions and weights that are
symmetric on permitted pairs.

This independent reduction uses the library's `edmondsMinPerfectMatchingOn`, from Bolton Bailey's
implementation of Edmonds' weighted blossom algorithm for minimum-weight perfect matching.

Pad the vertex list with one dummy vertex when its length is odd. Give positive permitted
edges their weight as reward and all other pairs zero reward. A common bound minus reward
turns reward maximization into minimum-cost perfect matching. Every pair is available for
completion, including pairs of original vertices. Project the result to its rewarded edges.

## Main definitions

* `edmondsMaxWeightMatching`: compute an ordinary maximum-weight matching.

## Main results

* `edmondsMaxWeightMatching_spec`: the output is a matching of positive-weight permitted
  edges and has maximum total signed weight among all permitted matchings.

## References

* [Edmonds1965], *Maximum Matching and a Polyhedron with 0,1-Vertices*, p. 125 (abstract).
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}
variable {allowed : Fin n → Fin n → Bool} {weight : Fin n → Fin n → ℤ}

private def paddedVertices (n : ℕ) : List (Option (Fin n)) :=
  (List.finRange n).map some ++ if Even n then [] else [none]

private theorem paddedVertices_nodup (n : ℕ) : (paddedVertices n).Nodup := by
  have hmap := (List.nodup_finRange n).map (Option.some_injective _)
  by_cases h : Even n
  · simpa [paddedVertices, h] using hmap
  · simpa [paddedVertices, h, List.nodup_append, List.disjoint_left, List.mem_map] using hmap

private theorem paddedVertices_even (n : ℕ) : Even (paddedVertices n).length := by
  by_cases h : Even n
  · simp [paddedVertices, h]
  · have hn := mt Nat.even_iff.mpr h
    rw [paddedVertices, ite_eq_right h]
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton,
      Nat.even_iff]
    omega

private def reward (allowed : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℤ) :
    Option (Fin n) → Option (Fin n) → ℕ
  | some a, some b => if a ≠ b ∧ allowed a b = true then (weight a b).toNat else 0
  | _, _ => 0

private def rewardBound (allowed : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℤ) :
    ℕ :=
  ((List.finRange n).flatMap fun a =>
    (List.finRange n).map fun b =>
      reward allowed weight (some a) (some b)).max?.getD 0

private theorem reward_le_bound (a b : Option (Fin n)) :
    reward allowed weight a b ≤ rewardBound allowed weight := by
  cases a <;> cases b
  case some.some a b =>
    exact List.le_max?_getD_of_mem (List.mem_flatMap.mpr
      ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩)
  all_goals exact Nat.zero_le _

private def project (allowed : Fin n → Fin n → Bool) (weight : Fin n → Fin n → ℤ) :
    Option (Fin n) × Option (Fin n) → Option (Fin n × Fin n)
  | (some a, some b) =>
    if 0 < reward allowed weight (some a) (some b) then some (a, b) else none
  | _ => none

/-- Compute a maximum-weight matching on `Fin n` with symmetric Boolean pair permissions and
signed weights symmetric on permitted pairs. Vertices may remain unmatched. The output contains only
positive-weight permitted pairs and ignores diagonal entries. -/
def edmondsMaxWeightMatching (allowed : Fin n → Fin n → Bool)
    (weight : Fin n → Fin n → ℤ) : List (Fin n × Fin n) :=
  let W := rewardBound allowed weight
  (edmondsMinPerfectMatchingOn (fun a b => W - reward allowed weight a b)
    (paddedVertices n)).filterMap (project allowed weight)

private theorem project_spec (P : List (Option (Fin n) × Option (Fin n))) :
    ((endpoints (P.filterMap (project allowed weight))).map some).Sublist (endpoints P) ∧
    (∀ e ∈ P.filterMap (project allowed weight),
      allowed e.1 e.2 = true ∧ 0 < weight e.1 e.2) ∧
    ((P.filterMap (project allowed weight)).map fun e => weight e.1 e.2).sum =
      ((P.map fun e => reward allowed weight e.1 e.2).sum : ℤ) := by
  induction P with
  | nil => simp [endpoints]
  | cons e P ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨hsub, hallowed, hsum⟩ := ih
    cases hproj : project allowed weight (a, b) with
    | none =>
      have hz : reward allowed weight a b = 0 := by
        cases a <;> cases b
        case some.some a b =>
          apply Nat.eq_zero_of_not_pos
          intro hpos
          simp [project, hpos] at hproj
        all_goals rfl
      simp only [List.filterMap_cons_none hproj, endpoints, List.map_cons, List.sum_cons,
        hz, zero_add]
      exact ⟨hsub.cons b |>.cons a, hallowed, hsum⟩
    | some e =>
      rw [List.filterMap_cons_some hproj]
      cases a <;> cases b <;> simp only [project, reduceCtorEq] at hproj
      rename_i a b
      split at hproj
      next hpos =>
        cases hproj
        have hab : a ≠ b ∧ allowed a b = true := by
          by_contra h
          simp [reward, h] at hpos
        have hw : 0 < weight a b :=
          Int.pos_iff_toNat_pos.mpr (by simpa only [reward, ite_eq_left hab] using hpos)
        simp only [endpoints, List.map_cons, List.sum_cons, List.forall_mem_cons, Nat.cast_add,
          reward, ite_eq_left hab, Int.toNat_of_nonneg hw.le]
        exact ⟨hsub.cons_cons (some b) |>.cons_cons (some a), ⟨⟨hab.2, hw⟩, hallowed⟩,
          congrArg (weight a b + ·) hsum⟩
      next => contradiction

private theorem exists_perfect_extension (M : List (Fin n × Fin n)) (hM : (endpoints M).Nodup) :
    ∃ tail : List (Option (Fin n) × Option (Fin n)),
      (endpoints (M.map (Prod.map some some) ++ tail)).Perm (paddedVertices n) := by
  let used := (endpoints M).map some
  let rest := (paddedVertices n).diff used
  have hn : used.Nodup := hM.map (Option.some_injective _)
  have hsub : used ⊆ paddedVertices n := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
  have hp : (used ++ rest).Perm (paddedVertices n) :=
    List.subperm_append_diff_self_of_count_le
      (List.subperm_ext_iff.mp (List.subperm_of_subset hn hsub))
  have hr : Even rest.length := by
    have hlen := hp.length_eq
    simp only [List.length_append, used, List.length_map, length_endpoints] at hlen
    have he := Nat.even_iff.mp (paddedVertices_even n)
    apply Nat.even_iff.mpr
    omega
  refine ⟨edmondsMinPerfectMatchingOn (fun _ _ => 0) rest, ?_⟩
  rw [endpoints_append, endpoints_map]
  exact ((endpoints_edmondsMinPerfectMatchingOn_perm hr).append_left used).trans hp

/-- The computed pairs have distinct endpoints and are permitted with positive weight. Their
total signed weight dominates every list of permitted pairs with distinct endpoints. -/
theorem edmondsMaxWeightMatching_spec
    (hallowed : ∀ a b, allowed a b = allowed b a)
    (hweight : ∀ a b, allowed a b = true → weight a b = weight b a) :
    let P := edmondsMaxWeightMatching allowed weight
    (endpoints P).Nodup ∧ (∀ e ∈ P, allowed e.1 e.2 = true ∧ 0 < weight e.1 e.2) ∧
      ∀ M : List (Fin n × Fin n), (endpoints M).Nodup →
        (∀ e ∈ M, allowed e.1 e.2 = true) →
        (M.map fun e => weight e.1 e.2).sum ≤ (P.map fun e => weight e.1 e.2).sum := by
  let r := reward allowed weight
  let W := rewardBound allowed weight
  let cost := fun a b => W - r a b
  let P := edmondsMinPerfectMatchingOn cost (paddedVertices n)
  have hP : (endpoints P).Perm (paddedVertices n) :=
    endpoints_edmondsMinPerfectMatchingOn_perm (paddedVertices_even n)
  obtain ⟨hsub, hperm, hsum⟩ := project_spec (allowed := allowed) (weight := weight) P
  change (endpoints (P.filterMap (project allowed weight))).Nodup ∧ _
  refine ⟨(hP.nodup_iff.mpr (paddedVertices_nodup n) |>.sublist hsub).of_map _,
    hperm, ?_⟩
  intro M hnd hM
  obtain ⟨tail, hfull⟩ := exists_perfect_extension M hnd
  let full := M.map (Prod.map some some) ++ tail
  have hsym : ∀ a b, cost a b = cost b a := by
    rintro (_ | a) (_ | b)
    any_goals rfl
    apply congrArg (W - ·)
    by_cases h : allowed a b = true
    · simp [r, reward, h, ← hallowed a b, ne_comm, hweight a b h]
    · simp [r, reward, h, ← hallowed a b]
  have hmin := sum_edmondsMinPerfectMatchingOn_le hsym hfull
  have htotal (L : List (Option (Fin n) × Option (Fin n))) :
      (L.map fun e => cost e.1 e.2).sum + (L.map fun e => r e.1 e.2).sum =
        L.length * W := by
    rw [← List.sum_map_add,
      List.map_congr_left (fun e _ => Nat.sub_add_cancel (reward_le_bound e.1 e.2))]
    simp only [List.map_const', List.sum_replicate_nat]
  have hlen : full.length = P.length := length_eq_of_endpoints_perm (hfull.trans hP.symm)
  change (P.map fun e => cost e.1 e.2).sum ≤ (full.map fun e => cost e.1 e.2).sum at hmin
  have hfullReward : (full.map fun e => r e.1 e.2).sum ≤ (P.map fun e => r e.1 e.2).sum := by
    have h₁ := htotal full
    rw [hlen] at h₁
    have h₂ := htotal P
    omega
  have hcomp : (M.map fun e => weight e.1 e.2).sum ≤
      ((full.map fun e => r e.1 e.2).sum : ℤ) := by
    dsimp only [full]
    rw [List.map_append, List.sum_append, Nat.cast_add, Nat.cast_list_sum, List.map_map,
      List.map_map]
    refine le_trans (List.sum_le_sum ?_) (le_add_of_nonneg_right (Int.natCast_nonneg _))
    intro e he
    have h : e.1 ≠ e.2 ∧ allowed e.1 e.2 = true :=
      ⟨ne_of_mem_of_nodup_endpoints hnd he, hM e he⟩
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, r, reward, ite_eq_left h] using
      Int.self_le_toNat (weight e.1 e.2)
  exact hsum ▸ hcomp.trans (Int.ofNat_le.mpr hfullReward)

/-! ### Boundary examples -/

private theorem twice_length_le {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup) :
    2 * M.length ≤ n := by
  simpa only [length_endpoints, Fintype.card_fin] using hnd.length_le_card

-- Empty graph.
private example :
    edmondsMaxWeightMatching (n := 0) (fun _ _ => true) (fun _ _ => 1) = [] := by
  have h := twice_length_le (edmondsMaxWeightMatching_spec (n := 0)
    (allowed := fun _ _ => true) (weight := fun _ _ => 1) (by decide) (by decide)).1
  exact List.eq_nil_iff_length_eq_zero.mpr (by omega)

-- Singleton graph with a positive diagonal.
private example :
    edmondsMaxWeightMatching (n := 1) (fun _ _ => true) (fun _ _ => 10) = [] := by
  have h := twice_length_le (edmondsMaxWeightMatching_spec (n := 1)
    (allowed := fun _ _ => true) (weight := fun _ _ => 10) (by decide) (by decide)).1
  exact List.eq_nil_iff_length_eq_zero.mpr (by omega)

-- Zero and negative edges are discarded.
private example :
    edmondsMaxWeightMatching (n := 4) (fun _ _ => true)
      (fun a b => if a.val + b.val = 1 then 0 else -5) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have hspec := edmondsMaxWeightMatching_spec (allowed := fun _ _ => true)
    (weight := fun a b : Fin 4 => if a.val + b.val = 1 then 0 else -5) (by decide) (by decide)
  have h := (hspec.2.1 e he).2
  have hnonpos : ∀ a b : Fin 4, (if a.val + b.val = 1 then (0 : ℤ) else -5) ≤ 0 := by decide
  exact (not_lt_of_ge (hnonpos e.1 e.2)) h

private theorem small_matching_exact (hn : n ≤ 4)
    (hallowed : ∀ a b, allowed a b = allowed b a)
    (hweight : ∀ a b, allowed a b = true → weight a b = weight b a)
    {bound : ℤ} (hb : 0 ≤ bound)
    (hone : ∀ a b, (endpoints [(a, b)]).Nodup → allowed a b = true → weight a b ≤ bound)
    (htwo : ∀ a b c d, (endpoints [(a, b), (c, d)]).Nodup →
      allowed a b = true → allowed c d = true → weight a b + weight c d ≤ bound)
    (M : List (Fin n × Fin n)) (hnd : (endpoints M).Nodup)
    (hM : ∀ e ∈ M, allowed e.1 e.2 = true)
    (hval : (M.map fun e => weight e.1 e.2).sum = bound) :
    ((edmondsMaxWeightMatching allowed weight).map fun e => weight e.1 e.2).sum = bound := by
  obtain ⟨hP, hperm, hmax⟩ := edmondsMaxWeightMatching_spec hallowed hweight
  have hlower := hval ▸ hmax M hnd hM
  suffices hupper : ∀ P : List (Fin n × Fin n), (endpoints P).Nodup →
      (∀ e ∈ P, allowed e.1 e.2 = true) → (P.map fun e => weight e.1 e.2).sum ≤ bound from
    le_antisymm (hupper _ hP fun e he => (hperm e he).1) hlower
  clear hP hperm hmax hlower
  intro P hP hperm
  have hlen := twice_length_le hP
  cases P with
  | nil => exact hb
  | cons e rest =>
    obtain ⟨a, b⟩ := e
    cases rest with
    | nil =>
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
        hone a b hP (hperm _ List.mem_cons_self)
    | cons f rest =>
      obtain ⟨c, d⟩ := f
      cases rest with
      | nil =>
        have hfirst := hperm (a, b) List.mem_cons_self
        have hsecond := hperm (c, d) (List.mem_cons_of_mem _ List.mem_cons_self)
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
          htwo a b c d hP hfirst hsecond
      | cons g rest =>
        simp only [List.length_cons] at hlen
        omega

-- Forbidden filler: vertices 2 and 3 have no permitted incident edges.
private example :
    let allowed : Fin 4 → Fin 4 → Bool := fun a b => decide (a.val + b.val = 1)
    let weight : Fin 4 → Fin 4 → ℤ := fun a b => if a.val + b.val = 1 then 5 else 100 + a.val
    ((edmondsMaxWeightMatching allowed weight).map fun e => weight e.1 e.2).sum = 5 := by
  intro allowed weight
  refine small_matching_exact (allowed := allowed) (weight := weight) (bound := 5)
    ?_ ?_ ?_ ?_ ?_ ?_ [(0, 1)] ?_ ?_ ?_ <;> decide +revert

-- Odd order: one original vertex is left unmatched.
private example :
    let weight : Fin 3 → Fin 3 → ℤ := fun a b => if a.val + b.val = 1 then 7 else -5
    ((edmondsMaxWeightMatching (fun _ _ => true) weight).map fun e => weight e.1 e.2).sum = 7 := by
  intro weight
  refine small_matching_exact (allowed := fun _ _ => true) (weight := weight) (bound := 7)
    ?_ ?_ ?_ ?_ ?_ ?_ [(0, 1)] ?_ ?_ ?_ <;> decide +revert

-- Non-greedy optimum: the middle edge weighs 6, and the two outer edges weigh 4 each.
private example :
    let allowed : Fin 4 → Fin 4 → Bool :=
      fun a b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val)
    let weight : Fin 4 → Fin 4 → ℤ := fun a b => if a.val + b.val = 3 then 6 else 4
    ((edmondsMaxWeightMatching allowed weight).map fun e => weight e.1 e.2).sum = 8 := by
  intro allowed weight
  refine small_matching_exact (allowed := allowed) (weight := weight) (bound := 8)
    ?_ ?_ ?_ ?_ ?_ ?_ [(0, 1), (2, 3)] ?_ ?_ ?_ <;> decide +revert

end Cslib.Algorithms.Lean.Matching
