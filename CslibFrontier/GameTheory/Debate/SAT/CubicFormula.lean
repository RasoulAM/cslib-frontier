/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.CubicBipartite
public import CslibFrontier.GameTheory.Debate.SAT.Swap
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
import CslibFrontier.Logics.Propositional.CNF.XorCNF

/-!
# The formula of a cubic graph

A constraint on three variables gives four clauses, each with those three variables
[HeckettCostaWaldchen2026, Section 3.1]. Counting the other variables over the three
constraints at a vertex bounds the number of different variables sharing a clause with it.

Only the occurrence and neighbor bounds need the column degrees.

## Main results

* `length_parityCNF_of_three`
* `CubicBipartite.count_vars`
* `CubicBipartite.card_neighbors_parityCNF_le`

## References

* [HeckettCostaWaldchen2026, Section 3, p. 7, and Sections 3.1 and 3.2, p. 8]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.Logic.PL
noncomputable section

variable {N : ℕ}

private theorem four_clauses (B : Finset (Fin N)) (hB : #B = 3) :
    (CNF.parityOnEq B true).length = 4 := by
  rw [CNF.length_parityOnEq (card_pos.mp (by omega)), hB]
  decide

variable {G : Fin N → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- Four clauses per constraint in the odd parity formula, counting list entries. -/
theorem length_parityCNF_of_three (hr : ∀ c, #{v | G c v} = 3) :
    (parityCNF G true).length = 4 * N := by
  rw [parityCNF, List.length_flatMap]
  simp only [four_clauses _ (hr _)]
  simp [List.map_const', mul_comm]

private theorem support {d : Clause (Fin N)} (hm : d ∈ parityCNF G true) :
    ∃ c, d.map Prod.fst = ({v | G c v} : Finset (Fin N)).toList := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hm
  obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hc
  exact ⟨c, by simp [Clause.exclude, Function.comp_def]⟩

/-- Clause length depends only on the degree of its row. -/
theorem length_clause_of_mem_parityCNF (hr : ∀ c, #{v | G c v} = 3) {d : Clause (Fin N)}
    (hm : d ∈ parityCNF G true) : d.length = 3 := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hm
  rw [CNF.length_of_mem_parityOnEq hc, hr]

/-- No variable occurs twice in a parity clause, regardless of the degrees. -/
theorem nodup_of_mem_parityCNF {d : Clause (Fin N)} (hm : d ∈ parityCNF G true) :
    (d.map Prod.fst).Nodup := by
  obtain ⟨c, hc⟩ := support hm
  rw [hc]
  exact nodup_toList _

/-- Each of the three incident constraints gives at most two other variables.
Repeated neighbors are counted only once. -/
theorem CubicBipartite.card_neighbors_parityCNF_le (hd : CubicBipartite G) (i : Fin N) :
    #((parityCNF G true).toClauseSet.neighbors i) ≤ 6 := by
  rw [cubicBipartite_iff_card_filter] at hd
  let rows : Finset (Fin N) := {c | G c i}
  let others (c : Fin N) := ({j | G c j} : Finset (Fin N)).erase i
  have hs : (parityCNF G true).toClauseSet.neighbors i ⊆ rows.biUnion others := by
    intro j hj
    simp only [ClauseSet.neighbors, mem_filter, mem_univ, true_and, CNF.toClauseSet,
      List.mem_toFinset, List.mem_map, exists_exists_and_eq_and] at hj
    obtain ⟨hne, d, hm, hi, hj⟩ := hj
    have hi : i ∈ d.map Prod.fst := List.mem_map.mpr hi
    have hj : j ∈ d.map Prod.fst := List.mem_map.mpr hj
    obtain ⟨c, hc⟩ := support hm
    rw [hc, mem_toList] at hi hj
    exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩,
      mem_erase.mpr ⟨hne, hj⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have ht (c : Fin N) (hc : c ∈ rows) : #(others c) = 2 := by
    unfold others
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩), hd.1]
  rw [sum_congr rfl ht, sum_const, show #rows = 3 from hd.2 i]
  decide

private theorem count_block (B : Finset (Fin N)) (hB : #B = 3) (i : Fin N) :
    (CNF.parityOnEq B true).vars.count i = if i ∈ B then 4 else 0 := by
  have he : (CNF.parityOnEq B true).map (List.map Prod.fst) =
      List.replicate 4 B.toList := by
    rw [← four_clauses B hB, ← List.map_const']
    apply List.map_congr_left
    intro d hd
    obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hd
    simp [Clause.exclude, Function.comp_def]
  rw [CNF.vars, List.map_flatten, he, List.count_flatten]
  by_cases hi : i ∈ B
  · have ho := List.count_eq_one_of_mem (nodup_toList B) (mem_toList.mpr hi)
    simp [hi, ho]
  · simp [hi, List.count_eq_zero_of_not_mem (mt mem_toList.mp hi)]

/-- Counting with multiplicity, each variable has twelve occurrences.
This counts list entries, whereas `ClauseSet.occurrences` identifies equal clauses. -/
theorem CubicBipartite.count_vars (hd : CubicBipartite G) (i : Fin N) :
    (parityCNF G true).vars.count i = 12 := by
  rw [cubicBipartite_iff_card_filter] at hd
  rw [parityCNF, CNF.vars, ← List.flatMap_id, List.flatMap_assoc, List.map_flatMap,
    List.count_flatMap]
  simp only [List.flatMap_id, sum_map_toList, Function.comp_def]
  change (∑ c, (CNF.parityOnEq {v | G c v} true).vars.count i) = 12
  simp only [count_block _ (hd.1 _), mem_filter, mem_univ, true_and]
  rw [← sum_filter, sum_const, hd.2]
  rfl

end

end Cslib.GameTheory.Debate.SAT
