/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Variants
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.ThreeCNF
import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Hardness.Reduction
import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Membership
import CslibFrontier.Computability.Complexity.Problems.NCL.QBF.PolyTime.Source
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Tactic.PolyTime

/-!
# Avoider-enforcer games are PSPACE-complete

The gadget reduction `Cslib.Complexity.AvoiderEnforcerReduction.reduce` from true quantified
formulas is computable in polynomial time, and on formulas with at most three literals per clause
its avoider sets have at most six cells. With a dead cell for the first move
(`Cslib.Complexity.AvoiderEnforcerInstance.flipFirst`) and padding
(`Cslib.Complexity.AvoiderEnforcerInstance.uniformize`), this gives the two results of
[Gledel and Oijid][GledelOijid2023] and the completeness of the general problem.

The other combinations of a first player and a restriction on the avoider sets follow by the same
tools. `flipFirst` passes the first move to the other player and keeps the avoider sets and their
sizes, so each restriction is complete with the enforcer first as well, by one more `flipFirst`.
With the first player part of the instance, it is complete by the same reductions, since their
instances all have the avoider first.

## Main results

* `Cslib.Complexity.AvoiderEnforcer_pspaceComplete`: avoider-enforcer games, with the first player
  part of the instance, are `PSPACE`-complete.
* `Cslib.Complexity.AvoiderEnforcerAtMost_avoiderFirst_pspaceComplete`: with the avoider first and
  avoider sets of at most six cells [Gledel and Oijid, Theorem 2][GledelOijid2023].
* `Cslib.Complexity.AvoiderEnforcerUniform_avoiderFirst_pspaceComplete`: with the avoider first,
  `6`-uniform [Gledel and Oijid, Corollary 16][GledelOijid2023].

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.Complexity

namespace AvoiderEnforcerReduction

open Turing.MultiTapeTM NCL.QBF Logic.PL

/-! ### Polynomial time -/

private theorem computableInPolyTime_cells :
    ComputableInPolyTime (fun n => (cells n).map Cell.code) encUnary (encList encNat) := by
  simp only [cells, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, Cell.code,
    apply_ite (List.map Cell.code)]
  polytime

private theorem computableInPolyTime_gadgetSets : ComputableInPolyTime
    (fun n => ((List.range (2 * n)).flatMap gadgetSets).map (·.map Cell.code)) encUnary
    (encList (encList encNat)) := by
  simp only [List.map_flatMap, gadgetSets, kind, apply_ite lsets,
    apply_ite (List.map (List.map _))]
  simp only [lsets, List.map_cons, List.map_nil, emb, Cell.code]
  polytime

private theorem computableInPolyTime_clauseSet : ComputableInPolyTime
    (fun p : ℕ × List Bool => (clauseSet p.1 p.2).map Cell.code)
    (encProd encUnary (encList encBool)) (encList encNat) := by
  simp only [clauseSet, List.map_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [List.map_append, apply_ite (List.map Cell.code), List.map_cons, List.map_nil,
    clauseCell, apply_ite Cell.code, Occurs, ite_true, Bool.false_eq_true, ite_false]
  simp only [Cell.code]
  polytime

private theorem computableInPolyTime_gameInstance : ComputableInPolyTime
    (fun p : ℕ × List (List Bool) => gameInstance p.1 p.2)
    (encProd encUnary (encList (encList encBool))) encAvoiderEnforcer := by
  have hc := computableInPolyTime_cells
  have hg := computableInPolyTime_gadgetSets
  have hs := computableInPolyTime_clauseSet
  simp only [gameInstance, setList, List.map_append, List.map_cons, List.map_nil, Cell.code]
  polytime

private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encPrenexCNF encAvoiderEnforcer := by
  have hm : ComputableInPolyTime
      (fun x => Source.masks (Source.normalize x).rounds (Source.normalize x).matrix)
      encPrenexCNF (encList (encList encBool)) :=
    Source.computableInPolyTime_masks.comp Source.computableInPolyTime_normalize
  have hn := Source.computableInPolyTime_normalize
  have hp : ComputableInPolyTime (fun x => ((Source.normalize x).rounds.length,
      Source.masks (Source.normalize x).rounds (Source.normalize x).matrix))
      encPrenexCNF (encProd encUnary (encList (encList encBool))) := by
    polytime
  exact computableInPolyTime_gameInstance.comp hp

/-! ### The size of the avoider sets -/

private theorem count_true_clauseMask : ∀ (vs : List ℕ) (c : Clause ℕ),
    (Source.clauseMask vs c).count true ≤ c.length
  | [], _ => by simp [Source.clauseMask]
  | v :: vs, c => by
    have ih := count_true_clauseMask vs (c.filter fun l => l.1 != v)
    have hsplit := List.length_eq_countP_add_countP (fun l : Literal ℕ => l.1 != v) (l := c)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
    have hv : (if c.contains (v, true) then 1 else 0) + (if c.contains (v, false) then 1 else 0)
        ≤ (c.filter fun l => decide ¬(l.1 != v) = true).length := by
      have hmem : ∀ b, c.contains (v, b) = true →
          (v, b) ∈ c.filter fun l => decide ¬(l.1 != v) = true := by
        intro b hb
        simp only [List.contains_iff_mem] at hb
        simp [hb]
      by_cases ht : c.contains (v, true) = true <;> by_cases hf : c.contains (v, false) = true <;>
        simp only [ht, hf, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero, Nat.zero_le,
          Nat.reduceAdd]
      · have hsub : [(v, true), (v, false)] ⊆ c.filter fun l => decide ¬(l.1 != v) = true := by
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hmem _ ht
          · exact hmem _ hf
        exact (List.Nodup.subperm (by simp) hsub).length_le
      · exact List.length_pos_of_mem (hmem _ ht)
      · exact List.length_pos_of_mem (hmem _ hf)
    simp only [Source.clauseMask, List.count_cons, beq_iff_eq]
    cases h1 : c.contains (v, true) <;> cases h2 : c.contains (v, false) <;>
      simp only [h1, h2] at hv ⊢ <;> simp at hv hsplit ih ⊢ <;> omega

/-- The number of true bits at the positions `2 j` and `2 j + 1` of `m`. -/
private def pairCount (m : List Bool) (j : ℕ) : ℕ :=
  (if m.getD (2 * j) false then 1 else 0) + if m.getD (2 * j + 1) false then 1 else 0

private theorem sum_pairCount_le : ∀ (m : List Bool) (K : ℕ),
    ((List.range K).map (pairCount m)).sum ≤ m.count true
  | [], K => (List.sum_eq_zero fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      simp [pairCount]).le
  | [a], K => by
    cases K with
    | zero => simp
    | succ K =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have : ((List.range K).map (pairCount [a] ∘ Nat.succ)).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          simp [pairCount]
      cases a <;> simp [this, pairCount]
  | a :: b :: m, K => by
    cases K with
    | zero => simp
    | succ K =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have h : pairCount (a :: b :: m) ∘ Nat.succ = pairCount m := by
        funext j
        simp only [pairCount, Function.comp_apply, Nat.mul_succ]
        rfl
      have ih := sum_pairCount_le m K
      rw [h]
      cases a <;> cases b <;> simp [pairCount] <;> omega

private theorem length_clauseSet (n : ℕ) (m : List Bool) :
    (clauseSet n m).length ≤ 2 * m.count true := by
  have h : (clauseSet n m).length = ((List.range (2 * n)).map fun i =>
      2 * pairCount m (2 * n - 1 - i)).sum := by
    rw [clauseSet, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi : i < 2 * n := List.mem_range.1 hi
    simp only [Occurs, hi, decide_true, Bool.true_and, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, pairCount, ite_true, ite_false, Bool.false_eq_true,
      add_zero]
    split_ifs <;> simp_all
  have hr : (List.range (2 * n)).map (2 * n - 1 - ·) = (List.range (2 * n)).reverse := by
    conv_rhs => rw [List.range_eq_range', List.reverse_range']
    simp
  rw [h, show (fun i => 2 * pairCount m (2 * n - 1 - i)) =
    (fun j => 2 * pairCount m j) ∘ (2 * n - 1 - ·) from rfl, ← List.map_map, hr,
    List.map_reverse, List.sum_reverse, List.sum_map_mul_left]
  exact Nat.mul_le_mul_left _ (sum_pairCount_le m _)

/-- On a formula with at most three literals per clause, the avoider sets of the reduction have at
most six cells. -/
private theorem length_le_six_reduce {y : PrenexCNF} (hy : ∀ c ∈ y.matrix, c.length ≤ 3) :
    ∀ s ∈ (reduce y).sets, s.length ≤ 6 := by
  intro s hs
  simp only [reduce, gameInstance, List.mem_map] at hs
  obtain ⟨s, hs, rfl⟩ := hs
  rw [List.length_map]
  simp only [setList, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hs
  rcases hs with (⟨i, -, hs⟩ | rfl) | ⟨m, hm, rfl⟩
  · simp only [gadgetSets, List.mem_map] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    rw [List.length_map]
    generalize kind i = q at hl
    cases q <;> simp only [lsets, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp
  · refine (length_clauseSet _ m).trans ?_
    simp only [Source.masks, List.mem_map] at hm
    obtain ⟨c, hc, rfl⟩ := hm
    refine (Nat.mul_le_mul_left 2
      ((count_true_clauseMask _ c).trans (?_ : c.length ≤ 3))).trans le_rfl
    unfold Source.normalize at hc
    split_ifs at hc
    · exact hy c hc
    · simp only [Source.noInput, List.mem_cons, List.not_mem_nil, or_false] at hc
      simp [hc]

/-! ### The reductions -/

/-- The reduction from `TQBFCNF` to avoider sets of at most six cells, with the enforcer first:
split the clauses to at most three literals, then build the gadget game. -/
private def reduceSix (x : PrenexCNF) : AvoiderEnforcerInstance := reduce (toTQBFThreeCNF x)

private theorem reduceSix_mem_iff (x : PrenexCNF) :
    reduceSix x ∈ AvoiderEnforcer ↔ x ∈ TQBFCNF := by
  rw [reduceSix, reduce_mem_iff, ← toTQBFThreeCNF_mem_iff x, mem_TQBFThreeCNF]
  exact (and_iff_left (length_le_three_toTQBFThreeCNF x)).symm

private theorem length_le_six_reduceSix (x : PrenexCNF) :
    ∀ s ∈ (reduceSix x).sets, s.length ≤ 6 :=
  length_le_six_reduce (length_le_three_toTQBFThreeCNF x)

private theorem computableInPolyTime_reduceSix :
    ComputableInPolyTime reduceSix encPrenexCNF encAvoiderEnforcer :=
  computableInPolyTime_reduce.comp computableInPolyTime_toTQBFThreeCNF

end AvoiderEnforcerReduction

open AvoiderEnforcerReduction AvoiderEnforcerInstance Turing.MultiTapeTM NCL.QBF

/-! ### The general problem -/

/-- **Avoider-enforcer games are `PSPACE`-hard**, already with the enforcer first, by the gadget
reduction from `TQBFCNF`. -/
theorem AvoiderEnforcer_pspaceHard : PSPACEHard encAvoiderEnforcer AvoiderEnforcer :=
  TQBFCNF_pspaceHard.trans ⟨reduce, computableInPolyTime_reduce, fun x => (reduce_mem_iff x).symm⟩

/-- **Avoider-enforcer games are `PSPACE`-complete**, with the first player part of the instance.
-/
theorem AvoiderEnforcer_pspaceComplete : PSPACEComplete encAvoiderEnforcer AvoiderEnforcer :=
  ⟨AvoiderEnforcer_mem_PSPACE, AvoiderEnforcer_pspaceHard⟩

/-! ### The avoider first, and avoider sets of at most six cells -/

/-- With the avoider first and avoider sets of at most `k` entries, the problem is in `PSPACE`: it
is `Cslib.Complexity.AvoiderEnforcer` with a polynomial-time check. -/
theorem AvoiderEnforcerAtMost_avoiderFirst_mem_PSPACE (k : ℕ) :
    AvoiderEnforcerAtMost k ∩ {x | x.avoiderFirst} ∈ PSPACE encAvoiderEnforcer := by
  have h : AvoiderEnforcerAtMost k ∩ {x | x.avoiderFirst} = AvoiderEnforcer ∩
      {x | (x.sets.all fun s => decide (s.length ≤ k)) && x.avoiderFirst} := by
    ext x
    simp [AvoiderEnforcerAtMost, and_assoc]
  rw [h]
  exact inter_mem_PSPACE AvoiderEnforcer_mem_PSPACE
    (P_subset_PSPACE ⟨_, by polytime, fun _ => Iff.rfl⟩)

/-- **Avoider-enforcer games with the avoider first and avoider sets of at most six cells are
`PSPACE`-complete** [Gledel and Oijid, Theorem 2][GledelOijid2023]. The bound is on the raw lists
of the instance: each avoider set is a list of at most six entries. On lists of distinct cells of
the board, as in the paper's hypergraphs, this is the bound on the avoider sets themselves. -/
theorem AvoiderEnforcerAtMost_avoiderFirst_pspaceComplete :
    PSPACEComplete encAvoiderEnforcer (AvoiderEnforcerAtMost 6 ∩ {x | x.avoiderFirst}) := by
  refine ⟨AvoiderEnforcerAtMost_avoiderFirst_mem_PSPACE 6, TQBFCNF_pspaceHard.trans
    ⟨fun x => (reduceSix x).flipFirst,
      computableInPolyTime_flipFirst.comp computableInPolyTime_reduceSix, fun x => ?_⟩⟩
  rw [← reduceSix_mem_iff, ← flipFirst_mem_iff]
  refine ⟨fun h => ⟨⟨h, ?_⟩, ?_⟩, fun h => h.1.1⟩
  · simpa only [sets_flipFirst] using length_le_six_reduceSix x
  · simp [avoiderFirst_flipFirst, reduceSix, reduce, gameInstance]

/-! ### The avoider first, `6`-uniform -/

/-- With the avoider first, the `k`-uniform problem is in `PSPACE`: it is
`Cslib.Complexity.AvoiderEnforcer` with a polynomial-time check. -/
theorem AvoiderEnforcerUniform_avoiderFirst_mem_PSPACE (k : ℕ) :
    AvoiderEnforcerUniform k ∩ {x | x.avoiderFirst} ∈ PSPACE encAvoiderEnforcer := by
  have h : AvoiderEnforcerUniform k ∩ {x | x.avoiderFirst} = AvoiderEnforcer ∩
      {x | (x.sets.all fun s => decide (s.length = k) && decide (s.dedup = s) &&
        s.all fun c => x.cells.contains c) && x.avoiderFirst} := by
    ext x
    simp [AvoiderEnforcerUniform, and_assoc, List.dedup_eq_self]
  rw [h]
  exact inter_mem_PSPACE AvoiderEnforcer_mem_PSPACE
    (P_subset_PSPACE ⟨_, by polytime, fun _ => Iff.rfl⟩)

/-- **`6`-uniform avoider-enforcer games with the avoider first are `PSPACE`-complete**
[Gledel and Oijid, Corollary 16][GledelOijid2023]. -/
theorem AvoiderEnforcerUniform_avoiderFirst_pspaceComplete :
    PSPACEComplete encAvoiderEnforcer (AvoiderEnforcerUniform 6 ∩ {x | x.avoiderFirst}) := by
  refine ⟨AvoiderEnforcerUniform_avoiderFirst_mem_PSPACE 6, TQBFCNF_pspaceHard.trans
    ⟨fun x => ((reduceSix x).uniformize 6).flipFirst, computableInPolyTime_flipFirst.comp
      ((computableInPolyTime_uniformize 6).comp computableInPolyTime_reduceSix), fun x => ?_⟩⟩
  rw [← reduceSix_mem_iff, ← uniformize_mem_iff (k := 6), ← flipFirst_mem_iff]
  refine ⟨fun h => ⟨⟨h, fun s hs => ?_⟩, ?_⟩, fun h => h.1.1⟩
  · obtain ⟨h₁, h₂, h₃⟩ := uniformize_uniform (length_le_six_reduceSix x) s (sets_flipFirst ▸ hs)
    exact ⟨h₁, h₂, fun c hc => mem_cells_flipFirst (h₃ c hc)⟩
  · simp [avoiderFirst_flipFirst, avoiderFirst_uniformize, reduceSix, reduce, gameInstance]

end Cslib.Complexity
