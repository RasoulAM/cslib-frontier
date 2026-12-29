/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Reachability.BreadthFirst
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Variable and value reachability along multi-sorted CSP constraint paths

For a fixed finite domain size `d : ℕ`, this module defines two executable breadth-first
reachability procedures on a `MultiSortedCSP` instance `I` directly via `Cslib.Reachability.search`:

1. `varReach I x₀ : List ℕ`: `I.numVars + 1` rounds of breadth-first search along constraint scopes
   filtered to variables `< I.numVars`, enumerating the variables reachable from `x₀` along valid
   constraint paths when all constraint scope variables lie `< I.numVars` (`mem_varReach_iff`).
2. `valReach d I x₀ a₀ : List (ℕ × ℕ)`: `I.numVars * d + 1` rounds of breadth-first search along
   `valSucc d I.numVars I.constraints`, which scans raw constraint tables via `getD` and filters
   emitted pairs to `y < I.numVars` and `b < d`. When every constraint in `I.constraints` is
   well-formed (`c.WellFormed d I.numVars`) and the source pair `(x₀, a₀)` is in-range
   (`x₀ < I.numVars`, `a₀ < d`), `valSucc` coincides with single-step atomic `stepRel d` adjacency
   and `valReach` enumerates the `(variable, value)` pairs reachable from `(x₀, a₀)` along valid
   constraint paths (`mem_valReach_iff`, which carries constraint well-formedness and `Fin d`
   values).

Both procedures run in native deterministic multi-tape polynomial time (`ComputableInPolyTime`)
for every fixed domain size `d : ℕ` via `ComputableInPolyTime.expandWith` and
`ComputableInPolyTime.iterateWith`.

## Main definitions

* `Cslib.Complexity.FinCSP.varSucc`: single-step variable adjacency list along constraint scopes
  filtered to variables `< n`.
* `Cslib.Complexity.FinCSP.valSucc`: single-step `(variable, value)` adjacency list along
  constraint tuples; coincides with atomic `stepRel d` adjacency when every constraint in `cs` is
  well-formed (`c.WellFormed d n`) and the source pair `u` is in-range (`u.1 < n`, `u.2 < d`), and
  otherwise scans raw `c.scope` / `c.tuples` entries via `getD` and filters emitted pairs to
  `p.1 < n ∧ p.2 < d`.
* `Cslib.Complexity.FinCSP.varReach`: breadth-first variable reachability via
  `Cslib.Reachability.search`.
* `Cslib.Complexity.FinCSP.valReach`: breadth-first `(variable, value)` reachability via
  `Cslib.Reachability.search` along `valSucc`, coinciding with `pathRel d` reachability when every
  constraint is well-formed (`c.WellFormed d I.numVars`) and `(x₀, a₀)` is in-range
  (`x₀ < I.numVars`, `a₀ < d`).

## Main results

* `Cslib.Complexity.FinCSP.mem_varReach_iff`: exact equivalence between `y ∈ varReach I x₀` and
  `∃ p, I.IsPath x₀ y p` for scope-bounded instances `I`.
* `Cslib.Complexity.FinCSP.mem_valReach_iff`: exact equivalence between
  `(y, b.val) ∈ valReach d I x₀ a₀.val` and `∃ p, I.IsPath x₀ y p ∧ (a₀, b) ∈ pathRel d p` for
  constraint-well-formed instances `I`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_varReach`: native multi-tape
  `ComputableInPolyTime` certificate for `varReach`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_valReach`: native multi-tape
  `ComputableInPolyTime` certificate for `valReach d` at any fixed domain size `d : ℕ`.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Single-step variable adjacency list along constraints in `cs`: returns all variables `< n`
appearing in any constraint scope that mentions `u`. -/
@[expose] def varSucc (n : ℕ) (cs : List MultiConstraint) (u : ℕ) : List ℕ :=
  (cs.filter fun c => c.scope.any (· == u)).flatMap fun c =>
    c.scope.filter (· < n)

/-- Single-step `(variable, value)` adjacency list along constraints in `cs` for domain size `d`.
When every constraint `c ∈ cs` is well-formed (`c.WellFormed d n`) and the source pair `u` is
in-range (`u.1 < n`, `u.2 < d`), this coincides with single-step atomic `stepRel d` adjacency
along constraints in `cs`. On other or malformed inputs, it scans `c.scope` via `getD _ 0` and raw
tuples `t ∈ c.tuples` via `getD _ d` without validating `t.length = c.scope.length` or entry
bounds, and filters emitted pairs to `p.1 < n ∧ p.2 < d`. -/
@[expose] def valSucc (d n : ℕ) (cs : List MultiConstraint) (u : ℕ × ℕ) : List (ℕ × ℕ) :=
  cs.flatMap fun c =>
    ((List.range c.scope.length).filter fun i => decide (c.scope.getD i 0 = u.1)).flatMap fun i =>
      (c.tuples.filter fun t => decide (t.getD i d = u.2)).flatMap fun t =>
        ((List.range c.scope.length).map fun j => (c.scope.getD j 0, t.getD j d)).filter
          fun p => decide (p.1 < n) && decide (p.2 < d)

/-- Executable variable reachability from `x₀` in `I`, computed by `I.numVars + 1` rounds of
`Cslib.Reachability.search` along `varSucc I.numVars I.constraints`. -/
@[expose] def varReach (I : MultiSortedCSP) (x₀ : ℕ) : List ℕ :=
  Cslib.Reachability.search (varSucc I.numVars I.constraints) (I.numVars + 1) x₀

/-- Executable `(variable, value)` reachability from `(x₀, a₀)` in `I` for fixed domain size `d`,
computed by `I.numVars * d + 1` rounds of `Cslib.Reachability.search` along
`valSucc d I.numVars I.constraints`. When every constraint `c ∈ I.constraints` is well-formed
(`c.WellFormed d I.numVars`) and `(x₀, a₀)` is in-range (`x₀ < I.numVars`, `a₀ < d`), this
enumerates the `(variable, value)` pairs reachable from `(x₀, a₀)` along valid constraint paths
(`pathRel d`, see `mem_valReach_iff`); on malformed inputs it reflects the raw `getD` table scan of
`valSucc`. -/
@[expose] def valReach (d : ℕ) (I : MultiSortedCSP) (x₀ a₀ : ℕ) : List (ℕ × ℕ) :=
  Cslib.Reachability.search (valSucc d I.numVars I.constraints) (I.numVars * d + 1) (x₀, a₀)

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

open Turing.MultiTapeTM

private theorem mem_varSucc_iff {n : ℕ} {cs : List MultiConstraint} {u v : ℕ} :
    v ∈ varSucc n cs u ↔ v < n ∧ ∃ c ∈ cs, u ∈ c.scope ∧ v ∈ c.scope := by
  simp only [varSucc, List.mem_flatMap, List.mem_filter, List.any_eq_true, beq_iff_eq,
    exists_eq_right, decide_eq_true_eq]
  exact ⟨fun ⟨c, ⟨hc, hu⟩, hv, hvn⟩ => ⟨hvn, c, hc, hu, hv⟩,
    fun ⟨hvn, c, hc, hu, hv⟩ => ⟨c, ⟨hc, hu⟩, hv, hvn⟩⟩

private theorem mem_valSucc_iff {d n : ℕ} {cs : List MultiConstraint} {u v : ℕ × ℕ} :
    v ∈ valSucc d n cs u ↔
      v.1 < n ∧ v.2 < d ∧
        ∃ c ∈ cs, ∃ i < c.scope.length, c.scope.getD i 0 = u.1 ∧
          ∃ t ∈ c.tuples, t.getD i d = u.2 ∧
            ∃ j < c.scope.length, c.scope.getD j 0 = v.1 ∧ t.getD j d = v.2 := by
  simp only [valSucc, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, i, ⟨hi, hsrc⟩, t, ⟨ht, hti⟩, ⟨j, hj, hEq⟩, hvn, hvd⟩
    cases hEq
    exact ⟨hvn, hvd, c, hc, i, hi, hsrc, t, ht, hti, j, hj, rfl, rfl⟩
  · rintro ⟨hvn, hvd, c, hc, i, hi, hsrc, t, ht, hti, j, hj, hdst, htj⟩
    exact ⟨c, hc, i, ⟨hi, hsrc⟩, t, ⟨ht, hti⟩, ⟨j, hj, Prod.ext hdst htj⟩, hvn, hvd⟩

private theorem varReach_target_bound {n : ℕ} {cs : List MultiConstraint} {x₀ z : ℕ}
    (h : Relation.ReflTransGen (fun u v => v ∈ varSucc n cs u) x₀ z) :
    z = x₀ ∨ z < n := by
  cases h with
  | refl => exact Or.inl rfl
  | tail _ hstep => exact Or.inr (mem_varSucc_iff.mp hstep).1

private theorem varReach_card_bound (n : ℕ) (cs : List MultiConstraint) (x₀ : ℕ)
    (l : List ℕ) (hnodup : l.Nodup)
    (hreach : ∀ z ∈ l, Relation.ReflTransGen (fun u v => v ∈ varSucc n cs u) x₀ z) :
    l.length ≤ n + 1 :=
  calc
    l.length ≤ (insert x₀ (Finset.range n)).card :=
      hnodup.length_le_card_of_subset fun z hz => by
        rcases varReach_target_bound (hreach z hz) with rfl | hzn
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr hzn)
    _ ≤ (Finset.range n).card + 1 := Finset.card_insert_le _ _
    _ = n + 1 := by rw [Finset.card_range]

private theorem valReach_target_bound {d n : ℕ} {cs : List MultiConstraint} {s z : ℕ × ℕ}
    (h : Relation.ReflTransGen (fun u v => v ∈ valSucc d n cs u) s z) :
    z = s ∨ (z.1 < n ∧ z.2 < d) := by
  cases h with
  | refl => exact Or.inl rfl
  | tail _ hstep =>
    obtain ⟨h1, h2, _⟩ := mem_valSucc_iff.mp hstep
    exact Or.inr ⟨h1, h2⟩

private theorem valReach_card_bound (d n : ℕ) (cs : List MultiConstraint) (s : ℕ × ℕ)
    (l : List (ℕ × ℕ)) (hnodup : l.Nodup)
    (hreach : ∀ z ∈ l, Relation.ReflTransGen (fun u v => v ∈ valSucc d n cs u) s z) :
    l.length ≤ n * d + 1 :=
  calc
    l.length ≤ (insert s (Finset.range n ×ˢ Finset.range d)).card :=
      hnodup.length_le_card_of_subset fun z hz => by
        rcases valReach_target_bound (hreach z hz) with rfl | ⟨h1, h2⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩)
    _ ≤ (Finset.range n ×ˢ Finset.range d).card + 1 := Finset.card_insert_le _ _
    _ = n * d + 1 := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

private theorem computableInPolyTime_varSucc :
    ComputableInPolyTime
      (fun p : (ℕ × List MultiConstraint) × ℕ => varSucc p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encMultiConstraint)) encUnary)
      (encList encUnary) := by
  polytime [varSucc]

private theorem computableInPolyTime_valSucc (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List MultiConstraint) × (ℕ × ℕ) => valSucc d p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encMultiConstraint)) (encProd encUnary encUnary))
      (encList (encProd encUnary encUnary)) := by
  polytime [valSucc]

end Cslib.Complexity.FinCSP

public section

namespace Cslib.Complexity.FinCSP

open Turing.MultiTapeTM

/-- Exact characterization of `varReach`: for any scope-bounded instance `I` and variables
`x₀ y : ℕ`, `y ∈ varReach I x₀` iff `y` is reachable from `x₀` along some valid constraint path
in `I`. -/
theorem mem_varReach_iff (I : MultiSortedCSP)
    (hscope : ∀ c ∈ I.constraints, ∀ v ∈ c.scope, v < I.numVars)
    (x₀ y : ℕ) :
    y ∈ varReach I x₀ ↔ ∃ p, I.IsPath x₀ y p := by
  rw [varReach, Cslib.Reachability.mem_search_iff
    (varReach_card_bound I.numVars I.constraints x₀) le_rfl]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨_, c, hc, hu, hv⟩ := mem_varSucc_iff.mp hstep
      obtain ⟨p, hp⟩ := ih
      obtain ⟨i, hi, hsrc⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, hdst⟩ := List.mem_iff_getElem.mp hv
      exact ⟨p ++ [⟨c, i, j⟩], MultiSortedCSP.isPath_append_iff.mpr
        ⟨_, hp, _, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, rfl⟩⟩
  · rintro ⟨p, hp⟩
    induction p generalizing x₀ with
    | nil =>
      cases hp
      exact .refl
    | cons s ps ih =>
      rcases hp with ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
      have hstep : z ∈ varSucc I.numVars I.constraints x₀ :=
        mem_varSucc_iff.mpr
          ⟨hdst ▸ hscope s.constraint hc _ (List.getElem_mem hj), s.constraint, hc,
            hsrc ▸ List.getElem_mem hi, hdst ▸ List.getElem_mem hj⟩
      exact .head hstep (ih z hps)

/-- Exact characterization of `valReach`: for any constraint-well-formed instance `I`, variables
`x₀ y : ℕ`, and values `a₀ b : Fin d`, `(y, b.val) ∈ valReach d I x₀ a₀.val` iff some valid
constraint path `p` from `x₀` to `y` satisfies `(a₀, b) ∈ pathRel d p`. -/
theorem mem_valReach_iff (d : ℕ) (I : MultiSortedCSP)
    (hcwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars)
    (x₀ : ℕ) (a₀ : Fin d) (y : ℕ) (b : Fin d) :
    (y, b.val) ∈ valReach d I x₀ a₀.val ↔
      ∃ p, I.IsPath x₀ y p ∧ (a₀, b) ∈ pathRel d p := by
  rw [valReach, Cslib.Reachability.mem_search_iff
    (valReach_card_bound d I.numVars I.constraints (x₀, a₀.val)) le_rfl]
  constructor
  · intro h
    suffices ∀ z : ℕ × ℕ,
        Relation.ReflTransGen (fun u v => v ∈ valSucc d I.numVars I.constraints u) (x₀, a₀.val) z →
        ∀ hz : z.2 < d, ∃ p, I.IsPath x₀ z.1 p ∧ (a₀, ⟨z.2, hz⟩) ∈ pathRel d p from
      this (y, b.val) h b.isLt
    intro z hz
    induction hz with
    | refl =>
      intro _
      exact ⟨[], rfl, rfl⟩
    | @tail w z _ hstep ih =>
      intro hzd
      obtain ⟨_, _, c, hc, i, hi, hsrc, t, ht, hti, j, hj, hdst, htj⟩ := mem_valSucc_iff.mp hstep
      obtain ⟨tf, htf, rfl⟩ := MultiConstraint.exists_relSet_of_mem_tuples (hcwf c hc) ht
      rw [List.getD_eq_getElem _ _ hi] at hsrc
      rw [List.getD_eq_getElem _ _ hj] at hdst
      rw [List.getD_ofFn_eq_dite, dite_eq_left hi] at hti
      rw [List.getD_ofFn_eq_dite, dite_eq_left hj] at htj
      have hwd : w.2 < d := hti ▸ (tf ⟨i, hi⟩).isLt
      obtain ⟨p₁, hp₁, hrel₁⟩ := ih hwd
      exact ⟨p₁ ++ [⟨c, i, j⟩],
        MultiSortedCSP.isPath_append_iff.mpr
          ⟨w.1, hp₁, z.1, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, rfl⟩,
        mem_pathRel_append_iff.mpr
          ⟨⟨w.2, hwd⟩, hrel₁, ⟨z.2, hzd⟩,
            ⟨hi, hj, tf, htf, Fin.ext hti, Fin.ext htj⟩, rfl⟩⟩
  · rintro ⟨p, hp, hrel⟩
    induction p generalizing x₀ a₀ with
    | nil =>
      cases hp
      cases hrel
      exact .refl
    | cons s ps ih =>
      rcases hp with ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
      rcases hrel with ⟨c, ⟨_, _, tf, htf, hti, htj⟩, hrel'⟩
      have hstep : (z, c.val) ∈ valSucc d I.numVars I.constraints (x₀, a₀.val) :=
        mem_valSucc_iff.mpr
          ⟨hdst ▸ (hcwf s.constraint hc).1 _ (List.getElem_mem hj), c.isLt, s.constraint, hc,
            s.srcPos, hi, by rw [List.getD_eq_getElem _ _ hi, hsrc],
            List.ofFn (fun m => (tf m).val), htf,
            by rw [List.getD_ofFn_eq_dite, dite_eq_left hi, hti],
            s.dstPos, hj, by rw [List.getD_eq_getElem _ _ hj, hdst],
            by rw [List.getD_ofFn_eq_dite, dite_eq_left hj, htj]⟩
      exact .head hstep (ih z c hps hrel')

/-- Variable reachability `varReach` is computable in native multi-tape polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_varReach {α : Type} {encIn : α ↪ List Bool}
    {fI : α → MultiSortedCSP} {fx : α → ℕ}
    (hI : ComputableInPolyTime fI encIn encMultiSortedCSP)
    (hx : ComputableInPolyTime fx encIn encUnary) :
    ComputableInPolyTime
      (fun z => varReach (fI z) (fx z)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List MultiConstraint) × List ℕ =>
        Cslib.Reachability.expand (varSucc p.1.1 p.1.2) p.2)
      (encProd (encProd encUnary (encList encMultiConstraint)) (encList encUnary))
      (encList encUnary) :=
    ComputableInPolyTime.expandWith (succ := fun p : ℕ × List MultiConstraint => varSucc p.1 p.2)
      computableInPolyTime_varSucc
  refine ComputableInPolyTime.iterateWith
    (par := fun z => ((fI z).numVars, (fI z).constraints))
    (count := fun z => (fI z).numVars + 1)
    (init := fun z => [fx z])
    (step := fun p found => Cslib.Reachability.expand (varSucc p.1 p.2) found)
    (bound := fun z => ((fI z).numVars + 1) * (2 * (fx z + (fI z).numVars + 1) + 1))
    (by polytime) (by polytime) (by polytime) hstep
    (by growth_poly) fun z i _ => ?_
  have hreach (v : ℕ)
      (hv : v ∈ Cslib.Reachability.search
        (varSucc (fI z).numVars (fI z).constraints) i (fx z)) :
      Relation.ReflTransGen (fun u w => w ∈ varSucc (fI z).numVars (fI z).constraints u)
        (fx z) v :=
    Cslib.Reachability.reflTransGen_of_mem_search hv
  have hlen : (Cslib.Reachability.search
      (varSucc (fI z).numVars (fI z).constraints) i (fx z)).length ≤ (fI z).numVars + 1 :=
    varReach_card_bound _ _ _ _ (Cslib.Reachability.nodup_search i _) hreach
  refine (length_encList_le encUnary _ fun v hv => ?_).trans (Nat.mul_le_mul_right _ hlen)
  have hbd : v ≤ fx z + (fI z).numVars := by
    rcases varReach_target_bound (hreach v hv) with rfl | hlt <;> omega
  enc_len

/-- For every fixed domain size `d : ℕ`, `(variable, value)` reachability `valReach d` is
computable in native multi-tape polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_valReach (d : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {fI : α → MultiSortedCSP} {fx fa : α → ℕ}
    (hI : ComputableInPolyTime fI encIn encMultiSortedCSP)
    (hx : ComputableInPolyTime fx encIn encUnary)
    (ha : ComputableInPolyTime fa encIn encUnary) :
    ComputableInPolyTime
      (fun z => valReach d (fI z) (fx z) (fa z)) encIn (encList (encProd encUnary encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List MultiConstraint) × List (ℕ × ℕ) =>
        Cslib.Reachability.expand (valSucc d p.1.1 p.1.2) p.2)
      (encProd (encProd encUnary (encList encMultiConstraint))
        (encList (encProd encUnary encUnary)))
      (encList (encProd encUnary encUnary)) :=
    ComputableInPolyTime.expandWith
      (succ := fun p : ℕ × List MultiConstraint => valSucc d p.1 p.2)
      (computableInPolyTime_valSucc d)
  refine ComputableInPolyTime.iterateWith
    (par := fun z => ((fI z).numVars, (fI z).constraints))
    (count := fun z => (fI z).numVars * d + 1)
    (init := fun z => [(fx z, fa z)])
    (step := fun p found => Cslib.Reachability.expand (valSucc d p.1 p.2) found)
    (bound := fun z => ((fI z).numVars * d + 1) *
      (2 * (2 * (fx z + (fI z).numVars + 1) + (fa z + d + 1) + 1) + 1))
    (by polytime) (by polytime) (by polytime) hstep
    (by growth_poly) fun z i _ => ?_
  have hreach (v : ℕ × ℕ)
      (hv : v ∈ Cslib.Reachability.search
        (valSucc d (fI z).numVars (fI z).constraints) i (fx z, fa z)) :
      Relation.ReflTransGen (fun u w => w ∈ valSucc d (fI z).numVars (fI z).constraints u)
        (fx z, fa z) v :=
    Cslib.Reachability.reflTransGen_of_mem_search hv
  have hlen : (Cslib.Reachability.search
      (valSucc d (fI z).numVars (fI z).constraints) i (fx z, fa z)).length ≤
      (fI z).numVars * d + 1 :=
    valReach_card_bound _ _ _ _ _ (Cslib.Reachability.nodup_search i _) hreach
  refine (length_encList_le (encProd encUnary encUnary) _ fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  have hbd : v.1 ≤ fx z + (fI z).numVars ∧ v.2 ≤ fa z + d := by
    rcases valReach_target_bound (hreach v hv) with rfl | ⟨h1, h2⟩ <;> omega
  enc_len

end Cslib.Complexity.FinCSP

end
