/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCompile
public import CslibFrontier.Logics.Propositional.CNF.Planar.PairedWire
public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PathAssignments
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.List.Last
import Mathlib.Data.List.GetD

/-!
# Assignment semantics of the paired compiler

The actual clause blocks use ordinary CNF evaluation. Local rings and crossovers identify the
four wire values within each cell; paired links identify consecutive cell values. The source
assignment then determines every used output variable.

## Main definitions

* `Cslib.Complexity.SAT.ParsimoniousPlanar.wire`: the actual two-lane entry and exit variables.
* `Cslib.Complexity.SAT.ParsimoniousPlanar.extendAssignment`: carry source bits through the
  ordinary rings and paired crossovers.

## Main results

* `Cslib.Complexity.SAT.ParsimoniousPlanar.eval_rawFormula_iff`: exact clause-block semantics.
* `Cslib.Complexity.SAT.ParsimoniousPlanar.extendAssignment_compatible`: each wire carries
  its source bit on both lanes, and the fixed local formulas hold.

## References

These are original composition proofs for the finite paired compiler.
-/

@[expose] public section

namespace Cslib.Complexity.SAT.ParsimoniousPlanar

open Cslib.Logic.PL Cslib.Logic.PL.CNF Orthogonal

/-- Every retained point contributes the entry and exit on each of its two lanes. -/
def wire (sites : List Point) (r : Route) : List (PairedWire.Cell Variable) :=
  r.dropLast.zipIdx.map fun (p, i) lane =>
    (signal sites p (r.getD (i - 1) p) lane, signal sites p (r.getD (i + 1) p) lane)

/-- Mapping over an indexed list while ignoring the index is mapping over the list. -/
private theorem map_zipIdx_fst {α β : Type*} (f : α → β) (l : List α) :
    (l.zipIdx.map fun c => f c.1) = l.map f :=
  List.map_map.symm.trans (congrArg (List.map f) (List.zipIdx_map_fst 0 l))

/-- The two local clause tables retain their exact formulas under variable tagging. -/
theorem map_clause_ordinaryClauses (p : Point) :
    (ordinaryClauses p).map PlacedClause.clause =
      OrdinaryRing.formula.relabel (fun v => ((p, Sum.inl v) : Variable)) :=
  List.map_map.trans (map_zipIdx_fst (Clause.relabel _) _)

/-- The crossover clause table is exactly the renamed paired-port formula. -/
theorem map_clause_crossingClauses (p : Point) :
    (crossingClauses p).map PlacedClause.clause =
      PairedCrossover.formula.relabel (fun v => ((p, Sum.inr v) : Variable)) :=
  List.map_map.trans (map_zipIdx_fst (Clause.relabel _) _)

/-- The emitted formula evaluates precisely its original, ordinary, crossing, and link blocks. -/
theorem eval_rawFormula_iff (φ : CNF ℕ) (σ : Variable → Bool) :
    (rawFormula φ).eval σ = true ↔
      CNF.eval σ ((originalClauses φ (crossingSites φ)).map PlacedClause.clause) = true ∧
      (∀ p ∈ ordinaryCells φ,
        OrdinaryRing.formula.eval (fun v => σ (p, Sum.inl v)) = true) ∧
      (∀ p ∈ crossingSites φ,
        PairedCrossover.formula.eval (fun v => σ (p, Sum.inr v)) = true) ∧
      ∀ o ∈ Cslib.Logic.PL.occurrences φ,
        CNF.eval σ ((links (crossingSites φ) (occurrencePath φ o)).map PlacedClause.clause) =
          true := by
  simp only [rawFormula, placedClauses, List.map_append, List.map_flatMap]
  simp_rw [map_clause_ordinaryClauses, map_clause_crossingClauses]
  simp only [eval_append, Bool.and_eq_true, eval_flatMap_eq_true_iff, eval_relabel,
    Function.comp_def, and_assoc]

/-- Ordinary cell ports all carry the same value. -/
theorem ordinary_port_value {φ : CNF ℕ} {σ : Variable → Bool}
    (h : (rawFormula φ).eval σ = true) {p : Point} (hp : p ∈ ordinaryCells φ)
    (s : Fin 4) (lane : Fin 2) :
    σ (port (crossingSites φ) p s lane) = σ (p, Sum.inl (0, 0)) := by
  simpa only [port, ((mem_ordinaryCells φ p).1 hp).2, ↓reduceIte] using
    (OrdinaryRing.eval_formula_iff _).1 (((eval_rawFormula_iff φ σ).1 h).2.1 p hp) (s, lane)

/-- A crossing port carries the horizontal or vertical incoming value, independently of lane. -/
theorem crossing_port_value {φ : CNF ℕ} {σ : Variable → Bool}
    (h : (rawFormula φ).eval σ = true) {p : Point} (hp : p ∈ crossingSites φ)
    (s : Fin 4) (lane : Fin 2) :
    σ (port (crossingSites φ) p s lane) =
      if s.val < 2 then σ (p, Sum.inr (PairedCrossover.terminal 0 0))
      else σ (p, Sum.inr (PairedCrossover.terminal 2 0)) := by
  have hr := ((eval_rawFormula_iff φ σ).1 h).2.2.1 p hp
  simpa only [port, hp, ↓reduceIte] using PairedCrossover.terminal_value_of_holds hr s lane

/-- The paired wire has one cell for each retained path point. -/
theorem length_wire (sites : List Point) (r : Route) : (wire sites r).length = r.length - 1 := by
  simp [wire]

/-- The actual entry and exit variables at a retained path index. -/
theorem getElem_wire (sites : List Point) (r : Route) (i : ℕ) (hi : i < r.length - 1) :
    (wire sites r)[i]'(by simpa [wire] using hi) = fun lane =>
      (signal sites r[i] (r.getD (i - 1) r[i]) lane,
        signal sites r[i] (r.getD (i + 1) r[i]) lane) := by
  simp only [wire, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_dropLast]

private theorem exists_wire_cell {sites : List Point} {r : Route} {c : PairedWire.Cell Variable}
    (hc : c ∈ wire sites r) :
    ∃ (p : Point) (k : ℕ) (hk : k < r.length), r[k] = p ∧ p ∈ r.dropLast ∧
      c = fun lane => (signal sites p (r.getD (k - 1) p) lane,
        signal sites p (r.getD (k + 1) p) lane) := by
  unfold wire at hc
  obtain ⟨⟨p, k⟩, hpk, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hk, heq⟩ := List.mem_zipIdx' hpk
  have hr : k < r.length := by
    simp only [List.length_dropLast] at hk
    omega
  exact ⟨p, k, hr, (List.getElem_dropLast hk).symm.trans heq.symm,
    List.fst_mem_of_mem_zipIdx hpk, rfl⟩

/-- All four actual entry and exit values within each retained wire cell agree. -/
theorem wire_cells_agree {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {σ : Variable → Bool} (h : (rawFormula φ).eval σ = true) :
    ∀ o ∈ Cslib.Logic.PL.occurrences φ,
      ∀ c ∈ wire (crossingSites φ) (occurrencePath φ o), c.Agree σ := by
  intro o ho c hc
  obtain ⟨p, k, hk', heq', hpod, rfl⟩ := exists_wire_cell hc
  have hpo : p ∈ occurrencePath φ o := List.dropLast_subset _ hpod
  by_cases hp : p ∈ crossingSites φ
  · obtain ⟨hl, hr, hb, ht⟩ := PlanarCompile.side_cardinal p
    -- a straight crossing enters and leaves on opposite sides of the same axis
    rcases PlanarCompile.occurrencePath_crossing_straight hw hv ho hp hpo with hs | hs <;>
    · obtain ⟨_, _, hnb⟩ := hs.getD_neighbors (PlanarCompile.occurrencePath_nodup ho) hk' heq'
      rcases hnb with ⟨hprev, hnext⟩ | ⟨hprev, hnext⟩
      all_goals
        simp only [PairedWire.Cell.Agree, hprev, hnext, signal, hl, hr, hb, ht]
        intro lane
        rw [crossing_port_value h hp, crossing_port_value h hp, crossing_port_value h hp]
        simp
  · have hord : p ∈ ordinaryCells φ :=
      (mem_ordinaryCells φ p).2 ⟨⟨_, PlanarCompile.occurrencePath_mem_paths ho, hpod⟩, hp⟩
    intro lane
    change σ (signal _ _ _ lane) = σ (signal _ _ _ 0) ∧
      σ (signal _ _ _ lane) = σ (signal _ _ _ 0)
    simp [signal, ordinary_port_value h hord]

/-- Forgetting geometric annotations gives the generic paired-wire links exactly. -/
theorem map_clause_links (sites : List Point) (r : Route) :
    (links sites r).map PlacedClause.clause = PairedWire.links (wire sites r) := by
  simp only [links, List.map_flatMap, List.map_cons, List.map_nil, PairedWire.links]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [wire, List.consecutivePairs]
  · intro i hi hj
    simp only [List.length_map, List.length_consecutivePairs, length_wire] at hj
    simp only [List.getElem_map, List.consecutivePairs, List.getElem_zip, List.getElem_tail]
    rw [getElem_wire sites r i (by omega), getElem_wire sites r (i + 1) (by omega)]
    have hn : r.getD (i + 1) r[i] = r[i + 1] := List.getD_eq_getElem _ _ (by omega)
    have hp : r.getD i r[i + 1] = r[i] := List.getD_eq_getElem _ _ (by omega)
    simp only [List.getElem_dropLast, Nat.add_sub_cancel, hn, hp]; rfl

/-- The source value is read at one fixed port of its ordinary source cell. -/
def sourceValue (φ : CNF ℕ) (σ : Variable → Bool) (v : ℕ) : Bool :=
  σ (Layout.center (φ.distinctVars.idxOf v), Sum.inl (0, 0))

/-- Actual occurrence wires are nonempty. -/
theorem wire_ne_nil {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    wire (crossingSites φ) (occurrencePath φ o) ≠ [] := by
  have hlen : 2 ≤ (occurrencePath φ o).length := PlanarCompile.occurrencePath_length_ge_two ho
  rw [← List.length_pos_iff_ne_nil, length_wire]; omega

/-- The actual first entry has the source cell's value. -/
theorem wire_first_value {φ : CNF ℕ} {σ : Variable → Bool}
    (h : (rawFormula φ).eval σ = true) {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) (fallback : PairedWire.Cell Variable) :
    σ (((wire (crossingSites φ) (occurrencePath φ o)).headD fallback 0).1) =
      sourceValue φ σ o.lit.1 := by
  have hlen : 2 ≤ (occurrencePath φ o).length := PlanarCompile.occurrencePath_length_ge_two ho
  have hwpos : 0 < (wire (crossingSites φ) (occurrencePath φ o)).length := by
    rw [length_wire]; omega
  have hhead : (wire (crossingSites φ) (occurrencePath φ o)).headD fallback =
      (wire (crossingSites φ) (occurrencePath φ o))[0] :=
    match wire (crossingSites φ) (occurrencePath φ o), hwpos with | _ :: _, _ => rfl
  have hp : (occurrencePath φ o).head? = _ := (PlanarCompile.occurrencePath_endpoints ho).1
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hp
  have hp' := Option.some.inj hp
  have hord := (mem_ordinaryCells φ _).2
    ⟨⟨_, PlanarCompile.occurrencePath_mem_paths ho, PlanarCompile.source_center_mem_dropLast ho⟩,
      PlanarCompile.source_center_not_crossing ho⟩
  rw [hhead, getElem_wire _ _ 0 (by omega), Nat.zero_sub, List.getD_eq_getElem _ _ (by omega), hp']
  exact ordinary_port_value h hord _ 0

/-- Every actual entry and exit along an occurrence wire has exactly its source value. -/
theorem wire_values_source {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {σ : Variable → Bool} (h : (rawFormula φ).eval σ = true)
    {o : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    ∀ c ∈ wire (crossingSites φ) (occurrencePath φ o), ∀ lane,
      σ (c lane).1 = sourceValue φ σ o.lit.1 ∧
        σ (c lane).2 = sourceValue φ σ o.lit.1 := by
  let fallback : PairedWire.Cell Variable := fun _ => (((0, 0), Sum.inl (0, 0)),
    ((0, 0), Sum.inl (0, 0)))
  have hl := map_clause_links (crossingSites φ) (occurrencePath φ o) ▸
    ((eval_rawFormula_iff φ σ).1 h).2.2.2 o ho
  simpa only [wire_first_value h ho fallback] using
    PairedWire.agree_head_of_ne_nil σ fallback _ (wire_ne_nil ho) (wire_cells_agree hw hv h o ho) hl

/-- Constant values along a nonempty retained wire determine its final literal. -/
theorem lastLiteral_value_of_wire (sites : List Point) (r : Route) (positive value : Bool)
    (σ : Variable → Bool) (hlen : 2 ≤ r.length)
    (hcompat : ∀ c ∈ wire sites r, ∀ lane,
      σ (c lane).1 = value ∧ σ (c lane).2 = value) :
    σ (lastLiteral sites r positive).lit.1 = value := by
  have hi : r.length - 2 < r.length - 1 := by omega
  have hlt1 : r.length - 1 < r.length := by omega
  have hwi : r.length - 2 < (wire sites r).length := by rwa [length_wire]
  have hnext : r.length - 2 + 1 = r.length - 1 := by omega
  rw [lastLiteral, List.getD_eq_getElem _ _ (hi.trans hlt1),
    List.getLastD_eq_getElem _ _ (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hlt1))]
  simpa only [getElem_wire _ _ _ hi, hnext, List.getD_eq_getElem _ _ hlt1] using
    (hcompat _ (List.getElem_mem hwi) _).2

/-- The literal emitted at an occurrence has precisely its source variable's value. -/
theorem lastLiteral_value {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {σ : Variable → Bool} (h : (rawFormula φ).eval σ = true)
    {o : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    σ (lastLiteral (crossingSites φ) (occurrencePath φ o) o.lit.2).lit.1 =
      sourceValue φ σ o.lit.1 :=
  lastLiteral_value_of_wire _ _ _ _ σ (PlanarCompile.occurrencePath_length_ge_two ho)
    (wire_values_source hw hv h ho)

/-- Replacing occurrence variables by equal-valued endpoint variables preserves evaluation. -/
theorem eval_originalClauses_of_values (φ : CNF ℕ) (sites : List Point)
    (σ : Variable → Bool) (τ : ℕ → Bool)
    (hvalues : ∀ o ∈ Cslib.Logic.PL.occurrences φ,
      σ (lastLiteral sites (occurrencePath φ o) o.lit.2).lit.1 = τ o.lit.1) :
    CNF.eval σ ((originalClauses φ sites).map PlacedClause.clause) = φ.eval τ := by
  have hc (c : Clause ℕ × ℕ) (hc : c ∈ φ.zipIdx) :
      Clause.eval σ (c.1.zipIdx.map fun l =>
        (lastLiteral sites (occurrencePath φ ⟨c.2, l.2, l.1⟩) l.1.2).lit) =
          c.1.eval τ := by
    have hm :
        (c.1.zipIdx.map fun l =>
          (lastLiteral sites (occurrencePath φ ⟨c.2, l.2, l.1⟩) l.1.2).lit).map
            (Literal.eval σ) = c.1.map (Literal.eval τ) := by
      calc
        _ = c.1.zipIdx.map (fun l => Literal.eval τ l.1) := by
          rw [List.map_map]
          refine List.map_congr_left fun l hl => ?_
          simp only [Function.comp_def, Literal.eval,
            hvalues _ (mk_mem_occurrences_of_mem_zipIdx hc hl)]
          rfl
        _ = _ := map_zipIdx_fst (Literal.eval τ) c.1
    simpa only [List.any_map, Function.comp_def, id_eq, Clause.eval] using
      congrArg (List.any · id) hm
  have hm : ((originalClauses φ sites).map PlacedClause.clause).map (Clause.eval σ) =
      φ.map (Clause.eval τ) := by
    calc
      _ = φ.zipIdx.map (fun c => Clause.eval τ c.1) := by
        simp only [originalClauses, List.map_map, Function.comp_def]
        exact List.map_congr_left hc
      _ = _ := map_zipIdx_fst (Clause.eval τ) φ
  simpa only [List.all_map, Function.comp_def, id_eq, CNF.eval] using
    congrArg (List.all · id) hm

/-- Every satisfying output assignment projects to a satisfying source assignment. -/
theorem eval_source_of_rawFormula {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {σ : Variable → Bool} (h : (rawFormula φ).eval σ = true) :
    φ.eval (sourceValue φ σ) = true := by
  rw [← eval_originalClauses_of_values φ (crossingSites φ) σ (sourceValue φ σ)
    (fun _ ho => lastLiteral_value hw hv h ho)]
  exact ((eval_rawFormula_iff φ σ).1 h).1

/-- Assign every ordinary port its path's bit, and fill each paired crossover from the bits
on its horizontal and vertical paths. A missing path contributes `false`. -/
def extendAssignment (φ : CNF ℕ) (τ : ℕ → Bool) (v : Variable) : Bool :=
  let bit := fun axis => (PlanarCompile.pathSource? φ v.1 axis).elim false τ
  v.2.elim (fun _ => bit none)
    (PairedCrossover.canonicalExtension (bit (some (1, 0))) (bit (some (0, 1))))

/-- Reading a used source cell of the extension recovers its bit, even on a nonmodel. -/
theorem sourceValue_extendAssignment {φ : CNF ℕ} (τ : ℕ → Bool) {v : ℕ} (hv : v ∈ φ.vars) :
    sourceValue φ (extendAssignment φ τ) v = τ v := by
  obtain ⟨o, ho, rfl⟩ := exists_occurrence_of_mem_vars hv
  exact congrArg (fun s : Option ℕ => s.elim false τ) (PlanarCompile.pathSource?_source_center ho)

/-- The constructed assignment is compatible with every local template and on both lanes. -/
theorem extendAssignment_compatible {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3) (τ : ℕ → Bool) :
    let σ := extendAssignment φ τ
    (∀ o ∈ Cslib.Logic.PL.occurrences φ,
      ∀ c ∈ wire (crossingSites φ) (occurrencePath φ o), ∀ lane,
          σ (c lane).1 = τ o.lit.1 ∧ σ (c lane).2 = τ o.lit.1) ∧
    (∀ p ∈ ordinaryCells φ,
      OrdinaryRing.formula.eval (fun v => σ (p, Sum.inl v)) = true) ∧
    (∀ p ∈ crossingSites φ,
      PairedCrossover.formula.eval (fun v => σ (p, Sum.inr v)) = true) := by
  refine ⟨?_, fun _ _ => OrdinaryRing.eval_constant _,
    fun _ _ => PairedCrossover.eval_canonicalExtension _ _⟩
  intro o ho c hc lane
  obtain ⟨p, k, hk', heq', hpod, rfl⟩ := exists_wire_cell hc
  have hpo : p ∈ occurrencePath φ o := List.dropLast_subset _ hpod
  by_cases hp : p ∈ crossingSites φ
  · obtain ⟨hl, hr, hb, ht⟩ := PlanarCompile.side_cardinal p
    rcases PlanarCompile.occurrencePath_crossing_straight hw hv ho hp hpo with hs | hs <;>
    · obtain ⟨_, _, hnb⟩ := hs.getD_neighbors (PlanarCompile.occurrencePath_nodup ho) hk' heq'
      rcases hnb with ⟨hprev, hnext⟩ | ⟨hprev, hnext⟩
      all_goals
        simp only [hprev, hnext, signal, hl, hr, hb, ht]
        simp [port, hp, extendAssignment,
          PairedCrossover.terminal_values_canonicalExtension,
          PlanarCompile.pathSource?_axis hw hv ho hp hs]
  · simp [signal, port, hp, extendAssignment, PlanarCompile.pathSource?_ordinary hw hv ho hp hpod]

/-- Compatible local assignments satisfy the actual output if the source holds. -/
theorem eval_rawFormula_of_compatible {φ : CNF ℕ} (τ : ℕ → Bool) (σ : Variable → Bool)
    (hcompat : ∀ o ∈ Cslib.Logic.PL.occurrences φ,
      ∀ c ∈ wire (crossingSites φ) (occurrencePath φ o), ∀ lane,
        σ (c lane).1 = τ o.lit.1 ∧ σ (c lane).2 = τ o.lit.1)
    (hord : ∀ p ∈ ordinaryCells φ,
      OrdinaryRing.formula.eval (fun v => σ (p, Sum.inl v)) = true)
    (hcross : ∀ p ∈ crossingSites φ,
      PairedCrossover.formula.eval (fun v => σ (p, Sum.inr v)) = true)
    (h : φ.eval τ = true) : (rawFormula φ).eval σ = true := by
  refine (eval_rawFormula_iff φ σ).2 ⟨?_, hord, hcross, fun o ho => ?_⟩
  · rwa [eval_originalClauses_of_values φ (crossingSites φ) σ τ fun o ho =>
      lastLiteral_value_of_wire _ _ _ _ σ (PlanarCompile.occurrencePath_length_ge_two ho)
        (hcompat o ho)]
  · rw [map_clause_links]
    exact PairedWire.eval_links_of_constant σ (τ o.lit.1) _ (hcompat o ho)

end Cslib.Complexity.SAT.ParsimoniousPlanar
