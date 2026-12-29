/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.PCP.Encoded.Constraints
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.PCP.Encoded.ThreeSAT
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.PolyTime

/-!
# Lower bounds for gap 2-CSP over eight labels

The compact formula graph has three edges per 3-CNF clause. It preserves satisfiability, and
every labelling violates at least one edge for each clause falsified by its induced assignment.
The fraction of violated constraints is therefore at least one third of the source gap.
Each width-three clause contributes at most eight declared vertices. A width check makes the
vertex bound apply on every input to the compiler, including formulas outside the promise.

For search, a rational cutoff on the fraction of violated edges distinguishes successful
approximation outputs on satisfiable graphs from every labelling on no-instances.

## Main definitions

* `Cslib.Complexity.ApproximatesMaxTwoCSPOverInPowerExpTime` specifies approximation by a list
  of vertex labels on well-formed constraint graphs over an encoded alphabet.
* `Cslib.Complexity.ApproximatesMaxTwoCSPInPowerExpTime` specializes this to eight labels.

## Main results

* `Cslib.Complexity.gapTwoCSP_eightLabels_power_lower_bounds` gives edge-count lower bounds
  for well-formed constraint graphs over eight labels under SH and randomized SH.
* `Cslib.Complexity.gapTwoCSP_eightLabels_vertexCount_power_lower_bounds` gives the decision
  lower bounds in the number of declared vertices.
* `Cslib.Complexity.ApproximatesMaxTwoCSPOverInPowerExpTime.solves_gap` converts approximation
  search to gap decision over an encoded alphabet.
* `Cslib.Complexity.maxTwoCSP_eightLabels_approximation_power_lower_bounds` gives the
  approximation search bounds in the edge count.
* `Cslib.Complexity.maxTwoCSP_eightLabels_vertexCount_approximation_power_lower_bounds` gives
  the approximation search bounds in the declared vertex count.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

private abbrev Label := Fin 3 → Bool

private theorem gapTwoCSP_power_lower_bounds_of_compactCNF {s p : ℝ}
    (hs : 1 - 1 / (9 * 2 ^ 77) ≤ s) (hs' : s < 1) (hp : 0 < p) (hp' : p < 1)
    {μ : Graph (Label → Label → Bool) → ℕ} {K : ℕ}
    (hμ : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) → μ (Graph.ofCompactCNF φ) ≤ K * φ.length) :
    (SH → ¬SolvesWithErrorInPowerExpTime ((GapTwoCSP Label s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime ((GapTwoCSP Label s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded μ p) := by
  let f (φ : CNF ℕ) := if φ.all (fun c => decide (c.length ≤ 3)) then Graph.ofCompactCNF φ
    else Graph.ofCompactCNF ([] : CNF ℕ)
  have hf : ComputableInPolyTime f encCNF (Graph.encoding encConstraintTable) :=
    ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3)
      (Graph.isPolyTime_ofCompactCNF (ComputableInPolyTime.id' (encIn := encCNF)))
      (ComputableInPolyTime.const _)
  have hagree (φ : CNF ℕ) (hw : ∀ c ∈ φ, c.length ≤ 3) : f φ = Graph.ofCompactCNF φ :=
    ite_eq_left (by simpa using hw)
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := K) hf ?_ ?_ ?_ hp hp'
  · intro φ hφ
    have hyes := yes_GapThreeSAT ▸ hφ
    rw [hagree φ hyes.1]
    exact ⟨mem_yes_GapTwoCSP.2 ((Graph.satisfiable_ofCompactCNF_iff φ hyes.1).2 hyes.2),
      Graph.wellFormed_ofCompactCNF φ⟩
  · intro φ hφ
    have hno := (mem_no_GapThreeSAT (by norm_num)).1 hφ
    rw [hagree φ hno.1]
    have hgap := Graph.le_unsatVal_ofCompactCNF φ ((CNF.le_unsatVal_iff φ).1 hno.2)
    refine ⟨(mem_no_GapTwoCSP hs').2 ?_, Graph.wellFormed_ofCompactCNF φ⟩
    linarith
  · intro φ
    dsimp only [f]
    split_ifs with hw
    · exact (hμ φ (by simpa using hw)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · exact (hμ [] (by simp)).trans (by simp)

/-- At soundness `s` from `1 - 1 / (9 * 2 ^ 77)` up to (but excluding) one, SH rules out
deterministic gap 2-CSP solvers over eight labels, and randomized SH rules out bounded-error
solvers. The promise is restricted to well-formed encodings. The time bounds are exponential in
any positive power below one of the edge count, with polynomial overhead in the input length. -/
theorem gapTwoCSP_eightLabels_power_lower_bounds {s p : ℝ}
    (hs : 1 - 1 / (9 * 2 ^ 77) ≤ s) (hs' : s < 1) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Fin 3 → Bool) s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic (fun g => g.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Fin 3 → Bool) s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded (fun g => g.edges.length) p) := by
  exact gapTwoCSP_power_lower_bounds_of_compactCNF hs hs' hp hp' (K := 3)
    (fun φ _ => (Graph.length_edges_ofCompactCNF φ).trans_le (Nat.mul_comm _ _).le)

/-- The same eight-label gap decision bound holds with the number of declared vertices as the
exponent parameter. The input encoding length can still contribute a polynomial factor. -/
theorem gapTwoCSP_eightLabels_vertexCount_power_lower_bounds {s p : ℝ}
    (hs : 1 - 1 / (9 * 2 ^ 77) ≤ s) (hs' : s < 1) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Fin 3 → Bool) s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.deterministic Graph.vertices p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime
      ((GapTwoCSP (Fin 3 → Bool) s).restrict {g | g.WellFormed})
      (Graph.encoding encConstraintTable) ErrorModel.bounded Graph.vertices p) := by
  refine gapTwoCSP_power_lower_bounds_of_compactCNF hs hs' hp hp' (K := 8) (fun φ hw => ?_)
  rw [Graph.vertices_ofCompactCNF]
  have hlen := CNF.length_vars_le_mul_length hw
  omega

/-- Return a labelling retaining at least the fraction `ρ` of the optimum satisfied fraction,
with failure probability at most `ε`, on the specified domain over the encoded alphabet. Missing
entries use the default alphabet symbol. Time is exponential in the `p`-th power of the graph
measure, with polynomial overhead in the graph encoding length. By default the domain is the
well-formed graphs and the measure counts listed edges. -/
@[expose] def ApproximatesMaxTwoCSPOverInPowerExpTime {α : Type} [Fintype α] [Inhabited α]
    (alphabet : α ↪ List Bool) (ρ ε p : ℝ)
    (measure : Graph (α → α → Bool) → ℕ := fun g => g.edges.length)
    (domain : Set (Graph (α → α → Bool)) := {g | g.WellFormed}) :
    Prop :=
  SearchesWithErrorInPowerExpTime domain
    (fun g (labels : List α) => ρ * (1 - (g.toGraph id).unsatVal) ≤
      1 - (g.toGraph id).unsatFrac (fun v => labels.getD v default))
    (Graph.encoding encConstraintTable) (encList alphabet) ε measure p

/-- The eight-label approximation predicate, with missing entries interpreted as all-false. -/
abbrev ApproximatesMaxTwoCSPInPowerExpTime (ρ ε p : ℝ)
    (measure : Graph ((Fin 3 → Bool) → (Fin 3 → Bool) → Bool) → ℕ := fun g => g.edges.length) :
    Prop :=
  ApproximatesMaxTwoCSPOverInPowerExpTime (encPi encBool : (Fin 3 → Bool) ↪ List Bool) ρ ε p measure

private def passesCutoff {α : Type} [Inhabited α] (num den : ℕ)
    (x : Graph (α → α → Bool) × List α) : Bool :=
  decide (den * (x.1.edges.countP fun e =>
    !e.constraint (x.2.getD e.src default) (x.2.getD e.dst default)) ≤
    num * x.1.edges.length)

private example : passesCutoff (α := Label) 1 2 (⟨0, []⟩, []) = true := by decide

private example :
    passesCutoff (α := Label) 1 2 (⟨1, [⟨0, 0, fun a _ => a 0⟩]⟩, [fun _ => true]) = true ∧
      passesCutoff (α := Label) 1 2 (⟨1, [⟨0, 0, fun a _ => a 0⟩]⟩, []) = false := by decide

private theorem computableInPolyTime_passesCutoff {α : Type} [Fintype α] [Inhabited α]
    (alphabet : α ↪ List Bool) (num den : ℕ) :
    ComputableInPolyTime (passesCutoff num den)
      (encProd (Graph.encoding encConstraintTable) (encList alphabet)) encBool := by
  have hEval := Graph.isPolyTime_constraintTableEval alphabet
  polytime [passesCutoff]

/-- A score test for one approximation output solves the gap problem when the retained
fraction exceeds soundness. It preserves the graph measure and the seed and error bounds. -/
theorem ApproximatesMaxTwoCSPOverInPowerExpTime.solves_gap
    {α : Type} [Fintype α] [Inhabited α] {alphabet : α ↪ List Bool}
    {ρ s p : ℝ} {E : ErrorModel} {measure : Graph (α → α → Bool) → ℕ}
    {domain : Set (Graph (α → α → Bool))}
    (h : ApproximatesMaxTwoCSPOverInPowerExpTime alphabet ρ E.yesErr p measure domain)
    (hs : s < 1) (hgap : s < ρ) :
    SolvesWithErrorInPowerExpTime ((GapTwoCSP α s).restrict domain)
      (Graph.encoding encConstraintTable) E measure p := by
  obtain ⟨num, den, hden, hlo, hhi⟩ :=
    exists_nat_div_nat_btwn (sub_pos.mpr hs) (show 1 - ρ < 1 - s by linarith)
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  refine SearchesWithErrorInPowerExpTime.solvesWithError h (fun _ hg => hg.2)
    (computableInPolyTime_passesCutoff alphabet num den) ?_ ?_
  · intro g hg labels hgood
    have hzero := (g.toGraph id).unsatVal_eq_zero_iff.mpr (mem_yes_GapTwoCSP.mp hg.1)
    by_cases hm : g.edges.length = 0
    · simp [passesCutoff, List.length_eq_zero_iff.mp hm]
    have hmR : (0 : ℝ) < g.edges.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp only [hzero, sub_zero, mul_one, Graph.unsatFrac_toGraph, id_eq] at hgood
    refine decide_eq_true ?_
    apply Nat.cast_le (α := ℝ).mp
    push_cast
    have hfrac := (div_le_iff₀ hmR).mp (le_sub_comm.mp hgood)
    have hthreshold := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hdenR).mp hlo).le hmR.le
    nlinarith [mul_le_mul_of_nonneg_left hfrac hdenR.le]
  · intro g hg labels
    have hfrac := ((mem_no_GapTwoCSP hs).mp hg.1).trans
      ((g.toGraph id).unsatVal_le (fun v => labels.getD v default))
    simp only [Graph.unsatFrac_toGraph, id_eq] at hfrac
    have hm : g.edges.length ≠ 0 := fun hm => by
      simp only [hm, Nat.cast_zero, div_zero] at hfrac
      linarith
    have hmR : (0 : ℝ) < g.edges.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hcount := (le_div_iff₀ hmR).mp hfrac
    refine decide_eq_false fun hpass => ?_
    have hpassR := Nat.cast_le (α := ℝ).mpr hpass
    push_cast at hpassR
    have hthreshold := mul_lt_mul_of_pos_right ((div_lt_iff₀ hdenR).mp hhi) hmR
    nlinarith [mul_le_mul_of_nonneg_left hcount hdenR.le]

/-- Under SH and randomized SH, respectively, a deterministic or bounded-error algorithm cannot
return an eight-label assignment retaining more than `1 - 1 / (9 * 2 ^ 77)` of the optimum
in exponential time with subunit positive exponent power in the number of listed edges. -/
theorem maxTwoCSP_eightLabels_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (9 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxTwoCSPInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesMaxTwoCSPInPowerExpTime ρ (1 / 3) p) := by
  have hs : (1 - 1 / (9 * 2 ^ 77) : ℝ) < 1 := by norm_num
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_eightLabels_power_lower_bounds le_rfl hs hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hs hρ),
    fun hrSH h => hrand hrSH (h.solves_gap (E := ErrorModel.bounded) hs hρ)⟩

/-- The approximation search lower bound also holds with the number of declared vertices as the
exponent parameter, with a polynomial factor in the graph encoding length. -/
theorem maxTwoCSP_eightLabels_vertexCount_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (9 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesMaxTwoCSPInPowerExpTime ρ 0 p Graph.vertices) ∧
    (rSH → ¬ApproximatesMaxTwoCSPInPowerExpTime ρ (1 / 3) p Graph.vertices) := by
  have hs : (1 - 1 / (9 * 2 ^ 77) : ℝ) < 1 := by norm_num
  obtain ⟨hdet, hrand⟩ := gapTwoCSP_eightLabels_vertexCount_power_lower_bounds le_rfl hs hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap (E := ErrorModel.deterministic) hs hρ),
    fun hrSH h => hrand hrSH (h.solves_gap (E := ErrorModel.bounded) hs hρ)⟩

end Cslib.Complexity
