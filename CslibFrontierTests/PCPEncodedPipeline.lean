/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SAT.Relation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.PCP.Completeness
import CslibFrontier.Computability.PCP.Encoded.Amplification
import CslibFrontier.Computability.PCP.Encoded.Amplification.Arithmetic
import CslibFrontier.Computability.PCP.Encoded.Amplification.Iteration
import CslibFrontier.Computability.PCP.Encoded.GapTheorem
import CslibFrontier.Computability.PCP.Encoded.Iteration
import CslibFrontier.Computability.PCP.Encoded.ThreeSAT
import CslibFrontier.Computability.PCP.Encoded.Verifier.Reduction
import CslibFrontier.Computability.PCP.Encoded.Witness
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.FinEnum

/-!
# Encoded PCP pipeline tests (3SAT, verifier, iteration, amplification, gap, and witness)

Executable checks, boundary cases, non-vacuous instantiations, and `fun_prop`/`polytime`
certificate tests for the end-to-end Dinur encoded PCP pipeline.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPEncodedPipeline

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded
open Cslib.PCP.HadamardTester Turing.MultiTapeTM
open Cslib.PCP.ConstraintGraph.Amplification.Arithmetic

/-! ### Compact 3SAT encoding -/

private def largeName : ℕ := 2 ^ 100

example : CNF.compact [[(largeName, true)], [(largeName, false)]] = [[(0, true)], [(0, false)]] ∧
    CNF.compact [[(5, true), (2, false)], [(5, false), (7, true)]] =
      [[(0, true), (1, false)], [(0, false), (3, true)]] ∧
    (Graph.ofCompactCNF [[(largeName, true)]]).vertices = 4 ∧
    (Graph.ofCompactCNF [[(largeName, true)]]).edges.length = 3 ∧
    (Graph.ofCompactCNF [[(largeName, true)]]).isWellFormed = true ∧
    (Graph.ofCompactCNF ([[]] : CNF ℕ)).edges.length = 3 ∧
    (Graph.ofCNF 1 [[(100, true)]]).isWellFormed = false := by decide

private def bit3Labels : List (Fin 3 → Bool) :=
  (List.finRange 8).map fun i j => i.val.testBit j.val

private def cnfTables (φ : CNF ℕ) : List (List Bool) :=
  (Graph.ofCompactCNF φ).edges.map fun e =>
    bit3Labels.flatMap fun a => bit3Labels.map fun b => e.constraint a b

example : (∀ a : Fin 3 → Bool, a ∈ bit3Labels) ∧ bit3Labels.Nodup ∧
    (cnfTables [[(largeName, true)]]).map List.length = [64, 64, 64] ∧
    (cnfTables [[(largeName, true)]]).map (fun row => row.count true) = [16, 32, 32] ∧
    (cnfTables [[(largeName, true), (largeName, false)]]).map (fun row => row.count true) =
      [24, 24, 48] ∧
    (cnfTables ([[]] : CNF ℕ)).map (fun row => row.count true) = [0, 0, 0] := by decide

example (algorithm : List Bool → CNF ℕ)
    (h : ComputableInPolyTime algorithm encBits
      (encList (encList (encProd encNat encBool)))) :
    ComputableInPolyTime (fun word => Graph.ofCompactCNF (algorithm word)) encBits
      (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear h; polytime)
  polytime

/-! ### Edge verifier, padding, repetition, and PCP membership -/

private def decodeBit (bits : Fin 1 → Bool) : Bool := bits 0
private def encodeBit (bit : Bool) : Fin 1 → Bool := fun _ => bit
private def evalConst (constraint _ _ : Bool) : Bool := constraint
private def loopGraph (constraint : Bool) : Graph Bool := ⟨1, [⟨0, 0, constraint⟩]⟩
private def mixedGraph : Graph Bool := ⟨1, [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 0, true⟩]⟩
private def edgeCheck := Graph.edgeVerifier 1 decodeBit evalConst
private def repeatCheck := Graph.repeatedEdgeVerifier 1 3 decodeBit evalConst

example : (loopGraph false).sampleEdge [] = some ⟨0, 0, false⟩ ∧
    mixedGraph.sampleEdge [true, true] = none ∧
    mixedGraph.sampleEdge (List.replicate 16 true) = none ∧
    edgeCheck.coins mixedGraph = 2 ∧
    edgeCheck.queries (mixedGraph, [false, false]) = [0, 0] ∧
    edgeCheck.accepts mixedGraph [] [false, false] = false ∧
    edgeCheck.accepts mixedGraph [] [true, true] = true ∧
    edgeCheck.accepts mixedGraph [] (List.replicate 16 true) = true ∧
    edgeCheck.accepts (⟨0, []⟩ : Graph Bool) [] [] = true ∧
    repeatCheck.queries (mixedGraph, [false, false, true, false, true, true]) =
      [0, 0, 0, 0, 0, 0] ∧
    repeatCheck.accepts mixedGraph [] [true, false, true, true, false, false] = false ∧
    repeatCheck.accepts mixedGraph [] [true, false, true, true, false, true] = true ∧
    acceptCount (fun p => edgeCheck.accepts p.1 [] p.2) mixedGraph 2 = 3 ∧
    acceptCount (fun p => repeatCheck.accepts p.1 [] p.2) mixedGraph 6 = 27 ∧
    (Graph.repeatedEdgeVerifier 0 2 (fun _ => ()) (fun c (_ _ : Unit) => c)).queries
      (loopGraph false, []) = [] ∧
    (Graph.repeatedEdgeVerifier 0 2 (fun _ => ()) (fun c (_ _ : Unit) => c)).accepts
      (loopGraph false) [] [] = false ∧
    (Graph.repeatedEdgeVerifier 1 0 decodeBit evalConst).accepts (loopGraph false) [] [] = true ∧
    Graph.proofOfLabels 1 3 encodeBit (fun n => n == 1) = [false, true, false] ∧
    (Graph.edgeVerifier 1 decodeBit (fun (_ : Unit) a b => a == b)).accepts
      ⟨2, [⟨0, 1, ()⟩]⟩ [false, true] [] = false ∧
    (Graph.edgeVerifier 1 decodeBit (fun (_ : Unit) a b => a == b)).accepts
      ⟨2, [⟨0, 1, ()⟩]⟩ [] [] = true := by decide

example {C α : Type} (enc : C ↪ List Bool) (alphabet : α ↪ List Bool)
    (decoder : (Fin 2 → Bool) → α) (evaluator : C → α → α → Bool)
    (heval : ComputableInPolyTime (fun p : C × α × α => evaluator p.1 p.2.1 p.2.2)
      (encProd enc (encProd alphabet alphabet)) encBool) :
    ComputableInPolyTime
      (fun p : Edge C × List Bool => p.1.proofVerdict 2 decoder evaluator p.2)
      (encProd (Edge.encoding enc) encBits) encBool := by
  fail_if_success solve | clear heval; fun_prop
  fun_prop

example : ({true} : Set Bool) ∈ PCP (fun n => Nat.log 2 n + 1) (fun _ => 1) encBool := by
  have hfalse : ((loopGraph false).toGraph evalConst).unsatVal = 1 := by
    have hnot : ¬ ((loopGraph false).toGraph evalConst).Satisfiable := by
      rintro ⟨σ, hσ⟩
      exact Bool.false_ne_true (hσ ⟨0, by decide⟩)
    apply le_antisymm (ConstraintGraph.unsatVal_le_one _)
    simpa [loopGraph] using ((loopGraph false).toGraph evalConst).inv_card_le_unsatVal hnot
  apply Graph.mem_PCP_of_gapReduction (graph := loopGraph) 1 encodeBit decodeBit (fun _ => rfl)
    (alphabet := encBool) (enc := encBool) (eval := evalConst)
    (.of_finite _) (.of_finite _) (fun _ => by simp [Graph.WellFormed, loopGraph])
    (gap := 1) ?_ (by norm_num) ?_
  · intro bit hbit
    have hbit : bit = true := hbit
    subst bit
    exact ⟨fun _ => false, fun i => by
      simp [loopGraph, Graph.toGraph, ConstraintGraph.Satisfies, evalConst]⟩
  · intro bit hbit
    cases bit
    · exact hfalse.ge
    · exact (hbit (by simp)).elim

/-! ### Logarithmic iteration and complete finite enumeration -/

private def doubleEdges (g : Graph Bool) : Graph Bool := ⟨g.vertices, g.edges ++ g.edges⟩

private def iterGraph : Graph Bool :=
  ⟨2, [⟨0, 1, true⟩, ⟨1, 1, false⟩, ⟨0, 1, false⟩]⟩

example : (doubleEdges^[Nat.clog 2 iterGraph.edges.length] iterGraph).edges.length = 12 ∧
    (doubleEdges^[Nat.clog 2 iterGraph.edges.length] iterGraph).isWellFormed = true ∧
    (doubleEdges^[Nat.clog 2 (Graph.mk 5 ([] : List (Edge Bool))).edges.length]
      ⟨5, []⟩).vertices = 5 ∧
    (FinEnum.toList (Graph.PowerLabel Unit 1 2)).length = 8 ∧
    (FinEnum.toList Query).length = 17 := by decide

-- Zero growth factors must still charge the initial state even when the count is positive.
example : (Graph.encoding encBool iterGraph).length ≤ Graph.iterationSize 0 1 2 iterGraph :=
  Graph.iterate_length_encoding_le (step := fun _ => ⟨0, []⟩)
    (valid := Graph.WellFormed) 0 1 (by intros; simp [Graph.WellFormed]) (fun _ h => h)
    (by intros; simp) (by intros; simp) (by simp [Graph.WellFormed]) (show 0 ≤ 2 by decide)

example (g : Graph Bool) :
    (g.amplify (fun c (_ _ : Unit) => c) false (fun p : ℕ × (ℕ × Unit) => p.2) 1 2).edges.length =
      131941395333120 * g.edges.length := by
  have hfactor : Graph.amplifyEdgeFactor Unit Unit 1 2 = 131941395333120 := by
    have hbool : Nat.card Bool = 2 := Fintype.card_eq_nat_card.symm.trans Fintype.card_bool
    have hpower : Nat.card (Graph.PowerLabel Unit 1 2) = 8 := by
      rw [← Fintype.card_eq_nat_card, RegularConstraintGraph.card_label_power,
        ConstraintGraph.card_label_preprocess, Fintype.card_unique]
      norm_num
    simp only [Graph.amplifyEdgeFactor, hpower, Nat.card_prod, Nat.card_fun,
      Nat.card_fin, ConstraintGraph.PreprocessLabel, Nat.card_sum, Nat.card_unique, hbool,
      Graph.PowerAlphabet]
    norm_num
  rw [Graph.length_edges_amplify, hfactor]

section PolyTimeInference

local notation "Alphabet" => (Bool × (Fin 6 → Bool))
local notation "Constraint" => (Alphabet → Alphabet → Bool)

variable {D Input : Type} [FinEnum D]
  {input : Input ↪ List Bool} {label : D ↪ List Bool} {graph : Input → Graph Constraint}
  (hgraph : ComputableInPolyTime graph input (Graph.encoding (encPi (encPi encBool))))
  (hwellFormed : ∀ x, (graph x).WellFormed)
  (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
  (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
    (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
  (hcost : ComputableInPolyTime rotate
    (encProd encUnary (encProd encUnary label)) (encProd encUnary label))
  (fallback : Constraint) (T q : ℕ) [NeZero q]

example : ComputableInPolyTime
    (fun x => Graph.amplifyIter fallback rotate T q
      (Nat.clog 2 (graph x).edges.length) (graph x))
    input (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear hcost; fun_prop)
  fail_if_success (clear hgraph; fun_prop)
  fun_prop

example : ComputableInPolyTime (fun x => (graph x).arithmeticAmplify)
    input (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear hgraph; fun_prop)
  fail_if_success (clear hwellFormed; fun_prop)
  fun_prop

end PolyTimeInference

/-! ### Arithmetic amplification and gap-theorem non-vacuity -/

private abbrev AmpConstraint := (Bool × (Fin 6 → Bool)) → (Bool × (Fin 6 → Bool)) → Bool

private def emptyAmpGraph : Graph AmpConstraint := ⟨0, []⟩
private def rejectingAmpEdge : Graph AmpConstraint := ⟨1, [⟨0, 0, fun _ _ => false⟩]⟩
private def rejectingAmpPair : Graph AmpConstraint :=
  ⟨1, [⟨0, 0, fun _ _ => false⟩, ⟨0, 0, fun _ _ => false⟩]⟩

private theorem rejectingAmpEdge_unsat : ¬ (rejectingAmpEdge.toGraph id).Satisfiable := by
  rintro ⟨σ, hσ⟩
  exact Bool.false_ne_true (hσ ⟨0, by decide⟩)

example : emptyAmpGraph.arithmeticAmplify = emptyAmpGraph ∧
    rejectingAmpEdge.arithmeticAmplify = rejectingAmpEdge := by
  unfold Graph.arithmeticAmplify Graph.amplifyIter
  exact ⟨rfl, rfl⟩

example : ∃ g : Graph AmpConstraint, g.WellFormed ∧ gap ≤ (g.toGraph id).unsatVal ∧
    g.edges.length ≤ rejectingAmpPair.edges.length ∧
    g.vertices + g.edges.length ≤ rejectingAmpPair.vertices + rejectingAmpPair.edges.length := by
  have hg : rejectingAmpPair.WellFormed := by
    intro edge hedge
    simp only [rejectingAmpPair, List.mem_cons, List.not_mem_nil, or_false, or_self] at hedge
    subst edge
    exact ⟨by decide, by decide⟩
  have hunsat : ¬ (rejectingAmpPair.toGraph id).Satisfiable := by
    rintro ⟨σ, hσ⟩
    exact Bool.false_ne_true (hσ ⟨0, by decide⟩)
  obtain ⟨f, a, -, -, hgap, hwf, hsize, htotal⟩ :=
    Graph.exists_arithmeticAmplification_of_gap_budget
      (input := encBool) (graph := fun _ => rejectingAmpPair) (budget := fun _ => 1)
      (.const _) (fun _ => hg) (.const _)
  refine ⟨f true, hwf true, hgap true ?_, ?_, ?_⟩
  · have hv : (1 : ℝ) ≤ 2 * (rejectingAmpPair.toGraph id).unsatVal := by
      simpa [rejectingAmpPair] using
        (rejectingAmpPair.toGraph id).one_le_card_mul_unsatVal hunsat
    have hh : gap ≤ (1 : ℝ) / 2 := by norm_num [gap]
    simpa only [Nat.cast_one, one_mul] using (show gap ≤ (rejectingAmpPair.toGraph id).unsatVal by
      linarith)
  · simpa only [Nat.clog_one_right, pow_zero, one_mul] using hsize true
  · simpa only [Nat.clog_one_right, pow_zero, one_mul] using htotal true

example : ∃ φ ψ : CNF ℕ,
    φ ∈ (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes ∧
    ψ ∈ (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no := by
  let graph (x : Bool) := if x then emptyAmpGraph else rejectingAmpEdge
  have hgraph : ComputableInPolyTime graph encBool (Graph.encoding (encPi (encPi encBool))) :=
    ComputableInPolyTime.ite' (encC := encBool) .id' (.const _) (.const _)
  have hwell : ∀ x, (graph x).WellFormed := by
    intro x edge hedge
    cases x with
    | false =>
      have he : edge = ⟨0, 0, fun _ _ => false⟩ := by
        simpa [graph, rejectingAmpEdge] using hedge
      subst edge
      exact ⟨by decide, by decide⟩
    | true => simp [graph, emptyAmpGraph] at hedge
  have hlen : ∀ x, (graph x).edges.length ≤ 1 := by
    intro x; cases x <;> decide
  obtain ⟨f, -, -, -, hyes, hno, -⟩ :=
    exists_nearLinear_clause_reduction_GapThreeSAT_of_initial_graph
      (Q := .ofSet {true}) (size := fun _ => 0) (A := 1) (B := 1) (a := 0) (b := 1)
      hgraph hwell (.const _) (fun x => by simpa using hlen x)
      (fun x hx => by
        have hx' : x = true := hx
        subst x
        exact ⟨fun _ => (false, fun _ => false), fun i => Fin.elim0 i⟩)
      (fun x hx => by
        cases x with
        | true => exact (hx rfl).elim
        | false =>
          simpa [graph, rejectingAmpEdge] using
            (rejectingAmpEdge.toGraph id).one_le_card_mul_unsatVal rejectingAmpEdge_unsat)
  exact ⟨f true, f false, hyes rfl, hno (by decide : false ≠ true)⟩

-- Gap-theorem clients across wide clauses and captured formula transformers.
example {V Input : Type} [DecidableEq V] {enc : V ↪ List Bool}
    {input : Input ↪ List Bool} {formula : Input → CNF V}
    (hformula : ComputableInPolyTime formula input
      (encList (encList (encProd enc encBool)))) :
    ComputableInPolyTime (fun x => let φ := formula x; gapGraph (φ ++ φ)) input
      (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear hformula; polytime)
  polytime

example : gap ≤ ((gapGraph
    ([[(2 ^ 100, true), (2 ^ 100, true), (2 ^ 100, true), (2 ^ 100, true)],
      [(2 ^ 100, false)]] : CNF ℕ)).toGraph id).unsatVal := by
  apply gap_le_unsatVal_gapGraph
  rintro ⟨σ, hσ⟩
  cases σ (2 ^ 100) <;> simp at hσ

/-! ### Constructive PCP witness compilation -/

private def sampleCNF : CNF ℕ := [[(0, true), (1, false)], [(1, true)]]

example : (ofCompactCNFLabels sampleCNF [true, true, true]).length =
      (Graph.ofCompactCNF sampleCNF.to3CNF).vertices ∧
    (Graph.ofCompactCNF sampleCNF.to3CNF).edges.all (fun edge =>
      edge.constraint
        ((ofCompactCNFLabels sampleCNF [true, true, true]).getD edge.src (fun _ => false))
        ((ofCompactCNFLabels sampleCNF [true, true, true]).getD edge.dst (fun _ => false))) =
      true ∧
    (Graph.ofCompactCNF sampleCNF.to3CNF).edges.all (fun edge =>
      edge.constraint
        ((ofCompactCNFLabels sampleCNF [false, false, false]).getD edge.src (fun _ => false))
        ((ofCompactCNFLabels sampleCNF [false, false, false]).getD edge.dst (fun _ => false))) =
      false := by decide

private def boolEqGraph : Graph (Bool → Bool → Bool) where
  vertices := 1
  edges := [{ src := 0, dst := 0, constraint := (· == ·) }]

example : (Graph.powerPreprocessLabels (C := Bool → Bool → Bool) (α := Bool) (D := Fin 1)
      (· == ·) false (fun p : ℕ × ℕ × Fin 1 => (p.2.1, p.2.2)) 1 boolEqGraph [true]).length = 2 ∧
    Graph.proofOfLabelList (fun (f : Fin 3 → Bool) i => f i)
      [fun _ => true, fun i => decide (i.val = 1)] = [true, true, true, false, true, false] := by
  decide

private noncomputable def headTrueRel : NPRelation encBits where
  certLength := 1
  verifier := fun (x, w) => x.headD false && w.headD false
  computableInPolyTime_verifier := by fun_prop

example :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool),
      V.PolyTime encBits ∧
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      V.tableVerifier ([true], compile ([true], [true])) = true ∧
      (∀ table, V.tableVerifier ([false], table) = false) := by
  obtain ⟨V, compile, _, _, hV, hpcp, hcompile, hacc⟩ :=
    exists_pcpVerifier_of_npRelation encBits headTrueRel
  have hwit : headTrueRel.IsWitness [true] [true] := by simp [headTrueRel, NPRelation.IsWitness]
  refine ⟨V, compile, hV, hcompile, hacc [true] [true] hwit, fun table => ?_⟩
  by_contra htrue
  have hmem : [false] ∈ headTrueRel.language :=
    (hpcp.mem_iff_exists_tableVerifier [false]).mpr ⟨table, by simpa using htrue⟩
  rcases hmem with ⟨w, _, hver⟩
  simp [headTrueRel] at hver

end CslibFrontierTests.PCPEncodedPipeline
