/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Graph.Clique
import CslibFrontier.Logics.Propositional.PseudoBoolean.Graph.SubgraphIso
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Graph.Clique
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Graph.SubgraphIso
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Tests for VeriPB clique, subgraph isomorphism, and Glasgow solver proofs -/

set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBClique.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBClique

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Graph

/-! ### DIMACS graphs -/

/-- The 5-cycle `1 - 2 - 3 - 4 - 5 - 1`. -/
def c5Text : String := "c the 5-cycle\np edge 5 5\ne 1 2\ne 2 3\ne 3 4\ne 4 5\ne 5 1\n"

/-- The 5-cycle as read: the vertex `u` of the file is `u - 1`. -/
def c5 : DimacsGraph := ⟨5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]⟩

/-- A triangle `1 2 3` with the pendant vertex `4` on `3`. -/
def k3pText : String := "p edge 4 4\ne 1 2\ne 2 3\ne 1 3\ne 3 4\n"

/-- The graph with no vertices. -/
def emptyText : String := "p edge 0 0\n"

-- An edge is adjacent in both directions, a loop is dropped, and a non-edge is not adjacent.
example : c5.graph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ c5.graph.Adj ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    ¬ c5.graph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  decide
example : ¬ (⟨3, [(0, 0)]⟩ : DimacsGraph).graph.Adj 0 0 := by decide
example : (⟨3, [(1, 0)]⟩ : DimacsGraph).graph.Adj 0 1 := by simp

/-! ### The encoding and its correctness -/

-- The 5-cycle read from DIMACS has the same constraints as Mathlib's: its five non-edges.
example : (encodeClique c5.graph).constraints =
    (encodeClique (SimpleGraph.cycleGraph 5)).constraints := by
  decide +kernel
example : (encodeClique c5.graph).constraints.length = 5 := by decide +kernel
example : (encodeClique c5.graph).objective = some (cliqueObjective 5) := rfl
-- The empty graph has no constraints, and the objective `0`.
example : (encodeClique (⊥ : SimpleGraph (Fin 0))).constraints = [] := by decide +kernel
example : cliqueObjective 0 = ⟨[], 0⟩ := rfl

/-- The assignment choosing the vertices `0` and `1` of the 5-cycle. -/
def σ01 (v : ℕ) : Bool := v < 2

example : chosen 5 σ01 = {0, 1} := by decide

-- It satisfies the encoding, so `{0, 1}` is a clique; its objective value is `5 - 2`.
example : c5.graph.IsClique (chosen 5 σ01 : Set (Fin 5)) :=
  (forall_holds_cliqueConstraints_iff _ σ01).1 (by decide +kernel)
example : (cliqueObjective 5).eval σ01 = 3 := by rw [eval_cliqueObjective]; decide
example : ∃ σ, chosen 5 σ = {1, 3} := exists_chosen_eq _

/-! ### Bounds from conclusions -/

-- `BOUNDS 3 : q 4` on 5 vertices: some clique has `1` vertex, none has more than `2`.
example : convConcl 5 (.bounds (some 3) 0 (some 4) none) = some (1, 2) := rfl
-- `INF` as the upper bound of the objective gives no clique, `INF` as the lower bound gives `0`.
example : convConcl 5 (.bounds (some 3) 0 none none) = some (0, 2) := rfl
example : convConcl 5 (.bounds none 0 none none) = some (0, 0) := rfl
-- A lower bound `lb ≤ 0` gives the trivial bound `u = n`.
example : convConcl 5 (.bounds (some (-2)) 0 (some 1) none) = some (4, 5) := rfl
example : convConcl 5 (.bounds (some 0) 0 (some 5) none) = some (0, 5) := rfl
-- The empty graph, and conclusions other than `BOUNDS`.
example : convConcl 0 (.bounds (some 0) 0 (some 0) none) = some (0, 0) := rfl
example : convConcl 5 (.unsat 0) = none := rfl
example : convConcl 5 .noClaim = none := rfl

/-! ### The end-to-end theorems -/

example {pbp : String} (h : checkCliqueGraph (SimpleGraph.cycleGraph 5) pbp = some (2, 2)) :
    (SimpleGraph.cycleGraph 5).cliqueNum = 2 :=
  cliqueNum_eq_of_checkCliqueGraph h

example {pbp : String} (h : checkClique c5Text pbp = some (1, 2)) :
    ∃ g, parseDIMACSGraph c5Text = some g ∧
      (∀ s : Finset (Fin g.n), g.graph.IsClique (s : Set (Fin g.n)) → s.card ≤ 2) ∧
      ∃ s : Finset (Fin g.n), g.graph.IsClique (s : Set (Fin g.n)) ∧ 1 ≤ s.card :=
  clique_bounds_of_checkClique h

example {pbp : String} (h : checkClique k3pText pbp = some (3, 3)) :
    ∃ g, parseDIMACSGraph k3pText = some g ∧ g.graph.cliqueNum = 3 :=
  cliqueNum_eq_of_checkClique h

end CslibFrontierTests.Logics.Propositional.VeriPBClique
end

/-! ## Logics/Propositional/VeriPBCliqueDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBClique

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text Cslib.Logic.PL.VeriPB.Graph

/-! ### The DIMACS graph reader -/

example : parseDIMACSGraph c5Text = some c5 := by decide +kernel

-- Comments, blank lines, `p col`, a loop and a repeated edge (in the other direction), with
-- matching declared edge count `3`.
example : parseDIMACSGraph "c x\n\np col 3 3\nc y\ne 1 1\ne 1 2\n\ne 2 1\n" =
    some ⟨3, [(0, 0), (0, 1), (1, 0)]⟩ := by decide +kernel
-- A graph may have no edges, or no vertices, when the header declares `0` edges.
example : parseDIMACSGraph "p edge 2 0" = some ⟨2, []⟩ := by decide +kernel
example : parseDIMACSGraph emptyText = some ⟨0, []⟩ := by decide +kernel

-- Rejected: mismatched header edge count (too few or too many edges), vertices `0` and `n + 1`,
-- no header, an edge before the header, a second header, a malformed edge line and a malformed
-- header.
example : parseDIMACSGraph "p edge 3 50\n" = none := by decide +kernel
example : parseDIMACSGraph "p edge 2 7" = none := by decide +kernel
example : parseDIMACSGraph "p edge 3 0\ne 1 2\ne 2 3\n" = none := by decide +kernel
example : parseDIMACSGraph "p edge 3 1\ne 1 2\ne 2 3\n" = none := by decide +kernel
example : parseDIMACSGraph "c x\n\np col 3 9\nc y\ne 1 1\ne 1 2\n\ne 2 1\n" = none := by
  decide +kernel
example : parseDIMACSGraph "p edge 3 1\ne 0 1\n" = none := by decide +kernel
example : parseDIMACSGraph "p edge 3 1\ne 1 4\n" = none := by decide +kernel
example : parseDIMACSGraph "c only a comment\n" = none := by decide +kernel
example : parseDIMACSGraph "e 1 2\np edge 3 1\n" = none := by decide +kernel
example : parseDIMACSGraph "p edge 3 1\np edge 3 1\n" = none := by decide +kernel
example : parseDIMACSGraph "p edge 3 1\ne 1 2 3\n" = none := by decide +kernel
example : parseDIMACSGraph "p cnf 3 1\n" = none := by decide +kernel

section
set_option linter.hashCommand false

-- Compiled runtime checks for `parseDIMACSGraph` on valid and edge-count-mismatched inputs.
#guard parseDIMACSGraph c5Text == some c5
#guard parseDIMACSGraph "c x\n\np col 3 3\nc y\ne 1 1\ne 1 2\n\ne 2 1\n" ==
  some ⟨3, [(0, 0), (0, 1), (1, 0)]⟩
#guard parseDIMACSGraph "p edge 2 0" == some ⟨2, []⟩
#guard parseDIMACSGraph emptyText == some ⟨0, []⟩
#guard parseDIMACSGraph "p edge 3 50\n" == none
#guard parseDIMACSGraph "p edge 2 7" == none
#guard parseDIMACSGraph "p edge 3 0\ne 1 2\ne 2 3\n" == none
#guard parseDIMACSGraph "p edge 3 1\ne 1 2\ne 2 3\n" == none
#guard parseDIMACSGraph "c x\n\np col 3 9\nc y\ne 1 1\ne 1 2\n\ne 2 1\n" == none

end

/-! ### The encoding -/

-- The non-edges of the 5-cycle, in CakePB's order, and the objective `∑ᵥ -xᵥ + 5`.
example : printOPB (encodeClique (SimpleGraph.cycleGraph 5)) = "* #variable= 5 #constraint= 5 \n\
    min: -1 x1 -1 x2 -1 x3 -1 x4 -1 x5 5 ; \n1 ~x1 1 ~x3 >= 1 ; \n1 ~x1 1 ~x4 >= 1 ; \n\
    1 ~x2 1 ~x4 >= 1 ; \n1 ~x2 1 ~x5 >= 1 ; \n1 ~x3 1 ~x5 >= 1 ; \n" := by
  decide +kernel

-- The empty graph: no variables, no constraints and the objective `0`.
example : printOPB (encodeClique (⊥ : SimpleGraph (Fin 0))) =
    "* #variable= 0 #constraint= 0 \nmin: ; \n" := by
  decide +kernel

-- The 5-cycle read from DIMACS has the same encoding as Mathlib's.
example : encodeClique c5.graph = encodeClique (SimpleGraph.cycleGraph 5) := by decide +kernel

/-! ### Clients -/

/-- **The clique number of the 5-cycle is `2`**: a proof written by hand in the kernel format. -/
def c5Proof : String := "pseudo-Boolean proof version 3.0
f 5;
soli x1 x2 ~x3 ~x4 ~x5;
pol 1 2 + 3 + 4 + 5 + 2 d;
pol 6 7 +;
output NONE;
conclusion BOUNDS 3 : 8 3;
end pseudo-Boolean proof;
"

theorem c5_accepted : checkCliqueGraph (SimpleGraph.cycleGraph 5) c5Proof = some (2, 2) := by
  decide +kernel

/-- **Mathlib's 5-cycle has clique number `2`**, from the acceptance of the proof. -/
example : (SimpleGraph.cycleGraph 5).cliqueNum = 2 := cliqueNum_eq_of_checkCliqueGraph c5_accepted

theorem c5Text_accepted : checkClique c5Text c5Proof = some (2, 2) := by decide +kernel

/-- **End to end from DIMACS text**: the text parses to a graph whose cliques have at most `2`
vertices, one of them `2`. -/
example : ∃ g, parseDIMACSGraph c5Text = some g ∧
    (∀ s : Finset (Fin g.n), g.graph.IsClique (s : Set (Fin g.n)) → s.card ≤ 2) ∧
    ∃ s : Finset (Fin g.n), g.graph.IsClique (s : Set (Fin g.n)) ∧ 2 ≤ s.card :=
  clique_bounds_of_checkClique c5Text_accepted

/-- **The clique number of `k3pText` is `3`**: log the triangle; the non-edge constraint
`~x1 + ~x4 ≥ 1` plus the objective-improving constraint `x1 + x2 + x3 + x4 ≥ 4` is the
contradiction `x2 + x3 ≥ 3`. -/
def k3pProof : String := "pseudo-Boolean proof version 3.0
f 2;
soli x1 x2 x3 ~x4;
pol 1 3 +;
output NONE;
conclusion BOUNDS 1 : 4 1;
end pseudo-Boolean proof;
"

theorem k3p_accepted : checkClique k3pText k3pProof = some (3, 3) := by decide +kernel

example : ∃ g, parseDIMACSGraph k3pText = some g ∧ g.graph.cliqueNum = 3 :=
  cliqueNum_eq_of_checkClique k3p_accepted

-- A proof with another conclusion gives no bounds, and a graph with a mismatched header edge count
-- is rejected even with a valid proof for its edges.
example : checkClique k3pText "pseudo-Boolean proof version 3.0\nf 2;\noutput NONE;\n\
    conclusion NONE;\nend pseudo-Boolean proof;\n" = none := by decide +kernel
example : checkClique "p edge 4 5\ne 1 2\ne 2 3\ne 1 3\ne 3 4\n" k3pProof = none := by
  decide +kernel

section
set_option linter.hashCommand false

#guard checkClique k3pText k3pProof == some (3, 3)
#guard checkClique "p edge 4 5\ne 1 2\ne 2 3\ne 1 3\ne 3 4\n" k3pProof == none

end

/-! ### Boundaries -/

/-- **Distinct bounds on the 5-cycle**: log the clique `{1}`, of objective value `4`, and derive
`∑ ~xᵥ ≥ 3` from the non-edges, without closing the gap. -/
def c5BoundsProof : String := "pseudo-Boolean proof version 3.0
f 5;
soli x1 ~x2 ~x3 ~x4 ~x5;
pol 1 2 + 3 + 4 + 5 + 2 d;
output NONE;
conclusion BOUNDS 3 : 7 4;
end pseudo-Boolean proof;
"

theorem c5Bounds_accepted : checkClique c5Text c5BoundsProof = some (1, 2) := by decide +kernel

example : ∃ g, parseDIMACSGraph c5Text = some g ∧
    (∀ s : Finset (Fin g.n), g.graph.IsClique (s : Set (Fin g.n)) → s.card ≤ 2) ∧
    ∃ s : Finset (Fin g.n), g.graph.IsClique (s : Set (Fin g.n)) ∧ 1 ≤ s.card :=
  clique_bounds_of_checkClique c5Bounds_accepted

/-- **The empty graph has clique number `0`**: log the empty solution, of value `0`; its
objective-improving constraint `0 ≥ 1` is a contradiction. -/
def emptyProof : String := "pseudo-Boolean proof version 3.0
f 0;
soli ;
output NONE;
conclusion BOUNDS 0 : 1 0;
end pseudo-Boolean proof;
"

theorem empty_accepted : checkCliqueGraph (⊥ : SimpleGraph (Fin 0)) emptyProof = some (0, 0) := by
  decide +kernel

example : (⊥ : SimpleGraph (Fin 0)).cliqueNum = 0 := cliqueNum_eq_of_checkCliqueGraph empty_accepted

example : ∃ g, parseDIMACSGraph emptyText = some g ∧ g.graph.cliqueNum = 0 :=
  cliqueNum_eq_of_checkClique (pbp := emptyProof) (by decide +kernel)

end CslibFrontierTests.Logics.Propositional.VeriPBClique
end

/-! ## Logics/Propositional/VeriPBSubgraphIso.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBSubgraphIso

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Graph

/-! ### LAD graphs -/

/-- The path `0 - 1 - 2` as neighbour lists, as `parseLAD "3\n1 1\n2 0 2\n1 1\n"` reads it. -/
abbrev p3 : LADGraph := ⟨3, [[1], [0, 2], [1]]⟩

example : p3.graph.Adj 0 1 ∧ p3.graph.Adj 2 1 ∧ ¬ p3.graph.Adj 0 2 := by decide

-- Lists that are not symmetric give the symmetric closure; the reader rejects them, and for a
-- graph it reads the adjacency is exactly the lists.
example : (⟨2, [[1]]⟩ : LADGraph).graph.Adj 1 0 := by decide
example {s : String} {g : LADGraph} (h : parseLAD s = some g) (u v : Fin g.n)
    (huv : g.graph.Adj u v) : v ∈ g.nbrs.getD u.val [] :=
  (adj_iff_of_parseLAD h u v).1 huv
example {s : String} {g : LADGraph} (h : parseLAD s = some g) (u : Fin g.n) :
    (g.nbrs.getD u.val []).Nodup :=
  nodup_nbrs_of_parseLAD h u

-- `p3` has the same simple graph as Mathlib's path.
example : p3.graph = SimpleGraph.pathGraph 3 := by
  ext u v
  revert u v
  decide

/-! ### The encoding -/

-- The pattern vertex `a` mapped to the target vertex `u` among `3` is the variable `3a + u`.
example : isoVar 3 (1 : Fin 2) (2 : Fin 3) = 5 := rfl

-- `2 + 2` mapping constraints, `3` injectivity constraints and `3 · 2` edge constraints for the
-- two directions of the edge of `K₂` and the three target vertices.
example : (isoConstraints (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 3)).length = 13 := by
  decide

/-- The assignment of the copy `0 ↦ 0`, `1 ↦ 1` of `K₂` in the path: `x₀₀` and `x₁₁`. -/
def copyAsg (i : ℕ) : Bool := i == isoVar 3 (0 : Fin 2) (0 : Fin 3) || i == isoVar 3 (1 : Fin 2) 1

theorem copyAsg_holds :
    ∀ c ∈ isoConstraints (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 3), c.Holds copyAsg := by
  decide

/-- **A copy from a solution**: the assignment solves the encoding, so it is the graph of a copy
of `K₂` in the path, which sends `0` to `0`. -/
example : ∃ f : (⊤ : SimpleGraph (Fin 2)).Copy (SimpleGraph.pathGraph 3), f 0 = 0 := by
  obtain ⟨f, hf⟩ := (forall_holds_isoConstraints_iff _ _ copyAsg).1 copyAsg_holds
  exact ⟨f, by simpa [copyAsg, isoVar] using (hf 0 0).symm⟩

example : (⊤ : SimpleGraph (Fin 2)).IsContained (SimpleGraph.pathGraph 3) :=
  (exists_holds_isoConstraints_iff _ _).1 ⟨copyAsg, copyAsg_holds⟩

-- Conversely, no assignment solves the encoding of the triangle into `K₂`.
example : ¬ ∃ σ : ℕ → Bool,
    ∀ c ∈ isoConstraints (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)), c.Holds σ := by
  rw [exists_holds_isoConstraints_iff]
  rintro ⟨f⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-! ### CakePB's names -/

-- The pattern vertex `1` mapped to the target vertex `2` is named `x1_2`, as by `cake_pb_iso`.
example : isoName 1 2 = "x1_2" := by decide

example : (isoNames 2 3).name (isoVar 3 (1 : Fin 2) (2 : Fin 3)) = "x1_2" := by
  rw [name_isoNames_isoVar]
  decide

open Text in
/-- **A copy from the solution of a `SAT` proof**: the names cover the encoding, so the solution
logged by an accepted proof solves it, and its literal `xa_u` tells whether the copy sends the
pattern vertex `a` to the target vertex `u`. -/
example {p t : ℕ} (P : SimpleGraph (Fin p)) [DecidableRel P.Adj] (T : SimpleGraph (Fin t))
    [DecidableRel T.Adj] {pbp : String} {ρ : List (Literal ℕ)}
    (h : (checkOPBOutput (printOPB ⟨isoConstraints P T, none, none⟩ (isoNames p t)) pbp).map
      (·.1) = some (Conclusion.sat (some ρ))) :
    ∃ f : P.Copy T, ∀ (a : Fin p) (u : Fin t), (ρ.map fun l =>
      ((proofNames (printOPB ⟨isoConstraints P T, none, none⟩ (isoNames p t)) pbp).name l.1,
        l.2)).contains (isoName a u, true) = decide (f a = u) := by
  obtain ⟨f, hf⟩ := (forall_holds_isoConstraints_iff P T _).1
    (holds_of_checkOPB_printOPB_sat (isoNames_covers P T) h)
  refine ⟨f, fun a u => ?_⟩
  have := hf a u
  simp only [name_isoNames_isoVar] at this
  exact this

/-! ### End to end -/

-- `UNSAT` for LAD texts: both parse, and the pattern read has no copy in the target read.
example {pattern target pbp : String} (h : checkSubgraphIso pattern target pbp = some false) :
    ∃ gp gt, parseLAD pattern = some gp ∧ parseLAD target = some gt ∧
      ¬ gp.graph.IsContained gt.graph := by
  obtain ⟨gp, gt, hp, ht, hb⟩ := isContained_iff_of_checkSubgraphIso h
  exact ⟨gp, gt, hp, ht, fun hc => Bool.false_ne_true (hb.1 hc)⟩

-- `SAT` for graphs built in Lean.
example {pbp : String} (h : checkSubgraphIsoGraph (⊤ : SimpleGraph (Fin 2))
    (SimpleGraph.pathGraph 4) pbp = some true) :
    (⊤ : SimpleGraph (Fin 2)).IsContained (SimpleGraph.pathGraph 4) :=
  (isContained_iff_of_checkSubgraphIsoGraph h).2 rfl

-- No proof can certify `SAT` for the triangle in `K₂`.
example (pbp : String) :
    checkSubgraphIsoGraph (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)) pbp ≠ some true :=
  fun h => by
    obtain ⟨f⟩ := (isContained_iff_of_checkSubgraphIsoGraph h).2 rfl
    simpa using Fintype.card_le_of_injective f f.injective

end CslibFrontierTests.Logics.Propositional.VeriPBSubgraphIso
end

/-! ## Logics/Propositional/VeriPBSubgraphIsoDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBSubgraphIsoDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text Cslib.Logic.PL.VeriPB.Graph

/-! ### The LAD reader -/

/-- The edge `K₂`. -/
def k2Text : String := "2\n1 1\n1 0\n"

/-- The path `0 - 1 - 2`. -/
def p3Text : String := "3\n1 1\n2 0 2\n1 1\n"

/-- Two vertices, no edge. -/
def e2Text : String := "2\n0\n0\n"

/-- The triangle. -/
def k3Text : String := "3\n2 1 2\n2 0 2\n2 0 1\n"

example : parseLAD k2Text = some ⟨2, [[1], [0]]⟩ := by decide +kernel
example : parseLAD p3Text = some ⟨3, [[1], [0, 2], [1]]⟩ := by decide +kernel

-- Accepted: no final newline; spaces, tabs and carriage returns; leading zeros; fewer vertex lines
-- than vertices; no vertex at all.
example : parseLAD "2\n1 1\n1 0" = some ⟨2, [[1], [0]]⟩ := by decide +kernel
example : parseLAD "  2 \n\t1  1\r\n1 0\n" = some ⟨2, [[1], [0]]⟩ := by decide +kernel
example : parseLAD "02\n1 01\n1 0\n" = some ⟨2, [[1], [0]]⟩ := by decide +kernel
example : parseLAD "3\n1 1\n1 0\n" = some ⟨3, [[1], [0]]⟩ := by decide +kernel
example : parseLAD "0\n" = some ⟨0, []⟩ := by decide +kernel

-- Rejected: a blank line, in the middle or at the end; neighbours listed in one direction only;
-- a neighbour beyond `n`; more vertex lines than vertices; a wrong count; a header of two
-- numbers; a digit separator; an empty text.
example : parseLAD "2\n1 1\n\n1 0\n" = none := by decide +kernel
example : parseLAD "2\n1 1\n1 0\n\n\n" = none := by decide +kernel
example : parseLAD "2\n1 1\n0\n" = none := by decide +kernel
example : parseLAD "2\n1 2\n1 0\n" = none := by decide +kernel
example : parseLAD "2\n1 1\n1 0\n0\n" = none := by decide +kernel
example : parseLAD "2\n2 1\n1 0\n" = none := by decide +kernel
example : parseLAD "2 0\n1 1\n1 0\n" = none := by decide +kernel
example : parseLAD "2\n1 1_0\n1 0\n" = none := by decide +kernel
example : parseLAD "" = none := by decide +kernel

-- Rejected here, accepted by CakePB: loops and duplicate neighbours in an adjacency list.
example : parseLAD "2\n2 0 1\n1 0\n" = none := by decide +kernel
example : parseLAD "2\n2 1 1\n1 0\n" = none := by decide +kernel
example : parseLAD "2\n5 1 1 1 1 1\n1 0\n" = none := by decide +kernel
example : parseLAD "3\n1 1\n3 0 2 0\n1 1\n" = none := by decide +kernel
example : parseLAD "2\n1 1\n2 0 0\n" = none := by decide +kernel

section
set_option linter.hashCommand false

-- Compiled runtime checks for `parseLAD` on valid and duplicate-neighbour / loop inputs.
#guard parseLAD k2Text == some ⟨2, [[1], [0]]⟩
#guard parseLAD p3Text == some ⟨3, [[1], [0, 2], [1]]⟩
#guard parseLAD "3\n1 1\n1 0\n" == some ⟨3, [[1], [0]]⟩
#guard parseLAD "0\n" == some ⟨0, []⟩
#guard parseLAD "2\n2 1 1\n1 0\n" == none
#guard parseLAD "2\n5 1 1 1 1 1\n1 0\n" == none
#guard parseLAD "3\n1 1\n3 0 2 0\n1 1\n" == none
#guard parseLAD "2\n1 1\n2 0 0\n" == none
#guard parseLAD "2\n2 0 1\n1 0\n" == none

end

/-! ### The encoding -/

-- `K₂` into the path `0 - 1 - 2`, in CakePB's order.
example : printOPB ⟨isoConstraints (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 3), none,
    none⟩ (isoNames 2 3) = "* #variable= 6 #constraint= 13 \n\
    1 x0_0 1 x0_1 1 x0_2 >= 1 ; \n1 x1_0 1 x1_1 1 x1_2 >= 1 ; \n\
    1 ~x0_0 1 ~x0_1 1 ~x0_2 >= 2 ; \n1 ~x1_0 1 ~x1_1 1 ~x1_2 >= 2 ; \n\
    1 ~x0_0 1 ~x1_0 >= 1 ; \n1 ~x0_1 1 ~x1_1 >= 1 ; \n1 ~x0_2 1 ~x1_2 >= 1 ; \n\
    1 ~x0_0 1 x1_1 >= 1 ; \n1 ~x1_0 1 x0_1 >= 1 ; \n\
    1 ~x0_1 1 x1_0 1 x1_2 >= 1 ; \n1 ~x1_1 1 x0_0 1 x0_2 >= 1 ; \n\
    1 ~x0_2 1 x1_1 >= 1 ; \n1 ~x1_2 1 x0_1 >= 1 ; \n" := by
  decide +kernel

-- The graphs read from LAD have the encodings of Mathlib's.
example : (parseLAD k2Text).map (fun gp => (parseLAD p3Text).map fun gt =>
    isoConstraints gp.graph gt.graph) =
    some (some (isoConstraints (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 3))) := by
  decide +kernel

/-! ### Clients -/

/-- **`K₂` has a copy in the path**: the assignment of the copy `0 ↦ 0`, `1 ↦ 1`. -/
def k2p3Proof : String := "pseudo-Boolean proof version 3.0
f 13;
output NONE;
conclusion SAT : x0_0 ~x0_1 ~x0_2 ~x1_0 x1_1 ~x1_2 ;
end pseudo-Boolean proof;
"

theorem k2p3_accepted :
    checkSubgraphIsoGraph (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 3) k2p3Proof =
      some true := by
  decide +kernel

example : (⊤ : SimpleGraph (Fin 2)).IsContained (SimpleGraph.pathGraph 3) :=
  (isContained_iff_of_checkSubgraphIsoGraph k2p3_accepted).2 rfl

theorem k2p3Text_accepted : checkSubgraphIso k2Text p3Text k2p3Proof = some true := by
  decide +kernel

/-- **End to end from LAD text, `SAT`**: both texts parse, and the pattern read has a copy in the
target read. -/
example : ∃ gp gt, parseLAD k2Text = some gp ∧ parseLAD p3Text = some gt ∧
    gp.graph.IsContained gt.graph := by
  obtain ⟨gp, gt, hp, ht, h⟩ := isContained_iff_of_checkSubgraphIso k2p3Text_accepted
  exact ⟨gp, gt, hp, ht, h.2 rfl⟩

/-- **`K₂` has no copy in two vertices without an edge**: the at-least-one constraint of the
vertex `0` and its two edge constraints `~x₀ᵤ ≥ 1` sum to `0 ≥ 1`. -/
def k2e2Proof : String := "pseudo-Boolean proof version 3.0
f 10;
pol 1 7 + 9 +;
output NONE;
conclusion UNSAT : 11;
end pseudo-Boolean proof;
"

theorem k2e2_accepted :
    checkSubgraphIsoGraph (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) k2e2Proof =
      some false := by
  decide +kernel

example : ¬ (⊤ : SimpleGraph (Fin 2)).IsContained (⊥ : SimpleGraph (Fin 2)) := fun h =>
  absurd ((isContained_iff_of_checkSubgraphIsoGraph k2e2_accepted).1 h) (by decide)

theorem k2e2Text_accepted : checkSubgraphIso k2Text e2Text k2e2Proof = some false := by
  decide +kernel

/-- **End to end from LAD text, `UNSAT`**: both texts parse, and the pattern read has no copy in
the target read. -/
example : ∃ gp gt, parseLAD k2Text = some gp ∧ parseLAD e2Text = some gt ∧
    ¬ gp.graph.IsContained gt.graph := by
  obtain ⟨gp, gt, hp, ht, h⟩ := isContained_iff_of_checkSubgraphIso k2e2Text_accepted
  exact ⟨gp, gt, hp, ht, fun hc => absurd (h.1 hc) (by decide)⟩

/-- **The triangle has no copy in `K₂`**: the three at-least-one constraints say
`∑ xₐᵤ ≥ 3` and the two injectivity constraints `∑ ~xₐᵤ ≥ 4`, over the six variables. -/
def k3k2Proof : String := "pseudo-Boolean proof version 3.0
f 20;
pol 1 2 + 3 + 7 + 8 +;
output NONE;
conclusion UNSAT : 21;
end pseudo-Boolean proof;
"

theorem k3k2_accepted :
    checkSubgraphIsoGraph (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)) k3k2Proof =
      some false := by
  decide +kernel

example : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (⊤ : SimpleGraph (Fin 2)) := fun h =>
  absurd ((isContained_iff_of_checkSubgraphIsoGraph k3k2_accepted).1 h) (by decide)

example : checkSubgraphIso k3Text k2Text k3k2Proof = some false := by decide +kernel

/-! ### Boundaries -/

-- The empty pattern has a copy in `K₂`: the encoding is the two trivial injectivity
-- constraints, and the empty solution is logged.
example : printOPB ⟨isoConstraints (⊥ : SimpleGraph (Fin 0)) (⊤ : SimpleGraph (Fin 2)), none,
    none⟩ = "* #variable= 0 #constraint= 2 \n>= 0 ; \n>= 0 ; \n" := by
  decide +kernel
example : checkSubgraphIso "0\n" k2Text "pseudo-Boolean proof version 3.0\nf 2;\nsol ;\n\
    output NONE;\nconclusion SAT;\nend pseudo-Boolean proof;\n" = some true := by
  decide +kernel

-- A pattern vertex has no copy in the empty target: its at-least-one constraint is `0 ≥ 1`.
example : checkSubgraphIso "1\n0\n" "0\n" "pseudo-Boolean proof version 3.0\nf 2;\n\
    output NONE;\nconclusion UNSAT : 1;\nend pseudo-Boolean proof;\n" = some false := by
  decide +kernel

-- A proof with another conclusion gives no answer; a wrong proof is rejected.
example : checkSubgraphIso k2Text p3Text "pseudo-Boolean proof version 3.0\nf 13;\n\
    output NONE;\nconclusion NONE;\nend pseudo-Boolean proof;\n" = none := by decide +kernel
example : checkSubgraphIso k2Text p3Text k2e2Proof = none := by decide +kernel

-- A text the reader rejects gives no answer, even with a proof that would be accepted for the
-- graph with its loop or duplicate neighbour dropped.
example : checkSubgraphIso "2\n2 0 1\n1 0\n" p3Text k2p3Proof = none := by decide +kernel
example : checkSubgraphIso "2\n2 1 1\n1 0\n" p3Text k2p3Proof = none := by decide +kernel

section
set_option linter.hashCommand false

#guard checkSubgraphIso k2Text p3Text k2p3Proof == some true
#guard checkSubgraphIso "2\n2 1 1\n1 0\n" p3Text k2p3Proof == none
#guard checkSubgraphIso "2\n5 1 1 1 1 1\n1 0\n" p3Text k2p3Proof == none

end

end CslibFrontierTests.Logics.Propositional.VeriPBSubgraphIsoDecide
end

/-! ## Logics/Propositional/VeriPBGlasgowDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBGlasgowDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text Cslib.Logic.PL.VeriPB.Graph

/-! ### Subgraph isomorphism -/

/-- The edge `K₂`. -/
def k2Text : String := "2\n1 1\n1 0\n"

/-- Two vertices, no edge. -/
def e2Text : String := "2\n0\n0\n"

/-- The path `0 - 1 - 2`. -/
def p3Text : String := "3\n1 1\n2 0 2\n1 1\n"

/-- The solver's proof that `K₂` has no copy in two vertices without an edge, elaborated by
VeriPB: neither target vertex has a neighbour for the image of the vertex `1`, so the vertex `0`
goes to neither (the two implications `ia`), and its at-least-one constraint is violated. -/
def k2e2Proof : String := "pseudo-Boolean proof version 3.0
f 10;
pol 7 s;
ia 1 ~x0_0 >= 1 : 11;
deld 11;
pol 9 s;
ia 1 ~x0_1 >= 1 : 13;
deld 13;
pol 1;
rup >= 1 : 10 8 2;
output NONE ;
conclusion UNSAT : 16;
end pseudo-Boolean proof;
"

theorem k2e2_accepted : checkSubgraphIso k2Text e2Text k2e2Proof = some false := by
  decide +kernel

/-- **End to end from LAD text, `UNSAT`**, with the solver's proof. -/
example : ∃ gp gt, parseLAD k2Text = some gp ∧ parseLAD e2Text = some gt ∧
    ¬ gp.graph.IsContained gt.graph := by
  obtain ⟨gp, gt, hp, ht, h⟩ := isContained_iff_of_checkSubgraphIso k2e2_accepted
  exact ⟨gp, gt, hp, ht, fun hc => absurd (h.1 hc) (by decide)⟩

-- With the hint of its first implication changed to a constraint that does not imply it (the
-- at-least-one constraint of the vertex `0`), the proof is rejected.
example : checkSubgraphIso k2Text e2Text "pseudo-Boolean proof version 3.0\nf 10;\npol 7 s;\n\
    ia 1 ~x0_0 >= 1 : 1;\noutput NONE ;\nconclusion NONE;\nend pseudo-Boolean proof;\n" =
    none := by
  decide +kernel

/-- The solver's proof that `K₂` has a copy in the path, `0 ↦ 2` and `1 ↦ 1`, elaborated by
VeriPB, with its `solx` replaced by `sol`. -/
def k2p3Proof : String := "pseudo-Boolean proof version 3.0
f 13;
sol ~x0_0 ~x0_1 x0_2 ~x1_0 x1_1 ~x1_2;
output NONE ;
conclusion SAT;
end pseudo-Boolean proof;
"

theorem k2p3_accepted : checkSubgraphIso k2Text p3Text k2p3Proof = some true := by
  decide +kernel

/-- **End to end from LAD text, `SAT`**, with the solver's proof. -/
example : ∃ gp gt, parseLAD k2Text = some gp ∧ parseLAD p3Text = some gt ∧
    gp.graph.IsContained gt.graph := by
  obtain ⟨gp, gt, hp, ht, h⟩ := isContained_iff_of_checkSubgraphIso k2p3_accepted
  exact ⟨gp, gt, hp, ht, h.2 rfl⟩

/-! ### Maximum clique -/

/-- The triangle `{1, 2, 3}` with the pendant vertex `4` on `3`. -/
def g4Text : String := "p edge 4 4\ne 1 2\ne 1 3\ne 2 3\ne 3 4\n"

/-- The solver's proof that the graph has clique number `3`, elaborated by VeriPB: it logs the
cliques `{2}` and `{1, 2, 3}`, and refutes a clique of four vertices with a non-edge
constraint. -/
def g4Proof : String := "pseudo-Boolean proof version 3.0
f 2;
soli ~x1 x2 ~x3 ~x4;
soli x1 x2 x3 ~x4;
rup 1 ~x2 >= 1 : 4 2;
pol 1 4 +;
rup 1 ~x1 1 ~x2 1 ~x3 1 ~x4 >= 1 : 4 5;
output NONE ;
conclusion BOUNDS 1 : 6 1;
end pseudo-Boolean proof;
"

theorem g4_accepted : checkClique g4Text g4Proof = some (3, 3) := by decide +kernel

/-- **The clique number of a DIMACS graph**, with the solver's proof. -/
example : ∃ g, parseDIMACSGraph g4Text = some g ∧ g.graph.cliqueNum = 3 :=
  cliqueNum_eq_of_checkClique g4_accepted

end CslibFrontierTests.Logics.Propositional.VeriPBGlasgowDecide
end
