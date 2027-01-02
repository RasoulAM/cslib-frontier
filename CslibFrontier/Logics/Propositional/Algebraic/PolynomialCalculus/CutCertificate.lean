/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SignedTerm
public import CslibFrontier.Logics.Propositional.CuttingPlanes.Reification

/-!
# Certifying integer inequalities from PCR equations

A partial assignment forces an inequality if the restricted inequality has
degree zero. Its indicator monomial must vanish under the opposite assumption.
A certificate chooses any finite list of such monomials and refutes the
equations together with these monomials and the usual PCR axioms.

* `CutCertificate` records the restrictions and the complete derivation.
* `nonempty_cutCertificate_iff` proves soundness and completeness over any
  field. Completeness can enumerate all satisfying assignments of the cut.

This is an original combination of the Boolean completeness and cutting-planes
restriction APIs. It gives no polynomial upper bound on certificate size.
-/

namespace Cslib.Logic.PL.PCR

noncomputable section
open Finset MvPolynomial BitString

variable {V K : Type*} [Fintype V] [Field K]

/-- Boolean completeness with the twin-variable axioms already included. -/
public theorem exists_refutation (G : List (MvPolynomial (Literal V) K))
    (no : ∀ z : V → Bool, (∀ p ∈ G, eval (Literal.toPolyAssignment K z) p = 0) → False) :
    ∃ ls, PC.IsProof (G ++ axioms V K) ls ∧ 1 ∈ ls := by
  classical
  let F := G ++ (univ : Finset V).toList.map complementAxiom
  have unsat (x : Literal V → Bool) : ¬ Algebraic.IsBoolSolution F x := by
    intro sol
    have full := (Algebraic.isBoolSolution_append_boolAxioms F x).mpr sol
    obtain ⟨z, eq⟩ := exists_toPolyAssignment_eq_of_eval_axioms_eq_zero
      (bitPoint (R := K) x) (fun p hp => full p (by
        simpa only [F, List.append_assoc, axioms] using List.mem_append_right G hp))
    apply no z
    intro p hp
    rw [eq]
    exact sol p (List.mem_append_left _ hp)
  obtain ⟨_, ls, pr, one, _⟩ := PC.exists_refutableInDegree_iff.mpr unsat
  exact ⟨ls, by simpa only [F, List.append_assoc, axioms] using pr, one⟩

variable [DecidableEq V] {G : List (MvPolynomial (Literal V) K)} {L : Ineq V}

/-- A PCR proof of a cut using a selection of forbidden subcubes for its negation. -/
public structure CutCertificate (G : List (MvPolynomial (Literal V) K)) (L : Ineq V) where
  /-- Restrictions whose indicator equations are used. -/
  pins : List (PC.SignedTerm V)
  /-- A numerical test suffices to admit each restriction. -/
  valid : ∀ p ∈ pins, (L.restrict p.support p.bits).degree = 0
  /-- All lines of the refutation, including cited inputs. -/
  lines : List (MvPolynomial (Literal V) K)
  /-- The ordinary polynomial calculus rules. -/
  proof : PC.IsProof (G ++ pins.map PC.SignedTerm.indicator ++ axioms V K) lines
  /-- The contradiction occurs among the lines. -/
  one : 1 ∈ lines

/-- Every equation other than the original premises vanishes when the cut fails. -/
public theorem CutCertificate.inputs (c : CutCertificate G L)
    (p) (hp : p ∈ G ++ c.pins.map PC.SignedTerm.indicator ++ axioms V K) :
    p ∈ G ∨ ∀ z, ¬ L.Holds z → eval (Literal.toPolyAssignment K z) p = 0 := by
  rcases List.mem_append.mp hp with base | ax
  · rcases List.mem_append.mp base with hg | pin
    · exact .inl hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp pin
    right
    intro z fail
    have miss : ¬ ∀ i ∈ q.support, z i = q.bits i := by
      intro agree
      apply fail
      apply (Ineq.holds_restrict_iff agree L).mp
      have bd := Ineq.bound_sub_lhs_le_degree z (L.restrict q.support q.bits)
      rw [c.valid q hq] at bd
      unfold Ineq.Holds
      omega
    rw [PC.SignedTerm.eval_indicator, ite_eq_right miss]
  · exact .inr fun z _ => eval_eq_zero_of_mem_axioms z ax

/-- Certificate existence is equivalent to implication on the Boolean cube,
without any condition on the range of an equation. -/
public theorem nonempty_cutCertificate_iff :
    Nonempty (CutCertificate G L) ↔
      ∀ z, (∀ p ∈ G, eval (Literal.toPolyAssignment K z) p = 0) → L.Holds z := by
  classical
  constructor
  · rintro ⟨c⟩ z zero
    by_contra fail
    have h := c.proof.eval_eq_zero (x := Literal.toPolyAssignment K z)
      (fun p hp => (c.inputs p hp).elim (zero p) (fun eq => eq z fail)) 1 c.one
    simp at h
  · intro imp
    let T := (univ.filter fun z => L.Holds z).toList
    let pins : List (PC.SignedTerm V) := T.map fun z => ⟨univ, z⟩
    have valid (p) (hp : p ∈ pins) : (L.restrict p.support p.bits).degree = 0 := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      have h := (mem_filter.mp (mem_toList.mp hz)).2
      apply Nat.eq_zero_of_le_zero
      apply Ineq.degree_le_iff.mpr
      intro σ
      simpa [Ineq.lhs_eq_sum, Ineq.coeff_restrict, Ineq.Holds] using h
    suffices ∃ ls, PC.IsProof (G ++ pins.map PC.SignedTerm.indicator ++ axioms V K) ls ∧ 1 ∈ ls by
      obtain ⟨ls, pr, one⟩ := this
      exact ⟨⟨pins, valid, ls, pr, one⟩⟩
    apply exists_refutation
    intro z sol
    have h := imp z (fun p hp => sol p (List.mem_append_left _ hp))
    have mem : (⟨univ, z⟩ : PC.SignedTerm V) ∈ pins :=
      List.mem_map.mpr ⟨z, mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩), rfl⟩
    have eq := sol _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩))
    simp [PC.SignedTerm.eval_indicator] at eq

end
end Cslib.Logic.PL.PCR
