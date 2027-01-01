/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time Tseitin CNF compilation

Shared polynomial-time helpers for compiling De Morgan gate lists (`Cslib.Circuits.Boolean.Op`)
into Tseitin 3-CNF clauses (`Cslib.Circuits.Boolean.gateClauses`,
`Cslib.Circuits.Boolean.tseitinCNF`).

## Main results

* `Cslib.Circuits.Boolean.tseitinCNF_eq_zipIdx`: `zipIdx`-based form of `tseitinCNF`.
* `Cslib.Circuits.Boolean.computableInPolyTime_gateClauses`: polynomial-time compilation of a
  single gate's Tseitin clauses from a unary wire index and encoded gate.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Branch-form expansion of `gateClauses` by De Morgan operation. -/
private theorem gateClauses_eq_ite (w : ℕ) (gate : Op × List ℕ) :
    gateClauses w gate =
      let a := gate.2.getD 0 0
      let b := gate.2.getD 1 0
      if gate.1 = .const false then
        [[(w, false), (w, false), (w, false)],
         [(w, false), (w, false), (w, false)],
         [(w, false), (w, false), (w, false)]]
      else if gate.1 = .const true then
        [[(w, true), (w, true), (w, true)],
         [(w, true), (w, true), (w, true)],
         [(w, true), (w, true), (w, true)]]
      else if gate.1 = .not then
        [[(w, true), (a, true), (a, true)],
         [(w, false), (a, false), (a, false)],
         [(w, true), (a, true), (a, true)]]
      else if gate.1 = .and then
        [[(w, false), (a, true), (a, true)],
         [(w, false), (b, true), (b, true)],
         [(w, true), (a, false), (b, false)]]
      else
        [[(w, true), (a, false), (a, false)],
         [(w, true), (b, false), (b, false)],
         [(w, false), (a, true), (b, true)]] := by
  rcases gate with ⟨op, _⟩
  cases op with
  | const v => cases v <;> rfl
  | _ => rfl

/-- `zipIdx`-based form of `tseitinCNF` for polynomial-time compilation. -/
theorem tseitinCNF_eq_zipIdx (n : ℕ) (gates : List (Op × List ℕ)) :
    tseitinCNF n gates = gates.zipIdx.flatMap fun p => gateClauses (n + p.2) p.1 := by
  have hz : gates.zipIdx = (List.finRange gates.length).map fun i : Fin gates.length =>
      (gates[i], i.val) :=
    List.ext_getElem (by simp) fun i h1 _ => by simp [List.getElem_zipIdx]
  rw [tseitinCNF, hz, List.flatMap_map]

/-- Compiling a gate's three Tseitin clauses from a unary wire number and encoded gate is
computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gateClauses {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {g : α → Op × List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGate) :
    ComputableInPolyTime (fun x => gateClauses (w x) (g x)) encIn (encList (encClause encNat)) := by
  have hw' : ComputableInPolyTime w encIn encNat := unary_to_binary.comp hw
  have hg0 : ComputableInPolyTime (fun x => (g x).2.getD 0 0) encIn encNat := by polytime
  have hg1 : ComputableInPolyTime (fun x => (g x).2.getD 1 0) encIn encNat := by polytime
  simp only [gateClauses_eq_ite]
  polytime

end Cslib.Circuits.Boolean
