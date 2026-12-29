/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.QBF.Normalize
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time source preprocessing

Generate the quantifier list and literal masks from upstream alternating prenex CNF data.
An indexed mask scan connects each variable name only at its innermost binding position.
The list index and lookup operations supply its polynomial-time bound.

## Main definitions

* `Cslib.Complexity.NCL.QBF.Source.encQuantifier`: one bit for each quantifier kind.
* `Cslib.Complexity.NCL.QBF.Source.prepare`: normalized quantifiers and literal masks.

## Main results

* `Cslib.Complexity.NCL.QBF.Source.computableInPolyTime_clauseMask`: the shadowing-aware scan.
* `Cslib.Complexity.NCL.QBF.Source.computableInPolyTime_prepare`: the complete frontend.

## References

* [R. A. Hearn and E. D. Demaine, *PSPACE-completeness of sliding-block puzzles and other
  problems through the nondeterministic constraint logic model of computation*][HearnDemaine2005]
-/

public section

namespace Cslib.Complexity.NCL.QBF.Source

open Cslib.Logic.PL Cslib.Logic.PL.QBF _root_.Turing.MultiTapeTM

/-- A quantifier kind encoded by a single Boolean symbol. -/
@[expose] def encQuantifier : Quantifier ↪ List Bool where
  toFun
    | .ex => [false]
    | .all => [true]
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

/-- The prepared prefix and mask matrix use framed lists of quantifier and Boolean symbols. -/
@[expose] def encPrepared : (List Quantifier × List (List Bool)) ↪ List Bool :=
  encProd (encList encQuantifier) (encList (encList encBool))

/-- Prepare the normalized source's prefix and matrix masks for circuit emission. -/
@[expose] def prepare (x : PrenexCNF) : List Quantifier × List (List Bool) :=
  (quantifiers (normalize x).rounds, masks (normalize x).rounds (normalize x).matrix)

private theorem clauseMask_eq_zipIdx (vs : List ℕ) (c : Clause ℕ) :
    clauseMask vs c = vs.zipIdx.flatMap (fun ⟨v, i⟩ =>
      [decide (vs.idxOf v = i) && c.contains (v, true),
        decide (vs.idxOf v = i) && c.contains (v, false)]) := by
  induction vs generalizing c with
  | nil => rfl
  | cons v vs ih =>
    simp only [clauseMask, List.zipIdx_cons', List.flatMap_cons,
      List.idxOf_cons_self, decide_true, Bool.true_and, List.cons_append,
      List.nil_append, ih, List.flatMap_map]
    refine congrArg (_ :: _ :: ·) (List.flatMap_congr fun ⟨w, i⟩ _ => ?_)
    by_cases h : w = v
    · subst w
      simp [List.idxOf_cons_self, List.mem_filter]
    · simp [h, Ne.symm h, List.mem_filter]

/-- Literal masks with shadowed names are computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_clauseMask {α : Type} {input : α ↪ List Bool}
    {vs : α → List ℕ} {c : α → Clause ℕ}
    (hv : ComputableInPolyTime vs input (encList encNat))
    (hc : ComputableInPolyTime c input (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun x => clauseMask (vs x) (c x)) input (encList encBool) := by
  simp only [clauseMask_eq_zipIdx, List.contains_eq_any_beq]
  refine ComputableInPolyTime.flatMapWithInput (by polytime) ?_
  have hb (b : Bool) : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => (c p.1).any fun x => (p.2.1, b) == x)
      (encProd input (encProd encNat encUnary)) encBool :=
    ComputableInPolyTime.anyWithInput (by polytime)
      (ComputableInPolyTime.beq (encB := encProd encNat encBool) (by polytime) (by polytime))
  have := hb true
  have := hb false
  polytime

private theorem quantifiers_eq_flatMap (ps : List (ℕ × ℕ)) :
    quantifiers ps = ps.flatMap (fun _ => [Quantifier.ex, Quantifier.all]) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Every upstream round emits its existential and universal quantifiers in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_quantifiers :
    ComputableInPolyTime (fun ps : List (ℕ × ℕ) => quantifiers ps)
      (encList (encProd encNat encNat)) (encList encQuantifier) := by
  simp only [quantifiers_eq_flatMap]
  polytime

/-- Compile all source clauses to literal masks in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_masks :
    ComputableInPolyTime (fun x : PrenexCNF => masks x.rounds x.matrix) encPrenexCNF
      (encList (encList encBool)) := by
  polytime [masks, roundVars]

/-- Normalization, prefix generation, and shadowing-aware masks form a polynomial-time frontend. -/
@[fun_prop]
theorem computableInPolyTime_prepare : ComputableInPolyTime prepare encPrenexCNF encPrepared := by
  have := computableInPolyTime_masks.comp computableInPolyTime_normalize
  polytime [prepare, encPrepared]

end Cslib.Complexity.NCL.QBF.Source
