/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ColumnSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate
import CslibFrontier.Tactic.PolyTime

/-!
# Iterating the shadow column update

Read the input rows in order, beginning with the constant column. The degree
is capped at the number of rows so the same step machine works even on states
with a counter outside the loop. On the actual trajectory each degree occurs
once, and the column contains every pair of multiplicity vectors of that degree.

## Main results

* `Cslib.Complexity.OCT.Coefficients.computableInPolyTime_iterate` computes the
  final column given a polynomial bound on the lengths of the reachable states.
-/

public section

namespace Cslib.Complexity.OCT.Coefficients

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

open Cslib.ForMathlib.Polynomial.CoeffList (mulJet)

/-- Multiply pairs of inputs through degree `d + d`, then multiply by each matching entry
from the preceding column. Keep exactly `width` positions even when no entry matches. -/
@[expose] def updateEntry (width d : ℕ) (a b : List (List ℤ))
    (prev : List (Key × List ℤ)) (r : Key) : List ℤ :=
  (List.range width).map fun j =>
    ((List.range a.length ×ˢ List.range b.length ×ˢ prev).map fun ⟨i, k, q, t⟩ =>
      if r = (bump i q.1, bump k q.2) then
        (mulJet width (mulJet (d + d + 1) (a.getD i []) (b.getD k [])) t).getD j 0
      else 0).sum

/-- Compute one update in polynomial time with unary widths and signed binary coefficients.
The previous column may contain repeated keys, each of which contributes separately. -/
private theorem computableInPolyTime_updateEntry {α : Type} {enc : α ↪ List Bool}
    {width d : α → ℕ} {a b : α → List (List ℤ)}
    {prev : α → List (Key × List ℤ)} {r : α → Key}
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (ha : ComputableInPolyTime a enc encIntTable)
    (hb : ComputableInPolyTime b enc encIntTable)
    (hprev : ComputableInPolyTime prev enc encColumn)
    (hr : ComputableInPolyTime r enc encKey) :
    ComputableInPolyTime (fun x => updateEntry (width x) (d x) (a x) (b x) (prev x) (r x))
      enc (encList encIntBin) := by
  have indices : ComputableInPolyTime
      (fun x => List.range (a x).length ×ˢ List.range (b x).length ×ˢ prev x) enc
      (encList (encProd encUnary (encProd encUnary (encProd encKey (encList encIntBin))))) := by
    simp only [SProd.sprod, List.product]
    polytime
  unfold updateEntry
  apply mapWithInput (unary_range' hwidth)
  apply intBin_sum.comp'
  apply mapWithInput (indices.comp' (fst _ _))
  apply ite_decide
  · apply decide_eq' (hr.comp' (fst _ _).fst')
    polytime
  · simp only [← mulZJet.eq_def]
    polytime
  · exact const 0

/-- One row per update, pairing the two lists of integer coefficients at each variable. -/
abbrev InputRows := List (List (List ℤ × List ℤ))

/-- Start at degree zero with the constant coefficient one on the pair of empty monomials. -/
@[expose] def initial (n : ℕ) : ℕ × List (Key × List ℤ) :=
  (0, [((List.replicate n 0, List.replicate n 0), [1])])

/-- Read the row at the current degree and recompute every entry of the next column.
A missing row defaults to the empty list. -/
@[expose] def advance (n d : ℕ) (rows : InputRows) (s : ℕ × List (Key × List ℤ)) :
    ℕ × List (Key × List ℤ) :=
  let j := min (s.1 + 1) rows.length
  let input := rows.getD s.1 []
  let keys := codes n j ×ˢ codes n j
  (j, keys.map fun r => (r, updateEntry (j * (d + d) + 1) d
    (input.map Prod.fst) (input.map Prod.snd) s.2 r))

/-- Compute the full column by one iteration per input row. A bound on the encoded
states also bounds the enumeration of monomials needed by the step machine. -/
theorem computableInPolyTime_iterate {α : Type} {enc : α ↪ List Bool}
    {n d : α → ℕ} {rows : α → InputRows}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hrows : ComputableInPolyTime rows enc
      (encList (encList encFormPair)))
    {L : α → ℕ} (hL : PolyBounded (fun x => (enc x).length) L)
    (hsize : ∀ x, ∀ i ≤ (rows x).length, (encProd encUnary encColumn
      ((advance (n x) (d x) (rows x))^[i] (initial (n x)))).length ≤ L x) :
    ComputableInPolyTime (fun x =>
      ((advance (n x) (d x) (rows x))^[(rows x).length] (initial (n x))).2) enc encColumn := by
  have card (x : α) (i : ℕ) (hi : i ≤ (rows x).length) :
      (n x + i - 1).choose i ≤ L x := by
    let state := fun k => (advance (n x) (d x) (rows x))^[k] (initial (n x))
    have shape : (state i).1 = i ∧ (state i).2.length = (codes (n x) i).length ^ 2 := by
      induction i with
      | zero => simp [state, initial]
      | succ i ih =>
        have h := (ih (Nat.le_of_succ_le hi)).1
        simp only [state, Function.iterate_succ_apply', advance, List.length_map,
          List.length_product, pow_two, h, Nat.min_eq_left hi, and_self]
    have len := hsize x i hi
    rw [length_encProd] at len
    have h := (Cslib.Encoding.length_le_length_encList _ (state i).2).trans
      (Nat.le_of_add_left_le len)
    rw [shape.2, length_codes] at h
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h
  refine (iterateWith (step := fun x => advance (n x) (d x) (rows x))
    (init := fun x => initial (n x)) (encState := encProd encUnary encColumn)
    id' (length_list' hrows) ?_ ?_ hL hsize).snd'
  · polytime [initial]
  let e := encProd encUnary encColumn
  have src := fst enc e
  have curr := snd enc e
  have hj := unary_min' (unary_add' curr.fst' (const 1)) ((length_list' hrows).comp' src)
  have hk := computableInPolyTime_codes (hn.comp' src) hj
    (by
      apply PolyBounded.mono (v := fun p => L p.1)
      · growth_poly
      exact fun p => card p.1 _ (Nat.min_le_right _ _))
  have hr := listGetDWithInput (hrows.comp' src) curr.fst' []
  unfold advance
  refine hj.prod (mapWithInput (encA := encKey) ?_ ?_)
  · simp only [SProd.sprod, List.product]
    polytime
  apply ComputableInPolyTime.prod (snd _ _)
  apply computableInPolyTime_updateEntry
  all_goals polytime

end Cslib.Complexity.OCT.Coefficients
