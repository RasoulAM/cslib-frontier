/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.CNF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime

/-!
# Computing color conflicts in the compression graph

A walk in the interior alternates colors. Expand the component on pairs of vertices
and colors, retaining the seed and appending a filtered copy of the doubled list each round.
The color carried to a vertex records the flip requested by the seed, so testing conflicts
does not need a procedure for reading the base coloring. Repeated labels are allowed.

## Main results

* `Cslib.Complexity.OCT.CNF.computableInPolyTime_mem_component` tests membership
  in a component using the same doubled search as the conflict test.
* `Cslib.Complexity.OCT.CNF.computableInPolyTime_bad` computes the conflict test from the
  interior list and polynomial-time access to the three edge relations.

## References

Adapted from SiliconRaven's [OCT/TapeBall.lean][ball] and [OCT/TapeBad.lean][bad].

[ball]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeBall.lean
[bad]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeBad.lean
-/

public section

namespace Cslib.Complexity.OCT.CNF

open Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α W H : Type} [DecidableEq H]
  {enc : α ↪ List Bool} {ew : W ↪ List Bool} {eh : H ↪ List Bool}
  {G : α → Instance W H}
  [∀ a, DecidableRel (G a).outside]

private def doubled (xs : List H) : List (H × Bool) :=
  xs.flatMap fun z => [(z, false), (z, true)]

private def expand (I : Instance W H) [DecidableRel I.outside] (s : List (H × Bool)) :
    List (H × Bool) :=
  s ++ (doubled I.h).filter (fun y => s.any fun x =>
    decide ((I.outside x.1 y.1 ∨ I.outside y.1 x.1) ∧ x.2 ≠ y.2))

-- Along every traversed edge the carried color and base color both change.
private theorem mem_expand (I : Instance W H) [DecidableRel I.outside] (v z : H)
    (i b : Bool) (n : ℕ) :
    (z, b) ∈ (expand I)^[n] [(v, i)] ↔
      z ∈ ball I v n ∧ (i == I.base v) = (b == I.base z) := by
  induction n generalizing z b with
  | zero =>
    simp only [Function.iterate_zero_apply, List.mem_singleton, Prod.mk.injEq, ball,
      Finset.mem_singleton]
    apply and_congr_right
    rintro rfl
    cases i <;> cases b <;> cases I.base z <;> decide
  | succ n ih =>
    have both : (z, b) ∈ doubled I.h ↔ z ∈ I.h := by cases b <;> simp [doubled]
    have flip (x : H) (a : Bool) (e : I.outside x z ∨ I.outside z x) (ne : a ≠ b) :
        (a == I.base x) = (b == I.base z) := by
      have h : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a == c) = (b == d) := by decide
      exact h _ _ _ _ ne (e.elim (I.bipartite x z) fun h => (I.bipartite z x h).symm)
    rw [Function.iterate_succ_apply']
    simp only [expand, List.mem_append, List.mem_filter, both, List.any_eq_true, Prod.exists,
      decide_eq_true_iff, ih, ball, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    conv_rhs => rw [or_and_right]
    apply or_congr_right
    constructor
    · rintro ⟨hz, x, a, ⟨hx, eq⟩, e, ne⟩
      exact ⟨⟨hz, x, hx, e⟩, eq.trans (flip x a e ne)⟩
    · rintro ⟨⟨hz, x, hx, e⟩, eq⟩
      have ne : (!b) ≠ b := by cases b <;> decide
      exact ⟨hz, x, !b, ⟨hx, eq.trans (flip x _ e ne).symm⟩, e, ne⟩

private theorem reach_poly
    (hH : ComputableInPolyTime (fun a => (G a).h) enc (encList eh))
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((G p.1).outside p.2.1 p.2.2))
      (encProd enc (encProd eh eh)) encBool) :
    ComputableInPolyTime (fun p : α × (H × Bool) × (H × Bool) =>
      decide (p.2.2 ∈ (expand (G p.1))^[(G p.1).h.toFinset.card] [p.2.1]))
      (encProd enc (encProd (encProd eh encBool) (encProd eh encBool))) encBool := by
  let e := encProd eh encBool
  have step : ComputableInPolyTime (fun p : α × List (H × Bool) => expand (G p.1) p.2)
      (encProd enc (encList e)) (encList e) := by
    polytime [expand, doubled, e]
  have src := hH.comp' (fst enc e)
  have n : ComputableInPolyTime (fun p : α × H × Bool => (G p.1).h.toFinset.card)
      (encProd enc e) encUnary := by
    simpa only [List.card_toFinset] using length_list' (dedup src)
  have init : ComputableInPolyTime (fun p : α × H × Bool => [p.2])
      (encProd enc e) (encList e) := by polytime
  have grow : ComputableInPolyTime (fun p : α × H × Bool => doubled (G p.1).h)
      (encProd enc e) (encList e) := by polytime [doubled, e]
  have loop := iterateWith_of_bounded_growth (step := fun a => expand (G a))
    (fst enc e) n init step grow.polyBounded_length (by
      intro p s
      rw [expand, encList_append, List.length_append]
      exact Nat.add_le_add_left (length_encList_sublist e List.filter_sublist) _)
  have proj := snd enc (encProd e e)
  exact decide_mem (loop.comp' ((fst enc (encProd e e)).prod proj.fst')) proj.snd'

/-- Compute the component test used in the coloring extension. Either parity of
the doubled walk suffices, so the machine does not need to read the base coloring. -/
theorem computableInPolyTime_mem_component
    (hH : ComputableInPolyTime (fun a => (G a).h) enc (encList eh))
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((G p.1).outside p.2.1 p.2.2))
      (encProd enc (encProd eh eh)) encBool) :
    ComputableInPolyTime (fun p : α × H × H => decide (p.2.2 ∈ component (G p.1) p.2.1))
      (encProd enc (encProd eh eh)) encBool := by
  have h := reach_poly hH hout
  have test : ComputableInPolyTime (fun p : α × H × H =>
      let xs := (expand (G p.1))^[(G p.1).h.toFinset.card] [(p.2.1, false)]
      decide ((p.2.2, false) ∈ xs) || decide ((p.2.2, true) ∈ xs))
      (encProd enc (encProd eh eh)) encBool := by polytime
  apply test.of_enc_eq
  intro p
  apply congrArg encBool
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.or_eq_true, decide_eq_true_iff, mem_expand, component, ← and_or_left]
  cases (G p.1).base p.2.1 <;> cases (G p.1).base p.2.2 <;> simp

variable [∀ a, DecidableRel (G a).inside] [∀ a, DecidableRel (G a).cross]

/-- Detect a boundary edge conflict or incompatible requests to flip a component.
The graph access procedures work on arbitrary vertices and need no enumeration certificate. -/
theorem computableInPolyTime_bad
    (hH : ComputableInPolyTime (fun a => (G a).h) enc (encList eh))
    (hin : ComputableInPolyTime (fun p : α × W × W => decide ((G p.1).inside p.2.1 p.2.2))
      (encProd enc (encProd ew ew)) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((G p.1).cross p.2.1 p.2.2))
      (encProd enc (encProd ew eh)) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((G p.1).outside p.2.1 p.2.2))
      (encProd enc (encProd eh eh)) encBool) :
    ComputableInPolyTime (fun p : α × (W × Bool) × (W × Bool) => bad (G p.1) p.2)
      (encProd enc (encProd (encProd ew encBool) (encProd ew encBool))) encBool := by
  have hc := reach_poly hH hout
  have test : ComputableInPolyTime (fun p : α × (W × Bool) × (W × Bool) =>
      decide ((G p.1).inside p.2.1.1 p.2.2.1 ∧ p.2.1.2 = p.2.2.2) ||
      (G p.1).h.any (fun v => (G p.1).h.any (fun z =>
        decide ((G p.1).cross p.2.1.1 v ∧ (G p.1).cross p.2.2.1 z ∧
          (z, !p.2.2.2) ∈ (expand (G p.1))^[(G p.1).h.toFinset.card] [(v, p.2.1.2)]))))
      (encProd enc (encProd (encProd ew encBool) (encProd ew encBool))) encBool := by polytime
  apply test.of_enc_eq
  intro p
  apply congrArg encBool
  have neg : ∀ i j b : Bool, i = ((!j) == b) ↔ i ≠ (j == b) := by decide
  rw [Bool.eq_iff_iff]
  simp only [bad, Bool.or_eq_true, List.any_eq_true, decide_eq_true_iff]
  simp only [mem_expand, component, neg]

end Cslib.Complexity.OCT.CNF
