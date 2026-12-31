/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Selective
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.Selective.Covering
import CslibFrontier.Foundations.Data.Finset.Tournament
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# P-selective languages are not `Π₂ᴾ/1`-immune

At each length, use the selector to compare words. A *king* reaches all words of its length via
at most two winning comparisons. The finite tournament lemma gives a king at every length.
If the language contains any word at that length, a king can reach that word, so the selector
property forces the king to belong to the language as well.

The advice bit says whether a length contains any member. The `Π₂ᴾ` pair language accepts when
that bit is one and for every word of the given length there is an intermediate word witnessing
the two comparisons. This yields a subset meeting every occupied length, hence an infinite subset
of an infinite language.

## Main results

* `Cslib.Complexity.exists_infinite_subset_mem_PiP_two_withAdvice_one_of_mem_PSel`:
  every infinite P-selective binary language has an infinite subset in `Π₂ᴾ/1`.

## References

* [L. A. Hemaspaandra and L. Torenvliet, *P-Selectivity, Immunity, and the Power of One Bit*,
  Theorem 3.2, pp. 5–6][HemaspaandraTorenvliet2005OneBit]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

private def IsSelectorKing (g : List Bool × List Bool → Bool) (x : List Bool) : Prop :=
  ∀ y : List Bool, y.length = x.length → ∃ z : List Bool, z.length = x.length ∧
    selectorCovers g x z = true ∧ selectorCovers g z y = true

private theorem exists_selectorKing (g : List Bool × List Bool → Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ IsSelectorKing g x := by
  classical
  let T := (List.finite_length_eq Bool n).toFinset
  have hT (x : List Bool) : x ∈ T ↔ x.length = n := (List.finite_length_eq Bool n).mem_toFinset
  have hne : T.Nonempty :=
    ⟨List.replicate n false, (hT _).2 (by simp only [List.length_replicate])⟩
  obtain ⟨x, hx, hking⟩ := ForMathlib.Finset.exists_forall_rel_comp_of_total T
    (fun y z => selectorCovers g z y = true) (fun y _ z _ => selectorCovers_total g z y) hne
  have hlen := (hT x).1 hx
  refine ⟨x, hlen, fun y hy => ?_⟩
  obtain ⟨z, hz, hzy, hxz⟩ := hking y ((hT y).2 (hy.trans hlen))
  exact ⟨z, ((hT z).1 hz).trans hlen.symm, hxz, hzy⟩

private def advisedKings (g : List Bool × List Bool → Bool) : Set (List Bool × List Bool) :=
  {p | p.1 = [true] ∧ IsSelectorKing g p.2}

private theorem advisedKings_mem_PiP {g : List Bool × List Bool → Bool}
    (hg : ComputableInPolyTime g (encProd encBits encBits) encBool) :
    advisedKings g ∈ PiP 2 (encProd encBits encBits) := by
  let check : (((List Bool × List Bool) × List Bool) × List Bool) → Bool := fun ((p, y), z) =>
    decide (p.1 = [true] ∧ selectorCovers g p.2 z = true ∧ selectorCovers g z y = true)
  have hcheck : {p | check p = true} ∈
      P (encProd (encProd (encProd encBits encBits) encBits) encBits) :=
    ⟨check, by polytime [check, selectorCovers], fun _ => Iff.rfl⟩
  have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      (encProd encBits encBits) encUnary := by polytime
  have hex := mem_SigmaP_of_exists_length (k := 1) le_rfl
    (hlen.comp (.fst (encProd encBits encBits) encBits))
    (SigmaP_one ▸ P_subset_NP hcheck)
  have hall := mem_PiP_of_forall_length (k := 2) (by decide) hlen
    (SigmaP_subset_PiP_succ 1 hex)
  convert hall using 1
  ext p
  change p.1 = [true] ∧ IsSelectorKing g p.2 ↔
    ∀ y, y.length = p.2.length → ∃ z, z.length = p.2.length ∧ check ((p, y), z) = true
  simp only [decide_eq_true_eq, check]
  refine ⟨fun ⟨hbit, hk⟩ y hy => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hxz, hzy⟩ := hk y hy
    exact ⟨z, hz, hbit, hxz, hzy⟩
  · refine ⟨?_, fun y hy => ?_⟩
    · obtain ⟨_, _, hbit, _, _⟩ := h p.2 rfl
      exact hbit
    · obtain ⟨z, hz, _, hxz, hzy⟩ := h y hy
      exact ⟨z, hz, hxz, hzy⟩

/-- **Hemaspaandra–Torenvliet, Theorem 3.2** [HemaspaandraTorenvliet2005OneBit]:
every infinite P-selective binary language has an infinite subset in `Π₂ᴾ/1`.
Here `WithAdvice` uses exact one-bit advice and advice-first framed pairs. The proof compares
both selector argument orders rather than replacing the selector with a commutative one. -/
theorem exists_infinite_subset_mem_PiP_two_withAdvice_one_of_mem_PSel {A : Set (List Bool)}
    (hA : A ∈ PSel encBits) (hAinf : A.Infinite) :
    ∃ B ⊆ A, B.Infinite ∧ B ∈ WithAdvice (PiP 2) encBits (fun _ => 1) := by
  classical
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hA
  let occupied (n : ℕ) := ∃ x ∈ A, (x : List Bool).length = n
  let advice (n : ℕ) := [decide (occupied n)]
  let B : Set (List Bool) := {x | (advice x.length, x) ∈ advisedKings g}
  have hB (x : List Bool) : x ∈ B ↔ occupied x.length ∧ IsSelectorKing g x := by
    change (advice x.length = [true] ∧ IsSelectorKing g x) ↔ _
    simp only [advice, List.singleton_inj, decide_eq_true_eq]
  refine ⟨B, ?_, ?_, advice, fun _ => rfl, advisedKings g, advisedKings_mem_PiP hg,
    fun _ => Iff.rfl⟩
  · intro x hx
    obtain ⟨⟨y, hy, hlen⟩, hking⟩ := (hB x).1 hx
    obtain ⟨z, _, hxz, hzy⟩ := hking y hlen
    exact selectorCovers_mem hsel hxz (selectorCovers_mem hsel hzy hy)
  · have hlength : List.length '' A ⊆ List.length '' B := by
      rintro n ⟨y, hy, rfl⟩
      obtain ⟨x, hlen, hking⟩ := exists_selectorKing g y.length
      exact ⟨x, (hB x).2 ⟨⟨y, hy, hlen.symm⟩, hking⟩, hlen⟩
    intro hfinite
    obtain ⟨n, hn⟩ := (hfinite.image List.length).bddAbove
    exact hAinf ((List.finite_length_le Bool n).subset fun x hx => hn (hlength ⟨x, hx, rfl⟩))

-- The empty word is a king at length zero; zero or malformed advice still rejects it.
private example : ([true], []) ∈ advisedKings (fun _ => true) := by
  refine ⟨rfl, fun y hy => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hy
  exact ⟨[], rfl, rfl, rfl⟩

private example : ([false], []) ∉ advisedKings (fun _ => true) := by
  rintro ⟨h, _⟩
  cases h

private example : ([true, false], []) ∉ advisedKings (fun _ => true) := by
  rintro ⟨h, _⟩
  cases h

private example :
    ∃ B ⊆ ({[]} : Set (List Bool))ᶜ, B.Infinite ∧
      B ∈ WithAdvice (PiP 2) encBits (fun _ => 1) :=
  exists_infinite_subset_mem_PiP_two_withAdvice_one_of_mem_PSel
    (P_subset_PSel (compl_mem_P (Set.finite_singleton ([] : List Bool)).mem_P))
    (Set.finite_singleton ([] : List Bool)).infinite_compl

end Cslib.Complexity
