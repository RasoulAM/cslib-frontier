/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Parsing.Earley
public import CslibFrontier.Computability.Languages.ContextFreePumping
public import CslibFrontier.Computability.Languages.LinearGrammar
public import Mathlib.Data.Fintype.Vector
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Set.Finite.List

/-!
# Finiteness of context-free languages is decidable

Let `p = pumpingBound g` be the explicit pumping length of a context-free grammar `g`
(`Cslib.ForMathlib.ContextFreeGrammar.pumping_lemma_of_le`). A word of `g.language` of length at
least `p` can be pumped up, so the language is infinite; and pumping down a shortest such word
shows that one of length in `[p, 2p)` exists. Hence `g.language` is finite iff it has no word of
length in `[p, 2p)`, and then it consists of its words shorter than `p`. Over a finite alphabet
both conditions are checked by enumerating the words of bounded length and testing membership with
the Earley recognizer (`Cslib.Algorithms.Lean.Parsing.decidableMemLanguage`). This is the standard
decision procedure for finiteness of context-free languages [BarHillelPerlesShamir1961].

Grammars given as a `Cslib.Language.ListGrammar` (which include the linear grammars) are converted
by `Cslib.Language.ListGrammar.toCFG` (in `CslibFrontier.Computability.Languages.LinearGrammar`), a
computable presentation of `Cslib.Language.ListGrammar.toGrammar`.

## Main definitions

* `Cslib.ForMathlib.ContextFreeGrammar.shortLanguage`: the words of `g.language` shorter than `n`,
  as a `Finset`.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.infinite_language_of_le`: a word of length at least the
  pumping length makes the language infinite.
* `Cslib.ForMathlib.ContextFreeGrammar.finite_language_iff`: the language is finite iff all its
  words are shorter than the pumping length.
* `Cslib.ForMathlib.ContextFreeGrammar.coe_shortLanguage_of_finite`: a finite language is the set
  of its words shorter than the pumping length.
* `Cslib.ForMathlib.ContextFreeGrammar.decidableFiniteLanguage`,
  `Cslib.Language.ListGrammar.decidableFiniteLanguage`: finiteness is decidable.

## References

* [Y. Bar-Hillel, M. Perles, and E. Shamir, *On Formal Properties of Simple Phrase Structure
  Grammars*][BarHillelPerlesShamir1961]
-/

public section

namespace Cslib.ForMathlib.ContextFreeGrammar

open Cslib.Algorithms.Lean.Parsing

variable {T : Type*} (g : ContextFreeGrammar T) [DecidableEq g.NT]

private theorem length_add_pos {v y : List T} (h : v ++ y ≠ []) : 0 < v.length + y.length := by
  rw [← List.length_append]
  exact List.length_pos_iff.mpr h

/-- A word of `g.language` of length at least `pumpingBound g` makes `g.language` infinite. -/
theorem infinite_language_of_le {w : List T} (hw : w ∈ g.language)
    (hp : pumpingBound g ≤ w.length) : (g.language : Set (List T)).Infinite := by
  obtain ⟨u, v, x, y, z, -, -, hvy, hk⟩ := pumping_lemma_of_le g le_rfl w hw hp
  have hpos : 0 < v.length + y.length := length_add_pos hvy
  refine Set.infinite_of_injective_forall_mem (f := fun k => u ++ (List.replicate k v).flatten ++
    x ++ (List.replicate k y).flatten ++ z) (fun k₁ k₂ h => ?_) hk
  have := congrArg List.length h
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul] at this
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- If `g.language` has a word of length at least `p = pumpingBound g`, it has one of length in
`[p, 2p)`: pump down a shortest one. -/
theorem exists_mem_language_lt_two_mul {w : List T} (hw : w ∈ g.language)
    (hp : pumpingBound g ≤ w.length) :
    ∃ w' ∈ g.language, pumpingBound g ≤ w'.length ∧ w'.length < 2 * pumpingBound g := by
  classical
  have hex : ∃ n, ∃ w' ∈ g.language, pumpingBound g ≤ w'.length ∧ w'.length = n :=
    ⟨_, w, hw, hp, rfl⟩
  obtain ⟨w', hw', hp', hn⟩ := Nat.find_spec hex
  refine ⟨w', hw', hp', ?_⟩
  by_contra hlt
  obtain ⟨u, v, x, y, z, rfl, hlen, hvy, hk⟩ := pumping_lemma_of_le g le_rfl w' hw' hp'
  have h0 := hk 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at h0
  have hpos : 0 < v.length + y.length := length_add_pos hvy
  simp only [List.length_append] at hn hlen hlt
  have hp0 : pumpingBound g ≤ (u ++ x ++ z).length := by
    simp only [List.length_append]
    omega
  have hmin := Nat.find_min' hex ⟨_, h0, hp0, rfl⟩
  simp only [List.length_append] at hmin
  omega

/-- **Finiteness by the pumping length**: `g.language` is finite iff all its words are shorter
than `pumpingBound g`. No finite alphabet is needed: the rules use only finitely many terminals
(`ContextFreeGrammar.exists_finset_terminal`). -/
theorem finite_language_iff :
    (g.language : Set (List T)).Finite ↔ ∀ w ∈ g.language, w.length < pumpingBound g := by
  refine ⟨fun h w hw => ?_, fun h => ?_⟩
  · by_contra hlt
    exact infinite_language_of_le g hw (not_lt.mp hlt) h
  · obtain ⟨S, hS⟩ := g.exists_finset_terminal
    refine ((List.finite_length_lt S (pumpingBound g)).image (List.map Subtype.val)).subset
      fun w hw => ?_
    exact ⟨w.pmap Subtype.mk (hS w hw), List.length_pmap.trans_lt (h w hw), by simp [List.map_pmap]⟩

variable [Fintype T] [DecidableEq T]

/-- The words of `g.language` shorter than `n`. -/
@[expose] def shortLanguage (n : ℕ) : Finset (List T) :=
  (Finset.range n).biUnion fun k =>
    ({x : List.Vector T k | x.toList ∈ g.language} : Finset _).image List.Vector.toList

theorem mem_shortLanguage {n : ℕ} {w : List T} :
    w ∈ shortLanguage g n ↔ w ∈ g.language ∧ w.length < n := by
  simp only [shortLanguage, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, x, hx, rfl⟩
    exact ⟨hx, by simpa using hk⟩
  · rintro ⟨hw, hlen⟩
    exact ⟨w.length, hlen, ⟨w, rfl⟩, hw, rfl⟩

/-- A finite `g.language` is the set of its words shorter than `pumpingBound g`. -/
theorem coe_shortLanguage_of_finite (h : (g.language : Set (List T)).Finite) :
    (shortLanguage g (pumpingBound g) : Set (List T)) = g.language :=
  Set.ext fun w => by
    rw [Finset.mem_coe, mem_shortLanguage]
    exact ⟨And.left, fun hw => ⟨hw, (finite_language_iff g).mp h w hw⟩⟩

/-- `g.language` is finite iff it has no word of length in `[p, 2p)`, `p = pumpingBound g`. -/
theorem finite_language_iff_shortLanguage :
    (g.language : Set (List T)).Finite ↔
      ∀ w ∈ shortLanguage g (2 * pumpingBound g), w.length < pumpingBound g := by
  rw [finite_language_iff]
  refine ⟨fun h w hw => h w ((mem_shortLanguage g).mp hw).1, fun h w hw => ?_⟩
  by_contra hlt
  obtain ⟨w', hw', hp', hlt'⟩ := exists_mem_language_lt_two_mul g hw (not_lt.mp hlt)
  exact absurd (h w' ((mem_shortLanguage g).mpr ⟨hw', hlt'⟩)) (not_lt.mpr hp')

/-- **Finiteness of context-free languages is decidable** over a finite alphabet. -/
instance decidableFiniteLanguage : Decidable (g.language : Set (List T)).Finite :=
  decidable_of_iff _ (finite_language_iff_shortLanguage g).symm

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib.Language.ListGrammar

variable {T : Type*} [DecidableEq T]

/-- Finiteness of the language of a grammar given by a list of rules is decidable. -/
instance decidableFiniteLanguage [Fintype T] (G : ListGrammar T) :
    Decidable (G.toGrammar.language : Set (List T)).Finite :=
  decidable_of_iff (G.toCFG.language : Set (List T)).Finite (by rw [toCFG_eq_toGrammar])

end Cslib.Language.ListGrammar
