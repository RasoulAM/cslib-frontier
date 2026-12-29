/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.UniformMaximal
public import CslibFrontier.Computability.Languages.ContextFreeFiniteness
import CslibFrontier.Computability.Languages.Code.Finiteness
import Mathlib.Data.Set.Finite.List

/-!
# Deciding hypercodes and uniform codes for context-free languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] marks the
classes `L_h` of hypercodes and `L_u` of uniform codes as decidable "always" (remark: "always
finite"), for languages `L ⊆ X⁺` given in some constructive way (§9, p. 575, footnote 40). The
table names no language class for this row. This module proves decidability for languages given
by context-free grammars (a Mathlib `ContextFreeGrammar` with decidable equality on nonterminals,
or a `Cslib.Language.ListGrammar`, which covers the linear grammars) over a finite alphabet. The
regular case is decided elsewhere (`instDecidableIsHypercodeAccepts`,
`decidableExistsForallLengthEqAccepts`). The table's unrestricted "always", for any effectively
given language, is not formalized: read literally, it cannot hold for every such presentation.

`IsHypercode` has no `L ⊆ X⁺` condition, so it holds for `{ε}`, while the source defines `L_h` only
for subsets of `X⁺`; on such subsets the two agree. `IsUniformCode` excludes `ε`.

A hypercode over a finite alphabet is finite (Theorem 6.2(e), `IsHypercode.finite`), and so is a
uniform code (its words have one length). Hence `g.language` is a hypercode (a uniform code) iff it
is finite and the finite set of its words shorter than the pumping length
(`Cslib.ForMathlib.ContextFreeGrammar.shortLanguage`) is one. Finiteness is decidable
(`Cslib.ForMathlib.ContextFreeGrammar.decidableFiniteLanguage`), hypercodes among finite sets are
decided by `decidableIsHypercode`, and uniform codes among finite sets by comparing lengths. The
table cites no procedure; this procedure is not taken from the source.

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet.

## Main results

* `Cslib.Language.isHypercode_language_iff`, `Cslib.Language.isUniformCode_language_iff`: the
  reductions to finite sets.
* `Cslib.Language.decidableIsHypercodeLanguage`, `Cslib.Language.decidableIsUniformCodeLanguage`
  and their `ListGrammar` versions: the decision procedures.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.ForMathlib.ContextFreeGrammar

variable {α : Type*}

/-- A uniform code over a finite alphabet is finite. -/
theorem IsUniformCode.finite [Finite α] {L : Set (List α)} (h : IsUniformCode L) : L.Finite := by
  obtain ⟨n, -, hn⟩ := h
  exact (List.finite_length_eq α n).subset hn

/-- A finite set is a uniform code iff its words are nonempty and have the same length. -/
theorem isUniformCode_coe_iff (S : Finset (List α)) :
    IsUniformCode (S : Set (List α)) ↔
      ∀ w ∈ S, 0 < w.length ∧ ∀ w' ∈ S, w'.length = w.length := by
  constructor
  · rintro ⟨n, hn, h⟩ w hw
    exact ⟨by rw [h w hw]; exact hn, fun w' hw' => (h w' hw').trans (h w hw).symm⟩
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨w.length, (h w hw).1, fun w' hw' => (h w hw).2 w' hw'⟩

instance decidableIsUniformCodeFinset (S : Finset (List α)) :
    Decidable (IsUniformCode (S : Set (List α))) :=
  decidable_of_iff _ (isUniformCode_coe_iff S).symm

variable {T : Type*} [Fintype T] [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]

/-- The language of `g` is a hypercode iff it is finite and its words shorter than the pumping
length form a hypercode. -/
theorem isHypercode_language_iff :
    IsHypercode (g.language : Set (List T)) ↔ (g.language : Set (List T)).Finite ∧
      IsHypercode (shortLanguage g (pumpingBound g) : Set (List T)) := by
  refine ⟨fun h => ⟨h.finite, ?_⟩, fun ⟨hf, h⟩ => ?_⟩
  · rwa [coe_shortLanguage_of_finite g h.finite]
  · rwa [← coe_shortLanguage_of_finite g hf]

/-- The language of `g` is a uniform code iff it is finite and its words shorter than the pumping
length form a uniform code. -/
theorem isUniformCode_language_iff :
    IsUniformCode (g.language : Set (List T)) ↔ (g.language : Set (List T)).Finite ∧
      IsUniformCode (shortLanguage g (pumpingBound g) : Set (List T)) := by
  refine ⟨fun h => ⟨h.finite, ?_⟩, fun ⟨hf, h⟩ => ?_⟩
  · rwa [coe_shortLanguage_of_finite g h.finite]
  · rwa [← coe_shortLanguage_of_finite g hf]

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_h` ("always"), for context-free `L`.** Whether a
context-free language over a finite alphabet is a hypercode is decidable. -/
instance decidableIsHypercodeLanguage : Decidable (IsHypercode (g.language : Set (List T))) :=
  decidable_of_iff _ (isHypercode_language_iff g).symm

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_u` ("always"), for context-free `L`.** Whether a
context-free language over a finite alphabet is a uniform code is decidable. -/
instance decidableIsUniformCodeLanguage :
    Decidable (IsUniformCode (g.language : Set (List T))) :=
  decidable_of_iff _ (isUniformCode_language_iff g).symm

namespace ListGrammar

/-- Whether the language of a grammar given by a list of rules (for instance a linear grammar) is
a hypercode is decidable. -/
instance decidableIsHypercodeLanguage (G : ListGrammar T) :
    Decidable (IsHypercode (G.toGrammar.language : Set (List T))) :=
  decidable_of_iff (IsHypercode (G.toCFG.language : Set (List T))) (by rw [toCFG_eq_toGrammar])

/-- Whether the language of a grammar given by a list of rules (for instance a linear grammar) is
a uniform code is decidable. -/
instance decidableIsUniformCodeLanguage (G : ListGrammar T) :
    Decidable (IsUniformCode (G.toGrammar.language : Set (List T))) :=
  decidable_of_iff (IsUniformCode (G.toCFG.language : Set (List T))) (by rw [toCFG_eq_toGrammar])

end ListGrammar

end Cslib.Language
