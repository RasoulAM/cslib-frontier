/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularDecipheringDelay
public import Mathlib.Data.Fintype.Powerset

/-!
# Deciding left decodable codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
class `L_ldecodable` of left decodable codes as decidable for regular languages, citing [20].
Left decodability is defined by duality (p. 539): a code `K` is left decodable if its reversal
has a finite deciphering delay (`HasDecipheringDelay K.reverse d` for some `d`, as in
`CslibFrontier.Computability.Languages.Code.Precircular`). This module proves the
`L_ldecodable` entry: for a finite DFA `M` over a finite alphabet, it is decidable whether
`M.accepts` is a left decodable code (`decidableLeftDecodableAccepts`).

The procedure (original; the table cites [20] and gives no procedure) builds a DFA
`reverseDFA M` for the reversed language by the subset construction on the reversed transitions
of `M`: its state after reading `w` from `S` is the set of states from which `M` reaches `S` on
the reversal of `w` (`reverseDFA_evalFrom`), so it accepts `M.accepts.reverse`
(`accepts_reverseDFA`). Since a language is a code iff its reversal is
(`isUniquelyDecodable_reverse_iff`), the bounded-delay procedure
`decidableRightDecodableAccepts` for `reverseDFA M` decides the question.

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet.

The reversal automaton `reverseDFA` and its lemmas are in
`CslibFrontier.Computability.Languages.Code.RegularDecision`.

## Main definitions

* `Cslib.Language.decidableLeftDecodableAccepts`: the decision procedure for `L_ldecodable`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

universe u v

variable {α : Type u} {σ : Type v} (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_ldecodable`.** Whether the language of a
finite DFA over a finite alphabet is a code whose reversal has a finite deciphering delay (a left
decodable code, defined by duality on p. 539) is decidable. The procedure is original; the table
cites [20] and gives no procedure. -/
def decidableLeftDecodableAccepts [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (IsUniquelyDecodable (M.accepts : Set (List α)) ∧
      ∃ d, HasDecipheringDelay (M.accepts.reverse : Set (List α)) d) :=
  @decidable_of_iff _ _ (by rw [accepts_reverseDFA, isUniquelyDecodable_reverse_iff])
    (decidableRightDecodableAccepts (σ := Finset σ) (reverseDFA M))

end Cslib.Language
