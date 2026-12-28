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

## Main definitions

* `Cslib.Language.reverseDFA`: a DFA for the reversed language.
* `Cslib.Language.decidableLeftDecodableAccepts`: the decision procedure for `L_ldecodable`.

## Main results

* `Cslib.Language.accepts_reverseDFA`: `reverseDFA M` accepts the reversal of `M.accepts`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

universe u v

variable {α : Type u} {σ : Type v} (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- The reversal automaton of `M`: the subset construction on the reversed transitions. A state
is a set of states of `M`; it starts at the accepting states of `M` and accepts when it contains
the start state of `M`. -/
def reverseDFA [Fintype σ] [DecidableEq σ] : DFA α (Finset σ) where
  step S a := Finset.univ.filter fun p => M.step p a ∈ S
  start := Finset.univ.filter (· ∈ M.accept)
  accept := {S | M.start ∈ S}

instance instDecidableMemAcceptReverseDFA [Fintype σ] [DecidableEq σ] :
    DecidablePred (· ∈ (reverseDFA M).accept) :=
  fun S => inferInstanceAs (Decidable (M.start ∈ S))

/-- From `S`, `reverseDFA M` reaches on `w` the set of states from which `M` reaches `S` on the
reversal of `w`. -/
theorem reverseDFA_evalFrom [Fintype σ] [DecidableEq σ] (S : Finset σ) (w : List α) :
    (reverseDFA M).evalFrom S w = Finset.univ.filter fun p => M.evalFrom p w.reverse ∈ S := by
  induction w generalizing S with
  | nil =>
    ext p
    exact (Finset.mem_filter_univ p).symm
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    ext p
    simp [reverseDFA, DFA.evalFrom_append_singleton]

/-- `reverseDFA M` accepts the reversal of the language of `M`. -/
theorem accepts_reverseDFA [Fintype σ] [DecidableEq σ] :
    (reverseDFA M).accepts = M.accepts.reverse := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, reverseDFA_evalFrom, Language.mem_reverse, DFA.mem_accepts]
  simp [reverseDFA, DFA.eval]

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
