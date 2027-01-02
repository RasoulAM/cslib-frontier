/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Atom
public import CslibFrontier.Logics.FirstOrder.Ordered.Tuple
public import CslibFrontier.Logics.FirstOrder.Vocabulary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unary header and unframed lexicographic relation tables

In [Libkin2004, (6.1)–(6.2), p. 88], each relation contributes one bit per tuple,
in lexicographic order. For example, on two elements a binary relation contributes the
bits for `(0,0), (0,1), (1,0), (1,1)` in that order. There are no separators between
tables. The header `0ⁿ1` makes the total length strictly increasing even if the vocabulary
is empty. This is not the framed, colexicographic `Cslib.Logic.encStructure` machine input.

## Main definitions

* `Cslib.Logic.Vocabulary.lexAtomEquiv`: positions in the concatenated tables.
* `Cslib.Logic.Vocabulary.encodeLex`: the header followed by those tables.

## Main results

* `Cslib.Logic.Vocabulary.strictMono_lexLength`: length determines cardinality.
* `Cslib.Logic.Vocabulary.ofFn_eq_encodeLex_iff`: an exact test at a possible length.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], §6.1.
-/

public section

namespace Cslib.Logic.Vocabulary

open FO (Atom)

variable {L : FirstOrder.Language} (v : Vocabulary L) {n : ℕ}

/-- The length of `0ⁿ1` followed by one table of `n ^ k` bits per `k`-ary symbol. -/
abbrev lexLength (n : ℕ) : ℕ :=
  n + 1 + ∑ i, n ^ v.arity i

/-- No two cardinalities give the same input length, even with only nullary symbols. -/
theorem strictMono_lexLength : StrictMono v.lexLength := by
  intro m n h
  unfold lexLength
  have : (∑ i, m ^ v.arity i) ≤ ∑ i, n ^ v.arity i :=
    Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_left h.le _
  omega

/-- Number facts by symbol, then by tuple with the first coordinate most significant.
`finSigmaFinEquiv` adds the lengths of all preceding tables. -/
@[expose] def lexAtomEquiv (n : ℕ) : Atom L n ≃ Fin (∑ i, n ^ v.arity i) :=
  (Equiv.sigmaCongr (β₁ := fun i => Fin (n ^ v.arity i))
    (β₂ := fun r : Σ k, L.Relations k => Fin r.1 → Fin n)
    v.symbol (fun _ => FO.Ordered.lexEquiv.symm)).symm.trans finSigmaFinEquiv

/-- The unary header `0ⁿ1` and the raw lexicographic truth tables, with no framing bits. -/
@[expose] def encodeLex (x : Atom L n → Bool) : List Bool :=
  List.replicate n false ++ true :: List.ofFn (x ∘ (v.lexAtomEquiv n).symm)

/-- The length depends on the arities and the universe, not on the truth values. -/
theorem length_encodeLex (x : Atom L n → Bool) : (v.encodeLex x).length = v.lexLength n := by
  simp only [encodeLex, List.length_append, List.length_replicate, List.length_cons,
    List.length_ofFn, lexLength]
  omega

/-- At a possible length the header is the only restriction on the bits. The remaining
positions supply all atomic facts, including the single bit for each nullary relation. -/
theorem ofFn_eq_encodeLex_iff (y : Fin (v.lexLength n) → Bool) (x : Atom L n → Bool) :
    List.ofFn y = v.encodeLex x ↔
      (∀ i : Fin (n + 1), y (Fin.castAdd (∑ j, n ^ v.arity j) i) = decide (i = Fin.last n)) ∧
      y ∘ Fin.natAdd (n + 1) ∘ v.lexAtomEquiv n = x := by
  let head := fun i : Fin (n + 1) => decide (i = Fin.last n)
  have hh : List.ofFn head = List.replicate n false ++ [true] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [head, Fin.castSucc_ne_last, List.ofFn_const]
  have he : v.encodeLex x = List.ofFn (Fin.append head (x ∘ (v.lexAtomEquiv n).symm)) := by
    rw [List.ofFn_fin_append, hh, List.append_assoc, List.singleton_append, encodeLex]
  rw [he, List.ofFn_inj]
  constructor
  · rintro rfl
    exact ⟨fun i => Fin.append_left _ _ i, funext fun a => by simp⟩
  rintro ⟨h, rfl⟩
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact h i
  | right j => simp

end Cslib.Logic.Vocabulary
