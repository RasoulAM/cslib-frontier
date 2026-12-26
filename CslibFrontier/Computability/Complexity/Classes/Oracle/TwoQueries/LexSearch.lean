/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Search
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.LeastBinary
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Tactic.PolyTime

/-!
# The lexicographically least witness, found with a `SAT` oracle

The search of `Cslib.Complexity.TwoQueries.srch` puts `false` first: it appends `false` to the
prefix found so far whenever the prefix with `false` still has an extension to a witness. With
answers that are right on the questions it asks, the result is therefore not only a witness
(`Cslib.Complexity.TwoQueries.srch_mem`) but the smallest one under `Cslib.BitString.binaryValue`
(`Cslib.Complexity.TwoQueries.srch_lexmin`), hence an `Cslib.BitString.IsLeastBinary` witness
(from which equal-length prefix inequalities follow via
`Cslib.BitString.IsLeastBinary.binaryValue_take_le`). The algorithm of [Fortnow2026, Section 5.4]
finds the last step `i*` of a chain that has an accepting certificate by a binary search followed
by a prefix search; the next layers of the formalization use this one search instead, for the
smallest complement of `i`, which gives the largest `i` and a certificate for it at once.

With the oracle `encCNF '' SAT` the search is polynomial time, and the oracle also decides whether
a witness exists (`Cslib.Complexity.TwoQueries.exists_lexmin_search`).

## Main results

* `Cslib.Complexity.TwoQueries.srch_lexmin`: the search finds the least witness.
* `Cslib.Complexity.TwoQueries.exists_lexmin_search`: for a polynomial-time relation with witnesses
  of polynomial length, a polynomial-time algorithm with requests to `SAT` finds out whether there
  is a witness, and finds the least one.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.BitString Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

section Lexmin

/-- The prefix search, with answers `d s = true` whenever `s ++ [false]` is a prefix of `y`, is at
most `y` at every length. -/
private theorem lexmin_key (d : Str → Bool) {y : Str}
    (hd : ∀ s : Str, s.length < y.length → s ++ [false] <+: y → d s = true) :
    ∀ k ≤ y.length,
      binaryValue ((fun s : Str => s ++ [!d s])^[k] []) ≤ binaryValue (y.take k) := by
  intro k
  induction k with
  | zero => intro _; simp [binaryValue]
  | succ k ih =>
    intro hk
    have hk' : k < y.length := by omega
    have h1 := ih hk'.le
    have hsl := length_iterate_snoc d k
    have htk : y.take (k + 1) = y.take k ++ [y[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk']
      rfl
    rw [Function.iterate_succ_apply', htk, binaryValue_snoc, binaryValue_snoc]
    generalize (fun s : Str => s ++ [!d s])^[k] [] = s at h1 hsl ⊢
    rcases h1.lt_or_eq with hlt | heq
    · have := Bool.toNat_le (!d s)
      omega
    · have hst : s = y.take k :=
        binaryValue_injective_of_length_eq (by rw [hsl, List.length_take_of_le hk'.le]) heq
      have hpre : s ++ [y[k]] <+: y := by
        rw [hst, ← htk]
        exact List.take_prefix _ _
      cases hds : d s
      · have hb : y[k] = true := by
          by_contra hb
          have hbf : y[k] = false := by simpa using hb
          have := hd s (by omega) (hbf ▸ hpre)
          simp [hds] at this
        simp only [Bool.not_false, Bool.toNat_true, hb]
        omega
      · simp only [Bool.not_true, Bool.toNat_false]
        omega

/-- **The search finds the least witness**: when the decision procedure answers `true` on the
questions `s ++ [false]` that are prefixes of a witness `y` of the length of the search, the
result has `binaryValue` at most that of `y`. -/
theorem srch_lexmin {α : Type} {ℓ : Polynomial ℕ} {f : Str × Str → Str}
    {D : α → Str → Bool} {xof : α → Str} {a : α} {y : Str}
    (hy : y.length = ℓ.eval (xof a).length)
    (hD : ∀ s : Str, s.length < y.length → s ++ [false] <+: y →
      D a (f (xof a, s ++ [false])) = true) :
    binaryValue (srch ℓ f D xof a) ≤ binaryValue y := by
  simpa only [srch, ← hy, List.take_length] using
    lexmin_key (fun s => D a (f (xof a, s ++ [false]))) hD y.length le_rfl

end Lexmin

section Oracle

/-- **The least witness of a polynomial-time relation, with a `SAT` oracle.** If `W` is in `P` and
its witnesses have the length of a polynomial, a polynomial-time algorithm with requests to `SAT`
decides whether `x` has a witness, and another finds the least witness of `x` when there is one. -/
theorem exists_lexmin_search {W : Set (Str × Str)} {ℓ : Polynomial ℕ}
    (hW : W ∈ P (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length) :
    ∃ (has : Str → Bool) (find : Str → Str),
      ComputableInPolyTimeWithOracle (encCNF '' SAT : Set Str) has encBits encBool ∧
      ComputableInPolyTimeWithOracle (encCNF '' SAT : Set Str) find encBits encBits ∧
      (∀ x, has x = true ↔ ∃ y, (x, y) ∈ W) ∧
      ∀ x, (∃ y, (x, y) ∈ W) → IsLeastBinary (fun y => (x, y) ∈ W) (find x) := by
  classical
  obtain ⟨f, -, hf, hfE, -⟩ := exists_reduction hW hℓ
  let D : Str → Str → Bool := fun _ w => decide (w ∈ encCNF '' SAT)
  have hmem : ComputableInPolyTimeWithOracle (encCNF '' SAT : Set Str)
      (fun w => decide (w ∈ encCNF '' SAT)) encBits encBool :=
    computableInPolyTimeWithOracle_mem _
  refine ⟨fun x => decide (f (x, []) ∈ encCNF '' SAT), srch ℓ f D id,
    hmem.preprocess (by polytime),
    srch_cipt hf (by polytime) (hmem.preprocess (by polytime)), ?_, ?_⟩
  · intro x
    simp only [decide_eq_true_iff, hfE, Extends, Set.mem_ofPred_eq, List.nil_append]
  · intro x hex
    refine ⟨srch_mem (D := D) (xof := id) (a := x) hℓ hfE (fun _ _ => decide_eq_true_iff) hex,
      fun y hy => ?_⟩
    refine srch_lexmin (D := D) (xof := id) (a := x) (hℓ x y hy) fun s _ hs => ?_
    obtain ⟨t, ht⟩ := hs
    exact decide_eq_true ((hfE x (s ++ [false])).mpr ⟨t, ht ▸ hy⟩)

end Oracle

end Cslib.Complexity.TwoQueries
