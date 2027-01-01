/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fin/Tuple/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Finset

/-!
# Products over the tuples with entries in a finite set

A product over the tuples of `Fin (n + 1)` with all entries in a finite set `s` is a product over
the last entry and over the tuples of the first `n` entries
(`Cslib.ForMathlib.Fin.prod_piFinset_const_snoc`).

## Main results

* `Cslib.ForMathlib.Fin.prod_piFinset_const_snoc`, `Cslib.ForMathlib.Fin.sum_piFinset_const_snoc`:
  splitting off the last entry.
* `Cslib.ForMathlib.Finset.expect_piFinset_avg_eq`: unbiasedness of coordinate averages over a
  Cartesian power `S ^ ι`.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the sums over the cuts of
the letters of the tapes in the evaluator of the proof of Theorem J.3 (p. 54); source module
`Nc.Grp.SumSeg`.
-/

public section

open Finset

namespace Cslib.ForMathlib.Fin

/-- A product over the tuples of `Fin (n + 1)` with entries in `s` is a product over the last
entry and over the tuples of the first `n` entries. -/
@[to_additive /-- A sum over the tuples of `Fin (n + 1)` with entries in `s` is a sum over the
last entry and over the tuples of the first `n` entries. -/]
theorem prod_piFinset_const_snoc {β M : Type*} [CommMonoid M] {n : ℕ} (s : Finset β)
    (f : (Fin (n + 1) → β) → M) :
    ∏ X ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s), f X =
      ∏ Y ∈ s, ∏ X ∈ Fintype.piFinset (fun _ : Fin n => s), f (Fin.snoc X Y) := by
  classical
  have h := Finset.filter_piFinset_eq_map_snocEquiv (fun _ : Fin (n + 1) => s) fun _ => True
  simp only [filter_true] at h
  rw [h, prod_map, prod_product]
  rfl

end Cslib.ForMathlib.Fin

namespace Cslib.ForMathlib.Finset

open scoped BigOperators

/-- Unbiasedness of i.i.d. uniform coordinate averages over a Cartesian power `S ^ ι`: for any
finite set `S` and nonempty finite index type `ι`, averaging `𝔼 j : ι, g (s j)` over `s ∈ S ^ ι`
equals `𝔼 a ∈ S, g a`. -/
theorem expect_piFinset_avg_eq {α ι M : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [AddCommMonoid M] [Module ℚ≥0 M] (S : Finset α) (g : α → M) :
    𝔼 s ∈ Fintype.piFinset (fun _ : ι => S), 𝔼 j : ι, g (s j) = 𝔼 a ∈ S, g a := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hpi : Fintype.piFinset (fun _ : ι => (∅ : Finset α)) = ∅ :=
      eq_empty_of_forall_notMem fun s hs =>
        notMem_empty _ (Fintype.mem_piFinset.mp hs (Classical.arbitrary ι))
    simp only [hpi, expect_empty]
  have hcoord (j : ι) :
      𝔼 s ∈ Fintype.piFinset (fun _ : ι => S), g (s j) = 𝔼 a ∈ S, g a := by
    let rest := Fintype.piFinset fun _ : {i : ι // i ≠ j} => S
    have hrest_ne : rest.Nonempty :=
      ⟨fun _ => hS.choose, Fintype.mem_piFinset.mpr fun _ => hS.choose_spec⟩
    have heq : 𝔼 s ∈ Fintype.piFinset (fun _ : ι => S), g (s j) =
        𝔼 p ∈ S ×ˢ rest, g p.1 :=
      Finset.expect_equiv (Equiv.piSplitAt j fun _ => α) (fun s => by
        simp only [rest, mem_product, Fintype.mem_piFinset, Equiv.piSplitAt_apply]
        exact ⟨fun h => ⟨h j, fun i => h i.val⟩, fun ⟨h1, h2⟩ i => by
          by_cases hi : i = j
          · exact hi ▸ h1
          · exact h2 ⟨i, hi⟩⟩) (fun _ _ => rfl)
    rw [heq, Finset.expect_product]
    exact Finset.expect_congr rfl fun a _ => by
      dsimp only
      exact Finset.expect_const hrest_ne _
  rw [Finset.expect_comm, Finset.expect_congr rfl fun j _ => hcoord j, Fintype.expect_const]

end Cslib.ForMathlib.Finset
