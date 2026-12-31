/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.WPP.Lowness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products
import CslibFrontier.Computability.Complexity.Classes.WPP.Gap

/-!
# Wide gaps with oracle-computable targets

Relativizing `WPP` lets both the gap and the everywhere nonzero, input-dependent target query the
same language oracle. In contrast, `WPPWithFixedTarget` keeps the target in ordinary `FP`.

The target convention is that of [Fenner, Fortnow and Kurtz, §5, discussion after Definition
5.13][FennerFortnowKurtz1994], with [Hemaspaandra et al., Definition 2.4][HemaspaandraEtAl2018]
making explicit the signed integer codomain for ordinary `WPP`. We allow an arbitrary injective
bit-string encoding of inputs and use `encIntBin` for targets. The gap is a difference of two
counts of polynomial-length witnesses. Each verifier and the target computation have a polynomial
clock valid for arbitrary replies, and their correctness is required only for the chosen
language oracle. No equivalence with nondeterministic oracle-machine path gaps is asserted.

## Main definitions

* `Cslib.Complexity.WPPWithOracle`: wide gaps with an input-dependent `FP^A` target.

## Main results

* `Cslib.Complexity.WPPWithFixedTarget_subset_WPPWithOracle`: an ordinary target can ignore the
  oracle.
* `Cslib.Complexity.compl_mem_WPPWithOracle`: complement closure in the verifier model.

## References

* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-Definable Counting Classes*][FennerFortnowKurtz1994]
* [E. Hemaspaandra et al., *The Robustness of LWPP and WPP, with an Application to Graph
  Reconstruction*][HemaspaandraEtAl2018]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}

/-- Wide gaps relative to `A`: zero on nonmembers and an everywhere nonzero binary `FP^A`
target on members. The target depends on the input, not just its encoded length. -/
@[expose] def WPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, ∃ f : α → ℤ, ComputableInPolyTimeWithOracle A f enc encIntBin ∧
    (∀ a, f a ≠ 0) ∧ (∀ a, g a = 0 ∨ g a = f a) ∧ ∀ a, a ∈ L ↔ g a = f a}

/-- The ordinary target can ignore `A`, leaving the gap and target values unchanged. -/
theorem WPPWithFixedTarget_subset_WPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    WPPWithFixedTarget A enc ⊆ WPPWithOracle A enc := fun _ ⟨g, hg, f, hf, hn, hr, hL⟩ =>
  ⟨g, hg, f, hf.computableInPolyTimeWithOracle A, hn, hr, hL⟩

/-- Subtracting the gap from the same target exchanges the accepting and rejecting values. -/
theorem compl_mem_WPPWithOracle (h : L ∈ WPPWithOracle A enc) : Lᶜ ∈ WPPWithOracle A enc := by
  obtain ⟨g, hg, f, hf, hn, hr, hL⟩ := h
  exact ⟨f - g, GapPWithOracle.sub_mem (mem_GapPWithOracle_of_polyTime hf) hg, f, hf, hn,
    fun a => (gap_compl_spec (hn a) (hr a) (hL a)).1,
    fun a => (gap_compl_spec (hn a) (hr a) (hL a)).2⟩

end Cslib.Complexity
