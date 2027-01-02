/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.WPP

/-!
# Wide gaps with fixed targets relative to an oracle

`WPPWithFixedTarget` and `LWPPWithFixedTarget` allow the counting gap to consult the oracle
while keeping the nonzero integer target computable in ordinary polynomial time. In the
length-dependent variant the target takes the unary input length. Import `WPP.Lowness` for
oracle elimination and lowness results about these classes.

## Main results

* `WPP_subset_WPPWithFixedTarget` and `LWPP_subset_LWPPWithFixedTarget`: the ordinary counting
  verifier can ignore the oracle, leaving the target unchanged.

## References

[Fenner, Fortnow and Kurtz, *Gap-definable counting classes*, Section 5]
[FennerFortnowKurtz1994], including the fixed-target discussion after Definition 5.13.
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM (ComputableInPolyTime encIntBin encUnary)

variable {α : Type}

/-- Length-dependent wide-gap polynomial time relative to a language oracle `A` with an
unrelativized `FP` target: languages witnessed by a `GapPWithOracle A enc` function taking `0` on
nonmembers and a nonzero polynomial-time unary-length target `f (|enc a|)` (computable without `A`)
on members [Fenner, Fortnow and Kurtz, Section 5][FennerFortnowKurtz1994]. -/
def LWPPWithFixedTarget (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, ∃ f : ℕ → ℤ, ComputableInPolyTime f encUnary encIntBin ∧
    (∀ n, f n ≠ 0) ∧ (∀ a, g a = 0 ∨ g a = f (enc a).length) ∧
    ∀ a, a ∈ L ↔ g a = f (enc a).length}

/-- Wide-gap polynomial time relative to a language oracle `A` with an unrelativized `FP` target:
languages witnessed by a `GapPWithOracle A enc` function taking `0` on nonmembers and a nonzero
polynomial-time target `f a` (computable without `A`) on members
[Fenner, Fortnow and Kurtz, Section 5][FennerFortnowKurtz1994]. -/
def WPPWithFixedTarget (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, ∃ f : α → ℤ, ComputableInPolyTime f enc encIntBin ∧
    (∀ a, f a ≠ 0) ∧ (∀ a, g a = 0 ∨ g a = f a) ∧ ∀ a, a ∈ L ↔ g a = f a}

/-- Ordinary `LWPP` verifiers can ignore every oracle in `LWPPWithFixedTarget`. -/
theorem LWPP_subset_LWPPWithFixedTarget (A : Set (List Bool)) (enc : α ↪ List Bool) :
    LWPP enc ⊆ LWPPWithFixedTarget A enc := fun _ ⟨g, hg, f, hf, hn, hr, hL⟩ =>
  ⟨g, GapP_subset_GapPWithOracle A enc hg, f, hf, hn, hr, hL⟩

/-- Ordinary `WPP` verifiers can ignore every oracle in `WPPWithFixedTarget`. -/
theorem WPP_subset_WPPWithFixedTarget (A : Set (List Bool)) (enc : α ↪ List Bool) :
    WPP enc ⊆ WPPWithFixedTarget A enc := fun _ ⟨g, hg, f, hf, hn, hr, hL⟩ =>
  ⟨g, GapP_subset_GapPWithOracle A enc hg, f, hf, hn, hr, hL⟩

end Cslib.Complexity
