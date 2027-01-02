/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FewP
public import CslibFrontier.Computability.Complexity.Classes.SPP
import CslibFrontier.Computability.Complexity.Classes.SharpP.Choose
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.Choose.Alternating

/-!
# FewP is in SPP

`FewP ⊆ SPP` [Köbler, Schöning, Toda and Torán][KoeblerSchoeningTodaToran1992], in the gap
formulation of [Fenner, Fortnow and Kurtz][FennerFortnowKurtz1994]. If `f ∈ #P` satisfies
`f a ≤ q(|enc a|)`, then the alternating binomial sum
`∑ k ∈ range (q(|enc a|) + 1), (-1) ^ k * C(f a, k)` lies in `GapP` by `SharpP.choose_mem` and
`GapP.sum_range_mem`, and equals `1` when `f a = 0` and `0` when `f a > 0`. Subtracting it from `1`
gives the `GapP` characteristic function witnessing `SPP`.

## Main results

* `Cslib.Complexity.FewP_subset_SPP`: **`FewP ⊆ SPP`**.

## References

* [J. Köbler, U. Schöning, S. Toda, J. Torán, *Turing machines with few accepting computations
  and low sets for PP*][KoeblerSchoeningTodaToran1992]
* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **`FewP ⊆ SPP`** [Köbler, Schöning, Toda and Torán][KoeblerSchoeningTodaToran1992],
[Fenner, Fortnow and Kurtz][FennerFortnowKurtz1994]. For a `FewP` witness `f ∈ #P` bounded by a
polynomial `q`, the `GapP` function `a ↦ 1 - ∑ k ≤ q(|enc a|), (-1) ^ k * C(f a, k)` equals `1` on
members and `0` on nonmembers. -/
theorem FewP_subset_SPP : FewP enc ⊆ SPP enc := by
  rintro A ⟨f, hf, q, hq, hA⟩
  let r : α → ℕ := fun a => q.eval (enc a).length + 1
  have hr : ComputableInPolyTime r enc encUnary := by
    dsimp only [r]
    fun_prop
  have hchoose : (fun x : α × ℕ => (f x.1).choose x.2) ∈ SharpP (encProd enc encUnary) :=
    SharpP.choose_mem (SharpP.comp_mem hf (.fst enc encUnary)) (.snd enc encUnary)
  have hsign : ComputableInPolyTime (fun x : α × ℕ => (-1 : ℤ) ^ x.2)
      (encProd enc encUnary) encIntBin := by fun_prop
  have hsum : (fun a => ∑ k ∈ range (r a), (-1 : ℤ) ^ k * ((f a).choose k : ℤ)) ∈ GapP enc :=
    GapP.sum_range_mem
      (GapP.mul_mem (mem_GapP_of_polyTime hsign) (SharpP.natCast_mem_GapP hchoose)) hr
  have hval (a : α) :
      ∑ k ∈ range (r a), (-1 : ℤ) ^ k * ((f a).choose k : ℤ) = if f a = 0 then 1 else 0 := by
    simpa only [r, Nat.range_succ_eq_Icc_zero, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one] using
      Cslib.ForMathlib.sum_Icc_alternating_choose_mul_choose (R := ℤ) (hq a) 0
  refine ⟨1 - _, GapP.sub_mem' GapP.one_mem hsum, fun a => ?_, fun a => ?_⟩
  · simp only [Pi.sub_apply, Pi.one_apply, hval a]
    split_ifs <;> omega
  · simp only [hA a, Pi.sub_apply, Pi.one_apply, hval a]
    split_ifs with h <;> simp [h, Nat.pos_iff_ne_zero]

end Cslib.Complexity
