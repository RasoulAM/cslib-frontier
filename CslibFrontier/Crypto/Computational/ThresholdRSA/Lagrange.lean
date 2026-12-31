/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Protocols.ThresholdRSA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# List-indexed integer Lagrange weights at zero

Provides executable list-indexed integer-cleared Lagrange weight definitions matching
`Cslib.Crypto.Protocols.ThresholdRSA.lagrangeInt`, their exact agreement theorem, and their
uniform polynomial-time Turing machine certificates, independent of RSA scheme definitions.

## Main definitions

* `Cslib.Crypto.ThresholdRSA.lagrangeNumList`: list-indexed Lagrange numerator product at `0`.
* `Cslib.Crypto.ThresholdRSA.lagrangeDenomList`: list-indexed Lagrange denominator product at `0`.
* `Cslib.Crypto.ThresholdRSA.lagrangeIntList`: list-indexed integer-cleared Lagrange weight
  `((n! : ℤ) / denom) * num`.

## Main results

* `Cslib.Crypto.ThresholdRSA.lagrangeIntList_eq`: exact agreement with
  `Protocols.ThresholdRSA.lagrangeInt` for any duplicate-free list bounded by `n` representing `S`.
* `Cslib.Crypto.ThresholdRSA.computableInPolyTime_lagrangeIntList`: uniform polynomial-time
  certificate for unary `n`, unary `indices`, and unary `i`.
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Turing.MultiTapeTM Protocols.ThresholdRSA

/-- List-indexed Lagrange numerator product `∏ j ∈ indices \ {i}, (j + 1 : ℤ)`. -/
@[expose] def lagrangeNumList (indices : List ℕ) (i : ℕ) : ℤ :=
  ((indices.filter (fun j => j != i)).map (fun (j : ℕ) => (j : ℤ) + 1)).prod

/-- List-indexed Lagrange denominator product `∏ j ∈ indices \ {i}, (j - i : ℤ)`. -/
@[expose] def lagrangeDenomList (indices : List ℕ) (i : ℕ) : ℤ :=
  ((indices.filter (fun j => j != i)).map (fun (j : ℕ) => (j : ℤ) - (i : ℤ))).prod

/-- List-indexed integer-cleared Lagrange weight at `0`: `((n! : ℤ) / denom) * num`. -/
@[expose] def lagrangeIntList (n : ℕ) (indices : List ℕ) (i : ℕ) : ℤ :=
  ((Nat.factorial n : ℤ) / lagrangeDenomList indices i) * lagrangeNumList indices i

private theorem finset_prod_fin_eq_list_map_prod {n : ℕ} {indices : List ℕ}
    (hnodup : indices.Nodup) (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) (f : ℕ → ℤ) :
    ((indices.filter (fun j => j != i.val)).map f).prod = ∏ j ∈ S.erase i, f j.val := by
  have hfnodup : (indices.filter (fun j => j != i.val)).Nodup := hnodup.filter _
  rw [← List.prod_toFinset f hfnodup]
  have himg : (indices.filter (fun j => j != i.val)).toFinset = (S.erase i).image Fin.val := by
    ext k
    simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro ⟨hkmem, hkne⟩
      refine ⟨⟨k, hbound k hkmem⟩, ⟨fun h => hkne (congrArg Fin.val h), (hS _).mpr hkmem⟩, rfl⟩
    · rintro ⟨j, ⟨hjne, hjS⟩, rfl⟩
      exact ⟨(hS j).mp hjS, fun h => hjne (Fin.ext h)⟩
  rw [himg, Finset.prod_image fun a _ b _ h => Fin.ext h]

private theorem lagrangeNumList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeNumList indices i.val = lagrangeNum n S i :=
  finset_prod_fin_eq_list_map_prod hnodup hbound hS i (fun j => (j : ℤ) + 1)

private theorem lagrangeDenomList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeDenomList indices i.val = lagrangeDenom n S i :=
  finset_prod_fin_eq_list_map_prod hnodup hbound hS i (fun j => (j : ℤ) - (i.val : ℤ))

/-- `lagrangeIntList` agrees with `Protocols.ThresholdRSA.lagrangeInt` for any duplicate-free
index list bounded by `n` representing the finset `S`. -/
theorem lagrangeIntList_eq {n : ℕ} {indices : List ℕ} (hnodup : indices.Nodup)
    (hbound : ∀ j ∈ indices, j < n) {S : Finset (Fin n)}
    (hS : ∀ j : Fin n, j ∈ S ↔ j.val ∈ indices) (i : Fin n) :
    lagrangeIntList n indices i.val = lagrangeInt n S i := by
  unfold lagrangeIntList lagrangeInt
  rw [lagrangeDenomList_eq hnodup hbound hS i, lagrangeNumList_eq hnodup hbound hS i]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeNumList {α : Type} {enc : α ↪ List Bool}
    {indices : α → List ℕ} {i : α → ℕ}
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeNumList (indices a) (i a)) enc encIntBin := by
  realize_ppt [lagrangeNumList]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeDenomList {α : Type} {enc : α ↪ List Bool}
    {indices : α → List ℕ} {i : α → ℕ}
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeDenomList (indices a) (i a)) enc encIntBin := by
  realize_ppt [lagrangeDenomList]

attribute [local fun_prop] ComputableInPolyTime.binary_factorial

/-- `lagrangeIntList` is computable in uniform polynomial time for unary `n`, unary index list
`indices`, and unary evaluation index `i`. -/
@[fun_prop]
theorem computableInPolyTime_lagrangeIntList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {indices : α → List ℕ} {i : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hindices : ComputableInPolyTime indices enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => lagrangeIntList (n a) (indices a) (i a)) enc encIntBin := by
  realize_ppt [lagrangeIntList]

end Cslib.Crypto.ThresholdRSA
