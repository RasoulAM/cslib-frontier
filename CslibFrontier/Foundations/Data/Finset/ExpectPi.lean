/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Expect.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Products of uniform averages

A product of uniform averages is the uniform average of the products over the whole (dependent)
function space (`Cslib.ForMathlib.Fintype.prod_expect`), the counterpart for `𝔼` of
`Fintype.prod_sum`: the coordinates of a uniformly random function `∀ j, α j` are independent and
uniform. Its special case for a function of a single coordinate is `Finset.expect_pi_eval`
(`CslibFrontier.Foundations.Probability.CoordinateExpectation`).

## Main results

- `Cslib.ForMathlib.Fintype.prod_expect`: `∏ j, 𝔼 a, g j a = 𝔼 y : ∀ j, α j, ∏ j, g j (y j)`.
- `Cslib.ForMathlib.Fintype.prod_expect_subset`:
  `∏ j ∈ S, 𝔼 a, g j a = 𝔼 y : ∀ j, α j, ∏ j ∈ S, g j (y j)`.
- `Cslib.ForMathlib.Fintype.expect_prod_coord_eq_pow`: coordinatewise product expectation over
  `ι → κ → α` factors as `(𝔼 v : ι → α, f v) ^ Fintype.card κ`.
-/

public section

open Finset Fintype
open scoped BigOperators

namespace Cslib.ForMathlib.Fintype

/-- **Independence of the coordinates of a uniform function**: a product of uniform averages is
the uniform average of the products over the dependent function space, the counterpart for `𝔼` of
`Fintype.prod_sum`. -/
theorem prod_expect {κ 𝕜 : Type*} {α : κ → Type*} [Fintype κ] [DecidableEq κ]
    [∀ j, Fintype (α j)] [Semifield 𝕜] [CharZero 𝕜] (g : ∀ j, α j → 𝕜) :
    ∏ j, 𝔼 a, g j a = 𝔼 y : (∀ j, α j), ∏ j, g j (y j) := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi]
  rw [Finset.prod_div_distrib, ← Fintype.prod_sum g]
  simp

/-- **Subset coordinate independence**: for any subset `S : Finset κ` of coordinates, the product
over `S` of single-coordinate uniform averages equals the uniform average of the partial product
over the dependent function space. -/
theorem prod_expect_subset {κ 𝕜 : Type*} {α : κ → Type*} [Fintype κ] [DecidableEq κ]
    [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)] [Semifield 𝕜] [CharZero 𝕜]
    (S : Finset κ) (g : ∀ j, α j → 𝕜) :
    ∏ j ∈ S, 𝔼 a, g j a = 𝔼 y : (∀ j, α j), ∏ j ∈ S, g j (y j) := by
  let g' : ∀ j, α j → 𝕜 := fun j a => if j ∈ S then g j a else 1
  have h1 : ∏ j ∈ S, 𝔼 a, g j a = ∏ j, 𝔼 a, g' j a := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun j hj => Finset.expect_congr rfl fun a _ => by simp [g', hj]
    · intro j _ hj
      simp [g', hj, Finset.expect_const Finset.univ_nonempty]
  have h2 (y : ∀ j, α j) : ∏ j ∈ S, g j (y j) = ∏ j, g' j (y j) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun j hj => by simp [g', hj]
    · intro j _ hj
      simp [g', hj]
  simpa only [h2] using h1.trans (prod_expect g')

/-- Independent coordinates factor an expectation of a coordinatewise product into a power:
`𝔼 c : ι → κ → α, ∏ r : κ, f (fun i => c i r) = (𝔼 v : ι → α, f v) ^ Fintype.card κ`. -/
theorem expect_prod_coord_eq_pow {ι κ α 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] [Semifield 𝕜] [CharZero 𝕜] (f : (ι → α) → 𝕜) :
    𝔼 c : ι → κ → α, ∏ r : κ, f (fun i => c i r) = (𝔼 v : ι → α, f v) ^ Fintype.card κ := by
  rw [Fintype.expect_equiv (Equiv.piComm fun (_ : ι) (_ : κ) => α)
    (fun c : ι → κ → α => ∏ r : κ, f (fun i => c i r))
    (fun c' : κ → ι → α => ∏ r : κ, f (c' r)) fun _ => rfl,
    ← prod_expect (fun (_ : κ) (v : ι → α) => f v), prod_const, card_univ]

end Cslib.ForMathlib.Fintype
