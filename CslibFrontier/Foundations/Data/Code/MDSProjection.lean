/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Singleton
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.FieldTheory.Finiteness

/-!
# Projections of maximum distance separable codes

For a code attaining the Singleton bound, any set of as many coordinates as the dimension
determines the codeword, and every assignment occurs. This applies even to nonlinear codes.
-/

public section

namespace Cslib.Code

open Finset

variable {ι α : Type*} [Finite α] {C : Set (ι → α)} {k : ℕ} {S : Finset ι}

/-- Every assignment on any `k` positions extends uniquely to a codeword of an MDS code
of size `q ^ k` [GuruswamiRudraSudan2025, Proposition 5.3.3]. Thus a uniformly sampled
codeword has a uniform joint distribution on those positions (Exercise 5.14, part 2). -/
theorem bijective_restrict_of_singleton_eq [Fintype ι] [DecidableEq α]
    (hc : Nat.card C = Nat.card α ^ k)
    (hd : ((Fintype.card ι - k + 1 : ℕ) : ℕ∞) ≤ minDist C) (hS : #S = k) :
    Function.Bijective (fun x : C => S.restrict x.val) := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (injOn_restrict_of_card_lt_add hd (S := S) (by omega)
      x.property y.property h)
  · rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hS, hc]

/-- More than `k` positions cannot have full support for any code with at most `q ^ k`
words over a nontrivial alphabet [GuruswamiRudraSudan2025, Exercise 5.14, part 2].
Taking `k + 1` positions requires that the length exceed `k`. -/
theorem not_surjective_restrict_of_card_le [Finite C] [Nontrivial α]
    (hc : Nat.card C ≤ Nat.card α ^ k) (hS : k < #S) :
    ¬ Function.Surjective (fun x : C => S.restrict x.val) := by
  intro h
  have hle := (Nat.card_le_card_of_surjective _ h).trans hc
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hle
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hle
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card hS).not_ge hle

/-- Over a field with at least as many elements as positions, a source of size `q ^ k`
realizes every pattern on every `k` positions exactly once
[GuruswamiRudraSudan2025, Exercise 5.14, first assertion of part 3]. -/
theorem exists_code_bijective_restrict (F : Type*) [Field F] [Fintype F] [Fintype ι]
    (hk : k ≤ Fintype.card ι) (hq : Fintype.card ι ≤ Fintype.card F) :
    ∃ C : Set (ι → F), Nat.card C = Nat.card F ^ k ∧
      ∀ S : Finset ι, #S = k → Function.Bijective (fun x : C => S.restrict x.val) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hq
  have hc : Nat.card (reedSolomon e k) = Nat.card F ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_reedSolomon e.injective hk]
  exact ⟨reedSolomon e k, hc, fun _ hS =>
    bijective_restrict_of_singleton_eq hc (le_minDist_reedSolomon e.injective k) hS⟩

end Cslib.Code
