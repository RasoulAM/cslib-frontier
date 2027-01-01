/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import CslibFrontier.Foundations.Data.Code.WeightedChecks

/-!
# Fingerprints of updates and full-length Reed–Solomon words

Each summand uses only the current input, a fixed seed, and public parameters. Accumulating
the terms in a field gives a one-sided zero test. The results count failing seeds without
assigning a machine cost to the field operations [GuruswamiRudraSudan2025, Exercise 5.24].
-/

public section

namespace Cslib.Code

open Finset Polynomial BitString

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype E] [DecidableEq E]
  {m n k : ℕ}

private theorem fingerprint_bound (y : Fin m → F) (f : E → E)
    (hf : ∀ z, f z = ∑ j, algebraMap F E (y j) * z ^ j.val) :
    (y = 0 → ∀ z, f z = 0) ∧ (y ≠ 0 → #{z | f z = 0} < m) := by
  constructor
  · rintro rfl z
    simp [hf]
  intro hy
  let u : Fin m → E := fun j => algebraMap F E (y j)
  let p := (degreeLTEquiv E m).symm u
  have hp : p.val ≠ 0 := by
    intro h
    have hu : u = 0 := (degreeLTEquiv E m).symm.injective
      ((show p = 0 from Subtype.ext h).trans (map_zero _).symm)
    exact hy (funext fun j => (algebraMap F E).injective
      ((congrFun hu j).trans (map_zero _).symm))
  have h : f = fun z => p.val.eval z := by
    funext z
    exact (hf z).trans ((reedSolomonEncode_eval_eq_sum id m u z).symm.trans
      (reedSolomonEncode_apply id m u z))
  rw [h]
  exact (card_filter_eval_eq_zero_le Function.injective_id hp).trans_lt
    ((natDegree_lt_iff_degree_lt hp).2 (mem_degreeLT.1 p.property))

/-- A stream of updates to `m` field counters can be tested by adding `aᵢ z ^ jᵢ` per update.
Cancellations are exact. Fewer than `m` seeds miss a nonzero vector, giving error at most
one third when the seed field has at least `3m` elements. -/
theorem update_fingerprint (j : Fin n → Fin m) (a : Fin n → F) (E : Type*) [Field E]
    [Algebra F E] [Fintype E] [DecidableEq E] :
    let y := fun l => ∑ i, if j i = l then a i else 0
    let f := fun z : E => ∑ i, algebraMap F E (a i) * z ^ (j i).val
    (y = 0 → ∀ z, f z = 0) ∧ (y ≠ 0 → #{z | f z = 0} < m) := by
  intro y f
  apply fingerprint_bound
  intro z
  simp only [y, map_sum, sum_mul]
  rw [sum_comm]
  unfold f
  refine sum_congr rfl fun i _ => ?_
  simp [apply_ite, ite_mul]

/-- One term of the full-field syndrome fingerprint. The removable singularity at one
is handled separately so each term uses just one power. -/
def syndromeFactor {E : Type*} [Field E] [DecidableEq E] (r : ℕ) (x : E) : E :=
  if x = 1 then r else (x ^ r - 1) / (x - 1)

omit [Fintype E] in
/-- The closed form agrees with the geometric series, including at ratio one. -/
theorem syndromeFactor_eq (r : ℕ) (x : E) :
    syndromeFactor r x = ∑ j : Fin r, x ^ j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j)]
  by_cases h : x = 1
  · simp [syndromeFactor, h]
  · simp [syndromeFactor, h, geom_sum_eq h]

/-- Fingerprint the `n - k` syndromes of a full-length Reed–Solomon word in one field sum.
Valid words pass for every seed. For a nonmember fewer than `n - k` seeds pass. -/
theorem reedSolomon_fingerprint [Fintype F] (hk : k ≤ n) (hn : n = Fintype.card F)
    {α : Fin n → F} (hi : Function.Injective α) (w : Fin n → F) (E : Type*) [Field E]
    [Algebra F E] [Fintype E] [DecidableEq E] :
    let f := fun z : E => ∑ i, algebraMap F E (w i) *
      syndromeFactor (n - k) (algebraMap F E (α i) * z)
    (w ∈ reedSolomon α k → ∀ z, f z = 0) ∧
      (w ∉ reedSolomon α k → #{z | f z = 0} < n - k) := by
  intro f
  let y := fun j : Fin (n - k) => ∑ i, w i * α i ^ j.val
  have hmem : w ∈ reedSolomon α k ↔ y = 0 := by
    have h : reedSolomon α k = parityCheckCode (grsParityCheck α 1 (n - k)) := by
      rw [← orthogonal_orthogonal (reedSolomon α k), orthogonal_reedSolomon_fullField hk hn hi,
        ← generalizedReedSolomon_one, ← range_transpose_grsParityCheck,
        ← orthogonal_parityCheckCode, orthogonal_orthogonal]
    rw [h, mem_parityCheckCode_grsParityCheck, funext_iff]
    simp [y, Fin.forall_iff]
  rw [hmem]
  apply fingerprint_bound
  intro z
  simp only [f, syndromeFactor_eq, mul_sum, y, map_sum, map_mul, map_pow, sum_mul, mul_pow,
    mul_assoc]
  exact sum_comm

end Cslib.Code
