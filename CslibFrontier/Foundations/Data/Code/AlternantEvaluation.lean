/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
public import CslibFrontier.Foundations.Data.Code.AlternantCode
import CslibFrontier.Foundations.Data.Code.AlternantMultipliers

/-!
# Evaluation multipliers for subfield subcodes

The GRS multipliers in [GuruswamiRudraSudan2025, Exercise 5.12] weight the evaluations,
whereas the alternant counting results weight the parity checks. Dividing the barycentric
weights by the multipliers is an involution, so the two ensembles have identical counts.
-/

public section

namespace Cslib.Code

open Finset

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n k : ℕ} {α : Fin n → E}

/-- The evaluation and parity-check ensembles of subfield subcodes coincide up to a
permutation of nonzero multiplier vectors, including at dimensions zero and `n`. -/
theorem exists_equiv_subfieldSubcode_grs (F : Type*) [Field F] [Algebra F E]
    (hα : Function.Injective α) (hk : k ≤ n) :
    ∃ e : Equiv.Perm (Fin n → Eˣ), ∀ v : Fin n → Eˣ,
      subfieldSubcode F (generalizedReedSolomon α (fun i => (v i : E)) k) =
        alternantCode F α (fun i => (e v i : E)) (n - k + 1) := by
  classical
  let w := fun i => Units.mk0 (Lagrange.nodalWeight univ α i)
    (Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i))
  let f := fun v : Fin n → Eˣ => fun i => w i / v i
  have hi : Function.Involutive f := fun v => funext fun i => div_div_cancel (w i) (v i)
  refine ⟨hi.toPerm, fun v => ?_⟩
  rw [show (Function.Involutive.toPerm f hi) v = f v from rfl, alternantCode, Nat.add_sub_cancel,
    parityCheckCode_grsParityCheck hk hα
    (fun i => (f v i).ne_zero)]
  have he : (fun i => Lagrange.nodalWeight univ α i / (f v i : E)) = fun i => (v i : E) := by
    funext i
    change (w i : E) / (f v i : E) = _
    rw [← Units.val_div_eq_div_val]
    exact congrArg (fun u : Eˣ => (u : E)) (congrFun (hi v) i)
  rw [he]

/-- For any fixed nonzero subfield word, at most `(|E| - 1)^k` multiplier vectors
include it in the evaluation code [GuruswamiRudraSudan2025, Exercise 5.12(3)]. -/
theorem card_mem_subfieldSubcode_grs_le [Fintype E] (hα : Function.Injective α)
    {x : Fin n → F} (hx : x ≠ 0) :
    Nat.card {v : Fin n → Eˣ //
      x ∈ subfieldSubcode F (generalizedReedSolomon α (fun i => (v i : E)) k)} ≤
      (Fintype.card E - 1) ^ k := by
  by_cases hk : k ≤ n
  swap
  · refine (Nat.card_le_card_of_injective (fun v => v.val) Subtype.val_injective).trans ?_
    rw [Nat.card_fun, Nat.card_units, Nat.card_eq_fintype_card, Nat.card_fin]
    exact Nat.pow_le_pow_right (Nat.sub_pos_of_lt Fintype.one_lt_card) (by omega)
  obtain ⟨e, he⟩ := exists_equiv_subfieldSubcode_grs F hα hk
  have h := card_mem_alternantCode_le (D := n - k + 1) hα hx
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hk] at h
  refine le_trans ?_ h
  refine Nat.card_le_card_of_injective (fun v => ⟨e v.val, (he v.val) ▸ v.property⟩) ?_
  exact fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))

end Cslib.Code
