/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankShortlist
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.RankCondenser
import CslibFrontier.Foundations.Algebra.Polynomial.MonomialSums
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon

/-!
# Matching lower bounds for the OCT sampling matrix

A linear relation between the columns gives one polynomial per nonzero coefficient block.
Each vanishes on its own column interval. On a matched row interval, the sum over its
neighbors vanishes too. Counting the geometric windows in these intervals rules out the
relation without requiring a matching to compute any entry.

## Main definitions

* `Cslib.Complexity.OCT.Fold.matrix` uses the same integer samples as the rank-loss test.

## Main results

* `Cslib.Complexity.OCT.Fold.rank_lower` bounds rational rank from a row-covering matching.

## References

Adapted from SiliconRaven's [geometric matrix][matrix], [window bound][det],
[interval count][intervals] and [matching argument][fold].

[matrix]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/FoldMatrix.lean
[det]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/FoldDet.lean
[intervals]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/FoldIntervals.lean
[fold]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Fold.lean
-/

public section

namespace Cslib.Complexity.OCT.Fold

open Finset Matrix Polynomial Cslib.Circuits.Arithmetic

/-- Number of sample rows per row vertex. -/
@[expose] def height (n t : ℕ) := t + 2 * n

/-- A supported block has one column per monomial and one row per sample.
Unsupported blocks vanish. The embeddings assign disjoint intervals to distinct vertices. -/
@[expose] def matrix {U V : Type*} {n : ℕ} (t : ℕ) (u : U ↪ Fin n) (v : V ↪ Fin n)
    (E : U → V → Prop) [DecidableRel E] : Matrix (U × Fin (height n t)) (V × Fin t) ℤ :=
  fun r c => if E r.1 c.1 then Preprocess.RankLoss.sample n t (u r.1) r.2 (v c.1) c.2 else 0

private def width (n t : ℕ) := n * (t + n) + 1

variable {V : Type*} {n t : ℕ}

private def starts (L : ℕ) (v : V ↪ Fin n) : V × Fin (L - n) ↪ Fin (n * L) :=
  (v.prodMap (Fin.castLEEmb (Nat.sub_le L n))).trans finProdFinEquiv.toEmbedding

private theorem starts_val (L : ℕ) (v : V ↪ Fin n) (x : V × Fin (L - n)) :
    (starts L v x).val = (v x.1).val * L + x.2.val := by
  change x.2.val + L * (v x.1).val = _
  ac_rfl

/-- The column intervals alone force independence, and the matched row intervals
then contribute more distinct roots than the folded Wronskian can have. -/
private theorem no_relation [Fintype V] [Nonempty V] (u v : V ↪ Fin n)
    (g : V → Polynomial ℚ) (E : V → V → Prop) [DecidableRel E] (diag : ∀ i, E i i)
    (hd : ∀ i, (g i).natDegree ≤ n * (t + n) + t) (hn : ∀ i, g i ≠ 0)
    (hz : ∀ i j, j < width n t → (g i).eval (2 ^ ((v i).val * width n t + j)) = 0)
    (hr : ∀ i j, j < height n t → (∑ a, if E i a then g a else 0).eval
      (2 ^ (n * width n t + (u i).val * height n t + j)) = 0) :
    False := by
  let K := width n t
  let L := height n t
  let W := Submodule.span ℚ (Set.range g)
  have hW : W ≤ degreeLE ℚ (↑(n * (t + n) + t) : WithBot ℕ) :=
    Submodule.span_le.mpr (Set.forall_mem_range.mpr fun i =>
      mem_degreeLE.mpr (degree_le_of_natDegree_le (hd i)))
  have hc : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective v v.injective
  have hm : Module.finrank ℚ W ≤ Fintype.card V := finrank_range_le_card g
  have pos := Fintype.card_pos (α := V)
  have hw : n ≤ K := (Nat.le_mul_of_pos_right _ (show 0 < t + n by omega)).trans (Nat.le_succ _)
  have col (x : V × Fin (K - n)) :
      ∃ q ∈ W, q ≠ 0 ∧ ∀ i : Fin (Module.finrank ℚ W),
        q.eval (2 ^ i.val * 2 ^ (starts K v x).val) = 0 := by
    refine ⟨g x.1, Submodule.subset_span ⟨_, rfl⟩, hn _, fun i => ?_⟩
    rw [starts_val, mul_comm, ← pow_add, Nat.add_assoc]
    exact hz _ _ (show x.2.val + i.val < K by omega)
  have he : Fintype.card V = Module.finrank ℚ W := by
    have h := card_le_of_foldedWronskian_windows (injective_two_pow_of_charZero _) W hW
      ((starts K v).trans ⟨fun j => 2 ^ j.val, injective_two_pow_of_charZero _⟩) col
    rw [Fintype.card_prod, Fintype.card_fin] at h
    refine le_antisymm ?_ hm
    by_contra! bad
    have he := congrArg (Fintype.card V * ·) (Nat.sub_add_cancel hw)
    unfold K width at h he
    nlinarith only [h, he, bad, Nat.mul_le_mul_right (n * (t + n) + t) bad,
      Nat.mul_le_mul_right (t + n) hc]
  have hi : LinearIndependent ℚ g := linearIndependent_iff_card_eq_finrank_span.mpr he
  let y := ((starts K v).sumMap (starts L u)).trans finSumFinEquiv.toEmbedding
  have h := card_le_of_foldedWronskian_windows (injective_two_pow_of_charZero _) W hW
    (y.trans ⟨fun j => 2 ^ j.val, injective_two_pow_of_charZero _⟩) (by
      rintro (x|x)
      · exact col x
      let c (a : V) := if E x.1 a then (1 : ℚ) else 0
      refine ⟨∑ a, c a • g a, (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c, rfl⟩, ?_, ?_⟩
      · intro he
        have := Fintype.linearIndependent_iff.mp hi _ he x.1
        simp [c, diag] at this
      intro i
      change eval ((2 : ℚ) ^ i.val * 2 ^ (n * K + (starts L u x).val)) _ = 0
      rw [starts_val, mul_comm, ← pow_add, ← Nat.add_assoc, Nat.add_assoc _ x.2.val]
      simpa [c, ite_smul] using hr x.1 (x.2.val + i.val) (show x.2.val + i.val < L by omega))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_add, ← he] at h
  have hl := Nat.le_of_mul_le_mul_left h pos
  unfold K L width height at hl
  omega

variable {U : Type*} (t : ℕ) (u : U ↪ Fin n) (v : V ↪ Fin n)
  (E : U → V → Prop) [DecidableRel E]

open ForMathlib.Polynomial (coeff_sum_fin_C_mul_X_pow natDegree_sum_fin_C_mul_X_pow_le) in
/-- A matching into the row vertices makes all column blocks independent. -/
private theorem independent (f : V ↪ U) (hf : ∀ i, E (f i) i) :
    LinearIndependent ℚ ((matrix t u v E).map (Int.cast : ℤ → ℚ)).col := by
  classical
  let : Fintype V := Fintype.ofInjective v v.injective
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨z, a⟩
  let w (b : V) (j : ℕ) := (2 : ℚ) ^ ((v b).val * width n t + j)
  let q (b : V) := ∏ j ∈ range (width n t), (X - C (w b j))
  let p (b : V) := ∑ i : Fin t, C (c (b, i)) * X ^ i.val
  let g (b : V) := p b * q b
  have hq (b : V) := Code.FoldedRSProximityGaps.monic_and_natDegree_prod_X_sub_C
    (width n t) (w b)
  suffices he : g z = 0 by
    have hzero : p z = 0 := (mul_eq_zero.mp he).resolve_right (hq z).1.ne_zero
    simpa only [p, coeff_sum_fin_C_mul_X_pow, dite_eq_left a.isLt, coeff_zero] using
      congrArg (fun q : Polynomial ℚ => q.coeff a.val) hzero
  by_contra hn
  let I := {i : V // g i ≠ 0}
  have : Nonempty I := ⟨⟨z, hn⟩⟩
  let incl : I ↪ V := Function.Embedding.subtype _
  refine no_relation (t := t) ((incl.trans f).trans u) (incl.trans v) (g ∘ incl)
    (fun i j => E (f i.val) j.val) (fun i => hf i.val) ?_ (fun i => i.property) ?_ ?_
  · intro i
    have hp := natDegree_sum_fin_C_mul_X_pow_le (fun b => c (i.val, b))
    refine natDegree_mul_le.trans ((Nat.add_le_add hp (hq i.val).2.le).trans ?_)
    rw [width, Nat.add_comm (t - 1), Nat.add_assoc, Nat.add_comm 1,
      Nat.sub_add_cancel (Nat.zero_lt_of_lt a.isLt)]
  · intro i j hj
    change (p i.val * q i.val).eval (w i.val j) = 0
    unfold q
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (mem_range.mpr hj) (by simp), mul_zero]
  intro i j hj
  let r (b : V) := if E (f i.val) b then g b else 0
  have he : (∑ b : I, r b.val) = ∑ b, r b := by
    refine Fintype.sum_of_injective incl incl.injective _ r ?_ (fun _ => rfl)
    exact fun b hb => ite_eq_right_iff.mpr fun _ => by_contra fun h => hb ⟨⟨b, h⟩, rfl⟩
  change (∑ b : I, r b.val).eval (2 ^ (n * width n t + (u (f i.val)).val * height n t + j)) = 0
  have h := congrFun hc (f i.val, ⟨j, hj⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Fintype.sum_prod_type] at h
  rw [he, eval_finsetSum, ← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (r b).eval _ = ∑ y, c (b, y) * (matrix t u v E (f i.val, ⟨j, hj⟩) (b, y) : ℚ)
  by_cases hb : E (f i.val) b
  · simp [hb, r, g, p, q, w, matrix, Preprocess.RankLoss.sample, height, width,
      eval_finsetSum, eval_prod, pow_mul, Finset.sum_mul, mul_assoc]
  · simp [hb, r, matrix]

/-- A row-covering matching gives rational rank at least `t` times the row vertex count. -/
theorem rank_lower [Fintype U] (f : U ↪ V) (hf : ∀ i, E i (f i)) :
    Fintype.card U * t ≤ ((matrix t u v E).map (Int.cast : ℤ → ℚ)).rank := by
  let : Finite V := Finite.of_injective v v.injective
  let M := (matrix t u v E).map (Int.cast : ℤ → ℚ)
  let j (x : U × Fin t) := (f x.1, x.2)
  have hi : LinearIndependent ℚ (M.submatrix id j).col :=
    independent t u (f.trans v) (fun x y => E x (f y)) (Function.Embedding.refl U) hf
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    finrank_span_range_col, Fintype.card_prod, Fintype.card_fin] at hi
  exact hi.le.trans (M.rank_submatrix_le_of_finite_width id j)

end Cslib.Complexity.OCT.Fold
