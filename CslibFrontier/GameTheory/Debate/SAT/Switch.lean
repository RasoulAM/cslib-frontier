/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness

/-!
# Switches and tied pairs in binary kernels

A `Switch` replaces two edges by the two missing cross edges. The results `Switch.lower`
and `Switch.raise` relate changes of corank to pairs of coordinates in the binary kernels.
The bounds `BalancedSpace.tiedPairs_bound` and `separated_pairs` supply the pair counts
used to estimate how many switches change corank [HeckettCostaWaldchen2026, Appendix A].

The ordered switch count uses both rank directions and the bound on tied pairs.

## Main definitions

* `BalancedMatrix`
* `BalancedSpace`
* `tiedPairs`
* `unitPair`
* `Switch`

## Main results

* `Switch.matrix`
* `Switch.lower`
* `Switch.raise`
* `BalancedSpace.tiedPairs_bound`
* `separated_pairs`

## References

* [HeckettCostaWaldchen2026, A.6 and A.7, pp. 36 to 39]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Matrix Finset Module
noncomputable section

variable {N : ℕ}

/-- A subspace of binary vectors of length `N` is balanced if every nonzero vector in it has
between 45 and 55 percent of its coordinates nonzero, inclusive. -/
@[expose] def BalancedSpace (U : Submodule (ZMod 2) ((Fin N → ZMod 2))) : Prop :=
  ∀ x ∈ U, x ≠ 0 → 45 * N ≤ 100 * hammingNorm x ∧ 100 * hammingNorm x ≤ 55 * N

/-- A binary matrix is balanced if its kernel and the kernel of its transpose are balanced
[HeckettCostaWaldchen2026, A.6, p. 36]. -/
@[expose] def BalancedMatrix (A : Matrix (Fin N) (Fin N) (ZMod 2)) : Prop :=
  BalancedSpace (LinearMap.ker A.mulVecLin) ∧ BalancedSpace (LinearMap.ker Aᵀ.mulVecLin)

open Classical in
/-- `tiedPairs U` contains the ordered pairs of coordinates on which every vector in `U` agrees.
It includes the diagonal. -/
@[expose] def tiedPairs (U : Submodule (ZMod 2) ((Fin N → ZMod 2))) : Finset (Fin N × Fin N) :=
  {p | ∀ x ∈ U, x p.1 = x p.2}

/-- A switch of `G` is an ordered pair of edges `(i, a)` and `(j, b)` of `G` such that neither
`(i, b)` nor `(j, a)` is an edge [HeckettCostaWaldchen2026, A.7, p. 37]. -/
structure Switch (G : Fin N → Fin N → Prop) where
  /-- The first edge starts in row `i`. -/
  i : Fin N
  /-- The second edge starts in row `j`. -/
  j : Fin N
  /-- The first edge ends in column `a`. -/
  a : Fin N
  /-- The second edge ends in column `b`. -/
  b : Fin N
  /-- The edge `(i, a)` is present. -/
  ia : G i a
  /-- The edge `(j, b)` is present. -/
  jb : G j b
  /-- The cross edge `(i, b)` is absent. -/
  ib : ¬ G i b
  /-- The cross edge `(j, a)` is absent. -/
  ja : ¬ G j a

variable {G : Fin N → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- `s.switched` deletes the edges `(i, a)` and `(j, b)` of `G` and adds `(i, b)` and `(j, a)`. -/
@[expose] def Switch.switched (s : Switch G) (c v : Fin N) : Prop :=
  (c = s.i ∧ v = s.b) ∨ (c = s.j ∧ v = s.a) ∨
    G c v ∧ ¬ (c = s.i ∧ v = s.a) ∧ ¬ (c = s.j ∧ v = s.b)

instance (s : Switch G) (c v : Fin N) : Decidable (s.switched c v) := by
  unfold Switch.switched
  infer_instance

/-- `unitPair i j` adds the two coordinate vectors over the binary field. It vanishes when the
indices agree. -/
@[expose] def unitPair (i j : Fin N) : (Fin N → ZMod 2) := Pi.single i 1 + Pi.single j 1

private theorem pair_ne {i j : Fin N} (h : i ≠ j) : unitPair i j ≠ 0 := by
  intro he
  have := congrFun he i
  simp [unitPair, h] at this

omit [∀ c v, Decidable (G c v)] in
/-- The two edges of a switch have different rows. -/
theorem Switch.rows (s : Switch G) : s.i ≠ s.j :=
  fun he => s.ib (he.symm ▸ s.jb)

omit [∀ c v, Decidable (G c v)] in
/-- The two edges of a switch have different columns. -/
theorem Switch.cols (s : Switch G) : s.a ≠ s.b :=
  fun he => s.ja (he.symm ▸ s.jb)

/-- A switch adds the outer product of the row and column unit pairs to the binary biadjacency
matrix. -/
theorem Switch.matrix (s : Switch G) :
    parityCoeffMatrix s.switched = parityCoeffMatrix G +
      vecMulVec (unitPair s.i s.j) (unitPair s.a s.b) := by
  ext i a
  have hr := s.rows
  have hc := s.cols
  have hz : (1 : ZMod 2) + 1 = 0 := CharTwo.add_eq_zero.mpr rfl
  by_cases hi : i = s.i <;> by_cases hj : i = s.j <;>
    by_cases ha : a = s.a <;> by_cases hb : a = s.b <;>
    first | solve | exact (hr (hi.symm.trans hj)).elim
                  | exact (hc (ha.symm.trans hb)).elim
          | simp [parityCoeffMatrix, switched, unitPair, vecMulVec_apply, hi, hj, ha, hb,
              hr, hr.symm, hc, hc.symm, s.ia, s.jb, s.ib, s.ja, hz]

variable {A B : Matrix (Fin N) (Fin N) (ZMod 2)} {i j a b : Fin N}

private theorem trans_update
    (h : B = A + vecMulVec (unitPair i j) (unitPair a b)) :
    Bᵀ = Aᵀ + vecMulVec (unitPair a b) (unitPair i j) := by
  rw [h, transpose_add, transpose_vecMulVec]

private theorem updated_mul
    (h : B = A + vecMulVec (unitPair i j) (unitPair a b)) (x : (Fin N → ZMod 2)) :
    B *ᵥ x = A *ᵥ x + if x a = x b then 0 else unitPair i j := by
  rw [h, add_mulVec, vecMulVec_mulVec, show unitPair a b ⬝ᵥ x = x a + x b by
    simp [unitPair, add_dotProduct, single_dotProduct]]
  split
  · rename_i he
    rw [CharTwo.add_eq_zero.mpr he]
    simp
  · rename_i he
    rw [ZMod.eq_one_of_ne_zero (mt CharTwo.add_eq_zero.mp he)]
    simp

private theorem smaller
    (h : B = A + vecMulVec (unitPair i j) (unitPair a b))
    (hw : ∃ w ∈ LinearMap.ker Aᵀ.mulVecLin, w i ≠ w j) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  obtain ⟨w, hw, hne⟩ := hw
  intro x hx
  change A *ᵥ x = 0
  change B *ᵥ x = 0 at hx
  change Aᵀ *ᵥ w = 0 at hw
  rw [mulVec_transpose] at hw
  rw [updated_mul h] at hx
  split at hx
  · rwa [add_zero] at hx
  · have he := congrArg (fun v => w ⬝ᵥ v) hx
    simp only [dotProduct_add, dotProduct_mulVec, hw, zero_dotProduct, zero_add, dotProduct_zero,
      unitPair, dotProduct_single_one] at he
    exact (hne (CharTwo.add_eq_zero.mp he)).elim

/-- If a left kernel vector separates the two rows and a right kernel vector separates the two
columns, the switch lowers corank by one (raises rank by one). Each kernel shrinks, so balance is
preserved. The statement and kernel inclusions follow [HeckettCostaWaldchen2026, A.7,
Lemma A.4, p. 38]. Here strict kernel inclusion and rank-nullity give the lower bound on rank,
and rank subadditivity bounds the increase by one. -/
theorem Switch.lower (s : Switch G)
    (hw : ∃ w ∈ LinearMap.ker (parityCoeffMatrix G)ᵀ.mulVecLin, w s.i ≠ w s.j)
    (hx : ∃ x ∈ LinearMap.ker (parityCoeffMatrix G).mulVecLin, x s.a ≠ x s.b) :
    let A := parityCoeffMatrix G
    let B := parityCoeffMatrix s.switched
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧ B.rank = A.rank + 1 ∧
      LinearMap.ker Bᵀ.mulVecLin ≤ LinearMap.ker Aᵀ.mulVecLin ∧
      (BalancedMatrix A → BalancedMatrix B) := by
  intro A B
  have h : B = A + vecMulVec (unitPair s.i s.j) (unitPair s.a s.b) := s.matrix
  have hB : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := smaller h hw
  have hBt : LinearMap.ker Bᵀ.mulVecLin ≤ LinearMap.ker Aᵀ.mulVecLin :=
    smaller (trans_update h) (by rwa [transpose_transpose])
  refine ⟨hB, ?_, hBt, fun hA => ⟨fun x h' => hA.1 x (hB h'), fun x h' => hA.2 x (hBt h')⟩⟩
  have hlt : finrank (ZMod 2) (LinearMap.ker B.mulVecLin) <
      finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
    apply Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hB ?_)
    obtain ⟨x, hx, hn⟩ := hx
    intro he
    have he' : B *ᵥ x = 0 := he hx
    rw [updated_mul h, show A *ᵥ x = 0 from hx, zero_add, ite_eq_right hn] at he'
    exact pair_ne s.rows he'
  have hr : B.rank ≤ A.rank + 1 := by
    rw [h]
    exact (Cslib.ForMathlib.Matrix.rank_add_le ..).trans
      (Nat.add_le_add_left (rank_vecMulVec_le ..) _)
  have := A.rank_add_finrank_ker_mulVecLin
  have := B.rank_add_finrank_ker_mulVecLin
  omega

/-- If a switch raises corank (lowers rank), every left kernel vector agrees on the two rows. The
sum of the two row unit vectors has a preimage under the original matrix, and every such preimage
separates the two columns [HeckettCostaWaldchen2026, A.7, Lemma A.5, p. 38]. -/
theorem Switch.raise (s : Switch G)
    (h : (parityCoeffMatrix s.switched).rank < (parityCoeffMatrix G).rank) :
    let A := parityCoeffMatrix G
    (∀ w ∈ LinearMap.ker Aᵀ.mulVecLin, w s.i = w s.j) ∧
      (∃ y, A *ᵥ y = unitPair s.i s.j) ∧
      ∀ y, A *ᵥ y = unitPair s.i s.j → y s.a ≠ y s.b := by
  intro A
  let B := parityCoeffMatrix s.switched
  change B.rank < A.rank at h
  have hker (X Y : Matrix (Fin N) (Fin N) (ZMod 2)) (hlt : Y.rank < X.rank) :
      ¬ LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    intro hle
    have := Submodule.finrank_mono hle
    have := X.rank_add_finrank_ker_mulVecLin
    have := Y.rank_add_finrank_ker_mulVecLin
    omega
  have he : B = A + vecMulVec (unitPair s.i s.j) (unitPair s.a s.b) := s.matrix
  have hw (w) (hw : w ∈ LinearMap.ker Aᵀ.mulVecLin) : w s.i = w s.j := by
    by_contra hn
    exact hker A B h (smaller he ⟨w, hw, hn⟩)
  have hx (x) (hx : x ∈ LinearMap.ker A.mulVecLin) : x s.a = x s.b := by
    by_contra hn
    have hi : LinearMap.ker Bᵀ.mulVecLin ≤ LinearMap.ker Aᵀ.mulVecLin :=
      smaller (trans_update he) (by rw [transpose_transpose]; exact ⟨x, hx, hn⟩)
    exact hker Aᵀ Bᵀ (by rwa [rank_transpose, rank_transpose]) hi
  have hn := hker A B h
  obtain ⟨x, hxB, hxA⟩ := Set.not_subset.mp
    (show ¬ (LinearMap.ker B.mulVecLin : Set ((Fin N → ZMod 2))) ⊆
      LinearMap.ker A.mulVecLin from hn)
  change B *ᵥ x = 0 at hxB
  change A *ᵥ x ≠ 0 at hxA
  rw [updated_mul he] at hxB
  have hne : x s.a ≠ x s.b := fun ht => hxA (by simpa [ht] using hxB)
  rw [ite_eq_right hne] at hxB
  have heq : A *ᵥ x = unitPair s.i s.j := by
    ext k
    exact CharTwo.add_eq_zero.mp (congrFun hxB k)
  refine ⟨hw, ⟨x, heq⟩, fun y hy hy' => ?_⟩
  have hm : x + y ∈ LinearMap.ker A.mulVecLin := by
    change A *ᵥ (x + y) = 0
    rw [mulVec_add, heq, hy]
    funext k
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_eq_zero.mpr rfl
  have ht := hx _ hm
  simp only [Pi.add_apply, hy'] at ht
  exact hne (add_right_cancel ht)

section
open Cslib.BooleanAnalysis.DicksonBent

private abbrev signBit (x : ZMod 2) : ℚ := zmod2Sign x

private theorem sign_sum (x : Fin N → ZMod 2) :
    ∑ i, signBit (x i) = (N : ℚ) - 2 * hammingNorm x := by
  have h (a : ZMod 2) : signBit a = 1 - 2 * (if a ≠ 0 then 1 else 0) := by
    by_cases ha : a = 0 <;> norm_num [signBit, zmod2Sign, ha]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [hammingNorm]

private theorem sign_mul (x y : ZMod 2) : signBit x * signBit y = if x = y then 1 else -1 := by
  unfold signBit
  rw [← Int.cast_mul, ← zmod2Sign_add, zmod2Sign]
  by_cases h : x = y <;> simp [CharTwo.add_eq_zero, h]

open Classical in
private theorem sum_pair (U : Submodule (ZMod 2) (Fin N → ZMod 2)) [Fintype U]
    (p : Fin N × Fin N) :
    ∑ x : U, signBit (x.val p.1) * signBit (x.val p.2) =
      if p ∈ tiedPairs U then (Fintype.card U : ℚ) else 0 := by
  let χ : AddChar U ℚ := {
    toFun := fun x => signBit (x.val p.1) * signBit (x.val p.2)
    map_zero_eq_one' := by simp [signBit, zmod2Sign_zero]
    map_add_eq_mul' := by
      intro x y
      simp only [Submodule.coe_add, Pi.add_apply, signBit, zmod2Sign_add, Int.cast_mul]
      exact mul_mul_mul_comm .. }
  have h : χ = 0 ↔ p ∈ tiedPairs U := by
    rw [DFunLike.ext_iff]
    change (∀ x : U, signBit (x.val p.1) * signBit (x.val p.2) = 1) ↔ _
    norm_num [sign_mul, tiedPairs, Subtype.forall, ite_eq_left_iff]
  change ∑ x, χ x = _
  simp only [χ.sum_eq_ite, h]

end

open Classical in
private theorem tied_count (U : Submodule (ZMod 2) (Fin N → ZMod 2)) [Fintype U] :
    ((tiedPairs U).card : ℚ) * Fintype.card U =
      ∑ x : U, ((N : ℚ) - 2 * hammingNorm x.val) ^ 2 := by
  calc
    _ = ∑ p : Fin N × Fin N, ∑ x : U, signBit (x.val p.1) * signBit (x.val p.2) := by
      simp_rw [sum_pair]
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, ← sign_sum, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- In a balanced subspace of dimension `k`, at most a fraction `1 / 100 + (99 / 100) / 2 ^ k`
of the ordered coordinate pairs are tied. The count includes the diagonal
[HeckettCostaWaldchen2026, A.7, Lemma A.6, p. 38]. -/
theorem BalancedSpace.tiedPairs_bound {U : Submodule (ZMod 2) ((Fin N → ZMod 2))}
    (h : BalancedSpace U) :
    ((tiedPairs U).card : ℚ) ≤
      (1 / 100 + (99 / 100) / 2 ^ finrank (ZMod 2) U) * (N : ℚ) ^ 2 := by
  classical
  let _ : Fintype U := Fintype.ofFinite _
  have hcard : Fintype.card U = 2 ^ finrank (ZMod 2) U := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hp : (0 : ℚ) < Fintype.card U := by rw [hcard]; positivity
  have hb (x : U) : ((N : ℚ) - 2 * hammingNorm x.val) ^ 2 ≤
      (N : ℚ) ^ 2 / 100 + if x = 0 then 99 * (N : ℚ) ^ 2 / 100 else 0 := by
    split
    · rename_i he
      simp [he, hammingNorm]
      linarith
    · rename_i he
      obtain ⟨hl, hu⟩ := h x.val x.property (fun hz => he (Subtype.ext hz))
      have hl' : (45 : ℚ) * N ≤ 100 * hammingNorm x.val := by exact_mod_cast hl
      have hu' : (100 : ℚ) * hammingNorm x.val ≤ 55 * N := by exact_mod_cast hu
      nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu')]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ => hb x
  rw [← tied_count, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const] at hh
  simp only [mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul] at hh
  have hq : (Fintype.card U : ℚ) = 2 ^ finrank (ZMod 2) U := by exact_mod_cast hcard
  rw [← hq]
  apply (mul_le_mul_iff_left₀ hp).mp
  convert hh using 1
  field_simp

private theorem sign_product {α : Type*} (E : Finset α) (x y : α → ZMod 2) :
    4 * (#{p ∈ E ×ˢ E | x p.1 ≠ x p.2 ∧ y p.1 ≠ y p.2} : ℚ) =
      (#E : ℚ)^2 - (∑ i ∈ E, signBit (x i))^2 - (∑ i ∈ E, signBit (y i))^2 +
        (∑ i ∈ E, signBit (x i) * signBit (y i))^2 := by
  have ht (i j : α) :
      4 * (if x i ≠ x j ∧ y i ≠ y j then (1 : ℚ) else 0) =
        1 - signBit (x i) * signBit (x j) - signBit (y i) * signBit (y j) +
        signBit (x i) * signBit (y i) * (signBit (x j) * signBit (y j)) := by
    rw [mul_mul_mul_comm, sign_mul, sign_mul]
    by_cases hx : x i = x j <;> by_cases hy : y i = y j <;> norm_num [hx, hy]
  rw [← sum_boole, sum_product, mul_sum]
  simp_rw [mul_sum, ht]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← mul_sum, ← sum_mul, sq]

private theorem bias {α : Type*} {E : Finset α} {u : α → Fin N}
    (hu : ∀ i, #{p ∈ E | u p = i} = 3) (x : Fin N → ZMod 2)
    (hx : 45 * N ≤ 100 * hammingNorm x ∧ 100 * hammingNorm x ≤ 55 * N) :
    (∑ p ∈ E, signBit (x (u p))) ^ 2 ≤ 9 * (N : ℚ) ^ 2 / 100 := by
  have he : (∑ p ∈ E, signBit (x (u p))) = 3 * ∑ i, signBit (x i) := by
    rw [← sum_fiberwise' E u (fun i => signBit (x i)), mul_sum]
    simp [hu]
  rw [he, sign_sum]
  have hl : (45 : ℚ) * N ≤ 100 * hammingNorm x := by exact_mod_cast hx.1
  have hh : (100 : ℚ) * hammingNorm x ≤ 55 * N := by exact_mod_cast hx.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

/-- If each row and column contains three edges and both binary labels have weight between 45
and 55 percent of `N`, at least `441 / 200 * N ^ 2` ordered edge pairs differ in both their row
and column labels [HeckettCostaWaldchen2026, A.7, proof of Lemma A.7, p. 39]. Here we sum
products of signs instead of minimizing over a count. -/
theorem separated_pairs {E : Finset (Fin N × Fin N)}
    (hr : ∀ i, #{p ∈ E | p.1 = i} = 3) (hc : ∀ i, #{p ∈ E | p.2 = i} = 3)
    {w x : Fin N → ZMod 2} (hw : 45 * N ≤ 100 * hammingNorm w ∧ 100 * hammingNorm w ≤ 55 * N)
    (hx : 45 * N ≤ 100 * hammingNorm x ∧ 100 * hammingNorm x ≤ 55 * N) :
    441 / 200 * (N : ℚ) ^ 2 ≤
      #((E ×ˢ E).filter fun ((i, a), (j, b)) => w i ≠ w j ∧ x a ≠ x b) := by
  have he : #E = 3 * N := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    simp [hr, mul_comm]
  have hp := sign_product E (fun p => w p.1) (fun p => x p.2)
  rw [he] at hp
  push_cast at hp
  have h₁ := bias (u := Prod.fst) hr w hw
  have h₂ := bias (u := Prod.snd) hc x hx
  linarith [sq_nonneg (∑ i ∈ E, signBit (w i.1) * signBit (x i.2))]

end

end Cslib.GameTheory.Debate.SAT
