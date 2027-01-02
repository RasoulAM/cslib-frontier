/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Reed–Muller codes attaining the Griesmer bound

First-order Reed–Muller codes evaluate affine functions. Shortening at the zero
input keeps homogeneous linear functions and removes that input from the table.
The two codes attain the Griesmer bound in [Roth2006], Problem 4.4(4b–c).
-/

public section

namespace Cslib.Code

open Finset Matrix
open scoped BigOperators

private def affineEncode (F : Type*) [Field F] (m : ℕ) :
    F × (Fin m → F) →ₗ[F] ((Fin m → F) → F) where
  toFun a x := a.1 + a.2 ⬝ᵥ x
  map_add' a b := by
    ext x
    change a.1 + b.1 + (a.2 + b.2) ⬝ᵥ x = (a.1 + a.2 ⬝ᵥ x) + (b.1 + b.2 ⬝ᵥ x)
    rw [add_dotProduct]
    ac_rfl
  map_smul' z a := by
    ext x
    change z * a.1 + (z • a.2) ⬝ᵥ x = z * (a.1 + a.2 ⬝ᵥ x)
    rw [smul_dotProduct, smul_eq_mul, mul_add]

private theorem affineEncode_injective (F : Type*) [Field F] (m : ℕ) :
    Function.Injective (affineEncode F m) := by
  classical
  intro a b h
  have h₀ := congrFun h 0
  have hab : a.1 = b.1 := by
    simpa only [affineEncode, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_zero, add_zero] using h₀
  refine Prod.ext hab (funext fun i => ?_)
  have hi := congrFun h (Pi.single i (1 : F))
  simpa only [affineEncode, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single_one, hab,
    add_right_inj] using hi

private theorem reedMuller_firstOrder_eq_range (F : Type*) [Field F] (m : ℕ) :
    reedMuller F m 1 = LinearMap.range (affineEncode F m) := by
  classical
  ext f
  constructor
  · rintro hf
    obtain ⟨P, hP, rfl⟩ := mem_reedMuller.mp hf
    refine ⟨(P.coeff 0, fun i => P.coeff (Finsupp.single i 1)), funext fun x => ?_⟩
    exact (MvPolynomial.eval_eq_affine_of_totalDegree_le_one hP x).symm
  · rintro ⟨a, rfl⟩
    let P : MvPolynomial (Fin m) F :=
      MvPolynomial.C a.1 + ∑ i : Fin m, MvPolynomial.C (a.2 i) * MvPolynomial.X i
    have hP : P.totalDegree ≤ 1 := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      refine max_le (by simp) (MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    refine mem_reedMuller.mpr ⟨P, hP, funext fun x => ?_⟩
    simp only [P, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
    rfl

/-- The first-order Reed–Muller code in `m` variables has dimension `m+1`. -/
theorem finrank_reedMuller_firstOrder (F : Type*) [Field F] (m : ℕ) :
    Module.finrank F (reedMuller F m 1) = m + 1 := by
  rw [reedMuller_firstOrder_eq_range, LinearMap.finrank_range_of_inj (affineEncode_injective F m),
    Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]

/-- Evaluate a homogeneous linear function at each nonzero input. -/
def shortenedFirstOrderEncode (F : Type*) [Field F] (m : ℕ) :
    (Fin m → F) →ₗ[F] ({x : Fin m → F // x ≠ 0} → F) where
  toFun a x := a ⬝ᵥ x.val
  map_add' _ _ := funext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ => smul_dotProduct _ _ _

/-- Shortening the first-order Reed–Muller code at the zero input leaves
the evaluations of homogeneous linear functions on the nonzero inputs. -/
theorem shorten_reedMuller_firstOrder_eq_range (F : Type*) [Field F] (m : ℕ) :
    shortenLinear (reedMuller F m 1)
        (Function.Embedding.subtype fun x : Fin m → F => x ≠ 0) =
      LinearMap.range (shortenedFirstOrderEncode F m) := by
  classical
  ext f
  let e := Function.Embedding.subtype fun x : Fin m → F => x ≠ 0
  rw [mem_shortenLinear, reedMuller_firstOrder_eq_range, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    have he0 : extend e f 0 = 0 :=
      extend_of_notMem e f (fun j => j.property)
    have hab : a.1 = 0 := by
      have h := congrFun ha 0
      change a.1 + a.2 ⬝ᵥ (0 : Fin m → F) = extend e f 0 at h
      simpa only [dotProduct_zero, add_zero, he0] using h
    refine ⟨a.2, funext fun x => ?_⟩
    have h := congrFun ha x.val
    change a.1 + a.2 ⬝ᵥ x.val = extend e f (e x) at h
    change a.2 ⬝ᵥ x.val = f x
    simpa only [hab, zero_add, extend_emb] using h
  · rintro ⟨a, ha⟩
    refine ⟨(0, a), funext fun x => ?_⟩
    change 0 + a ⬝ᵥ x = extend e f x
    rw [zero_add]
    by_cases hx : x = 0
    · subst x
      rw [dotProduct_zero, extend_of_notMem e f (fun j => j.property)]
    · exact (congrFun ha ⟨x, hx⟩).trans (extend_emb e f ⟨x, hx⟩).symm

private theorem sum_ceilDiv_pow_firstOrder (q m : ℕ) (hq : 2 ≤ q) :
    ∑ i ∈ range m, (q ^ (m - 1) * (q - 1)) ⌈/⌉ q ^ i = q ^ m - 1 := by
  calc
    _ = ∑ i ∈ range m, q ^ (m - 1 - i) * (q - 1) := by
      refine sum_congr rfl fun i hi => ?_
      have h := Nat.le_sub_one_of_lt (mem_range.mp hi)
      rw [show q ^ (m - 1) * (q - 1) =
          q ^ i * (q ^ (m - 1 - i) * (q - 1)) by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h],
        ← smul_eq_mul, smul_ceilDiv (pow_pos (by omega) i)]
    _ = q ^ m - 1 := by
      rw [sum_range_reflect (fun i => q ^ i * (q - 1)), ← sum_mul]
      exact geom_sum_mul_of_one_le (by omega : 1 ≤ q) m

/-- The first-order Reed–Muller code in `m` variables has distance `q^(m−1)(q−1)`. -/
theorem minDist_reedMuller_firstOrder
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) :
    minDist (reedMuller F m 1 : Set ((Fin m → F) → F)) =
      ((Fintype.card F ^ (m - 1) * (Fintype.card F - 1) : ℕ) : ℕ∞) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change minDist (reedMuller F (l + 1) 1 : Set ((Fin (l + 1) → F) → F)) =
    ((Fintype.card F ^ l * (Fintype.card F - 1) : ℕ) : ℕ∞)
  simpa only [mul_comm] using
    (minDist_reedMuller (m := l) (F := F) (d := 1) Fintype.one_lt_card)

/-- The ordinary first-order Reed–Muller code attains the Griesmer bound. -/
theorem sum_ceilDiv_pow_reedMuller_firstOrder
    (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ range (Module.finrank F (reedMuller F m 1)),
      (Fintype.card F ^ (m - 1) * (Fintype.card F - 1)) ⌈/⌉ Fintype.card F ^ i) =
      Fintype.card (Fin m → F) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [finrank_reedMuller_firstOrder, sum_range_succ, sum_ceilDiv_pow_firstOrder q m hq,
    Fintype.card_fun, Fintype.card_fin]
  have hpos : 0 < q ^ (m - 1) * (q - 1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hle : q ^ (m - 1) * (q - 1) ≤ q ^ m := by
    rw [← Nat.sub_add_cancel hm, pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have heq : (q ^ (m - 1) * (q - 1)) ⌈/⌉ q ^ m = 1 := by
    apply le_antisymm ((ceilDiv_le_iff_le_mul (pow_pos (by omega : 0 < q) m)).2 (by simpa)) ?_
    by_contra! hz
    have hz' : (q ^ (m - 1) * (q - 1)) ⌈/⌉ q ^ m = 0 := by omega
    have hp := le_smul_ceilDiv (b := q ^ (m - 1) * (q - 1)) (pow_pos (by omega : 0 < q) m)
    rw [smul_eq_mul] at hp
    rw [hz', mul_zero] at hp
    omega
  change q ^ m - 1 + (q ^ (m - 1) * (q - 1)) ⌈/⌉ q ^ m = q ^ m
  rw [heq, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]

private theorem shortenedFirstOrderEncode_injective (F : Type*) [Field F] (m : ℕ) :
    Function.Injective (shortenedFirstOrderEncode F m) := by
  classical
  intro a b h
  funext i
  have hi : (Pi.single i (1 : F) : Fin m → F) ≠ 0 := fun h0 => by
    simpa using congrFun h0 i
  have hb := congrFun h ⟨Pi.single i (1 : F), hi⟩
  change a ⬝ᵥ Pi.single i (1 : F) = b ⬝ᵥ Pi.single i (1 : F) at hb
  simpa only [dotProduct_single_one] using hb

/-- Every nonzero homogeneous linear function has the same weight on the nonzero inputs. -/
theorem hammingNorm_shortenedFirstOrderEncode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {a : Fin m → F} (ha : a ≠ 0) :
    hammingNorm (shortenedFirstOrderEncode F m a) =
      Fintype.card F ^ (m - 1) * (Fintype.card F - 1) := by
  classical
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h => by
    subst h
    exact ha (Subsingleton.elim _ _)
  let q := Fintype.card F
  have hnorm : hammingNorm (shortenedFirstOrderEncode F m a) =
      #{x : Fin m → F | a ⬝ᵥ x ≠ 0} := by
    refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
      (fun x hx => ?_)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    · have hx' := (mem_filter.1 hx).2
      have hx0 : x ≠ 0 := fun h => hx' (h ▸ dotProduct_zero _)
      exact ⟨⟨x, hx0⟩, mem_filter.2 ⟨mem_univ _, hx'⟩, rfl⟩
  have hpart := card_filter_add_card_filter_not (s := univ)
    (fun x : Fin m → F => a ⬝ᵥ x = 0)
  rw [show #{x : Fin m → F | a ⬝ᵥ x = 0} = q ^ (m - 1) by
    simpa only [dotProduct_comm a, Fintype.card_fin] using Finset.card_filter_dotProduct_eq ha 0,
    card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
  rw [hnorm]
  change q ^ (m - 1) + #{x : Fin m → F | a ⬝ᵥ x ≠ 0} = q ^ m at hpart
  have heq : q ^ m = q ^ (m - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [heq] at hpart
  change _ = q ^ (m - 1) * (q - 1)
  rw [Nat.mul_sub_one]
  omega

/-- The shortened first-order Reed–Muller code at zero has dimension `m`
and distance `q^(m−1)(q−1)`, as in [Roth2006], Problem 4.4(4c). -/
theorem finrank_and_minDist_shorten_reedMuller_firstOrder
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) :
    let C := shortenLinear (reedMuller F m 1)
      (Function.Embedding.subtype fun x : Fin m → F => x ≠ 0)
    Module.finrank F C = m ∧ minDist (C : Set ({x : Fin m → F // x ≠ 0} → F)) =
      ((Fintype.card F ^ (m - 1) * (Fintype.card F - 1) : ℕ) : ℕ∞) := by
  classical
  dsimp only
  rw [shorten_reedMuller_firstOrder_eq_range]
  refine ⟨(LinearMap.finrank_range_of_inj
    (shortenedFirstOrderEncode_injective F m)).trans (Module.finrank_fin_fun F), ?_⟩
  let L := shortenedFirstOrderEncode F m
  change minDist (L.range : Set ({x : Fin m → F // x ≠ 0} → F)) = _
  apply le_antisymm
  · let a : Fin m → F := Pi.single ⟨0, hm⟩ 1
    have ha : a ≠ 0 := fun h => by
      simpa [a] using congrFun h ⟨0, hm⟩
    have hLa : L a ≠ 0 := fun h => ha ((shortenedFirstOrderEncode_injective F m)
      (h.trans L.map_zero.symm))
    calc
      minDist (L.range : Set ({x : Fin m → F // x ≠ 0} → F)) ≤ hammingDist (L a) 0 :=
        minDist_le_hammingDist ⟨a, rfl⟩ L.range.zero_mem hLa
      _ = _ := by rw [hammingDist_zero_right, hammingNorm_shortenedFirstOrderEncode ha]
  · refine (le_minDist_iff_hammingNorm _).2 ?_
    rintro _ ⟨a, rfl⟩ ha
    have ha₀ : a ≠ 0 := fun h => ha (congrArg L h |>.trans L.map_zero)
    rw [hammingNorm_shortenedFirstOrderEncode ha₀]

/-- The shortened first-order Reed–Muller code attains the Griesmer bound. -/
theorem sum_ceilDiv_pow_shorten_reedMuller_firstOrder
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (∑ i ∈ range (Module.finrank F (shortenLinear (reedMuller F m 1)
      (Function.Embedding.subtype fun x : Fin m → F => x ≠ 0))),
      (Fintype.card F ^ (m - 1) * (Fintype.card F - 1)) ⌈/⌉ Fintype.card F ^ i) =
      Fintype.card {x : Fin m → F // x ≠ 0} := by
  classical
  rcases m.eq_zero_or_pos with rfl | hm
  · have : IsEmpty {x : Fin 0 → F // x ≠ 0} := ⟨fun x => x.property (Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton, range_zero, sum_empty, Fintype.card_eq_zero]
  have h := (finrank_and_minDist_shorten_reedMuller_firstOrder F hm).1
  rw [h, sum_ceilDiv_pow_firstOrder (Fintype.card F) m Fintype.one_lt_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin]

end Cslib.Code
