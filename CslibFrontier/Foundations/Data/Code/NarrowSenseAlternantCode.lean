/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Frobenius redundancy for narrow-sense alternant codes

For a base field with `q` elements, the `q`-power Frobenius takes the check at exponent `e`
to the check at exponent `q * e`. Counting exponents that are not multiples of `q` yields
the narrow-sense alternant dimension bound.

## Main results

* `mem_alternantCode_narrow_iff`: the checks at multiples of the field cardinality are redundant.
* `sub_le_finrank_alternantCode_narrow`: the improved dimension bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.26][Roth2006]
-/

public section

namespace Cslib.Code

variable {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Fintype ι]

/-- Membership in the narrow-sense alternant kernel is equivalent to checking the positive
exponents below `D` that are not divisible by the base field cardinality. -/
theorem mem_alternantCode_narrow_iff {α : ι → E} {c : ι → F} {D : ℕ} :
    c ∈ alternantCode F α α D ↔
      ∀ e, 0 < e → e < D → ¬ Fintype.card F ∣ e →
        ∑ i, algebraMap F E (c i) * α i ^ e = 0 := by
  have hChecks : c ∈ alternantCode F α α D ↔
      ∀ e, 0 < e → e < D → ∑ i, algebraMap F E (c i) * α i ^ e = 0 := by
    rw [alternantCode, mem_subfieldSubcode, mem_parityCheckCode_grsParityCheck]
    simp only [Pi.mul_apply, mul_assoc, ← pow_succ']
    constructor
    · rintro h (e | e) he heD
      · omega
      · exact h e (by omega)
    · intro h j hj
      exact h (j + 1) (by omega) (by omega)
  rw [hChecks]
  refine ⟨fun h e he heD _ => h e he heD, fun h e he heD => ?_⟩
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hdiv : Fintype.card F ∣ e
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : 0 < a := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at he
      have ha' : a < Fintype.card F * a := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right Fintype.one_lt_card ha
      let frob := FiniteField.frobeniusAlgHom F E
      calc
        ∑ i, algebraMap F E (c i) * α i ^ (Fintype.card F * a) =
            ∑ i, frob (algebraMap F E (c i) * α i ^ a) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, AlgHom.commutes, map_pow]
          simp only [frob, FiniteField.coe_frobeniusAlgHom, ← pow_mul]
        _ = frob (∑ i, algebraMap F E (c i) * α i ^ a) := (map_sum frob _ _).symm
        _ = 0 := by rw [ih a ha' ha (ha'.trans heD), map_zero]
    · exact h e he heD hdiv

/-- The number of positive exponents up to `n` that are not divisible by `q`, in the
ceiling form used by Roth. -/
private theorem ceilDiv_check_count (n q : ℕ) (hq : 0 < q) :
    ((q - 1) * n) ⌈/⌉ q = n - n / q := by
  have hn : n < q * (n + 1) :=
    (Nat.lt_succ_self n).trans_le (Nat.le_mul_of_pos_left _ hq)
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc (by omega : 1 ≤ q),
    ← Nat.mul_succ, Nat.sub_mul, one_mul, Nat.mul_sub_div n q (n + 1) hn,
    Nat.add_sub_add_right]

/-- **Narrow-sense alternant dimension over a finite field** [Roth2006], Problem 5.26.
For a base field of order `q` and extension degree `m`, at most
`ceil((q - 1) * (D - 1) / q) * m` base-field scalar checks are needed.
The dimension bound holds without conditions on the locators. -/
theorem sub_le_finrank_alternantCode_narrow [FiniteDimensional F E] (α : ι → E) (D : ℕ) :
    Fintype.card ι -
        (((Fintype.card F - 1) * (D - 1)) ⌈/⌉ Fintype.card F) * Module.finrank F E ≤
      Module.finrank F (alternantCode F α α D) := by
  rw [ceilDiv_check_count _ _ Fintype.card_pos]
  let rows := (Finset.Ioc 0 (D - 1)).filter fun e => ¬ Fintype.card F ∣ e
  let H : Matrix rows ι E := Matrix.of fun e i => α i ^ e.val
  have hCode : subfieldSubcode F (parityCheckCode H) = alternantCode F α α D := by
    ext c
    rw [mem_subfieldSubcode, mem_parityCheckCode_iff_forall_dotProduct,
      mem_alternantCode_narrow_iff]
    simp only [H, dotProduct, Matrix.of_apply, mul_comm]
    constructor
    · intro h e he heD hnd
      exact h ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨he, by omega⟩, hnd⟩⟩
    · intro h e
      have hr := Finset.mem_filter.mp e.property
      obtain ⟨he, heD⟩ := Finset.mem_Ioc.mp hr.1
      exact h e he (by omega) hr.2
  have hRows : rows.card = (D - 1) - (D - 1) / Fintype.card F := by
    have hPartition := Finset.card_filter_add_card_filter_not
      (s := Finset.Ioc 0 (D - 1)) (fun e => Fintype.card F ∣ e)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at hPartition
    change _ + rows.card = _ at hPartition
    exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using hPartition)
  have hRank := card_le_finrank_parityCheckCode_add
    (ForMathlib.Matrix.basisExpand (Module.finBasis F E) H)
  rw [parityCheckCode_basisExpand, hCode, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, hRows, Nat.mul_comm (Module.finrank F E)] at hRank
  omega

-- Over GF(9), all eight nonzero locators and D = 4 give dimension at least four.
private example [Fintype (GaloisField 3 2)ˣ] :
    4 ≤ Module.finrank (ZMod 3)
      (alternantCode (ZMod 3) (Units.val : (GaloisField 3 2)ˣ → GaloisField 3 2) Units.val 4) := by
  have hRank := sub_le_finrank_alternantCode_narrow (F := ZMod 3)
    (Units.val : (GaloisField 3 2)ˣ → GaloisField 3 2) 4
  rw [Fintype.card_eq_nat_card, Nat.card_units, GaloisField.card 3 2 (by decide), ZMod.card,
    GaloisField.finrank 3 (by decide : (2 : ℕ) ≠ 0)] at hRank
  exact hRank

end Cslib.Code
