/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazApprox
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazTriangleDAG

/-!
# Harnik-Raz tests for `RealWPluck`

Concrete parameter schedule, `padToN` out-of-range truncation, degree-`0` (`k = 0`) boundary,
canonical `BinaryField` encoding (`gf2Equiv`, `hrPolyEvalMod`, `hrPolyEval`), computable
`decidableHarnikRazFn`, rejection of the swapped-`0/1` encoding graph, `IsValid` positive/negative
witnesses, `approxWire` active vs. dummy coordinate evaluation, YES/NO/inactive-regime (`k = 1`)
boundaries for `harnikRazFn`, quantitative `10^6 < S` lower-bound non-vacuity for
`MonotoneRealCircuit` and `TriangleDAG`, and asymptotic slope positivity
(`1 / 10 < 1 / (4 √3)`, `1 / 20 < 1 / (8 √3)`) with a concrete active-regime witness for
`HarnikRazAsymptotics`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRaz

open Cslib.Circuits.Monotone.RealWPluck

/-! ### Parameter schedule, `padToN`, and `k = 0` boundary -/

example :
    hrL 1 = 0 ∧ hrM 2 1 = 14 ∧ hrB 2 1 = 3 ∧ hrR 2 1 = 408 ∧
      hrBits 2 1 = 12 ∧ hrQ 2 1 = 4096 ∧ hrD 2 1 = 2 ∧
      hrCol 2 1 = 24 ∧ hrN 2 1 = 98304 ∧ hrEll 2 0 = 10 ∧
      padToN (m := 2) (q := 3) 6 {(0, 1), (1, 2)} = ({1, 5} : Finset (Fin 6)) ∧
      padToN (m := 2) (q := 3) 4 {(0, 1), (1, 2)} = ({1} : Finset (Fin 4)) := by
  decide

example (P Q : Fin (hrD 0 1) → Fin (hrQ 0 1)) (x y : Fin (hrQ 0 1)) :
    hrPolyEval 0 1 P x = hrPolyEval 0 1 Q y ∧
      hrPolyProb 0 1 (fun R => hrGraph 0 1 R = ∅) = 1 := by
  constructor
  · rw [hrPolyEval_eq_binaryField, hrPolyEval_eq_binaryField]
    have hzero (f : Fin (hrD 0 1) → Cslib.BinaryField (hrBits 0 1)) : (∑ j, f j) = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 j
    simp only [hzero]
    rfl
  · have htrue : (fun R : Fin (hrD 0 1) → Fin (hrQ 0 1) => hrGraph 0 1 R = ∅) = fun _ => True := by
      funext R
      apply propext
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      unfold hrGraph
      refine Finset.image_eq_empty.mpr ?_
      ext i
      exact absurd i.isLt (by unfold hrCol; omega)
    rw [htrue, hrPolyProb_true]

/-! ### Canonical computable `BinaryField` encoding and swapped-encoding rejection -/

example (b : ℕ) (hb : b ≠ 0) (x : Fin (hrQ 2 1)) :
    gf2Equiv b hb 0 = 0 ∧
      gf2Equiv b hb 1 = 1 ∧
      hrPolyEval 2 1 (fun j => if j.val = 1 then ⟨1, Nat.one_lt_two_pow (by grind)⟩
        else ⟨0, hrQ_pos 2 1⟩) x = x ∧
      hrPolyEvalMod 2 1 ((4105 : ℕ).bits)
        (fun j => if j.val = 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩)
        ⟨7, by decide⟩ = ⟨24, by decide⟩ ∧
      decide (harnikRazFn 1 0 Finset.univ) = false ∧
      decide (harnikRazFn 2 0 ∅) = false := by
  refine ⟨gf2Equiv_zero b hb, gf2Equiv_one b hb, ?_, ?_, by decide, by decide⟩
  · apply (gf2Equiv (hrBits 2 1) (by grind)).injective
    rw [hrPolyEval_eq_binaryField, Equiv.apply_symm_apply]
    change (∑ j : Fin 2, _) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, ↓reduceIte,
      pow_zero, pow_one]
    change gf2Equiv (hrBits 2 1) (by grind) 0 * 1 +
      gf2Equiv (hrBits 2 1) (by grind) 1 * _ = _
    rw [gf2Equiv_zero, gf2Equiv_one, zero_mul, zero_add, one_mul]
  · apply Fin.ext
    dsimp only [hrPolyEvalMod]
    simp only [show hrBits 2 1 = 12 by decide, apply_ite Fin.val]
    change Cslib.BitString.lsbValue (Cslib.BinaryField.hornerBits 12
      (Cslib.BinaryField.fieldMulMod ((4105 : ℕ).bits)) (Cslib.BitString.lowBits 12 7)
      (fun j : Fin 2 => Cslib.BitString.lowBits 12 (if j.val = 0 then 3 else 5))) = 24
    rw [Cslib.BinaryField.hornerBits_succ, Cslib.BinaryField.hornerBits_succ,
      Cslib.BinaryField.hornerBits_zero]
    decide

example {ℓ : ℕ} (hℓ : 10 ≤ ℓ) :
    let hb : hrBits 2 ℓ ≠ 0 := by grind
    let e : Fin (hrQ 2 ℓ) ≃ _ := gf2Equiv (hrBits 2 ℓ) hb
    let p0 : Fin (hrQ 2 ℓ) := ⟨0, hrQ_pos 2 ℓ⟩
    let p1 : Fin (hrQ 2 ℓ) := ⟨1, Nat.one_lt_two_pow hb⟩
    let p2 : Fin (hrQ 2 ℓ) := ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 4)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (hrBits_ge_two 2 ℓ))⟩
    let τ : Equiv.Perm (Fin (hrQ 2 ℓ)) := Equiv.swap p0 p1
    let f : Fin (hrCol 2 ℓ) → Fin (hrQ 2 ℓ) :=
      fun i => τ (e.symm (e p2 * e (τ (hrColElem 2 ℓ i))))
    let Γ₁ : Finset (Fin (hrCol 2 ℓ) × Fin (hrQ 2 ℓ)) := Finset.univ.image fun i => (i, f i)
    ¬ harnikRazFn 2 (hrN 2 ℓ) (padToN (hrN 2 ℓ) Γ₁) := by
  intro hb e p0 p1 p2 τ f Γ₁ hacc
  have hmq := hrCol_lt_hrQ (k := 2) (ℓ := ℓ) le_rfl (by omega)
  have hcol : 2 * ℓ * 2 ≤ hrCol 2 ℓ := Nat.mul_le_mul_left (2 * ℓ) (hrBits_ge_two 2 ℓ)
  have he0 : e p0 = 0 := (congrArg (gf2Equiv _ hb) (Fin.mk_zero' _)).trans (gf2Equiv_zero _ hb)
  have he1 : e p1 = 1 := (congrArg (gf2Equiv _ hb)
    (Fin.ext (Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb)).symm)).trans (gf2Equiv_one _ hb)
  rw [harnikRazFn, ite_eq_left_iff.mpr fun h => absurd
    ⟨le_rfl, hrN_mono_from (ℓ₁ := max 10 2) (ℓ₂ := ℓ) le_rfl le_rfl (by omega)⟩ h,
    hrEll_hrN (k := 2) le_rfl (by omega)] at hacc
  rcases hacc with ⟨Q, hsub⟩
  have hpt (i : Fin (hrCol 2 ℓ)) : hrPolyEval 2 ℓ Q (hrColElem 2 ℓ i) =
      τ (e.symm (e p2 * e (τ (hrColElem 2 ℓ i)))) :=
    let ⟨_, _, hi'⟩ := Finset.mem_image.mp ((padToN_subset_iff (hrQ_pos 2 ℓ) le_rfl _ _).mp
      hsub (mem_hrGraph (p := (i, hrPolyEval 2 ℓ Q (hrColElem 2 ℓ i))).mpr rfl))
    (Prod.mk.inj hi').2.symm.trans (congrArg f (Prod.mk.inj hi').1)
  have hcv (i) : (hrColElem 2 ℓ i).val = i.val := Nat.mod_eq_of_lt (lt_trans i.isLt hmq)
  let P := Function.update (fun _ : Fin (hrD 2 ℓ) => p0) ⟨1, (by omega : 1 < 2 * ℓ)⟩ p2
  have hP (x) : hrPolyEval 2 ℓ P x = e.symm (e p2 * e x) :=
    (hrPolyEval_eq_binaryField 2 ℓ P x).trans <| congrArg e.symm <| (Finset.sum_eq_single
      ⟨1, (by omega : 1 < 2 * ℓ)⟩ (fun j _ hj => by
        rw [show P j = p0 from Function.update_of_ne hj _ _, show gf2Equiv _ _ p0 = 0 from he0,
          zero_mul]) (fun h => absurd (Finset.mem_univ _) h)).trans (by
        rw [show P ⟨1, (by omega : 1 < 2 * ℓ)⟩ = p2 from Function.update_self _ _ _, pow_one]
        rfl)
  let invIdx : Fin (hrCol 2 ℓ) := ⟨(e.symm (e p2)⁻¹).val % hrCol 2 ℓ, Nat.mod_lt _ (by omega)⟩
  let bad : Finset (Fin (hrCol 2 ℓ)) := {⟨0, by omega⟩, ⟨1, by omega⟩, invIdx}
  obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ bad) (by
    have := Finset.le_card_sdiff bad Finset.univ
    have : bad.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    simp only [Finset.card_univ, Fintype.card_fin, hrD] at *
    omega : hrD 2 ℓ ≤ _)
  let T := S.image fun i => (i, hrPolyEval 2 ℓ P (hrColElem 2 ℓ i))
  have hc : T.card = hrD 2 ℓ := (S.card_image_of_injective fun _ _ h => (Prod.mk.inj h).1).trans hSc
  have hP' : T ⊆ hrGraph 2 ℓ P := Finset.image_subset_iff.mpr fun _ _ => mem_hrGraph.mpr rfl
  have hQ' : T ⊆ hrGraph 2 ℓ Q := Finset.image_subset_iff.mpr fun i hi => by
    have hd := (Finset.mem_sdiff.mp (hSsub hi)).2
    simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    let c := hrColElem 2 ℓ i
    have hi0 : c ≠ p0 := fun h => hd.1 (Fin.ext ((hcv i).symm.trans (congrArg Fin.val h : _ = 0)))
    have hi1 : c ≠ p1 := fun h => hd.2.1 (Fin.ext ((hcv i).symm.trans (congrArg Fin.val h : _ = 1)))
    exact mem_hrGraph.mpr (by rw [hpt i, hP, Equiv.swap_apply_of_ne_of_ne hi0 hi1,
      Equiv.swap_apply_of_ne_of_ne (e.symm_apply_eq.not.mpr (he0.symm ▸ mul_ne_zero
        (he0 ▸ e.injective.ne (Fin.ne_of_val_ne (Nat.succ_ne_zero 1))) (he0 ▸ e.injective.ne hi0)))
      (fun h => hd.2.2 (Fin.ext <| (Nat.mod_eq_of_lt i.isLt).symm.trans <| congrArg (· % hrCol 2 ℓ)
        ((hcv i).symm.trans <| congrArg Fin.val <| e.eq_symm_apply.mpr <|
          eq_inv_of_mul_eq_one_right (he1 ▸ e.symm_apply_eq.mp h))))])
  have hQP : Q = P := by_contra fun hn => by
    have hp := hrPolyProb_subset_hrGraph hmq.le T (isValid_subset hP' (isValid_hrGraph 2 ℓ P)) hc.le
    rw [hc, hrPolyProb, inv_eq_one_div,
      div_left_inj₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hrQ_pos 2 ℓ).ne'))] at hp
    have h := (Finset.sum_le_univ_sum_of_nonneg (s := ({Q, P} : Finset _))
      (f := fun R => @ite ℝ (T ⊆ hrGraph 2 ℓ R) (Classical.propDecidable _) 1 0)
      fun _ => by split_ifs <;> norm_num).trans_eq hp
    linarith [show (1 : ℝ) + 1 ≤ 1 by simpa only [Finset.sum_pair hn, hQ', hP', ↓reduceIte] using h]
  have h0 := hpt ⟨0, by omega⟩
  rw [hQP, hP, show hrColElem 2 ℓ ⟨0, by omega⟩ = p0 from Fin.ext (hcv ⟨0, by omega⟩ : _ = 0),
    Equiv.swap_apply_left, he0, he1, mul_zero, mul_one, ← he0, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero 1))
      (Fin.ne_of_val_ne (Nat.succ_ne_self 1))] at h0
  exact absurd (congrArg Fin.val h0) (Nat.zero_ne_add_one 1)

/-! ### `IsValid` boundary and `2`-wise independence -/

example :
    IsValid ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∧
    ¬ IsValid ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∧
    (let T : Finset (Fin (hrCol 2 1) × Fin (hrQ 2 1)) :=
      {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)}
    hrPolyProb 2 1 (fun P => T ⊆ hrGraph 2 1 P) = ((4096 : ℝ) ^ 2)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hfst
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hfst; exact absurd hfst (by decide)
    · rw [Finset.mem_singleton.mp ha'] at hfst ⊢
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd hfst (by decide)
      · rw [Finset.mem_singleton.mp hb']
  · intro h; exact absurd (h (0, 0) (by simp) (0, 1) (by simp) rfl) (by decide)
  · intro T
    have hvalid : IsValid T := fun a ha b hb hfst => by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · rw [Finset.mem_singleton.mp hb'] at hfst
          exact absurd (congrArg Fin.val hfst) (by decide)
      · rw [Finset.mem_singleton.mp ha'] at hfst ⊢
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd (congrArg Fin.val hfst) (by decide)
        · rw [Finset.mem_singleton.mp hb']
    have hcard : T.card = 2 := by
      rw [Finset.card_pair]
      intro h; exact absurd (congrArg (fun p : Fin (hrCol 2 1) × Fin (hrQ 2 1) => p.1.val) h)
        (by decide)
    rw [hrPolyProb_subset_hrGraph (k := 2) (ℓ := 1) (by decide) T hvalid (by rw [hcard]; decide),
      hcard, show hrQ 2 1 = 4096 by decide]
    norm_num

/-! ### `approxWire` active vs. dummy coordinate and interior `hrEll` -/

example :
    let N := hrN 2 1 + 1
    have hCol : 0 < hrCol 2 1 := Nat.mul_pos (by decide) (by unfold hrBits; omega)
    have hQ : 0 < hrQ 2 1 := hrQ_pos 2 1
    let F : Fin 0 → WeightedFamily (Fin (hrCol 2 1) × Fin (hrQ 2 1)) := Fin.elim0
    let z : Finset (Fin (hrCol 2 1) × Fin (hrQ 2 1)) := {(⟨0, hCol⟩, ⟨0, hQ⟩)}
    (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨0, by omega⟩)).eval z = 1 ∧
      (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨hrN 2 1, by omega⟩)).eval z = 0 ∧
      hrEll 2 (hrN 2 10 + 1) = 10 := by
  intro N hCol hQ F z
  refine ⟨?_, ?_, ?_⟩
  · rw [approxWire_eval_input]
    have hmem : (⟨0, by omega⟩ : Fin N) ∈ padToN N z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨0, hCol⟩, ⟨0, hQ⟩, Finset.mem_singleton_self _, by simp⟩
    split_ifs; rfl
  · rw [approxWire_eval_input]
    have hnot : (⟨hrN 2 1, by omega⟩ : Fin N) ∉ padToN N z := by
      unfold padToN; rw [Finset.mem_filter]
      rintro ⟨_, i, j, _, heq⟩
      have hlt : i.val * hrQ 2 1 + j.val < hrCol 2 1 * hrQ 2 1 :=
        calc i.val * hrQ 2 1 + j.val < i.val * hrQ 2 1 + hrQ 2 1 := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * hrQ 2 1 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ hrCol 2 1 * hrQ 2 1 := Nat.mul_le_mul_right _ i.isLt
      change i.val * hrQ 2 1 + j.val = hrCol 2 1 * hrQ 2 1 at heq; omega
    split_ifs; rfl
  · have hspec := hrEll_spec (k := 2) (N := hrN 2 10 + 1) (by decide) (Nat.le_succ _)
    have h10_le : 10 ≤ hrEll 2 (hrN 2 10 + 1) := hspec.left
    have hstep_gap : hrN 2 10 + 1 < hrN 2 11 := by
      have hb10 : hrBits 2 10 = 16 := by decide
      have hb11 : hrBits 2 11 = 16 := by decide
      unfold hrN hrCol hrQ; rw [hb10, hb11]; norm_num
    by_contra hne
    have h11 : 11 ≤ hrEll 2 (hrN 2 10 + 1) := by omega
    have hmono := hrN_mono_from (k := 2) (by decide) (by decide) h11
    omega

/-! ### YES/NO/inactive boundaries and quantitative `10^6 < S` non-vacuity -/

example :
    let N := hrN 2 10
    let P₀ : Fin (hrD 2 (hrEll 2 N)) → Fin (hrQ 2 (hrEll 2 N)) := fun _ => ⟨0, hrQ_pos 2 _⟩
    harnikRazFn 2 N (padToN N (hrGraph 2 (hrEll 2 N) P₀)) ∧
      ¬ harnikRazFn 2 N ∅ ∧ ¬ harnikRazFn 1 0 Finset.univ := by
  intro N P₀
  refine ⟨harnikRazFn_padToN_hrGraph (k := 2) (N := N) le_rfl
      (by decide : hrN 2 (max 10 2) ≤ N) P₀,
    not_harnikRazFn_empty 2 N, by unfold harnikRazFn; simp⟩

example {S : ℕ} (C : MonotoneRealCircuit 2 (hrN 2 10) S)
    (hcomp : ComputesBoolFn C (harnikRazFn 2 (hrN 2 10))) : 1000000 < S := by
  have hN : hrN 2 (max 10 2) ≤ hrN 2 10 := by rw [show max 10 2 = 10 by decide]
  have hlb := (harnikRaz_exact_size_lb (k := 2) le_rfl hN C hcomp).right
  rw [hrEll_hrN (k := 2) le_rfl (by omega)] at hlb
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  exact_mod_cast lt_of_lt_of_le hnum hlb

example {S : ℕ}
    (T : TriangleDAG (hrN 2 (hrEll 2 (hrN 2 10))) S
      (hrYesSet (hrEll 2 (hrN 2 10))) (hrNoSet (hrEll 2 (hrN 2 10)))) : 1000000 < S := by
  have hlb := harnikRaz_triangleDAG_size_lb (N := hrN 2 10) le_rfl T
  have h20 := (hrP2_no_sound (k := 2) (ℓ := 10) le_rfl (by decide)).right
  rw [hrEll_hrN (k := 2) le_rfl (by omega)] at hlb
  have h1 : (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) ≤
      (1 - ((hrQ 2 10 : ℝ) ^ (hrD 2 10))⁻¹) * (4 : ℝ) ^ (10 : ℕ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  exact_mod_cast lt_of_lt_of_le hnum (h1.trans hlb)

/-! ### Asymptotic slopes and active-regime witness (`HarnikRazAsymptotics`) -/

section HarnikRazAsymptotics

/-- The fan-in-2 base-2 asymptotic slope `1 / (4 √3)` strictly exceeds `1 / 10`, so the
`harnikRaz_asymptotic_kary_lb` exponent bound is strictly positive at `ε = 1 / 10`. -/
example : (1 : ℝ) / 10 < 1 / (4 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 4 * Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- The exponentially-weak-advantage slope `1 / (8 √3)` strictly exceeds `1 / 20`. -/
example : (1 : ℝ) / 20 < 1 / (8 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 8 * Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- In the active regime `N ≥ hrN 2 10`, `harnikRaz_asymptotic_kary_lb` and `eventually_hrEll_ge`
yield a concrete witness `N` with `100 ≤ hrEll 2 N` and strictly positive base-2 bound. -/
example : ∃ N : ℕ, hrN 2 10 ≤ N ∧ 100 ≤ hrEll 2 N ∧
    (0 : ℝ) < Real.logb 2 ((1 : ℝ) * (4 : ℝ) ^ hrEll 2 N) := by
  obtain ⟨N₁, hN₁⟩ := eventually_hrEll_ge (k := 2) le_rfl 100
  have hEv := harnikRaz_asymptotic_kary_lb.right 1 ((1 : ℝ) / 10) (by norm_num) (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₂, hN₂⟩ := hEv
  let N := max (max 2 (hrN 2 10)) (max N₁ N₂)
  refine ⟨N, le_trans (le_max_right _ _) (le_max_left _ _),
    hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  have hbound := (hN₂ N (le_trans (le_max_right _ _) (le_max_right _ _))).left
  have hslope : (0 : ℝ) < 1 / (4 * Real.sqrt 3) - 1 / 10 := by
    have hsq : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < 4 * Real.sqrt 3 := by
      have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hlt : (1 : ℝ) / 10 < 1 / (4 * Real.sqrt 3) := by
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      linarith
    linarith
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hlog_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (Real.log_pos (by norm_num))
  have hrhs_pos : (0 : ℝ) < (1 / (4 * Real.sqrt 3) - 1 / 10) *
      (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) :=
    mul_pos hslope (div_pos hsqrt_pos hlog_pos)
  linarith

end HarnikRazAsymptotics

end CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRaz
