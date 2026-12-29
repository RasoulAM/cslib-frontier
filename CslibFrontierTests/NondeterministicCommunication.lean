/-
Copyright (c) 2026 András Z. Salamon, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.Nondeterministic.Functions
import CslibFrontier.Computability.Communication.Nondeterministic.TwoCoverProtocol

/-! # Nondeterministic communication complexity (covers, relations, and inner product) tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.NondeterministicCommunication

open Finset Cslib Cslib.Communication Cslib.Communication.Nondeterministic

private theorem card_mul_le_one_of_equality (S T : Finset (Fin 3))
    (h : ∀ x ∈ S, ∀ y ∈ T, equality x y = true) : #S * #T ≤ 1 := by
  revert h
  decide +revert

private theorem ecomplexityFun_false_equality_bool :
    ecomplexityFun false (equality : Bool → Bool → Bool) Set.univ Set.univ = 1 := by
  refine le_antisymm (ecomplexityFun_le_iff.mpr ?_) ?_
  · refine ⟨fun w => ({w 0}, {!w 0}), isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
    · intro w x _ hx y _ hy
      simp only [Set.mem_singleton_iff] at hx hy
      simp [equality, hx, hy]
    · intro x _ y _ h
      refine ⟨fun _ => x, rfl, ?_⟩
      cases x <;> cases y <;> simp_all [equality]
  · refine le_ecomplexityFun_of_isFoolingSet (S := {(false, true), (true, false)}) ?_ (by simp)
      (by decide)
    simp [IsFoolingSet, equality]

private def promiseEq (x y : Bool) (b : Bool) : Prop := x = y → b = true

private def eqProtocol : Protocol Bool Bool Bool :=
  .alice id (.bob id (.output true) (.output false)) (.bob id (.output false) (.output true))

/-- Exact `N¹(EQ)` on `Fin 3`, subdomain collapse, fooling-set and rectangle-size bounds, `N⁰(EQ)`
and negation on `Bool`, `promiseEq` vs unsatisfiable relation, protocol upper bound, and
`N⁰(IP₁) = 1`. -/
example :
    ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) Set.univ Set.univ = 2 ∧
    ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) {0} {0, 1} = 0 ∧
    (1 : ℕ∞) ≤ ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) {0, 1} {0, 1} ∧
    ecomplexityFun true (fun x y : Bool => !equality x y) Set.univ Set.univ = 1 ∧
    ecomplexity true (fun x y b => promiseEq x y (!b)) Set.univ Set.univ = 0 ∧
    ecomplexity true (fun (_ _ _ : Bool) => False) Set.univ Set.univ = ⊤ ∧
    ecomplexityFun true (equality : Bool → Bool → Bool) Set.univ Set.univ ≤ 2 ∧
    ecomplexity true promiseEq Set.univ Set.univ = 0 ∧
    ecomplexityFun false (fun x y : BitString 1 => x ⬝ᵥ y) Set.univ Set.univ = 1 := by
  have hzero : ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) {0} Set.univ = 0 :=
    nonpos_iff_eq_zero.mp <| ecomplexityFun_le_iff.mpr ⟨fun _ => ({0}, {0}), isCover_fun_iff.mpr
      ⟨fun _ x hx _ y _ hy => by simp_all [equality],
        fun x hx y _ h => ⟨0, hx, by simp_all [equality]⟩⟩⟩
  have hprom : ecomplexity false promiseEq Set.univ Set.univ = 0 :=
    nonpos_iff_eq_zero.mp <| ecomplexity_le_iff.mpr
      ⟨fun _ => (∅, ∅), fun _ _ _ hx => hx.elim, fun _ _ _ _ h => (h fun _ => rfl).elim⟩
  refine ⟨?_,
    nonpos_iff_eq_zero.mp <| (ecomplexityFun_mono le_rfl (Set.subset_univ _)).trans hzero.le,
    le_ecomplexityFun_of_isFoolingSet (isFoolingSet_equality {0, 1}) (by decide) (by decide),
    by rw [ecomplexityFun_not, Bool.not_true, ecomplexityFun_false_equality_bool],
    by rw [ecomplexity_not, Bool.not_true, hprom],
    top_le_iff.mp <| le_ecomplexity_iff.mpr fun _ ⟨C, hmem, hcov⟩ => by
      obtain ⟨w, hx, hy⟩ := hcov false trivial false trivial id
      exact (hmem w _ trivial hx _ trivial hy).elim,
    (ecomplexityFun_le_protocol true).trans <|
      (Protocol.ecomplexityFun_le_depth (p := eqProtocol)
        (funext₂ fun x y => by cases x <;> cases y <;> rfl)).trans (by decide),
    nonpos_iff_eq_zero.mp <| (ecomplexity_le_protocol true).trans <|
      (Protocol.ecomplexity_le_depth (p := .output true) (R := promiseEq) (A := Set.univ)
        (B := Set.univ) fun _ _ _ _ _ => rfl).trans (by simp),
    ?_⟩
  · refine le_antisymm (ecomplexityFun_le_iff.mpr ?_) (le_ecomplexityFun_iff.mpr fun k hk => ?_)
    · let e := BitString.equivFin 2
      refine ⟨fun w => ({x | (x : ℕ) = e w}, {y | (y : ℕ) = e w}), isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
      · intro w x _ hx y _ hy
        simp only [Set.mem_ofPred_eq] at hx hy
        simp [equality, Fin.ext_iff, hx, hy]
      · intro x _ y _ h
        simp only [equality, decide_eq_true_eq] at h
        exact ⟨e.symm ⟨x, by omega⟩, by simp, by simp [h]⟩
    · have : #{q ∈ (univ : Finset (Fin 3)) ×ˢ univ | equality q.1 q.2 = true} ≤ 2 ^ k * 1 :=
        HasCover.card_le_two_pow_mul (fun S _ T _ h => card_mul_le_one_of_equality S T h)
          (by simpa only [coe_univ] using hk)
      have h3 : #{q ∈ (univ : Finset (Fin 3)) ×ˢ univ | equality q.1 q.2 = true} = 3 := by decide
      rw [h3, mul_one] at this
      have : 2 ≤ k := by rcases k with _ | _ | k <;> simp_all
      exact_mod_cast this
  · refine le_antisymm (ecomplexityFun_le_iff.mpr ?_) (le_ecomplexityFun_false_dotProduct 1)
    refine ⟨fun w => if w 0 then ({x | x 0 = false}, Set.univ) else (Set.univ, {y | y 0 = false}),
      isCover_fun_iff.mpr ⟨fun w x _ hx y _ hy => ?_, fun x _ y _ h => ?_⟩⟩
    · cases hw : w 0 <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true, Set.mem_ofPred_eq,
        Set.mem_univ] at hx hy <;> simp [dotProduct, Bool.mul_eq_and, hx, hy]
    · cases hx : x 0
      · exact ⟨fun _ => true, by simp [hx], trivial⟩
      · refine ⟨fun _ => false, trivial, ?_⟩
        simpa [dotProduct, Bool.mul_eq_and, hx] using h

end CslibFrontierTests.NondeterministicCommunication

namespace CslibFrontierTests.NondeterministicCommunication.TwoCoverProtocol

open Cslib Cslib.Communication Cslib.Communication.Nondeterministic

private def andZeroCover : BitString 1 → Set Bool × Set Bool :=
  fun w => if w 0 then (Set.univ, {false}) else ({false}, Set.univ)

private def andOneCover : BitString 0 → Set Bool × Set Bool :=
  fun _ => ({true}, {true})

private theorem andZeroCover_isCover :
    IsCover false (fun x y b => (x && y) = b) Set.univ Set.univ andZeroCover := by
  refine isCover_fun_iff.mpr ⟨fun w x _ hx y _ hy => ?_, fun x _ y _ h => ?_⟩
  · cases hw : w 0 <;> simp [andZeroCover, hw] at hx hy <;> simp [hx, hy]
  · cases x
    · exact ⟨fun _ => false, by simp [andZeroCover]⟩
    · refine ⟨fun _ => true, ?_⟩
      simpa [andZeroCover] using h

private theorem andOneCover_isCover :
    IsCover true (fun x y b => (x && y) = b) Set.univ Set.univ andOneCover := by
  refine isCover_fun_iff.mpr ⟨fun _ x _ hx y _ hy => ?_, fun x _ y _ h => ?_⟩
  · simp only [andOneCover, Set.mem_singleton_iff] at hx hy
    simp [hx, hy]
  · cases x <;> cases y <;> simp_all [andOneCover]

private def partialRel (x y b : Bool) : Prop :=
  (x = false ∧ y = true → b = false) ∧ (x = true ∧ y = false → b = true)

/-- Constant `true` and `false` functions: empty-cover `coverNumberFun` gives depth `0` via
`ecomplexityFun_le_of_coverNumberFun`, while `HasCover ... 0` gives depth at most `2` via
`exists_protocol_of_hasCover`. -/
example :
    Protocol.ecomplexityFun (fun _ _ : Bool => true) ≤ 0 ∧
    Protocol.ecomplexityFun (fun _ _ : Bool => false) ≤ 0 ∧
    (∃ q : Protocol Bool Bool Bool, q.run = (fun _ _ => true) ∧ q.depth ≤ 2) ∧
    (∃ q : Protocol Bool Bool Bool, q.run = (fun _ _ => false) ∧ q.depth ≤ 2) := by
  have ht0 : coverNumberFun false (fun _ _ : Bool => true) Set.univ Set.univ ≤ 0 := by
    simpa using (isCover_fun_iff.mpr ⟨fun i => i.elim0,
      fun _ _ _ _ h => Bool.noConfusion h⟩ :
      IsCover false (fun (_ _ b : Bool) => true = b) Set.univ Set.univ
        (Fin.elim0 : Fin 0 → Set Bool × Set Bool)).coverNumberFun_le
  have ht1 : coverNumberFun true (fun _ _ : Bool => true) Set.univ Set.univ ≤ 1 := by
    simpa using (isCover_fun_iff.mpr ⟨fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => ⟨(0 : Fin 1), trivial, trivial⟩⟩ :
      IsCover true (fun (_ _ b : Bool) => true = b) Set.univ Set.univ
        (fun _ : Fin 1 => (Set.univ, Set.univ))).coverNumberFun_le
  have hf0 : coverNumberFun false (fun _ _ : Bool => false) Set.univ Set.univ ≤ 1 := by
    simpa using (isCover_fun_iff.mpr ⟨fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => ⟨(0 : Fin 1), trivial, trivial⟩⟩ :
      IsCover false (fun (_ _ b : Bool) => false = b) Set.univ Set.univ
        (fun _ : Fin 1 => (Set.univ, Set.univ))).coverNumberFun_le
  have hf1 : coverNumberFun true (fun _ _ : Bool => false) Set.univ Set.univ ≤ 0 := by
    simpa using (isCover_fun_iff.mpr ⟨fun i => i.elim0,
      fun _ _ _ _ h => Bool.noConfusion h⟩ :
      IsCover true (fun (_ _ b : Bool) => false = b) Set.univ Set.univ
        (Fin.elim0 : Fin 0 → Set Bool × Set Bool)).coverNumberFun_le
  have htHas0 : HasCover false (fun (_ _ b : Bool) => true = b) Set.univ Set.univ 0 :=
    ⟨fun _ => (∅, ∅), isCover_fun_iff.mpr ⟨fun _ _ _ hx => hx.elim,
      fun _ _ _ _ h => Bool.noConfusion h⟩⟩
  have htHas1 : HasCover true (fun (_ _ b : Bool) => true = b) Set.univ Set.univ 0 :=
    ⟨fun _ => (Set.univ, Set.univ), isCover_fun_iff.mpr ⟨fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => ⟨Fin.elim0, trivial, trivial⟩⟩⟩
  have hfHas0 : HasCover false (fun (_ _ b : Bool) => false = b) Set.univ Set.univ 0 :=
    ⟨fun _ => (Set.univ, Set.univ), isCover_fun_iff.mpr ⟨fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => ⟨Fin.elim0, trivial, trivial⟩⟩⟩
  have hfHas1 : HasCover true (fun (_ _ b : Bool) => false = b) Set.univ Set.univ 0 :=
    ⟨fun _ => (∅, ∅), isCover_fun_iff.mpr ⟨fun _ _ _ hx => hx.elim,
      fun _ _ _ _ h => Bool.noConfusion h⟩⟩
  refine ⟨?_, ?_, exists_protocol_of_hasCover htHas0 htHas1,
    exists_protocol_of_hasCover hfHas0 hfHas1⟩
  · simpa using ecomplexityFun_le_of_coverNumberFun ht0 ht1
  · simpa using ecomplexityFun_le_of_coverNumberFun hf0 hf1

/-- Single-candidate sharpness (`a = 0, b = 0`): `fun (x _ : Bool) => x` has `N⁰ = 0` and
`N¹ = 0`, requires at least `1` bit (`1 ≤ D(f)`), and satisfies `D(f) ≤ 2` via the two-cover
bound, demonstrating why the `+ 1` terms in `2 * (a + 1) * (b + 1)` cannot be dropped. -/
example :
    ecomplexityFun false (fun (x _ : Bool) => x) Set.univ Set.univ = 0 ∧
    ecomplexityFun true (fun (x _ : Bool) => x) Set.univ Set.univ = 0 ∧
    1 ≤ Protocol.ecomplexityFun (fun (x _ : Bool) => x) ∧
    Protocol.ecomplexityFun (fun (x _ : Bool) => x) ≤ 2 := by
  have h₀ : ecomplexityFun false (fun (x _ : Bool) => x) Set.univ Set.univ ≤ 0 :=
    ecomplexityFun_le_iff.mpr ⟨fun _ => ({false}, Set.univ),
      isCover_fun_iff.mpr ⟨fun _ x _ hx _ _ _ => hx, fun x _ _ _ hx => ⟨Fin.elim0, hx, trivial⟩⟩⟩
  have h₁ : ecomplexityFun true (fun (x _ : Bool) => x) Set.univ Set.univ ≤ 0 :=
    ecomplexityFun_le_iff.mpr ⟨fun _ => ({true}, Set.univ),
      isCover_fun_iff.mpr ⟨fun _ x _ hx _ _ _ => hx, fun x _ _ _ hx => ⟨Fin.elim0, hx, trivial⟩⟩⟩
  have hlb : (1 : ℕ∞) ≤ Protocol.ecomplexityFun (fun (x _ : Bool) => x) := by
    refine Protocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
    cases p with
    | output z =>
      have hfalse := congrFun (congrFun hp false) false
      have htrue := congrFun (congrFun hp true) false
      simp only [Protocol.run_output] at hfalse htrue
      exact (Bool.false_ne_true (hfalse.symm.trans htrue)).elim
    | alice _ p₀ p₁ | bob _ p₀ p₁ =>
      simp only [Protocol.depth_alice, Protocol.depth_bob]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hub : Protocol.ecomplexityFun (fun (x _ : Bool) => x) ≤ 2 := by
    simpa using ecomplexityFun_le_of_nondeterministic h₀ h₁
  exact ⟨nonpos_iff_eq_zero.mp h₀, nonpos_iff_eq_zero.mp h₁, hlb, hub⟩

/-- Boolean AND with its two natural `0`-rectangles overlapping at `(false, false)`: verifies the
overlap witness, `N⁰ = 1`, `N¹ = 0`, the deterministic protocol of depth at most `4` via
`exists_protocol_of_hasCover`, and `D(AND) ≤ 4` via `ecomplexityFun_le_two_mul_nondeterministic`. -/
example :
    let w₀ : BitString 1 := fun _ => false
    let w₁ : BitString 1 := fun _ => true
    w₀ ≠ w₁ ∧
    (false ∈ (andZeroCover w₀).1 ∧ false ∈ (andZeroCover w₀).2) ∧
    (false ∈ (andZeroCover w₁).1 ∧ false ∈ (andZeroCover w₁).2) ∧
    ecomplexityFun false (fun x y : Bool => x && y) Set.univ Set.univ = 1 ∧
    ecomplexityFun true (fun x y : Bool => x && y) Set.univ Set.univ = 0 ∧
    (∃ q : Protocol Bool Bool Bool, q.run = (fun x y => x && y) ∧ q.depth ≤ 4) ∧
    Protocol.ecomplexityFun (fun x y : Bool => x && y) ≤ 4 := by
  let w₀ : BitString 1 := fun _ => false
  let w₁ : BitString 1 := fun _ => true
  have hne : w₀ ≠ w₁ := fun h => Bool.false_ne_true (congrFun h 0)
  have hN0 : ecomplexityFun false (fun x y : Bool => x && y) Set.univ Set.univ = 1 := by
    refine le_antisymm (ecomplexityFun_le_iff.mpr ⟨andZeroCover, andZeroCover_isCover⟩) ?_
    refine le_ecomplexityFun_of_isFoolingSet (S := {(false, true), (true, false)}) ?_
      (by simp) (by decide)
    simp [IsFoolingSet]
  have hN1 : ecomplexityFun true (fun x y : Bool => x && y) Set.univ Set.univ = 0 :=
    nonpos_iff_eq_zero.mp (ecomplexityFun_le_iff.mpr ⟨andOneCover, andOneCover_isCover⟩)
  have hub : Protocol.ecomplexityFun (fun x y : Bool => x && y) ≤ 4 := by
    have hbound := ecomplexityFun_le_two_mul_nondeterministic (fun x y : Bool => x && y)
    rw [hN0, hN1] at hbound
    exact hbound.trans (by norm_num)
  refine ⟨hne, by simp [andZeroCover], by simp [andZeroCover], hN0, hN1,
    exists_protocol_of_hasCover ⟨andZeroCover, andZeroCover_isCover⟩
      ⟨andOneCover, andOneCover_isCover⟩, hub⟩

/-- Boundary witness showing totality is required: on a partial relation with don't-care inputs
`(false, false)` and `(true, true)`, a valid `false`-cover `C₀` and a valid `true`-cover `C₁`
can share both a row and a column (overlapping at `(false, false)`). -/
example :
    let C₀ : Fin 1 → Set Bool × Set Bool := fun _ => ({false}, Set.univ)
    let C₁ : Fin 1 → Set Bool × Set Bool := fun _ => (Set.univ, {false})
    IsCover false partialRel Set.univ Set.univ C₀ ∧
    IsCover true partialRel Set.univ Set.univ C₁ ∧
    ((C₀ 0).1 ∩ (C₁ 0).1).Nonempty ∧
    ((C₀ 0).2 ∩ (C₁ 0).2).Nonempty ∧
    (false ∈ (C₀ 0).1 ∧ false ∈ (C₀ 0).2 ∧ false ∈ (C₁ 0).1 ∧ false ∈ (C₁ 0).2) := by
  let C₀ : Fin 1 → Set Bool × Set Bool := fun _ => ({false}, Set.univ)
  let C₁ : Fin 1 → Set Bool × Set Bool := fun _ => (Set.univ, {false})
  have hC₀ : IsCover false partialRel Set.univ Set.univ C₀ := by
    refine ⟨fun _ x _ hx y _ _ => ?_, fun x _ y _ hnot => ?_⟩
    · simp only [C₀, Set.mem_singleton_iff] at hx
      simp [partialRel, hx]
    · cases x <;> cases y <;> simp [partialRel, C₀] at hnot ⊢
  have hC₁ : IsCover true partialRel Set.univ Set.univ C₁ := by
    refine ⟨fun _ x _ _ y _ hy => ?_, fun x _ y _ hnot => ?_⟩
    · simp only [C₁, Set.mem_singleton_iff] at hy
      simp [partialRel, hy]
    · cases x <;> cases y <;> simp [partialRel, C₁] at hnot ⊢
  exact ⟨hC₀, hC₁, ⟨false, rfl, trivial⟩, ⟨false, trivial, rfl⟩, rfl, trivial, trivial, rfl⟩

end CslibFrontierTests.NondeterministicCommunication.TwoCoverProtocol
