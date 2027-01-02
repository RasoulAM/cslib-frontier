/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.KOSAndExtraction
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Component Soundness Bounds and Weak-vs-Strong SE Separation for VOLE-in-the-Head

This module proves modular component soundness bounds and the weak-vs-strong simulation
extractability (SE) definition separation for VOLE-in-the-Head (VitH) proofs; full random-oracle /
ideal-cipher weak and strong simulation extractability for FAEST v3 VitH remain open under
https://github.com/cslib-community/cslib-frontier/issues/24661.

Attribution: formalizes component bounds and SE predicate separation motivated by Jonathan Katz's
December 2026 MOLE security definitions and proofs draft (IETF MOLE work with comments from Chris
Patton) and Flamini et al. (`eprint.iacr.org/2026/870`), building on [BaumEtAl2026FAEST].
Preliminary UOV linear-combination batching is already covered by
`Cslib.Probability.toOuterMeasure_uniform_linearComb_eq_zero`, and QuickSilver degree-`D` root
bounding is already covered by `VOLE.toOuterMeasure_qsCheck_le_of_embedding`.

1. **QuickSilver Leading-Coefficient Vanishing Bound**:
   * `toOuterMeasure_vithQsLeadingCoeff_eq_zero_le`: for any nonzero constraint-error vector
     `e : Fin M → F` and arbitrary fixed offset `c : F` (such as `beta * Phi_{k'}(e)`), uniform
     `(alpha, k) ← F × F` yields `alpha * Phi_k(e) + c = 0` with probability at most `M / |F|`.
2. **Ideal-Cipher Two-Block Leaf Completion Bounds**:
   * `toOuterMeasure_twoPerm_collide_pair_le`, `toOuterMeasure_unusedKey_leafDigest_le`: exact
     `(N - 1)⁻¹` collision and `|Key| / (N * (N - 1))` realization bounds for uniform block
     permutations, derived from `Cslib.RandomPermutation.toOuterMeasure_perm_twoPoints_eq`.
3. **Weak vs. Strong Simulation Extractability Predicates and Composition Step**:
   * `WeakSimExtWin` (fresh statement `x ∉ qSim`) vs. `StrongSimExtWin` (fresh statement-proof pair
     `(x, zkp) ∉ qSimPairs`, needed for full presentation binding under #24661), with
     `weakSimExtWin_imp_strongSimExtWin` and a non-degenerate multi-statement separation witness
     `weakSimExt_not_implies_strongSimExt`.
   * `toOuterMeasure_weakSimExtWin_le_of_goodLine`: an abstract bad-event composition helper
     connecting `extract_binary_smallVole_of_bitness` (with `HasBitnessConstraints` load-bearing)
     to `WeakSimExtWin`; it does not formalize the concrete ROM/ICM VitH protocol, simulator, or
     extractor, which remain open under #24661.

## Main definitions

* `WeakSimExtWin`, `StrongSimExtWin`: weak (fresh statement) and strong (fresh statement-proof
  pair) simulation-extractability winning predicates over a witness relation
  `rel : Stmt → Wit → Prop`.

## Main results

* `toOuterMeasure_vithQsLeadingCoeff_eq_zero_le`: QuickSilver leading-coefficient vanishing bound
  `≤ M / |F|` for arbitrary fixed offset `c : F`.
* `toOuterMeasure_twoPerm_collide_pair_le`, `toOuterMeasure_unusedKey_leafDigest_le`: two-block
  random-permutation collision (`≤ (|Block| - 1)⁻¹`) and realization
  (`≤ |Key| / (|Block| * (|Block| - 1))`) bounds.
* `weakSimExtWin_imp_strongSimExtWin`, `weakSimExt_not_implies_strongSimExt`: implication and
  non-degenerate multi-statement separation between weak and strong simulation extractability
  (#24661).
* `toOuterMeasure_weakSimExtWin_le_of_goodLine`: abstract bad-event composition helper reducing
  `WeakSimExtWin` to an abstract bad event `bad` under `HasBitnessConstraints`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Probability Cslib.RandomPermutation
open scoped BigOperators ENNReal

/-! ### 1. QuickSilver Leading-Coefficient Vanishing Bound -/

section QuickSilverBatching

/-- **QuickSilver leading-coefficient vanishing bound**: for any nonzero constraint-error vector
`e : Fin M → F` (`e ≠ 0`) and any fixed offset `c : F` (for instance `c = beta * Phi_{k'}(e)`),
uniform `(alpha, k) ← F × F` satisfies `alpha * Phi_k(e) + c = 0` with probability at most
`M / |F|`. -/
theorem toOuterMeasure_vithQsLeadingCoeff_eq_zero_le {F : Type} [Field F] [Fintype F] {M : ℕ}
    {e : Fin M → F} (he : e ≠ 0) (c : F) :
    ((PMF.uniformOfFintype (F × F)).toOuterMeasure
        {p | p.1 * coeffPolyHash p.2 e + c = 0}).toReal ≤
      (M : ℝ) / (Fintype.card F : ℝ) := by
  classical
  cases M with
  | zero => exact absurd (funext fun i => i.elim0) he
  | succ M' =>
    set N := Fintype.card F
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    let A := Finset.univ.filter fun p : F × F =>
      p.1 * coeffPolyHash p.2 e + c = 0 ∧ coeffPolyHash p.2 e = 0
    let B := Finset.univ.filter fun p : F × F =>
      p.1 * coeffPolyHash p.2 e + c = 0 ∧ coeffPolyHash p.2 e ≠ 0
    have hsplit : (Finset.univ.filter fun p : F × F =>
        p.1 * coeffPolyHash p.2 e + c = 0).card ≤ A.card + B.card := by
      refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le A B)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hp ⊢
      tauto
    have hroot : (Finset.univ.filter fun k : F => coeffPolyHash k e = 0).card ≤ M' := by
      have hU := isUniversalHash_coeffPolyHash (F := F) (M' + 1) e 0 he
      rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv, Nat.add_sub_cancel,
        ENNReal.div_le_iff hN0 hNt, ENNReal.div_mul_cancel hN0 hNt] at hU
      have hfilt : (Finset.univ.filter fun k : F => coeffPolyHash k e = 0) =
          Finset.univ.filter fun k : F =>
            coeffPolyHash k e = coeffPolyHash k (0 : Fin (M' + 1) → F) := by
        ext k
        simp
      rw [hfilt]
      exact_mod_cast hU
    have hA : A.card ≤ N * M' := by
      let S := (Finset.univ : Finset F) ×ˢ
        (Finset.univ.filter fun k : F => coeffPolyHash k e = 0)
      calc A.card ≤ S.card := Finset.card_le_card fun p hp => by
            simp [S, (Finset.mem_filter.mp hp).2.2]
        _ = N * (Finset.univ.filter fun k : F => coeffPolyHash k e = 0).card := by
            simp [S, Finset.card_product, N]
        _ ≤ N * M' := by gcongr
    have hB : B.card ≤ N := by
      have hinj : Set.InjOn (Prod.snd : F × F → F) B := by
        rintro ⟨a₁, k₁⟩ h₁ ⟨a₂, k₂⟩ h₂ (rfl : k₁ = k₂)
        have ⟨he1, hne⟩ := (Finset.mem_filter.mp h₁).2
        have he2 := (Finset.mem_filter.mp h₂).2.1
        have ha : a₁ = a₂ := mul_right_cancel₀ hne (add_right_cancel (he1.trans he2.symm))
        rw [ha]
      exact (Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj).trans_eq
        (Finset.card_univ)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod, Nat.cast_mul,
      div_le_iff₀ (by positivity)]
    have hnum : ((Finset.univ.filter fun p : F × F =>
        p.1 * coeffPolyHash p.2 e + c = 0).card : ℝ) ≤ (((M' + 1) * N : ℕ) : ℝ) := by
      exact_mod_cast hsplit.trans ((Nat.add_le_add hA hB).trans_eq (by ring))
    refine hnum.trans_eq ?_
    rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hNpos.ne']

end QuickSilverBatching

/-! ### 2. Ideal-Cipher Two-Block Leaf Completion Bounds -/

section IdealCipherLeaf

/-- **Two-key leaf-digest collision bound `≤ 1 / (N - 1)`**: for any fixed-point-free increment
`inc : Block → Block` (`∀ P, inc P ≠ P`), two independent uniform permutations `E₁, E₂` collide on
`(E P, E (inc P))` at some `P : Block` with probability at most `(N - 1)⁻¹`. -/
theorem toOuterMeasure_twoPerm_collide_pair_le {Block : Type} [Fintype Block] [DecidableEq Block]
    [Nonempty Block] (inc : Block → Block) (hinc : ∀ P, inc P ≠ P) :
    ((PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).toOuterMeasure
        {p | ∃ P : Block, p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)}).toReal ≤
      ((Fintype.card Block - 1 : ℕ) : ℝ)⁻¹ := by
  classical
  set N := Fintype.card Block
  have hunion :
      {p : Equiv.Perm Block × Equiv.Perm Block |
        ∃ P : Block, p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} =
      ⋃ P : Block, {p | p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} := by
    ext p
    simp
  rw [hunion]
  have hbi := MeasureTheory.measure_iUnion_fintype_le
    (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).toOuterMeasure
    (fun P : Block => {p : Equiv.Perm Block × Equiv.Perm Block |
      p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)})
  ennreal_to_real at hbi
  refine hbi.trans ?_
  let shear : Equiv.Perm Block × Equiv.Perm Block ≃ Equiv.Perm Block × Equiv.Perm Block :=
    { toFun := fun p => (p.1.trans p.2.symm, p.2)
      invFun := fun p => (p.1.trans p.2, p.2)
      left_inv := fun ⟨E₁, E₂⟩ => by
        refine Prod.ext (Equiv.ext fun b => ?_) rfl
        simp
      right_inv := fun ⟨π, E₂⟩ => by
        refine Prod.ext (Equiv.ext fun b => ?_) rfl
        simp }
  have hmap' :
      (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).map
        (fun p => p.1.trans p.2.symm) = PMF.uniformOfFintype (Equiv.Perm Block) := by
    calc (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).map (Prod.fst ∘ shear)
        = ((PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).map shear).map Prod.fst :=
            (PMF.map_comp _ _ _).symm
      _ = (PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).map Prod.fst := by
            rw [PMF.uniformOfFintype_map_equiv shear]
      _ = PMF.uniformOfFintype (Equiv.Perm Block) := PMF.uniformOfFintype_prod_map_fst
  have hP (P : Block) :
      ((PMF.uniformOfFintype (Equiv.Perm Block × Equiv.Perm Block)).toOuterMeasure
        {p | p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)}).toReal =
      ((N * (N - 1) : ℕ) : ℝ)⁻¹ := by
    have hpre' :
        {p : Equiv.Perm Block × Equiv.Perm Block | p.1 P = p.2 P ∧ p.1 (inc P) = p.2 (inc P)} =
        (fun p : Equiv.Perm Block × Equiv.Perm Block => p.1.trans p.2.symm) ⁻¹'
          {π | π P = P ∧ π (inc P) = inc P} := by
      ext ⟨E₁, E₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Equiv.trans_apply, Equiv.symm_apply_eq]
    rw [hpre', ← PMF.toOuterMeasure_map_apply, hmap',
      toOuterMeasure_perm_twoPoints_eq (hinc P).symm (hinc P).symm,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ⟨P₀⟩ : Nonempty Block := inferInstance
  have hN2 : 2 ≤ N := by
    have : ({P₀, inc P₀} : Finset Block).card ≤ N := by
      simpa [N] using Finset.card_le_univ ({P₀, inc P₀} : Finset Block)
    rwa [Finset.card_pair (hinc P₀).symm] at this
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

/-- **Unused-key leaf-digest realization bound `≤ |Key| / (N * (N - 1))`**: for fixed distinct
`(P, P')` and fixed target digest `(c₀, c₁)`, across `|Key|` independent uniform permutations
`(E_K)_K` on `Block` (`|Block| = N`), the probability that some key satisfies
`E_K P = c₀ ∧ E_K P' = c₁` is at most `|Key| / (N * (N - 1))`. -/
theorem toOuterMeasure_unusedKey_leafDigest_le {Key Block : Type} [Fintype Key] [DecidableEq Key]
    [Fintype Block] [DecidableEq Block]
    {P P' : Block} (hPP' : P ≠ P') (c₀ c₁ : Block) :
    ((PMF.uniformOfFintype (Key → Equiv.Perm Block)).toOuterMeasure
        {E | ∃ K : Key, E K P = c₀ ∧ E K P' = c₁}).toReal ≤
      (Fintype.card Key : ℝ) / ((Fintype.card Block : ℝ) * (Fintype.card Block - 1 : ℝ)) := by
  classical
  have : Nonempty Block := ⟨P⟩
  set N := Fintype.card Block
  have hN2 : 2 ≤ N := by
    have : ({P, P'} : Finset Block).card ≤ N := by
      simpa [N] using Finset.card_le_univ ({P, P'} : Finset Block)
    rwa [Finset.card_pair hPP'] at this
  by_cases hc : c₀ = c₁
  · have hemp : {E : Key → Equiv.Perm Block | ∃ K : Key, E K P = c₀ ∧ E K P' = c₁} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro K h0 h1
      exact hPP' ((E K).injective (h0.trans (hc.trans h1.symm)))
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  · have hunion :
        {E : Key → Equiv.Perm Block | ∃ K : Key, E K P = c₀ ∧ E K P' = c₁} =
        ⋃ K : Key, {E | E K P = c₀ ∧ E K P' = c₁} := by
      ext E
      simp
    rw [hunion]
    have hbi := MeasureTheory.measure_iUnion_fintype_le
      (PMF.uniformOfFintype (Key → Equiv.Perm Block)).toOuterMeasure
      (fun K : Key => {E : Key → Equiv.Perm Block | E K P = c₀ ∧ E K P' = c₁})
    ennreal_to_real at hbi
    refine hbi.trans ?_
    have hK (K : Key) :
        ((PMF.uniformOfFintype (Key → Equiv.Perm Block)).toOuterMeasure
          {E | E K P = c₀ ∧ E K P' = c₁}).toReal = ((N * (N - 1) : ℕ) : ℝ)⁻¹ := by
      have hproj := PMF.uniformOfFintype_pi_map_eval (π := fun _ : Key => Equiv.Perm Block) K
      have hpre : {E : Key → Equiv.Perm Block | E K P = c₀ ∧ E K P' = c₁} =
          (fun E : Key → Equiv.Perm Block => E K) ⁻¹' {π | π P = c₀ ∧ π P' = c₁} := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hproj,
        toOuterMeasure_perm_twoPoints_eq hPP' hc, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, div_eq_mul_inv]

end IdealCipherLeaf

/-! ### 3. Weak vs. Strong Simulation Extractability Predicates and Composition Helper -/

section WeakVsStrongSimExt

/-- **Weak simulation-extractability winning predicate**: given witness relation
`rel : Stmt → Wit → Prop`, verifier `verify`, extractor `ext`, simulated statement list `qSim`,
and adversary output list `outputs`, the adversary wins weak SE iff some pair `(x, zkp)` verifies,
has a **fresh statement** (`x ∉ qSim`), and fails witness extraction (either `ext x zkp = none` or
`ext x zkp = some w` with `¬ rel x w`). -/
@[expose] def WeakSimExtWin {Stmt Wit Proof : Type}
    (rel : Stmt → Wit → Prop) (verify : Stmt → Proof → Bool)
    (ext : Stmt → Proof → Option Wit) (qSim : List Stmt)
    (outputs : List (Stmt × Proof)) : Prop :=
  ∃ p ∈ outputs, verify p.1 p.2 = true ∧ p.1 ∉ qSim ∧
    ¬ ∃ w, ext p.1 p.2 = some w ∧ rel p.1 w

/-- **Strong simulation-extractability winning predicate** (needed for full presentation binding,
tracked in https://github.com/cslib-community/cslib-frontier/issues/24661): same winning predicate
except freshness is checked on the **statement-proof pair** `(x, zkp) ∉ qSimPairs`, ruling out
proof malleability on previously simulated statements. -/
@[expose] def StrongSimExtWin {Stmt Wit Proof : Type}
    (rel : Stmt → Wit → Prop) (verify : Stmt → Proof → Bool)
    (ext : Stmt → Proof → Option Wit) (qSimPairs : List (Stmt × Proof))
    (outputs : List (Stmt × Proof)) : Prop :=
  ∃ p ∈ outputs, verify p.1 p.2 = true ∧ p ∉ qSimPairs ∧
    ¬ ∃ w, ext p.1 p.2 = some w ∧ rel p.1 w

/-- Every weak-SE win is a strong-SE win (when `qSim = qSimPairs.map Prod.fst`), so strong SE
implies weak SE. -/
theorem weakSimExtWin_imp_strongSimExtWin {Stmt Wit Proof : Type}
    {rel : Stmt → Wit → Prop} {verify : Stmt → Proof → Bool}
    {ext : Stmt → Proof → Option Wit} {qSimPairs outputs : List (Stmt × Proof)}
    (h : WeakSimExtWin rel verify ext (qSimPairs.map Prod.fst) outputs) :
    StrongSimExtWin rel verify ext qSimPairs outputs := by
  obtain ⟨p, hp, hv, hfresh, hfail⟩ := h
  exact ⟨p, hp, hv, fun hmem => hfresh (List.mem_map_of_mem hmem), hfail⟩

/-- **Non-degenerate multi-statement separation (`Weak SE ⇏ Strong SE`, #24661)**:
over `Stmt = Bool`, `Wit = Bool`, `Proof = Option Bool × Bool`, with non-empty witness relation
`rel x w := (x = w)`, real proofs `(some w, dummy)` verified by `w = x` and extracted directly,
and trapdoor-simulated proofs `(none, dummy)` accepted on `x = false`:
1. `rel` is non-empty and non-trivial (`rel false false ∧ rel true true ∧ ¬ rel false true`),
2. both a valid fresh statement (`true`) and a valid simulated statement (`false`) exist,
3. **no** adversary output list `outputs` can win `WeakSimExtWin`,
4. yet flipping the unchecked dummy bit on the simulated proof `(false, (none, false))` to
   `(false, (none, true))` wins `StrongSimExtWin`. -/
theorem weakSimExt_not_implies_strongSimExt :
    let rel : Bool → Bool → Prop := fun x w => x = w
    let verify : Bool → Option Bool × Bool → Bool := fun x pi =>
      match pi with
      | (some w, _) => w == x
      | (none, _) => !x
    let ext : Bool → Option Bool × Bool → Option Bool := fun _ pi =>
      match pi with
      | (some w, _) => some w
      | (none, _) => none
    let qSimPairs : List (Bool × (Option Bool × Bool)) := [(false, (none, false))]
    (rel false false ∧ rel true true ∧ ¬ rel false true) ∧
    (∃ pi, verify true pi = true ∧ true ∉ qSimPairs.map Prod.fst) ∧
    (∃ pi, verify false pi = true ∧ false ∈ qSimPairs.map Prod.fst) ∧
    (∀ outputs, ¬ WeakSimExtWin rel verify ext (qSimPairs.map Prod.fst) outputs) ∧
    (∃ outputs, StrongSimExtWin rel verify ext qSimPairs outputs) := by
  intro rel verify ext qSimPairs
  refine ⟨⟨rfl, rfl, Bool.false_ne_true⟩, ⟨(some true, false), rfl, by decide⟩,
    ⟨(none, false), rfl, by decide⟩, ?_, ?_⟩
  · rintro outputs ⟨⟨x, core, b⟩, _, hv, hfresh, hfail⟩
    cases x with
    | false => exact hfresh (by simp [qSimPairs])
    | true =>
      cases core with
      | none => simp [verify] at hv
      | some w =>
        have hw : w = true := by simpa [verify] using hv
        exact hfail ⟨w, rfl, hw.symm⟩
  · refine ⟨[(false, (none, true))], (false, (none, true)), by simp, rfl, by decide, ?_⟩
    rintro ⟨w, hsome, _⟩
    simp [ext] at hsome

/-- **Abstract bad-event composition helper for `WeakSimExtWin`**: a modular step connecting
`extract_binary_smallVole_of_bitness` to `WeakSimExtWin`, **not** a full ROM/ICM weak or strong
simulation-extractability theorem (both remain open under
https://github.com/cslib-community/cslib-frontier/issues/24661).

Given any experiment distribution `μ : PMF Ω` and abstract bad event `bad : Set Ω`, if every
outcome outside `bad` yields an affine small-VOLE reconstruction on two distinct challenges
(`δ ≠ δ'`) and a candidate-scanning extractor, then `HasBitnessConstraints` forces the extracted
slope into `{0, 1}^n` via `extract_binary_smallVole_of_bitness`, giving
`Pr[WeakSimExtWin] ≤ Pr[bad]`. -/
theorem toOuterMeasure_weakSimExtWin_le_of_goodLine
    {Ω F Stmt Proof : Type} [Field F] [CharP F 2] [Module (ZMod 2) F]
    {τ n M : ℕ} {BlockChal : Fin τ → Type}
    [∀ i, AddCommGroup (BlockChal i)] [∀ i, Module (ZMod 2) (BlockChal i)]
    (W : (∀ i : Fin τ, BlockChal i) →ₗ[ZMod 2] F) (hWinj : Function.Injective W)
    (C : Stmt → Fin M → MvPolynomial (Fin n) F)
    (hbit : ∀ x, HasBitnessConstraints (C x))
    (rel : Stmt → (Fin n → ZMod 2) → Prop) (verify : Stmt → Proof → Bool)
    (ext : Ω → Stmt → Proof → Option (Fin n → ZMod 2))
    (qSim : Ω → List Stmt) (outputs : Ω → List (Stmt × Proof))
    (μ : PMF Ω) (bad : Set Ω)
    (hrel_of_sat : ∀ x (w : Fin n → ZMod 2),
      (∀ r : Fin M, MvPolynomial.eval (fun j => zmod2ToField (w j)) (C x r) = 0) →
      rel x w)
    (hgood_line : ∀ ω ∈ μ.support, ω ∉ bad →
      ∀ p ∈ outputs ω, verify p.1 p.2 = true → p.1 ∉ qSim ω →
        ∃ (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2) (s : Fin n → F)
          (δ δ' : ∀ i : Fin τ, BlockChal i),
          δ ≠ δ' ∧
          (∀ r : Fin M, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C p.1 r) = 0) ∧
          (∀ j : Fin n, s j * W (δ + δ') = W (fun i => (u i j + corr i j) • (δ i + δ' i))) ∧
          ((∃ i : Fin τ, rel p.1 (vithCandidateWitness d u corr i)) →
            ∃ w, ext ω p.1 p.2 = some w ∧ rel p.1 w)) :
    (μ.toOuterMeasure {ω | WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω)}).toReal ≤
      (μ.toOuterMeasure bad).toReal := by
  have hsub :
      μ.toOuterMeasure {ω | WeakSimExtWin rel verify (ext ω) (qSim ω) (outputs ω)} ≤
      μ.toOuterMeasure bad := by
    refine μ.toOuterMeasure_mono fun ω ⟨hwin, hω⟩ => ?_
    by_contra hgood
    obtain ⟨p, hp, hv, hfresh, hfail⟩ := hwin
    obtain ⟨d, u, corr, s, δ, δ', hne, hsat, hsmall, hext⟩ := hgood_line ω hω hgood p hp hv hfresh
    obtain ⟨i₀, hi₀⟩ := extract_binary_smallVole_of_bitness W hWinj (C p.1) (hbit p.1)
      d u corr s hsat δ δ' hne hsmall
    have hsat_cand : ∀ r : Fin M,
        MvPolynomial.eval (fun j => zmod2ToField (vithCandidateWitness d u corr i₀ j))
          (C p.1 r) = 0 := fun r => by
      have heq : (fun j => zmod2ToField (vithCandidateWitness d u corr i₀ j)) =
          (fun j => s j + zmod2ToField (d j)) := funext fun j => (hi₀ j).symm
      rw [heq]
      exact hsat r
    exact hfail (hext ⟨i₀, hrel_of_sat p.1 _ hsat_cand⟩)
  ennreal_to_real at hsub
  exact hsub

end WeakVsStrongSimExt

end Cslib.Crypto.AnonymousToken.VoleVitH
