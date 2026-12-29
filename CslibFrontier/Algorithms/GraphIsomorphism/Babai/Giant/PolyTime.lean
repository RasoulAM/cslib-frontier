/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Construct
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Affected
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Basic
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Giant Recognition, Affected Points, and Multiple Transitivity

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). Building natively on `Turing.MultiTapeTM.ComputableInPolyTime`,
`Sims.Ops`, `Sims.PolyTime`, `Contracts`, and `Cslib.GroupTheory.Perm.AltQuotient`, it provides
exact deterministic polynomial-time permutation-group recognition and witness routines. Because `ℕ`
arguments use `encUnary` (matching `PermRep`), polynomial-time bounds here are polynomial in the
permutation degree `n` (the natural input size for graph isomorphism on an `n`-vertex graph, rather
than binary `log n`):

* **Concrete transpositions and 3-cycles (`swapPerm`, `threeCyclePerm`):** total `FinPerm`
  constructors with `ComputableInPolyTime` certificates and the exact generating criterion
  `alternatingGroup_le_iff_threeCycles` (`Alt(n) ≤ H` iff `(0 1)(0 j) ∈ H` for all `2 ≤ j < n`,
  requiring `n - 2` Schreier-Sims membership queries with zero CFSG).
* **Exact giant and symmetric recognition (`isGiantTable`, `isGiant`, `isSymmetric`):** decides
  `alternatingGroup (Fin n) ≤ G` (`isGiant_eq_true_iff`) and `G = ⊤` (`isSymmetric_eq_true_iff`)
  in `ComputableInPolyTime`.
* **Invariant base actions (`BaseAction`, `encBaseAction`, `BaseAction.ofHint`):** packages a
  concrete group acting on an invariant duplicate-free base list, reusing `Sims.windowReindex`,
  `Sims.restrictPerm`, `Sims.restrictGroupRaw`, and `Sims.restrictGroup` to bridge to
  `StringIso.restrictHom`, `BabaiHint.baseHom`, and `AltQuotient.IsGiant`.
* **Constructive alternating-representation witnesses (`GiantWitness`, `encGiantWitness`,
  `buildGiantWitness`, `verifyGiantWitness`):** lifts the `|base| - 2` generating 3-cycles back
  into `G` via `Sims.lift` and verifies giant witnesses in `ComputableInPolyTime`.
* **Affected-point identification (`isAffectedPoint`, `affectedPoints`, `unaffectedPoints`,
  `unaffectedStabilizer`):** exact polynomial-time decision for `AltQuotient.IsAffected`,
  `affectedSet`, `unaffectedSet`, and the unaffected pointwise stabilizer (preserving
  `gens.length ≤ deg ^ 2` and bridging to `AltQuotient.unaffected_stabilizer`).
* **Exact `k`-transitivity testing (`rowSize`, `isKTransitiveTable`, `isKTransitive`,
  `transitivityDegreeTable`, `transitivityDegree`):** reads stabilizer-chain orbit lengths from a
  single Schreier-Sims table to decide `MulAction.IsMultiplyPretransitive` in `ComputableInPolyTime`
  and compute the exact transitivity degree bounded by `AltQuotient.TransitivityBound`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.swapPerm`, `threeCyclePerm`: concrete
  transpositions and 3-cycles on `Fin n`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.isGiantTable`, `isGiant`, `isSymmetric`: exact
  polynomial-time giant and full-symmetric-group detectors.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.BaseAction`, `encBaseAction`, `BaseAction.Valid`,
  `BaseAction.isValid`, `BaseAction.hom`, `BaseAction.ofHint`, `BaseAction.isGiant`: concrete
  invariant-base actions and their `StringIso.restrictHom` / `AltQuotient.IsGiant` bridge.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.GiantWitness`, `encGiantWitness`,
  `buildGiantWitness`, `verifyGiantWitness`: explicit 3-cycle lift witnesses for giant actions.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.isAffectedPoint`, `affectedPoints`,
  `unaffectedPoints`, `unaffectedStabilizer`: exact polynomial-time affected-point computation.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.rowSize`, `isKTransitiveTable`, `isKTransitive`,
  `transitivityDegreeTable`, `transitivityDegree`: exact polynomial-time multiple-transitivity
  testing and degree computation.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.alternatingGroup_le_iff_threeCycles`,
  `perm_eq_top_iff_alternating_and_swap`: elementary CFSG-free 3-cycle characterization of
  `alternatingGroup (Fin n) ≤ H` and `H = ⊤`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.isGiant_eq_true_iff`,
  `isSymmetric_eq_true_iff`, `computableInPolyTime_isGiant`, `computableInPolyTime_isSymmetric`:
  exactness and polynomial-time computability of giant and symmetric-group recognition.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.BaseAction.isGiant_eq_true_iff`,
  `BaseAction.computableInPolyTime_isGiant`, `BaseAction.ofHint_valid`,
  `BaseAction.ofHint_isGiant_iff`: giant-representation bridge to `AltQuotient.IsGiant` and
  `BabaiHint.baseHom`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.verifyGiantWitness_sound`,
  `verifyGiantWitness_buildGiantWitness`, `computableInPolyTime_buildGiantWitness`,
  `computableInPolyTime_verifyGiantWitness`: soundness, completeness, and polytime certification
  of giant witnesses.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.isAffectedPoint_eq_true_iff`,
  `mem_affectedPoints_iff`, `mem_unaffectedPoints_iff`, `unaffectedStabilizer_gens_length_le`,
  `unaffectedStabilizer_isGiant`, `computableInPolyTime_affectedPoints`: exact affected-point
  and unaffected-stabilizer bridge to `AltQuotient.Affected`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Giant.isKTransitive_eq_true_iff`,
  `transitivityDegree_spec`, `transitivityDegree_add_two_le_of_not_giant`,
  `transitivityDegree_le_of_not_giant`, `computableInPolyTime_isKTransitive`,
  `computableInPolyTime_transitivityDegree`: exact polynomial-time `k`-transitivity and degree
  certificates.

## References

* Native `Turing.MultiTapeTM` polynomial-time recognition, witness, and affected-point layer
  bridging `Sims.Ops` and `Sims.PolyTime` to `Cslib.GroupTheory.Perm.AltQuotient.{Basic,Affected}`
  (which adapt Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso],
  `https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`, specifically lean/GraphIso/AltQuot/Alternating.lean,
  lean/GraphIso/AltQuot/Affected.lean, lean/GraphIso/AltQuot/Unaffected.lean, and
  lean/GraphIso/Giant/; no external code is copied in this module).
* [Babai2017GraphIsomorphism]: Sections 8.3 and 13.1 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: alternating groups, Schreier-Sims tables, and multiple transitivity.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Giant

open Equiv Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.GroupTheory.Perm Cslib.GroupTheory.Perm.AltQuotient

/-! ### 1. Concrete transpositions, 3-cycles, and alternating-group generation -/

/-- Concrete transposition swapping `a` and `b` on `Fin n` (identity if `n ≤ a` or `n ≤ b`). -/
@[expose] def swapPerm (n a b : ℕ) : FinPerm :=
  if decide (a < n) && decide (b < n) then
    ⟨n, (List.range n).map fun i => if i = a then b else if i = b then a else i⟩
  else FinPerm.id n

/-- Concrete 3-cycle `(a b) ∘ (a c)` on `Fin n`, sending `a ↦ c ↦ b ↦ a` when distinct `< n`. -/
@[expose] def threeCyclePerm (n a b c : ℕ) : FinPerm :=
  (swapPerm n a b).comp (swapPerm n a c)

/-- The degree of `swapPerm n a b` is `n`. -/
@[simp, scoped grind =] theorem swapPerm_deg (n a b : ℕ) : (swapPerm n a b).deg = n := by
  unfold swapPerm
  split_ifs <;> rfl

/-- The degree of `threeCyclePerm n a b c` is `n`. -/
@[simp, scoped grind =] theorem threeCyclePerm_deg (n a b c : ℕ) :
    (threeCyclePerm n a b c).deg = n := by
  simp only [threeCyclePerm, FinPerm.comp_deg, swapPerm_deg]

/-- Evaluation of `swapPerm n a b` on in-range indices. -/
theorem swapPerm_applyNat {n a b i : ℕ} (ha : a < n) (hb : b < n) (hi : i < n) :
    (swapPerm n a b).applyNat i = if i = a then b else if i = b then a else i := by
  simp only [swapPerm, ha, hb, decide_true, Bool.and_self, ↓reduceIte, FinPerm.applyNat,
    List.getD_map_range _ _ hi]

private theorem swap_fin_val {n a b : ℕ} (ha : a < n) (hb : b < n) (i : Fin n) :
    (if i.val = a then b else if i.val = b then a else i.val) =
      (Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ i).val := by
  by_cases hia : i.val = a
  · simp only [show i = ⟨a, ha⟩ from Fin.ext hia, ↓reduceIte, Equiv.swap_apply_left]
  · by_cases hib : i.val = b
    · have hba : b ≠ a := fun he => hia (hib.trans he)
      simp only [show i = ⟨b, hb⟩ from Fin.ext hib, hba, ↓reduceIte, Equiv.swap_apply_right]
    · have hne1 : i ≠ ⟨a, ha⟩ := fun he => hia (congrArg Fin.val he)
      have hne2 : i ≠ ⟨b, hb⟩ := fun he => hib (congrArg Fin.val he)
      simp only [hia, hib, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- `swapPerm n a b` is always a valid `FinPerm` of degree `n`. -/
theorem swapPerm_valid (n a b : ℕ) : (swapPerm n a b).Valid := by
  by_cases h : a < n ∧ b < n
  · have heq : swapPerm n a b = FinPerm.ofEquivPerm (Equiv.swap (⟨a, h.1⟩ : Fin n) ⟨b, h.2⟩) := by
      refine FinPerm.ext (swapPerm_deg n a b) ?_
      simp only [swapPerm, h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, FinPerm.ofEquivPerm,
        List.map_range_eq_ofFn]
      exact congrArg List.ofFn (funext (swap_fin_val h.1 h.2))
    exact heq ▸ FinPerm.ofEquivPerm_valid _
  · have hcond : (decide (a < n) && decide (b < n)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      tauto
    simpa only [swapPerm, hcond, Bool.false_eq_true, ↓reduceIte] using FinPerm.id_valid n

/-- `swapPerm n a b` denotes `Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩` for `a, b < n`. -/
theorem toPermAt_swapPerm {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (swapPerm n a b).toPermAt (swapPerm_deg n a b) (swapPerm_valid n a b) =
      Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ := by
  ext i
  rw [FinPerm.toPermAt_apply, swapPerm_applyNat ha hb i.isLt]
  exact swap_fin_val ha hb i

/-- `threeCyclePerm n a b c` is always a valid `FinPerm` of degree `n`. -/
theorem threeCyclePerm_valid (n a b c : ℕ) : (threeCyclePerm n a b c).Valid :=
  FinPerm.comp_valid ((swapPerm_deg n a b).trans (swapPerm_deg n a c).symm)
    (swapPerm_valid n a b) (swapPerm_valid n a c)

/-- `threeCyclePerm n a b c` denotes `Equiv.swap a b * Equiv.swap a c` for `a, b, c < n`. -/
theorem toPermAt_threeCyclePerm {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (threeCyclePerm n a b c).toPermAt (threeCyclePerm_deg n a b c)
        (threeCyclePerm_valid n a b c) =
      Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ * Equiv.swap ⟨a, ha⟩ ⟨c, hc⟩ := by
  dsimp only [threeCyclePerm]
  rw [FinPerm.toPermAt_comp (swapPerm_deg n a b) (swapPerm_deg n a c)
    (swapPerm_valid n a b) (swapPerm_valid n a c), toPermAt_swapPerm ha hb, toPermAt_swapPerm ha hc]

/-- `swapPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_swapPerm {γ : Type} {encIn : γ ↪ List Bool}
    {n a b : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => swapPerm (n x) (a x) (b x)) encIn encFinPerm := by
  have hcond : ComputableInPolyTime (fun x => decide (a x < n x) && decide (b x < n x))
      encIn encBool :=
    bool_and' (unary_lt' ha hn) (unary_lt' hb hn)
  have hbody : ComputableInPolyTime
      (fun x => FinPerm.mk (n x) ((List.range (n x)).map fun i =>
        if i = a x then b x else if i = b x then a x else i))
      encIn encFinPerm := by
    refine encFinPerm_mk_polyTime hn (mapWithInput (range.comp hn) ?_)
    have ha' : ComputableInPolyTime (fun p : γ × ℕ => a p.1) (encProd encIn encUnary) encUnary :=
      ha.comp (fst encIn encUnary)
    have hb' : ComputableInPolyTime (fun p : γ × ℕ => b p.1) (encProd encIn encUnary) encUnary :=
      hb.comp (fst encIn encUnary)
    have hinner : ComputableInPolyTime
        (fun p : γ × ℕ => if p.2 = b p.1 then a p.1 else p.2) (encProd encIn encUnary) encUnary :=
      ((by polytime : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 = b p.1))
        (encProd encIn encUnary) encBool).ite' ha' (snd encIn encUnary)).of_enc_eq
        fun p => by by_cases h : p.2 = b p.1 <;> simp only [h, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte]
    exact ((by polytime : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 = a p.1))
      (encProd encIn encUnary) encBool).ite' hb' hinner).of_enc_eq
      fun p => by by_cases h : p.2 = a p.1 <;> simp only [h, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte]
  exact (hcond.ite' hbody (FinPerm.computableInPolyTime_id hn)).of_enc_eq fun x => by
    unfold swapPerm; rfl

/-- `threeCyclePerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_threeCyclePerm {γ : Type} {encIn : γ ↪ List Bool}
    {n a b c : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => threeCyclePerm (n x) (a x) (b x) (c x)) encIn encFinPerm := by
  polytime [threeCyclePerm]

private theorem swap_eq_conj_zero {n : ℕ} (h0 : 0 < n) {x y : Fin n} (hx : x ≠ ⟨0, h0⟩)
    (hy : y ≠ ⟨0, h0⟩) (hxy : x ≠ y) :
    Equiv.swap x y =
      Equiv.swap ⟨0, h0⟩ x * Equiv.swap ⟨0, h0⟩ y * Equiv.swap ⟨0, h0⟩ x := by
  ext z
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- **Elementary 3-cycle criterion for `Alt(n) ≤ H`:** a subgroup `H ≤ Equiv.Perm (Fin n)` contains
`alternatingGroup (Fin n)` if and only if it contains the `n - 2` three-cycles
`Equiv.swap 0 1 * Equiv.swap 0 (j + 2)` for `j + 2 < n`. -/
theorem alternatingGroup_le_iff_threeCycles {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    alternatingGroup (Fin n) ≤ H ↔
      ∀ (j : ℕ) (hj : j + 2 < n),
        Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨j + 2, hj⟩ ∈ H := by
  constructor
  · intro hle j hj
    refine hle ?_
    rw [Perm.mem_alternatingGroup, Perm.sign_mul,
      Perm.sign_swap (Fin.ne_of_val_ne (Nat.zero_ne_one)),
      Perm.sign_swap (Fin.ne_of_val_ne (Nat.zero_ne_add_one (j + 1)))]
    decide
  · intro hgen
    by_cases hn : n ≤ 2
    · rw [alternatingGroup.eq_bot_of_card_le_two (by rwa [Nat.card_fin])]
      exact bot_le
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    have h10 : (⟨1, h1⟩ : Fin n) ≠ ⟨0, h0⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
    let c (a : Fin n) : Perm (Fin n) := Equiv.swap ⟨0, h0⟩ a
    have hpair : ∀ a b : Fin n, a ≠ ⟨0, h0⟩ → b ≠ ⟨0, h0⟩ → c a * c b ∈ H := by
      have h1a : ∀ a : Fin n, a ≠ ⟨0, h0⟩ → c ⟨1, h1⟩ * c a ∈ H := fun a ha => by
        by_cases ha1 : a = ⟨1, h1⟩
        · subst ha1
          simpa only [c, Equiv.swap_mul_self] using H.one_mem
        · have hge : 2 ≤ a.val := by
            have h0' : a.val ≠ 0 := fun h => ha (Fin.ext h)
            have h1' : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
            omega
          rw [show a = ⟨(a.val - 2) + 2, by omega⟩ from Fin.ext (Nat.sub_add_cancel hge).symm]
          exact hgen (a.val - 2) (by omega)
      intro a b ha hb
      have hmul : c a * c b = (c ⟨1, h1⟩ * c a)⁻¹ * (c ⟨1, h1⟩ * c b) := by
        rw [mul_inv_rev, show (c a)⁻¹ = c a from Equiv.swap_inv _ _,
          show (c ⟨1, h1⟩)⁻¹ = c ⟨1, h1⟩ from Equiv.swap_inv _ _, mul_assoc,
          ← mul_assoc (c ⟨1, h1⟩), Equiv.swap_mul_self, one_mul]
      exact hmul ▸ H.mul_mem (H.inv_mem (h1a a ha)) (h1a b hb)
    have hs_swap : ∀ x y : Fin n, x ≠ y → c ⟨1, h1⟩ * Equiv.swap x y ∈ H := fun x y hxy => by
      by_cases hx : x = ⟨0, h0⟩
      · subst hx
        exact hpair ⟨1, h1⟩ y h10 hxy.symm
      · by_cases hy : y = ⟨0, h0⟩
        · subst hy
          rw [Equiv.swap_comm]
          exact hpair ⟨1, h1⟩ x h10 hx
        · rw [swap_eq_conj_zero h0 hx hy hxy, ← mul_assoc, ← mul_assoc,
            mul_assoc (c ⟨1, h1⟩ * c x)]
          exact H.mul_mem (hpair ⟨1, h1⟩ x h10 hx) (hpair y x hy hx)
    have hind : ∀ σ : Perm (Fin n),
        (Perm.sign σ = 1 → σ ∈ H) ∧ (Perm.sign σ = -1 → c ⟨1, h1⟩ * σ ∈ H) := fun σ => by
      induction σ using Perm.swap_induction_on with
      | one => exact ⟨fun _ => H.one_mem,
          fun h => absurd (by simpa only [map_one] using h) (by decide)⟩
      | swap_mul τ x y hxy ih =>
        have hinv : Equiv.swap x y * c ⟨1, h1⟩ ∈ H := by
          simpa only [mul_inv_rev, Equiv.swap_inv, c] using H.inv_mem (hs_swap x y hxy)
        have hsign (s : ℤˣ) (h : Perm.sign (Equiv.swap x y * τ) = s) : Perm.sign τ = -s :=
          neg_eq_iff_eq_neg.1 (by rwa [Perm.sign_mul, Perm.sign_swap hxy, neg_one_mul] at h)
        refine ⟨fun h => ?_, fun h => mul_assoc (c ⟨1, h1⟩) (Equiv.swap x y) τ ▸
          H.mul_mem (hs_swap x y hxy) (ih.1 (by simpa only [neg_neg] using hsign (-1) h))⟩
        have hmul : Equiv.swap x y * τ = (Equiv.swap x y * c ⟨1, h1⟩) * (c ⟨1, h1⟩ * τ) := by
          rw [mul_assoc, ← mul_assoc (c ⟨1, h1⟩), Equiv.swap_mul_self, one_mul]
        exact hmul ▸ H.mul_mem hinv (ih.2 (hsign 1 h))
    exact fun σ hσ => (hind σ).1 (Perm.mem_alternatingGroup.1 hσ)

/-- A subgroup of `Equiv.Perm (Fin n)` (`2 ≤ n`) equals `⊤` iff it contains `alternatingGroup` and
the single transposition `Equiv.swap 0 1`. -/
theorem perm_eq_top_iff_alternating_and_swap {n : ℕ} (hn : 2 ≤ n) (H : Subgroup (Perm (Fin n))) :
    H = ⊤ ↔ alternatingGroup (Fin n) ≤ H ∧ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ H := by
  refine ⟨fun h => ⟨h.symm ▸ le_top, h.symm ▸ Subgroup.mem_top _⟩, fun ⟨hA, hs⟩ => ?_⟩
  rw [eq_top_iff]
  intro σ _
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | hm1
  · exact hA (Perm.mem_alternatingGroup.2 h1)
  · have hev : Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * σ ∈ alternatingGroup (Fin n) := by
      rw [Perm.mem_alternatingGroup, Perm.sign_mul,
        Perm.sign_swap (by simp only [ne_eq, Fin.mk.injEq]; omega), hm1]
      decide
    have hmul : σ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ *
        (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * σ) := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hmul]
    exact H.mul_mem hs (hA hev)

/-! ### 2. Exact polynomial-time giant and symmetric-group detectors -/

/-- Test whether a complete Schreier-Sims table represents a giant (`Alt(b.deg) ≤ G`) by sifting
the `b.deg - 2` generating 3-cycles `(0 1)(0 (j + 2))`. -/
@[expose] def isGiantTable (b : BaseOrder) (T : SimsTable) : Bool :=
  (List.range (b.deg - 2)).all fun j => memTable b T (threeCyclePerm b.deg 0 1 (j + 2))

/-- Test whether `⟨G⟩ ≤ Equiv.Perm (Fin G.deg)` contains `alternatingGroup (Fin G.deg)`. -/
@[expose] def isGiant (G : PermGroupGen) : Bool :=
  let b := BaseOrder.standard G.deg
  isGiantTable b (buildTable b G)

/-- Test whether `⟨G⟩ = ⊤` (`Sym(G.deg)`). -/
@[expose] def isSymmetric (G : PermGroupGen) : Bool :=
  isGiant G && (decide (G.deg < 2) || mem G (swapPerm G.deg 0 1))

/-- `isGiantTable` decides `alternatingGroup (Fin n) ≤ H` for any complete table `T`. -/
theorem isGiantTable_eq_true_iff {n : ℕ} {b : BaseOrder} {H : Subgroup (Perm (Fin n))}
    {T : SimsTable} (hC : Complete b H T) :
    isGiantTable b T = true ↔ alternatingGroup (Fin n) ≤ H := by
  have hb : b.deg = n := hC.wf.base_deg
  rw [isGiantTable, List.all_eq_true, alternatingGroup_le_iff_threeCycles]
  constructor
  · intro h j hj
    have hmem := h j (List.mem_range.2 (by omega))
    rw [memTable_eq_true_iff hC ((threeCyclePerm_deg b.deg 0 1 (j + 2)).trans hb)
      (threeCyclePerm_valid b.deg 0 1 (j + 2))] at hmem
    subst hb
    rwa [toPermAt_threeCyclePerm (by omega) (by omega) hj] at hmem
  · intro h j hj
    have hlt : j + 2 < n := by
      have := List.mem_range.1 hj; omega
    rw [memTable_eq_true_iff hC ((threeCyclePerm_deg b.deg 0 1 (j + 2)).trans hb)
      (threeCyclePerm_valid b.deg 0 1 (j + 2))]
    subst hb
    rw [toPermAt_threeCyclePerm (by omega) (by omega) hlt]
    exact h j hlt

/-- `isGiant G` decides `alternatingGroup (Fin n) ≤ G.toSubgroupAt hG_deg hG`. -/
theorem isGiant_eq_true_iff {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid) :
    isGiant G = true ↔ alternatingGroup (Fin n) ≤ G.toSubgroupAt hG_deg hG :=
  isGiantTable_eq_true_iff
    (complete_build ((BaseOrder.standard_deg G.deg).trans hG_deg)
      (BaseOrder.standard_valid G.deg) hG_deg hG)

/-- `isSymmetric G` decides `G.toSubgroupAt hG_deg hG = ⊤`. -/
theorem isSymmetric_eq_true_iff {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid) :
    isSymmetric G = true ↔ G.toSubgroupAt hG_deg hG = ⊤ := by
  rw [isSymmetric, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    isGiant_eq_true_iff hG_deg hG]
  by_cases hn : n < 2
  · have hsub : Subsingleton (Perm (Fin n)) := by
      match n with
      | 0 => infer_instance
      | 1 => infer_instance
    have htop : G.toSubgroupAt hG_deg hG = ⊤ := eq_top_iff.2 fun x _ =>
      (Subsingleton.elim x 1).symm ▸ Subgroup.one_mem _
    simp only [hG_deg, hn, true_or, and_true, htop, iff_true]
    exact le_top
  · have hge : 2 ≤ n := by omega
    subst hG_deg
    rw [perm_eq_top_iff_alternating_and_swap hge]
    simp only [hn, false_or]
    refine and_congr_right fun _ => ?_
    rw [mem_eq_true_iff rfl hG (swapPerm_deg G.deg 0 1) (swapPerm_valid G.deg 0 1),
      toPermAt_swapPerm (by omega) (by omega)]

/-- `isGiantTable` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isGiantTable {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {T : γ → SimsTable}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hT : ComputableInPolyTime T encIn encSimsTable) :
    ComputableInPolyTime (fun x => isGiantTable (b x) (T x)) encIn encBool := by
  polytime [isGiantTable]

/-- `isGiant` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isGiant {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => isGiant (G x)) encIn encBool := by
  polytime [isGiant]

/-- `isSymmetric` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isSymmetric {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => isSymmetric (G x)) encIn encBool := by
  have hlt : ComputableInPolyTime (fun x => decide ((G x).deg < 2)) encIn encBool :=
    unary_lt' (by fun_prop) (const 2)
  polytime [isSymmetric]

/-! ### 3. `BaseAction` and `AltQuotient.IsGiant` bridge -/

/-- A concrete permutation group `group` together with a `group`-invariant ordered base list `base`,
representing the restriction homomorphism `group →* Equiv.Perm (Fin base.length)`. -/
@[ext] structure BaseAction where
  /-- Ambient permutation group generators on `Fin group.deg`. -/
  group : PermGroupGen
  /-- Duplicate-free ordered base points preserved setwise by `group`. -/
  base : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BaseAction`. -/
enc_structure encBaseAction : BaseAction where
  group : encPermGroupGen,
  base : (encList encUnary)

namespace BaseAction

/-- Validity of a `BaseAction`: valid generators, duplicate-free in-range base, and generator-level
setwise invariance of `base`. -/
structure Valid (A : BaseAction) : Prop where
  /-- Every generator of `A.group` is valid of degree `A.group.deg`. -/
  group_valid : A.group.Valid
  /-- Base points are pairwise distinct. -/
  base_nodup : A.base.Nodup
  /-- Every base point lies below `A.group.deg`. -/
  base_lt : ∀ u ∈ A.base, u < A.group.deg
  /-- Every generator preserves `A.base` setwise. -/
  base_invariant : ∀ g ∈ A.group.gens, ∀ u ∈ A.base, g.applyNat u ∈ A.base

/-- Executable Boolean validity check for `BaseAction`. -/
@[expose] def isValid (A : BaseAction) : Bool :=
  A.group.isValid && decide A.base.Nodup &&
    (A.base.all fun u => decide (u < A.group.deg)) &&
    (A.group.gens.all fun g => A.base.all fun u => decide (g.applyNat u ∈ A.base))

/-- `BaseAction.isValid` decides `BaseAction.Valid`. -/
@[simp, scoped grind =] theorem isValid_eq_true_iff (A : BaseAction) :
    A.isValid = true ↔ A.Valid := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    PermGroupGen.isValid_eq_true_iff]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun h => ⟨⟨⟨h.group_valid, h.base_nodup⟩, h.base_lt⟩, h.base_invariant⟩⟩

instance (A : BaseAction) : Decidable A.Valid :=
  decidable_of_iff _ (isValid_eq_true_iff A)

/-- `BaseAction.isValid` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValid {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} (hA : ComputableInPolyTime A encIn encBaseAction) :
    ComputableInPolyTime (fun x => (A x).isValid) encIn encBool := by
  have hnd : ComputableInPolyTime (fun x => decide (A x).base.Nodup) encIn encBool :=
    decide_nodup (by fun_prop)
  polytime [BaseAction.isValid]

/-- The decoded base subset `{i : Fin A.group.deg | i.val ∈ A.base}`. -/
@[expose] def baseSet (A : BaseAction) : Set (Fin A.group.deg) :=
  {i | i.val ∈ A.base}

/-- Generator-level base invariance lifts to the entire generated subgroup `A.group.toSubgroup`. -/
theorem Valid.isInvariant_baseSet {A : BaseAction} (hA : A.Valid) :
    StringIso.IsInvariant (A.group.toSubgroup hA.group_valid) A.baseSet := by
  rw [← PermGroupGen.toSubgroupAt_rfl, PermGroupGen.toSubgroupAt_eq_closure,
    StringIso.isInvariant_closure_iff (Set.toFinite A.baseSet)]
  rintro _ ⟨g, hg, rfl⟩ u hu
  change (g.toPermAt _ _ u).val ∈ A.base
  rw [FinPerm.toPermAt_apply]
  exact hA.base_invariant g hg u.val hu

/-- The restriction homomorphism `A.group.toSubgroup →* Equiv.Perm (Fin A.base.length)` induced by
the ordered base `A.base`. -/
def hom (A : BaseAction) (hA : A.Valid) :
    A.group.toSubgroup hA.group_valid →* Perm (Fin A.base.length) :=
  StringIso.restrictHom hA.isInvariant_baseSet (windowReindex hA.base_nodup hA.base_lt)

/-- Pointwise evaluation equation for `BaseAction.hom`. -/
@[scoped grind =] theorem hom_apply_getD (A : BaseAction) (hA : A.Valid)
    (g : A.group.toSubgroup hA.group_valid) (j : Fin A.base.length) :
    A.base.getD (A.hom hA g j).val 0 =
      ((g : Perm (Fin A.group.deg)) (windowReindex hA.base_nodup hA.base_lt j)).val := by
  have h := congrArg Fin.val (StringIso.restrictHom_apply hA.isInvariant_baseSet
    (windowReindex hA.base_nodup hA.base_lt) g j)
  rw [List.getD_eq_getElem _ _ (A.hom hA g j).isLt, ← windowReindex_val hA.base_nodup hA.base_lt]
  exact h

/-- Evaluating `A.hom hA` on any concrete permutation `p ∈ A.group.toSubgroup` agrees with
`Sims.restrictPerm A.base p`. -/
theorem hom_eq_toPermAt_restrictPerm {A : BaseAction} (hA : A.Valid) {p : FinPerm}
    (hp_deg : p.deg = A.group.deg) (hp : p.Valid)
    (hmem : p.toPermAt hp_deg hp ∈ A.group.toSubgroup hA.group_valid) :
    have hinv : ∀ u ∈ A.base, p.applyNat u ∈ A.base := fun u hu => by
      have h := hA.isInvariant_baseSet.apply_mem hmem (u := ⟨u, hA.base_lt u hu⟩) hu
      simpa only [baseSet, Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using h
    A.hom hA ⟨p.toPermAt hp_deg hp, hmem⟩ =
      (restrictPerm A.base p).toPermAt (restrictPerm_deg A.base p)
        (restrictPerm_valid hA.base_nodup hA.base_lt hp_deg hp hinv) := by
  intro hinv
  exact (toPermAt_restrictPerm hA.base_nodup hA.base_lt hA.isInvariant_baseSet
    hp_deg hp hmem (restrictPerm_valid hA.base_nodup hA.base_lt hp_deg hp hinv)).symm

/-- `restrictGroupRaw A.base A.group` is valid whenever `A.Valid`. -/
theorem Valid.restrictGroupRaw_valid {A : BaseAction} (hA : A.Valid) :
    (restrictGroupRaw A.base A.group).Valid :=
  Sims.restrictGroupRaw_valid rfl hA.group_valid hA.base_nodup hA.base_lt
    ((PermGroupGen.toSubgroupAt_rfl A.group hA.group_valid).symm ▸ hA.isInvariant_baseSet)

/-- The range of `A.hom hA` equals the subgroup generated by `restrictGroupRaw A.base A.group`. -/
theorem range_hom_eq (A : BaseAction) (hA : A.Valid) :
    (A.hom hA).range =
      (restrictGroupRaw A.base A.group).toSubgroupAt (restrictGroupRaw_deg A.base A.group)
        hA.restrictGroupRaw_valid := by
  have hW : StringIso.IsInvariant (A.group.toSubgroupAt rfl hA.group_valid) A.baseSet :=
    (PermGroupGen.toSubgroupAt_rfl A.group hA.group_valid).symm ▸ hA.isInvariant_baseSet
  rw [toSubgroupAt_restrictGroupRaw rfl hA.group_valid hA.base_nodup hA.base_lt hW]
  generalize hG : A.group.toSubgroupAt rfl hA.group_valid = G at hW
  cases hG.symm.trans (PermGroupGen.toSubgroupAt_rfl A.group hA.group_valid)
  rfl

/-- Executable giant test for a `BaseAction`: tests whether `restrictGroupRaw A.base A.group` is a
giant. -/
@[expose] def isGiant (A : BaseAction) : Bool :=
  Giant.isGiant (restrictGroupRaw A.base A.group)

/-- **Sound and complete giant bridge:** `A.isGiant = true` iff `AltQuotient.IsGiant (A.hom hA)`. -/
theorem isGiant_eq_true_iff (A : BaseAction) (hA : A.Valid) :
    A.isGiant = true ↔ AltQuotient.IsGiant (A.hom hA) := by
  rw [isGiant,
    Giant.isGiant_eq_true_iff (restrictGroupRaw_deg A.base A.group) hA.restrictGroupRaw_valid,
    ← range_hom_eq A hA, isGiant_iff]

/-- `BaseAction.isGiant` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isGiant {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} (hA : ComputableInPolyTime A encIn encBaseAction) :
    ComputableInPolyTime (fun x => (A x).isGiant) encIn encBool := by
  polytime [BaseAction.isGiant]

/-- Build the `BaseAction` corresponding to a `BabaiHint` on base `[H.stringDeg, I.deg)`. -/
@[expose] def ofHint (I : StringIsoInstance) (H : BabaiHint) : BaseAction :=
  ⟨I.group, (List.range (I.deg - H.stringDeg)).map (H.stringDeg + ·)⟩

/-- `BaseAction.ofHint I H` is valid whenever `I.Valid` and `H.Valid I`. -/
theorem ofHint_valid {I : StringIsoInstance} {H : BabaiHint} (hI : I.Valid) (hH : H.Valid I) :
    (ofHint I H).Valid where
  group_valid := hI.group_valid
  base_nodup := List.nodup_range.map (add_right_injective H.stringDeg)
  base_lt u hu := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    have := List.mem_range.1 hj
    have hgd : (ofHint I H).group.deg = I.deg := hI.group_deg
    have := hH.stringDeg_le
    omega
  base_invariant g hg u hu := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    have hlt : H.stringDeg + j < I.deg := by
      have := List.mem_range.1 hj; have := hH.stringDeg_le; omega
    have hge := hH.base_invariant g hg (H.stringDeg + j) (Nat.le_add_right _ _) hlt
    have hlt' : g.applyNat (H.stringDeg + j) < I.deg :=
      hI.group_deg ▸ (hI.group_valid g hg).1 ▸
        (hI.group_valid g hg).2.applyNat_lt ((hI.group_valid g hg).1.symm ▸ hI.group_deg.symm ▸ hlt)
    exact List.mem_map.2 ⟨g.applyNat (H.stringDeg + j) - H.stringDeg,
      List.mem_range.2 (by omega), Nat.add_sub_cancel' hge⟩

/-- `BaseAction.ofHint` tests `AltQuotient.IsGiant (H.baseHom hI hH)` directly. -/
theorem ofHint_isGiant_iff {I : StringIsoInstance} {H : BabaiHint} (hI : I.Valid) (hH : H.Valid I) :
    (ofHint I H).isGiant = true ↔ AltQuotient.IsGiant (H.baseHom hI hH) := by
  have hA := ofHint_valid hI hH
  rw [isGiant_eq_true_iff _ hA, isGiant_iff, isGiant_iff]
  have hlen : (ofHint I H).base.length = I.deg - H.stringDeg := by
    simp only [ofHint, List.length_map, List.length_range]
  let e : Fin (ofHint I H).base.length ≃ Fin (I.deg - H.stringDeg) := finCongr hlen
  have hrange : (H.baseHom hI hH).range =
      ((ofHint I H).hom hA).range.map (Equiv.permCongrHom e).toMonoidHom := by
    ext σ
    simp only [MonoidHom.mem_range, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    have hact : ∀ (g : I.group.toSubgroup hI.group_valid) (j : Fin (ofHint I H).base.length),
        (H.baseHom hI hH ⟨Equiv.permCongr (finCongr hI.group_deg) g.val,
          Subgroup.mem_map_of_mem _ g.property⟩ (e j)).val = ((ofHint I H).hom hA g j).val := by
      intro g j
      have h1 := BabaiHint.baseHom_apply hI hH ⟨Equiv.permCongr (finCongr hI.group_deg) g.val,
        Subgroup.mem_map_of_mem _ g.property⟩ (e j)
      have h2 := hom_apply_getD (ofHint I H) hA g j
      have hget : ∀ k < I.deg - H.stringDeg, (ofHint I H).base.getD k 0 = H.stringDeg + k := by
        intro k hk
        simp only [ofHint, List.getD_map_range _ _ hk]
      have hbe : ((windowReindex hA.base_nodup hA.base_lt j).val : ℕ) =
          H.stringDeg + j.val := by
        rw [windowReindex_val]
        simp only [ofHint, List.getElem_map, List.getElem_range]
      rw [hget _ (hlen ▸ ((ofHint I H).hom hA g j).isLt)] at h2
      have hval : ((Equiv.permCongr (finCongr hI.group_deg) g.val)
            ⟨H.stringDeg + (e j).val, by omega⟩).val =
          (g.val (windowReindex hA.base_nodup hA.base_lt j).val).val := by
        simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm]
        exact congrArg (fun x : Fin I.group.deg => (g.val x).val) (Fin.ext hbe.symm)
      dsimp only at h1
      omega
    constructor
    · rintro ⟨⟨τ, hτ⟩, rfl⟩
      obtain ⟨τ₀, hτ₀, rfl⟩ := Subgroup.mem_map.1 hτ
      refine ⟨(ofHint I H).hom hA ⟨τ₀, hτ₀⟩, ⟨⟨τ₀, hτ₀⟩, rfl⟩, ?_⟩
      ext k
      have hk := hact ⟨τ₀, hτ₀⟩ (e.symm k)
      rw [Equiv.apply_symm_apply] at hk
      exact hk.symm.trans (congrArg (fun g => (H.baseHom hI hH g k).val) (Subtype.ext rfl))
    · rintro ⟨ρ, ⟨g, rfl⟩, rfl⟩
      refine ⟨⟨Equiv.permCongr (finCongr hI.group_deg) g.val,
        Subgroup.mem_map_of_mem _ g.property⟩, ?_⟩
      ext k
      have hk := hact g (e.symm k)
      rw [Equiv.apply_symm_apply] at hk
      change _ = (e (((ofHint I H).hom hA g) (e.symm k))).val
      simpa only [e, finCongr_apply, Fin.val_cast] using hk
  rw [hrange]
  have halt : alternatingGroup (Fin (I.deg - H.stringDeg)) =
      (alternatingGroup (Fin (ofHint I H).base.length)).map (Equiv.permCongrHom e).toMonoidHom := by
    ext σ
    rw [Subgroup.mem_map_equiv, Perm.mem_alternatingGroup, Perm.mem_alternatingGroup,
      show Perm.sign (e.permCongrHom.symm σ) = Perm.sign σ from Perm.sign_permCongr e.symm σ]
  rw [halt, Subgroup.map_le_map_iff_of_injective (Equiv.permCongrHom e).injective]

/-- **Subgroup image bridge for `BaseAction`:** if `H` is a valid `PermGroupGen` of degree
`A.group.deg` denoting a subgroup `S ≤ A.group.toSubgroup`, then `(BaseAction.mk H A.base).Valid`
holds and `S.map (A.hom hA)` equals the restricted group generated by
`restrictGroupRaw A.base H`. -/
theorem range_restrictGroupRaw_of_subgroup_eq {A : BaseAction} (hA : A.Valid) {H : PermGroupGen}
    (hH_deg : H.deg = A.group.deg) (hH_val : H.Valid)
    {S : Subgroup (A.group.toSubgroup hA.group_valid)}
    (hS : H.toSubgroupAt hH_deg hH_val = S.map (A.group.toSubgroup hA.group_valid).subtype) :
    ∃ hHA : (BaseAction.mk H A.base).Valid,
      S.map (A.hom hA) =
        (restrictGroupRaw A.base H).toSubgroupAt (restrictGroupRaw_deg A.base H)
          hHA.restrictGroupRaw_valid := by
  have hHA : (BaseAction.mk H A.base).Valid := by
    refine ⟨hH_val, hA.base_nodup, fun u hu => hH_deg.symm ▸ hA.base_lt u hu, fun g hg u hu => ?_⟩
    have hgM : g.toPermAt ((hH_val g hg).1.trans hH_deg) (hH_val g hg).2 ∈
        S.map (A.group.toSubgroup hA.group_valid).subtype :=
      hS ▸ H.mem_toSubgroupAt_of_mem_gens hH_deg hH_val hg
    obtain ⟨⟨τ, hτG⟩, -, hτeq⟩ := Subgroup.mem_map.1 hgM
    have hinv := hA.isInvariant_baseSet.apply_mem hτG (u := ⟨u, hA.base_lt u hu⟩) hu
    change (τ ⟨u, hA.base_lt u hu⟩).val ∈ A.base at hinv
    change τ = g.toPermAt ((hH_val g hg).1.trans hH_deg) (hH_val g hg).2 at hτeq
    rw [hτeq, FinPerm.toPermAt_apply] at hinv
    exact hinv
  refine ⟨hHA, ?_⟩
  rw [← range_hom_eq ⟨H, A.base⟩ hHA]
  let eH : Fin H.deg ≃ Fin A.group.deg := finCongr hH_deg
  have hact_eq (g : H.toSubgroup hH_val) (g' : A.group.toSubgroup hA.group_valid)
      (heq : Equiv.permCongr eH g.val = g'.val) :
      (BaseAction.mk H A.base).hom hHA g = A.hom hA g' := by
    ext j
    have h1 := hom_apply_getD ⟨H, A.base⟩ hHA g j
    have h2 := hom_apply_getD A hA g' j
    have hval : (g.val (windowReindex hHA.base_nodup hHA.base_lt j).val).val =
        (g'.val (windowReindex hA.base_nodup hA.base_lt j).val).val := by
      rw [← heq, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
      refine congrArg (fun x : Fin H.deg => (g.val x).val) (Fin.ext ?_)
      simp only [eH, finCongr_symm, finCongr_apply, Fin.val_cast, windowReindex_val]
    have hget := h1.trans (hval.trans h2.symm)
    rw [List.getD_eq_getElem _ _ (((BaseAction.mk H A.base).hom hHA g j).isLt),
      List.getD_eq_getElem _ _ ((A.hom hA g' j).isLt)] at hget
    exact hA.base_nodup.getElem_inj_iff.1 hget
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨g', hg'S, rfl⟩
    have hgH : (g' : Perm (Fin A.group.deg)) ∈ H.toSubgroupAt hH_deg hH_val :=
      hS.symm ▸ Subgroup.mem_map.2 ⟨g', hg'S, rfl⟩
    obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.1 hgH
    exact ⟨⟨g, hg⟩, hact_eq ⟨g, hg⟩ g' hge⟩
  · rintro ⟨g, rfl⟩
    have hgH : Equiv.permCongr eH g.val ∈ S.map (A.group.toSubgroup hA.group_valid).subtype :=
      hS ▸ Subgroup.mem_map_of_mem _ g.property
    obtain ⟨g', hg'S, hge⟩ := Subgroup.mem_map.1 hgH
    exact ⟨g', hg'S, (hact_eq g g' hge.symm).symm⟩

/-- `BaseAction.ofHint` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ofHint {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} {H : γ → BabaiHint}
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hH : ComputableInPolyTime H encIn encBabaiHint) :
    ComputableInPolyTime (fun x => ofHint (I x) (H x)) encIn encBaseAction := by
  polytime [ofHint]

end BaseAction

/-! ### 4. Constructive alternating-representation witnesses (`GiantWitness`) -/

/-- Constructive witness that a `BaseAction` is a giant: explicit preimages in `A.group` for the
`A.base.length - 2` generating 3-cycles `(0 1)(0 (j + 2))` on `A.base`. -/
@[ext] structure GiantWitness where
  /-- Lifted preimage permutations `g_j ∈ A.group` inducing `threeCyclePerm |base| 0 1 (j + 2)`. -/
  lifts : List FinPerm
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `GiantWitness`. -/
enc_structure encGiantWitness : GiantWitness where
  lifts : (encList encFinPerm)

/-- Construct a `GiantWitness` for `A` by lifting each generating 3-cycle on `A.base` via
`Sims.lift`. -/
@[expose] def buildGiantWitness (A : BaseAction) : GiantWitness :=
  ⟨(List.range (A.base.length - 2)).map fun j =>
    lift A.group A.base (threeCyclePerm A.base.length 0 1 (j + 2))⟩

/-- Verify that `W` contains valid elements of `A.group` restricting to every generating 3-cycle on
`A.base`. -/
@[expose] def verifyGiantWitness (A : BaseAction) (W : GiantWitness) : Bool :=
  decide (W.lifts.length = A.base.length - 2) &&
    (List.range (A.base.length - 2)).all fun j =>
      let g := W.lifts.getD j (FinPerm.id A.group.deg)
      decide (g.deg = A.group.deg) && g.isValid && mem A.group g &&
        decide (restrictPerm A.base g = threeCyclePerm A.base.length 0 1 (j + 2))

/-- **Soundness of `verifyGiantWitness`:** any accepted witness certifies
`AltQuotient.IsGiant (A.hom hA)`. -/
theorem verifyGiantWitness_sound {A : BaseAction} (hA : A.Valid) {W : GiantWitness}
    (hW : verifyGiantWitness A W = true) : AltQuotient.IsGiant (A.hom hA) := by
  rw [verifyGiantWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
  rw [isGiant_iff, alternatingGroup_le_iff_threeCycles]
  intro j hj
  have hstep := hW.2 j (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, FinPerm.isValid_eq_true_iff] at hstep
  obtain ⟨⟨⟨hg_deg, hg_val⟩, hg_mem⟩, hg_rest⟩ := hstep
  set g := W.lifts.getD j (FinPerm.id A.group.deg)
  have hmemG : g.toPermAt hg_deg hg_val ∈ A.group.toSubgroup hA.group_valid := by
    have hm := (mem_eq_true_iff rfl hA.group_valid hg_deg hg_val).1 hg_mem
    rwa [PermGroupGen.toSubgroupAt_rfl] at hm
  refine ⟨⟨g.toPermAt hg_deg hg_val, hmemG⟩, ?_⟩
  rw [BaseAction.hom_eq_toPermAt_restrictPerm hA hg_deg hg_val hmemG]
  have htc := toPermAt_threeCyclePerm (n := A.base.length) (a := 0) (b := 1) (c := j + 2)
    (by omega) (by omega) hj
  simpa only [hg_rest] using htc

/-- **Completeness of `buildGiantWitness`:** whenever `AltQuotient.IsGiant (A.hom hA)` holds,
`buildGiantWitness A` passes `verifyGiantWitness`. -/
theorem verifyGiantWitness_buildGiantWitness {A : BaseAction} (hA : A.Valid)
    (hG : AltQuotient.IsGiant (A.hom hA)) : verifyGiantWitness A (buildGiantWitness A) = true := by
  rw [verifyGiantWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by simp only [buildGiantWitness, List.length_map, List.length_range], fun j hj => ?_⟩
  have hlt : j + 2 < A.base.length := by have := List.mem_range.1 hj; omega
  have h3 : Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨j + 2, hlt⟩ ∈
      (A.hom hA).range :=
    ((alternatingGroup_le_iff_threeCycles _).1 ((isGiant_iff _).1 hG)) j hlt
  obtain ⟨⟨σ, hσ⟩, hσeq⟩ := h3
  set r := FinPerm.ofEquivPerm σ
  have hr_deg : r.deg = A.group.deg := FinPerm.ofEquivPerm_deg σ
  have hr_val : r.Valid := FinPerm.ofEquivPerm_valid σ
  have hrG : r.toPermAt hr_deg hr_val ∈ A.group.toSubgroupAt rfl hA.group_valid := by
    rw [PermGroupGen.toSubgroupAt_rfl]
    have hreq : r.toPermAt hr_deg hr_val = σ := by
      ext i
      rw [FinPerm.toPermAt_apply, FinPerm.ofEquivPerm_applyNat]
    rwa [hreq]
  have hmap : MapsWindowBy A.base r (threeCyclePerm A.base.length 0 1 (j + 2)) := by
    rw [mapsWindowBy_iff]
    intro i hi
    have hact := BaseAction.hom_apply_getD A hA ⟨σ, hσ⟩ ⟨i, hi⟩
    have htc := congrArg (fun p : Perm (Fin A.base.length) => (p ⟨i, hi⟩).val)
      (hσeq.trans (toPermAt_threeCyclePerm (by omega) (by omega) hlt).symm)
    rw [FinPerm.toPermAt_apply] at htc
    have hrv : r.applyNat (A.base.getD i 0) =
        (σ (windowReindex hA.base_nodup hA.base_lt ⟨i, hi⟩)).val := by
      rw [List.getD_eq_getElem _ _ hi, ← windowReindex_val hA.base_nodup hA.base_lt ⟨i, hi⟩]
      exact FinPerm.ofEquivPerm_applyNat σ (windowReindex hA.base_nodup hA.base_lt ⟨i, hi⟩)
    rw [hrv, ← hact, htc]
  obtain ⟨hl_deg, hl_val, hl_mem, hl_map⟩ := lift_spec rfl hA.group_valid hA.base_nodup hA.base_lt
    hr_deg hr_val hrG hmap
  set g := lift A.group A.base (threeCyclePerm A.base.length 0 1 (j + 2))
  have hget : (buildGiantWitness A).lifts.getD j (FinPerm.id A.group.deg) = g := by
    simp only [buildGiantWitness, List.getD_map_range _ _ (List.mem_range.1 hj), g]
  rw [hget]
  simp only [Bool.and_eq_true, decide_eq_true_eq, FinPerm.isValid_eq_true_iff]
  refine ⟨⟨⟨hl_deg, hl_val⟩, (mem_eq_true_iff rfl hA.group_valid hl_deg hl_val).2 hl_mem⟩, ?_⟩
  refine FinPerm.ext ((restrictPerm_deg A.base g).trans (threeCyclePerm_deg _ _ _ _).symm) ?_
  refine List.ext_getElem (by simp only [restrictPerm, List.length_map, threeCyclePerm,
    FinPerm.comp, swapPerm_deg, List.length_range]) fun i hi _ => ?_
  have hi' : i < A.base.length := by simpa only [restrictPerm, List.length_map] using hi
  have htc_lt : (threeCyclePerm A.base.length 0 1 (j + 2)).applyNat i < A.base.length := by
    simpa only [threeCyclePerm_deg] using
      (threeCyclePerm_valid A.base.length 0 1 (j + 2)).applyNat_lt
        (by simpa only [threeCyclePerm_deg] using hi')
  have hleft : (restrictPerm A.base g).img[i] =
      A.base.idxOf (g.applyNat (A.base.getD i 0)) := by
    simp only [restrictPerm, List.getElem_map, List.getD_eq_getElem _ _ hi']
  rw [hleft, mapsWindowBy_iff.1 hl_map i hi', List.getD_eq_getElem _ _ htc_lt,
    hA.base_nodup.idxOf_getElem _ htc_lt]
  have hlen3 : (threeCyclePerm A.base.length 0 1 (j + 2)).img.length = A.base.length :=
    (threeCyclePerm_valid _ _ _ _).1.trans (threeCyclePerm_deg _ _ _ _)
  rw [FinPerm.applyNat, List.getD_eq_getElem _ _ (by omega)]

/-- `buildGiantWitness` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_buildGiantWitness {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} (hA : ComputableInPolyTime A encIn encBaseAction) :
    ComputableInPolyTime (fun x => buildGiantWitness (A x)) encIn encGiantWitness := by
  polytime [buildGiantWitness]

/-- `verifyGiantWitness` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_verifyGiantWitness {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} {W : γ → GiantWitness}
    (hA : ComputableInPolyTime A encIn encBaseAction)
    (hW : ComputableInPolyTime W encIn encGiantWitness) :
    ComputableInPolyTime (fun x => verifyGiantWitness (A x) (W x)) encIn encBool := by
  polytime [verifyGiantWitness]

/-! ### 5. Polynomial-time affected points and unaffected stabilizer -/

/-- Test whether `x` is affected by `A.hom hA`: whether the point stabilizer `stabilizer A.group x`
fails to act as a giant on `A.base`. -/
@[expose] def isAffectedPoint (A : BaseAction) (x : ℕ) : Bool :=
  !(Giant.isGiant (restrictGroupRaw A.base (stabilizer A.group x)))

/-- Filter `window` to the points affected by `A`. -/
@[expose] def affectedPoints (A : BaseAction) (window : List ℕ) : List ℕ :=
  window.filter (isAffectedPoint A)

/-- Filter `window` to the points unaffected by `A`. -/
@[expose] def unaffectedPoints (A : BaseAction) (window : List ℕ) : List ℕ :=
  window.filter fun x => !isAffectedPoint A x

/-- Pointwise stabilizer in `A.group` of all points of `window` unaffected by `A`, maintaining
`gens.length ≤ A.group.deg ^ 2`. -/
@[expose] def unaffectedStabilizer (A : BaseAction) (window : List ℕ) : PermGroupGen :=
  kernel A.group (unaffectedPoints A window)

/-- Degree of `unaffectedStabilizer A window` equals `A.group.deg`. -/
@[simp, scoped grind =] theorem unaffectedStabilizer_deg (A : BaseAction) (window : List ℕ) :
    (unaffectedStabilizer A window).deg = A.group.deg :=
  kernel_deg A.group _

/-- `unaffectedStabilizer A window` unconditionally satisfies `gens.length ≤ A.group.deg ^ 2`. -/
theorem unaffectedStabilizer_gens_length_le (A : BaseAction) (window : List ℕ) :
    (unaffectedStabilizer A window).gens.length ≤ A.group.deg ^ 2 :=
  kernel_gens_length_le A.group _

/-- **Exact affected-point bridge:** `isAffectedPoint A x = true` iff
`AltQuotient.IsAffected (A.hom hA) ⟨x, hx⟩`. -/
theorem isAffectedPoint_eq_true_iff {A : BaseAction} (hA : A.Valid) {x : ℕ}
    (hx : x < A.group.deg) :
    isAffectedPoint A x = true ↔ AltQuotient.IsAffected (A.hom hA) ⟨x, hx⟩ := by
  have hS_val : (stabilizer A.group x).Valid := stabilizer_valid hA.group_valid x
  have hS_deg : (stabilizer A.group x).deg = A.group.deg := stabilizer_deg A.group x
  have hS_eq : (stabilizer A.group x).toSubgroupAt hS_deg hS_val =
      (MulAction.stabilizer (A.group.toSubgroup hA.group_valid) (⟨x, hx⟩ : Fin A.group.deg)).map
        (A.group.toSubgroup hA.group_valid).subtype := by
    have h1 := toSubgroupAt_stabilizer (G := A.group) rfl hA.group_valid hx
    rw [PermGroupGen.toSubgroupAt_rfl] at h1
    rw [h1]
    ext σ
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Subgroup.mem_map,
      Subgroup.coe_subtype]
    exact ⟨fun ⟨hG, hfix⟩ => ⟨⟨σ, hG⟩, hfix, rfl⟩, fun ⟨⟨τ, hG⟩, hfix, h⟩ => h ▸ ⟨hG, hfix⟩⟩
  obtain ⟨hA_stab, hmap⟩ := BaseAction.range_restrictGroupRaw_of_subgroup_eq hA hS_deg hS_val hS_eq
  rw [isAffectedPoint, Bool.not_eq_true', Bool.eq_false_iff, isAffected_iff, hmap]
  exact not_congr (isGiant_eq_true_iff (G := restrictGroupRaw A.base (stabilizer A.group x))
    (restrictGroupRaw_deg _ _) hA_stab.restrictGroupRaw_valid)

/-- Membership characterization for `affectedPoints A window` against `AltQuotient.affectedSet`. -/
theorem mem_affectedPoints_iff {A : BaseAction} (hA : A.Valid) {window : List ℕ}
    {x : ℕ} (hx : x < A.group.deg) :
    x ∈ affectedPoints A window ↔ x ∈ window ∧ ⟨x, hx⟩ ∈ affectedSet (A.hom hA) := by
  simp only [affectedPoints, List.mem_filter, isAffectedPoint_eq_true_iff hA hx, mem_affectedSet]

/-- Membership characterization for `unaffectedPoints A window` against
`AltQuotient.unaffectedSet`. -/
theorem mem_unaffectedPoints_iff {A : BaseAction} (hA : A.Valid) {window : List ℕ}
    {x : ℕ} (hx : x < A.group.deg) :
    x ∈ unaffectedPoints A window ↔ x ∈ window ∧ ⟨x, hx⟩ ∈ unaffectedSet (A.hom hA) := by
  simp only [unaffectedPoints, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
    mem_unaffectedSet]
  exact and_congr_right fun _ => not_congr (isAffectedPoint_eq_true_iff hA hx)

/-- `unaffectedStabilizer A (List.range A.group.deg)` generates the exact pointwise stabilizer of
`AltQuotient.unaffectedSet (A.hom hA)` inside `A.group.toSubgroup`. -/
theorem toSubgroup_unaffectedStabilizer {A : BaseAction} (hA : A.Valid) :
    (unaffectedStabilizer A (List.range A.group.deg)).toSubgroupAt
        (unaffectedStabilizer_deg A _) (kernel_valid hA.group_valid _) =
      (fixingSubgroup (A.group.toSubgroup hA.group_valid)
        (unaffectedSet (A.hom hA))).map (A.group.toSubgroup hA.group_valid).subtype := by
  have hnd : (unaffectedPoints A (List.range A.group.deg)).Nodup :=
    List.nodup_range.filter _
  have hlt : ∀ u ∈ unaffectedPoints A (List.range A.group.deg), u < A.group.deg := fun u hu =>
    List.mem_range.1 (List.mem_filter.1 hu).1
  dsimp only [unaffectedStabilizer]
  rw [toSubgroupAt_kernel rfl hA.group_valid hnd hlt, PermGroupGen.toSubgroupAt_rfl]
  ext σ
  simp only [StringIso.mem_pointwiseStab, Set.mem_ofPred_eq, Subgroup.mem_map,
    mem_fixingSubgroup_iff, Subgroup.coe_subtype]
  constructor
  · rintro ⟨hσG, hfix⟩
    refine ⟨⟨σ, hσG⟩, fun u hu => ?_, rfl⟩
    exact hfix u ((mem_unaffectedPoints_iff hA u.isLt).2 ⟨List.mem_range.2 u.isLt, hu⟩)
  · rintro ⟨⟨τ, hτG⟩, hfix, rfl⟩
    refine ⟨hτG, fun u hu => hfix u ((mem_unaffectedPoints_iff hA u.isLt).1 hu).2⟩

/-- **Executable Unaffected Stabilizer Theorem:** under `AltQuotientIso K` and the Babai Section 8.3
thresholds, `unaffectedStabilizer A (List.range A.group.deg)` still acts as a giant on `A.base`. -/
theorem unaffectedStabilizer_isGiant {K : ℕ → ℕ} (hL : AltQuotientIso K) (hK : Monotone K)
    {A : BaseAction} (hA : A.Valid) (hG : A.isGiant = true) (h5 : 5 ≤ A.base.length)
    (hk : K A.group.deg ≤ A.base.length) :
    (BaseAction.mk (unaffectedStabilizer A (List.range A.group.deg)) A.base).isGiant = true := by
  have hgiant : AltQuotient.IsGiant (A.hom hA) := (BaseAction.isGiant_eq_true_iff A hA).1 hG
  have horb : ∀ x : Fin A.group.deg,
      Nat.card (MulAction.orbit (A.group.toSubgroup hA.group_valid) x) ≤ A.group.deg := fun x =>
    (Finite.card_subtype_le _).trans (by rw [Nat.card_fin])
  have hun := unaffected_stabilizer hL hK (A.group.toSubgroup hA.group_valid) (A.hom hA) hgiant
    (by rwa [Fintype.card_fin]) horb (by rwa [Fintype.card_fin])
  obtain ⟨hUA, hmap⟩ := BaseAction.range_restrictGroupRaw_of_subgroup_eq hA
    (unaffectedStabilizer_deg A _) (kernel_valid hA.group_valid _)
    (toSubgroup_unaffectedStabilizer hA)
  rw [BaseAction.isGiant,
    isGiant_eq_true_iff (restrictGroupRaw_deg _ _) hUA.restrictGroupRaw_valid, ← hmap]
  exact hun

/-- `isAffectedPoint` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isAffectedPoint {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} {x : γ → ℕ} (hA : ComputableInPolyTime A encIn encBaseAction)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => isAffectedPoint (A a) (x a)) encIn encBool := by
  polytime [isAffectedPoint]

/-- `affectedPoints` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_affectedPoints {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} {w : γ → List ℕ} (hA : ComputableInPolyTime A encIn encBaseAction)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => affectedPoints (A a) (w a)) encIn (encList encUnary) := by
  polytime [affectedPoints]

/-- `unaffectedPoints` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_unaffectedPoints {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} {w : γ → List ℕ} (hA : ComputableInPolyTime A encIn encBaseAction)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => unaffectedPoints (A a) (w a)) encIn (encList encUnary) := by
  polytime [unaffectedPoints]

/-- `unaffectedStabilizer` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_unaffectedStabilizer {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → BaseAction} {w : γ → List ℕ} (hA : ComputableInPolyTime A encIn encBaseAction)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => unaffectedStabilizer (A a) (w a)) encIn encPermGroupGen := by
  polytime [unaffectedStabilizer]

/-! ### 6. Exact polynomial-time `k`-transitivity and transitivity degree -/

/-- Number of filled slots in row `i` of a Schreier-Sims table `T`. -/
@[expose] def rowSize (T : SimsTable) (i : ℕ) : ℕ :=
  (T.entries.filter fun e => decide (e.row = i)).length

/-- Test whether a standard-base Schreier-Sims table `T` is `t`-transitive (`t ≤ T.deg`). -/
@[expose] def isKTransitiveTable (T : SimsTable) (t : ℕ) : Bool :=
  decide (t ≤ T.deg) && (List.range t).all fun i => decide (rowSize T i = T.deg - i)

/-- Test whether `⟨G⟩ ≤ Equiv.Perm (Fin G.deg)` is `t`-transitive (with `t ≤ G.deg`). -/
@[expose] def isKTransitive (G : PermGroupGen) (t : ℕ) : Bool :=
  isKTransitiveTable (buildTable (BaseOrder.standard G.deg) G) t

/-- Exact transitivity degree `d ≤ T.deg` read off a standard-base Schreier-Sims table `T`: the
first row `i < T.deg` whose orbit size is strictly smaller than `T.deg - i` (or `T.deg` if all rows
are full). -/
@[expose] def transitivityDegreeTable (T : SimsTable) : ℕ :=
  ((List.range T.deg).find? fun i => !decide (rowSize T i = T.deg - i)).getD T.deg

/-- Exact transitivity degree of `⟨G⟩ ≤ Equiv.Perm (Fin G.deg)`. -/
@[expose] def transitivityDegree (G : PermGroupGen) : ℕ :=
  transitivityDegreeTable (buildTable (BaseOrder.standard G.deg) G)

/-- `transitivityDegree G` is always at most `G.deg`. -/
theorem transitivityDegree_le (G : PermGroupGen) : transitivityDegree G ≤ G.deg := by
  unfold transitivityDegree transitivityDegreeTable
  rw [buildTable_deg, BaseOrder.standard_deg]
  cases h : (List.range G.deg).find? fun i => !decide (rowSize _ i = G.deg - i) with
  | none => exact le_rfl
  | some d => exact (List.mem_range.1 (List.mem_of_find?_eq_some h)).le

/-- In a complete Schreier-Sims table for `H` on the standard base order, row `i` has full size
`n - i` iff the pointwise stabilizer of `{0, ..., i - 1}` in `H` maps `i` onto every `j ≥ i`. -/
theorem rowSize_eq_sub_iff {n : ℕ} {H : Subgroup (Perm (Fin n))} {T : SimsTable}
    (hC : Complete (BaseOrder.standard n) H T) {i : ℕ} (hi : i < n) :
    rowSize T i = n - i ↔
      ∀ j : Fin n, i ≤ j.val →
        ∃ x ∈ H, (∀ r : Fin n, r.val < i → x r = r) ∧ x ⟨i, hi⟩ = j := by
  set rowPts := (T.entries.filter fun e => decide (e.row = i)).map SimsEntry.point
  have hnd : rowPts.Nodup := by
    have hsub : ((T.entries.filter fun e => decide (e.row = i)).map
        fun e => (e.row, e.point)).Nodup :=
      hC.wf.nodup.sublist (List.filter_sublist.map _)
    rw [List.nodup_map_iff_inj_on hsub.of_map]
    intro a ha b hb hp
    have har : a.row = i := of_decide_eq_true (List.mem_filter.1 ha).2
    have hbr : b.row = i := of_decide_eq_true (List.mem_filter.1 hb).2
    exact (List.nodup_map_iff_inj_on hsub.of_map).1 hsub a ha b hb
      (Prod.ext (har.trans hbr.symm) hp)
  have hmem_iff (p : ℕ) : p ∈ rowPts ↔
      ∃ x ∈ H, (∀ r < i, act x r = r) ∧ act x i = p := by
    have h1 : p ∈ rowPts ↔ (T.slot i p).isSome := by
      simp only [rowPts, List.mem_map, List.mem_filter, decide_eq_true_eq, Option.isSome_iff_exists]
      refine ⟨fun ⟨e, ⟨he, hr⟩, hp⟩ => ⟨e.perm, (SimsTable.slot_eq_some_iff_mem hC.wf.nodup).2
          (hr ▸ hp ▸ he)⟩,
        fun ⟨σ, hσ⟩ => ⟨⟨i, p, σ⟩, ⟨SimsTable.mem_entries_of_slot_eq_some hσ, rfl⟩, rfl⟩⟩
    rw [h1, hC.slot_isSome_iff hi p, BaseOrder.standard_point hi]
    exact exists_congr fun x => and_congr_right fun _ =>
      and_congr_left fun _ => forall_congr' fun r =>
        ⟨fun h hr => by simpa only [BaseOrder.standard_point (lt_trans hr hi)] using h hr,
         fun h hr => by simpa only [BaseOrder.standard_point (lt_trans hr hi)] using h hr⟩
  have hsub_ico : rowPts.toFinset ⊆ Finset.Ico i n := by
    intro p hp
    obtain ⟨x, -, hfix, rfl⟩ := (hmem_iff p).1 (List.mem_toFinset.1 hp)
    refine Finset.mem_Ico.2 ⟨?_, act_lt x hi⟩
    by_contra hlt
    have hlt' : (x ⟨i, hi⟩).val < i := by
      have := Nat.lt_of_not_ge hlt
      rwa [act_of_lt x hi] at this
    have h1 := hfix (x ⟨i, hi⟩).val hlt'
    rw [act_of_lt x (lt_trans hlt' hi)] at h1
    have hinj := x.injective (Fin.ext h1 : x ⟨(x ⟨i, hi⟩).val, lt_trans hlt' hi⟩ = x ⟨i, hi⟩)
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    omega
  have hcard_eq : rowSize T i = rowPts.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, rowSize, List.length_map]
  rw [hcard_eq, ← Nat.card_Ico i n]
  constructor
  · intro hc j hj
    have heq : rowPts.toFinset = Finset.Ico i n :=
      Finset.eq_of_subset_of_card_le hsub_ico hc.ge
    obtain ⟨x, hx, hfix, hxij⟩ := (hmem_iff j.val).1
      (List.mem_toFinset.1 (heq.symm ▸ Finset.mem_Ico.2 ⟨hj, j.isLt⟩))
    refine ⟨x, hx, fun r hr => Fin.ext ((act_of_lt x r.isLt).symm.trans (hfix r.val hr)),
      Fin.ext ((act_of_lt x hi).symm.trans hxij)⟩
  · intro hall
    have heq : rowPts.toFinset = Finset.Ico i n := by
      refine Finset.Subset.antisymm hsub_ico fun p hp => List.mem_toFinset.2 ?_
      obtain ⟨hpi, hpn⟩ := Finset.mem_Ico.1 hp
      obtain ⟨x, hx, hfix, hxj⟩ := hall ⟨p, hpn⟩ hpi
      exact (hmem_iff p).2 ⟨x, hx,
        fun r hr => (act_of_lt x (lt_trans hr hi)).trans
          (congrArg Fin.val (hfix ⟨r, lt_trans hr hi⟩ hr)),
        (act_of_lt x hi).trans (congrArg Fin.val hxj)⟩
    rw [heq]

/-- Stepwise stabilizer characterization of `t`-transitivity on `Fin n`: `H` is `t`-transitive iff
for every `i < t`, the pointwise stabilizer of `{0, ..., i - 1}` in `H` sends `i` to every
`j ≥ i`. Flat `Fin n` prefix recursion avoids nested `SubMulAction.ofStabilizer` transport and
aligns directly with the rows of a standard-base Schreier-Sims table. -/
theorem isMultiplyPretransitive_iff_stepwise {n t : ℕ} (H : Subgroup (Perm (Fin n)))
    (ht : t ≤ n) :
    MulAction.IsMultiplyPretransitive H (Fin n) t ↔
      ∀ (i : ℕ) (hi : i < t) (j : Fin n), i ≤ j.val →
        ∃ x ∈ H, (∀ r : Fin n, r.val < i → x r = r) ∧ x ⟨i, lt_of_lt_of_le hi ht⟩ = j := by
  constructor
  · intro htrans i hi j hj
    let emb1 : Fin t ↪ Fin n := ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt ht⟩,
      fun _ _ h => Fin.ext (by simpa only [Fin.mk.injEq] using h)⟩
    let sw : Perm (Fin n) := Equiv.swap ⟨i, lt_of_lt_of_le hi ht⟩ j
    let emb2 : Fin t ↪ Fin n := emb1.trans sw.toEmbedding
    obtain ⟨⟨x, hx⟩, hxeq⟩ := htrans.exists_smul_eq emb1 emb2
    refine ⟨x, hx, fun r hr => ?_, ?_⟩
    · have hk := congrArg (fun f : Fin t ↪ Fin n => f ⟨r.val, lt_trans hr hi⟩) hxeq
      change x r = sw r at hk
      rw [hk]
      exact Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)
        (by simp only [ne_eq, Fin.ext_iff]; omega)
    · have hk := congrArg (fun f : Fin t ↪ Fin n => f ⟨i, hi⟩) hxeq
      change x ⟨i, lt_of_lt_of_le hi ht⟩ = sw ⟨i, lt_of_lt_of_le hi ht⟩ at hk
      rwa [Equiv.swap_apply_left] at hk
  · intro hstep
    have htoStd : ∀ (m : ℕ) (hm : m ≤ t) (f : Fin t ↪ Fin n),
        ∃ g ∈ H, ∀ k : Fin t, k.val < m → g (f k) = ⟨k.val, lt_of_lt_of_le k.isLt ht⟩ := by
      intro m
      induction m with
      | zero => exact fun _ _ => ⟨1, H.one_mem, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm f
        obtain ⟨g, hg, hfg⟩ := ih (Nat.le_of_succ_le hm) f
        have hge : m ≤ (g (f ⟨m, hm⟩)).val := by
          by_contra hlt
          have hlt' : (g (f ⟨m, hm⟩)).val < m := Nat.lt_of_not_ge hlt
          have h1 := hfg ⟨(g (f ⟨m, hm⟩)).val, lt_of_lt_of_le hlt' (Nat.le_of_succ_le hm)⟩ hlt'
          have hinj := f.injective (g.injective (h1.trans (Fin.ext rfl)))
          have hval := congrArg Fin.val hinj
          dsimp only at hval
          omega
        obtain ⟨x, hx, hfix, hxm⟩ := hstep m hm (g (f ⟨m, hm⟩)) hge
        refine ⟨x⁻¹ * g, H.mul_mem (H.inv_mem hx) hg, fun k hk => ?_⟩
        rw [Perm.mul_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hkeq
        · rw [hfg k hk']
          have hfixk := hfix ⟨k.val, lt_of_lt_of_le k.isLt ht⟩ hk'
          conv_lhs => rw [← hfixk]
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
        · have hk_eq : k = ⟨m, hm⟩ := Fin.ext hkeq
          subst hk_eq
          rw [← hxm, ← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
    refine ⟨fun f₁ f₂ => ?_⟩
    obtain ⟨g₁, hg₁, hf₁⟩ := htoStd t le_rfl f₁
    obtain ⟨g₂, hg₂, hf₂⟩ := htoStd t le_rfl f₂
    refine ⟨⟨g₂⁻¹ * g₁, H.mul_mem (H.inv_mem hg₂) hg₁⟩, ?_⟩
    refine Function.Embedding.ext fun k => ?_
    change (g₂⁻¹ * g₁) (f₁ k) = f₂ k
    rw [Perm.mul_apply, hf₁ k k.isLt, ← hf₂ k k.isLt, ← Perm.mul_apply, inv_mul_cancel,
      Perm.coe_one, id_eq]

/-- **Exact `k`-transitivity decision:** for valid `G` of degree `n`, `isKTransitive G t = true`
iff `t ≤ n` and `G.toSubgroupAt hG_deg hG` is `t`-transitive on `Fin n` (the explicit `t ≤ n`
conjunct excludes vacuous pretransitivity on empty `Fin t ↪ Fin n` when `t > n`). -/
theorem isKTransitive_eq_true_iff {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid)
    (t : ℕ) :
    isKTransitive G t = true ↔
      t ≤ n ∧ MulAction.IsMultiplyPretransitive (G.toSubgroupAt hG_deg hG) (Fin n) t := by
  have hC := complete_build ((BaseOrder.standard_deg G.deg).trans hG_deg)
    (BaseOrder.standard_valid G.deg) hG_deg hG
  have hdeg : (buildTable (BaseOrder.standard G.deg) G).deg = n := by
    rw [buildTable_deg, BaseOrder.standard_deg, hG_deg]
  rw [isKTransitive, isKTransitiveTable, hdeg, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine and_congr_right fun ht => ?_
  rw [isMultiplyPretransitive_iff_stepwise _ ht]
  simp only [List.mem_range, decide_eq_true_eq]
  exact forall_congr' fun i => forall_congr' fun hi =>
    rowSize_eq_sub_iff (hG_deg.symm ▸ hC) (lt_of_lt_of_le hi ht)

/-- **Exact transitivity-degree specification:** `d := transitivityDegree G` is the largest `d ≤ n`
such that `G.toSubgroupAt hG_deg hG` is `d`-transitive on `Fin n`. -/
theorem transitivityDegree_spec {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid) :
    MulAction.IsMultiplyPretransitive (G.toSubgroupAt hG_deg hG) (Fin n) (transitivityDegree G) ∧
      (transitivityDegree G < n →
        ¬ MulAction.IsMultiplyPretransitive (G.toSubgroupAt hG_deg hG) (Fin n)
            (transitivityDegree G + 1)) := by
  set T := buildTable (BaseOrder.standard G.deg) G with hT_def
  have hdeg : T.deg = n := by rw [hT_def, buildTable_deg, BaseOrder.standard_deg, hG_deg]
  have hd_le : transitivityDegree G ≤ n := hG_deg ▸ transitivityDegree_le G
  have hfind : ∀ i < transitivityDegree G, rowSize T i = n - i := by
    intro i hi
    unfold transitivityDegree transitivityDegreeTable at hi
    rw [← hT_def, hdeg] at hi
    cases hf : (List.range n).find? (fun k => !decide (rowSize T k = n - k)) with
    | none =>
      rw [hf, Option.getD_none] at hi
      have hnone := List.find?_eq_none.1 hf i (List.mem_range.2 hi)
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hnone
    | some d =>
      rw [hf, Option.getD_some] at hi
      have hmin := List.find?_range_eq_some.1 hf
      have hprev := hmin.2.2 i hi
      simp only [Bool.not_not, decide_eq_true_eq] at hprev
      exact hprev
  refine ⟨((isKTransitive_eq_true_iff hG_deg hG _).1 ?_).2, fun hlt hsucc => ?_⟩
  · rw [isKTransitive, isKTransitiveTable, ← hT_def, hdeg, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    exact ⟨hd_le, fun i hi => decide_eq_true (hfind i (List.mem_range.1 hi))⟩
  · have htr := (isKTransitive_eq_true_iff hG_deg hG _).2 ⟨hlt, hsucc⟩
    rw [isKTransitive, isKTransitiveTable, ← hT_def, hdeg, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at htr
    have hd_eq : rowSize T (transitivityDegree G) = n - transitivityDegree G :=
      of_decide_eq_true (htr.2 _ (List.mem_range.2 (Nat.lt_succ_self _)))
    unfold transitivityDegree transitivityDegreeTable at hlt hd_eq
    rw [← hT_def, hdeg] at hlt hd_eq
    cases hf : (List.range n).find? (fun k => !decide (rowSize T k = n - k)) with
    | none => rw [hf, Option.getD_none] at hlt; exact lt_irrefl n hlt
    | some d =>
      rw [hf, Option.getD_some] at hd_eq
      have hspec := List.find?_some hf
      simp only [hd_eq, decide_true, Bool.not_true, Bool.false_eq_true] at hspec

/-- Any non-giant valid group `G` of degree `n` satisfies `transitivityDegree G + 2 ≤ n`. -/
theorem transitivityDegree_add_two_le_of_not_giant {n : ℕ} {G : PermGroupGen} (hG_deg : G.deg = n)
    (hG : G.Valid) (hng : ¬ alternatingGroup (Fin n) ≤ G.toSubgroupAt hG_deg hG) :
    transitivityDegree G + 2 ≤ n := by
  have hd_le : transitivityDegree G ≤ n := hG_deg ▸ transitivityDegree_le G
  have htr := (transitivityDegree_spec hG_deg hG).1
  by_contra hge
  have hn2 : 2 ≤ n := by
    by_contra hn
    exact hng (by
      rw [alternatingGroup.eq_bot_of_card_le_two (by rw [Nat.card_fin]; omega)]
      exact bot_le)
  have hm1 : MulAction.IsMultiplyPretransitive (G.toSubgroupAt hG_deg hG) (Fin n) (n - 1) :=
    MulAction.isMultiplyPretransitive_of_le (n := transitivityDegree G) (by omega)
      (by rw [Nat.card_fin]; omega)
  have htop := Equiv.Perm.eq_top_of_isMultiplyPretransitive (by rwa [Nat.card_fin] :
    MulAction.IsMultiplyPretransitive (G.toSubgroupAt hG_deg hG) (Fin n) (Nat.card (Fin n) - 1))
  exact hng (htop.symm ▸ le_top)

/-- Under `TransitivityBound T`, any non-giant `G` of degree `n` has
`transitivityDegree G + 2 ≤ n` and `transitivityDegree G ≤ T n`. -/
theorem transitivityDegree_le_of_not_giant {T : ℕ → ℕ} (hT : TransitivityBound T) {n : ℕ}
    {G : PermGroupGen} (hG_deg : G.deg = n) (hG : G.Valid)
    (hng : ¬ alternatingGroup (Fin n) ≤ G.toSubgroupAt hG_deg hG) :
    transitivityDegree G + 2 ≤ n ∧ transitivityDegree G ≤ T n := by
  have hlt := transitivityDegree_add_two_le_of_not_giant hG_deg hG hng
  have hbound := hT.le_bound (Fin n) (G.toSubgroupAt hG_deg hG) (transitivityDegree G)
    (by rw [Fintype.card_fin]; omega) (transitivityDegree_spec hG_deg hG).1 hng
  exact ⟨hlt, by simpa only [Fintype.card_fin] using hbound⟩

/-- `rowSize` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_rowSize {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → SimsTable} {i : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => rowSize (T x) (i x)) encIn encUnary := by
  polytime [rowSize]

/-- `isKTransitiveTable` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isKTransitiveTable {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → SimsTable} {t : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => isKTransitiveTable (T x) (t x)) encIn encBool := by
  have hle : ComputableInPolyTime (fun x => decide (t x ≤ (T x).deg)) encIn encBool :=
    unary_le' ht (by fun_prop)
  polytime [isKTransitiveTable]

/-- `isKTransitive` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isKTransitive {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {t : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => isKTransitive (G x) (t x)) encIn encBool := by
  polytime [isKTransitive]

/-- `transitivityDegreeTable` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transitivityDegreeTable {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → SimsTable} (hT : ComputableInPolyTime T encIn encSimsTable) :
    ComputableInPolyTime (fun x => transitivityDegreeTable (T x)) encIn encUnary := by
  polytime [transitivityDegreeTable]

/-- `transitivityDegree` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transitivityDegree {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => transitivityDegree (G x)) encIn encUnary := by
  polytime [transitivityDegree]

end Cslib.Algorithms.GraphIsomorphism.Babai.Giant
