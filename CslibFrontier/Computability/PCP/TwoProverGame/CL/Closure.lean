/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.CL.Sampler
public import CslibFrontier.Probability.PMF.AnchorPair
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.UniformRelabel

/-!
# Closure properties of conditionally linear functions

This module establishes closure of presentation-based conditionally linear (CL) functions
(`Cslib.PCP.CL.CLFun`) and their question distributions (`Cslib.PCP.CL.clDist`) under the five
operations used by the `MIP* = RE` compression pipeline
([Ji, Natarajan, Vidick, Wright and Yuen, §4.1 and §5.2][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)): concatenation (`CLFun.concat`,
`IsCLFun.concat`, Lemma 4.3), direct sum (`CLFun.directSum`, `CLFun.prodDirectSum`,
`clDist_prodDirectSum`), two-level anchoring (`CLFun.anchor`, `decodeAnchor`,
`clDist_anchor_eq_anchorPair`, matching `Cslib.Probability.PMF.anchorPair` at rate `1 / 2`),
marginalization (`CLFun.marginalize`), and restriction (`CLFun.restrictPrefix`,
`CLFun.conditionOnPrefix`).

## Main definitions

* `Cslib.PCP.CL.CLFun.zeroLike`, `Cslib.PCP.CL.RegLinear.mapEmb`,
  `Cslib.PCP.CL.CLFun.mapEmb`, `Cslib.PCP.CL.CLFun.embedLeft`, `Cslib.PCP.CL.CLFun.embedRight`:
  partition-preserving zeroing and coordinate-embedding transport.
* `Cslib.PCP.CL.CLFun.concat`, `Cslib.PCP.CL.CLFun.directSum`, `Cslib.PCP.CL.CLFun.prodDirectSum`:
  concatenation and same-ambient / disjoint-index direct sums.
* `Cslib.PCP.CL.Player.other`, `Cslib.PCP.CL.anchorPos`, `Cslib.PCP.CL.anchorIdx`,
  `Cslib.PCP.CL.CLFun.anchor`, `Cslib.PCP.CL.decodeAnchor`: two-level independent anchoring on
  `Fin (2 + s) → ZMod 2`.
* `Cslib.PCP.CL.CLFun.marginalize`, `Cslib.PCP.CL.CLFun.restrictPrefix`,
  `Cslib.PCP.CL.CLFun.conditionOnPrefix`: marginalization and prefix / conditioning restrictions.

## Main results

* `Cslib.PCP.CL.CLFun.SupportedOn.eval_concat`, `Cslib.PCP.CL.IsCLFun.concat`: JNVWY2020
  Lemma 4.3 concatenation closure.
* `Cslib.PCP.CL.CLFun.SupportedOn.eval_directSum`, `Cslib.PCP.CL.clDist_prodDirectSum`:
  direct-sum evaluation and independent product distribution.
* `Cslib.PCP.CL.decodeAnchor_injOn_support`, `Cslib.PCP.CL.clDist_anchor_eq_anchorPair`: exact
  distributional bridge to `Cslib.Probability.PMF.anchorPair`.
* `Cslib.PCP.CL.CLFun.eval_marginalize`,
  `Cslib.PCP.CL.CLFun.SupportedOn.factorOfPrefix_marginalize_eval_truncate`,
  `Cslib.PCP.CL.CLFun.SupportedOn.eval_eq_truncate_add_restrictPrefix`,
  `Cslib.PCP.CL.CLFun.SupportedOn.eval_conditionOnPrefix_eq_restrictPrefix`: marginalization and
  restriction decompositions.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §4.1 (Lemma 4.3) and §5.2.
* Architectural design of CL closure combinators informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; reference only, no code copied).
* Direct `CslibFrontier` dependency authored by Christian Reitwiessner
  (`Probability/PMF/AnchorPair`) in `https://github.com/cslib-community/cslib-frontier` (commit
  `01a5bc9c1a33869a895df29b7fa39e61270773a5`, Apache-2.0).
-/

public section

namespace Cslib.PCP.CL

open Cslib.BitString Cslib.Probability
open scoped unitInterval

universe u v w

/-! ## Zeroing, zero-input evaluation, and coordinate embeddings -/

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

/-- Every CL presentation maps the zero vector to `0`. -/
@[simp, scoped grind =]
theorem eval_zero_input (P : CLFun F ι ℓ) : P.eval 0 = 0 := by
  induction P with | zero => rfl | cons S L₁ next ih => simp [ih]

/-- Replace all stage linear maps in `P` with `0` while keeping the exact level `ℓ` and the
factor-subspace tree along the zero branch. -/
@[expose] def zeroLike : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι ℓ
  | _, zero => zero
  | _, cons S _ next => cons S 0 fun _ => (next 0).zeroLike

/-- `zeroLike` on `CLFun.zero`. -/
@[simp, scoped grind =]
theorem zeroLike_zero : (zero : CLFun F ι 0).zeroLike = zero := rfl

/-- `zeroLike` on `CLFun.cons`. -/
@[simp, scoped grind =]
theorem zeroLike_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).zeroLike = cons S 0 fun _ => (next 0).zeroLike := rfl

/-- `P.zeroLike` evaluates identically to `0`. -/
@[simp, scoped grind =]
theorem eval_zeroLike (P : CLFun F ι ℓ) (x : ι → F) : P.zeroLike.eval x = 0 := by
  induction P generalizing x with | zero => rfl | cons S L₁ next ih => simp [ih]

/-- Every truncation of `P.zeroLike` evaluates identically to `0`. -/
@[simp, scoped grind =]
theorem eval_truncate_zeroLike (P : CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (P.zeroLike.truncate k).eval x = 0 := by
  induction k generalizing ℓ P x with
  | zero => simp
  | succ k ih => cases P with | zero => simp | cons S L₁ next => simp [ih]

/-- `zeroLike` preserves `SupportedOn T`. -/
theorem SupportedOn.zeroLike {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) :
    P.zeroLike.SupportedOn T := by
  induction P generalizing T with
  | zero => trivial
  | cons S L₁ next ih => exact ⟨hP.1, fun _ => ih 0 (hP.2 0)⟩

/-- `zeroLike` preserves `ExactlyOn T`. -/
theorem ExactlyOn.zeroLike {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) :
    P.zeroLike.ExactlyOn T := by
  induction P generalizing T with
  | zero => exact hP
  | cons S L₁ next ih => exact ⟨hP.1, fun _ => ih 0 (hP.2 0)⟩

/-- `factorOfPrefix` of `P.zeroLike` follows the zero prefix branch of `P`. -/
@[simp, scoped grind =]
theorem factorOfPrefix_zeroLike (P : CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    P.zeroLike.factorOfPrefix k u = P.factorOfPrefix k 0 := by
  induction P generalizing k u with
  | zero => rfl
  | cons S L₁ next ih => cases k with | zero => rfl | succ k => simp [ih]

/-- `mapOfPrefix` of `P.zeroLike` is identically `0`. -/
@[simp, scoped grind =]
theorem mapOfPrefix_zeroLike (P : CLFun F ι ℓ) (k : ℕ) (u y : ι → F) :
    P.zeroLike.mapOfPrefix k u y = 0 := by
  induction P generalizing k u y with
  | zero => rfl
  | cons S L₁ next ih => cases k with | zero => rfl | succ k => simp [ih]

private theorem regProj_sdiff_regComplProj_regProj (T S : Finset ι) (u : ι → F) :
    regProj (T \ S) (regComplProj S (regProj T u)) = regProj (T \ S) (regComplProj S u) := by
  ext i
  by_cases hi : i ∈ T \ S
  · have ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
    simp only [regProj_apply, regComplProj_apply, hi, hiT, hiS, ↓reduceIte]
  · simp [hi]

/-- `factorOfPrefix` depends only on coordinates in the support `T`. -/
theorem SupportedOn.factorOfPrefix_regProj {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (u : ι → F) : P.factorOfPrefix k (regProj T u) = P.factorOfPrefix k u := by
  induction P generalizing T k u with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [factorOfPrefix_cons_succ, regProj_regProj_of_subset hP.1]
      rw [← ih (regProj S u) (hP.2 _) k (regComplProj S (regProj T u)),
        ← ih (regProj S u) (hP.2 _) k (regComplProj S u), regProj_sdiff_regComplProj_regProj]

/-- `mapOfPrefix` depends only on coordinates of the prefix `u` in the support `T`. -/
theorem SupportedOn.mapOfPrefix_regProj {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (k : ℕ) (u y : ι → F) : P.mapOfPrefix k (regProj T u) y = P.mapOfPrefix k u y := by
  induction P generalizing T k u y with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [mapOfPrefix_cons_succ]
      rw [regProj_regProj_of_subset hP.1,
        ← ih (regProj S u) (hP.2 _) k (regComplProj S (regProj T u)) y,
        ← ih (regProj S u) (hP.2 _) k (regComplProj S u) y, regProj_sdiff_regComplProj_regProj]

end CLFun

section Embedding

variable {F : Type u} [Semiring F] {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₂]

private def pushOn (e : ι₁ ↪ ι₂) (S : Finset ι₁) (x : ι₁ → F) : ι₂ → F :=
  fun j => ∑ i ∈ S, if e i = j then x i else 0

private theorem pushOn_apply_emb [DecidableEq ι₁] (e : ι₁ ↪ ι₂) (S : Finset ι₁) (x : ι₁ → F)
    (i : ι₁) : pushOn e S x (e i) = if i ∈ S then x i else 0 := by
  unfold pushOn
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single i (fun _ _ h => by simp [e.injective.ne h])
      (fun h => absurd hi h)]
    simp
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun i' hi' => by
      simp [e.injective.ne (fun h : i' = i => hi (h ▸ hi'))]

private theorem pushOn_apply_of_not_mem (e : ι₁ ↪ ι₂) (S : Finset ι₁) (x : ι₁ → F) {j : ι₂}
    (hj : j ∉ S.map e) : pushOn e S x j = 0 :=
  Finset.sum_eq_zero fun i hi => by
    simp [show e i ≠ j from fun h => hj (Finset.mem_map.mpr ⟨i, hi, h⟩)]

private theorem regProj_pushOn (e : ι₁ ↪ ι₂) (S : Finset ι₁) (x : ι₁ → F) :
    regProj (S.map e) (pushOn e S x) = pushOn e S x := by
  ext j
  by_cases hj : j ∈ S.map e <;> simp [hj, pushOn_apply_of_not_mem e S x]

variable [DecidableEq ι₁]

/-- Transport a register linear map `L : RegLinear F S` forward along `e : ι₁ ↪ ι₂` to a register
linear map on `S.map e`. -/
def RegLinear.mapEmb (e : ι₁ ↪ ι₂) {S : Finset ι₁} (L : RegLinear F S) :
    RegLinear F (S.map e) where
  toLinearMap :=
    { toFun := fun x => pushOn e S (L (x ∘ e))
      map_add' := fun x y => by
        ext j
        have hcomp : (x + y) ∘ e = x ∘ e + y ∘ e := rfl
        simp only [pushOn, hcomp, RegLinear.map_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      map_smul' := fun c x => by
        ext j
        have hcomp : (c • x) ∘ e = c • (x ∘ e) := rfl
        simp only [pushOn, hcomp, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp }
  reads_only := fun x => by
    have hproj : (regProj (S.map e) x) ∘ e = regProj S (x ∘ e) := funext fun i => by simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hproj, L.reads_only]
  writes_only := fun x => regProj_pushOn e S (L (x ∘ e))

/-- Pulling back `L.mapEmb e x` along `e` recovers `L (x ∘ e)`. -/
@[simp, scoped grind =]
theorem RegLinear.mapEmb_apply_emb (e : ι₁ ↪ ι₂) {S : Finset ι₁} (L : RegLinear F S)
    (x : ι₂ → F) (i : ι₁) : L.mapEmb e x (e i) = L (x ∘ e) i := by
  change pushOn e S (L (x ∘ e)) (e i) = L (x ∘ e) i
  rw [pushOn_apply_emb]
  by_cases hi : i ∈ S <;> simp [hi, L.apply_of_not_mem]

/-- `L.mapEmb e x` vanishes at coordinates outside the range of `e`. -/
theorem RegLinear.mapEmb_apply_of_forall_ne (e : ι₁ ↪ ι₂) {S : Finset ι₁} (L : RegLinear F S)
    (x : ι₂ → F) {j : ι₂} (hj : ∀ i, e i ≠ j) : L.mapEmb e x j = 0 :=
  pushOn_apply_of_not_mem e S _ (by simp [hj])

/-- Transport a CL presentation forward along an index embedding `e : ι₁ ↪ ι₂`. -/
@[expose] def CLFun.mapEmb (e : ι₁ ↪ ι₂) : {ℓ : ℕ} → CLFun F ι₁ ℓ → CLFun F ι₂ ℓ
  | _, .zero => .zero
  | _, .cons S L₁ next => .cons (S.map e) (L₁.mapEmb e) fun v => (next (v ∘ e)).mapEmb e

/-- `mapEmb` preserves `SupportedOn`. -/
theorem CLFun.SupportedOn.mapEmb {ℓ : ℕ} {P : CLFun F ι₁ ℓ} {T : Finset ι₁}
    (hP : P.SupportedOn T) (e : ι₁ ↪ ι₂) : (P.mapEmb e).SupportedOn (T.map e) := by
  induction P generalizing T with
  | zero => trivial
  | cons S L₁ next ih =>
    refine ⟨Finset.map_subset_map.mpr hP.1, fun v => ?_⟩
    rw [← Finset.map_sdiff]
    exact ih (v ∘ e) (hP.2 _)

/-- `mapEmb` preserves `ExactlyOn`. -/
theorem CLFun.ExactlyOn.mapEmb {ℓ : ℕ} {P : CLFun F ι₁ ℓ} {T : Finset ι₁}
    (hP : P.ExactlyOn T) (e : ι₁ ↪ ι₂) : (P.mapEmb e).ExactlyOn (T.map e) := by
  induction P generalizing T with
  | zero => simp [CLFun.mapEmb, show T = ∅ from hP]
  | cons S L₁ next ih =>
    refine ⟨Finset.map_subset_map.mpr hP.1, fun v => ?_⟩
    rw [← Finset.map_sdiff]
    exact ih (v ∘ e) (hP.2 _)

private theorem regProj_mapEmb_comp (e : ι₁ ↪ ι₂) (S : Finset ι₁) (u : ι₂ → F) :
    (regProj (S.map e) u) ∘ e = regProj S (u ∘ e) := funext fun i => by simp

private theorem regComplProj_mapEmb_comp (e : ι₁ ↪ ι₂) (S : Finset ι₁) (u : ι₂ → F) :
    (regComplProj (S.map e) u) ∘ e = regComplProj S (u ∘ e) := funext fun i => by simp

/-- `truncate` commutes with `mapEmb` at evaluation level on coordinates in the image of `e`. -/
theorem CLFun.eval_truncate_mapEmb_emb {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (k : ℕ)
    (x : ι₂ → F) (i : ι₁) :
    ((P.mapEmb e).truncate k).eval x (e i) = (P.truncate k).eval (x ∘ e) i := by
  induction k generalizing ℓ P x with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero =>
      change ((CLFun.zero : CLFun F ι₂ 0).truncate (k + 1)).eval x (e i) = _
      simp
    | cons S L₁ next =>
      have hL : (L₁.mapEmb e x) ∘ e = L₁ (x ∘ e) := funext fun j => L₁.mapEmb_apply_emb e x j
      simp only [CLFun.mapEmb, CLFun.truncate_succ_cons, CLFun.eval_cons, Pi.add_apply,
        L₁.mapEmb_apply_emb, hL]
      rw [ih _ (regComplProj (S.map e) x), regComplProj_mapEmb_comp]

/-- `truncate` of `P.mapEmb e` vanishes outside the range of `e`. -/
theorem CLFun.eval_truncate_mapEmb_of_forall_ne {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (k : ℕ)
    (x : ι₂ → F) {j : ι₂} (hj : ∀ i, e i ≠ j) :
    ((P.mapEmb e).truncate k).eval x j = 0 := by
  induction k generalizing ℓ P x with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero =>
      change ((CLFun.zero : CLFun F ι₂ 0).truncate (k + 1)).eval x j = 0
      simp
    | cons S L₁ next =>
      simp only [CLFun.mapEmb, CLFun.truncate_succ_cons, CLFun.eval_cons, Pi.add_apply,
        L₁.mapEmb_apply_of_forall_ne e x hj, zero_add]
      exact ih _ _

/-- Evaluating `P.mapEmb e` at `e i` equals `P.eval (x ∘ e) i`. -/
@[simp, scoped grind =]
theorem CLFun.eval_mapEmb_emb {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (x : ι₂ → F) (i : ι₁) :
    (P.mapEmb e).eval x (e i) = P.eval (x ∘ e) i := by
  simpa only [CLFun.truncate_self] using P.eval_truncate_mapEmb_emb e ℓ x i

/-- Evaluating `P.mapEmb e` outside the range of `e` yields `0`. -/
theorem CLFun.eval_mapEmb_of_forall_ne {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (x : ι₂ → F)
    {j : ι₂} (hj : ∀ i, e i ≠ j) : (P.mapEmb e).eval x j = 0 := by
  simpa only [CLFun.truncate_self] using P.eval_truncate_mapEmb_of_forall_ne e ℓ x hj

/-- `factorOfPrefix` of `P.mapEmb e` is the image of `P.factorOfPrefix k (u ∘ e)` under `e`. -/
@[simp, scoped grind =]
theorem CLFun.factorOfPrefix_mapEmb {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (k : ℕ)
    (u : ι₂ → F) :
    (P.mapEmb e).factorOfPrefix k u = (P.factorOfPrefix k (u ∘ e)).map e := by
  induction P generalizing k u with
  | zero => simp [CLFun.mapEmb]
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [CLFun.mapEmb, CLFun.factorOfPrefix_cons_succ, regProj_mapEmb_comp, ih,
        regComplProj_mapEmb_comp]

/-- `mapOfPrefix` of `P.mapEmb e` evaluated at `e i` equals `P.mapOfPrefix k (u ∘ e) (y ∘ e) i`. -/
@[simp, scoped grind =]
theorem CLFun.mapOfPrefix_mapEmb_emb {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (k : ℕ)
    (u y : ι₂ → F) (i : ι₁) :
    (P.mapEmb e).mapOfPrefix k u y (e i) = P.mapOfPrefix k (u ∘ e) (y ∘ e) i := by
  induction P generalizing k u with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with
    | zero => exact L₁.mapEmb_apply_emb e y i
    | succ k =>
      simp only [CLFun.mapEmb, CLFun.mapOfPrefix_cons_succ]
      rw [regProj_mapEmb_comp, ih, regComplProj_mapEmb_comp]

/-- `mapOfPrefix` of `P.mapEmb e` vanishes outside the range of `e`. -/
theorem CLFun.mapOfPrefix_mapEmb_of_forall_ne {ℓ : ℕ} (e : ι₁ ↪ ι₂) (P : CLFun F ι₁ ℓ) (k : ℕ)
    (u y : ι₂ → F) {j : ι₂} (hj : ∀ i, e i ≠ j) :
    (P.mapEmb e).mapOfPrefix k u y j = 0 := by
  induction P generalizing k u with
  | zero => rfl
  | cons S L₁ next ih =>
    cases k with | zero => exact L₁.mapEmb_apply_of_forall_ne e y hj | succ k => exact ih _ k _

/-- Embed a CL presentation on `Fin s₁` into the left `s₁` coordinates of `Fin (s₁ + s₂)`. -/
@[expose] def CLFun.embedLeft {s₁ ℓ : ℕ} (s₂ : ℕ) (P : CLFun F (Fin s₁) ℓ) :
    CLFun F (Fin (s₁ + s₂)) ℓ :=
  P.mapEmb (Fin.castAddEmb s₂)

/-- Embed a CL presentation on `Fin s₂` into the right `s₂` coordinates of `Fin (s₁ + s₂)`. -/
@[expose] def CLFun.embedRight {s₂ ℓ : ℕ} (s₁ : ℕ) (P : CLFun F (Fin s₂) ℓ) :
    CLFun F (Fin (s₁ + s₂)) ℓ :=
  P.mapEmb (Fin.natAddEmb s₁)

end Embedding

/-! ## 1. Concatenation (JNVWY2020, Lemma 4.3) -/

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι]

/-- Sequentially concatenate a `k`-level CL presentation `P` with an `ℓ`-level family `Q` depending
on the full output of `P`, producing an `(ℓ + k)`-level presentation without index casts. -/
@[expose] def concat : {k ℓ : ℕ} → CLFun F ι k → ((ι → F) → CLFun F ι ℓ) → CLFun F ι (ℓ + k)
  | 0, _, zero, Q => Q 0
  | _ + 1, _, cons S L₁ next, Q =>
      cons S L₁ fun v => (next v).concat fun w => Q (v + w)

/-- Concatenation with `CLFun.zero`. -/
@[simp, scoped grind =]
theorem concat_zero {ℓ : ℕ} (Q : (ι → F) → CLFun F ι ℓ) :
    (zero : CLFun F ι 0).concat Q = Q 0 := rfl

/-- Concatenation with `CLFun.cons`. -/
@[simp, scoped grind =]
theorem concat_cons {k ℓ : ℕ} {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι k) (Q : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).concat Q = cons S L₁ fun v => (next v).concat fun w => Q (v + w) := rfl

private theorem union_sdiff_of_subset_left {S T₁ T₂ : Finset ι} (hS : S ⊆ T₁)
    (hdisj : Disjoint T₁ T₂) : (T₁ ∪ T₂) \ S = (T₁ \ S) ∪ T₂ := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨h, hiS⟩ => h.imp (fun h1 => ⟨h1, hiS⟩) id, ?_⟩
  rintro (⟨h1, hiS⟩ | h2)
  · exact ⟨Or.inl h1, hiS⟩
  · exact ⟨Or.inr h2, fun hiS => Finset.disjoint_left.mp hdisj (hS hiS) h2⟩

/-- Concatenation preserves `SupportedOn` on disjoint register subspaces `T₁` and `T₂`. -/
theorem SupportedOn.concat {k ℓ : ℕ} {P : CLFun F ι k} {Q : (ι → F) → CLFun F ι ℓ}
    {T₁ T₂ : Finset ι} (hP : P.SupportedOn T₁) (hdisj : Disjoint T₁ T₂)
    (hQ : ∀ u, (Q u).SupportedOn T₂) : (P.concat Q).SupportedOn (T₁ ∪ T₂) := by
  induction P generalizing T₁ Q with
  | zero => exact (hQ 0).mono Finset.subset_union_right
  | cons S L₁ next ih =>
    refine ⟨hP.1.trans Finset.subset_union_left, fun v => ?_⟩
    rw [union_sdiff_of_subset_left hP.1 hdisj]
    exact ih v (hP.2 v) (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) fun w =>
      hQ (v + w)

/-- Concatenation preserves `ExactlyOn` on disjoint register subspaces `T₁` and `T₂`. -/
theorem ExactlyOn.concat {k ℓ : ℕ} {P : CLFun F ι k} {Q : (ι → F) → CLFun F ι ℓ}
    {T₁ T₂ : Finset ι} (hP : P.ExactlyOn T₁) (hdisj : Disjoint T₁ T₂)
    (hQ : ∀ u, (Q u).ExactlyOn T₂) : (P.concat Q).ExactlyOn (T₁ ∪ T₂) := by
  induction P generalizing T₁ Q with
  | zero => simpa [show T₁ = ∅ from hP] using hQ 0
  | cons S L₁ next ih =>
    refine ⟨hP.1.trans Finset.subset_union_left, fun v => ?_⟩
    rw [union_sdiff_of_subset_left hP.1 hdisj]
    exact ih v (hP.2 v) (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) fun w =>
      hQ (v + w)

/-- Evaluating `P.concat Q` on disjoint register subspaces `T₁` and `T₂` gives
`P.eval x + (Q (P.eval x)).eval x` (JNVWY2020, Lemma 4.3). -/
theorem SupportedOn.eval_concat {k ℓ : ℕ} {P : CLFun F ι k} {Q : (ι → F) → CLFun F ι ℓ}
    {T₁ T₂ : Finset ι} (hP : P.SupportedOn T₁) (hdisj : Disjoint T₁ T₂)
    (hQ : ∀ u, (Q u).SupportedOn T₂) (x : ι → F) :
    (P.concat Q).eval x = P.eval x + (Q (P.eval x)).eval x := by
  induction P generalizing T₁ Q x with
  | zero => simp
  | cons S L₁ next ih =>
    have hdisjS : Disjoint S T₂ := Finset.disjoint_of_subset_left hP.1 hdisj
    simp only [concat_cons, eval_cons]
    rw [ih (L₁ x) (hP.2 (L₁ x)) (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj)
      (fun w => hQ (L₁ x + w)) (regComplProj S x), add_assoc]
    congr 2
    rw [← (hQ _).eval_reads_only (regComplProj S x), regProj_regComplProj,
      Finset.sdiff_eq_self_of_disjoint hdisjS.symm, (hQ _).eval_reads_only]

end CLFun

/-- **JNVWY2020 Lemma 4.3 (extensional concatenation closure):** if `f₁` is a `k`-level CL function
on `T₁` and `f₂ u` is an `ℓ`-level CL function on a disjoint subspace `T₂` for every `u`, then
`x ↦ f₁ x + f₂ (f₁ x) x` is an `(ℓ + k)`-level CL function on `T₁ ∪ T₂`. -/
theorem IsCLFun.concat {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {k ℓ : ℕ}
    {T₁ T₂ : Finset ι} {f₁ : (ι → F) → (ι → F)} {f₂ : (ι → F) → (ι → F) → (ι → F)}
    (hf₁ : IsCLFun k T₁ f₁) (hdisj : Disjoint T₁ T₂) (hf₂ : ∀ u, IsCLFun ℓ T₂ (f₂ u)) :
    IsCLFun (ℓ + k) (T₁ ∪ T₂) (fun x => f₁ x + f₂ (f₁ x) x) := by
  obtain ⟨P, hP, hPeval⟩ := hf₁
  choose Q hQ hQeval using hf₂
  refine ⟨P.concat Q, hP.concat hdisj hQ, fun x => ?_⟩
  rw [hP.eval_concat hdisj hQ x, hPeval x, hQeval]

/-! ## 2. Direct sum (`CLFun.directSum`, `CLFun.prodDirectSum`, `clDist_prodDirectSum`) -/

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

/-- Same-ambient direct sum of two `ℓ`-level CL presentations: stage `k` acts on `S₁ ∪ S₂` by
`L₁.directSum L₂` and feeds the `S₁`- and `S₂`-projections to the respective continuations. -/
@[expose] def directSum : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι ℓ → CLFun F ι ℓ
  | 0, zero, zero => zero
  | _ + 1, cons S₁ L₁ next₁, cons S₂ L₂ next₂ =>
      cons (S₁ ∪ S₂) (L₁.directSum L₂) fun v =>
        (next₁ (regProj S₁ v)).directSum (next₂ (regProj S₂ v))

private theorem union_sdiff_union_of_disjoint {S₁ S₂ T₁ T₂ : Finset ι}
    (hS₁ : S₁ ⊆ T₁) (hS₂ : S₂ ⊆ T₂) (hdisj : Disjoint T₁ T₂) :
    (T₁ ∪ T₂) \ (S₁ ∪ S₂) = (T₁ \ S₁) ∪ (T₂ \ S₂) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  refine ⟨fun ⟨h, hi₁, hi₂⟩ => h.imp (fun h1 => ⟨h1, hi₁⟩) (fun h2 => ⟨h2, hi₂⟩), ?_⟩
  rintro (⟨h1, hi₁⟩ | ⟨h2, hi₂⟩)
  · exact ⟨Or.inl h1, hi₁, fun hi₂ => Finset.disjoint_left.mp hdisj h1 (hS₂ hi₂)⟩
  · exact ⟨Or.inr h2, fun hi₁ => Finset.disjoint_left.mp hdisj (hS₁ hi₁) h2, hi₂⟩

/-- `directSum` preserves `SupportedOn` on disjoint register subspaces `T₁` and `T₂`. -/
theorem SupportedOn.directSum {P Q : CLFun F ι ℓ} {T₁ T₂ : Finset ι}
    (hP : P.SupportedOn T₁) (hQ : Q.SupportedOn T₂) (hdisj : Disjoint T₁ T₂) :
    (P.directSum Q).SupportedOn (T₁ ∪ T₂) := by
  induction P generalizing T₁ T₂ with
  | zero => cases Q with | zero => trivial
  | cons S₁ L₁ next₁ ih =>
    cases Q with
    | cons S₂ L₂ next₂ =>
      refine ⟨Finset.union_subset_union hP.1 hQ.1, fun v => ?_⟩
      rw [union_sdiff_union_of_disjoint hP.1 hQ.1 hdisj]
      exact ih (regProj S₁ v) (hP.2 _) (hQ.2 _) (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset)

/-- `directSum` preserves `ExactlyOn` on disjoint register subspaces `T₁` and `T₂`. -/
theorem ExactlyOn.directSum {P Q : CLFun F ι ℓ} {T₁ T₂ : Finset ι}
    (hP : P.ExactlyOn T₁) (hQ : Q.ExactlyOn T₂) (hdisj : Disjoint T₁ T₂) :
    (P.directSum Q).ExactlyOn (T₁ ∪ T₂) := by
  induction P generalizing T₁ T₂ with
  | zero => cases Q with | zero => simp [CLFun.directSum, show T₁ = ∅ from hP, show T₂ = ∅ from hQ]
  | cons S₁ L₁ next₁ ih =>
    cases Q with
    | cons S₂ L₂ next₂ =>
      refine ⟨Finset.union_subset_union hP.1 hQ.1, fun v => ?_⟩
      rw [union_sdiff_union_of_disjoint hP.1 hQ.1 hdisj]
      exact ih (regProj S₁ v) (hP.2 _) (hQ.2 _) (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset)

private theorem regProj_sdiff_regComplProj_union {S₁ S₂ T₁ : Finset ι}
    (hdisj : Disjoint T₁ S₂) (x : ι → F) :
    regProj (T₁ \ S₁) (regComplProj (S₁ ∪ S₂) x) = regProj (T₁ \ S₁) (regComplProj S₁ x) := by
  ext i
  by_cases hi : i ∈ T₁ \ S₁
  · have ⟨hiT₁, hiS₁⟩ := Finset.mem_sdiff.mp hi
    simp [hi, hiS₁, Finset.disjoint_left.mp hdisj hiT₁]
  · simp [hi]

private theorem eq_of_regProj_eq {α : Type*} {T : Finset ι} {f : (ι → F) → α}
    (hf : ∀ x, f (regProj T x) = f x) {x y : ι → F} (h : regProj T x = regProj T y) :
    f x = f y := by
  rw [← hf x, h, hf y]

/-- Marginals of `P.directSum Q` split additively as
`(P.truncate k).eval x + (Q.truncate k).eval x`. -/
theorem SupportedOn.eval_truncate_directSum {P Q : CLFun F ι ℓ} {T₁ T₂ : Finset ι}
    (hP : P.SupportedOn T₁) (hQ : Q.SupportedOn T₂) (hdisj : Disjoint T₁ T₂) (k : ℕ) (x : ι → F) :
    ((P.directSum Q).truncate k).eval x = (P.truncate k).eval x + (Q.truncate k).eval x := by
  induction k generalizing ℓ P Q T₁ T₂ x with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero => cases Q with | zero => simp [CLFun.directSum]
    | cons S₁ L₁ next₁ =>
      cases Q with
      | cons S₂ L₂ next₂ =>
        have h1 := eq_of_regProj_eq ((hP.2 (L₁ x)).truncate k).eval_reads_only
          (regProj_sdiff_regComplProj_union (Finset.disjoint_of_subset_right hQ.1 hdisj) x)
        have h2 := eq_of_regProj_eq ((hQ.2 (L₂ x)).truncate k).eval_reads_only
          (Finset.union_comm S₁ S₂ ▸
            regProj_sdiff_regComplProj_union (Finset.disjoint_of_subset_right hP.1 hdisj.symm) x)
        simp only [CLFun.directSum, truncate_succ_cons, eval_cons]
        rw [L₁.regProj_left_directSum L₂ (hdisj.mono hP.1 hQ.1) x,
          L₁.regProj_right_directSum L₂ (hdisj.mono hP.1 hQ.1) x, RegLinear.directSum_apply,
          ih (hP.2 _) (hQ.2 _) (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset), h1, h2]
        abel

/-- Evaluation of `P.directSum Q` on disjoint register subspaces equals `P.eval x + Q.eval x`. -/
theorem SupportedOn.eval_directSum {P Q : CLFun F ι ℓ} {T₁ T₂ : Finset ι}
    (hP : P.SupportedOn T₁) (hQ : Q.SupportedOn T₂) (hdisj : Disjoint T₁ T₂) (x : ι → F) :
    (P.directSum Q).eval x = P.eval x + Q.eval x := by
  simpa only [truncate_self] using hP.eval_truncate_directSum hQ hdisj ℓ x

/-- Stage factor subspaces of `P.directSum Q` are the union of the component factor subspaces. -/
theorem SupportedOn.factorOfPrefix_directSum {P Q : CLFun F ι ℓ} {T₁ T₂ : Finset ι}
    (hP : P.SupportedOn T₁) (hQ : Q.SupportedOn T₂) (hdisj : Disjoint T₁ T₂) (k : ℕ) (u : ι → F) :
    (P.directSum Q).factorOfPrefix k u = P.factorOfPrefix k u ∪ Q.factorOfPrefix k u := by
  induction P generalizing T₁ T₂ k u with
  | zero => cases Q with | zero => simp [CLFun.directSum]
  | cons S₁ L₁ next₁ ih =>
    cases Q with
    | cons S₂ L₂ next₂ =>
      cases k with
      | zero => rfl
      | succ k =>
        have h1 := eq_of_regProj_eq (fun z => (hP.2 (regProj S₁ u)).factorOfPrefix_regProj k z)
          (regProj_sdiff_regComplProj_union (Finset.disjoint_of_subset_right hQ.1 hdisj) u)
        have h2 := eq_of_regProj_eq (fun z => (hQ.2 (regProj S₂ u)).factorOfPrefix_regProj k z)
          (Finset.union_comm S₁ S₂ ▸
            regProj_sdiff_regComplProj_union (Finset.disjoint_of_subset_right hP.1 hdisj.symm) u)
        simp only [CLFun.directSum, factorOfPrefix_cons_succ,
          regProj_regProj_of_subset Finset.subset_union_left,
          regProj_regProj_of_subset Finset.subset_union_right]
        rw [ih (regProj S₁ u) (hP.2 _) (hQ.2 _)
          (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset), h1, h2]

/-- Stage linear maps of `P.directSum Q` split additively as the sum of the component stage maps. -/
theorem SupportedOn.mapOfPrefix_directSum {P Q : CLFun F ι ℓ} {T₁ T₂ : Finset ι}
    (hP : P.SupportedOn T₁) (hQ : Q.SupportedOn T₂) (hdisj : Disjoint T₁ T₂) (k : ℕ)
    (u y : ι → F) :
    (P.directSum Q).mapOfPrefix k u y = P.mapOfPrefix k u y + Q.mapOfPrefix k u y := by
  induction P generalizing T₁ T₂ k u with
  | zero => cases Q with | zero => simp [CLFun.directSum]
  | cons S₁ L₁ next₁ ih =>
    cases Q with
    | cons S₂ L₂ next₂ =>
      cases k with
      | zero => rfl
      | succ k =>
        have h1 := eq_of_regProj_eq (f := fun z => (next₁ (regProj S₁ u)).mapOfPrefix k z y)
          (fun z => (hP.2 (regProj S₁ u)).mapOfPrefix_regProj k z y)
          (regProj_sdiff_regComplProj_union (Finset.disjoint_of_subset_right hQ.1 hdisj) u)
        have h2 := eq_of_regProj_eq (f := fun z => (next₂ (regProj S₂ u)).mapOfPrefix k z y)
          (fun z => (hQ.2 (regProj S₂ u)).mapOfPrefix_regProj k z y)
          (Finset.union_comm S₁ S₂ ▸
            regProj_sdiff_regComplProj_union (Finset.disjoint_of_subset_right hP.1 hdisj.symm) u)
        rw [CLFun.directSum, mapOfPrefix_cons_succ, mapOfPrefix_cons_succ, mapOfPrefix_cons_succ,
          regProj_regProj_of_subset Finset.subset_union_left,
          regProj_regProj_of_subset Finset.subset_union_right,
          ih (regProj S₁ u) (hP.2 _) (hQ.2 _)
            (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset), h1, h2]

/-- Disjoint-index direct sum of `P : CLFun F (Fin s₁) ℓ` and `Q : CLFun F (Fin s₂) ℓ` on
`Fin (s₁ + s₂)`. -/
@[expose] def prodDirectSum {s₁ s₂ ℓ : ℕ} (P : CLFun F (Fin s₁) ℓ) (Q : CLFun F (Fin s₂) ℓ) :
    CLFun F (Fin (s₁ + s₂)) ℓ :=
  (P.embedLeft s₂).directSum (Q.embedRight s₁)

private theorem natAddEmb_ne_castAdd {s₁ s₂ : ℕ} (i : Fin s₁) (j : Fin s₂) :
    Fin.natAddEmb s₁ j ≠ Fin.castAddEmb s₂ i := fun h => by
  have hv : s₁ + j.val = i.val := congrArg Fin.val h
  exact Nat.not_lt.mpr (Nat.le_add_right s₁ j.val) (hv ▸ i.isLt)

private theorem disjoint_map_castAdd_natAdd (s₁ s₂ : ℕ) :
    Disjoint (Finset.univ.map (Fin.castAddEmb s₂)) (Finset.univ.map (Fin.natAddEmb s₁)) := by
  rw [Finset.disjoint_left]
  intro _ h1 h2
  obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨i₂, -, heq⟩ := Finset.mem_map.mp h2
  exact natAddEmb_ne_castAdd i₁ i₂ heq

private theorem union_map_castAdd_natAdd (s₁ s₂ : ℕ) :
    Finset.univ.map (Fin.castAddEmb s₂) ∪ Finset.univ.map (Fin.natAddEmb s₁) =
      (Finset.univ : Finset (Fin (s₁ + s₂))) := by
  ext j
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
  by_cases hj : j.val < s₁
  · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.val - s₁, by omega⟩,
      Fin.ext (by simp [Nat.add_sub_of_le (Nat.le_of_not_lt hj)])⟩

/-- `prodDirectSum` preserves `ExactlyOn Finset.univ`. -/
theorem ExactlyOn.prodDirectSum {s₁ s₂ ℓ : ℕ} {P : CLFun F (Fin s₁) ℓ} {Q : CLFun F (Fin s₂) ℓ}
    (hP : P.ExactlyOn Finset.univ) (hQ : Q.ExactlyOn Finset.univ) :
    (P.prodDirectSum Q).ExactlyOn Finset.univ := by
  rw [← union_map_castAdd_natAdd s₁ s₂]
  exact (hP.mapEmb _).directSum (hQ.mapEmb _) (disjoint_map_castAdd_natAdd s₁ s₂)

end CLFun

/-- Restricting `regComplProj` of a disjoint embedded union `S₁.map e₁ ∪ S₂.map e₂` along `e₁`
and `e₂` recovers `regComplProj S₁` and `regComplProj S₂` on the respective pullbacks. -/
theorem regComplProj_union_map_comp {F : Type*} [Semiring F]
    {ι ι₁ ι₂ : Type*} [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    {e₁ : ι₁ ↪ ι} {e₂ : ι₂ ↪ ι} (hdisj : ∀ i j, e₂ j ≠ e₁ i)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (x : ι → F) :
    (regComplProj (S₁.map e₁ ∪ S₂.map e₂) x) ∘ e₁ = regComplProj S₁ (x ∘ e₁) ∧
    (regComplProj (S₁.map e₁ ∪ S₂.map e₂) x) ∘ e₂ = regComplProj S₂ (x ∘ e₂) :=
  ⟨funext fun i => by simp [Finset.mem_map, hdisj i],
    funext fun j => by simp [Finset.mem_map, fun i => (hdisj i j).symm]⟩

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

/-- Truncated evaluation of a disjoint-embedding direct sum splits into the left and right
truncated evaluations along `e₁` and `e₂`. -/
theorem eval_truncate_mapEmb_directSum {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {e₁ : ι₁ ↪ ι} {e₂ : ι₂ ↪ ι} (hdisj : ∀ i j, e₂ j ≠ e₁ i)
    (P : CLFun F ι₁ ℓ) (Q : CLFun F ι₂ ℓ) (k : ℕ) (x : ι → F) :
    (∀ i, (((P.mapEmb e₁).directSum (Q.mapEmb e₂)).truncate k).eval x (e₁ i) =
      (P.truncate k).eval (x ∘ e₁) i) ∧
    (∀ j, (((P.mapEmb e₁).directSum (Q.mapEmb e₂)).truncate k).eval x (e₂ j) =
      (Q.truncate k).eval (x ∘ e₂) j) := by
  induction k generalizing ℓ P Q x with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    cases P with
    | zero =>
      cases Q with
      | zero =>
        exact ⟨fun _ => by simp [CLFun.mapEmb, CLFun.directSum],
          fun _ => by simp [CLFun.mapEmb, CLFun.directSum]⟩
    | cons S₁ L₁ next₁ =>
      cases Q with
      | cons S₂ L₂ next₂ =>
        have hS : Disjoint (S₁.map e₁) (S₂.map e₂) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨j, -, heq⟩ := Finset.mem_map.mp h2
            exact hdisj i j heq
        have hL₁ : (L₁.mapEmb e₁ x) ∘ e₁ = L₁ (x ∘ e₁) := funext (L₁.mapEmb_apply_emb e₁ x)
        have hL₂ : (L₂.mapEmb e₂ x) ∘ e₂ = L₂ (x ∘ e₂) := funext (L₂.mapEmb_apply_emb e₂ x)
        obtain ⟨hC₁, hC₂⟩ := regComplProj_union_map_comp hdisj S₁ S₂ x
        have hstep :
            ((((cons S₁ L₁ next₁).mapEmb e₁).directSum
                ((cons S₂ L₂ next₂).mapEmb e₂)).truncate (k + 1)).eval x =
              L₁.mapEmb e₁ x + L₂.mapEmb e₂ x +
                ((((next₁ (L₁ (x ∘ e₁))).mapEmb e₁).directSum
                  ((next₂ (L₂ (x ∘ e₂))).mapEmb e₂)).truncate k).eval
                  (regComplProj (S₁.map e₁ ∪ S₂.map e₂) x) := by
          simp only [CLFun.mapEmb, CLFun.directSum, truncate_succ_cons, eval_cons]
          rw [(L₁.mapEmb e₁).regProj_left_directSum (L₂.mapEmb e₂) hS x,
            (L₁.mapEmb e₁).regProj_right_directSum (L₂.mapEmb e₂) hS x,
            hL₁, hL₂, RegLinear.directSum_apply]
        obtain ⟨ih₁, ih₂⟩ := ih (next₁ (L₁ (x ∘ e₁))) (next₂ (L₂ (x ∘ e₂)))
          (regComplProj (S₁.map e₁ ∪ S₂.map e₂) x)
        refine ⟨fun i => ?_, fun j => ?_⟩
        · rw [congrFun hstep (e₁ i), Pi.add_apply, Pi.add_apply, L₁.mapEmb_apply_emb,
            L₂.mapEmb_apply_of_forall_ne e₂ x (hdisj i), add_zero, ih₁ i, hC₁,
            truncate_succ_cons, eval_cons, Pi.add_apply]
        · rw [congrFun hstep (e₂ j), Pi.add_apply, Pi.add_apply, L₂.mapEmb_apply_emb,
            L₁.mapEmb_apply_of_forall_ne e₁ x (fun i => (hdisj i j).symm), zero_add, ih₂ j, hC₂,
            truncate_succ_cons, eval_cons, Pi.add_apply]

/-- Left coordinate evaluation of `prodDirectSum`. -/
@[simp, scoped grind =]
theorem eval_prodDirectSum_castAdd {s₁ s₂ ℓ : ℕ} (P : CLFun F (Fin s₁) ℓ)
    (Q : CLFun F (Fin s₂) ℓ) (x : Fin (s₁ + s₂) → F) (i : Fin s₁) :
    (P.prodDirectSum Q).eval x (Fin.castAdd s₂ i) = P.eval (x ∘ Fin.castAdd s₂) i := by
  have h := (eval_truncate_mapEmb_directSum natAddEmb_ne_castAdd P Q ℓ x).1 i
  rw [truncate_self, truncate_self] at h
  exact h

/-- Right coordinate evaluation of `prodDirectSum`. -/
@[simp, scoped grind =]
theorem eval_prodDirectSum_natAdd {s₁ s₂ ℓ : ℕ} (P : CLFun F (Fin s₁) ℓ)
    (Q : CLFun F (Fin s₂) ℓ) (x : Fin (s₁ + s₂) → F) (i : Fin s₂) :
    (P.prodDirectSum Q).eval x (Fin.natAdd s₁ i) = Q.eval (x ∘ Fin.natAdd s₁) i := by
  have h := (eval_truncate_mapEmb_directSum natAddEmb_ne_castAdd P Q ℓ x).2 i
  rw [truncate_self, truncate_self] at h
  exact h

end CLFun

/-- Extensional direct-sum closure: the pointwise sum of two `ℓ`-level CL functions on disjoint
register subspaces `T₁` and `T₂` is an `ℓ`-level CL function on `T₁ ∪ T₂`. -/
theorem IsCLFun.directSum {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}
    {T₁ T₂ : Finset ι} {f₁ f₂ : (ι → F) → (ι → F)}
    (hf₁ : IsCLFun ℓ T₁ f₁) (hf₂ : IsCLFun ℓ T₂ f₂) (hdisj : Disjoint T₁ T₂) :
    IsCLFun ℓ (T₁ ∪ T₂) (fun x => f₁ x + f₂ x) := by
  obtain ⟨P, hP, hPeval⟩ := hf₁
  obtain ⟨Q, hQ, hQeval⟩ := hf₂
  exact ⟨P.directSum Q, hP.directSum hQ hdisj, fun x => by
    rw [hP.eval_directSum hQ hdisj x, hPeval x, hQeval x]⟩

private def finAddSplitEquiv (α : Type*) (s₁ s₂ : ℕ) :
    (Fin (s₁ + s₂) → α) ≃ (Fin s₁ → α) × (Fin s₂ → α) where
  toFun x := (x ∘ Fin.castAdd s₂, x ∘ Fin.natAdd s₁)
  invFun p i := if h : i.val < s₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - s₁, by omega⟩
  left_inv x := funext fun i => by
    by_cases h : i.val < s₁
    · simp [h]
    · simp only [h, ↓reduceDIte, Function.comp_apply]
      exact congrArg x (Fin.ext (by simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]))
  right_inv p := Prod.ext (funext fun i => by simp [Fin.castAdd, i.isLt])
    (funext fun j => by simp [Fin.natAdd, show ¬ (s₁ + j.val < s₁) by omega])

/-- **Direct-sum product distribution:** splitting the outputs of `prodDirectSum` into their left
and right coordinates produces the exact independent product of the two component CL distributions.
-/
theorem clDist_prodDirectSum {s₁ s₂ ℓ : ℕ}
    (P₁ Q₁ : CLFun (ZMod 2) (Fin s₁) ℓ) (P₂ Q₂ : CLFun (ZMod 2) (Fin s₂) ℓ) :
    (clDist (P₁.prodDirectSum P₂).eval (Q₁.prodDirectSum Q₂).eval).map
      (fun ab => ((ab.1 ∘ Fin.castAdd s₂, ab.2 ∘ Fin.castAdd s₂),
        (ab.1 ∘ Fin.natAdd s₁, ab.2 ∘ Fin.natAdd s₁))) =
      (clDist P₁.eval Q₁.eval).bind fun ab₁ =>
        (clDist P₂.eval Q₂.eval).map fun ab₂ => (ab₁, ab₂) := by
  simp only [clDist]
  relabel_uniform (finAddSplitEquiv (ZMod 2) s₁ s₂) with x
  refine Prod.ext
    (Prod.ext
      (funext fun i => by simp [finAddSplitEquiv])
      (funext fun i => by simp [finAddSplitEquiv]))
    (Prod.ext
      (funext fun i => by simp [finAddSplitEquiv])
      (funext fun i => by simp [finAddSplitEquiv]))

/-! ## 3. Anchoring (`ℓ → ℓ + 2`, exact match with `PMF.anchorPair`) -/

/-- The partner of player `w`. -/
@[expose] def Player.other : Player → Player
  | .alice => .bob
  | .bob => .alice

/-- `Player.other` is an involution. -/
@[simp, scoped grind =]
theorem Player.other_other (w : Player) : w.other.other = w := by cases w <;> rfl

/-- `Player.other w ≠ w`. -/
theorem Player.other_ne (w : Player) : w.other ≠ w := by cases w <;> decide

/-- Bit position (`0` for Alice, `1` for Bob) of player `w`'s anchor bit. -/
@[expose] def anchorPos : Player → ℕ
  | .alice => 0
  | .bob => 1

/-- Coordinate index of player `w`'s anchor bit in `Fin (2 + s)`. -/
@[expose] def anchorIdx (w : Player) (s : ℕ) : Fin (2 + s) :=
  ⟨anchorPos w, by cases w <;> simp only [anchorPos] <;> omega⟩

/-- The two players have distinct anchor coordinates. -/
theorem anchorIdx_other_ne (w : Player) (s : ℕ) : anchorIdx w.other s ≠ anchorIdx w s := fun h => by
  have hv := congrArg Fin.val h
  cases w <;> simp [anchorIdx, anchorPos, Player.other] at hv

/-- Shifted coordinates `Fin.natAdd 2 i` never collide with either player's anchor coordinate. -/
theorem natAdd_ne_anchorIdx (w : Player) (s : ℕ) (i : Fin s) :
    Fin.natAdd 2 i ≠ anchorIdx w s := fun h => by
  have hv := congrArg Fin.val h
  cases w <;> simp only [Fin.val_natAdd, anchorIdx, anchorPos] at hv <;> omega

private theorem two_le_val_of_ne_anchorIdx {s : ℕ} (w : Player) {j : Fin (2 + s)}
    (h1 : j ≠ anchorIdx w s) (h2 : j ≠ anchorIdx w.other s) : 2 ≤ j.val := by
  have h01 : j.val ≠ 0 ∧ j.val ≠ 1 := by
    cases w
    · exact ⟨fun hv => h1 (Fin.ext hv), fun hv => h2 (Fin.ext hv)⟩
    · exact ⟨fun hv => h2 (Fin.ext hv), fun hv => h1 (Fin.ext hv)⟩
  omega

private theorem regComplProj_anchor_comp_natAdd {s : ℕ} (w : Player) (x : Fin (2 + s) → ZMod 2) :
    (regComplProj {anchorIdx w.other s} (regComplProj {anchorIdx w s} x)) ∘ Fin.natAdd 2 =
      x ∘ Fin.natAdd 2 := funext fun i => by
  simp [Function.comp_apply, natAdd_ne_anchorIdx w s i, natAdd_ne_anchorIdx w.other s i]

/-- Anchor a presentation `P : CLFun (ZMod 2) (Fin s) ℓ` for player `w` into `ℓ + 2` levels on
`Fin (2 + s)`: stage `0` exposes `w`'s own anchor bit, stage `1` absorbs the partner's anchor bit
with `0`, and stages `2 .. ℓ + 1` run `P.embedRight 2` when the anchor bit is `0` and
`(P.embedRight 2).zeroLike` when it is `1`. -/
@[expose] def CLFun.anchor {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ) :
    CLFun (ZMod 2) (Fin (2 + s)) (ℓ + 2) :=
  .cons {anchorIdx w s} (RegLinear.id {anchorIdx w s}) fun v =>
    .cons {anchorIdx w.other s} 0 fun _ =>
      if v (anchorIdx w s) = 0 then P.embedRight 2 else (P.embedRight 2).zeroLike

/-- Decode an anchored question in `Fin (2 + s) → ZMod 2` for player `w`: `none` when the player's
anchor bit is nonzero (erased), and `some (v ∘ Fin.natAdd 2)` when it is `0`. -/
@[expose] def decodeAnchor {s : ℕ} (w : Player) (v : Fin (2 + s) → ZMod 2) :
    Option (Fin s → ZMod 2) :=
  if v (anchorIdx w s) = 0 then some (v ∘ Fin.natAdd 2) else none

private theorem sdiff_anchor_eq_map_natAdd (w : Player) (s : ℕ) :
    ((Finset.univ : Finset (Fin (2 + s))) \ {anchorIdx w s}) \ {anchorIdx w.other s} =
      Finset.univ.map (Fin.natAddEmb 2) := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and, Finset.mem_map]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨i, hi⟩ => hi ▸ ⟨natAdd_ne_anchorIdx w s i,
    natAdd_ne_anchorIdx w.other s i⟩⟩
  have hj := two_le_val_of_ne_anchorIdx w h1 h2
  exact ⟨⟨j.val - 2, by omega⟩, Fin.ext (by simp [Nat.add_sub_of_le hj])⟩

/-- Anchoring preserves `ExactlyOn Finset.univ`. -/
theorem CLFun.ExactlyOn.anchor {s ℓ : ℕ} {P : CLFun (ZMod 2) (Fin s) ℓ} (w : Player)
    (hP : P.ExactlyOn Finset.univ) : (P.anchor w).ExactlyOn Finset.univ := by
  refine ⟨Finset.subset_univ _, fun v => ⟨by simp [anchorIdx_other_ne w s], fun _ => ?_⟩⟩
  rw [sdiff_anchor_eq_map_natAdd]
  split_ifs
  · exact hP.mapEmb (Fin.natAddEmb 2)
  · exact (hP.mapEmb (Fin.natAddEmb 2)).zeroLike

/-- Coordinate-by-coordinate evaluation of `(P.anchor w).eval x`. -/
theorem eval_anchor_apply {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    (x : Fin (2 + s) → ZMod 2) :
    (P.anchor w).eval x (anchorIdx w s) = x (anchorIdx w s) ∧
      (P.anchor w).eval x (anchorIdx w.other s) = 0 ∧
      ∀ i : Fin s, (P.anchor w).eval x (Fin.natAdd 2 i) =
        if x (anchorIdx w s) = 0 then P.eval (x ∘ Fin.natAdd 2) i else 0 := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [CLFun.anchor, CLFun.eval_cons, RegLinear.id_apply, RegLinear.zero_apply,
      regProj_apply, Finset.mem_singleton, ↓reduceIte, Pi.add_apply, zero_add]
    split_ifs
    · rw [CLFun.embedRight, P.eval_mapEmb_of_forall_ne _ _ (natAdd_ne_anchorIdx w s), add_zero]
    · simp
  · simp only [CLFun.anchor, CLFun.eval_cons, RegLinear.id_apply, RegLinear.zero_apply,
      regProj_apply, Finset.mem_singleton, anchorIdx_other_ne w s, ↓reduceIte, Pi.add_apply,
      zero_add]
    split_ifs
    · exact P.eval_mapEmb_of_forall_ne _ _ (natAdd_ne_anchorIdx w.other s)
    · simp
  · simp only [CLFun.anchor, CLFun.eval_cons, RegLinear.id_apply, RegLinear.zero_apply,
      regProj_apply, Finset.mem_singleton, natAdd_ne_anchorIdx w s i, ↓reduceIte, Pi.add_apply,
      zero_add]
    split_ifs with hx
    · change (P.mapEmb (Fin.natAddEmb 2)).eval _ ((Fin.natAddEmb 2) i) = _
      rw [P.eval_mapEmb_emb (Fin.natAddEmb 2)]
      exact congrFun (congrArg P.eval (regComplProj_anchor_comp_natAdd w x)) i
    · simp

/-- `decodeAnchor w` recovers `some (P.eval (x ∘ Fin.natAdd 2))` when `x (anchorIdx w s) = 0` and
`none` otherwise. -/
theorem decodeAnchor_eval_anchor {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    (x : Fin (2 + s) → ZMod 2) :
    decodeAnchor w ((P.anchor w).eval x) =
      if x (anchorIdx w s) = 0 then some (P.eval (x ∘ Fin.natAdd 2)) else none := by
  obtain ⟨hown, _, htail⟩ := eval_anchor_apply w P x
  simp only [decodeAnchor, hown]
  split_ifs with hx
  · exact congrArg some (funext fun i => by simp [Function.comp_apply, htail i, hx])
  · rfl

/-- `decodeAnchor w` is injective on the image of `(P.anchor w).eval` (the anchored support). -/
theorem decodeAnchor_injOn_support {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ) :
    Set.InjOn (decodeAnchor w) (Set.range (P.anchor w).eval) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hdec
  obtain ⟨hx1, hx2, hx3⟩ := eval_anchor_apply w P x
  obtain ⟨hy1, hy2, hy3⟩ := eval_anchor_apply w P y
  rw [decodeAnchor_eval_anchor, decodeAnchor_eval_anchor] at hdec
  have hbit : x (anchorIdx w s) = y (anchorIdx w s) := by
    by_cases hx : x (anchorIdx w s) = 0 <;> by_cases hy : y (anchorIdx w s) = 0
    · rw [hx, hy]
    · simp [hx, hy] at hdec
    · simp [hx, hy] at hdec
    · rw [ZMod.eq_one_of_ne_zero hx, ZMod.eq_one_of_ne_zero hy]
  funext j
  by_cases hj1 : j = anchorIdx w s
  · rw [hj1, hx1, hy1, hbit]
  · by_cases hj2 : j = anchorIdx w.other s
    · rw [hj2, hx2, hy2]
    · have hj := two_le_val_of_ne_anchorIdx w hj1 hj2
      rw [show j = Fin.natAdd 2 ⟨j.val - 2, by omega⟩ from
        Fin.ext (by simp [Nat.add_sub_of_le hj]), hx3, hy3, hbit]
      split_ifs with hy0
      · simp only [hbit, hy0, ↓reduceIte, Option.some.injEq] at hdec
        exact congrFun hdec _
      · rfl

private def anchorSeedEquiv (s : ℕ) :
    (Bool × Bool × (Fin s → ZMod 2)) ≃ (Fin (2 + s) → ZMod 2) where
  toFun p j :=
    if h0 : j.val = 0 then bitEquiv.symm p.1
    else if h1 : j.val = 1 then bitEquiv.symm p.2.1
    else p.2.2 ⟨j.val - 2, by omega⟩
  invFun x := (bitEquiv (x ⟨0, by omega⟩), bitEquiv (x ⟨1, by omega⟩), x ∘ Fin.natAdd 2)
  left_inv p := Prod.ext (by simp) (Prod.ext (by simp) (funext fun i => by
    simp only [Function.comp_apply, Fin.val_natAdd, show 2 + i.val ≠ 0 by omega,
      show 2 + i.val ≠ 1 by omega, ↓reduceDIte]
    exact congrArg p.2.2 (Fin.ext (by simp))))
  right_inv x := funext fun j => by
    by_cases h0 : j.val = 0
    · simpa [h0] using congrArg x (Fin.ext h0.symm)
    · by_cases h1 : j.val = 1
      · simpa [h0, h1] using congrArg x (Fin.ext h1.symm)
      · have h2 : 2 ≤ j.val := by omega
        simp only [h0, h1, ↓reduceDIte, Function.comp_apply]
        exact congrArg x (Fin.ext (by simp [Nat.add_sub_of_le h2]))

/-- **Exact distributional bridge to `Cslib.Probability.PMF.anchorPair`:** under `decodeAnchor`,
the CL question distribution of `(P.anchor .alice, Q.anchor .bob)` equals
`anchorPair (clDist P.eval Q.eval) α α` for erasure rate `α = 1 / 2`. -/
theorem clDist_anchor_eq_anchorPair {s ℓ : ℕ}
    (P Q : CLFun (ZMod 2) (Fin s) ℓ) {α : I} (hα : (α : ℝ) = 1 / 2) :
    (clDist (P.anchor .alice).eval (Q.anchor .bob).eval).map
      (fun p => (decodeAnchor .alice p.1, decodeAnchor .bob p.2)) =
    Cslib.Probability.PMF.anchorPair (clDist P.eval Q.eval) α α := by
  simp only [clDist, Cslib.Probability.PMF.anchorPair,
    Cslib.Probability.PMF.coin_eq_uniformOfFintype hα]
  relabel_uniform (anchorSeedEquiv s) with p
  rcases p with ⟨a, b, r⟩
  have ha : (anchorSeedEquiv s (a, b, r)) (anchorIdx .alice s) = bitEquiv.symm a := by
    simp [anchorSeedEquiv, anchorIdx, anchorPos]
  have hb : (anchorSeedEquiv s (a, b, r)) (anchorIdx .bob s) = bitEquiv.symm b := by
    simp [anchorSeedEquiv, anchorIdx, anchorPos]
  have hr : (anchorSeedEquiv s (a, b, r)) ∘ Fin.natAdd 2 = r := funext fun i => by
    simp only [anchorSeedEquiv, Equiv.coe_fn_mk, Function.comp_apply, Fin.val_natAdd,
      show 2 + i.val ≠ 0 by omega, show 2 + i.val ≠ 1 by omega, ↓reduceDIte]
    exact congrArg r (Fin.ext (by simp))
  simp only [decodeAnchor_eval_anchor, ha, hb, hr]
  cases a <;> cases b <;> rfl

/-- Marginals `1 ≤ j ≤ 2` of `P.anchor w` expose only `w`'s anchor bit. -/
theorem eval_truncate_anchor_le_two {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (x : Fin (2 + s) → ZMod 2) :
    ((P.anchor w).truncate j).eval x =
      fun i => if i = anchorIdx w s then x (anchorIdx w s) else 0 := by
  funext i
  rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
  · change ((CLFun.cons {anchorIdx w s} (RegLinear.id {anchorIdx w s}) _).truncate 1).eval x i = _
    simp only [CLFun.truncate_succ_cons, CLFun.truncate_zero, CLFun.eval_cons, CLFun.eval_zero,
      RegLinear.id_apply, regProj_apply, Finset.mem_singleton, Pi.add_apply, Pi.zero_apply,
      add_zero]
    by_cases hi : i = anchorIdx w s <;> simp [hi]
  · change ((CLFun.cons {anchorIdx w s} (RegLinear.id {anchorIdx w s}) _).truncate 2).eval x i = _
    simp only [CLFun.truncate_succ_cons, CLFun.truncate_zero, CLFun.eval_cons, CLFun.eval_zero,
      RegLinear.id_apply, RegLinear.zero_apply, regProj_apply, Finset.mem_singleton, Pi.add_apply,
      Pi.zero_apply, add_zero]
    by_cases hi : i = anchorIdx w s <;> simp [hi]

/-- Marginals `j ≥ 2` of `P.anchor w` evaluate `(P.embedRight 2).truncate (j - 2)` when `w`'s
anchor bit is `0` and expose only `w`'s anchor bit when it is `1`. -/
theorem eval_truncate_anchor_ge_two {s ℓ : ℕ} (w : Player)
    (P : CLFun (ZMod 2) (Fin s) ℓ) {j : ℕ} (hj2 : 2 ≤ j) (x : Fin (2 + s) → ZMod 2) :
    ((P.anchor w).truncate j).eval x =
      if x (anchorIdx w s) = 0 then ((P.embedRight 2).truncate (j - 2)).eval x
      else fun i => if i = anchorIdx w s then x (anchorIdx w s) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  split_ifs with hx
  · funext i
    simp only [CLFun.anchor, CLFun.truncate_succ_cons, CLFun.eval_cons, RegLinear.id_apply,
      RegLinear.zero_apply, regProj_apply, Finset.mem_singleton, Pi.add_apply, zero_add,
      hx, ↓reduceIte]
    by_cases hi : i = anchorIdx w s
    · subst hi
      rw [ite_eq_left rfl, hx, zero_add, CLFun.embedRight,
        P.eval_truncate_mapEmb_of_forall_ne _ _ _ (natAdd_ne_anchorIdx w s),
        P.eval_truncate_mapEmb_of_forall_ne _ _ _ (natAdd_ne_anchorIdx w s)]
    · rw [ite_eq_right hi, zero_add]
      by_cases hi2 : i = anchorIdx w.other s
      · subst hi2
        rw [CLFun.embedRight,
          P.eval_truncate_mapEmb_of_forall_ne _ _ _ (natAdd_ne_anchorIdx w.other s),
          P.eval_truncate_mapEmb_of_forall_ne _ _ _ (natAdd_ne_anchorIdx w.other s)]
      · have hge := two_le_val_of_ne_anchorIdx w hi hi2
        rw [show i = Fin.natAddEmb 2 ⟨i.val - 2, by omega⟩ from
          Fin.ext (by simp [Nat.add_sub_of_le hge]), CLFun.embedRight,
          P.eval_truncate_mapEmb_emb (Fin.natAddEmb 2),
          P.eval_truncate_mapEmb_emb (Fin.natAddEmb 2)]
        exact congrFun (congrArg (P.truncate k).eval (regComplProj_anchor_comp_natAdd w x)) _
  · funext i
    simp only [CLFun.anchor, CLFun.truncate_succ_cons, CLFun.eval_cons, RegLinear.id_apply,
      RegLinear.zero_apply, regProj_apply, Finset.mem_singleton, Pi.add_apply, hx, ↓reduceIte,
      CLFun.eval_truncate_zeroLike, Pi.zero_apply, add_zero]
    by_cases hi : i = anchorIdx w s <;> simp [hi]

/-! ## 4. Marginalization (`CLFun.marginalize`) -/

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

/-- Level-preserving `k`-stage marginalization: keeps the first `k` stages verbatim and replaces
stages `≥ k` with `zeroLike`, preserving both `ℓ` and `ExactlyOn T`. -/
@[expose] def marginalize : (k : ℕ) → {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι ℓ
  | 0, _, P => P.zeroLike
  | _ + 1, _, zero => zero
  | k + 1, _, cons S L₁ next => cons S L₁ fun v => (next v).marginalize k

/-- `marginalize 0` is `zeroLike`. -/
@[simp, scoped grind =]
theorem marginalize_zero (P : CLFun F ι ℓ) : P.marginalize 0 = P.zeroLike := rfl

/-- `marginalize` preserves `SupportedOn T`. -/
theorem SupportedOn.marginalize {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) (k : ℕ) :
    (P.marginalize k).SupportedOn T := by
  induction k generalizing ℓ P T with
  | zero => exact hP.zeroLike
  | succ k ih =>
    cases P with | zero => trivial | cons S L₁ next => exact ⟨hP.1, fun v => ih (hP.2 v)⟩

/-- `marginalize` preserves `ExactlyOn T`. -/
theorem ExactlyOn.marginalize {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (k : ℕ) :
    (P.marginalize k).ExactlyOn T := by
  induction k generalizing ℓ P T with
  | zero => exact hP.zeroLike
  | succ k ih =>
    cases P with | zero => exact hP | cons S L₁ next => exact ⟨hP.1, fun v => ih (hP.2 v)⟩

/-- Evaluating `P.marginalize k` equals evaluating the `k`-th marginal `(P.truncate k).eval x`. -/
@[simp, scoped grind =]
theorem eval_marginalize (P : CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (P.marginalize k).eval x = (P.truncate k).eval x := by
  induction k generalizing ℓ P x with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero =>
      change (zero : CLFun F ι 0).eval x = ((zero : CLFun F ι 0).truncate (k + 1)).eval x
      simp
    | cons S L₁ next => simp [CLFun.marginalize, ih]

/-- Truncating `P.marginalize k` to `j` stages evaluates identically to `P.truncate (min j k)`. -/
@[simp, scoped grind =]
theorem eval_truncate_marginalize (P : CLFun F ι ℓ) (k j : ℕ) (x : ι → F) :
    ((P.marginalize k).truncate j).eval x = (P.truncate (min j k)).eval x := by
  induction k generalizing ℓ P j x with
  | zero => rw [marginalize_zero, eval_truncate_zeroLike, Nat.min_zero, truncate_zero, eval_zero]
  | succ k ih =>
    cases j with
    | zero => rw [truncate_zero, eval_zero, Nat.zero_min, truncate_zero, eval_zero]
    | succ j =>
      cases P with
      | zero =>
        change ((zero : CLFun F ι 0).truncate (j + 1)).eval x =
          ((zero : CLFun F ι 0).truncate (min (j + 1) (k + 1))).eval x
        simp
      | cons S L₁ next =>
        rw [show min (j + 1) (k + 1) = min j k + 1 by omega]
        simp only [CLFun.marginalize, truncate_succ_cons, eval_cons, ih]

/-- Every output in the image of `((P.marginalize k).truncate j).eval` also lies in the image of
`(P.truncate j).eval`. -/
theorem exists_eval_truncate_eq_marginalize (P : CLFun F ι ℓ) (k j : ℕ) (x : ι → F) :
    ∃ x' : ι → F, (P.truncate j).eval x' = ((P.marginalize k).truncate j).eval x := by
  have hgen : ∀ {ℓ : ℕ} (P : CLFun F ι ℓ) (U : Finset ι) (j : ℕ) (x : ι → F),
      regProj U x = 0 →
      ∃ x' : ι → F, regProj U x' = 0 ∧
        (P.truncate j).eval x' = ((P.marginalize k).truncate j).eval x := by
    induction k with
    | zero =>
      intro _ _ _ _ _ _
      exact ⟨0, by simp⟩
    | succ k ih =>
      intro ℓ P U j x hx
      cases j with
      | zero => exact ⟨0, by simp⟩
      | succ j =>
        cases P with
        | zero => exact ⟨0, by simp⟩
        | cons S L₁ next =>
          have hUS : regProj (U ∪ S) (regComplProj S x) = 0 := by
            have hsub : (U ∪ S) \ S ⊆ U := fun i hi =>
              (Finset.mem_union.mp (Finset.mem_sdiff.mp hi).1).resolve_right
                (Finset.mem_sdiff.mp hi).2
            rw [regProj_regComplProj, ← regProj_regProj_of_subset hsub, hx, map_zero]
          obtain ⟨y', hy'U, hy'⟩ := ih (next (L₁ x)) (U ∪ S) j (regComplProj S x) hUS
          have hSy' : regProj S y' = 0 := by
            rw [← regProj_regProj_of_subset Finset.subset_union_right, hy'U, map_zero]
          have hUy' : regProj U y' = 0 := by
            rw [← regProj_regProj_of_subset Finset.subset_union_left, hy'U, map_zero]
          have hL : L₁ (regProj S x + y') = L₁ x := by
            rw [RegLinear.map_add, L₁.apply_regProj, ← L₁.reads_only y', hSy', L₁.map_zero,
              add_zero]
          have hC : regComplProj S (regProj S x + y') = y' := by
            have hcompl : regComplProj S y' = y' := by
              simpa [hSy'] using regProj_add_regComplProj S y'
            rw [map_add, regComplProj_regProj, Finset.sdiff_self, regProj_empty, zero_add, hcompl]
          refine ⟨regProj S x + y', ?_, ?_⟩
          · rw [map_add, regProj_regProj, Finset.inter_comm, ← regProj_regProj, hx, map_zero,
              hUy', add_zero]
          · simp only [CLFun.marginalize, truncate_succ_cons, eval_cons, hL, hC, hy']
  obtain ⟨x', _, hx'⟩ := hgen P ∅ j x (regProj_empty x)
  exact ⟨x', hx'⟩

/-- On any valid prefix `u = ((P.marginalize k).truncate j).eval x`, `factorOfPrefix j` of
`P.marginalize k` agrees with `P.factorOfPrefix j`. -/
theorem SupportedOn.factorOfPrefix_marginalize_eval_truncate {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k j : ℕ) (x : ι → F) :
    (P.marginalize k).factorOfPrefix j (((P.marginalize k).truncate j).eval x) =
      P.factorOfPrefix j (((P.marginalize k).truncate j).eval x) := by
  induction k generalizing ℓ P T j x with
  | zero => simp
  | succ k ih =>
    cases j with
    | zero => cases P <;> rfl
    | succ j =>
      cases P with
      | zero => rfl
      | cons S L₁ next =>
        obtain ⟨_, hnext⟩ := hP
        obtain ⟨hproj, hcompl⟩ := eval_truncate_cons_proj_compl L₁
          (fun v => (next v).marginalize k) j x ((hnext (L₁ x)).marginalize k)
          disjoint_sdiff_self_right
        change (cons S L₁ fun v => (next v).marginalize k).factorOfPrefix (j + 1)
            (((cons S L₁ fun v => (next v).marginalize k).truncate (j + 1)).eval x) =
          (cons S L₁ next).factorOfPrefix (j + 1)
            (((cons S L₁ fun v => (next v).marginalize k).truncate (j + 1)).eval x)
        rw [factorOfPrefix_cons_succ, factorOfPrefix_cons_succ, hproj, hcompl]
        exact ih (hnext (L₁ x)) j (regComplProj S x)

/-- `mapOfPrefix` of `P.marginalize k` equals `P.mapOfPrefix j` for `j < k` and `0` for `k ≤ j`. -/
theorem mapOfPrefix_marginalize (P : CLFun F ι ℓ) (k j : ℕ) (u y : ι → F) :
    (P.marginalize k).mapOfPrefix j u y = if j < k then P.mapOfPrefix j u y else 0 := by
  induction k generalizing ℓ P j u with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero =>
      change (zero : CLFun F ι 0).mapOfPrefix j u y = _
      simp
    | cons S L₁ next =>
      cases j with | zero => simp [CLFun.marginalize] | succ j => simp [CLFun.marginalize, ih]

/-! ## 5. Restriction (`restrictPrefix`, `conditionOnPrefix`) -/

/-- Restrict an `(ℓ + k)`-level presentation to its `ℓ`-level suffix after fixing the first `k`
stages to a prefix vector `u`. -/
@[expose] def restrictPrefix : (k : ℕ) → {ℓ : ℕ} → CLFun F ι (ℓ + k) → (ι → F) → CLFun F ι ℓ
  | 0, _, P, _ => P
  | k + 1, _, cons S _ next, u => (next (regProj S u)).restrictPrefix k (regComplProj S u)

/-- Prefix restriction by `0` stages is the identity. -/
@[simp, scoped grind =]
theorem restrictPrefix_zero {ℓ : ℕ} (P : CLFun F ι ℓ) (u : ι → F) :
    P.restrictPrefix 0 u = P := rfl

/-- Prefix restriction of `cons` by `k + 1` stages steps into the continuation on `regProj S u`. -/
@[simp, scoped grind =]
theorem restrictPrefix_succ_cons {k ℓ : ℕ} {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι (ℓ + k)) (u : ι → F) :
    (cons S L₁ next).restrictPrefix (k + 1) u =
      (next (regProj S u)).restrictPrefix k (regComplProj S u) := rfl

private theorem prefixSupportOfPrefix_cons_succ {ℓ : ℕ} {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (cons S L₁ next).prefixSupportOfPrefix (k + 1) u =
      S ∪ (next (regProj S u)).prefixSupportOfPrefix k (regComplProj S u) := by
  unfold prefixSupportOfPrefix
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  refine ⟨fun ⟨j, hj, hij⟩ => ?_, fun h => ?_⟩
  · cases j with
    | zero => exact Or.inl hij
    | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, hij⟩
  · rcases h with hiS | ⟨j, hj, hij⟩
    · exact ⟨0, Nat.succ_pos k, hiS⟩
    · exact ⟨j + 1, Nat.succ_lt_succ hj, hij⟩

/-- `restrictPrefix k u` is supported on `T \ P.prefixSupportOfPrefix k u`. -/
theorem SupportedOn.restrictPrefix {k ℓ : ℕ} {P : CLFun F ι (ℓ + k)} {T : Finset ι}
    (hP : P.SupportedOn T) (u : ι → F) :
    (P.restrictPrefix k u).SupportedOn (T \ P.prefixSupportOfPrefix k u) := by
  induction k generalizing T u with
  | zero => simp [prefixSupportOfPrefix, hP]
  | succ k ih =>
    cases P with
    | cons S L₁ next =>
      rw [restrictPrefix_succ_cons, prefixSupportOfPrefix_cons_succ, ← sdiff_sdiff_left]
      exact ih (hP.2 (regProj S u)) (regComplProj S u)

/-- `restrictPrefix k u` preserves `ExactlyOn` on `T \ P.prefixSupportOfPrefix k u`. -/
theorem ExactlyOn.restrictPrefix {k ℓ : ℕ} {P : CLFun F ι (ℓ + k)} {T : Finset ι}
    (hP : P.ExactlyOn T) (u : ι → F) :
    (P.restrictPrefix k u).ExactlyOn (T \ P.prefixSupportOfPrefix k u) := by
  induction k generalizing T u with
  | zero => simp [prefixSupportOfPrefix, hP]
  | succ k ih =>
    cases P with
    | cons S L₁ next =>
      rw [restrictPrefix_succ_cons, prefixSupportOfPrefix_cons_succ, ← sdiff_sdiff_left]
      exact ih (hP.2 (regProj S u)) (regComplProj S u)

private theorem eval_restrictPrefix_regComplProj {k ℓ : ℕ} {Q : CLFun F ι (ℓ + k)}
    {S T : Finset ι} (hQ : Q.SupportedOn (T \ S)) (u x : ι → F) :
    (Q.restrictPrefix k u).eval (regComplProj S x) = (Q.restrictPrefix k u).eval x := by
  have htail := hQ.restrictPrefix u
  have hdisj : Disjoint S ((T \ S) \ Q.prefixSupportOfPrefix k u) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
  rw [← htail.eval_reads_only (regComplProj S x), regProj_regComplProj,
    Finset.sdiff_eq_self_of_disjoint hdisj.symm, htail.eval_reads_only]

/-- **Prefix-restriction decomposition:** evaluating `P` on `x` equals its `k`-th marginal plus
its prefix-restricted tail evaluated on `x`. -/
theorem SupportedOn.eval_eq_truncate_add_restrictPrefix {k ℓ : ℕ} {P : CLFun F ι (ℓ + k)}
    {T : Finset ι} (hP : P.SupportedOn T) (x : ι → F) :
    P.eval x = (P.truncate k).eval x + (P.restrictPrefix k ((P.truncate k).eval x)).eval x := by
  induction k generalizing T x with
  | zero => simp
  | succ k ih =>
    cases P with
    | cons S L₁ next =>
      obtain ⟨_, hnext⟩ := hP
      obtain ⟨hproj, hcompl⟩ :=
        eval_truncate_cons_proj_compl L₁ next k x (hnext (L₁ x)) disjoint_sdiff_self_right
      rw [restrictPrefix_succ_cons, hproj, hcompl, eval_cons, truncate_succ_cons, eval_cons,
        ih (hnext (L₁ x)) (regComplProj S x), add_assoc,
        eval_restrictPrefix_regComplProj (hnext (L₁ x))]

/-- Level-preserving prefix conditioning: zeroes the first `k` stage maps while steering the
remaining `ℓ - k` stages down the branch selected by the fixed prefix `u`. -/
@[expose] def conditionOnPrefix : (k : ℕ) → {ℓ : ℕ} → CLFun F ι ℓ → (ι → F) → CLFun F ι ℓ
  | 0, _, P, _ => P
  | _ + 1, _, zero, _ => zero
  | k + 1, _, cons S _ next, u =>
      cons S 0 fun _ => (next (regProj S u)).conditionOnPrefix k (regComplProj S u)

/-- `conditionOnPrefix` preserves `SupportedOn T`. -/
theorem SupportedOn.conditionOnPrefix {ℓ : ℕ} {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (u : ι → F) : (P.conditionOnPrefix k u).SupportedOn T := by
  induction k generalizing ℓ P T u with
  | zero => exact hP
  | succ k ih =>
    cases P with
    | zero => trivial
    | cons S L₁ next => exact ⟨hP.1, fun _ => ih (hP.2 (regProj S u)) (regComplProj S u)⟩

/-- `conditionOnPrefix` preserves `ExactlyOn T`. -/
theorem ExactlyOn.conditionOnPrefix {ℓ : ℕ} {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.ExactlyOn T) (k : ℕ) (u : ι → F) : (P.conditionOnPrefix k u).ExactlyOn T := by
  induction k generalizing ℓ P T u with
  | zero => exact hP
  | succ k ih =>
    cases P with
    | zero => exact hP
    | cons S L₁ next => exact ⟨hP.1, fun _ => ih (hP.2 (regProj S u)) (regComplProj S u)⟩

/-- Evaluating `P.conditionOnPrefix k u` on `x` agrees with evaluating `P.restrictPrefix k u`
when `ℓ` is decomposed as `m + k`. -/
theorem SupportedOn.eval_conditionOnPrefix_eq_restrictPrefix {k m : ℕ} {P : CLFun F ι (m + k)}
    {T : Finset ι} (hP : P.SupportedOn T) (u x : ι → F) :
    (P.conditionOnPrefix k u).eval x = (P.restrictPrefix k u).eval x := by
  induction k generalizing T u x with
  | zero => rfl
  | succ k ih =>
    cases P with
    | cons S L₁ next =>
      simp only [CLFun.conditionOnPrefix, eval_cons, RegLinear.zero_apply, zero_add,
        restrictPrefix_succ_cons]
      rw [ih (hP.2 (regProj S u)) (regComplProj S u) (regComplProj S x),
        eval_restrictPrefix_regComplProj (hP.2 (regProj S u))]

end CLFun

end Cslib.PCP.CL
