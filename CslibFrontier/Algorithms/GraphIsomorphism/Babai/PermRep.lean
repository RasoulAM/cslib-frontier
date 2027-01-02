/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Computable finite permutations and BFS Schreier transversals

This module is an intermediate prerequisite layer for Babai's quasipolynomial Graph Isomorphism
algorithm ([Babai2017GraphIsomorphism]; this file does not claim or prove the GI algorithm itself,
which remains open and is tracked in
[issue #11385](https://github.com/cslib-community/cslib-frontier/issues/11385)). It provides
computational permutation-group primitives for finite permutation representations and explicit
BFS Schreier transversals ([DixonMortimer1996]) for the planned Schreier–Sims strong generating
set and transversal-sifting consumer tracked under the same issue.

## Conventions

* Permutations act on the 0-indexed finite type `Fin deg`, including the degenerate degrees
  `deg = 0, 1`; when `G.deg ≤ x`, `schreierOrbit G x = []` (`schreierOrbit_of_ge_eq`).
* Composition `FinPerm.comp p q` follows Mathlib's left-action `Equiv.Perm` convention
  `(p.comp q)(i) = p(q(i))`.
* All `ComputableInPolyTime` definitions and certificates are total on arbitrary encoded words
  (including malformed `FinPerm` and `PermGroupGen` inputs), with algebraic faithfulness proved
  under `FinPerm.Valid` and `PermGroupGen.Valid`.

## Main definitions and results

* `FinPerm` (`encFinPerm`): concrete permutations on `Fin deg`, computable bijection to
  `Equiv.Perm (Fin p.deg)` (`FinPerm.toEquivPerm`, `FinPerm.ofEquivPerm`), and
  `ComputableInPolyTime` operations (`id`, `applyNat`, `comp`, `inv`, `isValid`).
* `PermGroupGen` (`encPermGroupGen`): concrete generator lists with subgroup semantics
  `PermGroupGen.toSubgroup`.
* `PermSizeBound` (`PermSizeBound.mono`, `PermSizeBound.of_encFinPerm`,
  `PermSizeBound.of_mem_permGroupGen`, `PermSizeBound.id`, `PermSizeBound.inv`,
  `PermSizeBound.comp`, `PermSizeBound.enc_length_le`): reusable encoded-size invariant on
  `FinPerm` closed under `FinPerm.id`, `FinPerm.inv`, and left-dominant `FinPerm.comp`, used for
  polynomial-time iteration bounds in `schreierOrbit` and downstream Schreier-Sims modules.
* `SchreierEntry` (`encSchreierEntry`), `schreierOrbit`, and `orbitPoints`: deterministic
  bounded-BFS Schreier transversal storing one explicit coset representative per reached orbit
  point (rather than parent-pointer tree edges), certified duplicate-free
  (`schreierOrbit_nodup_points`), in-range (`schreierOrbit_point_lt`), basepoint-initialized
  (`self_mem_schreierOrbit`), sound (`schreierOrbit_sound`), exact for `MulAction.orbit`
  (`mem_orbitPoints_iff`), and `ComputableInPolyTime` (`computableInPolyTime_schreierOrbit`,
  `computableInPolyTime_orbitPoints`).

## References

* [DixonMortimer1996] (permutation groups, orbits, and Schreier transversals)
* [Babai2017GraphIsomorphism] (quasipolynomial Graph Isomorphism algorithm; intermediate
  prerequisite step tracked in
  [issue #11385](https://github.com/cslib-community/cslib-frontier/issues/11385))
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Concrete finite permutations -/

/-- A concrete permutation on `Fin deg`, stored as `[p(0), …, p(deg - 1)]`. -/
@[ext] structure FinPerm where
  /-- Degree `n` of the domain `Fin n`. -/
  deg : ℕ
  /-- Image list of length `deg`, whose `i`-th entry is `p(i)`. -/
  img : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `FinPerm` with unary degree and unary-encoded image entries. -/
enc_structure encFinPerm : FinPerm where
  deg : encUnary,
  img : (encList encUnary)

attribute [fun_prop] encFinPerm_deg_polyTime encFinPerm_img_polyTime encFinPerm_mk_polyTime

namespace FinPerm

/-- Validity of `FinPerm`: `img` has length `deg`, no duplicates, and all entries below `deg`. -/
@[expose] def Valid (p : FinPerm) : Prop :=
  p.img.length = p.deg ∧ p.img.Nodup ∧ ∀ x ∈ p.img, x < p.deg

/-- Executable Boolean validity check for `FinPerm`. -/
@[expose] def isValid (p : FinPerm) : Bool :=
  decide (p.img.length = p.deg) && decide p.img.Nodup && p.img.all fun x => decide (x < p.deg)

@[simp] theorem isValid_eq_true_iff (p : FinPerm) : p.isValid = true ↔ p.Valid := by
  simp only [isValid, Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Evaluate a concrete permutation on a natural index, defaulting to `0` out of range. -/
@[expose] def applyNat (p : FinPerm) (i : ℕ) : ℕ := p.img.getD i 0

theorem Valid.applyNat_lt {p : FinPerm} (hp : p.Valid) {i : ℕ} (hi : i < p.deg) :
    p.applyNat i < p.deg := by
  rw [applyNat, List.getD_eq_getElem _ _ (hi.trans_eq hp.1.symm)]
  exact hp.2.2 _ (List.getElem_mem _)

theorem Valid.mem_img {p : FinPerm} (hp : p.Valid) {y : ℕ} (hy : y < p.deg) : y ∈ p.img :=
  hp.2.1.mem_of_subset_of_card_le_length (s := Finset.range p.deg)
    (fun z hz => Finset.mem_range.2 (hp.2.2 z hz))
    ((Finset.card_range p.deg).trans hp.1.symm).le (Finset.mem_range.2 hy)

/-- Convert a valid `FinPerm` into a Mathlib permutation `Equiv.Perm (Fin p.deg)`. -/
@[expose] def toEquivPerm (p : FinPerm) (hp : p.Valid) : Equiv.Perm (Fin p.deg) where
  toFun i := ⟨p.img[i.val]'(i.isLt.trans_eq hp.1.symm), hp.2.2 _ (List.getElem_mem _)⟩
  invFun y := ⟨p.img.idxOf y.val, (List.idxOf_lt_length_of_mem (hp.mem_img y.isLt)).trans_eq hp.1⟩
  left_inv i := Fin.ext (hp.2.1.idxOf_getElem i.val (i.isLt.trans_eq hp.1.symm))
  right_inv y := Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem (hp.mem_img y.isLt)))

/-- Transport `toEquivPerm` cleanly along a degree equality `p.deg = n`. -/
@[expose] def toPermAt (p : FinPerm) {n : ℕ} (hdeg : p.deg = n) (hp : p.Valid) :
    Equiv.Perm (Fin n) :=
  Equiv.permCongr (finCongr hdeg) (p.toEquivPerm hp)

/-- Convert a Mathlib permutation on `Fin n` into a concrete `FinPerm`. -/
@[expose] def ofEquivPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : FinPerm :=
  ⟨n, List.ofFn fun i : Fin n => (σ i).val⟩

@[simp] theorem toEquivPerm_apply (p : FinPerm) (hp : p.Valid) (i : Fin p.deg) :
    (p.toEquivPerm hp i : ℕ) = p.applyNat i.val := by
  simp only [toEquivPerm, Equiv.coe_fn_mk, applyNat,
    List.getD_eq_getElem _ _ (i.isLt.trans_eq hp.1.symm)]

@[simp] theorem toEquivPerm_symm_apply (p : FinPerm) (hp : p.Valid) (y : Fin p.deg) :
    ((p.toEquivPerm hp).symm y : ℕ) = p.img.idxOf y.val := rfl

@[simp] theorem toPermAt_apply (p : FinPerm) {n : ℕ} (hdeg : p.deg = n) (hp : p.Valid) (i : Fin n) :
    (p.toPermAt hdeg hp i : ℕ) = p.applyNat i.val := by
  simp only [toPermAt, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, toEquivPerm_apply,
    finCongr_symm]

@[simp] theorem toPermAt_rfl (p : FinPerm) (hp : p.Valid) : p.toPermAt rfl hp = p.toEquivPerm hp :=
  Equiv.ext fun i => Fin.ext (by simp only [toPermAt_apply, toEquivPerm_apply])

@[simp] theorem ofEquivPerm_deg {n : ℕ} (σ : Equiv.Perm (Fin n)) : (ofEquivPerm σ).deg = n := rfl

@[simp] theorem ofEquivPerm_applyNat {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (ofEquivPerm σ).applyNat i.val = (σ i).val := by
  simp only [ofEquivPerm, applyNat, List.getD_ofFn]

theorem ofEquivPerm_valid {n : ℕ} (σ : Equiv.Perm (Fin n)) : (ofEquivPerm σ).Valid :=
  ⟨List.length_ofFn, List.nodup_ofFn.2 (Fin.val_injective.comp σ.injective), fun _ hx =>
    let ⟨i, hi⟩ := List.mem_ofFn.1 hx
    hi ▸ (σ i).isLt⟩

@[simp] theorem toEquivPerm_ofEquivPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofEquivPerm σ).toEquivPerm (ofEquivPerm_valid σ) = σ :=
  Equiv.ext fun i => Fin.ext ((toEquivPerm_apply _ _ i).trans (ofEquivPerm_applyNat σ i))

@[simp] theorem ofEquivPerm_toEquivPerm (p : FinPerm) (hp : p.Valid) :
    ofEquivPerm (p.toEquivPerm hp) = p :=
  FinPerm.ext rfl (List.ext_getElem (by rw [ofEquivPerm, List.length_ofFn, hp.1])
    fun _ _ _ => List.getElem_ofFn _)

/-! ### Executable group operations -/

/-- The concrete identity permutation on `Fin n`. -/
@[expose] def id (n : ℕ) : FinPerm := ⟨n, List.range n⟩

@[simp] theorem id_deg (n : ℕ) : (FinPerm.id n).deg = n := rfl

theorem id_valid (n : ℕ) : (FinPerm.id n).Valid :=
  ⟨List.length_range, List.nodup_range, fun _ h => List.mem_range.1 h⟩

@[simp] theorem id_applyNat {n i : ℕ} (hi : i < n) : (FinPerm.id n).applyNat i = i := by
  rw [FinPerm.id, applyNat, List.getD_eq_getElem _ _ (by simpa only [List.length_range] using hi),
    List.getElem_range]

@[simp] theorem toEquivPerm_id (n : ℕ) : (FinPerm.id n).toEquivPerm (id_valid n) = 1 :=
  Equiv.ext fun i => Fin.ext ((toEquivPerm_apply _ _ i).trans (id_applyNat i.isLt))

@[simp] theorem toPermAt_id (n : ℕ) : (FinPerm.id n).toPermAt (id_deg n) (id_valid n) = 1 :=
  Equiv.ext fun i => Fin.ext ((toPermAt_apply _ _ _ i).trans (id_applyNat i.isLt))

/-- Composition `(p.comp q)(i) = p(q(i))`, matching `Equiv.Perm` multiplication. -/
@[expose] def comp (p q : FinPerm) : FinPerm :=
  ⟨p.deg, (List.range p.deg).map fun i => p.applyNat (q.applyNat i)⟩

@[simp] theorem comp_deg (p q : FinPerm) : (p.comp q).deg = p.deg := rfl

@[simp] theorem comp_applyNat {p q : FinPerm} {i : ℕ} (hi : i < p.deg) :
    (p.comp q).applyNat i = p.applyNat (q.applyNat i) := by
  simp only [comp, applyNat, List.getD_map_range _ _ hi]

theorem comp_valid {p q : FinPerm} (hdeg : p.deg = q.deg) (hp : p.Valid) (hq : q.Valid) :
    (p.comp q).Valid := by
  have heq : p.comp q = ofEquivPerm (p.toEquivPerm hp * q.toPermAt hdeg.symm hq) := by
    refine FinPerm.ext rfl ((List.map_range_eq_ofFn _ _).trans ?_)
    exact congrArg List.ofFn (funext fun i => by
      simp only [Equiv.Perm.mul_apply, toEquivPerm_apply, toPermAt_apply])
  exact heq ▸ ofEquivPerm_valid _

theorem toPermAt_comp {n : ℕ} {p q : FinPerm} (hp_deg : p.deg = n) (hq_deg : q.deg = n)
    (hp : p.Valid) (hq : q.Valid) :
    (p.comp q).toPermAt ((comp_deg p q).trans hp_deg)
        (comp_valid (hp_deg.trans hq_deg.symm) hp hq) =
      p.toPermAt hp_deg hp * q.toPermAt hq_deg hq := by
  ext i
  rw [toPermAt_apply, comp_applyNat (i.isLt.trans_eq hp_deg.symm), Equiv.Perm.mul_apply,
    toPermAt_apply, toPermAt_apply]

theorem toEquivPerm_comp {p q : FinPerm} (hdeg : p.deg = q.deg) (hp : p.Valid) (hq : q.Valid) :
    (p.comp q).toEquivPerm (comp_valid hdeg hp hq) =
      p.toEquivPerm hp * q.toPermAt hdeg.symm hq :=
  (toPermAt_rfl (p.comp q) _).symm.trans
    ((toPermAt_comp rfl hdeg.symm hp hq).trans (by rw [toPermAt_rfl]))

/-- Concrete inverse of a permutation, tabulating `p.img.idxOf y` for `y < p.deg`. -/
@[expose] def inv (p : FinPerm) : FinPerm :=
  ⟨p.deg, (List.range p.deg).map fun y => p.img.idxOf y⟩

@[simp] theorem inv_deg (p : FinPerm) : p.inv.deg = p.deg := rfl

@[simp] theorem inv_applyNat {p : FinPerm} {y : ℕ} (hy : y < p.deg) :
    p.inv.applyNat y = p.img.idxOf y := by
  simp only [inv, applyNat, List.getD_map_range _ _ hy]

theorem inv_valid {p : FinPerm} (hp : p.Valid) : p.inv.Valid :=
  (FinPerm.ext rfl (List.map_range_eq_ofFn p.deg p.img.idxOf) :
    p.inv = ofEquivPerm (p.toEquivPerm hp)⁻¹) ▸ ofEquivPerm_valid _

@[simp] theorem toEquivPerm_inv {p : FinPerm} (hp : p.Valid) :
    p.inv.toEquivPerm (inv_valid hp) = (p.toEquivPerm hp)⁻¹ :=
  Equiv.ext fun y => Fin.ext ((toEquivPerm_apply _ _ y).trans (inv_applyNat y.isLt))

theorem toPermAt_inv {n : ℕ} {p : FinPerm} (hdeg : p.deg = n) (hp : p.Valid) :
    p.inv.toPermAt ((inv_deg p).trans hdeg) (inv_valid hp) = (p.toPermAt hdeg hp)⁻¹ := by
  subst hdeg
  exact (toPermAt_rfl p.inv _).trans ((toEquivPerm_inv hp).trans (by rw [toPermAt_rfl]))

/-! ### Polynomial-time certificates for `FinPerm` operations -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem computableInPolyTime_isValid {p : γ → FinPerm}
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => (p x).isValid) encIn encBool := by
  have himg : ComputableInPolyTime (fun x => (p x).img) encIn (encList encUnary) := by fun_prop
  have hdeg : ComputableInPolyTime (fun x => (p x).deg) encIn encUnary := by fun_prop
  have hnd : ComputableInPolyTime (fun x => decide (p x).img.Nodup) encIn encBool :=
    decide_nodup himg
  have hall : ComputableInPolyTime (fun x => (p x).img.all fun v => decide (v < (p x).deg))
      encIn encBool :=
    allWithInput (test := fun x v => decide (v < (p x).deg)) himg
      (by simpa only [Function.comp_def] using
        unary_lt' (snd encIn encUnary) (hdeg.comp (fst encIn encUnary)))
  polytime [FinPerm.isValid]

@[fun_prop] theorem computableInPolyTime_id {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => FinPerm.id (n x)) encIn encFinPerm := by polytime [FinPerm.id]

@[fun_prop] theorem computableInPolyTime_applyNat {p : γ → FinPerm} {i : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encFinPerm) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (p x).applyNat (i x)) encIn encUnary := by
  polytime [FinPerm.applyNat]

@[fun_prop] theorem computableInPolyTime_comp {p q : γ → FinPerm}
    (hp : ComputableInPolyTime p encIn encFinPerm)
    (hq : ComputableInPolyTime q encIn encFinPerm) :
    ComputableInPolyTime (fun x => (p x).comp (q x)) encIn encFinPerm := by
  polytime [FinPerm.comp]

@[fun_prop] theorem computableInPolyTime_inv {p : γ → FinPerm}
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => (p x).inv) encIn encFinPerm := by
  have hdeg : ComputableInPolyTime (fun x => (p x).deg) encIn encUnary := by fun_prop
  exact encFinPerm_mk_polyTime hdeg
    (mapWithInput (range.comp hdeg) (idxOfWithInput (by fun_prop) (snd encIn encUnary)))

end PolyTime

end FinPerm

/-! ### Permutation group generators -/

/-- A finite permutation group on `Fin deg` presented by concrete generators. -/
@[ext] structure PermGroupGen where
  /-- Degree `n` of the permuted domain `Fin n`. -/
  deg : ℕ
  /-- Concrete generating permutations. -/
  gens : List FinPerm
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `PermGroupGen` with unary-encoded `deg` (`encUnary`, load-bearing for
polynomial-time `G.deg`-step BFS iterations) followed by `encList encFinPerm`. -/
enc_structure encPermGroupGen : PermGroupGen where
  deg : encUnary,
  gens : (encList encFinPerm)

attribute [fun_prop] encPermGroupGen_deg_polyTime encPermGroupGen_gens_polyTime
  encPermGroupGen_mk_polyTime

namespace PermGroupGen

/-- A generator list is valid when every generator is a valid `FinPerm` of degree `G.deg`. -/
@[expose] def Valid (G : PermGroupGen) : Prop :=
  ∀ g ∈ G.gens, g.deg = G.deg ∧ g.Valid

/-- Subgroup of `Equiv.Perm (Fin G.deg)` generated by `G.gens`. -/
@[expose] def toSubgroup (G : PermGroupGen) (hG : G.Valid) : Subgroup (Equiv.Perm (Fin G.deg)) :=
  Subgroup.closure {σ | ∃ (g : FinPerm) (hg : g ∈ G.gens),
    σ = g.toPermAt (hG g hg).1 (hG g hg).2}

theorem mem_toSubgroup_of_mem_gens {G : PermGroupGen} (hG : G.Valid) {g : FinPerm}
    (hg : g ∈ G.gens) : g.toPermAt (hG g hg).1 (hG g hg).2 ∈ G.toSubgroup hG :=
  Subgroup.subset_closure ⟨g, hg, rfl⟩

end PermGroupGen

/-! ### Reusable encoded-size invariant for `FinPerm` -/

/-- Uniform size bound `≤ M` on a concrete permutation `p`'s degree, image length, and image
entries, ensuring `(encFinPerm p).length` stays quadratically bounded in `M`. -/
@[expose] def PermSizeBound (M : ℕ) (p : FinPerm) : Prop :=
  p.deg ≤ M ∧ p.img.length ≤ M ∧ ∀ v ∈ p.img, v ≤ M

namespace PermSizeBound

/-- `PermSizeBound` is monotone in the upper bound `M`. -/
theorem mono {M N : ℕ} {p : FinPerm} (hp : PermSizeBound M p) (hMN : M ≤ N) :
    PermSizeBound N p :=
  ⟨hp.1.trans hMN, hp.2.1.trans hMN, fun v hv => (hp.2.2 v hv).trans hMN⟩

/-- Any concrete permutation satisfies `PermSizeBound` at its own encoded length. -/
theorem of_encFinPerm (p : FinPerm) : PermSizeBound (encFinPerm p).length p := by
  have hdeg := encFinPerm_deg_length_le p
  have himg := encFinPerm_img_length_le p
  refine ⟨by enc_len at hdeg, (length_le_length_encList encUnary p.img).trans himg, fun v hv => ?_⟩
  have hv' := (SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
    p.img v hv).trans himg
  enc_len at hv'

/-- Every generator in `G.gens` satisfies `PermSizeBound` at `(encPermGroupGen G).length`. -/
theorem of_mem_permGroupGen {G : PermGroupGen} {g : FinPerm} (hg : g ∈ G.gens) :
    PermSizeBound (encPermGroupGen G).length g :=
  (of_encFinPerm g).mono <|
    (SizedListEncoding.length_elem_le (encA := encFinPerm) (encL := encList encFinPerm)
      G.gens g hg).trans (encPermGroupGen_gens_length_le G)

/-- `FinPerm.id n` satisfies `PermSizeBound M` whenever `n ≤ M`. -/
theorem id {M n : ℕ} (hn : n ≤ M) : PermSizeBound M (FinPerm.id n) :=
  ⟨hn, by simpa only [FinPerm.id, List.length_range] using hn,
    fun _ hv => (List.mem_range.1 hv).le.trans hn⟩

/-- Inversion `FinPerm.inv` preserves `PermSizeBound M`. -/
theorem inv {M : ℕ} {p : FinPerm} (hp : PermSizeBound M p) : PermSizeBound M p.inv :=
  ⟨hp.1, by simpa only [FinPerm.inv, List.length_map, List.length_range] using hp.1, fun _ hv =>
    let ⟨_, _, h⟩ := List.mem_map.1 hv
    h ▸ List.idxOf_le_length.trans hp.2.1⟩

/-- Composition `p.comp q` satisfies `PermSizeBound M` whenever the left factor `p` does,
regardless of `q` (even on malformed right factors). -/
theorem comp {M : ℕ} {p : FinPerm} (hp : PermSizeBound M p) (q : FinPerm) :
    PermSizeBound M (p.comp q) :=
  ⟨hp.1, by simpa only [FinPerm.comp, List.length_map, List.length_range] using hp.1, fun _ hv =>
    let ⟨_, _, h⟩ := List.mem_map.1 hv
    h ▸ List.getD_le_of_forall_le hp.2.2 _⟩

/-- `PermSizeBound M p` yields an explicit quadratic upper bound on `(encFinPerm p).length`. -/
theorem enc_length_le {M : ℕ} {p : FinPerm} (hp : PermSizeBound M p) :
    (encFinPerm p).length ≤ 2 * M + 1 + M * (2 * M + 1) := by
  have himg : (encList encUnary p.img).length ≤ M * (2 * M + 1) :=
    length_encList_unary_le hp.2.1 hp.2.2
  have hdeg : p.deg ≤ M := hp.1
  enc_len [encFinPerm_apply, encFinPermFields]

end PermSizeBound

/-! ### Certified BFS Schreier transversal -/

/-- An entry in a BFS Schreier transversal: an orbit point and an explicit witness in `⟨G⟩`. -/
@[ext] structure SchreierEntry where
  /-- Point in the orbit reached from the basepoint. -/
  point : ℕ
  /-- Concrete permutation in `⟨G⟩` sending the basepoint to `point`. -/
  witness : FinPerm
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SchreierEntry` with unary-encoded `point` (`encUnary`) followed by
`encFinPerm`. -/
enc_structure encSchreierEntry : SchreierEntry where
  point : encUnary,
  witness : encFinPerm

attribute [fun_prop] encSchreierEntry_point_polyTime encSchreierEntry_witness_polyTime
  encSchreierEntry_mk_polyTime

private def schreierInsert (n : ℕ) (acc : List SchreierEntry) (cand : SchreierEntry) :
    List SchreierEntry :=
  if decide (cand.point < n) && !(acc.any fun e => decide (e.point = cand.point)) then
    acc ++ [cand]
  else acc

private def schreierStep (G : PermGroupGen) (acc : List SchreierEntry) : List SchreierEntry :=
  let steps := G.gens ++ G.gens.map FinPerm.inv
  let cands := acc.flatMap fun e => steps.map fun s => ⟨s.applyNat e.point, s.comp e.witness⟩
  cands.foldl (schreierInsert G.deg) acc

private def schreierInit (G : PermGroupGen) (x : ℕ) : List SchreierEntry :=
  if decide (x < G.deg) then [⟨x, FinPerm.id G.deg⟩] else []

/-- Deterministic bounded-BFS Schreier transversal for the orbit of `x` under `G`, storing one
explicit coset representative per reached orbit point. -/
def schreierOrbit (G : PermGroupGen) (x : ℕ) : List SchreierEntry :=
  (schreierStep G)^[G.deg] (schreierInit G x)

/-- The list of orbit points collected by the BFS Schreier transversal `schreierOrbit`. -/
@[expose] def orbitPoints (G : PermGroupGen) (x : ℕ) : List ℕ :=
  (schreierOrbit G x).map SchreierEntry.point

@[simp] theorem schreierOrbit_of_ge_eq (G : PermGroupGen) {x : ℕ} (hx : G.deg ≤ x) :
    schreierOrbit G x = [] := by
  have hinit : schreierInit G x = [] := by
    unfold schreierInit
    rw [decide_eq_false (by omega)]
    rfl
  unfold schreierOrbit
  rw [hinit]
  exact Function.iterate_fixed (rfl : schreierStep G [] = []) G.deg

private theorem schreierInsert_eq_ite (n : ℕ) (acc : List SchreierEntry) (c : SchreierEntry) :
    schreierInsert n acc c =
      if c.point < n ∧ c.point ∉ acc.map SchreierEntry.point then acc ++ [c] else acc := by
  unfold schreierInsert
  refine if_congr ?_ rfl rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    List.mem_map, not_exists, not_and]

private theorem foldl_schreierInsert_prefix (n : ℕ) (cands acc : List SchreierEntry) :
    acc <+: cands.foldl (schreierInsert n) acc := by
  induction cands generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons c cs ih =>
    simp only [List.foldl_cons, schreierInsert_eq_ite]
    split_ifs
    · exact (List.prefix_append acc [c]).trans (ih _)
    · exact ih acc

private theorem schreierStep_prefix (G : PermGroupGen) (acc : List SchreierEntry) :
    acc <+: schreierStep G acc :=
  foldl_schreierInsert_prefix G.deg _ acc

private theorem mem_map_point_foldl_schreierInsert {n : ℕ} {cands acc : List SchreierEntry}
    {c : SchreierEntry} (hc : c ∈ cands) (hpt : c.point < n) :
    c.point ∈ (cands.foldl (schreierInsert n) acc).map SchreierEntry.point := by
  induction cands generalizing acc with
  | nil => cases hc
  | cons a cs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hc with rfl | hmem
    · refine ((foldl_schreierInsert_prefix n cs _).sublist.map _).subset ?_
      rw [schreierInsert_eq_ite]
      split_ifs with h
      · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, true_or, or_true]
      · exact not_not.1 fun hnot => h ⟨hpt, hnot⟩
    · exact ih hmem

private theorem foldl_schreierInsert_inv {n : ℕ} {P : SchreierEntry → Prop}
    {cands acc : List SchreierEntry} (hnd : (acc.map SchreierEntry.point).Nodup)
    (hacc : ∀ e ∈ acc, e.point < n ∧ P e) (hcands : ∀ c ∈ cands, P c) :
    ((cands.foldl (schreierInsert n) acc).map SchreierEntry.point).Nodup ∧
      ∀ e ∈ cands.foldl (schreierInsert n) acc, e.point < n ∧ P e := by
  induction cands generalizing acc with
  | nil => exact ⟨hnd, hacc⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, schreierInsert_eq_ite]
    have hcs : ∀ x ∈ cs, P x := fun x hx => hcands x (List.mem_cons_of_mem c hx)
    split_ifs with h
    · refine ih ?_ (fun e he => ?_) hcs
      · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append,
          List.nodup_singleton, true_and, List.mem_singleton, ne_eq, forall_eq]
        exact ⟨hnd, fun a ha heq => h.2 (heq ▸ ha)⟩
      · rcases List.mem_append.1 he with he | he
        · exact hacc e he
        · exact List.mem_singleton.1 he ▸ ⟨h.1, hcands c List.mem_cons_self⟩
    · exact ih hnd hacc hcs

private theorem iterate_schreierStep_inv {G : PermGroupGen} {P : SchreierEntry → Prop}
    {init : List SchreierEntry} (hnd0 : (init.map SchreierEntry.point).Nodup)
    (h0 : ∀ e ∈ init, e.point < G.deg ∧ P e)
    (hstep : ∀ e s, P e → s ∈ G.gens ++ G.gens.map FinPerm.inv →
      P ⟨s.applyNat e.point, s.comp e.witness⟩) (k : ℕ) :
    (((schreierStep G)^[k] init).map SchreierEntry.point).Nodup ∧
      ∀ e ∈ (schreierStep G)^[k] init, e.point < G.deg ∧ P e := by
  induction k with
  | zero => exact ⟨hnd0, h0⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine foldl_schreierInsert_inv ih.1 ih.2 fun c hc => ?_
    obtain ⟨e, he, hs⟩ := List.mem_flatMap.1 hc
    obtain ⟨s, hsmem, rfl⟩ := List.mem_map.1 hs
    exact hstep e s (ih.2 e he).2 hsmem

private theorem schreierInit_inv {G : PermGroupGen} {P : SchreierEntry → Prop} {x : ℕ}
    (h0 : x < G.deg → P ⟨x, FinPerm.id G.deg⟩) :
    ((schreierInit G x).map SchreierEntry.point).Nodup ∧
      ∀ e ∈ schreierInit G x, e.point < G.deg ∧ P e := by
  unfold schreierInit
  split_ifs with hx
  · exact ⟨List.nodup_singleton x, fun e he =>
      List.mem_singleton.1 he ▸ ⟨of_decide_eq_true hx, h0 (of_decide_eq_true hx)⟩⟩
  · exact ⟨List.nodup_nil, fun _ h => nomatch h⟩

/-- The orbit points returned by `schreierOrbit` have no duplicates. -/
theorem schreierOrbit_nodup_points (G : PermGroupGen) (x : ℕ) : (orbitPoints G x).Nodup :=
  have h := schreierInit_inv (G := G) (P := fun _ => True) (x := x) fun _ => trivial
  (iterate_schreierStep_inv h.1 h.2 (fun _ _ _ _ => trivial) G.deg).1

/-- Every entry produced by `schreierOrbit` has point strictly below `G.deg`. -/
theorem schreierOrbit_point_lt (G : PermGroupGen) (x : ℕ) (e : SchreierEntry)
    (he : e ∈ schreierOrbit G x) : e.point < G.deg :=
  have h := schreierInit_inv (G := G) (P := fun _ => True) (x := x) fun _ => trivial
  ((iterate_schreierStep_inv h.1 h.2 (fun _ _ _ _ => trivial) G.deg).2 e he).1

/-- Every entry `(y, w) ∈ schreierOrbit G x` carries a valid witness `w ∈ ⟨G⟩` sending `x ↦ y`. -/
theorem schreierOrbit_sound (G : PermGroupGen) (hG : G.Valid) (x : ℕ) (e : SchreierEntry)
    (he : e ∈ schreierOrbit G x) :
    ∃ (hdeg : e.witness.deg = G.deg) (hv : e.witness.Valid),
      e.witness.toPermAt hdeg hv ∈ G.toSubgroup hG ∧ e.witness.applyNat x = e.point := by
  let P : SchreierEntry → Prop := fun u =>
    x < G.deg ∧ ∃ (hdeg : u.witness.deg = G.deg) (hv : u.witness.Valid),
      u.witness.toPermAt hdeg hv ∈ G.toSubgroup hG ∧ u.witness.applyNat x = u.point
  have hinit := schreierInit_inv (G := G) (P := P) (x := x) fun hx => by
    refine ⟨hx, FinPerm.id_deg G.deg, FinPerm.id_valid G.deg, ?_, FinPerm.id_applyNat hx⟩
    rw [FinPerm.toPermAt_id]
    exact Subgroup.one_mem _
  refine ((iterate_schreierStep_inv hinit.1 hinit.2 ?_ G.deg).2 e he).2.2
  rintro u s ⟨hx, hdeg_w, hv_w, hmem_w, happ_w⟩ hsmem
  have hs : ∃ (hdeg_s : s.deg = G.deg) (hv_s : s.Valid),
      s.toPermAt hdeg_s hv_s ∈ G.toSubgroup hG := by
    rcases List.mem_append.1 hsmem with hgen | hinv
    · exact ⟨(hG s hgen).1, (hG s hgen).2, G.mem_toSubgroup_of_mem_gens hG hgen⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hinv
      refine ⟨(FinPerm.inv_deg g).trans (hG g hg).1, FinPerm.inv_valid (hG g hg).2, ?_⟩
      rw [FinPerm.toPermAt_inv (hG g hg).1 (hG g hg).2]
      exact Subgroup.inv_mem _ (G.mem_toSubgroup_of_mem_gens hG hg)
  obtain ⟨hdeg_s, hv_s, hmem_s⟩ := hs
  refine ⟨hx, (FinPerm.comp_deg s u.witness).trans hdeg_s,
    FinPerm.comp_valid (hdeg_s.trans hdeg_w.symm) hv_s hv_w, ?_, ?_⟩
  · rw [FinPerm.toPermAt_comp hdeg_s hdeg_w hv_s hv_w]
    exact Subgroup.mul_mem _ hmem_s hmem_w
  · rw [FinPerm.comp_applyNat (hx.trans_eq hdeg_s.symm), happ_w]

/-- The basepoint entry `⟨x, FinPerm.id G.deg⟩` lies in `schreierOrbit G x` when `x < G.deg`. -/
theorem self_mem_schreierOrbit (G : PermGroupGen) {x : ℕ} (hx : x < G.deg) :
    ⟨x, FinPerm.id G.deg⟩ ∈ schreierOrbit G x := by
  have hpre : ∀ k, schreierInit G x <+: (schreierStep G)^[k] (schreierInit G x) := fun k => by
    induction k with
    | zero => exact List.prefix_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (schreierStep_prefix G _)
  refine (hpre G.deg).subset ?_
  unfold schreierInit
  rw [decide_eq_true hx]
  exact List.mem_singleton_self _

private theorem iterate_schreierStep_fixed (G : PermGroupGen) {x : ℕ} (hx : x < G.deg) :
    schreierStep G (schreierOrbit G x) = schreierOrbit G x := by
  let f (k : ℕ) := (schreierStep G)^[k] (schreierInit G x)
  have hgrow : ∀ k, 1 + k ≤ (f k).length ∨ schreierStep G (f k) = f k := fun k => by
    induction k with
    | zero =>
      refine Or.inl ?_
      change 1 + 0 ≤ (schreierInit G x).length
      unfold schreierInit
      rw [decide_eq_true hx]
      exact le_rfl
    | succ k ih =>
      rw [show f (k + 1) = schreierStep G (f k) from Function.iterate_succ_apply' _ _ _]
      rcases ih with hlen | hfix
      · by_cases hlt : (f k).length < (schreierStep G (f k)).length
        · exact Or.inl (by omega)
        · have heq := ((schreierStep_prefix G (f k)).sublist.eq_of_length_le (by omega)).symm
          exact Or.inr (by rw [heq, heq])
      · exact Or.inr (by rw [hfix, hfix])
  have hbound : (schreierOrbit G x).length ≤ G.deg :=
    (List.length_map _).symm.trans_le <|
      List.length_le_of_nodup_lt (schreierOrbit_nodup_points G x) fun _ hy =>
        let ⟨e, he, h⟩ := List.mem_map.1 hy
        h ▸ schreierOrbit_point_lt G x e he
  exact (hgrow G.deg).resolve_left (by change ¬1 + G.deg ≤ (schreierOrbit G x).length; omega)

/-- `orbitPoints G x` captures the exact `MulAction.orbit` of `x` under `G.toSubgroup hG`. -/
theorem mem_orbitPoints_iff (G : PermGroupGen) (hG : G.Valid) {x : ℕ} (hx : x < G.deg) (y : ℕ) :
    y ∈ orbitPoints G x ↔
      ∃ hy : y < G.deg, (⟨y, hy⟩ : Fin G.deg) ∈ MulAction.orbit (G.toSubgroup hG) ⟨x, hx⟩ := by
  constructor
  · intro hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hdeg, hv, hmem, happ⟩ := schreierOrbit_sound G hG x e he
    exact ⟨schreierOrbit_point_lt G x e he, ⟨e.witness.toPermAt hdeg hv, hmem⟩,
      Fin.ext ((FinPerm.toPermAt_apply e.witness hdeg hv ⟨x, hx⟩).trans happ)⟩
  · rintro ⟨hy, ⟨⟨σ, hσ⟩, hact⟩⟩
    have hclosed : ∀ s ∈ G.gens ++ G.gens.map FinPerm.inv,
        ∀ (hdeg : s.deg = G.deg) (hv : s.Valid) (z : Fin G.deg),
          z.val ∈ orbitPoints G x → (s.toPermAt hdeg hv z).val ∈ orbitPoints G x := by
      intro s hs hdeg hv z hz
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hz
      have hlt := (s.toPermAt hdeg hv z).isLt
      rw [FinPerm.toPermAt_apply, ← heq] at hlt ⊢
      rw [orbitPoints, ← iterate_schreierStep_fixed G hx]
      exact mem_map_point_foldl_schreierInsert (c := ⟨s.applyNat e.point, s.comp e.witness⟩)
        (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨s, hs, rfl⟩⟩) hlt
    have hind : (∀ z : Fin G.deg, z.val ∈ orbitPoints G x → (σ z).val ∈ orbitPoints G x) ∧
        (∀ z : Fin G.deg, z.val ∈ orbitPoints G x → (σ⁻¹ z).val ∈ orbitPoints G x) := by
      refine Subgroup.closure_induction
        (motive := fun τ _ =>
          (∀ z : Fin G.deg, z.val ∈ orbitPoints G x → (τ z).val ∈ orbitPoints G x) ∧
          (∀ z : Fin G.deg, z.val ∈ orbitPoints G x → (τ⁻¹ z).val ∈ orbitPoints G x))
        ?_ ⟨fun _ h => h, fun _ h => h⟩
        (fun _ _ _ _ ha hb => ⟨fun z hz => ha.1 _ (hb.1 z hz),
          fun z hz => by simpa only [mul_inv_rev, Equiv.Perm.mul_apply] using hb.2 _ (ha.2 z hz)⟩)
        (fun _ _ ha => ⟨ha.2, fun z hz => by simpa only [inv_inv] using ha.1 z hz⟩) hσ
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨hclosed g (List.mem_append_left _ hg) (hG g hg).1 (hG g hg).2,
        fun z hz => by
          rw [← FinPerm.toPermAt_inv (hG g hg).1 (hG g hg).2]
          exact hclosed g.inv (List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩)) _ _ z hz⟩
    have hy_eq : (σ ⟨x, hx⟩ : ℕ) = y := congrArg Fin.val hact
    exact hy_eq ▸ hind.1 ⟨x, hx⟩ (List.mem_map.2 ⟨_, self_mem_schreierOrbit G hx, rfl⟩)

/-! ### Polynomial-time certificates for `schreierOrbit` and `orbitPoints` -/

private theorem computableInPolyTime_schreierStep :
    ComputableInPolyTime (fun p : PermGroupGen × List SchreierEntry => schreierStep p.1 p.2)
      (encProd encPermGroupGen (encList encSchreierEntry)) (encList encSchreierEntry) := by
  let mkCands : PermGroupGen × List SchreierEntry → List SchreierEntry := fun p =>
    p.2.flatMap fun e =>
      (p.1.gens ++ p.1.gens.map FinPerm.inv).map fun s => ⟨s.applyNat e.point, s.comp e.witness⟩
  have hcands : ComputableInPolyTime mkCands
      (encProd encPermGroupGen (encList encSchreierEntry)) (encList encSchreierEntry) := by
    polytime [mkCands]
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List SchreierEntry) × SchreierEntry => schreierInsert p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encSchreierEntry)) encSchreierEntry)
      (encList encSchreierEntry) := by
    have hlt := unary_lt'
      (input := encProd (encProd encUnary (encList encSchreierEntry)) encSchreierEntry)
      (left := fun p => p.2.point) (right := fun p => p.1.1) (by fun_prop) (by fun_prop)
    unfold schreierInsert
    exact ComputableInPolyTime.ite' (by polytime) (by polytime) (by polytime)
  exact foldlWith_of_bounded_growth (par := fun p : PermGroupGen × List SchreierEntry => p.1.deg)
    (list := mkCands) (init := fun p : PermGroupGen × List SchreierEntry => p.2)
    (step := schreierInsert) (by polytime) hcands (by polytime) hstep
    (growth := fun p => 2 * (encList encSchreierEntry (mkCands p)).length + 1) (by growth_poly)
    (fun p acc cand hcand => by
      have helem := SizedListEncoding.length_elem_le (encA := encSchreierEntry)
        (encL := encList encSchreierEntry) _ cand hcand
      rw [schreierInsert_eq_ite]
      split_ifs
      · enc_len [encList_append]
      · omega)

private theorem encList_schreierEntry_length_le (G : PermGroupGen) {acc : List SchreierEntry}
    (hnd : (acc.map SchreierEntry.point).Nodup)
    (hacc : ∀ e ∈ acc, e.point < G.deg ∧ PermSizeBound (encPermGroupGen G).length e.witness) :
    (encList encSchreierEntry acc).length ≤
      (encPermGroupGen G).length *
        (2 * (4 * (encPermGroupGen G).length + 2 +
          (encPermGroupGen G).length * (2 * (encPermGroupGen G).length + 1)) + 1) := by
  set L := (encPermGroupGen G).length
  have hdegL : G.deg ≤ L := by
    have h := encPermGroupGen_deg_length_le G
    enc_len at h
  have hlen : acc.length ≤ G.deg :=
    (List.length_map _).symm.trans_le <|
      List.length_le_of_nodup_lt hnd fun _ hy =>
        let ⟨e, he, h⟩ := List.mem_map.1 hy
        h ▸ (hacc e he).1
  refine length_encList_le_mul encSchreierEntry (hlen.trans hdegL) fun e he => ?_
  have hw := (hacc e he).2.enc_length_le
  have hptL : e.point ≤ L := (hacc e he).1.le.trans hdegL
  enc_len [encSchreierEntry_apply, encSchreierEntryFields]

/-- `schreierOrbit` is computable in polynomial time on `PermGroupGen × ℕ`. -/
theorem computableInPolyTime_schreierOrbit :
    ComputableInPolyTime (fun p : PermGroupGen × ℕ => schreierOrbit p.1 p.2)
      (encProd encPermGroupGen encUnary) (encList encSchreierEntry) := by
  have hinit : ComputableInPolyTime (fun p : PermGroupGen × ℕ => schreierInit p.1 p.2)
      (encProd encPermGroupGen encUnary) (encList encSchreierEntry) :=
    (unary_lt' (snd encPermGroupGen encUnary) (by fun_prop)).ite' (by polytime) (const [])
  exact (iterateWith_spec
    (par := fun p : PermGroupGen × ℕ => p.1) (count := fun p : PermGroupGen × ℕ => p.1.deg)
    (init := fun p : PermGroupGen × ℕ => schreierInit p.1 p.2) (step := schreierStep)
    (by polytime) (by polytime) hinit computableInPolyTime_schreierStep
    (fun p _ acc => (acc.map SchreierEntry.point).Nodup ∧
      ∀ e ∈ acc, e.point < p.1.deg ∧ PermSizeBound (encPermGroupGen p.1).length e.witness)
    (fun p => schreierInit_inv fun _ => by
      have h := encPermGroupGen_deg_length_le p.1
      exact PermSizeBound.id (by enc_len at h))
    (fun p _ acc _ hinv => foldl_schreierInsert_inv hinv.1 hinv.2 fun c hc => by
      obtain ⟨_, _, hs⟩ := List.mem_flatMap.1 hc
      obtain ⟨s, hsmem, rfl⟩ := List.mem_map.1 hs
      rcases List.mem_append.1 hsmem with hg | hinv'
      · exact (PermSizeBound.of_mem_permGroupGen hg).comp _
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hinv'
        exact (PermSizeBound.of_mem_permGroupGen hg).inv.comp _)
    (size := fun p =>
      let L := (encPermGroupGen p.1).length
      L * (2 * (4 * L + 2 + L * (2 * L + 1)) + 1))
    (by growth_poly)
    (fun p _ acc _ hinv => encList_schreierEntry_length_le p.1 hinv.1 hinv.2)).1

@[fun_prop] theorem computableInPolyTime_schreierOrbit_comp {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {x : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => schreierOrbit (G a) (x a)) encIn (encList encSchreierEntry) :=
  computableInPolyTime_schreierOrbit.comp (hG.prod hx)

/-- `orbitPoints` is computable in polynomial time on `PermGroupGen × ℕ`. -/
theorem computableInPolyTime_orbitPoints :
    ComputableInPolyTime (fun p : PermGroupGen × ℕ => orbitPoints p.1 p.2)
      (encProd encPermGroupGen encUnary) (encList encUnary) := by
  polytime [orbitPoints]

@[fun_prop] theorem computableInPolyTime_orbitPoints_comp {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {x : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => orbitPoints (G a) (x a)) encIn (encList encUnary) :=
  computableInPolyTime_orbitPoints.comp (hG.prod hx)

end Cslib.Algorithms.GraphIsomorphism.Babai
