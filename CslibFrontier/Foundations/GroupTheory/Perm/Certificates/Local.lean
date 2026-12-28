/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Affected
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Local Certificates and Beard Construction for Babai's Algorithm

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It formalizes Babai's Section 10.1 (Helfgott, Bajpai, and Dona
Section 6.1) local-certificate procedure for a permutation group `G ≤ Equiv.Perm Ω`, a
representation `φ : G →* Equiv.Perm Γ`, a test set `A : Finset Γ`, and a string `x : Ω → L`:

* **Test-set stabilizers and window automorphisms:** `stabA φ A` is the setwise stabilizer `G_A`
  of `A` under `φ`, `psiA φ A : stabA φ A →* Equiv.Perm A` restricts `φ` to `A`, `autW H W x` is
  the subgroup of `H` preserving both the window `W` and the string `x` on `W`, and `autG x` is
  `Aut_G(x)`. The test set `A` is *full* (`IsFull φ A x`) if
  `alternatingGroup A ≤ psiA(Aut_{G_A}(x))`.
* **The beard iteration (`BeardState`, `beardStep`, `beard`, `beardW`, `beardH`):** starting from
  `(∅, ⊤)`, each step adds the points affected by the current subgroup whenever its `psiA`-image
  is a giant, and shrinks the subgroup to window automorphisms of `x` on the enlarged window. The
  iteration stabilizes within `|Ω|` steps (`beard_stable`), retains all global automorphisms in
  `G_A` (`autW_univ_le_beard`), yields `beardH φ A x = autW ⊤ (beardW φ A x) x` (`beardH_eq_autW`),
  and captures all affected points whenever the final group is a giant (`aff_subset_beardW`).
* **Local certificates and fullness decision** ([Babai2017GraphIsomorphism], Theorem 10.1.3,
  Claims 10.1.6 and 10.1.7, Corollary 8.3.7): under `Thresholds K |Ω| |A|`, `certK φ A x`
  certifies fullness (`cert_full`), `certM φ A x` certifies non-fullness (`cert_nonFull`), fullness
  is decided exactly by whether `beardH φ A x` is a giant on `A` (`isFull_iff`), and the kernel of
  `psiA` splits affected orbits by a factor of `|A|` (`kernel_orbit`).

## Main definitions

* `Cslib.GroupTheory.Perm.Certificates.stabA`, `psiA`: setwise stabilizer of a test set `A ⊆ Γ`
  and its restricted action `G_A →* Equiv.Perm A`.
* `Cslib.GroupTheory.Perm.Certificates.autW`, `autG`: window automorphism subgroups and global
  string automorphisms.
* `Cslib.GroupTheory.Perm.Certificates.aff`, `IsGiantOn`, `IsFull`: affected points for `H ≤ G_A`,
  giantness on `A`, and fullness of a test set.
* `Cslib.GroupTheory.Perm.Certificates.BeardState`, `beardStep`, `beard`, `beardW`, `beardH`:
  named-field state and iteration of Babai's `LocalCertificates` beard procedure.
* `Cslib.GroupTheory.Perm.Certificates.Thresholds`, `certK`, `certM`: threshold assumptions and
  the fullness / non-fullness certificate subgroups.

## Main results

* `Cslib.GroupTheory.Perm.Certificates.smul_mem_aff`, `beard_stable`, `autW_univ_le_beard`,
  `beardH_eq_autW`, `aff_subset_beardW`: invariance, termination within `|Ω|` rounds, and
  fixed-point characterization of the beard construction.
* `Cslib.GroupTheory.Perm.Certificates.Thresholds.lt`, `cert_full`, `cert_nonFull`, `isFull_iff`,
  `kernel_orbit`: derived factorial-degree ceiling, Babai Theorem 10.1.3, Claims 10.1.6 and
  10.1.7, and the Corollary 8.3.7 orbit drop.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/Certificates/Basic.lean, lean/GraphIso/Certificates/Beard.lean, and
  lean/GraphIso/Certificates/Local.lean.
  Modifications (Apache-2.0 Section 4(b)): consolidated into `Cslib.GroupTheory.Perm.Certificates`
  on Lean 4.38, replaced raw product pairs `(W, H)` with the named-field structure `BeardState`
  (zero `.1`/`.2` projection chains), reused
  `AltQuotient.alternatingGroup_le_map_inf_stabilizer_smul`, replaced the redundant `lt` field of
  `Thresholds` with the derived theorem `Thresholds.lt`, kept `AltQuotient.Affected` as a
  proof-only import, minimized `@[expose]` and unused typeclass hypotheses, added scoped
  `simp`/`grind` APIs, and added boundary witnesses.
* [Babai2017GraphIsomorphism]: Section 10.1 (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: permutation-group stabilizers and orbits.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.Perm.Certificates

open Equiv MulAction Cslib.GroupTheory.Perm.AltQuotient
open scoped Pointwise

/-! ### 1. Test-set stabilizers, window automorphisms, and fullness -/

section Setting

variable {Ω Γ : Type*} [DecidableEq Γ] {G : Subgroup (Perm Ω)} (φ : G →* Perm Γ)

/-- The setwise stabilizer `G_A` of a test set `A ⊆ Γ` under `φ : G →* Equiv.Perm Γ`. -/
def stabA (A : Finset Γ) : Subgroup G :=
  (stabilizer (Perm Γ) A).comap φ

/-- Membership characterization for `stabA φ A`. -/
@[simp, scoped grind =] theorem mem_stabA {A : Finset Γ} {g : G} :
    g ∈ stabA φ A ↔ φ g • A = A :=
  Iff.rfl

/-- The restriction homomorphism `ψ_A : G_A →* Equiv.Perm A` induced by `φ`. -/
def psiA (A : Finset Γ) : stabA φ A →* Perm A where
  toFun g := (φ g).subtypePerm (p := fun a => a ∈ A) (fun a => by
    have key (f : Perm Γ) (hf : f • A = A) : f • a ∈ A ↔ a ∈ A := by
      conv_lhs => rw [← hf]
      exact Finset.smul_mem_smul_finset_iff f
    exact key _ g.property)
  map_one' := by
    ext a
    simp only [Perm.subtypePerm_apply, Subgroup.coe_one, map_one, Perm.coe_one, id_eq]
  map_mul' g h := by
    ext a
    simp only [Perm.subtypePerm_apply, Subgroup.coe_mul, map_mul, Perm.mul_apply]

/-- Applying `psiA φ A g` agrees with applying `φ g` on `Γ`. -/
@[simp, scoped grind =] theorem psiA_apply_coe {A : Finset Γ} (g : stabA φ A) (a : A) :
    (psiA φ A g a : Γ) = φ g a := by
  rfl

/-- `Aut_H(x^W)`: elements of `H` mapping the window `W` onto itself and preserving `x` on `W`. -/
def autW {M : Type*} [Group M] [MulAction M Ω] {L : Type*} (H : Subgroup M) (W : Set Ω)
    (x : Ω → L) : Subgroup M where
  carrier := {h | h ∈ H ∧ h • W = W ∧ ∀ i ∈ W, x (h • i) = x i}
  one_mem' := ⟨H.one_mem, one_smul _ _, fun _ _ => by rw [one_smul]⟩
  mul_mem' := by
    rintro a b ⟨ha, haW, hax⟩ ⟨hb, hbW, hbx⟩
    refine ⟨H.mul_mem ha hb, by rw [mul_smul, hbW, haW], fun i hi => ?_⟩
    have hbi : b • i ∈ W := hbW ▸ Set.smul_mem_smul_set hi
    rw [mul_smul, hax _ hbi, hbx i hi]
  inv_mem' := by
    rintro a ⟨ha, haW, hax⟩
    have haW' : a⁻¹ • W = W := by rw [inv_smul_eq_iff, haW]
    refine ⟨H.inv_mem ha, haW', fun i hi => ?_⟩
    have hai : a⁻¹ • i ∈ W := haW' ▸ Set.smul_mem_smul_set hi
    rw [← hax _ hai, smul_inv_smul]

/-- Membership characterization for `autW H W x`. -/
@[simp, scoped grind =] theorem mem_autW {M : Type*} [Group M] [MulAction M Ω] {L : Type*}
    {H : Subgroup M} {W : Set Ω} {x : Ω → L} {h : M} :
    h ∈ autW H W x ↔ h ∈ H ∧ h • W = W ∧ ∀ i ∈ W, x (h • i) = x i :=
  Iff.rfl

/-- `autW H W x` is a subgroup of `H`. -/
theorem autW_le {M : Type*} [Group M] [MulAction M Ω] {L : Type*}
    {H : Subgroup M} {W : Set Ω} {x : Ω → L} : autW H W x ≤ H :=
  fun _ hh => (mem_autW.1 hh).1

scoped grind_pattern autW_le => autW H W x

/-- `autW` is monotone in the ambient subgroup. -/
theorem autW_mono {M : Type*} [Group M] [MulAction M Ω] {L : Type*}
    {H H' : Subgroup M} {W : Set Ω} {x : Ω → L} (hH : H ≤ H') :
    autW H W x ≤ autW H' W x := fun _ hh => by
  obtain ⟨hhH, hhW, hhx⟩ := mem_autW.1 hh
  exact mem_autW.2 ⟨hH hhH, hhW, hhx⟩

/-- A subgroup already respecting `x` on `W` equals its own window automorphism subgroup. -/
theorem autW_eq_self {M : Type*} [Group M] [MulAction M Ω] {L : Type*}
    {H : Subgroup M} {W : Set Ω} {x : Ω → L} (hH : H ≤ autW ⊤ W x) :
    autW H W x = H :=
  le_antisymm autW_le fun _ hh => by
    obtain ⟨-, hhW, hhx⟩ := mem_autW.1 (hH hh)
    exact mem_autW.2 ⟨hh, hhW, hhx⟩

private theorem smul_set_eq_of_forall {M : Type*} [Group M] [MulAction M Ω] {H : Subgroup M}
    {W : Set Ω} (hW : ∀ h ∈ H, ∀ i ∈ W, h • i ∈ W) {h : M} (hh : h ∈ H) : h • W = W := by
  apply Set.Subset.antisymm
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Set.mem_smul_set.1 hj
    exact hW h hh i hi
  · intro i hi
    exact Set.mem_smul_set.2 ⟨h⁻¹ • i, hW _ (H.inv_mem hh) i hi, smul_inv_smul h i⟩

/-- Global string automorphism subgroup `Aut_G(x)` inside `G`. -/
def autG {L : Type*} (x : Ω → L) : Subgroup G :=
  autW ⊤ Set.univ x

/-- Membership characterization for `autG x`. -/
@[simp, scoped grind =] theorem mem_autG {L : Type*} {x : Ω → L} {g : G} :
    g ∈ autG x ↔ ∀ i : Ω, x (g • i) = x i := by
  simp only [autG, mem_autW, Subgroup.mem_top, Set.smul_set_univ, Set.mem_univ, forall_true_left,
    true_and]

/-- The points of `Ω` affected by `H ≤ G_A` with respect to `psiA φ A` (Babai Definition 10.1.4). -/
def aff (A : Finset Γ) (H : Subgroup (stabA φ A)) : Set Ω :=
  {i | ¬ alternatingGroup A ≤ (H ⊓ stabilizer (stabA φ A) i).map (psiA φ A)}

/-- Membership characterization for `aff φ A H`. -/
@[simp, scoped grind =] theorem mem_aff {A : Finset Γ} {H : Subgroup (stabA φ A)} {i : Ω} :
    i ∈ aff φ A H ↔ ¬ alternatingGroup A ≤ (H ⊓ stabilizer (stabA φ A) i).map (psiA φ A) :=
  Iff.rfl

/-- `IsGiantOn φ A H`: `psiA φ A` maps `H ≤ G_A` onto a subgroup containing `alternatingGroup A`. -/
def IsGiantOn (A : Finset Γ) (H : Subgroup (stabA φ A)) : Prop :=
  alternatingGroup A ≤ H.map (psiA φ A)

/-- Characterization of `IsGiantOn φ A H`. -/
@[simp, scoped grind =] theorem isGiantOn_iff {A : Finset Γ} {H : Subgroup (stabA φ A)} :
    IsGiantOn φ A H ↔ alternatingGroup A ≤ H.map (psiA φ A) :=
  Iff.rfl

/-- `A` is **full** with respect to `x` (Babai Definition 10.1.2): the string automorphisms of `x`
in `G_A` induce a giant on `A`. -/
def IsFull {L : Type*} (A : Finset Γ) (x : Ω → L) : Prop :=
  alternatingGroup A ≤ (autW (⊤ : Subgroup (stabA φ A)) Set.univ x).map (psiA φ A)

/-- Characterization of `IsFull φ A x`. -/
@[simp, scoped grind =] theorem isFull_iff_le {L : Type*} {A : Finset Γ} {x : Ω → L} :
    IsFull φ A x ↔
      alternatingGroup A ≤ (autW (⊤ : Subgroup (stabA φ A)) Set.univ x).map (psiA φ A) :=
  Iff.rfl

end Setting

/-! ### 2. The beard construction (Babai Section 10.1, LocalCertificates) -/

section Beard

variable {Ω Γ : Type*} [DecidableEq Γ] {G : Subgroup (Perm Ω)} (φ : G →* Perm Γ) {L : Type*}

/-- The affected points `aff φ A H` are preserved under the action of `H`. -/
theorem smul_mem_aff {A : Finset Γ} {H : Subgroup (stabA φ A)} {h : stabA φ A} (hh : h ∈ H)
    {i : Ω} (hi : i ∈ aff φ A H) : h • i ∈ aff φ A H := fun hc =>
  hi (by simpa only [inv_smul_smul] using
    alternatingGroup_le_map_inf_stabilizer_smul (psiA φ A) (H.inv_mem hh) hc)

private theorem smul_newPoints {A : Finset Γ} {H : Subgroup (stabA φ A)} {h : stabA φ A}
    (hh : h ∈ H) :
    h • {i | IsGiantOn φ A H ∧ i ∈ aff φ A H} = {i | IsGiantOn φ A H ∧ i ∈ aff φ A H} :=
  smul_set_eq_of_forall (H := H) (W := {i | IsGiantOn φ A H ∧ i ∈ aff φ A H})
    (fun _ hh' _ hi => ⟨hi.1, smul_mem_aff φ hh' hi.2⟩) hh

/-- State of Babai's beard iteration on test set `A`: current invariant window `window` and
subgroup `group ≤ stabA φ A`. -/
@[ext] structure BeardState {Ω Γ : Type*} [DecidableEq Γ] {G : Subgroup (Perm Ω)}
    (φ : G →* Perm Γ) (A : Finset Γ) where
  /-- Current invariant window of points in `Ω`. -/
  window : Set Ω
  /-- Current subgroup of `stabA φ A` preserving the string on `window`. -/
  group : Subgroup (stabA φ A)

/-- One step of the beard iteration: enlarge the window by affected points while the current group
is a giant on `A`, then restrict to window automorphisms of `x`. -/
def beardStep (A : Finset Γ) (x : Ω → L) (s : BeardState φ A) : BeardState φ A :=
  let W := s.window ∪ {i | IsGiantOn φ A s.group ∧ i ∈ aff φ A s.group}
  ⟨W, autW s.group W x⟩

/-- The beard state `(W_n, H_n)` after `n` steps starting from `(∅, ⊤)`. -/
def beard (A : Finset Γ) (x : Ω → L) (n : ℕ) : BeardState φ A :=
  (beardStep φ A x)^[n] ⟨∅, ⊤⟩

/-- The final beard window `W(A)` after `|Ω|` steps. -/
def beardW [Fintype Ω] (A : Finset Γ) (x : Ω → L) : Set Ω :=
  (beard φ A x (Fintype.card Ω)).window

/-- The final beard subgroup `H(A)` after `|Ω|` steps. -/
def beardH [Fintype Ω] (A : Finset Γ) (x : Ω → L) : Subgroup (stabA φ A) :=
  (beard φ A x (Fintype.card Ω)).group

/-- Window component of `beardStep`. -/
@[simp, scoped grind =] theorem beardStep_window (A : Finset Γ) (x : Ω → L)
    (s : BeardState φ A) :
    (beardStep φ A x s).window =
      s.window ∪ {i | IsGiantOn φ A s.group ∧ i ∈ aff φ A s.group} := by
  rfl

/-- Group component of `beardStep`. -/
@[simp, scoped grind =] theorem beardStep_group (A : Finset Γ) (x : Ω → L)
    (s : BeardState φ A) :
    (beardStep φ A x s).group = autW s.group (beardStep φ A x s).window x := by
  rfl

/-- Unfolding equation for `beardW`. -/
theorem beardW_eq [Fintype Ω] (A : Finset Γ) (x : Ω → L) :
    beardW φ A x = (beard φ A x (Fintype.card Ω)).window := by
  rfl

/-- Unfolding equation for `beardH`. -/
theorem beardH_eq [Fintype Ω] (A : Finset Γ) (x : Ω → L) :
    beardH φ A x = (beard φ A x (Fintype.card Ω)).group := by
  rfl

/-- Initial beard state at step `0`. -/
@[simp, scoped grind =] theorem beard_zero (A : Finset Γ) (x : Ω → L) :
    beard φ A x 0 = ⟨∅, ⊤⟩ := by
  rfl

/-- Recursive step equation for `beard`. -/
theorem beard_succ (A : Finset Γ) (x : Ω → L) (n : ℕ) :
    beard φ A x (n + 1) = beardStep φ A x (beard φ A x n) :=
  Function.iterate_succ_apply' _ _ _

/-- Window recurrence for the beard iteration. -/
@[simp, scoped grind =] theorem beard_window_succ (A : Finset Γ) (x : Ω → L) (n : ℕ) :
    (beard φ A x (n + 1)).window = (beard φ A x n).window ∪
      {i | IsGiantOn φ A (beard φ A x n).group ∧ i ∈ aff φ A (beard φ A x n).group} := by
  rw [beard_succ]
  rfl

/-- Group recurrence for the beard iteration. -/
@[simp, scoped grind =] theorem beard_group_succ (A : Finset Γ) (x : Ω → L) (n : ℕ) :
    (beard φ A x (n + 1)).group = autW (beard φ A x n).group (beard φ A x (n + 1)).window x := by
  rw [beard_succ]
  rfl

/-- The beard window is monotone in the iteration index. -/
theorem beardW_mono (A : Finset Γ) (x : Ω → L) : Monotone fun n => (beard φ A x n).window :=
  monotone_nat_of_le_succ fun n => by
    change (beard φ A x n).window ⊆ (beard φ A x (n + 1)).window
    rw [beard_window_succ]
    exact Set.subset_union_left

/-- At every step, the beard subgroup respects `x` on the current beard window. -/
theorem beardH_le_autW (A : Finset Γ) (x : Ω → L) (n : ℕ) :
    (beard φ A x n).group ≤ autW ⊤ (beard φ A x n).window x := by
  cases n with
  | zero => exact fun _ _ => mem_autW.2 ⟨Subgroup.mem_top _, Set.smul_set_empty, fun _ h => h.elim⟩
  | succ n =>
    rw [beard_group_succ]
    exact autW_mono le_top

private theorem smul_beardW_succ (A : Finset Γ) (x : Ω → L) {n : ℕ} {h : stabA φ A}
    (hh : h ∈ (beard φ A x n).group) :
    h • (beard φ A x (n + 1)).window = (beard φ A x (n + 1)).window := by
  obtain ⟨-, hW, -⟩ := mem_autW.1 (beardH_le_autW φ A x n hh)
  rw [beard_window_succ, Set.smul_set_union, hW, smul_newPoints φ hh]

private theorem beard_add_of_window (A : Finset Γ) (x : Ω → L) {n : ℕ}
    (hW : (beard φ A x (n + 1)).window = (beard φ A x n).window) (m : ℕ) :
    beard φ A x (n + m) = beard φ A x n := by
  have hf : beard φ A x (n + 1) = beard φ A x n := by
    refine BeardState.ext hW ?_
    rw [beard_group_succ, hW]
    exact autW_eq_self (beardH_le_autW φ A x n)
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, beard_succ, ih, ← beard_succ, hf]

/-- On a finite domain `Ω`, the beard window cannot grow at step `|Ω|`. -/
theorem beardW_card_succ [Fintype Ω] (A : Finset Γ) (x : Ω → L) :
    (beard φ A x (Fintype.card Ω + 1)).window = (beard φ A x (Fintype.card Ω)).window := by
  set N := Fintype.card Ω
  by_contra hne
  have hgrow : ∀ n ≤ N, (beard φ A x n).window ⊂ (beard φ A x (n + 1)).window := by
    intro n hn
    refine (beardW_mono φ A x (Nat.le_succ n)).ssubset_of_ne fun h => hne ?_
    have h1 := beard_add_of_window φ A x h.symm (N + 1 - n)
    have h2 := beard_add_of_window φ A x h.symm (N - n)
    rw [show n + (N + 1 - n) = N + 1 by omega] at h1
    rw [show n + (N - n) = N by omega] at h2
    rw [h1, h2]
  have hcard : ∀ n ≤ N + 1, n ≤ (beard φ A x n).window.ncard := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (ih (by omega)).trans_lt (Set.ncard_lt_ncard (hgrow n (by omega)))
  have hle := (hcard (N + 1) le_rfl).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

/-- **Stabilization of the beard:** the beard state is constant from step `|Ω|` onward. -/
theorem beard_stable [Fintype Ω] (A : Finset Γ) (x : Ω → L) (j : ℕ) :
    beard φ A x (Fintype.card Ω + j) = beard φ A x (Fintype.card Ω) :=
  beard_add_of_window φ A x (beardW_card_succ φ A x) j

/-- Every string automorphism of `x` in `G_A` survives at every step of the beard iteration. -/
theorem autW_univ_le_beard (A : Finset Γ) (x : Ω → L) (n : ℕ) :
    autW (⊤ : Subgroup (stabA φ A)) Set.univ x ≤ (beard φ A x n).group := by
  intro g hg
  obtain ⟨-, -, hgx⟩ := mem_autW.1 hg
  induction n with
  | zero => exact Subgroup.mem_top g
  | succ n ih =>
    rw [beard_group_succ]
    exact mem_autW.2 ⟨ih, smul_beardW_succ φ A x ih, fun i _ => hgx i (Set.mem_univ i)⟩

/-- **Final beard group characterization:** `beardH φ A x = Aut_{G_A}(x^{W(A)})`. -/
theorem beardH_eq_autW [Fintype Ω] (A : Finset Γ) (x : Ω → L) :
    beardH φ A x = autW ⊤ (beardW φ A x) x := by
  refine le_antisymm (beardH_le_autW φ A x _) fun g hg => ?_
  obtain ⟨-, -, hgx⟩ := mem_autW.1 hg
  have key : ∀ n ≤ Fintype.card Ω, g ∈ (beard φ A x n).group := by
    intro n hn
    induction n with
    | zero => exact Subgroup.mem_top g
    | succ n ih =>
      have ih' := ih (by omega)
      rw [beard_group_succ]
      exact mem_autW.2 ⟨ih', smul_beardW_succ φ A x ih',
        fun i hi => hgx i (beardW_mono φ A x hn hi)⟩
  exact key _ le_rfl

/-- If the final beard group is a giant on `A`, every point it affects already lies in `W(A)`. -/
theorem aff_subset_beardW [Fintype Ω] (A : Finset Γ) (x : Ω → L)
    (h : IsGiantOn φ A (beardH φ A x)) :
    aff φ A (beardH φ A x) ⊆ beardW φ A x := by
  intro i hi
  have h1 := beardW_card_succ φ A x
  rw [beard_window_succ] at h1
  rw [beardW, ← h1]
  exact Set.mem_union_right _ ⟨h, hi⟩

end Beard

/-! ### 3. Local certificates and fullness decision (Babai Theorem 10.1.3) -/

section LocalCertificates

private theorem exists_permGroup {Ω Λ : Type*} {G : Subgroup (Perm Ω)} {S : Subgroup G}
    (H : Subgroup S) (ψ : S →* Perm Λ) :
    ∃ (P : Subgroup (Perm Ω)) (ρ : P →* Perm Λ),
      ρ.range = H.map ψ ∧
      (∀ i : Ω, (stabilizer P i).map ρ = (H ⊓ stabilizer S i).map ψ) ∧
      (∀ D : Set Ω, (fixingSubgroup P D).map ρ = (H ⊓ fixingSubgroup S D).map ψ) ∧
      (∀ i : Ω, orbit P i = orbit H i) ∧
      (∀ i : Ω, orbit ρ.ker i = orbit ↥(H ⊓ ψ.ker) i) := by
  let ι : S →* Perm Ω := G.subtype.comp S.subtype
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  let e := H.equivMapOfInjective ι hι
  let ρ : H.map ι →* Perm Λ := (ψ.comp H.subtype).comp e.symm.toMonoidHom
  have hρ : ∀ h : H, ρ (e h) = ψ h := fun h => by
    simp only [ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      Subgroup.coe_subtype]
  have hmap : ∀ (Q : Subgroup (H.map ι)) (R : Subgroup S),
      (∀ h : H, e h ∈ Q ↔ (h : S) ∈ R) → Q.map ρ = (H ⊓ R).map ψ := by
    intro Q R hQR
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h, rfl⟩ := e.surjective p
      exact ⟨h, ⟨h.property, (hQR h).1 hp⟩, (hρ h).symm⟩
    · rintro ⟨s, ⟨hsH, hsR⟩, rfl⟩
      exact ⟨e ⟨s, hsH⟩, (hQR ⟨s, hsH⟩).2 hsR, hρ ⟨s, hsH⟩⟩
  refine ⟨H.map ι, ρ, ?_, fun _ => hmap _ _ fun _ => Iff.rfl,
    fun _ => hmap _ _ fun _ => Iff.rfl, fun _ => ?_, fun _ => ?_⟩
  · rw [MonoidHom.range_eq_map, hmap ⊤ ⊤ fun _ => Iff.rfl, inf_top_eq]
  · ext j
    simp only [mem_orbit_iff]
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨h, rfl⟩ := e.surjective p
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨e h, rfl⟩
  · ext j
    simp only [mem_orbit_iff]
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨h, rfl⟩ := e.surjective p
      refine ⟨⟨h, h.property, MonoidHom.mem_ker.2 ?_⟩, rfl⟩
      rw [← hρ]
      exact MonoidHom.mem_ker.1 hp
    · rintro ⟨⟨s, hsH, hsK⟩, rfl⟩
      refine ⟨⟨e ⟨s, hsH⟩, ?_⟩, rfl⟩
      rw [MonoidHom.mem_ker, hρ]
      exact hsK

variable {Ω Γ : Type*} [Fintype Ω] [DecidableEq Γ] {G : Subgroup (Perm Ω)} (φ : G →* Perm Γ)
  {L : Type*}

/-- Threshold hypotheses connecting `AltQuotientIso K`, domain degree `n`, and test-set size `k`. -/
structure Thresholds (K : ℕ → ℕ) (n k : ℕ) : Prop where
  /-- The primitive alternating-quotient injectivity contract with threshold `K`. -/
  iso : AltQuotientIso K
  /-- Monotonicity of the threshold function `K`. -/
  mono : Monotone K
  /-- Test sets have size at least `5`, so `alternatingGroup A` is nonabelian simple. -/
  five : 5 ≤ k
  /-- The test-set size meets the `AltQuotientIso` threshold `K n ≤ k`. -/
  le : K n ≤ k

/-- The domain-degree ceiling `n < k! / 2` derived from `Thresholds`. -/
theorem Thresholds.lt {K : ℕ → ℕ} {n k : ℕ} (hT : Thresholds K n k) :
    n < k.factorial / 2 :=
  lt_factorial_div_two hT.iso hT.mono hT.five hT.le

/-- The **certificate of fullness** `K(A) = H(A)_(Ω \ W(A))`: elements of `beardH φ A x` fixing
every point outside `beardW φ A x`. -/
def certK (A : Finset Γ) (x : Ω → L) : Subgroup (stabA φ A) :=
  beardH φ A x ⊓ fixingSubgroup (stabA φ A) (beardW φ A x)ᶜ

/-- Unfolding equation for `certK`. -/
theorem certK_eq (A : Finset Γ) (x : Ω → L) :
    certK φ A x = beardH φ A x ⊓ fixingSubgroup (stabA φ A) (beardW φ A x)ᶜ := by
  rfl

/-- The **certificate of non-fullness** `M(A) = ψ_A(H(A)) ≤ Equiv.Perm A`. -/
def certM (A : Finset Γ) (x : Ω → L) : Subgroup (Perm A) :=
  (beardH φ A x).map (psiA φ A)

/-- Unfolding equation for `certM`. -/
theorem certM_eq (A : Finset Γ) (x : Ω → L) :
    certM φ A x = (beardH φ A x).map (psiA φ A) := by
  rfl

/-- `certK φ A x` consists of global string automorphisms of `x` inside `G_A`. -/
theorem certK_le_autW {A : Finset Γ} (x : Ω → L) :
    certK φ A x ≤ autW ⊤ Set.univ x := by
  rintro s ⟨hsH, hsF⟩
  obtain ⟨-, -, hx⟩ := mem_autW.1 (beardH_le_autW φ A x (Fintype.card Ω) hsH)
  refine ⟨trivial, Set.smul_set_univ, fun i _ => ?_⟩
  by_cases hi : i ∈ beardW φ A x
  · exact hx i hi
  · rw [(mem_fixingSubgroup_iff _).1 hsF i hi]

private theorem card_orbit_le (P : Subgroup (Perm Ω)) (i : Ω) :
    Nat.card (orbit P i) ≤ Fintype.card Ω :=
  (Finite.card_subtype_le _).trans Nat.card_eq_fintype_card.le

/-- **Certificate of fullness** (Babai Claim 10.1.6): whenever `beardH φ A x` is a giant on `A`,
`certK φ A x` maps into `Aut_G(x)` and its `psiA`-image contains `alternatingGroup A`. -/
-- mono-type: Thresholds embeds AltQuotientIso which fixes Type
theorem cert_full {Ω Γ : Type} [Fintype Ω] [DecidableEq Γ] {G : Subgroup (Perm Ω)}
    (φ : G →* Perm Γ) {L : Type*} {K : ℕ → ℕ} {A : Finset Γ} (x : Ω → L)
    (hT : Thresholds K (Fintype.card Ω) A.card) (h : IsGiantOn φ A (beardH φ A x)) :
    (certK φ A x).map (stabA φ A).subtype ≤ autG x ∧
      alternatingGroup A ≤ (certK φ A x).map (psiA φ A) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, -, hx⟩ := mem_autW.1 (certK_le_autW φ x hs)
    exact mem_autG.2 fun i => hx i trivial
  obtain ⟨P, ρ, hrange, hstab, hfix, -, -⟩ := exists_permGroup (beardH φ A x) (psiA φ A)
  have hρ : IsGiant ρ := by
    rw [isGiant_iff, hrange]
    exact h
  have hA := Fintype.card_coe A
  have key := unaffected_stabilizer hT.iso hT.mono P ρ hρ (hA ▸ hT.five) (card_orbit_le P)
    (hA ▸ hT.le)
  rw [hfix] at key
  refine key.trans (Subgroup.map_mono (inf_le_inf_left _ (fixingSubgroup_antitone _ _ ?_)))
  intro i hi
  rw [mem_unaffectedSet, isAffected_iff]
  intro hai
  apply hi
  apply aff_subset_beardW φ A x h
  rw [mem_aff, ← hstab]
  exact hai

/-- **Certificate of non-fullness** (Babai Claim 10.1.7): whenever `beardH φ A x` is not a giant
on `A`, `certM φ A x` omits `alternatingGroup A` while containing `psiA(Aut_{G_A}(x))`. -/
theorem cert_nonFull {A : Finset Γ} (x : Ω → L) (h : ¬ IsGiantOn φ A (beardH φ A x)) :
    ¬ alternatingGroup A ≤ certM φ A x ∧
      (autW (⊤ : Subgroup (stabA φ A)) Set.univ x).map (psiA φ A) ≤ certM φ A x :=
  ⟨h, Subgroup.map_mono (autW_univ_le_beard φ A x _)⟩

/-- **Local certificates decide fullness** (Babai Theorem 10.1.3): under `Thresholds`, `A` is full
with respect to `x` if and only if `beardH φ A x` is a giant on `A`. -/
-- mono-type: Thresholds embeds AltQuotientIso which fixes Type
theorem isFull_iff {Ω Γ : Type} [Fintype Ω] [DecidableEq Γ] {G : Subgroup (Perm Ω)}
    (φ : G →* Perm Γ) {L : Type*} {K : ℕ → ℕ} {A : Finset Γ} (x : Ω → L)
    (hT : Thresholds K (Fintype.card Ω) A.card) :
    IsFull φ A x ↔ IsGiantOn φ A (beardH φ A x) :=
  ⟨fun hF => hF.trans (Subgroup.map_mono (autW_univ_le_beard φ A x _)),
    fun h => (cert_full φ x hT h).2.trans (Subgroup.map_mono (certK_le_autW φ x))⟩

omit [Fintype Ω] in
/-- **Kernel orbit drop for a giant on `A`** (Babai Corollary 8.3.7): for any subgroup
`H ≤ stabA φ A` that is a giant on `A` (`|A| ≥ 5`), the kernel of `psiA φ A` splits every
`H`-affected orbit into orbits of size at most `1 / |A|` of the `H`-orbit. -/
theorem kernel_orbit [Finite Ω] {A : Finset Γ} {H : Subgroup (stabA φ A)} (h5 : 5 ≤ A.card)
    (h : IsGiantOn φ A H) {u : Ω} (hu : u ∈ aff φ A H) :
    A.card * Nat.card (orbit ↥(H ⊓ (psiA φ A).ker) u) ≤ Nat.card (orbit H u) := by
  obtain ⟨P, ρ, hrange, hstab, -, horb, hker⟩ := exists_permGroup H (psiA φ A)
  have hρ : IsGiant ρ := by
    rw [isGiant_iff, hrange]
    exact h
  have hu' : IsAffected ρ u := by
    rw [isAffected_iff, hstab]
    exact hu
  have key := affected_orbit ρ hρ (by rwa [Fintype.card_coe]) hu'
  rwa [Fintype.card_coe, hker, horb] at key

end LocalCertificates

/-! ### 4. Boundary witnesses -/

private example (φ : (⊤ : Subgroup (Perm (Fin 0))) →* Perm (Fin 5)) (A : Finset (Fin 5))
    (x : Fin 0 → Bool) : beardW φ A x = ∅ ∧ beardH φ A x = ⊤ :=
  ⟨rfl, rfl⟩

private example (x : Fin 1 → Bool) :
    autG (G := (⊤ : Subgroup (Perm (Fin 1)))) x = ⊤ := by
  ext g
  simp only [mem_autG, Subgroup.mem_top, iff_true]
  intro i
  congr 1
  exact Subsingleton.elim _ _

private example : 4 < (5 : ℕ).factorial / 2 :=
  (Thresholds.mk altQuotientIso_succ (fun _ _ h => Nat.add_le_add_right h 1) le_rfl le_rfl).lt

end Cslib.GroupTheory.Perm.Certificates
