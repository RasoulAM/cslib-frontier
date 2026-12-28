/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable Data Contracts and Encodings for Babai's String Isomorphism Algorithm

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It freezes the shared executable data structures, framed
`Turing.MultiTapeTM` encodings (`enc_structure`), semantic decoding maps into
`Cslib.GroupTheory.StringIso`, and certified `ComputableInPolyTime` validity checks that decouple
the Schreier-Sims, Luks, Split-or-Johnson, local-certificate, and DFS-trampoline layers:

* **`IsoCoset` (`encIsoCoset`):** concrete left coset `rep • ⟨autGens⟩` with validity invariant
  `IsoCoset.Valid` enforcing the Schreier-Sims cap `autGens.gens.length ≤ deg ^ 2`, decoding to
  `Cslib.GroupTheory.StringIso.{PermCoset, IsoAnswer}` and base-case witness `IsoCoset.trivial`.
* **`StringIsoInstance` (`encStringIsoInstance`):** concrete windowed string-isomorphism instance
  with validity invariant `StringIsoInstance.Valid` enforcing `group.gens.length ≤ deg ^ 2` and
  generator-level window invariance, semantic decoding into `Cslib.GroupTheory.StringIso.iso`,
  executable window matching (`matchesPerm`), and polynomial-time coset normalization
  (`normalizeCoset`).
* **`BabaiHint` (`encBabaiHint`):** concrete extended-degree base-and-label hint on `[0, stringDeg)`
  with base `[stringDeg, I.deg)`, executable generator-level validity check (`BabaiHint.isValid`),
  base restriction homomorphism (`BabaiHint.baseHom`, via
  `Cslib.GroupTheory.StringIso.restrictHom`), and full subgroup equivariance
  (`BabaiHint.Valid.labelFinset_apply`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.PermGroupGen.isValid`,
  `PermGroupGen.toSubgroupAt`: executable validity check and degree-transported subgroup semantics
  for `PermGroupGen` (defined in `PermRep.lean`).
* `Cslib.Algorithms.GraphIsomorphism.Babai.IsoCoset`, `encIsoCoset`, `IsoCoset.Valid`,
  `IsoCoset.isValid`, `IsoCoset.toPermCoset`, `IsoCoset.toIsoAnswer`, `IsoCoset.trivial`:
  concrete solution-coset contract, encoding, validity check, and semantic decoding.
* `Cslib.Algorithms.GraphIsomorphism.Babai.StringIsoInstance`, `encStringIsoInstance`,
  `StringIsoInstance.Valid`, `StringIsoInstance.isValid`, `StringIsoInstance.solutionSet`,
  `StringIsoInstance.matchesPerm`, `StringIsoInstance.normalizeCoset`: concrete string-isomorphism
  instance contract, encoding, validity check, semantic decoding, and coset normalization.
* `Cslib.Algorithms.GraphIsomorphism.Babai.encLabelTable`, `BabaiHint`, `encBabaiHint`,
  `BabaiHint.Valid`, `BabaiHint.isValid`, `BabaiHint.baseSet`, `BabaiHint.baseHom`,
  `BabaiHint.labelFinset`: concrete extended-degree hint contract, encoding, validity check, and
  base-action decoding.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.PermGroupGen.isValid_eq_true_iff`,
  `PermGroupGen.computableInPolyTime_isValid`, `PermGroupGen.toSubgroupAt_rfl`,
  `PermGroupGen.toSubgroupAt_eq_closure`, `PermGroupGen.mem_toSubgroupAt_of_mem_gens`,
  `PermGroupGen.toSubgroupAt_of_gens_nil`: polynomial-time validity checking and degree-transported
  closure properties for `PermGroupGen`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.IsoCoset.isValid_eq_true_iff`,
  `IsoCoset.computableInPolyTime_isValid`, `IsoCoset.denote_toPermCoset_trivial`: exactness and
  polynomial-time computability of `IsoCoset` validity checking.
* `Cslib.Algorithms.GraphIsomorphism.Babai.StringIsoInstance.isValid_eq_true_iff`,
  `StringIsoInstance.computableInPolyTime_isValid`,
  `StringIsoInstance.Valid.isInvariant_windowSet`,
  `StringIsoInstance.Valid.solutionSet_eq_empty_or_smul_aut`,
  `StringIsoInstance.matchesPerm_eq_true_iff`,
  `StringIsoInstance.solutionSet_eq_smul_normalizeCoset`,
  `StringIsoInstance.computableInPolyTime_normalizeCoset`: polynomial-time validity checking,
  generated-subgroup window invariance, coset dichotomy, and polytime coset normalization.
* `Cslib.Algorithms.GraphIsomorphism.Babai.BabaiHint.isValid_eq_true_iff`,
  `BabaiHint.computableInPolyTime_isValid`, `BabaiHint.Valid.isInvariant_baseSet`,
  `BabaiHint.Valid.labelFinset_apply`, `BabaiHint.Valid.exists_labelFinset_ne`: polynomial-time
  hint validity checking and full generated-subgroup equivariance.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/Representation/Encoding.lean, lean/GraphIso/Representation/Group.lean,
  lean/GraphIso/Toolkit/Base.lean, and lean/GraphIso/Main/HInst.lean.
  Modifications (Apache-2.0 Section 4(b)): built natively on `PermRep.lean`'s `FinPerm` and
  `PermGroupGen` with `Turing.MultiTapeTM` `enc_structure` encodings (replacing `Array`-based
  representation tuples and the custom PHOAS cost model), baked the Schreier-Sims generator-count
  bound `gens.length ≤ deg ^ 2` into `IsoCoset.Valid` and `StringIsoInstance.Valid`, unified
  `baseHom` with `Cslib.GroupTheory.StringIso.restrictHom`, added native `ComputableInPolyTime`
  validity certificates on multi-tape Turing machines, and provided compact inline boundary and
  malformed-instance witnesses.
* [Babai2017GraphIsomorphism]: string-isomorphism and hint-recursion contracts (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: permutation-group generating sets and Schreier-Sims size bounds.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai

open Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open scoped Pointwise Cslib.GroupTheory.StringIso

namespace PermGroupGen

/-- Executable Boolean validity check for `PermGroupGen`. -/
@[expose] def isValid (G : PermGroupGen) : Bool :=
  G.gens.all fun g => decide (g.deg = G.deg) && g.isValid

/-- `PermGroupGen.isValid` decides `PermGroupGen.Valid`. -/
@[simp, scoped grind =] theorem isValid_eq_true_iff (G : PermGroupGen) :
    G.isValid = true ↔ G.Valid := by
  simp only [isValid, Valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    FinPerm.isValid_eq_true_iff]

/-- `PermGroupGen.isValid` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValid {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => (G x).isValid) encIn encBool := by
  polytime [PermGroupGen.isValid]

/-- Transport `toSubgroup` cleanly along a degree equality `G.deg = n`. -/
@[expose] def toSubgroupAt (G : PermGroupGen) {n : ℕ} (hdeg : G.deg = n) (hG : G.Valid) :
    Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.map (Equiv.permCongrHom (finCongr hdeg)).toMonoidHom (G.toSubgroup hG)

/-- Transporting `toSubgroup` along `rfl` is the identity. -/
@[simp, scoped grind =] theorem toSubgroupAt_rfl (G : PermGroupGen) (hG : G.Valid) :
    G.toSubgroupAt rfl hG = G.toSubgroup hG := by
  have hfix (τ : Equiv.Perm (Fin G.deg)) : (Equiv.refl (Fin G.deg)).permCongr τ = τ :=
    Equiv.ext fun _ => rfl
  ext σ
  simp only [toSubgroupAt, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, finCongr_refl]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (Equiv.refl (Fin G.deg)).permCongr x ∈ G.toSubgroup hG
    rwa [hfix]
  · intro hσ
    exact ⟨σ, hσ, hfix σ⟩

/-- `toSubgroupAt` is generated directly by `g.toPermAt` for `g ∈ G.gens`. -/
theorem toSubgroupAt_eq_closure (G : PermGroupGen) {n : ℕ} (hdeg : G.deg = n) (hG : G.Valid) :
    G.toSubgroupAt hdeg hG =
      Subgroup.closure {σ | ∃ (g : FinPerm) (hg : g ∈ G.gens),
        σ = g.toPermAt ((hG g hg).1.trans hdeg) (hG g hg).2} := by
  subst hdeg
  exact toSubgroupAt_rfl G hG

/-- Every generator `g ∈ G.gens` denotes an element of `G.toSubgroupAt hdeg hG`. -/
theorem mem_toSubgroupAt_of_mem_gens {G : PermGroupGen} {n : ℕ} (hdeg : G.deg = n)
    (hG : G.Valid) {g : FinPerm} (hg : g ∈ G.gens) :
    g.toPermAt ((hG g hg).1.trans hdeg) (hG g hg).2 ∈ G.toSubgroupAt hdeg hG := by
  rw [toSubgroupAt_eq_closure]
  exact Subgroup.subset_closure ⟨g, hg, rfl⟩

/-- An empty generator list generates the trivial subgroup `⊥`. -/
theorem toSubgroupAt_of_gens_nil {G : PermGroupGen} {n : ℕ} (hdeg : G.deg = n) (hG : G.Valid)
    (hnil : G.gens = []) : G.toSubgroupAt hdeg hG = ⊥ := by
  rw [toSubgroupAt_eq_closure]
  have hemp : {σ : Equiv.Perm (Fin n) | ∃ (g : FinPerm) (hg : g ∈ G.gens),
      σ = g.toPermAt ((hG g hg).1.trans hdeg) (hG g hg).2} = ∅ := by
    ext σ
    refine ⟨fun ⟨_, hg, _⟩ => ?_, False.elim⟩
    rw [hnil] at hg
    exact List.not_mem_nil hg
  rw [hemp, Subgroup.closure_empty]

end PermGroupGen

@[local fun_prop] private theorem computableInPolyTime_decide_nodup_unary {γ : Type}
    {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => decide (l x).Nodup) encIn encBool :=
  decide_nodup hl

/-! ### 1. Concrete solution coset contract -/

/-- A concrete left coset `rep • ⟨autGens⟩` of permutations of `Fin deg`, representing either
the set of all isomorphisms between two `deg`-vertex graphs or the solution coset of a String
Isomorphism instance. -/
@[ext] structure IsoCoset where
  /-- Degree `n` of the permuted domain `Fin n`. -/
  deg : ℕ
  /-- Concrete coset representative `τ` (an isomorphism witness). -/
  rep : FinPerm
  /-- Concrete generating set for the automorphism subgroup `Aut` (bounded to `≤ deg ^ 2`
  generators by Schreier-Sims). -/
  autGens : PermGroupGen
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `IsoCoset` with unary degree, `encFinPerm`, and `encPermGroupGen`. -/
enc_structure encIsoCoset : IsoCoset where
  deg : encUnary,
  rep : encFinPerm,
  autGens : encPermGroupGen

namespace IsoCoset

/-- Validity of `IsoCoset`: degree agreement, valid representative, valid generators, and
Schreier-Sims generator-count bound `autGens.gens.length ≤ deg ^ 2`. -/
structure Valid (c : IsoCoset) : Prop where
  /-- The representative has degree `c.deg`. -/
  rep_deg : c.rep.deg = c.deg
  /-- The representative is a valid permutation. -/
  rep_valid : c.rep.Valid
  /-- The automorphism generator list has degree `c.deg`. -/
  autGens_deg : c.autGens.deg = c.deg
  /-- Every automorphism generator is valid of degree `c.autGens.deg`. -/
  autGens_valid : c.autGens.Valid
  /-- Schreier-Sims generator-count bound preventing recursive blowup. -/
  autGens_length_le : c.autGens.gens.length ≤ c.deg ^ 2

/-- Executable Boolean validity check for `IsoCoset`. -/
@[expose] def isValid (c : IsoCoset) : Bool :=
  decide (c.rep.deg = c.deg) && c.rep.isValid &&
    decide (c.autGens.deg = c.deg) && c.autGens.isValid &&
    decide (c.autGens.gens.length ≤ c.deg ^ 2)

/-- `IsoCoset.isValid` decides `IsoCoset.Valid`. -/
@[simp, scoped grind =] theorem isValid_eq_true_iff (c : IsoCoset) :
    c.isValid = true ↔ c.Valid := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, FinPerm.isValid_eq_true_iff,
    PermGroupGen.isValid_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro h
    exact ⟨⟨⟨⟨h.rep_deg, h.rep_valid⟩, h.autGens_deg⟩, h.autGens_valid⟩, h.autGens_length_le⟩

instance (c : IsoCoset) : Decidable c.Valid :=
  decidable_of_iff _ (isValid_eq_true_iff c)

/-- `IsoCoset.isValid` is computable in polynomial time on `encIsoCoset`. -/
@[fun_prop] theorem computableInPolyTime_isValid {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → IsoCoset} (hc : ComputableInPolyTime c encIn encIsoCoset) :
    ComputableInPolyTime (fun x => (c x).isValid) encIn encBool := by
  simp only [IsoCoset.isValid, sq]
  polytime

/-- Semantic left coset `rep • ⟨autGens⟩` of a valid `IsoCoset` transported to `Fin n`. -/
@[expose] def toPermCoset (c : IsoCoset) {n : ℕ} (hdeg : c.deg = n) (hc : c.Valid) :
    StringIso.PermCoset (Fin n) where
  rep := c.rep.toPermAt (hc.rep_deg.trans hdeg) hc.rep_valid
  group := c.autGens.toSubgroupAt (hc.autGens_deg.trans hdeg) hc.autGens_valid

/-- Membership characterization for `(c.toPermCoset hdeg hc).denote`. -/
theorem mem_denote_toPermCoset (c : IsoCoset) {n : ℕ} (hdeg : c.deg = n)
    (hc : c.Valid) (π : Equiv.Perm (Fin n)) :
    π ∈ (c.toPermCoset hdeg hc).denote ↔
      (c.rep.toPermAt (hc.rep_deg.trans hdeg) hc.rep_valid)⁻¹ * π ∈
        c.autGens.toSubgroupAt (hc.autGens_deg.trans hdeg) hc.autGens_valid :=
  StringIso.PermCoset.mem_denote (c.toPermCoset hdeg hc) π

/-- Interpret a validated optional concrete coset as a semantic
`Cslib.GroupTheory.StringIso.IsoAnswer (Fin n)`. -/
def toIsoAnswer {n : ℕ} : (oc : Option IsoCoset) →
    (∀ c, oc = some c → c.deg = n ∧ c.Valid) → StringIso.IsoAnswer (Fin n)
  | none, _ => .empty
  | some c, h =>
    let hc := h c rfl
    StringIso.IsoAnswer.ofCoset (c.toPermCoset hc.1 hc.2).rep (c.toPermCoset hc.1 hc.2).group

/-- `toIsoAnswer` maps `none` to `StringIso.IsoAnswer.empty`. -/
@[simp, scoped grind =] theorem toIsoAnswer_none {n : ℕ}
    (h : ∀ c, (none : Option IsoCoset) = some c → c.deg = n ∧ c.Valid) :
    toIsoAnswer none h = .empty := by
  rfl

/-- `toIsoAnswer` maps a validated `some c` to `StringIso.IsoAnswer.ofCoset`. -/
@[simp, scoped grind =] theorem toIsoAnswer_some {n : ℕ} {c : IsoCoset}
    (h : ∀ c', some c = some c' → c'.deg = n ∧ c'.Valid) :
    toIsoAnswer (some c) h =
      StringIso.IsoAnswer.ofCoset (c.toPermCoset (h c rfl).1 (h c rfl).2).rep
        (c.toPermCoset (h c rfl).1 (h c rfl).2).group := by
  rfl

/-- The trivial singleton coset `{1}` on `Fin n` (base-case witness for `n = 0, 1`). -/
abbrev trivial (n : ℕ) : IsoCoset :=
  ⟨n, FinPerm.id n, ⟨n, []⟩⟩

/-- `IsoCoset.trivial n` is valid for every degree `n`, including `n = 0` and `n = 1`. -/
theorem trivial_valid (n : ℕ) : (trivial n).Valid where
  rep_deg := FinPerm.id_deg n
  rep_valid := FinPerm.id_valid n
  autGens_deg := rfl
  autGens_valid := fun _ hg => nomatch hg
  autGens_length_le := Nat.zero_le _

/-- `IsoCoset.trivial n` denotes the singleton permutation coset `{1}`. -/
@[simp, scoped grind =] theorem denote_toPermCoset_trivial (n : ℕ) :
    ((trivial n).toPermCoset rfl (trivial_valid n)).denote = {1} := by
  ext π
  rw [mem_denote_toPermCoset, PermGroupGen.toSubgroupAt_of_gens_nil _ _ rfl, Subgroup.mem_bot,
    FinPerm.toPermAt_id, inv_one, one_mul, Set.mem_singleton_iff]

/-- `IsoCoset.trivial` is computable in polynomial time on `encUnary`. -/
@[fun_prop] theorem computableInPolyTime_trivial {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => trivial (n x)) encIn encIsoCoset := by
  polytime [trivial]

end IsoCoset

/-! ### 2. Concrete windowed String Isomorphism instance contract -/

/-- A concrete instance of the **String Isomorphism** problem: find the left coset
`{g ∈ cosetRep • ⟨group⟩ | ∀ i ∈ window, firstStr(i) = secondStr(g(i))}` on `Fin deg`. -/
@[ext] structure StringIsoInstance where
  /-- Domain degree `N`. -/
  deg : ℕ
  /-- First string of length `deg` over `ℕ` (unary-encoded symbols). -/
  firstStr : List ℕ
  /-- Second string of length `deg` over `ℕ` (unary-encoded symbols). -/
  secondStr : List ℕ
  /-- Invariant window `W ⊆ Fin deg` listed without duplicates. -/
  window : List ℕ
  /-- Ambient coset shift `σ`. -/
  cosetRep : FinPerm
  /-- Ambient permutation group `G = ⟨group.gens⟩` preserving `window`. -/
  group : PermGroupGen
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `StringIsoInstance` with unary degree, unary-encoded string symbols and
window indices, `encFinPerm`, and `encPermGroupGen`. -/
enc_structure encStringIsoInstance : StringIsoInstance where
  deg : encUnary,
  firstStr : (encList encUnary),
  secondStr : (encList encUnary),
  window : (encList encUnary),
  cosetRep : encFinPerm,
  group : encPermGroupGen

namespace StringIsoInstance

/-- Semantic validity contract for `StringIsoInstance`: strings have length `deg`, `window` is a
duplicate-free subset of `Fin deg`, `cosetRep` and `group` are valid of degree `deg` with at most
`deg ^ 2` generators, and every generator leaves `window` setwise invariant. -/
structure Valid (I : StringIsoInstance) : Prop where
  /-- Length of the first string equals `I.deg`. -/
  firstStr_length : I.firstStr.length = I.deg
  /-- Length of the second string equals `I.deg`. -/
  secondStr_length : I.secondStr.length = I.deg
  /-- The window lists points without duplicates. -/
  window_nodup : I.window.Nodup
  /-- Every window point lies in `Fin I.deg`. -/
  window_lt : ∀ u ∈ I.window, u < I.deg
  /-- The coset shift has degree `I.deg`. -/
  cosetRep_deg : I.cosetRep.deg = I.deg
  /-- The coset shift is a valid permutation. -/
  cosetRep_valid : I.cosetRep.Valid
  /-- The ambient group has degree `I.deg`. -/
  group_deg : I.group.deg = I.deg
  /-- Every ambient generator is valid of degree `I.group.deg`. -/
  group_valid : I.group.Valid
  /-- Schreier-Sims generator-count bound preventing recursive blowup. -/
  group_gens_length_le : I.group.gens.length ≤ I.deg ^ 2
  /-- Every ambient generator preserves `I.window` setwise. -/
  window_invariant : ∀ g ∈ I.group.gens, ∀ u ∈ I.window, g.applyNat u ∈ I.window

/-- Executable Boolean validity check for `StringIsoInstance`. -/
@[expose] def isValid (I : StringIsoInstance) : Bool :=
  decide (I.firstStr.length = I.deg) &&
    decide (I.secondStr.length = I.deg) &&
    decide I.window.Nodup &&
    (I.window.all fun u => decide (u < I.deg)) &&
    decide (I.cosetRep.deg = I.deg) &&
    I.cosetRep.isValid &&
    decide (I.group.deg = I.deg) &&
    I.group.isValid &&
    decide (I.group.gens.length ≤ I.deg ^ 2) &&
    (I.group.gens.all fun g => I.window.all fun u => decide (g.applyNat u ∈ I.window))

/-- `StringIsoInstance.isValid` decides `StringIsoInstance.Valid`. -/
@[simp, scoped grind =] theorem isValid_eq_true_iff (I : StringIsoInstance) :
    I.isValid = true ↔ I.Valid := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    FinPerm.isValid_eq_true_iff, PermGroupGen.isValid_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.firstStr_length, h.secondStr_length⟩, h.window_nodup⟩, h.window_lt⟩,
      h.cosetRep_deg⟩, h.cosetRep_valid⟩, h.group_deg⟩, h.group_valid⟩,
      h.group_gens_length_le⟩, h.window_invariant⟩

instance (I : StringIsoInstance) : Decidable I.Valid :=
  decidable_of_iff _ (isValid_eq_true_iff I)

/-- `StringIsoInstance.isValid` is computable in polynomial time on `encStringIsoInstance`. -/
@[fun_prop] theorem computableInPolyTime_isValid {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} (hI : ComputableInPolyTime I encIn encStringIsoInstance) :
    ComputableInPolyTime (fun x => (I x).isValid) encIn encBool := by
  simp only [StringIsoInstance.isValid, sq]
  polytime

/-- First string interpreted as a function `Fin I.deg → ℕ`. -/
@[expose] def firstFn (I : StringIsoInstance) : Fin I.deg → ℕ :=
  fun i => I.firstStr.getD i.val 0

/-- Second string interpreted as a function `Fin I.deg → ℕ`. -/
@[expose] def secondFn (I : StringIsoInstance) : Fin I.deg → ℕ :=
  fun i => I.secondStr.getD i.val 0

/-- Window interpreted as a subset of `Fin I.deg`. -/
@[expose] def windowSet (I : StringIsoInstance) : Set (Fin I.deg) :=
  {i | i.val ∈ I.window}

/-- Ambient coset representative `σ : Equiv.Perm (Fin I.deg)`. -/
@[expose] def repPerm (I : StringIsoInstance) (hI : I.Valid) : Equiv.Perm (Fin I.deg) :=
  I.cosetRep.toPermAt hI.cosetRep_deg hI.cosetRep_valid

/-- Ambient permutation subgroup `G ≤ Equiv.Perm (Fin I.deg)`. -/
@[expose] def groupSubgroup (I : StringIsoInstance) (hI : I.Valid) :
    Subgroup (Equiv.Perm (Fin I.deg)) :=
  I.group.toSubgroupAt hI.group_deg hI.group_valid

/-- Exact mathematical solution set of a valid `StringIsoInstance`: permutations `π` in the left
coset `σ • G` matching `firstStr` to `secondStr` on `window`. -/
@[expose] def solutionSet (I : StringIsoInstance) (hI : I.Valid) :
    Set (Equiv.Perm (Fin I.deg)) :=
  StringIso.iso I.windowSet (I.repPerm hI) (I.groupSubgroup hI) I.firstFn I.secondFn

/-- Pointwise membership characterization for `StringIsoInstance.solutionSet`. -/
theorem mem_solutionSet (I : StringIsoInstance) (hI : I.Valid) (π : Equiv.Perm (Fin I.deg)) :
    π ∈ I.solutionSet hI ↔
      (I.repPerm hI)⁻¹ * π ∈ I.groupSubgroup hI ∧
        ∀ i : Fin I.deg, i.val ∈ I.window →
          I.firstStr.getD i.val 0 = I.secondStr.getD (π i).val 0 := by
  rw [solutionSet, StringIso.mem_iso, StringIso.matches_iff]
  rfl

/-- Generator-level window invariance in `I.Valid` lifts to setwise invariance under the entire
generated subgroup `I.groupSubgroup hI`. -/
theorem Valid.isInvariant_windowSet {I : StringIsoInstance} (hI : I.Valid) :
    StringIso.IsInvariant (I.groupSubgroup hI) I.windowSet := by
  rw [groupSubgroup, PermGroupGen.toSubgroupAt_eq_closure,
    StringIso.isInvariant_closure_iff (Set.toFinite I.windowSet)]
  rintro _ ⟨g, hg, rfl⟩ u hu
  change (g.toPermAt ((hI.group_valid g hg).1.trans hI.group_deg) (hI.group_valid g hg).2 u).val ∈
    I.window
  rw [FinPerm.toPermAt_apply]
  exact hI.window_invariant g hg u.val hu

/-- The cardinality of the decoded window equals `I.window.length` under minimal hypotheses. -/
theorem ncard_windowSet {I : StringIsoInstance} (hnd : I.window.Nodup)
    (hlt : ∀ u ∈ I.window, u < I.deg) : I.windowSet.ncard = I.window.length := by
  have hpre : I.windowSet = Fin.val ⁻¹' (I.window.toFinset : Set ℕ) := by
    ext u
    simp only [windowSet, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, List.mem_toFinset]
  rw [hpre, Set.ncard_preimage_of_injective_subset_range Fin.val_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnd]
  intro i hi
  exact ⟨⟨i, hlt i (List.mem_toFinset.1 hi)⟩, rfl⟩

/-- Every valid `StringIsoInstance` has solution set either empty or a single left coset of
`StringIso.aut hI.isInvariant_windowSet I.firstFn`. -/
theorem Valid.solutionSet_eq_empty_or_smul_aut {I : StringIsoInstance} (hI : I.Valid) :
    I.solutionSet hI = ∅ ∨
      ∃ τ ∈ I.solutionSet hI,
        I.solutionSet hI =
          τ • (StringIso.aut hI.isInvariant_windowSet I.firstFn : Set (Equiv.Perm (Fin I.deg))) :=
  StringIso.iso_eq_empty_or_eq_smul_aut hI.isInvariant_windowSet

/-- A validated optional `IsoCoset` satisfies `StringIso.IsoAnswer.IsCorrect` iff `none` witnesses
an empty solution set and `some c` denotes `I.solutionSet hI`. -/
theorem isCorrect_toIsoAnswer_iff {I : StringIsoInstance} (hI : I.Valid)
    {oc : Option IsoCoset} (hoc : ∀ c, oc = some c → c.deg = I.deg ∧ c.Valid) :
    (IsoCoset.toIsoAnswer oc hoc).IsCorrect I.windowSet (I.repPerm hI) (I.groupSubgroup hI)
        I.firstFn I.secondFn ↔
      (oc = none → I.solutionSet hI = ∅) ∧
        ∀ c (hc : oc = some c),
          I.solutionSet hI = (c.toPermCoset (hoc c hc).1 (hoc c hc).2).denote := by
  rw [StringIso.IsoAnswer.isCorrect_iff]
  rcases oc with _ | c
  · rw [IsoCoset.toIsoAnswer_none, StringIso.IsoAnswer.denote_empty]
    exact ⟨fun h => ⟨fun _ => h.symm, fun _ hc => nomatch hc⟩, fun ⟨h, _⟩ => (h rfl).symm⟩
  · rw [IsoCoset.toIsoAnswer_some, StringIso.IsoAnswer.denote_ofCoset]
    constructor
    · intro h
      refine ⟨fun hc => (nomatch hc), fun c' hc' => ?_⟩
      cases hc'
      exact h.symm
    · rintro ⟨_, h⟩
      exact (h c rfl).symm

/-- Executable check testing whether `p` matches `I.firstStr` to `I.secondStr` on `I.window`. -/
@[expose] def matchesPerm (I : StringIsoInstance) (p : FinPerm) : Bool :=
  I.window.all fun u => decide (I.firstStr.getD u 0 = I.secondStr.getD (p.applyNat u) 0)

/-- `matchesPerm` decides `Cslib.GroupTheory.StringIso.Matches` under minimal domain hypotheses. -/
theorem matchesPerm_eq_true_iff {I : StringIsoInstance} {p : FinPerm}
    (hw : ∀ u ∈ I.window, u < I.deg) (hp_deg : p.deg = I.deg) (hp : p.Valid) :
    I.matchesPerm p = true ↔
      StringIso.Matches I.windowSet (p.toPermAt hp_deg hp) I.firstFn I.secondFn := by
  rw [matchesPerm, List.all_eq_true, StringIso.matches_iff]
  constructor
  · intro h u hu
    have hu' := of_decide_eq_true (h u.val hu)
    simpa only [firstFn, secondFn, FinPerm.toPermAt_apply] using hu'
  · intro h u hu
    have hu' := h ⟨u, hw u hu⟩ hu
    exact decide_eq_true (by simpa only [firstFn, secondFn, FinPerm.toPermAt_apply] using hu')

/-- `StringIsoInstance.matchesPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_matchesPerm {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} {p : γ → FinPerm}
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => (I x).matchesPerm (p x)) encIn encBool := by
  polytime [matchesPerm]

/-- Normalized target string `y ∘ σ` absorbing `I.cosetRep` into `I.secondStr`. -/
@[expose] def normalizeTarget (I : StringIsoInstance) : List ℕ :=
  (List.range I.deg).map fun u => I.secondStr.getD (I.cosetRep.applyNat u) 0

/-- Coset normalization: absorb `I.cosetRep` into `I.secondStr` (`y ↦ y ∘ σ`) and reset the coset
shift to `FinPerm.id I.deg`. -/
abbrev normalizeCoset (I : StringIsoInstance) : StringIsoInstance :=
  ⟨I.deg, I.firstStr, I.normalizeTarget, I.window, FinPerm.id I.deg, I.group⟩

/-- Coset normalization preserves `StringIsoInstance.Valid`. -/
theorem Valid.normalizeCoset {I : StringIsoInstance} (hI : I.Valid) :
    I.normalizeCoset.Valid where
  firstStr_length := hI.firstStr_length
  secondStr_length := by simp only [normalizeTarget, List.length_map, List.length_range]
  window_nodup := hI.window_nodup
  window_lt := hI.window_lt
  cosetRep_deg := FinPerm.id_deg I.deg
  cosetRep_valid := FinPerm.id_valid I.deg
  group_deg := hI.group_deg
  group_valid := hI.group_valid
  group_gens_length_le := hI.group_gens_length_le
  window_invariant := hI.window_invariant

/-- Coset normalization shifts `I.solutionSet hI` by `I.repPerm hI`. -/
theorem solutionSet_eq_smul_normalizeCoset {I : StringIsoInstance} (hI : I.Valid) :
    I.solutionSet hI = I.repPerm hI • I.normalizeCoset.solutionSet hI.normalizeCoset := by
  have hfn : I.normalizeCoset.secondFn = fun u => I.secondFn (I.repPerm hI u) := by
    funext u
    have hlen : u.val < I.normalizeTarget.length := by
      simp only [normalizeTarget, List.length_map, List.length_range, u.isLt]
    rw [secondFn, List.getD_eq_getElem _ _ hlen]
    simp only [normalizeTarget, List.getElem_map, List.getElem_range, secondFn, repPerm,
      FinPerm.toPermAt_apply]
  have hrep : I.normalizeCoset.repPerm hI.normalizeCoset = 1 := FinPerm.toPermAt_id I.deg
  rw [solutionSet, solutionSet, hfn, hrep]
  exact StringIso.iso_eq_smul_iso_one I.windowSet (I.repPerm hI) (I.groupSubgroup hI) I.firstFn
    I.secondFn

/-- `StringIsoInstance.normalizeCoset` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_normalizeCoset {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} (hI : ComputableInPolyTime I encIn encStringIsoInstance) :
    ComputableInPolyTime (fun x => (I x).normalizeCoset) encIn encStringIsoInstance := by
  polytime [normalizeCoset, normalizeTarget]

end StringIsoInstance

/-! ### 3. Concrete extended-degree hint contract -/

/-- Framed encoding of per-position base-index label lists (each label is a framed list of unary
base indices). -/
abbrev encLabelTable : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

/-- Concrete base-and-label hint attached to a `StringIsoInstance` on extended degree `I.deg`:
string positions occupy `[0, stringDeg)`, base positions occupy `[stringDeg, I.deg)`, and
`labels.getD u []` lists the base indices in `Fin (I.deg - stringDeg)` labeling position `u`. -/
@[ext] structure BabaiHint where
  /-- Number of string positions `n ≤ I.deg`; the hint base is `[stringDeg, I.deg)`. -/
  stringDeg : ℕ
  /-- Per-position base-index label lists `u ↦ labels.getD u [] ⊆ [0, I.deg - stringDeg)`. -/
  labels : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BabaiHint` with unary `stringDeg` and framed label lists
(`encLabelTable`). -/
enc_structure encBabaiHint : BabaiHint where
  stringDeg : encUnary,
  labels : encLabelTable

namespace BabaiHint

private def listSetEq (xs ys : List ℕ) : Bool :=
  (xs.all fun a => decide (a ∈ ys)) && (ys.all fun b => decide (b ∈ xs))

private theorem listSetEq_eq_true_iff (xs ys : List ℕ) :
    listSetEq xs ys = true ↔ xs.toFinset = ys.toFinset := by
  simp only [listSetEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩, fun h => ⟨fun x hx => (h x).1 hx, fun x hx => (h x).2 hx⟩⟩

@[local fun_prop] private theorem computableInPolyTime_listSetEq {γ : Type}
    {encIn : γ ↪ List Bool} {xs ys : γ → List ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encUnary))
    (hys : ComputableInPolyTime ys encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => listSetEq (xs x) (ys x)) encIn encBool := by
  polytime [listSetEq]

/-- Validity of a `BabaiHint` relative to a `StringIsoInstance`: string positions `[0, stringDeg)`
contain `I.window`, the base `[stringDeg, I.deg)` is invariant under every generator of `I.group`,
window labels are duplicate-free lists of base indices in `Fin (I.deg - stringDeg)`, and the
labels are equivariant on generators and non-constant on `I.window`. -/
structure Valid (I : StringIsoInstance) (H : BabaiHint) : Prop where
  /-- String positions lie within the extended domain `Fin I.deg`. -/
  stringDeg_le : H.stringDeg ≤ I.deg
  /-- Label table has one entry per domain position. -/
  labels_length : H.labels.length = I.deg
  /-- Every generator maps base positions `[stringDeg, I.deg)` back into `[stringDeg, I.deg)`. -/
  base_invariant : ∀ g ∈ I.group.gens, ∀ b, H.stringDeg ≤ b → b < I.deg →
    H.stringDeg ≤ g.applyNat b
  /-- Every window point lies among the string positions `[0, stringDeg)`. -/
  window_lt_stringDeg : ∀ u ∈ I.window, u < H.stringDeg
  /-- Every base index appearing in a window point's label lies below `I.deg - stringDeg`. -/
  label_lt : ∀ u ∈ I.window, ∀ j ∈ H.labels.getD u [], j < I.deg - H.stringDeg
  /-- Every window point's label list has no duplicate base indices. -/
  label_nodup : ∀ u ∈ I.window, (H.labels.getD u []).Nodup
  /-- Labels are equivariant under every generator of `I.group` on `I.window`. -/
  equivariant : ∀ g ∈ I.group.gens, ∀ u ∈ I.window,
    (H.labels.getD (g.applyNat u) []).toFinset =
      ((H.labels.getD u []).map fun j => g.applyNat (H.stringDeg + j) - H.stringDeg).toFinset
  /-- Labels are not constant across `I.window`. -/
  nonconst : ∃ u ∈ I.window, ∃ v ∈ I.window,
    (H.labels.getD u []).toFinset ≠ (H.labels.getD v []).toFinset

/-- Executable Boolean validity check for `BabaiHint` relative to `I`. -/
def isValid (I : StringIsoInstance) (H : BabaiHint) : Bool :=
  decide (H.stringDeg ≤ I.deg) &&
    decide (H.labels.length = I.deg) &&
    (I.group.gens.all fun g =>
      (List.range (I.deg - H.stringDeg)).all fun j =>
        decide (H.stringDeg ≤ g.applyNat (H.stringDeg + j))) &&
    (I.window.all fun u => decide (u < H.stringDeg)) &&
    (I.window.all fun u => (H.labels.getD u []).all fun j => decide (j < I.deg - H.stringDeg)) &&
    (I.window.all fun u => decide (H.labels.getD u []).Nodup) &&
    (I.group.gens.all fun g =>
      I.window.all fun u =>
        listSetEq (H.labels.getD (g.applyNat u) [])
          ((H.labels.getD u []).map fun j => g.applyNat (H.stringDeg + j) - H.stringDeg)) &&
    (I.window.any fun u =>
      I.window.any fun v => !(listSetEq (H.labels.getD u []) (H.labels.getD v [])))

/-- `BabaiHint.isValid` decides `BabaiHint.Valid`. -/
@[simp, scoped grind =] theorem isValid_eq_true_iff (I : StringIsoInstance) (H : BabaiHint) :
    H.isValid I = true ↔ H.Valid I := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, listSetEq_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ⟨u, hu, v, hv, h8⟩⟩
    refine ⟨h1, h2, fun g hg b hb hlt => ?_, h4, h5, h6, h7, ⟨u, hu, v, hv, h8⟩⟩
    have hstep := h3 g hg (b - H.stringDeg) (by omega)
    rwa [Nat.add_sub_cancel' hb] at hstep
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨h.stringDeg_le, h.labels_length⟩, fun g hg j hj => ?_⟩,
      h.window_lt_stringDeg⟩, h.label_lt⟩, h.label_nodup⟩, h.equivariant⟩, h.nonconst⟩
    exact h.base_invariant g hg (H.stringDeg + j) (Nat.le_add_right _ _) (by omega)

instance (I : StringIsoInstance) (H : BabaiHint) : Decidable (H.Valid I) :=
  decidable_of_iff _ (isValid_eq_true_iff I H)

/-- `BabaiHint.isValid` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValid {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} {H : γ → BabaiHint}
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hH : ComputableInPolyTime H encIn encBabaiHint) :
    ComputableInPolyTime (fun x => (H x).isValid (I x)) encIn encBool := by
  polytime [BabaiHint.isValid]

/-- The base positions `[H.stringDeg, N)` inside `Fin N`. -/
@[expose] def baseSet (H : BabaiHint) (N : ℕ) : Set (Fin N) :=
  {i | H.stringDeg ≤ i.val}

private def baseEquiv {n N : ℕ} (hle : n ≤ N) : Fin (N - n) ≃ {i : Fin N | n ≤ i.val} where
  toFun j := ⟨⟨n + j.val, by omega⟩, Nat.le_add_right _ _⟩
  invFun i :=
    ⟨i.val.val - n, by
      have hi := i.val.isLt
      have hge : n ≤ i.val.val := i.property
      omega⟩
  left_inv j := Fin.ext (by simp only [Nat.add_sub_cancel_left])
  right_inv i := Subtype.ext (Fin.ext (by
    have hge : n ≤ i.val.val := i.property
    simp only [Nat.add_sub_cancel' hge]))

/-- Generator-level base invariance lifts to invariance of `H.baseSet I.deg` under the entire
generated subgroup `I.groupSubgroup hI`. -/
theorem Valid.isInvariant_baseSet {I : StringIsoInstance} {H : BabaiHint} (hI : I.Valid)
    (hH : H.Valid I) : StringIso.IsInvariant (I.groupSubgroup hI) (H.baseSet I.deg) := by
  rw [StringIsoInstance.groupSubgroup, PermGroupGen.toSubgroupAt_eq_closure,
    StringIso.isInvariant_closure_iff (Set.toFinite (H.baseSet I.deg))]
  rintro _ ⟨g, hg, rfl⟩ u hu
  change H.stringDeg ≤ (g.toPermAt ((hI.group_valid g hg).1.trans hI.group_deg)
    (hI.group_valid g hg).2 u).val
  rw [FinPerm.toPermAt_apply]
  exact hH.base_invariant g hg u.val hu u.isLt

/-- The base action `I.groupSubgroup hI →* Equiv.Perm (Fin (I.deg - H.stringDeg))`, obtained by
restricting `I.groupSubgroup hI` to `H.baseSet I.deg` via `StringIso.restrictHom`. -/
def baseHom {I : StringIsoInstance} {H : BabaiHint} (hI : I.Valid) (hH : H.Valid I) :
    I.groupSubgroup hI →* Equiv.Perm (Fin (I.deg - H.stringDeg)) :=
  StringIso.restrictHom (hH.isInvariant_baseSet hI) (baseEquiv hH.stringDeg_le)

/-- Equivariance equation for `BabaiHint.baseHom` on `j : Fin (I.deg - H.stringDeg)`. -/
@[simp, scoped grind =] theorem baseHom_apply {I : StringIsoInstance} {H : BabaiHint}
    (hI : I.Valid) (hH : H.Valid I) (g : I.groupSubgroup hI) (j : Fin (I.deg - H.stringDeg)) :
    H.stringDeg + (H.baseHom hI hH g j).val =
      ((g : Equiv.Perm (Fin I.deg)) ⟨H.stringDeg + j.val, by omega⟩).val := by
  have h := congrArg Fin.val (StringIso.restrictHom_apply (hH.isInvariant_baseSet hI)
    (baseEquiv hH.stringDeg_le) g j)
  exact h

/-- Decoded label of `u : Fin N` as a finite set of base indices `Fin (N - H.stringDeg)`. -/
@[expose] def labelFinset (H : BabaiHint) (N : ℕ) (u : Fin N) : Finset (Fin (N - H.stringDeg)) :=
  ((H.labels.getD u.val []).filterMap fun j =>
    if h : j < N - H.stringDeg then some ⟨j, h⟩ else none).toFinset

/-- Membership characterization for `BabaiHint.labelFinset`. -/
@[simp, scoped grind =] theorem mem_labelFinset (H : BabaiHint) (N : ℕ) (u : Fin N)
    (j : Fin (N - H.stringDeg)) :
    j ∈ H.labelFinset N u ↔ j.val ∈ H.labels.getD u.val [] := by
  simp only [labelFinset, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hlt
    cases h
    exact ha
  · intro h
    exact ⟨j.val, h, by simp only [j.isLt, ↓reduceDIte]⟩

private theorem labelFinset_generator {I : StringIsoInstance} {H : BabaiHint} (hI : I.Valid)
    (hH : H.Valid I) {g : FinPerm} (hg : g ∈ I.group.gens) {u : Fin I.deg} (hu : u ∈ I.windowSet) :
    let π := g.toPermAt ((hI.group_valid g hg).1.trans hI.group_deg) (hI.group_valid g hg).2
    H.labelFinset I.deg (π u) =
      H.baseHom hI hH ⟨π, I.group.mem_toSubgroupAt_of_mem_gens hI.group_deg hI.group_valid hg⟩ •
        H.labelFinset I.deg u := by
  intro π
  ext j
  rw [mem_labelFinset, Finset.mem_smul_finset]
  have hπu : (π u).val = g.applyNat u.val := FinPerm.toPermAt_apply _ _ _ u
  rw [hπu]
  have hset := congrArg (fun s => j.val ∈ s) (hH.equivariant g hg u.val hu)
  simp only [List.mem_toFinset, List.mem_map] at hset
  rw [hset]
  have hact : ∀ x : Fin (I.deg - H.stringDeg),
      (H.baseHom hI hH
        ⟨π, I.group.mem_toSubgroupAt_of_mem_gens hI.group_deg hI.group_valid hg⟩ x).val =
        g.applyNat (H.stringDeg + x.val) - H.stringDeg := fun x => by
    have hb := baseHom_apply hI hH
      ⟨π, I.group.mem_toSubgroupAt_of_mem_gens hI.group_deg hI.group_valid hg⟩ x
    change H.stringDeg + _ = (π ⟨H.stringDeg + x.val, _⟩).val at hb
    rw [FinPerm.toPermAt_apply] at hb
    dsimp only at hb
    omega
  constructor
  · rintro ⟨j', hj', hjj⟩
    refine ⟨⟨j', hH.label_lt u.val hu j' hj'⟩, (mem_labelFinset H I.deg u _).2 hj', Fin.ext ?_⟩
    exact (hact ⟨j', hH.label_lt u.val hu j' hj'⟩).trans hjj
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, (mem_labelFinset H I.deg u x).1 hx, (hact x).symm⟩

/-- **Full subgroup equivariance:** valid hint data is equivariant under every element of the
generated subgroup `I.groupSubgroup hI`, not merely on the listed generators. -/
theorem Valid.labelFinset_apply {I : StringIsoInstance} {H : BabaiHint} (hI : I.Valid)
    (hH : H.Valid I) {g : Equiv.Perm (Fin I.deg)} (hg : g ∈ I.groupSubgroup hI)
    {u : Fin I.deg} (hu : u ∈ I.windowSet) :
    H.labelFinset I.deg (g u) = H.baseHom hI hH ⟨g, hg⟩ • H.labelFinset I.deg u := by
  have hinv := hI.isInvariant_windowSet
  have hmem : g ∈ Subgroup.closure {σ | ∃ (p : FinPerm) (hp : p ∈ I.group.gens),
      σ = p.toPermAt ((hI.group_valid p hp).1.trans hI.group_deg) (hI.group_valid p hp).2} := by
    rwa [← PermGroupGen.toSubgroupAt_eq_closure]
  induction hmem using Subgroup.closure_induction generalizing u with
  | mem σ hσ =>
    obtain ⟨p, hp, rfl⟩ := hσ
    exact labelFinset_generator hI hH hp hu
  | one =>
    change H.labelFinset I.deg u = H.baseHom hI hH 1 • H.labelFinset I.deg u
    rw [map_one, one_smul]
  | mul σ τ hσ hτ ihσ ihτ =>
    have hσG : σ ∈ I.groupSubgroup hI := by
      rwa [StringIsoInstance.groupSubgroup, PermGroupGen.toSubgroupAt_eq_closure]
    have hτG : τ ∈ I.groupSubgroup hI := by
      rwa [StringIsoInstance.groupSubgroup, PermGroupGen.toSubgroupAt_eq_closure]
    have hτu : τ u ∈ I.windowSet := hinv.apply_mem hτG hu
    change H.labelFinset I.deg (σ (τ u)) = _
    rw [ihσ hσG hτu, ihτ hτG hu, ← mul_smul, ← map_mul]
    rfl
  | inv σ hσ ihσ =>
    have hσG : σ ∈ I.groupSubgroup hI := by
      rwa [StringIsoInstance.groupSubgroup, PermGroupGen.toSubgroupAt_eq_closure]
    have hσinv : σ⁻¹ ∈ I.groupSubgroup hI := (I.groupSubgroup hI).inv_mem hσG
    have hinvu : σ⁻¹ u ∈ I.windowSet := hinv.apply_mem hσinv hu
    have hstep := ihσ hσG hinvu
    rw [show σ (σ⁻¹ u) = u from Equiv.apply_symm_apply σ u] at hstep
    have hprod : (⟨σ⁻¹, hσinv⟩ : I.groupSubgroup hI) * ⟨σ, hσG⟩ = 1 :=
      Subtype.ext (inv_mul_cancel σ)
    have hsmul := congrArg (fun S => H.baseHom hI hH ⟨σ⁻¹, hσinv⟩ • S) hstep
    rw [← mul_smul, ← map_mul, hprod, map_one, one_smul] at hsmul
    exact hsmul.symm

/-- Valid hint data defines non-constant decoded labels on `I.windowSet`. -/
theorem Valid.exists_labelFinset_ne {I : StringIsoInstance} {H : BabaiHint} (hH : H.Valid I) :
    ∃ u ∈ I.windowSet, ∃ v ∈ I.windowSet, H.labelFinset I.deg u ≠ H.labelFinset I.deg v := by
  obtain ⟨u, hu, v, hv, hne⟩ := hH.nonconst
  have hult : u < I.deg := Nat.lt_of_lt_of_le (hH.window_lt_stringDeg u hu) hH.stringDeg_le
  have hvlt : v < I.deg := Nat.lt_of_lt_of_le (hH.window_lt_stringDeg v hv) hH.stringDeg_le
  refine ⟨⟨u, hult⟩, hu, ⟨v, hvlt⟩, hv, fun heq => hne ?_⟩
  ext a
  simp only [List.mem_toFinset]
  constructor
  · intro ha
    have hmem : (⟨a, hH.label_lt u hu a ha⟩ : Fin (I.deg - H.stringDeg)) ∈
        H.labelFinset I.deg ⟨v, hvlt⟩ := heq ▸ (mem_labelFinset H I.deg ⟨u, hult⟩ _).2 ha
    exact (mem_labelFinset H I.deg ⟨v, hvlt⟩ _).1 hmem
  · intro ha
    have hmem : (⟨a, hH.label_lt v hv a ha⟩ : Fin (I.deg - H.stringDeg)) ∈
        H.labelFinset I.deg ⟨u, hult⟩ := heq.symm ▸ (mem_labelFinset H I.deg ⟨v, hvlt⟩ _).2 ha
    exact (mem_labelFinset H I.deg ⟨u, hult⟩ _).1 hmem

end BabaiHint

/-! ### 4. Boundary and malformed-instance witnesses -/

/-- Degenerate `n = 0` boundary witness: `IsoCoset.trivial 0` and the empty `StringIsoInstance`
are valid, the solution set is `{1}`, and no `BabaiHint` can be valid on `deg = 0`. -/
private example :
    let I0 : StringIsoInstance := ⟨0, [], [], [], FinPerm.id 0, ⟨0, []⟩⟩
    (IsoCoset.trivial 0).isValid = true ∧
      I0.isValid = true ∧
      (∀ H : BabaiHint, ¬ H.Valid I0) := by
  intro I0
  refine ⟨by decide, by decide, fun H hH => ?_⟩
  obtain ⟨u, hu, -⟩ := hH.nonconst
  exact List.not_mem_nil hu

/-- Degenerate `n = 1` boundary witness: matching and non-matching singleton instances are both
valid, with nonempty `{1}` vs empty `∅` solution sets, and no `BabaiHint` can be valid. -/
private example :
    let Ieq : StringIsoInstance := ⟨1, [42], [42], [0], FinPerm.id 1, ⟨1, []⟩⟩
    let Ineq : StringIsoInstance := ⟨1, [0], [1], [0], FinPerm.id 1, ⟨1, []⟩⟩
    (IsoCoset.trivial 1).isValid = true ∧
      Ieq.isValid = true ∧
      Ineq.isValid = true ∧
      (∀ (hI : Ieq.Valid), (1 : Equiv.Perm (Fin 1)) ∈ Ieq.solutionSet hI) ∧
      (∀ (hI : Ineq.Valid), Ineq.solutionSet hI = ∅) ∧
      (∀ H : BabaiHint, ¬ H.Valid Ieq) := by
  intro Ieq Ineq
  refine ⟨by decide, by decide, by decide, fun hI => ?_, fun hI => ?_, fun H hH => ?_⟩
  · rw [StringIsoInstance.mem_solutionSet]
    refine ⟨?_, fun _ _ => rfl⟩
    rw [StringIsoInstance.repPerm, FinPerm.toPermAt_id, inv_one, one_mul]
    exact (Ieq.groupSubgroup hI).one_mem
  · ext π
    simp only [Set.mem_empty_iff_false, iff_false, StringIsoInstance.mem_solutionSet, not_and]
    intro _ hm
    have h0 := hm 0 (List.mem_singleton_self 0)
    rw [Subsingleton.elim (π 0) 0] at h0
    revert h0
    decide
  · obtain ⟨u, hu, v, hv, hne⟩ := hH.nonconst
    simp only [Ieq, List.mem_singleton] at hu hv
    subst hu
    subst hv
    exact hne rfl

/-- Nontrivial `n = 3` instance and `IsoCoset` witness with `matchesPerm` and `BabaiHint`
(`deg = 4`, `stringDeg = 2`) passing `isValid`. -/
private example :
    let swap01 : FinPerm := ⟨3, [1, 0, 2]⟩
    let swap12 : FinPerm := ⟨3, [0, 2, 1]⟩
    let swap02 : FinPerm := ⟨3, [2, 1, 0]⟩
    let I3 : StringIsoInstance := ⟨3, [0, 0, 1], [1, 0, 0], [0, 1, 2], FinPerm.id 3,
      ⟨3, [swap01, swap12]⟩⟩
    let c3 : IsoCoset := ⟨3, swap02, ⟨3, [swap01]⟩⟩
    let I4 : StringIsoInstance := ⟨4, [0, 1, 0, 0], [1, 0, 0, 0], [0, 1], FinPerm.id 4,
      ⟨4, [⟨4, [1, 0, 3, 2]⟩]⟩⟩
    let H4 : BabaiHint := ⟨2, [[0], [1], [], []]⟩
    I3.isValid = true ∧
      c3.isValid = true ∧
      I3.matchesPerm swap02 = true ∧
      I3.matchesPerm (FinPerm.id 3) = false ∧
      I4.isValid = true ∧
      H4.isValid I4 = true := by
  decide

/-- Malformed-instance falsification witnesses: generator-count overflow (`gens.length > deg ^ 2`),
out-of-range permutation entry, non-invariant window, duplicate window, and invalid hints (constant
labels, non-equivariant generator, out-of-range base index) are all rejected by `isValid`. -/
private example :
    let manyGens : PermGroupGen := ⟨1, [FinPerm.id 1, FinPerm.id 1]⟩
    let badPerm : FinPerm := ⟨2, [0, 2]⟩
    let cCap : IsoCoset := ⟨1, FinPerm.id 1, manyGens⟩
    let cOob : IsoCoset := ⟨2, badPerm, ⟨2, []⟩⟩
    let iCap : StringIsoInstance := ⟨1, [0], [0], [0], FinPerm.id 1, manyGens⟩
    let iOob : StringIsoInstance := ⟨2, [0, 1], [0, 1], [0, 1], badPerm, ⟨2, []⟩⟩
    let iNotInv : StringIsoInstance := ⟨2, [0, 1], [0, 1], [0], FinPerm.id 2,
      ⟨2, [⟨2, [1, 0]⟩]⟩⟩
    let iDupWin : StringIsoInstance := ⟨2, [0, 1], [0, 1], [0, 0], FinPerm.id 2, ⟨2, []⟩⟩
    let I4 : StringIsoInstance := ⟨4, [0, 1, 0, 0], [1, 0, 0, 0], [0, 1], FinPerm.id 4,
      ⟨4, [⟨4, [1, 0, 3, 2]⟩]⟩⟩
    let hConst : BabaiHint := ⟨2, [[0], [0], [], []]⟩
    let hBadRange : BabaiHint := ⟨2, [[2], [0], [], []]⟩
    let iNonEquiv : StringIsoInstance := ⟨4, [0, 1, 0, 0], [1, 0, 0, 0], [0, 1], FinPerm.id 4,
      ⟨4, [⟨4, [1, 0, 2, 3]⟩]⟩⟩
    let hValid4 : BabaiHint := ⟨2, [[0], [1], [], []]⟩
    cCap.isValid = false ∧
      cOob.isValid = false ∧
      iCap.isValid = false ∧
      iOob.isValid = false ∧
      iNotInv.isValid = false ∧
      iDupWin.isValid = false ∧
      hConst.isValid I4 = false ∧
      hBadRange.isValid I4 = false ∧
      hValid4.isValid iNonEquiv = false := by
  decide

end Cslib.Algorithms.GraphIsomorphism.Babai
