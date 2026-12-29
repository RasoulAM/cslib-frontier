/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.Coherent
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Combinatorics.CoherentConfig.WLBridge
import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.List
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bipartite Split-or-Johnson: Procedure and Validity

Defines the canonical choice-tree procedure for **Bipartite Split-or-Johnson** (`bsoj`, following
the combinatorial core of Helfgott-Bajpai-Dona, Proposition 5.7, and [Babai2017GraphIsomorphism]
with Babai's January 2017 UPCC fix via `cohSoj`) and proves liveness and leaf validity
(`bsoj_valid`). Cell containment (`bsoj_cells_subset`), the quasipolynomial root-to-leaf
path-count bound (`bsoj_count_le`), ambient `Equiv.Perm` relabeling equivariance, and the
assembled choice-tree theorem `bipartite_split_or_johnson_choiceTree` live in
`BipartiteRelabel.lean`.

## Implementation note

This module formalizes the pure-math canonical choice tree (`noncomputable` via `wlNat`, which
injectively encodes `CoherentConfig.stableTupleWL` into `ℕ`, `listsLt` via `Finset.toList`, and
`enums` via `Multiset.lists`). Executable quasipolynomial-time node expansion belongs to
`Algorithms/`.

## Main definitions and results

* `wlNat`, `isCoherent_wlNat`, `wlNat_refines`, `isTwin_wlNat_iff`, `wlNat_natural`: canonical
  `ℕ`-valued `k`-ary Weisfeiler-Leman stabilization.
* `BInv`, `bstep`, `bsoj`, `bsoj_eq`: the Bipartite Split-or-Johnson procedure and recursion
  invariant, plus non-exposed interface lemmas for `BipartiteRelabel.lean`.
* `isColoredPartition_twinPart`, `card_bigTwins_daryCol_lt`: admissibility of `twinPart` when
  `bigDegs = ∅` and the Ray-Chaudhuri-Wilson twin bound for proper uniform hypergraphs.
* `bsoj_valid`: liveness and leaf validity of `bsoj` under `BInv`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [BipartiteDef.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteDef.lean),
  [BipartiteBasic.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteBasic.lean),
  [DLAux.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/DLAux.lean),
  [BipartiteDary.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteDary.lean),
  [BipartiteDL.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteDL.lean),
  and
  [BipartiteValid.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteValid.lean).
  Modified per Apache-2.0 Section 4(b): replaced the upstream `k`-ary WL helper with `wlNat` over
  `stableTupleWL`; reused `DesignGood`, `design_lemma`, `ColoredPartition`, `ray_chaudhuri_wilson`,
  `Nat.choose_mul_pow_le`, `Nat.ofDigits_ofFn_inj`, and `listsUpTo`; dropped the unused `BInv.t_lt`
  hypothesis; and privatized internal proof helpers while removing blanket `@[expose]`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2 (Proposition 5.7, Exercise 5.5).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SplitOrJohnson

open Finset Pointwise Cslib.Combinatorics.CoherentConfig Cslib.ForMathlib.List
open Cslib.ForMathlib.SimpleGraph

/-! ### Canonical `ℕ`-valued `k`-ary Weisfeiler-Leman stabilization -/

section WLNat

private instance countable_tupleWLColor {k : ℕ} : ∀ n, Countable (TupleWLColor ℕ k n)
  | 0 => inferInstanceAs (Countable (ℕ × (Fin k → Fin k → Prop)))
  | n + 1 => by
    have := countable_tupleWLColor (k := k) n
    have : Countable (Multiset (Fin k → TupleWLColor ℕ k n)) :=
      Function.Surjective.countable (f := Multiset.ofList) Quotient.exists_rep
    exact inferInstanceAs (Countable (TupleWLColor ℕ k n ×
      ((Fin k → Fin k) → TupleWLColor ℕ k n) × Multiset (Fin k → TupleWLColor ℕ k n)))

private noncomputable def encodeTupleWLColor {k : ℕ} (n : ℕ) : TupleWLColor ℕ k n → ℕ :=
  Classical.choose (exists_injective_nat (TupleWLColor ℕ k n))

private theorem encodeTupleWLColor_injective {k : ℕ} (n : ℕ) :
    Function.Injective (encodeTupleWLColor (k := k) n) :=
  Classical.choose_spec (exists_injective_nat (TupleWLColor ℕ k n))

/-- Canonical `ℕ`-valued `k`-ary Weisfeiler-Leman stabilization obtained by injectively encoding
`Cslib.Combinatorics.CoherentConfig.stableTupleWL` into `ℕ`. -/
noncomputable def wlNat {V : Type*} [Fintype V] {k : ℕ} (c : (Fin k → V) → ℕ) (x : Fin k → V) : ℕ :=
  encodeTupleWLColor (Fintype.card V ^ k) (stableTupleWL c x)

/-- `wlNat c` is a `k`-ary coherent configuration. -/
theorem isCoherent_wlNat {V : Type*} [Fintype V] {k : ℕ} (c : (Fin k → V) → ℕ) :
    IsCoherent (wlNat c) := by
  have hcoh := isCoherent_stableTupleWL c
  have hinj := encodeTupleWLColor_injective (k := k) (Fintype.card V ^ k)
  refine ⟨⟨fun h => hcoh.eq_iff (hinj h),
      fun h τ => congrArg (encodeTupleWLColor _) (hcoh.comp (hinj h) τ)⟩, fun {x y} h r => ?_⟩
  by_cases hr : ∃ t : Fin k → TupleWLColor ℕ k (Fintype.card V ^ k),
      (fun j => encodeTupleWLColor _ (t j)) = r
  · obtain ⟨t, rfl⟩ := hr
    simpa only [funext_iff, cvec_apply, wlNat, hinj.eq_iff] using hcoh.card_cvec_eq (hinj h) t
  · have hne (w : Fin k → V) : IsEmpty {z : V // cvec (wlNat c) w z = r} :=
      ⟨fun ⟨z, hz⟩ => hr ⟨cvec (stableTupleWL c) w z, funext fun j => by
        simpa only [cvec_apply, wlNat] using congrFun hz j⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl (hne x)), Nat.card_eq_zero.mpr (Or.inl (hne y))]

/-- `wlNat c` refines the input coloring `c`. -/
theorem wlNat_refines {V : Type*} [Fintype V] {k : ℕ} (c : (Fin k → V) → ℕ) {x y : Fin k → V}
    (h : wlNat c x = wlNat c y) : c x = c y :=
  stableTupleWL_refines c (encodeTupleWLColor_injective _ h)

/-- `wlNat c` has the exact same twins as `c`. -/
theorem isTwin_wlNat_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (c : (Fin k → V) → ℕ)
    (u v : V) : IsTwin (wlNat c) u v ↔ IsTwin c u v := by
  rw [← isTwin_stableTupleWL_iff c u v, isTwin_iff, isTwin_iff]
  exact forall_congr' fun _ => (encodeTupleWLColor_injective _).eq_iff

/-- Naturality of `wlNat` under arbitrary vertex equivalences `e : V ≃ W`. -/
theorem wlNat_natural {V W : Type*} [Fintype V] [Fintype W] {k : ℕ} (e : V ≃ W)
    (c : (Fin k → W) → ℕ) (x : Fin k → V) :
    wlNat (fun t => c (⇑e ∘ t)) x = wlNat c (⇑e ∘ x) := by
  unfold wlNat
  rw [stableTupleWL_eq, stableTupleWL_eq]
  have hcard : Fintype.card V ^ k = Fintype.card W ^ k := congrArg (· ^ k) (Fintype.card_congr e)
  generalize Fintype.card V ^ k = n at hcard ⊢
  generalize Fintype.card W ^ k = m at hcard ⊢
  subst hcard
  exact congrArg (encodeTupleWLColor n) (tupleWLColoring_natural e c n x)

end WLNat

/-! ### Definitions and recursion invariant -/

section Defs

variable {α : Type*}

/-- Lists of length strictly less than `d` over `S` (via `listsUpTo`). -/
noncomputable def listsLt {β : Type*} [DecidableEq β] (S : Finset β) : ℕ → Finset (List β)
  | 0 => ∅
  | d + 1 => (listsUpTo S.toList d).toFinset

/-- Membership in `listsLt S d`. -/
@[simp, scoped grind =] theorem mem_listsLt {β : Type*} [DecidableEq β] {S : Finset β} {d : ℕ}
    {x : List β} : x ∈ listsLt S d ↔ x.length < d ∧ ∀ a ∈ x, a ∈ S := by
  cases d with
  | zero => simp [listsLt]
  | succ d => simp only [listsLt, List.mem_toFinset, mem_listsUpTo, mem_toList, Nat.lt_succ_iff]

/-- When `2 ≤ |S|`, there are at most `|S| ^ d` lists of length `< d` over `S`. -/
theorem card_listsLt_le {β : Type*} [DecidableEq β] (S : Finset β) (hS : 2 ≤ S.card) (d : ℕ) :
    (listsLt S d).card ≤ S.card ^ d := by
  cases d with
  | zero => simp [listsLt]
  | succ d =>
    refine (List.toFinset_card_le _).trans ?_
    simpa only [length_toList] using
      (length_listsUpTo_lt_pow (l := S.toList) (by simpa [length_toList] using hS) d).le

/-- Extract the ideal-point cells recorded in a choice. -/
def choiceCells (ch : Choice α) : List (Finset α) := ch.entries.filterMap Sum.getRight?

private theorem choiceCells_map_inr (l : List (Finset α)) : choiceCells ⟨l.map Sum.inr⟩ = l := by
  unfold choiceCells
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- `choiceCells` commutes with permutation relabeling. -/
theorem choiceCells_smul [DecidableEq α] (σ : Equiv.Perm α) (ch : Choice α) :
    choiceCells (σ • ch) = (choiceCells ch).map (σ • ·) := by
  unfold choiceCells
  rw [Choice.smul_entries, List.filterMap_map, List.map_filterMap]
  exact congrArg (fun f => List.filterMap f ch.entries) (funext fun q => by cases q <;> rfl)

/-- Binary encoding of the adjacency vector of `x` along a cell list `e`. -/
def nbrCode (A : α → Finset α → Bool) (e : List (Finset α)) (x : α) : ℕ :=
  Nat.ofDigits 2 (e.map fun s => if A x s then 1 else 0)

/-- `nbrCode` is invariant under simultaneous permutation relabeling. -/
theorem nbrCode_smul [DecidableEq α] (σ : Equiv.Perm α) (A : α → Finset α → Bool)
    (e : List (Finset α)) (x : α) :
    nbrCode (relab2 σ A) (e.map (σ • ·)) (σ • x) = nbrCode A e x := by
  unfold nbrCode
  rw [List.map_map]
  exact congrArg (Nat.ofDigits 2)
    (List.map_congr_left fun s _ => by simp only [Function.comp_apply, relab2_smul])

/-- Base-case threshold: `v ^ 2 ≤ 27 * Nat.clog 2 (2 * t) ^ 3`. -/
def IsBase (t v : ℕ) : Prop := v ^ 2 ≤ 27 * Nat.clog 2 (2 * t) ^ 3

/-- Characterization of `IsBase`. -/
theorem isBase_iff (t v : ℕ) : IsBase t v ↔ v ^ 2 ≤ 27 * Nat.clog 2 (2 * t) ^ 3 := by rw [IsBase]

/-- Decidability of `IsBase`. -/
instance (t v : ℕ) : Decidable (IsBase t v) := decidable_of_iff _ (isBase_iff t v).symm

/-- All enumerations of `V₂` packaged as `Choice α` values. -/
noncomputable def enums [DecidableEq α] (V₂ : Finset (Finset α)) : Finset (Choice α) :=
  (Multiset.lists V₂.val).toFinset.image fun l => ⟨l.map Sum.inr⟩

/-- Membership in `enums V₂`. -/
theorem mem_enums [DecidableEq α] {V₂ : Finset (Finset α)} {e : Choice α} :
    e ∈ enums V₂ ↔ ∃ l : List (Finset α), V₂.val = ↑l ∧ e = ⟨l.map Sum.inr⟩ := by
  simp only [enums, mem_image, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩, fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩⟩

/-- There are at most `|V₂| ^ |V₂|` enumerations of `V₂`. -/
theorem card_enums_le [DecidableEq α] (V₂ : Finset (Finset α)) :
    (enums V₂).card ≤ V₂.card ^ V₂.card := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep V₂.val
  have hl' : (l : Multiset (Finset α)) = V₂.val := hl
  have hlen : l.length = V₂.card := by simpa using congrArg Multiset.card hl
  refine (card_image_le.trans (Multiset.toFinset_card_le _)).trans ?_
  rw [← hl', Multiset.lists_coe, Multiset.coe_card, List.length_permutations, ← hlen]
  exact Nat.factorial_le_pow l.length

private theorem enums_nonempty [DecidableEq α] (V₂ : Finset (Finset α)) : (enums V₂).Nonempty :=
  let ⟨l, hl⟩ := Quotient.exists_rep V₂.val; ⟨⟨l.map Sum.inr⟩, mem_enums.mpr ⟨l, hl.symm, rfl⟩⟩

/-- Degree of `x` into `V₂`. -/
def deg (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (x : α) : ℕ :=
  (V₂.filter fun s => A x s).card

/-- Unfolding `deg`. -/
theorem deg_eq (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (x : α) :
    deg V₂ A x = (V₂.filter fun s => A x s).card := by rw [deg]

/-- Size of the bipartite twin class of `x` in `V₁` with respect to `V₂`. -/
def tw (V₁ : Finset α) (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (x : α) : ℕ :=
  (bipTwinClass V₁ V₂ A x).card

/-- Unfolding `tw`. -/
theorem tw_eq (V₁ : Finset α) (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (x : α) :
    tw V₁ V₂ A x = (bipTwinClass V₁ V₂ A x).card := by rw [tw]

/-- Twin-free points of `V₁` having degree `d` into `V₂`. -/
def tfDeg (V₁ : Finset α) (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (d : ℕ) : Finset α :=
  V₁.filter fun x => tw V₁ V₂ A x = 1 ∧ deg V₂ A x = d

/-- Membership in `tfDeg`. -/
@[simp, scoped grind =] theorem mem_tfDeg {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} {d : ℕ} {x : α} :
    x ∈ tfDeg V₁ V₂ A d ↔ x ∈ V₁ ∧ tw V₁ V₂ A x = 1 ∧ deg V₂ A x = d := by
  simp only [tfDeg, mem_filter]

/-- Degrees whose twin-free class in `V₁` has strictly more than `t` points. -/
def bigDegs (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) : Finset ℕ :=
  (V₁.image (deg V₂ A)).filter fun d => t < (tfDeg V₁ V₂ A d).card

/-- Membership in `bigDegs`. -/
@[simp, scoped grind =] theorem mem_bigDegs {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} {d : ℕ} :
    d ∈ bigDegs t V₁ V₂ A ↔ (∃ x ∈ V₁, deg V₂ A x = d) ∧ t < (tfDeg V₁ V₂ A d).card := by
  simp only [bigDegs, mem_filter, mem_image]

/-- Colored partition by `(twin-class size, degree)`, splitting classes with twins. -/
def twinPart (V₁ : Finset α) (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) :
    ColoredPartition α ℕ where
  col x := Nat.pair (tw V₁ V₂ A x) (deg V₂ A x)
  blk x := if tw V₁ V₂ A x = 1 then tfDeg V₁ V₂ A (deg V₂ A x) else bipTwinClass V₁ V₂ A x

/-- Color assigned by `twinPart`. -/
@[simp, scoped grind =] theorem twinPart_col (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (x : α) :
    (twinPart V₁ V₂ A).col x = Nat.pair (tw V₁ V₂ A x) (deg V₂ A x) := by rw [twinPart]

/-- Block assigned by `twinPart`. -/
@[simp, scoped grind =] theorem twinPart_blk (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (x : α) :
    (twinPart V₁ V₂ A).blk x =
      if tw V₁ V₂ A x = 1 then tfDeg V₁ V₂ A (deg V₂ A x) else bipTwinClass V₁ V₂ A x := by
  rw [twinPart]

/-- When every twin class of `V₁` has size at most `t` and `bigDegs t V₁ V₂ A = ∅`,
`twinPart V₁ V₂ A` is an admissible colored `t`-partition of `V₁`. -/
theorem isColoredPartition_twinPart {t : ℕ} {V₁ : Finset α}
    {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    (htw : ∀ x ∈ V₁, (bipTwinClass V₁ V₂ A x).card ≤ t) (hb : bigDegs t V₁ V₂ A = ∅) :
    IsColoredPartition V₁ t (twinPart V₁ V₂ A) := by
  have hblk {v w : α} (hw : w ∈ (twinPart V₁ V₂ A).blk v) :
      tw V₁ V₂ A w = tw V₁ V₂ A v ∧ deg V₂ A w = deg V₂ A v := by
    simp only [twinPart_blk] at hw
    split_ifs at hw with h1
    · exact ⟨(mem_tfDeg.mp hw).2.1.trans h1.symm, (mem_tfDeg.mp hw).2.2⟩
    · exact ⟨by rw [tw, tw, bipTwinClass_eq_of_mem hw],
        congrArg card (filter_congr fun s hs => by rw [(mem_bipTwinClass.mp hw).2 s hs])⟩
  refine ⟨fun v hv => by
      simp only [twinPart_blk]
      split_ifs with h1 <;> [exact mem_tfDeg.mpr ⟨hv, h1, rfl⟩; exact self_mem_bipTwinClass hv],
    fun _ _ => by
      simp only [twinPart_blk]
      split_ifs <;> [exact filter_subset _ V₁; exact bipTwinClass_subset V₁ V₂ A _],
    fun _ _ _ hw => by
      obtain ⟨e1, e2⟩ := hblk hw
      simp only [twinPart_blk] at hw ⊢
      rw [e1, e2]
      split_ifs at hw ⊢ <;> [rfl; exact bipTwinClass_eq_of_mem hw],
    fun _ _ _ hw => let ⟨e1, e2⟩ := hblk hw; congrArg₂ Nat.pair e1 e2,
    fun _ _ _ _ hvw => by
      obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp hvw
      simp only [twinPart_blk]
      rw [← e1, ← e2]
      split_ifs <;> [rfl; exact e1],
    fun v hv h1 w hw hwv => by
      obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp hwv
      simp only [twinPart_blk] at h1
      split_ifs at h1 with htv
      · exact card_le_one.mp h1.le w (mem_tfDeg.mpr ⟨hw, e1.trans htv, e2⟩) v
          (mem_tfDeg.mpr ⟨hv, htv, rfl⟩)
      · exact absurd h1 htv,
    fun v hv => by
      simp only [twinPart_blk]
      split_ifs with h1
      · exact not_lt.mp fun hlt => notMem_empty _ (hb ▸ mem_bigDegs.mpr ⟨⟨v, hv, rfl⟩, hlt⟩)
      · exact htw v hv⟩

/-- Neighborhood of `x` in `V₂`. -/
def nbr (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (x : α) : Finset (Finset α) :=
  V₂.filter fun s => A x s

/-- Membership in `nbr`. -/
@[simp, scoped grind =] theorem mem_nbr {V₂ : Finset (Finset α)} {A : α → Finset α → Bool} {x : α}
    {s : Finset α} : s ∈ nbr V₂ A x ↔ s ∈ V₂ ∧ A x s = true := by simp only [nbr, mem_filter]

/-- Complemented subset size `min(d₁, v - d₁)` when `d₁ ≤ v`. -/
def sOf (v d₁ : ℕ) : ℕ := if v < 2 * d₁ then v - d₁ else d₁

/-- Unfolding `sOf`. -/
theorem sOf_eq (v d₁ : ℕ) : sOf v d₁ = if v < 2 * d₁ then v - d₁ else d₁ := by rw [sOf]

/-- Neighborhood of `x` in `V₂`, complemented when `|V₂| < 2 * d₁`. -/
def fOf [DecidableEq α] (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (d₁ : ℕ) (x : α) :
    Finset (Finset α) :=
  if V₂.card < 2 * d₁ then V₂ \ nbr V₂ A x else nbr V₂ A x

/-- Unfolding `fOf`. -/
theorem fOf_eq [DecidableEq α] (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (d₁ : ℕ) (x : α) :
    fOf V₂ A d₁ x = if V₂.card < 2 * d₁ then V₂ \ nbr V₂ A x else nbr V₂ A x := by rw [fOf]

/-- Arity `min(s, 6 * ⌈log_v n₁⌉)` of the auxiliary hypergraph coloring on `V₂`. -/
def arity (v s n₁ : ℕ) : ℕ := min s (6 * Nat.clog v n₁)

/-- Unfolding `arity`. -/
theorem arity_eq (v s n₁ : ℕ) : arity v s n₁ = min s (6 * Nat.clog v n₁) := by rw [arity]

/-- `d`-ary coloring of `V₂`: `1 + #{e ∈ H | im x ⊆ e}` for injective `x`, `0` otherwise. -/
def daryCol [DecidableEq α] (V₂ : Finset (Finset α)) (H : Finset (Finset (Finset α))) (d : ℕ)
    (x : Fin d → V₂) : ℕ :=
  if (univ.image fun i => (x i).val).card = d then
    1 + (H.filter fun e => (univ.image fun i => (x i).val) ⊆ e).card else 0

/-- Unfolding `daryCol`. -/
theorem daryCol_eq [DecidableEq α] (V₂ : Finset (Finset α)) (H : Finset (Finset (Finset α)))
    (d : ℕ) (x : Fin d → V₂) :
    daryCol V₂ H d x = if (univ.image fun i => (x i).val).card = d then
      1 + (H.filter fun e => (univ.image fun i => (x i).val) ⊆ e).card else 0 := by rw [daryCol]

/-- Cells of `V₂` whose `k`-ary twin class exceeds `|V₂| / 2`. -/
def bigTwins [DecidableEq α] (V₂ : Finset (Finset α)) {d : ℕ} (c : (Fin d → V₂) → ℕ) :
    Finset (Finset α) :=
  (univ.filter fun u : V₂ =>
    V₂.card < 2 * (univ.filter fun w => IsTwin c u w).card).map (Function.Embedding.subtype _)

/-- Unfolding `bigTwins`. -/
theorem bigTwins_eq [DecidableEq α] (V₂ : Finset (Finset α)) {d : ℕ} (c : (Fin d → V₂) → ℕ) :
    bigTwins V₂ c = (univ.filter fun u : V₂ => V₂.card < 2 * (univ.filter fun w =>
      IsTwin c u w).card).map (Function.Embedding.subtype _) := by rw [bigTwins]

/-- Choice between `S` and `V₂ \ S` (Helfgott-Bajpai-Dona, Exercise 5.5). -/
def pickSide [DecidableEq α] (V₁ : Finset α) (V₂ S : Finset (Finset α)) (A : α → Finset α → Bool) :
    Finset (Finset α) :=
  if ∀ x ∈ V₁, 2 * (bipTwinClass V₁ S A x).card < V₁.card + 2 then S else V₂ \ S

/-- Unfolding `pickSide`. -/
theorem pickSide_eq [DecidableEq α] (V₁ : Finset α) (V₂ S : Finset (Finset α))
    (A : α → Finset α → Bool) : pickSide V₁ V₂ S A =
    if ∀ x ∈ V₁, 2 * (bipTwinClass V₁ S A x).card < V₁.card + 2 then S else V₂ \ S := by
  rw [pickSide]

/-- Decode the cells of a choice that lie in `V₂` as a list of elements of `↥V₂`. -/
def decodeV₂ [DecidableEq α] (V₂ : Finset (Finset α)) (ch : Choice α) : List V₂ :=
  (choiceCells ch).filterMap fun s => if h : s ∈ V₂ then some ⟨s, h⟩ else none

/-- Unfolding `decodeV₂`. -/
theorem decodeV₂_eq [DecidableEq α] (V₂ : Finset (Finset α)) (ch : Choice α) : decodeV₂ V₂ ch =
    (choiceCells ch).filterMap fun s => if h : s ∈ V₂ then some ⟨s, h⟩ else none := by
  rw [decodeV₂]

private theorem decodeV₂_map [DecidableEq α] (V₂ : Finset (Finset α)) (x : List V₂) :
    decodeV₂ V₂ ⟨x.map fun u => (Sum.inr u.val : α ⊕ Finset α)⟩ = x := by
  rw [decodeV₂, show (x.map fun u => (Sum.inr u.val : α ⊕ Finset α)) =
    (x.map Subtype.val).map Sum.inr by simp, choiceCells_map_inr]
  induction x with
  | nil => rfl
  | cons u _ ih => simpa [u.property] using ih

/-- Canonical subset of `S` of size in `(|S| / 3, 2 |S| / 3]` when classes have size `≤ 2|S|/3`. -/
def selThird {β : Type*} (S : Finset β) (col : β → ℕ) : Finset β :=
  let cols := (S.image col).sort (· ≤ ·)
  match cols.find? (fun k => decide (S.card < 3 * (S.filter fun x => col x = k).card)) with
  | some k => S.filter fun x => col x = k
  | none =>
    let m := ((List.range (cols.length + 1)).find? fun m =>
      decide (S.card < 3 * (S.filter fun x => col x ∈ cols.take m).card)).getD cols.length
    S.filter fun x => col x ∈ cols.take m

/-- `selThird` commutes with embeddings that preserve the coloring. -/
theorem selThird_map {γ δ : Type*} (S : Finset γ) (col : γ → ℕ) (col' : δ → ℕ) (f : γ ↪ δ)
    (hc : ∀ x, col' (f x) = col x) : selThird (S.map f) col' = (selThird S col).map f := by
  have himg : (S.map f).image col' = S.image col := Finset.ext fun _ => by simp [hc]
  have hfilt (P : ℕ → Prop) [DecidablePred P] :
      ((S.map f).filter fun x => P (col' x)) = (S.filter fun x => P (col x)).map f :=
    Finset.ext fun _ => by
      simp only [mem_filter, mem_map]
      exact ⟨fun ⟨⟨x, hx, e⟩, hP⟩ => ⟨x, ⟨hx, by rwa [← e, hc] at hP⟩, e⟩,
        fun ⟨x, ⟨hx, hP⟩, e⟩ => ⟨⟨x, hx, e⟩, by rwa [← e, hc]⟩⟩
  have e1 (k : ℕ) : ((S.map f).filter fun x => col' x = k).card =
      (S.filter fun x => col x = k).card := by rw [hfilt (· = k), card_map]
  have e2 (l : List ℕ) : ((S.map f).filter fun x => col' x ∈ l).card =
      (S.filter fun x => col x ∈ l).card := by rw [hfilt (· ∈ l), card_map]
  unfold selThird
  simp only [card_map, himg, e1, e2]
  generalize List.find? _ _ = o
  cases o with
  | some k => exact hfilt (· = k)
  | none => exact hfilt (· ∈ ((S.image col).sort (· ≤ ·)).take _)

/-- Initial binary coloring on `V₁' ⊔ V₂` encoding the bipartite edges `A` and 2-skeleton `Y`. -/
def code (A : α → Finset α → Bool) (Y : Finset α → Finset α → ℕ) (a b : α ⊕ Finset α) : ℕ :=
  a.elim (fun x => b.elim (fun _ => 0) fun s => if A x s then 1 else 2)
    fun s => b.elim (fun x => if A x s then 3 else 4) fun s' => 5 + Y s s'

/-- Unfolding `code`. -/
theorem code_eq (A : α → Finset α → Bool) (Y : Finset α → Finset α → ℕ) (a b : α ⊕ Finset α) :
    code A Y a b = a.elim (fun x => b.elim (fun _ => 0) fun s => if A x s then 1 else 2)
      fun s => b.elim (fun x => if A x s then 3 else 4) fun s' => 5 + Y s s' := by rw [code]

/-- Classical `2`-WL refinement of `c₀` on a finite subset `S ⊆ α ⊕ Finset α`, extended by `0`. -/
noncomputable def cohOn [DecidableEq α] (S : Finset (α ⊕ Finset α))
    (c₀ : α ⊕ Finset α → α ⊕ Finset α → ℕ) : α ⊕ Finset α → α ⊕ Finset α → ℕ :=
  fun a b => if h : a ∈ S ∧ b ∈ S then
    wlNat (fun p : Fin 2 → S => c₀ (p 0).val (p 1).val) ![⟨a, h.1⟩, ⟨b, h.2⟩] else 0

/-- `cohOn` commutes with permutation relabeling. -/
theorem cohOn_smul [DecidableEq α] (σ : Equiv.Perm α) (SQ : Finset (α ⊕ Finset α))
    {c₀ c₀' : α ⊕ Finset α → α ⊕ Finset α → ℕ} (hc : ∀ a b, c₀' (σ • a) (σ • b) = c₀ a b)
    (a b : α ⊕ Finset α) : cohOn (σ • SQ) c₀' (σ • a) (σ • b) = cohOn SQ c₀ a b := by
  let e : SQ ≃ ↥(σ • SQ) := ((MulAction.toPerm σ).imageFinset SQ).trans
    (Equiv.subtypeEquivRight fun _ => by rw [smul_finset_def]; rfl)
  unfold cohOn
  by_cases h : a ∈ SQ ∧ b ∈ SQ
  · rw [dite_eq_left ⟨smul_mem_smul_finset h.1, smul_mem_smul_finset h.2⟩, dite_eq_left h]
    have hn := wlNat_natural (k := 2) e
      (fun p : Fin 2 → ↥(σ • SQ) => c₀' (p 0).val (p 1).val) ![⟨a, h.1⟩, ⟨b, h.2⟩]
    rw [show (fun x : Fin 2 → SQ => c₀' ((⇑e ∘ x) 0).val ((⇑e ∘ x) 1).val) =
      fun p : Fin 2 → SQ => c₀ (p 0).val (p 1).val from funext fun _ => hc _ _] at hn
    exact hn.symm ▸ congrArg (wlNat _) (funext fun i => by fin_cases i <;> rfl)
  · rw [dite_eq_right (by rwa [smul_mem_smul_finset_iff, smul_mem_smul_finset_iff]),
      dite_eq_right h]

/-- Union of ideal-point cells contained in a right-side block `B ⊆ α ⊕ Finset α`. -/
def cellOf [DecidableEq α] (B : Finset (α ⊕ Finset α)) : Finset α := B.toRight.sup id

/-- Membership in `cellOf B`. -/
@[simp, scoped grind =] theorem mem_cellOf [DecidableEq α] {B : Finset (α ⊕ Finset α)} {a : α} :
    a ∈ cellOf B ↔ ∃ s, (Sum.inr s : α ⊕ Finset α) ∈ B ∧ a ∈ s := by
  simp only [cellOf, mem_sup, mem_toRight, id_eq]

/-- Extend a binary coloring on `↥V₂` to all `Finset α` by `0`. -/
def extCells [DecidableEq α] (V₂ : Finset (Finset α)) (Y : V₂ → V₂ → ℕ) (s s' : Finset α) : ℕ :=
  if h : s ∈ V₂ ∧ s' ∈ V₂ then Y ⟨s, h.1⟩ ⟨s', h.2⟩ else 0

/-- Unfolding `extCells`. -/
theorem extCells_eq [DecidableEq α] (V₂ : Finset (Finset α)) (Y : V₂ → V₂ → ℕ) (s s' : Finset α) :
    extCells V₂ Y s s' = if h : s ∈ V₂ ∧ s' ∈ V₂ then Y ⟨s, h.1⟩ ⟨s', h.2⟩ else 0 := by
  rw [extCells]

/-- Continuation after Coherent Split-or-Johnson on `C₁ ⊔ C₂`. -/
noncomputable def cohCont [DecidableEq α] (t : ℕ) (V₁ V₁' C₁ : Finset α)
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (o : Option (CohOut (α ⊕ Finset α))) : SplitJohnsonTree α :=
  o.elim (.leaf none) fun co => CohOut.rec
    (fun p => .leaf (some (.inl (addPiece (V₁ \ V₁') (addPiece (V₁' \ C₁)
      ⟨fun x => p.col (.inl x), fun x => (p.blk (.inl x)).toLeft⟩)))))
    (fun W₁ W₂ A' =>
      if W₁.toLeft.card ≤ t then
        .leaf (some (.inl (addPiece (V₁ \ V₁') (addPiece (V₁' \ C₁) (addPiece (C₁ \ W₁.toLeft)
          (ColoredPartition.ofColoring W₁.toLeft fun _ => 0))))))
      else withPiece (V₁ \ V₁') (withPiece (V₁' \ C₁) (withPiece (C₁ \ W₁.toLeft)
        (rec W₁.toLeft (W₂.image cellOf) fun x s =>
          decide (∃ B ∈ W₂, cellOf B = s ∧ A' (.inl x) B))))) co

/-- `cohCont` on a dead leaf `none`. -/
@[simp, scoped grind =] theorem cohCont_none [DecidableEq α] (t : ℕ) (V₁ V₁' C₁ : Finset α)
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α) :
    cohCont t V₁ V₁' C₁ rec none = .leaf none := by rw [cohCont]; rfl

/-- `cohCont` on a colored-partition leaf. -/
theorem cohCont_part [DecidableEq α] (t : ℕ) (V₁ V₁' C₁ : Finset α)
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (p : ColoredPartition (α ⊕ Finset α) ℕ) :
    cohCont t V₁ V₁' C₁ rec (some (.part p)) =
      .leaf (some (.inl (addPiece (V₁ \ V₁') (addPiece (V₁' \ C₁)
        ⟨fun x => p.col (.inl x), fun x => (p.blk (.inl x)).toLeft⟩)))) := by
  rw [cohCont]; rfl

/-- `cohCont` on a reduced bipartite leaf. -/
theorem cohCont_bip [DecidableEq α] (t : ℕ) (V₁ V₁' C₁ : Finset α)
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (W₁ : Finset (α ⊕ Finset α)) (W₂ : Finset (Finset (α ⊕ Finset α)))
    (A' : α ⊕ Finset α → Finset (α ⊕ Finset α) → Bool) :
    cohCont t V₁ V₁' C₁ rec (some (.bip W₁ W₂ A')) =
      if W₁.toLeft.card ≤ t then
        .leaf (some (.inl (addPiece (V₁ \ V₁') (addPiece (V₁' \ C₁) (addPiece (C₁ \ W₁.toLeft)
          (ColoredPartition.ofColoring W₁.toLeft fun _ => 0))))))
      else withPiece (V₁ \ V₁') (withPiece (V₁' \ C₁) (withPiece (C₁ \ W₁.toLeft)
        (rec W₁.toLeft (W₂.image cellOf) fun x s =>
          decide (∃ B ∈ W₂, cellOf B = s ∧ A' (.inl x) B)))) := by
  rw [cohCont]; rfl

/-- Guard requiring every post-choice recursive call to shrink `V₂` to at most two thirds. -/
def shrink (V₂ : Finset (Finset α))
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (V₁' : Finset α) (V₂' : Finset (Finset α)) (A' : α → Finset α → Bool) :
    SplitJohnsonTree α :=
  if 3 * V₂'.card ≤ 2 * V₂.card then rec V₁' V₂' A' else .leaf none

/-- Unfolding `shrink`. -/
theorem shrink_eq (V₂ : Finset (Finset α))
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (V₁' : Finset α) (V₂' : Finset (Finset α)) (A' : α → Finset α → Bool) :
    shrink V₂ rec V₁' V₂' A' =
      if 3 * V₂'.card ≤ 2 * V₂.card then rec V₁' V₂' A' else .leaf none := by rw [shrink]

/-- Dominant-class branch of `dlCont`, parameterized by a binary coloring `cQ` on `V₁' ⊔ V₂`. -/
noncomputable def contB [DecidableEq α] (t : ℕ) (V₁ V₁' : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool)
    (rc : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (cQ : α ⊕ Finset α → α ⊕ Finset α → ℕ) : SplitJohnsonTree α :=
  let t₂ := 2 * V₂.card / 3; let col₂ := fun s => cQ (.inr s) (.inr s)
  if ∀ s ∈ V₂, (V₂.filter fun s' => col₂ s' = col₂ s).card ≤ t₂ then
    withPiece (V₁ \ V₁') (rc V₁' (pickSide V₁' V₂ (selThird V₂ col₂) A) A)
  else
    let C₂ := V₂.filter fun s => t₂ < (V₂.filter fun s' => col₂ s' = col₂ s).card
    let col₁ := fun y => cQ (.inl y) (.inl y)
    let C₁ := V₁'.filter fun y => t < (V₁'.filter fun y' => col₁ y' = col₁ y).card
    if C₁ = ∅ then
      .leaf (some (.inl (addPiece (V₁ \ V₁') (ColoredPartition.ofColoring V₁' col₁))))
    else if ∀ y ∈ C₁, ∀ s ∈ C₂, ∀ y' ∈ C₁, ∀ s' ∈ C₂,
        cQ (.inl y) (.inr s) = cQ (.inl y') (.inr s') then
      withPiece (V₁ \ V₁') (rc V₁' (V₂ \ C₂) A)
    else ((cohSoj (C₁.map ⟨Sum.inl, Sum.inl_injective⟩) (C₂.map ⟨Sum.inr, Sum.inr_injective⟩)
          cQ).trans (fun q => ⟨[q]⟩) (fun ch : Choice α => ch.entries.headD (.inr ∅)) id).bind
        (cohCont t V₁ V₁' C₁ rc)

/-- Unfolding `contB`. -/
theorem contB_eq [DecidableEq α] (t : ℕ) (V₁ V₁' : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool)
    (rc : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (cQ : α ⊕ Finset α → α ⊕ Finset α → ℕ) : contB t V₁ V₁' V₂ A rc cQ =
    let t₂ := 2 * V₂.card / 3; let col₂ := fun s => cQ (.inr s) (.inr s)
    if ∀ s ∈ V₂, (V₂.filter fun s' => col₂ s' = col₂ s).card ≤ t₂ then
      withPiece (V₁ \ V₁') (rc V₁' (pickSide V₁' V₂ (selThird V₂ col₂) A) A)
    else
      let C₂ := V₂.filter fun s => t₂ < (V₂.filter fun s' => col₂ s' = col₂ s).card
      let col₁ := fun y => cQ (.inl y) (.inl y)
      let C₁ := V₁'.filter fun y => t < (V₁'.filter fun y' => col₁ y' = col₁ y).card
      if C₁ = ∅ then
        .leaf (some (.inl (addPiece (V₁ \ V₁') (ColoredPartition.ofColoring V₁' col₁))))
      else if ∀ y ∈ C₁, ∀ s ∈ C₂, ∀ y' ∈ C₁, ∀ s' ∈ C₂,
          cQ (.inl y) (.inr s) = cQ (.inl y') (.inr s') then
        withPiece (V₁ \ V₁') (rc V₁' (V₂ \ C₂) A)
      else ((cohSoj (C₁.map ⟨Sum.inl, Sum.inl_injective⟩) (C₂.map ⟨Sum.inr, Sum.inr_injective⟩)
            cQ).trans (fun q => ⟨[q]⟩) (fun ch : Choice α => ch.entries.headD (.inr ∅)) id).bind
          (cohCont t V₁ V₁' C₁ rc) := by rw [contB]

/-- Continuation after choosing a Design Lemma list `x` over `V₂`. -/
noncomputable def dlCont [DecidableEq α] (t : ℕ) (V₁ V₁' : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) {d : ℕ} (W : (Fin d → V₂) → ℕ)
    (rec₀ : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (x : List V₂) : SplitJohnsonTree α :=
  if ∀ u, (cls1 W x u).card ≤ 2 * V₂.card / 3 then
    withPiece (V₁ \ V₁') (shrink V₂ rec₀ V₁'
      (pickSide V₁' V₂ ((selThird univ (skel1 W x)).map (Function.Embedding.subtype _)) A) A)
  else
    contB t V₁ V₁' V₂ A (shrink V₂ rec₀)
      (cohOn (V₁'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ V₂.map ⟨Sum.inr, Sum.inr_injective⟩)
        (code A (extCells V₂ (skel2 W x))))

/-- Unfolding `dlCont`. -/
theorem dlCont_eq [DecidableEq α] (t : ℕ) (V₁ V₁' : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) {d : ℕ} (W : (Fin d → V₂) → ℕ)
    (rec₀ : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α)
    (x : List V₂) : dlCont t V₁ V₁' V₂ A W rec₀ x =
    if ∀ u, (cls1 W x u).card ≤ 2 * V₂.card / 3 then
      withPiece (V₁ \ V₁') (shrink V₂ rec₀ V₁'
        (pickSide V₁' V₂ ((selThird univ (skel1 W x)).map (Function.Embedding.subtype _)) A) A)
    else
      contB t V₁ V₁' V₂ A (shrink V₂ rec₀)
        (cohOn (V₁'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ V₂.map ⟨Sum.inr, Sum.inr_injective⟩)
          (code A (extCells V₂ (skel2 W x)))) := by rw [dlCont]

/-- One recursion level of Bipartite Split-or-Johnson, with recursive calls supplied by `rec`. -/
noncomputable def bstep [DecidableEq α] (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool)
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α) :
    SplitJohnsonTree α :=
  if h : (bigDegs t V₁ V₂ A).Nonempty then
    let d₁ := (bigDegs t V₁ V₂ A).min' h; let V₁' := tfDeg V₁ V₂ A d₁
    let v := V₂.card; let s := sOf v d₁
    if V₁'.card = v.choose s then .leaf (some (.inr ⟨V₁', V₂, s, fOf V₂ A d₁⟩))
    else if IsBase t v then
      .node (enums V₂) fun e =>
        .leaf (some (.inl (ColoredPartition.ofColoring V₁ (nbrCode A (choiceCells e)))))
    else
      let d := arity v s V₁'.card; let cd := daryCol V₂ (V₁'.image (fOf V₂ A d₁)) d
      let S := bigTwins V₂ cd
      if S.Nonempty then withPiece (V₁ \ V₁') (rec V₁' (pickSide V₁' V₂ S A) A)
      else
        let W := wlNat cd
        .node (((listsLt (univ : Finset V₂) d).filter (DesignGood W (2 * v / 3))).image
            fun x => ⟨x.map fun u => (.inr u.val : α ⊕ Finset α)⟩) fun ch =>
          dlCont t V₁ V₁' V₂ A W rec (decodeV₂ V₂ ch)
  else .leaf (some (.inl (twinPart V₁ V₂ A)))

/-- Unfolding `bstep`. -/
theorem bstep_eq [DecidableEq α] (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool)
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α) :
    bstep t V₁ V₂ A rec =
    if h : (bigDegs t V₁ V₂ A).Nonempty then
      let d₁ := (bigDegs t V₁ V₂ A).min' h; let V₁' := tfDeg V₁ V₂ A d₁
      let v := V₂.card; let s := sOf v d₁
      if V₁'.card = v.choose s then .leaf (some (.inr ⟨V₁', V₂, s, fOf V₂ A d₁⟩))
      else if IsBase t v then
        .node (enums V₂) fun e =>
          .leaf (some (.inl (ColoredPartition.ofColoring V₁ (nbrCode A (choiceCells e)))))
      else
        let d := arity v s V₁'.card; let cd := daryCol V₂ (V₁'.image (fOf V₂ A d₁)) d
        let S := bigTwins V₂ cd
        if S.Nonempty then withPiece (V₁ \ V₁') (rec V₁' (pickSide V₁' V₂ S A) A)
        else
          let W := wlNat cd
          .node (((listsLt (univ : Finset V₂) d).filter (DesignGood W (2 * v / 3))).image
              fun x => ⟨x.map fun u => (.inr u.val : α ⊕ Finset α)⟩) fun ch =>
            dlCont t V₁ V₁' V₂ A W rec (decodeV₂ V₂ ch)
    else .leaf (some (.inl (twinPart V₁ V₂ A))) := by rw [bstep]

/-- **Bipartite Split-or-Johnson** (Helfgott-Bajpai-Dona, Proposition 5.7), defined by strong
recursion on `|V₂|`. -/
noncomputable def bsoj [DecidableEq α] (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) : SplitJohnsonTree α :=
  bstep t V₁ V₂ A fun V₁' V₂' A' =>
    if V₂'.card < V₂.card then bsoj t V₁' V₂' A' else .leaf none
termination_by V₂.card

/-- Unfolding equation for `bsoj`. -/
theorem bsoj_eq [DecidableEq α] (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) : bsoj t V₁ V₂ A = bstep t V₁ V₂ A fun V₁' V₂' A' =>
      if V₂'.card < V₂.card then bsoj t V₁' V₂' A' else .leaf none := by rw [bsoj]

/-- Recursion invariant of Bipartite Split-or-Johnson (Helfgott-Bajpai-Dona, Proposition 5.7). -/
structure BInv (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) : Prop where
  /-- Every ideal-point cell in `V₂` is nonempty. -/
  cells_ne : ∀ s ∈ V₂, s.Nonempty
  /-- Distinct cells of `V₂` are pairwise disjoint. -/
  cells_disj : ∀ s ∈ V₂, ∀ s' ∈ V₂, s ≠ s' → Disjoint s s'
  /-- The number of cells is at most `t`. -/
  v_le : V₂.card ≤ t
  /-- `|V₁| ≤ 2 * t`. -/
  v₁_le : V₁.card ≤ 2 * t
  /-- Every bipartite twin class of `V₁` has size at most `t`. -/
  twin_le : ∀ x ∈ V₁, (bipTwinClass V₁ V₂ A x).card ≤ t

end Defs

/-! ### Auxiliary lemmas: third-selection, `pickSide`, `cohOn`, pullbacks, and `cellOf` -/

section Aux

variable {α : Type*}

/-- `selThird S col` is a subset of `S`. -/
theorem selThird_subset {β : Type*} (S : Finset β) (col : β → ℕ) : selThird S col ⊆ S := by
  unfold selThird
  dsimp only
  split <;> exact filter_subset _ _

private theorem selThird_spec {β : Type*} (S : Finset β) (col : β → ℕ)
    (hS : S.Nonempty) (h : ∀ x ∈ S, 3 * (S.filter fun y => col y = col x).card ≤ 2 * S.card) :
    selThird S col ⊆ S ∧ S.card < 3 * (selThird S col).card ∧
      3 * (selThird S col).card ≤ 2 * S.card := by
  classical
  have hmem (k : ℕ) : k ∈ (S.image col).sort (· ≤ ·) ↔ ∃ x ∈ S, col x = k := by
    rw [Finset.mem_sort, mem_image]
  unfold selThird
  dsimp only
  split
  · rename_i k hk
    obtain ⟨x, hx, rfl⟩ := (hmem k).mp (List.mem_of_find?_eq_some hk)
    exact ⟨filter_subset _ _, by simpa only [decide_eq_true_eq] using List.find?_some hk, h x hx⟩
  · rename_i hk
    rw [List.find?_eq_none] at hk
    set cols := (S.image col).sort (· ≤ ·)
    have hsome : ((List.range (cols.length + 1)).find? fun m =>
        decide (S.card < 3 * (S.filter fun x => col x ∈ cols.take m).card)).isSome :=
      List.find?_isSome.mpr ⟨cols.length, List.mem_range.mpr (by omega), by
        rw [decide_eq_true_eq, List.take_length,
          filter_true_of_mem fun x hx => (hmem _).mpr ⟨x, hx, rfl⟩]
        have := hS.card_pos; omega⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
    rw [hm, Option.getD_some]
    obtain ⟨hq, hmr, hlt⟩ := List.find?_range_eq_some.mp hm
    simp only [decide_eq_true_eq] at hq
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by
      have : m ≠ 0 := fun e => by subst e; simp at hq
      omega⟩
    have hj : 3 * (S.filter fun x => col x ∈ cols.take j).card ≤ S.card := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] using hlt j (by omega)
    have hjl : j < cols.length := by have := List.mem_range.mp hmr; omega
    have hk' : 3 * (S.filter fun x => col x = cols[j]).card ≤ S.card := by
      simpa only [decide_eq_true_eq, not_lt] using hk cols[j] (List.getElem_mem hjl)
    have hsub : (S.filter fun x => col x ∈ cols.take (j + 1)) ⊆
        (S.filter fun x => col x ∈ cols.take j) ∪ S.filter fun x => col x = cols[j] := by
      intro _ hx
      simp only [mem_filter, List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some,
        List.mem_append, List.mem_singleton] at hx
      exact hx.2.elim (fun h1 => mem_union_left _ (mem_filter.mpr ⟨hx.1, h1⟩))
        (fun h1 => mem_union_right _ (mem_filter.mpr ⟨hx.1, h1⟩))
    have := (card_le_card hsub).trans (card_union_le _ _)
    exact ⟨filter_subset _ _, hq, by omega⟩

private theorem pickSide_subset [DecidableEq α] (V₁ : Finset α) {V₂ S : Finset (Finset α)}
    (A : α → Finset α → Bool) (hS : S ⊆ V₂) : pickSide V₁ V₂ S A ⊆ V₂ := by
  rw [pickSide]; split_ifs <;> [exact hS; exact sdiff_subset]

private theorem pickSide_card [DecidableEq α] (V₁ : Finset α) (V₂ S : Finset (Finset α))
    (A : α → Finset α → Bool) :
    (pickSide V₁ V₂ S A).card = S.card ∨ (pickSide V₁ V₂ S A).card = (V₂ \ S).card := by
  rw [pickSide]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem pickSide_twin [DecidableEq α] {V₁ : Finset α} {V₂ S : Finset (Finset α)}
    {A : α → Finset α → Bool} (htf : ∀ x ∈ V₁, bipTwinClass V₁ V₂ A x = {x}) (hS : S ⊆ V₂) :
    ∀ x ∈ V₁, 2 * (bipTwinClass V₁ (pickSide V₁ V₂ S A) A x).card < V₁.card + 2 := by
  rw [pickSide]; split_ifs with hc
  · exact hc
  · exact (bipTwinClass_split (by rwa [union_sdiff_of_subset hS])).resolve_left hc

private theorem isCoherent2_pair {V : Type*} [Finite V] {c : (Fin 2 → V) → ℕ} (hc : IsCoherent c) :
    IsCoherent2 fun a b => c ![a, b] :=
  (funext fun a => funext fun b => by
    rw [skel2_apply]
    exact congrArg c (funext fun i => by fin_cases i <;> simp [pad2_eq, pad2_gt]) :
    (fun a b => c ![a, b]) = skel2 c []) ▸ isCoherent2_skel2 hc (x := []) (by simp)

private theorem isCoh2On_cohOn [DecidableEq α] (S : Finset (α ⊕ Finset α))
    (c₀ : α ⊕ Finset α → α ⊕ Finset α → ℕ) : IsCoh2On S (cohOn S c₀) :=
  isCoh2On_iff.mpr <| (show (fun x y : S => cohOn S c₀ x.val y.val) =
      fun x y => wlNat (fun p : Fin 2 → S => c₀ (p 0).val (p 1).val) ![x, y] from
    funext fun x => funext fun y => by simp only [cohOn, x.property, y.property, and_self,
      dite_true]) ▸ isCoherent2_pair (isCoherent_wlNat _)

private theorem cohOn_refines [DecidableEq α] {S : Finset (α ⊕ Finset α)}
    {c₀ : α ⊕ Finset α → α ⊕ Finset α → ℕ} {a b a' b' : α ⊕ Finset α}
    (ha : a ∈ S) (hb : b ∈ S) (ha' : a' ∈ S) (hb' : b' ∈ S)
    (h : cohOn S c₀ a b = cohOn S c₀ a' b') : c₀ a b = c₀ a' b' := by
  simp only [cohOn, ha, hb, ha', hb', and_self, dite_true] at h
  simpa using wlNat_refines _ h

private theorem card_toLeft_of_subset {S : Finset α} {B : Finset (α ⊕ Finset α)}
    (h : B ⊆ S.map ⟨Sum.inl, Sum.inl_injective⟩) : B.toLeft.card = B.card := by
  have hr : B.toRight = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hs =>
    let ⟨_, _, hy⟩ := mem_map.mp (h (mem_toRight.mp hs)); by simp at hy
  simpa [hr] using card_toLeft_add_card_toRight (u := B)

private theorem isColoredPartition_toLeft {S : Finset α} {k : ℕ}
    {p : ColoredPartition (α ⊕ Finset α) ℕ}
    (hp : IsColoredPartition (S.map ⟨Sum.inl, Sum.inl_injective⟩) k p) :
    IsColoredPartition S k ⟨fun x => p.col (.inl x), fun x => (p.blk (.inl x)).toLeft⟩ := by
  have hm {x} (hx : x ∈ S) : (Sum.inl x : α ⊕ Finset α) ∈ S.map ⟨Sum.inl, Sum.inl_injective⟩ :=
    mem_map_of_mem _ hx
  have hc {x} (hx : x ∈ S) : (p.blk (.inl x)).toLeft.card = (p.blk (.inl x)).card :=
    card_toLeft_of_subset (hp.blk_sub _ (hm hx))
  exact ⟨fun _ hx => mem_toLeft.mpr (hp.mem_blk _ (hm hx)),
    fun _ hx _ hy => let ⟨z, hz, e⟩ := mem_map.mp (hp.blk_sub _ (hm hx) (mem_toLeft.mp hy))
      Sum.inl_injective e ▸ hz,
    fun _ hx _ hy => congrArg toLeft (hp.blk_eq _ (hm hx) _ (mem_toLeft.mp hy)),
    fun _ hx _ hy => hp.col_eq _ (hm hx) _ (mem_toLeft.mp hy),
    fun _ hx _ hy e => (hc hx).trans ((hp.card_eq _ (hm hx) _ (hm hy) e).trans (hc hy).symm),
    fun _ hx h1 _ hy e => Sum.inl_injective
      (hp.admissible _ (hm hx) (by rwa [← hc hx]) _ (hm hy) e),
    fun _ hx => (hc hx).le.trans (hp.card_le _ (hm hx))⟩

private theorem cellOf_nonempty [DecidableEq α] {V₂ : Finset (Finset α)}
    (hne : ∀ s ∈ V₂, s.Nonempty) {B : Finset (α ⊕ Finset α)} (hB : B.Nonempty)
    (hsub : B ⊆ V₂.map ⟨Sum.inr, Sum.inr_injective⟩) : (cellOf B).Nonempty := by
  obtain ⟨_, hq⟩ := hB
  obtain ⟨s, hs, rfl⟩ := mem_map.mp (hsub hq)
  exact let ⟨a, ha⟩ := hne s hs; ⟨a, mem_cellOf.mpr ⟨s, hq, ha⟩⟩

private theorem cellOf_disjoint [DecidableEq α] {V₂ : Finset (Finset α)}
    (hdisj : ∀ s ∈ V₂, ∀ s' ∈ V₂, s ≠ s' → Disjoint s s')
    {B B' : Finset (α ⊕ Finset α)} (hsub : B ⊆ V₂.map ⟨Sum.inr, Sum.inr_injective⟩)
    (hsub' : B' ⊆ V₂.map ⟨Sum.inr, Sum.inr_injective⟩) (hBB : Disjoint B B') :
    Disjoint (cellOf B) (cellOf B') :=
  disjoint_left.mpr fun _ ha ha' => by
    obtain ⟨_, hs, has⟩ := mem_cellOf.mp ha
    obtain ⟨_, hs', has'⟩ := mem_cellOf.mp ha'
    obtain ⟨s₀, hs₀, e⟩ := mem_map.mp (hsub hs)
    obtain ⟨s₁, hs₁, e'⟩ := mem_map.mp (hsub' hs')
    obtain rfl := Sum.inr_injective e; obtain rfl := Sum.inr_injective e'
    exact if hss : s₀ = s₁ then disjoint_left.mp hBB hs (hss ▸ hs')
      else disjoint_left.mp (hdisj _ hs₀ _ hs₁ hss) has has'

end Aux

/-! ### The Johnson test and the `d`-ary hypergraph structure -/

section Dary

variable {α : Type*} [DecidableEq α]

private theorem invariant_of_bigTwins_full {V₂ : Finset (Finset α)} {d : ℕ} {c : (Fin d → V₂) → ℕ}
    (hfull : V₂.card ≤ (bigTwins V₂ c).card) (π : Equiv.Perm V₂) (x : Fin d → V₂) :
    c (⇑π ∘ x) = c x := by
  have hfilt : (univ.filter fun u : V₂ =>
      V₂.card < 2 * (univ.filter fun w => IsTwin c u w).card) = univ :=
    eq_univ_of_card _ (le_antisymm (card_le_univ _)
      (by rw [Fintype.card_coe]; simpa [bigTwins] using hfull))
  have hall (u w : V₂) : IsTwin c u w := by
    have := (mem_filter.mp (hfilt ▸ mem_univ u)).2
    have := (mem_filter.mp (hfilt ▸ mem_univ w)).2
    obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ (univ.filter fun z => IsTwin c u z))
      (subset_univ (univ.filter fun z => IsTwin c w z)) (by rw [card_univ, Fintype.card_coe]; omega)
    exact ((mem_filter.mp (mem_inter.mp hz).1).2).trans ((mem_filter.mp (mem_inter.mp hz).2).2).symm
  induction π using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul _ a b _ ih =>
    rw [Equiv.Perm.coe_mul, Function.comp_assoc, isTwin_iff.mp (hall a b), ih]

private theorem daryCol_const_of_invariant {V₂ : Finset (Finset α)}
    {H : Finset (Finset (Finset α))} {d : ℕ}
    (hinv : ∀ (π : Equiv.Perm V₂) (x : Fin d → V₂), daryCol V₂ H d (⇑π ∘ x) = daryCol V₂ H d x)
    (T T' : Finset (Finset α)) (hT : T ⊆ V₂) (hT' : T' ⊆ V₂) (hTc : T.card = d)
    (hT'c : T'.card = d) :
    (H.filter fun e => T ⊆ e).card = (H.filter fun e => T' ⊆ e).card := by
  classical
  have hsubC {U : Finset (Finset α)} (hU : U ⊆ V₂) (hUc : U.card = d) :
      (U.subtype (· ∈ V₂)).card = d := by
    rw [card_subtype, filter_true_of_mem fun _ hx => hU hx, hUc]
  let D : Finset V₂ := T.subtype (· ∈ V₂)
  let D' : Finset V₂ := T'.subtype (· ∈ V₂)
  let eD : D ≃ Fin d := D.equivFin.trans (finCongr (hsubC hT hTc))
  let x : Fin d → V₂ := fun i => (eD.symm i).val
  let e : D ≃ D' := Fintype.equivOfCardEq
    (by simp only [Fintype.card_coe]; exact (hsubC hT hTc).trans (hsubC hT' hT'c).symm)
  let π : Equiv.Perm V₂ := Equiv.extendSubtype e
  have himg {U : Finset (Finset α)} (hU : U.card = d) (f : Fin d → V₂) (hf : Function.Injective f)
      (hmem : ∀ i, (f i).val ∈ U) : (univ.image fun i => (f i).val) = U :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hmem i)
      (by rw [card_image_of_injective _ fun _ _ h => hf (Subtype.ext h), card_univ,
        Fintype.card_fin, hU])
  have hximg := himg hTc x (fun _ _ h => eD.symm.injective (Subtype.ext h))
    fun i => mem_subtype.mp (eD.symm i).property
  have hyimg := himg hT'c (⇑π ∘ x) (π.injective.comp fun _ _ h => eD.symm.injective (Subtype.ext h))
    fun i => by
      rw [Function.comp_apply, Equiv.extendSubtype_apply_of_mem e _ (eD.symm i).property]
      exact mem_subtype.mp (e (eD.symm i)).property
  have h1 := hinv π x
  simp only [daryCol, hximg, hyimg, hTc, hT'c, ↓reduceIte] at h1
  omega

omit [DecidableEq α] in
/-- Neighborhood sets are injective on each twin-free degree class `tfDeg V₁ V₂ A d`. -/
theorem nbr_injOn {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool} (d : ℕ) :
    Set.InjOn (nbr V₂ A) (tfDeg V₁ V₂ A d) := fun x hx y hy hxy =>
  let ⟨hx₁, hxtw, _⟩ := mem_tfDeg.mp (mem_coe.mp hx)
  card_le_one.mp hxtw.le x (self_mem_bipTwinClass hx₁) y <|
    mem_bipTwinClass.mpr ⟨(mem_tfDeg.mp (mem_coe.mp hy)).1, fun s hs =>
      Bool.eq_iff_iff.mpr (by simpa [mem_nbr, hs] using congrArg (s ∈ ·) hxy)⟩

omit [DecidableEq α] in
/-- Every degree `d₁ ∈ bigDegs t V₁ V₂ A` satisfies `2 ≤ d₁` and `d₁ + 2 ≤ |V₂|` under `BInv`. -/
theorem bounds_of_mem_bigDegs {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) {d₁ : ℕ} (hd : d₁ ∈ bigDegs t V₁ V₂ A) :
    2 ≤ d₁ ∧ d₁ + 2 ≤ V₂.card := by
  classical
  have ht := (mem_bigDegs.mp hd).2
  have hle : (tfDeg V₁ V₂ A d₁).card ≤ V₂.card.choose d₁ := by
    rw [← card_image_of_injOn (nbr_injOn d₁), ← card_powersetCard]
    exact card_le_card fun _ he => let ⟨_, hx, e⟩ := mem_image.mp he
      e ▸ mem_powersetCard.mpr ⟨filter_subset _ _, (mem_tfDeg.mp hx).2.2⟩
  have := h.v_le
  have := h.v₁_le
  have := card_le_card (show tfDeg V₁ V₂ A d₁ ⊆ V₁ from filter_subset _ _)
  by_contra hne
  have : V₂.card.choose d₁ ≤ max V₂.card 1 := by
    rcases show d₁ < 2 ∨ V₂.card < d₁ + 2 by omega with hlt | hlt
    · rcases (show d₁ = 0 ∨ d₁ = 1 by omega) with rfl | rfl <;> simp
    · rcases lt_trichotomy V₂.card d₁ with h' | rfl | h'
      · rw [Nat.choose_eq_zero_of_lt h']; omega
      · simp
      · rw [show V₂.card = d₁ + 1 by omega, Nat.choose_succ_self_right]; omega
  omega

/-- `fOf V₂ A d₁` maps `tfDeg V₁ V₂ A d₁` into `sOf`-element subsets of `V₂`. -/
theorem fOf_mem {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool} {d₁ : ℕ}
    {x : α} (hx : x ∈ tfDeg V₁ V₂ A d₁) : fOf V₂ A d₁ x ∈ V₂.powersetCard (sOf V₂.card d₁) := by
  have hc : (nbr V₂ A x).card = d₁ := (mem_tfDeg.mp hx).2.2
  have hsub : nbr V₂ A x ⊆ V₂ := filter_subset _ _
  rw [mem_powersetCard, fOf, sOf]
  split_ifs <;> [exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub, hc]⟩; exact ⟨hsub, hc⟩]

/-- `fOf V₂ A d₁` is injective on `tfDeg V₁ V₂ A d₁`. -/
theorem fOf_injOn {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool} (d₁ : ℕ) :
    Set.InjOn (fOf V₂ A d₁) (tfDeg V₁ V₂ A d₁) := fun x hx y hy hxy => by
  refine nbr_injOn d₁ hx hy ?_
  rw [fOf, fOf] at hxy
  split_ifs at hxy
  · rw [← Finset.sdiff_sdiff_eq_self (show nbr V₂ A x ⊆ V₂ from filter_subset _ _),
      ← Finset.sdiff_sdiff_eq_self (show nbr V₂ A y ⊆ V₂ from filter_subset _ _), hxy]
  · exact hxy

omit [DecidableEq α] in
/-- Outside the base case (`¬ IsBase t |V₂|`), `BInv` implies `6 ≤ |V₂|`. -/
theorem six_le_of_not_isBase {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hb : ¬ IsBase t V₂.card) : 6 ≤ V₂.card := by
  rw [isBase_iff] at hb
  have hvpos : 0 < V₂.card := Nat.pos_of_ne_zero fun hv0 => hb (by simp [hv0])
  have := h.v_le
  have := Nat.one_le_pow 3 _ (Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < 2 * t))
  by_contra hv
  have := Nat.pow_le_pow_left (show V₂.card ≤ 5 by omega) 2
  omega

private theorem choose_gt_of_cube {v j n₁ : ℕ} (hj : 1 ≤ j) (hn : n₁ ≤ v ^ j)
    (hjv : 27 * j ^ 3 < v ^ 2) (h3 : 3 * j ≤ v) : n₁ < v.choose (3 * j) := by
  by_contra hc
  have e1 : v ^ (3 * j) ≤ v.choose (3 * j) * (3 * j) ^ (3 * j) := by
    simpa only [Nat.choose_self, one_mul] using Nat.choose_mul_pow_le h3 (3 * j)
  have e2 : (3 * j) ^ (3 * j) < v ^ (2 * j) := by
    rw [pow_mul, pow_mul, show (3 * j) ^ 3 = 27 * j ^ 3 by ring]
    exact Nat.pow_lt_pow_left hjv (by omega)
  have := Nat.mul_le_mul_right ((3 * j) ^ (3 * j)) ((not_lt.mp hc).trans hn)
  have e4 := Nat.mul_lt_mul_of_pos_left e2 (pow_pos (by omega : 0 < v) j)
  rw [← pow_add, show j + 2 * j = 3 * j by ring] at e4
  omega

private theorem johnson_valid {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) {d₁ : ℕ} (hd : d₁ ∈ bigDegs t V₁ V₂ A)
    (hJ : (tfDeg V₁ V₂ A d₁).card = V₂.card.choose (sOf V₂.card d₁)) :
    IsCellJohnson V₁ t ⟨tfDeg V₁ V₂ A d₁, V₂, sOf V₂.card d₁, fOf V₂ A d₁⟩ := by
  obtain ⟨hd2, hdv⟩ := bounds_of_mem_bigDegs h hd
  have hs : 2 ≤ sOf V₂.card d₁ ∧ 2 * sOf V₂.card d₁ ≤ V₂.card := by unfold sOf; split_ifs <;> omega
  have heq : (tfDeg V₁ V₂ A d₁).image (fOf V₂ A d₁) = V₂.powersetCard (sOf V₂.card d₁) :=
    eq_of_subset_of_card_le (fun _ he => let ⟨_, hx, e⟩ := mem_image.mp he; e ▸ fOf_mem hx)
      (by rw [card_powersetCard, card_image_of_injOn (fOf_injOn d₁), hJ])
  exact ⟨fun _ hx => (mem_tfDeg.mp hx).1, (mem_bigDegs.mp hd).2, hs.1, hs.2, h.cells_ne,
    h.cells_disj, fun _ hx => fOf_mem hx,
    fun _ hx _ hy => fOf_injOn d₁ (mem_coe.mpr hx) (mem_coe.mpr hy),
    fun T hT => mem_image.mp (heq.symm ▸ hT)⟩

omit [DecidableEq α] in
/-- Outside the base case, the `d`-ary WL arity for any `d₁ ∈ bigDegs` is at least `2`. -/
theorem two_le_arity {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    (h : BInv t V₁ V₂ A) (hb : ¬ IsBase t V₂.card) {d₁ : ℕ} (hd : d₁ ∈ bigDegs t V₁ V₂ A) :
    2 ≤ arity V₂.card (sOf V₂.card d₁) (tfDeg V₁ V₂ A d₁).card := by
  obtain ⟨hd2, hdv⟩ := bounds_of_mem_bigDegs h hd
  have : 2 ≤ sOf V₂.card d₁ := by unfold sOf; split_ifs <;> omega
  have := six_le_of_not_isBase h hb
  have := (mem_bigDegs.mp hd).2
  have := h.v_le
  have : 0 < Nat.clog V₂.card (tfDeg V₁ V₂ A d₁).card := Nat.clog_pos (by omega) (by omega)
  exact le_min (by omega) (by omega)

/-- **Ray-Chaudhuri-Wilson twin bound for uniform hypergraphs**: if `H` is a proper `s`-uniform
hypergraph on `V₂` (`1 < |H|`, `|H| ≠ |V₂|.choose s`) with
`27 * (Nat.clog |V₂| |H|) ^ 3 < |V₂| ^ 2`, then strictly fewer than `|V₂|` elements of `V₂` belong
to `bigTwins V₂ (daryCol V₂ H (arity |V₂| s |H|))`. -/
theorem card_bigTwins_daryCol_lt {V₂ : Finset (Finset α)} {H : Finset (Finset (Finset α))} {s : ℕ}
    (hH : ∀ e ∈ H, e ⊆ V₂ ∧ e.card = s) (hH2 : 1 < H.card) (hHproper : H.card ≠ V₂.card.choose s)
    (hcube : 27 * Nat.clog V₂.card H.card ^ 3 < V₂.card ^ 2) :
    (bigTwins V₂ (daryCol V₂ H (arity V₂.card s H.card))).card < V₂.card := by
  have hHle : H.card ≤ V₂.card.choose s :=
    (card_le_card fun _ he => mem_powersetCard.mpr (hH _ he)).trans_eq (card_powersetCard _ _)
  obtain ⟨e₀, he₀H⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨he₀sub, he₀c⟩ := hH e₀ he₀H
  have hsv : s ≤ V₂.card := he₀c ▸ card_le_card he₀sub
  have hv2 : 1 < V₂.card := by
    by_contra hv
    rcases (show V₂.card = 0 ∨ V₂.card = 1 by omega) with hV | hV <;>
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
      simp only [hV, Nat.choose_zero_right, Nat.choose_one_right] at hHle <;> omega
  set j := Nat.clog V₂.card H.card
  have hj : 1 ≤ j := Nat.clog_pos hv2 hH2
  set d := arity V₂.card s H.card
  by_contra hlt
  have hconst := daryCol_const_of_invariant (H := H) (invariant_of_bigTwins_full (not_lt.mp hlt))
  obtain ⟨T₀, hT₀e, hT₀c⟩ := exists_subset_card_eq (s := e₀) (n := d)
    (by rw [he₀c]; exact min_le_left _ _)
  have hl : 1 ≤ (H.filter fun e => T₀ ⊆ e).card := card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀H, hT₀e⟩⟩
  by_cases hsj : s ≤ 6 * j
  · have hsubH : V₂.powersetCard s ⊆ H := fun T hT => by
      obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
      obtain ⟨e, he⟩ := card_pos.mp (by
        rw [hconst T T₀ hTsub (hT₀e.trans he₀sub) (hTcard.trans (min_eq_left hsj).symm) hT₀c]
        omega)
      obtain ⟨heH, hTe⟩ := mem_filter.mp he
      exact (eq_of_subset_of_card_le hTe (by rw [(hH e heH).2, hTcard])) ▸ heH
    exact hHproper (le_antisymm hHle ((card_powersetCard _ _).symm.trans_le (card_le_card hsubH)))
  · have hrcw := ray_chaudhuri_wilson (B := H) V₂ Subtype.val
      (s := min (3 * j) (V₂.card - s)) (t := 6 * j) (u := s)
      (l := (H.filter fun e => T₀ ⊆ e).card)
      (fun b => (hH b.val b.property).1) (fun b => (hH b.val b.property).2)
      (fun T hT hTc => by
        rw [← card_map (Function.Embedding.subtype _),
          show (univ.filter fun b : H => T ⊆ b.val).map (Function.Embedding.subtype _) =
            H.filter fun e => T ⊆ e from Finset.ext fun _ => by simp [and_comm]]
        exact hconst T T₀ hT (hT₀e.trans he₀sub) (hTc.trans (min_eq_right (by omega)).symm) hT₀c)
      hl (by omega) (by omega) (by omega)
    rw [Fintype.card_coe] at hrcw
    rcases le_or_gt (3 * j) (V₂.card - s) with h3 | h3
    · rw [min_eq_left h3] at hrcw
      have := choose_gt_of_cube hj (Nat.le_pow_clog hv2 H.card) hcube (by omega)
      omega
    · rw [min_eq_right h3.le, Nat.choose_symm hsv] at hrcw
      exact hHproper (le_antisymm hHle hrcw)

/-- Outside the base case and Johnson equality, `bigTwins` of the `d`-ary hypergraph coloring has
cardinality strictly less than `|V₂|`. -/
theorem bigTwins_card_lt {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    (h : BInv t V₁ V₂ A) (hb : ¬ IsBase t V₂.card) {d₁ : ℕ} (hd : d₁ ∈ bigDegs t V₁ V₂ A)
    (hJ : (tfDeg V₁ V₂ A d₁).card ≠ V₂.card.choose (sOf V₂.card d₁)) :
    (bigTwins V₂ (daryCol V₂ ((tfDeg V₁ V₂ A d₁).image (fOf V₂ A d₁))
      (arity V₂.card (sOf V₂.card d₁) (tfDeg V₁ V₂ A d₁).card))).card < V₂.card := by
  have hv6 := six_le_of_not_isBase h hb
  have hHcard := card_image_of_injOn (fOf_injOn (V₁ := V₁) (V₂ := V₂) (A := A) d₁)
  rw [← hHcard]
  refine card_bigTwins_daryCol_lt
    (fun _ he => let ⟨_, hx, e⟩ := mem_image.mp he; e ▸ mem_powersetCard.mp (fOf_mem hx))
    (by have := (mem_bigDegs.mp hd).2; have := h.v_le; omega) (by omega) ?_
  have hjL : Nat.clog V₂.card (tfDeg V₁ V₂ A d₁).card ≤ Nat.clog 2 (2 * t) :=
    (Nat.clog_anti_left (by norm_num) (by omega)).trans (Nat.clog_mono_right 2
      ((card_le_card (filter_subset _ V₁)).trans h.v₁_le))
  rw [hHcard]
  exact (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hjL 3)).trans_lt
    (not_le.mp ((isBase_iff t V₂.card).not.mp hb))

private theorem exists_designGood {V₂ : Finset (Finset α)} {d : ℕ} (hd : 1 ≤ d)
    (cd : (Fin d → V₂) → ℕ) (hS : bigTwins V₂ cd = ∅) :
    ∃ x ∈ listsLt (univ : Finset V₂) d, DesignGood (wlNat cd) (2 * V₂.card / 3) x := by
  have hsmall (u : V₂) : 2 * (univ.filter fun w => IsTwin cd u w).card ≤ V₂.card := by
    unfold bigTwins at hS
    simpa using filter_eq_empty_iff.mp (map_eq_empty.mp hS) (mem_univ u)
  obtain ⟨x, hx, hgood⟩ := design_lemma (V := V₂) (t := 2 * V₂.card / 3)
    (isCoherent_wlNat cd) (by rw [Fintype.card_coe]; omega) fun T hT => by
      rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · have := card_le_card (show T ⊆ univ.filter fun w => IsTwin cd u w from
          fun w hw => mem_filter.mpr ⟨mem_univ _, (isTwin_wlNat_iff cd u w).mp (hT u hu w hw)⟩)
        have := hsmall u
        omega
  exact ⟨x, mem_listsLt.mpr ⟨by omega, fun _ _ => mem_univ _⟩, hgood⟩

end Dary

/-! ### After the Design Lemma's choice -/

section PostDesign

variable {α : Type*} [DecidableEq α]

private abbrev TreeValid (t : ℕ) (V₁ : Finset α) (T : SplitJohnsonTree α) : Prop :=
  T.Live ∧ T.AllLeaves (ValidOut V₁ t)

private abbrev RecValid (t : ℕ) (V₂ : Finset (Finset α))
    (rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α) : Prop :=
  ∀ V₁'' V₂'' A'', V₂''.card < V₂.card → BInv t V₁'' V₂'' A'' → TreeValid t V₁'' (rec V₁'' V₂'' A'')

private abbrev inlE : α ↪ α ⊕ Finset α := ⟨Sum.inl, Sum.inl_injective⟩
private abbrev inrE : Finset α ↪ α ⊕ Finset α := ⟨Sum.inr, Sum.inr_injective⟩

omit [DecidableEq α] in
/-- When `|S| < 2 * k + 2`, any fiber of `f` of size `> k` is the unique such fiber in `S`. -/
theorem dominant_fiber_eq {β : Type*} {S : Finset β} {f : β → ℕ} {k : ℕ} (hk : S.card < 2 * k + 2)
    {s₀ : β} (hbig : k < (S.filter fun y => f y = f s₀).card) :
    (S.filter fun y => k < (S.filter fun z => f z = f y).card) = S.filter fun y => f y = f s₀ := by
  classical
  refine filter_congr fun y _ => ⟨fun hy => ?_, fun he => by simpa only [he] using hbig⟩
  by_contra hne
  have hdisj : Disjoint (S.filter fun z => f z = f y) (S.filter fun z => f z = f s₀) :=
    disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hsub := union_subset (filter_subset (fun z => f z = f y) S)
    (filter_subset (fun z => f z = f s₀) S)
  finset_card

omit [DecidableEq α] in
private theorem BInv.of_subset {t : ℕ} {V₁ V₁' : Finset α} {V₂ V₂' : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (hV₂' : V₂' ⊆ V₂)
    (htw : ∀ x ∈ V₁', 2 * (bipTwinClass V₁' V₂' A x).card < V₁'.card + 2) : BInv t V₁' V₂' A :=
  ⟨fun s hs => h.cells_ne s (hV₂' hs), fun s hs s' hs' => h.cells_disj s (hV₂' hs) s' (hV₂' hs'),
    (card_le_card hV₂').trans h.v_le, (card_le_card hV₁').trans h.v₁_le,
    fun x hx => by have := htw x hx; have := h.v₁_le; have := card_le_card hV₁'; omega⟩

private theorem recPiece_valid {t : ℕ} {V₁ V₁' : Finset α} {V₂ V₂' : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (htV₁' : t < V₁'.card)
    (hv : 6 ≤ V₂.card) (hsub : V₂' ⊆ V₂) (h3 : 3 * V₂'.card ≤ 2 * V₂.card)
    (htw : ∀ x ∈ V₁', 2 * (bipTwinClass V₁' V₂' A x).card < V₁'.card + 2) {rec}
    (hrec : RecValid t V₂ rec) :
    TreeValid t V₁ (withPiece (V₁ \ V₁') (shrink V₂ rec V₁' V₂' A)) := by
  rw [shrink, ite_eq_left h3]
  exact withPiece_valid' (hrec V₁' V₂' A (by omega) (h.of_subset hV₁' hsub htw)) hV₁'
    (by have := h.v₁_le; finset_card)

private theorem third_valid {t : ℕ} {V₁ V₁' : Finset α} {V₂ S : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (htV₁' : t < V₁'.card)
    (htf : ∀ x ∈ V₁', bipTwinClass V₁' V₂ A x = {x}) (hv : 6 ≤ V₂.card) (hS : S ⊆ V₂)
    (h1 : V₂.card < 3 * S.card) (h2 : 3 * S.card ≤ 2 * V₂.card) {rec} (hrec : RecValid t V₂ rec) :
    TreeValid t V₁ (withPiece (V₁ \ V₁') (shrink V₂ rec V₁' (pickSide V₁' V₂ S A) A)) := by
  refine recPiece_valid h hV₁' htV₁' hv (pickSide_subset _ _ hS) ?_ (pickSide_twin htf hS) hrec
  have hsd := card_sdiff_of_subset hS
  rcases pickSide_card V₁' V₂ S A with e | e <;> rw [e] <;> omega

private theorem cohCont_bip_bInv {t : ℕ} {V₁ V₁' C₁ : Finset α} {V₂ C₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (hC₁ : C₁ ⊆ V₁')
    (hC₂ : C₂ ⊆ V₂) {W₁ : Finset (α ⊕ Finset α)} {W₂ : Finset (Finset (α ⊕ Finset α))}
    {A' : α ⊕ Finset α → Finset (α ⊕ Finset α) → Bool}
    (ho : CohValid (C₁.map inlE) (C₂.map inrE) (some (.bip W₁ W₂ A'))) :
    W₁.toLeft ⊆ C₁ ∧ 3 * (W₂.image cellOf).card ≤ 2 * V₂.card ∧
      BInv t W₁.toLeft (W₂.image cellOf)
        (fun x s => decide (∃ B ∈ W₂, cellOf B = s ∧ A' (.inl x) B)) := by
  obtain ⟨hW₁, _, hB, hBd, hcW₂, htw⟩ := ho
  rw [card_map] at hcW₂
  have hWC : W₁.toLeft ⊆ C₁ := fun _ hy =>
    let ⟨z, hz, e⟩ := mem_map.mp (hW₁ (mem_toLeft.mp hy)); Sum.inl_injective e ▸ hz
  have hBsub {B} (hB' : B ∈ W₂) := (hB B hB').2.trans (map_subset_map.mpr hC₂)
  have hinj {B B'} (hB' : B ∈ W₂) (hB'' : B' ∈ W₂) (e : cellOf B = cellOf B') : B = B' :=
    by_contra fun hne => Finset.not_nonempty_empty <|
      (disjoint_self.mp (e ▸ cellOf_disjoint h.cells_disj (hBsub hB') (hBsub hB'')
        (hBd B hB' B' hB'' hne))) ▸ cellOf_nonempty h.cells_ne (hB B' hB'').1 (hBsub hB'')
  have hA (y : α) {B} (hB' : B ∈ W₂) :
      decide (∃ B' ∈ W₂, cellOf B' = cellOf B ∧ A' (.inl y) B') = A' (.inl y) B :=
    Bool.eq_iff_iff.mpr ⟨fun h => let ⟨B', hB'', e, h'⟩ := of_decide_eq_true h
      hinj hB'' hB' e ▸ h', fun h => decide_eq_true ⟨B, hB', rfl, h⟩⟩
  have hci := card_image_le (s := W₂) (f := cellOf)
  have hv1 : W₁.toLeft.card ≤ 2 * t := by have := h.v₁_le; finset_card
  exact ⟨hWC, by finset_card,
    fun _ hs => let ⟨B, hB', e⟩ := mem_image.mp hs
      e ▸ cellOf_nonempty h.cells_ne (hB B hB').1 (hBsub hB'),
    fun _ hs _ hs' hne => let ⟨B, hB', e⟩ := mem_image.mp hs; let ⟨B', hB'', e'⟩ := mem_image.mp hs'
      e ▸ e' ▸ cellOf_disjoint h.cells_disj (hBsub hB') (hBsub hB'')
        (hBd B hB' B' hB'' fun eq => hne (by rw [← e, ← e', eq])),
    by have := h.v_le; finset_card, hv1, fun y hy => by
      have := card_le_card (show bipTwinClass W₁.toLeft (W₂.image cellOf)
            (fun x s => decide (∃ B ∈ W₂, cellOf B = s ∧ A' (.inl x) B)) y ⊆
          (bipTwinClass W₁ W₂ A' (.inl y)).toLeft from fun _ hy' =>
        let ⟨hy'₁, hy'₂⟩ := mem_bipTwinClass.mp hy'
        mem_toLeft.mpr (mem_bipTwinClass.mpr ⟨mem_toLeft.mp hy'₁, fun B hB' => by
          simpa only [hA _ hB'] using hy'₂ (cellOf B) (mem_image_of_mem _ hB')⟩))
      have := card_toLeft_add_card_toRight (u := bipTwinClass W₁ W₂ A' (.inl y))
      have := htw _ (mem_toLeft.mp hy); have := card_toLeft_of_subset hW₁; omega⟩

private theorem cohCont_valid {t : ℕ} {V₁ V₁' C₁ : Finset α} {V₂ C₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (htV₁' : t < V₁'.card)
    (hC₁ : C₁ ⊆ V₁') (htC₁ : t < C₁.card) (hC₂ : C₂ ⊆ V₂) (hv : 6 ≤ V₂.card) {rec}
    (hrec : RecValid t V₂ rec) {o : Option (CohOut (α ⊕ Finset α))}
    (ho : CohValid (C₁.map inlE) (C₂.map inrE) o) :
    TreeValid t V₁ (cohCont t V₁ V₁' C₁ (shrink V₂ rec) o) := by
  have hv1 := h.v₁_le
  have hpV₁ : (V₁ \ V₁').card ≤ t := by finset_card
  have hpC₁ : (V₁' \ C₁).card ≤ t := by finset_card
  match o, ho with
  | none, ho => exact ho.elim
  | some (.part p), ho =>
    exact ⟨trivial, isColoredPartition_addPiece' (isColoredPartition_addPiece'
      (IsColoredPartition.mono (card_map inlE ▸ isColoredPartition_toLeft ho) (by finset_card))
      hC₁ hpC₁) hV₁' hpV₁⟩
  | some (.bip W₁ W₂ A'), ho =>
    obtain ⟨hWC, h3, hinv⟩ := cohCont_bip_bInv h hV₁' hC₁ hC₂ ho
    have hpW : (C₁ \ W₁.toLeft).card ≤ t := by
      have := card_toLeft_of_subset ho.1; have := card_map inlE ▸ ho.2.1; finset_card
    simp only [cohCont, Option.elim_some]
    split_ifs with hW
    · exact ⟨trivial, isColoredPartition_addPiece' (isColoredPartition_addPiece'
        (isColoredPartition_addPiece' (isColoredPartition_ofColoring fun _ _ =>
          (card_filter_le _ _).trans hW) hWC hpW) hC₁ hpC₁) hV₁' hpV₁⟩
    · rw [shrink, ite_eq_left h3]
      exact withPiece_valid' (withPiece_valid' (withPiece_valid'
        (hrec _ _ _ (by omega) hinv) hWC hpW) hC₁ hpC₁) hV₁' hpV₁

private abbrev lrSum (V₁' : Finset α) (V₂ : Finset (Finset α)) : Finset (α ⊕ Finset α) :=
  V₁'.map inlE ∪ V₂.map inrE

private noncomputable abbrev bCoh (V₁' : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (Y : V₂ → V₂ → ℕ) : α ⊕ Finset α → α ⊕ Finset α → ℕ :=
  cohOn (lrSum V₁' V₂) (code A (extCells V₂ Y))

private theorem bCoh_refines_Y {V₁' : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    {Y : V₂ → V₂ → ℕ} {s s' r r' : Finset α} (hs : s ∈ V₂) (hs' : s' ∈ V₂) (hr : r ∈ V₂)
    (hr' : r' ∈ V₂) (e : bCoh V₁' V₂ A Y (.inr s) (.inr s') = bCoh V₁' V₂ A Y (.inr r) (.inr r')) :
    Y ⟨s, hs⟩ ⟨s', hs'⟩ = Y ⟨r, hr⟩ ⟨r', hr'⟩ := by
  have hcode := cohOn_refines (a := .inr s) (b := .inr s') (a' := .inr r) (b' := .inr r')
    (mem_union_right _ (mem_map_of_mem inrE hs)) (mem_union_right _ (mem_map_of_mem inrE hs'))
    (mem_union_right _ (mem_map_of_mem inrE hr)) (mem_union_right _ (mem_map_of_mem inrE hr')) e
  simp only [code, Sum.elim_inr, extCells, hs, hs', hr, hr', and_self, dite_true] at hcode
  omega

private theorem bCoh_refines_A {V₁' : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    {Y : V₂ → V₂ → ℕ} {y y' : α} {s s' : Finset α} (hy : y ∈ V₁') (hs : s ∈ V₂) (hy' : y' ∈ V₁')
    (hs' : s' ∈ V₂) (e : bCoh V₁' V₂ A Y (.inl y) (.inr s) = bCoh V₁' V₂ A Y (.inl y') (.inr s')) :
    A y s = A y' s' := by
  have hcode := cohOn_refines (a := .inl y) (b := .inr s) (a' := .inl y') (b' := .inr s')
    (mem_union_left _ (mem_map_of_mem inlE hy)) (mem_union_right _ (mem_map_of_mem inrE hs))
    (mem_union_left _ (mem_map_of_mem inlE hy')) (mem_union_right _ (mem_map_of_mem inrE hs')) e
  simp only [code, Sum.elim_inl, Sum.elim_inr] at hcode
  cases h1 : A y s <;> cases h2 : A y' s' <;> simp [h1, h2] at hcode <;> rfl

private theorem bCoh_side_ne {V₁' : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    {Y : V₂ → V₂ → ℕ} {y : α} {s : Finset α} (hy : y ∈ V₁') (hs : s ∈ V₂) :
    bCoh V₁' V₂ A Y (.inl y) (.inl y) ≠ bCoh V₁' V₂ A Y (.inr s) (.inr s) := fun e => by
  have := cohOn_refines (a := .inl y) (b := .inl y) (a' := .inr s) (b' := .inr s)
    (mem_union_left _ (mem_map_of_mem inlE hy)) (mem_union_left _ (mem_map_of_mem inlE hy))
    (mem_union_right _ (mem_map_of_mem inrE hs)) (mem_union_right _ (mem_map_of_mem inrE hs)) e
  simp only [code, Sum.elim_inl, Sum.elim_inr] at this
  omega

private theorem not_isClique_dominant_right {V₁' : Finset α} {V₂ C₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} {Y : V₂ → V₂ → ℕ} (hY : IsCoherent2 Y) {C : Finset V₂}
    (hCt : 2 * V₂.card / 3 < C.card) (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y w' w' = Y w w)
    (hnc : ¬ IsClique Y C) (hC₂sub : C₂ ⊆ V₂) (hcC₂ : 2 * V₂.card / 3 < C₂.card)
    (hC₂hom : ∀ s ∈ C₂, ∀ s' ∈ C₂, bCoh V₁' V₂ A Y (.inr s) (.inr s) =
      bCoh V₁' V₂ A Y (.inr s') (.inr s')) :
    ¬ IsClique (bCoh V₁' V₂ A Y) (C₂.map inrE) := by
  obtain ⟨_, hs₁⟩ := inter_nonempty_of_card_lt_card_add_card hC₂sub
    (show C.map (Function.Embedding.subtype _) ⊆ V₂ from fun _ hs =>
      let ⟨w, _, e⟩ := mem_map.mp hs; e ▸ w.property) (by rw [card_map]; omega)
  obtain ⟨w₁, hw₁, rfl⟩ := mem_map.mp (mem_inter.mp hs₁).2
  intro hcl
  have hle : C₂.card ≤ (C.filter fun w => w.val ∈ C₂).card :=
    (card_le_card (show C₂ ⊆ (C.filter fun w => w.val ∈ C₂).map (Function.Embedding.subtype _)
      from fun s hs => mem_map.mpr ⟨⟨s, hC₂sub hs⟩, mem_filter.mpr ⟨(hCcls w₁ hw₁ _).mpr
        (bCoh_refines_Y (hC₂sub hs) (hC₂sub hs) w₁.property w₁.property
          (hC₂hom s hs _ (mem_inter.mp hs₁).1)), hs⟩, rfl⟩)).trans (card_map _).le
  exact (hY.isCoh2On_univ.subset (subset_univ C) fun w hw w' _ e => (hCcls w hw w').mpr e.symm
    ).not_isClique_of_large (isHomog_iff.mpr fun w hw w' hw' => ((hCcls w hw w').mp hw').symm)
    hnc (filter_subset _ C)
    (by have : C.card ≤ V₂.card := (card_le_univ C).trans_eq (by rw [Fintype.card_coe]); omega) <|
    isClique_iff.mpr fun a ha b hb a' ha' b' hb' hab ha'b' =>
      bCoh_refines_Y a.property b.property a'.property b'.property (isClique_iff.mp hcl
        _ (mem_map_of_mem _ (mem_filter.mp ha).2) _ (mem_map_of_mem _ (mem_filter.mp hb).2)
        _ (mem_map_of_mem _ (mem_filter.mp ha').2) _ (mem_map_of_mem _ (mem_filter.mp hb').2)
        (fun h => hab (Subtype.ext (Sum.inr_injective h)))
        (fun h => ha'b' (Subtype.ext (Sum.inr_injective h))))

private theorem contB_cohHyp {V₁' C₁ : Finset α} {V₂ C₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} {Y : V₂ → V₂ → ℕ} (hC₁sub : C₁ ⊆ V₁') (hC₂sub : C₂ ⊆ V₂)
    {y₀ : α} (hmemC₁ : ∀ y ∈ V₁', y ∈ C₁ ↔ bCoh V₁' V₂ A Y (.inl y) (.inl y) =
      bCoh V₁' V₂ A Y (.inl y₀) (.inl y₀))
    {s₀ : Finset α} (hmemC₂ : ∀ s ∈ V₂, s ∈ C₂ ↔ bCoh V₁' V₂ A Y (.inr s) (.inr s) =
      bCoh V₁' V₂ A Y (.inr s₀) (.inr s₀))
    (hnc : ∃ y ∈ C₁, ∃ s ∈ C₂, ∃ y' ∈ C₁, ∃ s' ∈ C₂,
      bCoh V₁' V₂ A Y (.inl y) (.inr s) ≠ bCoh V₁' V₂ A Y (.inl y') (.inr s'))
    (hnclQ : ¬ IsClique (bCoh V₁' V₂ A Y) (C₂.map inrE)) :
    CohHyp (C₁.map inlE) (C₂.map inrE) (bCoh V₁' V₂ A Y) := by
  have hhom {β : Type _} {U F : Finset β} {e : β ↪ α ⊕ Finset α} {u₀ : β} (hUF : U ⊆ F)
      (hmem : ∀ u ∈ F, u ∈ U ↔ bCoh V₁' V₂ A Y (e u) (e u) = bCoh V₁' V₂ A Y (e u₀) (e u₀)) :
      IsHomog (U.map e) (bCoh V₁' V₂ A Y) :=
    isHomog_iff.mpr fun _ hq _ hq' =>
      let ⟨z, hz, e1⟩ := mem_map.mp hq; let ⟨z', hz', e2⟩ := mem_map.mp hq'
      e1 ▸ e2 ▸ ((hmem z (hUF hz)).mp hz).trans ((hmem z' (hUF hz')).mp hz').symm
  obtain ⟨y₁, hy₁, s₂, hs₂, y₂, hy₂, s₃, hs₃, hne⟩ := hnc
  refine ⟨(isCoh2On_cohOn _ _).subset
      (union_subset_union (map_subset_map.mpr hC₁sub) (map_subset_map.mpr hC₂sub))
      fun q hq q' hq' e => ?_, hhom hC₁sub hmemC₁, hhom hC₂sub hmemC₂, fun _ hq _ hq' =>
        let ⟨z, hz, e1⟩ := mem_map.mp hq; let ⟨z', hz', e2⟩ := mem_map.mp hq'
        e1 ▸ e2 ▸ bCoh_side_ne (hC₁sub hz) (hC₂sub hz'),
    ⟨_, mem_map_of_mem _ hy₁, _, mem_map_of_mem _ hs₂, _, mem_map_of_mem _ hy₂, _,
      mem_map_of_mem _ hs₃, hne⟩, hnclQ⟩
  rcases mem_union.mp hq with hq | hq <;> obtain ⟨z, hz, rfl⟩ := mem_map.mp hq <;>
    rcases mem_union.mp hq' with hq' | hq' <;> obtain ⟨z', hz', rfl⟩ := mem_map.mp hq'
  · exact mem_union_left _ (mem_map_of_mem _ ((hmemC₁ z' hz').mpr
      (e.symm.trans ((hmemC₁ z (hC₁sub hz)).mp hz))))
  · exact absurd e (bCoh_side_ne (hC₁sub hz) hz')
  · exact absurd e.symm (bCoh_side_ne hz' (hC₂sub hz))
  · exact mem_union_right _ (mem_map_of_mem _ ((hmemC₂ z' hz').mpr
      (e.symm.trans ((hmemC₂ z (hC₂sub hz)).mp hz))))

private theorem contB_dominant_valid {t : ℕ} {V₁ V₁' C₁ : Finset α} {V₂ C₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (htV₁' : t < V₁'.card)
    (htf : ∀ x ∈ V₁', bipTwinClass V₁' V₂ A x = {x}) (hv : 6 ≤ V₂.card)
    {Y : V₂ → V₂ → ℕ} (hY : IsCoherent2 Y) {C : Finset V₂} (hCt : 2 * V₂.card / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y w' w' = Y w w) (hnc : ¬ IsClique Y C)
    (hC₁sub : C₁ ⊆ V₁') (htC₁ : t < C₁.card) {y₀ : α} (hy₀ : y₀ ∈ C₁)
    (hmemC₁ : ∀ y ∈ V₁', y ∈ C₁ ↔ bCoh V₁' V₂ A Y (.inl y) (.inl y) =
      bCoh V₁' V₂ A Y (.inl y₀) (.inl y₀))
    (hC₂sub : C₂ ⊆ V₂) (hcC₂ : 2 * V₂.card / 3 < C₂.card) {s₀ : Finset α}
    (hmemC₂ : ∀ s ∈ V₂, s ∈ C₂ ↔ bCoh V₁' V₂ A Y (.inr s) (.inr s) =
      bCoh V₁' V₂ A Y (.inr s₀) (.inr s₀)) {rec} (hrec : RecValid t V₂ rec) :
    TreeValid t V₁ (if ∀ y ∈ C₁, ∀ s ∈ C₂, ∀ y' ∈ C₁, ∀ s' ∈ C₂,
        bCoh V₁' V₂ A Y (.inl y) (.inr s) = bCoh V₁' V₂ A Y (.inl y') (.inr s') then
      withPiece (V₁ \ V₁') (shrink V₂ rec V₁' (V₂ \ C₂) A)
    else ((cohSoj (C₁.map inlE) (C₂.map inrE) (bCoh V₁' V₂ A Y)).trans (fun q => ⟨[q]⟩)
        (fun ch : Choice α => ch.entries.headD (.inr ∅)) id).bind
      (cohCont t V₁ V₁' C₁ (shrink V₂ rec))) := by
  split_ifs with hconst
  · have hT : C₁ ⊆ bipTwinClass V₁' C₂ A y₀ := fun y hy => mem_bipTwinClass.mpr ⟨hC₁sub hy,
      fun s hs => bCoh_refines_A (hC₁sub hy₀) (hC₂sub hs) (hC₁sub hy) (hC₂sub hs)
        (hconst y₀ hy₀ s hs y hy s hs)⟩
    rcases bipTwinClass_split (by rwa [union_sdiff_of_subset hC₂sub]) with h1 | h2
    · have := h1 y₀ (hC₁sub hy₀); have := h.v₁_le; finset_card
    · exact recPiece_valid h hV₁' htV₁' hv sdiff_subset
        (by rw [card_sdiff_of_subset hC₂sub]; omega) h2 hrec
  · push Not at hconst
    obtain ⟨hlive, _, hall⟩ := coherent_split_or_johnson (contB_cohHyp hC₁sub hC₂sub hmemC₁ hmemC₂
      hconst (not_isClique_dominant_right (V₁' := V₁') (A := A) hY hCt hCcls hnc hC₂sub hcC₂
        fun s hs s' hs' =>
          ((hmemC₂ s (hC₂sub hs)).mp hs).trans ((hmemC₂ s' (hC₂sub hs')).mp hs').symm))
    have hcv := ChoiceTree.allLeaves_trans
      (P := fun o => TreeValid t V₁ (cohCont t V₁ V₁' C₁ (shrink V₂ rec) o))
      (f := fun q => ⟨[q]⟩) (r := fun ch : Choice α => ch.entries.headD (.inr ∅)) (h := id)
      (fun _ => rfl) (hall.mono fun _ => cohCont_valid h hV₁' htV₁' hC₁sub htC₁ hC₂sub hv hrec)
    exact ⟨ChoiceTree.live_bind (ChoiceTree.live_trans (fun _ => rfl) hlive)
        (hcv.mono fun _ h => h.1),
      ChoiceTree.allLeaves_bind (hcv.mono fun _ h => h.2)⟩

private theorem contB_valid {t : ℕ} {V₁ V₁' : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (htV₁' : t < V₁'.card)
    (htf : ∀ x ∈ V₁', bipTwinClass V₁' V₂ A x = {x}) (hv : 6 ≤ V₂.card)
    {Y : V₂ → V₂ → ℕ} (hY : IsCoherent2 Y) {C : Finset V₂} (hCt : 2 * V₂.card / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y w' w' = Y w w) (hnc : ¬ IsClique Y C) {rec}
    (hrec : RecValid t V₂ rec) :
    TreeValid t V₁ (contB t V₁ V₁' V₂ A (shrink V₂ rec) (bCoh V₁' V₂ A Y)) := by
  unfold contB
  set col₂ : Finset α → ℕ := fun s => bCoh V₁' V₂ A Y (.inr s) (.inr s)
  set col₁ : α → ℕ := fun y => bCoh V₁' V₂ A Y (.inl y) (.inl y)
  have hcV₁' : V₁'.card ≤ 2 * t := (card_le_card hV₁').trans h.v₁_le
  by_cases hb1 : ∀ s ∈ V₂, (V₂.filter fun s' => col₂ s' = col₂ s).card ≤ 2 * V₂.card / 3
  · rw [ite_eq_left hb1]
    obtain ⟨hsub, h1, h2⟩ := selThird_spec V₂ col₂ (card_pos.mp (by omega))
      fun s hs => by have := hb1 s hs; omega
    exact third_valid h hV₁' htV₁' htf hv hsub h1 h2 hrec
  rw [ite_eq_right hb1]
  obtain ⟨s₀, _, hbig₂⟩ : ∃ s ∈ V₂, 2 * V₂.card / 3 < (V₂.filter fun s' => col₂ s' = col₂ s).card :=
    by simpa using hb1
  by_cases hC₁e : (V₁'.filter fun y => t < (V₁'.filter fun y' => col₁ y' = col₁ y).card) = ∅
  · rw [ite_eq_left hC₁e]
    exact ⟨trivial, isColoredPartition_addPiece' (isColoredPartition_ofColoring fun y hy =>
      not_lt.mp fun hlt => notMem_empty y (hC₁e ▸ mem_filter.mpr ⟨hy, hlt⟩))
      hV₁' (by have := h.v₁_le; finset_card)⟩
  rw [ite_eq_right hC₁e]
  obtain ⟨y₀, hy₀⟩ := Finset.ne_empty_iff_nonempty.mp hC₁e
  have hC₂eq := dominant_fiber_eq (S := V₂) (f := col₂) (by omega) hbig₂
  have hC₁eq := dominant_fiber_eq (S := V₁') (f := col₁) (by omega) (mem_filter.mp hy₀).2
  exact contB_dominant_valid h hV₁' htV₁' htf hv hY hCt hCcls hnc
    (filter_subset _ _) (hC₁eq ▸ (mem_filter.mp hy₀).2) hy₀
    (fun y hy => by rw [hC₁eq, mem_filter]; exact ⟨And.right, And.intro hy⟩)
    (filter_subset _ _) (hC₂eq ▸ hbig₂)
    (fun s hs => by rw [hC₂eq, mem_filter]; exact ⟨And.right, And.intro hs⟩) hrec

private theorem dlCont_valid {t : ℕ} {V₁ V₁' : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) (hV₁' : V₁' ⊆ V₁) (htV₁' : t < V₁'.card)
    (htf : ∀ x ∈ V₁', bipTwinClass V₁' V₂ A x = {x}) (hv : 6 ≤ V₂.card) {d : ℕ}
    (cd : (Fin d → V₂) → ℕ) {x : List V₂} (hgood : DesignGood (wlNat cd) (2 * V₂.card / 3) x)
    {rec} (hrec : RecValid t V₂ rec) : TreeValid t V₁ (dlCont t V₁ V₁' V₂ A (wlNat cd) rec x) := by
  unfold dlCont
  split_ifs with ha
  · obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < V₂.card)
    obtain ⟨_, h1, h2⟩ := selThird_spec (univ : Finset V₂) (skel1 (wlNat cd) x)
      ⟨⟨s, hs⟩, mem_univ _⟩ fun u _ => by
        rw [show (univ.filter fun y => skel1 (wlNat cd) x y = skel1 (wlNat cd) x u) =
            cls1 (wlNat cd) x u from Finset.ext fun _ => by simp [mem_cls1], card_univ,
          Fintype.card_coe]
        exact (Nat.mul_le_mul_left 3 (ha u)).trans (Nat.mul_div_le _ 3)
    exact third_valid h hV₁' htV₁' htf hv (fun _ hs =>
      let ⟨w, _, e⟩ := mem_map.mp hs; e ▸ w.property)
      (by rw [card_map]; simpa [Fintype.card_coe] using h1)
      (by rw [card_map]; simpa [Fintype.card_coe] using h2) hrec
  · obtain ⟨hlen, u₀, hu₀, hncY⟩ := (designGood_iff.mp hgood).resolve_left ha
    exact contB_valid h hV₁' htV₁' htf hv (isCoherent2_skel2 (isCoherent_wlNat cd) hlen) hu₀
      (fun w hw w' => by simp only [mem_cls1, skel2_self] at hw ⊢; rw [hw]) hncY hrec

end PostDesign

/-! ### Base case, twin partition, and validity -/

section Valid

variable {α : Type*}

private theorem nbrCode_eq {V₂ : Finset (Finset α)} {A : α → Finset α → Bool} {l : List (Finset α)}
    (hl : V₂.val = ↑l) {x y : α} (h : nbrCode A l x = nbrCode A l y) : ∀ s ∈ V₂, A x s = A y s := by
  have hof (z : α) : (l.map fun s => if A z s then 1 else 0) =
      List.ofFn fun i : Fin l.length => if A z l[i] then 1 else 0 :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [nbrCode, nbrCode, hof x, hof y] at h
  have hd := Nat.ofDigits_ofFn_inj (B := 2)
    (x := fun i : Fin l.length => if A x l[i] then 1 else 0)
    (y := fun i : Fin l.length => if A y l[i] then 1 else 0)
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega) h
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show s ∈ l by rwa [← mem_val, hl] at hs)
  have hdi := congrFun hd ⟨i, hi⟩
  cases h1 : A x l[i] <;> cases h2 : A y l[i] <;> simp [h1, h2] at hdi <;> rfl

private theorem base_valid [DecidableEq α] {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) {e : Choice α} (he : e ∈ enums V₂) :
    IsColoredPartition V₁ t (ColoredPartition.ofColoring V₁ (nbrCode A (choiceCells e))) := by
  obtain ⟨l, hl, rfl⟩ := mem_enums.mp he
  rw [choiceCells_map_inr]
  exact isColoredPartition_ofColoring fun x hx => (card_le_card fun _ hy =>
    let ⟨hy₁, hye⟩ := mem_filter.mp hy
    mem_bipTwinClass.mpr ⟨hy₁, nbrCode_eq hl hye.symm⟩).trans (h.twin_le x hx)

/-- Every point of `tfDeg V₁ V₂ A d` has singleton bipartite twin class inside `tfDeg V₁ V₂ A d`. -/
theorem bipTwinClass_tfDeg {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    {d : ℕ} {x : α} (hx : x ∈ tfDeg V₁ V₂ A d) : bipTwinClass (tfDeg V₁ V₂ A d) V₂ A x = {x} :=
  let ⟨hx₁, hxtw, _⟩ := mem_tfDeg.mp hx
  Subset.antisymm (fun y hy => let ⟨hy₁, hy₂⟩ := mem_bipTwinClass.mp hy
    mem_singleton.mpr (card_le_one.mp hxtw.le y
      (mem_bipTwinClass.mpr ⟨(mem_tfDeg.mp hy₁).1, hy₂⟩) x (self_mem_bipTwinClass hx₁)))
    (singleton_subset_iff.mpr (self_mem_bipTwinClass hx))

variable [DecidableEq α]

private theorem bstep_valid {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : BInv t V₁ V₂ A) {rec} (hrec : RecValid t V₂ rec) :
    TreeValid t V₁ (bstep t V₁ V₂ A rec) := by
  unfold bstep
  split_ifs with hd
  · dsimp only
    have hv1 := h.v₁_le
    have hd₁ := min'_mem _ hd
    generalize (bigDegs t V₁ V₂ A).min' hd = d₁ at hd₁ ⊢
    have hV₁' : tfDeg V₁ V₂ A d₁ ⊆ V₁ := filter_subset _ _
    have htV₁' : t < (tfDeg V₁ V₂ A d₁).card := (mem_bigDegs.mp hd₁).2
    have htf (x : α) := bipTwinClass_tfDeg (V₁ := V₁) (V₂ := V₂) (A := A) (d := d₁) (x := x)
    set cd := daryCol V₂ ((tfDeg V₁ V₂ A d₁).image (fOf V₂ A d₁))
      (arity V₂.card (sOf V₂.card d₁) (tfDeg V₁ V₂ A d₁).card)
    split_ifs with hJ hb hS
    · exact ⟨trivial, johnson_valid h hd₁ hJ⟩
    · exact ⟨⟨enums_nonempty V₂, fun _ _ => trivial⟩, fun _ he => base_valid h he⟩
    · have hSsub : bigTwins V₂ cd ⊆ V₂ := fun _ hs =>
        let ⟨u, _, e⟩ := mem_map.mp hs; e ▸ u.property
      have hlt : (pickSide (tfDeg V₁ V₂ A d₁) V₂ (bigTwins V₂ cd) A).card < V₂.card := by
        have := bigTwins_card_lt h hb hd₁ hJ; have := hS.card_pos
        rcases pickSide_card (tfDeg V₁ V₂ A d₁) V₂ (bigTwins V₂ cd) A with e | e <;>
          [exact e.trans_lt ‹_›; (rw [e]; finset_card)]
      exact withPiece_valid' (hrec _ _ _ hlt (h.of_subset hV₁'
        (pickSide_subset _ A hSsub) (pickSide_twin htf hSsub))) hV₁' (by finset_card)
    · obtain ⟨x₀, hx₀, hg₀⟩ := exists_designGood (by have := two_le_arity h hb hd₁; omega) cd
        (not_nonempty_iff_eq_empty.mp hS)
      have hdl {x} (hx : DesignGood (wlNat cd) (2 * V₂.card / 3) x) :=
        dlCont_valid h hV₁' htV₁' htf (six_le_of_not_isBase h hb) cd hx hrec
      exact ⟨⟨⟨_, mem_image_of_mem _ (mem_filter.mpr ⟨hx₀, hg₀⟩)⟩, fun _ hch => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hch
          simpa only [decodeV₂_map] using (hdl (mem_filter.mp hx).2).1⟩, fun _ hch => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hch
          simpa only [decodeV₂_map] using (hdl (mem_filter.mp hx).2).2⟩
  · exact ⟨trivial, isColoredPartition_twinPart h.twin_le (not_nonempty_iff_eq_empty.mp hd)⟩

/-- **Validity of Bipartite Split-or-Johnson**: under `BInv t V₁ V₂ A`, `bsoj t V₁ V₂ A` is live
and every reachable leaf satisfies `ValidOut V₁ t`. -/
theorem bsoj_valid {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)} {A : α → Finset α → Bool}
    (h : BInv t V₁ V₂ A) : (bsoj t V₁ V₂ A).Live ∧ (bsoj t V₁ V₂ A).AllLeaves (ValidOut V₁ t) := by
  induction hn : V₂.card using Nat.strong_induction_on generalizing V₁ V₂ A with
  | _ n ih =>
    rw [bsoj_eq]
    exact bstep_valid h fun _ _ _ hlt hI => ite_eq_left hlt ▸ ih _ (hn ▸ hlt) hI rfl

end Valid

end Cslib.Combinatorics.SplitOrJohnson
