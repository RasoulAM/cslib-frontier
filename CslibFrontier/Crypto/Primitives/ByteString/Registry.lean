/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.Format
import CslibFrontier.Foundations.Data.List.Lex

/-!
# Domain-separation tag registries and sorted prefix-disjointness checks

This module provides pure, kernel-checked registries of pairwise prefix-disjoint byte-string
domain-separation tags (DSTs) backed by an adjacent-pair Boolean checker over `List (List Byte)`.

`Cslib.Crypto.chainDivergeLt` checks at most the `N - 1` adjacent pairs of a list of length `N`
ordered by `Cslib.Crypto.lexDivergeLt` (strict lexicographic order that also rejects proper
prefixes). Because `lexDivergeLt` is transitive and implies `Cslib.Crypto.prefixDisjoint`, passing
the `N - 1` adjacent comparisons establishes prefix-disjointness for all `N * (N - 1) / 2` unordered
pairs. (The count is of adjacent tag comparisons; no formal machine-model running-time theorem is
claimed.)

`Cslib.Crypto.DstRegistry` bundles named entries (`Cslib.Crypto.DstEntry`) with their pairwise
prefix-disjointness proof via `DstRegistry.ofSorted`, defaulting the reflection obligation to
`decide +kernel`. Executable definitions are marked `@[expose]` so downstream `module` clients can
reduce concrete registries with `decide +kernel` without `import all`.

## Main definitions

* `Cslib.Crypto.DstEntry`: named domain-separation prefix (name and raw wire bytes).
* `Cslib.Crypto.lexDivergeLt`: strict lexicographic divergence rejecting proper prefixes.
* `Cslib.Crypto.chainDivergeLt`: adjacent-pair `lexDivergeLt` check on a sorted list of tags.
* `Cslib.Crypto.DstRegistry`, `Cslib.Crypto.DstRegistry.ofSorted`: certified registry of pairwise
  prefix-disjoint DST entries constructed from a `lexDivergeLt`-sorted list.

## Main results

* `Cslib.Crypto.lexDivergeLt_eq_true_iff`, `Cslib.Crypto.prefixDisjoint_eq_lexDivergeLt_or`,
  `Cslib.Crypto.prefixDisjoint_of_lexDivergeLt`, `Cslib.Crypto.lexDivergeLt_trans`: exact
  characterization, completeness with respect to `prefixDisjoint`, and transitivity of
  `lexDivergeLt`.
* `Cslib.Crypto.chainDivergeLt_eq_true_iff`, `Cslib.Crypto.pairwise_of_chainDivergeLt`: exact
  `List.IsChain` characterization and pairwise suffix-disjointness from `chainDivergeLt`.
* `Cslib.Crypto.DstRegistry.ne_of_idx_ne`, `Cslib.Crypto.DstRegistry.ne_of_mem_ne`: disjointness of
  entries at distinct indices or of distinct entries in a registry under arbitrary suffixes.

## References

This is general byte-string infrastructure rather than a formalization of an external result.
-/

public section

namespace Cslib.Crypto

/-! ### Named DST entries -/

/-- A named domain-separation prefix, already including any trailing `0x00` or binary tag bytes. -/
@[ext]
structure DstEntry where
  /-- Human-readable identifier for the domain-separation tag. -/
  name : String
  /-- Raw leading prefix octets emitted on the wire. -/
  bytes : List Byte
  deriving @[expose] DecidableEq, Repr

/-! ### Strict lexicographic divergence and adjacent-pair check -/

/-- Strict lexicographic divergence: `a` and `b` share a prefix and, at the first differing index
`i < min a.length b.length`, `a[i] < b[i]`. Unlike standard lexicographic `<`, a proper prefix is
not less than its extension, so `lexDivergeLt a b` implies `prefixDisjoint a b`. Uses `Nat.blt` and
`Nat.beq` directly to avoid typeclass unfolding during kernel reduction. -/
@[expose] def lexDivergeLt : List Byte → List Byte → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs =>
    if Nat.blt a.val b.val then true
    else if Nat.beq a.val b.val then lexDivergeLt as bs
    else false

/-- The empty list does not strictly diverge below any list. -/
@[simp, scoped grind =]
theorem lexDivergeLt_nil_left (b : List Byte) : lexDivergeLt [] b = false := rfl

/-- No list strictly diverges below the empty list. -/
@[simp, scoped grind =]
theorem lexDivergeLt_nil_right (a : List Byte) : lexDivergeLt a [] = false := by
  cases a <;> rfl

/-- Step equation for `lexDivergeLt` on two nonempty lists. -/
@[scoped grind =]
theorem lexDivergeLt_cons_cons (a b : Byte) (as bs : List Byte) :
    lexDivergeLt (a :: as) (b :: bs) =
      if Nat.blt a.val b.val then true
      else if Nat.beq a.val b.val then lexDivergeLt as bs
      else false := rfl

/-- Equal leading bytes cancel in `lexDivergeLt`. -/
@[simp, scoped grind =]
theorem lexDivergeLt_cons_self (a : Byte) (as bs : List Byte) :
    lexDivergeLt (a :: as) (a :: bs) = lexDivergeLt as bs := by
  have hlt : Nat.blt a.val a.val = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
    exact Nat.lt_irrefl _
  simp only [lexDivergeLt_cons_cons, hlt, Bool.false_eq_true, ↓reduceIte, Nat.beq_refl]

/-- `lexDivergeLt` is irreflexive. -/
@[simp, scoped grind =]
theorem lexDivergeLt_self (a : List Byte) : lexDivergeLt a a = false := by
  induction a with
  | nil => rfl
  | cons _ _ ih => rw [lexDivergeLt_cons_self, ih]

/-- Exact characterization of `lexDivergeLt`: strict lexicographic order together with not being a
prefix. -/
theorem lexDivergeLt_eq_true_iff (a b : List Byte) :
    lexDivergeLt a b = true ↔ List.Lex (· < ·) a b ∧ ¬ a <+: b := by
  induction a generalizing b with
  | nil => simp [List.nil_prefix]
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      rw [lexDivergeLt_cons_cons, List.cons_lex_cons_iff, List.cons_prefix_cons]
      split_ifs with hlt heq
      · have hxy : x < y := Nat.blt_eq.mp hlt
        exact iff_of_true rfl ⟨.inl hxy, fun h => (ne_of_lt hxy) h.1⟩
      · obtain rfl : x = y := Fin.ext (Nat.eq_of_beq_eq_true heq)
        simp only [lt_irrefl, false_or, true_and, ih]
      · simp only [Nat.blt_eq, Nat.beq_eq] at hlt heq
        refine iff_of_false not_false fun h => ?_
        rcases h.1 with hxy | ⟨rfl, _⟩
        · exact hlt hxy
        · exact heq rfl

/-- Two byte lists are prefix-disjoint iff one strictly diverges below the other. -/
theorem prefixDisjoint_eq_lexDivergeLt_or (a b : List Byte) :
    prefixDisjoint a b = (lexDivergeLt a b || lexDivergeLt b a) := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      rw [prefixDisjoint_cons_cons, lexDivergeLt_cons_cons, lexDivergeLt_cons_cons]
      simp only [Nat.blt_eq, Nat.beq_eq]
      split_ifs <;> simp [ih ys] <;> omega

/-- `lexDivergeLt` implies `prefixDisjoint`. -/
theorem prefixDisjoint_of_lexDivergeLt {a b : List Byte} (h : lexDivergeLt a b = true) :
    prefixDisjoint a b = true := by
  rw [prefixDisjoint_eq_lexDivergeLt_or, h, Bool.true_or]

/-- `lexDivergeLt` is transitive. -/
theorem lexDivergeLt_trans {a b c : List Byte}
    (hab : lexDivergeLt a b = true) (hbc : lexDivergeLt b c = true) :
    lexDivergeLt a c = true := by
  rw [lexDivergeLt_eq_true_iff] at hab hbc ⊢
  have hab' : a < b := hab.1
  have hbc' : b < c := hbc.1
  exact ⟨lt_trans hab' hbc', fun hac =>
    hab.2 (Cslib.ForMathlib.List.IsPrefix.of_le_of_le hac hab'.le hbc'.le)⟩

/-- Adjacent-pair check that a list of byte prefixes is strictly ordered by `lexDivergeLt`,
performing at most `xs.length - 1` calls to `lexDivergeLt`. -/
@[expose] def chainDivergeLt : List (List Byte) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexDivergeLt a b && chainDivergeLt (b :: rest)

/-- `chainDivergeLt` holds on the empty list. -/
@[simp, scoped grind =]
theorem chainDivergeLt_nil : chainDivergeLt [] = true := rfl

/-- `chainDivergeLt` holds on every singleton list. -/
@[simp, scoped grind =]
theorem chainDivergeLt_singleton (a : List Byte) : chainDivergeLt [a] = true := rfl

/-- Step equation for `chainDivergeLt` on lists of length at least two. -/
@[simp, scoped grind =]
theorem chainDivergeLt_cons_cons (a b : List Byte) (rest : List (List Byte)) :
    chainDivergeLt (a :: b :: rest) = (lexDivergeLt a b && chainDivergeLt (b :: rest)) := rfl

/-- Exact characterization of `chainDivergeLt` as `List.IsChain`. -/
theorem chainDivergeLt_eq_true_iff :
    ∀ (xs : List (List Byte)),
      chainDivergeLt xs = true ↔ xs.IsChain (fun a b => lexDivergeLt a b = true)
  | [] => by simp
  | [_] => by simp
  | a :: b :: rest => by
    simp only [chainDivergeLt_cons_cons, Bool.and_eq_true, List.isChain_cons_cons,
      chainDivergeLt_eq_true_iff (b :: rest)]

/-- Adjacent-pair certificate for pairwise prefix-disjointness: if `chainDivergeLt xs = true`, then
every pair of distinct positions in `xs` is disjoint under arbitrary trailing suffixes. -/
theorem pairwise_of_chainDivergeLt {xs : List (List Byte)} (h : chainDivergeLt xs = true) :
    xs.Pairwise (fun a b => ∀ r₁ r₂ : List Byte, a ++ r₁ ≠ b ++ r₂) := by
  let _ : Trans (fun a b => lexDivergeLt a b = true) (fun a b => lexDivergeLt a b = true)
      (fun a b => lexDivergeLt a b = true) := ⟨lexDivergeLt_trans⟩
  exact (List.isChain_iff_pairwise.mp ((chainDivergeLt_eq_true_iff xs).mp h)).imp fun hab =>
    append_ne_of_prefixDisjoint (prefixDisjoint_of_lexDivergeLt hab)

/-! ### Certified DST registries -/

/-- A registry of named domain-separation tags whose wire prefixes are pairwise prefix-disjoint.
Uniqueness of `DstEntry.name` is not enforced; disjointness is stated over `DstEntry.bytes`. -/
@[ext]
structure DstRegistry where
  /-- Registered domain-separation tag entries. -/
  entries : List DstEntry
  /-- Every pair of distinct positions in `entries` is disjoint under all trailing suffixes. -/
  disjoint : (entries.map DstEntry.bytes).Pairwise
    (fun a b => ∀ r₁ r₂ : List Byte, a ++ r₁ ≠ b ++ r₂)

namespace DstRegistry

/-- Build a `DstRegistry` from a `lexDivergeLt`-sorted list using the adjacent-pair
`chainDivergeLt` check. -/
@[expose] def ofSorted (entries : List DstEntry)
    (h : chainDivergeLt (entries.map DstEntry.bytes) = true := by decide +kernel) :
    DstRegistry :=
  ⟨entries, pairwise_of_chainDivergeLt h⟩

/-- Entries of `DstRegistry.ofSorted`. -/
@[simp, scoped grind =]
theorem entries_ofSorted (entries : List DstEntry)
    (h : chainDivergeLt (entries.map DstEntry.bytes) = true) :
    (ofSorted entries h).entries = entries := rfl

/-- Any two distinct positions `i ≠ j` in a `DstRegistry` have disjoint prefixed encodings. -/
theorem ne_of_idx_ne (reg : DstRegistry) {i j : ℕ}
    (hi : i < reg.entries.length) (hj : j < reg.entries.length) (hne : i ≠ j)
    (r₁ r₂ : List Byte) :
    reg.entries[i].bytes ++ r₁ ≠ reg.entries[j].bytes ++ r₂ := by
  have hp := List.pairwise_iff_getElem.mp reg.disjoint
  have step {a b : ℕ} (ha : a < reg.entries.length) (hb : b < reg.entries.length) (hab : a < b)
      (s₁ s₂ : List Byte) : reg.entries[a].bytes ++ s₁ ≠ reg.entries[b].bytes ++ s₂ := by
    have h := hp a b (by simpa only [List.length_map] using ha)
      (by simpa only [List.length_map] using hb) hab s₁ s₂
    rwa [List.getElem_map, List.getElem_map] at h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact step hi hj hlt r₁ r₂
  · exact fun heq => step hj hi hgt r₂ r₁ heq.symm

/-- Any two distinct entries in `reg` have disjoint prefixed encodings (including entries that share
a `name` and differ in `bytes`). -/
theorem ne_of_mem_ne (reg : DstRegistry) {e₁ e₂ : DstEntry}
    (h₁ : e₁ ∈ reg.entries) (h₂ : e₂ ∈ reg.entries) (hne : e₁ ≠ e₂)
    (r₁ r₂ : List Byte) : e₁.bytes ++ r₁ ≠ e₂.bytes ++ r₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  exact reg.ne_of_idx_ne hi hj (fun hij => hne (hij ▸ rfl)) r₁ r₂

end DstRegistry

end Cslib.Crypto
