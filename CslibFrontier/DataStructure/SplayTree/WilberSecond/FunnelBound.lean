/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberFirst
import CslibFrontier.DataStructure.SplayTree.WilberSecond.IndependentRectangles
import Mathlib.Algebra.BigOperators.Fin

/-!
# Wilber's Second Lower Bound (Funnel Bound)

This module proves Wilber's second lower bound (the **Funnel Bound**, [Wilber1989]) on the cost of
every binary search tree execution serving an access sequence `xs`. For each access `j`,
`funnelOf xs j` scans backward from `j - 1` down to the previous access of `xs[j]`, recording
strictly tightening keys on either side of `xs[j]`, and `funnelAlter xs j` counts left/right
alternations in this funnel. Mapping each alternating pair injectively to an unsatisfied rectangle
over `accessPoints xs` yields an independent rectangle family of size `wilberSecond xs`, so
`card_independentRects_le` and `arborallySatisfied_executionPoints` imply
`wilberSecond xs ≤ 12 * (e.cost - xs.length)` (`wilberSecond_le_twelve_mul_cost_sub`) and hence
`wilberSecond xs ≤ 12 * e.touchedCost ≤ 12 * e.stepCost`.

## Implementation notes

* Emitted funnel records use the named `FunnelEntry` structure (`key`, `idx`, `isRight`) instead of
  nested `α × ℕ × Bool` tuples, eliminating positional `.2.1`/`.2.2` projection chains across the
  funnel invariants and rectangle-independence proofs.
* Symmetric left/right cases in both the backward funnel scan (`funnelScan_head_spec`,
  `funnelScan_adj_altPairSpec`) and rectangle corner independence
  (`funnelRectWitness_not_corner_inInterior`) are discharged by order-duality on `αᵒᵈ`.
* `FunnelWindow`, `FunnelHeadSpec`, `AltPairSpec`, and `FunnelRectWitness` keep flat named `Prop`
  fields so downstream proof steps project by semantic name rather than nested conjunction chains.

## Main definitions

* `Cslib.DataStructure.SplayTree.FunnelEntry`: entry emitted during the backward funnel scan.
* `Cslib.DataStructure.SplayTree.funnelScan`, `funnelOf`, `funnelAlter`, `wilberSecond`: backward
  funnel scan, per-access funnel alternations, and Wilber's second lower bound.

## Main results

* `Cslib.DataStructure.SplayTree.wilberSecond_le_twelve_mul_cost_sub`,
  `wilberSecond_le_twelve_mul_cost`, `wilberSecond_le_twelve_mul_touchedCost`,
  `wilberSecond_le_twelve_mul_stepCost`: **Wilber's Second Lower Bound (Funnel Bound)**
  ([Wilber1989]) for all touched-subtree and pointer-and-rotation BST executions.

## References

* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
* [DemaineHarmonIaconoKanePatrascu2009] Erik D. Demaine, Dion Harmon, John Iacono, Daniel M.
  Kane, and Mihai Pătraşcu, *The Geometry of Binary Search Trees*, SODA 2009, pp. 496–505 (cited
  at topic level; proceedings full text not inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered)

/-! ### Backward Funnel Scan Definitions -/

section FunnelDefs

/-- An entry emitted during the backward funnel scan: the key `key`, its index `idx` in the access
sequence, and `isRight = true` when `key > x` (resp. `false` when `key < x`). -/
@[ext]
structure FunnelEntry (α : Type*) where
  /-- Accessed key that strictly tightened the enclosing open interval. -/
  key : α
  /-- Zero-based index of this access in the sequence. -/
  idx : ℕ
  /-- `true` if `key` tightened the upper bound (`x < key`), `false` if it tightened the lower
  bound (`key < x`). -/
  isRight : Bool
  deriving DecidableEq

/-- Flip the side flag of a `FunnelEntry` under horizontal order-duality (`αᵒᵈ`). -/
private def FunnelEntry.flip {α : Type*} (e : FunnelEntry α) : FunnelEntry α :=
  ⟨e.key, e.idx, !e.isRight⟩

private theorem FunnelEntry.flip_involutive {α : Type*} :
    Function.Involutive (FunnelEntry.flip (α := α)) := fun ⟨_, _, b⟩ => by
  cases b <;> rfl

variable {α : Type*} [LinearOrder α]

/-- Backward funnel scan for target key `x` over reversed history entries `(key, idx)` strictly
before the previous access of `x`, recording a `FunnelEntry` whenever a key strictly tightens the
enclosing open interval `(lo, hi)` around `x`. -/
@[expose] def funnelScan (x : α) (lo hi : Option α) :
    List (α × ℕ) → List (FunnelEntry α)
  | [] => []
  | (y, idx) :: rest =>
      if y = x then []
      else if y < x then
        if lo.all (· < y) then ⟨y, idx, false⟩ :: funnelScan x (some y) hi rest
        else funnelScan x lo hi rest
      else
        if hi.all (y < ·) then ⟨y, idx, true⟩ :: funnelScan x lo (some y) rest
        else funnelScan x lo hi rest

/-- Backward funnel sequence of access `j` in `xs`, scanning `j - 1, j - 2, …` down to the
previous access of `xs[j]`. -/
@[expose] def funnelOf (xs : List α) (j : Fin xs.length) : List (FunnelEntry α) :=
  funnelScan xs[j] none none ((xs.take j.val).zipIdx.reverse)

/-- Number of left/right alternations in the funnel of access `j` ([Wilber1989]). -/
@[expose] def funnelAlter (xs : List α) (j : Fin xs.length) : ℕ :=
  alternations ((funnelOf xs j).map FunnelEntry.isRight)

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]): sum of `funnelAlter xs j`
across all accesses `j` in `xs`. -/
@[expose] def wilberSecond (xs : List α) : ℕ :=
  ∑ j : Fin xs.length, funnelAlter xs j

end FunnelDefs

/-! ### Funnel Scan Invariants -/

section FunnelInvariants

variable {α : Type*} [LinearOrder α]

/-- Structural invariant characterizing every suffix of `((xs.take j).zipIdx.reverse)` covering
indices `0, …, k - 1`: `lo` is the maximum key `< xs[j]` accessed in `[k, j)` (if any), `hi` is
the minimum key `> xs[j]` accessed in `[k, j)` (if any), and `xs[j]` is not accessed in
`[k, j)`. -/
private structure FunnelWindow (xs : List α) (j : Fin xs.length) (k : ℕ) (lo hi : Option α) :
    Prop where
  hk_le : k ≤ j.val
  no_eq : ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  lo_none : lo = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
    ¬ xs[t]'(lt_trans ht j.isLt) < xs[j]
  lo_lt : ∀ a, lo = some a → a < xs[j]
  lo_mem : ∀ a, lo = some a →
    ∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = a
  lo_max : ∀ a, lo = some a → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
    xs[t]'(lt_trans ht j.isLt) < xs[j] → xs[t]'(lt_trans ht j.isLt) ≤ a
  hi_none : hi = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
    ¬ xs[j] < xs[t]'(lt_trans ht j.isLt)
  hi_gt : ∀ b, hi = some b → xs[j] < b
  hi_mem : ∀ b, hi = some b →
    ∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = b
  hi_min : ∀ b, hi = some b → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
    xs[j] < xs[t]'(lt_trans ht j.isLt) → b ≤ xs[t]'(lt_trans ht j.isLt)

/-- Every adjacent alternating pair `e₁` followed by `e₂` in `funnelScan` satisfies the exact
funnel window properties needed to construct an independent unsatisfied rectangle. -/
private structure AltPairSpec (xs : List α) (j : Fin xs.length) (e₁ e₂ : FunnelEntry α) : Prop where
  hs₂_lt_s₁ : e₂.idx < e₁.idx
  hs₁_lt_j : e₁.idx < j.val
  hy₁ : xs[e₁.idx]'(lt_trans hs₁_lt_j j.isLt) = e₁.key
  hy₂ : xs[e₂.idx]'(lt_trans (lt_trans hs₂_lt_s₁ hs₁_lt_j) j.isLt) = e₂.key
  hside_ne : e₁.isRight ≠ e₂.isRight
  hside₁_false : e₁.isRight = false → e₁.key < xs[j]
  hside₁_true : e₁.isRight = true → xs[j] < e₁.key
  hside₂_false : e₂.isRight = false → e₂.key < xs[j]
  hside₂_true : e₂.isRight = true → xs[j] < e₂.key
  hno_eq : ∀ (t : ℕ), e₂.idx < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  hno_mid : ∀ (t : ℕ), e₂.idx < t → (ht : t < j.val) →
    ¬ (min e₁.key e₂.key < xs[t]'(lt_trans ht j.isLt) ∧
        xs[t]'(lt_trans ht j.isLt) < max e₁.key e₂.key)
  hno_y₂ : ∀ (t : ℕ), e₂.idx < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ e₂.key
  hskip_left : ∀ (t : ℕ), e₂.idx < t → (ht : t < e₁.idx) →
    xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskip_right : ∀ (t : ℕ), e₂.idx < t → (ht : t < e₁.idx) →
    xs[j] < xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt)

/-- Properties of the first entry `e` emitted by `funnelScan` from a `FunnelWindow` at index `k`. -/
private structure FunnelHeadSpec (xs : List α) (j : Fin xs.length) (k : ℕ)
    (lo hi : Option α) (hk_le : k ≤ j.val) (e : FunnelEntry α) (rest : List (FunnelEntry α)) :
    Prop where
  he_lt : e.idx < k
  he_val : xs[e.idx]'(lt_of_lt_of_le he_lt (hk_le.trans j.isLt.le)) = e.key
  hsideF_lt : e.isRight = false → e.key < xs[j]
  hsideF_lo : e.isRight = false → ∀ a, lo = some a → a < e.key
  hsideT_gt : e.isRight = true → xs[j] < e.key
  hsideT_hi : e.isRight = true → ∀ b, hi = some b → e.key < b
  hno : ∀ (t : ℕ), e.idx < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  hskL : ∀ (t : ℕ), e.idx < t → (ht : t < k) →
    xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskR : ∀ (t : ℕ), e.idx < t → (ht : t < k) →
    xs[j] < xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val), xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le))
  hstrict_false : ∀ (t : ℕ), e.idx < t → (ht : t < j.val) →
    e.isRight = false → xs[t]'(lt_trans ht j.isLt) < xs[j] →
    xs[t]'(lt_trans ht j.isLt) < e.key
  hstrict_true : ∀ (t : ℕ), e.idx < t → (ht : t < j.val) →
    e.isRight = true → xs[j] < xs[t]'(lt_trans ht j.isLt) →
    e.key < xs[t]'(lt_trans ht j.isLt)
  hskip_lo : ∀ (t : ℕ), e.idx < t → (ht : t < k) →
    xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) < xs[j] →
    ∀ a, lo = some a → xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) ≤ a
  hskip_hi : ∀ (t : ℕ), e.idx < t → (ht : t < k) →
    xs[j] < xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) →
    ∀ b, hi = some b → b ≤ xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le))
  hwF_win : e.isRight = false → FunnelWindow xs j e.idx (some e.key) hi
  hwF_rest : e.isRight = false →
    rest = funnelScan xs[j] (some e.key) hi ((xs.take e.idx).zipIdx.reverse)
  hwT_win : e.isRight = true → FunnelWindow xs j e.idx lo (some e.key)
  hwT_rest : e.isRight = true →
    rest = funnelScan xs[j] lo (some e.key) ((xs.take e.idx).zipIdx.reverse)

omit [LinearOrder α] in
private theorem take_zipIdx_reverse_succ (xs : List α) {k : ℕ} (hk : k < xs.length) :
    ((xs.take (k + 1)).zipIdx).reverse = (xs[k], k) :: ((xs.take k).zipIdx).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.zipIdx_append,
    List.reverse_append]
  have hlen : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  simp [hlen]

/-- Initial `FunnelWindow` at `k = j` with `lo = none, hi = none`. -/
private theorem funnelWindow_init (xs : List α) (j : Fin xs.length) :
    FunnelWindow xs j j.val none none where
  hk_le := le_rfl
  no_eq _ h1 h2 := by omega
  lo_none _ _ h1 h2 := by omega
  lo_lt _ h := by simp at h
  lo_mem _ h := by simp at h
  lo_max _ h := by simp at h
  hi_none _ _ h1 h2 := by omega
  hi_gt _ h := by simp at h
  hi_mem _ h := by simp at h
  hi_min _ h := by simp at h

private theorem FunnelWindow.step_no_eq {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (heq : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) ≠ xs[j]) :
    ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j] := by
  intro t ht1 ht2
  rcases eq_or_lt_of_le ht1 with rfl | hlt_t
  · exact heq
  · exact hw.no_eq t (Nat.succ_le_of_lt hlt_t) ht2

private theorem FunnelWindow.step_hi_none_of_lt {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (hlt : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) < xs[j])
    (hhi : hi = none) (t : ℕ) (ht1 : k ≤ t) (ht2 : t < j.val) :
    ¬ xs[j] < xs[t]'(lt_trans ht2 j.isLt) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt_t
  · exact not_lt_of_gt hlt
  · exact hw.hi_none hhi t (Nat.succ_le_of_lt hlt_t) ht2

private theorem FunnelWindow.step_hi_min_of_lt {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (hlt : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) < xs[j])
    {b : α} (hb : hi = some b) (t : ℕ) (ht1 : k ≤ t) (ht2 : t < j.val)
    (htx : xs[j] < xs[t]'(lt_trans ht2 j.isLt)) :
    b ≤ xs[t]'(lt_trans ht2 j.isLt) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt_t
  · exact (lt_asymm hlt htx).elim
  · exact hw.hi_min b hb t (Nat.succ_le_of_lt hlt_t) ht2 htx

/-- Order-duality for `FunnelWindow`: reversing key order (`αᵒᵈ`) swaps `lo` and `hi`. -/
private theorem FunnelWindow.toDual {xs : List α} {j : Fin xs.length} {k : ℕ} {lo hi : Option α}
    (hw : FunnelWindow xs j k lo hi) : FunnelWindow (α := αᵒᵈ) xs j k hi lo :=
  ⟨hw.hk_le, hw.no_eq, hw.hi_none, hw.hi_gt, hw.hi_mem, hw.hi_min,
    hw.lo_none, hw.lo_lt, hw.lo_mem, hw.lo_max⟩

/-- Order-duality for `funnelScan`: reversing the key order (`αᵒᵈ`) swaps `lo`/`hi` and flips every
emitted `isRight` flag. -/
private theorem funnelScan_dual (x : α) (lo hi : Option α) (l : List (α × ℕ)) :
    funnelScan (α := αᵒᵈ) x hi lo l =
      (funnelScan x lo hi l).map FunnelEntry.flip := by
  induction l generalizing lo hi with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, idx⟩
    unfold funnelScan
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have h1 : OrderDual.toDual y ≠ OrderDual.toDual x := hlt.ne
      have h2 : ¬ (OrderDual.toDual y < OrderDual.toDual x) := not_lt_of_gt hlt
      have hall : Option.all (fun a : αᵒᵈ => decide (OrderDual.toDual y < a)) lo =
          lo.all (· < y) := by
        cases lo <;> rfl
      change (if OrderDual.toDual y = OrderDual.toDual x then []
        else if OrderDual.toDual y < OrderDual.toDual x then _
        else if Option.all (fun a : αᵒᵈ => decide (OrderDual.toDual y < a)) lo then
          ⟨y, idx, true⟩ :: funnelScan (α := αᵒᵈ) x hi (some y) rest
        else funnelScan (α := αᵒᵈ) x hi lo rest) = _
      simp only [h1, h2, hlt.ne, hlt, hall, ↓reduceIte]
      by_cases hb : lo.all (· < y) = true
      · simp only [hb, ↓reduceIte, List.map_cons, FunnelEntry.flip, Bool.not_false]
        exact congrArg _ (ih (some y) hi)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hi
    · change (if OrderDual.toDual y = OrderDual.toDual y then [] else _) = _
      simp only [↓reduceIte]
      rfl
    · have h1 : OrderDual.toDual y ≠ OrderDual.toDual x := hgt.ne'
      have h2 : OrderDual.toDual y < OrderDual.toDual x := hgt
      have hall : Option.all (fun b : αᵒᵈ => decide (b < OrderDual.toDual y)) hi =
          hi.all (y < ·) := by
        cases hi <;> rfl
      change (if OrderDual.toDual y = OrderDual.toDual x then []
        else if OrderDual.toDual y < OrderDual.toDual x then
          if Option.all (fun b : αᵒᵈ => decide (b < OrderDual.toDual y)) hi then
            ⟨y, idx, false⟩ :: funnelScan (α := αᵒᵈ) x (some y) lo rest
          else funnelScan (α := αᵒᵈ) x hi lo rest
        else _) = _
      simp only [h1, h2, hgt.ne', not_lt_of_gt hgt, hall, ↓reduceIte]
      by_cases hb : hi.all (y < ·) = true
      · simp only [hb, ↓reduceIte, List.map_cons, FunnelEntry.flip, Bool.not_true]
        exact congrArg _ (ih lo (some y))
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hi

/-- Inductive step of `funnelScan_head_spec` when `xs[k] < xs[j]`; the symmetric `xs[j] < xs[k]`
step invokes this same lemma on `OrderDual α`. -/
private theorem funnelScan_head_step_lt {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (hlt : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) < xs[j])
    {e : FunnelEntry α} {rest : List (FunnelEntry α)}
    (h : funnelScan xs[j] lo hi ((xs.take (k + 1)).zipIdx.reverse) = e :: rest)
    (ih : ∀ (lo' hi' : Option α) (hw' : FunnelWindow xs j k lo' hi'),
      funnelScan xs[j] lo' hi' ((xs.take k).zipIdx.reverse) = e :: rest →
      FunnelHeadSpec xs j k lo' hi' hw'.hk_le e rest) :
    FunnelHeadSpec xs j (k + 1) lo hi hw.hk_le e rest := by
  have hk_lt : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)
  have hkj : k < j.val := Nat.lt_of_succ_le hw.hk_le
  rw [take_zipIdx_reverse_succ xs hk_lt, funnelScan] at h
  simp only [hlt.ne, hlt, ↓reduceIte] at h
  by_cases hlo : lo.all (· < xs[k])
  · -- Branch 1: `xs[k]` strictly tightens `lo`, so it is emitted immediately as `e`.
    simp only [hlo, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    have hlo_lt : ∀ a, lo = some a → a < xs[k] := fun a ha => by
      subst ha
      simpa using hlo
    have hprev_lt : ∀ (t : ℕ), k < t → (ht : t < j.val) →
        xs[t]'(lt_trans ht j.isLt) < xs[j] → xs[t]'(lt_trans ht j.isLt) < xs[k] := by
      intro t ht1 ht2 htx
      cases hlo_eq : lo with
      | none => exact (hw.lo_none hlo_eq t (Nat.succ_le_of_lt ht1) ht2 htx).elim
      | some a =>
        exact lt_of_le_of_lt (hw.lo_max a hlo_eq t (Nat.succ_le_of_lt ht1) ht2 htx)
          (hlo_lt a hlo_eq)
    have hw_next : FunnelWindow xs j k (some xs[k]) hi :=
      { hk_le := hkj.le
        no_eq := hw.step_no_eq hlt.ne
        lo_none := by simp
        lo_lt := fun a ha => Option.some.inj ha ▸ hlt
        lo_mem := fun a ha => Option.some.inj ha ▸ ⟨k, le_rfl, hkj, rfl⟩
        lo_max := fun a ha t ht1 ht2 htx => by
          obtain rfl := Option.some.inj ha
          rcases eq_or_lt_of_le ht1 with rfl | h
          · exact le_rfl
          · exact (hprev_lt t h ht2 htx).le
        hi_none := hw.step_hi_none_of_lt hlt
        hi_gt := hw.hi_gt
        hi_mem := fun b hb =>
          let ⟨tb, htb1, htb2, htb_eq⟩ := hw.hi_mem b hb
          ⟨tb, Nat.le_of_succ_le htb1, htb2, htb_eq⟩
        hi_min := fun b hb => hw.step_hi_min_of_lt hlt hb }
    exact
      { he_lt := Nat.lt_succ_self k
        he_val := rfl
        hsideF_lt := fun _ => hlt
        hsideF_lo := fun _ => hlo_lt
        hsideT_gt := fun hf => Bool.noConfusion hf
        hsideT_hi := fun hf => Bool.noConfusion hf
        hno := fun t ht1 ht2 => hw.no_eq t (Nat.succ_le_of_lt ht1) ht2
        hskL := fun _ ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim
        hskR := fun _ ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim
        hstrict_false := fun t ht1 ht2 _ htx => hprev_lt t ht1 ht2 htx
        hstrict_true := fun _ _ _ hf => Bool.noConfusion hf
        hskip_lo := fun _ ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim
        hskip_hi := fun _ ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim
        hwF_win := fun _ => hw_next
        hwF_rest := fun _ => rfl
        hwT_win := fun hf => Bool.noConfusion hf
        hwT_rest := fun hf => Bool.noConfusion hf }
  · -- Branch 2: `xs[k] ≤ a` for `lo = some a`, so index `k` is skipped and we recurse via `ih`.
    simp only [hlo, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a, ha_eq, hka⟩ : ∃ a, lo = some a ∧ xs[k] ≤ a := by
      cases hlo_eq : lo with
      | none => simp [hlo_eq] at hlo
      | some a =>
        simp only [hlo_eq, Option.all_some, decide_eq_true_eq, not_lt] at hlo
        exact ⟨a, rfl, hlo⟩
    have ha_lt := hw.lo_lt a ha_eq
    obtain ⟨ta, hta1, hta2, hta_eq⟩ := hw.lo_mem a ha_eq
    have hw_next : FunnelWindow xs j k lo hi :=
      { hk_le := hkj.le
        no_eq := hw.step_no_eq hlt.ne
        lo_none := fun h' => by simp [ha_eq] at h'
        lo_lt := hw.lo_lt
        lo_mem := fun a' ha' => by
          rw [ha_eq] at ha'
          obtain rfl := Option.some.inj ha'
          exact ⟨ta, Nat.le_of_succ_le hta1, hta2, hta_eq⟩
        lo_max := fun a' ha' t ht1 ht2 htx => by
          rw [ha_eq] at ha'
          obtain rfl := Option.some.inj ha'
          rcases eq_or_lt_of_le ht1 with rfl | h
          · exact hka
          · exact hw.lo_max a ha_eq t (Nat.succ_le_of_lt h) ht2 htx
        hi_none := hw.step_hi_none_of_lt hlt
        hi_gt := hw.hi_gt
        hi_mem := fun b hb =>
          let ⟨tb, htb1, htb2, htb_eq⟩ := hw.hi_mem b hb
          ⟨tb, Nat.le_of_succ_le htb1, htb2, htb_eq⟩
        hi_min := fun b hb => hw.step_hi_min_of_lt hlt hb }
    have hprev := ih lo hi hw_next h
    refine
      { hprev with
        he_lt := Nat.lt_succ_of_lt hprev.he_lt
        hskL := fun t ht1 ht2 htx => by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
          · exact ⟨ta, hta1, hta2, hta_eq.symm ▸ hka, hta_eq.symm ▸ ha_lt⟩
          · exact hprev.hskL t ht1 h htx
        hskR := fun t ht1 ht2 htx => by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
          · exact (lt_asymm hlt htx).elim
          · exact hprev.hskR t ht1 h htx
        hskip_lo := fun t ht1 ht2 htx a' ha' => by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
          · rw [ha_eq] at ha'
            obtain rfl := Option.some.inj ha'
            exact hka
          · exact hprev.hskip_lo t ht1 h htx a' ha'
        hskip_hi := fun t ht1 ht2 hgt b hb => by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
          · exact (lt_asymm hlt hgt).elim
          · exact hprev.hskip_hi t ht1 h hgt b hb }

/-- Specification of the first entry emitted by `funnelScan` from a valid `FunnelWindow`. -/
private theorem funnelScan_head_spec :
    ∀ (k : ℕ) {α : Type*} [LinearOrder α] (xs : List α) (j : Fin xs.length)
      (lo hi : Option α) (hw : FunnelWindow xs j k lo hi)
      {e : FunnelEntry α} {rest : List (FunnelEntry α)},
      funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = e :: rest →
      FunnelHeadSpec xs j k lo hi hw.hk_le e rest := by
  intro k
  induction k with
  | zero =>
    intro α _ xs j lo hi _ e rest h
    simp [funnelScan] at h
  | succ k ih =>
    intro α _ xs j lo hi hw e rest h
    have hk_lt : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)
    rcases lt_trichotomy xs[k] xs[j] with hlt | heq | hgt
    · exact funnelScan_head_step_lt hw hlt h fun lo' hi' hw' h' => ih xs j lo' hi' hw' h'
    · rw [take_zipIdx_reverse_succ xs hk_lt, funnelScan] at h
      simp [heq] at h
    · -- Dual case `xs[j] < xs[k]`: apply `funnelScan_head_step_lt` on `αᵒᵈ`.
      have hdual_eq : funnelScan (α := αᵒᵈ) xs[j] hi lo ((xs.take (k + 1)).zipIdx.reverse) =
          e.flip :: rest.map FunnelEntry.flip := by
        rw [funnelScan_dual, h, List.map_cons]
      have hd := funnelScan_head_step_lt (α := αᵒᵈ) hw.toDual hgt hdual_eq
        fun lo' hi' hw' h' => ih (α := αᵒᵈ) xs j lo' hi' hw' h'
      have hfinj : Function.Injective (FunnelEntry.flip (α := α)) :=
        FunnelEntry.flip_involutive.injective
      exact
        { he_lt := hd.he_lt
          he_val := hd.he_val
          hsideF_lt := fun hf => hd.hsideT_gt (by simp [FunnelEntry.flip, hf])
          hsideF_lo := fun hf => hd.hsideT_hi (by simp [FunnelEntry.flip, hf])
          hsideT_gt := fun ht => hd.hsideF_lt (by simp [FunnelEntry.flip, ht])
          hsideT_hi := fun ht => hd.hsideF_lo (by simp [FunnelEntry.flip, ht])
          hno := hd.hno
          hskL := fun t ht1 ht2 htx =>
            let ⟨t', h1, h2, a, b⟩ := hd.hskR t ht1 ht2 htx
            ⟨t', h1, h2, b, a⟩
          hskR := fun t ht1 ht2 hxt =>
            let ⟨t', h1, h2, a, b⟩ := hd.hskL t ht1 ht2 hxt
            ⟨t', h1, h2, b, a⟩
          hstrict_false := fun t ht1 ht2 hf =>
            hd.hstrict_true t ht1 ht2 (by simp [FunnelEntry.flip, hf])
          hstrict_true := fun t ht1 ht2 ht =>
            hd.hstrict_false t ht1 ht2 (by simp [FunnelEntry.flip, ht])
          hskip_lo := hd.hskip_hi
          hskip_hi := hd.hskip_lo
          hwF_win := fun hf =>
            (hd.hwT_win (by simp [FunnelEntry.flip, hf])).toDual
          hwF_rest := fun hf =>
            List.map_injective_iff.mpr hfinj
              ((hd.hwT_rest (by simp [FunnelEntry.flip, hf])).trans
                (funnelScan_dual (α := α) xs[j] (some e.key) hi _))
          hwT_win := fun ht =>
            (hd.hwF_win (by simp [FunnelEntry.flip, ht])).toDual
          hwT_rest := fun ht =>
            List.map_injective_iff.mpr hfinj
              ((hd.hwF_rest (by simp [FunnelEntry.flip, ht])).trans
                (funnelScan_dual (α := α) xs[j] lo (some e.key) _)) }

/-- Base case of `funnelScan_adj_altPairSpec` when the leading entry has `isRight = false`;
the `isRight = true` case invokes this lemma on `OrderDual α`. -/
private theorem funnelScan_cons₂_false_altPairSpec {xs : List α} {j : Fin xs.length}
    {k : ℕ} {lo hi : Option α} (hw : FunnelWindow xs j k lo hi)
    {e₁ e₂ : FunnelEntry α} {rest' : List (FunnelEntry α)}
    (hL : funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = e₁ :: e₂ :: rest')
    (hb1 : e₁.isRight = false) (hne : e₁.isRight ≠ e₂.isRight) :
    AltPairSpec xs j e₁ e₂ := by
  have hb2 : e₂.isRight = true := by
    cases hb2' : e₂.isRight
    · exact (hne (hb1.trans hb2'.symm)).elim
    · rfl
  have h1 := funnelScan_head_spec k xs j lo hi hw hL
  have h2 := funnelScan_head_spec e₁.idx xs j (some e₁.key) hi (h1.hwF_win hb1)
    (h1.hwF_rest hb1).symm
  have h1lt : e₁.key < xs[j] := h1.hsideF_lt hb1
  have h2gt : xs[j] < e₂.key := h2.hsideT_gt hb2
  have hmin : min e₁.key e₂.key = e₁.key := min_eq_left (lt_trans h1lt h2gt).le
  have hmax : max e₁.key e₂.key = e₂.key := max_eq_right (lt_trans h1lt h2gt).le
  refine
    { hs₂_lt_s₁ := h2.he_lt
      hs₁_lt_j := lt_of_lt_of_le h1.he_lt hw.hk_le
      hy₁ := h1.he_val
      hy₂ := h2.he_val
      hside_ne := hne
      hside₁_false := fun _ => h1lt
      hside₁_true := fun h => Bool.noConfusion (hb1.symm.trans h)
      hside₂_false := fun h => Bool.noConfusion (hb2.symm.trans h)
      hside₂_true := fun _ => h2gt
      hno_eq := h2.hno
      hno_mid := fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => ?_
      hno_y₂ := fun t ht1 ht2 heq2 => ?_
      hskip_left := h2.hskL
      hskip_right := h2.hskR }
  · rw [hmin] at hlo_t
    rw [hmax] at hhi_t
    rcases lt_trichotomy (xs[t]'(lt_trans ht2 j.isLt)) xs[j] with htx | heq | hxt
    · rcases lt_trichotomy t e₁.idx with hts | rfl | hst
      · exact not_le_of_gt hlo_t (h2.hskip_lo t ht1 hts htx e₁.key rfl)
      · exact hlo_t.ne h1.he_val.symm
      · exact not_le_of_gt hlo_t (h1.hstrict_false t hst ht2 hb1 htx).le
    · exact h2.hno t ht1 ht2 heq
    · exact not_lt_of_gt hhi_t (h2.hstrict_true t ht1 ht2 hb2 hxt)
  · have hxt : xs[j] < xs[t]'(lt_trans ht2 j.isLt) := heq2.symm ▸ h2gt
    exact (heq2 ▸ h2.hstrict_true t ht1 ht2 hb2 hxt).ne rfl

/-- Every adjacent alternating pair in `funnelScan` from a valid `FunnelWindow` satisfies
`AltPairSpec`. -/
private theorem funnelScan_adj_altPairSpec (xs : List α) (j : Fin xs.length) :
    ∀ (k : ℕ) (lo hi : Option α) (_hw : FunnelWindow xs j k lo hi)
      (i : ℕ) (hi1 : i + 1 < (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse)).length),
      ((funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i]'(by omega)).isRight ≠
        (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i + 1].isRight →
      AltPairSpec xs j
        ((funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i]'(by omega))
        (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i + 1] := by
  have haux : ∀ (i k : ℕ) (lo hi : Option α) (_hw : FunnelWindow xs j k lo hi)
      (L : List (FunnelEntry α)) (_hL : funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = L)
      (hi1 : i + 1 < L.length),
      (L[i]'(by omega)).isRight ≠ L[i + 1].isRight →
      AltPairSpec xs j (L[i]'(by omega)) L[i + 1] := by
    intro i
    induction i with
    | zero =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₁ rest =>
        cases rest with
        | nil => simp at hi1
        | cons e₂ rest' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne ⊢
          cases hb1 : e₁.isRight with
          | false => exact funnelScan_cons₂_false_altPairSpec hw hL hb1 hne
          | true =>
            have hL' : funnelScan (α := αᵒᵈ) xs[j] hi lo ((xs.take k).zipIdx.reverse) =
                e₁.flip :: e₂.flip :: rest'.map FunnelEntry.flip := by
              rw [funnelScan_dual, hL, List.map_cons, List.map_cons]
            have hd := funnelScan_cons₂_false_altPairSpec (α := αᵒᵈ) hw.toDual hL'
              (by simp [FunnelEntry.flip, hb1]) (by simpa [FunnelEntry.flip] using hne)
            exact
              { hd with
                hside_ne := hne
                hside₁_false := fun hf => Bool.noConfusion (hb1.symm.trans hf)
                hside₁_true := fun ht => hd.hside₁_false (by simp [FunnelEntry.flip, ht])
                hside₂_false := fun hf => hd.hside₂_true (by simp [FunnelEntry.flip, hf])
                hside₂_true := fun ht => (hne (hb1.trans ht.symm)).elim
                hno_mid := fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => hd.hno_mid t ht1 ht2 ⟨hhi_t, hlo_t⟩
                hskip_left := fun t ht1 ht2 htx =>
                  let ⟨t', h1, h2, a, b⟩ := hd.hskip_right t ht1 ht2 htx
                  ⟨t', h1, h2, b, a⟩
                hskip_right := fun t ht1 ht2 hxt =>
                  let ⟨t', h1, h2, a, b⟩ := hd.hskip_left t ht1 ht2 hxt
                  ⟨t', h1, h2, b, a⟩ }
    | succ i ih =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₀ rest =>
        have h0 := funnelScan_head_spec k xs j lo hi hw hL
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
        simp only [List.getElem_cons_succ] at hne ⊢
        cases hb0 : e₀.isRight with
        | false =>
          exact ih e₀.idx (some e₀.key) hi (h0.hwF_win hb0) rest (h0.hwF_rest hb0).symm hi1 hne
        | true =>
          exact ih e₀.idx lo (some e₀.key) (h0.hwT_win hb0) rest (h0.hwT_rest hb0).symm hi1 hne
  exact fun k lo hi hw i hi1 hne => haux i k lo hi hw _ rfl hi1 hne

private theorem mem_funnelScan_snd_mem (x : α) (lo hi : Option α) (l : List (α × ℕ))
    {e : FunnelEntry α} (he : e ∈ funnelScan x lo hi l) :
    (e.key, e.idx) ∈ l := by
  induction l generalizing lo hi with
  | nil => simp [funnelScan] at he
  | cons hd tl ih =>
    rcases hd with ⟨y, idx⟩
    simp only [funnelScan] at he
    split_ifs at he
    · simp at he
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ he)
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ he)

private theorem pairwise_funnelScan (x : α) (lo hi : Option α) (l : List (α × ℕ))
    (hl : l.Pairwise fun a b => b.2 < a.2) :
    (funnelScan x lo hi l).Pairwise fun a b => b.idx < a.idx := by
  induction l generalizing lo hi with
  | nil => simp [funnelScan]
  | cons hd tl ih =>
    rcases hd with ⟨y, idx⟩
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hl
    simp only [funnelScan]
    split_ifs
    · exact List.Pairwise.nil
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hhd (b.key, b.idx) (mem_funnelScan_snd_mem x _ _ tl hb), ih _ _ htl⟩
    · exact ih _ _ htl
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hhd (b.key, b.idx) (mem_funnelScan_snd_mem x _ _ tl hb), ih _ _ htl⟩
    · exact ih _ _ htl

omit [LinearOrder α] in
private theorem mem_take_zipIdx_reverse_lt (xs : List α) {k : ℕ} (hk : k ≤ xs.length)
    {b : α × ℕ} (hb : b ∈ ((xs.take k).zipIdx).reverse) :
    b.2 < k := by
  induction k with
  | zero => simp at hb
  | succ k ih =>
    rw [take_zipIdx_reverse_succ xs (Nat.lt_of_succ_le hk)] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hk) hb)

omit [LinearOrder α] in
private theorem pairwise_take_zipIdx_reverse (xs : List α) (k : ℕ) (hk : k ≤ xs.length) :
    (((xs.take k).zipIdx).reverse).Pairwise fun a b => b.2 < a.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [take_zipIdx_reverse_succ xs (Nat.lt_of_succ_le hk), List.pairwise_cons]
    exact ⟨fun b hb => mem_take_zipIdx_reverse_lt xs (Nat.le_of_succ_le hk) hb,
      ih (Nat.le_of_succ_le hk)⟩

end FunnelInvariants

/-! ### Independent Funnel Rectangles and Wilber's Second Lower Bound -/

section FunnelRectangles

variable {α : Type*} [LinearOrder α]

/-- Refined alternating-pair rectangle where the upper time `v` is the earliest occurrence of
`y₁` in `(u, s₁]`, guaranteeing no point of `accessPoints xs` lies anywhere in `□(R)` except its
two point-corners. -/
private structure FunnelRectWitness (xs : List α) (j : Fin xs.length)
    (R : Rect α (Fin xs.length)) : Prop where
  hv_lt_j : R.top.2.val < j.val
  hvalid : R.Valid
  hbot_eq : xs[R.bot.2] = R.bot.1
  htop_eq : xs[R.top.2] = R.top.1
  hxj_lo : R.xLo < xs[j]
  hxj_hi : xs[j] < R.xHi
  hunsat : R.UnsatisfiedIn (accessPoints xs)
  hchimney : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < j.val) →
    ¬ (R.xLo < xs[t]'(lt_trans ht j.isLt) ∧ xs[t]'(lt_trans ht j.isLt) < R.xHi)
  hno_bot_later : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < j.val) →
    xs[t]'(lt_trans ht j.isLt) ≠ R.bot.1
  hskip_left : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < R.top.2.val) →
    xs[t]'(lt_trans ht R.top.2.isLt) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_trans ht R.top.2.isLt) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskip_right : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < R.top.2.val) →
    xs[j] < xs[t]'(lt_trans ht R.top.2.isLt) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_trans ht R.top.2.isLt)

/-- Horizontal order-duality (`αᵒᵈ`) preserves `FunnelRectWitness`. -/
private theorem FunnelRectWitness.dualX {xs : List α} {j : Fin xs.length}
    {R : Rect α (Fin xs.length)} (w : FunnelRectWitness xs j R) :
    FunnelRectWitness (α := αᵒᵈ) xs j R where
  hv_lt_j := w.hv_lt_j
  hvalid := w.hvalid
  hbot_eq := w.hbot_eq
  htop_eq := w.htop_eq
  hxj_lo := w.hxj_hi
  hxj_hi := w.hxj_lo
  hunsat :=
    ⟨w.hunsat.valid, w.hunsat.bot_mem, w.hunsat.top_mem,
      fun u hu hc => w.hunsat.only_corners u hu ((R.contains_dualX u).mp hc)⟩
  hchimney t ht1 ht2 h := w.hchimney t ht1 ht2 ⟨h.2, h.1⟩
  hno_bot_later := w.hno_bot_later
  hskip_left t ht1 ht2 h :=
    let ⟨t', h1, h2, a, b⟩ := w.hskip_right t ht1 ht2 h
    ⟨t', h1, h2, b, a⟩
  hskip_right t ht1 ht2 h :=
    let ⟨t', h1, h2, a, b⟩ := w.hskip_left t ht1 ht2 h
    ⟨t', h1, h2, b, a⟩

/-- Build the refined rectangle from any `AltPairSpec`. -/
private theorem exists_funnelRectWitness {xs : List α} {j : Fin xs.length}
    {e₁ e₂ : FunnelEntry α} (h : AltPairSpec xs j e₁ e₂) :
    ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs j R ∧
      R.bot = (e₂.key, ⟨e₂.idx, lt_trans (lt_trans h.hs₂_lt_s₁ h.hs₁_lt_j) j.isLt⟩) := by
  classical
  -- Choose `v` as the earliest occurrence of `e₁.key` strictly after `e₂.idx` and at most `e₁.idx`.
  let cands : Finset (Fin xs.length) := Finset.univ.filter fun t =>
    e₂.idx < t.val ∧ t.val ≤ e₁.idx ∧ xs[t] = e₁.key
  have hcands_ne : cands.Nonempty :=
    ⟨⟨e₁.idx, lt_trans h.hs₁_lt_j j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.hs₂_lt_s₁, le_rfl, h.hy₁⟩⟩
  let v := cands.min' hcands_ne
  obtain ⟨_, hv_gt, hv_le, hv_eq⟩ := Finset.mem_filter.mp (Finset.min'_mem cands hcands_ne)
  let u : Fin xs.length := ⟨e₂.idx, lt_trans (lt_trans h.hs₂_lt_s₁ h.hs₁_lt_j) j.isLt⟩
  let R : Rect α (Fin xs.length) := ⟨(e₂.key, u), (e₁.key, v)⟩
  have hxj : R.xLo < xs[j] ∧ xs[j] < R.xHi := by
    simp only [R, Rect.xLo, Rect.xHi]
    cases hb1 : e₁.isRight <;> cases hb2 : e₂.isRight
    · exact (h.hside_ne (hb1.trans hb2.symm)).elim
    · have h1 := h.hside₁_false hb1
      have h2 := h.hside₂_true hb2
      rw [min_eq_right (lt_trans h1 h2).le, max_eq_left (lt_trans h1 h2).le]
      exact ⟨h1, h2⟩
    · have h1 := h.hside₁_true hb1
      have h2 := h.hside₂_false hb2
      rw [min_eq_left (lt_trans h2 h1).le, max_eq_right (lt_trans h2 h1).le]
      exact ⟨h2, h1⟩
    · exact (h.hside_ne (hb1.trans hb2.symm)).elim
  have hx_ne : e₂.key ≠ e₁.key := fun heq =>
    (lt_trans hxj.1 hxj.2).ne (by simp only [R, Rect.xLo, Rect.xHi, heq, min_self, max_self])
  have hv_min : ∀ (t : ℕ), e₂.idx < t → (ht2 : t < v.val) →
      xs[t]'(lt_trans ht2 v.isLt) ≠ e₁.key := fun t ht1 ht2 heqt =>
    not_le_of_gt ht2 (Finset.min'_le cands ⟨t, lt_trans ht2 v.isLt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, le_trans (Nat.le_of_lt ht2) hv_le, heqt⟩))
  -- Verify that `R` contains no point of `accessPoints xs` other than its corners `bot` and `top`.
  have hunsat : R.UnsatisfiedIn (accessPoints xs) :=
    { valid := ⟨hx_ne, Fin.lt_def.mpr hv_gt⟩
      bot_mem := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Prod.ext h.hy₂ rfl⟩
      top_mem := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, Prod.ext hv_eq rfl⟩
      only_corners := fun p hp hcp => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
        rcases eq_or_lt_of_le hcp.tLo_le with htu | htu
        · cases htu
          exact .inl (Prod.ext h.hy₂ rfl)
        rcases eq_or_lt_of_le hcp.le_tHi with htv | htv
        · cases htv
          exact .inr (Prod.ext hv_eq rfl)
        have ht_j : t.val < j.val := lt_of_lt_of_le htv (hv_le.trans h.hs₁_lt_j.le)
        have hnot_end : xs[t] ≠ e₁.key ∧ xs[t] ≠ e₂.key :=
          ⟨hv_min t.val htu htv, h.hno_y₂ t.val htu ht_j⟩
        have hlo_lt : R.xLo < xs[t] := hcp.xLo_le.lt_of_ne fun he => by
          rcases min_choice e₂.key e₁.key with hm | hm <;> rw [Rect.xLo, hm] at he
          · exact hnot_end.2 he.symm
          · exact hnot_end.1 he.symm
        have hhi_lt : xs[t] < R.xHi := hcp.le_xHi.lt_of_ne fun he => by
          rcases max_choice e₂.key e₁.key with hm | hm <;> rw [Rect.xHi, hm] at he
          · exact hnot_end.2 he
          · exact hnot_end.1 he
        exact (h.hno_mid t.val htu ht_j
          ⟨min_comm e₁.key e₂.key ▸ hlo_lt, max_comm e₁.key e₂.key ▸ hhi_lt⟩).elim }
  refine ⟨R,
    { hv_lt_j := lt_of_le_of_lt hv_le h.hs₁_lt_j
      hvalid := ⟨hx_ne, Fin.lt_def.mpr hv_gt⟩
      hbot_eq := h.hy₂
      htop_eq := hv_eq
      hxj_lo := hxj.1
      hxj_hi := hxj.2
      hunsat := hunsat
      hchimney := fun t ht1 ht2 ⟨h1, h2⟩ =>
        h.hno_mid t ht1 ht2 ⟨min_comm e₁.key e₂.key ▸ h1, max_comm e₁.key e₂.key ▸ h2⟩
      hno_bot_later := h.hno_y₂
      hskip_left := fun t ht1 ht2 htx => h.hskip_left t ht1 (lt_of_lt_of_le ht2 hv_le) htx
      hskip_right := fun t ht1 ht2 hxt => h.hskip_right t ht1 (lt_of_lt_of_le ht2 hv_le) hxt },
    rfl⟩

/-- If an access point `p` has `B.xLo < p.1 < B.xHi` for a `FunnelRectWitness` `B`, its time
coordinate cannot lie in `[B.bot.2, B.top.2]`. -/
private theorem funnelRectWitness_openX_not_t {xs : List α} {jB : Fin xs.length}
    {B : Rect α (Fin xs.length)} (wB : FunnelRectWitness xs jB B)
    {p : α × Fin xs.length} (hpmem : p ∈ accessPoints xs) (hpeq : xs[p.2] = p.1)
    (hx1 : B.xLo < p.1) (hx2 : p.1 < B.xHi) :
    (p.2.val < B.top.2.val → p.2.val < B.bot.2.val) ∧
      (B.bot.2.val < p.2.val → B.top.2.val < p.2.val) := by
  have hnot_mid : ∀ x : α, x = B.xLo ∨ x = B.xHi → ¬ (B.xLo < x ∧ x < B.xHi) := by
    rintro x (rfl | rfl) ⟨h1, h2⟩
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  have hbot_or : B.bot.1 = B.xLo ∨ B.bot.1 = B.xHi := by
    rcases le_total B.bot.1 B.top.1 with hB | hB
    · exact .inl (min_eq_left hB).symm
    · exact .inr (max_eq_left hB).symm
  have htop_or : B.top.1 = B.xLo ∨ B.top.1 = B.xHi := by
    rcases le_total B.bot.1 B.top.1 with hB | hB
    · exact .inr (max_eq_right hB).symm
    · exact .inl (min_eq_right hB).symm
  have hpt_not : ¬ B.InInterior p := Rect.not_inInterior_of_unsat wB.hunsat hpmem
  refine ⟨fun hlt_top => by_contra fun hle => ?_, fun hgt_bot => by_contra fun hle => ?_⟩
  · push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hp_bot : p.1 = B.bot.1 := hpeq.symm.trans
        ((congrArg (fun k : Fin xs.length => xs[k]) (Fin.ext heq.symm)).trans wB.hbot_eq)
      exact hnot_mid B.bot.1 hbot_or ⟨hp_bot ▸ hx1, hp_bot ▸ hx2⟩
    · exact hpt_not ⟨hx1, hx2, hlt, hlt_top⟩
  · push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hp_top : p.1 = B.top.1 := hpeq.symm.trans
        ((congrArg (fun k : Fin xs.length => xs[k]) (Fin.ext heq)).trans wB.htop_eq)
      exact hnot_mid B.top.1 htop_or ⟨hp_top ▸ hx1, hp_top ▸ hx2⟩
    · exact hpt_not ⟨hx1, hx2, hgt_bot, hlt⟩

/-- If an access point `q` lies strictly between `B.tLo` and `B.tHi` with `q.1 < B.xHi`, then
`q.1 < B.xLo` by the chimney and unsatisfiability invariants of `FunnelRectWitness`. -/
private theorem funnelRectWitness_xLo_lt {xs : List α} {jB : Fin xs.length}
    {B : Rect α (Fin xs.length)} (wB : FunnelRectWitness xs jB B)
    {q : α × Fin xs.length} (hqmem : q ∈ accessPoints xs) (hqeq : xs[q.2] = q.1)
    (hqhi : q.1 < B.xHi) (hqt1 : B.tLo < q.2) (hqt2 : q.2 < B.tHi) :
    q.1 < B.xLo := by
  have hle : q.1 ≤ B.xLo := le_of_not_gt fun hgt =>
    wB.hchimney q.2.val hqt1 (lt_trans hqt2 wB.hv_lt_j) ⟨hqeq.symm ▸ hgt, hqeq.symm ▸ hqhi⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hcont : B.Contains q := ⟨heq.symm ▸ le_rfl, hqhi.le, hqt1.le, hqt2.le⟩
  rcases wB.hunsat.only_corners q hqmem hcont with h | h
  · exact hqt1.ne' (congrArg Prod.snd h)
  · exact hqt2.ne (congrArg Prod.snd h)

/-- Combined chimney and no-repeat-bottom exclusion for a `FunnelRectWitness`. -/
private theorem FunnelRectWitness.not_between_or_bot {xs : List α} {j : Fin xs.length}
    {R : Rect α (Fin xs.length)} (w : FunnelRectWitness xs j R)
    {t : ℕ} (ht1 : R.bot.2.val < t) (ht2 : t < j.val)
    (hlo : R.xLo < xs[t]'(lt_trans ht2 j.isLt) ∨ xs[t]'(lt_trans ht2 j.isLt) = R.bot.1)
    (hhi : xs[t]'(lt_trans ht2 j.isLt) < R.xHi ∨ xs[t]'(lt_trans ht2 j.isLt) = R.bot.1) : False :=
  hlo.elim
    (fun h1 => hhi.elim (fun h2 => w.hchimney t ht1 ht2 ⟨h1, h2⟩) (w.hno_bot_later t ht1 ht2))
    (w.hno_bot_later t ht1 ht2)

/-- Right-corner independence for `FunnelRectWitness`: neither `(A.xHi, A.tHi)` nor
`(A.xHi, A.tLo)` lies in `B.InInterior`. -/
private theorem funnelRectWitness_not_rightCorner_inInterior {xs : List α}
    {jA jB : Fin xs.length} {A B : Rect α (Fin xs.length)}
    (wA : FunnelRectWitness xs jA A) (wB : FunnelRectWitness xs jB B) :
    ¬ B.InInterior (A.xHi, A.tHi) ∧ ¬ B.InInterior (A.xHi, A.tLo) := by
  have hpt_not : ∀ p ∈ accessPoints xs, ¬ B.InInterior p :=
    fun _ hp => Rect.not_inInterior_of_unsat wB.hunsat hp
  have hAlo_of : ∀ {p : α × Fin xs.length}, p ∈ accessPoints xs → xs[p.2] = p.1 →
      p.1 = A.xLo → B.InInterior (A.xHi, p.2) → A.xLo < B.xLo :=
    fun hpmem hpeq hpx ⟨_, hx2, ht1, ht2⟩ =>
      hpx ▸ funnelRectWitness_xLo_lt wB hpmem hpeq
        (hpx.symm ▸ lt_trans (lt_trans wA.hxj_lo wA.hxj_hi) hx2) ht1 ht2
  have hBlo_contra : ∀ {q : α × Fin xs.length}, xs[q.2] = q.1 → q.1 = B.xLo →
      A.xLo < B.xLo → B.xLo < A.xHi → A.bot.2.val < q.2.val → q.2.val < jA.val → False :=
    fun {q} hqeq hqx hAlo hx1 h1 h2 =>
      wA.hchimney q.2.val h1 h2 ⟨hqeq.symm ▸ hqx.symm ▸ hAlo, hqeq.symm ▸ hqx.symm ▸ hx1⟩
  rcases lt_or_gt_of_ne wA.hvalid.x_ne with hltA | hgtA
  · -- Case 1: `A` is up-right (`A.bot.1 = A.xLo`, `A.top.1 = A.xHi`).
    have hAbot : A.bot.1 = A.xLo := (min_eq_left hltA.le).symm
    have hAtop : A.top.1 = A.xHi := (max_eq_right hltA.le).symm
    refine ⟨fun hin => hpt_not A.top wA.hunsat.top_mem
      ((show (A.xHi, A.tHi) = A.top from Prod.ext hAtop.symm rfl) ▸ hin), fun hin => ?_⟩
    have hAlo_lt : A.xLo < B.xLo := hAlo_of wA.hunsat.bot_mem wA.hbot_eq hAbot hin
    obtain ⟨hx1, hx2, ht1, ht2⟩ := hin
    rcases lt_or_gt_of_ne wB.hvalid.x_ne with hltB | hgtB
    · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
      obtain ⟨t', ht'1, ht'2, hAlo_le_t', ht'_lt_j2⟩ := wB.hskip_left A.bot.2.val ht1 ht2
        (wA.hbot_eq.symm ▸ hAbot.symm ▸ lt_trans hAlo_lt wB.hxj_lo)
      have hAlo_le_t'' : A.xLo ≤ xs[t']'(lt_trans ht'2 jB.isLt) := hAbot ▸ wA.hbot_eq ▸ hAlo_le_t'
      have ht'_lt_Blo : xs[t']'(lt_trans ht'2 jB.isLt) < B.xLo := lt_of_not_ge fun hge =>
        wB.not_between_or_bot (lt_trans ht1 ht'1) ht'2
          (hge.lt_or_eq.imp_right (·.symm.trans hBbot.symm))
          (.inl (lt_trans ht'_lt_j2 wB.hxj_hi))
      by_cases hj2_lt : jB.val ≤ A.top.2.val
      · exact wA.not_between_or_bot ht'1
          (lt_of_lt_of_le (lt_of_lt_of_le ht'2 hj2_lt) wA.hv_lt_j.le)
          (hAlo_le_t''.lt_or_eq.imp_right (·.symm.trans hAbot.symm))
          (.inl (lt_trans ht'_lt_Blo hx1))
      · exact wB.hchimney A.top.2.val (lt_trans ht1 wA.hvalid.t_lt) (lt_of_not_ge hj2_lt)
          ⟨wA.htop_eq.symm ▸ hAtop.symm ▸ hx1, wA.htop_eq.symm ▸ hAtop.symm ▸ hx2⟩
    · have hv2_lt_v1 : B.top.2.val < A.top.2.val :=
        (funnelRectWitness_openX_not_t wB wA.hunsat.top_mem wA.htop_eq
          (hAtop ▸ hx1) (hAtop ▸ hx2)).2 (lt_trans ht1 wA.hvalid.t_lt)
      exact hBlo_contra wB.htop_eq (min_eq_right hgtB.le).symm hAlo_lt hx1 ht2
        (lt_trans hv2_lt_v1 wA.hv_lt_j)
  · -- Case 2: `A` is up-left (`A.bot.1 = A.xHi`, `A.top.1 = A.xLo`).
    have hAbot : A.bot.1 = A.xHi := (max_eq_left hgtA.le).symm
    have hAtop : A.top.1 = A.xLo := (min_eq_right hgtA.le).symm
    refine ⟨fun hin => ?_, fun hin => hpt_not A.bot wA.hunsat.bot_mem
      ((show (A.xHi, A.tLo) = A.bot from Prod.ext hAbot.symm rfl) ▸ hin)⟩
    have hAlo_lt : A.xLo < B.xLo := hAlo_of wA.hunsat.top_mem wA.htop_eq hAtop hin
    obtain ⟨hx1, hx2, ht1, ht2⟩ := hin
    have hu1_lt_u2 : A.bot.2.val < B.bot.2.val :=
      (funnelRectWitness_openX_not_t wB wA.hunsat.bot_mem wA.hbot_eq
        (hAbot ▸ hx1) (hAbot ▸ hx2)).1 (lt_trans wA.hvalid.t_lt ht2)
    rcases lt_or_gt_of_ne wB.hvalid.x_ne with hltB | hgtB
    · exact hBlo_contra wB.hbot_eq (min_eq_left hltB.le).symm hAlo_lt hx1 hu1_lt_u2
        (lt_trans ht1 wA.hv_lt_j)
    · by_cases hj12 : jA.val < jB.val
      · have hBbot : B.bot.1 = B.xHi := (max_eq_left hgtB.le).symm
        obtain ⟨t', ht'1, ht'2, hxj_t', ht'_le⟩ := wA.hskip_right B.bot.2.val hu1_lt_u2 ht1
          (wB.hbot_eq.symm ▸ hBbot.symm ▸ lt_trans wA.hxj_hi hx2)
        have ht'_le_Bhi : xs[t']'(lt_trans ht'2 jA.isLt) ≤ B.xHi := hBbot ▸ wB.hbot_eq ▸ ht'_le
        have ht'_gt_Ahi : A.xHi < xs[t']'(lt_trans ht'2 jA.isLt) := lt_of_not_ge fun hle =>
          wA.not_between_or_bot (lt_trans hu1_lt_u2 ht'1) ht'2
            (.inl (lt_trans wA.hxj_lo hxj_t'))
            (hle.lt_or_eq.imp_right (·.trans hAbot.symm))
        exact wB.not_between_or_bot ht'1 (lt_trans ht'2 hj12)
          (.inl (lt_trans hx1 ht'_gt_Ahi))
          (ht'_le_Bhi.lt_or_eq.imp_right (·.trans hBbot.symm))
      · exact hBlo_contra wB.htop_eq (min_eq_right hgtB.le).symm hAlo_lt hx1
          (lt_trans hu1_lt_u2 wB.hvalid.t_lt) (lt_of_lt_of_le wB.hv_lt_j (not_lt.mp hj12))

/-- Any two `FunnelRectWitness` rectangles are independent: no corner of `R₁` lies in the strict
open interior of `R₂`. -/
private theorem funnelRectWitness_not_corner_inInterior {xs : List α}
    {j₁ j₂ : Fin xs.length} {R₁ R₂ : Rect α (Fin xs.length)}
    (w₁ : FunnelRectWitness xs j₁ R₁) (w₂ : FunnelRectWitness xs j₂ R₂) :
    ¬ R₁.HasCornerInInterior R₂ := by
  obtain ⟨hR_hi, hR_lo⟩ := funnelRectWitness_not_rightCorner_inInterior w₁ w₂
  obtain ⟨hL_hi, hL_lo⟩ := funnelRectWitness_not_rightCorner_inInterior w₁.dualX w₂.dualX
  rintro (h | h | h | h)
  · exact hL_lo ((R₂.inInterior_dualX _).mpr h)
  · exact hL_hi ((R₂.inInterior_dualX _).mpr h)
  · exact hR_lo h
  · exact hR_hi h

/-- Count of adjacent flips in `bs` equals the cardinality of the `Fin`-filtered index set. -/
private theorem alternations_eq_card_filter (bs : List Bool) :
    alternations bs =
      (Finset.univ.filter fun i : Fin bs.length =>
        ∃ h : i.val + 1 < bs.length, bs[i] ≠ bs[i.val + 1]).card := by
  induction bs with
  | nil => simp [alternations]
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [alternations_singleton]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨h, _⟩
      simp at h
    | cons b tail =>
      rw [alternations_cons_cons, ih, Finset.card_filter, Finset.card_filter]
      change _ = ∑ i : Fin ((b :: tail).length + 1), _
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) in sharp extra-touch form:
for any ordered BST `T₀` and any `TouchedExecution` serving `xs` from `T₀`,
`wilberSecond xs ≤ 12 * (e.cost - xs.length)`. -/
theorem wilberSecond_le_twelve_mul_cost_sub {T₀ : BinaryTree α} (hT₀ : Ordered T₀) {xs : List α}
    (e : TouchedExecution T₀ xs) :
    wilberSecond xs ≤ 12 * (e.cost - xs.length) := by
  classical
  -- Phase 1: index all alternating funnel pairs and match their count to `wilberSecond`.
  let altIdx (j : Fin xs.length) : Finset (Fin (funnelOf xs j).length) :=
    Finset.univ.filter fun i =>
      ∃ h : i.val + 1 < (funnelOf xs j).length,
        ((funnelOf xs j)[i]).isRight ≠ ((funnelOf xs j)[i.val + 1]).isRight
  let pairs : Finset (Σ j : Fin xs.length, Fin (funnelOf xs j).length) :=
    Finset.univ.sigma altIdx
  have hcard_pairs : pairs.card = wilberSecond xs := by
    rw [Finset.card_sigma, wilberSecond]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [funnelAlter, alternations_eq_card_filter]
    exact Finset.card_nbij' (fun i => i.cast (List.length_map _).symm)
      (fun k => k.cast (List.length_map _))
      (fun i hi => by
        obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [Fin.val_cast, List.length_map] using h,
          by simpa only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hne⟩)
      (fun k hk => by
        obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [Fin.val_cast, List.length_map] using h,
          by simpa only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hne⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  -- Phase 2: map each alternating pair to its refined `FunnelRectWitness` rectangle.
  have hex_rect : ∀ (p : Σ j : Fin xs.length, Fin (funnelOf xs j).length) (hp : p ∈ pairs),
      ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs p.1 R ∧
      R.bot.2.val = ((funnelOf xs p.1)[p.2.val + 1]'(
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1)).idx := by
    intro p hp
    obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
    obtain ⟨R, hwR, hbot⟩ := exists_funnelRectWitness
      (funnelScan_adj_altPairSpec xs p.1 p.1.val none none (funnelWindow_init xs p.1)
        p.2.val hlt hne)
    exact ⟨R, hwR, congrArg (fun q => q.2.val) hbot⟩
  choose rectF hwF hbotF using hex_rect
  let I : Finset (Rect α (Fin xs.length)) := pairs.attach.image fun p => rectF p.val p.property
  -- Phase 3: prove injectivity of the rectangle map using chimney exclusion and decreasing indices.
  have hinj : Function.Injective (fun p : { p // p ∈ pairs } => rectF p.val p.property) := by
    rintro ⟨⟨j₁, i₁⟩, hp₁⟩ ⟨⟨j₂, i₂⟩, hp₂⟩ heq
    dsimp only at heq
    have hw₁ := hwF ⟨j₁, i₁⟩ hp₁
    have hw₂ : FunnelRectWitness xs j₂ (rectF ⟨j₁, i₁⟩ hp₁) := heq ▸ hwF ⟨j₂, i₂⟩ hp₂
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
      · exact (hw₂.hchimney j₁.val (lt_trans hw₁.hvalid.t_lt hw₁.hv_lt_j) hlt
          ⟨hw₁.hxj_lo, hw₁.hxj_hi⟩).elim
      · exact Fin.ext heqj
      · exact (hw₁.hchimney j₂.val (lt_trans hw₂.hvalid.t_lt hw₂.hv_lt_j) hgt
          ⟨hw₂.hxj_lo, hw₂.hxj_hi⟩).elim
    subst hj_eq
    have hpw : (funnelOf xs j₁).Pairwise fun a b => b.idx < a.idx :=
      pairwise_funnelScan xs[j₁] none none _
        (pairwise_take_zipIdx_reverse xs j₁.val (Nat.le_of_lt j₁.isLt))
    obtain ⟨_, hlt₁, _⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2
    obtain ⟨_, hlt₂, _⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2
    have heq_idx : ((funnelOf xs j₁)[i₁.val + 1]'hlt₁).idx =
        ((funnelOf xs j₁)[i₂.val + 1]'hlt₂).idx := by
      rw [← hbotF ⟨j₁, i₁⟩ hp₁, ← hbotF ⟨j₁, i₂⟩ hp₂, heq]
    have hi_eq : i₁ = i₂ := Fin.ext (by_contra fun hne =>
      (Nat.lt_or_gt_of_ne hne).elim
        (fun h => ((List.pairwise_iff_getElem.mp hpw) (i₁.val + 1) (i₂.val + 1) hlt₁ hlt₂
          (by omega)).ne heq_idx.symm)
        fun h => ((List.pairwise_iff_getElem.mp hpw) (i₂.val + 1) (i₁.val + 1) hlt₂ hlt₁
          (by omega)).ne heq_idx)
    subst hi_eq
    rfl
  -- Phase 4: assemble `IndependentRects` and apply `card_independentRects_le`.
  have hI_indep : IndependentRects (accessPoints xs) I :=
    { unsatisfied := fun R hR => by
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hR
        exact (hwF p hp).hunsat
      noCornerInInterior := fun R₁ hR₁ R₂ hR₂ _ => by
        obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp hR₁
        obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp hR₂
        exact funnelRectWitness_not_corner_inInterior (hwF p₁ hp₁) (hwF p₂ hp₂) }
  have hbound := card_independentRects_le (accessPoints_subset_executionPoints e)
    (arborallySatisfied_executionPoints hT₀ e) hI_indep
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard_pairs, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (accessPoints_subset_executionPoints e),
    card_executionPoints, card_accessPoints] at hbound
  exact hbound

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for any `TouchedExecution`:
`wilberSecond xs ≤ 12 * e.cost`. -/
theorem wilberSecond_le_twelve_mul_cost {T₀ : BinaryTree α} (hT₀ : Ordered T₀) {xs : List α}
    (e : TouchedExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.cost :=
  (wilberSecond_le_twelve_mul_cost_sub hT₀ e).trans (Nat.mul_le_mul_left 12 (Nat.sub_le _ _))

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for the touched-node cost of any
pointer-and-rotation `BSTExecution`. -/
theorem wilberSecond_le_twelve_mul_touchedCost {T₀ : BinaryTree α} (hT₀ : Ordered T₀)
    {xs : List α} (e : BSTExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.touchedCost := by
  simpa only [BSTExecution.cost_toTouchedExecution] using
    wilberSecond_le_twelve_mul_cost hT₀ (e.toTouchedExecution hT₀)

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for the atomic
pointer-and-rotation step cost of any `BSTExecution`. -/
theorem wilberSecond_le_twelve_mul_stepCost {T₀ : BinaryTree α} (hT₀ : Ordered T₀)
    {xs : List α} (e : BSTExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.stepCost :=
  (wilberSecond_le_twelve_mul_touchedCost hT₀ e).trans
    (Nat.mul_le_mul_left 12 e.touchedCost_le_stepCost)

end FunnelRectangles

end Cslib.DataStructure.SplayTree
