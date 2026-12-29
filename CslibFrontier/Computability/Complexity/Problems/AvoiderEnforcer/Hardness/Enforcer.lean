/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Hardness.Construction
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Strategies
import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.Tactic.ClearExcept

/-! # The enforcer's strategy on a false formula

If the satisfier loses the formula game, the enforcer wins the gadget game, moving first.

The enforcer plays the intended game: `a` in every gadget, and in a universal gadget the literal
that keeps the formula false. Every deviation of the avoider loses, by a tempo argument.

The *tail* from position `j` is the in-cell `s j` together with all cells of the gadgets from
`j` on; it has an even number of cells. **Claim C(j)**: if the avoider holds a cell of the tail
from `j` and the enforcer holds none, the enforcer wins, moving next. The proof is by downward
induction on `j`. The enforcer stays out of the gadget at `j` for as long as possible, so the
avoider must keep moving there, and a small local game, checked by `decide`, shows that the avoider
completes a set of the gadget. An avoider move into the tail from `j + 1` loses by C(j + 1).
-/

public section

namespace Cslib.Complexity.AvoiderEnforcerReduction

open GameTheory.Positional
open NCL.QBF (Quantifier)

variable {n : ℕ} {ms : List (List Bool)}

/-! ### The local game -/

open LCell in
/-- The cells of a gadget other than its out-cell. -/
private def lcells : Quantifier → Finset LCell
  | .ex => {s, a, b, c, x, X}
  | .all => {s, a, x, X}

/-- The avoider holds all cells but at most one of a gadget set that the enforcer has not
touched. -/
private def Dead (k : Quantifier) (B W : Finset LCell) : Bool :=
  ((lsets k).map List.toFinset).any fun S => decide (Disjoint S W) && decide ((S \ B).card ≤ 1)

/-- The enforcer wins the local game, moving next, where the avoider holds `B` and the enforcer
`W`; `pass` says whether the enforcer may pass, i.e. move outside the gadget and its tail, and `f`
is fuel. The avoider does not move into the tail. -/
private def FWin (k : Quantifier) : ℕ → Finset LCell → Finset LCell → Bool → Bool
  | 0, B, W, _ => Dead k B W
  | f + 1, B, W, pass =>
    Dead k B W ||
      ((decide ((lcells k \ (B ∪ W)).card % 2 = 1) && pass) ||
        decide (∃ w ∈ lcells k \ (B ∪ W), ∀ y ∈ (lcells k \ (B ∪ W)).erase w,
          FWin k f (insert y B) (insert w W) false = true)) &&
      (!pass || decide (∀ y ∈ lcells k \ (B ∪ W), FWin k f (insert y B) W true = true))

/-- Claim C, locally: the avoider holds some cells of a gadget, the enforcer none. -/
private theorem fwin_C (k : Quantifier) :
    ∀ B ⊆ lcells k, B.Nonempty → FWin k 6 B ∅ true = true := by
  cases k <;> decide

/-- In a fresh gadget, after the enforcer's `a`, the avoider takes a cell other than the in-cell. -/
private theorem fwin_fresh (k : Quantifier) :
    ∀ y ∈ (lcells k).erase .s, y ≠ .a → FWin k 6 {y} {.a} true = true := by
  cases k <;> decide

/-! ### The gadgets on the board -/

/-- The position of the gadget that a cell belongs to. -/
private def Cell.idx : Cell → ℕ
  | .s i | .a i | .b i | .c i | .lit i _ => i

/-- The tail from position `j`. -/
private def tail (n j : ℕ) : Finset Cell := (cells n).toFinset.filter (j ≤ ·.idx)

private theorem mem_tail {j : ℕ} {x : Cell} : x ∈ tail n j ↔ x ∈ (cells n).toFinset ∧ j ≤ x.idx :=
  Finset.mem_filter

private theorem tail_mono {i j : ℕ} (h : i ≤ j) : tail n j ⊆ tail n i := fun _ hx =>
  mem_tail.2 ⟨(mem_tail.1 hx).1, h.trans (mem_tail.1 hx).2⟩

private theorem emb_injective (i : ℕ) : Function.Injective (emb i) := by
  intro l l' h
  cases l <;> cases l' <;> simp_all [emb]

/-- The cells of a gadget lie in its tail, but not in the next one. -/
private theorem tail_emb {i : ℕ} (hi : i < 2 * n) {l : LCell} (hl : l ∈ lcells (kind i)) :
    emb i l ∈ tail n i ∧ emb i l ∉ tail n (i + 1) := by
  unfold kind at hl
  split at hl <;> cases l <;> simp_all [lcells, emb, mem_tail, mem_cells, Cell.idx] <;> omega

private theorem tail_emb_t {i : ℕ} (hi : i < 2 * n) : emb i .t ∈ tail n (i + 1) := by
  simp [emb, mem_tail, mem_cells, Cell.idx]
  omega

private theorem tail_split {i : ℕ} {x : Cell} (h₁ : x ∈ tail n i) (h₂ : x ∉ tail n (i + 1)) :
    ∃ l ∈ lcells (kind i), emb i l = x := by
  simp only [mem_tail, List.mem_toFinset, not_and, not_le] at h₁ h₂
  have hi : x.idx = i := by have := h₂ h₁.1; omega
  have hx := h₁.1
  unfold kind
  cases x with
  | s j => exact ⟨.s, by split <;> simp [lcells], by simp_all [emb, Cell.idx]⟩
  | a j => exact ⟨.a, by split <;> simp [lcells], by simp_all [emb, Cell.idx]⟩
  | b j =>
    simp only [mem_cells, Cell.idx] at hx hi
    exact ⟨.b, by simp [hi ▸ hx.2, lcells], by simp [emb, hi]⟩
  | c j =>
    simp only [mem_cells, Cell.idx] at hx hi
    exact ⟨.c, by simp [hi ▸ hx.2, lcells], by simp [emb, hi]⟩
  | lit j p =>
    simp only [Cell.idx] at hi
    subst hi
    cases p
    · exact ⟨.X, by split <;> simp [lcells], rfl⟩
    · exact ⟨.x, by split <;> simp [lcells], rfl⟩

/-- Every local set of a gadget is an avoider set on the board. -/
private theorem sets_of_lsets {i : ℕ} (hi : i < 2 * n) {L : List LCell}
    (hL : L ∈ lsets (kind i)) : ∃ j, sets n ms j = L.toFinset.image (emb i) := by
  refine (exists_sets (P := fun T => T = L.toFinset.image (emb i))).2
    ⟨L.map (emb i), mem_setList.2 (.inl ⟨i, hi, List.mem_map.2 ⟨L, hL, rfl⟩⟩), ?_⟩
  rw [List.toFinset_map]

private theorem lsets_sub (k : Quantifier) : ∀ L ∈ lsets k, L.toFinset ⊆ insert .t (lcells k) := by
  cases k <;> decide

/-- Swaps the two cells of each gadget pair: an involution without fixed points that preserves
every tail. -/
private def Cell.flip : Cell → Cell
  | .s i => .a i
  | .a i => .s i
  | .b i => .c i
  | .c i => .b i
  | .lit i p => .lit i (!p)

private theorem even_card_tail (j : ℕ) : Even (tail n j).card :=
  Finset.even_card_of_involution Cell.flip (fun x hx => by
      simp only [mem_tail, List.mem_toFinset, mem_cells] at hx ⊢
      cases x <;> simpa [Cell.flip, Cell.idx] using hx)
    (fun x _ => by cases x <;> simp [Cell.flip]) (fun x _ => by cases x <;> simp [Cell.flip])

/-! ### The local game on the board -/

/-- The avoider's cells of the gadget at position `i`. -/
private def locB (M : Finset Cell) (i : ℕ) : Finset LCell :=
  (lcells (kind i)).filter fun l => emb i l ∈ M

/-- The enforcer's cells of the gadget at position `i`. -/
private def locW (F M : Finset Cell) (i : ℕ) : Finset LCell :=
  (lcells (kind i)).filter fun l => emb i l ∉ F ∧ emb i l ∉ M

/-- A cell of the gadget at position `i`, other than its out-cell. -/
private def IsLocal (i : ℕ) (x : Cell) : Prop := ∃ l ∈ lcells (kind i), emb i l = x

private theorem locB_nonlocal {i : ℕ} (M : Finset Cell) {y : Cell} (hy : ¬ IsLocal i y) :
    locB (insert y M) i = locB M i := by
  ext l
  simp only [locB, Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hl, h⟩ => ⟨hl, h.resolve_left fun e => hy ⟨l, hl, e⟩⟩, fun ⟨hl, h⟩ => ⟨hl, .inr h⟩⟩

/-- Filtering the local cells by being `w` or satisfying `P` inserts `w`. -/
private theorem filter_emb_or {i : ℕ} {w : LCell} (hw : w ∈ lcells (kind i)) (P : LCell → Prop)
    [DecidablePred P] :
    (lcells (kind i)).filter (fun l => emb i l = emb i w ∨ P l) =
      insert w ((lcells (kind i)).filter P) := by
  simp only [(emb_injective i).eq_iff, Finset.filter_or, Finset.filter_eq', hw, ite_true,
    Finset.insert_eq]

private theorem locB_local {i : ℕ} (M : Finset Cell) {l : LCell} (hl : l ∈ lcells (kind i)) :
    locB (insert (emb i l) M) i = insert l (locB M i) := by
  simp only [locB, Finset.mem_insert]
  exact filter_emb_or hl _

/-- The enforcer's local cells after a move pair: the enforcer's cell `x` counts if it is local. -/
private theorem locW_step {i : ℕ} {F M : Finset Cell} (hFM : Disjoint F M) {x y : Cell}
    (hx : x ∈ F) (hy : y ∈ F.erase x) :
    locW ((F.erase x).erase y) (insert y M) i =
      (lcells (kind i)).filter fun l => emb i l = x ∨ (emb i l ∉ F ∧ emb i l ∉ M) := by
  ext l
  simp only [locW, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or, not_and]
  refine and_congr_right fun _ => ?_
  have := Finset.disjoint_left.1 hFM hx
  have := (Finset.mem_erase.1 hy).1
  grind

/-! ### Claim C -/

private theorem disjoint_step {F M : Finset Cell} (hFM : Disjoint F M) (x y : Cell) :
    Disjoint ((F.erase x).erase y) (insert y M) := by
  rw [Finset.disjoint_insert_right]
  exact ⟨by simp, Finset.disjoint_of_subset_left
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hFM⟩

private theorem even_step {F : Finset Cell} (hev : Even F.card) {x y : Cell} (hx : x ∈ F)
    (hy : y ∈ F.erase x) : Even ((F.erase x).erase y).card := by
  rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
  have := Finset.card_pos.2 ⟨y, hy⟩
  rw [Finset.card_erase_of_mem hx] at this
  obtain ⟨r, hr⟩ := hev
  exact ⟨r - 1, by omega⟩

/-- Claim C(j). -/
private def CHyp (n : ℕ) (ms : List (List Bool)) (j : ℕ) : Prop :=
  ∀ F M : Finset Cell, Disjoint F M → Even F.card → tail n j ⊆ F ∪ M → (∃ x ∈ M, x ∈ tail n j) →
    EnforcerWinsAt (sets n ms) .enforcer F M

private theorem nonempty_erase {F : Finset Cell} (hev : Even F.card) {x : Cell} (hx : x ∈ F) :
    (F.erase x).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
  have := Finset.card_pos.2 ⟨x, hx⟩
  obtain ⟨r, hr⟩ := hev
  omega

/-- A win for the enforcer, moving next, gives a first move `x` after which every answer `y` of
the avoider leaves a win for the enforcer, moving next again, with an even number of free
cells. -/
private theorem step_of_win {F M : Finset Cell} (hev : Even F.card) (hne : F.Nonempty)
    (h : EnforcerWinsAt (sets n ms) .enforcer F M) :
    ∃ x ∈ F, (F.erase x).Nonempty ∧ ∀ y ∈ F.erase x,
      EnforcerWinsAt (sets n ms) .enforcer ((F.erase x).erase y) (insert y M) ∧
        Even ((F.erase x).erase y).card := by
  cases h with
  | done hF _ => exact absurd hF hne.ne_empty
  | enforcer x hx hA =>
    have hne' := nonempty_erase hev hx
    refine ⟨x, hx, hne', fun y hy => ?_⟩
    cases hA with
    | done hF _ => exact absurd hF hne'.ne_empty
    | avoider _ h => exact ⟨h y hy, even_step hev hx hy⟩

/-- A dead local position is won for the enforcer. -/
private theorem win_of_dead {i : ℕ} (hi : i < 2 * n) {F M : Finset Cell} (hev : Even F.card)
    (htail : tail n (i + 1) ⊆ F) (h : Dead (kind i) (locB M i) (locW F M i) = true) :
    EnforcerWinsAt (sets n ms) .enforcer F M := by
  simp only [Dead, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨S, hS, hdis, hcard⟩ := h
  obtain ⟨L, hL, hLS⟩ := List.mem_map.1 hS
  obtain ⟨j, hj⟩ := sets_of_lsets (ms := ms) hi hL
  have hsub := lsets_sub _ L hL
  rw [hLS] at hj hsub
  have hB : ∀ l ∈ S, l ∉ S \ locB M i → emb i l ∈ M := fun l hl h =>
    (Finset.mem_filter.1 (not_not.1 fun h' => h (Finset.mem_sdiff.2 ⟨hl, h'⟩))).2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h₀ | h₁
  · refine .of_lost (j := j) ?_
    rw [hj, Finset.image_subset_iff]
    exact fun l hl => hB l hl (by simp [Finset.card_eq_zero.1 h₀])
  · obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h₁
    have hmS : m ∈ S \ locB M i := by simp [hm]
    rw [Finset.mem_sdiff] at hmS
    have hfree : emb i m ∈ F := by
      rcases Finset.mem_insert.1 (hsub hmS.1) with rfl | hl
      · exact htail (tail_emb_t hi)
      · by_contra hF
        have hM : emb i m ∉ M := fun hM => hmS.2 (Finset.mem_filter.2 ⟨hl, hM⟩)
        exact Finset.disjoint_left.1 hdis hmS.1 (Finset.mem_filter.2 ⟨hl, hF, hM⟩)
    refine .of_one (j := j) hev hfree ?_
    rw [hj, Finset.image_subset_iff]
    intro l hl
    by_cases hlm : l = m
    · simp [hlm]
    · exact Finset.mem_insert_of_mem (hB l hl (by simp [hm, hlm]))

/-- A position that the local game of the gadget at `i` declares won for the enforcer. -/
private def Punish (n i : ℕ) (F M : Finset Cell) : Prop :=
  ∃ f pass, Disjoint F M ∧ Even F.card ∧ tail n (i + 1) ⊆ F ∧
    (pass = false → ∀ x ∈ F, x ∈ tail n (i + 1) ∨ IsLocal i x) ∧
    FWin (kind i) f (locB M i) (locW F M i) pass = true

/-- The positions the enforcer keeps while punishing the avoider in the gadget at `i`. -/
private def PGood (n : ℕ) (ms : List (List Bool)) (i : ℕ) (F M : Finset Cell) : Prop :=
  Punish n i F M ∨ (EnforcerWinsAt (sets n ms) .enforcer F M ∧ Even F.card)

private theorem mem_lfree {i : ℕ} {F M : Finset Cell} (hFM : Disjoint F M) {l : LCell} :
    l ∈ lcells (kind i) \ (locB M i ∪ locW F M i) ↔ l ∈ lcells (kind i) ∧ emb i l ∈ F := by
  have : emb i l ∈ F → emb i l ∉ M := fun h => Finset.disjoint_left.1 hFM h
  simp only [Finset.mem_sdiff, Finset.mem_union, locB, locW, Finset.mem_filter]
  tauto

private theorem tail_step {i : ℕ} {F : Finset Cell} (htail : tail n (i + 1) ⊆ F) {x y : Cell}
    (hx : x ∉ tail n (i + 1)) (hy : y ∉ tail n (i + 1)) : tail n (i + 1) ⊆ (F.erase x).erase y :=
  fun _ hz => Finset.mem_erase.2 ⟨fun e => hy (e ▸ hz), Finset.mem_erase.2
    ⟨fun e => hx (e ▸ hz), htail hz⟩⟩

/-- An avoider move into the tail from `i + 1` loses, by C(i + 1). -/
private theorem into_tail {i : ℕ} (hC : CHyp n ms (i + 1)) {F M : Finset Cell}
    (hFM : Disjoint F M) (hev : Even F.card) (htail : tail n (i + 1) ⊆ F) {x y : Cell}
    (hx : x ∈ F) (hxT : x ∉ tail n (i + 1)) (hy : y ∈ F.erase x) (hyT : y ∈ tail n (i + 1)) :
    PGood n ms i ((F.erase x).erase y) (insert y M) := by
  refine .inr ⟨hC _ _ (disjoint_step hFM x y) (even_step hev hx hy) (fun z hz => ?_)
    ⟨y, by simp, hyT⟩, even_step hev hx hy⟩
  by_cases hzy : z = y
  · simp [hzy]
  · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2
      ⟨fun e => hxT (e ▸ hz), htail hz⟩⟩)

/-- The enforcer passes: moves outside the gadget and its tail. -/
private theorem punish_pass {i : ℕ} (hC : CHyp n ms (i + 1)) {f : ℕ}
    {F M : Finset Cell} (hFM : Disjoint F M) (hev : Even F.card) (htail : tail n (i + 1) ⊆ F)
    (hwin : FWin (kind i) (f + 1) (locB M i) (locW F M i) true = true)
    (hall : ∀ y ∈ lcells (kind i) \ (locB M i ∪ locW F M i),
      FWin (kind i) f (insert y (locB M i)) (locW F M i) true = true)
    {x : Cell} (hx : x ∈ F) (hxT : x ∉ tail n (i + 1)) (hxL : ¬ IsLocal i x) :
    ∃ x ∈ F, (F.erase x).Nonempty ∧
      ∀ y ∈ F.erase x, PGood n ms i ((F.erase x).erase y) (insert y M) := by
  refine ⟨x, hx, nonempty_erase hev hx, fun y hy => ?_⟩
  by_cases hyT : y ∈ tail n (i + 1)
  · exact into_tail hC hFM hev htail hx hxT hy hyT
  have hW : locW ((F.erase x).erase y) (insert y M) i = locW F M i := by
    rw [locW_step hFM hx hy]
    ext l
    simp only [locW, Finset.mem_filter]
    exact and_congr_right fun hl => or_iff_right fun e => hxL ⟨l, hl, e⟩
  refine .inl ?_
  by_cases hyL : IsLocal i y
  · obtain ⟨l, hl, rfl⟩ := hyL
    refine ⟨f, true, disjoint_step hFM _ _, even_step hev hx hy, tail_step htail hxT hyT,
      by simp, ?_⟩
    rw [locB_local M hl, hW]
    exact hall l ((mem_lfree hFM).2 ⟨hl, Finset.mem_of_mem_erase hy⟩)
  · refine ⟨f + 1, true, disjoint_step hFM _ _, even_step hev hx hy, tail_step htail hxT hyT,
      by simp, ?_⟩
    rwa [locB_nonlocal M hyL, hW]

/-- When the enforcer cannot pass, the free cells are those of the gadget and of its tail. -/
private theorem card_forced {i : ℕ} (hi : i < 2 * n) {F M : Finset Cell} (hFM : Disjoint F M)
    (hev : Even F.card) (htail : tail n (i + 1) ⊆ F)
    (hout : ∀ x ∈ F, x ∈ tail n (i + 1) ∨ IsLocal i x) :
    (lcells (kind i) \ (locB M i ∪ locW F M i)).card % 2 = 0 := by
  have hF : F = ((lcells (kind i) \ (locB M i ∪ locW F M i)).image (emb i)) ∪ tail n (i + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_lfree hFM]
    constructor
    · intro hx
      rcases hout x hx with h | ⟨l, hl, rfl⟩
      · exact .inr h
      · exact .inl ⟨l, ⟨hl, hx⟩, rfl⟩
    · rintro (⟨l, ⟨-, hl⟩, rfl⟩ | h)
      · exact hl
      · exact htail h
  have hcard := congrArg Finset.card hF
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (emb_injective i)] at hcard
  · obtain ⟨r, hr⟩ := hev
    obtain ⟨q, hq⟩ := even_card_tail (n := n) (i + 1)
    omega
  · refine Finset.disjoint_left.2 fun x hx hxT => ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    exact (tail_emb hi (Finset.mem_sdiff.1 hl).1).2 hxT

/-- The enforcer cannot pass, and moves in the gadget. -/
private theorem punish_forced {i : ℕ} (hi : i < 2 * n) (hC : CHyp n ms (i + 1)) {f : ℕ}
    {F M : Finset Cell} (hFM : Disjoint F M) (hev : Even F.card)
    (htail : tail n (i + 1) ⊆ F) (hout : ∀ x ∈ F, x ∈ tail n (i + 1) ∨ IsLocal i x)
    {w : LCell} (hw : w ∈ lcells (kind i) \ (locB M i ∪ locW F M i))
    (hwy : ∀ y ∈ (lcells (kind i) \ (locB M i ∪ locW F M i)).erase w,
      FWin (kind i) f (insert y (locB M i)) (insert w (locW F M i)) false = true) :
    ∃ x ∈ F, (F.erase x).Nonempty ∧
      ∀ y ∈ F.erase x, PGood n ms i ((F.erase x).erase y) (insert y M) := by
  obtain ⟨hwl, hwF⟩ := (mem_lfree hFM).1 hw
  have hwT := (tail_emb hi hwl).2
  refine ⟨emb i w, hwF, nonempty_erase hev hwF, fun y hy => ?_⟩
  by_cases hyT : y ∈ tail n (i + 1)
  · exact into_tail hC hFM hev htail hwF hwT hy hyT
  obtain ⟨l, hl, rfl⟩ := (hout y (Finset.mem_of_mem_erase hy)).resolve_left hyT
  have hlw : l ≠ w := fun e => (Finset.mem_erase.1 hy).1 (e ▸ rfl)
  refine .inl ⟨f, false, disjoint_step hFM _ _, even_step hev hwF hy, tail_step htail hwT hyT,
    fun _ x hx => hout x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)), ?_⟩
  rw [locB_local M hl, locW_step hFM hwF hy]
  rw [filter_emb_or hwl]
  exact hwy l (Finset.mem_erase.2 ⟨hlw, (mem_lfree hFM).2 ⟨hl, Finset.mem_of_mem_erase hy⟩⟩)

/-- One move pair of the punishing strategy. -/
private theorem punish_step {i : ℕ} (hi : i < 2 * n) (hC : CHyp n ms (i + 1))
    {F M : Finset Cell} (hP : Punish n i F M) :
    ∃ x ∈ F, (F.erase x).Nonempty ∧
      ∀ y ∈ F.erase x, PGood n ms i ((F.erase x).erase y) (insert y M) := by
  obtain ⟨f, pass, hFM, hev, htail, hR, hwin⟩ := hP
  have hne : F.Nonempty := ⟨_, htail (tail_emb_t hi)⟩
  by_cases hd : Dead (kind i) (locB M i) (locW F M i) = true
  · obtain ⟨x, hx, hne', h⟩ := step_of_win hev hne (win_of_dead (ms := ms) hi hev htail hd)
    exact ⟨x, hx, hne', fun y hy => .inr (h y hy)⟩
  cases f with
  | zero => simp [FWin, hd] at hwin
  | succ f =>
  have hwin' := hwin
  simp only [FWin, hd, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hwin'
  obtain ⟨hforced, hpass⟩ := hwin'
  by_cases hout : ∃ x ∈ F, x ∉ tail n (i + 1) ∧ ¬ IsLocal i x
  · obtain ⟨x, hx, hxT, hxL⟩ := hout
    obtain rfl : pass = true := by
      cases pass
      · exact absurd ((hR rfl x hx).resolve_left hxT) hxL
      · rfl
    exact punish_pass hC hFM hev htail hwin (hpass.resolve_left (by simp)) hx hxT hxL
  · push Not at hout
    have hout' : ∀ x ∈ F, x ∈ tail n (i + 1) ∨ IsLocal i x := fun x hx =>
      or_iff_not_imp_left.2 (hout x hx)
    have hc := card_forced hi hFM hev htail hout'
    obtain ⟨w, hw, hwy⟩ := hforced.resolve_left (by omega)
    exact punish_forced hi hC hFM hev htail hout' hw hwy

/-- **The local game decides**, given C(i + 1). -/
private theorem punish {i : ℕ} (hi : i < 2 * n) (hC : CHyp n ms (i + 1)) {F M : Finset Cell}
    (hP : Punish n i F M) : EnforcerWinsAt (sets n ms) .enforcer F M := by
  refine EnforcerWinsAt.of_invariant (PGood n ms i) ?_ ?_ F M (.inl hP)
  · rintro M (⟨-, -, -, -, htail, -⟩ | ⟨hW, -⟩)
    · simpa using htail (tail_emb_t hi)
    · cases hW with
      | done _ h => exact h
      | enforcer x hx _ => simp at hx
  · rintro F M (hP | ⟨hW, hev⟩) hne
    · exact punish_step hi hC hP
    · obtain ⟨x, hx, hne', h⟩ := step_of_win hev hne hW
      exact ⟨x, hx, hne', fun y hy => .inr (h y hy)⟩

/-- C(2n): the last gadget. -/
private theorem claimC_end : CHyp n ms (2 * n) := by
  intro F M hFM hev hT ⟨x, hxM, hxT⟩
  obtain ⟨j, hj⟩ := (exists_sets (n := n) (ms := ms)
    (P := fun T => T = {.s (2 * n), .a (2 * n)})).2
    ⟨_, mem_setList.2 (.inr (.inl rfl)), by simp⟩
  have key : ∀ y z : Cell, y ∈ tail n (2 * n) → z ∈ M → sets n ms j ⊆ insert y (insert z M) →
      EnforcerWinsAt (sets n ms) .enforcer F M := by
    intro y z hy hz hsub
    rcases Finset.mem_union.1 (hT hy) with hyF | hyM
    · exact .of_one hev hyF (hsub.trans (Finset.insert_subset_insert _
        (Finset.insert_subset hz subset_rfl)))
    · exact .of_lost (j := j) (hsub.trans (Finset.insert_subset hyM
        (Finset.insert_subset hz subset_rfl)))
  have hs : Cell.s (2 * n) ∈ tail n (2 * n) := by simp [mem_tail, mem_cells, Cell.idx]
  have ha : Cell.a (2 * n) ∈ tail n (2 * n) := by simp [mem_tail, mem_cells, Cell.idx]
  obtain ⟨hxc, hxi⟩ := mem_tail.1 hxT
  cases x with
  | s i =>
    obtain rfl : i = 2 * n := by simp [mem_cells, Cell.idx] at hxc hxi; omega
    exact key _ _ ha hxM (by rw [hj]; intro z; simp; tauto)
  | a i =>
    obtain rfl : i = 2 * n := by simp [mem_cells, Cell.idx] at hxc hxi; omega
    exact key _ _ hs hxM (by rw [hj]; intro z; simp; tauto)
  | b i | c i | lit i p => simp [mem_cells, Cell.idx] at hxc hxi; omega

/-- C(i) from C(i + 1). -/
private theorem claimC_step {i : ℕ} (hi : i < 2 * n) (hC : CHyp n ms (i + 1)) :
    CHyp n ms i := by
  intro F M hFM hev hT ⟨x, hxM, hxT⟩
  by_cases hin : ∃ y ∈ M, y ∈ tail n (i + 1)
  · exact hC F M hFM hev ((tail_mono (by omega)).trans hT) hin
  push Not at hin
  have htail : tail n (i + 1) ⊆ F := fun y hy =>
    (Finset.mem_union.1 (hT (tail_mono (by omega) hy))).resolve_right fun h => hin y h hy
  obtain ⟨l, hl, rfl⟩ := tail_split hxT fun h => hin _ hxM h
  have hW : locW F M i = ∅ := by
    ext l'
    simp only [locW, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun hl' hF => (Finset.mem_union.1 (hT (tail_emb hi hl').1)).resolve_left hF
  refine punish hi hC ⟨6, true, hFM, hev, htail, by simp, ?_⟩
  rw [hW]
  exact fwin_C _ _ (Finset.filter_subset _ _) ⟨l, Finset.mem_filter.2 ⟨hl, hxM⟩⟩

/-- **Claim C(j)**, for every `j ≤ 2n`. -/
private theorem claimC {j : ℕ} (hj : j ≤ 2 * n) : CHyp n ms j := by
  induction h : 2 * n - j generalizing j with
  | zero =>
    obtain rfl : j = 2 * n := by omega
    exact claimC_end
  | succ k ih => exact claimC_step (by omega) (ih (by omega) (by omega))

/-! ### Intended play -/

/-- The enforcer wins, moving next, if the number of free cells is even. -/
private abbrev Bad (n : ℕ) (ms : List (List Bool)) (B : Board Role Cell) : Prop :=
  Even (freeCells (cells n).toFinset B).card →
    EnforcerWinsAt (sets n ms) .enforcer (freeCells (cells n).toFinset B)
      (avoiderCells (cells n).toFinset B)

private theorem Bad.congr {B B' : Board Role Cell} (h : ∀ x ∈ cells n, B x = B' x)
    (hB : Bad n ms B) : Bad n ms B' := by
  rwa [Bad, ← freeCells_congr fun x hx => h x (List.mem_toFinset.1 hx),
    ← avoiderCells_congr fun x hx => h x (List.mem_toFinset.1 hx)]

/-- The enforcer claims `x`, and wins whatever the avoider answers. -/
private theorem move {B : Board Role Cell} {x : Cell} (hx : x ∈ freeCells (cells n).toFinset B)
    (h : ∀ y ∈ freeCells (cells n).toFinset B, y ≠ x →
      Bad n ms ((B.claim x .enforcer).claim y .avoider)) :
    Bad n ms B := by
  intro hev
  refine .enforcer x hx (.avoider (nonempty_erase hev hx) fun y hy => ?_)
  have hxc := (mem_freeCells.1 hx).1
  have hy' := Finset.mem_of_mem_erase hy
  have hyc := (mem_freeCells.1 hy').1
  have := h y hy' (Finset.ne_of_mem_erase hy)
  rw [Bad, freeCells_claim _ y, freeCells_claim _ x, avoiderCells_claim_avoider hyc,
    avoiderCells_claim_enforcer (mem_freeCells.1 hx).2] at this
  exact this (even_step hev hx hy)

/-- The avoider holds a cell of the tail from `j`, the enforcer none: the enforcer wins by Claim
C(j). -/
private theorem bad_of_tail {j : ℕ} (hj : j ≤ 2 * n) {B : Board Role Cell}
    (hW : ∀ x ∈ tail n j, B x ≠ some .enforcer) {y : Cell} (hy : y ∈ tail n j)
    (hyB : B y = some .avoider) : Bad n ms B := by
  intro hev
  refine claimC hj _ _ (disjoint_freeCells_avoiderCells B) hev (fun x hx => ?_)
    ⟨y, mem_avoiderCells.2 ⟨(mem_tail.1 hy).1, hyB⟩, hy⟩
  have hc := (mem_tail.1 hx).1
  match h : B x with
  | none => exact Finset.mem_union_left _ (mem_freeCells.2 ⟨hc, h⟩)
  | some .avoider => exact Finset.mem_union_right _ (mem_avoiderCells.2 ⟨hc, h⟩)
  | some .enforcer => exact absurd h (hW x hx)

/-- Two boards agree on every cell, given the listed facts. -/
local macro "agree" hs:(ppSpace colGt ident)* : tactic =>
  `(tactic| (clear * - $hs*; intro y hy; cases y <;> simp only [mem_cells] at hy <;>
    simp_all [pos, Board.claim, Function.update_apply] <;>
    ((try split_ifs) <;> (try simp_all) <;> grind)))

/-- A statement about the cells of a board, by cases on the cell, given the listed facts. -/
local macro "cells" hs:(ppSpace colGt ident)* : tactic =>
  `(tactic| (clear * - $hs*; intro y hy; cases y <;>
    simp_all [mem_freeCells, mem_tail, mem_cells, pos, Board.claim, Function.update_apply,
      Cell.idx] <;> grind))

/-- A free cell `y` lies beyond the frontier gadget, given the listed facts. -/
local macro "beyond" y:ident hs:(ppSpace colGt ident)* : tactic =>
  `(tactic| (clear * - $hs*; cases $y:ident <;>
    simp_all [mem_freeCells, mem_tail, mem_cells, pos, Board.claim, Function.update_apply,
      Cell.idx] <;> grind))

/-- A cell is free. -/
local macro "free" : tactic => `(tactic| (simp_all [mem_freeCells, mem_cells, pos, Board.claim,
  Function.update_apply] <;> grind [pos]))

variable {g : ℕ} {vals : List Bool}

private theorem free_fresh : freeCells (cells n).toFinset (pos g .fresh vals) = tail n g := by
  ext x
  cases x <;> simp [mem_freeCells, mem_tail, pos, Cell.idx]
  grind

/-- The end of intended play: the avoider holds a clause set. -/
private theorem bad_final (hl : vals.length = 2 * n) (hw : ¬ Win n ms vals) :
    Bad n ms (pos (2 * n + 1) .fresh vals) := by
  intro _
  refine .done free_pos_end ?_
  obtain ⟨S, hS, h⟩ := (exists_subset_avoiderCells_iff (ms := ms) hl).2 (mt (win_iff hl).2 hw)
  exact (exists_sets (P := fun T => T ⊆ _)).2 ⟨S, hS, h⟩

/-- The last gadget. -/
private theorem bad_last (hl : vals.length = 2 * n) (hw : ¬ Win n ms vals) :
    Bad n ms (pos (2 * n) .fresh vals) := by
  refine move (x := .a (2 * n)) (by free) fun y hy hya => ?_
  obtain rfl : y = .s (2 * n) := by
    rw [free_fresh] at hy
    revert hy hya
    cases y <;> simp [mem_tail, mem_cells, Cell.idx] <;> omega
  exact Bad.congr (by agree hl) (bad_final hl hw)

/-- After the enforcer's `a g`, an avoider move in the gadget other than the in-cell loses, by the
local game. -/
private theorem dev_local (hg : g < 2 * n) {y : Cell}
    (hy : y ∈ freeCells (cells n).toFinset (pos g .fresh vals))
    (hya : y ≠ .a g) (hys : y ≠ .s g) (hyT : y ∉ tail n (g + 1)) :
    Bad n ms (((pos g .fresh vals).claim (.a g) .enforcer).claim y .avoider) := by
  intro hev
  rw [free_fresh] at hy
  obtain ⟨l, hl, rfl⟩ := tail_split hy hyT
  set B' := ((pos g .fresh vals).claim (.a g) .enforcer).claim (emb g l) .avoider
  have hB : ∀ l' ∈ lcells (kind g), B' (emb g l') =
      if l' = l then some .avoider else if l' = .a then some .enforcer else none := by
    intro l' hl'
    have hpos : pos g .fresh vals (emb g l') = none := by
      cases l' <;> simp [emb, pos]
    have ha : emb g l' = Cell.a g ↔ l' = .a := by cases l' <;> simp [emb]
    simp only [B', Board.claim, Function.update_apply, (emb_injective g).eq_iff, hpos, ha]
  have hc : ∀ l' ∈ lcells (kind g), emb g l' ∈ (cells n).toFinset := fun l' hl' =>
    (mem_tail.1 (tail_emb hg hl').1).1
  have hlB : locB (avoiderCells (cells n).toFinset B') g = {l} := by
    ext l'
    simp only [locB, Finset.mem_filter, Finset.mem_singleton, mem_avoiderCells]
    constructor
    · rintro ⟨hl', -, h⟩
      rw [hB l' hl'] at h
      split_ifs at h with h₁ h₂ <;> simp_all
    · intro h
      rw [h]
      exact ⟨hl, hc l hl, by simp [hB l hl]⟩
  have hlW : locW (freeCells (cells n).toFinset B') (avoiderCells (cells n).toFinset B') g =
      {.a} := by
    ext l'
    simp only [locW, Finset.mem_filter, Finset.mem_singleton, mem_avoiderCells, mem_freeCells,
      not_and]
    constructor
    · rintro ⟨hl', h₁, h₂⟩
      have h₁ := h₁ (hc l' hl')
      have h₂ := h₂ (hc l' hl')
      rw [hB l' hl'] at h₁ h₂
      split_ifs at h₁ h₂ <;> simp_all
    · rintro rfl
      have hla : Cell.a g ≠ emb g l := fun e => hya e.symm
      have hal : LCell.a ∈ lcells (kind g) := by unfold kind lcells; split <;> simp
      refine ⟨hal, fun _ => ?_, fun _ => ?_⟩ <;> rw [hB _ hal] <;>
        simp [show LCell.a ≠ l from fun e => hla (by rw [← e]; rfl)]
  have htail : tail n (g + 1) ⊆ freeCells (cells n).toFinset B' := by
    intro x hx
    obtain ⟨hxc, hxi⟩ := mem_tail.1 hx
    refine mem_freeCells.2 ⟨hxc, ?_⟩
    have hxy : x ≠ emb g l := fun e => hyT (e ▸ hx)
    have hxa : x ≠ .a g := by rintro rfl; simp [Cell.idx] at hxi
    simp only [B', Board.claim, Function.update_apply, hxy, hxa, ite_false]
    cases x <;> simp_all [pos, Cell.idx] <;> omega
  refine punish hg (claimC (by omega))
    ⟨6, true, disjoint_freeCells_avoiderCells _, hev, htail, by simp, ?_⟩
  rw [hlB, hlW]
  exact fwin_fresh _ _ (Finset.mem_erase.2 ⟨fun e => hys (by rw [e]; rfl), hl⟩)
    fun e => hya (by rw [e]; rfl)

/-- A universal gadget after the enforcer's `a` and the avoider's `s`: the enforcer claims the
literal cell of the value `p` that keeps the formula false. -/
private theorem bad_A_all (hg : g < 2 * n) (ho : g % 2 = 1) (hl : vals.length = g) (p : Bool)
    (hF : Bad n ms (pos (g + 1) .fresh (vals ++ [p]))) : Bad n ms (pos g .A vals) := by
  refine move (x := .lit g p) (by free) fun y hy hyx => ?_
  by_cases h₁ : y = .lit g (!p)
  · subst h₁
    exact Bad.congr (by agree hg ho hl) hF
  · have hyT : y ∈ tail n (g + 1) := by beyond y hy hyx h₁ ho hg
    exact bad_of_tail (by omega) (by cells hg) hyT (by simp [Board.claim])

/-- An existential gadget after the enforcer's `a` and the avoider's `s`: the enforcer claims `c`,
and then the literal cell that the avoider leaves, or the true one if the avoider claims `b`. -/
private theorem bad_A_ex (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g)
    (hF : ∀ v, Bad n ms (pos (g + 1) .fresh (vals ++ [v]))) : Bad n ms (pos g .A vals) := by
  refine move (x := .c g) (by free) fun y hy hyx => ?_
  by_cases h₁ : ∃ q, y = .lit g q
  · obtain ⟨q, rfl⟩ := h₁
    refine move (x := .lit g (!q)) (by free) fun z hz hzx => ?_
    by_cases h₂ : z = .b g
    · subst h₂
      exact Bad.congr (by agree hg he hl) (hF (!q))
    · have hzT : z ∈ tail n (g + 1) := by beyond z hz hzx h₂ he hg
      exact bad_of_tail (by omega) (by cells hg) hzT (by simp [Board.claim])
  by_cases h₃ : y = .b g
  · subst h₃
    refine move (x := .lit g true) (by free) fun z hz hzx => ?_
    by_cases h₄ : z = .lit g false
    · subst h₄
      exact Bad.congr (by agree hg he hl) (hF true)
    · have hzT : z ∈ tail n (g + 1) := by beyond z hz hzx h₄ he hg
      exact bad_of_tail (by omega) (by cells hg) hzT (by simp [Board.claim])
  · push Not at h₁
    have hyT : y ∈ tail n (g + 1) := by beyond y hy hyx h₁ h₃ he hg
    exact bad_of_tail (by omega) (by cells hg) hyT (by simp [Board.claim])

/-- A fresh gadget at `g < 2 * n`: the enforcer claims `a`. -/
private theorem bad_step (hg : g < 2 * n) (hl : vals.length = g) (hw : ¬ Win n ms vals)
    (ih : ∀ v, ¬ Win n ms (vals ++ [v]) → Bad n ms (pos (g + 1) .fresh (vals ++ [v]))) :
    Bad n ms (pos g .fresh vals) := by
  refine move (x := .a g) (by free) fun y hy hya => ?_
  by_cases hys : y = .s g
  · subst hys
    refine Bad.congr (B := pos g .A vals) (by agree hg hl) ?_
    rcases Nat.mod_two_eq_zero_or_one g with he | ho
    · exact bad_A_ex hg he hl fun v => ih v (Win.not_ex hw (by omega) (by omega) v)
    · obtain ⟨p, hp⟩ := Win.not_all hw (by omega) (by omega)
      exact bad_A_all hg ho hl p (ih p hp)
  by_cases hyT : y ∈ tail n (g + 1)
  · exact bad_of_tail (by omega) (by cells hg) hyT (by simp [Board.claim])
  · exact dev_local hg hy hya hys hyT

/-- **Intended play**: the enforcer wins every fresh gadget position whose values make the
satisfier lose the formula game. -/
private theorem bad_of_not_win {g : ℕ} (hg : g ≤ 2 * n) {vals : List Bool}
    (hl : vals.length = g) (hw : ¬ Win n ms vals) : Bad n ms (pos g .fresh vals) := by
  induction h : 2 * n - g generalizing g vals with
  | zero =>
    obtain rfl : g = 2 * n := by omega
    exact bad_last hl hw
  | succ k ih =>
    exact bad_step (by omega) hl hw fun v hv => ih (by omega) (by simp [hl]) hv (by omega)

/-- **The enforcer's strategy**: if the satisfier loses the formula game, the gadget game is a win
for the enforcer, with the enforcer to move first. -/
theorem enforcerWinsAt_of_not_win (hw : ¬ Win n ms []) :
    EnforcerWinsAt (sets n ms) .enforcer (cells n).toFinset ∅ := by
  have h := bad_of_not_win (Nat.zero_le _) rfl hw
  rw [Bad, free_pos_zero, held_pos_zero] at h
  refine h ?_
  rw [← free_pos_zero, free_fresh]
  exact even_card_tail 0

end Cslib.Complexity.AvoiderEnforcerReduction
