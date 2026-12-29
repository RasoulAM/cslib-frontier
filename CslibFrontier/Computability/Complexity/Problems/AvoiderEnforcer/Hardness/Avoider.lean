/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Hardness.Construction
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Strategies
import Mathlib.Tactic.ClearExcept

/-!
# The adapted Gledel–Oijid construction: the avoider wins a true formula

If the formula is true, the avoider wins the game of the construction with the enforcer moving
first (`Cslib.Complexity.AvoiderEnforcerReduction.avoiderWinsAt_of_win`).

The avoider plays as intended while the enforcer does, choosing the values of the existential
variables by a winning strategy of the satisfier. The enforcer's other moves are *shenanigans*. A
shenanigan on an in-cell, on the out-cell of the gadget being played, or on a cell `b i`, is no
better for the enforcer than a move on a cell that switch-dominates it
(`AvoiderWinsAt.of_dominated`). Against any other shenanigan, the avoider answers in the leftmost
unfinished gadget and pairs some of its cells. The avoider may then assume that each pair is
already played, holding the one cell while the enforcer holds the other (`AvoiderWinsAt.of_pair`),
because every avoider set through the enforcer's cell contains the avoider's cell or a cell the
enforcer already holds. After these assumptions, the position is either one of intended play, or
the position in which the enforcer first finished the gadget by intended play, then played the same
shenanigan, and the avoider answered on the in-cell of the next gadget. In the second case the
shenanigan is one gadget closer, so a downward induction on the gadgets shows that the avoider can
always assume intended play, which the avoider wins on a true formula.
-/

public section

namespace Cslib.Complexity.AvoiderEnforcerReduction

open GameTheory.Positional

variable {n : ℕ} {ms : List (List Bool)}

/-- The avoider wins with the enforcer to move. -/
private abbrev Good (n : ℕ) (ms : List (List Bool)) (B : Board Role Cell) : Prop :=
  AvoiderWinsAt (sets n ms) .enforcer (freeCells (cells n).toFinset B)
    (avoiderCells (cells n).toFinset B)

private theorem Good.congr {B B' : Board Role Cell} (h : ∀ x ∈ cells n, B x = B' x)
    (hB : Good n ms B) : Good n ms B' := by
  rwa [Good, ← freeCells_congr fun x hx => h x (List.mem_toFinset.1 hx),
    ← avoiderCells_congr fun x hx => h x (List.mem_toFinset.1 hx)]

/-- The avoider answers the enforcer's move `x` by `y`. -/
private theorem reply {B : Board Role Cell} {x y : Cell} (hx : x ∈ freeCells (cells n).toFinset B)
    (hy : y ∈ freeCells (cells n).toFinset B) (hxy : y ≠ x)
    (h : Good n ms ((B.claim x .enforcer).claim y .avoider)) :
    AvoiderWinsAt (sets n ms) .avoider ((freeCells (cells n).toFinset B).erase x)
      (avoiderCells (cells n).toFinset B) := by
  have hxc := (mem_freeCells.1 hx).1
  have hyc := (mem_freeCells.1 hy).1
  rw [Good, freeCells_claim _ y, freeCells_claim _ x, avoiderCells_claim_avoider hyc,
    avoiderCells_claim_enforcer (mem_freeCells.1 hx).2] at h
  exact .avoider y (Finset.mem_erase.2 ⟨hxy, hy⟩) h

/-- The enforcer's move `x` is no better than a move `z` that switch-dominates it. -/
private theorem dominated {B : Board Role Cell} {x z : Cell}
    (hx : x ∈ freeCells (cells n).toFinset B) (hz : z ∈ freeCells (cells n).toFinset B)
    (hzx : ∀ S ∈ setList n ms, z ∈ S → x ∈ S)
    (h : AvoiderWinsAt (sets n ms) .avoider ((freeCells (cells n).toFinset B).erase z)
      (avoiderCells (cells n).toFinset B)) :
    AvoiderWinsAt (sets n ms) .avoider ((freeCells (cells n).toFinset B).erase x)
      (avoiderCells (cells n).toFinset B) :=
  .of_dominated ((forall_sets (P := fun T => z ∈ T → x ∈ T)).2 fun S hS h => List.mem_toFinset.2
    (hzx S hS (List.mem_toFinset.1 h))) hz hx
    (Finset.disjoint_left.1 (disjoint_freeCells_avoiderCells B) hx) h

/-- **The avoider may assume a pair played**, holding `u` while the enforcer holds `v`, if every
avoider set through `v` contains `u` or a cell that the enforcer holds. -/
private theorem pair {B : Board Role Cell} {u v : Cell} (hu : u ∈ freeCells (cells n).toFinset B)
    (hv : v ∈ freeCells (cells n).toFinset B) (huv : u ≠ v)
    (hcrit : ∀ S ∈ setList n ms, v ∈ S → u ∈ S ∨ ∃ y ∈ S, B y = some .enforcer)
    (h : Good n ms ((B.claim u .avoider).claim v .enforcer)) : Good n ms B := by
  have huc := (mem_freeCells.1 hu).1
  have hvc := (mem_freeCells.1 hv).1
  have hvu : (B.claim u .avoider) v = none := by
    simp [Board.claim, huv.symm, (mem_freeCells.1 hv).2]
  rw [Good, freeCells_claim _ v, freeCells_claim _ u, avoiderCells_claim_enforcer hvu,
    avoiderCells_claim_avoider huc] at h
  have hF : freeCells (cells n).toFinset B =
      insert u (insert v (((freeCells (cells n).toFinset B).erase u).erase v)) := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨huv.symm, hv⟩), Finset.insert_erase hu]
  rw [Good, hF]
  refine .of_pair huv (by simp) (by simp) (fun N hN hl =>
    (forall_sets (P := fun T => ¬ T ⊆ insert v N)).2 fun S hS hsub => ?_) h
  have hNB : ∀ y ∈ N, B y ≠ some .enforcer ∧ y ≠ u ∧ y ≠ v := fun y hy => by
    rcases Finset.mem_union.1 (hN hy) with hm | hm
    · refine ⟨by simp [(mem_avoiderCells.1 hm).2], fun e => ?_, fun e => ?_⟩ <;> subst e
      · exact Finset.disjoint_left.1 (disjoint_freeCells_avoiderCells B) hu hm
      · exact Finset.disjoint_left.1 (disjoint_freeCells_avoiderCells B) hv hm
    · simp only [Finset.mem_erase] at hm
      exact ⟨by simp [(mem_freeCells.1 hm.2.2).2], hm.2.1, hm.1⟩
  by_cases hvS : v ∈ S
  · rcases hcrit S hS hvS with huS | ⟨y, hyS, hy⟩
    · rcases Finset.mem_insert.1 (hsub (List.mem_toFinset.2 huS)) with e | e
      · exact huv e
      · exact (hNB u e).2.1 rfl
    · rcases Finset.mem_insert.1 (hsub (List.mem_toFinset.2 hyS)) with e | e
      · subst e
        simp [(mem_freeCells.1 hv).2] at hy
      · exact (hNB y e).1 hy
  · refine (forall_sets (P := fun T => ¬ T ⊆ insert u N)).1 hl S hS fun y hy =>
      Finset.mem_insert_of_mem ?_
    rcases Finset.mem_insert.1 (hsub hy) with e | e
    · exact absurd (e ▸ List.mem_toFinset.1 hy) hvS
    · exact e

/-- **Switching**: holding `c` instead of `ℓ` is no worse for the avoider, if every avoider set
through `c` contains another cell that the enforcer holds. -/
private theorem swap {B : Board Role Cell} {ℓ c : Cell} (hℓ : ℓ ∈ avoiderCells (cells n).toFinset B)
    (hc : B c = some .enforcer) (hcc : c ∈ cells n)
    (hcrit : ∀ S ∈ setList n ms, c ∈ S → ∃ y ∈ S, y ≠ c ∧ (y = ℓ ∨ B y = some .enforcer))
    (h : Good n ms B) : Good n ms ((B.claim ℓ .enforcer).claim c .avoider) := by
  have hℓc : ℓ ≠ c := fun e => by simp_all [mem_avoiderCells]
  have hF : freeCells (cells n).toFinset ((B.claim ℓ .enforcer).claim c .avoider) =
      freeCells (cells n).toFinset B := by
    rw [freeCells_claim _ c, freeCells_claim _ ℓ, Finset.erase_eq_of_notMem,
      Finset.erase_eq_of_notMem] <;> simp_all [mem_freeCells, mem_avoiderCells]
  have hM : avoiderCells (cells n).toFinset ((B.claim ℓ .enforcer).claim c .avoider) =
      (avoiderCells (cells n).toFinset B).erase ℓ ∪ {c} := by
    ext y
    by_cases hy : y = c <;> by_cases hy' : y = ℓ <;>
      simp_all [mem_avoiderCells, Board.claim]
  have hM' : avoiderCells (cells n).toFinset B =
      (avoiderCells (cells n).toFinset B).erase ℓ ∪ {ℓ} := by
    rw [Finset.union_singleton, Finset.insert_erase hℓ]
  rw [Good, hF, hM]
  rw [Good, hM'] at h
  refine .transfer (fun N hN hl => ?_) h
  refine (forall_sets (P := fun T => ¬ T ⊆ N ∪ {c})).2 fun S hS hsub => ?_
  by_cases hcS : c ∈ S
  · obtain ⟨y, hyS, hyc, hy⟩ := hcrit S hS hcS
    have hyN : y ∈ N := by simpa [hyc] using hsub (List.mem_toFinset.2 hyS)
    rcases Finset.mem_union.1 (hN hyN) with hm | hm
    · rcases hy with rfl | hy
      · simp at hm
      · simp [mem_avoiderCells.1 (Finset.mem_of_mem_erase hm)] at hy
    · rcases hy with rfl | hy
      · exact Finset.disjoint_left.1 (disjoint_freeCells_avoiderCells B) hm hℓ
      · simp [(mem_freeCells.1 hm).2] at hy
  · refine (forall_sets (P := fun T => ¬ T ⊆ N ∪ {ℓ})).1 hl S hS fun y hy => ?_
    have := hsub hy
    simp only [Finset.mem_union, Finset.mem_singleton] at this ⊢
    rcases this with h | rfl
    · exact .inl h
    · exact absurd (List.mem_toFinset.1 hy) hcS

/-! ### The enforcer's moves, up to switch domination -/

/-- The enforcer's moves on the cells `s i` and `b i` are no better than moves on cells that
switch-dominate them. -/
private theorem good_pos {g : ℕ} {st : St} {vals : List Bool}
    (hne : (freeCells (cells n).toFinset (pos g st vals)).Nonempty)
    (h : ∀ x ∈ freeCells (cells n).toFinset (pos g st vals), (∀ i, x ≠ .s i) → (∀ i, x ≠ .b i) →
      AvoiderWinsAt (sets n ms) .avoider ((freeCells (cells n).toFinset (pos g st vals)).erase x)
        (avoiderCells (cells n).toFinset (pos g st vals))) :
    Good n ms (pos g st vals) := by
  refine .enforcer hne fun x hx => ?_
  have hx' := mem_freeCells.1 hx
  match x with
  | .s i =>
    have hz : Cell.a i ∈ freeCells (cells n).toFinset (pos g st vals) := by
      have := hx'.2
      simp only [pos, ite_eq_right_iff, reduceCtorEq, imp_false] at this
      have hb : i ≤ 2 * n := by simpa using mem_cells.1 (List.mem_toFinset.1 hx'.1)
      simp [mem_freeCells, mem_cells, hb, pos, this]
    exact dominated hx hz (fun S hS h => (of_a_mem hS h).1)
      (h _ hz (by simp) (by simp))
  | .b i =>
    have hb : i < 2 * n ∧ i % 2 = 0 := by simpa using mem_cells.1 (List.mem_toFinset.1 hx'.1)
    have hgi : g ≤ i := by
      have := hx'.2
      simp only [pos, ite_eq_right_iff, reduceCtorEq, imp_false] at this
      omega
    by_cases hD : ∃ v, st = .D v ∧ i = g
    · obtain ⟨v, rfl, rfl⟩ := hD
      have hz : Cell.lit i v ∈ freeCells (cells n).toFinset (pos i (.D v) vals) := by
        simp [mem_freeCells, mem_cells, hb.1, pos]
      refine dominated hx hz (fun S hS h => ?_) (h _ hz (by simp) (by simp))
      simpa [clauseCell, hb.2] using of_lit_mem hS h
    · have hz : Cell.c i ∈ freeCells (cells n).toFinset (pos g st vals) := by
        simp only [mem_freeCells, List.mem_toFinset, mem_cells, hb, and_self, pos, true_and]
        split_ifs with hc
        · rcases hc with hc | ⟨rfl, h₁, h₂⟩
          · omega
          · cases st <;> simp_all
        · rfl
      exact dominated hx hz (fun S hS h => (of_c_mem hS h).1) (h _ hz (by simp) (by simp))
  | .a i => exact h _ hx (by simp) (by simp)
  | .c i => exact h _ hx (by simp) (by simp)
  | .lit i p => exact h _ hx (by simp) (by simp)

/-! ### Intended positions -/

/-- Two boards agree on every cell, given the listed facts. -/
local macro "agree" hs:(ppSpace colGt ident)* : tactic =>
  `(tactic| (clear * - $hs*; intro y hy; cases y <;> simp only [mem_cells] at hy <;>
    simp_all [pos, Board.claim, Function.update_apply] <;>
    ((try split_ifs) <;> (try simp_all) <;> grind)))

/-- A cell is free. -/
local macro "free" : tactic => `(tactic| (simp_all [mem_freeCells, mem_cells, pos, Board.claim,
  Function.update_apply] <;> grind [pos]))

variable {g : ℕ} {vals : List Bool}

/-- **The enforcer skips a universal gadget**: the avoider answers on its in-cell `s g` and pairs
`{lit g false, s (g + 1)}` and `{a g, lit g true}`. -/
private theorem skip_all (hg : g < 2 * n) (ho : g % 2 = 1) (hl : vals.length = g) {x : Cell}
    (hxn : pos (g + 1) .fresh (vals ++ [false]) x = none)
    (hxs : x ≠ .s (g + 1))
    (h : Good n ms (((pos (g + 1) .fresh (vals ++ [false])).claim x .enforcer).claim
      (.s (g + 1)) .avoider)) :
    Good n ms (((pos g .fresh vals).claim x .enforcer).claim (.s g) .avoider) := by
  refine pair (u := .s (g + 1)) (v := .lit g false) (by free) (by free) (by simp)
    (fun S hS hv => .inl (by simpa [clauseCell, ho] using of_lit_mem hS hv)) ?_
  refine pair (u := .lit g true) (v := .a g) (by free) (by free) (by simp) (fun S hS hv => ?_)
    (Good.congr (by agree hg hl ho hxn hxs) h)
  obtain ⟨p, hp⟩ := (of_a_mem hS hv).2 hg
  cases p
  · exact .inr ⟨_, hp, by simp [Board.claim]⟩
  · exact .inl hp

/-- **The enforcer skips an existential gadget**: the avoider answers on its in-cell `s g` and
pairs `{lit g v, b g}`, `{a g, lit g (!v)}` and `{c g, s (g + 1)}`, for the value `v` of the
satisfier. -/
private theorem skip_ex (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g) (v : Bool)
    {x : Cell} (hxn : pos (g + 1) .fresh (vals ++ [v]) x = none)
    (hxs : x ≠ .s (g + 1))
    (h : Good n ms (((pos (g + 1) .fresh (vals ++ [v])).claim x .enforcer).claim
      (.s (g + 1)) .avoider)) :
    Good n ms (((pos g .fresh vals).claim x .enforcer).claim (.s g) .avoider) := by
  refine pair (u := .b g) (v := .lit g v) (by free) (by free) (by simp)
    (fun S hS hv => .inl (by simpa [clauseCell, he] using of_lit_mem hS hv)) ?_
  refine pair (u := .lit g (!v)) (v := .a g) (by free) (by free) (by simp) (fun S hS hv => ?_) ?_
  · obtain ⟨p, hp⟩ := (of_a_mem hS hv).2 hg
    by_cases hpv : p = v
    · exact .inr ⟨_, hp, by simp [Board.claim, Function.update_apply, hpv]⟩
    · exact .inl (by simpa [show p = !v by cases p <;> cases v <;> simp_all] using hp)
  refine pair (u := .s (g + 1)) (v := .c g) (by free) (by free) (by simp)
    (fun S hS hv => .inl (of_c_mem hS hv).2.1) (Good.congr (by agree he hg hl hxn hxs) h)

/-- **The enforcer claims a literal cell of a fresh universal gadget**: the avoider answers on the
in-cell and pairs `{a g, ℓ'}` for the other literal cell `ℓ'`. -/
private theorem inside_all (hg : g < 2 * n) (ho : g % 2 = 1) (hl : vals.length = g) (p : Bool)
    (h : Good n ms (pos (g + 1) .fresh (vals ++ [p]))) :
    Good n ms (((pos g .fresh vals).claim (.lit g p) .enforcer).claim (.s g) .avoider) := by
  refine pair (u := .lit g (!p)) (v := .a g) (by free) (by free) (by simp) (fun S hS hv => ?_)
    (Good.congr (by agree hg hl ho) h)
  obtain ⟨q, hq⟩ := (of_a_mem hS hv).2 hg
  by_cases hqp : q = p
  · exact .inr ⟨_, hq, by simp [Board.claim, hqp]⟩
  · exact .inl (by simpa [show q = !p by cases q <;> cases p <;> simp_all] using hq)

/-- **Switching** in an existential gadget: the avoider holding `c g` instead of `lit g (!v)`,
while the enforcer holds both literal cells, is no better for the enforcer than intended play with
the value `v`. -/
private theorem enforcer_both (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g) (v : Bool)
    (h : Good n ms (pos (g + 1) .fresh (vals ++ [v]))) :
    Good n ms (((pos (g + 1) .fresh (vals ++ [v])).claim (.lit g (!v)) .enforcer).claim
      (.c g) .avoider) := by
  refine swap (mem_avoiderCells.2 ⟨List.mem_toFinset.2 (mem_cells.2 hg), by simp [pos, hl]⟩)
    (by simp [pos])
    (mem_cells.2 ⟨hg, he⟩) (fun S hS hc => ?_) h
  obtain ⟨q, hq⟩ := (of_c_mem hS hc).2.2
  by_cases hqv : q = v
  · exact ⟨_, hq, by simp, .inr (by simp [pos, hl, hqv])⟩
  · exact ⟨_, hq, by simp, .inl (by cases q <;> cases v <;> simp_all)⟩

/-- **The enforcer claims `c g` in a fresh existential gadget**: the avoider answers on the
in-cell and pairs `{lit g v, b g}` and `{a g, lit g (!v)}`. -/
private theorem inside_c (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g) (v : Bool)
    (h : Good n ms (pos (g + 1) .fresh (vals ++ [v]))) :
    Good n ms (((pos g .fresh vals).claim (.c g) .enforcer).claim (.s g) .avoider) := by
  refine pair (u := .b g) (v := .lit g v) (by free) (by free) (by simp)
    (fun S hS hv => .inl (by simpa [clauseCell, he] using of_lit_mem hS hv)) ?_
  refine pair (u := .lit g (!v)) (v := .a g) (by free) (by free) (by simp) (fun S hS hv => ?_)
    (Good.congr (by agree he hg hl) h)
  obtain ⟨p, hp⟩ := (of_a_mem hS hv).2 hg
  by_cases hpv : p = v
  · exact .inr ⟨_, hp, by simp [Board.claim, Function.update_apply, hpv]⟩
  · exact .inl (by simpa [show p = !v by cases p <;> cases v <;> simp_all] using hp)

/-- **The enforcer claims a literal cell of a fresh existential gadget**: the avoider answers on
the in-cell and pairs `{ℓ', b g}` for the other literal cell `ℓ'`, and `{a g, c g}`. -/
private theorem inside_lit (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g) (v p : Bool)
    (h : Good n ms (pos (g + 1) .fresh (vals ++ [v]))) :
    Good n ms (((pos g .fresh vals).claim (.lit g p) .enforcer).claim (.s g) .avoider) := by
  refine pair (u := .b g) (v := .lit g (!p)) (by free) (by free) (by simp)
    (fun S hS hv => .inl (by simpa [clauseCell, he] using of_lit_mem hS hv)) ?_
  refine pair (u := .c g) (v := .a g) (by free) (by free) (by simp) (fun S hS hv => ?_)
    (Good.congr (by agree he hg hl) (enforcer_both hg he hl v h))
  obtain ⟨q, hq⟩ := (of_a_mem hS hv).2 hg
  exact .inr ⟨_, hq, by by_cases hqp : q = p <;> simp [Board.claim, Function.update_apply, hqp]⟩

/-- The enforcer's moves, up to switch domination: in the gadget at the frontier, or beyond it. -/
private theorem classify {st : St} {x : Cell}
    (hx : x ∈ freeCells (cells n).toFinset (pos g st vals))
    (hs : ∀ i, x ≠ .s i) (hb : ∀ i, x ≠ .b i) :
    x = .a g ∨ x = .c g ∨ (∃ p, x = .lit g p) ∨
      (x ≠ .s (g + 1) ∧ ∀ vals', pos (g + 1) .fresh vals' x = none) := by
  have hx' := (mem_freeCells.1 hx).2
  match x with
  | .s i => exact absurd rfl (hs i)
  | .b i => exact absurd rfl (hb i)
  | .a i | .c i | .lit i p =>
    simp only [pos, ite_eq_right_iff, reduceCtorEq, imp_false, not_or, not_and] at hx'
    by_cases hi : i = g
    · subst hi
      simp
    · right; right; right
      refine ⟨by simp, fun vals' => ?_⟩
      simp only [pos]
      split_ifs <;> grind

/-! ### The induction over the gadgets -/

/-- The avoider answers the enforcer's move `x` in a fresh gadget at `g` on the in-cell `s g`. -/
private abbrev Resp (n : ℕ) (ms : List (List Bool)) (g : ℕ) (vals : List Bool) : Prop :=
  ∀ x ∈ freeCells (cells n).toFinset (pos g .fresh vals), (∀ i, x ≠ .s i) → (∀ i, x ≠ .b i) →
    Good n ms (((pos g .fresh vals).claim x .enforcer).claim (.s g) .avoider)

/-- An existential gadget after the moves `a`, `s`, `c` and `lit g (!v)`, the enforcer moving
first. -/
private theorem good_D (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g) (v : Bool)
    (hF : Good n ms (pos (g + 1) .fresh (vals ++ [v]))) (hR : Resp n ms (g + 1) (vals ++ [v])) :
    Good n ms (pos g (.D v) vals) := by
  refine good_pos ⟨.lit g v, by free⟩ fun x hx hs hb => ?_
  rcases classify hx hs hb with rfl | rfl | ⟨p, rfl⟩ | ⟨hxs, hxn⟩
  · simp [mem_freeCells, pos] at hx
  · simp [mem_freeCells, pos] at hx
  · obtain rfl : p = v := by
      have := (mem_freeCells.1 hx).2
      cases p <;> cases v <;> simp_all [pos]
    exact reply hx (y := .b g) (by free) (by simp) (Good.congr (by agree he hg hl) hF)
  · have hxn' := hxn (vals ++ [v])
    refine reply hx (y := .s (g + 1)) (by free) (Ne.symm hxs) ?_
    refine pair (u := .b g) (v := .lit g v) (by free) (by free) (by simp)
      (fun S hS hv => .inl (by simpa [clauseCell, he] using of_lit_mem hS hv)) ?_
    exact Good.congr (by agree he hg hl hxn')
      (hR x (mem_freeCells.2 ⟨(mem_freeCells.1 hx).1, hxn'⟩) hs hb)

/-- An existential gadget after the enforcer's `a` and the avoider's `s`. -/
private theorem good_A_ex (hg : g < 2 * n) (he : g % 2 = 0) (hl : vals.length = g) (v : Bool)
    (hD : Good n ms (pos g (.D v) vals)) (hF : Good n ms (pos (g + 1) .fresh (vals ++ [v])))
    (hR : Resp n ms (g + 1) (vals ++ [v])) :
    Good n ms (pos g .A vals) := by
  refine good_pos ⟨.c g, by free⟩ fun x hx hs hb => ?_
  rcases classify hx hs hb with rfl | rfl | ⟨p, rfl⟩ | ⟨hxs, hxn⟩
  · simp [mem_freeCells, pos] at hx
  · exact reply hx (y := .lit g (!v)) (by free) (by simp) (Good.congr (by agree he hg hl) hD)
  · refine reply hx (y := .c g) (by free) (by simp) ?_
    refine pair (u := .b g) (v := .lit g (!p)) (by free) (by free) (by simp)
      (fun S hS hv => .inl (by simpa [clauseCell, he] using of_lit_mem hS hv)) ?_
    exact Good.congr (by agree he hg hl) (enforcer_both hg he hl v hF)
  · have hxn' := hxn (vals ++ [v])
    refine reply hx (y := .s (g + 1)) (by free) (Ne.symm hxs) ?_
    refine pair (u := .b g) (v := .lit g v) (by free) (by free) (by simp)
      (fun S hS hv => .inl (by simpa [clauseCell, he] using of_lit_mem hS hv)) ?_
    refine pair (u := .lit g (!v)) (v := .c g) (by free) (by free) (by simp)
      (fun S hS hv => ?_) ?_
    · obtain ⟨q, hq⟩ := (of_c_mem hS hv).2.2
      by_cases hqv : q = v
      · exact .inr ⟨_, hq, by simp [Board.claim, Function.update_apply, hqv]⟩
      · exact .inl (by simpa [show q = !v by cases q <;> cases v <;> simp_all] using hq)
    exact Good.congr (by agree he hg hl hxn')
      (hR x (mem_freeCells.2 ⟨(mem_freeCells.1 hx).1, hxn'⟩) hs hb)

/-- A universal gadget after the enforcer's `a` and the avoider's `s`. -/
private theorem good_A_all (hg : g < 2 * n) (ho : g % 2 = 1) (hl : vals.length = g)
    (hF : ∀ p, Good n ms (pos (g + 1) .fresh (vals ++ [p])))
    (hR : Resp n ms (g + 1) (vals ++ [false])) :
    Good n ms (pos g .A vals) := by
  refine good_pos ⟨.lit g true, by free⟩ fun x hx hs hb => ?_
  rcases classify hx hs hb with rfl | rfl | ⟨p, rfl⟩ | ⟨hxs, hxn⟩
  · simp [mem_freeCells, pos] at hx
  · simp [mem_freeCells, mem_cells] at hx
    omega
  · exact reply hx (y := .lit g (!p)) (by free) (by simp) (Good.congr (by agree hg hl ho) (hF p))
  · have hxn' := hxn (vals ++ [false])
    refine reply hx (y := .lit g true) (by free)
      (by rintro rfl; simp [pos] at hxn'; split_ifs at hxn') ?_
    refine pair (u := .s (g + 1)) (v := .lit g false) (by free) (by free) (by simp)
      (fun S hS hv => .inl (by simpa [clauseCell, ho] using of_lit_mem hS hv)) ?_
    exact Good.congr (by agree hg hl ho hxn')
      (hR x (mem_freeCells.2 ⟨(mem_freeCells.1 hx).1, hxn'⟩) hs hb)

/-- The avoider's answer on the in-cell wins a fresh gadget. -/
private theorem good_of_resp (hg : g ≤ 2 * n) (hR : Resp n ms g vals) :
    Good n ms (pos g .fresh vals) :=
  good_pos ⟨.s g, by free⟩ fun x hx hs hb =>
    reply hx (y := .s g) (by free) (hs g).symm (hR x hx hs hb)

/-- At the end of intended play, the avoider holds no set if the values satisfy the matrix. -/
private theorem good_final (hl : vals.length = 2 * n) (hw : Win n ms vals) :
    Good n ms (pos (2 * n + 1) .fresh vals) := by
  refine .done free_pos_end ?_
  have := mt (exists_subset_avoiderCells_iff (ms := ms) hl).1 (not_not.2 ((win_iff hl).1 hw))
  exact (forall_sets (P := fun T => ¬ T ⊆ _)).2 fun S hS h => this ⟨S, hS, h⟩

/-- The avoider's answer on the in-cell of the last gadget. -/
private theorem resp_last (hl : vals.length = 2 * n) (hw : Win n ms vals) :
    Resp n ms (2 * n) vals := by
  intro x hx hs hb
  rcases classify hx hs hb with rfl | rfl | ⟨p, rfl⟩ | ⟨hxs, hxn⟩
  · exact Good.congr (by agree hl) (good_final hl hw)
  · simp [mem_freeCells, mem_cells] at hx
  · simp [mem_freeCells, mem_cells] at hx
  · have := hxn vals
    have hc := (mem_freeCells.1 hx).1
    cases x <;> simp only [List.mem_toFinset, mem_cells] at hc <;> simp [pos] at this <;> grind

/-- The avoider's answer on the in-cell of the gadget at `g < 2 * n`, given intended play from the
next gadget on. -/
private theorem resp_step (hg : g < 2 * n) (hl : vals.length = g) (hw : Win n ms vals)
    (ih : ∀ v, Win n ms (vals ++ [v]) → Resp n ms (g + 1) (vals ++ [v])) :
    Resp n ms g vals := by
  have hF v (h : Win n ms (vals ++ [v])) := good_of_resp (by omega) (ih v h)
  intro x hx hs hb
  rcases Nat.mod_two_eq_zero_or_one g with he | ho
  · obtain ⟨v, hv⟩ := hw.ex (by omega) (by omega)
    have hD := good_D hg he hl v (hF v hv) (ih v hv)
    rcases classify hx hs hb with rfl | rfl | ⟨p, rfl⟩ | ⟨hxs, hxn⟩
    · exact Good.congr (by agree he hg hl) (good_A_ex hg he hl v hD (hF v hv) (ih v hv))
    · exact inside_c hg he hl v (hF v hv)
    · exact inside_lit hg he hl v p (hF v hv)
    · exact skip_ex hg he hl v (hxn _) hxs
        (ih v hv x (mem_freeCells.2 ⟨(mem_freeCells.1 hx).1, hxn _⟩) hs hb)
  · have hv v := hw.all (by omega) (by omega) v
    rcases classify hx hs hb with rfl | rfl | ⟨p, rfl⟩ | ⟨hxs, hxn⟩
    · exact Good.congr (by agree hg hl ho)
        (good_A_all hg ho hl (fun p => hF p (hv p)) (ih false (hv false)))
    · simp [mem_freeCells, mem_cells] at hx
      omega
    · exact inside_all hg ho hl p (hF p (hv p))
    · exact skip_all hg ho hl (hxn _) hxs
        (ih false (hv false) x (mem_freeCells.2 ⟨(mem_freeCells.1 hx).1, hxn _⟩) hs hb)

/-- **Intended play**: the avoider wins every fresh gadget position whose values make the formula
game a win for the satisfier. -/
private theorem resp_of_win {g : ℕ} (hg : g ≤ 2 * n) {vals : List Bool} (hl : vals.length = g)
    (hw : Win n ms vals) : Resp n ms g vals := by
  induction h : 2 * n - g generalizing g vals with
  | zero =>
    obtain rfl : g = 2 * n := by omega
    exact resp_last hl hw
  | succ k ih =>
    exact resp_step (by omega) hl hw fun v hv =>
      ih (by omega) (by simp [hl]) hv (by omega)

/-- **The avoider's strategy**: if the formula game is a win for the satisfier, the gadget game is
a win for the avoider, with the enforcer to move first. -/
theorem avoiderWinsAt_of_win (hw : Win n ms []) :
    AvoiderWinsAt (sets n ms) .enforcer (cells n).toFinset ∅ := by
  have h := good_of_resp (by omega) (resp_of_win (Nat.zero_le _) rfl hw)
  rwa [Good, free_pos_zero, held_pos_zero] at h

end Cslib.Complexity.AvoiderEnforcerReduction
