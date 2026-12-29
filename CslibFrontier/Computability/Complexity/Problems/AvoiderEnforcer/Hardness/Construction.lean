/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.QBF.Normalize
public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions

/-!
# An adaptation of the Gledel–Oijid construction

From a quantified formula `∃ x₀ ∀ x₁ … ∃ x₂ₙ₋₂ ∀ x₂ₙ₋₁ ψ` with `ψ` in conjunctive normal form,
this module builds an avoider-enforcer game that the avoider wins, with the enforcer moving first,
exactly when the formula is true. The variable `xᵢ` is at *position* `i`; a clause is given by a
bit mask (`Cslib.Complexity.NCL.QBF.Source.masks`).

The construction is an adaptation of the gadget reduction in the proof of [Gledel and Oijid,
Theorem 2][GledelOijid2023]. There, the avoider moves first, the formula has a universal
quantifier first and its matrix is in 3-CNF, and the board has ten cells and eight avoider sets for
each of the `n` rounds, `10n` cells in all. Here the enforcer moves first, the formula has an
existential quantifier first and its matrix may be any CNF, and an end gadget of two more cells
closes the chain, for `10n + 2` cells.

The board is a chain of gadgets at the positions `0, …, 2n`, one for each variable and an end
gadget. Each gadget has an *in-cell* `s i` and an *interior cell* `a i`,
and its *out-cell* is the in-cell `s (i + 1)` of the next gadget.
* At an even position `i` (an existential variable) is an *existential* gadget, with two more
  interior cells `b i` and `c i`, the *literal cells* `lit i true` (of `xᵢ`) and `lit i false` (of
  `¬xᵢ`), and the avoider sets `{s i, a i, b i, ℓ}`, `{b i, c i, s (i + 1), ℓ}` for both literal
  cells `ℓ`, and `{b i, s (i + 1), lit i true, lit i false}`. Its *clause cell* is `b i`.
* At an odd position `i` (a universal variable) is a *universal* gadget, with the literal cells
  and the avoider sets `{s i, a i, s (i + 1), ℓ}` for both literal cells `ℓ`, and
  `{s (i + 1), lit i true, lit i false}`. Its clause cell is `s (i + 1)`.
* At the position `2n` is the *end* gadget, with the avoider set `{s (2n), a (2n)}`.
* Every clause has the avoider set of its literal cells and their clause cells.
When the avoider claims a literal cell, the literal is false; when the enforcer claims it, it is
true.
-/

public section

namespace Cslib.Complexity.AvoiderEnforcerReduction

open GameTheory.Positional

/-- The cells of the board. -/
inductive Cell
  /-- The in-cell of the gadget at position `i`. -/
  | s (i : ℕ)
  /-- The interior cell of the gadget at position `i`. -/
  | a (i : ℕ)
  /-- The clause cell of the existential gadget at position `i`. -/
  | b (i : ℕ)
  /-- The third interior cell of the existential gadget at position `i`. -/
  | c (i : ℕ)
  /-- The literal cell of `xᵢ` (`p = true`) or `¬xᵢ` (`p = false`). -/
  | lit (i : ℕ) (p : Bool)
  deriving DecidableEq

variable {n : ℕ}

/-- The cells of the board for a formula with `n` rounds. -/
@[expose] def cells (n : ℕ) : List Cell :=
  (List.range (2 * n + 1)).flatMap (fun i => [.s i, .a i]) ++
    (List.range (2 * n)).flatMap fun i =>
      (if i % 2 = 0 then [.b i, .c i] else []) ++ [.lit i true, .lit i false]

theorem mem_cells {x : Cell} : x ∈ cells n ↔ match x with
    | .s i | .a i => i ≤ 2 * n
    | .b i | .c i => i < 2 * n ∧ i % 2 = 0
    | .lit i _ => i < 2 * n := by
  cases x <;> simp [cells]
  grind

/-- The clause cell of the gadget at position `i`. -/
@[expose] def clauseCell (i : ℕ) : Cell := if i % 2 = 0 then .b i else .s (i + 1)

/-- Whether the clause with mask `m` contains the literal `xᵢ` (`p = true`) or `¬xᵢ`
(`p = false`), for a variable of the formula, at a position `i < 2n`: the masks list the literals
innermost variable first. -/
@[expose] def Occurs (n : ℕ) (m : List Bool) (i : ℕ) (p : Bool) : Bool :=
  decide (i < 2 * n) && m.getD (2 * (2 * n - 1 - i) + if p then 0 else 1) false

/-- The kind of the gadget at position `i`: the quantifier of its variable. -/
@[expose] def kind (i : ℕ) : NCL.QBF.Quantifier := if i % 2 = 0 then .ex else .all

/-- The cells of a gadget, seen locally: the in-cell `s`, the interior cells `a`, `b` and `c`,
the literal cells `x` and `X`, and the out-cell `t`. -/
inductive LCell
  | s | a | b | c | x | X | t
  deriving DecidableEq

/-- The gadget at position `i`, placed on the board. -/
@[expose] def emb (i : ℕ) : LCell → Cell
  | .s => .s i
  | .a => .a i
  | .b => .b i
  | .c => .c i
  | .x => .lit i true
  | .X => .lit i false
  | .t => .s (i + 1)

open LCell in
/-- The avoider sets of a gadget, seen locally. -/
@[expose] def lsets : NCL.QBF.Quantifier → List (List LCell)
  | .ex => [[s, a, b, x], [s, a, b, X], [b, c, t, x], [b, c, t, X], [b, t, x, X]]
  | .all => [[s, a, t, x], [s, a, t, X], [t, x, X]]

/-- The avoider sets of the gadget at position `i < 2n`: its local sets, placed on the board. -/
@[expose] def gadgetSets (i : ℕ) : List (List Cell) := (lsets (kind i)).map (List.map (emb i))

/-- The avoider set of the clause with mask `m`. -/
@[expose] def clauseSet (n : ℕ) (m : List Bool) : List Cell :=
  (List.range (2 * n)).flatMap fun i =>
    [true, false].flatMap fun p => if Occurs n m i p then [.lit i p, clauseCell i] else []

/-- The avoider sets for a formula with `n` rounds and clause masks `ms`. -/
@[expose] def setList (n : ℕ) (ms : List (List Bool)) : List (List Cell) :=
  (List.range (2 * n)).flatMap gadgetSets ++ [[.s (2 * n), .a (2 * n)]] ++ ms.map (clauseSet n)

/-- The avoider sets, as sets. -/
@[expose] def sets (n : ℕ) (ms : List (List Bool)) : Fin (setList n ms).length → Finset Cell :=
  fun j => (setList n ms)[j].toFinset

variable {ms : List (List Bool)}

theorem mem_clauseSet {m : List Bool} {x : Cell} :
    x ∈ clauseSet n m ↔ ∃ i < 2 * n, ∃ p, Occurs n m i p ∧ (x = .lit i p ∨ x = clauseCell i) := by
  simp only [clauseSet, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p, hp, hx⟩
    split_ifs at hx with h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨p, h, hx⟩
  · rintro ⟨p, h, hx⟩
    exact ⟨p, by cases p <;> simp, by simp [h, hx]⟩

theorem mem_setList {S : List Cell} : S ∈ setList n ms ↔
    (∃ i < 2 * n, S ∈ gadgetSets i) ∨ S = [.s (2 * n), .a (2 * n)] ∨
      ∃ m ∈ ms, S = clauseSet n m := by
  simp [setList, eq_comm]

theorem forall_sets {P : Finset Cell → Prop} :
    (∀ j, P (sets n ms j)) ↔ ∀ S ∈ setList n ms, P S.toFinset := by
  simp only [sets, List.forall_mem_iff_getElem]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h j => h j j.isLt⟩

theorem exists_sets {P : Finset Cell → Prop} :
    (∃ j, P (sets n ms j)) ↔ ∃ S ∈ setList n ms, P S.toFinset := by
  rw [← not_iff_not]
  push Not
  exact forall_sets (P := fun S => ¬ P S)

/-! ### The avoider sets through a cell -/

/-- Every avoider set through an interior cell `a i` contains the in-cell `s i` and, below the
end gadget, a literal cell of `xᵢ`. -/
theorem of_a_mem {i : ℕ} {S : List Cell} (hS : S ∈ setList n ms) (h : .a i ∈ S) :
    .s i ∈ S ∧ (i < 2 * n → ∃ p, .lit i p ∈ S) := by
  rcases mem_setList.1 hS with ⟨j, hj, hS⟩ | rfl | ⟨m, -, rfl⟩
  · simp only [gadgetSets, kind] at hS
    split_ifs at hS <;> simp only [lsets, emb, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hS <;>
      rcases hS with rfl | rfl | rfl | rfl | rfl <;> grind
  · simp_all
  · obtain ⟨_, _, _, _, h | h⟩ := mem_clauseSet.1 h <;> simp [clauseCell] at h
    split_ifs at h

/-- Every avoider set through the cell `c i` contains `b i`, the out-cell `s (i + 1)` and a
literal cell of `xᵢ`. -/
theorem of_c_mem {i : ℕ} {S : List Cell} (hS : S ∈ setList n ms) (h : .c i ∈ S) :
    .b i ∈ S ∧ .s (i + 1) ∈ S ∧ ∃ p, .lit i p ∈ S := by
  rcases mem_setList.1 hS with ⟨j, hj, hS⟩ | rfl | ⟨m, -, rfl⟩
  · simp only [gadgetSets, kind] at hS
    split_ifs at hS <;> simp only [lsets, emb, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hS <;>
      rcases hS with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · simp_all
  · obtain ⟨_, _, _, _, h | h⟩ := mem_clauseSet.1 h <;> simp [clauseCell] at h
    split_ifs at h

/-- Every avoider set through a literal cell of `xᵢ` contains the clause cell of position `i`. -/
theorem of_lit_mem {i : ℕ} {p : Bool} {S : List Cell} (hS : S ∈ setList n ms)
    (h : .lit i p ∈ S) : clauseCell i ∈ S := by
  rcases mem_setList.1 hS with ⟨j, hj, hS⟩ | rfl | ⟨m, -, rfl⟩
  · simp only [gadgetSets, kind] at hS
    split_ifs at hS <;> simp only [lsets, emb, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hS <;>
      rcases hS with rfl | rfl | rfl | rfl | rfl <;> grind [clauseCell]
  · simp_all
  · obtain ⟨i', hi', p', hp', h | h⟩ := mem_clauseSet.1 h
    · obtain ⟨rfl, rfl⟩ : i' = i ∧ p' = p := by simpa [eq_comm] using h
      exact mem_clauseSet.2 ⟨i', hi', p', hp', .inr rfl⟩
    · simp only [clauseCell] at h
      split_ifs at h

/-! ### The formula game -/

open NCL.QBF

private theorem length_alternating : ∀ n, (Source.alternating n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [Source.alternating, length_alternating n]; omega

private theorem drop_alternating : ∀ (n i : ℕ), i < 2 * n →
    (Source.alternating n).drop i =
      (if i % 2 = 0 then .ex else .all) :: (Source.alternating n).drop (i + 1)
  | 0, _, h => by omega
  | _ + 1, 0, _ => by simp [Source.alternating]
  | _ + 1, 1, _ => by simp [Source.alternating]
  | n + 1, i + 2, h => by
    have := drop_alternating n i (by omega)
    simp only [Source.alternating, List.drop_succ_cons] at this ⊢
    rw [this]
    simp [Nat.add_mod_right]

/-- The satisfier still wins the formula game after the values `vals` of the outermost
variables. -/
@[expose] def Win (n : ℕ) (ms : List (List Bool)) (vals : List Bool) : Prop :=
  Chain.Truth (Matrix.Satisfies ms) ((Source.alternating n).drop vals.length) vals

/-- At an existential variable, the satisfier has a winning value. -/
theorem Win.ex {vals : List Bool} (h : Win n ms vals) (hl : vals.length < 2 * n)
    (he : vals.length % 2 = 0) : ∃ v, Win n ms (vals ++ [v]) := by
  unfold Win at h ⊢
  rw [drop_alternating n _ hl] at h
  simpa [he, Chain.Truth] using h

/-- At a universal variable, every value keeps the satisfier winning. -/
theorem Win.all {vals : List Bool} (h : Win n ms vals) (hl : vals.length < 2 * n)
    (ho : vals.length % 2 = 1) (v : Bool) : Win n ms (vals ++ [v]) := by
  unfold Win at h ⊢
  rw [drop_alternating n _ hl] at h
  simp only [show vals.length % 2 ≠ 0 by omega, ite_false, Chain.Truth] at h
  simpa using h v

/-- At an existential variable, if the satisfier loses, every value keeps them losing. -/
theorem Win.not_ex {vals : List Bool} (h : ¬ Win n ms vals) (hl : vals.length < 2 * n)
    (he : vals.length % 2 = 0) (v : Bool) : ¬ Win n ms (vals ++ [v]) := by
  unfold Win at h ⊢
  rw [drop_alternating n _ hl] at h
  simp only [he, ite_true, Chain.Truth, not_exists] at h
  simpa using h v

/-- At a universal variable, if the satisfier loses, some value keeps them losing. -/
theorem Win.not_all {vals : List Bool} (h : ¬ Win n ms vals) (hl : vals.length < 2 * n)
    (ho : vals.length % 2 = 1) : ∃ v, ¬ Win n ms (vals ++ [v]) := by
  unfold Win at h ⊢
  rw [drop_alternating n _ hl] at h
  simp only [show vals.length % 2 ≠ 0 by omega, ite_false, Chain.Truth, not_forall] at h
  simpa using h

/-- After all values, winning is satisfying the matrix. -/
theorem win_iff {vals : List Bool} (hl : vals.length = 2 * n) :
    Win n ms vals ↔ Matrix.Satisfies ms vals := by
  unfold Win
  rw [hl, List.drop_of_length_le (by rw [length_alternating])]
  rfl

/-- For a closed formula, membership in `TQBFCNF` is the formula game on the clause masks. -/
theorem mem_TQBFCNF_iff_win (x : PrenexCNF)
    (hc : (Logic.PL.QBF.rounds x.rounds (Logic.PL.QBF.ofCNF x.matrix)).Closed) :
    x ∈ TQBFCNF ↔ Win x.rounds.length (Source.masks x.rounds x.matrix) [] := by
  rw [Win, List.length_nil, List.drop_zero, ← Source.quantifiers,
    Source.truth_iff_eval x.rounds x.matrix hc (fun _ => false)]
  simp [mem_TQBFCNF, TQBF, hc]

private theorem hits_iff (m L : List Bool) :
    Network.hits m L = true ↔ ∃ k, ∃ hk : k < L.length, m.getD k false = true ∧ L[k] = true := by
  induction m generalizing L with
  | nil => cases L <;> simp [Network.hits]
  | cons b m ih =>
    cases L with
    | nil => simp [Network.hits]
    | cons l L =>
      simp only [Network.hits, Bool.or_eq_true, Bool.and_eq_true, ih, List.length_cons]
      constructor
      · rintro (⟨hb, hl⟩ | ⟨k, hk, h1, h2⟩)
        · exact ⟨0, by omega, by simpa using hb, by simpa using hl⟩
        · exact ⟨k + 1, by omega, by simpa using h1, by simpa using h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        cases k with
        | zero => exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
        | succ k => exact Or.inr ⟨k, by omega, by simpa using h1, by simpa using h2⟩

private theorem getElem_literalValues (vals : List Bool) (j : ℕ) (hj : j < vals.length) (δ : ℕ)
    (hδ : δ < 2) (k : ℕ) (hk : k = 2 * (vals.length - 1 - j) + δ) :
    (Chain.literalValues vals)[k]'(by rw [Chain.length_literalValues]; omega) =
      if δ = 0 then vals[j] else !vals[j] := by
  subst hk
  induction vals generalizing j with
  | nil => simp at hj
  | cons v vs ih =>
    have hlen := Chain.length_literalValues vs
    simp only [Chain.literalValues, List.reverse_cons, List.flatMap_append] at hlen ⊢
    cases j with
    | zero =>
      rw [List.getElem_append_right (by simp [hlen])]
      interval_cases δ <;> simp [hlen]
    | succ j =>
      rw [List.getElem_append_left (by simp only [List.length_cons] at hj; simp [hlen]; omega)]
      have := ih j (by simpa using hj)
      simp only [List.length_cons] at this ⊢
      convert this using 2
      all_goals first | omega | simp [Chain.literalValues]

/-- The value of the variable at position `i`, `false` beyond the values given. -/
@[expose] def val (vals : List Bool) (i : ℕ) : Bool := vals.getD i false

@[simp] theorem val_append_singleton (vals : List Bool) (v : Bool) (i : ℕ) :
    val (vals ++ [v]) i = if i < vals.length then val vals i else if i = vals.length then v
      else false := by
  unfold val
  rcases lt_trichotomy i vals.length with h | rfl | h
  · simp [h, List.getElem?_append_left h]
  · simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp [h.ne', h.not_gt]

/-- A clause mask is hit by the values of the variables exactly when the clause contains a literal
that is true for these values. -/
theorem hits_literalValues_iff (m : List Bool) {vals : List Bool} (hv : vals.length = 2 * n) :
    Network.hits m (Chain.literalValues vals) = true ↔
      ∃ i < 2 * n, ∃ p, Occurs n m i p ∧ val vals i = p := by
  rw [hits_iff]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    have hk4 : k < 2 * (2 * n) := by rw [Chain.length_literalValues, hv] at hk; exact hk
    have hget := getElem_literalValues vals (2 * n - 1 - k / 2) (by omega) (k % 2)
      (Nat.mod_lt _ (by omega)) k (by rw [hv]; omega)
    rw [hget] at h2
    refine ⟨2 * n - 1 - k / 2, by omega, k % 2 = 0, ?_, ?_⟩
    · have hidx : 2 * (2 * n - 1 - (2 * n - 1 - k / 2)) +
          (if decide (k % 2 = 0) = true then 0 else 1) = k := by
        by_cases h : k % 2 = 0 <;> simp [h] <;> omega
      unfold Occurs
      rw [hidx, h1, Bool.and_true, decide_eq_true_eq]
      omega
    · rw [val, List.getD_eq_getElem _ _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0 <;> simp_all
  · rintro ⟨i, hi, p, h1, h2⟩
    have hk : 2 * (2 * n - 1 - i) + (if p then 0 else 1) < (Chain.literalValues vals).length := by
      rw [Chain.length_literalValues]; split <;> omega
    simp only [Occurs, Bool.and_eq_true] at h1
    refine ⟨_, hk, h1.2, ?_⟩
    rw [getElem_literalValues vals i (by omega) (if p then 0 else 1) (by split <;> omega) _
      (by rw [hv])]
    rw [val, List.getD_eq_getElem _ _ (by omega)] at h2
    cases p <;> simp_all

/-! ### Positions -/

/-- The state of the gadget at the frontier of intended play, with the enforcer to move: untouched
(`fresh`); after the enforcer's `a` and the avoider's `s` (`A`); in an existential gadget, after
the enforcer's `a` and `c` and the avoider's `s` and `lit i (!v)` (`D v`). The avoider's literal
cell is the false one, so the avoider has chosen the value `xᵢ = v`. -/
inductive St
  /-- No cell of the gadget is claimed. -/
  | fresh
  /-- The enforcer claimed `a` and the avoider `s`. -/
  | A
  /-- The enforcer claimed `a` and `c`, the avoider `s` and the literal cell `lit i (!v)`. -/
  | D (v : Bool)
  deriving DecidableEq

/-- **The position of intended play** before the gadget at position `g` is in the state `st`,
for the values `vals` of the variables before `g`: in every finished gadget, the enforcer holds the
interior cells other than `b` and the true literal cell, and the avoider holds the rest. -/
@[expose] def pos (g : ℕ) (st : St) (vals : List Bool) : Board Role Cell
  | .s i => if i < g ∨ (i = g ∧ st ≠ .fresh) then some .avoider else none
  | .a i => if i < g ∨ (i = g ∧ st ≠ .fresh) then some .enforcer else none
  | .b i => if i < g then some .avoider else none
  | .c i => if i < g ∨ (i = g ∧ st ≠ .fresh ∧ st ≠ .A) then some .enforcer else none
  | .lit i p =>
    if i < g then (if val vals i = p then some .enforcer else some .avoider)
    else if i = g ∧ st = .D (!p) then some .avoider else none

/-- At the start, every cell is free. -/
theorem free_pos_zero : freeCells (cells n).toFinset (pos 0 .fresh []) = (cells n).toFinset := by
  ext x
  cases x <;> simp [mem_freeCells, pos]

theorem held_pos_zero : avoiderCells (cells n).toFinset (pos 0 .fresh []) = ∅ := by
  ext x
  cases x <;> simp [mem_avoiderCells, pos]

/-- At the end of intended play, no cell is free. -/
theorem free_pos_end {vals : List Bool} :
    freeCells (cells n).toFinset (pos (2 * n + 1) .fresh vals) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨hx, hx'⟩ := mem_freeCells.1 hx
  cases x <;> simp only [List.mem_toFinset, mem_cells] at hx <;> simp [pos] at hx' <;> grind

/-- **The final-position criterion**: after intended play with the values `vals` of all
variables, the avoider holds an avoider set exactly when the values do not satisfy the matrix. -/
theorem exists_subset_avoiderCells_iff {vals : List Bool} (hl : vals.length = 2 * n) :
    (∃ S ∈ setList n ms,
      S.toFinset ⊆ avoiderCells (cells n).toFinset (pos (2 * n + 1) .fresh vals)) ↔
      ¬ Matrix.Satisfies ms vals := by
  have hw : ∀ x, x ∈ cells n → pos (2 * n + 1) .fresh vals x = some .enforcer →
      ∀ S : List Cell, x ∈ S →
        ¬ S.toFinset ⊆ avoiderCells (cells n).toFinset (pos (2 * n + 1) .fresh vals) :=
    fun x hx hw S hS h => by simpa [mem_avoiderCells, hw] using h (List.mem_toFinset.2 hS)
  constructor
  · rintro ⟨S, hS, hsub⟩ hsat
    rcases mem_setList.1 hS with ⟨i, hi, hS⟩ | rfl | ⟨m, hm, rfl⟩
    · have ha : Cell.a i ∈ cells n ∧ pos (2 * n + 1) .fresh vals (.a i) = some .enforcer :=
        ⟨by simp [mem_cells]; omega, by simp [pos]; omega⟩
      have hl : Cell.lit i (val vals i) ∈ cells n ∧
          pos (2 * n + 1) .fresh vals (.lit i (val vals i)) = some .enforcer :=
        ⟨mem_cells.2 hi, by simp [pos]; omega⟩
      have hl' : ∀ S : List Cell, Cell.lit i true ∈ S → Cell.lit i false ∈ S →
          ¬ S.toFinset ⊆ avoiderCells (cells n).toFinset (pos (2 * n + 1) .fresh vals) :=
        fun S h₁ h₂ =>
        hw _ hl.1 hl.2 S (by cases val vals i <;> assumption)
      simp only [gadgetSets, kind] at hS
      split_ifs at hS with he <;> simp only [lsets, emb, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hS <;>
        rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hw _ ha.1 ha.2 _ (by simp) hsub
      · exact hw _ ha.1 ha.2 _ (by simp) hsub
      · exact hw (.c i) (by simp [mem_cells]; omega) (by simp [pos]; omega) _ (by simp) hsub
      · exact hw (.c i) (by simp [mem_cells]; omega) (by simp [pos]; omega) _ (by simp) hsub
      · exact hl' _ (by simp) (by simp) hsub
      · exact hw _ ha.1 ha.2 _ (by simp) hsub
      · exact hw _ ha.1 ha.2 _ (by simp) hsub
      · exact hl' _ (by simp) (by simp) hsub
    · exact hw (.a (2 * n)) (mem_cells.2 le_rfl) (by simp [pos]) _ (by simp) hsub
    · have := List.all_eq_true.1 hsat m hm
      obtain ⟨i, hi, p, ho, hp⟩ := (hits_literalValues_iff m hl).1 this
      exact hw (.lit i p) (mem_cells.2 hi) (by simp [pos, hp]; omega) _
        (mem_clauseSet.2 ⟨i, hi, p, ho, .inl rfl⟩) hsub
  · intro hsat
    simp only [Matrix.Satisfies, List.all_eq_true, not_forall] at hsat
    obtain ⟨m, hm, hfalse⟩ := hsat
    refine ⟨clauseSet n m, mem_setList.2 (.inr (.inr ⟨m, hm, rfl⟩)), fun x hx => ?_⟩
    obtain ⟨i, hi, p, ho, rfl | rfl⟩ := mem_clauseSet.1 (List.mem_toFinset.1 hx)
    · have : val vals i ≠ p := fun h =>
        hfalse ((hits_literalValues_iff m hl).2 ⟨i, hi, p, ho, h⟩)
      simp [mem_avoiderCells, mem_cells, hi, pos, this]
      omega
    · simp only [mem_avoiderCells, clauseCell]
      split_ifs <;> simp [mem_cells, pos] <;> omega

end Cslib.Complexity.AvoiderEnforcerReduction
