/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# A linear width-three encoding of a Boolean budget

The carry-save counter folds the comparison into counting. At each bit,
add one when the budget is even, then discard the low bit of the sum and
of the budget. Full adders leave just one low bit and one carry per pair
of inputs. Thus the next column has at most half as many inputs, rounded up.

## Main results

* `Cslib.Complexity.OCT.Counter.sat_formula` characterizes exactly which assignments extend
  to the auxiliary variables. Repeated occurrences count separately.
* `Cslib.Complexity.OCT.Counter.width_formula` and
  `Cslib.Complexity.OCT.Counter.length_formula` bound clause width and formula length.
* `Cslib.Complexity.OCT.Counter.emit_formula` identifies the stream of numerically named
  clauses with the relabeled budget formula, including clause order and repeated literals.

## References

Adapted from SiliconRaven's [OCT/Counter.lean][original] and [OCT/TapeEmit.lean][emitter].

[emitter]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeEmit.lean

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Counter.lean
-/

public section

namespace Cslib.Complexity.OCT.Counter

open Cslib.Logic.PL

universe u

variable {α : Type*} {β : Type*}

/-- Every clause has at most three literals. Unit and empty clauses are allowed. -/
@[expose] def Width3 (F : CNF α) : Prop := ∀ c ∈ F, c.length ≤ 3

/-- Relabeling preserves clause lengths, even for noninjective maps. -/
@[simp] theorem width_rename (f : α → β) (F : CNF α) :
    Width3 (CNF.relabel f F) ↔ Width3 F := by
  simp only [Width3, CNF.relabel, List.forall_mem_map, Clause.length_relabel]

/-- Input names and a disjoint interval of fresh wire names. -/
private abbrev Wire (α : Type u) (n : Nat) := α ⊕ Fin n

/-- The counter starts a comparison or processes one binary column with a pending low bit. -/
private inductive Task (α : Type u) where
  /-- Compare the number of true inputs against the budget. -/
  | start (xs : List α) (k : Nat)
  /-- Process the remaining inputs with accumulated carries and a low bit. -/
  | column (xs ys : List α) (r : α) (k : Nat)

/-- The residual budget invariant for an initial input or a partially processed column. -/
private def Task.holds (t : Task α) (a : α → Bool) : Prop :=
  match t with
  | .start xs k => xs.countP a ≤ k
  | .column xs ys r k => xs.countP a + (a r).toNat + 2 * ys.countP a ≤ 2 * k + 1

/-- Each pair releases 28 slots, of which 20 cover the carry and five
cover its gates. The column overhead handles an unmatched last input. -/
private def Task.reserve : Task α → Nat
  | .start xs _ => 20 * xs.length
  | .column xs ys _ _ => 14 * xs.length + 20 * ys.length + 8

/-- The three invariants of the compiler for a fixed pool of fresh names. -/
private structure Correct (t : Task α) {n : Nat} (F : CNF (Wire α n)) : Prop where
  /-- Each clause has at most three literals. -/
  width : Width3 F
  /-- At most five clauses per available wire on average. -/
  size : F.length ≤ 5 * n
  /-- Each satisfying input extends to the pool, and conversely. -/
  spec : ∀ a, (∃ b, CNF.eval (Sum.elim a b) F = true) ↔ t.holds a

/-- Place the gadget's fresh wires first and the remaining wires after them.
Reindex individual wire names, leaving the list of clauses in emission order. -/
private def splice {d n m : Nat} (h : d + n = m)
    (F : CNF (Wire α d)) (G : CNF (Wire (Wire α d) n)) : CNF (Wire α m) :=
  let f : Wire α d → Wire α m := Sum.elim Sum.inl (Sum.inr ∘ Fin.cast h ∘ Fin.castAdd n)
  let g : Wire (Wire α d) n → Wire α m := Sum.elim f (Sum.inr ∘ Fin.cast h ∘ Fin.natAdd d)
  CNF.relabel f F ++ CNF.relabel g G

/-- A local gadget realizes one transition, with only its own fresh bits quantified. -/
private def Step {d : Nat} (t : Task α) (F : CNF (Wire α d)) (q : Task (Wire α d)) : Prop :=
  ∀ a, (∃ b, CNF.eval (Sum.elim a b) F = true ∧ q.holds (Sum.elim a b)) ↔ t.holds a

private theorem splice_correct {d n m : Nat} {t : Task α} {q : Task (Wire α d)}
    (h : d + n = m) {F : CNF (Wire α d)} {G : CNF (Wire (Wire α d) n)}
    (hw : Width3 F) (hs : F.length ≤ 5 * d) (tail : Correct q G)
    (hq : Step t F q) :
    Correct t (splice h F G) := by
  subst m
  let f : Wire α d → Wire α (d + n) := Sum.elim Sum.inl (Sum.inr ∘ Fin.castAdd n)
  let g : Wire (Wire α d) n → Wire α (d + n) := Sum.elim f (Sum.inr ∘ Fin.natAdd d)
  change Correct t (CNF.relabel f F ++ CNF.relabel g G)
  constructor
  · exact List.forall_mem_append.mpr
      ⟨(width_rename _ _).mpr hw, (width_rename _ _).mpr tail.width⟩
  · simp only [List.length_append, CNF.relabel, List.length_map]
    have := tail.size
    omega
  · intro a
    have hf (b : Fin (d + n) → Bool) :
        Sum.elim a b ∘ f = Sum.elim a (b ∘ Fin.castAdd n) := by
      funext i
      cases i <;> rfl
    have hg (b : Fin (d + n) → Bool) :
        Sum.elim a b ∘ g = Sum.elim (Sum.elim a (b ∘ Fin.castAdd n)) (b ∘ Fin.natAdd d) := by
      funext i
      cases i with
      | inl x => exact congrFun (hf b) x
      | inr x => rfl
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, hf, hg]
    rw [← hq]
    constructor
    · rintro ⟨b, h₁, h₂⟩
      exact ⟨_, h₁, (tail.spec _).1 ⟨_, h₂⟩⟩
    · rintro ⟨b, h₁, h₂⟩
      obtain ⟨c, hc⟩ := (tail.spec _).2 h₂
      let t : Fin (d + n) → Bool := Fin.addCases b c
      have hb : t ∘ Fin.castAdd n = b := by funext i; simp [t]
      have ht : t ∘ Fin.natAdd d = c := by funext i; simp [t]
      exact ⟨t, by rw [hb, ht]; exact ⟨h₁, hc⟩⟩

/-- Four clauses, one for each pair of input values, enforce the output of a binary gate. -/
@[expose] def gate (x y z : α) (op : Bool → Bool → Bool) : CNF α :=
  [[(x, true), (y, true), (z, op false false)],
   [(x, true), (y, false), (z, op false true)],
   [(x, false), (y, true), (z, op true false)],
   [(x, false), (y, false), (z, op true true)]]

/-- The gate imposes precisely its truth table, even when input names coincide. -/
private theorem sat_gate (x y z : α) (op : Bool → Bool → Bool) (a : α → Bool) :
    CNF.eval a (gate x y z op) = true ↔ a z = op (a x) (a y) := by
  simp only [CNF.eval_eq_true_iff, Clause.eval_eq_true_iff, gate, List.forall_mem_cons]
  cases hx : a x <;> cases hy : a y <;> simp [hx, hy]

/-- Sum three bits with fresh wires 3 and 4 as the low bit and carry. -/
private def fullAdder (x y r : α) : CNF (Wire α 5) :=
  gate (.inl x) (.inl y) (.inr 0) Bool.xor ++
  gate (.inl x) (.inl y) (.inr 1) Bool.and ++
  gate (.inr 0) (.inl r) (.inr 2) Bool.and ++
  gate (.inr 0) (.inl r) (.inr 3) Bool.xor ++
  gate (.inr 1) (.inr 2) (.inr 4) Bool.or

/-- The low bit and twice the carry represent the sum of the three input bits. -/
private theorem fullAdder_spec (x y r : α) (a : α → Bool) (p : Nat → Prop) :
    (∃ b, CNF.eval (Sum.elim a b) (fullAdder x y r) = true ∧ p ((b 3).toNat + 2 * (b 4).toNat)) ↔
    p ((a x).toNat + (a y).toNat + (a r).toNat) := by
  let t := a x ^^ a y
  let s := t ^^ a r
  let c := (a x && a y) || (t && a r)
  have he : s.toNat + 2 * c.toNat = (a x).toNat + (a y).toNat + (a r).toNat := by
    unfold s c t
    cases a x <;> cases a y <;> cases a r <;> rfl
  simp only [fullAdder, CNF.eval_append, Bool.and_eq_true, sat_gate, Sum.elim_inl, Sum.elim_inr]
  rw [← he]
  constructor
  · rintro ⟨b, ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, hp⟩
    rw [h₃, h₄, h₂, h₁, h₀] at hp
    exact hp
  · intro hp
    let b : Fin 5 → Bool := fun i =>
      match i.val with
      | 0 => t
      | 1 => a x && a y
      | 2 => t && a r
      | 3 => s
      | _ => c
    exact ⟨b, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hp⟩

/-- Compile by decreasing the wire reserve, splitting off fresh intervals at gates. -/
private def compile {α : Type*} (t : Task α) (n : Nat) (hn : t.reserve ≤ n) :
    CNF (Wire α n) :=
  match t with
  | .start [] _ => []
  | .start [x] 0 => [[(.inl x, false)]]
  | .start [_] (_ + 1) => []
  | .start (x :: y :: xs) k =>
    let next : Task (Wire α 1) := .column ((x :: y :: xs).map .inl) [] (.inr 0) (k / 2)
    have hr : next.reserve + 1 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    splice (Nat.add_sub_of_le (by omega)) [[(.inr 0, decide (k % 2 = 0))]]
      (compile next (n - 1) (by omega))
  | .column [] ys _ k => compile (.start ys k) n (by simp [Task.reserve] at hn ⊢; omega)
  | .column [x] ys r k =>
    let next : Task (Wire α 1) := .start (.inr 0 :: ys.map .inl) k
    have hr : next.reserve + 1 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    splice (Nat.add_sub_of_le (by omega)) (gate (.inl x) (.inl r) (.inr 0) Bool.and)
      (compile next (n - 1) (by omega))
  | .column (x :: y :: xs) ys r k =>
    let next : Task (Wire α 5) := .column (xs.map .inl) (.inr 4 :: ys.map .inl) (.inr 3) k
    have hr : next.reserve + 5 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    splice (Nat.add_sub_of_le (by omega)) (fullAdder x y r) (compile next (n - 5) (by omega))
termination_by t.reserve
decreasing_by
  all_goals simp [Task.reserve]
  all_goals omega

-- The low bit inserted at the start rounds the budget test down to the next column.
private theorem start_step (inputs : List α) (k : Nat) :
    Step (.start inputs k) (d := 1) [[(.inr 0, decide (k % 2 = 0))]]
      (.column (inputs.map .inl) [] (.inr 0) (k / 2)) := by
  let v := decide (k % 2 = 0)
  intro a
  simp only [Task.holds, List.countP_map, Function.comp_def]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hv : inputs.countP a + v.toNat ≤ 2 * (k / 2) + 1 ↔ inputs.countP a ≤ k := by
    by_cases h : k % 2 = 0 <;> simp [v, h] <;> omega
  rw [← hv]
  simp only [CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, Clause.eval_nil,
    Bool.or_false, CNF.eval_nil, Bool.and_true, Bool.beq_to_eq, Sum.elim_inr, List.countP_nil,
    Nat.mul_zero, Nat.add_zero]
  constructor
  · rintro ⟨b, hb, h⟩
    rwa [hb] at h
  · exact fun h => ⟨fun _ => v, rfl, h⟩

-- An unmatched input and the pending bit contribute a single carry.
private theorem single_step (x : α) (ys : List α) (r : α) (k : Nat) :
    Step (.column [x] ys r k) (d := 1) (gate (.inl x) (.inl r) (.inr 0) Bool.and)
      (.start (.inr 0 :: ys.map .inl) k) := by
  intro a
  simp only [Task.holds, sat_gate, List.countP_cons, ← cond_eq_ite,
    List.countP_map, Function.comp_def]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have ha : ys.countP a + (a x && a r).toNat ≤ k ↔
      [].countP a + (a x).toNat + (a r).toNat + 2 * ys.countP a ≤ 2 * k + 1 := by
    cases a x <;> cases a r <;> simp <;> omega
  unfold Bool.toNat at ha ⊢
  rw [← ha]
  constructor
  · rintro ⟨b, hb, h⟩
    rwa [hb] at h
  · exact fun h => ⟨fun _ => a x && a r, rfl, h⟩

-- A full adder sends one bit to the next column and keeps the low bit here.
private theorem pair_step (x y : α) (xs ys : List α) (r : α) (k : Nat) :
    Step (.column (x :: y :: xs) ys r k) (fullAdder x y r)
      (.column (xs.map .inl) (.inr 4 :: ys.map .inl) (.inr 3) k) := by
  let next : Task (Wire α 5) := .column (xs.map .inl) (.inr 4 :: ys.map .inl) (.inr 3) k
  intro a
  let p := fun z : Nat => xs.countP a + 2 * ys.countP a + z ≤ 2 * k + 1
  have hu (b : Fin 5 → Bool) : next.holds (Sum.elim a b) ↔
      p ((b 3).toNat + 2 * (b 4).toNat) := by
    simp only [p, next, Task.holds, Bool.toNat, List.countP_cons, ← cond_eq_ite,
      List.countP_map, show Sum.elim a b ∘ Sum.inl = a from rfl]
    simp only [Sum.elim_inr]
    omega
  change (∃ b, CNF.eval (Sum.elim a b) (fullAdder x y r) = true ∧ next.holds (Sum.elim a b)) ↔ _
  simp only [hu, fullAdder_spec]
  simp only [p, Task.holds, List.countP_cons, ← cond_eq_ite, Bool.toNat]
  omega

private theorem compile_correct (t : Task α) (n : Nat) (hn : t.reserve ≤ n) :
    Correct t (compile t n hn) := by
  induction α, t, n, hn using compile.induct <;> rw [compile]
  case case1 => exact ⟨by simp [Width3], by simp, by simp [Task.holds]⟩
  case case2 _ n x h _ =>
    change 20 ≤ n at h
    refine ⟨by simp [Width3], by simp; omega, ?_⟩
    intro a
    cases e : a x <;> simp [Task.holds, e]
  case case3 _ _ x _ _ _ =>
    refine ⟨by simp [Width3], by simp, ?_⟩
    intro a
    cases e : a x <;> simp [Task.holds, e]
  case case4 ih =>
    exact splice_correct _ (by simp [Width3]) (by simp) ih (start_step _ _)
  case case5 _ _ _ r _ _ _ ih =>
    refine ⟨ih.width, ih.size, ?_⟩
    intro a
    rw [ih.spec]
    simp only [Task.holds]
    cases a r <;> simp <;> omega
  case case6 ih =>
    exact splice_correct _ (by simp [Width3, gate]) (by simp [gate]) ih (single_step _ _ _ _)
  case case7 ih =>
    exact splice_correct _ (by simp [fullAdder, Width3, gate]) (by simp [fullAdder, gate])
      ih (pair_step _ _ _ _ _ _)

/-- Compile a Boolean budget. The extra variables form a disjoint pool,
independent of the number of names available to the surrounding formula. -/
def formula (xs : List α) (k : Nat) : CNF (α ⊕ Fin (20 * xs.length)) :=
  compile (.start xs k) (20 * xs.length) (Nat.le_refl _)

/-- Every budget clause has at most three literals. -/
theorem width_formula (xs : List α) (k : Nat) : Width3 (formula xs k) :=
  (compile_correct (.start xs k) (20 * xs.length) (Nat.le_refl _)).width

/-- The counter uses at most one hundred clauses per input occurrence. -/
theorem length_formula (xs : List α) (k : Nat) : (formula xs k).length ≤ 100 * xs.length := by
  exact Nat.le_trans (compile_correct (.start xs k) (20 * xs.length) (Nat.le_refl _)).size
    (by omega)

/-- Existentially quantifying just the extra variables enforces the
budget pointwise in the assignment of the original variables. -/
theorem sat_formula (xs : List α) (k : Nat) (a : α → Bool) :
    (∃ b, CNF.eval (Sum.elim a b) (formula xs k) = true) ↔ xs.countP a ≤ k :=
  (compile_correct (.start xs k) (20 * xs.length) (Nat.le_refl _)).spec a

-- At budget one, a repeated input cannot be set to true.
private example : ¬ ∃ b, CNF.eval (Sum.elim id b) (formula [true, true] 1) = true := by
  rw [sat_formula]
  decide

/-- State of the numerical budget compiler. A pending low bit indicates that a column
is being processed. With no pending bit a new comparison starts on the remaining inputs. -/
structure Cursor where
  /-- Remaining inputs of the current comparison or column. -/
  xs : List ℕ
  /-- Carries accumulated for the next column. -/
  ys : List ℕ
  /-- Wire of the pending low bit, if present. -/
  low : Option ℕ
  /-- Remaining comparison budget. -/
  k : ℕ
  /-- First wire number available to the next gadget. -/
  next : ℕ

/-- Advance one compiler step and emit its clauses in gate order. An empty comparison
continues to emit no clauses. The first new wire is numbered from the cursor. -/
@[expose] def Cursor.tick (s : Cursor) : Cursor × CNF ℕ :=
  let x := s.xs.headD 0
  let y := s.xs.tail.headD 0
  let r := s.low.getD 0
  let o := s.next
  if s.low.isSome then
    if s.xs.isEmpty then (⟨s.ys, [], none, s.k, o⟩, [])
    else if s.xs.tail.isEmpty then
      (⟨o :: s.ys, [], none, s.k, o + 1⟩, gate x r o Bool.and)
    else
      (⟨s.xs.tail.tail, (o + 4) :: s.ys, some (o + 3), s.k, o + 5⟩,
        gate x y o Bool.xor ++ gate x y (o + 1) Bool.and ++
        gate o r (o + 2) Bool.and ++ gate o r (o + 3) Bool.xor ++
        gate (o + 1) (o + 2) (o + 4) Bool.or)
  else
    if s.xs.isEmpty then (s, [])
    else if s.xs.tail.isEmpty then
      (⟨[], [], none, 0, o⟩, if s.k = 0 then [[(x, false)]] else [])
    else
      (⟨s.xs, [], some o, s.k / 2, o + 1⟩, [[(o, decide (s.k % 2 = 0))]])

/-- Concatenate the clauses emitted in the first twenty steps per input occurrence. -/
@[expose] def emit (xs : List ℕ) (k o : ℕ) : CNF ℕ :=
  chunks (20 * xs.length) ⟨xs, [], none, k, o⟩
where
  /-- Clauses emitted from an arbitrary intermediate cursor in a bounded prefix. -/
  chunks (i : ℕ) (s : Cursor) : CNF ℕ :=
    (List.range i).flatMap fun j => (((fun r : Cursor => r.tick.1)^[j] s).tick).2

private theorem stream_succ (i : ℕ) (s : Cursor) :
    emit.chunks (i + 1) s = s.tick.2 ++ emit.chunks i s.tick.1 := by
  simp only [emit.chunks, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    Function.iterate_succ_apply, Function.iterate_zero_apply]

private theorem stream_empty (i k o : ℕ) : emit.chunks i ⟨[], [], none, k, o⟩ = [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stream_succ]
    exact ih

private def wireName {n : ℕ} (a : α → ℕ) (o : ℕ) : Wire α n → ℕ :=
  Sum.elim a (fun j => o + j.val)

private theorem relabel_splice {d n m : ℕ} (h : d + n = m)
    (a : α → ℕ) (o : ℕ) (F : CNF (Wire α d)) (G : CNF (Wire (Wire α d) n)) :
    CNF.relabel (wireName a o) (splice h F G) =
      CNF.relabel (wireName a o) F ++ CNF.relabel (wireName (wireName a o) (o + d)) G := by
  subst m
  unfold splice
  change List.map _ (_ ++ _) = _
  rw [List.map_append]
  apply congrArg₂ (· ++ ·)
  · refine (CNF.relabel_comp F _ _).trans ?_
    apply congrArg (fun f => CNF.relabel f F)
    funext i
    cases i <;> rfl
  · refine (CNF.relabel_comp G _ _).trans ?_
    apply congrArg (fun f => CNF.relabel f G)
    funext i
    rcases i with (_ | _) | j
    · rfl
    · rfl
    · simp [wireName, Nat.add_assoc]

private def Task.cursor (a : α → ℕ) (o : ℕ) : Task α → Cursor
  | .start xs k => ⟨xs.map a, [], none, k, o⟩
  | .column xs ys r k => ⟨xs.map a, ys.map a, some (a r), k, o⟩

private theorem stream_compile (i : ℕ) (a : α → ℕ) (o : ℕ) (t : Task α)
    (n : ℕ) (hn : t.reserve ≤ n) (hi : t.reserve ≤ i) :
    emit.chunks i (t.cursor a o) = CNF.relabel (wireName a o) (compile t n hn) := by
  induction i generalizing α a o t n with
  | zero =>
    cases t with
    | column => simp [Task.reserve] at hi
    | start xs k =>
      cases xs with
      | nil =>
        rw [compile]
        rfl
      | cons => simp [Task.reserve] at hi
  | succ i ih =>
    rcases t with ⟨xs, k⟩ | ⟨xs, ys, r, k⟩
    · rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
      · rw [compile]
        exact stream_empty _ _ _
      · cases k <;> rw [compile, stream_succ] <;>
          simp [Task.cursor, Cursor.tick, stream_empty, CNF.relabel, Clause.relabel, wireName]
      · rw [compile, relabel_splice, ← ih, stream_succ]
        · simp only [Task.cursor, List.map_cons, List.map_map, Function.comp_def]
          rfl
        · simp [Task.reserve] at hi ⊢
          omega
    · rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
      · rw [compile, ← ih, stream_succ]
        · rfl
        · simp [Task.reserve] at hi ⊢
          omega
      · rw [compile, relabel_splice, ← ih, stream_succ]
        · simp only [Task.cursor, List.map_cons, List.map_map, Function.comp_def]
          rfl
        · simp [Task.reserve] at hi ⊢
          omega
      · rw [compile, relabel_splice, ← ih, stream_succ]
        · simp only [Task.cursor, List.map_cons, List.map_map, Function.comp_def]
          rfl
        · simp [Task.reserve] at hi ⊢
          omega

/-- The bounded numerical emitter produces the budget clauses in order, starting auxiliary
wire numbers at the chosen offset. The list identity needs no disjointness or injectivity. -/
theorem emit_formula (xs : List α) (k o : ℕ) (a : α → ℕ) :
    emit (xs.map a) k o = CNF.relabel (Sum.elim a (fun j => o + j.val)) (formula xs k) := by
  unfold emit
  rw [List.length_map]
  exact stream_compile _ a o (.start xs k) _ (Nat.le_refl _) (Nat.le_refl _)

end Cslib.Complexity.OCT.Counter
