/-
Copyright (c) 2027 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Basic
public import Cslib.Computability.QueryComplexity.Measures
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Basic

/-!
# Block sensitivity on synchronous CREW PRAMs

Fix disjoint blocks of input bits. Suppose a cell receives no write, but flipping either
of two blocks makes a processor write there. If the two writers are distinct, one must
stop writing there when both blocks are flipped. Counting these conflicts bounds how
many block flips can change a cell.

We adapt the single-bit argument of [Parberry and Yan][ParberryYan1990], Section 4.
The paper uses predictable machines. Here we track a cell’s write history in the proof,
so the machine can discard information freely. Counting the diagonal separately tightens
the bound at short deadlines.

## Main results

* `Computes.blockSensitivity_le` bounds the block sensitivity of every function computed
  in `T` steps by `sensitivityBound T`.
* `Computes.card_sensitiveFamily_lt_of_avoids_first` saves one for families avoiding
  the first bit. This bit starts in the output cell and can affect the answer without a write.

## References

[Parberry and Yan][ParberryYan1990], Section 4, especially Lemmas 4.1 and 4.5.
-/

public section

namespace Cslib.PRAM.Synchronous

open BitString QueryComplexity Finset

/-- Bound on how many disjoint block flips can change the output after `T` steps.
It starts at one because cell zero already holds an input bit on nonempty inputs. -/
@[expose] def sensitivityBound : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | t + 2 => 7 * 4 ^ t

/-! ## Changes and their multiplicities

We record the old processor state and the label of the word it reads. A flip that changes
the pair must change the old state or the label at the original address, so the bounds
add. For one prescribed new pair, either every flip produces the prescribed new state or
all keep the original address and produce the prescribed new label. Here we take a maximum.
-/

section

variable {n : ℕ} {A B : Type*} {p q : ℕ} {F : Finset (Block n)}

open Classical in
private noncomputable def affected (F : Finset (Block n)) (f : BitString n → A) (x : BitString n) :=
  F.filter fun b => f (flipBlock b x) ≠ f x

/-- At most this many block flips change the observation at any input. -/
private def Limited (F : Finset (Block n)) (f : BitString n → A) (d : ℕ) :=
  ∀ x, (affected F f x).card ≤ d

open Classical in
/-- At most this many block flips lead to any one new observation. -/
private def Repeats (F : Finset (Block n)) (f : BitString n → A) (m : ℕ) :=
  ∀ x a, a ≠ f x → (F.filter fun b => f (flipBlock b x) = a).card ≤ m

variable {f : BitString n → A} {g : BitString n → B}

private theorem mem_affected {b : Block n} {x : BitString n} :
    b ∈ affected F f x ↔ b ∈ F ∧ f (flipBlock b x) ≠ f x := by
  classical
  exact mem_filter

private theorem Limited.repeats (h : Limited F f p) : Repeats F f p := by
  classical
  intro x a diff
  refine (card_le_card ?_).trans (h x)
  intro b hb
  obtain ⟨inF, e⟩ := mem_filter.mp hb
  exact mem_affected.mpr ⟨inF, e ▸ diff⟩

private theorem Limited.of_factorsThrough (h : Limited F f p)
    (d : Function.FactorsThrough g f) : Limited F g p := by
  intro x
  refine (card_le_card ?_).trans (h x)
  intro b hb
  obtain ⟨inF, ch⟩ := mem_affected.mp hb
  exact mem_affected.mpr ⟨inF, fun e => ch (d e)⟩

/-- The branch used on a neighbor can be different. Such a neighbor
already changes the first component. -/
private theorem Limited.adaptive (h : Limited F f p) {u : A → BitString n → B}
    (hu : ∀ a, Limited F (u a) q) :
    Limited F (fun x => (f x, u (f x) x)) (p + q) := by
  classical
  intro x
  refine le_trans (card_le_card ?_)
    ((card_union_le (affected F f x) (affected F (u (f x)) x)).trans
      (Nat.add_le_add (h x) (hu (f x) x)))
  intro b hb
  obtain ⟨inF, diff⟩ := mem_affected.mp hb
  rw [mem_union, mem_affected, mem_affected]
  by_cases e : f (flipBlock b x) = f x
  · exact Or.inr ⟨inF, fun same => diff (by rw [e, same])⟩
  · exact Or.inl ⟨inF, e⟩

private theorem Repeats.adaptive (h : Repeats F f p) {u : A → BitString n → B}
    (hu : ∀ a, Repeats F (u a) q) :
    Repeats F (fun x => (f x, u (f x) x)) (max p q) := by
  classical
  rintro x ⟨a, b⟩ diff
  by_cases e : a = f x
  · subst a
    have ne : b ≠ u (f x) x := fun hb => diff (by rw [hb])
    refine (card_le_card ?_).trans ((hu (f x) x b ne).trans (le_max_right p q))
    intro j hj
    simp only [mem_filter] at hj
    obtain ⟨inF, eq⟩ := hj
    obtain ⟨l, r⟩ := Prod.mk.inj eq
    exact mem_filter.mpr ⟨inF, by rwa [l] at r⟩
  · refine (card_le_card ?_).trans ((h x a e).trans (le_max_left p q))
    intro j hj
    simp only [mem_filter] at hj
    obtain ⟨inF, eq⟩ := hj
    exact mem_filter.mpr ⟨inF, (Prod.mk.inj eq).1⟩

private theorem Limited.pair (h : Limited F f p) (k : Limited F g q) :
    Limited F (fun x => (f x, g x)) (p + q) :=
  h.adaptive (u := fun _ => g) fun _ => k

private theorem Repeats.pair (h : Repeats F f p) (k : Repeats F g q) :
    Repeats F (fun x => (f x, g x)) (max p q) :=
  h.adaptive (u := fun _ => g) fun _ => k

/-- Each initial address is constant or depends on one input. Pairwise
disjointness is needed here to start the propagation. -/
private theorem coordinate (disjoint : (F : Set (Block n)).PairwiseDisjoint id)
    (i : Fin n) : Limited F (fun x => x i) 1 := by
  intro x
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨fa, da⟩ := mem_affected.mp ha
  obtain ⟨fb, db⟩ := mem_affected.mp hb
  by_contra ne
  have ia : i ∈ a := by_contra fun notIn => da (flipBlock_apply_of_notMem notIn)
  have ib : i ∈ b := by_contra fun notIn => db (flipBlock_apply_of_notMem notIn)
  exact disjoint_left.mp (disjoint fa fb ne) ia ib

private theorem constant (v : A) : Limited F (fun _ => v) 0 := by
  simp [Limited, affected]

end

/-! ## Pairs of competing writes -/

section

open Classical in
/-- Each pair is charged to a common label or to a changed observation.
On the diagonal all three charges apply, so we can subtract two per row. -/
private theorem count_pairs {V A : Type*} {m d : ℕ} (s : Finset V) (key : V → A)
    (hit : V → V → Prop)
    (same : ∀ i ∈ s, (s.filter fun j => key j = key i).card ≤ m)
    (row : ∀ i ∈ s, (s.filter (hit i)).card ≤ d)
    (diag : ∀ i ∈ s, hit i i)
    (cross : ∀ i ∈ s, ∀ j ∈ s, key j ≠ key i → hit i j ∨ hit j i) :
    s.card ≤ m + 2 * d - 2 := by
  have point (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      1 + (if i = j then 2 else 0) ≤ (if key j = key i then 1 else 0) +
        (if hit i j then 1 else 0) + (if hit j i then 1 else 0) := by
    by_cases eq : i = j
    · subst j
      simp [diag i hi]
    · by_cases e : key j = key i
      · simp [eq, e]
        omega
      · rcases cross i hi j hj e with h | h <;> simp [eq, e, h]
  have double := sum_le_sum (s := s) fun i hi =>
    sum_le_sum (s := s) fun j hj => point i hi j hj
  have rows : (∑ i ∈ s, ∑ j ∈ s, if hit i j then 1 else 0) ≤ s.card * d := by
    simpa only [card_filter, sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum row
  have groups : (∑ i ∈ s, ∑ j ∈ s, if key j = key i then 1 else 0) ≤ s.card * m := by
    simpa only [card_filter, sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum same
  have cols : (∑ i ∈ s, ∑ j ∈ s, if hit j i then 1 else 0) ≤ s.card * d := by
    rw [sum_comm]
    exact rows
  have diagonal : (∑ i ∈ s, ∑ j ∈ s, if i = j then 2 else 0) = s.card * 2 := by
    simp [sum_ite_eq]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, diagonal] at double
  by_cases h : s.card = 0
  · simp [h]
  have bound : s.card * (s.card + 2) ≤ s.card * (m + 2 * d) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ 2 d]
    omega
  have := Nat.le_of_mul_le_mul_left bound (Nat.pos_of_ne_zero h)
  omega

variable {I A : Type} {n d m : ℕ} {F : Finset (Block n)}
  (label : I → BitString n → A) (sends : I → BitString n → Prop)

open Classical in
/-- On the base input there is no writer to this cell. Attach a writer
to each neighbor with a write, then compare the two possible paths to
each doubly flipped input. -/
private theorem incoming
    (bounded : ∀ i, Limited F (label i) d) (mult : ∀ i, Repeats F (label i) m)
    (predict : ∀ i x y, label i x = label i y → sends i x → sends i y)
    (exclusive : ∀ x i j, sends i x → sends j x → i = j)
    (x : BitString n) (quiet : ∀ i, ¬sends i x) :
    (F.filter fun b => ∃ i, sends i (flipBlock b x)).card ≤ m + 2 * d - 2 := by
  let s := F.filter fun b => ∃ i, sends i (flipBlock b x)
  rcases s.eq_empty_or_nonempty with h | h
  · change s.card ≤ _
    simp [h]
  obtain ⟨b, hb⟩ := h
  obtain ⟨fallback, _⟩ := (mem_filter.mp hb).2
  let w (b : Block n) := if h : ∃ i, sends i (flipBlock b x) then h.choose else fallback
  have live (a) (ha : a ∈ s) : sends (w a) (flipBlock a x) := by
    have h := (mem_filter.mp ha).2
    simp only [w, h, ↓reduceDIte]
    exact h.choose_spec
  let view (a : Block n) := label (w a) (flipBlock a x)
  have changed (a) (ha : a ∈ s) : view a ≠ label (w a) x :=
    fun eq => quiet _ (predict _ _ _ eq (live a ha))
  let hit (a c : Block n) := label (w a) (flipBlock c (flipBlock a x)) ≠ view a
  apply count_pairs s (fun a => (w a, view a)) hit
  · intro i hi
    refine le_trans (card_le_card ?_) (mult (w i) x (view i) (changed i hi))
    intro j hj
    simp only [mem_filter] at hj
    obtain ⟨js, eq⟩ := hj
    obtain ⟨wji, vji⟩ := Prod.mk.inj eq
    rw [mem_filter, ← wji, ← vji]
    exact ⟨(mem_filter.mp js).1, rfl⟩
  · intro i _
    refine le_trans (card_le_card ?_) (bounded (w i) (flipBlock i x))
    intro j hj
    simp only [mem_filter] at hj
    obtain ⟨js, diff⟩ := hj
    exact mem_affected.mpr ⟨(mem_filter.mp js).1, diff⟩
  · intro i hi
    unfold hit
    rw [flipBlock_flipBlock]
    exact (changed i hi).symm
  · intro i hi j hj diff
    unfold hit
    by_contra! h
    obtain ⟨a, b⟩ := h
    have commute : flipBlock i (flipBlock j x) = flipBlock j (flipBlock i x) := by
      funext k
      by_cases hi : k ∈ i <;> by_cases hj : k ∈ j <;> simp [flipBlock, hi, hj]
    rw [commute] at b
    have eq := exclusive _ _ _ (predict _ _ _ b.symm (live j hj)) (predict _ _ _ a.symm (live i hi))
    apply diff
    rw [← b, ← a, eq]

end

/-! ## The effect of a write on one cell -/

section

variable {I Q W A : Type} {n T : ℕ} {m : Machine I Q W} (e : Execution m n T)

private abbrev sends (t j : ℕ) (i : I) (x : BitString n) : Prop :=
  m.target i (e.state (t + 1) i x) = some j

/-- The single writer, if any, recorded by its index and resulting state. -/
private def event (t j : ℕ) (x : BitString n) (i : I) : Option Q :=
  if sends e t j i x then some (e.state (t + 1) i x) else none

variable {e} {t j : ℕ} {x y : BitString n} {i : I} {F : Finset (Block n)}
  {d u : ℕ}

private theorem sends_of_same (hs : e.state (t + 1) i x = e.state (t + 1) i y)
    (h : sends e t j i x) : sends e t j i y := by
  unfold sends at *
  rwa [← hs]

private theorem coordinate_same (hs : e.state (t + 1) i x = e.state (t + 1) i y) :
    event e t j x i = event e t j y i := by
  simp only [event, sends, hs]

private theorem event_same (ht : t < T) (hi : sends e t j i x)
    (hs : e.state (t + 1) i x = e.state (t + 1) i y) : event e t j x = event e t j y := by
  have hy := sends_of_same hs hi
  funext k
  by_cases eq : k = i
  · subst k
    exact coordinate_same hs
  · have quiet (z) (h : sends e t j i z) : ¬sends e t j k z :=
      fun hk => eq ((e.legal z).exclusive _ ht k i j hk h)
    simp [event, quiet x hi, quiet y hy]

private theorem next_determined (ht : t < T) {u : BitString n → A}
    (old : Function.FactorsThrough (e.cell t j) u) :
    Function.FactorsThrough (e.cell (t + 1) j) (fun x => (u x, event e t j x)) := by
  intro x y h
  obtain ⟨hx, same⟩ := Prod.mk.inj h
  by_cases w : ∃ i, sends e t j i x
  · obtain ⟨i, hi⟩ := w
    have eq := congrFun same i
    have hy : sends e t j i y := by
      by_contra ne
      simp [event, hi, ne] at eq
    rw [event, ite_eq_left hi, event, ite_eq_left hy, Option.some.injEq] at eq
    rw [(e.legal x).write _ ht i j hi, (e.legal y).write _ ht i j hy, eq]
  · have quiet := not_exists.mp w
    have quiet' (i) : ¬sends e t j i y := by
      intro hy
      have eq := congrFun same i
      simp [event, quiet i, hy] at eq
    rw [(e.legal x).keep _ ht j quiet, (e.legal y).keep _ ht j quiet']
    exact old hx

/-- In a fixed changed event, choose one coordinate that differs from
the base. Every neighbor with this event must change that processor. -/
private theorem event_repeats (bounded : ∀ i, Limited F (e.state (t + 1) i) d) (j : ℕ) :
    Repeats F (event e t j) d := by
  classical
  intro x a ne
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  refine le_trans (card_le_card ?_) (bounded i x)
  intro b hb
  obtain ⟨inF, same⟩ := mem_filter.mp hb
  exact mem_affected.mpr ⟨inF, fun h => diff ((congrFun same i).symm.trans (coordinate_same h))⟩

/-- Only the case with no base writer needs the double-flip count. -/
private theorem event_bound (ht : t < T) (j : ℕ) (one : 1 ≤ u)
    (label : I → BitString n → A)
    (predict : ∀ i, Function.FactorsThrough (e.state (t + 1) i) (label i))
    (bounded : ∀ i, Limited F (label i) d)
    (mult : ∀ i, Repeats F (label i) u) :
    Limited F (event e t j) (u + 2 * d - 2) := by
  intro x
  classical
  by_cases w : ∃ i, sends e t j i x
  · obtain ⟨i, hi⟩ := w
    refine le_trans (card_le_card ?_) ((bounded i x).trans (by omega))
    intro b hb
    obtain ⟨inF, diff⟩ := mem_affected.mp hb
    exact mem_affected.mpr ⟨inF, fun h => diff (event_same ht hi (predict i h).symm).symm⟩
  · have quiet := not_exists.mp w
    have inc := incoming label (sends e t j) bounded mult
      (fun i _ _ h => sends_of_same (predict i h))
      (fun z i k => (e.legal z).exclusive t ht i k j) x quiet
    refine le_trans (card_le_card ?_) inc
    intro b hb
    obtain ⟨inF, diff⟩ := mem_affected.mp hb
    apply mem_filter.mpr
    refine ⟨inF, ?_⟩
    by_contra ne
    apply diff
    funext i
    simp [event, quiet i, not_exists.mp ne i]

end

/-! ## Propagation through a synchronous step -/

section

variable {I Q W : Type} {n T : ℕ} {m : Machine I Q W} {t p c : ℕ}
  {e : Execution m n T} {F : Finset (Block n)}

/-- At time t each processor changes on at most p flips and each cell on at most c.
The record keeps the multiplicity of each new cell label at most `max p 1`. -/
private structure Envelope (F : Finset (Block n)) (e : Execution m n T)
    (t p c : ℕ) : Prop where
  state : ∀ i, Limited F (e.state t i) p
  record : ∃ (A : Type) (log : ℕ → BitString n → A),
    ∀ j, Function.FactorsThrough (e.cell t j) (log j) ∧
      Limited F (log j) c ∧ Repeats F (log j) (max p 1)

  /-- If no flip changes the initial cell, save one. -/
  spare : ∀ j, Limited F (e.cell 0 j) 0 → Limited F (e.cell t j) (c - 1)

private theorem Envelope.words (h : Envelope F e t p c) (j : ℕ) : Limited F (e.cell t j) c := by
  obtain ⟨_, _, info⟩ := h.record
  obtain ⟨prior, count, _⟩ := info j
  exact count.of_factorsThrough prior

private theorem Envelope.initial (e : Execution m n T)
    (disjoint : (F : Set (Block n)).PairwiseDisjoint id) : Envelope F e 0 0 1 := by
  constructor
  · intro i
    have a : e.state 0 i = fun _ => m.init i := funext fun x => (e.legal x).start i
    rw [a]
    exact constant _
  · refine ⟨W, e.cell 0, fun j => ?_⟩
    have h : Limited F (e.cell 0 j) 1 := by
      by_cases hj : j < n
      · apply (coordinate disjoint ⟨j, hj⟩).of_factorsThrough
        intro x y eq
        rw [(e.legal x).load, (e.legal y).load]
        simp [Machine.load, hj, eq]
      · have a : e.cell 0 j = fun _ => m.blank := by
          funext x
          rw [(e.legal x).load]
          simp [Machine.load, hj]
        rw [a]
        exact fun x => (constant _ x).trans (Nat.zero_le _)
    exact ⟨fun _ _ eq => eq, h, h.repeats⟩
  · exact fun _ h => h

private theorem Envelope.step (h : Envelope F e t p c) (ht : t < T) (hc : 1 ≤ c) :
    Envelope F e (t + 1) (p + c) (c + (max p 1 + 2 * (p + c) - 2)) := by
  obtain ⟨A, log, old⟩ := h.record
  let read (i : I) (q : Q) := log (m.read i q)
  let label (i : I) (x : BitString n) := (e.state t i x, read i (e.state t i x) x)
  have determines (i) : Function.FactorsThrough (e.state (t + 1) i) (label i) := by
    intro x y same
    obtain ⟨l, k⟩ := Prod.mk.inj same
    rw [l] at k
    rw [(e.legal x).read t ht, (e.legal y).read t ht, l, (old _).1 k]
  -- A flip changing the address already changed the first component of the label.
  have limited (i) : Limited F (label i) (p + c) :=
    (h.state i).adaptive (u := read i) fun q => (old (m.read i q)).2.1
  have mult (i) : Repeats F (label i) (max p 1) := by
    rw [← max_self p, max_assoc]
    exact (h.state i).repeats.adaptive (u := read i) fun q => (old (m.read i q)).2.2
  -- Retain the previous label alongside this step’s write at each address.
  have states (i) := (limited i).of_factorsThrough (determines i)
  have ev (j) := event_bound (e := e) ht j (le_max_right p 1) label determines limited mult
  refine ⟨states, ⟨A × (I → Option Q), fun j x => (log j x, event e t j x), fun j => ?_⟩, ?_⟩
  · obtain ⟨prior, count, times⟩ := old j
    refine ⟨next_determined ht prior, count.pair (ev j), ?_⟩
    rw [show max (p + c) 1 = max (max p 1) (p + c) by omega]
    exact times.pair (event_repeats states j)
  · intro j quiet
    have a := (h.spare j quiet).pair (ev j)
    have d := next_determined (e := e) (j := j) (u := e.cell t j) ht (fun _ _ eq => eq)
    exact fun x => (a.of_factorsThrough d x).trans (by omega)

end

/-! ## Solving the recurrence -/

section

variable {n T : ℕ} {I Q W : Type} {m : Machine I Q W} {F : Finset (Block n)}

/-- After two steps the bounds satisfy c = 3p - 2. Each further step preserves this
relation and quadruples c. -/
private theorem from_two (e : Execution m n T)
    (disjoint : (F : Set (Block n)).PairwiseDisjoint id)
    (t : ℕ) (ht : t + 2 ≤ T) :
    ∃ p, 1 ≤ p ∧ 3 * p = 7 * 4 ^ t + 2 ∧ Envelope F e (t + 2) p (7 * 4 ^ t) := by
  induction t with
  | zero =>
    have one := (Envelope.initial e disjoint).step (by omega) (by decide)
    exact ⟨3, by decide, by decide, one.step (by omega) (by decide)⟩
  | succ t ih =>
    obtain ⟨p, pos, eq, h⟩ := ih (by omega)
    have next := h.step (by omega) (by omega)
    have c : 7 * 4 ^ t + (max p 1 + 2 * (p + 7 * 4 ^ t) - 2) = 7 * 4 ^ (t + 1) := by
      rw [pow_succ]
      omega
    rw [c] at next
    refine ⟨p + 7 * 4 ^ t, by omega, ?_, next⟩
    rw [pow_succ]
    omega

private theorem final_envelope (e : Execution m n T)
    (disjoint : (F : Set (Block n)).PairwiseDisjoint id) :
    ∃ p, Envelope F e T p (sensitivityBound T) := by
  match T with
  | 0 => exact ⟨_, Envelope.initial e disjoint⟩
  | 1 => exact ⟨_, (Envelope.initial e disjoint).step (by decide) (by decide)⟩
  | t + 2 =>
    obtain ⟨_, _, _, h⟩ := from_two e disjoint t le_rfl
    exact ⟨_, h⟩

private theorem sensitive_card {x : BitString n} {f : BooleanFunction n} {c : ℕ}
    (hf : IsSensitiveFamily f x F) (h : Limited F f c) : F.card ≤ c := by
  refine (card_le_card ?_).trans (h x)
  exact fun b hb => mem_affected.mpr ⟨hb, hf.1 b hb⟩

/-- Disjoint sensitive blocks can change the output only by changing cell zero. -/
theorem Computes.blockSensitivity_le {f : BooleanFunction n} (h : Computes T f) :
    blockSensitivity f ≤ sensitivityBound T := by
  obtain ⟨_, _, _, m, e, rfl⟩ := h
  refine Finset.sup_le fun x _ => Finset.sup_le fun S hS => ?_
  have family := mem_sensitiveFamilies.mp hS
  obtain ⟨_, env⟩ := final_envelope e family.2
  exact sensitive_card family ((env.words 0).of_factorsThrough fun _ _ eq => congrArg m.out eq)

/-- If none of the sensitive blocks meets address zero, they must all affect a
write. This saves the unit normally charged for the initial output cell. -/
theorem Computes.card_sensitiveFamily_lt_of_avoids_first {f : BooleanFunction n} (h : Computes T f)
    {x : BitString n} (hf : IsSensitiveFamily f x F)
    (avoids : ∀ b ∈ F, ∀ i ∈ b, i.val ≠ 0) :
    F.card < sensitivityBound T := by
  obtain ⟨_, _, _, m, e, rfl⟩ := h
  obtain ⟨_, env⟩ := final_envelope e hf.2
  have quiet : Limited F (e.cell 0 0) 0 := by
    intro y
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨inF, diff⟩ := mem_affected.mp hb
    apply diff
    rw [(e.legal _).load, (e.legal _).load, Machine.load, Machine.load]
    split
    · exact congrArg m.input (flipBlock_apply_of_notMem fun mem => avoids b inF _ mem rfl)
    · rfl
  have le := sensitive_card hf
    ((env.spare 0 quiet).of_factorsThrough fun _ _ eq => congrArg m.out eq)
  have pos : 0 < sensitivityBound T := by
    match T with
    | 0 | 1 => decide
    | t + 2 => exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  omega

end

end Cslib.PRAM.Synchronous
