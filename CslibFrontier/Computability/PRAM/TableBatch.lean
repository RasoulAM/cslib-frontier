/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.TableScatter
public import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Building table traces

A stage can update an indexed family of tables in parallel. Within each table a
full assignment is a special case of a batch, with the literal row index as the
destination. The last step may choose any extension beyond the ends of its targets.
-/

public section

namespace Cslib.PRAM

open Function
open WordRAM (Fits)

variable {ι κ : Type*} {len : ι → ℕ} {w L t r n : ℕ} {ρ σ τ : ι → ℕ → ℕ}

namespace TableTerm

/-- Safe evaluation to a specified value in a view. -/
@[expose] def Computes (len : ι → ℕ) (w : ℕ) (ρ : ι → ℕ → ℕ) (e : TableTerm ι)
    (x : ℕ) : Prop :=
  e.Safe len w ρ ∧ e.den ρ = x

variable {e f g : TableTerm ι} {a : ι} {x y z : ℕ}

theorem Computes.lit (h : Fits w x) : Computes len w ρ (.lit x) x := ⟨h, rfl⟩

theorem Computes.get (h : Computes len w ρ e x) (hx : x < len a) :
    Computes len w ρ (.get a e) (ρ a x) :=
  ⟨⟨h.1, h.2.symm ▸ hx⟩, congrArg (ρ a) h.2⟩

theorem Computes.bin {op : WordRAM.BinOp} (h : Computes len w ρ e x)
    (k : Computes len w ρ f y) (fit : Fits w (op.eval x y)) :
    Computes len w ρ (.bin op e f) (op.eval x y) := by
  have eq := congrArg₂ op.eval h.2 k.2
  exact ⟨⟨h.1, k.1, eq.symm ▸ fit⟩, eq⟩

theorem Computes.lt (h : Computes len w ρ e x) (k : Computes len w ρ f y) :
    Computes len w ρ (.lt e f) (if x < y then 1 else 0) := by
  exact ⟨⟨h.1, k.1⟩, by rw [den, h.2, k.2]⟩

theorem Computes.eq (h : Computes len w ρ e x) (k : Computes len w ρ f y)
    (fit : Fits w 1) : Computes len w ρ (.eq e f) (if x = y then 1 else 0) := by
  exact ⟨⟨h.1, k.1, fit⟩, by rw [den, h.2, k.2]⟩

theorem Computes.yes (h : Computes len w ρ e x) (hx : x ≠ 0) (k : Computes len w ρ f y) :
    Computes len w ρ (.ite e f g) y := by
  simp only [Computes, Safe, den, h.1, h.2, hx, ↓reduceIte, k.1, k.2, and_self]

theorem Computes.no (h : Computes len w ρ e x) (hx : x = 0) (k : Computes len w ρ g z) :
    Computes len w ρ (.ite e f g) z := by
  simp only [Computes, Safe, den, h.1, h.2, hx, ↓reduceIte, k.1, k.2, and_self]

theorem Computes.congr (h : Computes len w ρ e x) (eq : x = y) : Computes len w ρ e y :=
  ⟨h.1, h.2.trans eq⟩

/-- The larger of two table expressions. -/
@[expose] def max (p q : TableTerm ι) : TableTerm ι := .ite (.lt p q) q p

theorem Computes.max (hp : e.Computes len w ρ x) (hq : f.Computes len w ρ y) :
    (max e f).Computes len w ρ (Max.max x y) := by
  rcases Nat.lt_or_ge x y with lt | le
  · rw [max_eq_right lt.le]
    exact (hp.lt hq).yes (by simp [lt]) hq
  · rw [max_eq_left le]
    exact (hp.lt hq).no (ite_eq_right le.not_gt) hp

/-- A safe row computation within the expression bounds. -/
@[expose] def Produces (len : ι → ℕ) (w t r : ℕ) (ρ : ι → ℕ → ℕ)
    (e : TableTerm ι) (x : ℕ) : Prop :=
  e.Computes len w ρ x ∧ e.steps ≤ t ∧ e.registers ≤ r

end TableTerm

namespace Batch

variable {bs : List (Batch ι)} {b : Batch ι} {a : ι} {out : ℕ → ℕ}
  {l : List (List (Batch ι))} {u s K : ℕ}

theorem Effect.mono (h : Effect len w t r ρ b out) (ht : t ≤ u) (hr : r ≤ s) :
    Effect len w u s ρ b out := by
  refine ⟨h.test, h.store, fun i => ?_, h.exclusive, h.hit, h.miss⟩
  have ⟨cost, test, idx, data⟩ := h.bound i
  exact ⟨cost.trans ht, test.trans hr, idx.trans hr, data.trans hr⟩

theorem Step.mono (h : Step len w L t r ρ bs σ) (hL : L ≤ K) (ht : t ≤ u) (hr : r ≤ s) :
    Step len w K u s ρ bs σ :=
  ⟨h.apart, h.count.trans hL, fun b hb => (h.writes b hb).mono ht hr, h.frame⟩

/-- Use the number of lanes of the retained batches. -/
theorem Step.recount (h : Step len w L t r ρ bs σ) (bound : (bs.map Batch.count).sum ≤ K) :
    Step len w K t r ρ bs σ :=
  { h with count := bound }

/-- Omit assignments whose target already has the desired contents. -/
theorem Step.filter (h : Step len w L t r ρ bs σ) (keep : ι → Bool)
    (same : ∀ b ∈ bs, keep b.table = false → σ b.table = ρ b.table) :
    Step len w L t r ρ (bs.filter (fun b => keep b.table)) σ := by
  refine ⟨h.apart.sublist (List.filter_sublist.map _),
    ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans h.count,
    fun b hb => h.writes b (List.mem_filter.mp hb).1, ?_⟩
  intro a ha
  by_cases hit : a ∈ bs.map Batch.table
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hit
    apply same b hb
    exact Bool.eq_false_iff.mpr fun go =>
      ha (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, go⟩, rfl⟩)
  exact h.frame a hit

theorem Run.mono (h : Run len w L t r ρ l σ) (hL : L ≤ K) (ht : t ≤ u) (hr : r ≤ s) :
    Run len w K u s ρ l σ := by
  induction h with
  | nil => exact .nil _
  | cons f _ ih => exact .cons (f.mono hL ht hr) ih

/-- Account for a whole trace using the sizes of its actual batches. -/
theorem Run.recount (h : Run len w L t r ρ l σ)
    (bound : ∀ bs ∈ l, (bs.map Batch.count).sum ≤ K) : Run len w K t r ρ l σ := by
  induction h with
  | nil => exact .nil _
  | cons f _ ih =>
    exact .cons (f.recount (bound _ List.mem_cons_self))
      (ih (fun _ hb => bound _ (List.mem_cons_of_mem _ hb)))

/-- A trace with no lanes evaluates no expressions, so it works at every word width. -/
theorem Run.of_zero_lanes {v : ℕ} (h : Run len w 0 t r ρ l σ) :
    Run len v 0 t r ρ l σ := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih =>
    refine .cons ⟨s.apart, s.count, ?_, s.frame⟩ ih
    intro b hb
    have none : ∀ i : Fin b.count, False := fun i =>
      (Nat.not_lt_zero i.val) (i.isLt.trans_le
        ((List.le_sum_of_mem (List.mem_map_of_mem hb)).trans s.count))
    exact { s.writes b hb with
      test := fun i => (none i).elim
      store := fun i => (none i).elim }

theorem Step.run (h : Step len w L t r ρ bs σ) : Run len w L t r ρ [bs] σ :=
  .cons h (.nil _)

/-- Concatenate a trace for each index, carrying the view from one trace to the next. -/
theorem Run.flatMap_range {f : ℕ → List (List (Batch ι))} {view : ℕ → ι → ℕ → ℕ}
    (spec : ∀ i < n, Run len w L t r (view i) (f i) (view (i + 1))) :
    Run len w L t r (view 0) ((List.range n).flatMap f) (view n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun i hi => spec i (Nat.lt_succ_of_lt hi)).append (spec n (Nat.lt_succ_self n))

/-- Run one step per index, allowing the code and the view to depend on the index. -/
theorem Run.range {f : ℕ → List (Batch ι)} {view : ℕ → ι → ℕ → ℕ}
    (spec : ∀ i < n, Step len w L t r (view i) (f i) (view (i + 1))) :
    Run len w L t r (view 0) ((List.range n).map f) (view n) := by
  rw [List.map_eq_flatMap]
  exact Run.flatMap_range (view := view) fun i hi => (spec i hi).run

/-- A batch with one processor per entry and a static destination. -/
@[expose] def fill (a : ι) (n : ℕ) (f : ℕ → TableTerm ι) : Batch ι :=
  ⟨a, n, fun i => ⟨.lit 1, .lit i, f i⟩⟩

private theorem registers_pos (e : TableTerm ι) : 1 ≤ e.registers := by
  induction e <;> simp only [TableTerm.registers] <;> omega

theorem effect_fill {f : ℕ → TableTerm ι} (size : len a = n) (width : n ≤ 2 ^ w)
    (spec : ∀ i < n, (f i).Produces len w t r ρ (out i)) :
    Effect len w t r ρ (fill a n f) out := by
  refine ⟨fun _ h => Bool.noConfusion h, fun i _ => ?_, fun i => ?_, fun _ _ _ _ eq => Fin.ext eq,
    fun i _ => (spec i i.isLt).1.2.symm, fun x hx h => ?_⟩
  · exact ⟨lt_of_lt_of_le i.isLt width, i.isLt.trans_eq size.symm, (spec i i.isLt).1.1⟩
  · obtain ⟨_, cost, live⟩ := spec i i.isLt
    have hr := (registers_pos _).trans live
    exact ⟨by change 0 + (f i).steps ≤ t; rwa [Nat.zero_add], hr, hr, live⟩
  · exact (h ⟨x, hx.trans_eq size⟩ (Nat.one_ne_zero) rfl).elim

/-- Simultaneous assignment to two equal-sized tables. -/
theorem pair {b : ι} {e d : ℕ → TableTerm ι} (ne : a ≠ b) (ha : len a = n) (hb : len b = n)
    (width : n ≤ 2 ^ w) (lanes : n + n ≤ L)
    (frame : ∀ c, c ≠ a → c ≠ b → σ c = ρ c)
    (left : ∀ i < n, (e i).Produces len w t r ρ (σ a i))
    (right : ∀ i < n, (d i).Produces len w t r ρ (σ b i)) :
    Step len w L t r ρ [fill a n e, fill b n d] σ := by
  refine ⟨by simp [fill, ne], by simpa [fill] using lanes, ?_, ?_⟩
  · intro x hx
    rcases List.mem_pair.1 hx with rfl | rfl
    · exact effect_fill ha width left
    · exact effect_fill hb width right
  · intro c hc
    simp only [fill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hc
    exact frame c hc.1 hc.2

/-- One table changes. -/
theorem Effect.step [DecidableEq ι] (h : Effect len w t r ρ b out) (lanes : b.count ≤ L) :
    Step len w L t r ρ [b] (update ρ b.table out) := by
  refine ⟨List.nodup_singleton _, by simpa using lanes, ?_, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    rwa [update_self]
  · intro a ha
    exact update_of_ne (fun e => ha (List.mem_singleton.2 e)) _ _

/-- A uniform bound on the number of lanes of an indexed family of batches. -/
theorem Step.family {indices : List κ} {make : κ → Batch ι}
    (apart : (indices.map fun i => (make i).table).Nodup)
    (lanes : indices.length * n ≤ L) (count : ∀ i ∈ indices, (make i).count ≤ n)
    (writes : ∀ i ∈ indices, Effect len w t r ρ (make i) (σ (make i).table))
    (frame : ∀ a, (∀ i ∈ indices, (make i).table ≠ a) → σ a = ρ a) :
    Step len w L t r ρ (indices.map make) σ := by
  refine ⟨by rw [List.map_map]; exact apart, ?_, ?_, ?_⟩
  · rw [List.map_map]
    refine (List.sum_le_sum (g := fun _ => n) count).trans ?_
    rwa [List.map_const', List.sum_replicate_nat]
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact writes i hi
  · intro a ha
    exact frame a fun i hi e => ha (List.mem_map.2 ⟨_, List.mem_map_of_mem hi, e⟩)

/-- One whole-column assignment per name, all reading the same input. -/
def many (n : ℕ) (names : List ι) (term : ι → ℕ → TableTerm ι) : List (Batch ι) :=
  names.map fun a => fill a n (term a)

/-- Update any finite list of equally sized columns in parallel. -/
theorem many_spec {names : List ι} {term : ι → ℕ → TableTerm ι}
    (nd : names.Nodup) (size : ∀ a ∈ names, len a = n)
    (width : n ≤ 2 ^ w) (lanes : names.length * n ≤ L)
    (frame : ∀ a, a ∉ names → σ a = ρ a)
    (eval : ∀ a ∈ names, ∀ i < n, (term a i).Produces len w t r ρ (σ a i)) :
    Step len w L t r ρ (many n names term) σ := by
  refine Step.family (indices := names) (make := fun a => fill a n (term a))
    (List.Nodup.map (f := id) Function.injective_id nd)
    lanes (fun _ _ => le_rfl) ?_ ?_
  · exact fun a ha => effect_fill (size a ha) width (eval a ha)
  · exact fun a diff => frame a (fun ha => diff a ha rfl)

theorem many_table {b : Batch ι} {names : List ι} {term : ι → ℕ → TableTerm ι}
    (hb : b ∈ many n names term) : b.table ∈ names := by
  obtain ⟨_, ha, rfl⟩ := List.mem_map.1 hb
  exact ha

end Batch

end Cslib.PRAM
