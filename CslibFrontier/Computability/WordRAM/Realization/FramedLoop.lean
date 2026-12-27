/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop.Init
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
public import CslibFrontier.Tactic.Fits
public import CslibFrontier.Tactic.WramOmega
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Simp
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Loops, calls and a `do`-block driver for framed memory triples

`Memory.FramedTriple w s p c S Q` says that the memory program `p`, run from `s` at word size `w`,
issues only admissible operations, costs at most `c` memory units, changes no allocated cell
outside `S` and never lowers the frontier (`Memory.Modifies S`), and ends in a result and state
satisfying `Q`. This module adds the rules that a program verified for a `realize` certificate
needs beyond the primitive ones of `Cslib.DataStructure.Memory.TripleFrame`:

* `FramedTriple.iterate` checks a bounded loop `iterate body d n a₀` from an invariant. Each step,
  started at a state the loop may reach, meets the body's realization safety predicate and a
  framed triple re-establishing the invariant; the loop then meets its safety predicate
  `iterationSafe` and a framed triple. The step and the final postcondition receive the frame
  facts of the loop so far, so invariants need not repeat them.
* `FramedTriple.call` and `FramedTriple.call_eq` call a sub-program through its own triple, whose
  modifies-set lies in the caller's; the continuation receives the sub-program's finer frame.
  `FramedTriple.seq` continues at the concrete state and result that the sub-program reaches, as
  safety predicates that name intermediate states require.
* `FramedTriple.ite_max` and `FramedTriple.dite_max` combine branch costs by `max`.

The tactic `framed_triple` walks a `do` block with these rules. It synthesizes the cost and compares
it with the stated bound at the end; it applies a primitive rule for each read, write, allocation
and return and a conditional rule for each `if`, and it takes a sub-program call through a triple
for it in the local context: by `FramedTriple.call_eq` when that triple fixes the result and
final state, and by `FramedTriple.seq` otherwise. Side conditions are tried with `region_omega`,
which proves address, region and word-size bounds (`a < s.frontier`, `a ∈ S`, `a ∉ S` and
`S ⊆ T` for regions built from `Set.Ico`, unions, insertions and set-builder intervals, and
`Fits w v`) by linear arithmetic over the plain arithmetic hypotheses, unfolding the
`@[wram_arith]` layout definitions, the `@[region_simps]` region definitions and local
definitions. The goals it cannot close remain in the order of the program: postconditions at each
`pure`, and unsolved side conditions where they arise.

## Usage

A loop `copyWordsProg a := iterate copyStep a a.len 0`, whose body reads `a.src + i`, writes it to
`a.dst + i` and returns `i + 1`, is specified and proved as follows.

```
theorem copyWordsProg_spec (a : CopyArgs) (s₀ : Memory.State)
    (hsrc_f : a.src + a.len ≤ s₀.frontier) (hdst_f : a.dst + a.len ≤ s₀.frontier)
    (hdisj : a.src + a.len ≤ a.dst) (hfit_src : Fits w (a.src + a.len))
    (hfit_dst : Fits w (a.dst + a.len)) (hfit_vals : ∀ i < a.len, Fits w (s₀.mem (a.src + i))) :
    iterationSafe copyStep CopyStepSafe w a a.len 0 s₀ ∧
      Memory.FramedTriple w s₀ (copyWordsProg a) (2 * a.len) (Set.Ico a.dst (a.dst + a.len))
        fun _ t => ∀ i < a.len, t.mem (a.dst + i) = s₀.mem (a.src + i) := by
  refine Memory.FramedTriple.iterate
    (fun k i t => i = k ∧ ∀ j < k, t.mem (a.dst + j) = s₀.mem (a.src + j))
    ⟨rfl, by simp⟩ (fun k hk i t ⟨hi, hdone⟩ ⟨hfr, hframe⟩ => ?_) fun _ _ h _ => h.2
  subst i
  have hsrc := hframe (a.src + k) (by omega) (by region_omega)
  have hval := hsrc ▸ hfit_vals k hk
  refine ⟨⟨by region_omega, by region_omega, by region_omega⟩, ?_⟩
  unfold copyStep
  framed_triple
  refine ⟨rfl, Nat.forall_lt_succ_right.2 ⟨fun j hj => ?_, by simp [hsrc]⟩⟩
  simp [hj.ne, hdone j hj]
```

The first argument of `FramedTriple.iterate` is the invariant, the second its initial case, the
third the step, which receives the invariant and the frame `Memory.Modifies S s₀ t` of the loop so
far and returns the body's safety predicate and its triple, and the last derives the
postcondition. `framed_triple` closes the step's address, region and word-size conditions and its
cost, and leaves the postcondition of the step.

Given facts, as in `framed_triple [h₁, h₂]`, the walk rewrites the program with them by
`simp only` before each step, so that a value read mid-walk takes the form a later call's triple
expects and a conditional that an earlier result decides is settled without walking its dead
branch.

## Main results

* `Cslib.DataStructure.Memory.FramedTriple.iterate`: bounded iteration with the loop's safety
  predicate.
* `Cslib.DataStructure.Memory.FramedTriple.iterate_sum`: bounded iteration whose step `k` costs
  `cost k`, for a total of `∑ k ∈ Finset.range n, cost k`.
* `Cslib.DataStructure.Memory.FramedTriple.iterate_state_potential`: bounded iteration amortized
  by a potential `Φ k a t` of the step index, loop value and state, for a total of
  `Φ 0 a₀ s + B * n`; each step's postcondition bounds its cost by the potential drop.
* `Cslib.DataStructure.Memory.FramedTriple.iterate_with_potential`: bounded iteration combining a
  worst-case step bound `c` (total `c * n`) with a telescoped potential bound retaining the final
  potential `Φ n a t`.
* `Cslib.DataStructure.Memory.FramedTriple.iterate_potential`: the same with a potential `Φ` of the
  step index only, for a total of `Φ 0 + B * n`.
* `Cslib.DataStructure.Memory.FramedTriple.call`, `Cslib.DataStructure.Memory.FramedTriple.call_eq`,
  `Cslib.DataStructure.Memory.FramedTriple.seq`,
  `Cslib.DataStructure.Memory.FramedTriple.call_eq_tail`: calling a sub-program through its triple.
* `Cslib.DataStructure.Memory.FramedTriple.ite_max`,
  `Cslib.DataStructure.Memory.FramedTriple.dite_max`: conditionals with branch costs combined by
  `max`.
* `Cslib.DataStructure.Memory.FramedTriple.safe_and`: a realization safety predicate that the
  triple's admissible history implies, alongside the triple.
* `Cslib.DataStructure.Memory.FramedTriple.exists_eq`: the result and final state of a program,
  named with a triple that fixes them, for `FramedTriple.call_eq` and `framed_triple`.
* `Cslib.DataStructure.Memory.FramedTriple.drop_fresh`,
  `Cslib.DataStructure.Memory.FramedTriple.weaken`: dropping the cells above the initial frontier
  from a frame, and postconditions that use the frame.
* `Cslib.DataStructure.Memory.FramedTriple.of_readOnly`: a read-only program specified in the
  older form (history, unchanged state, result, cost) as a framed triple with an empty frame.
* `Cslib.DataStructure.Memory.FramedTriple.univ_of_realization`: a program specified in the older
  form (history, cost) as a framed triple over all of memory that fixes its result and state.

## Main definitions

* `region_omega`: closes address, region and word-size side conditions; `region_prune` clears the
  hypotheses that are not plain arithmetic and `region_simp` rewrites membership with the simp set
  `region_simps` before it calls the arithmetic closers.
* `framed_triple_step`, `framed_triple`, `framed_walk`, `framed_close`: one structural step, the
  walk of a `do` block, the walk that leaves every postcondition to the author, and the closer of
  the goals the walk leaves. The first three take an optional list of facts that rewrite the
  program before each step.

The rules and tactics are original infrastructure over the existing memory clients.
-/

public section

namespace Cslib.DataStructure.Memory.FramedTriple

open Cslib.WordRAM Cslib.WordRAM.Realization

variable {w : ℕ} {α β : Type} {s : State} {c c₁ c₂ : ℕ} {S S₁ : Set ℕ} {Q : α → State → Prop}

/-- Call a sub-program through its own framed triple, whose modifies-set lies in the caller's. The
continuation runs from every result and state the sub-program may reach, with its postcondition
and its finer frame. Costs add. -/
theorem call {p : Prog β} {k : β → Prog α} {Q₁ : β → State → Prop}
    (hp : FramedTriple w s p c₁ S₁ Q₁) (hS : S₁ ⊆ S)
    (hk : ∀ b t, Q₁ b t → Memory.Modifies S₁ s t → FramedTriple w t (k b) c₂ S Q) :
    FramedTriple w s (p >>= k) (c₁ + c₂) S Q :=
  bind_same (Triple.mono hp le_rfl fun b t ⟨hm, hq⟩ => ⟨hm.mono hS, hk b t hq hm⟩)

/-- Call a sub-program whose framed triple fixes its result `r` and final state `t`; the
continuation runs from them. `framed_triple` applies this rule with a triple from the local
context. -/
theorem call_eq {p : Prog β} {k : β → Prog α} {r : β} {t : State}
    (hp : FramedTriple w s p c₁ S₁ fun r' t' => r' = r ∧ t' = t) (hS : S₁ ⊆ S)
    (hk : FramedTriple w t (k r) c₂ S Q) : FramedTriple w s (p >>= k) (c₁ + c₂) S Q :=
  call hp hS fun _ _ h _ => h.1 ▸ h.2 ▸ hk

/-- Call a sub-program in tail position through its own framed triple, which fixes its result `r`
and final state `t`; the postcondition is checked there. `framed_triple` applies this rule with a
triple from the local context. -/
theorem call_eq_tail {p : Prog α} {r : α} {t : State}
    (hp : FramedTriple w s p c S₁ fun r' t' => r' = r ∧ t' = t) (hS : S₁ ⊆ S) (hQ : Q r t) :
    FramedTriple w s p c S Q :=
  (hp.frame_mono hS).mono le_rfl fun _ _ h => h.1 ▸ h.2 ▸ hQ

/-- Call a sub-program through its own framed triple and continue at the concrete result and
state that the realization interpreter assigns it, as a realization safety predicate that names
intermediate states requires. -/
theorem seq {p : Prog β} {k : β → Prog α} {Q₁ : β → State → Prop}
    (hp : FramedTriple w s p c₁ S₁ Q₁) (hS : S₁ ⊆ S)
    (hk : FramedTriple w ((spec 0).clientState s p) (k ((spec 0).clientResult s p)) c₂ S Q) :
    FramedTriple w s (p >>= k) (c₁ + c₂) S Q :=
  call_eq ((framedTriple_with_realization hp).mono le_rfl fun _ _ h => ⟨h.1, h.2.1⟩) hS hk

/-- A conditional whose branch costs combine by `max`. -/
theorem ite_max {cond : Prop} [Decidable cond] {p₁ p₂ : Prog α}
    (h₁ : cond → FramedTriple w s p₁ c₁ S Q) (h₂ : ¬cond → FramedTriple w s p₂ c₂ S Q) :
    FramedTriple w s (if cond then p₁ else p₂) (max c₁ c₂) S Q :=
  ite (fun h => (h₁ h).mono (le_max_left _ _) fun _ _ => id)
    fun h => (h₂ h).mono (le_max_right _ _) fun _ _ => id

/-- A dependent conditional whose branch costs combine by `max`. -/
theorem dite_max {cond : Prop} [Decidable cond] {p₁ : cond → Prog α} {p₂ : ¬cond → Prog α}
    (h₁ : ∀ h : cond, FramedTriple w s (p₁ h) c₁ S Q)
    (h₂ : ∀ h : ¬cond, FramedTriple w s (p₂ h) c₂ S Q) :
    FramedTriple w s (if h : cond then p₁ h else p₂ h) (max c₁ c₂) S Q :=
  dite (fun h => (h₁ h).mono (le_max_left _ _) fun _ _ => id)
    fun h => (h₂ h).mono (le_max_right _ _) fun _ _ => id

/-- Cells at or above the initial frontier are not allocated there, so a frame may drop them. A
sub-program that works in a block allocated by the caller is called with the block in the
caller's frame, which this rule then removes. -/
theorem drop_fresh {p : Prog α} (h : FramedTriple w s p c (S ∪ Set.Ici s.frontier) Q) :
    FramedTriple w s p c S Q :=
  Triple.mono h le_rfl fun _ _ ⟨hm, hq⟩ =>
    ⟨⟨hm.1, fun a ha haS => hm.2 a ha fun h => h.elim haS fun h' => absurd h' (not_le.2 ha)⟩, hq⟩

/-- Weaken a postcondition with the help of the triple's own frame, and enlarge the frame. -/
theorem weaken {p : Prog α} {Q₁ : α → State → Prop} (h : FramedTriple w s p c S₁ Q₁)
    (hS : S₁ ⊆ S) (hQ : ∀ r t, Q₁ r t → Memory.Modifies S₁ s t → Q r t) :
    FramedTriple w s p c S Q :=
  Triple.mono h le_rfl fun r t ⟨hm, hq⟩ => ⟨hm.mono hS, hQ r t hq hm⟩

/-- A framed triple meets any safety predicate that its admissible history implies. A realization
safety predicate that ends in the program's `ValidHistory` is proved this way alongside the
triple. -/
theorem safe_and {p : Prog α} {P : Prop} (h : FramedTriple w s p c S Q)
    (hP : (spec w).ValidHistory s ((spec w).clientHistory s p) → P) :
    P ∧ FramedTriple w s p c S Q :=
  ⟨hP h.validHistory, h⟩

/-- Name the result `r` and final state `t` of a program from its framed triple: the triple then
fixes them, in the form `FramedTriple.call_eq` and `framed_triple` take from the local context,
and they carry the triple's frame and postcondition. -/
theorem exists_eq {p : Prog α} (h : FramedTriple w s p c S Q) :
    ∃ r t, (spec 0).clientResult s p = r ∧ (spec 0).clientState s p = t ∧
      FramedTriple w s p c S (fun r' t' => r' = r ∧ t' = t) ∧ Memory.Modifies S s t ∧ Q r t := by
  obtain ⟨-, -, hm, hq⟩ := framedTriple_iff_realization.mp h
  exact ⟨_, _, rfl, rfl, (framedTriple_with_realization h).mono le_rfl fun _ _ h => ⟨h.1, h.2.1⟩,
    hm, hq⟩

/-- **Bounded iteration.** Each of the `n` steps, run from a state satisfying the invariant and
reached from `s` within the frame `S`, meets the body's realization safety predicate and a framed
triple of cost `c` re-establishing the invariant. The loop then meets its iteration safety
predicate and a framed triple of cost `c * n` whose postcondition follows from the final invariant
and the loop's frame. Unlike `iterate_framedTriple_of_step`, the invariant need not restate the
frame of the loop so far. -/
theorem iterate {δ σ : Type} {body : δ × σ → Prog σ} {safe : ℕ → δ × σ → State → Prop} {d : δ}
    {n : ℕ} {a₀ : σ} {Q : σ → State → Prop} (inv : ℕ → σ → State → Prop) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < n, ∀ a t, inv k a t → Memory.Modifies S s t →
      safe w (d, a) t ∧ FramedTriple w t (body (d, a)) c S (inv (k + 1)))
    (hpost : ∀ a t, inv n a t → Memory.Modifies S s t → Q a t) :
    iterationSafe body safe w d n a₀ s ∧
      FramedTriple w s (Realization.iterate body d n a₀) (c * n) S Q := by
  obtain ⟨hsafe, h⟩ := iterate_framedTriple_of_step body safe w d c n
    (fun k a t => inv k a t ∧ Memory.Modifies S s t) S
    (fun k hk a t ⟨hi, hm⟩ => by
      obtain ⟨hs, hft⟩ := hstep k hk a t hi hm
      exact ⟨fun _ => hs, Triple.mono hft le_rfl fun _ _ ⟨hm', hi'⟩ => ⟨hm', hi', hm.trans hm'⟩⟩)
    a₀ s ⟨h₀, Modifies.refl S s⟩
  exact ⟨hsafe, h.mono le_rfl fun a t ⟨hi, hm⟩ => hpost a t hi hm⟩

/-- **Bounded iteration amortized by a potential of the loop state.** As `FramedTriple.iterate`,
but step `k`, run from `a` and `t`, meets a framed triple of some cost `c'` whose postcondition
gives the next invariant together with `c' + Φ (k + 1) a' t' ≤ Φ k a t + B` at the result `a'` and
state `t'` it reaches. The loop costs `Φ 0 a₀ s + B * n`. -/
theorem iterate_state_potential {δ σ : Type} {body : δ × σ → Prog σ}
    {safe : ℕ → δ × σ → State → Prop} {d : δ} {n B : ℕ} {a₀ : σ} {Q : σ → State → Prop}
    (Φ : ℕ → σ → State → ℕ) (inv : ℕ → σ → State → Prop) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < n, ∀ a t, inv k a t → Memory.Modifies S s t →
      safe w (d, a) t ∧ ∃ c', FramedTriple w t (body (d, a)) c' S fun a' t' =>
        inv (k + 1) a' t' ∧ c' + Φ (k + 1) a' t' ≤ Φ k a t + B)
    (hpost : ∀ a t, inv n a t → Memory.Modifies S s t → Q a t) :
    iterationSafe body safe w d n a₀ s ∧
      FramedTriple w s (Realization.iterate body d n a₀) (Φ 0 a₀ s + B * n) S Q := by
  obtain ⟨hsafe, hv, hc, hm, hi, hm'⟩ := iterate_potential_spec body safe w d B n
    (fun k a t => inv k a t ∧ Memory.Modifies S s t) Φ S
    (fun k hk a t ⟨hi, hm⟩ => by
      obtain ⟨hs, c', hft⟩ := hstep k hk a t hi hm
      obtain ⟨hv, hc, hm', hi', hle⟩ := framedTriple_iff_realization.mp hft
      exact ⟨hs, hv, by omega, hm', hi', hm.trans hm'⟩)
    a₀ s ⟨h₀, Modifies.refl S s⟩
  exact ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, by omega, hm, hpost _ _ hi hm'⟩⟩

/-- **Bounded iteration with a worst-case step bound and a residual potential.** As
`FramedTriple.iterate`, each of the `n` steps meets a framed triple of worst-case cost `c` whose
postcondition gives the next invariant together with
`memoryCost (body (d, a)) t + Φ (k + 1) a' t' ≤ Φ k a t + B`. The loop meets `iterationSafe` and a
framed triple of cost `c * n`, and `hpost` also receives the telescoped potential bound retaining
the final potential `Φ n a t` (unlike `iterate_state_potential`, which drops it). -/
theorem iterate_with_potential {δ σ : Type} {body : δ × σ → Prog σ}
    {safe : ℕ → δ × σ → State → Prop} {d : δ} {n B : ℕ} {a₀ : σ} {Q : σ → State → Prop}
    (Φ : ℕ → σ → State → ℕ) (inv : ℕ → σ → State → Prop) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < n, ∀ a t, inv k a t → Memory.Modifies S s t →
      safe w (d, a) t ∧ FramedTriple w t (body (d, a)) c S fun a' t' =>
        inv (k + 1) a' t' ∧ memoryCost (body (d, a)) t + Φ (k + 1) a' t' ≤ Φ k a t + B)
    (hpost : ∀ a t, inv n a t → Memory.Modifies S s t →
      memoryCost (Realization.iterate body d n a₀) s + Φ n a t ≤ Φ 0 a₀ s + B * n → Q a t) :
    iterationSafe body safe w d n a₀ s ∧
      FramedTriple w s (Realization.iterate body d n a₀) (c * n) S Q := by
  induction n generalizing a₀ s inv Φ Q with
  | zero =>
    refine ⟨trivial, FramedTriple.pure (hpost a₀ s h₀ (Modifies.refl S s) ?_)⟩
    simp only [Realization.iterate, memoryCost_pure, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
      le_refl]
  | succ n ih =>
    obtain ⟨hs₁, hft₁⟩ := hstep 0 (Nat.zero_lt_succ n) a₀ s h₀ (Modifies.refl S s)
    obtain ⟨a₁, s₁, hr₁, hst₁, heq₁, hm₁, hi₁, hpot₁⟩ := hft₁.exists_eq
    obtain ⟨hs₂, hft₂⟩ := ih (fun k => Φ (k + 1)) (fun k => inv (k + 1)) hi₁
      (fun k hk a t hi hm => hstep (k + 1) (Nat.succ_lt_succ hk) a t hi (hm₁.trans hm))
      (fun a t hi hm (hpot₂ : memoryCost _ _ + Φ (n + 1) a t ≤ Φ (0 + 1) a₁ s₁ + B * n) =>
        hpost a t hi (hm₁.trans hm) (by
          rw [Realization.iterate, memoryCost_bind', hr₁, hst₁, Nat.mul_succ]
          omega))
    refine ⟨⟨hs₁, by rwa [hr₁, hst₁]⟩, ?_⟩
    exact (heq₁.call_eq (k := fun a => Realization.iterate body d n a) Set.Subset.rfl hft₂).mono
      (by rw [Nat.mul_succ, Nat.add_comm]) fun _ _ => id

/-- **Bounded iteration amortized by a potential of the step index.** As
`FramedTriple.iterate`, but step `k` meets a framed triple of some cost `c'` with
`c' + Φ (k + 1) ≤ Φ k + B`, and the loop costs `Φ 0 + B * n`. -/
theorem iterate_potential {δ σ : Type} {body : δ × σ → Prog σ}
    {safe : ℕ → δ × σ → State → Prop} {d : δ} {n B : ℕ} {a₀ : σ} {Q : σ → State → Prop}
    (Φ : ℕ → ℕ) (inv : ℕ → σ → State → Prop) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < n, ∀ a t, inv k a t → Memory.Modifies S s t →
      safe w (d, a) t ∧ ∃ c', c' + Φ (k + 1) ≤ Φ k + B ∧
        FramedTriple w t (body (d, a)) c' S (inv (k + 1)))
    (hpost : ∀ a t, inv n a t → Memory.Modifies S s t → Q a t) :
    iterationSafe body safe w d n a₀ s ∧
      FramedTriple w s (Realization.iterate body d n a₀) (Φ 0 + B * n) S Q :=
  iterate_state_potential (fun k _ _ => Φ k) inv h₀ (fun k hk a t hi hm =>
    let ⟨hs, c', hle, hft⟩ := hstep k hk a t hi hm
    ⟨hs, c', hft.mono le_rfl fun _ _ h => ⟨h, hle⟩⟩) hpost

/-- **Bounded iteration with varying step costs.** As `FramedTriple.iterate`, but step `k` meets a
framed triple of cost `cost k`, and the loop costs `∑ k ∈ Finset.range n, cost k`. -/
theorem iterate_sum {δ σ : Type} {body : δ × σ → Prog σ} {safe : ℕ → δ × σ → State → Prop}
    {d : δ} {n : ℕ} {a₀ : σ} {Q : σ → State → Prop} (cost : ℕ → ℕ)
    (inv : ℕ → σ → State → Prop) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < n, ∀ a t, inv k a t → Memory.Modifies S s t →
      safe w (d, a) t ∧ FramedTriple w t (body (d, a)) (cost k) S (inv (k + 1)))
    (hpost : ∀ a t, inv n a t → Memory.Modifies S s t → Q a t) :
    iterationSafe body safe w d n a₀ s ∧
      FramedTriple w s (Realization.iterate body d n a₀) (∑ k ∈ Finset.range n, cost k) S Q := by
  simpa using iterate_potential (B := 0) (fun k => ∑ j ∈ Finset.Ico k n, cost j) inv h₀
    (fun k hk a t hi hm => ⟨(hstep k hk a t hi hm).1, cost k,
      (Finset.sum_eq_sum_Ico_succ_bot hk cost).ge, (hstep k hk a t hi hm).2⟩) hpost

/-- Allocate a dirty block of `k` cells at a frontier `fr` known by an equation, then continue
from the enlarged state with the block `⟨fr, k⟩`. Stating the frontier as `fr` avoids rewriting a
frontier expression inside the program. -/
theorem allocBlockDirty_bind_at {k fr : ℕ} {next : Block → Prog α} (hfr : s.frontier = fr)
    (hk : Fits w (fr + k)) (h : FramedTriple w ⟨s.mem, fr + k⟩ (next ⟨fr, k⟩) c S Q) :
    FramedTriple w s (Memory.allocBlockDirty k >>= next) (c + 1) S Q := by
  subst hfr; exact allocBlockDirty_bind hk h

/-- A framed triple whose postcondition keeps the frontier gives the older form of a memory
specification: an admissible history, the cost bound, the unchanged frontier, every changed cell
in `S`, and the postcondition, read through the realization interpreter. -/
theorem realization_of_frontier_eq {p : Prog α}
    (h : FramedTriple w s p c S fun r s' => s'.frontier = s.frontier ∧ Q r s') :
    (spec w).ValidHistory s ((spec w).clientHistory s p) ∧ memoryCost p s ≤ c ∧
    let s' := (spec 0).clientState s p
    s'.frontier = s.frontier ∧ (∀ a, s'.mem a ≠ s.mem a → a ∈ S) ∧
    Q ((spec 0).clientResult s p) s' := by
  obtain ⟨hv, hc, -, hfr, hq⟩ := framedTriple_iff_realization.mp h
  refine ⟨hv, hc, hfr, fun a ha => by_contra fun haS => ha ?_, hq⟩
  rw [← clientState_width w] at hfr ⊢
  exact h.mem_eq_of_frontier_eq hfr a haS

/-- A program specified in the older form (admissible history, unchanged frontier, every changed
cell in `S`) meets a framed triple at its own cost that fixes its result and final state, so that
`FramedTriple.call_eq` can call it. -/
theorem of_realization {p : Prog α}
    (hv : (spec w).ValidHistory s ((spec w).clientHistory s p))
    (hfr : ((spec 0).clientState s p).frontier = s.frontier)
    (hS : ∀ a, ((spec 0).clientState s p).mem a ≠ s.mem a → a ∈ S) :
    FramedTriple w s p (memoryCost p s) S fun r t =>
      r = (spec 0).clientResult s p ∧ t = (spec 0).clientState s p :=
  framedTriple_iff_realization.mpr
    ⟨hv, le_rfl, ⟨hfr.ge, fun a _ haS => by_contra fun h => haS (hS a h)⟩, rfl, rfl⟩

/-- A read-only program specified in the older form (admissible history, unchanged state, result
`r`, cost at most `c`) meets a framed triple with an empty frame that fixes its result and leaves
the state unchanged, so that `FramedTriple.call_eq` and `framed_triple` can call it. -/
theorem of_readOnly {p : Prog α} {r : α}
    (hv : (spec w).ValidHistory s ((spec w).clientHistory s p))
    (hst : (spec 0).clientState s p = s) (hr : (spec 0).clientResult s p = r)
    (hc : memoryCost p s ≤ c) : FramedTriple w s p c ∅ fun r' t => r' = r ∧ t = s :=
  framedTriple_iff_realization.mpr ⟨hv, hc, by rw [hst]; exact .refl _ _, hr, hst⟩

/-- A program specified in the older form (admissible history, cost at most `c`, result `r`, final
state `t`) meets a framed triple over all of memory that fixes its result and final state; no
frame or frontier fact is needed, since no program lowers the frontier. -/
theorem univ_of_realization {p : Prog α} {r : α} {t : State}
    (hv : (spec w).ValidHistory s ((spec w).clientHistory s p)) (hc : memoryCost p s ≤ c)
    (hr : (spec 0).clientResult s p = r) (ht : (spec 0).clientState s p = t) :
    FramedTriple w s p c Set.univ fun r' t' => r' = r ∧ t' = t :=
  framedTriple_iff_realization.mpr
    ⟨hv, hc, ⟨frontier_le_clientState (w := 0) s p, fun _ _ h => (h trivial).elim⟩, hr, ht⟩

end Cslib.DataStructure.Memory.FramedTriple

public meta section

namespace Cslib.WordRAM.Realization.FramedLoop

open Lean Meta Elab Tactic

/-- Whether `e` is a proposition that linear arithmetic reads as it stands: an equation,
disequation or comparison of natural numbers or integers, a word-size bound `Fits w v`, a
membership `x ∈ S` that interval simplification turns into one of these, or a propositional
combination of these, without quantifiers. -/
private partial def isPlainArith (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  let isNum (α : Expr) : Bool := α.isConstOf ``Nat || α.isConstOf ``Int
  match_expr e with
  | Eq α _ _ => return isNum α
  | Ne α _ _ => return isNum α
  | LE.le α _ _ _ => return isNum α
  | LT.lt α _ _ _ => return isNum α
  | GE.ge α _ _ _ => return isNum α
  | GT.gt α _ _ _ => return isNum α
  | Membership.mem _ _ _ _ _ => return true
  | Not p => isPlainArith p
  | And p q => return (← isPlainArith p) && (← isPlainArith q)
  | Or p q => return (← isPlainArith p) && (← isPlainArith q)
  | Iff p q => return (← isPlainArith p) && (← isPlainArith q)
  | True => return true
  | False => return true
  | _ =>
    match e with
    | .forallE _ p q _ => return !q.hasLooseBVars && (← isPlainArith p) && (← isPlainArith q)
    | _ => return e.isAppOf ``Cslib.WordRAM.Fits

/-- Clear every hypothesis that is a proposition other than plain arithmetic (comparisons of
natural numbers or integers, word-size bounds `Fits w v`, and their quantifier-free combinations),
so that the arithmetic closers of `region_omega` see only the facts they can use. -/
elab (name := regionPrune) "region_prune" : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut drop : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if ← isProp d.type then
      unless ← isPlainArith d.type do drop := drop.push d.fvarId
  g.tryClearMany drop

/-- The local definitions that `region_simp` unfolds: all of them except a definition whose type
is a structure other than `Set` and `Fin` (a memory state, a record) and whose value is neither a
constructor application nor written out in `types` or in another local definition. Unfolding such
a definition, as a `set t := …` naming the state after a call, copies a large term into every fact
that names it, while `omega` reads `t.frontier` and the copy alike as an unknown. -/
private def regionLets (types : Array Expr) : MetaM FVarIdSet := do
  let env ← getEnv
  let lets ← ((← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || !d.isLet then acc else acc.push d).mapM fun d =>
    return (d, ← instantiateMVars d.value)
  let mut out : FVarIdSet := {}
  for (d, value) in lets do
    let unfold ← do
      let .const name _ := (← whnfR (← instantiateMVars d.type)).getAppFn | pure true
      if !isStructure env name || isClass env name || name == ``Set || name == ``Fin then
        pure true
      else if ← isConstructorApp (← whnfCore value) then pure true
      else
        pure (types.any value.occurs ||
          lets.any fun (d', v') => d'.fvarId != d.fvarId && value.occurs v')
    if unfold then out := out.insert d.fvarId
  return out

/-- Rewrite the goal and the propositional hypotheses with the simp set `region_simps` (interval
membership and the region definitions of a development), unfolding the local definitions that
`regionLets` selects, with no default simprocs. It never fails. -/
elab (name := regionSimp) "region_simp" : tactic => liftMetaTactic fun g => g.withContext do
  let hyps ← g.getNondepPropHyps
  let types ← (#[← g.getType] ++ (← hyps.mapM (·.getType))).mapM instantiateMVars
  let lets ← regionLets types
  let some ext ← getSimpExtension? `region_simps
    | throwError "region_simp: the simp set `region_simps` is not registered"
  let thms := lets.foldl (init := ({} : SimpTheorems)) fun thms x => thms.addLetDeclToUnfold x
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms, ← ext.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let ctx := ctx.setZetaDeltaSet lets {}
  match ← simpGoal g ctx #[] (fvarIdsToSimp := hyps) with
  | (none, _) => return []
  | (some (_, g), _) => return [g]

end Cslib.WordRAM.Realization.FramedLoop

end

attribute [region_simps] Set.mem_Ico Set.mem_Iio Set.mem_Ici Set.mem_union Set.mem_insert_iff
  Set.mem_singleton_iff Set.mem_ofPred_eq Set.mem_univ Set.mem_empty_iff_false or_true true_or

namespace Cslib.WordRAM.Realization.FramedLoop

/-- Close an address, region or word-size side condition: `a < s.frontier`, `a ∈ S`, `a ∉ S`,
`S ⊆ T` for regions built from `Set.Ico`, `∪`, `insert`, singletons and set-builder intervals, or
`Fits w v`. It keeps only the plain arithmetic hypotheses (`region_prune`), unfolds interval
membership, the region definitions tagged `@[region_simps]`, structure projections and local `let`
definitions (so a region may be named by a `let`) other than a memory state or record named by a
`set` (`region_simp`), and closes the goal by `omega`, by `fits`, or by `wram_omega` over the
`@[wram_arith]` layout definitions and the local definitions in context. A goal `S ⊆ T` is
introduced first. -/
macro (name := regionOmega) "region_omega" : tactic => `(tactic|
  first
  | assumption
  | (intro _ _
     region_prune
     region_simp <;>
     first
     | omega
     | wram_omega_silent)
  | (region_prune
     region_simp <;>
     first
     | omega
     | fits
     | wram_omega_silent))

/-- A primitive step of `framed_triple_step`: a read, write, allocation or return, with its side
conditions tried by `region_omega`. -/
macro (name := framedTriplePrim) "framed_triple_prim" : tactic => `(tactic|
  first
  | (eapply Cslib.DataStructure.Memory.FramedTriple.read_bind; on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.write_bind_of_mem
     on_goal 3 => try region_omega
     on_goal 2 => try region_omega
     on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.read; on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.write
     on_goal 3 => try region_omega
     on_goal 2 => try region_omega
     on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.allocDirty_bind; on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.alloc_bind; on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.allocBlockDirty_bind
     on_goal 1 => try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.allocBlock_bind; on_goal 1 => try region_omega)
  | eapply Cslib.DataStructure.Memory.FramedTriple.pure (c := 0))

/-- One structural step of `framed_triple` on the main goal. A read, write, allocation or return
that appears literally is taken by its primitive rule; a call of a sub-program goes through a
framed triple for it in the local context (`FramedTriple.call_eq` when the triple fixes the
result and final state, `FramedTriple.seq` otherwise, and `FramedTriple.call_eq_tail` for a call
in tail position); then conditionals; and only then a
primitive rule up to unfolding of definitions, which enters a sub-program that has no triple in
context. Side conditions are tried with `region_omega` and left open otherwise.

`framed_triple_step [h₁, …, hₙ]` first rewrites the program of a `Memory.FramedTriple` goal by
`simp only [↓reduceIte, ↓reduceDIte, h₁, …, hₙ]` and counts that as the step when it changes the
program; otherwise it takes the structural step. The facts rewrite a value read earlier into the
form that a later call's triple or a later bound uses, and settle each conditional that they decide,
so that the dead branch is not walked. Only the program is rewritten, never the state or the
postcondition. -/
syntax (name := framedTripleStep) "framed_triple_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? :
  tactic

macro_rules
  | `(tactic| framed_triple_step [$hs,*]) => `(tactic|
    first
    | (guard_target =~ Cslib.DataStructure.Memory.FramedTriple _ _ _ _ _ _
       fail_if_no_progress conv => arg 3; simp only [↓reduceIte, ↓reduceDIte, $hs,*])
    | framed_triple_step)
  | `(tactic| framed_triple_step) => `(tactic|
  first
  | with_reducible framed_triple_prim
  | (eapply Cslib.DataStructure.Memory.FramedTriple.call_eq
     on_goal 1 => assumption
     on_goal 1 => first | exact subset_rfl | exact Set.empty_subset _ | try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.seq
     on_goal 1 => assumption
     on_goal 1 => first | exact subset_rfl | exact Set.empty_subset _ | try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.call_eq_tail
     on_goal 1 => assumption
     on_goal 1 => first | exact subset_rfl | exact Set.empty_subset _ | try region_omega)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.ite_max <;> intro)
  | (eapply Cslib.DataStructure.Memory.FramedTriple.dite_max <;> intro)
  | framed_triple_prim)

/-- Close a goal left by `framed_triple`, all or nothing: by reducible `rfl`, by `omega` (after
`dsimp only` if needed, which reduces structure projections), by `True.intro` up to unfolding, by an
assumption, by `rfl`, or by splitting a conjunction and closing each part the same way. Unlike
`trivial` it never tries `decide` or `contradiction`, which are slow to fail on large invariants. -/
syntax (name := framedClose) "framed_close" : tactic

macro_rules
  | `(tactic| framed_close) => `(tactic|
    first
    | with_reducible rfl
    | omega
    | (dsimp only; omega)
    | exact True.intro
    | assumption
    | rfl
    | (apply And.intro <;> framed_close))

/-- Walk the `do` block of a `Memory.FramedTriple` goal with `framed_triple_step`. The cost is
synthesized and compared with the stated bound at the end by `omega`; side conditions are tried
with `region_omega`; postconditions are tried with `framed_close`, and the remaining goals are left
to the author in the order of the program. A sub-program call is taken through a triple for it in
the local context; a call whose continuation needs the sub-program's postcondition at an arbitrary
result is composed with `FramedTriple.call` by hand.

`framed_triple [h₁, …, hₙ]` walks with `framed_triple_step [h₁, …, hₙ]`: before each step the
program is rewritten by `simp only` with the facts, so that a value read mid-walk takes the form a
later call's triple expects and a conditional that an earlier result decides loses its dead
branch. -/
syntax (name := framedTriple) "framed_triple" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| framed_triple $[[$hs,*]]?) => `(tactic|
  focus
    eapply Cslib.DataStructure.Memory.FramedTriple.mono (hQ := fun _ _ => id)
    on_goal 1 => (try dsimp only); repeat' framed_triple_step $[[$hs,*]]?
    all_goals try framed_close)

/-- `framed_triple` without its attempts on the postconditions: walk the `do` block with
`framed_triple_step`, compare the synthesized cost with the stated bound by `omega`, and leave every
postcondition to the author. Use it when the postconditions are large invariants, on which even
failing closers cost time. `framed_walk [h₁, …, hₙ]` rewrites the program with the facts before
each step, as `framed_triple [h₁, …, hₙ]` does. -/
syntax (name := framedWalk) "framed_walk" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| framed_walk $[[$hs,*]]?) => `(tactic|
  focus
    eapply Cslib.DataStructure.Memory.FramedTriple.mono (hQ := fun _ _ => id)
    on_goal 1 => (try dsimp only); repeat' framed_triple_step $[[$hs,*]]?
    on_goal -1 => omega)

end Cslib.WordRAM.Realization.FramedLoop
