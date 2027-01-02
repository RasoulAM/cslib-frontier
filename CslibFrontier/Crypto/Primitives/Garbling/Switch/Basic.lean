/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Set.Insert

/-!
# Switch systems

Switch systems are the circuit model of Heath's arithmetic garbling [Heath2024]. A switch system
over a commutative ring `R` has `n` input wires and `N` internal wires carrying values in `R`, and
a list of gates of three kinds:

* an *affine* gate `out := ∑ c • w + b` over earlier wires;
* a *switch* `(src, out, ctrl)`: the control wire `ctrl` carries a bit, and when it is `0` the
  switch is closed and forces `out = src`; when it is `1` the switch is open and imposes nothing;
* a *join* `(left, right)`, which forces `left = right`.

Joins and closed switches act in both directions, so a switch system is a constraint system
rather than a straight-line program: an assignment `σ` of values to wires *satisfies* the system
on input `x` when it agrees with `x` on the input wires, every control wire carries `0` or `1`
and every gate's constraint holds (`SwitchSystem.Satisfies`). Values are found by propagation: a
sweep visits the gates in order and fills in each value a gate determines from known ones
(`SwitchSystem.sweep`), and `SwitchSystem.solve` repeats the sweep once per wire. Propagation is
sound: every value it finds agrees with each satisfying assignment (`SwitchSystem.solve_sound`).

A system is *well formed* when each gate reads only input wires and wires written by earlier
gates, and each internal wire is written at most once (`SwitchSystem.WellFormed`); affine gates
and switches write their output wire, joins write nothing. The garbler of
`Garbling.Switch.Garble` relies on this order.

The source is Heath's §3.2 (ePrint 2024/139): `SwitchGate` and `SwitchSystem` model the gates of
Definition 4, and `SwitchSystem.Satisfies` together with propagation models the legality
distinction of Definition 6 (a legal system has exactly one satisfying assignment, and
propagation finds it).

This differs from Heath's switch systems in four ways. Heath allows wires of different bit widths
`ℤ_{2^k}` with modular reduction and division gates between them; this file has a single value
ring `R` and no width-changing gates. Heath's gates may have several outputs and his affine gates
propagate in every direction, solving any unknown wire from the others; here every gate has a
single output and propagation through an affine gate computes only its output. Finally, Heath's
legality condition (a unique satisfying assignment found by propagation) is replaced, in the
results that use it, by an arbitrary satisfying assignment `σ`.

## Main definitions

* `Cslib.Crypto.Garbling.SwitchGate`, `Cslib.Crypto.Garbling.SwitchSystem`: gates and systems.
* `Cslib.Crypto.Garbling.SwitchSystem.Satisfies`: satisfying assignments.
* `Cslib.Crypto.Garbling.SwitchSystem.WellFormed`: definition before use, single assignment.
* `Cslib.Crypto.Garbling.SwitchSystem.sweep`, `Cslib.Crypto.Garbling.SwitchSystem.solve`:
  propagation, backed in compiled code by `Vector`-materialized `@[csimp]` implementations
  (`sweepGatesImpl`, `sweepImpl`, `solveImpl`) reusing shared wire-vector operations
  (`wireVecGet`, `wireVecSet`, `wireVecOfFn`, `wireVecIterate`).
* `Cslib.Crypto.Garbling.SwitchSystem.controls`: the control bit of each gate under an
  assignment.

## Main results

* `Cslib.Crypto.Garbling.SwitchGate.propagate_sound`,
  `Cslib.Crypto.Garbling.SwitchSystem.sweepGates_sound`: propagation steps keep known values in
  agreement with a satisfying assignment.
* `Cslib.Crypto.Garbling.SwitchSystem.solve_sound`: propagation agrees with every satisfying
  assignment.
* `Cslib.Crypto.Garbling.SwitchSystem.sweepGates_eq_sweepGatesImpl`,
  `Cslib.Crypto.Garbling.SwitchSystem.sweep_eq_sweepImpl`,
  `Cslib.Crypto.Garbling.SwitchSystem.solve_eq_solveImpl`: unconditional `@[csimp]`
  compiler-replacement equalities eliminating thunk stacking during propagation.

## References

* [D. Heath, *Efficient Arithmetic in Garbled Circuits*][Heath2024]
-/

public section

namespace Cslib.Crypto.Garbling

variable {n N : ℕ} {R : Type}

/-- A gate of a switch system with `n` input wires and `N` internal wires. Input wires are
`Sum.inl i` and internal wires `Sum.inr j`; only internal wires are written. -/
inductive SwitchGate (n N : ℕ) (R : Type) where
  /-- `out := ∑ c • w + const` over the listed `(w, c)`. -/
  | affine (terms : List ((Fin n ⊕ Fin N) × R)) (const : R) (out : Fin N)
  /-- When `ctrl` carries `0`, `out = src`; when it carries `1`, no constraint. -/
  | switch (src : Fin n ⊕ Fin N) (out : Fin N) (ctrl : Fin n ⊕ Fin N)
  /-- `left = right`. -/
  | join (left right : Fin n ⊕ Fin N)

namespace SwitchGate

/-- The weighted sum `∑ c • a w` of a list of terms. -/
@[expose] def termSum {M : Type} [AddCommMonoid M] [SMul R M] (a : Fin n ⊕ Fin N → M)
    (terms : List ((Fin n ⊕ Fin N) × R)) : M :=
  (terms.map fun p => p.2 • a p.1).sum

/-- Weighted sums agree for value maps that agree on every listed wire. -/
theorem termSum_congr {M : Type} [AddCommMonoid M] [SMul R M] {a a' : Fin n ⊕ Fin N → M}
    (terms : List ((Fin n ⊕ Fin N) × R)) (h : ∀ p ∈ terms, a p.1 = a' p.1) :
    termSum a terms = termSum a' terms :=
  congrArg List.sum (List.map_congr_left fun p hp => by rw [h p hp])

/-- The constraint of a gate on an assignment of values to wires. -/
@[expose] def Holds [Semiring R] (σ : Fin n ⊕ Fin N → R) : SwitchGate n N R → Prop
  | affine terms b y => σ (.inr y) = termSum σ terms + b
  | switch x y c => (σ c = 0 ∨ σ c = 1) ∧ (σ c = 0 → σ (.inr y) = σ x)
  | join x y => σ x = σ y

/-- Whether a gate is an open switch under `σ`: a switch whose control value is not `0`. -/
@[expose] def isOpen [Zero R] [DecidableEq R] (σ : Fin n ⊕ Fin N → R) : SwitchGate n N R → Bool
  | switch _ _ c => decide (σ c ≠ 0)
  | _ => false

/-- The wires a gate reads. -/
def reads : SwitchGate n N R → List (Fin n ⊕ Fin N)
  | affine terms _ _ => terms.map Prod.fst
  | switch x _ c => [x, c]
  | join x y => [x, y]

/-- The wires known to be defined after a gate, given those defined before it. -/
@[expose] def define (D : Set (Fin n ⊕ Fin N)) : SwitchGate n N R → Set (Fin n ⊕ Fin N)
  | affine _ _ y => insert (.inr y) D
  | switch _ y _ => insert (.inr y) D
  | join _ _ => D

/-- Wires defined before a gate stay defined after it. -/
theorem mem_define_of_mem {D : Set (Fin n ⊕ Fin N)} {w : Fin n ⊕ Fin N} (g : SwitchGate n N R)
    (hw : w ∈ D) : w ∈ g.define D := by
  cases g <;> simp only [define] <;> first | exact Set.mem_insert_of_mem _ hw | exact hw

/-- A gate is well placed after the defined wires `D`: it reads only defined wires, and its
output, if any, is not yet defined. -/
@[expose] def WellPlaced (D : Set (Fin n ⊕ Fin N)) : SwitchGate n N R → Prop
  | affine terms _ y => (∀ p ∈ terms, p.1 ∈ D) ∧ Sum.inr y ∉ D
  | switch x y c => x ∈ D ∧ c ∈ D ∧ Sum.inr y ∉ D
  | join x y => x ∈ D ∧ y ∈ D

/-- The weighted sum of the known values of the terms, if all are known. -/
@[expose] def knownSum {M : Type} [AddCommMonoid M] [SMul R M] (st : Fin n ⊕ Fin N → Option M) :
    List ((Fin n ⊕ Fin N) × R) → Option M
  | [] => some 0
  | (w, c) :: ts => match st w, knownSum st ts with
    | some a, some s => some (c • a + s)
    | _, _ => none

/-- One propagation step through a gate: fill in a value the gate determines from known
values. A switch is used only when its control value is known to be `0`. -/
@[expose] def propagate [Semiring R] [DecidableEq R] (st : Fin n ⊕ Fin N → Option R) :
    SwitchGate n N R → Fin n ⊕ Fin N → Option R
  | affine terms b y => match st (.inr y), knownSum st terms with
    | none, some s => Function.update st (.inr y) (some (s + b))
    | _, _ => st
  | switch x y c => if st c = some 0 then
      match st x, st (.inr y) with
      | some v, none => Function.update st (.inr y) (some v)
      | none, some v => Function.update st x (some v)
      | _, _ => st
    else st
  | join x y => match st x, st y with
    | some v, none => Function.update st y (some v)
    | none, some v => Function.update st x (some v)
    | _, _ => st

end SwitchGate

/-- A switch system: `n` input wires, `N` internal wires, a list of gates over `R`, and `m`
output wires. -/
structure SwitchSystem (n m N : ℕ) (R : Type) where
  /-- The gates, in order. -/
  gates : List (SwitchGate n N R)
  /-- The output wires. -/
  output : Fin m → Fin n ⊕ Fin N

namespace SwitchSystem

variable {m : ℕ}

/-- `σ` satisfies `S` on input `x`: it agrees with `x` on the input wires and satisfies every
gate. -/
@[expose] def Satisfies [Semiring R] (S : SwitchSystem n m N R) (x : Fin n → R)
    (σ : Fin n ⊕ Fin N → R) : Prop :=
  (∀ i, σ (.inl i) = x i) ∧ ∀ g ∈ S.gates, g.Holds σ

/-- The control bit of each gate under `σ`: whether it is an open switch, that is, a switch whose
control value is not `0`. -/
@[expose]
def controls [Zero R] [DecidableEq R] (S : SwitchSystem n m N R) (σ : Fin n ⊕ Fin N → R) :
    List Bool :=
  S.gates.map (SwitchGate.isOpen σ)

/-- Gates `gs` are well placed in order, starting from the defined wires `D`. -/
@[expose] def WellFormedFrom : Set (Fin n ⊕ Fin N) → List (SwitchGate n N R) → Prop
  | _, [] => True
  | D, g :: gs => g.WellPlaced D ∧ WellFormedFrom (g.define D) gs

/-- Every gate reads only input wires and wires written by earlier gates, and every internal
wire is written at most once. -/
@[expose] def WellFormed (S : SwitchSystem n m N R) : Prop :=
  WellFormedFrom (Set.range Sum.inl) S.gates

/-- Read wire `w` from a flat `(n + N)`-element `Vector` storing input wires first and internal
wires after. -/
@[expose, inline] def wireVecGet {α : Type} (v : Vector α (n + N)) : Fin n ⊕ Fin N → α
  | .inl i => v[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n N))
  | .inr j => v[n + j.val]'(Nat.add_lt_add_left j.isLt n)

/-- Update wire `w` in a flat `(n + N)`-element wire `Vector` (in place when uniquely owned). -/
@[expose, inline] def wireVecSet {α : Type} (v : Vector α (n + N)) :
    Fin n ⊕ Fin N → α → Vector α (n + N)
  | .inl i, a => v.set i.val a (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n N))
  | .inr j, a => v.set (n + j.val) a (Nat.add_lt_add_left j.isLt n)

/-- Materialize a wire map `Fin n ⊕ Fin N → α` into a flat `(n + N)`-element `Vector`. -/
@[expose, inline] def wireVecOfFn {α : Type} (st : Fin n ⊕ Fin N → α) : Vector α (n + N) :=
  Vector.ofFn (Fin.addCases (fun i => st (.inl i)) (fun j => st (.inr j)))

/-- Reading back a materialized wire `Vector` recovers the original wire map. -/
@[simp] theorem wireVecGet_ofFn {α : Type} (st : Fin n ⊕ Fin N → α) :
    wireVecGet (wireVecOfFn st) = st := by
  funext w
  cases w with
  | inl i =>
    simp only [wireVecGet, wireVecOfFn, Vector.getElem_ofFn]
    exact Fin.addCases_left (motive := fun _ => α) (left := fun k => st (.inl k))
      (right := fun k => st (.inr k)) i
  | inr j =>
    simp only [wireVecGet, wireVecOfFn, Vector.getElem_ofFn]
    exact Fin.addCases_right (motive := fun _ => α) (left := fun k => st (.inl k))
      (right := fun k => st (.inr k)) j

/-- Updating a flat wire `Vector` corresponds to `Function.update` on the induced wire map. -/
@[simp] theorem wireVecGet_set {α : Type} (v : Vector α (n + N)) (w : Fin n ⊕ Fin N) (a : α) :
    wireVecGet (wireVecSet v w a) = Function.update (wireVecGet v) w a := by
  funext u
  cases u with
  | inl i =>
    cases w with
    | inl i' =>
      by_cases h : i = i'
      · subst h
        simp [wireVecGet, wireVecSet]
      · have hne : i'.val ≠ i.val := fun heq => h (Fin.ext heq.symm)
        simp [wireVecGet, wireVecSet, Function.update, h, hne]
    | inr j' =>
      have hne : n + j'.val ≠ i.val := by omega
      simp [wireVecGet, wireVecSet, Function.update, hne]
  | inr j =>
    cases w with
    | inl i' =>
      have hne : i'.val ≠ n + j.val := by omega
      simp [wireVecGet, wireVecSet, Function.update, hne]
    | inr j' =>
      by_cases h : j = j'
      · subst h
        simp [wireVecGet, wireVecSet]
      · have hne : j'.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
        simp [wireVecGet, wireVecSet, Function.update, h, hne]

/-- Iterate a `Vector`-backed wire-state sweep step up to `k` times, exiting early as soon as a
sweep reports no wire updates (`changed = false`). -/
@[expose] def wireVecIterate {α : Type} (step : Vector α (n + N) → Vector α (n + N) × Bool) :
    ℕ → Vector α (n + N) → Vector α (n + N)
  | 0, v => v
  | k + 1, v =>
    let res := step v
    if res.2 then wireVecIterate step k res.1 else res.1

/-- `wireVecIterate` agrees with `f^[k]` whenever `step` refines `f` and leaves `v` unchanged when
reporting `changed = false`. -/
theorem wireVecIterate_eq {α : Type} {f : (Fin n ⊕ Fin N → α) → (Fin n ⊕ Fin N → α)}
    {step : Vector α (n + N) → Vector α (n + N) × Bool}
    (hstep : ∀ v, wireVecGet (step v).1 = f (wireVecGet v))
    (hfix : ∀ v, (step v).2 = false → (step v).1 = v) :
    ∀ (k : ℕ) (v : Vector α (n + N)),
      wireVecGet (wireVecIterate step k v) = f^[k] (wireVecGet v)
  | 0, _ => rfl
  | k + 1, v => by
    dsimp only [wireVecIterate]
    rw [Function.iterate_succ_apply]
    split_ifs with hch
    · exact (wireVecIterate_eq hstep hfix k (step v).1).trans (by rw [hstep])
    · have hfalse : (step v).2 = false := Bool.eq_false_iff.mpr hch
      have hsame : (step v).1 = v := hfix v hfalse
      have hf : f (wireVecGet v) = wireVecGet v := by rw [← hstep v, hsame]
      rw [hsame, hf, Function.iterate_fixed hf]

/-- The propagation state holding the input and nothing else. -/
@[expose] def initState (x : Fin n → R) : Fin n ⊕ Fin N → Option R :=
  Sum.elim (fun i => some (x i)) fun _ => none

/-- Propagate through the gates `gs` in order. -/
@[expose] def sweepGates [Semiring R] [DecidableEq R] :
    List (SwitchGate n N R) → (Fin n ⊕ Fin N → Option R) → Fin n ⊕ Fin N → Option R
  | [], st => st
  | g :: gs, st => sweepGates gs (g.propagate st)

private def propagatePairVec (v : Vector (Option R) (n + N)) (u w : Fin n ⊕ Fin N) :
    Vector (Option R) (n + N) × Bool :=
  match wireVecGet v u, wireVecGet v w with
  | some a, none => (wireVecSet v w (some a), true)
  | none, some a => (wireVecSet v u (some a), true)
  | _, _ => (v, false)

private def propagateVec [Semiring R] [DecidableEq R] (v : Vector (Option R) (n + N)) :
    SwitchGate n N R → Vector (Option R) (n + N) × Bool
  | .affine terms b y =>
    match wireVecGet v (.inr y) with
    | some _ => (v, false)
    | none =>
      match SwitchGate.knownSum (wireVecGet v) terms with
      | some s => (wireVecSet v (.inr y) (some (s + b)), true)
      | none => (v, false)
  | .switch x y c =>
    if wireVecGet v c = some 0 then propagatePairVec v x (.inr y) else (v, false)
  | .join x y => propagatePairVec v x y

private def sweepGatesVecAux [Semiring R] [DecidableEq R] :
    List (SwitchGate n N R) → Vector (Option R) (n + N) → Bool →
      Vector (Option R) (n + N) × Bool
  | [], v, ch => (v, ch)
  | g :: gs, v, ch =>
    let res := propagateVec v g
    sweepGatesVecAux gs res.1 (ch || res.2)

private theorem propagatePairVec_spec (v : Vector (Option R) (n + N)) (u w : Fin n ⊕ Fin N) :
    wireVecGet (propagatePairVec v u w).1 =
      (match wireVecGet v u, wireVecGet v w with
        | some a, none => Function.update (wireVecGet v) w (some a)
        | none, some a => Function.update (wireVecGet v) u (some a)
        | _, _ => wireVecGet v) ∧
      ((propagatePairVec v u w).2 = false → (propagatePairVec v u w).1 = v) := by
  unfold propagatePairVec
  cases wireVecGet v u <;> cases wireVecGet v w <;> simp

private theorem propagateVec_spec [Semiring R] [DecidableEq R]
    (v : Vector (Option R) (n + N)) (g : SwitchGate n N R) :
    wireVecGet (propagateVec v g).1 = g.propagate (wireVecGet v) ∧
      ((propagateVec v g).2 = false → (propagateVec v g).1 = v) := by
  cases g with
  | affine terms b y =>
    simp only [propagateVec, SwitchGate.propagate]
    cases wireVecGet v (.inr y) with
    | some _ => simp
    | none =>
      cases SwitchGate.knownSum (wireVecGet v) terms <;> simp
  | switch x y c =>
    simp only [propagateVec, SwitchGate.propagate]
    split_ifs
    · exact propagatePairVec_spec v x (.inr y)
    · exact ⟨rfl, fun _ => rfl⟩
  | join x y =>
    exact propagatePairVec_spec v x y

private theorem sweepGatesVecAux_spec [Semiring R] [DecidableEq R] :
    ∀ (gs : List (SwitchGate n N R)) (v : Vector (Option R) (n + N)) (ch : Bool),
      wireVecGet (sweepGatesVecAux gs v ch).1 = sweepGates gs (wireVecGet v) ∧
        ((sweepGatesVecAux gs v ch).2 = false →
          (sweepGatesVecAux gs v ch).1 = v ∧ ch = false)
  | [], _, _ => ⟨rfl, fun h => ⟨rfl, h⟩⟩
  | g :: gs, v, ch => by
    obtain ⟨h1, h2⟩ := propagateVec_spec v g
    obtain ⟨ih1, ih2⟩ :=
      sweepGatesVecAux_spec gs (propagateVec v g).1 (ch || (propagateVec v g).2)
    refine ⟨by simpa only [sweepGatesVecAux, sweepGates, h1] using ih1, fun h => ?_⟩
    obtain ⟨hv, hch⟩ := ih2 h
    simp only [Bool.or_eq_false_iff] at hch
    exact ⟨hv.trans (h2 hch.2), hch.1⟩

/-- Single-pass `Vector`-materialized propagation for `sweepGates`, updating wire states in place
without stacking closures. Kept unexposed and `@[noinline]` so `@[macro_inline]` callers bind the
materialized wire table once. -/
@[noinline] def sweepGatesVec [Semiring R] [DecidableEq R]
    (gs : List (SwitchGate n N R)) (st : Fin n ⊕ Fin N → Option R) : Vector (Option R) (n + N) :=
  (sweepGatesVecAux gs (wireVecOfFn st) false).1

/-- Closure-sharing `Vector`-backed compiler implementation of `sweepGates` (wired via
`@[csimp]`). Binds `sweepGatesVec gs st` once before serving `O(1)` wire lookups. -/
@[expose, macro_inline] def sweepGatesImpl [Semiring R] [DecidableEq R]
    (gs : List (SwitchGate n N R)) (st : Fin n ⊕ Fin N → Option R) : Fin n ⊕ Fin N → Option R :=
  have vec := sweepGatesVec gs st
  fun w => wireVecGet vec w

/-- Unconditional `@[csimp]` replacement of `sweepGates` by its closure-sharing `Vector`-backed
implementation `sweepGatesImpl`. -/
@[csimp] theorem sweepGates_eq_sweepGatesImpl : @sweepGates = @sweepGatesImpl := by
  funext n N R _ _ gs st
  change sweepGates gs st = wireVecGet (sweepGatesVec gs st)
  rw [sweepGatesVec, (sweepGatesVecAux_spec gs (wireVecOfFn st) false).1, wireVecGet_ofFn]

/-- One propagation sweep through all gates of `S`. -/
@[expose] def sweep [Semiring R] [DecidableEq R] (S : SwitchSystem n m N R)
    (st : Fin n ⊕ Fin N → Option R) : Fin n ⊕ Fin N → Option R :=
  sweepGates S.gates st

/-- Closure-sharing `Vector`-backed compiler implementation of `sweep` (wired via `@[csimp]`).
Binds `sweepGatesVec S.gates st` once before serving `O(1)` wire lookups. -/
@[expose, macro_inline] def sweepImpl [Semiring R] [DecidableEq R] (S : SwitchSystem n m N R)
    (st : Fin n ⊕ Fin N → Option R) : Fin n ⊕ Fin N → Option R :=
  have vec := sweepGatesVec S.gates st
  fun w => wireVecGet vec w

/-- Unconditional `@[csimp]` replacement of `sweep` by its closure-sharing `Vector`-backed
implementation `sweepImpl`. -/
@[csimp] theorem sweep_eq_sweepImpl : @sweep = @sweepImpl := by
  funext n N R m _ _ S st
  rw [sweep, sweepGates_eq_sweepGatesImpl]
  rfl

/-- Propagation from the input: one sweep per wire. -/
@[expose] def solve [Semiring R] [DecidableEq R] (S : SwitchSystem n m N R) (x : Fin n → R) :
    Fin n ⊕ Fin N → Option R :=
  S.sweep^[n + N] (initState x)

/-- `Vector`-materialized propagation solver for `solve`: materializes `initState x` once and
iterates `sweepGatesVecAux` in place for up to `n + N` sweeps with fixed-point early exit. Kept
unexposed and `@[noinline]` so `@[macro_inline]` callers bind the solved wire table once. -/
@[noinline] def solveVec [Semiring R] [DecidableEq R] (S : SwitchSystem n m N R)
    (x : Fin n → R) : Vector (Option R) (n + N) :=
  wireVecIterate (fun v => sweepGatesVecAux S.gates v false) (n + N) (wireVecOfFn (initState x))

/-- Closure-sharing `Vector`-backed compiler implementation of `solve` (wired via `@[csimp]`).
Binds `solveVec S x` once before serving `O(1)` wire lookups. -/
@[expose, macro_inline] def solveImpl [Semiring R] [DecidableEq R] (S : SwitchSystem n m N R)
    (x : Fin n → R) : Fin n ⊕ Fin N → Option R :=
  have vec := solveVec S x
  fun w => wireVecGet vec w

/-- Unconditional `@[csimp]` replacement of `solve` by its closure-sharing `Vector`-backed
implementation `solveImpl`. -/
@[csimp] theorem solve_eq_solveImpl : @solve = @solveImpl := by
  funext n N R m _ _ S x
  change S.sweep^[n + N] (initState x) = wireVecGet (solveVec S x)
  rw [solveVec,
    wireVecIterate_eq (f := S.sweep) (fun v => (sweepGatesVecAux_spec S.gates v false).1)
      (fun v h => ((sweepGatesVecAux_spec S.gates v false).2 h).1),
    wireVecGet_ofFn]

/-! ### Soundness of propagation -/

section Sound

/-- A state agrees with `σ` where it is known. -/
private def Agrees (σ : Fin n ⊕ Fin N → R) (st : Fin n ⊕ Fin N → Option R) : Prop :=
  ∀ w v, st w = some v → v = σ w

private theorem agrees_update {σ : Fin n ⊕ Fin N → R} {st : Fin n ⊕ Fin N → Option R}
    (h : Agrees σ st) {w : Fin n ⊕ Fin N} {v : R} (hv : v = σ w) :
    Agrees σ (Function.update st w (some v)) := by
  intro u a hu
  rcases eq_or_ne u w with rfl | huw
  · rw [Function.update_self, Option.some.injEq] at hu
    exact hu.symm.trans hv
  · rw [Function.update_of_ne huw] at hu
    exact h u a hu

variable [Semiring R]

/-- A known weighted sum agrees with `σ` when the known values do. -/
theorem _root_.Cslib.Crypto.Garbling.SwitchGate.knownSum_sound {σ : Fin n ⊕ Fin N → R}
    {st : Fin n ⊕ Fin N → Option R} (h : ∀ w v, st w = some v → v = σ w) :
    ∀ (ts : List ((Fin n ⊕ Fin N) × R)) (s : R), SwitchGate.knownSum st ts = some s →
      s = SwitchGate.termSum σ ts
  | [], s, hs => by simp [← Option.some.inj hs, SwitchGate.termSum]
  | (w, c) :: ts, s, hs => by
    simp only [SwitchGate.knownSum] at hs
    split at hs
    · rename_i a t ha ht
      simp [← Option.some.inj hs, h w a ha, SwitchGate.knownSum_sound h ts t ht,
        SwitchGate.termSum]
    · exact absurd hs (by simp)

variable [DecidableEq R]

private theorem agrees_propagate {σ : Fin n ⊕ Fin N → R} {st : Fin n ⊕ Fin N → Option R}
    (h : Agrees σ st) (g : SwitchGate n N R) (hg : g.Holds σ) : Agrees σ (g.propagate st) := by
  cases g with
  | affine terms b y =>
    simp only [SwitchGate.propagate]
    split
    · rename_i s _ hs
      exact agrees_update h (by rw [SwitchGate.knownSum_sound h terms s hs]; exact hg.symm)
    · exact h
  | switch x y c =>
    simp only [SwitchGate.propagate]
    split_ifs with hc
    · have hxy := hg.2 (h c 0 hc).symm
      split
      · rename_i v hx _
        exact agrees_update h (by rw [h x v hx, hxy])
      · rename_i v _ hy
        exact agrees_update h (by rw [h _ v hy, hxy])
      · exact h
    · exact h
  | join x y =>
    simp only [SwitchGate.propagate]
    split
    · rename_i v hx _
      exact agrees_update h ((h x v hx).trans hg)
    · rename_i v _ hy
      exact agrees_update h ((h y v hy).trans hg.symm)
    · exact h

/-- One propagation step through a gate whose constraint `σ` satisfies keeps the known values in
agreement with `σ`. -/
theorem _root_.Cslib.Crypto.Garbling.SwitchGate.propagate_sound {σ : Fin n ⊕ Fin N → R}
    {st : Fin n ⊕ Fin N → Option R} (h : ∀ w v, st w = some v → v = σ w)
    (g : SwitchGate n N R) (hg : g.Holds σ) :
    ∀ w v, g.propagate st w = some v → v = σ w :=
  agrees_propagate h g hg

/-- Propagating through gates whose constraints `σ` satisfies keeps the known values in agreement
with `σ`. -/
theorem sweepGates_sound {σ : Fin n ⊕ Fin N → R} :
    ∀ (gs : List (SwitchGate n N R)), (∀ g ∈ gs, g.Holds σ) →
      ∀ st, (∀ w v, st w = some v → v = σ w) →
        ∀ w v, sweepGates gs st w = some v → v = σ w
  | [], _, _, h => h
  | g :: gs, hgs, _, h =>
    sweepGates_sound gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      _ (g.propagate_sound h (hgs g List.mem_cons_self))

/-- **Soundness of propagation**: every value found by propagation from the input agrees with
every satisfying assignment. -/
theorem solve_sound {S : SwitchSystem n m N R} {x : Fin n → R} {σ : Fin n ⊕ Fin N → R}
    (hσ : S.Satisfies x σ) (w : Fin n ⊕ Fin N) (v : R) (hw : S.solve x w = some v) :
    v = σ w := by
  have key : ∀ t w v, S.sweep^[t] (initState x) w = some v → v = σ w := fun t => by
    induction t with
    | zero =>
      rintro (i | _) _ ha
      · exact (Option.some.inj ha).symm.trans (hσ.1 i).symm
      · exact absurd ha (by simp [initState])
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact sweepGates_sound S.gates hσ.2 _ ih
  exact key (n + N) w v hw

end Sound

end SwitchSystem

end Cslib.Crypto.Garbling
