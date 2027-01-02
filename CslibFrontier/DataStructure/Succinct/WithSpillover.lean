/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import CslibFrontier.DataStructure.Succinct.RandomSwap

/-!
# State-transition wrapper with external label and spillover metadata

This module wraps any relational `StateTransitionSpec.{0, 0, 0}` with an externally maintained
label `lbl : Lbl` and spillover integer `spill : ℕ`, modeling Pătrașcu's spillover representation
([Patrascu2008]) paired with dynamic variable-size storage as in Tianxiao Li, Jingxun Liang,
Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Section 3.2]; [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1),
PDF pp. 9–10 / printed pp. 8–9).

* `SpillProfile Lbl` assigns each label its quiescent memory bit length `memBits lbl` and spillover
  universe size `spillUniv lbl`.
* `WithSpillover.spec D P` uses named fields (`mem`, `lbl`, `spill`) and named constructors
  (`mem`, `readMeta`, `setMeta`) rather than `Cslib.DataStructure.product` to keep metadata
  projections explicit. Underlying `.mem` steps delegate directly to `D`, allowing the storage bit
  length to drift away from `P.memBits lbl` during multi-step resizes; `setMeta lbl k` checks
  `k < P.spillUniv lbl`, and `Quiescent` asserts both `bitLen s.mem = P.memBits s.lbl` and
  `s.spill < P.spillUniv s.lbl`.
* `WithSpillover.liftCharge` assigns metadata operations weight `0` by default (matching the
  external-storage convention of [LiLiangYuZhou2024, Section 3.2]) and accepts an explicit
  `metaWt` so `metaWt = 1` lifts raw call-count certificates for `Refinement.Amortized.glue`.
* `WithSpillover.liftRefinement` lifts any `Refinement D E` (relational or deterministic), and
  `WithSpillover.randomSwapRefinement` instantiates it on `RandomSwap.refinement`.

## Scope note

This module tracks abstract `StateTransitionSpec` semantics and operation-count charges only; pure
Lean computation in client continuations and external metadata storage are not charged as Word-RAM
instructions (Word-RAM metadata representations and machine-step bounds are tracked under `#5349`).
All definitions and theorems are original formalization infrastructure.

## Main definitions

* `SpillProfile`: label-indexed memory bit length and spillover universe profile.
* `WithSpillover.State`, `WithSpillover.Op`, `WithSpillover.Op.Result`: wrapped state, operations,
  and observation types.
* `WithSpillover.step`, `WithSpillover.valid`, `WithSpillover.spec`, `WithSpillover.stepFn`:
  relational transition, admissibility, wrapped specification, and functional transition for
  `HasStepFn` specifications.
* `WithSpillover.instTotal`, `WithSpillover.instDeterministic`, `WithSpillover.instHasStepFn`:
  lifted totality, determinism, and `HasStepFn` instances.
* `WithSpillover.Quiescent`: predicate pinning `bitLen s.mem = P.memBits s.lbl` and
  `s.spill < P.spillUniv s.lbl`.
* `WithSpillover.liftCharge`, `WithSpillover.liftClient`, `WithSpillover.liftMethods`,
  `WithSpillover.liftRefinement`: lifted operation charges, client/method embedding, and
  refinement lifting.
* `WithSpillover.randomSwapRefinement`: `liftRefinement` instantiated on `RandomSwap.refinement`.

## Main results

* `WithSpillover.step_preserves_spill_lt`: every admissible step preserves
  `s.spill < P.spillUniv s.lbl`.
* `WithSpillover.liftRefinement_amortized`, `WithSpillover.liftRefinement_calls_amortized`:
  lifting of amortized cost and raw call-count certificates (compatible with
  `Refinement.Amortized.glue`).

## Implementation notes

* `WithSpillover.liftRefinement_quiescent_iff`: `Quiescent` transfers across
  `liftRefinement P R` whenever `R.inv s.mem` holds and `R.abs` preserves bit length on `R.inv`.
* `WithSpillover.randomSwapRefinement_amortized`,
  `WithSpillover.randomSwapRefinement_calls_amortized`: zero-potential weighted-operation and
  raw-call amortized certificates for `randomSwapRefinement`.

## References

* [M. Pătrașcu, *Succincter*][Patrascu2008]
* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

/-- External memory-length and spillover-universe profile indexed by a label type `Lbl`. -/
structure SpillProfile (Lbl : Type) where
  /-- Required memory bit length when quiescent at a given label. -/
  memBits : Lbl → ℕ
  /-- Spillover universe size at a given label; valid spillovers lie strictly below it. -/
  spillUniv : Lbl → ℕ

namespace WithSpillover

/-- Storage state `S` paired with an externally maintained label and spillover value. -/
@[ext]
structure State (S Lbl : Type) where
  /-- Underlying storage state. -/
  mem : S
  /-- Externally stored label (for example, an element count). -/
  lbl : Lbl
  /-- Externally stored spillover index (kept below `P.spillUniv lbl` by the invariant). -/
  spill : ℕ
  deriving DecidableEq, Repr

/-- Operations on a storage specification wrapped with external `(lbl, spill)` metadata. -/
inductive Op (O Lbl : Type) : Type where
  /-- Execute an underlying storage operation without changing `(lbl, spill)`. -/
  | mem (o : O)
  /-- Read the externally stored `(lbl, spill)` pair. -/
  | readMeta
  /-- Replace the externally stored metadata with `(lbl, k)`. -/
  | setMeta (lbl : Lbl) (k : ℕ)
  deriving DecidableEq, Repr

/-- Observation type of each `WithSpillover.Op`: `Res o` for `.mem o`, `Lbl × ℕ` for `.readMeta`,
and `Unit` for `.setMeta`. -/
abbrev Op.Result {O Lbl : Type} (Res : O → Type) : Op O Lbl → Type
  | .mem o => Res o
  | .readMeta => Lbl × ℕ
  | .setMeta _ _ => Unit

/-- Relational transition of `WithSpillover.spec`: `.mem` steps the underlying state while keeping
`(lbl, spill)` fixed, `.readMeta` observes `(lbl, spill)`, and `.setMeta` overwrites it. -/
@[expose] def step {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0})
    (s : State D.State Lbl) :
    (o : Op D.Op Lbl) → State D.State Lbl → Op.Result D.Result o → Prop
  | .mem o, s', a => D.step s.mem o s'.mem a ∧ s'.lbl = s.lbl ∧ s'.spill = s.spill
  | .readMeta, s', a => s' = s ∧ a = (s.lbl, s.spill)
  | .setMeta lbl k, s', a => s' = ⟨s.mem, lbl, k⟩ ∧ a = ()

/-- Admissibility of `WithSpillover.Op`: `.mem` delegates to `D.valid` (letting the storage bit
length drift mid-resize), `.readMeta` is always admissible, and `.setMeta lbl k` requires
`k < P.spillUniv lbl`. -/
@[expose] def valid {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0}) (P : SpillProfile Lbl)
    (s : State D.State Lbl) : Op D.Op Lbl → Prop
  | .mem o => D.valid s.mem o
  | .readMeta => True
  | .setMeta lbl k => k < P.spillUniv lbl

/-- Wrap a relational `StateTransitionSpec.{0, 0, 0}` with external `(lbl, spill)` metadata
governed by `P`, using named fields instead of `Cslib.DataStructure.product`. -/
abbrev spec {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl) : StateTransitionSpec.{0, 0, 0} where
  State := State D.State Lbl
  Op := Op D.Op Lbl
  Result := Op.Result D.Result
  step := step D
  valid := valid D P

/-- Functional transition of `spec D P` induced by a functional transition `fD` of `D`. -/
abbrev stepFn {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0})
    (fD : (s : D.State) → (o : D.Op) → D.State × D.Result o)
    (s : State D.State Lbl) : (o : Op D.Op Lbl) → State D.State Lbl × Op.Result D.Result o
  | .mem o =>
    let r := fD s.mem o
    (⟨r.1, s.lbl, s.spill⟩, r.2)
  | .readMeta => (s, (s.lbl, s.spill))
  | .setMeta lbl k => (⟨s.mem, lbl, k⟩, ())

/-- `spec D P` is total on admissible inputs whenever `D` is. -/
instance instTotal {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl) [D.Total] : (no_index (spec D P)).Total where
  step_total
    | s, .mem _, hv => by
      obtain ⟨m', a, hstep⟩ := D.exists_step hv
      exact ⟨⟨m', s.lbl, s.spill⟩, a, hstep, rfl, rfl⟩
    | s, .readMeta, _ => ⟨s, (s.lbl, s.spill), rfl, rfl⟩
    | s, .setMeta lbl k, _ => ⟨⟨s.mem, lbl, k⟩, (), rfl, rfl⟩

/-- `spec D P` is deterministic whenever `D` is. -/
instance instDeterministic {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl) [D.Deterministic] : (no_index (spec D P)).Deterministic where
  step_deterministic {_ o _ _ _ _} h₁ h₂ := by
    cases o with
    | mem _ =>
      obtain ⟨hm₁, hl₁, hs₁⟩ := h₁
      obtain ⟨hm₂, hl₂, hs₂⟩ := h₂
      obtain ⟨hm, ha⟩ := StateTransitionSpec.Deterministic.step_deterministic hm₁ hm₂
      exact ⟨State.ext hm (hl₁.trans hl₂.symm) (hs₁.trans hs₂.symm), ha⟩
    | readMeta =>
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
    | setMeta _ _ =>
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

/-- `spec D P` inherits `HasStepFn` from `D` via `stepFn D fD`. -/
instance instHasStepFn {Lbl : Type} (D : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl)
    {fD : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn fD] :
    (no_index (spec D P)).HasStepFn (stepFn D fD) where
  step_iff s o s' a := by
    cases o with
    | mem o =>
      rcases s with ⟨m, l, sp⟩
      rcases s' with ⟨m', l', sp'⟩
      dsimp only [step, stepFn]
      rw [show D.step m o m' a ↔ (m', a) = D.stepFn m o from D.step_iff_stepFn m o m' a]
      constructor
      · rintro ⟨h, rfl, rfl⟩
        have hm : m' = (fD m o).1 := congrArg Prod.fst h
        have ha : (a : D.Result o) = (fD m o).2 := congrArg Prod.snd h
        exact Prod.ext (State.ext hm rfl rfl) ha
      · intro h
        have hs' : ({ mem := m', lbl := l', spill := sp' } : State D.State Lbl) =
            ⟨(fD m o).1, l, sp⟩ := congrArg Prod.fst h
        have ha : a = (fD m o).2 := congrArg Prod.snd h
        exact ⟨Prod.ext (congrArg State.mem hs') ha,
          congrArg State.lbl hs', congrArg State.spill hs'⟩
    | readMeta =>
      dsimp only [step, stepFn]
      exact ⟨fun ⟨hs, ha⟩ => Prod.ext hs ha, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    | setMeta _ _ =>
      dsimp only [step, stepFn]
      exact ⟨fun ⟨hs, ha⟩ => Prod.ext hs ha, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Quiescence predicate: the storage bit length matches `P.memBits s.lbl` and the spillover lies
strictly below `P.spillUniv s.lbl`. -/
@[expose] def Quiescent {S Lbl : Type} (P : SpillProfile Lbl) (bitLen : S → ℕ)
    (s : State S Lbl) : Prop :=
  bitLen s.mem = P.memBits s.lbl ∧ s.spill < P.spillUniv s.lbl

/-- Every admissible step of `spec D P` preserves `s.spill < P.spillUniv s.lbl`, even when `.mem`
temporarily changes the storage bit length. -/
theorem step_preserves_spill_lt {Lbl : Type} {D : StateTransitionSpec.{0, 0, 0}}
    {P : SpillProfile Lbl} {s s' : State D.State Lbl} {o : Op D.Op Lbl}
    {a : Op.Result D.Result o} (hs : s.spill < P.spillUniv s.lbl)
    (hv : valid D P s o) (hstep : step D s o s' a) :
    s'.spill < P.spillUniv s'.lbl := by
  cases o with
  | mem _ =>
    obtain ⟨_, hl, hsp⟩ := hstep
    rwa [hl, hsp]
  | readMeta =>
    rwa [hstep.1]
  | setMeta _ _ =>
    rw [hstep.1]
    exact hv

/-- Lift a charge `c` on the underlying specification, assigning weight `metaWt` (default `0`) to
`.readMeta` and `.setMeta`. -/
@[expose] def liftCharge {S O Lbl : Type} (c : S → O → ℕ) (metaWt : ℕ := 0) :
    State S Lbl → Op O Lbl → ℕ
  | s, .mem o => c s.mem o
  | _, .readMeta | _, .setMeta _ _ => metaWt

/-- Embed an adaptive client of `E` into `spec E P` by tagging each call with `Op.mem`. -/
@[expose] def liftClient {Lbl α : Type} (E : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl) (p : E.Client α) : (spec E P).Client α :=
  link (D := E) (E := spec E P) (fun o => (spec E P).call (.mem o)) p

/-- Lift a method table from `D` to `E` across `WithSpillover.spec`, forwarding metadata
operations directly. -/
@[expose] def liftMethods {Lbl : Type} {D E : StateTransitionSpec.{0, 0, 0}}
    (P : SpillProfile Lbl) (m : Methods D E) :
    Methods (spec D P) (spec E P)
  | .mem o => liftClient E P (m o)
  | .readMeta => (spec E P).call .readMeta
  | .setMeta lbl k => (spec E P).call (.setMeta lbl k)

private abbrev memRefinement {Lbl : Type} (E : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl) (lbl : Lbl) (spill : ℕ) :
    Refinement E (spec E P) where
  methods o := (spec E P).call (.mem o)
  inv s := s.lbl = lbl ∧ s.spill = spill
  abs s := s.mem
  valid o _ hv :=
    StateTransitionSpec.DemonicValid.liftBind (D := spec E P) (Op.mem o) .pure hv
      fun s' a _ => .pure s' a
  correct {s} o {a s' tr} hi _ hrun := by
    obtain ⟨_, r, s₁, tr', hstep, hrest, _⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff (D := spec E P)
        s (Op.mem o) .pure a s' tr).mp hrun
    obtain ⟨rfl, rfl, _⟩ :=
      (StateTransitionSpec.clientRun_pure_iff (D := spec E P) s₁ r a s' tr').mp hrest
    obtain ⟨hm, hl, hsp⟩ := hstep
    exact ⟨hm, hl.trans hi.1, hsp.trans hi.2⟩

private theorem memRefinement_amortized {Lbl : Type} (E : StateTransitionSpec.{0, 0, 0})
    (P : SpillProfile Lbl) (lbl : Lbl) (spill : ℕ)
    (c : E.State → E.Op → ℕ) (metaWt : ℕ) :
    (memRefinement E P lbl spill).Amortized (liftCharge c metaWt) c (fun _ => 0) where
  step {s} o {a s' tr} _ _ hrun := by
    obtain ⟨_, r, s₁, tr', _, hrest, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff (D := spec E P)
        s (Op.mem o) .pure a s' tr).mp hrun
    obtain ⟨_, _, rfl⟩ :=
      (StateTransitionSpec.clientRun_pure_iff (D := spec E P) s₁ r a s' tr').mp hrest
    exact le_rfl

/-- Lift any `Refinement D E` to `Refinement (spec D P) (spec E P)`, maintaining
`R.inv s.mem ∧ s.spill < P.spillUniv s.lbl` and passing `(lbl, spill)` through unchanged. -/
@[expose] def liftRefinement {Lbl : Type} {D E : StateTransitionSpec.{0, 0, 0}}
    (P : SpillProfile Lbl) (R : Refinement D E) :
    Refinement (spec D P) (spec E P) where
  methods := liftMethods P R.methods
  inv s := R.inv s.mem ∧ s.spill < P.spillUniv s.lbl
  abs s := ⟨R.abs s.mem, s.lbl, s.spill⟩
  valid {s} o hi hv := by
    cases o with
    | mem o =>
      exact ((memRefinement E P s.lbl s.spill).simulates_demonic (R.methods o) (e := s)
        ⟨rfl, rfl⟩ (R.valid o hi.1 hv)).1
    | readMeta =>
      exact StateTransitionSpec.DemonicValid.liftBind (D := spec E P) Op.readMeta .pure trivial
        fun s' a _ => .pure s' a
    | setMeta lbl k =>
      exact StateTransitionSpec.DemonicValid.liftBind (D := spec E P) (Op.setMeta lbl k) .pure hv
        fun s' a _ => .pure s' a
  correct {s} o {a s' tr} hi hv hrun := by
    cases o with
    | mem o =>
      obtain ⟨⟨hl, hsp⟩, trE, hrunE⟩ :=
        ((memRefinement E P s.lbl s.spill).simulates_demonic (R.methods o) (e := s)
          ⟨rfl, rfl⟩ (R.valid o hi.1 hv)).2 a s' tr hrun
      obtain ⟨hstep, hinv'⟩ := R.correct o hi.1 hv hrunE
      refine ⟨⟨hstep, hl, hsp⟩, hinv', ?_⟩
      rw [hl, hsp]
      exact hi.2
    | readMeta =>
      obtain ⟨_, r, s₁, tr', hstep, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff (D := spec E P)
          s .readMeta .pure a s' tr).mp hrun
      obtain ⟨rfl, rfl, _⟩ :=
        (StateTransitionSpec.clientRun_pure_iff (D := spec E P) s₁ r a s' tr').mp hrest
      obtain ⟨hs, ha⟩ := hstep
      subst hs
      subst ha
      exact ⟨⟨rfl, rfl⟩, hi⟩
    | setMeta lbl k =>
      obtain ⟨_, r, s₁, tr', hstep, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff (D := spec E P)
          s (.setMeta lbl k) .pure a s' tr).mp hrun
      obtain ⟨rfl, rfl, _⟩ :=
        (StateTransitionSpec.clientRun_pure_iff (D := spec E P) s₁ r a s' tr').mp hrest
      obtain ⟨hs, ha⟩ := hstep
      subst hs
      subst ha
      exact ⟨⟨rfl, rfl⟩, hi.1, hv⟩

/-- When `R.abs` preserves bit length on states satisfying `R.inv`, quiescence of a lower state
with `R.inv s.mem` is equivalent to quiescence of its abstraction under `liftRefinement P R`. -/
theorem liftRefinement_quiescent_iff {Lbl : Type} {D E : StateTransitionSpec.{0, 0, 0}}
    (P : SpillProfile Lbl) (R : Refinement D E)
    (bitLenD : D.State → ℕ) (bitLenE : E.State → ℕ)
    (hlen : ∀ e, R.inv e → bitLenE e = bitLenD (R.abs e))
    {s : State E.State Lbl} (hinv : R.inv s.mem) :
    Quiescent P bitLenE s ↔
      Quiescent P bitLenD ((liftRefinement P R).abs s) := by
  dsimp only [Quiescent, liftRefinement]
  rw [hlen s.mem hinv]

/-- Lift an amortized cost certificate across `liftRefinement P R`, charging `metaWt` (default `0`)
to each metadata operation on both interfaces and keeping the potential on `s.mem`. -/
theorem liftRefinement_amortized {Lbl : Type} {D E : StateTransitionSpec.{0, 0, 0}}
    (P : SpillProfile Lbl) {R : Refinement D E}
    {lower : E.State → E.Op → ℕ} {upper : D.State → D.Op → ℕ} {Φ : E.State → ℕ}
    (hA : R.Amortized lower upper Φ) (metaWt : ℕ := 0) :
    (liftRefinement P R).Amortized
      (liftCharge lower metaWt) (liftCharge upper metaWt) (fun s => Φ s.mem) where
  step {s} o {a s' tr} hi hv hrun := by
    cases o with
    | mem o =>
      obtain ⟨_, trE, hrunE, hcost⟩ :=
        (memRefinement_amortized E P s.lbl s.spill lower metaWt).demonic
          (R.methods o) (e := s) ⟨rfl, rfl⟩ (R.valid o hi.1 hv) hrun
      have hR := hA.step o hi.1 hv hrunE
      dsimp only [liftRefinement, liftCharge, memRefinement] at hcost hR ⊢
      omega
    | readMeta =>
      obtain ⟨_, r, s₁, tr', hstep, hrest, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff (D := spec E P)
          s Op.readMeta .pure a s' tr).mp hrun
      obtain ⟨_, rfl, rfl⟩ :=
        (StateTransitionSpec.clientRun_pure_iff (D := spec E P) s₁ r a s' tr').mp hrest
      obtain ⟨hs, _⟩ := hstep
      rw [hs]
      exact le_rfl
    | setMeta lbl k =>
      obtain ⟨_, r, s₁, tr', hstep, hrest, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff (D := spec E P)
          s (Op.setMeta lbl k) .pure a s' tr).mp hrun
      obtain ⟨_, rfl, rfl⟩ :=
        (StateTransitionSpec.clientRun_pure_iff (D := spec E P) s₁ r a s' tr').mp hrest
      obtain ⟨hs, _⟩ := hstep
      rw [hs]
      exact le_rfl

/-- Lift a raw call-count certificate across `liftRefinement P R` (counting `1` call per metadata
operation), suitable for composing with `Refinement.Amortized.glue`. -/
theorem liftRefinement_calls_amortized {Lbl : Type} {D E : StateTransitionSpec.{0, 0, 0}}
    (P : SpillProfile Lbl) {R : Refinement D E}
    {calls : D.State → D.Op → ℕ} {Ψ : E.State → ℕ}
    (hC : R.Amortized (fun _ _ => 1) calls Ψ) :
    (liftRefinement P R).Amortized
      (fun _ _ => 1) (liftCharge calls 1) (fun s => Ψ s.mem) :=
  (liftRefinement_amortized P hC 1).mono
    (fun _ o => by cases o <;> exact le_rfl)
    (fun _ _ _ => le_rfl)

/-! ## Random-swap instantiation -/

/-- `RandomSwap.refinement` lifted with external `(lbl, spill)` metadata under profile `P`.
Quiescence transfers between `SplitTape.State.totalBits` and `TailedSpace.State.bitLen` via
`liftRefinement_quiescent_iff` and `RandomSwap.decode_bitLen`. -/
@[expose] def randomSwapRefinement {Lbl : Type} (P : SpillProfile Lbl)
    (wCell : ℕ) (hw : 192 ≤ wCell) {K : ℕ} (sd : RandomSwap.Seed wCell K) :
    Refinement
      (spec (TailedSpace.spec wCell (RandomSwap.ValidLen wCell K)) P)
      (spec (SplitTape.spec wCell) P) :=
  liftRefinement P (RandomSwap.refinement wCell hw sd)

/-- Zero-potential amortized certificate for `randomSwapRefinement` charging `SplitOp.opWeight` on
memory operations and `0` on metadata operations. -/
theorem randomSwapRefinement_amortized {Lbl : Type} (P : SpillProfile Lbl)
    (wCell : ℕ) (hw : 192 ≤ wCell) {K : ℕ} (sd : RandomSwap.Seed wCell K) :
    (randomSwapRefinement P wCell hw sd).Amortized
      (liftCharge (fun _ => SplitOp.opWeight))
      (liftCharge (RandomSwap.opBound wCell sd))
      (fun _ => 0) :=
  liftRefinement_amortized P (RandomSwap.refinement_amortized wCell hw sd) 0

/-- Zero-potential raw call-count certificate for `randomSwapRefinement`, for combining with
`randomSwapRefinement_amortized` via `Refinement.Amortized.glue`. -/
theorem randomSwapRefinement_calls_amortized {Lbl : Type} (P : SpillProfile Lbl)
    (wCell : ℕ) (hw : 192 ≤ wCell) {K : ℕ} (sd : RandomSwap.Seed wCell K) :
    (randomSwapRefinement P wCell hw sd).Amortized
      (fun _ _ => 1)
      (liftCharge (fun s o => RandomSwap.opBound wCell sd s o + 2) 1)
      (fun _ => 0) :=
  liftRefinement_calls_amortized P (RandomSwap.refinement_calls_amortized wCell hw sd)

/-! ## Boundary witnesses -/

/-- Boundary witness: `Quiescent` drifts during `.mem .allocBit` while preserving the spillover
bound, `setMeta` rejects `k = spillUniv` and empty `spillUniv = 0`, typeclass resolution
synthesizes `HasStepFn` (both generically and on `TailedSpace.spec 192`) and `DecidableEq` on
`Op`, and `randomSwapRefinement` composes with `liftRefinement_quiescent_iff` and
`Refinement.Amortized.glue` at `default` seed. -/
private example :
    let sd : RandomSwap.Seed 192 5 := default
    let P : SpillProfile ℕ := ⟨fun n => n, fun n => if n = 0 then 0 else 4⟩
    let s₀ : State TailedSpace.State ℕ := ⟨TailedSpace.State.ofBits 1 (fun _ => false), 1, 3⟩
    let s₁ := (spec (TailedSpace.spec 192) P).stepFn s₀ (.mem .allocBit) |>.1
    let e₀ : State (SplitTape.State 192) ℕ :=
      ⟨RandomSwap.encode 192 (by decide) sd
        (TailedSpace.State.ofBits (2 * 192) (fun _ => false)), 2 * 192, 1⟩
    (∀ (D : StateTransitionSpec.{0, 0, 0}) fD [D.HasStepFn fD],
        Nonempty ((spec D P).HasStepFn (stepFn D fD))) ∧
      decide ((.readMeta : (spec (TailedSpace.spec 192) P).Op) = .readMeta) = true ∧
      Quiescent P TailedSpace.State.bitLen s₀ ∧
      ¬ Quiescent P TailedSpace.State.bitLen s₁ ∧
      s₁.spill < P.spillUniv s₁.lbl ∧
      ¬ valid (TailedSpace.spec 192) P s₀ (.setMeta 1 4) ∧
      ¬ valid (TailedSpace.spec 192) P s₀ (.setMeta 0 0) ∧
      (Quiescent P SplitTape.State.totalBits e₀ ↔
        Quiescent P TailedSpace.State.bitLen
          ((randomSwapRefinement P 192 (by decide) sd).abs e₀)) ∧
      (randomSwapRefinement P 192 (by decide) sd).Amortized
        (fun s o => liftCharge (fun _ => SplitOp.opWeight) 0 s o + 1)
        (fun s o =>
          (1 + 1) * liftCharge (RandomSwap.opBound 192 sd) 0 s o +
            1 * liftCharge (fun t q => RandomSwap.opBound 192 sd t q + 2) 1 s o)
        (fun _ => (1 + 1) * 0 + 1 * 0) := by
  intro sd P s₀ s₁ e₀
  refine ⟨fun _ _ _ => ⟨inferInstance⟩, rfl, ⟨rfl, show 3 < 4 by decide⟩,
    fun h => absurd h.1 (show (2 : ℕ) ≠ 1 by decide),
    show 3 < 4 by decide,
    show ¬ (4 < 4) by decide,
    show ¬ (0 < 0) by decide, ?_, ?_⟩
  · exact liftRefinement_quiescent_iff P (RandomSwap.refinement 192 (by decide) sd)
      TailedSpace.State.bitLen SplitTape.State.totalBits
      (fun e _ => (RandomSwap.decode_bitLen 192 sd e).symm)
      (RandomSwap.inv_encode (by decide) sd _ ⟨by decide, by decide, fun _ => by decide⟩)
  · exact (randomSwapRefinement_amortized P 192 (by decide) sd).glue
      (randomSwapRefinement_calls_amortized P 192 (by decide) sd)
      (K := 1) (fun _ _ => by omega)

end WithSpillover

end Cslib.DataStructure.Succinct

end
