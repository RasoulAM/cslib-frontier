/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace
public import CslibFrontier.DataStructure.Memory.Spec
import CslibFrontier.DataStructure.Memory.Frame
import CslibFrontier.DataStructure.StateTransition.OfFn

/-!
# Multi-port address-space store as a state-transition specification

`Store.spec σ w` is a capability-indexed multi-port memory oracle over
`Cslib.WordRAM.AddressSpaceStore ι`, mirroring the six store-touching instructions of
`Cslib.WordRAM.AddressSpace.Op` (`load`, `store`, `grow`, `shrink`, `addressSpaceLen`, and
`addressSpaceWidth`) with unit operation charge. Mutating constructors carry the corresponding
boolean capability witness from `σ : AddressSpaceSig ι` (`canWrite`, `canGrow`, `canShrink`), so
programs over `Store.Prog σ` cannot alter any port whose mode forbids writing (`clientState_ro`).

The transition function `step` is total and independent of the CPU register width `w`: its three
mutating branches delegate directly to `AddressSpace.write?`, `AddressSpace.push?`, and
`AddressSpace.pop?` with an explicit `Option.getD` fallback leaving port `t` unchanged when the
partial operation returns `none` (`push? 0` always succeeds since `0` fits every cell width).
Separately, `valid w` records the exact admissibility preconditions needed at CPU width `w`
(including `Fits w ((s t).mem a)` on `read`, `Fits (s t).width v` on `write` since a port's cell
width may differ from `w`, `Fits w ((s t).frontier + 1)` on `grow`, and `1 ≤ (s t).frontier` on
`shrink`, so the fallback is never exercised on admissible runs). At `w = 0`, `grow` is always
inadmissible while `shrink` remains admissible whenever `1 ≤ (s t).frontier`. Programs are
parameterized by a universe-polymorphic port index type `ι : Type u` and keep result types in `Type`
to match `Op.Result` and `PFunctor.FreeM.liftM`. The `Op.len` constructor is included in `Op`
without a standalone `Store.len` client abbreviation or `Realizes.len` rule, which are omitted here
until their first caller. All definitions and results are original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Op`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Op.Result`: the six capability-guarded store
  operations and their observation types (`ℕ` or `Unit`).
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.step`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.valid`: width-free total transition function and
  CPU-width-indexed admissibility predicate.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.spec`: deterministic `StateTransitionSpec` for
  signature `σ` at CPU register width `w`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Prog`: adaptive `PFunctor.FreeM` client programs
  over `Op σ`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.read`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.write`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.grow`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.shrink`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.width`: single-operation client programs for
  reading, writing, growing, shrinking, and querying a port's stored cell width.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak`: unit-charge operation count and pointwise
  peak frontier along the width-free run of a client program.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.weaken`: transport of a client program along a
  pointwise inclusion of port capabilities `σ₁ ≤ σ₂` via `PFunctor.FreeM.liftM`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.onPort`: embedding of a flat `Memory.Prog` onto a
  writable port `t` via `PFunctor.FreeM.liftM`, mapping `alloc` and `allocDirty` to `Op.len t` for
  non-allocating runs.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.growBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.shrinkBy`: iterated `grow` and `shrink` client
  programs of length `n` on a single port.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientResult_width`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_width`: the returned value and final
  store of `spec σ w` do not depend on `w`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_bind`: sequential composition laws for
  history admissibility, unit-charge cost, and pointwise peak frontier across `PFunctor.FreeM.bind`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_ro`: a program never modifies any
  port `t` with `(σ t).canWrite = false`, even without history admissibility.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_eq_of_not_canGrow`: a program's peak frontier
  on any port `t` with `(σ t).canGrow = false` equals `(s t).frontier`, even without history
  admissibility.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientResult_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_weaken`: capability weakening preserves
  result, final store, history admissibility, cost, and pointwise peak frontier.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientResult_onPort`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_onPort`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_onPort`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_onPort`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_onPort`: result, final store, history
  admissibility, cost, and pointwise peak frontier laws for `onPort` (on admissible non-allocating
  runs at port width at least `w` for result, final store, and cost, on non-allocating runs at port
  width `w` for admissibility, and unconditionally for `peak_onPort`).
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_growBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_growBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_growBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_growBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_shrinkBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_shrinkBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_shrinkBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_shrinkBy`: final store, admissibility,
  unit-charge cost, and pointwise peak frontier laws for `growBy` and `shrinkBy`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.Store

open Cslib.WordRAM
  (AddressSpaceMode AddressSpaceSig AddressSpaceStore Fits clear clear_zero fits_zero)
open Cslib.WordRAM.AddressSpace (pop?_eq_some push?_eq_some write?_eq_some)

universe u

/-! ## Operations, transition, and specification -/

/-- Capability-guarded operations on a multi-port address-space store with signature `σ`. -/
inductive Op {ι : Type u} (σ : AddressSpaceSig ι) : Type u
  /-- Read cell `addr` of port `t`. -/
  | read (t : ι) (addr : ℕ)
  /-- Write `val` into cell `addr` of writable port `t`. -/
  | write (t : ι) (ht : (σ t).canWrite = true) (addr val : ℕ)
  /-- Append one zero-initialized cell to growable port `t` and return its previous frontier. -/
  | grow (t : ι) (ht : (σ t).canGrow = true)
  /-- Pop the last cell of shrinkable port `t`, clearing the released slot to `0`. -/
  | shrink (t : ι) (ht : (σ t).canShrink = true)
  /-- Return the current frontier of port `t`. -/
  | len (t : ι)
  /-- Return the stored cell bit-width of port `t`. -/
  | width (t : ι)

variable {ι : Type u}

/-- Observation type of each store operation: `Unit` for `write` and `shrink`, `ℕ` otherwise. -/
abbrev Op.Result {σ : AddressSpaceSig ι} : Op σ → Type
  | .read _ _ | .grow _ _ | .len _ | .width _ => ℕ
  | .write _ _ _ _ | .shrink _ _ => Unit

/-- Total, CPU-width-free transition function for a single store operation. Mutating operations
delegate directly to `AddressSpace.write?`, `AddressSpace.push?`, and `AddressSpace.pop?`, leaving
port `t` unchanged via `Option.getD` when the partial operation returns `none`; out-of-bounds,
non-fitting, and empty-port steps (along with CPU-width bounds) are excluded by `valid`. -/
@[expose] def step [DecidableEq ι] {σ : AddressSpaceSig ι} (s : AddressSpaceStore ι) :
    (o : Op σ) → AddressSpaceStore ι × o.Result
  | .read t a => (s, (s t).mem a)
  | .write t _ a v => (Function.update s t (((s t).write? a v).getD (s t)), ())
  | .grow t _ => (Function.update s t (((s t).push? 0).getD (s t)), (s t).frontier)
  | .shrink t _ => (Function.update s t ((s t).pop?.getD (s t)), ())
  | .len t => (s, (s t).frontier)
  | .width t => (s, (s t).width)

/-- Admissibility of a single store operation at CPU register width `w`, matching the exact
non-faulting preconditions of `AddressSpace.Op.eval w`. -/
@[expose] def valid {σ : AddressSpaceSig ι} (w : ℕ) (s : AddressSpaceStore ι) : Op σ → Prop
  | .read t a => a < (s t).frontier ∧ Fits w ((s t).mem a)
  | .write t _ a v => a < (s t).frontier ∧ Fits (s t).width v
  | .grow t _ => Fits w ((s t).frontier + 1)
  | .shrink t _ => 1 ≤ (s t).frontier
  | .len t => Fits w (s t).frontier
  | .width t => Fits w (s t).width

/-- Deterministic multi-port address-space oracle for signature `σ` at CPU register width `w`. -/
abbrev spec [DecidableEq ι] (σ : AddressSpaceSig ι) (w : ℕ) : StateTransitionSpec.{u, u, 0} :=
  StateTransitionSpec.ofFn (State := AddressSpaceStore ι) (Op := Op σ) (Result := Op.Result)
    step (valid w)

/-! ## Client programs, cost, peak, and capability weakening -/

/-- Adaptive client programs over the store oracle for signature `σ`. -/
abbrev Prog (σ : AddressSpaceSig ι) (α : Type) : Type u :=
  PFunctor.FreeM ⟨Op σ, Op.Result⟩ α

/-- Read cell `a` of port `t`. -/
abbrev read {σ : AddressSpaceSig ι} (t : ι) (a : ℕ) : Prog σ ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.read t a)

/-- Write `v` into cell `a` of writable port `t`. -/
abbrev write {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canWrite = true) (a v : ℕ) :
    Prog σ Unit :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.write t ht a v)

/-- Append one zero-initialized cell to growable port `t` and return its previous frontier. -/
abbrev grow {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canGrow = true) : Prog σ ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.grow t ht)

/-- Pop the last cell of shrinkable port `t`, clearing the released slot to `0`. -/
abbrev shrink {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canShrink = true) : Prog σ Unit :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.shrink t ht)

/-- Read the stored cell bit-width of port `t`. -/
abbrev width {σ : AddressSpaceSig ι} (t : ι) : Prog σ ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.width t)

/-- Unit-charge operation count of `p` from initial store `s`, evaluated via `spec σ 0`. -/
@[expose] def cost [DecidableEq ι] {σ : AddressSpaceSig ι} {α : Type}
    (p : Prog σ α) (s : AddressSpaceStore ι) : ℕ :=
  (spec σ 0).totalCost (fun _ _ => 1) s ((spec σ 0).clientHistory s p)

/-- Peak frontier of port `t` reached while running `p` from `s`, including the initial,
intermediate, and final stores along the width-free run. -/
@[expose] def peak [DecidableEq ι] {σ : AddressSpaceSig ι} {α : Type}
    (p : Prog σ α) (s : AddressSpaceStore ι) (t : ι) : ℕ :=
  match p with
  | .pure _ => (s t).frontier
  | .liftBind o k => max (s t).frontier (peak (k (step s o).2) (step s o).1 t)

/-- Coerce a store program along a pointwise inclusion of port capabilities `σ₁ ≤ σ₂`. -/
@[expose] def weaken {σ₁ σ₂ : AddressSpaceSig ι} {α : Type}
    (hσ : σ₁ ≤ σ₂) (p : Prog σ₁ α) : Prog σ₂ α :=
  PFunctor.FreeM.liftM (P := ⟨Op σ₁, Op.Result⟩) (m := Prog σ₂) (fun (o : Op σ₁) =>
    match o with
    | .read t a => read t a
    | .write t ht a v => write t (And.left (hσ t) ht) a v
    | .grow t ht => grow t (And.left (And.right (hσ t)) ht)
    | .shrink t ht => shrink t (And.right (And.right (hσ t)) ht)
    | .len t => PFunctor.FreeM.lift (P := ⟨Op σ₂, Op.Result⟩) (.len t)
    | .width t => width t) p

/-- Embed a flat `Memory.Prog` onto writable port `t`. Reads and writes target port `t`; `alloc` and
`allocDirty` map to `Op.len t`, matching `Memory.spec w` on every admissible non-allocating run at
port width at least `w` (where every write succeeds in `AddressSpace.write?` and the final frontier
stays at most `(s t).frontier`, forcing every allocation count to be `0`). -/
@[expose] def onPort {σ : AddressSpaceSig ι} {α : Type}
    (t : ι) (ht : (σ t).canWrite = true) (p : Memory.Prog α) : Prog σ α :=
  PFunctor.FreeM.liftM (P := ⟨Memory.Op, Memory.Op.Result⟩) (m := Prog σ) (fun (o : Memory.Op) =>
    match o with
    | .read a => read t a
    | .write a v => write t ht a v
    | .alloc _ | .allocDirty _ => PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.len t)) p

/-- Append `n` zero-initialized cells to growable port `t` by repeating `Store.grow`. -/
@[expose] def growBy {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canGrow = true) :
    ℕ → Prog σ Unit
  | 0 => pure ()
  | n + 1 => (grow t ht).bind fun _ => growBy t ht n

/-- Pop `n` cells from shrinkable port `t` by repeating `Store.shrink`, clearing each released slot
to `0`. -/
@[expose] def shrinkBy {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canShrink = true) :
    ℕ → Prog σ Unit
  | 0 => pure ()
  | n + 1 => (shrink t ht).bind fun _ => shrinkBy t ht n

/-! ## Width independence, sequencing, read-only framing, and weakening laws -/

section Laws

variable [DecidableEq ι] {σ σ₁ σ₂ : AddressSpaceSig ι} {α β : Type}

/-- The result returned by running `p` under `spec σ w` does not depend on `w`. -/
theorem clientResult_width (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι) :
    (spec σ w).clientResult s p = (spec σ 0).clientResult s p :=
  congrArg Prod.fst
    (StateTransitionSpec.runClient_ofFn_valid (step (σ := σ)) (valid w) (valid 0) s p)

/-- The final store reached by running `p` under `spec σ w` does not depend on `w`. -/
theorem clientState_width (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι) :
    (spec σ w).clientState s p = (spec σ 0).clientState s p :=
  congrArg (fun ((_, s', _) : α × AddressSpaceStore ι × List (Op σ)) => s')
    (StateTransitionSpec.runClient_ofFn_valid (step (σ := σ)) (valid w) (valid 0) s p)

/-- Admissibility of a sequential client splits at the first program's reply and final store. -/
theorem validHistory_bind (w : ℕ) (p : Prog σ α) (q : α → Prog σ β) (s : AddressSpaceStore ι) :
    (spec σ w).ValidHistory s ((spec σ w).clientHistory s (p.bind q)) ↔
      (spec σ w).ValidHistory s ((spec σ w).clientHistory s p) ∧
      (spec σ w).ValidHistory ((spec σ w).clientState s p)
        ((spec σ w).clientHistory ((spec σ w).clientState s p)
          (q ((spec σ w).clientResult s p))) := by
  simp only [client_simps]

/-- Unit-charge operation counts add across sequential bind at the intermediate store and reply. -/
theorem cost_bind (p : Prog σ α) (q : α → Prog σ β) (s : AddressSpaceStore ι) :
    cost (p.bind q) s = cost p s +
      cost (q ((spec σ 0).clientResult s p)) ((spec σ 0).clientState s p) := by
  simp only [cost, client_simps]

/-- Peak frontiers compose across sequential bind as the pointwise maximum of the two stages. -/
theorem peak_bind (p : Prog σ α) (q : α → Prog σ β) (s : AddressSpaceStore ι) (t : ι) :
    peak (p.bind q) s t =
      max (peak p s t)
        (peak (q ((spec σ 0).clientResult s p)) ((spec σ 0).clientState s p) t) := by
  induction p generalizing s with
  | pure a =>
    change peak (q a) s t = max (s t).frontier (peak (q a) s t)
    symm
    apply Nat.max_eq_right
    cases q a with
    | pure _ => exact le_rfl
    | liftBind _ _ => exact Nat.le_max_left _ _
  | liftBind o k ih =>
    change max (s t).frontier (peak ((k (step s o).2).bind q) (step s o).1 t) =
      max (max (s t).frontier (peak (k (step s o).2) (step s o).1 t))
        (peak (q ((spec σ 0).clientResult (step s o).1 (k (step s o).2)))
          ((spec σ 0).clientState (step s o).1 (k (step s o).2)) t)
    rw [ih]
    omega

/-- A store program never modifies any port whose mode forbids writing, without requiring history
admissibility. -/
theorem clientState_ro (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι)
    {t : ι} (hro : (σ t).canWrite = false) :
    (spec σ w).clientState s p t = s t := by
  have hne {q : ι} (hq : (σ q).canWrite = true) : t ≠ q := by
    rintro rfl
    cases hro.symm.trans hq
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o k ih =>
    refine (ih (step s o).2 (step s o).1).trans ?_
    cases o with
    | read _ _ | len _ | width _ => rfl
    | write _ hq _ _ => exact Function.update_of_ne (hne hq) _ _
    | grow _ hq => exact Function.update_of_ne (hne (AddressSpaceMode.canWrite_of_canGrow hq)) _ _
    | shrink _ hq =>
      exact Function.update_of_ne (hne (AddressSpaceMode.canWrite_of_canShrink hq)) _ _

/-- A store program never raises the frontier of any port whose mode forbids growing, so its peak
frontier on that port equals the initial frontier, without requiring history admissibility. -/
theorem peak_eq_of_not_canGrow (p : Prog σ α) (s : AddressSpaceStore ι)
    {t : ι} (hng : (σ t).canGrow = false) :
    peak p s t = (s t).frontier := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih =>
    refine (congrArg (max (s t).frontier) (ih (step s o).2 (step s o).1)).trans
      (Nat.max_eq_left ?_)
    cases o with
    | read _ _ | len _ | width _ => exact le_rfl
    | grow q hq =>
      have hne : t ≠ q := by
        rintro rfl
        cases hng.symm.trans hq
      exact le_of_eq (congrArg Cslib.WordRAM.AddressSpace.frontier (Function.update_of_ne hne _ _))
    | write q _ _ _ =>
      rcases eq_or_ne t q with rfl | hne
      · dsimp only [step, Cslib.WordRAM.AddressSpace.write?]
        rw [Function.update_self]
        split_ifs <;> exact le_rfl
      · exact le_of_eq
          (congrArg Cslib.WordRAM.AddressSpace.frontier (Function.update_of_ne hne _ _))
    | shrink q _ =>
      rcases eq_or_ne t q with rfl | hne
      · dsimp only [step, Cslib.WordRAM.AddressSpace.pop?]
        rw [Function.update_self]
        split_ifs
        · exact Nat.sub_le _ _
        · exact le_rfl
      · exact le_of_eq
          (congrArg Cslib.WordRAM.AddressSpace.frontier (Function.update_of_ne hne _ _))

/-- Capability weakening preserves the returned value of a store program. -/
theorem clientResult_weaken (hσ : σ₁ ≤ σ₂) (w : ℕ) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    (spec σ₂ w).clientResult s (weaken hσ p) = (spec σ₁ w).clientResult s p := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact ih _ _

/-- Capability weakening preserves the final store of a store program. -/
theorem clientState_weaken (hσ : σ₁ ≤ σ₂) (w : ℕ) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    (spec σ₂ w).clientState s (weaken hσ p) = (spec σ₁ w).clientState s p := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact ih _ _

/-- Capability weakening preserves history admissibility at every CPU width `w`. -/
theorem validHistory_weaken (hσ : σ₁ ≤ σ₂) (w : ℕ) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    (spec σ₂ w).ValidHistory s ((spec σ₂ w).clientHistory s (weaken hσ p)) ↔
      (spec σ₁ w).ValidHistory s ((spec σ₁ w).clientHistory s p) := by
  induction p generalizing s with
  | pure _ => exact Iff.rfl
  | liftBind o _ ih => cases o <;> exact and_congr_right fun _ => ih _ _

/-- Capability weakening preserves unit-charge operation cost. -/
theorem cost_weaken (hσ : σ₁ ≤ σ₂) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    cost (weaken hσ p) s = cost p s := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact congrArg (1 + ·) (ih _ _)

/-- Capability weakening preserves pointwise peak frontiers. -/
theorem peak_weaken (hσ : σ₁ ≤ σ₂) (p : Prog σ₁ α) (s : AddressSpaceStore ι) (t : ι) :
    peak (weaken hσ p) s t = peak p s t := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact congrArg (max _) (ih _ _)

/-! ## Single-port embedding and bulk resize laws -/

private theorem mem_alloc_eq_zero {w k fr : ℕ} {m : ℕ → ℕ} {p : Memory.Prog α}
    (hfr : ((Memory.spec w).clientState ⟨m, fr + k⟩ p).frontier ≤ fr) : k = 0 := by
  have hle : fr + k ≤ ((Memory.spec w).clientState ⟨m, fr + k⟩ p).frontier :=
    Memory.frontier_le_clientState (w := w) ⟨m, fr + k⟩ p
  omega

private theorem mem_alloc_step {w k fr : ℕ} {m : ℕ → ℕ} {p : Memory.Prog α}
    (hfr : ((Memory.spec w).clientState ⟨clear m fr k, fr + k⟩ p).frontier ≤ fr) :
    k = 0 ∧ (⟨clear m fr k, fr + k⟩ : Memory.State) = ⟨m, fr⟩ ∧
      ((Memory.spec w).clientState ⟨m, fr⟩ p).frontier ≤ fr := by
  obtain rfl : k = 0 := mem_alloc_eq_zero hfr
  have hcl : (⟨clear m fr 0, fr + 0⟩ : Memory.State) = ⟨m, fr⟩ :=
    Memory.State.ext (clear_zero _ _) rfl
  exact ⟨rfl, hcl, hcl ▸ hfr⟩

private theorem write_getD {b : Cslib.WordRAM.AddressSpace} {a v : ℕ}
    (ha : a < b.frontier) (hv : Fits b.width v) :
    (b.write? a v).getD b = ⟨b.width, b.frontier, Function.update b.mem a v⟩ := by
  rw [write?_eq_some.mpr ⟨ha, hv, rfl⟩, Option.getD_some]

private theorem push_zero_getD (b : Cslib.WordRAM.AddressSpace) :
    (b.push? 0).getD b = ⟨b.width, b.frontier + 1, Function.update b.mem b.frontier 0⟩ := by
  rw [push?_eq_some.mpr ⟨fits_zero b.width, rfl⟩, Option.getD_some]

private theorem pop_getD {b : Cslib.WordRAM.AddressSpace} (h : 1 ≤ b.frontier) :
    b.pop?.getD b = ⟨b.width, b.frontier - 1, Function.update b.mem (b.frontier - 1) 0⟩ := by
  rw [pop?_eq_some.mpr ⟨h, rfl⟩, Option.getD_some]

private theorem onPort_run (t : ι) (ht : (σ t).canWrite = true) (w : ℕ)
    (p : Memory.Prog α) (s : AddressSpaceStore ι) (hw : w ≤ (s t).width)
    (hv : (Memory.spec w).ValidHistory ⟨(s t).mem, (s t).frontier⟩
      ((Memory.spec w).clientHistory ⟨(s t).mem, (s t).frontier⟩ p))
    (hfr : ((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤
      (s t).frontier) :
    let ms : Memory.State := ⟨(s t).mem, (s t).frontier⟩
    (spec σ w).clientResult s (onPort t ht p) = (Memory.spec w).clientResult ms p ∧
    (spec σ w).clientState s (onPort t ht p) =
      Function.update s t
        ⟨(s t).width, (s t).frontier, ((Memory.spec w).clientState ms p).mem⟩ ∧
    cost (onPort t ht p) s =
      (Memory.spec 0).totalCost Memory.charge ms ((Memory.spec 0).clientHistory ms p) := by
  induction p generalizing s with
  | pure _ => exact ⟨rfl, (Function.update_eq_self t s).symm, rfl⟩
  | liftBind o cont ih =>
    cases o with
    | read a =>
      obtain ⟨hr, hs, hc⟩ := ih ((s t).mem a) s hw hv.2 hfr
      exact ⟨hr, hs, congrArg (1 + ·) hc⟩
    | write a v =>
      obtain ⟨⟨ha, hfv⟩, hv'⟩ := hv
      let s₁ := Function.update s t (((s t).write? a v).getD (s t))
      have hs₁ : s₁ t = ⟨(s t).width, (s t).frontier, Function.update (s t).mem a v⟩ := by
        simp only [s₁, Function.update_self, write_getD ha (hfv.mono hw)]
      have hih := ih () s₁ (hw.trans_eq (congrArg Cslib.WordRAM.AddressSpace.width hs₁).symm) (by
        rw [hs₁]
        exact hv') (by
        rw [hs₁]
        exact hfr)
      dsimp only at hih
      rw [hs₁] at hih
      obtain ⟨hr, hs, hc⟩ := hih
      exact ⟨hr, hs.trans (Function.update_idem ..), congrArg (1 + ·) hc⟩
    | alloc k =>
      obtain ⟨rfl, hcl, hfr₀⟩ := mem_alloc_step hfr
      have hv₀ : (Memory.spec w).ValidHistory ⟨(s t).mem, (s t).frontier⟩
          ((Memory.spec w).clientHistory ⟨(s t).mem, (s t).frontier⟩ (cont (s t).frontier)) := by
        rw [← hcl]
        exact hv.2
      obtain ⟨hr, hs, hc⟩ := ih (s t).frontier s hw hv₀ hfr₀
      exact ⟨hr.trans (congrArg
          (fun m => (Memory.spec w).clientResult m (cont (s t).frontier)) hcl.symm),
        hs.trans (congrArg (fun m => Function.update s t
          ⟨(s t).width, (s t).frontier,
            ((Memory.spec w).clientState m (cont (s t).frontier)).mem⟩) hcl.symm),
        congrArg (1 + ·) (hc.trans (congrArg (fun m =>
          (Memory.spec 0).totalCost Memory.charge m
            ((Memory.spec 0).clientHistory m (cont (s t).frontier))) hcl.symm))⟩
    | allocDirty k =>
      have hk : k = 0 := mem_alloc_eq_zero hfr
      subst hk
      obtain ⟨hr, hs, hc⟩ := ih (s t).frontier s hw hv.2 hfr
      exact ⟨hr, hs, congrArg (1 + ·) hc⟩

/-- On an admissible non-allocating run over a port of cell width at least `w`, `onPort` returns
the same value as `Memory.spec w` on port `t`. -/
theorem clientResult_onPort (t : ι) (ht : (σ t).canWrite = true) (w : ℕ)
    (p : Memory.Prog α) (s : AddressSpaceStore ι) (hw : w ≤ (s t).width)
    (hv : (Memory.spec w).ValidHistory ⟨(s t).mem, (s t).frontier⟩
      ((Memory.spec w).clientHistory ⟨(s t).mem, (s t).frontier⟩ p))
    (hfr : ((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤
      (s t).frontier) :
    (spec σ w).clientResult s (onPort t ht p) =
      (Memory.spec w).clientResult ⟨(s t).mem, (s t).frontier⟩ p :=
  (onPort_run t ht w p s hw hv hfr).1

/-- On an admissible non-allocating run over a port of cell width at least `w`, `onPort` updates
only port `t`'s backing memory to match `Memory.spec w`, preserving port `t`'s width and frontier
and every other port. -/
theorem clientState_onPort (t : ι) (ht : (σ t).canWrite = true) (w : ℕ)
    (p : Memory.Prog α) (s : AddressSpaceStore ι) (hw : w ≤ (s t).width)
    (hv : (Memory.spec w).ValidHistory ⟨(s t).mem, (s t).frontier⟩
      ((Memory.spec w).clientHistory ⟨(s t).mem, (s t).frontier⟩ p))
    (hfr : ((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤
      (s t).frontier) :
    (spec σ w).clientState s (onPort t ht p) =
      Function.update s t
        ⟨(s t).width, (s t).frontier,
          ((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).mem⟩ :=
  let ⟨_, hs, _⟩ := onPort_run t ht w p s hw hv hfr
  hs

/-- On a non-allocating run over a port of cell width `w` whose allocated cells fit in `w` bits,
`onPort` preserves and reflects history admissibility. -/
theorem validHistory_onPort (t : ι) (ht : (σ t).canWrite = true) (w : ℕ)
    (p : Memory.Prog α) (s : AddressSpaceStore ι)
    (hw : (s t).width = w) (hmem : ∀ a < (s t).frontier, Fits w ((s t).mem a))
    (hfr : ((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤
      (s t).frontier) :
    (spec σ w).ValidHistory s ((spec σ w).clientHistory s (onPort t ht p)) ↔
      (Memory.spec w).ValidHistory ⟨(s t).mem, (s t).frontier⟩
        ((Memory.spec w).clientHistory ⟨(s t).mem, (s t).frontier⟩ p) := by
  induction p generalizing s with
  | pure _ => exact Iff.rfl
  | liftBind o cont ih =>
    cases o with
    | read a =>
      exact and_congr ⟨And.left, fun ha => ⟨ha, hmem a ha⟩⟩ (ih ((s t).mem a) s hw hmem hfr)
    | write a v =>
      let s₁ := Function.update s t (((s t).write? a v).getD (s t))
      have htail (ha : a < (s t).frontier) (hfv : Fits w v) :
          (spec σ w).ValidHistory s₁ ((spec σ w).clientHistory s₁ (onPort t ht (cont ()))) ↔
            (Memory.spec w).ValidHistory ⟨Function.update (s t).mem a v, (s t).frontier⟩
              ((Memory.spec w).clientHistory ⟨Function.update (s t).mem a v, (s t).frontier⟩
                (cont ())) := by
        have hs₁ : s₁ t = ⟨(s t).width, (s t).frontier, Function.update (s t).mem a v⟩ := by
          simp only [s₁, Function.update_self, write_getD ha (hw.symm ▸ hfv)]
        have hmem₁ : ∀ b < (s₁ t).frontier, Fits w ((s₁ t).mem b) := by
          rw [hs₁]
          intro b hb
          rcases eq_or_ne b a with rfl | hne
          · simpa only [Function.update_self] using hfv
          · simpa only [Function.update_of_ne hne] using hmem b hb
        have hih := ih () s₁ ((congrArg Cslib.WordRAM.AddressSpace.width hs₁).trans hw) hmem₁ (by
          rw [hs₁]
          exact hfr)
        rw [hs₁] at hih
        exact hih
      exact ⟨fun ⟨⟨ha, hfv⟩, hr⟩ => ⟨⟨ha, hw ▸ hfv⟩, (htail ha (hw ▸ hfv)).mp hr⟩,
        fun ⟨⟨ha, hfv⟩, hr⟩ => ⟨⟨ha, hw.symm ▸ hfv⟩, (htail ha hfv).mpr hr⟩⟩
    | alloc k =>
      obtain ⟨rfl, hcl, hfr₀⟩ := mem_alloc_step hfr
      refine and_congr_right fun _ => (ih (s t).frontier s hw hmem hfr₀).trans ?_
      exact iff_of_eq (congrArg (fun m => (Memory.spec w).ValidHistory m
        ((Memory.spec w).clientHistory m (cont (s t).frontier))) hcl.symm)
    | allocDirty k =>
      have hk : k = 0 := mem_alloc_eq_zero hfr
      subst hk
      exact and_congr_right fun _ => ih (s t).frontier s hw hmem hfr

/-- On an admissible non-allocating run over a port of cell width at least `w`, the unit-charge
cost of `onPort` equals the `Memory.charge` total cost of `p` on port `t`. -/
theorem cost_onPort (t : ι) (ht : (σ t).canWrite = true) (w : ℕ)
    (p : Memory.Prog α) (s : AddressSpaceStore ι) (hw : w ≤ (s t).width)
    (hv : (Memory.spec w).ValidHistory ⟨(s t).mem, (s t).frontier⟩
      ((Memory.spec w).clientHistory ⟨(s t).mem, (s t).frontier⟩ p))
    (hfr : ((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤
      (s t).frontier) :
    cost (onPort t ht p) s =
      (Memory.spec 0).totalCost Memory.charge ⟨(s t).mem, (s t).frontier⟩
        ((Memory.spec 0).clientHistory ⟨(s t).mem, (s t).frontier⟩ p) :=
  let ⟨_, _, hc⟩ := onPort_run t ht w p s hw hv hfr
  hc

/-- `onPort` never alters any port's frontier, so its pointwise peak equals the initial frontier of
every port. -/
theorem peak_onPort (t : ι) (ht : (σ t).canWrite = true)
    (p : Memory.Prog α) (s : AddressSpaceStore ι) (q : ι) :
    peak (onPort t ht p) s q = (s q).frontier := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih =>
    cases o with
    | read _ | alloc _ | allocDirty _ =>
      exact (congrArg (max (s q).frontier) (ih _ s)).trans (max_self _)
    | write a v =>
      let s₁ := Function.update s t (((s t).write? a v).getD (s t))
      have hfq : (s₁ q).frontier = (s q).frontier := by
        rcases eq_or_ne q t with rfl | hne
        · simp only [s₁, Function.update_self, Cslib.WordRAM.AddressSpace.write?]
          split_ifs <;> rfl
        · simp only [s₁, Function.update_of_ne hne]
      exact (congrArg (max (s q).frontier) ((ih () s₁).trans hfq)).trans (max_self _)

/-- When port `t` is zeroed at and above its frontier, `growBy t ht n` advances port `t`'s frontier
by `n` and keeps its backing map verbatim. -/
theorem clientState_growBy (t : ι) (ht : (σ t).canGrow = true) (w n : ℕ)
    (s : AddressSpaceStore ι) (hz : ∀ a, (s t).frontier ≤ a → (s t).mem a = 0) :
    (spec σ w).clientState s (growBy t ht n) =
      Function.update s t ⟨(s t).width, (s t).frontier + n, (s t).mem⟩ := by
  induction n generalizing s with
  | zero => exact (Function.update_eq_self t s).symm
  | succ n ih =>
    let s₁ := Function.update s t (((s t).push? 0).getD (s t))
    have hm : Function.update (s t).mem (s t).frontier 0 = (s t).mem :=
      Function.update_eq_self_iff.mpr (hz _ le_rfl).symm
    have hs₁ : s₁ t = ⟨(s t).width, (s t).frontier + 1, (s t).mem⟩ := by
      simp only [s₁, Function.update_self, push_zero_getD, hm]
    have hih := ih s₁ (by
      rw [hs₁]
      exact fun a ha => hz a (Nat.le_of_succ_le ha))
    rw [hs₁] at hih
    refine hih.trans ((Function.update_idem ..).trans ?_)
    exact congrArg _ (Cslib.WordRAM.AddressSpace.ext rfl (Nat.add_right_comm _ _ _) rfl)

/-- `growBy t ht n` is admissible at width `w` iff either `n = 0` or the grown frontier fits in `w`
bits. -/
theorem validHistory_growBy (t : ι) (ht : (σ t).canGrow = true) (w n : ℕ)
    (s : AddressSpaceStore ι) :
    (spec σ w).ValidHistory s ((spec σ w).clientHistory s (growBy t ht n)) ↔
      (0 < n → Fits w ((s t).frontier + n)) := by
  induction n generalizing s with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero 0), fun _ => trivial⟩
  | succ n ih =>
    let s₁ := Function.update s t (((s t).push? 0).getD (s t))
    have hih := ih s₁
    rw [show (s₁ t).frontier = (s t).frontier + 1 by
        simp only [s₁, Function.update_self, push_zero_getD],
      Nat.add_right_comm] at hih
    refine (and_congr_right fun _ => hih).trans ?_
    change (Fits w ((s t).frontier + 1) ∧ (0 < n → Fits w ((s t).frontier + n + 1))) ↔
      (0 < n + 1 → Fits w ((s t).frontier + n + 1))
    cases n with
    | zero =>
      exact ⟨fun ⟨h1, _⟩ _ => h1, fun h => ⟨h Nat.one_pos, fun h0 => absurd h0 (by omega)⟩⟩
    | succ m =>
      exact ⟨fun ⟨_, h2⟩ _ => h2 (Nat.succ_pos m),
        fun h => ⟨lt_of_le_of_lt (by omega) (h (Nat.succ_pos _)), fun _ => h (Nat.succ_pos _)⟩⟩

/-- `growBy t ht n` performs exactly `n` store operations. -/
theorem cost_growBy (t : ι) (ht : (σ t).canGrow = true) (n : ℕ) (s : AddressSpaceStore ι) :
    cost (growBy t ht n) s = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (congrArg (1 + ·) (ih _)).trans (Nat.add_comm 1 n)

/-- `growBy t ht n` peaks at `(s t).frontier + n` on port `t` and `(s q).frontier` elsewhere. -/
theorem peak_growBy (t : ι) (ht : (σ t).canGrow = true) (n : ℕ)
    (s : AddressSpaceStore ι) (q : ι) :
    peak (growBy t ht n) s q = if q = t then (s t).frontier + n else (s q).frontier := by
  induction n generalizing s with
  | zero =>
    rcases eq_or_ne q t with rfl | hne
    · simp only [↓reduceIte, Nat.add_zero]
      rfl
    · simp only [hne, ↓reduceIte]
      rfl
  | succ n ih =>
    let s₁ := Function.update s t (((s t).push? 0).getD (s t))
    refine (congrArg (max (s q).frontier) (ih s₁)).trans ?_
    rcases eq_or_ne q t with rfl | hne
    · simp only [s₁, ↓reduceIte, Function.update_self, push_zero_getD]
      omega
    · simp only [s₁, hne, ↓reduceIte, Function.update_of_ne hne]
      exact max_self _

/-- When `n ≤ (s t).frontier`, `shrinkBy t ht n` lowers port `t`'s frontier by `n` and clears the
`n` released cells with `Cslib.WordRAM.clear`. -/
theorem clientState_shrinkBy (t : ι) (ht : (σ t).canShrink = true) (w n : ℕ)
    (s : AddressSpaceStore ι) (hn : n ≤ (s t).frontier) :
    (spec σ w).clientState s (shrinkBy t ht n) =
      Function.update s t
        ⟨(s t).width, (s t).frontier - n, clear (s t).mem ((s t).frontier - n) n⟩ := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.sub_zero, clear_zero]
    exact (Function.update_eq_self t s).symm
  | succ n ih =>
    let s₁ := Function.update s t ((s t).pop?.getD (s t))
    have hs₁ : s₁ t =
        ⟨(s t).width, (s t).frontier - 1, Function.update (s t).mem ((s t).frontier - 1) 0⟩ := by
      simp only [s₁, Function.update_self, pop_getD (show 1 ≤ (s t).frontier by omega)]
    have hih := ih s₁ (by
      simp only [hs₁]
      omega)
    simp only [hs₁] at hih
    refine hih.trans ((Function.update_idem ..).trans ?_)
    congr 1
    refine Cslib.WordRAM.AddressSpace.ext rfl (Nat.sub_right_comm _ _ _) (funext fun a => ?_)
    simp only [clear, Function.update_apply]
    split_ifs <;> first | rfl | omega

/-- `shrinkBy t ht n` is admissible at width `w` iff `n ≤ (s t).frontier`. -/
theorem validHistory_shrinkBy (t : ι) (ht : (σ t).canShrink = true) (w n : ℕ)
    (s : AddressSpaceStore ι) :
    (spec σ w).ValidHistory s ((spec σ w).clientHistory s (shrinkBy t ht n)) ↔
      n ≤ (s t).frontier := by
  induction n generalizing s with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | succ n ih =>
    let s₁ := Function.update s t ((s t).pop?.getD (s t))
    have hstep (h1 : 1 ≤ (s t).frontier) :
        (spec σ w).ValidHistory s₁ ((spec σ w).clientHistory s₁ (shrinkBy t ht n)) ↔
          n ≤ (s t).frontier - 1 :=
      (ih s₁).trans (iff_of_eq (congrArg (n ≤ ·) (by
        simp only [s₁, Function.update_self, pop_getD h1])))
    refine (and_congr_right hstep).trans ?_
    omega

/-- `shrinkBy t ht n` performs exactly `n` store operations. -/
theorem cost_shrinkBy (t : ι) (ht : (σ t).canShrink = true) (n : ℕ) (s : AddressSpaceStore ι) :
    cost (shrinkBy t ht n) s = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (congrArg (1 + ·) (ih _)).trans (Nat.add_comm 1 n)

/-- `shrinkBy t ht n` never raises any port's frontier, so its pointwise peak equals the initial
frontier of every port. -/
theorem peak_shrinkBy (t : ι) (ht : (σ t).canShrink = true) (n : ℕ)
    (s : AddressSpaceStore ι) (q : ι) :
    peak (shrinkBy t ht n) s q = (s q).frontier := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let s₁ := Function.update s t ((s t).pop?.getD (s t))
    refine (congrArg (max (s q).frontier) (ih s₁)).trans ?_
    rcases eq_or_ne q t with rfl | hne
    · simp only [s₁, Function.update_self, Cslib.WordRAM.AddressSpace.pop?]
      split_ifs <;> simp only [Option.getD_some, Option.getD_none] <;> omega
    · simp only [s₁, Function.update_of_ne hne]
      exact max_self _

end Laws

-- Boundary witness: width-free `step` vs. `valid` for cell-width-0 write and `w = 0` grow/shrink.
private example :
    let σ : AddressSpaceSig Unit := fun _ => .readWrite .full
    let sEmpty : AddressSpaceStore Unit := fun _ => ⟨0, 0, fun _ => 0⟩
    let sOne : AddressSpaceStore Unit := fun _ => ⟨0, 1, fun _ => 0⟩
    ¬valid (σ := σ) 1 sOne (.write () rfl 0 1) ∧
    (step (σ := σ) sOne (.write () rfl 0 1)).1 () = sOne () ∧
    ¬valid (σ := σ) 0 sEmpty (.grow () rfl) ∧
    ((step (σ := σ) sEmpty (.grow () rfl)).1 ()).frontier = 1 ∧
    ((step (σ := σ) sEmpty (.grow () rfl)).1 ()).mem 0 = 0 ∧
    (step (σ := σ) sEmpty (.grow () rfl)).2 = 0 ∧
    valid (σ := σ) 0 sOne (.shrink () rfl) ∧
    ((step (σ := σ) sOne (.shrink () rfl)).1 ()).frontier = 0 ∧
    ¬valid (σ := σ) 0 sEmpty (.shrink () rfl) ∧
    (step (σ := σ) sEmpty (.shrink () rfl)).1 () = sEmpty () := by
  intro _ sEmpty sOne
  have hnf : ¬Fits 0 1 := show ¬(1 < 2 ^ 0) by decide
  have h10 : ¬(1 ≤ 0) := Nat.not_succ_le_zero 0
  have h11 : 1 ≤ 1 := Nat.le_refl 1
  refine ⟨fun h => hnf (And.right h), ?_, hnf, ?_, ?_, rfl, h11, ?_, h10, ?_⟩
  all_goals simp only [step, sEmpty, sOne, Function.update_self,
    Cslib.WordRAM.AddressSpace.write?, Cslib.WordRAM.AddressSpace.push?,
    Cslib.WordRAM.AddressSpace.pop?, hnf, Cslib.WordRAM.fits_zero, h10, h11,
    and_false, ↓reduceIte, Option.getD_some, Option.getD_none, Nat.zero_add, Nat.sub_self]

-- Boundary witness: `onPort` (`alloc 0` vs. `alloc 1`), `growBy` at `w = 0`, and `shrinkBy`
-- (empty `n = 0` vs. `n = 2` on a 1-cell port with nonzero cell `1` above the frontier).
private example :
    let σ : AddressSpaceSig Unit := fun _ => .readWrite .full
    let sEmpty : AddressSpaceStore Unit := fun _ => ⟨0, 0, fun _ => 0⟩
    let sOne : AddressSpaceStore Unit := fun _ => ⟨0, 1, fun _ => 0⟩
    let sDirty : AddressSpaceStore Unit := fun _ => ⟨1, 1, fun a => if a = 1 then 1 else 0⟩
    let mEmpty : Memory.State := ⟨fun _ => 0, 0⟩
    (spec σ 0).clientResult sEmpty (onPort () rfl (Memory.alloc 0)) =
      (Memory.spec 0).clientResult mEmpty (Memory.alloc 0) ∧
    ((spec σ 0).clientState sEmpty (onPort () rfl (Memory.alloc 0)) ()).frontier = 0 ∧
    ((Memory.spec 0).clientState mEmpty (Memory.alloc 0)).frontier = 0 ∧
    ((spec σ 0).clientState sEmpty (onPort () rfl (Memory.alloc 0)) ()).mem =
      ((Memory.spec 0).clientState mEmpty (Memory.alloc 0)).mem ∧
    (spec σ 0).ValidHistory sEmpty
      ((spec σ 0).clientHistory sEmpty (onPort () rfl (Memory.alloc 1))) ∧
    ((spec σ 0).clientState sEmpty (onPort () rfl (Memory.alloc 1)) ()).frontier = 0 ∧
    ¬(Memory.spec 0).ValidHistory mEmpty
      ((Memory.spec 0).clientHistory mEmpty (Memory.alloc 1)) ∧
    ((Memory.spec 0).clientState mEmpty (Memory.alloc 1)).frontier = 1 ∧
    (Memory.spec 1).ValidHistory mEmpty
      ((Memory.spec 1).clientHistory mEmpty (Memory.alloc 1)) ∧
    ((Memory.spec 1).clientState mEmpty (Memory.alloc 1)).frontier = 1 ∧
    ((spec σ 1).clientState sEmpty (onPort () rfl (Memory.alloc 1)) ()).frontier = 0 ∧
    (spec σ 0).ValidHistory sOne ((spec σ 0).clientHistory sOne (growBy () rfl 0)) ∧
    ¬Fits 0 1 ∧
    ¬(spec σ 0).ValidHistory sEmpty ((spec σ 0).clientHistory sEmpty (growBy () rfl 1)) ∧
    ((spec σ 0).clientState sEmpty (growBy () rfl 1) ()).frontier = 1 ∧
    (spec σ 0).ValidHistory sEmpty ((spec σ 0).clientHistory sEmpty (shrinkBy () rfl 0)) ∧
    ¬(spec σ 0).ValidHistory sDirty ((spec σ 0).clientHistory sDirty (shrinkBy () rfl 2)) ∧
    ((spec σ 0).clientState sDirty (shrinkBy () rfl 2) ()).frontier = 0 ∧
    ((spec σ 0).clientState sDirty (shrinkBy () rfl 2) ()).mem 1 = 1 := by
  intro σ sEmpty sOne sDirty _
  have hnf : ¬Fits 0 1 := show ¬(1 < 2 ^ 0) by decide
  have h10 : ¬(1 ≤ 0) := Nat.not_succ_le_zero 0
  have h11 : 1 ≤ 1 := Nat.le_refl 1
  have hg := clientState_growBy (σ := σ) () rfl 0 1 sEmpty (fun _ _ => rfl)
  have hs2 : (spec σ 0).clientState sDirty (shrinkBy () rfl 2) () =
      ⟨1, 0, Function.update (sDirty ()).mem 0 0⟩ := by
    change (((sDirty ()).pop?.getD (sDirty ())).pop?).getD
      ((sDirty ()).pop?.getD (sDirty ())) = _
    simp only [sDirty, Cslib.WordRAM.AddressSpace.pop?, h11, h10, ↓reduceIte,
      Option.getD_some, Option.getD_none, Nat.sub_self]
  exact ⟨rfl, rfl, rfl, (clear_zero (fun _ => 0) 0).symm, ⟨fits_zero 0, trivial⟩, rfl,
    fun h => hnf (And.left h), rfl, ⟨show 1 < 2 ^ 1 by decide, trivial⟩, rfl, rfl,
    (validHistory_growBy (σ := σ) () rfl 0 0 sOne).mpr (fun h => absurd h (Nat.not_lt_zero 0)), hnf,
    fun h => hnf ((validHistory_growBy (σ := σ) () rfl 0 1 sEmpty).mp h Nat.one_pos),
    by rw [hg, Function.update_self],
    (validHistory_shrinkBy (σ := σ) () rfl 0 0 sEmpty).mpr (Nat.zero_le 0),
    fun h => absurd ((validHistory_shrinkBy (σ := σ) () rfl 0 2 sDirty).mp h)
      (show ¬(2 ≤ 1) by decide),
    congrArg Cslib.WordRAM.AddressSpace.frontier hs2,
    (congrFun (congrArg Cslib.WordRAM.AddressSpace.mem hs2) 1).trans
      (Function.update_of_ne (show (1 : ℕ) ≠ 0 by decide) 0 (sDirty ()).mem)⟩

end Cslib.DataStructure.WordRAM.AddressSpace.Store

end
