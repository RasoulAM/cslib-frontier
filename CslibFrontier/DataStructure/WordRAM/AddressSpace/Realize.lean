/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Branch
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Store
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.Realization.Bind
import CslibFrontier.Computability.WordRAM.Realization.LowMask

/-!
# Uniform native realization of multi-port store clients

`Store.Realizes` certifies one uniform structured address-space emitter
`AddressSpace.Code σ B r` for a family of `Store.Prog σ α` clients, bounding execution via
`CodeExecPeak` within `C * (Store.cost (p d) s + work d s + 1)` assembled body instructions
(excluding the trailing `Instr.halt`) and pointwise peak frontiers within `Store.peak (p d) s`.
Unlike flat `Cslib.WordRAM.Realization.Realizes`,
there is no dedicated frontier register: each port carries its own frontier inside
`Data.addressSpaces`, and every register outside the injective scratch bank `tmp` is preserved.

Every emitted program satisfies `¬Code.ReadsWidth`, ruling out basis operations marked
`Basis.ReadsWidth`. As in `AddressSpace.Op.ReadsWidth`, `Realizes.width` emits
`Op.addressSpaceWidth`, which reads a port's own stored cell width rather than the CPU register
width `w`, so it preserves `¬Code.ReadsWidth` when the store is fixed.

Register-only flat `RealizesBounded` certificates lift port-freely via `of_bounded_zero` and
`of_pure_bounded` by reserving one extra scratch register, prepending `Op.const rFr 0` (valid at
every width including `w = 0`), and invoking `CodeExecPeak.of_execBounded_zero` at bound `L = 0`.
Sequential composition (`bind`) and branching (`branch`) reuse `bindSharedLeft`, `bindSharedRight`,
`bindShared_layout`, `bindShared_appendWords`, `bind_cost_le`, `test`, `test_rename`, and
`branch_cost_le` from the flat realization kernel. All definitions and results are original library
infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.Spec`: execution, peak-frontier,
  width-blindness, and register-frame contract for a fixed scratch count, exchange factor, and
  uniform emitter.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes`: existential uniform realization
  certificate for a `Store.Prog` family.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.lowMaskProg`: exposed pure `Store.Prog`
  computing the low-bit mask `2 ^ k - 1`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.of_bounded_zero`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.of_pure_bounded`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.lowMask`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientResult_lowMaskProg`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_lowMaskProg`: port-free lifting of
  zero-frontier `RealizesBounded` certificates (including non-exposed pure `Memory.Prog`
  intrinsics) and `pure` `RealizesBounded` certificates, plus the `2 ^ k - 1` low-mask realization
  valid at all widths including `w = 0`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.of_realizesBounded`: lifting of
  non-allocating `RealizesBounded` certificates onto a writable port `t` via `Store.onPort`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.read`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.write`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.grow`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.shrink`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.width`: single-instruction realizations
  of the corresponding `Store` primitives with `work = 0`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.growBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.shrinkBy`: exact-basis bulk resize
  realizations wrapping `growCode` and `shrinkCode` behind a zero-count skip for `w = 0`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.branch`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.bind₀_of_run`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.branch₀`: sequential composition sharing
  dead predecessor scratch, conditional branching on live encoded words, and their zero-work
  absorbed forms.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.consequence_valid`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.mono_mul`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.congr`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.reindex`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.mapSimulates`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.weaken`: domain strengthening under
  valid history, constant-factor work absorption, pointwise program congruence, static input
  rewiring, basis-simulation transport, and capability-signature weakening.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.Store

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Basis Cond Fits fits_zero)
open Cslib.WordRAM.AddressSpace
  (Code CodeExecPeak Data growCode growCode_exec growCode_not_readsWidth growPost pop?_eq_some
    push?_eq_some shrinkCode shrinkCode_exec shrinkCode_not_readsWidth shrinkPost write?_eq_some)
open Cslib.WordRAM.Realization
  (RealizesBounded appendWords bindSharedLeft bindSharedRight bindShared_appendWords
    bindShared_layout bind_cost_le branch_cost_le memoryCost memoryCost_pure memoryState test
    test_rename)

universe u

/-! ## Realization contract -/

/-- Execution, peak-frontier, width-blindness, and register-frame contract for a specified scratch
count `n`, exchange factor `C`, and uniform emitter `emit`. Input registers in `src` may alias each
other and are disjoint from the injective bank `tmp`, whose first `l` slots receive the encoded
result while every register outside `tmp` is preserved. -/
@[expose] def Realizes.Spec {ι : Type u} [DecidableEq ι] {k l : ℕ} {δ α : Type}
    (σ : AddressSpaceSig ι) (B : Basis) (p : δ → Prog σ α)
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (safe : ℕ → δ → AddressSpaceStore ι → Prop) (work : δ → AddressSpaceStore ι → ℕ)
    (n C : ℕ)
    (emit : ∀ {r : ℕ}, (Fin k → Fin r) → (Fin (l + n + 1) → Fin r) → Code σ B r) : Prop :=
  ∀ {r : ℕ} (src : Fin k → Fin r) (tmp : Fin (l + n + 1) → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    ¬(emit src tmp).ReadsWidth ∧
    ∀ (w : ℕ) (d : δ) (x : Data ι r), x.Bounded w → x.regs ∘ src = input d →
      safe w d x.addressSpaces →
      (spec σ w).ValidHistory x.addressSpaces ((spec σ w).clientHistory x.addressSpaces (p d)) →
      ∃ y : Data ι r,
        CodeExecPeak w (emit src tmp) x
          (fun z pk => z = y ∧ ∀ t, pk t ≤ peak (p d) x.addressSpaces t)
          (C * (cost (p d) x.addressSpaces + work d x.addressSpaces + 1)) ∧
        y.addressSpaces = (spec σ w).clientState x.addressSpaces (p d) ∧
        (∀ i : Fin l, y.regs (tmp (Fin.castAdd (n + 1) i)) =
          output ((spec σ w).clientResult x.addressSpaces (p d)) i) ∧
        ∀ i, (∀ j, tmp j ≠ i) → y.regs i = x.regs i

/-- Uniform width-blind native realization of a `Store.Prog` family in `AddressSpace.Code σ B r`.
The scratch count `n`, exchange factor `C`, and emitter precede every register layout, CPU word
width `w`, input `d`, and initial store. -/
@[expose] def Realizes {ι : Type u} [DecidableEq ι] {k l : ℕ} {δ α : Type}
    (σ : AddressSpaceSig ι) (B : Basis) (p : δ → Prog σ α)
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (safe : ℕ → δ → AddressSpaceStore ι → Prop) (work : δ → AddressSpaceStore ι → ℕ) : Prop :=
  ∃ n C : ℕ,
    ∃ emit : ∀ {r : ℕ}, (Fin k → Fin r) → (Fin (l + n + 1) → Fin r) → Code σ B r,
      Realizes.Spec σ B p input output safe work n C emit

namespace Realizes

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
  {k l : ℕ} {δ α : Type}

/-! ## Port-free lifting from zero-frontier `RealizesBounded` -/

/-- Lift a `RealizesBounded` certificate whose `Memory.Prog` is admissible from the empty memory
`⟨fun _ => 0, 0⟩`, keeps the frontier at `0`, and returns `f d` under `safeM` into a port-free
`Store.Realizes` certificate for `pure (f d)`. Prepends `Op.const rFr 0` in one extra scratch
register (`n + 1`, `C + 1`), so it holds at every width including `w = 0` and on empty `ι`. -/
theorem of_bounded_zero {p : δ → Memory.Prog α} {f : δ → α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safeM : ℕ → δ → Memory.State → Prop} {workM : δ → Memory.State → ℕ}
    (h : RealizesBounded B p input output safeM workM)
    (hvalid : ∀ w d, safeM w d ⟨fun _ => 0, 0⟩ →
      (Memory.spec w).ValidHistory ⟨fun _ => 0, 0⟩
        ((Memory.spec w).clientHistory ⟨fun _ => 0, 0⟩ (p d)))
    (hfr : ∀ w d, safeM w d ⟨fun _ => 0, 0⟩ →
      ((Memory.spec w).clientState ⟨fun _ => 0, 0⟩ (p d)).frontier = 0)
    (hres : ∀ w d, safeM w d ⟨fun _ => 0, 0⟩ →
      (Memory.spec w).clientResult ⟨fun _ => 0, 0⟩ (p d) = f d) :
    Realizes σ B (fun d => pure (f d)) input output
      (fun w d _ => safeM w d ⟨fun _ => 0, 0⟩)
      (fun d _ => memoryCost (p d) ⟨fun _ => 0, 0⟩ + workM d ⟨fun _ => 0, 0⟩) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n + 1, C + 1, fun src tmp =>
    .seq (.op (.const (tmp ⟨l + n + 1, by omega⟩) 0))
      (Code.ofCodeRegOnly (emit (tmp ⟨l + n + 1, by omega⟩) src (tmp ∘ Fin.castLE (by omega)))),
    ?_⟩
  intro r src tmp hi hd
  let iFr : Fin (l + (n + 1) + 1) := ⟨l + n + 1, by omega⟩
  let iSub : Fin (l + n + 1) → Fin (l + (n + 1) + 1) := Fin.castLE (by omega)
  have hne_fr (j : Fin (l + n + 1)) : (tmp ∘ iSub) j ≠ tmp iFr := by
    intro heq
    have hv := congrArg Fin.val (hi heq)
    change j.val = l + n + 1 at hv
    omega
  obtain ⟨hnw, hrun⟩ := he (tmp iFr) src (tmp ∘ iSub)
    (hi.comp (Fin.castLE_injective _)) (fun i j => hd i (iSub j)) hne_fr (fun i => hd i iFr)
  refine ⟨?_, fun w d x hx hin hsafe _ => ?_⟩
  · rw [Code.readsWidth_seq, Code.readsWidth_op, Code.readsWidth_ofCodeRegOnly]
    exact fun hr => hr.elim id hnw
  let x₁ := x.set (tmp iFr) 0
  let u : Cslib.WordRAM.Data r := ⟨x₁.regs, fun _ => 0⟩
  have hms : memoryState (tmp iFr) u = ⟨fun _ => 0, 0⟩ :=
    Memory.State.ext rfl (Function.update_self (tmp iFr) 0 x.regs)
  have hu_bd : u.Bounded w := ⟨(hx.set (i := tmp iFr) (fits_zero w)).1, fun _ => fits_zero w⟩
  have hin' : u.regs ∘ src = input d := funext fun i =>
    (Function.update_of_ne (hd i iFr) 0 x.regs).trans (congrFun hin i)
  have hrun' := hrun w d u hu_bd hin'
  rw [hms] at hrun'
  obtain ⟨y, hy, hm, hout, hframe⟩ := hrun' hsafe (hvalid w d hsafe)
  have hy_fr : y.regs (tmp iFr) = 0 :=
    (congrArg Memory.State.frontier hm).trans (hfr w d hsafe)
  dsimp only [Cslib.WordRAM.Realization.Realizes.execBounded] at hy
  rw [hy_fr] at hy
  refine ⟨⟨y.regs, x.addressSpaces⟩,
    (CodeExecPeak.seq_eq_same
      (CodeExecPeak.const (σ := σ) (B := B) (x := x) (d := tmp iFr) (fits_zero w))
      (fun _ => le_rfl)
      (CodeExecPeak.of_execBounded_zero (σ := σ) (x := x₁) hy)).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => (hp t).le⟩) ?_,
    rfl, fun i => (hout i).trans (congrArg (fun a => output a i) (hres w d hsafe)),
    fun i htmp => (hframe i (htmp iFr).symm (fun j => htmp (iSub j))).trans
      (Function.update_of_ne (htmp iFr).symm 0 x.regs)⟩
  change 1 + C * (memoryCost (p d) ⟨fun _ => 0, 0⟩ + workM d ⟨fun _ => 0, 0⟩ + 1) ≤
    (C + 1) * (0 + (memoryCost (p d) ⟨fun _ => 0, 0⟩ + workM d ⟨fun _ => 0, 0⟩) + 1)
  rw [Nat.succ_mul, Nat.zero_add]
  omega

/-- Lift a `RealizesBounded` certificate for a `pure` `Memory.Prog` into `Store.Realizes` with no
port witness, valid at every CPU width including `w = 0`. -/
theorem of_pure_bounded {f : δ → α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safeM : ℕ → δ → Memory.State → Prop} {workM : δ → Memory.State → ℕ}
    (h : RealizesBounded B (fun d => pure (f d)) input output safeM workM) :
    Realizes σ B (fun d => pure (f d)) input output
      (fun w d _ => safeM w d ⟨fun _ => 0, 0⟩)
      (fun d _ => workM d ⟨fun _ => 0, 0⟩) := by
  simpa only [memoryCost_pure, Nat.zero_add] using
    of_bounded_zero (σ := σ) (f := f) h
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Lift a flat `RealizesBounded` certificate onto writable port `t` via `Store.onPort`, requiring
`(s t).width = w`, `Fits w (s t).frontier`, `safeM`, and a non-allocating run. Prepends
`Op.addressSpaceLen` into one extra scratch register (`n + 1`, `C + 1`), so it holds at every CPU
width including `w = 0`. -/
theorem of_realizesBounded {p : δ → Memory.Prog α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safeM : ℕ → δ → Memory.State → Prop} {workM : δ → Memory.State → ℕ}
    (t : ι) (ht : (σ t).canWrite = true)
    (h : RealizesBounded B p input output safeM workM) :
    Realizes σ B (fun d => Store.onPort t ht (p d)) input output
      (fun w d s => (s t).width = w ∧ Fits w (s t).frontier ∧
        safeM w d ⟨(s t).mem, (s t).frontier⟩ ∧
        ((Memory.spec 0).clientState ⟨(s t).mem, (s t).frontier⟩ (p d)).frontier ≤ (s t).frontier)
      (fun d s => workM d ⟨(s t).mem, (s t).frontier⟩) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n + 1, C + 1, fun src tmp =>
    .seq (.op (.addressSpaceLen (tmp ⟨l + n + 1, by omega⟩) t))
      (Code.ofCode t ht (emit (tmp ⟨l + n + 1, by omega⟩) src (tmp ∘ Fin.castLE (by omega)))),
    ?_⟩
  intro r src tmp hi hd
  let iFr : Fin (l + (n + 1) + 1) := ⟨l + n + 1, by omega⟩
  let iSub : Fin (l + n + 1) → Fin (l + (n + 1) + 1) := Fin.castLE (by omega)
  have hiSub : Function.Injective (tmp ∘ iSub) := hi.comp (Fin.castLE_injective _)
  have hne_fr (j : Fin (l + n + 1)) : (tmp ∘ iSub) j ≠ tmp iFr := fun heq => by
    have hv : j.val = l + n + 1 := congrArg Fin.val (hi heq)
    omega
  have hnw := (he (tmp iFr) src (tmp ∘ iSub) hiSub (fun i j => hd i (iSub j)) hne_fr
    (fun i => hd i iFr)).1
  refine ⟨?_, fun w d x hx hin ⟨hw, hff, hsafe, hfr0⟩ hv => ?_⟩
  · rw [Code.readsWidth_seq, Code.readsWidth_op, Code.readsWidth_ofCode]
    exact fun hr => hr.elim id hnw
  let x₁ := x.set (tmp iFr) (x.addressSpaces t).frontier
  let ms : Memory.State := ⟨(x.addressSpaces t).mem, (x.addressSpaces t).frontier⟩
  have hms : memoryState (tmp iFr) (x₁.toWordRAMData t) = ms :=
    Memory.State.ext rfl (Function.update_self (tmp iFr) _ x.regs)
  have hfrw : ((Memory.spec w).clientState ms (p d)).frontier ≤ (x.addressSpaces t).frontier := by
    rw [Cslib.WordRAM.Realization.clientState_width]
    exact hfr0
  have hvM : (Memory.spec w).ValidHistory ms ((Memory.spec w).clientHistory ms (p d)) :=
    (validHistory_onPort t ht w (p d) x.addressSpaces hw
      (fun a _ => hw ▸ (hx.2 t).mem_fits a) hfrw).mp hv
  have hin' : x₁.regs ∘ src = input d := funext fun i =>
    (Function.update_of_ne (hd i iFr) _ x.regs).trans (congrFun hin i)
  obtain ⟨y, hy, hm, hout, hframe⟩ := CodeExecPeak.of_realizesBounded ht he (tmp iFr) src
    (tmp ∘ iSub) hiSub (fun i j => hd i (iSub j)) hne_fr (fun i => hd i iFr) d (x := x₁)
    hw.ge ((hx.set (i := tmp iFr) hff).toWordRAMData hw.le) hin'
    (hms.symm ▸ (hsafe : safeM w d ms)) (hms.symm ▸ hvM) (hms.symm ▸ hfrw)
  rw [hms] at hy hm hout
  refine ⟨x₁.embedWordRAM t y,
    CodeExecPeak.mono (CodeExecPeak.seq_eq_same
        (CodeExecPeak.addressSpaceLen (σ := σ) (B := B) (x := x) (d := tmp iFr) (t := t) hff)
        (fun _ => le_rfl) hy)
      (fun _ _ ⟨hz, hp⟩ => And.intro hz fun q =>
        (hp q).le.trans_eq (peak_onPort t ht (p d) x.addressSpaces q).symm) ?_,
    ?_, fun i => (hout i).trans (congrArg (fun a => output a i)
      (clientResult_onPort t ht w (p d) x.addressSpaces hw.ge hvM hfrw).symm),
    fun i htmp => (hframe i (htmp iFr).symm (fun j => htmp (iSub j))).trans
      (Function.update_of_ne (htmp iFr).symm _ x.regs)⟩
  · dsimp only
    rw [cost_onPort t ht w (p d) x.addressSpaces hw.ge hvM hfrw]
    change 1 + C * (memoryCost (p d) ms + workM d ms + 1) ≤
      (C + 1) * (memoryCost (p d) ms + workM d ms + 1)
    rw [Nat.succ_mul]
    omega
  · dsimp only
    rw [clientState_onPort t ht w (p d) x.addressSpaces hw.ge hvM hfrw,
      ← congrArg Memory.State.mem hm]
    rfl

/-! ## Single-instruction store primitives -/

private theorem of_op_word {p : δ → Prog σ ℕ} {input : δ ↪ (Fin k → ℕ)}
    (mk : ∀ {r : ℕ}, (Fin k → Fin r) → Fin r → Cslib.WordRAM.AddressSpace.Op σ B r)
    (hnw : ∀ {r : ℕ} (src : Fin k → Fin r) (dst : Fin r), ¬(mk src dst).ReadsWidth)
    (hstep : ∀ {r : ℕ} (src : Fin k → Fin r) (dst : Fin r) (w : ℕ) (d : δ) (x : Data ι r),
      x.regs ∘ src = input d →
      (spec σ w).ValidHistory x.addressSpaces ((spec σ w).clientHistory x.addressSpaces (p d)) →
      CodeExecPeak w (.op (mk src dst)) x
        (fun z pk =>
          z = (⟨x.regs, (spec σ w).clientState x.addressSpaces (p d)⟩ : Data ι r).set dst
            ((spec σ w).clientResult x.addressSpaces (p d)) ∧
          ∀ t, pk t ≤ peak (p d) x.addressSpaces t) 1) :
    Realizes σ B p input (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) := by
  refine ⟨0, 1, fun src tmp => .op (mk src (tmp 0)), fun src tmp _ _ => ?_⟩
  refine ⟨(Code.readsWidth_op _).not.mpr (hnw src (tmp 0)), fun w d x _ hin _ hv => ?_⟩
  refine ⟨_, (hstep src (tmp 0) w d x hin hv).mono_bound (by omega), rfl, fun j => ?_,
    fun _ htmp => Function.update_of_ne (htmp 0).symm _ _⟩
  rw [Fin.eq_zero j]
  exact Function.update_self _ _ _

private theorem of_op_unit {p : δ → Prog σ Unit} {input : δ ↪ (Fin k → ℕ)}
    (mk : ∀ {r : ℕ}, (Fin k → Fin r) → Cslib.WordRAM.AddressSpace.Op σ B r)
    (hnw : ∀ {r : ℕ} (src : Fin k → Fin r), ¬(mk src).ReadsWidth)
    (hstep : ∀ {r : ℕ} (src : Fin k → Fin r) (w : ℕ) (d : δ) (x : Data ι r),
      x.regs ∘ src = input d →
      (spec σ w).ValidHistory x.addressSpaces ((spec σ w).clientHistory x.addressSpaces (p d)) →
      CodeExecPeak w (.op (mk src)) x
        (fun z pk => z = ⟨x.regs, (spec σ w).clientState x.addressSpaces (p d)⟩ ∧
          ∀ t, pk t ≤ peak (p d) x.addressSpaces t) 1) :
    Realizes σ B p input (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  ⟨0, 1, fun src _ => .op (mk src), fun src _ _ _ =>
    ⟨(Code.readsWidth_op _).not.mpr (hnw src), fun w d x _ hin _ hv =>
      ⟨_, (hstep src w d x hin hv).mono_bound (by omega), rfl, fun i => i.elim0, fun _ _ => rfl⟩⟩⟩

/-- Realize `Store.read t` at a live address word `input d i` via a single `Op.load`. -/
theorem read (input : δ ↪ (Fin k → ℕ)) (t : ι) (i : Fin k) :
    Realizes σ B (fun d => Store.read t (input d i)) input
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_op_word (fun src dst => .load dst t (src i)) (fun _ _ => id) fun src dst w d x hin hv => by
    have hi : x.regs (src i) = input d i := congrFun hin i
    have ⟨ha, hfit⟩ :
        input d i < (x.addressSpaces t).frontier ∧ Fits w ((x.addressSpaces t).mem (input d i)) :=
      hv.1
    refine (CodeExecPeak.load (x := x) (d := dst) (a := src i) (t := t)
      (hi.symm ▸ ha) (hi.symm ▸ hfit)).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨?_, fun q => (hp q).le.trans (Nat.le_max_left _ _)⟩) le_rfl
    rw [hi] at hz
    exact hz

/-- Realize `Store.write t ht` from live address and value words via a single `Op.store`. -/
theorem write (input : δ ↪ (Fin k → ℕ)) (t : ι) (ht : (σ t).canWrite = true) (i j : Fin k) :
    Realizes σ B (fun d => Store.write t ht (input d i) (input d j)) input
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_op_unit (fun src => .store t ht (src i) (src j)) (fun _ => id) fun src _ d x hin hv => by
    have hi : x.regs (src i) = input d i := congrFun hin i
    have hj : x.regs (src j) = input d j := congrFun hin j
    have ⟨ha, hfit⟩ :
        input d i < (x.addressSpaces t).frontier ∧ Fits (x.addressSpaces t).width (input d j) :=
      hv.1
    obtain ⟨b', hw⟩ : ∃ b', (x.addressSpaces t).write? (input d i) (input d j) = some b' :=
      ⟨_, write?_eq_some.mpr ⟨ha, hfit, rfl⟩⟩
    refine .op (y := x.setAddressSpace t
        (((x.addressSpaces t).write? (input d i) (input d j)).getD (x.addressSpaces t)))
      ?_ ⟨rfl, fun _ => le_rfl⟩
    change ((x.addressSpaces t).write? (x.regs (src i)) (x.regs (src j))).map
      (x.setAddressSpace t) = some _
    rw [hi, hj, hw]
    rfl

/-- Realize `Store.grow t ht` via a single `Op.grow`, returning the previous frontier. -/
theorem grow (input : δ ↪ (Fin k → ℕ)) (t : ι) (ht : (σ t).canGrow = true) :
    Realizes σ B (fun _ => Store.grow t ht) input
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_op_word (fun _ dst => .grow dst t ht) (fun _ _ => id) fun _ dst _ _ x _ hv => by
    obtain ⟨b', hp⟩ : ∃ b', (x.addressSpaces t).push? 0 = some b' :=
      ⟨_, push?_eq_some.mpr ⟨fits_zero _, rfl⟩⟩
    refine .op (y := (x.setAddressSpace t
        (((x.addressSpaces t).push? 0).getD (x.addressSpaces t))).set dst
        (x.addressSpaces t).frontier)
      (Cslib.WordRAM.AddressSpace.Op.eval_grow_eq_some.mpr ⟨hv.1, b', hp, ?_⟩)
      ⟨rfl, fun _ => le_rfl⟩
    rw [hp, Option.getD_some]

/-- Realize `Store.shrink t ht` via a single `Op.shrink`. -/
theorem shrink (input : δ ↪ (Fin k → ℕ)) (t : ι) (ht : (σ t).canShrink = true) :
    Realizes σ B (fun _ => Store.shrink t ht) input
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_op_unit (fun _ => .shrink t ht) (fun _ => id) fun _ _ _ x _ hv => by
    obtain ⟨b', hp⟩ : ∃ b', (x.addressSpaces t).pop? = some b' :=
      ⟨_, pop?_eq_some.mpr ⟨hv.1, rfl⟩⟩
    refine .op (y := x.setAddressSpace t ((x.addressSpaces t).pop?.getD (x.addressSpaces t)))
      ?_ ⟨rfl, fun _ => le_rfl⟩
    change (x.addressSpaces t).pop?.map (x.setAddressSpace t) = some _
    rw [hp]
    rfl

/-- Realize `Store.width t` via a single `Op.addressSpaceWidth`, reading port `t`'s stored cell
width without reading the CPU register width `w`. -/
theorem width (input : δ ↪ (Fin k → ℕ)) (t : ι) :
    Realizes σ B (fun _ => Store.width t) input
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_op_word (fun _ dst => .addressSpaceWidth dst t) (fun _ _ => id) fun _ _ _ _ _ _ hv =>
    .op (Data.put_eq_some.mpr ⟨hv.1, rfl⟩) ⟨rfl, fun _ => le_rfl⟩

private theorem of_count_guarded {p : ℕ → Prog σ Unit} {n C : ℕ} (hC : 2 ≤ C)
    (hp0 : p 0 = pure ())
    (body : ∀ {r : ℕ}, Fin r → (Fin (0 + n + 1) → Fin r) → Code σ .exact r)
    (hnw : ∀ {r : ℕ} (c : Fin r) (tmp : Fin (0 + n + 1) → Fin r), ¬(body c tmp).ReadsWidth)
    (hpos : ∀ {r : ℕ} (c : Fin r) (tmp : Fin (0 + n + 1) → Fin r),
      Function.Injective tmp → (∀ j, c ≠ tmp j) →
      ∀ (w d : ℕ) (x : Data ι r), x.Bounded w → 0 < d → Fits w 1 → Fits w d →
        (x.set (tmp 0) 0).regs c = d →
        (spec σ w).ValidHistory x.addressSpaces ((spec σ w).clientHistory x.addressSpaces (p d)) →
        ∃ (y : Data ι r) (T : ℕ),
          CodeExecPeak w (body c tmp) (x.set (tmp 0) 0)
            (fun z pk => z = y ∧ ∀ q, pk q ≤ peak (p d) x.addressSpaces q) T ∧
          1 + (T + 2) ≤ C * (cost (p d) x.addressSpaces + 0 + 1) ∧
          y.addressSpaces = (spec σ w).clientState x.addressSpaces (p d) ∧
          ∀ i, (∀ j, tmp j ≠ i) → y.regs i = x.regs i) :
    Realizes σ .exact p (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) := by
  refine ⟨n, C, fun src tmp =>
    .seq (.op (.const (tmp 0) 0)) (.branch (.eq (src 0) (tmp 0)) .skip (body (src 0) tmp)),
    fun src tmp hi hd => ?_⟩
  refine ⟨?_, fun w d x hx hin _ hv => ?_⟩
  · rw [Code.readsWidth_seq, Code.readsWidth_op, Code.readsWidth_branch]
    exact fun hr => hr.elim id fun hb => hb.elim Code.readsWidth_skip (hnw (src 0) tmp)
  have hsrc : x.regs (src 0) = d := congrFun hin 0
  have hsrc1 : (x.set (tmp 0) 0).regs (src 0) = d :=
    (Function.update_of_ne (hd 0 0) 0 x.regs).trans hsrc
  have htmp0 : (x.set (tmp 0) 0).regs (tmp 0) = 0 := Function.update_self (tmp 0) 0 x.regs
  have hc0 := CodeExecPeak.const (σ := σ) (B := .exact) (x := x) (d := tmp 0) (fits_zero w)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨x.set (tmp 0) 0,
      CodeExecPeak.mono_bound (CodeExecPeak.seq_eq_same hc0 (fun _ => le_rfl)
        (CodeExecPeak.branch_pos (c := .eq (src 0) (tmp 0)) (hsrc1.trans htmp0.symm)
          (.skip (And.intro rfl fun _ => by
            rw [hp0]
            exact le_rfl)))) ?_,
      by
        rw [hp0]
        rfl,
      fun i => i.elim0, fun _ htmp => Function.update_of_ne (htmp 0).symm _ _⟩
    rw [hp0]
    change 1 + (0 + 1) ≤ C * (0 + 0 + 1)
    omega
  · have hfd : Fits w d := hsrc ▸ hx.1 (src 0)
    have h1 : Fits w 1 := lt_of_le_of_lt hd_pos hfd
    obtain ⟨y, T, hex, hT, hm, hfr⟩ :=
      hpos (src 0) tmp hi (hd 0) w d x hx hd_pos h1 hfd hsrc1 hv
    have hne : ¬(Cond.eq (src 0) (tmp 0)).Holds ⟨(x.set (tmp 0) 0).regs, fun _ => 0⟩ := by
      change (x.set (tmp 0) 0).regs (src 0) ≠ (x.set (tmp 0) 0).regs (tmp 0)
      omega
    exact ⟨y, (CodeExecPeak.seq_eq_same hc0 (fun _ => le_rfl)
      (CodeExecPeak.branch_neg hne hex)).mono_bound hT, hm, fun i => i.elim0, hfr⟩

/-- Realize `Store.growBy t ht` in `Basis.exact` using `growCode`, guarded by a zero-count skip so
`d = 0` succeeds at `w = 0` without assuming `Fits w 1`. -/
theorem growBy (t : ι) (ht : (σ t).canGrow = true) :
    Realizes σ .exact (Store.growBy t ht) (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_count_guarded (n := 3) (C := 8) (by omega) rfl
    (fun c tmp => growCode t ht c (tmp 0) (tmp 1) (tmp 2) (tmp 3))
    (fun c tmp => growCode_not_readsWidth t ht c (tmp 0) (tmp 1) (tmp 2) (tmp 3))
    fun c tmp hi hd w d x hx hd_pos h1 _ hsrc1 hv => by
      have hnd : [c, tmp 0, tmp 1, tmp 2, tmp 3].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, ← ne_eq, List.nodup_nil, and_true, hi.ne_iff]
        exact ⟨⟨hd 0, hd 1, hd 2, hd 3⟩, ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide⟩, by decide⟩
      have hfit : Fits w ((x.addressSpaces t).frontier + d) :=
        (validHistory_growBy t ht w d x.addressSpaces).mp hv hd_pos
      have hz : ∀ a, (x.addressSpaces t).frontier ≤ a → (x.addressSpaces t).mem a = 0 :=
        fun _ ha => (hx.2 t).zero_above ha
      have hex := growCode_exec (hg := ht) (x := x.set (tmp 0) 0) hz hnd h1 (by
        rw [hsrc1]
        exact hfit)
      refine ⟨_, _, CodeExecPeak.mono hex
          (fun _ _ ⟨hy, hp⟩ => And.intro hy fun q => ?_) le_rfl, ?_, ?_, fun i htmp => ?_⟩
      · rw [hp q, peak_growBy]
        simp only [growPost, Data.set_addressSpaces, hsrc1]
        rcases eq_or_ne q t with rfl | hne
        · simp only [Function.update_self, ↓reduceIte, le_refl]
        · simp only [Function.update_of_ne hne, hne, ↓reduceIte, le_refl]
      · rw [hsrc1, cost_growBy]
        omega
      · rw [clientState_growBy t ht w d x.addressSpaces hz]
        simp only [growPost, Data.set_addressSpaces, hsrc1]
      · simp only [growPost, Data.set_regs, Function.update_of_ne (htmp _).symm]

/-- Realize `Store.shrinkBy t ht` in `Basis.exact` using `shrinkCode`, guarded by a zero-count skip
so `d = 0` succeeds at `w = 0` without assuming `Fits w 1`. -/
theorem shrinkBy (t : ι) (ht : (σ t).canShrink = true) :
    Realizes σ .exact (Store.shrinkBy t ht) (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
  of_count_guarded (n := 1) (C := 7) (by omega) rfl
    (fun c tmp => shrinkCode t ht c (tmp 0) (tmp 1))
    (fun c tmp => shrinkCode_not_readsWidth t ht c (tmp 0) (tmp 1))
    fun c tmp hi hd w d x _ _ h1 hfd hsrc1 hv => by
      have hnd : [c, tmp 0, tmp 1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, ← ne_eq, List.nodup_nil, and_true, hi.ne_iff]
        exact ⟨⟨hd 0, hd 1⟩, by decide⟩
      have hle : d ≤ (x.addressSpaces t).frontier :=
        (validHistory_shrinkBy t ht w d x.addressSpaces).mp hv
      have hex := shrinkCode_exec (hs := ht) (x := x.set (tmp 0) 0) hnd h1
        (hsrc1.symm ▸ hfd) (by
          rw [hsrc1]
          exact hle)
      refine ⟨_, _, CodeExecPeak.mono hex (fun _ _ ⟨hy, hp⟩ => And.intro hy fun q =>
        (hp q).le.trans_eq (peak_shrinkBy t ht d x.addressSpaces q).symm) le_rfl, ?_, ?_,
        fun i htmp => ?_⟩
      · rw [hsrc1, cost_shrinkBy]
        omega
      · rw [clientState_shrinkBy t ht w d x.addressSpaces hle]
        simp only [shrinkPost, Data.set_addressSpaces, hsrc1]
      · simp only [shrinkPost, Data.set_regs, Function.update_of_ne (htmp _).symm]

/-! ## Sequential composition and branching -/

/-- Sequential realization sharing dead predecessor scratch via `bindSharedLeft` and
`bindSharedRight`. The continuation receives the original inputs appended with the first stage's
encoded answer, and the local-work grade charges one unit for sequencing. -/
theorem bind {β : Type} {m : ℕ}
    {p : δ → Prog σ α} {q : δ × α → Prog σ β}
    {input : δ ↪ (Fin k → ℕ)} {answer : α ↪ (Fin l → ℕ)} {output : β ↪ (Fin m → ℕ)}
    {safeP : ℕ → δ → AddressSpaceStore ι → Prop}
    {safeQ : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {workP : δ → AddressSpaceStore ι → ℕ} {workQ : δ × α → AddressSpaceStore ι → ℕ}
    (hP : Realizes σ B p input answer safeP workP)
    (hQ : Realizes σ B q (appendWords input answer) output safeQ workQ) :
    Realizes σ B (fun d => (p d).bind (fun a => q (d, a))) input output
      (fun w d s => safeP w d s ∧
        safeQ w (d, (spec σ 0).clientResult s (p d)) ((spec σ 0).clientState s (p d)))
      (fun d s => workP d s +
        workQ (d, (spec σ 0).clientResult s (p d)) ((spec σ 0).clientState s (p d)) + 1) := by
  obtain ⟨n₁, C₁, emitP, hsP⟩ := hP
  obtain ⟨n₂, C₂, emitQ, hsQ⟩ := hQ
  refine ⟨l + max n₁ n₂, max C₁ C₂, fun src tmp =>
    .seq (emitP src (tmp ∘ bindSharedRight))
      (emitQ (Fin.append src fun a => tmp (bindSharedRight (Fin.castAdd (n₁ + 1) a)))
        (tmp ∘ bindSharedLeft)), fun {r} src tmp hi hd => ?_⟩
  let srcQ := Fin.append src fun a => tmp (bindSharedRight (Fin.castAdd (n₁ + 1) a))
  obtain ⟨hr₁, hl₁, hd₁, _⟩ := bindShared_layout (m := m) (l := l) (n₁ := n₁) (n₂ := n₂)
    (frontier := Fin.last r) (src := Fin.castSucc ∘ src) (tmp := Fin.castSucc ∘ tmp)
    ((Fin.castSucc_injective r).comp hi) (fun i j h => hd i j (Fin.castSucc_injective r h))
    (fun j => Fin.castSucc_ne_last (tmp j)) (fun i => Fin.castSucc_ne_last (src i))
  have hdQ (i : Fin (k + l)) (j : Fin (m + n₂ + 1)) : srcQ i ≠ (tmp ∘ bindSharedLeft) j := by
    cases i using Fin.addCases with
    | left a => simpa only [srcQ, Fin.append_left, Function.comp_apply] using hd a _
    | right b =>
      intro heq
      refine hd₁ (Fin.natAdd k b) j ?_
      simp only [srcQ, Fin.append_right, Function.comp_apply] at heq ⊢
      exact congrArg Fin.castSucc heq
  obtain ⟨hnwP, hrunP⟩ := hsP src (tmp ∘ bindSharedRight)
    (fun _ _ h => hr₁ (congrArg Fin.castSucc h)) (fun i _ => hd i _)
  obtain ⟨hnwQ, hrunQ⟩ := hsQ srcQ (tmp ∘ bindSharedLeft)
    (fun _ _ h => hl₁ (congrArg Fin.castSucc h)) hdQ
  refine ⟨fun hr => ((Code.readsWidth_seq _ _).mp hr).elim hnwP hnwQ,
    fun w d x hx hin ⟨hsP', hsQ'⟩ hv => ?_⟩
  obtain ⟨hvP, hvQ⟩ := (validHistory_bind w (p d) (fun b => q (d, b)) x.addressSpaces).mp hv
  obtain ⟨z, hexP, hmP, houtP, hfrP⟩ := hrunP w d x hx hin hsP' hvP
  obtain ⟨z₀, _, ⟨hz₀, _⟩, hz_bd⟩ := (hexP.post_bounded hx).exists_post
  subst z₀
  have ha := clientResult_width w (p d) x.addressSpaces
  have hmP0 := hmP.trans (clientState_width w (p d) x.addressSpaces)
  have hinQ : z.regs ∘ srcQ =
      appendWords input answer (d, (spec σ 0).clientResult x.addressSpaces (p d)) :=
    bindShared_appendWords (m := m) (n₁ := n₁) (n₂ := n₂) (frontier := tmp 0)
      (x := ⟨x.regs, fun _ => 0⟩) (z := ⟨z.regs, fun _ => 0⟩) hin (fun i _ => hfrP i) hd
      (fun i => hd i 0) (fun j => (houtP j).trans (congrArg (fun b => answer b j) ha))
  rw [ha, ← hmP] at hvQ
  obtain ⟨y, hexQ, hmQ, houtQ, hfrQ⟩ :=
    hrunQ w (d, (spec σ 0).clientResult x.addressSpaces (p d)) z hz_bd hinQ (hmP0.symm ▸ hsQ') hvQ
  have hex := hexP.seq
    (post := fun u pk => u = y ∧ ∀ t, pk t ≤ peak ((p d).bind fun b => q (d, b)) x.addressSpaces t)
    fun z' _ ⟨hz, hp₁⟩ => by
      subst z'
      refine CodeExecPeak.mono hexQ (fun _ _ ⟨hy, hp₂⟩ => And.intro hy fun t => ?_) le_rfl
      rw [peak_bind, ← hmP0]
      exact Nat.max_le.mpr
        ⟨(hp₁ t).trans (Nat.le_max_left _ _), (hp₂ t).trans (Nat.le_max_right _ _)⟩
  refine ⟨y, hex.mono_bound ?_, ?_, fun i => (houtQ i).trans ?_, fun i htmp =>
    (hfrQ i fun j => htmp (bindSharedLeft j)).trans (hfrP i fun j => htmp (bindSharedRight j))⟩
  · dsimp only
    rw [cost_bind, hmP0]
    exact bind_cost_le (by omega)
  · rw [hmQ, hmP, ← ha]
    exact ((spec σ w).clientState_bind (p d) (fun b => q (d, b)) x.addressSpaces).symm
  · rw [hmP, ← ha]
    exact congrArg (fun b => output b i)
      ((spec σ w).clientResult_bind (p d) (fun b => q (d, b)) x.addressSpaces).symm

/-- Conditional realization on a native register test over the live encoded input words. Only the
selected branch's domain, history admissibility, and local work are required at runtime. -/
theorem branch {pos neg : δ → Prog σ α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safePos safeNeg : ℕ → δ → AddressSpaceStore ι → Prop}
    {workPos workNeg : δ → AddressSpaceStore ι → ℕ}
    (c : Cond k)
    (hp : Realizes σ B pos input output safePos workPos)
    (hn : Realizes σ B neg input output safeNeg workNeg) :
    Realizes σ B (fun d => if test c (input d) then pos d else neg d) input output
      (fun w d s => if test c (input d) then safePos w d s else safeNeg w d s)
      (fun d s => (if test c (input d) then workPos d s else workNeg d s) + 2) := by
  obtain ⟨np, Cp, emitP, hsp⟩ := hp
  obtain ⟨nn, Cn, emitN, hsn⟩ := hn
  refine ⟨max np nn, max Cp Cn + 2, fun src tmp =>
    .branch (c.rename src)
      (emitP src (tmp ∘ Fin.castLE (by omega)))
      (emitN src (tmp ∘ Fin.castLE (by omega))), fun src tmp hi hd => ?_⟩
  let ip : Fin (l + np + 1) → Fin (l + max np nn + 1) := Fin.castLE (by omega)
  let ineg : Fin (l + nn + 1) → Fin (l + max np nn + 1) := Fin.castLE (by omega)
  obtain ⟨hnp, hrp⟩ := hsp src (tmp ∘ ip)
    (hi.comp (Fin.castLE_injective _)) (fun i j => hd i (ip j))
  obtain ⟨hnn, hrn⟩ := hsn src (tmp ∘ ineg)
    (hi.comp (Fin.castLE_injective _)) (fun i j => hd i (ineg j))
  refine ⟨fun hr => ((Code.readsWidth_branch _ _ _).mp hr).elim hnp hnn,
    fun w d x hx hin hsafe hv => ?_⟩
  have hc := test_rename c src ⟨x.regs, fun _ => 0⟩ (input d) hin
  by_cases ht : test c (input d)
  · simp only [ite_eq_left ht] at hsafe hv ⊢
    obtain ⟨y, hy, hm, hout, hfr⟩ := hrp w d x hx hin hsafe hv
    exact ⟨y, (CodeExecPeak.branch_pos (hc.mpr ht) hy).mono_bound
      (branch_cost_le (Nat.le_max_left _ _) (by omega) (by omega)),
      hm, hout, fun i htmp => hfr i fun j => htmp (ip j)⟩
  · simp only [ite_eq_right ht] at hsafe hv ⊢
    obtain ⟨y, hy, hm, hout, hfr⟩ := hrn w d x hx hin hsafe hv
    exact ⟨y, (CodeExecPeak.branch_neg (mt hc.mp ht) hy).mono_bound
      (branch_cost_le (Nat.le_max_right _ _) (by omega) le_rfl),
      hm, hout, fun i htmp => hfr i fun j => htmp (ineg j)⟩

/-! ## Structural, basis, and capability transport -/

section Transport

variable {p : δ → Prog σ α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
  {safe : ℕ → δ → AddressSpaceStore ι → Prop} {work : δ → AddressSpaceStore ι → ℕ}

/-- Strengthen the entry domain using input-word fits, store boundedness, and validity of the
client's own history from the entry store. -/
theorem consequence_valid {safe' : ℕ → δ → AddressSpaceStore ι → Prop}
    (h : Realizes σ B p input output safe work)
    (hsafe : ∀ w d s, (∀ i, Fits w (input d i)) → s.Bounded →
      (spec σ w).ValidHistory s ((spec σ w).clientHistory s (p d)) →
      safe' w d s → safe w d s) :
    Realizes σ B p input output safe' work := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he src tmp hi hd
  exact ⟨hnw, fun w d x hx hin hs hv =>
    hrun w d x hx hin (hsafe w d x.addressSpaces
      (fun i => (show x.regs (src i) = input d i from congrFun hin i) ▸ hx.1 (src i))
      hx.2 hv hs) hv⟩

/-- Absorb local work bounded by `K * (cost (p d) s + work' d s + 1)` into the exchange factor
`C * (K + 1)` without changing the emitter or scratch count. -/
theorem mono_mul {work' : δ → AddressSpaceStore ι → ℕ}
    (h : Realizes σ B p input output safe work) (K : ℕ)
    (hwork : ∀ d s, work d s ≤ K * (cost (p d) s + work' d s + 1)) :
    Realizes σ B p input output safe work' := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C * (K + 1), emit, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he src tmp hi hd
  refine ⟨hnw, fun w d x hx hin hs hv => ?_⟩
  obtain ⟨y, hy, hm, hout, hfr⟩ := hrun w d x hx hin hs hv
  refine ⟨y, hy.mono_bound ?_, hm, hout, hfr⟩
  have hw := hwork d x.addressSpaces
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul]
  omega

/-- Transport a realization certificate along pointwise equal store programs. -/
theorem congr {p' : δ → Prog σ α} (h : Realizes σ B p input output safe work)
    (hp : ∀ d, p d = p' d) : Realizes σ B p' input output safe work :=
  funext hp ▸ h

/-- Pull a realization certificate back along a static register-index map without copying. -/
theorem reindex {ε : Type} {m : ℕ}
    (h : Realizes σ B p input output safe work)
    (f : ε → δ) (env : ε ↪ (Fin m → ℕ)) (ix : Fin k → Fin m)
    (hw : ∀ e i, input (f e) i = env e (ix i)) :
    Realizes σ B (fun e => p (f e)) env output
      (fun w e s => safe w (f e) s) (fun e s => work (f e) s) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, fun src tmp => emit (src ∘ ix) tmp, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he (src ∘ ix) tmp hi (fun i j => hd (ix i) j)
  exact ⟨hnw, fun w e x hx hin hs hv =>
    hrun w (f e) x hx (funext fun i => (congrFun hin (ix i)).trans (hw e i).symm) hs hv⟩

/-- Transport a realization certificate along a defined-evaluation basis simulation. -/
theorem mapSimulates {B' : Basis}
    (h : Realizes σ B p input output safe work) (φ : B.Simulates B') :
    Realizes σ B' p input output safe work := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, fun src tmp => (emit src tmp).mapSimulates φ, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he src tmp hi hd
  refine ⟨fun hr => hnw (Code.readsWidth_of_mapSimulates φ hr), fun w d x hx hin hs hv => ?_⟩
  obtain ⟨y, hy, hm, hout, hfr⟩ := hrun w d x hx hin hs hv
  exact ⟨y, hy.mapSimulates φ, hm, hout, hfr⟩

/-- Transport a realization certificate along a pointwise inclusion of port capabilities. -/
theorem weaken {σ₂ : AddressSpaceSig ι} (hσ : σ ≤ σ₂)
    (h : Realizes σ B p input output safe work) :
    Realizes σ₂ B (fun d => Store.weaken hσ (p d)) input output safe work := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, fun src tmp => (emit src tmp).weaken hσ, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he src tmp hi hd
  refine ⟨(Code.readsWidth_mapPort id hσ _).not.mpr hnw, fun w d x hx hin hs hv => ?_⟩
  obtain ⟨y, hy, hm, hout, hfr⟩ :=
    hrun w d x hx hin hs ((validHistory_weaken hσ w (p d) x.addressSpaces).mp hv)
  exact ⟨y, (hy.weaken hσ).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t =>
        (hp t).trans_eq (peak_weaken hσ (p d) x.addressSpaces t).symm⟩)
      (by rw [cost_weaken]),
    hm.trans (clientState_weaken hσ w (p d) x.addressSpaces).symm,
    fun i => (hout i).trans
      (congrArg (fun a => output a i) (clientResult_weaken hσ w (p d) x.addressSpaces).symm),
    hfr⟩

end Transport

/-! ## Zero-work absorbed sequencing and branching -/

/-- Zero-work sequential composition with the first stage's reply and next store given in closed
form, absorbing the sequencing unit into the exchange factor. -/
theorem bind₀_of_run {β : Type} {m : ℕ}
    {p : δ → Prog σ α} {q : δ × α → Prog σ β}
    {input : δ ↪ (Fin k → ℕ)} {answer : α ↪ (Fin l → ℕ)} {output : β ↪ (Fin m → ℕ)}
    {safeP : ℕ → δ → AddressSpaceStore ι → Prop}
    {safeQ : ℕ → δ × α → AddressSpaceStore ι → Prop}
    (hP : Realizes σ B p input answer safeP (fun _ _ => 0))
    (hQ : Realizes σ B q ((input.prodMap answer).trans (Fin.appendEquiv k l).toEmbedding)
      output safeQ (fun _ _ => 0))
    (reply : δ → AddressSpaceStore ι → α)
    (next : δ → AddressSpaceStore ι → AddressSpaceStore ι)
    (hreply : ∀ d s, (spec σ 0).clientResult s (p d) = reply d s)
    (hnext : ∀ d s, (spec σ 0).clientState s (p d) = next d s) :
    Realizes σ B (fun d => (p d).bind (fun a => q (d, a))) input output
      (fun w d s => safeP w d s ∧ safeQ w (d, reply d s) (next d s)) (fun _ _ => 0) :=
  ((hP.bind hQ).mono_mul (work' := fun _ _ => 0) 1 fun _ _ => by omega).consequence_valid
    fun _ _ _ _ _ _ h => by simpa only [hreply, hnext] using h

/-- Zero-work conditional branching, absorbing the two-step branch overhead into the exchange
factor. -/
theorem branch₀ {pos neg : δ → Prog σ α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safePos safeNeg : ℕ → δ → AddressSpaceStore ι → Prop}
    (c : Cond k)
    (hp : Realizes σ B pos input output safePos (fun _ _ => 0))
    (hn : Realizes σ B neg input output safeNeg (fun _ _ => 0)) :
    Realizes σ B (fun d => if test c (input d) then pos d else neg d) input output
      (fun w d s => if test c (input d) then safePos w d s else safeNeg w d s)
      (fun _ _ => 0) :=
  (branch c hp hn).mono_mul 2 fun _ _ => by
    split_ifs <;> omega

end Realizes

/-- Pure `Store.Prog` computing the `k`-bit low mask `2 ^ k - 1`. -/
@[expose] def lowMaskProg {ι : Type u} {σ : AddressSpaceSig ι} (k : ℕ) : Prog σ ℕ :=
  pure (2 ^ k - 1)

/-- `Store.lowMaskProg k` evaluates to `2 ^ k - 1` at every width `w`. -/
@[simp] theorem clientResult_lowMaskProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (s : AddressSpaceStore ι) (k : ℕ) :
    (spec σ w).clientResult s (lowMaskProg k) = 2 ^ k - 1 :=
  rfl

/-- `Store.lowMaskProg` leaves the entire store unchanged at every width `w`. -/
@[simp] theorem clientState_lowMaskProg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    (w : ℕ) (s : AddressSpaceStore ι) (k : ℕ) :
    (spec σ w).clientState s (lowMaskProg k) = s :=
  rfl

/-- Port-free exact-basis realization of `Store.lowMaskProg` for `0 ≤ k ≤ w`, valid at every CPU
width including `w = 0`. -/
theorem Realizes.lowMask {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Realizes σ .exact (lowMaskProg (σ := σ))
      Cslib.WordRAM.Realization.WordEncoding.encode
      Cslib.WordRAM.Realization.WordEncoding.encode
      (fun w k _ => k ≤ w) (fun _ _ => 0) :=
  Realizes.of_pure_bounded Cslib.WordRAM.Realization.realizesBounded_lowMask

-- Boundary witness: `of_pure_bounded` executes at `w = 0` on an empty port signature (`Empty`).
private example :
    ∃ (r T : ℕ) (c : Code (Empty.elim : AddressSpaceSig Empty) .standard r) (y : Data Empty r),
      ¬c.ReadsWidth ∧
      CodeExecPeak 0 c (Data.init Empty.elim) (fun z _ => z = y) T ∧
      ∃ h : 0 < r, y.regs ⟨0, h⟩ = 0 := by
  have hrb : RealizesBounded .standard (fun _ : Unit => (pure 0 : Memory.Prog ℕ))
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) :=
    ⟨0, 1, fun _ _ tmp => .op (.const (tmp 0) 0), fun _ _ tmp _ _ hf _ =>
      ⟨id, fun w _ x _ _ _ _ =>
        ⟨x.set (tmp 0) 0, Cslib.WordRAM.ExecBounded.const (fits_zero w),
          Memory.State.ext rfl (Function.update_of_ne (hf 0).symm _ _),
          fun j => by
            rw [Fin.eq_zero j]
            exact Function.update_self _ _ _,
          fun _ _ htmp => Function.update_of_ne (htmp 0).symm _ _⟩⟩⟩
  obtain ⟨n, C, emit, hs⟩ := Realizes.of_pure_bounded (σ := Empty.elim) hrb
  obtain ⟨hnw, hrun⟩ := hs (r := 1 + n + 1) Fin.elim0 id Function.injective_id (fun i => i.elim0)
  obtain ⟨y, hy, _, hout, _⟩ := hrun 0 () (Data.init Empty.elim)
    (Data.bounded_init 0 fun t => t.elim) (funext fun i => i.elim0) trivial trivial
  exact ⟨1 + n + 1, C * 1, emit Fin.elim0 id, y, hnw,
    hy.mono (fun _ _ h => h.1) le_rfl, Nat.succ_pos _, hout 0⟩

-- Boundary witness: `growBy` and `shrinkBy` execute at `w = 0, d = 0` without `Fits 0 1`.
private example :
    let σ : AddressSpaceSig Unit := fun _ => .readWrite .full
    let sOne : AddressSpaceStore Unit := fun _ => ⟨0, 1, fun _ => 0⟩
    let sEmpty : AddressSpaceStore Unit := fun _ => ⟨0, 0, fun _ => 0⟩
    (∃ (r T : ℕ) (c : Code σ .exact r) (y : Data Unit r),
      ¬c.ReadsWidth ∧
      CodeExecPeak 0 c (Data.init sOne) (fun z pk => z = y ∧ pk () ≤ 1) T ∧
      y.addressSpaces = sOne) ∧
    (∃ (r T : ℕ) (c : Code σ .exact r) (y : Data Unit r),
      ¬c.ReadsWidth ∧
      CodeExecPeak 0 c (Data.init sEmpty) (fun z pk => z = y ∧ pk () ≤ 0) T ∧
      y.addressSpaces = sEmpty) := by
  intro σ _ _
  have run0 {p : ℕ → Prog σ Unit}
      (h : Realizes σ .exact p (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
        (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding (fun _ _ _ => True) (fun _ _ => 0))
      (hp0 : p 0 = pure ()) (fr : ℕ) :
      ∃ (r T : ℕ) (c : Code σ .exact r) (y : Data Unit r),
        ¬c.ReadsWidth ∧
        CodeExecPeak 0 c (Data.init fun _ => ⟨0, fr, fun _ => 0⟩)
          (fun z pk => z = y ∧ pk () ≤ fr) T ∧
        y.addressSpaces = fun _ => ⟨0, fr, fun _ => 0⟩ := by
    obtain ⟨n, _, emit, hs⟩ := h
    obtain ⟨hnw, hrun⟩ := hs (r := (0 + n + 1) + 1) (fun _ => Fin.last (0 + n + 1))
      Fin.castSucc (Fin.castSucc_injective _) (fun _ j => (Fin.castSucc_ne_last j).symm)
    let x : Data Unit ((0 + n + 1) + 1) := Data.init fun _ => ⟨0, fr, fun _ => 0⟩
    have hb : x.Bounded 0 :=
      Data.bounded_init 0 fun _ => ⟨fun _ _ => fits_zero 0, fun _ _ => rfl⟩
    obtain ⟨y, hy, hm, _, _⟩ := hrun 0 0 x hb (funext fun _ => rfl) trivial (by
      rw [hp0]
      trivial)
    refine ⟨(0 + n + 1) + 1, _, emit (fun _ => Fin.last (0 + n + 1)) Fin.castSucc, y, hnw,
      CodeExecPeak.mono hy (fun _ _ ⟨hz, hp⟩ => And.intro hz ?_) le_rfl, ?_⟩
    · have h0 := hp ()
      rw [hp0] at h0
      exact h0
    · rw [hp0] at hm
      exact hm
  exact ⟨run0 (Realizes.growBy (σ := σ) () rfl) rfl 1,
    run0 (Realizes.shrinkBy (σ := σ) () rfl) rfl 0⟩

end Cslib.DataStructure.WordRAM.AddressSpace.Store

end
