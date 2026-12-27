/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Memory
public import Cslib.Foundations.Semantics.LTS.Simulation

/-!
# Static translation for the RV64I byte-memory slice

A page map replaces the upper 52 address bits and preserves the twelve-bit offset.
Supervisor-only and missing mappings are absent from the user byte view. Every admitted
byte is readable and fetchable; there is no separate execute permission. This is a static
mapping abstraction, not an Sv39 page-table walker: canonical addresses, page-table memory,
accessed/dirty bits, translation caches, and dynamic mapping updates are outside this model.

`StaticPageMap.step` executes the shared instruction semantics through this view and commits
successful stores to physical memory. Its observations carry virtual addresses, not physical
write provenance. Failed instructions commit no state. This is a local ISA fragment, with
no privileged trap-state transitions and no asserted correspondence to generated Sail.

## Main definitions

* `PageMapping`, `StaticPageMap`: 4 KiB user/writable page entries indexed by 52-bit virtual page
  numbers.
* `StaticPageMap.translate`, `StaticPageMap.view`, `StaticPageMap.writable`,
  `StaticPageMap.Injective`: user byte-address translation, virtual byte view, store permissions,
  and user-page injectivity.
* `StaticPageMap.step`, `StaticPageMap.lts`: single-instruction execution through static user
  translation and its labelled transition system (with `.Tr` unfolding `StaticPageMap.lts_tr`).

## Main results

* `StaticPageMap.view_write64`: aligned stores commute with injective user translation.
* `StaticPageMap.isSimulationMap`: successful instruction execution projects to the shared
  RV64I LTS, transferring finite traces by the upstream `sim_trace` theorem.
* `StaticPageMap.step_error_iff`: the adapter preserves the shared semantics' fault reasons.

Injectivity is necessary for equality with the flat virtual-memory post-state: two user
aliases would otherwise disagree after a store.
`TimerSwitch` builds the two-process context-switch client on top of this translation layer;
privileged Sv39 page-table walks and kernel trap refinement are outside this module's scope.
-/

public section

namespace Cslib.RISCV.RV64I

/-- One static 4 KiB mapping into the full 64-bit physical address space. -/
structure PageMapping where
  /-- The upper 52 bits of each translated physical byte address. -/
  physicalPage : BitVec 52
  /-- Whether user-mode instruction fetches and data accesses may use this mapping. -/
  user : Bool
  /-- Whether user stores may use this mapping. -/
  writable : Bool
  deriving DecidableEq, Repr

/-- A static address space, indexed by the upper 52 virtual address bits. -/
structure StaticPageMap where
  /-- Missing entries are unmapped. -/
  entries : BitVec 52 → Option PageMapping

/-- Resolve a user byte address, preserving its twelve-bit page offset. -/
@[expose] def StaticPageMap.translate (map : StaticPageMap) (address : BitVec 64) :
    Option (BitVec 64) := do
  let entry ← map.entries (address.extractLsb' 12 52)
  if entry.user then some (entry.physicalPage ++ address.extractLsb' 0 12) else none

/-- The single user byte view used for both instruction fetch and data access. -/
@[expose] def StaticPageMap.view (map : StaticPageMap) (memory : ByteMemory) :
    ByteMemory := fun address => do
  let physical ← map.translate address
  memory physical

/-- User-store permissions; the underlying instruction semantics also checks mapped bytes. -/
@[expose] def StaticPageMap.writable (map : StaticPageMap) (address : BitVec 64) : Bool :=
  match map.entries (address.extractLsb' 12 52) with
  | none => false
  | some entry => entry.user && entry.writable

/-- No two user-accessible virtual pages map to the same physical page.
Supervisor-only aliases are permitted. -/
@[expose] def StaticPageMap.Injective (map : StaticPageMap) : Prop :=
  ∀ virtual₁ virtual₂ entry₁ entry₂,
    map.entries virtual₁ = some entry₁ → map.entries virtual₂ = some entry₂ →
    entry₁.user = true → entry₂.user = true →
    entry₁.physicalPage = entry₂.physicalPage → virtual₁ = virtual₂

/-- An injective user page map is injective on successfully translated byte addresses. -/
theorem StaticPageMap.translate_injective {map : StaticPageMap} (injective : map.Injective)
    {a b physical : BitVec 64} (ha : map.translate a = some physical)
    (hb : map.translate b = some physical) : a = b := by
  simp only [translate, bind, Option.bind_eq_some_iff] at ha hb
  obtain ⟨ea, hea, ha⟩ := ha
  obtain ⟨eb, heb, hb⟩ := hb
  split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
  rename_i hua
  split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
  rename_i hub
  have eq : ea.physicalPage ++ a.extractLsb' 0 12 =
      eb.physicalPage ++ b.extractLsb' 0 12 := ha.trans hb.symm
  have pages : ea.physicalPage = eb.physicalPage := by
    simpa only [BitVec.extractLsb'_append_eq_left] using
      congrArg (fun address => address.extractLsb' 12 52) eq
  have offsets : a.extractLsb' 0 12 = b.extractLsb' 0 12 := by
    simpa only [BitVec.extractLsb'_append_eq_right] using
      congrArg (fun address => address.extractLsb' 0 12) eq
  have virtualPages := injective _ _ ea eb hea heb hua hub pages
  calc
    a = a.extractLsb' 12 52 ++ a.extractLsb' 0 12 :=
      (BitVec.extractLsb'_append_extractLsb' (w := 52) (len := 12) (x := a)).symm
    _ = b.extractLsb' 12 52 ++ b.extractLsb' 0 12 := by rw [virtualPages, offsets]
    _ = b := BitVec.extractLsb'_append_extractLsb' (w := 52) (len := 12) (x := b)

/-- The eight bytes of an aligned doubleword translate to consecutive physical bytes. -/
theorem StaticPageMap.translate_add_byte {map : StaticPageMap} {address physical i : BitVec 64}
    (translated : map.translate address = some physical)
    (aligned : address.toNat % 8 = 0) (small : i.toNat < 8) :
    map.translate (address + i) = some (physical + i) := by
  have page : (address + i).extractLsb' 12 52 = address.extractLsb' 12 52 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    have bound := address.isLt
    lia
  simp only [translate, bind, Option.bind_eq_some_iff] at translated
  obtain ⟨entry, mapped, translated⟩ := translated
  split at translated <;> simp only [Option.some.injEq, reduceCtorEq] at translated
  rename_i user
  have offset : entry.physicalPage ++ (address + i).extractLsb' 0 12 =
      (entry.physicalPage ++ address.extractLsb' 0 12) + i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append_eq_mul_add, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    have addressBound := address.isLt
    have pageBound := entry.physicalPage.isLt
    lia
  simp [translate, page, mapped, user, offset, translated]

/-- An aligned doubleword store commutes with an injective static user translation.
This equality covers the entire virtual byte view, including all bytes outside the store. -/
theorem StaticPageMap.view_write64 {map : StaticPageMap} (injective : map.Injective)
    (memory : ByteMemory) {address physical : BitVec 64}
    (translated : map.translate address = some physical) (aligned : address.toNat % 8 = 0)
    (value : BitVec 64) :
    map.view (write64 memory physical value) = write64 (map.view memory) address value := by
  funext position
  by_cases inside : (position - address).toNat < 8
  · have target := map.translate_add_byte translated aligned inside
    rw [BitVec.add_comm, BitVec.sub_add_cancel] at target
    simp only [view, target, bind, Option.bind, write64, ite_eq_left inside]
    have difference : physical + (position - address) - physical = position - address := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [difference, ite_eq_left inside]
  · rw [write64_frame _ _ _ _ (Nat.le_of_not_gt inside)]
    simp only [view]
    cases resolved : map.translate position with
    | none => rfl
    | some target =>
      change write64 memory physical value target = memory target
      apply write64_frame
      by_contra small
      have bytes := map.translate_add_byte translated aligned (Nat.lt_of_not_ge small)
      rw [BitVec.add_comm physical, BitVec.sub_add_cancel] at bytes
      have same := map.translate_injective injective bytes resolved
      have difference : (position - address).toNat = (target - physical).toNat := by
        rw [← same, BitVec.add_comm address, BitVec.add_sub_cancel]
      exact inside (difference.symm ▸ Nat.lt_of_not_ge small)

/-- Fetch and execute one shared RV64I instruction through this static user address space.
The input and returned state contain physical memory; observations retain virtual addresses.
Stores commit to physical memory only after the underlying instruction has checked all bytes.
The final translation failure is unreachable for a successful store, but remains explicit. -/
@[expose] def StaticPageMap.step (map : StaticPageMap) (state : MemoryState) :
    Except MemoryFault MemoryRetired := do
  let retired ← memoryStep map.writable ⟨state.registers, map.view state.memory⟩
  match retired.observation.access with
  | some (.store64 address value) =>
    let some physical := map.translate address | throw .storeAccess
    return ⟨⟨retired.state.registers, write64 state.memory physical value⟩, retired.observation⟩
  | _ => return ⟨⟨retired.state.registers, state.memory⟩, retired.observation⟩

/-- A successful translated store writes its reported word at the translated physical address,
after checking every virtual byte's permission. Other retirements preserve physical memory. -/
theorem StaticPageMap.step_memory {map : StaticPageMap} {start : MemoryState}
    {retired : MemoryRetired} (step : map.step start = .ok retired) :
    match retired.observation.access with
    | some (.store64 address value) =>
      ∃ physical, map.translate address = some physical ∧
        retired.state.memory = write64 start.memory physical value ∧ address.toNat % 8 = 0 ∧
        ∀ i ∈ List.range 8, map.writable (address + BitVec.ofNat 64 i) = true
    | _ => retired.state.memory = start.memory := by
  cases localStep : memoryStep map.writable ⟨start.registers, map.view start.memory⟩ with
  | error fault => simp [StaticPageMap.step, localStep, bind, Except.bind] at step
  | ok result =>
    have effect := memoryStep_memory localStep
    cases access : result.observation.access with
    | none =>
      simp only [StaticPageMap.step, localStep, access, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq] at step
      subst retired
      simp [access]
    | some event =>
      cases event with
      | load64 address value =>
        simp only [StaticPageMap.step, localStep, access, pure, Except.pure, bind, Except.bind,
          Except.ok.injEq] at step
        subst retired
        simp [access]
      | store64 address value =>
        rw [access] at effect
        cases translated : map.translate address with
        | none =>
          simp [StaticPageMap.step, localStep, access, translated, bind, Except.bind, throw] at step
        | some physical =>
          simp only [StaticPageMap.step, localStep, access, translated, pure, Except.pure,
            bind, Except.bind, Except.ok.injEq] at step
          subst retired
          simp only [access]
          exact ⟨physical, translated, rfl, effect.2.1, fun i hi => (effect.2.2 i hi).2⟩

/-- Each successful translated step projects exactly to the shared flat byte-memory semantics,
including its complete post-memory and retirement observation. -/
theorem StaticPageMap.step_view {map : StaticPageMap} (injective : map.Injective)
    {start : MemoryState} {retired : MemoryRetired} (step : map.step start = .ok retired) :
    memoryStep map.writable ⟨start.registers, map.view start.memory⟩ =
      .ok ⟨⟨retired.state.registers, map.view retired.state.memory⟩, retired.observation⟩ := by
  cases localStep : memoryStep map.writable ⟨start.registers, map.view start.memory⟩ with
  | error fault => simp [StaticPageMap.step, localStep, bind, Except.bind] at step
  | ok result =>
    have effect := memoryStep_memory localStep
    obtain ⟨⟨registers, memory⟩, ⟨control, access⟩⟩ := result
    cases access with
    | none =>
      simp only [StaticPageMap.step, localStep, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq] at step
      subst retired
      change memory = map.view start.memory at effect
      rw [effect]
    | some access =>
      cases access with
      | load64 address value =>
        simp only [StaticPageMap.step, localStep, pure, Except.pure, bind, Except.bind,
          Except.ok.injEq] at step
        subst retired
        change memory = map.view start.memory at effect
        rw [effect]
      | store64 address value =>
        rcases effect with ⟨written, aligned, _⟩
        cases translated : map.translate address with
        | none =>
          simp [StaticPageMap.step, localStep, translated, bind, Except.bind, throw] at step
        | some physical =>
          simp only [StaticPageMap.step, localStep, translated, pure, Except.pure, bind,
            Except.bind, Except.ok.injEq] at step
          subst retired
          rw [map.view_write64 injective start.memory translated aligned value]
          change memory = write64 (map.view start.memory) address value at written
          rw [written]

/-- Translation introduces no additional stop reasons: faults agree exactly with the shared
instruction semantics on the user view, even for a non-injective page map. -/
theorem StaticPageMap.step_error_iff (map : StaticPageMap) (state : MemoryState)
    (fault : MemoryFault) :
    map.step state = .error fault ↔
      memoryStep map.writable ⟨state.registers, map.view state.memory⟩ = .error fault := by
  cases localStep : memoryStep map.writable ⟨state.registers, map.view state.memory⟩ with
  | error reason => simp [StaticPageMap.step, localStep, bind, Except.bind]
  | ok retired =>
    cases access : retired.observation.access with
    | none => simp [StaticPageMap.step, localStep, access, bind, Except.bind, pure, Except.pure]
    | some event =>
      cases event with
      | load64 address value =>
        simp [StaticPageMap.step, localStep, access, bind, Except.bind, pure, Except.pure]
      | store64 address value =>
        have effect := memoryStep_memory localStep
        rw [access] at effect
        have present := (effect.2.2 0 (by simp)).1
        simp only [BitVec.add_zero] at present
        cases translated : map.translate address with
        | none => simp [view, translated, bind, Option.bind] at present
        | some physical =>
          simp [StaticPageMap.step, localStep, access, translated, bind, Except.bind,
            pure, Except.pure]

/-- Successful translated execution; labels contain virtual addresses and full data values.
Faults are represented separately by `step`, not as successful retirements. -/
def StaticPageMap.lts (map : StaticPageMap) : LTS MemoryState MemoryRetirement :=
  ⟨fun start observation finish => map.step start = .ok ⟨finish, observation⟩⟩

/-- A transition in `StaticPageMap.lts` is a successful `StaticPageMap.step`. -/
@[simp] theorem StaticPageMap.lts_tr (map : StaticPageMap)
    (start : MemoryState) (observation : MemoryRetirement) (finish : MemoryState) :
    map.lts.Tr start observation finish ↔ map.step start = .ok ⟨finish, observation⟩ :=
  Iff.rfl

attribute [scoped grind =] StaticPageMap.lts_tr

/-- Projecting physical states to their user views is a simulation map to the shared RV64I LTS.
Its `sim_trace` method transfers every finite successful execution with the same observations. -/
theorem StaticPageMap.isSimulationMap (map : StaticPageMap) (injective : map.Injective) :
    LTS.IsSimulationMap map.lts (memoryLTS map.writable)
      (fun state => ⟨state.registers, map.view state.memory⟩) := by
  intro start observation finish step
  rw [StaticPageMap.lts_tr] at step
  rw [memoryLTS_tr]
  exact map.step_view injective step

end Cslib.RISCV.RV64I
