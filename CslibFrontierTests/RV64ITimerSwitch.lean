/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.RISCV.RV64I.TimerSwitch
import Mathlib.Logic.Function.DependsOn

/-! # Boundary witnesses for the two-process RV64I timer switch and write ownership -/

set_option linter.privateModule false

open Cslib Cslib.RISCV.RV64I Cslib.RISCV.RV64I.TimerSwitch

private def privatePage : Process → BitVec 52
  | .first => 5
  | .second => 6

-- Both processes share read-only page 1, use private writable page 2, and have a
-- supervisor-only alias at page 3. Missing page 4 must fault.
private def maps (process : Process) : StaticPageMap :=
  ⟨fun page =>
    if page = 1 then some ⟨4, true, false⟩
    else if page = 2 then some ⟨privatePage process, true, true⟩
    else if page = 3 then some ⟨privatePage process, false, true⟩ else none⟩

private def config : Config where
  maps := maps
  quantum := 1

private def owner (address : BitVec 64) : Option Process :=
  if address.extractLsb' 12 52 = 5 then some .first
  else if address.extractLsb' 12 52 = 6 then some .second else none

private theorem ownsWrites : config.OwnsWrites owner := by
  intro process address physical translated allowed
  have page : address.extractLsb' 12 52 = 2 := by
    simp only [config, maps, StaticPageMap.writable] at allowed
    split_ifs at allowed <;> simp_all
  have target : physical = privatePage process ++ address.extractLsb' 0 12 := by
    simpa [config, maps, StaticPageMap.translate, page] using translated.symm
  subst physical
  simp only [owner, BitVec.extractLsb'_append_eq_left]
  cases process <;> decide

private def initial : TimerSwitch.State :=
  { contexts := fun process =>
      { pc := 0x2000
        regs := fun r => if r = 5 then
            (if process = .first then 0x1122334455667788 else 0x8877665544332211)
          else if r = 10 then 0x2ff8 else 0 }
    -- sd t0, 0(a0); addi t0, t0, 1
    memory := write64 (write64 (fun _ => some 0) 0x5000 0x0012829300553023)
      0x6000 0x0012829300553023
    active := .first
    remaining := 1 }

private def observation (value : BitVec 64) : MemoryRetirement :=
  ⟨⟨0x2000, 0x00553023, 0x2004⟩, some (.store64 0x2ff8 value)⟩

private def afterFirst : TimerSwitch.State :=
  { initial with
    contexts := Function.update initial.contexts .first
      { initial.contexts .first with pc := 0x2004 }
    memory := write64 initial.memory 0x5ff8 0x1122334455667788
    remaining := 0 }

private def switched : TimerSwitch.State :=
  { afterFirst with active := .second, remaining := 1 }

private def afterSecond : TimerSwitch.State :=
  { switched with
    contexts := Function.update switched.contexts .second
      { switched.contexts .second with pc := 0x2004 }
    memory := write64 switched.memory 0x6ff8 0x8877665544332211
    remaining := 0 }

private theorem prefixRun : config.lts.MTr initial
    [.user .first (observation 0x1122334455667788), .timer .first] switched :=
  .stepL (s2 := afterFirst) ((config.lts_tr _ _ _).mpr rfl)
    (.stepL ((config.lts_tr _ _ _).mpr rfl) .refl)

-- An actual fetched SD, reachable timer, and second fetched SD, at the same VA.
example : config.lts.MTr initial
    [.user .first (observation 0x1122334455667788), .timer .first,
      .user .second (observation 0x8877665544332211)] afterSecond :=
  prefixRun.stepR config.lts ((config.lts_tr _ _ _).mpr rfl)

example : read64 afterSecond.memory 0x5ff8 = some 0x1122334455667788 ∧
    read64 afterSecond.memory 0x6ff8 = some 0x8877665544332211 ∧
    (afterSecond.contexts .first).pc = 0x2004 ∧
    (afterSecond.contexts .second).pc = 0x2004 := by decide

-- Switching back resumes at the saved PC and actually executes the following ADDI.
example : (do
    let switched ← config.step afterSecond
    let retired ← config.step switched.state
    pure (switched.event, retired.event, (retired.state.contexts .first).pc,
      (retired.state.contexts .first).read 5)) =
    .ok (.timer .second, .user .first ⟨⟨0x2004, 0x00128293, 0x2008⟩, none⟩,
      0x2008, 0x1122334455667789) := rfl

-- Client assertions need only the existing DependsOn interface and the frame conclusion.
example (assertion : ByteMemory → Prop)
    (supported : DependsOn assertion {position | owner position = some .second}) :
    assertion switched.memory = assertion initial.memory := by
  apply supported
  exact config.memory_eqOn_of_no_store ownsWrites prefixRun .second (by simp)

private def withTarget (address : BitVec 64) : TimerSwitch.State :=
  { initial with contexts := fun process =>
      { initial.contexts process with regs := fun r =>
        if r = 10 then address else (initial.contexts process).regs r } }

-- These are actual fetched-store failures: read-only shared, supervisor-only, and missing.
example : config.step (withTarget 0x1000) = .error .storeAccess ∧
    config.step (withTarget 0x3000) = .error .storeAccess ∧
    config.step (withTarget 0x4000) = .error .storeAccess := ⟨rfl, rfl, rfl⟩

private def sharedWritable : Config :=
  { config with maps := fun _ => maps .first }

-- A cross-process writable alias violates ownership.
example : ¬ sharedWritable.OwnsWrites owner := by
  intro owned
  have wrong := owned .second 0x2ff8 0x5ff8 rfl rfl
  contradiction

-- Without ownership, the second process really changes the first process's private byte.
example : (sharedWritable.step { initial with active := .second }).map (fun retired =>
    (retired.event, initial.memory 0x5ff8, retired.state.memory 0x5ff8, owner 0x5ff8)) =
    .ok (.user .second (observation 0x8877665544332211), some 0, some 0x11, some .first) := rfl
