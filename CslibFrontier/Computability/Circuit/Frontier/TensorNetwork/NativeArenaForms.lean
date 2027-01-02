/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Arithmetic closure of the shrinking arena

`arenaData` puts every count and address in a `WordModule` closed under addition, once it
contains the volume and starting address.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α σ : Type*} [SetLike σ (α → ℕ)] {R : Subsemiring (α → ℕ)} {A : σ}

/-- Counts and addresses available in the chosen arithmetic model. -/
structure ArenaData (a : α → Arena) : Prop where
  /-- Motif count. -/
  motifs : (fun x => (a x).motifs) ∈ A
  /-- Descriptor base. -/
  desc : (fun x => (a x).desc) ∈ A
  /-- Cut table base. -/
  slots : (fun x => (a x).slots) ∈ A
  /-- Child arc count. -/
  count : (fun x => (a x).count) ∈ A
  /-- First ranking workspace. -/
  ranks : (fun x => (a x).rankBase) ∈ A
  /-- Width tape base. -/
  widths : (fun x => (a x).widths) ∈ A
  /-- Route tape base. -/
  routes : (fun x => (a x).routes) ∈ A

/-- All seven quantities are affine in the volume and starting address. -/
theorem arenaData [AddMemClass σ (α → ℕ)] [WordModule R A] (j out : ℕ) {n r base : α → ℕ}
    (volume : (fun x => n x * 2 ^ r x) ∈ A) (hb : base ∈ A) :
    ArenaData (A := A) (fun x => arena (n x) j (r x) out (base x)) := by
  have scaled (k : ℕ) := Word.mul_right volume (Word.literal k)
  have offset (k : ℕ) := add_mem hb (scaled k)
  have eq : (fun x => arena (n x) j (r x) out (base x)) =
      (fun x => ArenaSetup.layout (ArenaSetup.scales j out) (n x * 2 ^ r x) (base x)) :=
    funext fun _ => (ArenaSetup.layout_eq ..).symm
  rw [eq]
  let a := ArenaSetup.scales j out
  have widths := add_mem (offset a.widths) (Word.literal 18)
  exact ⟨scaled a.motifs, offset a.desc, add_mem (offset a.slots) (Word.literal 16),
    scaled a.count, add_mem (offset a.rankBase) (Word.literal 16), widths,
    add_mem widths (scaled a.count)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
