/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArenaForms

/-!
# Arithmetic closure through the last shrinking arena

The public schedule fixes the terminal degree and the address coefficients.
For a varying family of inputs, `finalArenaData` only needs the initial base,
node count and volume in suffix lanes, all in one class of words. The suffix
length and its power of two need not themselves be available in that class.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open TerminalArena WordRAM LayoutExpression

/-- The pre-refresh node count, its volume in suffix lanes and all terminal arena fields belong
to the same class `A` as the initial node count, volume and address. -/
theorem finalArenaData {α σ : Type*} [SetLike σ (α → ℕ)] [AddMemClass σ (α → ℕ)]
    {R : Subsemiring (α → ℕ)} {A : σ} [WordModule R A]
    (port j : ℕ) (js : List ℕ) {n suffix base : α → ℕ}
    (nodes : n ∈ A) (volume : (fun x => n x * 2 ^ suffix x) ∈ A) (start : base ∈ A) :
    (fun x => beforeRefresh (j :: js) (n x)) ∈ A ∧
      (fun x => beforeRefresh (j :: js) (n x) * 2 ^ suffix x) ∈ A ∧
      ArenaData (A := A) (fun x => finalArena port (suffix x) js (n x) j (base x)) := by
  let p := plan port js j
  have scale (x : α) : beforeRefresh (j :: js) (n x) = n x * beforeRefresh (j :: js) 1 := by
    simpa using beforeRefresh_scale (j :: js) (n x) 1
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [scale]
    exact Word.mul_right nodes (Word.literal _)
  · simp_rw [scale, Nat.mul_right_comm (n _)]
    exact Word.mul_right volume (Word.literal _)
  · have addr : (fun x => p.base (n x) (suffix x) (base x)) ∈ A :=
      add_mem (add_mem (add_mem start (Word.mul_right volume (Word.literal p.volume)))
        (Word.mul_right nodes (Word.literal p.perNode))) (Word.literal p.fixed)
    have scaled : (fun x => n x * p.nodes * 2 ^ (port + suffix x)) ∈ A := by
      have eq : (fun x => n x * p.nodes * 2 ^ (port + suffix x)) =
          (fun x => n x * 2 ^ suffix x * (p.nodes * 2 ^ port)) := by
        funext x
        rw [pow_add]
        ac_rfl
      rw [eq]
      exact Word.mul_right volume (Word.literal _)
    simp_rw [finalArena_eq]
    exact arenaData _ _ scaled addr

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
