/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Counter
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Computing the budget clauses

The counter uses binary variable indices and a binary budget. For each emission
position the machine recomputes the cursor from the beginning. This keeps the
accumulated clauses outside the state whose growth must be bounded.

## Main results

* `Cslib.Complexity.OCT.Counter.computableInPolyTime_emit` implements the
  ordered budget clauses on a deterministic multitape machine.
-/

public section

namespace Cslib.Complexity.OCT.Counter

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private enc_structure encCursor : Cursor where
  xs : (encList encNat), ys : (encList encNat), low : (encSilentOption encNat),
  k : encNat, next : encNat

@[local fun_prop] private theorem gate_poly {α : Type} {enc : α ↪ List Bool}
    {x y z : α → ℕ} (op : Bool → Bool → Bool)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun a => gate (x a) (y a) (z a) op) enc encCNF := by
  polytime [gate, encCNF]

@[local fun_prop] private theorem tick_poly :
    ComputableInPolyTime Cursor.tick encCursor (encProd encCursor encCNF) := by
  polytime [Cursor.tick]

-- A tick inserts at most one carry and one low bit. Moving the carries to the
-- input field preserves their framing. The offset advances by at most five.
private theorem tick_growth (s : Cursor) :
    (encNat s.tick.1.next).length ≤ (encNat s.next).length + 5 ∧
    (encCursor s.tick.1).length ≤ (encCursor s).length + 6 * (encNat s.next).length + 40 := by
  obtain ⟨xs, ys, low, k, o⟩ := s
  have h₁ := length_encNat_add_le o 1
  have h₃ := length_encNat_add_le o 3
  have h₄ := length_encNat_add_le o 4
  have h₅ := length_encNat_add_le o 5
  have hk := length_encNat_mono (Nat.div_le_self k 2)
  simp only [encNat_apply] at h₁ h₃ h₄ h₅ hk
  cases low <;> rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;>
    simp [Cursor.tick, encCursor_apply, encCursorFields] <;> omega

private theorem cursor_poly :
    ComputableInPolyTime (fun p : Cursor × ℕ => (fun s : Cursor => s.tick.1)^[p.2] p.1)
      (encProd encCursor encUnary) encCursor := by
  have step : ComputableInPolyTime (fun s : Cursor => s.tick.1) encCursor encCursor := by
    polytime
  refine iterate (snd encCursor encUnary) (fst encCursor encUnary) step
    (bound := fun p => (encCursor p.1).length +
      p.2 * (6 * ((encNat p.1.next).length + 5 * p.2) + 40)) ?_ ?_
  · growth_poly
  intro p i hi
  let b := 6 * ((encNat p.1.next).length + 5 * p.2) + 40
  suffices (encNat (((fun s : Cursor => s.tick.1)^[i] p.1).next)).length ≤
      (encNat p.1.next).length + 5 * i ∧
      (encCursor ((fun s : Cursor => s.tick.1)^[i] p.1)).length ≤
        (encCursor p.1).length + i * b from
    this.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right b hi) _)
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hn, hl⟩ := ih (by omega)
    obtain ⟨onext, olen⟩ := tick_growth ((fun s : Cursor => s.tick.1)^[i] p.1)
    rw [Function.iterate_succ_apply', Nat.succ_mul i b]
    unfold b at *
    constructor <;> omega

/-- Emit the ordered clauses with binary input names, budget and first auxiliary
index. Each occurrence contributes separately, including repeated names. -/
@[fun_prop] theorem computableInPolyTime_emit {α : Type} {enc : α ↪ List Bool}
    {xs : α → List ℕ} {k o : α → ℕ} (hx : ComputableInPolyTime xs enc (encList encNat))
    (hk : ComputableInPolyTime k enc encNat) (ho : ComputableInPolyTime o enc encNat) :
    ComputableInPolyTime (fun a => emit (xs a) (k a) (o a)) enc encCNF := by
  have out := (snd encCursor encCNF).comp' (tick_poly.comp' cursor_poly)
  unfold emit emit.chunks
  polytime

end Cslib.Complexity.OCT.Counter
