/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rectangle

/-!
# Binary transcripts of two-party protocols

A leaf index in a deterministic bit protocol is another way to record the bits sent. Starting
at the root, `false` goes left and `true` goes right until the run reaches its output. Distinct
leaves cannot give the same transcript, or even a transcript that prefixes another. This is
the bit-by-bit version of the transcript convention in
[Braverman and Rao, §3.2 (p. 7)][BravermanRao2011].

## Main definitions

* `Cslib.Communication.Protocol.leafWord`: the bits on the root-to-leaf path, in sending order.
* `Cslib.Communication.Protocol.sentBits`: the bits sent when the protocol runs on an input pair.

## Main results

* `Cslib.Communication.Protocol.leafWord_prefix_iff`: a transcript is a prefix of another
  exactly when the leaves coincide.

## References

* [M. Braverman and A. Rao, *Information equals amortized communication*][BravermanRao2011]
-/

public section

namespace Cslib.Communication.Protocol

variable {X Y Z : Type*}

/-- The sequence of bits sent along the path to a leaf, including structurally present leaves
that are never reached on an input pair. -/
@[expose] def leafWord : (p : Protocol X Y Z) → Fin p.leafCount → List Bool
  | .output _, _ => []
  | .alice _ p₀ p₁, i | .bob _ p₀ p₁, i =>
    Fin.append (fun j => false :: p₀.leafWord j) (fun j => true :: p₁.leafWord j) i

/-- No two distinct leaves have transcripts one of which is a prefix of the other. -/
theorem leafWord_prefix_iff (p : Protocol X Y Z) (i j : Fin p.leafCount) :
    p.leafWord i <+: p.leafWord j ↔ i = j := by
  refine ⟨?_, fun h => h ▸ List.prefix_rfl⟩
  induction p with
  | output => exact fun _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [leafWord, Fin.append_left, Fin.append_right, List.cons_prefix_cons] <;> intro h
    · exact congrArg _ (ih₀ _ _ h.2)
    · exact Bool.noConfusion h.1
    · exact Bool.noConfusion h.1
    · exact congrArg _ (ih₁ _ _ h.2)

/-- The sent bits determine the leaf, even when several leaves have the same output. -/
theorem leafWord_injective (p : Protocol X Y Z) : Function.Injective p.leafWord :=
  fun i j h => (p.leafWord_prefix_iff i j).mp (h ▸ List.prefix_rfl)

/-- The sequence of bits sent when Alice holds `x` and Bob holds `y`. -/
abbrev sentBits (p : Protocol X Y Z) (x : X) (y : Y) : List Bool :=
  p.leafWord (p.leaf x y)

theorem sentBits_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (alice send p₀ p₁).sentBits x y =
      send x :: cond (send x) (p₁.sentBits x y) (p₀.sentBits x y) := by
  cases h : send x <;> simp only [sentBits, leaf_alice, h, Bool.cond_false, Bool.cond_true,
    leafWord, Fin.append_left, Fin.append_right]

theorem sentBits_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (bob send p₀ p₁).sentBits x y =
      send y :: cond (send y) (p₁.sentBits x y) (p₀.sentBits x y) := by
  cases h : send y <;> simp only [sentBits, leaf_bob, h, Bool.cond_false, Bool.cond_true,
    leafWord, Fin.append_left, Fin.append_right]

/-- Re-encoding the inputs sends the same bits as applying the input maps before the run. -/
theorem sentBits_comap {X' Y' : Type*} (p : Protocol X Y Z)
    (f : X' → X) (g : Y' → Y) (x : X') (y : Y') :
    (p.comap f g).sentBits x y = p.sentBits (f x) (g y) := by
  induction p with
  | output => rfl
  | alice _ _ _ ih₀ ih₁ =>
    simp only [Protocol.comap, sentBits_alice, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ =>
    simp only [Protocol.comap, sentBits_bob, ih₀, ih₁]

/-- Exchanging the players and their inputs leaves the sequence of sent bits unchanged. -/
theorem sentBits_swap (p : Protocol X Y Z) (x : X) (y : Y) :
    p.swap.sentBits y x = p.sentBits x y := by
  induction p with
  | output => rfl
  | alice _ _ _ ih₀ ih₁ =>
    simp only [Protocol.swap, sentBits_bob, sentBits_alice, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ =>
    simp only [Protocol.swap, sentBits_alice, sentBits_bob, ih₀, ih₁]

private example (x y : Bool) :
    let tail : Protocol Bool Bool Unit := .alice id (.output ()) (.output ())
    let p : Protocol Bool Bool Unit := .bob id (.output ()) tail
    p.sentBits x y = if y then [true, x] else [false] := by
  cases x <;> cases y <;> decide

end Cslib.Communication.Protocol
