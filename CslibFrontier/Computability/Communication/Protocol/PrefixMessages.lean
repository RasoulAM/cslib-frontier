/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol.Transcript
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Sending a prefix-free message bit by bit

Compile one message into native binary protocol nodes with the same speaker. The receiver can
tell when to proceed to the next part of the protocol because no codeword prefixes another.
In particular there is no need to pad the message to a common length.
-/

public section

namespace Cslib.Communication.Protocol

variable {X Y Z I : Type*}

private noncomputable def aliceSendPrefix (code : I → List Bool) (send : X → I)
    (next : I → Protocol X Y Z) (unused : Z) : ℕ → List Bool → Protocol X Y Z
  | fuel, pre =>
    Function.extend code next (fun w =>
      match fuel with
      | 0 => .output unused
      | k + 1 =>
        .alice (fun x => (code (send x))[w.length]?.getD false)
          (aliceSendPrefix code send next unused k (w ++ [false]))
          (aliceSendPrefix code send next unused k (w ++ [true]))) pre

private theorem aliceSendPrefix_spec (code : I ↪ List Bool) (send : X → I)
    (next : I → Protocol X Y Z) (unused : Z)
    (hf : InformationTheory.IsPrefixFree (Set.range code)) (x : X) (y : Y)
    (tail pre : List Bool) (fuel : ℕ) (hw : code (send x) = pre ++ tail)
    (hk : tail.length ≤ fuel) :
    let p := aliceSendPrefix code send next unused fuel pre
    (p.sentBits x y, p.run x y) =
      (tail ++ (next (send x)).sentBits x y, (next (send x)).run x y) := by
  dsimp only
  induction tail generalizing fuel pre with
  | nil =>
    rw [List.append_nil] at hw
    cases fuel <;> rw [aliceSendPrefix, ← hw, code.injective.extend_apply, List.nil_append]
  | cons bit tail ih =>
    have hn : ¬∃ i, code i = pre := by
      rintro ⟨i, hi⟩
      have he := hf _ ⟨i, rfl⟩ _ ⟨send x, rfl⟩ ⟨bit :: tail, by rw [hi, hw]⟩
      rw [hi, hw] at he
      have hl := congrArg List.length he
      simp only [List.length_append, List.length_cons] at hl
      omega
    obtain _ | fuel := fuel
    · simp only [List.length_cons] at hk
      omega
    have hb : (code (send x))[pre.length]?.getD false = bit := by
      rw [hw, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have he : code (send x) = (pre ++ [bit]) ++ tail := by
      simpa only [List.append_assoc, List.singleton_append] using hw
    have htail : tail.length ≤ fuel := Nat.le_of_succ_le_succ hk
    rw [aliceSendPrefix, Function.extend_apply' _ _ _ hn, sentBits_alice, run_alice, hb]
    have hs := congrArg (fun wz : List Bool × Z => (bit :: wz.1, wz.2))
      (ih (pre := pre ++ [bit]) (fuel := fuel) he htail)
    cases bit <;> simpa only [Bool.cond_false, Bool.cond_true, List.cons_append] using hs

open Classical in
/-- For a prefix-free codebook, Alice sends the chosen codeword bit by bit, then follows its
continuation. Paths outside the codebook may end at an arbitrary continuation label. -/
noncomputable def aliceSendCode [Finite I] [Nonempty I] (code : I ↪ List Bool) (send : X → I)
    (next : I → Protocol X Y Z) : Protocol X Y Z :=
  let _ := Fintype.ofFinite I
  let q := next (Classical.choice ‹Nonempty I›)
  let unused := q.leafOutput ⟨0, q.leafCount_pos⟩
  aliceSendPrefix code send next unused (Finset.univ.sup fun i => (code i).length) []

/-- A prefix-free message needs no delimiter: compilation preserves both its exact word and
the answer of its continuation. -/
theorem aliceSendCode_spec [Finite I] [Nonempty I] (code : I ↪ List Bool) (send : X → I)
    (next : I → Protocol X Y Z)
    (hf : InformationTheory.IsPrefixFree (Set.range code)) (x : X) (y : Y) :
    let p := aliceSendCode code send next
    (p.sentBits x y, p.run x y) =
      (code (send x) ++ (next (send x)).sentBits x y, (next (send x)).run x y) := by
  let _ := Fintype.ofFinite I
  exact aliceSendPrefix_spec code send next _ hf x y (code (send x)) [] _ rfl
    (Finset.le_sup (f := fun i => (code i).length) (Finset.mem_univ _))

private example :
    ∃ p : Protocol Bool Bool Bool, ∀ x y,
      p.sentBits x y = (if x then [true, false, y] else [false, y]) ∧ p.run x y = y := by
  let code : Bool ↪ List Bool :=
    ⟨fun b => b :: (if b then [false] else []), fun _ _ h => (List.cons.inj h).1⟩
  let next : Bool → Protocol Bool Bool Bool := fun _ => .bob id (.output false) (.output true)
  have hf : InformationTheory.IsPrefixFree (Set.range code) := by
    rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩ h
    rw [show a = b from (List.cons_prefix_cons.mp h).1]
  refine ⟨aliceSendCode code id next, fun x y => ?_⟩
  have h := aliceSendCode_spec code id next hf x y
  have hw := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  cases x <;> cases y <;> exact ⟨hw, hz⟩

private example (p : Protocol X Y Z) (x : X) (y : Y) :
    let code : Unit ↪ List Bool := ⟨fun _ => [], fun a b _ => Subsingleton.elim a b⟩
    (aliceSendCode code (fun _ => ()) (fun _ => p)).sentBits x y = p.sentBits x y := by
  intro code
  have hf : InformationTheory.IsPrefixFree (Set.range code) := by
    rintro u ⟨⟨⟩, rfl⟩ v ⟨⟨⟩, rfl⟩ _
    rfl
  exact congrArg Prod.fst (aliceSendCode_spec code (fun _ => ()) (fun _ => p) hf x y)

end Cslib.Communication.Protocol
