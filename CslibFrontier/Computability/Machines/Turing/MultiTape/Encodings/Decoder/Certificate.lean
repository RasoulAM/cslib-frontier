/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

/-!
# Running a certificate machine on arbitrary words

The first bit of a certificate reports membership. Strict decoding extends a typed machine
to all input words. A malformed word costs only the polynomial preprocessing overhead and
receives the single bit `false`. On a valid input the remaining cost is linear in the typed
machine's time bound, even when that bound grows faster than a polynomial.

## Main results

* `Turing.MultiTapeTM.PartialDecoder.certificateOnWords` supplies a decider and a certificate
  machine for the encoded language with a common time and space bound.
-/

public section

namespace Turing.MultiTapeTM.PartialDecoder

variable {α : Type} {enc : α ↪ List Bool} {f : α → List Bool} {t s : α → ℕ}

private theorem run_bound (D : PartialDecoder enc)
    (hf : ComputableInTimeAndSpace f enc encBits t s) :
    ∃ d : ℕ, let T := fun w : List Bool => (w.length + 1) ^ d + (D.decode w).elim 0 t
      ComputableInOWithOutput (fun w => (D.decode w).elim [false] f) encBits encBits T T := by
  obtain ⟨k, hk⟩ := hf.exists_space_linear
  have typed : ComputableInOWithOutput f enc encBits t t := by
    refine .of_bounds hk (k + 1) (fun a => ?_) (fun a => ?_) (fun a => ?_)
    · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    · rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_succ k)
    · exact (hf.length_le a).trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))
  obtain ⟨d, _, dec⟩ := D.computable.exists_degree
  have both := dec.inO.optionElimWithInput (body := fun _ => f)
    (ComputableInOWithOutput.const (encMid := encBits) [false])
    (typed.comp (ComputableInOWithOutput.snd encBits enc))
  refine ⟨d + 1, both.mono 6 ?_ ?_⟩
  all_goals
    intro w
    have h : (w.length + 1) ^ d ≤ (w.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
    have l : w.length + 1 ≤ (w.length + 1) ^ (d + 1) :=
      Nat.le_self_pow (by omega) _
    simp only [encBits_apply, Cslib.Encoding.length_encProd]
    cases he : D.decode w with
    | none =>
      simp only [Option.elim_none]
      omega
    | some x =>
      have eq := (D.decode_eq_some_iff w x).mp he
      simp only [Option.elim_some, eq]
      omega

/-- Extend a typed certificate algorithm to the image language and reject malformed words.
The decider reads the leading bit of the same certificate function. The common resource
bound charges the decoder polynomial on all inputs and the typed clock only on success. -/
theorem certificateOnWords (D : PartialDecoder enc) {L : Set α}
    (hf : ComputableInTimeAndSpace f enc encBits t s)
    (tag : ∀ x, (f x).head? = some (indicator L x)) :
    ∃ (ans : List Bool → List Bool) (c d : ℕ),
      (∀ x, ans (enc x) = f x) ∧
      (∀ w, w ∉ Set.range enc → ans w = [false]) ∧
      (∀ w, (ans w).head? = some (indicator (enc '' L) w)) ∧
      let T := fun w => c * ((w.length + 1) ^ d + (D.decode w).elim 0 t + 1)
      DecidableInTimeAndSpace (enc '' L) encBits T T ∧
        ComputableInTimeAndSpace ans encBits encBits T T := by
  let ans (w : List Bool) := (D.decode w).elim [false] f
  have good (x : α) : ans (enc x) = f x := by simp [ans]
  have bad (w : List Bool) (h : w ∉ Set.range enc) : ans w = [false] := by
    simp [ans, (D.decode_eq_none_iff w).mpr h]
  have first (w : List Bool) : (ans w).head? = some (indicator (enc '' L) w) := by
    by_cases hw : w ∈ Set.range enc
    · obtain ⟨x, rfl⟩ := hw
      rw [good, tag]
      simp [indicator, enc.injective.eq_iff]
    · have h : w ∉ enc '' L := fun hw' => hw (Set.image_subset_range enc L hw')
      simp [bad w hw, indicator, h]
  obtain ⟨d, write⟩ := run_bound D hf
  have read := (ComputableInDegree.headD (enc := encBits) (enc₁ := encBool) false).inO_one
    |>.comp_linear write
  have eq : indicator (enc '' L) = (fun w : List Bool => w.headD false) ∘ ans := by
    funext w
    simp [List.headD_eq_head?_getD, first]
  obtain ⟨a, ha, _⟩ := read
  obtain ⟨b, hb, _⟩ := write
  refine ⟨ans, a + b, d, good, bad, first, ?_, ?_⟩
  · rw [DecidableInTimeAndSpace, eq]
    exact ha.mono (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · exact hb.mono (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end Turing.MultiTapeTM.PartialDecoder
