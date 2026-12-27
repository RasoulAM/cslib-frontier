/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.CutFun
public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
import CslibFrontier.Computability.Communication.Asymmetric.Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Agreement from one communication cut

A deterministic protocol for a coordinate cut of a set T bounds the agreement of T with
any set S of small rectangle bias. The two directional losses use the numbers of partial
assignments on the respective sides. For Boolean inputs the first ratio is
2^(Alice's bits minus the number of coordinates on her side), and likewise for Bob.

This applies the counting idea from [AnthropicCryptoNotes2026Sumset], §8, to an already
given protocol. Finding a circuit cut and compiling it to a protocol are separate tasks.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Communication

variable {ι U : Type*} [Finite ι] [Finite U] {S T : Set (ι → U)} {K : ℕ} {b : ℝ}

private theorem ncard_cutFun_eq_le (hS : RectangleBias S K b)
    (X : Set ι) (A : Set (X → U)) (B : Set (↥Xᶜ → U)) (z : Bool)
    (hA : K ≤ A.ncard) (hB : K ≤ B.ncard) :
    (((A ×ˢ B) ∩ {q | cutFun S X q.1 q.2 = z}).ncard : ℝ) ≤
      (1 / 2 + b) * A.ncard * B.ncard := by
  classical
  let e : (ι → U) ≃ (X → U) × (↥Xᶜ → U) :=
    Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U
  have h := abs_le.mp (hS X A B hA hB)
  rw [← ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq]),
    preimage_inter, show e ⁻¹' (A ×ˢ B) = rectangle X A B from rfl,
    mul_assoc, ← Nat.cast_mul, ← ncard_rectangle]
  have he (x : ι → U) : cutFun S X (e x).1 (e x).2 = true ↔ x ∈ S := by
    rw [cutFun_eq_true_iff]
    change e.symm (e x) ∈ S ↔ x ∈ S
    rw [e.symm_apply_apply]
  cases z
  · have hf : e ⁻¹' {q | cutFun S X q.1 q.2 = false} = Sᶜ := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, ← he x, Bool.not_eq_true]
    rw [hf, ← sdiff_eq]
    have htotal := ncard_inter_add_ncard_sdiff_eq_ncard (rectangle X A B) S
    have hcast := congrArg (Nat.cast : ℕ → ℝ) htotal
    rw [Nat.cast_add] at hcast
    linarith only [h.1, hcast]
  · rw [show e ⁻¹' {q | cutFun S X q.1 q.2 = true} = S from Set.ext he]
    linarith only [h.2]

/-- Uniform agreement with a target of rectangle bias b is at most 1/2 + b plus a
separate loss for each sender. The hypothesis on T is a protocol on just one coordinate
split. Its leaf labels already give the answer to both players. -/
theorem RectangleBias.agreement_le_of_protocol [Nonempty U] (hS : RectangleBias S K b)
    (hb : b ≤ 1 / 2) (X : Set ι) (p : Protocol (X → U) (↥Xᶜ → U) Bool)
    (hp : p.run = cutFun T X) :
    agreement S T ≤ 1 / 2 + b + (1 / 2 - b) * ↑(K - 1) *
      (2 ^ p.aliceBits / (Nat.card (X → U) : ℝ) +
        2 ^ p.bobBits / (Nat.card (↥Xᶜ → U) : ℝ)) := by
  classical
  let e : (ι → U) ≃ (X → U) × (↥Xᶜ → U) :=
    Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U
  have h := p.ncard_success_le_of_large_rectangles (fun x y z => cutFun S X x y = z)
    (by linarith : 1 / 2 + b ≤ 1) (ncard_cutFun_eq_le hS X)
  have he : e ⁻¹' {q | cutFun S X q.1 q.2 = p.run q.1 q.2} = {x | x ∈ S ↔ x ∈ T} := by
    ext x
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hp, Bool.eq_iff_iff,
      cutFun_eq_true_iff, cutFun_eq_true_iff]
    change (e.symm (e x) ∈ S ↔ e.symm (e x) ∈ T) ↔ _
    rw [e.symm_apply_apply]
  rw [← ncard_preimage_of_injective_subset_range e.injective
    (by simp [e.surjective.range_eq]), he] at h
  have hX : (0 : ℝ) < Nat.card (X → U) := by exact_mod_cast Nat.card_pos
  have hY : (0 : ℝ) < Nat.card (↥Xᶜ → U) := by exact_mod_cast Nat.card_pos
  rw [agreement, Nat.card_congr e, Nat.card_prod, Nat.cast_mul]
  field_simp
  linarith only [h]

end Cslib.Circuits.Frontier
