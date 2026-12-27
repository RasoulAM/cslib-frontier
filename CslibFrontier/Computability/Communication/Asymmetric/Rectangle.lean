/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large rectangles and asymmetric communication

Suppose no constant answer succeeds on more than a fraction ρ of any rectangle with at
least K rows and L columns. A deterministic protocol can beat ρ under uniform inputs
only by reaching rectangles with a short side. Alice's messages control the row loss
and Bob's control the column loss, even when the next speaker depends on the transcript.

This is a finite protocol version of the counting argument in [AnthropicCryptoNotes2026Sumset],
Note 143, §8, the rectangle lemma in `plain.tex` and the conversation in its main proof.
We use arbitrary finite input types, a relation and two thresholds. The conclusion bounds
the success count directly, without constructing a sumset decomposition.
-/

public section

namespace Cslib.Communication.Protocol

open Set

variable {X Y Z : Type*} [Finite X] [Finite Y]

private theorem ncard_success_le_aux (R : X → Y → Z → Prop) {ρ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ (A : Set X) (B : Set Y) z,
      (((A ×ˢ B) ∩ {q | R q.1 q.2 z}).ncard : ℝ) ≤
        ρ * A.ncard * B.ncard + a * B.ncard + b * A.ncard)
    (p : Protocol X Y Z) (A : Set X) (B : Set Y) (i j : ℕ)
    (hi : p.aliceBits ≤ i) (hj : p.bobBits ≤ j) :
    (((A ×ˢ B) ∩ {q | R q.1 q.2 (p.run q.1 q.2)}).ncard : ℝ) ≤
      ρ * A.ncard * B.ncard + a * 2 ^ i * B.ncard + b * 2 ^ j * A.ncard := by
  induction p generalizing A B i j with
  | output z =>
    apply (h A B z).trans
    have hi' : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hj' : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    gcongr
    · exact le_mul_of_one_le_right ha hi'
    · exact le_mul_of_one_le_right hb hj'
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceBits_alice, bobBits_alice] at hi hj
    obtain _ | i := i
    · omega
    let T := {x | send x = true}
    have h₀ := ih₀ (A \ T) B i j (by omega) (by omega)
    have h₁ := ih₁ (A ∩ T) B i j (by omega) (by omega)
    refine le_trans (Nat.cast_le.mpr ((ncard_le_ncard ?_).trans (ncard_union_le
      (((A \ T) ×ˢ B) ∩ {q | R q.1 q.2 (p₀.run q.1 q.2)})
      (((A ∩ T) ×ˢ B) ∩ {q | R q.1 q.2 (p₁.run q.1 q.2)})))) ?_
    · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
      cases hs : send x
      · exact Or.inl ⟨⟨⟨hx, by simp [T, hs]⟩, hy⟩, by simpa [hs] using hxy⟩
      · exact Or.inr ⟨⟨⟨hx, hs⟩, hy⟩, by simpa [hs] using hxy⟩
    rw [Nat.cast_add, ← ncard_inter_add_ncard_sdiff_eq_ncard A T, Nat.cast_add, pow_succ]
    linarith only [h₀, h₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceBits_bob, bobBits_bob] at hi hj
    obtain _ | j := j
    · omega
    let T := {y | send y = true}
    have h₀ := ih₀ A (B \ T) i j (by omega) (by omega)
    have h₁ := ih₁ A (B ∩ T) i j (by omega) (by omega)
    refine le_trans (Nat.cast_le.mpr ((ncard_le_ncard ?_).trans (ncard_union_le
      ((A ×ˢ (B \ T)) ∩ {q | R q.1 q.2 (p₀.run q.1 q.2)})
      ((A ×ˢ (B ∩ T)) ∩ {q | R q.1 q.2 (p₁.run q.1 q.2)})))) ?_
    · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
      cases hs : send y
      · exact Or.inl ⟨⟨hx, ⟨hy, by simp [T, hs]⟩⟩, by simpa [hs] using hxy⟩
      · exact Or.inr ⟨⟨hx, ⟨hy, hs⟩⟩, by simpa [hs] using hxy⟩
    rw [Nat.cast_add, ← ncard_inter_add_ncard_sdiff_eq_ncard B T, Nat.cast_add, pow_succ]
    linarith only [h₀, h₁]

/-- If every constant answer succeeds on at most a ρ fraction of each large rectangle,
the advantage over ρ is bounded by the two separate worst-case bit budgets. The count
form also covers empty input types. A threshold of one incurs no loss on that side. -/
theorem ncard_success_le_of_large_rectangles (p : Protocol X Y Z) (R : X → Y → Z → Prop)
    {K L : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (h : ∀ (A : Set X) (B : Set Y) z, K ≤ A.ncard → L ≤ B.ncard →
      (((A ×ˢ B) ∩ {q | R q.1 q.2 z}).ncard : ℝ) ≤ ρ * A.ncard * B.ncard) :
    ({q : X × Y | R q.1 q.2 (p.run q.1 q.2)}.ncard : ℝ) ≤
      ρ * Nat.card X * Nat.card Y +
        (1 - ρ) * ↑(K - 1) * 2 ^ p.aliceBits * Nat.card Y +
        (1 - ρ) * ↑(L - 1) * 2 ^ p.bobBits * Nat.card X := by
  have hρ' := sub_nonneg.mpr hρ
  have hrect (A : Set X) (B : Set Y) (z : Z) :
      (((A ×ˢ B) ∩ {q | R q.1 q.2 z}).ncard : ℝ) ≤ ρ * A.ncard * B.ncard +
        (1 - ρ) * ↑(K - 1) * B.ncard + (1 - ρ) * ↑(L - 1) * A.ncard := by
    have harea := ncard_le_ncard (inter_subset_left (s := A ×ˢ B)
      (t := {q | R q.1 q.2 z}))
    rw [ncard_prod] at harea
    have ht : ((((A ×ˢ B) ∩ {q | R q.1 q.2 z}).ncard) : ℝ) ≤
        (A.ncard : ℝ) * B.ncard := by exact_mod_cast harea
    by_cases hA : K ≤ A.ncard
    · by_cases hB : L ≤ B.ncard
      · rw [add_assoc]
        exact (h A B z hA hB).trans (le_add_of_nonneg_right (by positivity))
      have hL : (B.ncard : ℝ) ≤ ↑(L - 1) := by exact_mod_cast (show B.ncard ≤ L - 1 by omega)
      linarith only [ht, mul_le_mul_of_nonneg_left hL
        (mul_nonneg hρ' (Nat.cast_nonneg A.ncard)),
        show 0 ≤ (1 - ρ) * ↑(K - 1) * B.ncard by positivity]
    have hK : (A.ncard : ℝ) ≤ ↑(K - 1) := by exact_mod_cast (show A.ncard ≤ K - 1 by omega)
    linarith only [ht, mul_le_mul_of_nonneg_left hK
      (mul_nonneg hρ' (Nat.cast_nonneg B.ncard)),
      show 0 ≤ (1 - ρ) * ↑(L - 1) * A.ncard by positivity]
  simpa only [univ_prod_univ, univ_inter, ncard_univ] using
    ncard_success_le_aux R (by positivity) (by positivity) hrect p univ univ
      p.aliceBits p.bobBits le_rfl le_rfl

end Cslib.Communication.Protocol
