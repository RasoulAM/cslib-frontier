/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Density
import CslibFrontier.Computability.Communication.Lifting.AlphabetPatterns
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.SpreadLemma
import Mathlib.Tactic.Linarith

/-!
# Full range for nonbinary index tables

`alphabet_full_range` realizes any prescribed pattern, even when it depends
on the pointer vector. This is the finite counting form of the full range
lemma in [DeRezendeVinyals2025, Section 2.1], using the tensor spread
estimate of `RealWPluck` and the existing pointer density lemma.
-/

namespace Cslib.Communication.Lifting
open Finset Combinatorics.BernoulliSubset Circuits.Monotone.RealWPluck
noncomputable section

variable {n m c D : ℕ} {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)} {r : ℝ}

/-- The full table space includes cells on the fixed coordinates. -/
public abbrev ColorTable (n m c : ℕ) := Fin n × Fin m → Fin c

private theorem spread (hr : 0 < r) (ne : X.Nonempty)
    (fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ F, x i = x' i) (dense : IsDense r F X) :
    Circuits.Monotone.RealWPluck.IsSpread r n (X.image (pointerGraph F)) := by
  refine ⟨ne.image _, forall_mem_image.mpr (fun x _ => ?_), fun S => ?_⟩
  · rw [card_pointerGraph]
    simpa using card_le_univ F
  · rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact card_filter_subset_image_pointerGraph_mul_pow_le hr fixed dense S h

/-- A dense pointer family hits any address-dependent pattern against
any table set of deficiency at most D bits. The alphabet has c colors. -/
public theorem alphabet_full_range (hc : 0 < c) (ne : X.Nonempty)
    (fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ F, x i = x' i) (dense : IsDense r F X)
    (Y : Finset (ColorTable n m c)) (large : Fintype.card (ColorTable n m c) ≤ 2 ^ D * #Y)
    (room : 6 * ((Nat.log 2 (2 ^ D * n) + 1 : ℕ) : ℝ) * c ≤ r)
    (target : (Fin n → Fin m) → Fin n → Fin c) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ i ∈ F, y (i, x i) = target x i := by
  classical
  have hr : 0 < r := lt_of_lt_of_le (by positivity) room
  let e : (F × Fin m) ↪ (Fin n × Fin m) :=
    ⟨fun p => (p.1.val, p.2), fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1)
      (Prod.mk.inj h).2⟩
  let T (x) (i : F × Fin m) := target x i.1
  let H := X.image (pointerGraph F)
  let A := (univ : Finset (ColorTable n m c)).filter fun y =>
    ∃ x ∈ X, ∀ i ∈ pointerGraph F x, y (e i) = T x i
  have cmp := bernoulli_hit_le_pattern_fraction e X (pointerGraph F) T hc
  have prob : 1 - 1 / (2 : ℝ) ^ D <
      bernProb univ (1 / (c : ℝ)) (fun R => ∃ s ∈ H, s ⊆ R) := by
    refine lemma0_spread_eps (by positivity)
      ((div_le_iff₀ (by positivity : 0 < (c : ℝ))).mpr (by simpa using
        (show (1 : ℝ) ≤ c from by exact_mod_cast hc))) (by positivity) (spread hr ne fixed dense) ?_
    rw [one_div, one_div, inv_inv, one_div, div_inv_eq_mul,
      ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_pow, Nat.ceil_natCast]
    exact room
  have meet : ¬ Disjoint A Y := by
    intro dis
    have card := card_le_univ (A ∪ Y)
    rw [card_union_of_disjoint dis] at card
    let N := Fintype.card (ColorTable n m c)
    have pos : 0 < N := by
      have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
      exact Fintype.card_pos
    have low : (N : ℝ) * (1 - 1 / (2 : ℝ) ^ D) < #A :=
      (mul_lt_mul_of_pos_left prob (by positivity)).trans_le cmp
    have high : (N : ℝ) / 2 ^ D ≤ #Y :=
      (div_le_iff₀' (by positivity)).mpr (by exact_mod_cast large)
    have total : (#A : ℝ) + #Y ≤ N := by exact_mod_cast card
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one] at low
    linarith
  obtain ⟨y, ha, hy⟩ := not_disjoint_iff.mp meet
  obtain ⟨x, hx, hit⟩ := (mem_filter.mp ha).2
  exact ⟨x, hx, y, hy, fun i hi => hit (⟨i, hi⟩, x i) (mem_pointerGraph.mpr rfl)⟩

end
end Cslib.Communication.Lifting
