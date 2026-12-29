/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.CubicBipartite
public import CslibFrontier.GameTheory.Debate.SAT.Switch
import CslibFrontier.GameTheory.Debate.SAT.OrderedSwitch
import CslibFrontier.GameTheory.Debate.SAT.SwitchCount
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.MatrixRank

/-!
# Counting balanced cubic graphs by corank

The bottom class of the corank partition consists of graphs with invertible matrices.
The estimate `balanced_count_le` compares the whole balanced family with that class.
The paper uses this comparison in the last step of its proof of (E1)
[HeckettCostaWaldchen2026, Appendix A.7, p. 40].

Reversing a marked switch that lowers corank from `k + 1` to `k` gives one that raises corank from
`k`, injectively. The bounds on successive layer sizes give the factor 792/125, the paper's 6.336.

## Main results

* `balanced_count_le`

## References

* [HeckettCostaWaldchen2026, A.7, pp. 39 to 40, (11)]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private abbrev Rel (N : ℕ) := Fin N → Fin N → Prop

private def label {G : Rel N} (s : Switch G) := ((s.i, s.a), (s.j, s.b))

private theorem label_injective (G : Rel N) : Function.Injective (label (G := G)) := by
  rintro ⟨i, j, a, b, _⟩ ⟨i', j', a', b', _⟩ h
  simp only [label, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

open Classical in
private def marked (S : Finset (Rel N)) (P : ∀ G : Rel N, Switch G → Prop) :
    Finset (Σ G : Rel N, Switch G) :=
  letI _ft (G : Rel N) := Fintype.ofInjective _ (label_injective G)
  S.sigma fun G => {s | P G s}

private theorem mem_marked {S : Finset (Rel N)} {P : ∀ G : Rel N, Switch G → Prop}
    {G : Rel N} {s : Switch G} : (⟨G, s⟩ : Σ R, Switch R) ∈ marked S P ↔ G ∈ S ∧ P G s := by
  classical
  simp [marked]

private theorem card_marked (S : Finset (Rel N)) (P : ∀ G : Rel N, Switch G → Prop) :
    #(marked S P) = ∑ G ∈ S, switchCount G (P G) := by
  classical
  unfold marked
  rw [card_sigma]
  refine sum_congr rfl fun G _ => ?_
  rw [← card_image_of_injective _ (label_injective G)]
  unfold switchCount
  congr 1
  ext p
  simp [label, and_comm]

open Classical in
private def family (N : ℕ) : Finset (Rel N) :=
  {G | CubicBipartite G ∧ BalancedMatrix (parityCoeffMatrix G)}

open Classical in
private def level (G : Rel N) := N - (parityCoeffMatrix G).rank

private def layer (N k : ℕ) := {G ∈ family N | level G = k}

private def down (G : Rel N) (s : Switch G) :=
  s.switched ∈ family N ∧ level s.switched + 1 = level G

private def up (G : Rel N) (s : Switch G) := level G < level s.switched

private theorem compare_layers (N k : ℕ) :
    (∑ G ∈ layer N (k + 1), switchCount G (down G)) ≤
      ∑ G ∈ layer N k, switchCount G (up G) := by
  rw [← card_marked, ← card_marked]
  refine card_le_card_of_injOn reverseMarked ?_ reverseMarked_involutive.injective.injOn
  rintro ⟨G, s⟩ h
  obtain ⟨hg, hs⟩ := mem_marked.mp h
  have hg' := (mem_filter.mp hg).2
  obtain ⟨hm, he⟩ := hs
  apply mem_marked.mpr
  refine ⟨mem_filter.mpr ⟨hm, Nat.succ.inj (he.trans hg')⟩, ?_⟩
  change level s.switched < level s.reverse.switched
  rw [s.reverse_switched, ← he]
  exact Nat.lt_succ_self _

private def f (k : ℕ) : ℚ := 1 / 100 + (99 / 100) / 2 ^ k

private def lower (k : ℕ) : ℚ :=
  2 * max (441 / 400) (9 / 2 * (1 - 2 * f (k + 1))) - 27 / 1000

private theorem lower_pos (k : ℕ) : 0 < lower k := by
  unfold lower
  linarith [le_max_left (441 / 400 : ℚ) (9 / 2 * (1 - 2 * f (k + 1)))]

open Classical in
private theorem lower_switches (hn : 2000 ≤ N) {k : ℕ} {G : Rel N}
    (hg : G ∈ layer N (k + 1)) :
    lower k * (N : ℚ)^2 ≤ switchCount G (down G) := by
  obtain ⟨hc, hk⟩ := mem_filter.mp hg
  obtain ⟨hd, hb⟩ := (mem_filter.mp hc).2
  unfold level at hk
  have h := (switchCount_bounds G hd hb).1 (by omega)
  have he : down G = fun s : Switch G =>
      CubicBipartite s.switched ∧ BalancedMatrix (parityCoeffMatrix s.switched) ∧
        (parityCoeffMatrix s.switched).rank = (parityCoeffMatrix G).rank + 1 := by
    funext s
    have hv : level s.switched = N - (parityCoeffMatrix s.switched).rank := by unfold level; congr!
    have h₁ := (parityCoeffMatrix G).rank_le_width
    have h₂ := (parityCoeffMatrix s.switched).rank_le_width
    have hr : (level s.switched + 1 = level G) ↔
        (parityCoeffMatrix s.switched).rank = (parityCoeffMatrix G).rank + 1 := by
      rw [hv]
      unfold level
      omega
    simp only [down, family, mem_filter, mem_univ, true_and, hr, and_assoc]
    congr!
  rw [he]
  refine le_trans ?_ h
  rw [hk]
  unfold lower f
  have hn' : (2000 : ℚ) ≤ N := by exact_mod_cast hn
  nlinarith only [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℚ) N)]

open Classical in
private theorem upper_switches {k : ℕ} {G : Rel N} (hg : G ∈ layer N k) :
    (switchCount G (up G) : ℚ) ≤ 6 * f k * N ^ 2 := by
  obtain ⟨hc, hk⟩ := mem_filter.mp hg
  obtain ⟨hd, hb⟩ := (mem_filter.mp hc).2
  have h := (switchCount_bounds G hd hb).2
  have he : up G = fun s : Switch G =>
      (parityCoeffMatrix s.switched).rank < (parityCoeffMatrix G).rank := by
    funext s
    unfold up
    have hv : level s.switched = N - (parityCoeffMatrix s.switched).rank := by unfold level; congr!
    have h₁ := (parityCoeffMatrix G).rank_le_width
    have h₂ := (parityCoeffMatrix s.switched).rank_le_width
    rw [hv]
    unfold level
    apply propext
    omega
  rw [he, ← hk]
  exact h

private theorem layer_bound (hn : 2000 ≤ N) (k : ℕ) :
    (#(layer N (k + 1)) : ℚ) * lower k ≤ #(layer N k) * (6 * f k) := by
  have hn' : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
  rw [mul_assoc, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
  have hc := Nat.cast_le (α := ℚ) |>.mpr (compare_layers N k)
  rw [Nat.cast_sum, Nat.cast_sum] at hc
  exact (sum_le_sum fun _ hg => lower_switches hn hg).trans
    (hc.trans (sum_le_sum fun _ hg => upper_switches hg))

private def rate : ℕ → ℚ
  | 0 => 69 / 25
  | 1 => 7 / 10
  | _ + 2 => 1 / 4

private theorem rate_bound (k : ℕ) : 6 * f k ≤ rate k * lower k := by
  match k with
  | 0 | 1 => norm_num [lower, f, rate, max_def]
  | n + 2 =>
    have hf (m : ℕ) : f (n + m) ≤ f m := by
      unfold f
      gcongr
      · norm_num
      · omega
    have hu := hf 2
    have hl := hf 3
    norm_num [show f 2 = 103 / 400 by norm_num [f],
      show f 3 = 107 / 800 by norm_num [f]] at hu hl
    rw [rate, lower]
    linarith only [hu, hl, le_max_right (441 / 400 : ℚ) (9 / 2 * (1 - 2 * f (n + 3)))]

private def count (N k : ℕ) : ℚ := #(layer N k)

private theorem step (hn : 2000 ≤ N) (k : ℕ) :
    count N (k + 1) ≤ count N k * rate k := by
  apply le_of_mul_le_mul_right _ (lower_pos k)
  rw [mul_assoc]
  exact (layer_bound hn k).trans (mul_le_mul_of_nonneg_left (rate_bound k) (by positivity))

private theorem tail (hn : 2000 ≤ N) (n l : ℕ) :
    (∑ i ∈ range n, count N (l + 2 + i)) ≤ 4 / 3 * count N (l + 2) := by
  induction n generalizing l with
  | zero => simp only [range_zero, sum_empty, count]; positivity
  | succ n ih =>
    rw [sum_range_succ', Nat.add_zero]
    simp_rw [show ∀ i, l + 2 + (i + 1) = l + 1 + 2 + i from fun i => by omega]
    have h := step hn (l + 2)
    rw [rate, show l + 2 + 1 = l + 1 + 2 by omega] at h
    linarith only [ih (l + 1), h]

open Classical in
private theorem total (N : ℕ) :
    (#(family N) : ℚ) = ∑ k ∈ range (N + 3), count N k := by
  have hu (G : Rel N) : level G ≤ N := by
    exact Nat.sub_le _ _
  unfold count layer
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun G _ => mem_range.mpr (lt_of_le_of_lt (hu G) (by omega)))]

open Classical in
private theorem zero_layer (N : ℕ) :
    count N 0 ≤ (#{G : Rel N | CubicBipartite G ∧ (parityCoeffMatrix G).det ≠ 0} : ℚ) := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hg
  obtain ⟨hm, hk⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.1,
    (Cslib.Circuits.Arithmetic.SumROABPPit.rank_eq_full_iff_det_ne_zero _).mp (by
      have h := (parityCoeffMatrix G).rank_le_width
      unfold level at hk
      omega)⟩

open Classical in
/-- For `N ≥ 2000`, the number of balanced cubic bipartite relations on two copies of `Fin N` is
at most `792 / 125` times the number of cubic relations with invertible binary biadjacency
matrix. The factor is 6.336 [HeckettCostaWaldchen2026, Appendix A.7]. -/
theorem balanced_count_le (hn : 2000 ≤ N) :
    (#{G : Fin N → Fin N → Prop | CubicBipartite G ∧ BalancedMatrix (parityCoeffMatrix G)} : ℚ)
      ≤ 792 / 125 *
        (#{G : Fin N → Fin N → Prop | CubicBipartite G ∧ (parityCoeffMatrix G).det ≠ 0} : ℚ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (zero_layer N) (by norm_num : (0 : ℚ) ≤ 792 / 125))
  change (#(family N) : ℚ) ≤ _
  rw [total N, sum_range_succ', sum_range_succ']
  have h := tail hn (N + 1) 0
  simp only [Nat.zero_add, Nat.add_comm 2] at h
  have h₁ := step hn 0
  have h₂ := step hn 1
  simp only [rate] at h₁ h₂
  simp only [Nat.add_assoc, Nat.reduceAdd]
  linarith only [h, h₁, h₂]

end

end Cslib.GameTheory.Debate.SAT
