/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.Anchoring
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredDecay

/-!
# Anchored quantum parallel repetition theorem

This file proves the **anchored quantum parallel repetition theorem** of
[Bavarian, Vidick and Yuen, Theorem 1.3 and Theorem 6.1][BavarianVidickYuen2022]
(arXiv:1509.07466v2).

For any finite two-prover game `G` with answer alphabets `A` and `B`, any anchoring rate
`α ∈ [0, 1]`, and any number of repetitions `n : ℕ`, the entangled value of the `n`-fold
parallel repetition of the anchored game `G.anchored α` decays exponentially in `n`:
```
((G.anchored α).pow n).quantumValue ≤
  Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (1 - (G.anchored α).quantumValue) ^ 9 * n /
    max (Real.log (|A| * |B|)) 1))
```
with explicit universal constant `anchoredDecayConst = 1 / (8192 * 4096 ^ 8) > 0` and no
multiplicative prefactor.

Because the single-round strategy extraction in `AnchoredSingleRound` preserves the local Hilbert
spaces `(ι, κ)` without dimension dilation, the same exponential bound also holds at fixed local
dimensions (`quantumWinProb_anchored_pow_le`, BVY17 Theorem 6.1) for every real upper bound `v`
with no side bounds on `α` or `v`. Substituting the exact anchoring value identity
`quantumValue_anchored` (and handling empty answer alphabets directly) yields
`quantumValue_anchored_pow_le_base` directly in terms of `1 - G.quantumValue` without nonemptiness
assumptions on `A` or `B`.

The quantitative exponent `α¹⁶ * (1 - ω*(G_⊥))⁹` (and `α¹⁶ * (1 - α)¹⁸ * (1 - ω*(G))⁹` in terms
of the unanchored game) is strictly sharper than the `α⁴⁸ * ε¹⁷` stated in BVY17 Theorem 1.3,
because `AnchoredDecay` applies Holenstein-style coordinate selection directly to the
prepared-state bound of `AnchoredPreparedState` rather than averaging over all coordinates in a
single round.

## Main definitions

* `Cslib.PCP.TwoProverGame.anchoredDecayConst`: the explicit positive universal decay constant
  `1 / (8192 * 4096 ^ 8)`.

## Main results

* `Cslib.PCP.TwoProverGame.anchoredDecayConst_pos`: positivity of `anchoredDecayConst`.
* `Cslib.PCP.TwoProverGame.quantumWinProb_anchored_pow_le`: dimension-preserving anchored
  parallel repetition bound on fixed local Hilbert spaces `(ι, κ)` with no side bounds on `α` or
  `v` (BVY17 Theorem 6.1).
* `Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le`: exponential decay of the entangled
  value `((G.anchored α).pow n).quantumValue` with no side conditions on `α`, `n`, or alphabet
  nonemptiness (BVY17 Theorem 1.3).
* `Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_of_quantumValue_le`: value-gap form
  from `(G.anchored α).quantumValue ≤ 1 - ε`, for any real `ε`.
* `Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_base`: unconditional decay expressed
  directly in terms of the unanchored game's entangled value `G.quantumValue`.

## References

* [M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel Repetition for Nonlocal Games*,
  Theorem 1.3 and Theorem 6.1][BavarianVidickYuen2022]
  (arXiv:1509.07466v2, §1 printed pp. 3-4, proof p. 35, and §6 printed p. 34, eq. (82),
  proof §§6.1-6.2 pp. 35-39).
* Built on the `Anchoring` and `AnchoredDecay` modules by Christian Reitwiessner (`@chris-ai1`) in
  `https://github.com/cslib-community/cslib-frontier`
  (commit `88d233f47466a9fc4f5436babe087c5de44444d5`, Apache-2.0).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

public section

namespace Cslib.PCP.TwoProverGame

open scoped unitInterval

/-- The explicit universal decay constant `1 / (8192 * 4096 ^ 8)` in the anchored quantum
parallel repetition theorem. -/
@[expose] noncomputable def anchoredDecayConst : ℝ :=
  1 / (8192 * (4096 : ℝ) ^ 8)

/-- The universal anchored parallel-repetition decay constant is strictly positive. -/
theorem anchoredDecayConst_pos : 0 < anchoredDecayConst := by
  unfold anchoredDecayConst
  positivity

/-- **Dimension-preserving anchored quantum parallel repetition theorem**
[Bavarian, Vidick and Yuen, Theorem 6.1][BavarianVidickYuen2022]:
if every single-round quantum strategy for `G.anchored α` on local Hilbert spaces `(ι, κ)` wins
with probability at most `v`, then any `n`-fold strategy `S` on the same spaces `(ι, κ)` wins
`(G.anchored α).pow n` with probability at most
`exp (-(anchoredDecayConst * α¹⁶ * (1 - v)⁹ * n / max (log (|A| * |B|)) 1))`.
No side bounds on `α` or `v` are needed. -/
theorem quantumWinProb_anchored_pow_le {X Y A B ι κ : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ)
    (S : QuantumStrategy (Fin n → Option X) (Fin n → Option Y) (Fin n → A) (Fin n → B) ι κ)
    {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    ((G.anchored α).pow n).quantumWinProb S ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (1 - v) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1)) := by
  refine (AnchoredDependency.quantumWinProb_anchored_pow_le_of_le G α n S hv).trans_eq
    (congrArg Real.exp ?_)
  rw [anchoredDecayConst, AnchoredDependency.anchoredStepConst]
  ring

/-- **Anchored quantum parallel repetition theorem**
[Bavarian, Vidick and Yuen, Theorem 1.3][BavarianVidickYuen2022]:
for any finite two-prover game `G`, anchoring rate `α ∈ [0, 1]`, and repetition count `n`,
`((G.anchored α).pow n).quantumValue` decays exponentially in `n` with explicit constant
`anchoredDecayConst > 0` and no multiplicative prefactor. -/
theorem quantumValue_anchored_pow_le {X Y A B : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ) :
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 *
        (1 - (G.anchored α).quantumValue) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1)) :=
  ((G.anchored α).pow n).quantumValue_le (Real.exp_nonneg _) fun S =>
    quantumWinProb_anchored_pow_le G α n S
      fun T => (G.anchored α).quantumWinProb_le_quantumValue T

/-- Value-gap form of `quantumValue_anchored_pow_le`: if `(G.anchored α).quantumValue ≤ 1 - ε`
for any real `ε`, then `((G.anchored α).pow n).quantumValue` decays at rate proportional to
`α¹⁶ * ε⁹ / max (log (|A| * |B|)) 1`. No sign assumption on `ε` is needed. -/
theorem quantumValue_anchored_pow_le_of_quantumValue_le {X Y A B : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ) {ε : ℝ}
    (hval : (G.anchored α).quantumValue ≤ 1 - ε) :
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * ε ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1)) :=
  ((G.anchored α).pow n).quantumValue_le (Real.exp_nonneg _) fun S => by
    simpa only [sub_sub_cancel] using
      quantumWinProb_anchored_pow_le G α n S (v := 1 - ε) fun T =>
        ((G.anchored α).quantumWinProb_le_quantumValue T).trans hval

/-- Base-game form of the anchored quantum parallel repetition theorem: substituting the exact
anchoring identity `quantumValue_anchored` (and handling empty answer alphabets directly) expresses
the decay rate in terms of the unanchored game's entangled value `G.quantumValue`, with no
nonemptiness assumptions on `A` or `B`. -/
theorem quantumValue_anchored_pow_le_base {X Y A B : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ) :
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (1 - (α : ℝ)) ^ 18 *
        (1 - G.quantumValue) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1)) := by
  by_cases hAB : Nonempty A ∧ Nonempty B
  · obtain ⟨_, _⟩ := hAB
    refine (quantumValue_anchored_pow_le G α n).trans_eq (congrArg Real.exp ?_)
    rw [quantumValue_anchored]
    ring
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using ((G.anchored α).pow 0).quantumValue_le_one
    · refine ((G.anchored α).pow n).quantumValue_le (Real.exp_nonneg _) fun S => ?_
      have h1 := S.sum_prob (fun _ => none) (fun _ => none)
      rcases not_and_or.mp hAB with hA | hB
      · have : IsEmpty (Fin n → A) := ⟨fun f => hA ⟨f ⟨0, hn⟩⟩⟩
        simp at h1
      · have : IsEmpty (Fin n → B) := ⟨fun f => hB ⟨f ⟨0, hn⟩⟩⟩
        simp at h1

end Cslib.PCP.TwoProverGame
