/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorEnergyPath
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthEnergyBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyBlockIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryTape

/-!
# Terminal wire length after repeated compression

One constant works for all networks and all path lengths at fixed
contraction factor and charge. A width cap is needed only at the input.
The output bound counts bits across the entire terminal network.

For the width-level plans of block tables, this bounds the directory tapes of the summands. For a
plan that selects the widths `w`, every input network with these widths, each at most `W0`,
expands into summands whose directory layouts have extent at most
`n * 2 ^ h * (d * W0 + C) / 2 ^ depth`, where the level has `n` cursors, degree `d` and `h` lane
bits. The constant `C` depends only on the tables, so a bound on the payload room can be fixed
before the input network exists.

## Main results

* `Compressor.exists_path_width_bound`: the total terminal width after a compression path.
* `BlockTables.exists_widthIteration_extent_le`: one constant bounds the directory extent of
  every summand that the expansion of a width-level plan gives.
-/

public section

namespace Cslib.Circuits.Frontier.Compressor

open ShrinkPacking

/-- A cap on initial widths pays for the total terminal width, with a factor of two
saved per step and an additive charge proportional to the initial position count. -/
theorem exists_path_width_bound {κ c : ℝ} (hk : 2 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V E W F K : Type*} [Fintype E] [Fintype F] {src dst : E → V} {src' dst' : F → W}
        {t w : ℕ} {P R : ℝ} (N : WidthNetwork src dst K) (M : WidthNetwork src' dst' K),
        (∀ e, N.width e ≤ w) → EnergyPath κ c t P N.energy R M.energy →
        (∑ e, (M.width e : ℝ)) ≤ (Fintype.card E * (w : ℝ) + C * P) / 2 ^ t := by
  obtain ⟨C, hC, bound⟩ := exists_path_sqrt_bound (c := c) hk
  refine ⟨C, hC, ?_⟩
  intro V E W F K _ _ src dst src' dst' t w P R N M widths path
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ t), mul_comm]
  exact (mul_le_mul_of_nonneg_left M.sum_width_le_sqrt_energy (by positivity)).trans
    ((bound path).trans (add_le_add_left (N.sqrt_energy_le widths) _))

end Cslib.Circuits.Frontier.Compressor

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

/-- **One constant bounds the directory extent of every summand.** There is `C ≥ 0` such that
whenever a plan selects the widths of an input network `N` on a level with `n` cursors, degree
`d = 2 ^ T.degrees.headD T.port` and `h = T.inputLanes r depth` lane bits, and every width of `N`
is at most `W0`, `N` expands through the plan into summands `M i` (with the decision, the grid
words and the value that `BlockTables.WidthIteration.Selects.expand` gives) whose directory
layouts have extent at most `n * 2 ^ h * (d * W0 + C) / 2 ^ depth`. -/
theorem exists_widthIteration_extent_le (v : T.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r depth n W0 : ℕ}
      {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} (N : L.Network K)
      {plan : T.WidthIteration r depth L}, plan.Selects v N.width → (∀ a, N.width a ≤ W0) →
      ∃ M : (i : plan.Index) → (plan.final i).Network K,
        T.IterationDecision v r depth L N plan.Index plan.final M plan.paths plan.decoder ∧
        (∀ i, (plan.paths i).MatchesGridWords T v N (M i) (plan.decoder.write i)) ∧
        N.value = ∑ i, (M i).value ∧
        ∀ i, ((DirectoryTape.layout (M i).width).extent : ℝ) ≤
          (n * 2 ^ T.inputLanes r depth : ℕ) *
            ((2 ^ T.degrees.headD T.port : ℕ) * (W0 : ℝ) + C) / 2 ^ depth := by
  obtain ⟨C, hC, energy⟩ := Compressor.exists_path_width_bound (κ := divisor T.degrees)
    (c := T.charge) (by exact_mod_cast v.positions)
  refine ⟨C, hC, fun N _ hplan hW => ?_⟩
  obtain ⟨M, -, hd, fixed, hval, path⟩ := hplan.expand N rfl
  refine ⟨M, hd, fixed, hval, fun i => ?_⟩
  rw [BitString.FieldTape.extent_eq_sum, Nat.cast_sum]
  refine (energy N (M i) hW (path i)).trans_eq ?_
  simp only [Arc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    BitString]
  push_cast
  ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
