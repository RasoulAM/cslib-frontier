/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Erasing a symbol

The erasure channel keeps its input with the specified retention probability
and otherwise emits the erasure symbol.
-/

public section

namespace Cslib.Probability

open scoped unitInterval

/-- A memoryless erasure channel with retention probability `η`. The output is
`some x` when the transmitted symbol is kept and `none` when erased. -/
@[expose] noncomputable def erasureChannel {A : Type*} (η : I) (x : A) : PMF (Option A) :=
  (PMF.coin η).map (fun keep => if keep then some x else none)

/-- The law sends the input symbol with probability `η`, erases it with
probability `1 - η`, and never substitutes another symbol. -/
theorem erasureChannel_apply_toReal {A : Type*} [DecidableEq A] (η : I) (x : A) (z : Option A) :
    (erasureChannel η x z).toReal =
      match z with
      | none => 1 - η.val
      | some y => if y = x then η.val else 0 := by
  classical
  rw [erasureChannel, _root_.PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases z with
  | none => simp [PMF.coin_apply_toReal]
  | some y => by_cases h : y = x <;> simp [h, PMF.coin_apply_toReal]

end Cslib.Probability
