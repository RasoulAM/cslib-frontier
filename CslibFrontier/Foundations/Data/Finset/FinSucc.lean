/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Preimage

/-!
# Subsets of `Fin (n + 1)` avoiding `0`

The subsets of `Fin (n + 1)` not containing `0` are precisely the images of subsets of `Fin n`
under `Fin.succEmb n` (`Cslib.ForMathlib.Finset.filter_notMem_zero_eq_image_map_succEmb`), used to
split sums over `Finset (Fin (n + 1))` by membership of coordinate `0`.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- The subsets of `Fin (n + 1)` avoiding `0` are the images of subsets of `Fin n` under
`Finset.map (Fin.succEmb n)`. -/
theorem filter_notMem_zero_eq_image_map_succEmb (n : ℕ) :
    (univ.filter fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T) =
      univ.image (Finset.map (Fin.succEmb n)) := by
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_image]
  exact ⟨fun h0 => ⟨T.preimage Fin.succ (Fin.succ_injective n).injOn,
    Finset.ext (Fin.cases (by simp [h0]) fun _ => by simp)⟩, fun ⟨_, h⟩ => h ▸ by simp⟩

end Cslib.ForMathlib.Finset
