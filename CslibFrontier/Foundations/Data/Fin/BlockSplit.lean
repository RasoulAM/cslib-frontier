/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block-splitting equivalence for powers of a finite index set

This lightweight module provides the canonical row-major block-splitting equivalence
`Cslib.blockSplit n d : Fin n × Fin (n ^ d) ≃ Fin (n ^ (d + 1))`, partitioning `n ^ (d + 1)`
indices into `n` contiguous blocks of size `n ^ d` via `finProdFinEquiv` and `finCongr`.

## Main definitions

* `Cslib.blockSplit`: the equivalence `Fin n × Fin (n ^ d) ≃ Fin (n ^ (d + 1))`.
-/

@[expose] public section

namespace Cslib

/-- Splitting `n ^ (d + 1)` indices into `n` contiguous blocks of `n ^ d` in row-major order
(`(i, k) ↦ i * n ^ d + k`). -/
def blockSplit (n d : ℕ) : Fin n × Fin (n ^ d) ≃ Fin (n ^ (d + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ' (m := n) (n := d)).symm)

end Cslib
