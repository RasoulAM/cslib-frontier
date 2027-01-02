/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64
import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Concrete 4-Bit-Block Witnesses for the 64 PGV Hash Functions

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Primitives.IdealCipher.PGV64`
over 4-bit blocks (`Cslib.BitString 4`, 16 blocks), exercising concrete `< 1` non-vacuity regimes
and the nonempty-message boundary `M ≠ []`:

* `daviesMeyer_bitString_collision_lt_one`: Davies–Meyer compression-function collision bound `< 1`
  at `Q = 1` (`6 / 16`).
* `miyaguchiPreneel_bitString_preimage_lt_one`: Miyaguchi–Preneel preimage bound `< 1` at `Q = 6`
  (`14 / 16`).
* `rabinScheme_bitString_fixedIV_collision_lt_one`: fixed-IV 1-block collision bound `< 1` at
  `Q = 0, L = 1` (`13 / 16`).
* `rabinScheme_bitString_fixedIV_inversion_lt_one`: fixed-IV 1-block inversion bound `< 1` at
  `Q = 0, L = 1` (`5 / 16`).
* `pgvMDPreimageGame_nil_eq_pure_false`: boundary witness showing `pgvMDPreimageGame` rejects the
  empty message `[]` even when the target equals `h₀`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PGV64

open Cslib Cslib.IdealCipher Cslib.OracleComp Cslib.Probability

private theorem card_bitString_four : Fintype.card (BitString 4) = 16 := by
  simp

/-- Davies–Meyer over 4-bit blocks (`|B| = 16`): a `1`-query free-start collision finder wins
with probability strictly less than `1` (`2 · C(3, 2) / 16 = 6 / 16`). -/
theorem daviesMeyer_bitString_collision_lt_one (v₀ : BitString 4) {A : CollisionFinder _ _}
    (hQ : A.IsQueryBounded 1) :
    Pr[collisionGame (pgvCompress v₀ daviesMeyerScheme) A] < 1 := by
  refine (pgvGroup1_collision_le BitString.add_self v₀ daviesMeyerScheme_mem_pgvGroup1 hQ).trans_lt
    ?_
  rw [card_bitString_four]
  norm_num

/-- Miyaguchi–Preneel over 4-bit blocks (`|B| = 16`): a `6`-query preimage adversary wins with
probability strictly less than `1` (`2 · (6 + 1) / 16 = 14 / 16`). -/
theorem miyaguchiPreneel_bitString_preimage_lt_one (v₀ σ : BitString 4)
    {A : ProbOracleComp (Spec (BitString 4) (BitString 4)) (BitString 4 × BitString 4)}
    (hQ : A.IsQueryBounded 6) :
    Pr[pgvPreimageGame (pgvCompress v₀ miyaguchiPreneelScheme) σ A] < 1 := by
  refine (pgvGroup1_preimage_le BitString.add_self v₀ σ
    miyaguchiPreneelScheme_mem_pgvGroup1 hQ).trans_lt ?_
  rw [card_bitString_four]
  norm_num

/-- Rabin-type group-2 scheme `f(h, m) = E_m(h) + v` over 4-bit blocks (`|B| = 16`): fixed-IV
iteration resists `0`-query, `1`-block collision finders with bound `13 / 16 < 1`. -/
theorem rabinScheme_bitString_fixedIV_collision_lt_one (v₀ h₀ : BitString 4)
    {A : ProbOracleComp (Spec (BitString 4) (BitString 4))
      (List (BitString 4) × List (BitString 4))}
    (hQ : A.IsQueryBounded 0) :
    Pr[pgvMDCollisionGame v₀ rabinScheme h₀ 1 A] < 1 := by
  refine (pgvGroup2_fixedIV_collision_le rabinScheme_mem_pgvGroup2 h₀ 1 hQ).trans_lt ?_
  rw [card_bitString_four]
  norm_num

/-- Rabin-type group-2 scheme `f(h, m) = E_m(h) + v` over 4-bit blocks (`|B| = 16`): fixed-IV
iteration resists `0`-query, `1`-block inversion adversaries with bound `5 / 16 < 1`. -/
theorem rabinScheme_bitString_fixedIV_inversion_lt_one (v₀ h₀ : BitString 4)
    {A : BitString 4 → ProbOracleComp (Spec (BitString 4) (BitString 4)) (List (BitString 4))}
    (hQ : ∀ σ, (A σ).IsQueryBounded 0) :
    Pr[pgvMDInversionGame v₀ rabinScheme h₀ 1 A] < 1 := by
  refine (pgvGroup2_fixedIV_inversion_le rabinScheme_mem_pgvGroup2 h₀ 1 hQ).trans_lt ?_
  rw [card_bitString_four]
  norm_num

/-- Nonempty-message boundary witness: even at target `σ = h₀`, outputting the empty message `[]`
loses `pgvMDPreimageGame` with probability `1`. -/
theorem pgvMDPreimageGame_nil_eq_pure_false (v₀ h₀ : BitString 4) (s : PGVScheme) (L : ℕ) :
    pgvMDPreimageGame v₀ s h₀ L h₀ (pure []) = PMF.pure false := by
  simp [pgvMDPreimageGame, icRun, IdealCipher.complete_nil]

end CslibFrontierTests.Crypto.PGV64
