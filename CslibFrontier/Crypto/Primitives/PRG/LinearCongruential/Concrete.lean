/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential
public import CslibFrontier.Probability.Distributional.Search
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete seed-recovery games for `LinearCongruential`

This module packages the three-output exhaustive seed-recovery problem of
`CslibFrontier.Crypto.Primitives.PRG.LinearCongruential` ([BonehShoup2023], Section 3.7.1, p. 71)
as a Boolean `Game` (`seedRecoveryGame`, guarded by `[NeZero P.q]` and `0 < P.w`):

* `Cslib.Crypto.PRG.LinearCongruential.seedRecoveryGame`: when `0 < P.w`, runs
  `Cslib.Probability.DistributionalSearchProblem.experiment` on a uniform seed `s < P.q` with
  observation `(s / P.w, next s / P.w, next (next s) / P.w)` and exact-seed acceptance; when
  `P.w = 0`, outputs `PMF.pure false` so division by zero never gives a spurious win.
* `Cslib.Crypto.PRG.LinearCongruential.succProbability_seedRecoveryGame_of_forall`: when `0 < P.w`,
  any adversary recovering every `s < P.q` wins `seedRecoveryGame P A` with probability `1`
  (covering both general `seedSearch_eq` parameters and `seedSearch_java8`).
* `Cslib.Crypto.PRG.LinearCongruential.succProbability_seedRecoveryGame_le_inv_of_le`: when
  `P.q ≤ P.w`, every seed gives `(0, 0, 0)` and every deterministic adversary succeeds with
  probability at most `P.q⁻¹`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.7.1, pp. 70-73.
-/

public section

namespace Cslib.Crypto.PRG.LinearCongruential

open Cslib.Crypto Cslib.Probability.PMF
open scoped NNReal

/-- Seed-recovery experiment for a linear congruential generator `P` (with nonzero modulus
`P.q`): when `0 < P.w`, draw a uniform seed `s < P.q`, give the adversary three consecutive outputs
`(s / w, next s / w, next (next s) / w)`, and output `true` iff it recovers `s`; when `P.w = 0`,
output `PMF.pure false`. -/
@[expose] noncomputable def seedRecoveryGame (P : LinearCongruential) [NeZero P.q]
    (A : ℕ × ℕ × ℕ → ℕ) : Game :=
  if 0 < P.w then
    Cslib.Probability.DistributionalSearchProblem.experiment
      { distribution := uniformOfFintype (Fin P.q)
        observe := fun s : Fin P.q =>
          (s.val / P.w, P.next s.val / P.w, P.next (P.next s.val) / P.w)
        accepts := fun s answer => answer = s.val }
      (fun input => PMF.pure (A input))
  else
    PMF.pure false

/-- When `0 < P.w`, any adversary that recovers every seed `s < P.q` from its first three
truncated outputs wins `seedRecoveryGame P A` with probability `1`. -/
theorem succProbability_seedRecoveryGame_of_forall (P : LinearCongruential) [NeZero P.q]
    (hw : 0 < P.w) {A : ℕ × ℕ × ℕ → ℕ}
    (hrec : ∀ {s : ℕ}, s < P.q →
      A (s / P.w, P.next s / P.w, P.next (P.next s) / P.w) = s) :
    Game.succProbability (seedRecoveryGame P A) = 1 := by
  have hgame : seedRecoveryGame P A = PMF.pure true := by
    simp only [seedRecoveryGame, hw, ↓reduceIte,
      Cslib.Probability.DistributionalSearchProblem.experiment_pure]
    exact (congrArg (PMF.map · (uniformOfFintype (Fin P.q)))
      (funext fun s => @decide_eq_true _ (Classical.propDecidable _) (hrec s.isLt))).trans
      (PMF.map_const _ _)
  simp [hgame, Game.succProbability]

/-- Degenerate `P.q ≤ P.w` boundary: every state below `P.q` outputs `0`, so every deterministic
adversary sees only `(0, 0, 0)` and recovers the uniform seed with probability at most
`(P.q : ℝ≥0)⁻¹`. -/
theorem succProbability_seedRecoveryGame_le_inv_of_le (P : LinearCongruential) [NeZero P.q]
    (hle : P.q ≤ P.w) (A : ℕ × ℕ × ℕ → ℕ) :
    Game.succProbability (seedRecoveryGame P A) ≤ (P.q : ℝ≥0)⁻¹ := by
  have hq : 0 < P.q := NeZero.pos P.q
  have hw : 0 < P.w := hq.trans_le hle
  have hnext (x : ℕ) : P.next x < P.q := Nat.mod_lt _ hq
  have hzero (s : Fin P.q) :
      (s.val / P.w, P.next s.val / P.w, P.next (P.next s.val) / P.w) = (0, 0, 0) := by
    rw [Nat.div_eq_of_lt (s.isLt.trans_le hle),
      Nat.div_eq_of_lt ((hnext _).trans_le hle),
      Nat.div_eq_of_lt ((hnext _).trans_le hle)]
  have hleSum : (seedRecoveryGame P A) true ≤ (P.q : ENNReal)⁻¹ := by
    simp only [seedRecoveryGame, hw, ↓reduceIte,
      Cslib.Probability.DistributionalSearchProblem.experiment_pure, hzero]
    rw [← PMF.bind_pure_comp]
    exact (uniformOfFintype_bind_pure_apply_true_le fun s₁ hs₁ s₂ hs₂ =>
      Fin.ext (by simp_all)).trans_eq (by simp)
  exact (ENNReal.toNNReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hq.ne'))
    hleSum).trans_eq (by simp)

end Cslib.Crypto.PRG.LinearCongruential
