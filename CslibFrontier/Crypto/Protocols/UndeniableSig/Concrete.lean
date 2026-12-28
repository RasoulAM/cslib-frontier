/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UndeniableSig
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PRHL

/-!
# Confirmation soundness and challenge hiding for undeniable signatures

Game-level `Game.SuccWithin` confirmation soundness bounds and perfect (`ε = 0`)
`Game.IndistinguishableWithin` challenge hiding for the Chaum–van Antwerpen undeniable signature
protocol (`Cslib.Crypto.Protocols.UndeniableSig`; Chaum–van Antwerpen CRYPTO 1989, Chaum
CRYPTO 1990).

For prime-order groups `q n`, a cheating signer attempting to confirm a forgery
`z n ≠ sign (x n) (μ n • g n)` succeeds against any deterministic one-round strategy
(`D : G n → G n`) with probability at most `(q n : ℝ≥0)⁻¹` (`undeniableCheat_succWithin`), and
across `k n` parallel challenges against any non-adaptive deterministic strategy
`D : (Fin (k n) → G n) → Fin (k n) → G n` with probability at most `((q n : ℝ≥0)⁻¹) ^ (k n)`
(`undeniableParallelCheat_succWithin`), matched exactly by honest `sign` responses
(`undeniableParallelCheat_succProbability_honest`). When `z n = sign (x n) (μ n • g n)`, honest
`sign` succeeds with probability `1` for any nonzero modulus `q n`
(`not_undeniableCheat_succWithin_honest`). For any nonzero modulus `q n`,
`undeniableChallenge_indistinguishableWithin` lifts `map_challenge` to a perfect (`ε = 0`)
adaptive game-level challenge-hiding indistinguishability between `undeniableChallengeRealGame` and
`undeniableChallengeSimGame`.

## Main definitions

* `Cslib.Crypto.Protocols.UndeniableSig.undeniableCheatGame`: deterministic one-round
  cheating-signer confirmation experiment against strategy `D n : G n → G n`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableParallelCheatGame`: `k n`-round parallel
  confirmation experiment against non-adaptive deterministic cheating strategy
  `D n : (Fin (k n) → G n) → Fin (k n) → G n`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallengeRealGame`,
  `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallengeSimGame`: adaptive challenge-hiding
  oracle games comparing `challenge (g n) (μ n • g n) a b` against uniform `b • g n`.

## Main results

* `Cslib.Crypto.Protocols.UndeniableSig.undeniableCheat_succWithin`: one-round deterministic
  confirmation soundness bounded by `(q n : ℝ≥0)⁻¹` over arbitrary `{Resource, Within}`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableParallelCheat_succWithin`: `k n`-round parallel
  confirmation soundness against non-adaptive deterministic strategies bounded by
  `((q n : ℝ≥0)⁻¹) ^ (k n)`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableParallelCheat_succProbability_honest`: tightness
  witness showing honest `sign` responses match a forgery with exact probability
  `((q n : ℝ≥0)⁻¹) ^ (k n)`.
* `Cslib.Crypto.Protocols.UndeniableSig.not_undeniableCheat_succWithin_honest`: necessity of the
  forgery hypothesis `z n ≠ sign (x n) (μ n • g n)`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallenge_indistinguishableWithin`: perfect
  (`ε = 0`) game-level adaptive challenge-hiding lift of `map_challenge`.
-/

public section

namespace Cslib.Crypto.Protocols.UndeniableSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section Soundness

variable {q : ℕ → ℕ} [∀ n, NeZero (q n)] {G : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
  (g : ∀ n, G n) (μ x : ∀ n, ZMod (q n)) (z : ∀ n, G n)

/-- Deterministic one-round Chaum–van Antwerpen challenge-response experiment: the verifier
samples uniform `a, b : ZMod (q n)` and accepts if signer strategy `D n` outputs
`challenge (x n • g n) (z n) a b` on input `challenge (g n) (μ n • g n) a b`. -/
@[expose] noncomputable def undeniableCheatGame (D : ∀ n, G n → G n) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).map fun b =>
      decide (D n (challenge (g n) (μ n • g n) a b) = challenge (x n • g n) (z n) a b)

/-- Necessity of the forgery hypothesis: when `z n = sign (x n) (μ n • g n)` (an honest signature,
not a forgery), `sign (x n)` succeeds with probability `1`, refuting any `SuccWithin` bound
strictly below `1`. -/
theorem not_undeniableCheat_succWithin_honest {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, G n → G n) → Prop)
    (r : Resource) (n : ℕ) (hadm : Within n r (fun k => sign (x k)))
    {ε : ℕ → Resource → ℝ≥0} (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (undeniableCheatGame g μ x (fun k => sign (x k) (μ k • g k))) Within ε := by
  intro hsucc
  have hbound := hsucc n r (fun k => sign (x k)) hadm
  have htrue : undeniableCheatGame g μ x (fun k => sign (x k) (μ k • g k))
      (fun k => sign (x k)) n true = 1 := by
    have heq (a b : ZMod (q n)) :
        sign (x n) (challenge (g n) (μ n • g n) a b) =
          challenge (x n • g n) (sign (x n) (μ n • g n)) a b := by
      simp only [sign, challenge]
      module
    simp [undeniableCheatGame, heq, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr (NeZero.ne (q n))) (ENNReal.natCast_ne_top (q n))]
  have h1 : (1 : ℝ≥0) ≤ ε n r := by
    simpa [Game.succProbability, htrue] using hbound
  exact hlt.not_ge h1

/-- `k n`-round parallel confirmation experiment against a non-adaptive deterministic cheating
signer strategy `D n : (Fin (k n) → G n) → Fin (k n) → G n` receiving `k n` independent
challenges `fun i => challenge (g n) (μ n • g n) (a i) (b i)`. -/
@[expose] noncomputable def undeniableParallelCheatGame (k : ℕ → ℕ)
    (D : ∀ n, (Fin (k n) → G n) → Fin (k n) → G n) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun b =>
      decide (D n (fun i => challenge (g n) (μ n • g n) (a i) (b i)) =
        fun i => challenge (x n • g n) (z n) (a i) (b i))

/-- Exactness of `undeniableParallelCheat_succWithin`: responding with honest `sign (x n)` on
every challenge matches a forgery `z n ≠ sign (x n) (μ n • g n)` with probability exactly
`((q n : ℝ≥0)⁻¹) ^ (k n)`. -/
theorem undeniableParallelCheat_succProbability_honest (k : ℕ → ℕ) {n : ℕ} [Fact (q n).Prime]
    (hz : z n ≠ sign (x n) (μ n • g n)) :
    Game.succProbability
        (undeniableParallelCheatGame g μ x z k (fun n cs i => sign (x n) (cs i)) n) =
      ((q n : ℝ≥0)⁻¹) ^ k n := by
  have heq :
      undeniableParallelCheatGame g μ x z k (fun n cs i => sign (x n) (cs i)) n true =
        ((q n : ℝ≥0∞)⁻¹) ^ k n := by
    rw [undeniableParallelCheatGame]
    rhl_swap left b to_front
    refine Probability.PMF.bind_apply_of_forall _ fun b => ?_
    simpa only [PMF.map, rhl_inline, funext_iff] using
      map_decide_forall_sign_challenge_eq (g n) (μ n • g n) (x n) hz (k n) b
  simp [Game.succProbability, heq]

end Soundness

section SoundnessPrime

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {G : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
  (g : ∀ n, G n) (μ x : ∀ n, ZMod (q n)) (z : ∀ n, G n)

/-- **One-round confirmation soundness**: for any forgery `z n ≠ sign (x n) (μ n • g n)`, every
deterministic signer strategy succeeds with probability at most `(q n : ℝ≥0)⁻¹`, under arbitrary
`{Resource, Within}`. -/
theorem undeniableCheat_succWithin {Resource : Type*}
    (hz : ∀ n, z n ≠ sign (x n) (μ n • g n))
    (Within : ℕ → Resource → (∀ n, G n → G n) → Prop) :
    Game.SuccWithin (undeniableCheatGame g μ x z) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ D _
  have hle : undeniableCheatGame g μ x z D n true ≤ (q n : ℝ≥0∞)⁻¹ := by
    have hpmf := bind_decide_challenge_pmf_le (g n) (μ n) (x n) (hz n)
      fun c => PMF.pure (some (D n c))
    simpa [undeniableCheatGame, ← PMF.bind_pure_comp] using hpmf
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **`k`-round parallel confirmation soundness**: for any forgery `z n ≠ sign (x n) (μ n • g n)`,
every non-adaptive deterministic cheating strategy `D n : (Fin (k n) → G n) → Fin (k n) → G n`
succeeds across `k n` rounds with probability at most `((q n : ℝ≥0)⁻¹) ^ (k n)`, under arbitrary
`{Resource, Within}`. -/
theorem undeniableParallelCheat_succWithin {Resource : Type*} (k : ℕ → ℕ)
    (hz : ∀ n, z n ≠ sign (x n) (μ n • g n))
    (Within : ℕ → Resource → (∀ n, (Fin (k n) → G n) → Fin (k n) → G n) → Prop) :
    Game.SuccWithin (undeniableParallelCheatGame g μ x z k) Within
      (fun n _ => ((q n : ℝ≥0)⁻¹) ^ k n) := by
  intro n _ D _
  have hle := bind_map_decide_parallel_challenge_le (g n) (μ n) (x n) (hz n) (k n) (D n)
  ennreal_to_nnreal [Game.succProbability, undeniableParallelCheatGame] using hle

end SoundnessPrime

section ChallengeHiding

variable {q : ℕ → ℕ} [∀ n, NeZero (q n)] {G : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  (g : ∀ n, G n) (μ : ∀ n, ZMod (q n))

/-- Adaptive challenge-hiding real oracle: given verifier mask `a : ZMod (q n)`, samples uniform
`b` and returns `challenge (g n) (μ n • g n) a b`. -/
@[expose] noncomputable def undeniableChallengeRealGame
    (A : ∀ n, ProbOracleComp (fun _ : ZMod (q n) => G n) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun a => (PMF.uniformOfFintype (ZMod (q n))).map fun b => challenge (g n) (μ n • g n) a b)
    (A n)

/-- Adaptive challenge-hiding simulated oracle: ignores `a` and returns uniform `b • g n`. -/
@[expose] noncomputable def undeniableChallengeSimGame
    (A : ∀ n, ProbOracleComp (fun _ : ZMod (q n) => G n) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun _ => (PMF.uniformOfFintype (ZMod (q n))).map fun b => b • g n)
    (A n)

/-- **Perfect (`ε = 0`) game-level adaptive challenge hiding**: lift of `map_challenge` showing
`undeniableChallengeRealGame` and `undeniableChallengeSimGame` are indistinguishable with
advantage `0` under arbitrary `{Resource, Within}`. -/
theorem undeniableChallenge_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, ProbOracleComp (fun _ : ZMod (q n) => G n) Bool) → Prop) :
    Game.IndistinguishableWithin
      (undeniableChallengeRealGame g μ)
      (undeniableChallengeSimGame g)
      Within (fun _ _ => 0) := by
  have heq : undeniableChallengeRealGame g μ = undeniableChallengeSimGame g := by
    funext A n
    have horacle :
        (fun a : ZMod (q n) =>
          (PMF.uniformOfFintype (ZMod (q n))).map fun b => challenge (g n) (μ n • g n) a b) =
          fun _ => (PMF.uniformOfFintype (ZMod (q n))).map fun b => b • g n :=
      funext fun a => map_challenge (g n) (μ n) a
    simp [undeniableChallengeRealGame, undeniableChallengeSimGame, horacle]
  intro n _ A _
  simp [heq]

end ChallengeHiding

end Cslib.Crypto.Protocols.UndeniableSig
