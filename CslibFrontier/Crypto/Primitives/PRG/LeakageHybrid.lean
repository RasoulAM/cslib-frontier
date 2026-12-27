/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Replacing injected noise by the output of a seeded generator

A side-channel countermeasure injects noise into what an attacker observes. Suppose a statistical
argument bounds the success of an attack by `p(N)` when the noise over all `N` traces is a
uniformly random string `r`. A device that cannot afford that much true randomness draws `r` from
a pseudorandom generator `G`, seeded with `k` bits that are only `δ`-close to uniform (for example
the output of a conditioner). This module proves that the attack then succeeds with probability at
most `p(N) + Adv_G(t') + δ`, where `Adv_G(t')` is the generator's distinguishing advantage against
circuits with `t'` gates and `t'` is the attacker's size plus the cost of simulating the leakage.

The experiment (`leakageGame`) draws the noise `r`, a secret `s` and further independent coins
`c` (the rest of the device's randomness, for example its physical noise), and gives the attacker
the view `leak s c r`. The attacker succeeds when `win s` accepts its output. The view must be
**efficiently samplable given the noise**: for every fixed secret and coins, `leak s c` is
computed by a circuit with at most `cLeak` gates. The gate bounds on the leakage map and the
success check are needed only for secrets and coins in the support of their laws. The noise for
all `N` traces is one generator output, so a design that reseeds must bound the generator's
stretch `m` per seed.

The cost model is the library's concrete nonuniform one, as in
`Cslib.Crypto.GGM.secure_truthTableGenerator_booleanFamily`: deterministic tests computed by
De Morgan circuits with at most `t` gates (`Cslib.Crypto.PRG.IsCircuitTest`), and generator
security `G.Secure (IsCircuitTest t') ε` (`Cslib.Crypto.PRG.Generator.Secure`), so `Adv_G(t')` is
the bound `ε`. Attackers are circuits. A randomized attacker is covered by putting its coins in
`c` and letting `leak s c` copy them into the view. This is not free: every gate counts in this
model, constants included, so the leakage circuit must output the coins through constant gates,
and `cLeak` must pay for them. Two shared constant gates suffice for any number of coin bits
(`Cslib.Circuits.Boolean.wordConstCircuit`, of size two by
`Cslib.Circuits.Boolean.size_wordConstCircuit`), unless `leak s c` already computes both
constants.

## Main definitions

* `Cslib.Crypto.PRG.leakageGame`: the attack experiment for a given law of the noise string.

## Main results

* `Cslib.Crypto.PRG.advantage_leakageGame_map_le`: **the hybrid reduction**. With
  `r = G(seed)`, the success probability differs from the one with uniform noise by at most
  `Adv_G(t') + δ`, in both directions, with `t' = cLeak + t + cWin` for an attacker of `t` gates
  and a success check of `cWin` gates.
* `Cslib.Crypto.PRG.succProbability_leakageGame_map_le`: the one-sided form, success probability
  at most `p(N) + Adv_G(t') + δ`.
* `Cslib.Crypto.PRG.advantage_leakageGame_add_map_le`,
  `Cslib.Crypto.PRG.succProbability_leakageGame_add_map_le`: **the XOR combiner**. With
  `r = x + G(seed)` for any `x` independent of the seed (a physical source that is bypassed, or
  chosen by the attacker before the experiment), the same bounds hold, with `m` more gates in `t'`.

## Proof

The reduction fixes the secret and the coins and feeds its challenge string to the leakage
circuit, the attacker and the success check. Averaging over the secret and the coins, the
attacker's success with generator output and with uniform noise differ by at most `Adv_G(t')`.
Replacing the uniform seed by a seed at statistical distance `δ` changes the success probability
by at most `δ`, because the whole experiment is a randomized function of the seed. For the XOR
combiner, `x` joins the coins and the leakage circuit adds it to its input; `x + r` is uniform
when `r` is, so the hypothesis on uniform noise is unchanged.

This packaging of the standard hybrid argument is original to this library. It is the
hybrid-reduction item of milestone 4c of cslib-community/cslib-frontier#10769.
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability.PMF
open scoped NNReal

variable {Secret Coins Noise View Output : Type}

/-- The attack experiment with noise law `noise`: draw the noise `r`, then the secret `s` and the
coins `c`, independently; the attacker sees `leak s c r` and succeeds when `win s` accepts its
output. -/
@[expose] noncomputable def leakageGame (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → Noise → View) (attacker : View → Output)
    (win : Secret → Output → Bool) (noise : PMF Noise) : Game := do
  let r ← noise
  let s ← secret
  let c ← coins
  return win s (attacker (leak s c r))

section Generic

variable (secret : PMF Secret) (coins : PMF Coins) (leak : Secret → Coins → Noise → View)
  (attacker : View → Output) (win : Secret → Output → Bool)

/-- **Generator hop.** If every reduction obtained by fixing the secret and the coins (in their
supports) is admissible, generator output and uniform noise give success probabilities within
`Adv_G`. -/
private theorem advantage_leakageGame_le_of_secure {Seed : Type} [Fintype Seed] [Nonempty Seed]
    [Fintype Noise] [Nonempty Noise] (G : Generator Seed Noise)
    {Admissible : Adversary Noise → Prop} {ε : ℝ≥0} (hG : G.Secure Admissible ε)
    (hreduction : ∀ s ∈ secret.support, ∀ c ∈ coins.support,
      Admissible fun r => PMF.pure (win s (attacker (leak s c r)))) :
    Game.advantage (leakageGame secret coins leak attacker win G.outputDist)
      (leakageGame secret coins leak attacker win (uniformOfFintype Noise)) ≤ ε := by
  unfold leakageGame
  rhl_swap left r after c
  rhl_swap right r after c
  refine Game.advantage_bind_le_of_support _ _ _ fun s hs => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun c hc => ?_
  exact NNReal.coe_le_coe.mp (Generator.advantage_eq_game G _ ▸ hG _ (hreduction s hs c hc))

/-- **Seed hop.** The experiment is a randomized function of the seed, so replacing the uniform
seed by any seed law changes its success probability by at most their statistical distance. -/
private theorem abs_succProbability_leakageGame_map_sub_le {Seed : Type} [Fintype Seed]
    [Nonempty Seed] (G : Seed → Noise) (seed : PMF Seed) :
    |(Game.succProbability (leakageGame secret coins leak attacker win (seed.map G)) : ℝ) -
        Game.succProbability
          (leakageGame secret coins leak attacker win ((uniformOfFintype Seed).map G))| ≤
      dist seed (uniformOfFintype Seed) := by
  simp only [Game.coe_succProbability, leakageGame, monad_bind_eq_bind, PMF.bind_map]
  exact abs_bind_apply_toReal_sub_le_dist _ _ _ true

end Generic

variable {k m v o : ℕ}

/-- **The hybrid reduction for injected noise**, against circuits, as a two-sided bound. Draw the
noise string over all `N` traces from the generator `G`, on a seed at statistical distance at
most `δ` from uniform, instead of uniformly. Then the success probability of an attacker with
`t` gates moves by at most `Adv_G(t') + δ`, where `Adv_G(t')` bounds `G`'s advantage against
circuits with `t' = cLeak + t + cWin` gates: the attacker, the leakage map `leak s c` (at most
`cLeak` gates for every secret and coins in the support) and the success check `win s` (at most
`cWin` gates for every secret in the support). -/
theorem advantage_leakageGame_map_le (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → BitString v) (attacker : BitString v → BitString o)
    (win : Secret → BitString o → Bool) (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) {t cLeak cWin : ℕ} {δ : ℝ} {ε : ℝ≥0}
    (hattacker : complexity interpretation attacker ≤ t)
    (hleak : ∀ s ∈ secret.support, ∀ c ∈ coins.support,
      complexity interpretation (leak s c) ≤ cLeak)
    (hwin : ∀ s ∈ secret.support, complexity interpretation (single (win s)) ≤ cWin)
    (hG : G.Secure (IsCircuitTest (cLeak + t + cWin)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ) :
    (Game.advantage (leakageGame secret coins leak attacker win (seed.map G))
      (leakageGame secret coins leak attacker win (uniformOfFintype (BitString m))) : ℝ) ≤
      ε + δ := by
  have hreduction (s : Secret) (hs : s ∈ secret.support) (c : Coins) (hc : c ∈ coins.support) :
      IsCircuitTest (cLeak + t + cWin) fun r => PMF.pure (win s (attacker (leak s c r))) := by
    refine ⟨fun r => win s (attacker (leak s c r)), ?_, rfl⟩
    refine (complexity_comp_le (attacker ∘ leak s c) (single (win s))).trans ?_
    exact Nat.add_le_add ((complexity_comp_le (leak s c) attacker).trans
      (Nat.add_le_add (hleak s hs c hc) hattacker)) (hwin s hs)
  have hG' := advantage_leakageGame_le_of_secure secret coins leak attacker win G hG hreduction
  have hseed' := abs_succProbability_leakageGame_map_sub_le secret coins leak attacker win G seed
  rw [← NNReal.coe_le_coe, Game.coe_advantage] at hG'
  have hout : G.outputDist = (uniformOfFintype (BitString k)).map G := rfl
  rw [hout] at hG'
  rw [Game.coe_advantage]
  have htri := abs_sub_le
    (Game.succProbability (leakageGame secret coins leak attacker win (seed.map G)) : ℝ)
    (Game.succProbability (leakageGame secret coins leak attacker win
      ((uniformOfFintype (BitString k)).map G)))
    (Game.succProbability (leakageGame secret coins leak attacker win
      (uniformOfFintype (BitString m))))
  linarith

/-- **The hybrid reduction**, one-sided: if the attacker succeeds with probability at most `p(N)`
when the noise is uniform, it succeeds with probability at most `p(N) + Adv_G(t') + δ` when the
noise is `G(seed)`. -/
theorem succProbability_leakageGame_map_le (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → BitString v) (attacker : BitString v → BitString o)
    (win : Secret → BitString o → Bool) (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) {t cLeak cWin : ℕ} {p δ : ℝ} {ε : ℝ≥0}
    (hattacker : complexity interpretation attacker ≤ t)
    (hleak : ∀ s ∈ secret.support, ∀ c ∈ coins.support,
      complexity interpretation (leak s c) ≤ cLeak)
    (hwin : ∀ s ∈ secret.support, complexity interpretation (single (win s)) ≤ cWin)
    (hG : G.Secure (IsCircuitTest (cLeak + t + cWin)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ)
    (hideal : (Game.succProbability (leakageGame secret coins leak attacker win
      (uniformOfFintype (BitString m))) : ℝ) ≤ p) :
    (Game.succProbability (leakageGame secret coins leak attacker win (seed.map G)) : ℝ) ≤
      p + ε + δ := by
  have h := Game.coe_succProbability_le_add_of_advantage_le
    (advantage_leakageGame_map_le secret coins leak attacker win G seed hattacker hleak hwin hG
      hseed)
  linarith

/-- Adding an independent mask to the noise moves the mask into the coins and the leakage map. -/
private theorem leakageGame_add (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → View) (attacker : View → Output)
    (win : Secret → Output → Bool) (mask : PMF (BitString m)) (noise : PMF (BitString m)) :
    leakageGame secret coins leak attacker win (do
        let x ← mask
        let r ← noise
        return x + r) =
      leakageGame secret (do
          let c ← coins
          let x ← mask
          return (c, x))
        (fun s cx r => leak s cx.1 (cx.2 + r)) attacker win noise := by
  simp only [leakageGame, rhl_inline]
  rhl_swap left x after c

/-- **The XOR combiner**, as a two-sided bound. The hybrid reduction still holds when the noise
is `x + G(seed)` for a mask `x` drawn independently of the seed from any law `mask`: a physical
entropy source XORed onto the generator's output that is bypassed, stuck, or set by the attacker
before the experiment. The comparison is still with uniform noise, and `t'` grows by the `m` gates
that add a fixed mask. Only the generator's security is used, never the mask's entropy. -/
theorem advantage_leakageGame_add_map_le (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → BitString v) (attacker : BitString v → BitString o)
    (win : Secret → BitString o → Bool) (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) (mask : PMF (BitString m)) {t cLeak cWin : ℕ} {δ : ℝ}
    {ε : ℝ≥0} (hattacker : complexity interpretation attacker ≤ t)
    (hleak : ∀ s ∈ secret.support, ∀ c ∈ coins.support,
      complexity interpretation (leak s c) ≤ cLeak)
    (hwin : ∀ s ∈ secret.support, complexity interpretation (single (win s)) ≤ cWin)
    (hG : G.Secure (IsCircuitTest (m + cLeak + t + cWin)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ) :
    (Game.advantage (leakageGame secret coins leak attacker win (do
        let x ← mask
        let key ← seed
        return x + G key))
      (leakageGame secret coins leak attacker win (uniformOfFintype (BitString m))) : ℝ) ≤
      ε + δ := by
  have hnoise : (do
      let x ← mask
      let key ← seed
      return x + G key : PMF (BitString m)) = do
        let x ← mask
        let r ← seed.map G
        return x + r := by
    simp only [monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_map]
    rfl
  have huniform : (uniformOfFintype (BitString m)) = do
      let x ← mask
      let r ← uniformOfFintype (BitString m)
      return x + r := by
    simp only [monad_bind_eq_bind, monad_pure_eq_pure]
    have h (x : BitString m) : (uniformOfFintype (BitString m)).bind
        (fun r => PMF.pure (x + r)) = uniformOfFintype (BitString m) :=
      uniformOfFintype_map_equiv (Equiv.addLeft x)
    simp only [h, PMF.bind_const]
  rw [hnoise, leakageGame_add, huniform, leakageGame_add]
  refine advantage_leakageGame_map_le _ _ _ attacker win G seed hattacker
    (fun s hs cx hcx => ?_) hwin hG hseed
  supp_cases hcx with ⟨c, hc, x, -, rfl⟩
  exact (complexity_comp_le (fun r => x + r) (leak s c)).trans
    (Nat.add_le_add (complexity_add_left_le x) (hleak s hs c hc))

/-- **The XOR combiner**, one-sided: the bound `p(N) + Adv_G(t') + δ` of the hybrid reduction
holds for noise `x + G(seed)`, with `t' = m + cLeak + t + cWin`. -/
theorem succProbability_leakageGame_add_map_le (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → BitString v) (attacker : BitString v → BitString o)
    (win : Secret → BitString o → Bool) (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) (mask : PMF (BitString m)) {t cLeak cWin : ℕ} {p δ : ℝ}
    {ε : ℝ≥0} (hattacker : complexity interpretation attacker ≤ t)
    (hleak : ∀ s ∈ secret.support, ∀ c ∈ coins.support,
      complexity interpretation (leak s c) ≤ cLeak)
    (hwin : ∀ s ∈ secret.support, complexity interpretation (single (win s)) ≤ cWin)
    (hG : G.Secure (IsCircuitTest (m + cLeak + t + cWin)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ)
    (hideal : (Game.succProbability (leakageGame secret coins leak attacker win
      (uniformOfFintype (BitString m))) : ℝ) ≤ p) :
    (Game.succProbability (leakageGame secret coins leak attacker win (do
        let x ← mask
        let key ← seed
        return x + G key)) : ℝ) ≤ p + ε + δ := by
  have h := Game.coe_succProbability_le_add_of_advantage_le
    (advantage_leakageGame_add_map_le secret coins leak attacker win G seed mask hattacker hleak
      hwin hG hseed)
  linarith

end Cslib.Crypto.PRG
