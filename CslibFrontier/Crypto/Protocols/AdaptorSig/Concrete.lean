/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AdaptorSig
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security bounds and attacks for Schnorr adaptor signatures

This module connects `Cslib.Crypto.Protocols.AdaptorSig` to `Game.IndistinguishableWithin`:

1. **Multi-session `Q`-query marginal unlinkability (`adaptMultiGame_indistinguishableWithin`):**
   against any adaptive `ProbOracleComp` distinguisher making at most `Q` oracle calls `(m, t)`
   (`Game.WithinQueries`), an oracle returning adapted signatures
   `adapt g (preSign g H sk m (t • g) r) t` with `δ₁ n`-close nonces `ν₁ n` is indistinguishable
   from a fresh standard-Schnorr oracle with `δ₂ n`-close nonces `ν₂ n` within advantage
   `(Q : ℝ≥0) * (δ₁ n + δ₂ n)`. Under exact uniform nonces, the two oracles are identical
   and give zero distinguishing error against any predicate `Within`
   (`adaptMultiGame_uniform_indistinguishableWithin`).
2. **Asymptotic bridge (`adaptMultiGame_indistinguishable`):** when `δ₁` and `δ₂` are negligible,
   the multi-session concrete bound yields `Game.Indistinguishable` against all adversaries with a
   polynomially bounded query schedule.
3. **Joint `(ps, sig)` witness leakage (`advantage_jointPreAndAdaptGame_distinguisher`):** in sharp
   contrast to marginal signature unlinkability, observing a single pre-signature together with its
   adapted signature deterministically reveals `t = extract ps sig`, allowing
   `jointExtractDistinguisher` to distinguish any `t₀ ≠ t₁` with exact `Game.advantage = 1` for
   every nonce distribution.

## Main definitions

* `Cslib.Crypto.Protocols.AdaptorSig.AdaptorQuerySpec`,
  `Cslib.Crypto.Protocols.AdaptorSig.adaptQueryOracle`,
  `Cslib.Crypto.Protocols.AdaptorSig.schnorrQueryOracle`,
  `Cslib.Crypto.Protocols.AdaptorSig.adaptMultiGame`,
  `Cslib.Crypto.Protocols.AdaptorSig.schnorrMultiGame`: oracle query specification, reply laws,
  and multi-session distinguishing games for adapted vs. standard Schnorr signatures.
* `Cslib.Crypto.Protocols.AdaptorSig.jointPreAndAdaptGame`,
  `Cslib.Crypto.Protocols.AdaptorSig.jointExtractDistinguisher`: joint `(ps, sig)` witness-leakage
  experiment and deterministic distinguisher.

## Main results

* `Cslib.Crypto.Protocols.AdaptorSig.closeTo_adaptWithNonce_schnorrWithNonce`: single-sample
  closeness between adapted and standard Schnorr signatures under biased nonces.
* `Cslib.Crypto.Protocols.AdaptorSig.adaptMultiGame_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.AdaptorSig.adaptMultiGame_uniform_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.AdaptorSig.adaptMultiGame_indistinguishable`: concrete `Q`-query and
  asymptotic marginal unlinkability.
* `Cslib.Crypto.Protocols.AdaptorSig.advantage_jointPreAndAdaptGame_distinguisher`: exact
  `advantage = 1` distinguishing attack on joint `(ps, sig)` observations.
-/

public section

namespace Cslib.Crypto.Protocols.AdaptorSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section MultiSessionUnlinkability

/-- Query signature `(m, t) ↦ SchnorrSig G q` for multi-session adaptor-signature unlinkability. -/
abbrev AdaptorQuerySpec (G M : Type) (q : ℕ) : OracleSpec (M × ZMod q) :=
  fun _ => SchnorrSig G q

section Closeness

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single-sample statistical closeness between adapted signatures under `ν₁` and fresh standard
Schnorr signatures under `ν₂`, mediated by `preSignAdaptProb_eq_schnorrSignProb`. -/
theorem closeTo_adaptWithNonce_schnorrWithNonce [NeZero q] (ν₁ ν₂ : PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (m : M) (t : ZMod q) {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : CloseTo ν₁ (PMF.uniformOfFintype (ZMod q)) δ₁)
    (h₂ : CloseTo ν₂ (PMF.uniformOfFintype (ZMod q)) δ₂) :
    CloseTo (ν₁.map fun r => adapt g (preSign g H sk m (t • g) r) t)
      (ν₂.map (schnorrSign g H sk m)) (δ₁ + δ₂) := by
  have ha : CloseTo (ν₁.map fun r => adapt g (preSign g H sk m (t • g) r) t)
      (preSignAdaptProb g H sk m t) δ₁ :=
    h₁.map fun r => adapt g (preSign g H sk m (t • g) r) t
  have hs : CloseTo (schnorrSignProb g H sk m) (ν₂.map (schnorrSign g H sk m)) δ₂ :=
    (h₂.map (schnorrSign g H sk m)).symm
  rw [preSignAdaptProb_eq_schnorrSignProb] at ha
  exact ha.trans hs

end Closeness

section Games

variable {q : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Oracle reply law returning adapted signatures `adapt g (preSign g H sk m (t • g) r) t`
with nonce `r` sampled from `ν n`. -/
@[expose] noncomputable def adaptQueryOracle (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (n : ℕ) :
    (M × ZMod q) → PMF (SchnorrSig G q) :=
  fun req => (ν n).map fun r => adapt g (preSign g H sk req.fst (req.snd • g) r) req.snd

/-- Oracle reply law returning fresh standard Schnorr signatures `schnorrSign g H sk m r`
with nonce `r` sampled from `ν n`. -/
@[expose] noncomputable def schnorrQueryOracle (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (n : ℕ) :
    (M × ZMod q) → PMF (SchnorrSig G q) :=
  fun req => (ν n).map fun r => schnorrSign g H sk req.fst r

/-- Adaptive multi-session game interacting with `adaptQueryOracle`. -/
@[expose] noncomputable def adaptMultiGame (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q)
    (adversary : ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec G M q) Bool) (n : ℕ) : Game :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (adaptQueryOracle ν g H sk n)) (adversary n [])

/-- Adaptive multi-session game interacting with `schnorrQueryOracle`. -/
@[expose] noncomputable def schnorrMultiGame (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q)
    (adversary : ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec G M q) Bool) (n : ℕ) : Game :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (schnorrQueryOracle ν g H sk n)) (adversary n [])

/-- **Concrete `Q`-query marginal unlinkability:** every adaptive `ProbOracleComp` adversary making
at most `Q` queries (`Game.WithinQueries`) has distinguishing advantage at most `Q * (δ₁ n + δ₂ n)`
between adapted signatures (with `δ₁`-close nonces) and fresh Schnorr signatures (with `δ₂`-close
nonces). -/
theorem adaptMultiGame_indistinguishableWithin [NeZero q] (ν₁ ν₂ : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (δ₁ δ₂ : ℕ → ℝ≥0)
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞))
    (h₂ : ∀ n, CloseTo (ν₂ n) (PMF.uniformOfFintype (ZMod q)) (δ₂ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin (adaptMultiGame ν₁ g H sk) (schnorrMultiGame ν₂ g H sk)
      Game.WithinQueries (fun n Q => (Q : ℝ≥0) * (δ₁ n + δ₂ n)) := by
  intro n Q adversary hQ
  refine Game.closeTo_iff_advantage_le.mp ?_
  simpa only [adaptMultiGame, schnorrMultiGame, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_add] using
    (ProbOracleComp.LipschitzAt.of_isQueryBounded hQ (adaptQueryOracle ν₁ g H sk n))
      (schnorrQueryOracle ν₂ g H sk n) ((δ₁ n + δ₂ n : ℝ≥0) : ℝ≥0∞) fun req =>
        by
          simpa only [adaptQueryOracle, schnorrQueryOracle, ENNReal.coe_add] using
            closeTo_adaptWithNonce_schnorrWithNonce (ν₁ n) (ν₂ n) g H sk req.fst req.snd
              (h₁ n) (h₂ n)

/-- With exact uniform nonces, `adaptQueryOracle` and `schnorrQueryOracle` coincide pointwise,
yielding zero concrete distinguishing error over any predicate `Within`. -/
theorem adaptMultiGame_uniform_indistinguishableWithin [NeZero q] (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec G M q) Bool) → Prop) :
    Game.IndistinguishableWithin
      (adaptMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g H sk)
      (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g H sk)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  have heq : adaptQueryOracle (fun _ => PMF.uniformOfFintype (ZMod q)) g H sk n =
      schnorrQueryOracle (fun _ => PMF.uniformOfFintype (ZMod q)) g H sk n :=
    funext fun req => preSignAdaptProb_eq_schnorrSignProb g H sk req.fst req.snd
  simp [adaptMultiGame, schnorrMultiGame, heq]

/-- **Asymptotic multi-session unlinkability bridge:** when the nonce statistical errors `δ₁` and
`δ₂` are negligible, every polynomially query-bounded `ProbOracleComp` distinguisher has negligible
advantage. -/
theorem adaptMultiGame_indistinguishable [NeZero q] (ν₁ ν₂ : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (δ₁ δ₂ : ℕ → ℝ≥0)
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞))
    (h₂ : ∀ n, CloseTo (ν₂ n) (PMF.uniformOfFintype (ZMod q)) (δ₂ n : ℝ≥0∞))
    (hneg₁ : Negligible δ₁) (hneg₂ : Negligible δ₂) :
    Game.Indistinguishable (adaptMultiGame ν₁ g H sk) (schnorrMultiGame ν₂ g H sk)
      (fun adv => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, Game.WithinQueries n (Q n) adv) := by
  refine (adaptMultiGame_indistinguishableWithin ν₁ ν₂ g H sk δ₁ δ₂ h₁ h₂).indistinguishable
    PolynomiallyBounded (fun _ ⟨Q, hQ, hw⟩ => ⟨Q, hQ, Filter.Eventually.of_forall hw⟩)
    fun Q hQ => by negligible

end Games

end MultiSessionUnlinkability

section JointWitnessLeakage

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Joint `(ps, sig)` experiment giving the adversary both a pre-signature under `t • g` and its
adapted signature `adapt g ps t`, with nonce sampled from `ν n`. -/
@[expose] noncomputable def jointPreAndAdaptGame (g : G) (H : G → G → M → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) (m : M) (t : ZMod q)
    (adv : (PreSig G q × SchnorrSig G q) → PMF Bool) (n : ℕ) : Game :=
  (ν n).bind fun r =>
    let ps := preSign g H sk m (t • g) r
    adv (ps, adapt g ps t)

/-- Explicit witness-extraction distinguisher checking `extract ps sig = t₀`. -/
@[expose] noncomputable def jointExtractDistinguisher (t₀ : ZMod q) :
    (PreSig G q × SchnorrSig G q) → PMF Bool :=
  fun pair => PMF.pure (decide (extract pair.fst pair.snd = t₀))

/-- **Honest-game joint leakage attack (`advantage = 1`):** unlike marginal adapted signatures,
observing `(ps, adapt g ps t)` together lets `jointExtractDistinguisher t₀` distinguish `t₀ ≠ t₁`
with exact advantage `1` regardless of how `r` is distributed. -/
theorem advantage_jointPreAndAdaptGame_distinguisher (g : G) (H : G → G → M → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) (m : M) {t₀ t₁ : ZMod q} (hne : t₀ ≠ t₁) (n : ℕ) :
    Game.advantage (jointPreAndAdaptGame g H ν sk m t₀ (jointExtractDistinguisher t₀) n)
      (jointPreAndAdaptGame g H ν sk m t₁ (jointExtractDistinguisher t₀) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm ?_ ?_ <;>
    simp [jointPreAndAdaptGame, jointExtractDistinguisher, extract_adapt, hne.symm]

end JointWitnessLeakage

end Cslib.Crypto.Protocols.AdaptorSig
