/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Finite
public import CslibFrontier.Crypto.Computational.DamgardJurik
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security reductions and attacks for Damgård–Jurik encryption

This module equips fixed-modulus Damgård–Jurik encryption
(`CslibFrontier/Crypto/Computational/DamgardJurik.lean`, Damgård and Jurik, PKC 2001) with
pointwise distributional CPA-to-`s`-DCR advantage bounds and concrete trapdoor / IND-CCA2
malleability attacks:

* **Generalized `s`-DCR to IND-CPA reduction step**: `djCpaToSDcr` reduces Damgård–Jurik IND-CPA
  over `ZMod (n k ^ s k)` (`djCpaGame`) to the `n k ^ s k`-th composite residuosity problem modulo
  `n k ^ (s k + 1)` (`sDcrRealGame` vs. `sDcrRandomGame`), yielding the pointwise distributional
  advantage bound `djCpaAdvantage_le_sDcrAdvantage`.
* **Paillier `s = 1` bridge**: at `s k = 1`, `sDcrRealGame` and `sDcrRandomGame` match
  `dcrRealExperiment` and `dcrRandomExperiment` from
  `CslibFrontier/Crypto/Computational/CompositeResiduosity/Finite.lean`
  (`djCpaAdvantage_one_le_dcrAdvantage`).
* **Totient-trapdoor `s`-DCR break**: given a trapdoor `d k` satisfying `n.totient ∣ d` and
  `Nat.Coprime d n`, `totientSDcrDistinguisher` achieves concrete distinguishing advantage at least
  `(1 : ℝ≥0) - (n k ^ s k : ℝ≥0)⁻¹` (`one_sub_inv_le_advantage_sDcr_totient`), showing that `s`-DCR
  cannot be proved unconditionally without hiding the totient.
* **1-query IND-CCA2 (post-challenge decryption query) malleability break**:
  `djMalleabilityAdversary` multiplies the challenge by `enc 1 1`, queries the decryption oracle
  once (`DjCcaQueryWithin`), and tests whether the decrypted answer equals `2` in
  `ZMod (n k ^ s k)`, breaking `djCcaGame` with exact advantage `1`
  (`advantage_djCca_malleability_eq_one`).

## Scope and honest security caveats

* `djCpaAdvantage_le_sDcrAdvantage` and `djCpaAdvantage_one_le_dcrAdvantage` are fixed-modulus
  pointwise distributional steps (like `paillierCPAAdvantage_le_dcrAdvantage` in
  `CslibFrontier/Crypto/Computational/Paillier/Finite.lean`), not asymptotic IND-CPA security
  theorems: they make no hardness assumption and prove no uniform machine-time bounds or `IsPPT`
  certificates for `djCpaToSDcr`. The certified word-level scheme, uniform strict-PPT reductions
  (`sdcrDistinguisher`, `sdcrToDcr`), and asymptotic IND-CPA security step under `DCR` are in
  `CslibFrontier/Crypto/Computational/DamgardJurik/Security.lean`.
* Moduli `(n k, s k, d k)` are deterministic parameter sequences indexed by `k : ℕ`, matching the
  fixed-modulus interface of `DamgardJurik.lean`; whenever `n k ^ s k ≥ 2` and a trapdoor `d k`
  satisfies `(n k).totient ∣ d k` and `(d k).Coprime (n k)` (which requires
  `Nat.Coprime (n k).totient (n k)`), hardcoded totient distinguishers achieve advantage at least
  `1 - (n k ^ s k)⁻¹ ≥ 1 / 2`.
* `DjCcaQueryWithin` bounds oracle query count only (with no runtime or computability restriction),
  so by itself it admits `0`-query trapdoor or unbounded solvers; `djMalleabilityAdversary` is an
  explicit trapdoor-free `1`-query adversary (`djMalleabilityAdversary_isQueryBounded`).

## Main definitions

* `Cslib.Crypto.DamgardJurik.DjCpaChoice`: challenge plaintext pair and saved adversary state.
* `Cslib.Crypto.DamgardJurik.DjCpaAdversary`: two-stage Damgård–Jurik CPA adversary.
* `Cslib.Crypto.DamgardJurik.djEncProb`: probabilistic Damgård–Jurik encryption drawing uniform
  randomness in `(ZMod (n ^ (s + 1)))ˣ`.
* `Cslib.Crypto.DamgardJurik.djCpaGame`: concrete Damgård–Jurik IND-CPA game.
* `Cslib.Crypto.DamgardJurik.sDcrRealGame`, `Cslib.Crypto.DamgardJurik.sDcrRandomGame`:
  generalized `s`-DCR real and random games modulo `n k ^ (s k + 1)`.
* `Cslib.Crypto.DamgardJurik.djCpaToSDcr`: CPA-to-`s`-DCR distinguisher reduction.
* `Cslib.Crypto.DamgardJurik.totientSDcrDistinguisher`: trapdoor `s`-DCR distinguisher testing
  `y ^ d k = 1`.
* `Cslib.Crypto.DamgardJurik.DjDecOracleSpec`, `Cslib.Crypto.DamgardJurik.DjCcaAdversary`,
  `Cslib.Crypto.DamgardJurik.DjCcaQueryWithin`, `Cslib.Crypto.DamgardJurik.djDecOracle`,
  `Cslib.Crypto.DamgardJurik.djCcaGame`, `Cslib.Crypto.DamgardJurik.djMalleabilityAdversary`:
  concrete IND-CCA2 oracle game, query-budget predicate, and `1`-query malleability adversary.

## Main results

* `Cslib.Crypto.DamgardJurik.eval_sDcrRealGame_djCpaToSDcr`: real `s`-DCR world of `djCpaToSDcr`
  equals `djCpaGame`.
* `Cslib.Crypto.DamgardJurik.eval_sDcrRandomGame_djCpaToSDcr`: random `s`-DCR world of
  `djCpaToSDcr` is independent of the challenge bit.
* `Cslib.Crypto.DamgardJurik.djCpaAdvantage_le_sDcrAdvantage`: pointwise fixed-modulus
  CPA-to-`s`-DCR advantage step.
* `Cslib.Crypto.DamgardJurik.djCpaAdvantage_one_le_dcrAdvantage`: `s = 1` specialization against
  `dcrRealExperiment`/`dcrRandomExperiment`.
* `Cslib.Crypto.DamgardJurik.one_sub_inv_le_advantage_sDcr_totient`: concrete
  `(1 : ℝ≥0) - (n k ^ s k : ℝ≥0)⁻¹` `s`-DCR advantage lower bound for `totientSDcrDistinguisher`.
* `Cslib.Crypto.DamgardJurik.djMalleabilityAdversary_isQueryBounded`: `1`-query bound for
  `djMalleabilityAdversary`.
* `Cslib.Crypto.DamgardJurik.advantage_djCca_malleability_eq_one`: unconditional `1`-query IND-CCA2
  (post-challenge decryption query) malleability break with exact advantage `1`.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001.
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Two-stage IND-CPA game and generalized `s`-DCR reduction -/

/-- Challenge plaintext pair `(msg₀, msg₁)` and saved state returned by stage 1 of a Damgård–Jurik
IND-CPA or IND-CCA adversary. -/
structure DjCpaChoice (n s : ℕ → ℕ) (State : Type) (k : ℕ) : Type where
  /-- Left plaintext in `ZMod (n k ^ s k)`. -/
  msg₀ : ZMod (n k ^ s k)
  /-- Right plaintext in `ZMod (n k ^ s k)`. -/
  msg₁ : ZMod (n k ^ s k)
  /-- State passed from `choose` to `guess`. -/
  state : State

/-- Two-stage IND-CPA adversary against Damgård–Jurik encryption for parameter families `(n, s)`. -/
structure DjCpaAdversary (n s : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 selects challenge plaintexts and outputs a saved state. -/
  choose : (k : ℕ) → ProbComp (DjCpaChoice n s State k)
  /-- Stage 2 receives the saved state and challenge ciphertext and guesses the challenge bit. -/
  guess : (k : ℕ) → State → ZMod (n k ^ (s k + 1)) → ProbComp Bool

/-- Probabilistic Damgård–Jurik encryption drawing uniform randomness in `(ZMod (n ^ (s + 1)))ˣ`. -/
@[expose] noncomputable def djEncProb (n s : ℕ) [NeZero n] (m : ZMod (n ^ s)) :
    ProbComp (ZMod (n ^ (s + 1))) :=
  haveI : NeZero (n ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  do
    let r ← ProbComp.uniform (ZMod (n ^ (s + 1)))ˣ
    return enc m r

/-- Concrete Damgård–Jurik IND-CPA game with fixed challenge bit `b : Bool`. -/
@[expose] noncomputable def djCpaGame (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCpaAdversary n s State) (k : ℕ) : Game :=
  ProbComp.eval do
    let choice ← adv.choose k
    let c ← djEncProb (n k) (s k) (bif b then choice.msg₁ else choice.msg₀)
    adv.guess k choice.state c

/-- Generalized `s`-DCR real game at parameter `k`: gives the distinguisher `r ^ (n k ^ s k)` for a
uniform `r : (ZMod (n k ^ (s k + 1)))ˣ`. -/
@[expose] noncomputable def sDcrRealGame (n s : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (s k + 1)))ˣ → ProbComp Bool) (k : ℕ) : Game :=
  haveI : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  ProbComp.eval do
    let r ← ProbComp.uniform (ZMod (n k ^ (s k + 1)))ˣ
    dist k (r ^ (n k ^ s k))

/-- Generalized `s`-DCR random game at parameter `k`: gives the distinguisher a uniform unit
`y : (ZMod (n k ^ (s k + 1)))ˣ`. -/
@[expose] noncomputable def sDcrRandomGame (n s : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (s k + 1)))ˣ → ProbComp Bool) (k : ℕ) : Game :=
  haveI : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  ProbComp.eval do
    let y ← ProbComp.uniform (ZMod (n k ^ (s k + 1)))ˣ
    dist k y

/-- Fixed-modulus typed reduction mapping a Damgård–Jurik IND-CPA adversary `adv` and challenge
bit `b` to an `s`-DCR distinguisher modulo `n k ^ (s k + 1)` (certified at the word level via
`Cslib.Crypto.DamgardJurik.sdcrDistinguisher` in
`CslibFrontier/Crypto/Computational/DamgardJurik/Security.lean`). -/
@[expose] def djCpaToSDcr (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCpaAdversary n s State) (k : ℕ)
    (y : (ZMod (n k ^ (s k + 1)))ˣ) : ProbComp Bool := do
  let choice ← adv.choose k
  let m := bif b then choice.msg₁ else choice.msg₀
  let c : ZMod (n k ^ (s k + 1)) :=
    ((oneAddPowHom (n k) (s k) (.ofAdd m) * y : (ZMod (n k ^ (s k + 1)))ˣ) :
      ZMod (n k ^ (s k + 1)))
  adv.guess k choice.state c

private theorem val_oneAddPowHom_mul_pow {n s : ℕ} [NeZero n] (m : ZMod (n ^ s))
    (r : (ZMod (n ^ (s + 1)))ˣ) :
    ((oneAddPowHom n s (.ofAdd m) * r ^ (n ^ s) : (ZMod (n ^ (s + 1)))ˣ) : ZMod (n ^ (s + 1))) =
      enc m r := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, coe_oneAddPowHom, toAdd_ofAdd]
  rfl

/-- In the real `s`-DCR game, `djCpaToSDcr n s b adv` has the exact law of `djCpaGame n s b adv`. -/
theorem eval_sDcrRealGame_djCpaToSDcr (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCpaAdversary n s State) (k : ℕ) :
    sDcrRealGame n s (djCpaToSDcr n s b adv) k = djCpaGame n s b adv k := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  simp only [sDcrRealGame, djCpaGame, djEncProb, djCpaToSDcr, ProbComp.eval_bind,
    ProbComp.eval_uniform, bind_assoc, pure_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  refine congrArg _ (funext fun r => ?_)
  rw [val_oneAddPowHom_mul_pow]

/-- In the random `s`-DCR game, `djCpaToSDcr n s b adv` is independent of the challenge bit `b`. -/
theorem eval_sDcrRandomGame_djCpaToSDcr (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (adv : DjCpaAdversary n s State) (k : ℕ) :
    sDcrRandomGame n s (djCpaToSDcr n s false adv) k =
      sDcrRandomGame n s (djCpaToSDcr n s true adv) k := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  have uniform_eq : ∀ b : Bool,
      sDcrRandomGame n s (djCpaToSDcr n s b adv) k =
        (ProbComp.eval (adv.choose k)).bind fun choice =>
          (PMF.uniformOfFintype (ZMod (n k ^ (s k + 1)))ˣ).bind fun u =>
            ProbComp.eval (adv.guess k choice.state (u : ZMod (n k ^ (s k + 1)))) := by
    intro b
    simp only [sDcrRandomGame, djCpaToSDcr, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun choice => ?_)
    relabel_uniform
      (Equiv.mulLeft (oneAddPowHom (n k) (s k)
        (.ofAdd (bif b then choice.msg₁ else choice.msg₀))))
      with u
  rw [uniform_eq false, uniform_eq true]

/-- Fixed-modulus concrete CPA-to-`s`-DCR advantage bound (a pointwise distributional step, not
the cited IND-CPA security theorem; see `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_damgardJurik` in
`CslibFrontier/Crypto/Computational/DamgardJurik/Security.lean` for the asymptotic word-level
step under `DCR`): at deterministic `(n, s)` and `k`, the Damgård–Jurik IND-CPA advantage of
`adv` is at most the sum of the generalized `s`-DCR advantages of `djCpaToSDcr n s false adv` and
`djCpaToSDcr n s true adv`. -/
theorem djCpaAdvantage_le_sDcrAdvantage (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (adv : DjCpaAdversary n s State) (k : ℕ) :
    Game.advantage (djCpaGame n s false adv k) (djCpaGame n s true adv k) ≤
      Game.advantage (sDcrRealGame n s (djCpaToSDcr n s false adv) k)
        (sDcrRandomGame n s (djCpaToSDcr n s false adv) k) +
      Game.advantage (sDcrRealGame n s (djCpaToSDcr n s true adv) k)
        (sDcrRandomGame n s (djCpaToSDcr n s true adv) k) := by
  rw [← eval_sDcrRealGame_djCpaToSDcr n s false adv k,
    ← eval_sDcrRealGame_djCpaToSDcr n s true adv k, ← eval_sDcrRandomGame_djCpaToSDcr]
  game_trans [sDcrRandomGame n s (djCpaToSDcr n s false adv) k] using [le_rfl, le_rfl]

/-! ### `s = 1` bridge to `CompositeResiduosity.Finite` -/

/-- At `s = fun _ => 1`, `sDcrRealGame` evaluates `dcrRealExperiment` from
`CompositeResiduosity.Finite`. -/
@[simp] theorem eval_sDcrRealGame_one (n : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (1 + 1)))ˣ → ProbComp Bool) (k : ℕ) :
    sDcrRealGame n (fun _ => 1) dist k =
      ProbComp.eval (dcrRealExperiment (n k) (dist k)) := by
  have : NeZero (n k ^ 2) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  simp only [sDcrRealGame, dcrRealExperiment, pow_one, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- At `s = fun _ => 1`, `sDcrRandomGame` evaluates `dcrRandomExperiment` from
`CompositeResiduosity.Finite`. -/
@[simp] theorem eval_sDcrRandomGame_one (n : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (1 + 1)))ˣ → ProbComp Bool) (k : ℕ) :
    sDcrRandomGame n (fun _ => 1) dist k =
      ProbComp.eval (dcrRandomExperiment (n k) (dist k)) := by
  have : NeZero (n k ^ 2) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  simp only [sDcrRandomGame, dcrRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Fixed-modulus `s = 1` CPA-to-DCR advantage bound (a pointwise distributional step, not the
cited IND-CPA security theorem; see `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_damgardJurik` in
`CslibFrontier/Crypto/Computational/DamgardJurik/Security.lean`): specializes
`djCpaAdvantage_le_sDcrAdvantage` to `s = 1` against `dcrRealExperiment` and
`dcrRandomExperiment` from `CslibFrontier.Crypto.Computational.CompositeResiduosity.Finite`. -/
theorem djCpaAdvantage_one_le_dcrAdvantage (n : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (adv : DjCpaAdversary n (fun _ => 1) State) (k : ℕ) :
    Game.advantage (djCpaGame n (fun _ => 1) false adv k)
      (djCpaGame n (fun _ => 1) true adv k) ≤
      Game.advantage (ProbComp.eval (dcrRealExperiment (n k)
        (djCpaToSDcr n (fun _ => 1) false adv k)))
        (ProbComp.eval (dcrRandomExperiment (n k)
          (djCpaToSDcr n (fun _ => 1) false adv k))) +
      Game.advantage (ProbComp.eval (dcrRealExperiment (n k)
        (djCpaToSDcr n (fun _ => 1) true adv k)))
        (ProbComp.eval (dcrRandomExperiment (n k)
          (djCpaToSDcr n (fun _ => 1) true adv k))) := by
  simpa only [← eval_sDcrRealGame_one, ← eval_sDcrRandomGame_one] using
    djCpaAdvantage_le_sDcrAdvantage n (fun _ => 1) adv k

/-! ### Unconditional totient-trapdoor `s`-DCR distinguisher -/

/-- Trapdoor distinguisher for generalized `s`-DCR: given exponent `d k`, returns
`decide (y ^ d k = 1)`. -/
@[expose] def totientSDcrDistinguisher (n s d : ℕ → ℕ) (k : ℕ)
    (y : (ZMod (n k ^ (s k + 1)))ˣ) : ProbComp Bool :=
  pure (decide (y ^ d k = 1))

private theorem totient_pow_resid_eq_one {n s d : ℕ} [NeZero n] (hd : n.totient ∣ d)
    (r : (ZMod (n ^ (s + 1)))ˣ) :
    (r ^ (n ^ s)) ^ d = 1 := by
  obtain ⟨t, rfl⟩ := hd
  ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rw [pow_mul, pow_pow_totient_eq_one n r, one_pow]

private theorem card_pow_eq_one_mul_le {n s d : ℕ} [NeZero n] (hdn : d.Coprime n) :
    n ^ s * Fintype.card { y : (ZMod (n ^ (s + 1)))ˣ // y ^ d = 1 } ≤
      Fintype.card (ZMod (n ^ (s + 1)))ˣ := by
  have : NeZero (n ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  let φ : (ZMod (n ^ (s + 1)))ˣ →* (ZMod n)ˣ := ZMod.unitsMap (dvd_pow_self n s.succ_ne_zero)
  have hinj : Function.Injective fun y : { y : (ZMod (n ^ (s + 1)))ˣ // y ^ d = 1 } => φ y.val := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    let u : (ZMod (n ^ (s + 1)))ˣ := y₁ * y₂⁻¹
    have hmap : φ u = 1 := by simp only [u, map_mul, map_inv, heq, mul_inv_cancel]
    have hpow_ns : u ^ n ^ s = 1 := Units.ext <| by
      refine pow_pow_eq_one_of_dvd n (natCast_dvd_sub_one n ?_)
      have hval := congrArg Units.val hmap
      rwa [ZMod.unitsMap_val, Units.val_one, ← ZMod.castHom_apply] at hval
    have hpow_d : u ^ d = 1 := by simp only [u, mul_pow, inv_pow, hy₁, hy₂, inv_one, mul_one]
    have hgcd : orderOf u ∣ d.gcd (n ^ s) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_d) (orderOf_dvd_of_pow_eq_one hpow_ns)
    rw [(hdn.pow_right s).gcd_eq_one] at hgcd
    exact Subtype.ext (mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd)))
  have hcard : Fintype.card { y : (ZMod (n ^ (s + 1)))ˣ // y ^ d = 1 } ≤ n.totient :=
    (Fintype.card_le_of_injective _ hinj).trans_eq (ZMod.card_units_eq_totient n)
  calc n ^ s * Fintype.card { y : (ZMod (n ^ (s + 1)))ˣ // y ^ d = 1 }
      ≤ n ^ s * n.totient := Nat.mul_le_mul_left _ hcard
    _ = (n ^ (s + 1)).totient := (Cslib.ForMathlib.Nat.totient_pow_succ n s).symm
    _ = Fintype.card (ZMod (n ^ (s + 1)))ˣ := (ZMod.card_units_eq_totient _).symm

/-- **Unconditional totient-trapdoor `s`-DCR attack:** if `d k` is a multiple of `(n k).totient`
coprime to `n k`, then `totientSDcrDistinguisher` achieves `s`-DCR distinguishing advantage at
least `(1 : ℝ≥0) - (n k ^ s k : ℝ≥0)⁻¹`. -/
theorem one_sub_inv_le_advantage_sDcr_totient (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k : ℕ}
    (hd : (n k).totient ∣ d k) (hdn : (d k).Coprime (n k)) :
    (1 : ℝ≥0) - (n k ^ s k : ℝ≥0)⁻¹ ≤
      Game.advantage (sDcrRealGame n s (totientSDcrDistinguisher n s d) k)
        (sDcrRandomGame n s (totientSDcrDistinguisher n s d) k) := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  have hreal : sDcrRealGame n s (totientSDcrDistinguisher n s d) k = PMF.pure true :=
    Game.succProbability_eq_one_iff.mp <| Game.succProbability_eq_one_of_support fun b hb => by
      supp_cases hb [sDcrRealGame, totientSDcrDistinguisher] with ⟨r, rfl⟩
      exact decide_eq_true (totient_pow_resid_eq_one hd r)
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  have hns_pos : 0 < n k ^ s k := Nat.pos_of_ne_zero (pow_ne_zero (s k) (NeZero.ne (n k)))
  have hle :
      n k ^ s k * (Finset.univ.filter
        (fun y : (ZMod (n k ^ (s k + 1)))ˣ => y ^ d k = 1)).card ≤
        1 * Fintype.card (ZMod (n k ^ (s k + 1)))ˣ := by
    rw [← Fintype.card_subtype, one_mul]
    exact card_pow_eq_one_mul_le hdn
  rw [sDcrRandomGame]
  simp only [totientSDcrDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  rw [ENNReal.coe_inv (pow_ne_zero (s k) (Nat.cast_ne_zero.mpr (NeZero.ne (n k)))),
    ENNReal.coe_pow, ENNReal.coe_natCast, ← one_div]
  simpa only [decide_eq_true_eq, Nat.cast_one, Nat.cast_pow] using
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div hns_pos hle

/-! ### Unconditional `1`-query IND-CCA2 homomorphic malleability attack -/

/-- Decryption oracle interface for Damgård–Jurik IND-CCA2: takes a ciphertext in
`ZMod (n ^ (s + 1))` and returns `Option (ZMod (n ^ s))` (`none` when forbidden). -/
abbrev DjDecOracleSpec (n s : ℕ) : ZMod (n ^ (s + 1)) → Type :=
  fun _ => Option (ZMod (n ^ s))

/-- Two-stage adaptive IND-CCA2 adversary with access to `DjDecOracleSpec`. -/
structure DjCcaAdversary (n s : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 chooses challenge plaintexts and saved state using `DjDecOracleSpec`. -/
  choose : (k : ℕ) → ProbOracleComp (DjDecOracleSpec (n k) (s k)) (DjCpaChoice n s State k)
  /-- Stage 2 outputs a bit guess given state, challenge ciphertext, and `DjDecOracleSpec`. -/
  guess : (k : ℕ) → State → ZMod (n k ^ (s k + 1)) →
    ProbOracleComp (DjDecOracleSpec (n k) (s k)) Bool

/-- Query budget predicate for Damgård–Jurik IND-CCA2 adversaries: at parameter `k`, both stages
make at most `q` decryption oracle queries on every execution path. This bounds oracle query
counts only (with no runtime or computability restriction), so by itself it admits `0`-query
trapdoor or unbounded solvers. -/
@[expose] def DjCcaQueryWithin (n s : ℕ → ℕ) {State : Type} (k q : ℕ)
    (adv : DjCcaAdversary n s State) : Prop :=
  (adv.choose k).IsQueryBounded q ∧ ∀ st c, (adv.guess k st c).IsQueryBounded q

/-- Stateful Damgård–Jurik decryption oracle returning `none` if `c` equals the forbidden
`challenge` ciphertext and `some (dec d c)` otherwise. -/
@[expose] noncomputable def djDecOracle {n s : ℕ} (d : ℕ)
    (challenge : Option (ZMod (n ^ (s + 1))))
    (c : ZMod (n ^ (s + 1))) (st : Unit) : PMF (Option (ZMod (n ^ s)) × Unit) :=
  PMF.pure (if challenge = some c then none else some (dec (n := n) (s := s) d c), st)

/-- Concrete Damgård–Jurik IND-CCA2 game with fixed challenge bit `b : Bool`. -/
@[expose] noncomputable def djCcaGame (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCcaAdversary n s State) (k : ℕ) : Game :=
  (ProbOracleComp.runWith (djDecOracle (d k) none) (adv.choose k) ()).bind fun ⟨choice, _⟩ =>
    (ProbComp.eval (djEncProb (n k) (s k) (bif b then choice.msg₁ else choice.msg₀))).bind
      fun cStar =>
        (ProbOracleComp.runWith (djDecOracle (d k) (some cStar))
          (adv.guess k choice.state cStar) ()).map Prod.fst

/-- Canonical `1`-query IND-CCA2 (post-challenge decryption query) malleability adversary for
Damgård–Jurik: chooses plaintexts `0` and `1`, queries the decryption oracle on `cStar * enc 1 1`,
and checks whether it decrypts to `2` in `ZMod (n k ^ s k)`. -/
@[expose] def djMalleabilityAdversary (n s : ℕ → ℕ) : DjCcaAdversary n s Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess k _ cStar := do
    let m? ← ProbOracleComp.query (spec := DjDecOracleSpec (n k) (s k))
      (cStar * enc (n := n k) (s := s k) 1 1)
    return decide (m? = some (2 : ZMod (n k ^ s k)))

/-- `djMalleabilityAdversary` satisfies `DjCcaQueryWithin n s k q` for every `1 ≤ q`. -/
theorem djMalleabilityAdversary_isQueryBounded (n s : ℕ → ℕ) {k q : ℕ} (hq : 1 ≤ q) :
    DjCcaQueryWithin n s k q (djMalleabilityAdversary n s) :=
  ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le q), fun _ _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono hq⟩

/-- `djMalleabilityAdversary` achieves exact IND-CCA2 advantage `1` against Damgård–Jurik whenever
`1 < n k`, `0 < s k`, `s k < (n k).minFac`, `(n k).totient ∣ d k`, and `(d k).Coprime (n k)`. -/
theorem advantage_djCca_malleability_eq_one (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k : ℕ}
    (hn : 1 < n k) (hsPos : 0 < s k) (hs : s k < (n k).minFac) (hd : (n k).totient ∣ d k)
    (hdn : (d k).Coprime (n k)) :
    Game.advantage (djCcaGame n s d false (djMalleabilityAdversary n s) k)
      (djCcaGame n s d true (djMalleabilityAdversary n s) k) = 1 := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  have : Fact (1 < n k ^ s k) := ⟨one_lt_pow₀ hn (Nat.ne_of_gt hsPos)⟩
  suffices hbit : ∀ b : Bool, ∀ out ∈ (djCcaGame n s d b (djMalleabilityAdversary n s) k).support,
      out = b from Game.advantage_eq_one_of_support Bool.false_ne_true (hbit false) (hbit true)
  intro b out hout
  supp_cases hout [djCcaGame, djMalleabilityAdversary, djEncProb, djDecOracle,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] with
    ⟨_, ⟨r, rfl⟩, rfl⟩
  set m : ZMod (n k ^ s k) := bif b then 1 else 0
  have hne : some (enc m r) ≠ some (enc m r * enc (n := n k) (s := s k) 1 1) := fun h => by
    have hm := congrArg (dec (n := n k) (s := s k) (d k)) (Option.some.inj h)
    rw [dec_enc hn hs hd hdn, dec_mul hn hs hd hdn] at hm
    exact one_ne_zero (α := ZMod (n k ^ s k)) (by simpa using (congrArg (· - m) hm).symm)
  rw [ite_eq_right hne, dec_mul hn hs hd hdn]
  cases b
  · refine decide_eq_false fun h => one_ne_zero (α := ZMod (n k ^ s k)) ?_
    have hz := congrArg (· - 1) (Option.some.inj h)
    simpa only [m, Bool.cond_false, zero_add, sub_self,
      show (2 : ZMod (n k ^ s k)) - 1 = 1 by ring] using hz.symm
  · exact decide_eq_true (by simp [m, one_add_one_eq_two])

end Cslib.Crypto.DamgardJurik
