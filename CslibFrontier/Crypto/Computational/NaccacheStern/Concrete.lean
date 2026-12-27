/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NaccacheStern
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security reductions and attacks for Naccache–Stern encryption

This module equips fixed-modulus Naccache–Stern encryption
(`CslibFrontier/Crypto/Computational/NaccacheStern.lean`, Naccache and Stern, CCS 1998) with
pointwise distributional CPA-to-`σ`-residuosity advantage bounds and concrete trapdoor / IND-CCA2
malleability attacks:

* **`σ`-residuosity to IND-CPA reduction step**: `nsCpaToSigmaRes` reduces Naccache–Stern IND-CPA
  over plaintexts `< msgModulus (s κ)` (`nsCpaGame`) to the higher composite residuosity problem
  modulo `p κ * q κ` (`nsSigmaResRealGame` vs. `nsSigmaResRandomGame`), yielding the pointwise
  distributional advantage bound `nsCpaAdvantage_le_sigmaResAdvantage`.
* **Full-totient `σ`-residuosity cofactor attack**: given `totientVal (p κ) (q κ)`,
  `cofactorDistinguisher` tests `y ^ (φ / σ) = 1` and achieves concrete `σ`-residuosity
  distinguishing advantage at least `(1 : ℝ≥0) - (msgModulus (s κ) : ℝ≥0)⁻¹`
  (`one_sub_inv_le_advantage_nsSigmaRes_cofactor`).
* **`1`-query IND-CCA2 (post-challenge decryption query) malleability attack**:
  `nsMalleabilityAdversary` multiplies the challenge ciphertext by `g κ`, queries the decryption
  oracle once (`NsCcaQueryWithin`), and tests whether it decrypts to `2 % msgModulus (s κ)`,
  breaking `nsCcaGame` with exact advantage `1` (`advantage_nsCca_malleability_eq_one`).

## Scope and honest security caveats

* `nsCpaAdvantage_le_sigmaResAdvantage` is a fixed-modulus pointwise distributional step (like
  `paillierCPAAdvantage_le_dcrAdvantage` in
  `CslibFrontier/Crypto/Computational/Paillier/Finite.lean`), not an asymptotic IND-CPA security
  theorem: it makes no `σ`-residuosity hardness assumption and proves no uniform machine-time
  bounds or `IsPPT` certificates for `nsCpaToSigmaRes`. The certified word-level scheme, uniform
  strict-PPT reduction `hrDistinguisher`, and asymptotic IND-CPA security step under
  `HigherResiduosityHard` are in `CslibFrontier/Crypto/Computational/NaccacheStern/Security.lean`.
* Moduli and public keys `(p κ, q κ, s κ, g κ)` are deterministic parameter sequences indexed by
  `κ : ℕ`, matching `NaccacheStern.lean`; under any valid key, hardcoded cofactor distinguishers
  achieve advantage at least `1 - (msgModulus (s κ))⁻¹ ≥ 1 / 2`.
* `NsCcaQueryWithin` bounds oracle query count only (with no runtime or computability restriction),
  so by itself it admits `0`-query trapdoor or unbounded solvers; `nsMalleabilityAdversary` is an
  explicit trapdoor-free `1`-query adversary (`nsMalleabilityAdversary_isQueryBounded`).

## Main definitions

* `Cslib.Crypto.NaccacheStern.NsCpaChoice`: challenge plaintext pair and saved adversary state.
* `Cslib.Crypto.NaccacheStern.NsCpaAdversary`: two-stage Naccache–Stern CPA adversary.
* `Cslib.Crypto.NaccacheStern.nsCpaGame`: concrete Naccache–Stern IND-CPA game enforcing
  `msg₀ < msgModulus (s κ) ∧ msg₁ < msgModulus (s κ)`.
* `Cslib.Crypto.NaccacheStern.nsSigmaResRealGame`,
  `Cslib.Crypto.NaccacheStern.nsSigmaResRandomGame`: `σ`-residuosity real and random games modulo
  `p κ * q κ`.
* `Cslib.Crypto.NaccacheStern.nsCpaToSigmaRes`: CPA-to-`σ`-residuosity distinguisher reduction.
* `Cslib.Crypto.NaccacheStern.cofactorDistinguisher`: `σ`-residuosity trapdoor distinguisher
  testing `y ^ (φ / σ) = 1`.
* `Cslib.Crypto.NaccacheStern.NsDecOracleSpec`, `Cslib.Crypto.NaccacheStern.NsCcaAdversary`,
  `Cslib.Crypto.NaccacheStern.NsCcaQueryWithin`, `Cslib.Crypto.NaccacheStern.nsDecOracle`,
  `Cslib.Crypto.NaccacheStern.nsCcaGame`, `Cslib.Crypto.NaccacheStern.nsMalleabilityAdversary`:
  concrete IND-CCA2 oracle game, query-budget predicate, and `1`-query malleability adversary.

## Main results

* `Cslib.Crypto.NaccacheStern.eval_nsSigmaResRealGame_nsCpaToSigmaRes`: real `σ`-residuosity
  world of `nsCpaToSigmaRes` equals `nsCpaGame`.
* `Cslib.Crypto.NaccacheStern.eval_nsSigmaResRandomGame_nsCpaToSigmaRes`: random `σ`-residuosity
  world of `nsCpaToSigmaRes` is independent of the challenge bit.
* `Cslib.Crypto.NaccacheStern.nsCpaAdvantage_le_sigmaResAdvantage`: pointwise fixed-modulus
  CPA-to-`σ`-residuosity advantage step.
* `Cslib.Crypto.NaccacheStern.one_sub_inv_le_advantage_nsSigmaRes_cofactor`: concrete
  `(1 : ℝ≥0) - (msgModulus (s κ) : ℝ≥0)⁻¹` advantage lower bound for `cofactorDistinguisher`.
* `Cslib.Crypto.NaccacheStern.nsMalleabilityAdversary_isQueryBounded`: `1`-query bound for
  `nsMalleabilityAdversary`.
* `Cslib.Crypto.NaccacheStern.advantage_nsCca_malleability_eq_one`: unconditional `1`-query IND-CCA2
  (post-challenge decryption query) malleability break with exact advantage `1`.

## References

* D. Naccache and J. Stern, *A New Public Key Cryptosystem Based on Higher Residues*, CCS 1998.
-/

public section

namespace Cslib.Crypto.NaccacheStern

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Two-stage IND-CPA game and `σ`-residuosity reduction -/

/-- Challenge plaintext pair `(msg₀, msg₁)` and saved state returned by stage 1 of a
Naccache–Stern IND-CPA or IND-CCA adversary. -/
structure NsCpaChoice (State : Type) : Type where
  /-- Left plaintext as a natural number (valid when `< msgModulus (s κ)`). -/
  msg₀ : ℕ
  /-- Right plaintext as a natural number (valid when `< msgModulus (s κ)`). -/
  msg₁ : ℕ
  /-- State passed from `choose` to `guess`. -/
  state : State

/-- Two-stage IND-CPA adversary against Naccache–Stern encryption for modulus families `(p, q)`. -/
structure NsCpaAdversary (p q : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 selects challenge plaintexts and outputs a saved state. -/
  choose : (κ : ℕ) → ProbComp (NsCpaChoice State)
  /-- Stage 2 receives the saved state and challenge ciphertext and guesses the challenge bit. -/
  guess : (κ : ℕ) → State → (ZMod (p κ * q κ))ˣ → ProbComp Bool

/-- Concrete Naccache–Stern IND-CPA game with fixed challenge bit `b : Bool`, returning `false`
when either chosen message is `≥ msgModulus (s κ)`. -/
@[expose] noncomputable def nsCpaGame (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) [∀ κ, NeZero (p κ * q κ)] {State : Type}
    (b : Bool) (adv : NsCpaAdversary p q State) (κ : ℕ) : Game :=
  ProbComp.eval do
    let choice ← adv.choose κ
    if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
      let c ← encProb (p κ) (q κ) (s κ) (g κ) (bif b then choice.msg₁ else choice.msg₀)
      adv.guess κ choice.state c
    else
      pure false

/-- Higher `σ`-residuosity real game at parameter `κ`: gives the distinguisher
`r ^ msgModulus (s κ)` for a uniform `r : (ZMod (p κ * q κ))ˣ`. -/
@[expose] noncomputable def nsSigmaResRealGame (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) [∀ κ, NeZero (p κ * q κ)]
    (dist : (κ : ℕ) → (ZMod (p κ * q κ))ˣ → ProbComp Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let r ← ProbComp.uniform (ZMod (p κ * q κ))ˣ
    dist κ (r ^ msgModulus (s κ))

/-- Higher `σ`-residuosity random game at parameter `κ`: gives the distinguisher a uniform unit
`y : (ZMod (p κ * q κ))ˣ`. -/
@[expose] noncomputable def nsSigmaResRandomGame (p q : ℕ → ℕ) [∀ κ, NeZero (p κ * q κ)]
    (dist : (κ : ℕ) → (ZMod (p κ * q κ))ˣ → ProbComp Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let y ← ProbComp.uniform (ZMod (p κ * q κ))ˣ
    dist κ y

/-- Fixed-modulus typed reduction mapping a Naccache–Stern IND-CPA adversary `adv` and challenge
bit `b` to a `σ`-residuosity distinguisher modulo `p κ * q κ` (certified at the word level via
`Cslib.Crypto.NaccacheStern.hrDistinguisher` in
`CslibFrontier/Crypto/Computational/NaccacheStern/Security.lean`). -/
@[expose] def nsCpaToSigmaRes (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) {State : Type}
    (b : Bool) (adv : NsCpaAdversary p q State) (κ : ℕ) (y : (ZMod (p κ * q κ))ˣ) :
    ProbComp Bool := do
  let choice ← adv.choose κ
  if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
    adv.guess κ choice.state (g κ ^ (bif b then choice.msg₁ else choice.msg₀) * y)
  else
    pure false

/-- In the real `σ`-residuosity game, `nsCpaToSigmaRes p q s g b adv` has the exact law of
`nsCpaGame p q s g b adv`. -/
theorem eval_nsSigmaResRealGame_nsCpaToSigmaRes (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {State : Type} (b : Bool) (adv : NsCpaAdversary p q State)
    (κ : ℕ) :
    nsSigmaResRealGame p q s (nsCpaToSigmaRes p q s g b adv) κ = nsCpaGame p q s g b adv κ := by
  simp only [nsSigmaResRealGame, nsCpaGame, nsCpaToSigmaRes, encProb, rerand,
    ProbComp.eval_bind, ProbComp.eval_uniform, bind_assoc, pure_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ)) = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- In the random `σ`-residuosity game, `nsCpaToSigmaRes p q s g b adv` is independent of the
challenge bit `b`. -/
theorem eval_nsSigmaResRandomGame_nsCpaToSigmaRes (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {State : Type} (adv : NsCpaAdversary p q State) (κ : ℕ) :
    nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g false adv) κ =
      nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g true adv) κ := by
  have uniform_eq : ∀ b : Bool,
      nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g b adv) κ =
        (ProbComp.eval (adv.choose κ)).bind fun choice =>
          if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
            (PMF.uniformOfFintype (ZMod (p κ * q κ))ˣ).bind fun u =>
              ProbComp.eval (adv.guess κ choice.state u)
          else
            PMF.pure false := by
    intro b
    simp only [nsSigmaResRandomGame, nsCpaToSigmaRes, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : (choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ)) = true
    · simp only [hv, ↓reduceIte]
      relabel_uniform (Equiv.mulLeft (g κ ^ (bif b then choice.msg₁ else choice.msg₀))) with u
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]
  rw [uniform_eq false, uniform_eq true]

/-- Fixed-modulus concrete CPA-to-`σ`-residuosity advantage bound (a pointwise distributional step,
not the cited IND-CPA security theorem; see
`Cslib.Crypto.NaccacheStern.HigherResiduosityHard.indcpaOn` in
`CslibFrontier/Crypto/Computational/NaccacheStern/Security.lean` for the asymptotic word-level
step under `HigherResiduosityHard`): at deterministic `(p, q, s, g)` and `κ`, the Naccache–Stern
IND-CPA advantage of `adv` is at most the sum of the `σ`-residuosity advantages of
`nsCpaToSigmaRes p q s g false adv` and `nsCpaToSigmaRes p q s g true adv`. -/
theorem nsCpaAdvantage_le_sigmaResAdvantage (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {State : Type} (adv : NsCpaAdversary p q State) (κ : ℕ) :
    Game.advantage (nsCpaGame p q s g false adv κ) (nsCpaGame p q s g true adv κ) ≤
      Game.advantage (nsSigmaResRealGame p q s (nsCpaToSigmaRes p q s g false adv) κ)
        (nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g false adv) κ) +
      Game.advantage (nsSigmaResRealGame p q s (nsCpaToSigmaRes p q s g true adv) κ)
        (nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g true adv) κ) := by
  rw [← eval_nsSigmaResRealGame_nsCpaToSigmaRes, ← eval_nsSigmaResRealGame_nsCpaToSigmaRes,
    ← eval_nsSigmaResRandomGame_nsCpaToSigmaRes]
  game_trans [nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g false adv) κ] using [le_rfl, le_rfl]

/-! ### Unconditional `σ`-residuosity cofactor trapdoor attack -/

/-- Trapdoor `σ`-residuosity distinguisher testing `y ^ (totientVal (p κ) (q κ) / msgModulus (s κ))
= 1`. -/
@[expose] def cofactorDistinguisher (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (κ : ℕ) (y : (ZMod (p κ * q κ))ˣ) : ProbComp Bool :=
  pure (decide (y ^ (totientVal (p κ) (q κ) / msgModulus (s κ)) = 1))

private theorem card_pow_cofactor_eq_one_mul_le {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (p * q))ˣ} (hkey : ValidKey p q k s g) :
    let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero hkey.p_prime.ne_zero hkey.q_prime.ne_zero⟩
    msgModulus s *
        Fintype.card { y : (ZMod (p * q))ˣ // y ^ (totientVal p q / msgModulus s) = 1 } ≤
      Fintype.card (ZMod (p * q))ˣ := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hkey.p_prime.ne_zero hkey.q_prime.ne_zero⟩
  let cof : ℕ := totientVal p q / msgModulus s
  let f : Fin (msgModulus s) × { y : (ZMod (p * q))ˣ // y ^ cof = 1 } → (ZMod (p * q))ˣ :=
    fun ⟨i, ⟨y, _⟩⟩ => g ^ (i : ℕ) * y
  have hf : Function.Injective f := by
    rintro ⟨i₁, ⟨y₁, hy₁⟩⟩ ⟨i₂, ⟨y₂, hy₂⟩⟩ heq
    have hpow : (g ^ cof) ^ (i₁ : ℕ) = (g ^ cof) ^ (i₂ : ℕ) := by
      calc (g ^ cof) ^ (i₁ : ℕ)
          = (g ^ (i₁ : ℕ)) ^ cof * y₁ ^ cof := by
              rw [← pow_mul, mul_comm cof, pow_mul, hy₁, mul_one]
        _ = (g ^ (i₁ : ℕ) * y₁) ^ cof := by rw [mul_pow]
        _ = (g ^ (i₂ : ℕ) * y₂) ^ cof := congrArg (· ^ cof) heq
        _ = (g ^ cof) ^ (i₂ : ℕ) := by
              rw [mul_pow, hy₂, mul_one, ← pow_mul, mul_comm _ cof, pow_mul]
    have hi : i₁ = i₂ := Fin.ext (pow_injOn_Iio_orderOf
      (hkey.orderOf_gen_pow_cofactor.symm ▸ i₁.isLt)
      (hkey.orderOf_gen_pow_cofactor.symm ▸ i₂.isLt) hpow)
    subst hi
    exact congrArg (fun x => (i₁, x)) (Subtype.ext (mul_left_cancel heq))
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

/-- **Unconditional `σ`-residuosity cofactor attack:** under `ValidKey`, `cofactorDistinguisher`
achieves distinguishing advantage at least `(1 : ℝ≥0) - (msgModulus (s κ) : ℝ≥0)⁻¹`. -/
theorem one_sub_inv_le_advantage_nsSigmaRes_cofactor (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    {g : (ZMod (p κ * q κ))ˣ} (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) g) :
    (1 : ℝ≥0) - (msgModulus (s κ) : ℝ≥0)⁻¹ ≤
      Game.advantage (nsSigmaResRealGame p q s (cofactorDistinguisher p q s) κ)
        (nsSigmaResRandomGame p q (cofactorDistinguisher p q s) κ) := by
  have hreal : nsSigmaResRealGame p q s (cofactorDistinguisher p q s) κ = PMF.pure true :=
    Game.succProbability_eq_one_iff.mp <| Game.succProbability_eq_one_of_support fun b hb => by
      supp_cases hb [nsSigmaResRealGame, cofactorDistinguisher] with ⟨r, rfl⟩
      exact decide_eq_true <|
        (isSigmaResidue_iff_pow_cofactor_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q
          hkey.sigma_dvd_totient hkey.coprime_sigma_cofactor (r ^ msgModulus (s κ))).mp ⟨r, rfl⟩
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  have hmsg_pos : 0 < msgModulus (s κ) := msgModulus_pos fun i => (hkey.s_prime i).pos
  have hle :
      msgModulus (s κ) * (Finset.univ.filter
        (fun y : (ZMod (p κ * q κ))ˣ =>
          y ^ (totientVal (p κ) (q κ) / msgModulus (s κ)) = 1)).card ≤
        1 * Fintype.card (ZMod (p κ * q κ))ˣ := by
    rw [← Fintype.card_subtype, one_mul]
    exact card_pow_cofactor_eq_one_mul_le hkey
  rw [nsSigmaResRandomGame]
  simp only [cofactorDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hmsg_pos.ne'), ENNReal.coe_natCast, ← one_div]
  simpa only [decide_eq_true_eq, Nat.cast_one] using
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div hmsg_pos hle

/-! ### Unconditional `1`-query IND-CCA2 homomorphic malleability attack -/

/-- Decryption oracle interface for Naccache–Stern IND-CCA2: takes a ciphertext unit in
`(ZMod (p * q))ˣ` and returns `Option ℕ` (`none` when forbidden or decryption fails). -/
abbrev NsDecOracleSpec (p q : ℕ) : (ZMod (p * q))ˣ → Type :=
  fun _ => Option ℕ

/-- Two-stage adaptive IND-CCA2 adversary with access to `NsDecOracleSpec`. -/
structure NsCcaAdversary (p q : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 chooses challenge plaintexts and saved state using `NsDecOracleSpec`. -/
  choose : (κ : ℕ) → ProbOracleComp (NsDecOracleSpec (p κ) (q κ)) (NsCpaChoice State)
  /-- Stage 2 outputs a bit guess given state, challenge ciphertext, and `NsDecOracleSpec`. -/
  guess : (κ : ℕ) → State → (ZMod (p κ * q κ))ˣ →
    ProbOracleComp (NsDecOracleSpec (p κ) (q κ)) Bool

/-- Query budget predicate for Naccache–Stern IND-CCA2 adversaries: at parameter `κ`, both stages
make at most `qBound` decryption oracle queries on every execution path. This bounds oracle query
counts only (with no runtime or computability restriction), so by itself it admits `0`-query
trapdoor or unbounded solvers. -/
@[expose] def NsCcaQueryWithin (p q : ℕ → ℕ) {State : Type} (κ qBound : ℕ)
    (adv : NsCcaAdversary p q State) : Prop :=
  (adv.choose κ).IsQueryBounded qBound ∧ ∀ st c, (adv.guess κ st c).IsQueryBounded qBound

/-- Stateful Naccache–Stern decryption oracle returning `none` if `c` equals the forbidden
`challenge` ciphertext and `dec p q s g c` otherwise. -/
@[expose] noncomputable def nsDecOracle (p q : ℕ) {k : ℕ} (s : Fin k → ℕ)
    (g : (ZMod (p * q))ˣ) (challenge : Option (ZMod (p * q))ˣ) (c : (ZMod (p * q))ˣ)
    (st : Unit) : PMF (Option ℕ × Unit) :=
  PMF.pure (if challenge = some c then none else dec p q s g c, st)

/-- Concrete Naccache–Stern IND-CCA2 game with fixed challenge bit `b : Bool`, returning
`PMF.pure false` when either chosen message is `≥ msgModulus (s κ)`. -/
@[expose] noncomputable def nsCcaGame (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) [∀ κ, NeZero (p κ * q κ)] {State : Type}
    (b : Bool) (adv : NsCcaAdversary p q State) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ) none)
    (adv.choose κ) ()).bind fun ⟨choice, _⟩ =>
    if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
      (ProbComp.eval
        (encProb (p κ) (q κ) (s κ) (g κ) (bif b then choice.msg₁ else choice.msg₀))).bind
        fun cStar =>
          (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ) (some cStar))
            (adv.guess κ choice.state cStar) ()).map Prod.fst
    else
      PMF.pure false

/-- Canonical `1`-query IND-CCA2 (post-challenge decryption query) malleability adversary for
Naccache–Stern: chooses plaintexts `0` and `1`, queries the decryption oracle on `cStar * g κ`,
and checks whether it decrypts to `2 % msgModulus (s κ)`. -/
@[expose] def nsMalleabilityAdversary (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) :
    NsCcaAdversary p q Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess κ _ cStar := do
    let m? ← ProbOracleComp.query (spec := NsDecOracleSpec (p κ) (q κ)) (cStar * g κ)
    return decide (m? = some (2 % msgModulus (s κ)))

/-- `nsMalleabilityAdversary` satisfies `NsCcaQueryWithin p q κ qBound` for every `1 ≤ qBound`. -/
theorem nsMalleabilityAdversary_isQueryBounded (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) {κ qBound : ℕ}
    (hq : 1 ≤ qBound) :
    NsCcaQueryWithin p q κ qBound (nsMalleabilityAdversary p q s g) :=
  ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le qBound), fun _ _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono hq⟩

private theorem two_le_msgModulus_of_fin {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) : 2 ≤ msgModulus s :=
  (hkey.s_prime i).two_le.trans
    (Nat.le_of_dvd (msgModulus_pos fun j => (hkey.s_prime j).pos) (dvd_msgModulus s i))

/-- `nsMalleabilityAdversary` achieves exact IND-CCA2 advantage `1` against Naccache–Stern for
every valid key with at least one message prime `s κ i`. -/
theorem advantage_nsCca_malleability_eq_one (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) (i : Fin (len κ)) :
    Game.advantage (nsCcaGame p q s g false (nsMalleabilityAdversary p q s g) κ)
      (nsCcaGame p q s g true (nsMalleabilityAdversary p q s g) κ) = 1 := by
  have hmsg2 : 2 ≤ msgModulus (s κ) := two_le_msgModulus_of_fin hkey i
  have hv : (0 < msgModulus (s κ) && 1 < msgModulus (s κ)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hg_ne_one : g κ ≠ 1 := fun hg1 => hkey.gen_nontrivial i (by simp only [hg1, one_pow])
  suffices h : ∀ b : Bool,
      ∀ out ∈ (nsCcaGame p q s g b (nsMalleabilityAdversary p q s g) κ).support, out = b from
    Game.advantage_eq_one_of_support Bool.false_ne_true (h false) (h true)
  intro b out hout
  supp_cases hout [nsCcaGame, nsMalleabilityAdversary, hv, encProb, rerand,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    nsDecOracle, Option.some.injEq, left_eq_mul, hg_ne_one] with ⟨_, ⟨r, rfl⟩, rfl, rfl⟩
  have henc_mul : g κ ^ (bif b then 1 else 0) * r ^ msgModulus (s κ) * g κ =
      enc (p κ) (q κ) (s κ) (g κ) ((bif b then 1 else 0) + 1) r := by
    simpa [enc] using enc_mul_enc (p κ) (q κ) (s κ) (g κ) (bif b then 1 else 0) 1 r 1
  simp only [henc_mul, dec_enc_mod hkey, Option.some.injEq]
  cases b
  · refine decide_eq_false fun h => ?_
    rcases Nat.eq_or_lt_of_le hmsg2 with h2 | hgt
    · simp only [← h2, Bool.cond_false, zero_add] at h
      omega
    · simp only [Bool.cond_false, zero_add, Nat.mod_eq_of_lt (by omega : 1 < msgModulus (s κ)),
        Nat.mod_eq_of_lt hgt] at h
      omega
  · simp

end Cslib.Crypto.NaccacheStern
