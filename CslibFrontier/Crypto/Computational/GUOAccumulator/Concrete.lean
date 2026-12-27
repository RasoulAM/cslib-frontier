/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GUOAccumulator.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Known-order attacks on the unknown-order accumulator

Exploits the known-order observation ([BonehShoup2023], §10.9, pp. 421–422) against
`guoAccumulatorGame` (`CslibFrontier/Crypto/Computational/GUOAccumulator/Security.lean`). Whenever
an efficient adversary can compute a multiple `u n p` of the order of `p.base` modulo `p.modulus`
and a word `x n p` with `1 < H (x n p)` and `Nat.Coprime (H (x n p)) (u n p)` (for instance, from
an RSA totient oracle `φ(N)`), `guoKnownOrderForger` forges a valid commitment `c = 1`, membership
proof `a = 1`, and non-membership proof `(knownOrderRoot N u (H x) g, 0)` with probability `1`:

* Asymptotically, `not_forall_ppt_negligible_guoAccumulatorGame_of_knownOrder` (and its RSA totient
  specialization `not_forall_ppt_negligible_guoAccumulatorGame_of_rsaTotient`) refutes PPT
  unforgeability directly.
* Concretely, `not_succWithin_guoAccumulatorGame_of_knownOrder` and
  `not_succWithin_guoAccumulatorGame_of_rsaTotient` refute any `< 1` `Game.SuccWithin` bound over an
  arbitrary resource predicate `{Within}` admitting `guoKnownOrderForger`. No halting-step-budget
  `Within` predicate is defined here, as computational step bounds without encoded machine size
  collapse under `Game.SuccWithin` (`#5285`).

## Main definitions

* `Cslib.Crypto.guoKnownOrderForger`: uniform strict-PPT forger exploiting a known multiple `u` of
  the order of `g` modulo `N`.

## Main results

* `Cslib.Crypto.isValid_guoKnownOrderForger`: Bob's checks pass whenever `1 < N`,
  `g ^ u ≡ 1 [MOD N]`, `1 < H x`, and `Nat.Coprime (H x) u`.
* `Cslib.Crypto.isPPT_guoKnownOrderForger`: uniform strict-PPT certificate for
  `guoKnownOrderForger`.
* `Cslib.Crypto.succProbability_guoAccumulatorGame_knownOrder_eq_one`: exact `1`-probability win in
  `guoAccumulatorGame`.
* `Cslib.Crypto.not_forall_ppt_negligible_guoAccumulatorGame_of_knownOrder`,
  `Cslib.Crypto.not_forall_ppt_negligible_guoAccumulatorGame_of_rsaTotient`: asymptotic PPT
  refutations under known order multiples and RSA totient oracles.
* `Cslib.Crypto.not_succWithin_guoAccumulatorGame_of_knownOrder`,
  `Cslib.Crypto.not_succWithin_guoAccumulatorGame_of_rsaTotient`: concrete `Game.SuccWithin`
  refutations over arbitrary `{Resource : Type*}` and `{Within}`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.9, pp. 421–422.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Known-order accumulator attack and refutations -/

section KnownOrderAttack

/-- Uniform known-order GUO accumulator forger ([BonehShoup2023], §10.9, pp. 421–422): given a
candidate order multiple `u n p` and element `x n p`, outputs the commitment `c = 1`, membership
proof `a = 1`, and non-membership proof `(b, γ) = (knownOrderRoot N u (H x) g, 0)`. Whenever
`1 < N`, `g ^ u ≡ 1 [MOD N]`, `1 < H x`, and `Nat.Coprime (H x) u`, both checks accept. -/
@[expose] def guoKnownOrderForger (H : List Bool → ℕ) (u : ℕ → GUOParams → ℕ)
    (x : ℕ → GUOParams → List Bool) : GUOForger := fun n p =>
  pure ⟨1, x n p, 1, knownOrderRoot p.modulus (u n p) (H (x n p)) p.base, 0⟩

/-- Correctness of `guoKnownOrderForger`: whenever `1 < p.modulus`, `g ^ u ≡ 1 [MOD N]`,
`1 < H x`, and `Nat.Coprime (H x) u`, Bob accepts the output forgery. -/
theorem isValid_guoKnownOrderForger {H : List Bool → ℕ} {u : ℕ} {x : List Bool} {p : GUOParams}
    (hN : 1 < p.modulus) (hg : p.base ^ u ≡ 1 [MOD p.modulus])
    (hH : 1 < H x) (hcop : Nat.Coprime (H x) u) :
    GUOForgery.isValid H p ⟨1, x, 1, knownOrderRoot p.modulus u (H x) p.base, 0⟩ = true := by
  have hu : 0 < u := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at hcop
    omega
  have hN0 : 0 < p.modulus := by omega
  have h1 : 1 % p.modulus = 1 := Nat.mod_eq_of_lt hN
  have hbase : Nat.Coprime p.base p.modulus :=
    (Nat.coprime_pow_left_iff hu p.base p.modulus).mp <| by
      rw [Nat.Coprime, hg.gcd_eq, Nat.gcd_one_left]
  have hroot_lt : knownOrderRoot p.modulus u (H x) p.base < p.modulus := by
    rw [knownOrderRoot, powMod_of_ne_zero hN0.ne']
    exact Nat.mod_lt _ hN0
  have hpow : powMod p.modulus (knownOrderRoot p.modulus u (H x) p.base) (H x) =
      p.base % p.modulus := powMod_knownOrderRoot hu hg hcop
  have hsub : guoVerifySubset p.modulus 1 (H x) 1 = true := by
    rw [guoVerifySubset_eq_true_iff]
    exact ⟨hN, hH, Nat.coprime_one_left _, hN, by
      simp [powMod_of_ne_zero hN0.ne', h1]⟩
  have hnon : guoVerifyNonMem p.modulus p.base 1 (H x)
      (knownOrderRoot p.modulus u (H x) p.base) 0 = true := by
    rw [guoVerifyNonMem_eq_true_iff]
    exact ⟨hN, hH, hbase, Nat.coprime_one_left _, hN, hroot_lt, by
      simp [hpow, powMod_of_ne_zero hN0.ne', h1]⟩
  exact (Bool.and_eq_true _ _).mpr ⟨hsub, hnon⟩

/-- `guoKnownOrderForger H u x` is uniformly strict PPT whenever `H`, `u`, and `x` are computable
in polynomial time. -/
theorem isPPT_guoKnownOrderForger {H : List Bool → ℕ} {u : ℕ → GUOParams → ℕ}
    {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (hu : ComputableInPolyTime (fun p : ℕ × GUOParams => u p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits) :
    (guoKnownOrderForger H u x).IsPPT := by
  have _ := @computableInPolyTime_powMod
  realize_ppt [GUOForger.IsPPT, guoKnownOrderForger, knownOrderRoot]

/-- **Exact winning probability `1` of `guoKnownOrderForger`** at any security parameter `n` where
every supported `(N, g)` satisfies `1 < N`, `g ^ u ≡ 1 [MOD N]`, `1 < H x`, and
`Nat.Coprime (H x) u`. -/
theorem succProbability_guoAccumulatorGame_knownOrder_eq_one (setup : ℕ → PMF GUOParams)
    (H : List Bool → ℕ) (u : ℕ → GUOParams → ℕ) (x : ℕ → GUOParams → List Bool) (n : ℕ)
    (h : ∀ p ∈ (setup n).support,
      1 < p.modulus ∧ p.base ^ u n p ≡ 1 [MOD p.modulus] ∧
        1 < H (x n p) ∧ Nat.Coprime (H (x n p)) (u n p)) :
    Game.succProbability (guoAccumulatorGame setup H (guoKnownOrderForger H u x) n) = 1 := by
  have heq : guoAccumulatorGame setup H (guoKnownOrderForger H u x) n = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun p hp => ?_
    obtain ⟨hN, hg, hH, hcop⟩ := h p hp
    simp [guoKnownOrderForger, isValid_guoKnownOrderForger hN hg hH hcop]
  simp [Game.succProbability, heq]

/-- **Asymptotic refutation under known-order multiple `u`**: if `H`, `u`, and `x` are computable
in polynomial time and infinitely often (`∃ᶠ n in Filter.atTop`) every supported `(N, g)` satisfies
`1 < N`, `g ^ u ≡ 1 [MOD N]`, `1 < H x`, and `Nat.Coprime (H x) u`, then PPT unforgeability
fails. -/
theorem not_forall_ppt_negligible_guoAccumulatorGame_of_knownOrder (setup : ℕ → PMF GUOParams)
    {H : List Bool → ℕ} {u : ℕ → GUOParams → ℕ} {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (hu : ComputableInPolyTime (fun p : ℕ × GUOParams => u p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits)
    (h : ∃ᶠ n in Filter.atTop, ∀ p ∈ (setup n).support,
      1 < p.modulus ∧ p.base ^ u n p ≡ 1 [MOD p.modulus] ∧
        1 < H (x n p) ∧ Nat.Coprime (H (x n p)) (u n p)) :
    ¬ ∀ A : GUOForger, A.IsPPT →
      Negligible fun n => Game.succProbability (guoAccumulatorGame setup H A n) := by
  intro hsec
  have hneg := hsec _ (isPPT_guoKnownOrderForger hH hu hx)
  exact not_negligible_of_frequently_ge one_ne_zero
    (h.mono fun n hn => (succProbability_guoAccumulatorGame_knownOrder_eq_one setup H u x n hn).ge)
    hneg

private theorem rsaTotient_knownOrder_spec (gen : RSAGen) (H : List Bool → ℕ)
    (tot : ℕ → GUOParams → ℕ) (x : ℕ → GUOParams → List Bool) (n : ℕ)
    (htot_eq : ∀ p ∈ (rsaGUOSetup gen n).support,
      tot n p = p.modulus.totient ∧ 1 < H (x n p) ∧ Nat.Coprime (H (x n p)) p.modulus.totient) :
    ∀ p ∈ (rsaGUOSetup gen n).support,
      1 < p.modulus ∧ p.base ^ tot n p ≡ 1 [MOD p.modulus] ∧
        1 < H (x n p) ∧ Nat.Coprime (H (x n p)) (tot n p) := by
  intro p hp
  obtain ⟨d, _, hmod, hgcop⟩ := exists_of_mem_support_rsaGUOSetup hp
  have hN : 1 < p.modulus := hmod ▸ d.modulus_gt_one
  obtain ⟨hteq, hH, hxcop⟩ := htot_eq p hp
  refine ⟨hN, ?_, hH, hteq.symm ▸ hxcop⟩
  rw [hteq]
  exact Nat.ModEq.pow_totient hgcop

/-- **Asymptotic refutation on `rsaGUOSetup gen`** whenever an efficiently computable totient oracle
`tot` equals `p.modulus.totient` (`φ(N)`), `1 < H (x n p)`, and `H (x n p)` is coprime to `φ(N)`
infinitely often. -/
theorem not_forall_ppt_negligible_guoAccumulatorGame_of_rsaTotient (gen : RSAGen)
    {H : List Bool → ℕ} {tot : ℕ → GUOParams → ℕ} {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (htot : ComputableInPolyTime (fun p : ℕ × GUOParams => tot p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits)
    (htot_eq : ∃ᶠ n in Filter.atTop, ∀ p ∈ (rsaGUOSetup gen n).support,
      tot n p = p.modulus.totient ∧ 1 < H (x n p) ∧ Nat.Coprime (H (x n p)) p.modulus.totient) :
    ¬ ∀ A : GUOForger, A.IsPPT →
      Negligible fun n => Game.succProbability (guoAccumulatorGame (rsaGUOSetup gen) H A n) :=
  not_forall_ppt_negligible_guoAccumulatorGame_of_knownOrder (rsaGUOSetup gen) hH htot hx
    (htot_eq.mono fun n hn => rsaTotient_knownOrder_spec gen H tot x n hn)

/-- **Concrete `Game.SuccWithin` refutation under known-order multiple `u`**: if at parameter `n₀`
every supported `(N, g)` satisfies `1 < N`, `g ^ u ≡ 1 [MOD N]`, `1 < H x`, and
`Nat.Coprime (H x) u`, then any concrete admissibility predicate `Within` admitting
`guoKnownOrderForger H u x` at `(n₀, r)` cannot satisfy `Game.SuccWithin` with bound
`ε n₀ r < 1`. -/
theorem not_succWithin_guoAccumulatorGame_of_knownOrder {Resource : Type*}
    (setup : ℕ → PMF GUOParams)
    (H : List Bool → ℕ) (u : ℕ → GUOParams → ℕ) (x : ℕ → GUOParams → List Bool)
    {Within : ℕ → Resource → GUOForger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {r : Resource}
    (hA : Within n₀ r (guoKnownOrderForger H u x))
    (h : ∀ p ∈ (setup n₀).support,
      1 < p.modulus ∧ p.base ^ u n₀ p ≡ 1 [MOD p.modulus] ∧
        1 < H (x n₀ p) ∧ Nat.Coprime (H (x n₀ p)) (u n₀ p))
    (hlt : ε n₀ r < 1) :
    ¬ Game.SuccWithin (guoAccumulatorGame setup H) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r (guoKnownOrderForger H u x) hA
    (hlt.trans_eq (succProbability_guoAccumulatorGame_knownOrder_eq_one setup H u x n₀ h).symm)

/-- **Concrete `Game.SuccWithin` refutation on `rsaGUOSetup gen`** under a totient oracle `tot`
agreeing with `p.modulus.totient` (`φ(N)`), `1 < H (x n₀ p)`, and
`Nat.Coprime (H (x n₀ p)) (φ(N))`, over any `Within` admitting `guoKnownOrderForger H tot x` at
`(n₀, r)`. -/
theorem not_succWithin_guoAccumulatorGame_of_rsaTotient {Resource : Type*} (gen : RSAGen)
    (H : List Bool → ℕ) (tot : ℕ → GUOParams → ℕ) (x : ℕ → GUOParams → List Bool)
    {Within : ℕ → Resource → GUOForger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {r : Resource}
    (hA : Within n₀ r (guoKnownOrderForger H tot x))
    (htot_eq : ∀ p ∈ (rsaGUOSetup gen n₀).support,
      tot n₀ p = p.modulus.totient ∧ 1 < H (x n₀ p) ∧ Nat.Coprime (H (x n₀ p)) p.modulus.totient)
    (hlt : ε n₀ r < 1) :
    ¬ Game.SuccWithin (guoAccumulatorGame (rsaGUOSetup gen) H) Within ε :=
  not_succWithin_guoAccumulatorGame_of_knownOrder (rsaGUOSetup gen) H tot x hA
    (rsaTotient_knownOrder_spec gen H tot x n₀ htot_eq) hlt

end KnownOrderAttack

end Cslib.Crypto
