/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.GapCDHReduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.OneMoreGapDHReduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling.Simulator
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerReduction
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Dyadic Fair-Coin Sampling Bridge and All-Corruption Advantage for Verifiable `2HashDH` UC VOPRF

Re-exports the fair-coin dyadic protocol (`UCVOPRF.Sampling.Protocol`) and simulator
(`UCVOPRF.Sampling.Simulator`) sampling bridges for verifiable `2HashDH` UC VOPRF, and chains them
with `advantage_voprf_all_corruptions` and
`negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/HonestServerReduction.lean`) to obtain
concrete and asymptotic sampled distinguishing-advantage bounds for `voprfRealSampled` against
`(fvoprf, compSim (voprfSimSampled F outBits) A)` across all four static corruption sets
`C : Finset (Fin 2)` (`∅`, `{0}`, `{1}`, `{0, 1}`). Part of `#8377`, `#11047`, `#10521`, and
`#17987`.

* **Protocol bridge (`Sampling.Protocol`):** `voprfRealSampled` vs `voprfReal` within
  `(2 * q + 1) / 2 ^ κ` (at most `1` `sampleNonzeroExp` key draw + at most `2` approximate draws
  per query).
* **Simulator bridge (`Sampling.Simulator`):** `voprfSimSampled` vs `voprfSim` against `fvoprf`
  within `(4 * q) / 2 ^ κ` (per-activation budget `4`).
* **Combined concrete bounds** (for `0 < M ≤ F.order d` on `(gen κ).eval.support`):
  * `(6 * q + 1) / 2 ^ κ` when `C = {0, 1}` (purely statistical, no DH hardness assumption);
  * `(6 * q + 1) / 2 ^ κ + q / M` when `C = {0}` (purely statistical, no DH hardness assumption);
  * `GapCDH` success probability of `voprfGapCDHRed` + `(8 * q + 1) / 2 ^ κ` +
    `(q * (q + 1) / 2) / M` when `C = ∅`;
  * `OneMoreGapDH` advantage of `voprfOMGapDHRed` + `(8 * q + 1) / 2 ^ κ` +
    `(q * (q + 1) / 2) / M` when `C = {1}`.

Shared `SubClose` and `FvoprfStateFits` helpers live in `UCVOPRF.Sampling.Internal`, imported
privately by the two submodules and not re-exported here.

## Model boundary and remaining certificates

Everything here is proved in this library's two-party, single-session, static-corruption,
pull-based, local programmable-RO UC model (not ITM UC [Canetti2020]), inheriting the implicit
setup/channel assumptions and RFC 9497 mode `0x01` deviations of `UCVOPRF.Protocol`. Unlike exact
`voprfReal` and `voprfSim`, the both-corrupt (`C = {0, 1}`) bound is statistical
(`(6 * q + 1) / 2 ^ κ`) rather than `0` because of the dyadic sampling-bridge steps.

Strict-PPT certificates and packaged UC emulation are **not** proved in this module:

* `Adversary.IsPPT` for `voprfSimSampled` (and `compSim (voprfSimSampled F outBits) A`), along with
  the `fvoprf` backdoor `WordPort` and `Computational.Witness` / `Computational.EmulatesOn` into
  `Computational.Profile.execCut`, are left to a separate module (the direct `κ` parameter,
  `F.encDesc c₀.desc == F.encDesc st.param` guard, modular reduction of cached `H_chal` hits, and
  `F.isElem` guards on `pk` and `aSim` in `voprfSimSampled` are built to support them).
* `Protocol.IsPPT` for `voprfRealSampled`, `voprfROSampled`, and `(fvoprf gen outBits).toProtocol`,
  as well as `Computational.BoundedEmulation` and closed `IsPPT` execution output laws,
  additionally require `κ`-fixed/clamped proxies because `RandomOracleState` and `VOPRFState` store
  `secParam` and `VOPRFProtoState` stores `desc : F.Desc`.
* `negligible_sampled_advantage_voprfSampled_of_oneMoreGapDH` directly assumes
  `(absorbAdversary C A Z).IsPPT` and `VOPRFElemBoundedAt` on supported `(d, z)`, matching
  `negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH`. Only the reply-windowed
  reductions `voprfGapCDHRedCut` and `voprfOMGapDHRedCut` (inside `UCVOPRF.GapCDHPPT` and
  `UCVOPRF.OneMoreGapDHPPT`) are certified `IsOraclePPTOn`.

All declarations are original formalizations for this library.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprfSampled_all_corruptions`: explicit concrete
  all-corruption distinguishing-advantage bound for `voprfRealSampled` vs
  `(fvoprf, compSim (voprfSimSampled F outBits) A)`.
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprfSampled_dummy_all_corruptions`: dummy-adversary
  specialization against `(fvoprf, voprfSimSampled F outBits)`.
* `Cslib.Crypto.Protocols.UC.VOPRF.negligible_sampled_advantage_voprfSampled_of_oneMoreGapDH`:
  asymptotic sampled distinguishing-advantage step across all `C : Finset (Fin 2)` under
  `DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF protocol.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified): DLEQ proof of equality of discrete logarithms.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986] (locator not verified): Fiat–Shamir transform.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, pp. 454–456 (`2HashDH` / `OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Explicit concrete UC distinguishing-advantage bound of `voprfRealSampled` vs
`(fvoprf, compSim (voprfSimSampled F outBits) A)` across every static corruption set
`C : Finset (Fin 2)` for any `q`-query-bounded absorbed execution and uniform group-order lower
bound `0 < M ≤ F.order d` on `(gen κ).eval.support`: `(6 * q + 1) / 2 ^ κ` when `C = {0, 1}`,
`(6 * q + 1) / 2 ^ κ + q / M` when `C = {0}` (both purely statistical, no DH hardness assumption),
`GapCDH` success probability of `voprfGapCDHRed` + `(8 * q + 1) / 2 ^ κ` +
`(q * (q + 1) / 2) / M` when `C = ∅`, and `OneMoreGapDH` advantage of `voprfOMGapDHRed` +
`(8 * q + 1) / 2 ^ κ` + `(q * (q + 1) / 2) / M` when `C = {1}`. -/
theorem advantage_voprfSampled_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    advantage (voprfRealSampled F gen outBits) (fvoprf gen outBits).toProtocol A
      (compSim (voprfSimSampled F outBits) A) C Z κ z ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then (6 * q + 1 : ℝ≥0) / 2 ^ κ
        else (6 * q + 1 : ℝ≥0) / 2 ^ κ + (q : ℝ≥0) / (M : ℝ≥0)
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (voprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
          (8 * q + 1 : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0)
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (voprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
          (8 * q + 1 : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
  have hL := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_voprfRealSampled F gen outBits A C Z κ z hQ)
  have hM' := advantage_voprf_all_corruptions F gen outBits A C Z κ z hM hgen hQ
  have hR := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_voprfSimSampled F gen outBits A C Z κ z hQ).symm
  dsimp only [advantage] at hM' ⊢
  game_trans using [hL, hM', hR]
  split_ifs <;> exact le_of_eq (by ring)

/-- Dummy-adversary concrete UC distinguishing-advantage bound of `voprfRealSampled` vs
`(fvoprf, voprfSimSampled F outBits)` across every static corruption set `C : Finset (Fin 2)` for
any `q`-query-bounded environment `Z` and uniform group-order lower bound `0 < M ≤ F.order d` on
`(gen κ).eval.support`. -/
theorem advantage_voprfSampled_dummy_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (Z κ z).IsQueryBounded q) :
    advantage (voprfRealSampled F gen outBits) (fvoprf gen outBits).toProtocol
      (dummyAdversary 2 _ _) (voprfSimSampled F outBits) C Z κ z ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then (6 * q + 1 : ℝ≥0) / 2 ^ κ
        else (6 * q + 1 : ℝ≥0) / 2 ^ κ + (q : ℝ≥0) / (M : ℝ≥0)
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (voprfGapCDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ) +
          (8 * q + 1 : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0)
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (voprfOMGapDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ +
          (8 * q + 1 : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
  rw [← advantage_compSim_dummy]
  exact advantage_voprfSampled_all_corruptions F gen outBits (dummyAdversary 2 _ _) C Z κ z hM hgen
    (by simpa only [absorbAdversary_dummy] using hQ)

/-- Asymptotic sampled distinguishing-advantage step (toward `#8377` / `#11047`) between fair-coin
`voprfRealSampled` and `(fvoprf, compSim (voprfSimSampled F outBits) A)` across all four static
corruption sets `C : Finset (Fin 2)` under `DecodablePrimeOrderGroupFamily.OneMoreGapDH`, matching
the hypotheses of `negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH`.

Directly assumes `(absorbAdversary C A Z).IsPPT` and `VOPRFElemBoundedAt` on supported `(d, z)` and
states only the distinguishing-advantage bound; `Adversary.IsPPT` for `voprfSimSampled`,
`Protocol.IsPPT` for `voprfRealSampled`, and packaged `Computational.Witness` /
`Computational.EmulatesOn` are not proved here. -/
theorem negligible_sampled_advantage_voprfSampled_of_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hOM : F.OneMoreGapDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (helem : ∀ κ, ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (voprfRealSampled F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSimSampled F outBits) A) C Z)
          draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_voprfLowerWith F descDecoder gen outBits elemCap
    A Z draw C hgen hdraw houtBits helemCap hZ'
  have hmid := negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH F descDecoder gen
    outBits elemCap A C Z draw hOM hgen hdraw houtBits helemCap hZ' helem
  have hnegL : Negligible fun κ => (2 * Q κ + 1 : ℝ≥0) / 2 ^ κ := by
    have hp : PolynomiallyBounded (fun κ => 2 * Q κ + 1) := by fun_prop
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hp.negligible_div_two_pow
  have hnegR : Negligible fun κ => (4 * Q κ : ℝ≥0) / 2 ^ κ := by
    have hp : PolynomiallyBounded (fun κ => 4 * Q κ) := by fun_prop
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp.negligible_div_two_pow
  have hle : ∀ κ,
      Game.advantage
        (Computational.sampled (exec (voprfRealSampled F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSimSampled F outBits) A) C Z)
          draw κ) ≤
      (2 * Q κ + 1 : ℝ≥0) / 2 ^ κ +
        Game.advantage
          (Computational.sampled (exec (voprfReal F gen outBits) A C Z) draw κ)
          (Computational.sampled
            (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z) draw κ) +
        (4 * Q κ : ℝ≥0) / 2 ^ κ := fun κ => by
    have hL : Game.advantage
        (Computational.sampled (exec (voprfRealSampled F gen outBits) A C Z) draw κ)
        (Computational.sampled (exec (voprfReal F gen outBits) A C Z) draw κ) ≤
        (2 * Q κ + 1 : ℝ≥0) / 2 ^ κ :=
      Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hz =>
        closeTo_eval_exec_voprfRealSampled_of_lowered F descDecoder gen outBits elemCap A C Z κ z
          (fun d hd => helem κ d hd z hz) (fun d hd => hQ κ d z hd hz)
    have hR : Game.advantage
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSimSampled F outBits) A) C Z)
          draw κ) ≤
        (4 * Q κ : ℝ≥0) / 2 ^ κ :=
      Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hz =>
        (closeTo_eval_exec_voprfSimSampled_of_lowered F descDecoder gen outBits elemCap A C Z κ z
          (fun d hd => helem κ d hd z hz) (fun d hd => hQ κ d z hd hz)).symm
    game_trans [Computational.sampled (exec (voprfReal F gen outBits) A C Z) draw κ,
      Computational.sampled
        (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z) draw κ]
      using [hL, le_rfl, hR]
  negligible using hle

end Cslib.Crypto.Protocols.UC.VOPRF

end
