/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Simulator
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Dyadic Fair-Coin Sampling Bridge and All-Corruption Advantage for `2HashDH` UC OPRF

Re-exports the fair-coin dyadic protocol (`UCOPRF.Sampling.Protocol`) and simulator
(`UCOPRF.Sampling.Simulator`) sampling bridges for `2HashDH` UC OPRF, and chains them with
`advantage_oprf_all_corruptions` and
`negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/HonestServerReduction.lean`) to obtain
concrete and asymptotic sampled
distinguishing-advantage bounds for `oprfRealSampled` against
`(foprf, compSim (oprfSimSampled F outBits) A)` across all four static corruption sets
`C : Finset (Fin 2)` (`∅`, `{0}`, `{1}`, `{0, 1}`). Part of `#8377`, `#11047`, and `#10521`.

* **Protocol bridge (`Sampling.Protocol`):** `oprfRealSampled` vs `oprfReal` within
  `(2 * q + 1) / 2 ^ κ` (`1` `sampleNonzeroExp` key draw + at most `2` `sampleNonzeroExp` draws per
  query).
* **Simulator bridge (`Sampling.Simulator`):** `oprfSimSampled` vs `oprfSim` against `foprf`
  within `(3 * q) / 2 ^ κ` (at most `3` approximate draws per activation).
* **Combined concrete bounds:** `(5 * q + 1) / 2 ^ κ` when `0 ∈ C` (purely statistical, no
  hardness assumption), `GapCDH` advantage of `oprfGapCDHRed` + `(7 * q + 1) / 2 ^ κ` when `C = ∅`,
  and `OneMoreGapDH` advantage of `oprfOMGapDHRed` + `(6 * q + 1) / 2 ^ κ` when `C = {1}`.

Shared `SubClose` combinators live in `UCOPRF.Sampling.Internal`, imported privately by the two
submodules and not re-exported here.

## Model boundary and remaining certificates

Everything here is proved in this library's two-party, single-session, static-corruption,
pull-based, local programmable-RO UC model (not ITM UC [Canetti2020]). Unlike exact `oprfReal` and
`oprfSim`, the corrupted-server (`0 ∈ C`) bound is statistical (`(5 * q + 1) / 2 ^ κ`) rather than
`0`, because the product of two dyadic-approximate units differs slightly from a single
dyadic-approximate unit.

Strict-PPT certificates and packaged UC emulation are **not** proved in this module:

* `Adversary.IsPPT` for `oprfSimSampled` (and `compSim (oprfSimSampled F outBits) A`), along with
  the `foprf` backdoor `WordPort` and `Computational.Witness` / `Computational.EmulatesOn` into
  `Computational.Profile.execCut`, are left to a follow-up module (the `κ` parameter and
  `F.encDesc c₀.desc == F.encDesc st.param` guard of `oprfSimSampled` are built to support them).
* `Protocol.IsPPT` for `oprfRealSampled`, `oprfROSampled`, and `(foprf gen outBits).toProtocol`, as
  well as `Computational.BoundedEmulation` and closed `IsPPT` execution output laws, additionally
  require `κ`-fixed/clamped proxies because `RandomOracleState` and `OPRFState` store `secParam` and
  `OPRFProtoState` stores `desc : F.Desc` (so `PPTCertificate.preserve` over unreachable states
  cannot hold directly for unbounded `outBits` or `PrimeOrderGroupFamily.Desc`).
* `negligible_sampled_advantage_oprfSampled_of_oneMoreGapDH` directly assumes
  `(absorbAdversary C A Z).IsPPT` and `OPRFElemBoundedAt` on supported `(d, z)`, matching
  `negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH`.

All declarations are original formalizations for this library.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprfSampled_all_corruptions`: explicit concrete
  all-corruption distinguishing-advantage bound for `oprfRealSampled` vs
  `(foprf, compSim (oprfSimSampled F outBits) A)`.
* `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprfSampled_dummy_all_corruptions`: dummy-adversary
  specialization against `(foprf, oprfSimSampled F outBits)`.
* `Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprfSampled_of_oneMoreGapDH`:
  asymptotic sampled distinguishing-advantage bound across all `C : Finset (Fin 2)` under
  `DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified): `2HashDH`
  OPRF protocol.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, pp. 454–456 (`2HashDH` / `OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Explicit concrete UC distinguishing-advantage bound of `oprfRealSampled` vs
`(foprf, compSim (oprfSimSampled F outBits) A)` across every static corruption set
`C : Finset (Fin 2)` for any `q`-query-bounded absorbed execution: `(5 * q + 1) / 2 ^ κ` when
`(0 : Fin 2) ∈ C` (purely statistical, no hardness assumption), `GapCDH` advantage of
`oprfGapCDHRed` + `(7 * q + 1) / 2 ^ κ` when `C = ∅`, and `OneMoreGapDH` advantage of
`oprfOMGapDHRed` + `(6 * q + 1) / 2 ^ κ` when `C = {1}`. -/
theorem advantage_oprfSampled_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    advantage (oprfRealSampled F gen outBits) (foprf gen outBits).toProtocol A
      (compSim (oprfSimSampled F outBits) A) C Z κ z ≤
      if (0 : Fin 2) ∈ C then (5 * q + 1 : ℝ≥0) / 2 ^ κ
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
          (7 * q + 1 : ℝ≥0) / 2 ^ κ
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
          (6 * q + 1 : ℝ≥0) / 2 ^ κ := by
  have hL := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_oprfRealSampled F gen outBits A C Z κ z hQ)
  have hM := advantage_oprf_all_corruptions F gen outBits A C Z κ z hQ
  have hR := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_oprfSimSampled F gen outBits A C Z κ z hQ).symm
  dsimp only [advantage] at hM ⊢
  game_trans using [hL, hM, hR]
  split_ifs <;> exact le_of_eq (by ring)

/-- Dummy-adversary concrete UC distinguishing-advantage bound of `oprfRealSampled` vs
`(foprf, oprfSimSampled F outBits)` across every static corruption set `C : Finset (Fin 2)` for any
`q`-query-bounded environment `Z`. -/
theorem advantage_oprfSampled_dummy_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (Z κ z).IsQueryBounded q) :
    advantage (oprfRealSampled F gen outBits) (foprf gen outBits).toProtocol
      (dummyAdversary 2 _ _) (oprfSimSampled F outBits) C Z κ z ≤
      if (0 : Fin 2) ∈ C then (5 * q + 1 : ℝ≥0) / 2 ^ κ
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (oprfGapCDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ) +
          (7 * q + 1 : ℝ≥0) / 2 ^ κ
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (oprfOMGapDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ +
          (6 * q + 1 : ℝ≥0) / 2 ^ κ := by
  rw [← advantage_compSim_dummy]
  exact advantage_oprfSampled_all_corruptions F gen outBits (dummyAdversary 2 _ _) C Z κ z
    (by simpa only [absorbAdversary_dummy] using hQ)

/-- Asymptotic sampled distinguishing-advantage bound between fair-coin `oprfRealSampled` and
`(foprf, compSim (oprfSimSampled F outBits) A)` across all four static corruption sets
`C : Finset (Fin 2)` under `DecodablePrimeOrderGroupFamily.OneMoreGapDH`, matching the hypotheses
of `negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH`.

This theorem directly assumes `(absorbAdversary C A Z).IsPPT` and `OPRFElemBoundedAt` on supported
`(d, z)` and states only the distinguishing-advantage bound; `Adversary.IsPPT` for `oprfSimSampled`,
`Protocol.IsPPT` for `oprfRealSampled`, and packaged `Computational.Witness` /
`Computational.EmulatesOn` are not proved here. -/
theorem negligible_sampled_advantage_oprfSampled_of_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hOM : F.OneMoreGapDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (helem : ∀ κ, ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (oprfRealSampled F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSimSampled F outBits) A) C Z)
          draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_lowerWith F descDecoder gen outBits elemCap
    A Z draw C hgen hdraw houtBits helemCap hZ'
  have hmid := negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH F descDecoder gen
    outBits elemCap A C Z draw hOM hgen hdraw houtBits helemCap hZ' helem
  have hnegL : Negligible fun κ => (2 * Q κ + 1 : ℝ≥0) / 2 ^ κ := by
    have hp : PolynomiallyBounded (fun κ => 2 * Q κ + 1) := by fun_prop
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hp.negligible_div_two_pow
  have hnegR : Negligible fun κ => (3 * Q κ : ℝ≥0) / 2 ^ κ := by
    have hp : PolynomiallyBounded (fun κ => 3 * Q κ) := by fun_prop
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp.negligible_div_two_pow
  have hle : ∀ κ,
      Game.advantage
        (Computational.sampled (exec (oprfRealSampled F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSimSampled F outBits) A) C Z)
          draw κ) ≤
      (2 * Q κ + 1 : ℝ≥0) / 2 ^ κ +
        Game.advantage
          (Computational.sampled (exec (oprfReal F gen outBits) A C Z) draw κ)
          (Computational.sampled
            (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z) draw κ) +
        (3 * Q κ : ℝ≥0) / 2 ^ κ := fun κ => by
    have hL : Game.advantage
        (Computational.sampled (exec (oprfRealSampled F gen outBits) A C Z) draw κ)
        (Computational.sampled (exec (oprfReal F gen outBits) A C Z) draw κ) ≤
        (2 * Q κ + 1 : ℝ≥0) / 2 ^ κ :=
      Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hz =>
        closeTo_eval_exec_oprfRealSampled_of_lowered F descDecoder gen outBits elemCap A C Z κ z
          (fun d hd => helem κ d hd z hz) (fun d hd => hQ κ d z hd hz)
    have hR : Game.advantage
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSimSampled F outBits) A) C Z)
          draw κ) ≤
        (3 * Q κ : ℝ≥0) / 2 ^ κ :=
      Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hz =>
        (closeTo_eval_exec_oprfSimSampled_of_lowered F descDecoder gen outBits elemCap A C Z κ z
          (fun d hd => helem κ d hd z hz) (fun d hd => hQ κ d z hd hz)).symm
    game_trans [Computational.sampled (exec (oprfReal F gen outBits) A C Z) draw κ,
      Computational.sampled
        (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z) draw κ]
      using [hL, le_rfl, hR]
  negligible using hle

end Cslib.Crypto.Protocols.UC.OPRF

end
