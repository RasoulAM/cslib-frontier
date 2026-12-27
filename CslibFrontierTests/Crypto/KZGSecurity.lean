/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.KZG
public import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.Negligible

/-!
# Tests and Non-Vacuity Witnesses for Computational KZG Security

Covers word-level KZG algorithms, algebraic bridges, and non-vacuity refutations for
`CslibFrontier.Crypto.Computational.KZG`:

1. **Concrete `ZMod 11` word-level check:** `kzgSetupWord` agreement with `kzgSRSToWord`.
2. **Non-vacuity refutations:** `not_tSDH_const` (`TSDH` fails on constant group parameters),
   `not_evalBindingSecure_brokenSRS` (`EvalBindingSecure` fails with probability `1` at
   `g1Tau = 0`), `not_evalBindingSecure_const` (`EvalBindingSecure` fails for `kzgHonestSetup`
   on fixed `d`), and `not_tSDH_testPairing` (`TSDH` fails on `testPairing` for every `setup` and
   `deg` via an input-reading adversary).
3. **Input-reading PPT witnesses and zero-advantage check:** `testPairingEvalBindingAdversary`
   reads `secParam`, `degree`, `groupParameters`, and `srs.g1Tau`, is certified as
   `EvalBindingAdversary.IsPPT`, and passes through `isPPT_evalBindingToTSDH`;
   `succProbability_evalBindingGame_trivialSameVal` checks zero win probability for a same-value
   adversary.
-/

public section

namespace CslibFrontierTests.Crypto.KZGSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open CslibFrontierTests.Crypto.KZG CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM Polynomial
open scoped ENNReal NNReal

section ConcreteZMod11

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

example :
    kzgSetupWord testPairing d11 3 7 =
      ⟨([1, 7, 5, 2] : List ℕ).map Nat.bits, Nat.bits 7,
        ([1, 7, 5, 2] : List ℕ).map Nat.bits⟩ := by
  rw [kzgSetupWord_eq_toWord]
  simp only [kzgSRSToWord, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
    primeFields, self, smul_eq_mul, mul_one, KZGSRSWord.mk.injEq]
  exact ⟨by decide, by decide, by decide⟩

end ConcreteZMod11

section NonVacuity

/-- `PairingGroupFamily.TSDH` fails for every constant group setup `fun _ => PMF.pure d`
(specializing `not_tSDH_const_group` at constant degree `fun _ => deg`). -/
theorem not_tSDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.TSDH (fun _ => PMF.pure d) (fun _ => deg) :=
  not_tSDH_const_group P d (fun _ => deg)

private def brokenEquivAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ d _ _ => pure ⟨0, 1, 0, 0, 1, P.G₀.generator d⟩

private theorem brokenEquivAdversary_isPPT (P : PairingGroupFamily) :
    (brokenEquivAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => EvalEquivocation.encode x.groupParameters <$>
      brokenEquivAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput =>
        pure ⟨P.G₀.encode x.groupParameters 0, 1, 0, P.G₀.encode x.groupParameters 0,
          1, P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)⟩ := by
    funext x
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
    simp only [brokenEquivAdversary, map_pure, EvalEquivocation.encode, ZMod.val_zero, ZMod.val_one]
  rw [EvalBindingAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  have hg0 := P.G₀.computableInPolyTime_encode_generator hd
  exact ((encEvalEquivocationWord_mk_polyTime h0 (.const 1) (.const 0) h0 (.const 1) hg0).of_enc_eq
    fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.EvalBindingSecure` fails with probability `1` on a degenerate SRS whose
trapdoor `G₁` point is `0` (`KZGSRS.setup P d deg 0`). -/
theorem not_evalBindingSecure_brokenSRS (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.EvalBindingSecure fun _ => PMF.pure ⟨d, deg, KZGSRS.setup P d deg 0⟩ := by
  intro hSec
  have hneg := hSec (brokenEquivAdversary P) (brokenEquivAdversary_isPPT P)
  have hne : (0 : ZMod (P.G₀.order d)) ≠ 1 := by
    have : Fact (1 < P.G₀.order d) := ⟨(P.G₀.prime_order d).one_lt⟩
    exact zero_ne_one
  have hv1 : kzgVerifySingle (KZGSRS.setup P d deg 0) 0 1 0 0 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hv2 : kzgVerifySingle (KZGSRS.setup P d deg 0) 0 1 1 (P.G₀.generator d) = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, zero_smul, zero_sub, one_smul]
    calc P.pair d (-P.G₀.generator d) (P.G₁.generator d)
        = P.pair d ((-1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((1 : ZMod (P.G₀.order d)) • P.G₁.generator d) := by
          rw [neg_one_smul, one_smul]
      _ = ((-1 : ZMod (P.G₀.order d)) * 1) • P.GT.generator d :=
          P.pair_smul_generator_smul_generator _ _
      _ = ((1 : ZMod (P.G₀.order d)) * -1) • P.GT.generator d := by ring_nf
      _ = P.pair d ((1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((-1 : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
          (P.pair_smul_generator_smul_generator _ _).symm
      _ = P.pair d (P.G₀.generator d) (-P.G₁.generator d) := by rw [one_smul, neg_one_smul]
  have hsucc (n : ℕ) :
      (P.evalBindingGame (fun _ => PMF.pure ⟨d, deg, KZGSRS.setup P d deg 0⟩)
        (brokenEquivAdversary P) n).succProbability = 1 := by
    simp [evalBindingGame, brokenEquivAdversary, Game.succProbability, hv1, hv2]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- `PairingGroupFamily.EvalBindingSecure` fails for `kzgHonestSetup` on any constant group `d`
(specializing `not_evalBindingSecure_kzgHonestSetup_const` at constant degree `fun _ => deg`). -/
theorem not_evalBindingSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.EvalBindingSecure (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg)) :=
  not_evalBindingSecure_kzgHonestSetup_const P d (fun _ => deg)

end NonVacuity

section Positive

/-- Trivial same-value adversary used to witness zero advantage in
`succProbability_evalBindingGame_trivialSameVal`. -/
@[expose] def trivialSameValAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ _ _ _ => pure ⟨0, 0, 0, 0, 0, 0⟩

theorem succProbability_evalBindingGame_trivialSameVal (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) (n : ℕ) :
    (P.evalBindingGame srsSetup (trivialSameValAdversary P) n).succProbability = 0 := by
  simp [evalBindingGame, trivialSameValAdversary, Game.succProbability]

/-- Input-reading `EvalBindingAdversary` on `testPairing` that uses `secParam`, `degree`,
`groupParameters`, and `srs.g1Tau` to emit an accepting equivocation with probability `1`. -/
@[expose] def testPairingEvalBindingAdversary : testPairing.EvalBindingAdversary :=
  fun n d deg srs =>
    let c : ZMod d.val := (n + deg : ℕ)
    pure ⟨c, srs.g1Tau + 1, c, 0, c + 1, 1⟩

private theorem testPairingEvalBindingAdversary_isPPT :
    testPairingEvalBindingAdversary.IsPPT := by
  have h :
      (fun x : testPairing.TSDHInput =>
        EvalEquivocation.encode x.groupParameters <$>
          testPairingEvalBindingAdversary x.secParam x.groupParameters x.degree x.srs) =
      fun x : testPairing.TSDHInput =>
        let q := x.groupParameters.val
        let c := (x.secParam + x.degree) % q
        let tau := Decoder.nat.decode
          (decodeKZGSRSWord (encKZGSRS testPairing x.groupParameters x.degree x.srs)).g1Tau
        let pt := (tau + 1) % q
        let v2 := (c + 1) % q
        pure ⟨c.bits, pt, c, (0 : ℕ).bits, v2, (1 % q).bits⟩ := by
    funext x
    have : Fact (1 < x.groupParameters.val) := ⟨x.groupParameters.property.one_lt⟩
    have htau : Decoder.nat.decode
        (decodeKZGSRSWord (encKZGSRS testPairing x.groupParameters x.degree x.srs)).g1Tau =
        x.srs.g1Tau.val := by
      simp only [decodeKZGSRSWord_encKZGSRS, kzgSRSToWord, testPairing,
        PairingGroupFamily.ofSmulGenerator, primeFields, self]
      exact ofBits_bits x.srs.g1Tau.val
    simp only [testPairingEvalBindingAdversary, map_pure, EvalEquivocation.encode, htau,
      testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, self, ZMod.val_natCast,
      ZMod.val_add, ZMod.val_zero, ZMod.val_one, Nat.mod_add_mod,
      Nat.mod_eq_of_lt x.groupParameters.property.one_lt]
  rw [EvalBindingAdversary.IsPPT, h]
  have hn := ComputableInPolyTime.unary_to_binary.comp
    (encTSDHInput_secParam_polyTime testPairing .id')
  have hdeg := ComputableInPolyTime.unary_to_binary.comp
    (encTSDHInput_degree_polyTime testPairing .id')
  have hd := encTSDHInput_groupParameters_polyTime testPairing .id'
  have hq := computableInPolyTime_val.comp hd
  have hc := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hn hdeg) hq
  have htau := Decoder.nat.computableInPolyTime.comp
    (encKZGSRSWord_g1Tau_polyTime
      (computableInPolyTime_decodeKZGSRSWord.comp (encTSDHInput_srs_polyTime testPairing .id')))
  have hpt := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' htau (.const 1)) hq
  have hv2 := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hc (.const 1)) hq
  have hcomm := hc.encoding_comp
  have h0 : ComputableInPolyTime (fun _ : testPairing.TSDHInput => (0 : ℕ).bits)
      testPairing.encTSDHInput encBits := .const _
  have h1 := (ComputableInPolyTime.binary_mod' (.const 1) hq).encoding_comp
  exact ((encEvalEquivocationWord_mk_polyTime hcomm hpt hc h0 hv2 h1).of_enc_eq
    fun _ => rfl).isPPTOn

/-- Input-reading `TSDHAdversary.IsPPT` witness obtained by running `evalBindingToTSDH` on
`testPairingEvalBindingAdversary`. -/
theorem isPPT_evalBindingToTSDH_testPairing :
    (testPairing.evalBindingToTSDH testPairingEvalBindingAdversary).IsPPT :=
  isPPT_evalBindingToTSDH testPairing testPairingEvalBindingAdversary_isPPT

/-- `PairingGroupFamily.TSDH` fails on `testPairing` for every `setup` and `deg`, witnessed by the
`srs.g1Tau`-reading reduction `evalBindingToTSDH testPairing testPairingEvalBindingAdversary`. -/
theorem not_tSDH_testPairing (setup : ℕ → PMF testPairing.G₀.Desc) (deg : ℕ → ℕ) :
    ¬ testPairing.TSDH setup deg := by
  intro hTSDH
  have hneg := hTSDH _ isPPT_evalBindingToTSDH_testPairing
  have hsucc (n : ℕ) :
      (testPairing.tsdhGame setup deg
        (testPairing.evalBindingToTSDH testPairingEvalBindingAdversary) n).succProbability = 1 := by
    simp [tsdhGame, evalBindingToTSDH, testPairingEvalBindingAdversary, kzgExtractTrapdoor,
      KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, self,
      Game.succProbability]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

end Positive

section ConcreteAndWordWitnesses

open Cslib.Probability.ControlTime

-- Fixed-group concrete `< 1` regime witness for typed `evalBindingGame`: uniform overheads
-- `(kGlue, sGlue, c, d)` depending only on `P` (hoisted outside `d₀`, `deg`, and `B`) map any
-- polynomially bounded `ControlProfile` `B` to a polynomially bounded wrapper profile
-- `W := keepPrepPostControlProfile kGlue sGlue c d B`. Gating the `WithinTSDHControl` cutoff
-- surface on all four axes (`k = 4`, `B'.tapes ≤ W.tapes`, `B'.states ≤ W.states`, and
-- `∀ m, B'.profile m ≤ W.profile m`) at `1 / 4` (requiring `4 ≤ P.G₀.order d₀` to sit above the
-- `1 / q` `zeroTauTSDHAdversary` floor) transfers at `n = 4` to `≤ 1 / 4 + 1 / 2 ^ 4 < 1`.
open scoped Classical in
private example (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (d₀ : P.G₀.Desc) (deg : ℕ → ℕ) (B : ControlProfile),
        PolynomiallyBounded B.profile →
        let W := keepPrepPostControlProfile kGlue sGlue c d B
        let ε : ℕ → ControlProfile → ℝ≥0 := fun k B' =>
          if k = 4 ∧ B'.tapes ≤ W.tapes ∧ B'.states ≤ W.states ∧
              ∀ m, B'.profile m ≤ W.profile m then (1 / 4 : ℝ≥0) else 1
        Game.SuccWithin (P.tsdhGame (fun _ => PMF.pure d₀) deg) (WithinTSDHControl P) ε →
          PolynomiallyBounded W.profile ∧
            ∀ (adversary : P.EvalBindingAdversary), WithinEvalBindingControl P 4 B adversary →
              (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
                adversary 4).succProbability ≤ (1 / 4 : ℝ≥0) + (1 / 2 ^ 4 : ℝ≥0) ∧
              (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
                adversary 4).succProbability < 1 := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hTyped⟩ :=
    exists_evalBinding_succWithin_of_tSDHControlWithin P
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  intro d₀ deg B hB W ε hTSDH
  refine ⟨polynomiallyBounded_keepPrepPostSteps hB, fun adv hw => ?_⟩
  have hle := hTyped _ deg ε hTSDH 4 B adv hw
  have hε : ε 4 W = 1 / 4 :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  change _ ≤ ε 4 W + (1 / 2 ^ 4 : ℝ≥0) at hle
  rw [hε] at hle
  exact ⟨hle, hle.trans_lt (kzgEvalBindingConcreteBound_lt_one (by decide) (by norm_num))⟩

-- Fixed-group concrete `< 1` regime witness for raw-word `evalBindingWordGame`: uniform overheads
-- `(kGlue, sGlue, c, d)` depending only on `(P, cm)` (hoisted outside `d₀`, `deg`, and `B`) lift
-- any polynomially bounded `B` to `W := keepPrepPostControlProfile kGlue sGlue c d B`, and gating
-- the `WithinTSDHControl` cutoff on all four axes (`k = 4`, `B'.tapes`, `B'.states`, `B'.profile`)
-- at `1 / 4` (intended for `4 ≤ P.G₀.order d₀`) transfers at `n = 4` to `≤ 1 / 4 + 1 / 2 ^ 4 < 1`.
open scoped Classical in
private example (P : PairingGroupFamily) (cm : CanonicalElemMembership P.G₀) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (d₀ : P.G₀.Desc) (deg : ℕ → ℕ) (B : ControlProfile),
        PolynomiallyBounded B.profile →
        let W := keepPrepPostControlProfile kGlue sGlue c d B
        let ε : ℕ → ControlProfile → ℝ≥0 := fun k B' =>
          if k = 4 ∧ B'.tapes ≤ W.tapes ∧ B'.states ≤ W.states ∧
              ∀ m, B'.profile m ≤ W.profile m then (1 / 4 : ℝ≥0) else 1
        Game.SuccWithin (P.tsdhGame (fun _ => PMF.pure d₀) deg) (WithinTSDHControl P) ε →
          PolynomiallyBounded W.profile ∧
            ∀ (adversary : P.EvalBindingWordAdversary),
              WithinEvalBindingWordControl P 4 B adversary →
              (P.evalBindingWordGame cm (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
                adversary 4).succProbability ≤ (1 / 4 : ℝ≥0) + (1 / 2 ^ 4 : ℝ≥0) ∧
              (P.evalBindingWordGame cm (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
                adversary 4).succProbability < 1 := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hWord⟩ :=
    exists_evalBindingWord_succWithin_of_tSDHControlWithin P cm
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  intro d₀ deg B hB W ε hTSDH
  refine ⟨polynomiallyBounded_keepPrepPostSteps hB, fun adv hw => ?_⟩
  have hle := hWord _ deg ε hTSDH 4 B adv hw
  have hε : ε 4 W = 1 / 4 :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  change _ ≤ ε 4 W + (1 / 2 ^ 4 : ℝ≥0) at hle
  rw [hε] at hle
  exact ⟨hle, hle.trans_lt (kzgEvalBindingConcreteBound_lt_one (by decide) (by norm_num))⟩

-- Input-reading `∀ n` witnesses for `WithinTSDHControl`, `WithinEvalBindingControl`, and
-- `WithinEvalBindingWordControl` on `testPairing`: `testPairingEvalBindingAdversary` reads
-- `secParam`, `degree`, `groupParameters`, and `srs.g1Tau`, and feeds all three resource classes
-- with polynomially bounded step profiles.
private example :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinTSDHControl testPairing n B
        (testPairing.evalBindingToTSDH testPairingEvalBindingAdversary)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinEvalBindingControl testPairing n B testPairingEvalBindingAdversary) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinEvalBindingWordControl testPairing n B fun n d deg srs =>
        EvalEquivocation.encode d <$> testPairingEvalBindingAdversary n d deg srs) :=
  ⟨exists_withinControlProfile_of_isPPTOn isPPT_evalBindingToTSDH_testPairing,
   exists_withinControlProfile_of_isPPTOn testPairingEvalBindingAdversary_isPPT,
   exists_withinControlProfile_of_isPPTOn testPairingEvalBindingAdversary_isPPT⟩

/-- Concrete fixed-group sharpness witness on `testPairing` at `d11` (`q = 11`): any finite-control
bound on `tsdhGame`, typed `evalBindingGame`, or raw-word `evalBindingWordGame` admitting the
`τ = 0` witnesses is refuted strictly below `1 / 11` (resp. `1 / 11 - 1 / 2 ^ 4 > 1 / 40`). -/
private example (deg : ℕ → ℕ) :
    (∃ B : ControlProfile, WithinTSDHControl testPairing 4 B (zeroTauTSDHAdversary testPairing) ∧
      ¬ Game.SuccWithin (testPairing.tsdhGame (fun _ => PMF.pure d11) deg)
          (WithinTSDHControl testPairing) (fun _ _ => (1 : ℝ≥0) / 12)) ∧
    (∃ B : ControlProfile,
      WithinEvalBindingControl testPairing 4 B (zeroTauEvalEquivocator testPairing) ∧
      ¬ Game.SuccWithin
          (testPairing.evalBindingGame (testPairing.kzgHonestSetup (fun _ => PMF.pure d11) deg))
          (WithinEvalBindingControl testPairing) (fun _ _ => (1 : ℝ≥0) / 40)) ∧
    (∃ B : ControlProfile,
      WithinEvalBindingWordControl testPairing 4 B (zeroTauEvalWordEquivocator testPairing) ∧
      ¬ Game.SuccWithin
          (testPairing.evalBindingWordGame testPairingCM
            (testPairing.kzgHonestSetup (fun _ => PMF.pure d11) deg))
          (WithinEvalBindingWordControl testPairing) (fun _ _ => (1 : ℝ≥0) / 40)) := by
  obtain ⟨B₁, _, hw₁⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_zeroTauTSDHAdversary testPairing)
  obtain ⟨B₂, _, hw₂⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_zeroTauEvalEquivocator testPairing)
  obtain ⟨B₃, _, hw₃⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_zeroTauEvalWordEquivocator testPairing)
  have h12 : (1 : ℝ≥0) / 12 < (testPairing.G₀.order d11 : ℝ≥0)⁻¹ := by
    change (1 : ℝ≥0) / 12 < (11 : ℝ≥0)⁻¹
    norm_num
  have h40 : (1 : ℝ≥0) / 40 < (testPairing.G₀.order d11 : ℝ≥0)⁻¹ - (1 / 2 ^ 4 : ℝ≥0) := by
    change (1 : ℝ≥0) / 40 < (11 : ℝ≥0)⁻¹ - (1 / 2 ^ 4 : ℝ≥0)
    rw [lt_tsub_iff_right]
    norm_num
  exact ⟨⟨B₁, hw₁ 4, not_tSDH_succWithin_const_lt testPairing d11 deg (hw₁ 4) h12⟩,
    ⟨B₂, hw₂ 4, not_evalBinding_succWithin_const_lt testPairing d11 deg (hw₂ 4) h40⟩,
    ⟨B₃, hw₃ 4, not_evalBindingWord_succWithin_const_lt testPairing testPairingCM d11 deg
      (hw₃ 4) h40⟩⟩

/-- Positive and negative raw-word witnesses for `evalBindingWordGame` on `testPairing`/`d11`:
`zeroTauEvalWordEquivocator` is strict PPT, lifts through `isPPT_evalBindingWordToTSDH`, and wins
with probability at least `1 / 11 - 1 / 2 ^ n`, while an off-range raw-word adversary emitting
non-canonical `commitment = (11 : ℕ).bits` is rejected with exact probability `0`. -/
private example (deg : ℕ → ℕ) (n : ℕ) :
    (zeroTauEvalWordEquivocator testPairing).IsPPT ∧
      (testPairing.evalBindingWordToTSDH testPairingCM
        (zeroTauEvalWordEquivocator testPairing)).IsPPT ∧
      ((11 : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) ≤
        (testPairing.evalBindingWordGame testPairingCM
          (testPairing.kzgHonestSetup (fun _ => PMF.pure d11) deg)
          (zeroTauEvalWordEquivocator testPairing) n).succProbability ∧
      (let badAdv : testPairing.EvalBindingWordAdversary :=
        fun _ _ _ _ => pure ⟨(11 : ℕ).bits, 1, 0, [], 1, (1 : ℕ).bits⟩
       badAdv.IsPPT ∧
         (testPairing.evalBindingWordGame testPairingCM
           (testPairing.kzgHonestSetup (fun _ => PMF.pure d11) deg)
           badAdv n).succProbability = 0) := by
  have hppt := isPPT_zeroTauEvalWordEquivocator testPairing
  refine ⟨hppt, testPairing.isPPT_evalBindingWordToTSDH testPairingCM hppt,
    inv_order_sub_le_succProbability_evalBindingWordGame_zeroTau testPairing testPairingCM
      d11 deg n, ?_, ?_⟩
  · exact (ComputableInPolyTime.const (encOut := encEvalEquivocationWord)
      ⟨(11 : ℕ).bits, 1, 0, [], 1, (1 : ℕ).bits⟩).isPPTOn
  · have hbad : testPairingCM.isElem d11 (11 : ℕ).bits = false := by
      simp only [testPairingCM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
        DecodablePrimeOrderGroupFamily.isElem,
        CslibFrontierTests.Crypto.Pairing.primeDecodableFields,
        CslibFrontierTests.Crypto.Pairing.primeDecode, d11]
      decide
    have hzero : (testPairing.evalBindingWordGame testPairingCM
        (testPairing.kzgHonestSetup (fun _ => PMF.pure d11) deg)
        (fun _ _ _ _ => pure ⟨(11 : ℕ).bits, 1, 0, [], 1, (1 : ℕ).bits⟩) n) = PMF.pure false := by
      simp only [evalBindingWordGame, kzgHonestSetup, kzgSampleInstance,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, kzgVerifySingleWord, hbad, Bool.false_and,
        Bool.false_eq_true, and_false, decide_false, PMF.bind_const]
    simp only [hzero, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero]

end ConcreteAndWordWitnesses

end CslibFrontierTests.Crypto.KZGSecurity
