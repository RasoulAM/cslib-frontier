/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.PCG
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control PCG security, reductions, and degenerate separations

Provides original library finite-control (`Probability.ControlTime.ControlProfile`,
`Cslib.Crypto.WithinDistinguisherControl`) reverse-sampleability lifts, asymptotic recovery, and
exact `= 1` degenerate-PCG refutation witnesses complementing Definitions 10–12 in
`CslibFrontier/Crypto/Computational/PCG.lean` (`#4088`, `#5285`).

## Main definitions

* `Cslib.Crypto.ReverseSampleableCorrelation.rsampleDist`: the reverse-sampled joint word
  distribution from Definition 11.
* `Cslib.Crypto.PCG.emptyPCG`, `Cslib.Crypto.emptyPairDist`: degenerate constant-empty `PCG`
  construction and universal length-zero distinguisher.

## Main results

* `Cslib.Crypto.ReverseSampleableCorrelation.rsampleDist_eq_dist_of_exact`,
  `Cslib.Crypto.ReverseSampleableCorrelation.ofExact_indistinguishableWithin`,
  `Cslib.Crypto.subfieldVOLECorrelation_indistinguishableWithin`: unconditional `0`-error concrete
  reverse-sampleability for exact correlations and `subfieldVOLECorrelation`.
* `Cslib.Crypto.PCG.isSecure_of_controlWithin`: asymptotic `PCG.IsSecure` recovery from
  concrete `WithinDistinguisherControl` bounds.
* `Cslib.Crypto.PCG.trivial_secureAt_of_controlWithin`: finite-control `PCG.trivial` reduction
  with adversary- and correlation-independent `prepareControlProfile` overheads.
* `Cslib.Crypto.isPPT_emptyPairDist`,
  `Cslib.Crypto.exists_withinDistinguisherControl_emptyPairDist`,
  `Cslib.Crypto.advantage_emptyPCG_realCorrelation_eq_one`,
  `Cslib.Crypto.advantage_emptyPCG_realView_false_eq_one`,
  `Cslib.Crypto.advantage_emptyPCG_realView_true_eq_one`,
  `Cslib.Crypto.not_indistinguishableWithin_emptyPCG_correct_of_lt_one`,
  `Cslib.Crypto.not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one`,
  `Cslib.Crypto.not_isSecure_emptyPCG`: exact `= 1` advantage bounds and universal refutations for
  `PCG.emptyPCG` on `subfieldVOLECorrelation`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §4.1 (Definitions 10–12, pp. 17–18, full version HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete reverse-sampleability, PCG finite-control bounds, and recovery -/

namespace ReverseSampleableCorrelation

/-- The framed joint distribution obtained by drawing `(r₀, r₁) ← C.sample n` and reverse-sampling
party `!known`'s output from party `known`'s output. -/
@[expose] noncomputable def rsampleDist (C : ReverseSampleableCorrelation) (known : Bool) (n : ℕ) :
    PMF (List Bool) :=
  ProbComp.eval do
    let (r0, r1) ← C.sample n
    if known then
      let r0' ← C.rsample true n r1
      return encProd encBits encBits (r0', r1)
    else
      let r1' ← C.rsample false n r0
      return encProd encBits encBits (r0, r1')

/-- Any exact reverse sampler agrees in `PMF` distribution with `C.dist`. -/
theorem rsampleDist_eq_dist_of_exact (C : ReverseSampleableCorrelation)
    (known : Bool) (n : ℕ)
    (hexact : ProbComp.eval (do
      let p ← C.sample n
      if known then
        let r0' ← C.rsample true n p.2
        return (r0', p.2)
      else
        let r1' ← C.rsample false n p.1
        return (p.1, r1')) = ProbComp.eval (C.sample n)) :
    C.rsampleDist known n = C.dist n := by
  have h1 : C.rsampleDist known n =
      (ProbComp.eval do
        let p ← C.sample n
        if known then
          let r0' ← C.rsample true n p.2
          return (r0', p.2)
        else
          let r1' ← C.rsample false n p.1
          return (p.1, r1')).map (encProd encBits encBits) := by
    cases known <;>
      simp only [rsampleDist, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [h1, hexact]
  rfl

/-- Any exact reverse sampler yields `0`-error concrete indistinguishability against arbitrary
adversary classes and resource predicates. -/
theorem ofExact_indistinguishableWithin {Resource : Type*}
    (C : CorrelationGenerator) (rsample : Bool → ℕ → List Bool → ProbComp (List Bool))
    (hPPT : ∀ known, IsPPTOn (encProd encUnary encBits) encBits fun p => rsample known p.1 p.2)
    (hexact : ∀ (known : Bool) (n : ℕ),
      ProbComp.eval (do
        let (r0, r1) ← C.sample n
        if known then
          let r0' ← rsample true n r1
          return (r0', r1)
        else
          let r1' ← rsample false n r0
          return (r0, r1')) = ProbComp.eval (C.sample n))
    (Within : ℕ → Resource → Distinguisher → Prop) (known : Bool) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((ReverseSampleableCorrelation.ofExact C rsample hPPT hexact).rsampleDist known n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : (ReverseSampleableCorrelation.ofExact C rsample hPPT hexact).rsampleDist known n =
      C.dist n := by
    simpa only [ReverseSampleableCorrelation.ofExact, CorrelationGenerator.dist] using
      rsampleDist_eq_dist_of_exact (ReverseSampleableCorrelation.ofExact C rsample hPPT hexact)
        known n (by simpa only [ReverseSampleableCorrelation.ofExact] using hexact known n)
  simp only [heq, Game.advantage_self, le_rfl]

end ReverseSampleableCorrelation

/-- `subfieldVOLECorrelation M hM` satisfies `0`-error concrete reverse-sampleability for arbitrary
adversary classes and resource predicates. -/
theorem subfieldVOLECorrelation_indistinguishableWithin {Resource : Type*}
    (M : ℕ → ℕ) (hM : ComputableInPolyTime M encUnary encUnary)
    (Within : ℕ → Resource → Distinguisher → Prop) (known : Bool) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((subfieldVOLECorrelation M hM).rsampleDist known n) (D n))
      (fun D n => distinguishingGame ((subfieldVOLECorrelation M hM).dist n) (D n))
      Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : (subfieldVOLECorrelation M hM).rsampleDist known n =
      (subfieldVOLECorrelation M hM).dist n :=
    ReverseSampleableCorrelation.rsampleDist_eq_dist_of_exact (subfieldVOLECorrelation M hM)
      known n (by
      simp only [subfieldVOLECorrelation_sample, subfieldVOLECorrelation_rsample]
      exact subfieldVOLECorrelation_rsample_exact M known n)
  simp only [heq, Game.advantage_self, le_rfl]

namespace PCG

/-- Recover asymptotic `G.IsSecure` (`Correct ∧ Secure`) from finite-control
`WithinDistinguisherControl` bounds whose error surfaces are negligible along every polynomially
bounded step profile. -/
theorem isSecure_of_controlWithin {C : ReverseSampleableCorrelation} (G : PCG C)
    {εC : ℕ → ControlProfile → ℝ≥0} {εS : Bool → ℕ → ControlProfile → ℝ≥0}
    (hC : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realCorrelation n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl εC)
    (hnegC : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εC n B)
    (hS : ∀ corrupt, Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realView corrupt n) (D n))
      (fun D n => distinguishingGame (G.idealView corrupt n) (D n))
      WithinDistinguisherControl (εS corrupt))
    (hnegS : ∀ corrupt (B : ControlProfile),
      PolynomiallyBounded B.profile → Negligible fun n => εS corrupt n B) :
    G.IsSecure :=
  ⟨indistinguishable_of_controlWithin hC hnegC, fun corrupt =>
    indistinguishable_of_controlWithin (hS corrupt) (hnegS corrupt)⟩

/-- Finite-control concrete security transfer for `PCG.trivial C`: lifts concrete
`WithinDistinguisherControl` reverse-sampleability bounds `(ε₀, ε₁)` to `PCG.trivial C` with
fixed, adversary- and correlation-independent `prepareControlProfile` overheads for `corrupt = true`
and `0` overhead for `corrupt = false`. -/
theorem trivial_secureAt_of_controlWithin :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (C : ReverseSampleableCorrelation) {ε₀ ε₁ : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame (C.rsampleDist false n) (D n))
          (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl ε₀ →
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame (C.rsampleDist true n) (D n))
          (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl ε₁ →
        ∀ corrupt : Bool,
          Game.IndistinguishableWithin
            (fun D n => distinguishingGame ((PCG.trivial C).realView corrupt n) (D n))
            (fun D n => distinguishingGame ((PCG.trivial C).idealView corrupt n) (D n))
            WithinDistinguisherControl
            fun n B =>
              if corrupt then ε₁ n (prepareControlProfile kGlue sGlue c d B) else ε₀ n B := by
  let dec := Decoder.pair Decoder.bits Decoder.bits
  let swap : ℕ × List Bool → List Bool := fun p =>
    let pair := dec.decode p.2
    encProd encBits encBits (pair.2, pair.1)
  have hswap : ComputableInPolyTime swap (encProd encUnary encBits) encBits := by
    have hdec := dec.computableInPolyTime
    realize_ppt [swap]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap, -⟩ := exists_withinDistinguisherControl_map hswap
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun C _ _ h₀ h₁ corrupt n B D hD => ?_⟩
  cases corrupt
  · have hL : (PCG.trivial C).realView false n = C.dist n := rfl
    have hR : (PCG.trivial C).idealView false n = C.rsampleDist false n := rfl
    dsimp only
    rw [hL, hR, Game.advantage_comm]
    exact h₀ n B D hD
  · let D' : Distinguisher := fun k w => D k (swap (k, w))
    have hD' : WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B) D' :=
      hwrap n B D hD
    have hL : distinguishingGame ((PCG.trivial C).realView true n) (D n) =
        distinguishingGame (C.dist n) (D' n) := by
      simp only [distinguishingGame_eq_bind, CorrelationGenerator.dist, PCG.realView,
        PCG.trivial, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, D',
        swap, dec.decode_enc]
    have hR : distinguishingGame ((PCG.trivial C).idealView true n) (D n) =
        distinguishingGame (C.rsampleDist true n) (D' n) := by
      simp only [distinguishingGame_eq_bind, ReverseSampleableCorrelation.rsampleDist,
        PCG.idealView, PCG.trivial, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, D', swap, dec.decode_enc]
    dsimp only
    simpa only [hL, hR, Game.advantage_comm, ↓reduceIte] using h₁ n _ D' hD'

/-! ### 2. Degenerate `PCG` sharpness (`= 1`) and universal refutations -/

/-- Degenerate constant-empty PCG producing `([], [])` seeds and `[]` expanded outputs. -/
@[expose] def emptyPCG (C : ReverseSampleableCorrelation) : PCG C where
  gen := fun _ => pure ([], [])
  isPPT_gen := by realize_ppt
  expand := fun _ _ _ => []
  polyTime_expand := fun _ => by realize_ppt

end PCG

/-- Deterministic polynomial-time pair-emptiness distinguisher inspecting whether the first
(`snd = false`) or second (`snd = true`) coordinate of a framed pair is empty. -/
noncomputable def emptyPairDist (snd : Bool) : Distinguisher :=
  let dec := Decoder.pair Decoder.bits Decoder.bits
  fun _ w => pure ((if snd then (dec.decode w).2 else (dec.decode w).1).length == 0)

/-- Uniform strict-PPT certificate for `emptyPairDist`. -/
theorem isPPT_emptyPairDist (snd : Bool) : IsPPT encBool (emptyPairDist snd) := by
  let dec := Decoder.pair Decoder.bits Decoder.bits
  have hdec := dec.computableInPolyTime
  cases snd <;> realize_ppt [emptyPairDist]

/-- Finite-control profile witness for `emptyPairDist`. -/
theorem exists_withinDistinguisherControl_emptyPairDist (snd : Bool) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (emptyPairDist snd) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_emptyPairDist snd).on

/-- `emptyPCG` separates `realCorrelation` from `subfieldVOLECorrelation.dist` with exact advantage
`1` at every `n` satisfying `1 ≤ M n`. -/
theorem advantage_emptyPCG_realCorrelation_eq_one {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) {n : ℕ} (hMpos : 1 ≤ M n) :
    Game.advantage
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realCorrelation n)
          (emptyPairDist false n))
        (distinguishingGame ((subfieldVOLECorrelation M hM).dist n)
          (emptyPairDist false n)) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [distinguishingGame_eq_bind, PCG.realCorrelation, PCG.emptyPCG, emptyPairDist,
      Decoder.decode_enc]
    rfl
  · supp_cases hb [distinguishingGame_eq_bind, CorrelationGenerator.dist,
      subfieldVOLECorrelation_sample, BitString.eval_sampleList, emptyPairDist]
      with ⟨_, ⟨_, ⟨u, hu, _, _, _, _, rfl⟩, rfl⟩, rfl⟩
    have := BitString.length_of_mem_support_uniformList hu
    simp only [Decoder.decode_enc, Bool.false_eq_true, ↓reduceIte, List.length_append,
      beq_eq_false_iff_ne, ne_eq]
    omega

/-- `emptyPCG` separates `realView false` from `idealView false` on `subfieldVOLECorrelation` with
exact advantage `1` whenever `1 ≤ n`. -/
theorem advantage_emptyPCG_realView_false_eq_one {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) {n : ℕ} (hpos : 1 ≤ n) :
    Game.advantage
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView false n)
          (emptyPairDist true n))
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView false n)
          (emptyPairDist true n)) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [distinguishingGame_eq_bind, PCG.realView, PCG.emptyPCG, emptyPairDist,
      Decoder.decode_enc]
    rfl
  · supp_cases hb [distinguishingGame_eq_bind, PCG.idealView, subfieldVOLECorrelation_rsample,
      PCG.emptyPCG, Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList, emptyPairDist]
      with ⟨_, ⟨_, ⟨delta, hd, rfl⟩, rfl⟩, rfl⟩
    have := BitString.length_of_mem_support_uniformList hd
    simp only [Decoder.decode_enc, List.length_append, beq_eq_false_iff_ne, ne_eq]
    omega

/-- `emptyPCG` separates `realView true` from `idealView true` on `subfieldVOLECorrelation` with
exact advantage `1` at every `n` satisfying `1 ≤ M n`. -/
theorem advantage_emptyPCG_realView_true_eq_one {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) {n : ℕ} (hMpos : 1 ≤ M n) :
    Game.advantage
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView true n)
          (emptyPairDist true n))
        (distinguishingGame ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView true n)
          (emptyPairDist true n)) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [distinguishingGame_eq_bind, PCG.realView, PCG.emptyPCG, emptyPairDist,
      Decoder.decode_enc]
    rfl
  · supp_cases hb [distinguishingGame_eq_bind, PCG.idealView, subfieldVOLECorrelation_rsample,
      PCG.emptyPCG, ↓reduceIte, BitString.eval_sampleList, emptyPairDist]
      with ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    have := BitString.length_of_mem_support_uniformList hu
    simp only [Decoder.decode_enc, List.length_append, beq_eq_false_iff_ne, ne_eq]
    omega

/-- Concrete refutation of `PCG.Correct` for `PCG.emptyPCG (subfieldVOLECorrelation M hM)` at
every bound `ε n₀ r₀ < 1`, whenever `1 ≤ M n₀` and `Within n₀ r₀ (emptyPairDist false)`. -/
theorem not_indistinguishableWithin_emptyPCG_correct_of_lt_one {Resource : Type*} {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hMpos : 1 ≤ M n₀)
    (hWithin : Within n₀ r₀ (emptyPairDist false)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realCorrelation n) (D n))
        (fun D n => distinguishingGame ((subfieldVOLECorrelation M hM).dist n) (D n))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ r₀ (emptyPairDist false) hWithin
    (by simpa only [advantage_emptyPCG_realCorrelation_eq_one hM hMpos] using hlt)

/-- Concrete refutation of `PCG.SecureAt corrupt` for `PCG.emptyPCG (subfieldVOLECorrelation M hM)`
at every bound `ε n₀ r₀ < 1`, whenever `1 ≤ M n₀` (`corrupt = true`) or `1 ≤ n₀`
(`corrupt = false`) and `Within n₀ r₀ (emptyPairDist true)`. -/
theorem not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one {Resource : Type*} {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) (corrupt : Bool)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource}
    (hpos : if corrupt then 1 ≤ M n₀ else 1 ≤ n₀)
    (hWithin : Within n₀ r₀ (emptyPairDist true)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView corrupt n) (D n))
        (fun D n => distinguishingGame
          ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView corrupt n) (D n))
        Within ε := by
  have h1 : Game.advantage
      (distinguishingGame
        ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).realView corrupt n₀)
        (emptyPairDist true n₀))
      (distinguishingGame
        ((PCG.emptyPCG (subfieldVOLECorrelation M hM)).idealView corrupt n₀)
        (emptyPairDist true n₀)) = 1 := by
    cases corrupt
    · exact advantage_emptyPCG_realView_false_eq_one hM hpos
    · exact advantage_emptyPCG_realView_true_eq_one hM hpos
  exact Game.IndistinguishableWithin.not_of_lt n₀ r₀ (emptyPairDist true) hWithin (h1 ▸ hlt)

/-- Asymptotic non-vacuity refutation: `PCG.emptyPCG (subfieldVOLECorrelation M hM)` fails
`Correct`, `SecureAt false`, and `SecureAt true` whenever `1 ≤ M n` holds frequently. -/
theorem not_isSecure_emptyPCG {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary)
    (hMfreq : ∃ᶠ n in Filter.atTop, 1 ≤ M n) :
    let G := PCG.emptyPCG (subfieldVOLECorrelation M hM)
    ¬ G.Correct ∧ ¬ G.SecureAt false ∧ ¬ G.SecureAt true := by
  intro G
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact not_negligible_of_frequently_ge one_ne_zero
      (hMfreq.mono fun _ hn => (advantage_emptyPCG_realCorrelation_eq_one hM hn).ge)
      (h _ (isPPT_emptyPairDist _))
  · exact not_negligible_of_eventually_eq_one
      ((Filter.eventually_ge_atTop 1).mono fun _ =>
        advantage_emptyPCG_realView_false_eq_one hM)
      (h _ (isPPT_emptyPairDist _))
  · exact not_negligible_of_frequently_ge one_ne_zero
      (hMfreq.mono fun _ hn => (advantage_emptyPCG_realView_true_eq_one hM hn).ge)
      (h _ (isPPT_emptyPairDist _))

end Cslib.Crypto
