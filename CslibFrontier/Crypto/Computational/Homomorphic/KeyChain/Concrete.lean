/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.PolyTime
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.Game
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.PolyTime
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Finite-control concrete security and boundary separations for acyclic key chains

Lifts the concrete dyadic hybrid identity `Scheme.publicKeyChainHybrid_advantage_linkAdversary` and
fixed-coordinate bit-hybrid law `Scheme.eval_linkAdversaryAt`
(`CslibFrontier/Crypto/Computational/Homomorphic/KeyChain/Reduction/Game.lean`) to uniform
finite-control `Game.IndistinguishableWithin` security guarantees against
`Encryption.WithinStageControl` (`CslibFrontier/Crypto/Computational/Encryption/StageControl.lean`)
and recovers the asymptotic negligible advantage theorem when concrete IND-CPA error is negligible
on polynomially bounded stage control profiles (`#4088`, `#5285`).

All finite-control overheads `(kC, sC, cC, dC, kG, sG, cG, dG)` are constructed internally from
the uniform strict-PPT certificates of `E.keyGen`, `E.encrypt`, and the unary schedules,
independent of both the key-chain distinguisher and the security parameter. These finite-control
lifts, boundary lemmas, and concrete separation theorems are original library infrastructure and
results rather than a formalization of `[Gentry2009]` Section 2, Theorem 4's literal loss or
relative runtime (the concrete bound incurs `dyadicSize` rounding, covers acyclic public key
chains only, and pays polynomial-in-`tTest` overhead in `keyChainGuessSteps`); `[Gentry2009]` §2
and `[BonehShoup2023]` §§3.11, 11.2 are cited solely for the underlying key-chain construction,
indistinguishability game, and single-challenge IND-CPA notions.

It also establishes:
* Unconditional zero-advantage boundary when supported secret keys are empty (`keys.2 = []`)
  without encryption security or efficiency assumptions;
* Advantage-`1` violation against `plaintextChainScheme` (which sets `permitted _ _ := False`, so
  `decrypt_evaluate` holds vacuously while `decrypt_encrypt` is non-vacuous);
* Quantitative depth-amplification separation via `leakyChainScheme k` (using
  `Encryption.leakyBitEncrypt k`, which is not decryptable for `k ≥ 1`): every finite-control
  single-challenge IND-CPA adversary (`WithinStageControl encBool`) has base advantage at most
  `2⁻ᵏ`, while a fixed finite-control distinguisher `anyTrueLinkTest` achieves exact public
  key-chain advantage `1 - (1 - 2⁻ᵏ) ^ D`.

## Main definitions

* `Cslib.Crypto.Homomorphic.encKeyChainTestInput`: canonical `(1ⁿ, (pks, links))` input encoding
  for public key-chain tests.
* `Cslib.Crypto.Homomorphic.Scheme.WithinKeyChainTestControl`: finite-control `ControlProfile`
  admissibility predicate for public key-chain tests.
* `Cslib.Crypto.Homomorphic.Scheme.keyChainGuessSteps`,
  `Cslib.Crypto.Homomorphic.Scheme.linkAdversaryControlProfile`: lifted finite-control step
  schedule and `Encryption.StageControlProfile` for `Scheme.linkAdversary` and
  `Scheme.linkAdversaryAt`.
* `Cslib.Crypto.Homomorphic.Scheme.anyTrueLinkTest`: deterministic test detecting any `[true]`
  ciphertext in the encrypted links.
* `Cslib.Crypto.Homomorphic.Scheme.plaintextChainScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.leakyChainScheme`: concrete separation schemes.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.polynomiallyBounded_keyChainGuessSteps`: polynomial closure of
  the lifted guess-stage step schedule.
* `Cslib.Crypto.Homomorphic.Scheme.exists_withinControlProfile_guessLink`,
  `Cslib.Crypto.Homomorphic.Scheme.exists_withinStageControl_linkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.exists_withinStageControl_linkAdversaryAt`: adversary- and
  parameter-uniform finite-control lifts for `guessLink`, `linkAdversary`, and `linkAdversaryAt`.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_indistinguishableWithin`: concrete
  finite-control key-chain indistinguishability with explicit `(dyadicSize (depth n)) *
  dyadicSize (capacity n)` transfer loss.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyLinkHybrid_indistinguishableWithin`: tight `1×`
  concrete bit-hybrid indistinguishability via `linkAdversaryAt`.
* `Cslib.Crypto.Homomorphic.Scheme.negligible_publicKeyChainHybrid_of_controlWithin`: asymptotic
  recovery of negligible key-chain advantage from negligible finite-control IND-CPA bounds.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_zero_width_indistinguishableWithin`:
  unconditional zero-advantage boundary for empty supported secrets.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_anyTrueLinkTest`,
  `Cslib.Crypto.Homomorphic.Scheme.correct_plaintextChainScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_publicKeyChainHybrid_plaintext_eq_one`,
  `Cslib.Crypto.Homomorphic.Scheme.not_publicKeyChainHybrid_indistinguishableWithin_plaintext`:
  advantage-`1` concrete refutation on `plaintextChainScheme`.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_leakyChainKeyGen`,
  `Cslib.Crypto.Homomorphic.Scheme.leakyChainScheme_indcpa_indistinguishableWithin`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_publicKeyChainHybrid_leaky_eq`,
  `Cslib.Crypto.Homomorphic.Scheme.not_publicKeyChainHybrid_indistinguishableWithin_leaky`:
  single-challenge `2⁻ᵏ` vs. depth-amplified `1 - (1 - 2⁻ᵏ) ^ D` concrete separation.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009], Section 2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 3.11 and 11.2.
-/

public section

namespace Cslib.Crypto.Homomorphic

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Canonical encoded input `(1ⁿ, (publicKeys, encryptedLinks))` for a public key-chain
distinguisher: `n` is framed in unary by the outer `encProd`, `publicKeys` is a framed list of
framed bit words (`encList encBits`, framed by the inner `encProd`), and `encryptedLinks` is the
unframed outer second component encoded via `encKeyChainLinks` (with each link framed and each
ciphertext word framed inside). -/
abbrev encKeyChainTestInput :
    ℕ × (List (List Bool) × List (List (List Bool))) ↪ List Bool :=
  encProd encUnary (encProd (encList encBits) encKeyChainLinks)

namespace Scheme

/-! ### Finite-control predicates, step schedules, and reduction profiles -/

section ControlProfiles

/-- A public key-chain distinguisher runs within finite-control profile `B : ControlProfile`
(`B.tapes`, `B.states`, and encoded-input-length step schedule `B.profile`). -/
abbrev WithinKeyChainTestControl (_n : ℕ) (B : ControlProfile)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) : Prop :=
  WithinControlProfile encKeyChainTestInput encBool _n B fun p => test p.1 p.2

/-- Lifted halting step schedule for `Scheme.guessLink` around a key-chain test having step
schedule `tTest`, with internal simulation glue constants `(c, d)`. -/
@[expose] def keyChainGuessSteps (c d : ℕ) (tTest : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (seqTime (gluePoly c d) (Encryption.twoStageStep1 c d tTest)) (gluePoly c d)

/-- Lifted two-stage finite-control profile for `Scheme.linkAdversary` and
`Scheme.linkAdversaryAt` given key-chain test profile `B`. -/
@[expose] def linkAdversaryControlProfile (kC sC cC dC kG sG cG dG : ℕ)
    (B : ControlProfile) : Encryption.StageControlProfile where
  choose := ⟨kC, sC, gluePoly cC dC⟩
  guess := ⟨B.tapes + kG, B.states + sG, keyChainGuessSteps cG dG B.profile⟩

/-- Polynomial closure of `keyChainGuessSteps`. -/
theorem polynomiallyBounded_keyChainGuessSteps {c d : ℕ} {tTest : ℕ → ℕ}
    (ht : PolynomiallyBounded tTest) :
    PolynomiallyBounded (keyChainGuessSteps c d tTest) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime hg (Encryption.polynomiallyBounded_twoStageStep1 ht)) hg

/-- Uniform finite-control realization of `E.guessLink test` with adversary- and
parameter-independent overheads `(kG, sG, cG, dG)`. -/
theorem exists_withinControlProfile_guessLink {E : Scheme}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b)) :
    ∃ kG sG cG dG : ℕ, 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        WithinControlProfile Encryption.encGuessInput encBool n
          ⟨B.tapes + kG, B.states + sG, keyChainGuessSteps cG dG B.profile⟩
          (fun ⟨m, state, ct⟩ => E.guessLink test m state ct) := by
  let samp : ℕ × List Bool × List Bool →
      ProbComp (Bool × (ℕ × (List (List Bool) × List (List (List Bool))))) := fun x => do
    let ctx := linkStateDecoder.decode x.2.1
    if ctx.active then
      let target := (ctx.challengePk, List.replicate ctx.predecessor.2.length false)
      let links ← E.spliceEncryptedKeyLink x.1 ctx.before ctx.predecessor target ctx.after
        ctx.bitIndex x.2.2
      pure (true, (x.1, ((ctx.before ++ ctx.predecessor :: target :: ctx.after).map Prod.fst,
        links)))
    else pure (false, (x.1, ([], [])))
  have hsamp : IsPPTOn Encryption.encGuessInput (encProd encBool encKeyChainTestInput) samp := by
    realize_ppt [samp]
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := Encryption.exists_keep_prep_controlTime
    (ComputableInPolyTime.snd encBool encKeyChainTestInput)
  have hpost_ppt : ComputableInPolyTime
      (fun w : (Bool × (ℕ × (List (List Bool) × List (List (List Bool))))) × Bool =>
        w.1.1 && w.2)
      (encProd (encProd encBool encKeyChainTestInput) encBool) encBool := by realize_ppt
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_pure_controlTime hpost_ppt
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + (t₂ + t₁ + 2) + 2, s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates,
    c, d, by omega, by omega, fun n B test htest => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hs2 := (h2 htest).mono le_rfl le_rfl fun _ =>
    Encryption.twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs12 := hs1.bind_seqTime (Encryption.twoStageStep1_mono c d B.profile) hs2
  have hs3 := h3.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := hs12.bind_seqTime (gluePoly_mono_right c d) hs3
  refine ((hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_)
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only [guessLink, samp]
    cases (linkStateDecoder.decode x.2.1).active
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, Bool.false_and,
        PMF.bind_const]
    · simp [ProbComp.eval_bind]

private theorem exists_withinStageControl_of_dummy {E : Scheme}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {A : (ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) →
      Encryption.Adversary}
    {choose : ℕ → List Bool → ProbComp (Encryption.ChoiceOut Bool)}
    (hA : ∀ test, A test = ⟨choose, E.guessLink test⟩)
    (hppt : ∀ dummy : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool,
      IsPPTOn encKeyChainTestInput encBool (fun p => dummy p.1 p.2) → (A dummy).IsPPT) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        Encryption.WithinStageControl encBool n
          (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B) (A test) := by
  let dummy : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool :=
    fun _ _ => pure false
  have hdummy : IsPPTOn encKeyChainTestInput encBool (fun p => dummy p.1 p.2) := by
    dsimp only [dummy]; realize_ppt
  have hchoose : Probability.IsPPT (Encryption.encChoiceOut encBool) choose := by
    simpa [hA dummy] using (hppt dummy hdummy).choose
  obtain ⟨kC, sC, cC, dC, hcC, hdC, hchooseCtrl⟩ :=
    exists_computesInControlTimeOn_of_isPPTOn hchoose.on
  obtain ⟨kG, sG, cG, dG, hcG, hdG, hguessCtrl⟩ := exists_withinControlProfile_guessLink hencrypt
  exact ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, fun n B test htest => by
    rw [hA test]; exact ⟨hchooseCtrl, hguessCtrl n B test htest⟩⟩

/-- Uniform finite-control realization of `E.linkAdversary depth capacity test` with
distinguisher- and parameter-independent overheads `(kC, sC, cC, dC, kG, sG, cG, dG)`. -/
theorem exists_withinStageControl_linkAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        Encryption.WithinStageControl encBool n
          (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B)
          (E.linkAdversary depth capacity test) :=
  exists_withinStageControl_of_dummy hencrypt (fun _ => rfl) fun _ hd =>
    isPPT_linkAdversary hkeyGen hencrypt hd hdepth hcapacity

/-- Uniform finite-control realization of the fixed-coordinate reduction
`E.linkAdversaryAt beforeCount afterCount bitIndex test`. -/
theorem exists_withinStageControl_linkAdversaryAt {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {beforeCount afterCount bitIndex : ℕ → ℕ}
    (hbefore : ComputableInPolyTime beforeCount encUnary encUnary)
    (hafter : ComputableInPolyTime afterCount encUnary encUnary)
    (hindex : ComputableInPolyTime bitIndex encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        Encryption.WithinStageControl encBool n
          (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B)
          (E.linkAdversaryAt beforeCount afterCount bitIndex test) :=
  exists_withinStageControl_of_dummy hencrypt (fun _ => rfl) fun _ hd =>
    isPPT_linkAdversaryAt hkeyGen hencrypt hd hbefore hafter hindex

end ControlProfiles

/-! ### Concrete finite-control key-chain indistinguishability and asymptotic recovery -/

section ConcreteSecurity

/-- **Concrete finite-control key-chain security.** If base `INDCPA` holds concretely against
`Encryption.WithinStageControl encBool` at error surface `ε`, `E.keyGen` and `E.encrypt` are
uniform strict PPT, supported base secrets share length `width n ≤ capacity n`, and `depth` and
`capacity` are polynomial-time unary schedules, then fixed adversary-independent overheads lift `ε`
to concrete `WithinKeyChainTestControl` indistinguishability of real vs. zero-link public key
chains with explicit `(dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n)` transfer loss. -/
theorem publicKeyChainHybrid_indistinguishableWithin {E : Scheme}
    {width depth capacity : ℕ → ℕ} {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      (Encryption.WithinStageControl encBool) ε)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ,
      Game.IndistinguishableWithin
        (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
        (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))
        WithinKeyChainTestControl
        fun n B =>
          (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
            ε n (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B) := by
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, -, -, -, -, hwrap⟩ :=
    exists_withinStageControl_linkAdversary hkeyGen hencrypt hdepth hcapacity
  refine ⟨kC, sC, cC, dC, kG, sG, cG, dG, fun n B test htest => ?_⟩
  rw [E.publicKeyChainHybrid_advantage_linkAdversary depth capacity test n (width n)
    (hwidth n) (hcapacity_le n)]
  exact mul_le_mul_of_nonneg_left
    (hcpa n _ (E.linkAdversary depth capacity test) (hwrap n B test htest)) zero_le

/-- **Tight `1×` concrete bit-hybrid indistinguishability.** At any polynomial-time coordinate
`(beforeCount n, afterCount n, bitIndex n)`, adjacent bit hybrids of `publicKeyLinkHybrid` are
indistinguishable within `1 × ε n (linkAdversaryControlProfile ... B)`: for `bitIndex n < width n`
this transfers from `linkAdversaryAt`, and for `width n ≤ bitIndex n` the two hybrids have the
same distribution. -/
theorem publicKeyLinkHybrid_indistinguishableWithin {E : Scheme}
    {width beforeCount afterCount bitIndex : ℕ → ℕ}
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      (Encryption.WithinStageControl encBool) ε)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbefore : ComputableInPolyTime beforeCount encUnary encUnary)
    (hafter : ComputableInPolyTime afterCount encUnary encUnary)
    (hindex : ComputableInPolyTime bitIndex encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ,
      Game.IndistinguishableWithin
        (fun test n =>
          ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n) >>=
            test n))
        (fun test n =>
          ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n)
            (bitIndex n + 1) >>= test n))
        WithinKeyChainTestControl
        fun n B => ε n (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B) := by
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, -, -, -, -, hwrap⟩ :=
    exists_withinStageControl_linkAdversaryAt hkeyGen hencrypt hbefore hafter hindex
  refine ⟨kC, sC, cC, dC, kG, sG, cG, dG, fun n B test htest => ?_⟩
  by_cases hi : bitIndex n < width n
  · have hf := E.eval_linkAdversaryAt beforeCount afterCount bitIndex test n (width n) false
      (hwidth n)
    have ht := E.eval_linkAdversaryAt beforeCount afterCount bitIndex test n (width n) true
      (hwidth n)
    simp only [hi, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hf ht
    have hadv : Game.advantage
        (ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n) >>=
          test n))
        (ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n + 1) >>=
          test n)) =
        Encryption.advantage
          (Encryption.game E.keyGen E.encrypt
            (E.linkAdversaryAt beforeCount afterCount bitIndex test)) n := by
      rw [Encryption.advantage, hf, ht]
    rw [hadv]
    exact hcpa n _ _ (hwrap n B test htest)
  · have hle : width n ≤ bitIndex n := Nat.le_of_not_lt hi
    have hcongr :
        ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n)) =
          ProbComp.eval
            (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n + 1)) := by
      simp only [publicKeyLinkHybrid, ProbComp.eval_bind]
      congr 1 with next : 1
      congr 1 with before : 1
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pred hpred => ?_
      have hp : pred.2.length ≤ bitIndex n := (hwidth n pred hpred).le.trans hle
      simp only [encryptKeyLinkHybrid, encryptBitsHybrid, Nat.min_eq_right hp,
        Nat.min_eq_right (hp.trans (Nat.le_succ _)), List.drop_eq_nil_of_le hp,
        List.drop_eq_nil_of_le (hp.trans (Nat.le_succ _))]
    simp [ProbComp.eval_bind, hcongr]

/-- Recover uniform strict-PPT asymptotic key-chain indistinguishability
(`Scheme.negligible_publicKeyChainHybrid` conclusion) from concrete finite-control base IND-CPA
security whose error surface is negligible along every polynomially bounded
`StageControlProfile`. -/
theorem negligible_publicKeyChainHybrid_of_controlWithin {E : Scheme}
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      (Encryption.WithinStageControl encBool) ε)
    (hneg : ∀ S : Encryption.StageControlProfile,
      PolynomiallyBounded S.choose.profile → PolynomiallyBounded S.guess.profile →
        Negligible fun n => ε n S)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {width depth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn encKeyChainTestInput encBool (fun p => test p.1 p.2)) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))) := by
  obtain ⟨c, d, hcapacity, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  have hwidth_le (n : ℕ) : width n ≤ c * (n + 1) ^ d := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hconc⟩ :=
    publicKeyChainHybrid_indistinguishableWithin hcpa hkeyGen hencrypt hwidth hwidth_le hdepth
      hcapacity
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinControlProfile_of_isPPTOn htest
  let prof := linkAdversaryControlProfile kC sC cC dC kG sG cG dG B
  have hchoosePoly : PolynomiallyBounded prof.choose.profile := polynomiallyBounded_gluePoly cC dC
  have hguessPoly : PolynomiallyBounded prof.guess.profile :=
    polynomiallyBounded_keyChainGuessSteps hBpoly
  have hεNeg := hneg prof hchoosePoly hguessPoly
  have hd : PolynomiallyBounded (fun n => dyadicSize (depth n)) :=
    dyadicSize_polynomiallyBounded.comp hdepth.polynomiallyBounded
  have hc : PolynomiallyBounded (fun n => dyadicSize (c * (n + 1) ^ d)) :=
    dyadicSize_polynomiallyBounded.comp hcapacity.polynomiallyBounded
  negligible using fun n => hconc n B test (hBwithin n)

end ConcreteSecurity

/-! ### Unconditional zero boundaries and concrete depth-amplification separations -/

section BoundariesAndSeparations

/-- When every supported secret key is empty, real vs. zero key chains are unconditionally
`0`-indistinguishable against all `WithinKeyChainTestControl` adversaries, without encryption
security or efficiency hypotheses. -/
theorem publicKeyChainHybrid_zero_width_indistinguishableWithin (E : Scheme) (depth : ℕ → ℕ)
    (hempty : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2 = []) :
    Game.IndistinguishableWithin
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))
      WithinKeyChainTestControl (fun _ _ => 0) := by
  intro n _ test _
  have heq := E.eval_publicKeyChainHybrid_of_secret_empty n (depth n) (depth n) (hempty n)
  simp only [ProbComp.eval_bind, heq]
  simp

/-- Simple deterministic public key-chain distinguisher returning `true` iff any encrypted link
contains `[true]`. -/
@[expose] def anyTrueLinkTest :
    ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool :=
  fun _ artifact => pure (artifact.2.any fun link => link.contains [true])

/-- `anyTrueLinkTest` is uniformly strict PPT on `encKeyChainTestInput`. -/
theorem isPPTOn_anyTrueLinkTest :
    IsPPTOn encKeyChainTestInput encBool (fun p => anyTrueLinkTest p.1 p.2) := by
  unfold anyTrueLinkTest
  realize_ppt

/-- Deterministic counterexample scheme with `1`-bit secret key `[true]`, plaintext-revealing
encryption `[bit]`, and `permitted _ _ := False` (so `decrypt_evaluate` is vacuous). -/
@[expose] def plaintextChainScheme : Scheme where
  keyGen _ := pure ([], [true])
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

/-- `plaintextChainScheme` satisfies `Scheme.Correct`: `decrypt_encrypt` holds for `[bit]` while
`decrypt_evaluate` holds vacuously because `permitted _ _ := False`. -/
theorem correct_plaintextChainScheme : plaintextChainScheme.Correct where
  decrypt_encrypt _ _ _ b c hc := by
    simp only [plaintextChainScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    rfl
  decrypt_evaluate _ _ _ _ hperm := False.elim hperm

private theorem eval_generateKeys_const_true (E : Scheme)
    (hkg : ∀ n, E.keyGen n = pure ([], [true])) (n depth : ℕ) :
    ProbComp.eval (E.generateKeys n depth) =
      PMF.pure (List.replicate (depth + 1) ([], [true])) := by
  simp only [generateKeys, hkg, OracleComp.replicate, List.mapM_pure, List.map_const',
    List.length_replicate, ProbComp.eval_pure]

/-- For any positive depth `1 ≤ D`, `anyTrueLinkTest` distinguishes real vs. zero key chains of
`plaintextChainScheme` with advantage `1`. -/
theorem advantage_publicKeyChainHybrid_plaintext_eq_one (n D : ℕ) (hD : 1 ≤ D) :
    Game.advantage
      (ProbComp.eval (plaintextChainScheme.publicKeyChainHybrid n D D >>= anyTrueLinkTest n))
      (ProbComp.eval (plaintextChainScheme.publicKeyChainHybrid n D 0 >>= anyTrueLinkTest n)) =
      1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hkg := eval_generateKeys_const_true plaintextChainScheme (fun _ => rfl) n (d + 1)
  have hzip : (List.replicate (d + 2) (([], [true]) : List Bool × List Bool)).zip
      (List.replicate (d + 2) (([], [true]) : List Bool × List Bool)).tail =
      List.replicate (d + 1) (([], [true]), ([], [true])) := by
    rw [show (List.replicate (d + 2) (([], [true]) : List Bool × List Bool)).tail =
        List.replicate (d + 1) ([], [true]) from rfl,
      List.zip_replicate, Nat.min_eq_right (Nat.le_succ _)]
  have hmapM (f : (List Bool × List Bool) × (List Bool × List Bool) → ProbComp (List (List Bool)))
      (c : Bool) (hf : f (([], [true]), ([], [true])) = pure [[c]]) :
      (List.replicate (d + 1) (([], [true]), ([], [true]))).mapM f =
        pure (List.replicate (d + 1) [[c]]) := by
    rw [List.mapM_congr_left (g := fun _ => pure [[c]])
        (fun _ hx => List.eq_of_mem_replicate hx ▸ hf),
      List.mapM_pure, List.map_const', List.length_replicate]
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) (fun b hb => ?_)
  · supp_cases hb [eval_publicKeyChainHybrid_depth, generateKeyChain, hkg, encryptKeyLinks, hzip,
      hmapM (fun x => plaintextChainScheme.encryptBits n x.2.1 x.1.2) true rfl, anyTrueLinkTest]
    simp [List.replicate_succ]
  · supp_cases hb [publicKeyChainHybrid_zero, hkg, encryptZeroKeyLinks, hzip,
      hmapM (fun x => plaintextChainScheme.encryptBits n x.2.1
        (List.replicate x.1.2.length false)) false rfl, anyTrueLinkTest]
    simp

/-- A single fixed polynomially bounded `ControlProfile` (`anyTrueLinkTest`) refutes every
concrete `WithinKeyChainTestControl` bound with `ε n B < 1` on `plaintextChainScheme` whenever
`1 ≤ depth n`. -/
theorem not_publicKeyChainHybrid_indistinguishableWithin_plaintext :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {depth : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ), 1 ≤ depth n → ε n B < 1 →
        ¬ Game.IndistinguishableWithin
          (fun test m => ProbComp.eval
            (plaintextChainScheme.publicKeyChainHybrid m (depth m) (depth m) >>= test m))
          (fun test m => ProbComp.eval
            (plaintextChainScheme.publicKeyChainHybrid m (depth m) 0 >>= test m))
          WithinKeyChainTestControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_anyTrueLinkTest
  refine ⟨B, hB, fun {depth ε} n hD hε =>
    Game.IndistinguishableWithin.not_of_lt n B anyTrueLinkTest (hw n) ?_⟩
  rw [advantage_publicKeyChainHybrid_plaintext_eq_one n (depth n) hD]
  exact hε

/-- Partial-leakage separation scheme with fixed `1`-bit secret `[true]` and
`Encryption.leakyBitEncrypt k` (which leaks `[bit]` with probability `2⁻ᵏ` and returns `[]`
otherwise; like `Encryption.leakyBitEncrypt`, it is not decryptable for `k ≥ 1`). -/
@[expose] noncomputable def leakyChainScheme (k : ℕ) : Scheme where
  keyGen _ := pure ([], [true])
  encrypt := Encryption.leakyBitEncrypt k
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

/-- Uniform strict PPT certificate for `(leakyChainScheme k).keyGen`. -/
theorem isPPTOn_leakyChainKeyGen (k : ℕ) :
    IsPPTOn encUnary (encProd encBits encBits) (leakyChainScheme k).keyGen := by
  dsimp only [leakyChainScheme]
  realize_ppt

/-- Every finite-control adversary has single-challenge IND-CPA advantage at most `2⁻ᵏ` against
`leakyChainScheme k`. -/
theorem leakyChainScheme_indcpa_indistinguishableWithin (k : ℕ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.game (leakyChainScheme k).keyGen (leakyChainScheme k).encrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.game (leakyChainScheme k).keyGen (leakyChainScheme k).encrypt A true n))
      (Encryption.WithinStageControl encBool) fun _ _ => ((2 : ℝ≥0) ^ k)⁻¹ := by
  intro n _ A _
  have hbase := Encryption.leakyBitEncrypt_singleChallenge_indistinguishableWithin k
    (fun _ _ _ _ => true) n () A trivial
  have hcongr (bit : Bool) :
      ProbComp.eval
          (Encryption.game (leakyChainScheme k).keyGen (leakyChainScheme k).encrypt A bit n) =
        ProbComp.eval
          (Encryption.game Encryption.leakyKeyGen (Encryption.leakyBitEncrypt k) A bit n) := by
    simp only [Encryption.eval_game, leakyChainScheme, Encryption.leakyKeyGen,
      ProbComp.eval_pure, PMF.pure_map]
  simpa only [hcongr false, hcongr true] using hbase

private theorem leakyBitEncrypt_true_false_mass (k n : ℕ) :
    ((ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map
      (fun ct => decide (ct = [true]))) false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  let p := (ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map (decide <| · = [true])
  have htrue : p true = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    have hmap : p = (BitString.uniformList k).map (decide <| · = List.replicate k false) := by
      dsimp only [p]
      rw [Encryption.leakyBitEncrypt, ProbComp.eval_bind, BitString.eval_sampleList, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      rw [ProbComp.eval_pure, PMF.pure_map]
      by_cases h : r = List.replicate k false <;> simp [h]
    rw [hmap, Probability.PMF.map_decide_eq_apply_true, BitString.uniformList_apply]
    simp only [List.length_replicate, ite_true]
  have htot : 1 = p false + ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    simpa [htrue, add_comm] using (Probability.PMF.apply_true_add_apply_false p).symm
  simpa [p, ENNReal.coe_sub, ENNReal.coe_inv (pow_ne_zero k two_ne_zero)] using
    (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (pow_ne_zero k two_ne_zero)) htot).symm

private theorem eval_leakyChainLinks_real_miss (k n D : ℕ) :
    ((ProbComp.eval ((leakyChainScheme k).encryptKeyLinks n
      (List.replicate (D + 1) ([], [true])))).map
        (fun links => links.any fun link => link.contains [true])) false =
      (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ D : ℝ≥0) : ℝ≥0∞) := by
  let step : ProbComp (List (List Bool)) := (leakyChainScheme k).encryptBits n [] [true]
  have hrepmap : List.replicate D
      ((([], [true]) : List Bool × List Bool), (([], [true]) : List Bool × List Bool)) =
      (List.replicate D ()).map (fun _ =>
        ((([], [true]) : List Bool × List Bool), (([], [true]) : List Bool × List Bool))) := by
    simp
  have hrep : (leakyChainScheme k).encryptKeyLinks n (List.replicate (D + 1) ([], [true])) =
      OracleComp.replicate D step := by
    rw [encryptKeyLinks,
      show (List.replicate (D + 1) (([], [true]) : List Bool × List Bool)).tail =
        List.replicate D ([], [true]) from rfl,
      List.zip_replicate, Nat.min_eq_right (Nat.le_succ _), hrepmap, List.mapM_map]
    rfl
  rw [hrep, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, show
    (fun links : List (List (List Bool)) => links.any fun link => link.contains [true]) ⁻¹'
      {false} = {links | ∀ link ∈ links, (!link.contains [true]) = true} by ext l; simp,
    ProbComp.toOuterMeasure_replicate_forall]
  have hone : (ProbComp.eval step).toOuterMeasure {link | (!link.contains [true]) = true} =
      (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
    have hs : ProbComp.eval step =
        (ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map (fun c => [c]) := by
      simp [step, leakyChainScheme, encryptBits, List.mapM_cons, List.mapM_nil, PMF.map]
    rw [← leakyBitEncrypt_true_false_mass k n, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, hs, PMF.toOuterMeasure_map_apply]
    congr 1; ext ct
    by_cases h : ct = [true] <;> simp [h, Ne.symm]
  rw [hone, ← ENNReal.coe_pow]

/-- Exact key-chain advantage achieved by `anyTrueLinkTest` against `leakyChainScheme k` at
depth `D`: `1 - (1 - 2⁻ᵏ) ^ D`. -/
theorem advantage_publicKeyChainHybrid_leaky_eq (k n D : ℕ) :
    Game.advantage
      (ProbComp.eval ((leakyChainScheme k).publicKeyChainHybrid n D D >>= anyTrueLinkTest n))
      (ProbComp.eval ((leakyChainScheme k).publicKeyChainHybrid n D 0 >>= anyTrueLinkTest n)) =
      1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ D := by
  let p0 : Game := ProbComp.eval
    ((leakyChainScheme k).publicKeyChainHybrid n D D >>= anyTrueLinkTest n)
  let p1 : Game := ProbComp.eval
    ((leakyChainScheme k).publicKeyChainHybrid n D 0 >>= anyTrueLinkTest n)
  have hkg := eval_generateKeys_const_true (leakyChainScheme k) (fun _ => rfl) n D
  have hp0_succ : p0.succProbability = 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ D := by
    have hp0_false : p0 false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ D : ℝ≥0) : ℝ≥0∞) := by
      dsimp only [p0]; rw [ProbComp.eval_bind, eval_publicKeyChainHybrid_depth]
      simp only [generateKeyChain, ProbComp.eval_bind, hkg, PMF.pure_bind, PMF.map_bind,
        anyTrueLinkTest]
      simpa [PMF.map_comp, Function.comp_def] using eval_leakyChainLinks_real_miss k n D
    have hp0_fail : p0.failProbability = (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ D := by
      rw [Game.failProbability, hp0_false, ENNReal.toNNReal_coe]
    exact hp0_fail ▸ eq_tsub_of_add_eq (Game.succProbability_add_failProbability p0)
  have hp1_succ : p1.succProbability = 0 :=
    Game.succProbability_eq_zero_of_support fun b hb => by
      supp_cases hb [p1, publicKeyChainHybrid_zero, hkg, anyTrueLinkTest] with
        ⟨_, ⟨links, hlinks, rfl⟩, rfl⟩
      rw [encryptZeroKeyLinks,
        show (List.replicate (D + 1) (([], [true]) : List Bool × List Bool)).tail =
          List.replicate D ([], [true]) from rfl,
        List.zip_replicate, Nat.min_eq_right (Nat.le_succ _),
        ProbComp.mem_support_mapM_iff] at hlinks
      refine Bool.eq_false_iff.mpr fun htrue => ?_
      obtain ⟨link, hl, hct⟩ := List.any_eq_true.mp htrue
      obtain ⟨_, hmem, hlink⟩ := hlinks.flip.exists_mem_of_mem hl
      simp only [List.eq_of_mem_replicate hmem, List.length_singleton, List.replicate_one,
        mem_support_encryptBits_iff, FreshInputs] at hlink
      rcases hlink with _ | ⟨hc, ⟨⟩⟩
      supp_cases hc [leakyChainScheme, Encryption.leakyBitEncrypt]
      split_ifs at hct <;> simp at hct
  change Game.advantage p0 p1 = _
  rw [← NNReal.coe_inj, Game.coe_advantage, hp0_succ, hp1_succ, NNReal.coe_zero, sub_zero,
    abs_of_nonneg (NNReal.coe_nonneg _)]

/-- A single fixed polynomially bounded `ControlProfile` (`anyTrueLinkTest`) refutes every
concrete `WithinKeyChainTestControl` bound with `ε n B < 1 - (1 - 2⁻ᵏ) ^ (depth n)` on
`leakyChainScheme k`, even though every finite-control single-challenge IND-CPA adversary has
base advantage at most `2⁻ᵏ`. -/
theorem not_publicKeyChainHybrid_indistinguishableWithin_leaky :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (k : ℕ) {depth : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        ε n B < 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ depth n →
        ¬ Game.IndistinguishableWithin
          (fun test m => ProbComp.eval
            ((leakyChainScheme k).publicKeyChainHybrid m (depth m) (depth m) >>= test m))
          (fun test m => ProbComp.eval
            ((leakyChainScheme k).publicKeyChainHybrid m (depth m) 0 >>= test m))
          WithinKeyChainTestControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_anyTrueLinkTest
  refine ⟨B, hB, fun k {depth ε} n hε =>
    Game.IndistinguishableWithin.not_of_lt n B anyTrueLinkTest (hw n) ?_⟩
  rw [advantage_publicKeyChainHybrid_leaky_eq k n (depth n)]
  exact hε

end BoundariesAndSeparations

end Scheme

end Cslib.Crypto.Homomorphic
