/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSim
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Presample
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Adaptive `sEUF-CMA` and `EUF-CMA` security reduction for Full Boneh–Boyen signatures

Fixed-group `Signature.Scheme` packaging (`fullScheme`) and adaptive strong (`sEUF-CMA`) and
existential (`EUF-CMA`) chosen-message-attack security reductions from Full Boneh–Boyen signatures
(`Cslib.Crypto.BonehBoyenSig`) to the unilateral `d`-Strong Diffie–Hellman (`d`-SDH) game
(`sdhGame` over `SDHInput P desc d`, matching `QSDHInput` / `qsdhGame`) for every adaptive
`qₛ`-query forger (`qₛ ≤ d`), after Boneh–Boyen (EUROCRYPT 2004 / J. Cryptology 2008).

## Scope

This module is a fixed-group intermediate step toward full Boneh–Boyen security (`#5739`, `#5293`),
not a source-registered formalization (no primary-source PDF of Boneh–Boyen 2004/2008 was inspected
locally, so no internal theorem/section/page locators are asserted):
- `fullScheme P desc` packages fixed-group Full Boneh–Boyen as a `Signature.Scheme` at a fixed
  pairing-group descriptor `desc : P.G₀.Desc` of prime order `q = P.G₀.order desc` with fixed
  second-group generator `g₁ = P.G₁.generator desc` (matching
  `CslibFrontier.Crypto.Computational.BonehBoyenSig.Security`),
  drawing `γ ←$ (ZMod q)ˣ`, `x ←$ (ZMod q)ˣ`, and `y ←$ (ZMod q)ˣ`, and answering signing queries
  via `BonehBoyenSig.fullSignProb` (`ValidSalt`, so `fullScheme_correct` holds unconditionally).
- `fullSufCmaGame` and `fullEufCmaGame` wrap `(fullScheme P desc).sufCmaExperiment` and
  `(fullScheme P desc).eufCmaExperiment` directly over `Signature.Forger`.
- The Type-1 (`fullType1ToSDH`) and Type-2 (`fullType2ToSDH`) reductions target unilateral
  `SDHInput P desc d` (matching `QSDHInput`) and are parameterized by their unit and exponent
  sampling laws (defaulting to exact `PMF.uniformOfFintype`); word-level strict-PPT realizations
  (`fullType1QSDHAdversary`, `fullType2QSDHAdversary`) and asymptotic `FullSUFCMA` / `FullEUFCMA`
  security under `QSDHHard` live in `CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity`.
- Queries hitting `x + mᵢ = 0` are routed to `fullType2ToSDH` (yielding an immediate SDH witness
  with probability `1`), so all bounds hold even against computationally unbounded `qₛ`-query
  adaptive forgers.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.FullPublicKey`, `Cslib.Crypto.BonehBoyenSig.FullSecretKey`,
  `Cslib.Crypto.BonehBoyenSig.fullScheme`: fixed-group Full Boneh–Boyen public key `(g₀', u, v)`
  (with fixed `g₁ = P.G₁.generator desc`), secret key `(γ, x, y)`, and `Signature.Scheme`.
* `Cslib.Crypto.BonehBoyenSig.fullSufCmaGame`, `Cslib.Crypto.BonehBoyenSig.fullEufCmaGame`,
  `Cslib.Crypto.BonehBoyenSig.fullType1Game`, `Cslib.Crypto.BonehBoyenSig.fullType2Game`:
  adaptive `sEUF-CMA`, `EUF-CMA`, Type-1, and Type-2 forgery games using `fullSignProb`.
* `Cslib.Crypto.BonehBoyenSig.fullType1ToSDH`, `Cslib.Crypto.BonehBoyenSig.fullType2ToSDH`:
  fixed-group unilateral Type-1 and Type-2 `d`-SDH reductions over `SDHInput P desc d`.

## Main results

* `Cslib.Crypto.BonehBoyenSig.fullScheme_correct`: unconditional correctness of `fullScheme`.
* `Cslib.Crypto.BonehBoyenSig.fullSufCmaGame_eq`: unfolded `PMF.bind` form of `fullSufCmaGame`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaGame_le_add`: Type-1 / Type-2 dichotomy
  `succProb(fullSufCmaGame) ≤ succProb(fullType1Game) + succProb(fullType2Game)`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullType1Game_le_sdh`: adaptive Type-1 reduction
  bound `succProb(fullType1Game) ≤ succProb(sdhGame ... (fullType1ToSDH ...)) + qₛ / (q - 1)`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullType2Game_le_sdh`: adaptive Type-2 reduction
  bound `succProb(fullType2Game) ≤ succProb(sdhGame ... (fullType2ToSDH ...)) + (2 * qₛ) / q`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaGame_le_sdh`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullEufCmaGame_le_sdh`: combined adaptive `sEUF-CMA`
  and `EUF-CMA` unilateral `d`-SDH bounds for every `qₛ`-query adaptive forger (`qₛ ≤ d`).
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaGame_le_sdh_of_laws`: generalized
  adaptive `sEUF-CMA` bound allowing arbitrary unit and exponent sampling laws within `CloseTo`
  distance `(δ₁, δ₂)` of uniform.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023] (Attack Game 13.1, Section 13.1.1; `#5739`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Finset Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Public key, `Signature.Scheme`, games, and unilateral `d`-SDH reductions -/

section Definitions

/-- Fixed-group Full Boneh–Boyen public key `(g₀', u, v)` over `P` at descriptor `desc`, with
fixed second-group generator `g₁ = P.G₁.generator desc` (matching
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security`). -/
@[ext]
structure FullPublicKey (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Re-randomized base generator `g₀' = γ • g₀` in `G₀`. -/
  g₀' : P.G₀.Carrier desc
  /-- First public key component `u = x • g₁`. -/
  u : P.G₁.Carrier desc
  /-- Second public key component `v = y • g₁`. -/
  v : P.G₁.Carrier desc

/-- Fixed-group Full Boneh–Boyen secret key `(γ, x, y)`. -/
structure FullSecretKey (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Re-randomization unit `γ ∈ (ZMod q)ˣ` for `g₀' = γ • g₀`. -/
  γ : (ZMod (P.G₀.order desc))ˣ
  /-- First secret exponent `x ∈ (ZMod q)ˣ`. -/
  x : (ZMod (P.G₀.order desc))ˣ
  /-- Second secret exponent `y ∈ (ZMod q)ˣ`. -/
  y : (ZMod (P.G₀.order desc))ˣ

/-- Query-response log for adaptive Full Boneh–Boyen signing oracles. -/
abbrev FullLog (P : PairingGroupFamily) (desc : P.G₀.Desc) : Type :=
  List (ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))

private def mkFullPK (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) : FullPublicKey P desc :=
  ⟨(γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc,
    x • P.G₁.generator desc, (y : ZMod (P.G₀.order desc)) • P.G₁.generator desc⟩

private def fullKeyVerify (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc))
    (s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) : Prop :=
  let pk := mkFullPK P desc γ x y
  fullVerify (P.pair desc) pk.g₀' (P.G₁.generator desc) pk.u pk.v m s

private def isT1Win (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ)
    (out : ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
    (log : FullLog P desc) : Prop :=
  (∀ p ∈ log, x + p.1 ≠ 0) ∧
    fullKeyVerify P desc γ x y out.1 out.2 ∧
    out ∉ log ∧
    ∃ p ∈ log, out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt =
      p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt

private def isT2Win (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ)
    (out : ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
    (log : FullLog P desc) : Prop :=
  (∃ p ∈ log, x + p.1 = 0) ∨
    (fullKeyVerify P desc γ x y out.1 out.2 ∧
      ∀ p ∈ log, out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt ≠
        p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt)

private def isT2TapeWin (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (ws : List (ZMod (P.G₀.order desc)))
    (out : ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
    (log : FullLog P desc) : Prop :=
  (∃ p ∈ log, x + p.1 = 0) ∨
    (fullKeyVerify P desc γ x y out.1 out.2 ∧
      out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt ∉ ws)

/-- Type-1 simulated signing oracle step using pre-sampled unit `w` and unilateral `SDHInput`. -/
@[expose] noncomputable def type1SimStep {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (inp : SDHInput P desc d) (S : Finset (ZMod (P.G₀.order desc)))
    (x : ZMod (P.G₀.order desc)) (μ w : (ZMod (P.G₀.order desc))ˣ)
    (m : ZMod (P.G₀.order desc)) (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc) :=
    if x + m = 0 then ⟨0, 0⟩
    else
      let r := (x + m) * (w : ZMod (P.G₀.order desc))⁻¹
      ⟨r⁻¹ • simSig inp S (μ : ZMod (P.G₀.order desc)) (w : ZMod (P.G₀.order desc)), r⟩
  PMF.pure (s, l ++ [(m, s)])

/-- Type-2 simulated signing oracle step using pre-sampled scalar `w` and unilateral `SDHInput`. -/
@[expose] noncomputable def type2SimStep {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (inp : SDHInput P desc d) (S : Finset (ZMod (P.G₀.order desc)))
    (y μ : (ZMod (P.G₀.order desc))ˣ) (w m : ZMod (P.G₀.order desc)) (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc) :=
    ⟨simSig inp S (μ : ZMod (P.G₀.order desc)) w, (w - m) * (y : ZMod (P.G₀.order desc))⁻¹⟩
  PMF.pure (s, l ++ [(m, s)])

/-- Type-1 post-execution log extractor recovering an SDH witness from a logged salt collision. -/
@[expose] noncomputable def type1LogExtract {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (inp : SDHInput P desc d) (mStar : ZMod (P.G₀.order desc))
    (sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) (log : FullLog P desc) :
    ZMod (P.G₀.order desc) × P.G₀.Carrier desc :=
  match log.find? fun ⟨mᵢ, sᵢ⟩ =>
    decide (sStar.salt ≠ sᵢ.salt ∧
      (recoverY mᵢ sᵢ.salt mStar sStar.salt) • P.G₁.generator desc = inp.g1Tau) with
  | some ⟨mᵢ, sᵢ⟩ => fullType1Extract inp mᵢ sᵢ.salt mStar sStar.salt
  | none => (0, 0)

/-- Type-2 post-execution log extractor recovering an SDH witness from a root hit or fresh forgery.
-/
@[expose] noncomputable def type2LogExtract {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (inp : SDHInput P desc d) (S : Finset (ZMod (P.G₀.order desc)))
    (y μ : (ZMod (P.G₀.order desc))ˣ) (mStar : ZMod (P.G₀.order desc))
    (sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) (log : FullLog P desc) :
    ZMod (P.G₀.order desc) × P.G₀.Carrier desc :=
  match log.find? fun ⟨mᵢ, _⟩ => decide (inp.g1Tau + mᵢ • P.G₁.generator desc = 0) with
  | some ⟨mᵢ, _⟩ => (1 + mᵢ, inp.g0Pow 0)
  | none => fullType2Extract inp S (μ : ZMod (P.G₀.order desc))
      (y : ZMod (P.G₀.order desc)) mStar sStar

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

/-- Canonical `Signature.Scheme` for fixed-group Full Boneh–Boyen over `P` at descriptor `desc`:
draws `γ ←$ (ZMod q)ˣ`, `x ←$ (ZMod q)ˣ`, `y ←$ (ZMod q)ˣ`, signs with
`BonehBoyenSig.fullSignProb`, and verifies non-identity public keys against fixed
`g₁ = P.G₁.generator desc`. -/
@[expose] noncomputable def fullScheme :
    Signature.Scheme (FullPublicKey P desc) (FullSecretKey P desc)
      (ZMod (P.G₀.order desc)) (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) where
  keyGen := do
    let γ ← ProbComp.uniform (ZMod (P.G₀.order desc))ˣ
    let x ← ProbComp.uniform (ZMod (P.G₀.order desc))ˣ
    let y ← ProbComp.uniform (ZMod (P.G₀.order desc))ˣ
    return (⟨(γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc,
      (x : ZMod (P.G₀.order desc)) • P.G₁.generator desc,
      (y : ZMod (P.G₀.order desc)) • P.G₁.generator desc⟩, ⟨γ, x, y⟩)
  sign sk m :=
    fullSignProb ((sk.γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc)
      (sk.x : ZMod (P.G₀.order desc)) (sk.y : ZMod (P.G₀.order desc)) m sk.y.ne_zero
  verify pk m s :=
    @decide (pk.g₀' ≠ 0 ∧ pk.u ≠ 0 ∧ pk.v ≠ 0 ∧
      fullVerify (P.pair desc) pk.g₀' (P.G₁.generator desc) pk.u pk.v m s)
      (Classical.propDecidable _)

/-- Unconditional correctness of `fullScheme P desc`. -/
theorem fullScheme_correct : (fullScheme P desc).Correct := by
  intro keys hkeys m s hs
  supp_cases hkeys [fullScheme] with ⟨γ, x, y, rfl⟩
  simp only [fullScheme, decide_eq_true_eq]
  exact ⟨smul_ne_zero γ.ne_zero (P.G₀.generator_ne_zero desc),
    smul_ne_zero x.ne_zero (P.G₁.generator_ne_zero desc),
    smul_ne_zero y.ne_zero (P.G₁.generator_ne_zero desc),
    fullVerify_of_mem_support_fullSignProb (P.pair desc) _ _ y.ne_zero hs⟩

/-- Adaptive **strong** existential unforgeability game (`sEUF-CMA`) for `fullScheme P desc`. -/
@[expose] noncomputable def fullSufCmaGame
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))) : Game :=
  letI : Inhabited (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((fullScheme P desc).sufCmaExperiment A)

/-- Adaptive **existential** unforgeability game (`EUF-CMA`) for `fullScheme P desc`. -/
@[expose] noncomputable def fullEufCmaGame
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))) : Game :=
  letI : Inhabited (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((fullScheme P desc).eufCmaExperiment A)

/-- Adaptive Type-1 forgery game for Full Boneh–Boyen: as `fullSufCmaGame`, accepting when no query
hits `x + mᵢ = 0` and the valid fresh forgery `(m*, s*)` collides in exponent
`m* + y * s*.salt = mᵢ + y * sᵢ.salt` with some logged query. -/
@[expose] noncomputable def fullType1Game
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        let g₀' := (γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc
        let g₁ := P.G₁.generator desc
        (ProbComp.eval ((A ⟨g₀', (x : ZMod (P.G₀.order desc)) • g₁,
          (y : ZMod (P.G₀.order desc)) • g₁⟩).runLog
          fun m => fullSignProb g₀' (x : ZMod (P.G₀.order desc)) (y : ZMod (P.G₀.order desc)) m
            y.ne_zero)).bind
          fun ⟨⟨mStar, sStar⟩, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide ((∀ p ∈ log, (x : ZMod (P.G₀.order desc)) + p.1 ≠ 0) ∧
              fullVerify (P.pair desc) g₀' g₁ ((x : ZMod (P.G₀.order desc)) • g₁)
                ((y : ZMod (P.G₀.order desc)) • g₁) mStar sStar ∧
              (mStar, sStar) ∉ log ∧
              ∃ p ∈ log, mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt =
                p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt))

/-- Adaptive Type-2 forgery game for Full Boneh–Boyen: as `fullSufCmaGame`, accepting when either
some query hits `x + mᵢ = 0` or the valid forgery `(m*, s*)` has exponent `m* + y * s*.salt`
distinct from every logged query's exponent `mᵢ + y * sᵢ.salt`. -/
@[expose] noncomputable def fullType2Game
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        let g₀' := (γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc
        let g₁ := P.G₁.generator desc
        (ProbComp.eval ((A ⟨g₀', (x : ZMod (P.G₀.order desc)) • g₁,
          (y : ZMod (P.G₀.order desc)) • g₁⟩).runLog
          fun m => fullSignProb g₀' (x : ZMod (P.G₀.order desc)) (y : ZMod (P.G₀.order desc)) m
            y.ne_zero)).bind
          fun ⟨⟨mStar, sStar⟩, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide ((∃ p ∈ log, (x : ZMod (P.G₀.order desc)) + p.1 = 0) ∨
              (fullVerify (P.pair desc) g₀' g₁ ((x : ZMod (P.G₀.order desc)) • g₁)
                ((y : ZMod (P.G₀.order desc)) • g₁) mStar sStar ∧
              ∀ p ∈ log, mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt ≠
                p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt)))

/-- Fixed-group **unilateral Type-1 `d`-SDH reduction** for Full Boneh–Boyen, parameterized by
unit sampling law `unitLaw` (defaulting to exact uniform): embeds `α` in `y` (`v := inp.g1Tau`),
draws known `x ←$ unitLaw`, `μ ←$ unitLaw`, and `qₛ` units `ws` from `unitLaw`, answers queries
with `x + m ≠ 0` via `r = (x + m) * w⁻¹` and `σ = r⁻¹ • simSig`, and recovers `α` via
`fullType1Extract` from any Type-1 exponent collision. Its certified word-level realization
`fullType1QSDHAdversary` lives in
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity`. -/
@[expose] noncomputable def fullType1ToSDH (d qₛ : ℕ)
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (inp : SDHInput P desc d)
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ := PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) :
    PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  if inp.g1Tau = 0 then PMF.pure (1, inp.g0Pow 0)
  else
    ((PMF.iid unitLaw qₛ).map List.ofFn).bind fun ws =>
      let wVals := ws.map (Units.val : (ZMod (P.G₀.order desc))ˣ → ZMod (P.G₀.order desc))
      match wVals.find? fun w => decide (inp.g1Tau + w • P.G₁.generator desc = 0) with
      | some w => PMF.pure (1 + w, inp.g0Pow 0)
      | none =>
        unitLaw.bind fun x =>
          unitLaw.bind fun μ =>
            let S := wVals.toFinset
            let pk : FullPublicKey P desc :=
              ⟨simG₀ inp S (μ : ZMod (P.G₀.order desc)),
                (x : ZMod (P.G₀.order desc)) • P.G₁.generator desc, inp.g1Tau⟩
            (ProbOracleComp.runWith
              (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
                (type1SimStep inp S (x : ZMod (P.G₀.order desc)) μ)) (A pk) ([], ws)).bind
              fun ⟨⟨mStar, sStar⟩, log, _⟩ =>
              PMF.pure (type1LogExtract inp mStar sStar log)

/-- Fixed-group **unilateral Type-2 `d`-SDH reduction** for Full Boneh–Boyen, parameterized by
exponent and unit sampling laws `(expLaw, unitLaw)` (defaulting to exact uniform): embeds `α` in
`x` (`u := inp.g1Tau`), handles `inp.g1Tau = 0` directly, draws known `y ←$ unitLaw`,
`μ ←$ unitLaw`, and `qₛ` scalars `ws` from `expLaw`, answers query `mᵢ` via `rᵢ = (wᵢ - mᵢ) * y⁻¹`,
catches any root hit `α + wᵢ = 0` or query hit `α + mᵢ = 0` with probability `1`, and otherwise
extracts via `fullType2Extract`. Its certified word-level realization `fullType2QSDHAdversary` lives
in `CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity`. -/
@[expose] noncomputable def fullType2ToSDH (d qₛ : ℕ)
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (inp : SDHInput P desc d)
    (expLaw : PMF (ZMod (P.G₀.order desc)) := PMF.uniformOfFintype (ZMod (P.G₀.order desc)))
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ := PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) :
    PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  if inp.g1Tau = 0 then PMF.pure (1, inp.g0Pow 0)
  else
    ((PMF.iid expLaw qₛ).map List.ofFn).bind fun ws =>
      match ws.find? fun w => decide (inp.g1Tau + w • P.G₁.generator desc = 0) with
      | some w => PMF.pure (1 + w, inp.g0Pow 0)
      | none =>
        unitLaw.bind fun y =>
          unitLaw.bind fun μ =>
            let S := ws.toFinset
            let pk : FullPublicKey P desc :=
              ⟨simG₀ inp S (μ : ZMod (P.G₀.order desc)), inp.g1Tau,
                (y : ZMod (P.G₀.order desc)) • P.G₁.generator desc⟩
            (ProbOracleComp.runWith
              (OracleComp.withSampleList (0 : ZMod (P.G₀.order desc))
                (type2SimStep inp S y μ)) (A pk) ([], ws)).bind fun ⟨⟨mStar, sStar⟩, log, _⟩ =>
              PMF.pure (type2LogExtract inp S y μ mStar sStar log)

end Definitions

/-! ### Shared game-hop and unilateral tape-rebasing helpers -/

section Helpers

private noncomputable def runLogPMF {Q R α : Type} (O : Q → PMF R)
    (prog : ProbOracleComp (fun _ : Q => R) α) : PMF (α × List (Q × R)) :=
  ProbOracleComp.runWith (fun q l => (O q).map fun r => (r, l ++ [(q, r)])) prog []

private theorem eval_runLog_eq_runLogPMF {Q R α : Type} (O : Q → ProbComp R)
    (prog : ProbOracleComp (fun _ : Q => R) α) :
    ProbComp.eval (prog.runLog O) = runLogPMF (fun q => ProbComp.eval (O q)) prog := by
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState, runLogPMF]
  congr 1; funext q l; simp [ProbComp.eval_map]

private theorem succProb_le_add_div_of_mass {g₁ g₂ : Game} {a b : ℕ} (hb : 0 < b)
    (hmass : g₁ true ≤ g₂ true + (a : ℝ≥0∞) / (b : ℝ≥0∞)) :
    Game.succProbability g₁ ≤ Game.succProbability g₂ + (a : ℝ≥0) / (b : ℝ≥0) := by
  have : NeZero b := ⟨hb.ne'⟩
  ennreal_to_nnreal [Game.succProbability] using hmass

private theorem bind_comm_two {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → PMF δ) :
    p.bind (fun a => q.bind fun b => r.bind fun c => f a b c) =
      r.bind (fun c => p.bind fun a => q.bind fun b => f a b c) := by
  pmf_swap

/-- Unfolded `PMF.bind` form of `fullSufCmaGame`: draw uniform `(γ, x, y)`, run `A` against
`fullSignProb`, and accept valid fresh `(m*, s*)` pairs. -/
theorem fullSufCmaGame_eq (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))) :
    fullSufCmaGame P desc A =
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun x =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
            let pk : FullPublicKey P desc :=
              ⟨(γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc,
                (x : ZMod (P.G₀.order desc)) • P.G₁.generator desc,
                (y : ZMod (P.G₀.order desc)) • P.G₁.generator desc⟩
            (ProbComp.eval ((A pk).runLog
              fun m => fullSignProb pk.g₀' (x : ZMod (P.G₀.order desc))
                (y : ZMod (P.G₀.order desc)) m y.ne_zero)).bind
              fun ⟨out, log⟩ =>
                letI := Classical.propDecidable
                PMF.pure (decide (fullVerify (P.pair desc) pk.g₀' (P.G₁.generator desc) pk.u pk.v
                  out.1 out.2 ∧ out ∉ log)) := by
  classical
  let _ : Inhabited (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := ⟨⟨0, 0⟩⟩
  unfold fullSufCmaGame
  dsimp only
  rw [eval_forgeExperiment_eq]
  simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun γ _ =>
    PMF.bind_congr_on_support _ _ _ fun x _ =>
      PMF.bind_congr_on_support _ _ _ fun y _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sStar⟩, log⟩ _ => ?_
  dsimp only [Function.comp_apply, freshPair]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.2.2.2, h.2⟩, fun h =>
    ⟨⟨smul_ne_zero γ.ne_zero (P.G₀.generator_ne_zero desc),
      smul_ne_zero x.ne_zero (P.G₁.generator_ne_zero desc),
      smul_ne_zero y.ne_zero (P.G₁.generator_ne_zero desc), h.1⟩, h.2⟩⟩

private theorem fullGame_le_saltOracle {P : PairingGroupFamily} {desc : P.G₀.Desc} {qₛ : ℕ}
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ)
    (O' : P.G₀.Carrier desc → ZMod (P.G₀.order desc) → (ZMod (P.G₀.order desc))ˣ →
      ZMod (P.G₀.order desc) → ProbComp (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (ε : ℝ≥0∞)
    (hclose : ∀ g₀' x (y : (ZMod (P.G₀.order desc))ˣ) m,
      CloseTo (ProbComp.eval (fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero))
        (ProbComp.eval (O' g₀' x y m)) ε)
    (win : (ZMod (P.G₀.order desc))ˣ → ZMod (P.G₀.order desc) → (ZMod (P.G₀.order desc))ˣ →
      ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc) →
      FullLog P desc → Prop) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
          let pk := mkFullPK P desc γ (x : ZMod (P.G₀.order desc)) y
          (ProbComp.eval ((A pk).runLog fun m =>
            fullSignProb pk.g₀' (x : ZMod (P.G₀.order desc)) (y : ZMod (P.G₀.order desc)) m
              y.ne_zero)).bind
            fun ⟨out, log⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (win γ (x : ZMod (P.G₀.order desc)) y out log))) true ≤
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
          let pk := mkFullPK P desc γ (x : ZMod (P.G₀.order desc)) y
          (ProbComp.eval ((A pk).runLog (O' pk.g₀' (x : ZMod (P.G₀.order desc)) y))).bind
            fun ⟨out, log⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (win γ (x : ZMod (P.G₀.order desc)) y out log))) true +
      (qₛ : ℝ≥0∞) * ε := by
  classical
  refine PMF.bind_apply_le_add_const_on_support _ true fun γ _ =>
    PMF.bind_apply_le_add_const_on_support _ true fun x _ =>
      PMF.bind_apply_le_add_const_on_support _ true fun y _ => ?_
  dsimp only
  rw [eval_runLog_eq_runLogPMF, eval_runLog_eq_runLogPMF]
  have hcl := (ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (fun m l => (hclose (mkFullPK P desc γ (x : ZMod (P.G₀.order desc)) y).g₀'
      (x : ZMod (P.G₀.order desc)) y m).map fun r => (r, l ++ [(m, r)]))
    (hA (mkFullPK P desc γ (x : ZMod (P.G₀.order desc)) y)) []).map
      fun z => decide (win γ (x : ZMod (P.G₀.order desc)) y z.1 z.2)
  simpa only [PMF.toOuterMeasure_apply_singleton, PMF.map, runLogPMF, Function.comp_def] using
    hcl {true}

private theorem le_pure_decide_sdh_root {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    {α w : ZMod (P.G₀.order desc)} (p : Game)
    (h : (SDHInput.setup P desc d α).g1Tau + w • P.G₁.generator desc = 0) :
    p true ≤ (letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution P desc α
        (1 + w, (SDHInput.setup P desc d α).g0Pow 0)))) true := by
  have hsol : IsSDHSolution P desc α (1 + w, (SDHInput.setup P desc d α).g0Pow 0) := by
    simpa [SDHInput.setup] using isSDHSolution_of_root P desc ((setup_root_iff P desc d α w).mp h)
  classical
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hsol, ↓reduceIte]
  exact PMF.coe_le_one p true

/-- Shared root-check, `μ * uUnit` re-basing, and `withSampleList` congruence step used by both
Type-1 and Type-2 unilateral `d`-SDH reductions. -/
private theorem sdh_tape_rebase_le {P : PairingGroupFamily} {desc : P.G₀.Desc} {V K : Type}
    {d qₛ : ℕ} (hq : qₛ ≤ d) {A : Signature.Forger (FullPublicKey P desc)
      (ZMod (P.G₀.order desc)) (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (α : ZMod (P.G₀.order desc))
    (srcV : PMF V) (srcK : PMF K) (fb : V) (toZMod : V → ZMod (P.G₀.order desc))
    (uK vK : K → P.G₁.Carrier desc)
    (tapeStep : P.G₀.Carrier desc → K → V → ZMod (P.G₀.order desc) →
      StateT (FullLog P desc) PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (simStep : Finset (ZMod (P.G₀.order desc)) → K → (ZMod (P.G₀.order desc))ˣ → V →
      ZMod (P.G₀.order desc) →
      StateT (FullLog P desc) PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (win : List V → K → (ZMod (P.G₀.order desc))ˣ →
      (ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) × FullLog P desc →
      Prop)
    (extract : Finset (ZMod (P.G₀.order desc)) → K → (ZMod (P.G₀.order desc))ˣ →
      ZMod (P.G₀.order desc) → FullSig (P.G₀.Carrier desc) (P.G₀.order desc) → FullLog P desc →
      ZMod (P.G₀.order desc) × P.G₀.Carrier desc)
    (hstep : ∀ S, S.card ≤ d → (∀ w ∈ S, α + w ≠ 0) → ∀ k
      (μ : (ZMod (P.G₀.order desc))ˣ) v,
      toZMod v ∈ S →
      tapeStep (simG₀ (SDHInput.setup P desc d α) S (μ : ZMod (P.G₀.order desc))) k v =
        simStep S k μ v)
    (hextract : ∀ (ws : List V), (ws.map toZMod).toFinset.card ≤ d →
      (∀ w ∈ (ws.map toZMod).toFinset, α + w ≠ 0) →
      ∀ (uUnit : (ZMod (P.G₀.order desc))ˣ),
      (uUnit : ZMod (P.G₀.order desc)) = (shiftedProdPoly (ws.map toZMod).toFinset).eval α →
      ∀ (k : K) (μ : (ZMod (P.G₀.order desc))ˣ)
      (mStar : ZMod (P.G₀.order desc)) (sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
      (log : FullLog P desc),
      let S := (ws.map toZMod).toFinset
      let pkSim : FullPublicKey P desc :=
        ⟨simG₀ (SDHInput.setup P desc d α) S (μ : ZMod (P.G₀.order desc)), uK k, vK k⟩
      ((mStar, sStar), log) ∈ ((ProbOracleComp.runWith (OracleComp.withSampleList fb
        (tapeStep pkSim.g₀' k)) (A pkSim) ([], ws)).map fun (a, l, _) => (a, l)).support →
      win ws k (μ * uUnit) ((mStar, sStar), log) →
      IsSDHSolution P desc α (extract S k μ mStar sStar log)) :
    (((PMF.iid srcV qₛ).map List.ofFn).bind fun ws =>
      srcK.bind fun k =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
          let pk : FullPublicKey P desc :=
            ⟨(γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc, uK k, vK k⟩
          (ProbOracleComp.runWith (OracleComp.withSampleList fb (tapeStep pk.g₀' k))
            (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (win ws k γ (out, log)))) true ≤
    (((PMF.iid srcV qₛ).map List.ofFn).bind fun ws =>
      let inp := SDHInput.setup P desc d α
      (match (ws.map toZMod).find? fun w => decide (inp.g1Tau + w • P.G₁.generator desc = 0) with
      | some w => PMF.pure (1 + w, inp.g0Pow 0)
      | none =>
        srcK.bind fun k =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun μ =>
            let S := (ws.map toZMod).toFinset
            let pk : FullPublicKey P desc :=
              ⟨simG₀ inp S (μ : ZMod (P.G₀.order desc)), uK k, vK k⟩
            (ProbOracleComp.runWith (OracleComp.withSampleList fb (simStep S k μ))
              (A pk) ([], ws)).bind fun ⟨⟨mStar, sStar⟩, log, _⟩ =>
              PMF.pure (extract S k μ mStar sStar log)).bind fun sol =>
        letI := Classical.propDecidable
        PMF.pure (decide (IsSDHSolution P desc α sol))) true := by
  classical
  set inp := SDHInput.setup P desc d α
  refine PMF.bind_apply_mono_on_support _ true fun ws hws => ?_
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hws
  set wVals := (List.ofFn f).map toZMod
  dsimp only
  split
  · rename_i w hfind
    rw [PMF.pure_bind]
    exact le_pure_decide_sdh_root _ (by simpa using List.find?_some hfind)
  · rename_i hfind
    simp only [PMF.bind_bind, PMF.pure_bind]
    set S := wVals.toFinset
    have hS : S.card ≤ d := (List.toFinset_card_le _).trans (by simp [wVals, hq])
    have hnoRoot : ∀ w ∈ S, α + w ≠ 0 := fun w hw h0 =>
      (by simpa using List.find?_eq_none.mp hfind w (List.mem_toFinset.mp hw) :
        ¬ inp.g1Tau + w • P.G₁.generator desc = 0) ((setup_root_iff P desc d α w).mpr h0)
    let uUnit : (ZMod (P.G₀.order desc))ˣ := Units.mk0 _ (eval_shiftedProdPoly_ne_zero hnoRoot)
    refine PMF.bind_apply_mono_on_support _ true fun k _ => ?_
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulRight uUnit), PMF.bind_map]
    refine PMF.bind_apply_mono_on_support _ true fun μ _ => ?_
    let pkSim : FullPublicKey P desc := ⟨simG₀ inp S (μ : ZMod (P.G₀.order desc)), uK k, vK k⟩
    have hg0 : ((μ * uUnit : (ZMod (P.G₀.order desc))ˣ) : ZMod (P.G₀.order desc)) •
        P.G₀.generator desc = pkSim.g₀' := by
      simp [pkSim, inp, uUnit, simG₀_setup _ hS]
    have hcongr := (hA pkSim).runWith_withSampleList_map_congr fb
      (tapeStep pkSim.g₀' k) (simStep S k μ) (fun v => toZMod v ∈ S)
      (fun v hv => hstep S hS hnoRoot k μ v hv) [] (List.ofFn f) (by simp)
      (fun v hv => List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
    simp only [Function.comp_def, Equiv.coe_mulRight, hg0]
    have hmap (step : V → ZMod (P.G₀.order desc) →
        StateT (FullLog P desc) PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
        (g : (ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) ×
          FullLog P desc → Game) :
        (ProbOracleComp.runWith (OracleComp.withSampleList fb step) (A pkSim)
            ([], List.ofFn f)).bind (fun x => g (x.1, x.2.1)) =
        ((ProbOracleComp.runWith (OracleComp.withSampleList fb step) (A pkSim)
            ([], List.ofFn f)).map fun (a, l, _) => (a, l)).bind g := (PMF.bind_map _ _ _).symm
    change ((ProbOracleComp.runWith (OracleComp.withSampleList fb (tapeStep pkSim.g₀' k))
        (A pkSim) ([], List.ofFn f)).bind fun x =>
          PMF.pure (decide (win (List.ofFn f) k (μ * uUnit) (x.1, x.2.1)))) true ≤
      ((ProbOracleComp.runWith (OracleComp.withSampleList fb (simStep S k μ))
        (A pkSim) ([], List.ofFn f)).bind fun x =>
          PMF.pure (decide (IsSDHSolution P desc α (extract S k μ x.1.1 x.1.2 x.2.1)))) true
    rw [hmap (tapeStep pkSim.g₀' k)
          (fun z => PMF.pure (decide (win (List.ofFn f) k (μ * uUnit) z))),
      hmap (simStep S k μ) (fun z => PMF.pure (decide (IsSDHSolution P desc α
        (extract S k μ z.1.1 z.1.2 z.2)))), ← hcongr]
    refine PMF.bind_apply_mono_on_support _ true fun z hz => ?_
    by_cases hw : win (List.ofFn f) k (μ * uUnit) z
    · have hsol : IsSDHSolution P desc α (extract S k μ z.1.1 z.1.2 z.2) :=
        hextract (List.ofFn f) hS hnoRoot uUnit rfl k μ z.1.1 z.1.2 z.2 hz hw
      simp [hw, hsol, PMF.pure_apply]
    · simp [hw, PMF.pure_apply]

end Helpers

/-! ### Type-1 and Type-2 adaptive reductions -/

section Type1AndType2

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

private noncomputable def type1SaltOracle (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc))
    (α : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc)) :
    ProbComp (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
  (fun r : (ZMod (P.G₀.order desc))ˣ =>
    fullSignVal g₀' x (α : ZMod (P.G₀.order desc)) m (r : ZMod (P.G₀.order desc))) <$>
    ProbComp.uniform (ZMod (P.G₀.order desc))ˣ

private noncomputable def type1TapeStep (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc))
    (α : (ZMod (P.G₀.order desc))ˣ) (w : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc))
    (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc) :=
    if x + m = 0 then ⟨0, 0⟩
    else fullSignVal g₀' x (α : ZMod (P.G₀.order desc)) m
      ((x + m) * (w : ZMod (P.G₀.order desc))⁻¹)
  PMF.pure (s, l ++ [(m, s)])

private noncomputable def type2SaltOracle (g₀' : P.G₀.Carrier desc) (α : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc)) :
    ProbComp (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
  fullSignVal g₀' α (y : ZMod (P.G₀.order desc)) m <$>
    ProbComp.uniform (ZMod (P.G₀.order desc))

private noncomputable def type2TapeStep (g₀' : P.G₀.Carrier desc) (α : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (w m : ZMod (P.G₀.order desc)) (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s := fullSignVal g₀' α (y : ZMod (P.G₀.order desc)) m
    ((w - m) * (y : ZMod (P.G₀.order desc))⁻¹)
  PMF.pure (s, l ++ [(m, s)])

private theorem type1_presample_eq {qₛ : ℕ}
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (γ : (ZMod (P.G₀.order desc))ˣ)
    (x : ZMod (P.G₀.order desc)) (α : (ZMod (P.G₀.order desc))ˣ) :
    let pk := mkFullPK P desc γ x α
    ((ProbComp.eval ((A pk).runLog (type1SaltOracle P desc pk.g₀' x α))).bind fun ⟨out, log⟩ =>
      letI := Classical.propDecidable
      PMF.pure (decide (isT1Win P desc γ x α out log))) true =
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) qₛ).map List.ofFn).bind fun ws =>
      (ProbOracleComp.runWith
        (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
          (type1TapeStep P desc pk.g₀' x α)) (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
        letI := Classical.propDecidable
        PMF.pure (decide (isT1Win P desc γ x α out log))) true := by
  classical
  intro pk
  let O₂ : ZMod (P.G₀.order desc) → ProbComp (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
    fun m => (fun w : (ZMod (P.G₀.order desc))ˣ =>
      if x + m = 0 then ⟨0, 0⟩
      else fullSignVal pk.g₀' x (α : ZMod (P.G₀.order desc)) m
        ((x + m) * (w : ZMod (P.G₀.order desc))⁻¹)) <$> ProbComp.uniform (ZMod (P.G₀.order desc))ˣ
  have hagree : ∀ m, ¬ (x + m = 0) →
      ProbComp.eval (type1SaltOracle P desc pk.g₀' x α m) = ProbComp.eval (O₂ m) := by
    intro m hm
    simp only [type1SaltOracle, O₂, hm, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_uniform]
    relabel_uniform ((Equiv.inv _).trans (Equiv.mulLeft (Units.mk0 (x + m) hm))) with w
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_rev, inv_inv, mul_left_comm (x + m),
      mul_inv_cancel₀ hm, mul_one]
  trans ((ProbComp.eval ((A pk).runLog O₂)).bind fun ⟨out, log⟩ =>
      PMF.pure (decide (isT1Win P desc γ x α out log))) true
  · simp only [PMF.bind_apply]
    refine tsum_congr fun ⟨out, log⟩ => ?_
    by_cases hgood : ∀ p ∈ log, x + p.1 ≠ 0
    · rw [ProbOracleComp.eval_runLog_apply_eq_of_agree hagree (A pk) hgood]
    · simp [show ¬ isT1Win P desc γ x α out log from fun hw => hgood hw.1, PMF.pure_apply]
  · rw [eval_runLog_eq_runLogPMF, runLogPMF, ProbOracleComp.runWith_eq_run_interpret,
      show (fun q l => (ProbComp.eval (O₂ q)).map fun r => (r, l ++ [(q, r)])) =
        fun q l => (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun w =>
          type1TapeStep P desc pk.g₀' x α w q l from funext fun q => funext fun l => by
            simp only [O₂, type1TapeStep, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
            exact (PMF.bind_pure_comp _ _).symm,
      ← (hA pk).run_interpret_presample (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
        (1 : (ZMod (P.G₀.order desc))ˣ) (type1TapeStep P desc pk.g₀' x α) [], PMF.bind_bind]
    simp only [ProbOracleComp.runWith_eq_run_interpret, PMF.bind_map]
    rfl

private theorem type1_tape_le_sdh {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (α : (ZMod (P.G₀.order desc))ˣ) :
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) qₛ).map List.ofFn).bind fun ws =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
          let pk := mkFullPK P desc γ (x : ZMod (P.G₀.order desc)) α
          (ProbOracleComp.runWith
            (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
              (type1TapeStep P desc pk.g₀' (x : ZMod (P.G₀.order desc)) α)) (A pk) ([], ws)).bind
            fun ⟨out, log, _⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT1Win P desc γ (x : ZMod (P.G₀.order desc)) α out log))) true ≤
    ((fullType1ToSDH P desc d qₛ A (SDHInput.setup P desc d (α : ZMod (P.G₀.order desc)))).bind
      fun sol => letI := Classical.propDecidable
        PMF.pure (decide (IsSDHSolution P desc (α : ZMod (P.G₀.order desc)) sol))) true := by
  classical
  set inp := SDHInput.setup P desc d (α : ZMod (P.G₀.order desc))
  have htau : inp.g1Tau ≠ 0 := smul_ne_zero α.ne_zero (P.G₁.generator_ne_zero desc)
  simp only [fullType1ToSDH, htau, ↓reduceIte, PMF.bind_bind]
  refine sdh_tape_rebase_le hq hA (α : ZMod (P.G₀.order desc))
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
    (1 : (ZMod (P.G₀.order desc))ˣ) Units.val
    (fun x : (ZMod (P.G₀.order desc))ˣ => (x : ZMod (P.G₀.order desc)) • P.G₁.generator desc)
    (fun _ => inp.g1Tau)
    (fun g₀' x => type1TapeStep P desc g₀' (x : ZMod (P.G₀.order desc)) α)
    (fun S x μ => type1SimStep inp S (x : ZMod (P.G₀.order desc)) μ)
    (fun _ x γ z => isT1Win P desc γ (x : ZMod (P.G₀.order desc)) α z.1 z.2)
    (fun _ _ _ => type1LogExtract inp)
    (fun S hS hnoRoot x μ w hw => funext fun m => funext fun l => by
      by_cases hxm : (x : ZMod (P.G₀.order desc)) + m = 0 <;>
        simp only [type1TapeStep, type1SimStep, hxm, ↓reduceIte, inp]
      rw [← fullType1SimSig_setup (P := P) (desc := desc) (d := d)
        (α : ZMod (P.G₀.order desc)) (x : ZMod (P.G₀.order desc)) hS
        (μ : ZMod (P.G₀.order desc)) (m := m) hw w.ne_zero (hnoRoot _ hw)])
    (fun ws hS _ uUnit hu x μ mStar sStar log hz hw => by
      obtain ⟨⟨out, l, rem⟩, hz', hzeq⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzeq.symm
      have hls := ProbOracleComp.runWith_invariant _
        (fun st => ∀ c ∈ st.1, (x : ZMod (P.G₀.order desc)) + c.1 ≠ 0 →
          c.2 = fullSignVal (simG₀ inp (ws.map Units.val).toFinset (μ : ZMod _))
            (x : ZMod (P.G₀.order desc)) (α : ZMod _) c.1 c.2.salt)
        (fun q st hinv a st' hmem => by
          simp only [OracleComp.withSampleList, type1TapeStep, pmf_norm] at hmem
          supp_cases hmem
          intro c hc hxc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hinv c h1 hxc
          · rcases c with ⟨m', s'⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h2)
            simp only [hxc, ↓reduceIte, fullSignVal, inp])
        _ ([], ws) (by simp) _ (log, rem) hz'
      rw [type1LogExtract]
      rcases hfl : log.find? _ with _ | ⟨mᵢ, sᵢ⟩
      · obtain ⟨hnoX, hver, hfresh, ⟨mᵢ, sᵢ⟩, hp, hcoll⟩ := hw
        have hsᵢ := hls (mᵢ, sᵢ) hp (hnoX _ hp)
        rw [simG₀_setup _ hS, ← hu, ← Units.val_mul] at hsᵢ
        obtain ⟨hrne, hαeq⟩ := recoverY_eq_of_fullVerify_collision (Units.ne_zero (μ * uUnit))
          hsᵢ hver (fun heq => hfresh (heq ▸ hp)) hcoll
        exact ((by simpa using List.find?_eq_none.mp hfl (mᵢ, sᵢ) hp :
          ¬ (sStar.salt ≠ sᵢ.salt ∧
            (recoverY mᵢ sᵢ.salt mStar sStar.salt) • P.G₁.generator desc = inp.g1Tau))
          ⟨hrne, hαeq ▸ rfl⟩).elim
      · exact isSDHSolution_fullType1Extract_of_recoverY_eq (P := P) (desc := desc) (d := d)
          (α : ZMod _) (P.G₁.toFamily.smul_generator_injective desc
            (by simpa [inp, SDHInput.setup] using List.find?_some hfl : _ ∧ _).2))

private theorem sdhGame_zeroBranch_apply_true {d : ℕ}
    {R : SDHInput P desc d → PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc)}
    (h0 : R (SDHInput.setup P desc d 0) = PMF.pure (1, (SDHInput.setup P desc d 0).g0Pow 0)) :
    ((R (SDHInput.setup P desc d 0)).bind fun sol =>
      letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution P desc 0 sol))) true = 1 := by
  classical
  rw [h0, PMF.pure_bind]
  simp only [SDHInput.setup, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq,
    Fin.val_zero, pow_zero, one_smul]
  exact ite_eq_left_iff.mpr fun h =>
    (h (by simpa using isSDHSolution_of_root P desc (α := 0) (m := 0) (by simp))).elim

/-- **Adaptive unilateral Type-1 `d`-SDH reduction** for Full Boneh–Boyen (fixed-group intermediate
step toward `#5739`, `#5293`): every `qₛ`-query adaptive forger (`qₛ ≤ d`) wins `fullType1Game`
with probability at most `succProb(sdhGame ... (fullType1ToSDH ...)) + qₛ / (q - 1)`. -/
theorem succProbability_fullType1Game_le_sdh {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullType1Game P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A ·)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) := by
  classical
  refine succProb_le_add_div_of_mass (Nat.sub_pos_of_lt (P.G₀.prime_order desc).one_lt) ?_
  rw [div_eq_mul_inv]
  refine (fullGame_le_saltOracle hA (type1SaltOracle P desc) _
    (fun g₀' x y m => by simpa [type1SaltOracle] using closeTo_fullSignProb_units g₀' y.ne_zero m)
    (isT1Win P desc)).trans (add_le_add ?_ le_rfl)
  pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
  refine (PMF.bind_apply_mono_on_support _ true fun α _ => ?_).trans
    (PMF.uniformOfFintype_units_bind_le_uniformOfFintype _
      (sdhGame_zeroBranch_apply_true P desc (R := fun inp => fullType1ToSDH P desc d qₛ A inp)
        (by simp [fullType1ToSDH, SDHInput.setup])))
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
  refine (PMF.bind_apply_mono_on_support _ true fun (x : (ZMod (P.G₀.order desc))ˣ) _ =>
    PMF.bind_apply_mono_on_support _ true fun γ _ =>
      (type1_presample_eq P desc hA γ (x : ZMod (P.G₀.order desc)) α).le).trans ?_
  rw [bind_comm_two]
  exact type1_tape_le_sdh P desc hq hA α

private theorem type2_presample_split {qₛ : ℕ}
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (γ : (ZMod (P.G₀.order desc))ˣ)
    (α : ZMod (P.G₀.order desc)) (y : (ZMod (P.G₀.order desc))ˣ) :
    let pk := mkFullPK P desc γ α y
    ((ProbComp.eval ((A pk).runLog (type2SaltOracle P desc pk.g₀' α y))).bind fun ⟨out, log⟩ =>
      letI := Classical.propDecidable
      PMF.pure (decide (isT2Win P desc γ α y out log))) true ≤
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) qₛ).map List.ofFn).bind fun ws =>
      (ProbOracleComp.runWith
        (OracleComp.withSampleList (0 : ZMod (P.G₀.order desc))
          (type2TapeStep P desc pk.g₀' α y)) (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
        letI := Classical.propDecidable
        PMF.pure (decide (isT2TapeWin P desc γ α y ws out log))) true +
      (qₛ : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  classical
  intro pk
  let onOracle (q : ZMod (P.G₀.order desc)) (st : FullLog P desc × List (ZMod (P.G₀.order desc))) :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun w =>
      (type2TapeStep P desc pk.g₀' α y w q st.1).map fun p => (p.1, (p.2, st.2 ++ [w]))
  let μOn := ProbOracleComp.runWith onOracle (A pk) ([], [])
  have hforget : μOn.map (fun x => (x.1, x.2.1)) =
      ProbComp.eval ((A pk).runLog (type2SaltOracle P desc pk.g₀' α y)) := by
    rw [eval_runLog_eq_runLogPMF]
    refine ProbOracleComp.runWith_map_state onOracle _ Prod.fst (fun m st => ?_) (A pk) ([], [])
    simp only [onOracle, type2TapeStep, type2SaltOracle, ProbComp.eval_map, ProbComp.eval_uniform,
      pmf_norm]
    relabel_uniform ((Equiv.subRight m).trans
      (Equiv.mulRight₀ (y : ZMod (P.G₀.order desc))⁻¹ (inv_ne_zero y.ne_zero))) with w
  have hlog_inv (z) (hz : z ∈ μOn.support) := ProbOracleComp.runWith_invariant onOracle
    (fun st => ∀ w ∈ st.2, ∃ c ∈ st.1, c.1 + (y : ZMod (P.G₀.order desc)) * c.2.salt = w)
    (fun q st hinv a st' hm => by
      simp only [onOracle, type2TapeStep, PMF.pure_map] at hm
      supp_cases hm
      intro w' hw'
      rcases List.mem_append.mp hw' with h1 | h2
      · obtain ⟨c, hc, heq⟩ := hinv w' h1
        exact ⟨c, List.mem_append_left _ hc, heq⟩
      · obtain rfl := List.mem_singleton.mp h2
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
          dsimp only [fullSignVal]
          rw [mul_left_comm, mul_inv_cancel₀ y.ne_zero, mul_one, add_sub_cancel]⟩)
    (A pk) ([], []) (by simp) z.1 z.2 hz
  have hR := congrArg (fun ν => (ν.bind fun ⟨out, log, ws⟩ =>
    PMF.pure (decide (isT2TapeWin P desc γ α y ws out log))) true)
    ((hA pk).runWith_withSampleList_eq_online_suffix
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (0 : ZMod (P.G₀.order desc))
      (type2TapeStep P desc pk.g₀' α y) [] [])
  simp only [List.nil_append, List.length_nil, Nat.add_zero, pmf_norm] at hR
  rw [← hforget]
  simp only [pmf_norm]
  rw [hR]
  refine PMF.bind_apply_le_add_const_on_support μOn true fun ⟨out, log, used⟩ hz => ?_
  by_cases hwin : isT2Win P desc γ α y out log
  · simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hwin, ↓reduceIte]
    rcases hwin with hbx | ⟨hv, hfr⟩
    · simp [isT2TapeWin, hbx, PMF.pure_apply]
    · have hnu : out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt ∉ used := fun hin =>
        (hlog_inv _ hz _ hin).elim fun c ⟨hc, heq⟩ => hfr c hc heq.symm
      have hbound := PMF.one_le_map_true_add_of_not_mem_ofFn_iid
        (out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt) (qₛ - used.length)
        (fun rem => decide (isT2TapeWin P desc γ α y (used ++ List.ofFn rem) out log))
        fun rem hmr => decide_eq_true (Or.inr ⟨hv, by simp [hnu, hmr]⟩)
      rw [PMF.map, ZMod.card] at hbound
      refine hbound.trans (add_le_add le_rfl ?_)
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.sub_le qₛ _)) _
  · simp [hwin, PMF.pure_apply]

private theorem type2_tape_le_sdh {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (α : (ZMod (P.G₀.order desc))ˣ) :
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) qₛ).map List.ofFn).bind fun ws =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
          let pk := mkFullPK P desc γ (α : ZMod (P.G₀.order desc)) y
          (ProbOracleComp.runWith
            (OracleComp.withSampleList (0 : ZMod (P.G₀.order desc))
              (type2TapeStep P desc pk.g₀' (α : ZMod (P.G₀.order desc)) y)) (A pk) ([], ws)).bind
            fun ⟨out, log, _⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT2TapeWin P desc γ (α : ZMod (P.G₀.order desc)) y ws out log)))
        true ≤
    ((fullType2ToSDH P desc d qₛ A (SDHInput.setup P desc d (α : ZMod (P.G₀.order desc)))).bind
      fun sol => letI := Classical.propDecidable
        PMF.pure (decide (IsSDHSolution P desc (α : ZMod (P.G₀.order desc)) sol))) true := by
  set inp := SDHInput.setup P desc d (α : ZMod (P.G₀.order desc))
  rw [fullType2ToSDH, ite_eq_right (show inp.g1Tau ≠ 0 from
    smul_ne_zero α.ne_zero (P.G₁.generator_ne_zero desc)), PMF.bind_bind]
  refine (sdh_tape_rebase_le hq hA (α : ZMod (P.G₀.order desc))
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) (0 : ZMod (P.G₀.order desc)) id
    (fun _ => inp.g1Tau) (fun y => (y : ZMod (P.G₀.order desc)) • P.G₁.generator desc)
    (fun g₀' y => type2TapeStep P desc g₀' (α : ZMod (P.G₀.order desc)) y) (type2SimStep inp)
    (fun ws y γ z => isT2TapeWin P desc γ (α : ZMod (P.G₀.order desc)) y ws z.1 z.2)
    (type2LogExtract inp)
    (fun S hS hnoRoot y μ w hw => funext fun m => funext fun l => by
      simp only [type2TapeStep, type2SimStep, inp]
      rw [← fullType2SimSig_setup (P := P) (desc := desc) (d := d) (α : ZMod (P.G₀.order desc))
        y.ne_zero hS (μ : ZMod (P.G₀.order desc)) (m := m) (by simpa using hw)
        (hnoRoot w (by simpa using hw))])
    (fun ws hS hnoRoot uUnit hu y μ mStar sStar log _ hw => by
      rw [type2LogExtract]
      rcases hfl : log.find? _ with _ | ⟨mᵢ, sᵢ⟩
      · exact hw.elim
          (fun ⟨⟨mᵢ, sᵢ⟩, hp, hp0⟩ => ((by simpa using List.find?_eq_none.mp hfl (mᵢ, sᵢ) hp :
            ¬ inp.g1Tau + mᵢ • P.G₁.generator desc = 0)
            ((setup_root_iff P desc d (α : ZMod (P.G₀.order desc)) mᵢ).mpr hp0)).elim)
          (fun ⟨hver, hfr⟩ => isSDHSolution_fullType2Extract (P := P) (desc := desc) (d := d)
            (α : ZMod (P.G₀.order desc)) (y : ZMod (P.G₀.order desc)) hS hnoRoot μ.ne_zero
            (by simpa [List.mem_toFinset] using hfr)
            (by
              rw [simG₀_setup _ hS, ← hu, ← Units.val_mul]
              exact hver))
      · simpa [inp, SDHInput.setup] using isSDHSolution_of_root P desc
          ((setup_root_iff P desc d (α : ZMod (P.G₀.order desc)) mᵢ).mp
            (by simpa using List.find?_some hfl)))).trans_eq (by simp only [List.map_id, inp])

/-- **Adaptive unilateral Type-2 `d`-SDH reduction** for Full Boneh–Boyen (fixed-group intermediate
step toward `#5739`, `#5293`): every `qₛ`-query adaptive forger (`qₛ ≤ d`) wins `fullType2Game`
with probability at most `succProb(sdhGame ... (fullType2ToSDH ...)) + (2 * qₛ) / q`. -/
theorem succProbability_fullType2Game_le_sdh {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullType2Game P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A ·)) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  classical
  refine succProb_le_add_div_of_mass (P.G₀.prime_order desc).pos ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, ENNReal.add_div, ← add_assoc, div_eq_mul_inv]
  refine (fullGame_le_saltOracle hA (type2SaltOracle P desc) _
    (fun g₀' x y m => by simpa [type2SaltOracle] using closeTo_fullSignProb_uniform g₀' y.ne_zero m)
    (isT2Win P desc)).trans (add_le_add ?_ le_rfl)
  rw [← div_eq_mul_inv]
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
  refine (PMF.bind_apply_le_add_const_on_support _ true fun α _ => ?_).trans
    (add_le_add (PMF.uniformOfFintype_units_bind_le_uniformOfFintype _
      (sdhGame_zeroBranch_apply_true P desc (R := fun inp => fullType2ToSDH P desc d qₛ A inp)
        (by simp [fullType2ToSDH, SDHInput.setup]))) le_rfl)
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
  refine (PMF.bind_apply_le_add_const_on_support _ true fun y _ =>
    PMF.bind_apply_le_add_const_on_support _ true fun γ _ =>
      type2_presample_split P desc hA γ (α : ZMod (P.G₀.order desc)) y).trans
    (add_le_add ((bind_comm_two _ _ _ _).symm ▸ type2_tape_le_sdh P desc hq hA α) le_rfl)

end Type1AndType2

/-! ### Combined `sEUF-CMA` and `EUF-CMA` bounds -/

section CombinedBounds

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

/-- **Type-1 / Type-2 dichotomy** for Full Boneh–Boyen: every valid fresh `sEUF-CMA` forgery
triggers either the Type-1 collision event or the Type-2 fresh-exponent / root-hit event. -/
theorem succProbability_fullSufCmaGame_le_add
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))) :
    Game.succProbability (fullSufCmaGame P desc A) ≤
      Game.succProbability (fullType1Game P desc A) +
        Game.succProbability (fullType2Game P desc A) := by
  classical
  have hmass : (fullSufCmaGame P desc A) true ≤
      (fullType1Game P desc A) true + (fullType2Game P desc A) true := by
    rw [fullSufCmaGame_eq]
    unfold fullType1Game fullType2Game
    refine PMF.bind_apply_le_add_on_support _ true fun γ _ =>
      PMF.bind_apply_le_add_on_support _ true fun x _ =>
        PMF.bind_apply_le_add_on_support _ true fun y _ =>
          PMF.bind_apply_le_add_on_support _ true fun ⟨⟨mStar, sStar⟩, log⟩ _ => ?_
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    by_cases hwin :
        fullVerify (P.pair desc) ((γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc)
          (P.G₁.generator desc) ((x : ZMod (P.G₀.order desc)) • P.G₁.generator desc)
          ((y : ZMod (P.G₀.order desc)) • P.G₁.generator desc) mStar sStar ∧
        (mStar, sStar) ∉ log
    · rw [ite_eq_left_iff.mpr fun h => (h hwin).elim]
      by_cases hx0 : ∃ p ∈ log, (x : ZMod (P.G₀.order desc)) + p.1 = 0
      · rw [ite_eq_left_iff.mpr fun h => (h (Or.inl hx0)).elim]
        exact le_add_self
      · have hnx0 : ∀ p ∈ log, (x : ZMod (P.G₀.order desc)) + p.1 ≠ 0 :=
          fun p hp h0 => hx0 ⟨p, hp, h0⟩
        by_cases hcol : ∃ p ∈ log,
            mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt =
              p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt
        · rw [ite_eq_left_iff.mpr fun h => (h ⟨hnx0, hwin.1, hwin.2, hcol⟩).elim]
          exact le_self_add
        · have hnc : ∀ p ∈ log, mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt ≠
              p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt := fun p hp h => hcol ⟨p, hp, h⟩
          rw [ite_eq_left_iff.mpr fun h => (h (Or.inr ⟨hwin.1, hnc⟩)).elim]
          exact le_add_self
    · rw [ite_eq_right_iff.mpr fun h => (hwin h).elim]
      exact zero_le
  ennreal_to_nnreal [Game.succProbability] using hmass

private theorem closeTo_fullTypeToSDH_core {α β γ R : Type} {p : Prop} [Decidable p]
    (r0 : R) (qₛ : ℕ)
    {μ₁ ν₁ : PMF α} {δ₁ : ℝ≥0} (h₁ : CloseTo μ₁ ν₁ (δ₁ : ℝ≥0∞))
    {μ₂ ν₂ : PMF β} {δ₂ : ℝ≥0} (h₂ : CloseTo μ₂ ν₂ (δ₂ : ℝ≥0∞))
    {μ₃ ν₃ : PMF γ} {δ₃ : ℝ≥0} (h₃ : CloseTo μ₃ ν₃ (δ₃ : ℝ≥0∞))
    (check : List α → Option (ZMod (P.G₀.order desc)))
    (hit : ZMod (P.G₀.order desc) → R) (run : List α → β → γ → PMF R) :
    CloseTo
      (if p then PMF.pure r0
       else ((PMF.iid μ₁ qₛ).map List.ofFn).bind fun ws =>
         match check ws with
         | some w => PMF.pure (hit w)
         | none => μ₂.bind fun b => μ₃.bind fun c => run ws b c)
      (if p then PMF.pure r0
       else ((PMF.iid ν₁ qₛ).map List.ofFn).bind fun ws =>
         match check ws with
         | some w => PMF.pure (hit w)
         | none => ν₂.bind fun b => ν₃.bind fun c => run ws b c)
      (((qₛ : ℝ≥0) * δ₁ + δ₂ + δ₃ : ℝ≥0) : ℝ≥0∞) := by
  split_ifs with hp
  · exact (CloseTo.refl _).mono zero_le
  · refine (((h₁.iid qₛ).map List.ofFn).bind (δ := (δ₂ : ℝ≥0∞) + (δ₃ : ℝ≥0∞))
      fun ws _ => ?_).mono ?_
    · split
      · exact (CloseTo.refl _).mono zero_le
      · exact h₂.bind fun _ _ => h₃.bind_left _
    · push_cast
      ring_nf
      exact le_rfl

private theorem closeTo_fullType1ToSDH {d qₛ : ℕ}
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (inp : SDHInput P desc d)
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ) {δ₁ : ℝ≥0}
    (hunit : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) unitLaw (δ₁ : ℝ≥0∞)) :
    CloseTo (fullType1ToSDH P desc d qₛ A inp)
      (fullType1ToSDH P desc d qₛ A inp unitLaw)
      ((((qₛ + 2 : ℕ) : ℝ≥0) * δ₁ : ℝ≥0) : ℝ≥0∞) := by
  refine (closeTo_fullTypeToSDH_core P desc (1, inp.g0Pow 0) qₛ hunit hunit hunit
    (fun ws => (ws.map Units.val).find? fun w => decide (inp.g1Tau + w • P.G₁.generator desc = 0))
    (fun w => (1 + w, inp.g0Pow 0)) _).mono ?_
  exact ENNReal.coe_le_coe.mpr (by push_cast; ring_nf; exact le_rfl)

private theorem closeTo_fullType2ToSDH {d qₛ : ℕ}
    (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (inp : SDHInput P desc d)
    (expLaw : PMF (ZMod (P.G₀.order desc))) {δ₂ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) expLaw (δ₂ : ℝ≥0∞))
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ) {δ₁ : ℝ≥0}
    (hunit : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) unitLaw (δ₁ : ℝ≥0∞)) :
    CloseTo (fullType2ToSDH P desc d qₛ A inp)
      (fullType2ToSDH P desc d qₛ A inp expLaw unitLaw)
      (((qₛ : ℝ≥0) * δ₂ + 2 * δ₁ : ℝ≥0) : ℝ≥0∞) := by
  refine (closeTo_fullTypeToSDH_core P desc (1, inp.g0Pow 0) qₛ hexp hunit hunit
    (fun ws => ws.find? fun w => decide (inp.g1Tau + w • P.G₁.generator desc = 0))
    (fun w => (1 + w, inp.g0Pow 0)) _).mono ?_
  exact ENNReal.coe_le_coe.mpr (by ring_nf; exact le_rfl)

private theorem succProbability_le_sdh_of_closeTo {d : ℕ} {g : Game}
    {R R' : SDHInput P desc d → PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc)} {ε δ : ℝ≥0}
    (hbound : Game.succProbability g ≤ Game.succProbability (sdhGame P desc d R) + ε)
    (hclose : ∀ inp, CloseTo (R inp) (R' inp) (δ : ℝ≥0∞)) :
    Game.succProbability g ≤ Game.succProbability (sdhGame P desc d R') + ε + δ := by
  have hcloseGame : CloseTo (sdhGame P desc d R) (sdhGame P desc d R') (δ : ℝ≥0∞) :=
    CloseTo.bind_right _ fun _ _ => (hclose _).bind_left _
  have hsdh := Game.succProbability_le_add_of_advantage_le
    (Game.closeTo_iff_advantage_le.mp hcloseGame)
  calc
    Game.succProbability g ≤ Game.succProbability (sdhGame P desc d R) + ε := hbound
    _ ≤ (Game.succProbability (sdhGame P desc d R') + δ) + ε := add_le_add hsdh le_rfl
    _ = _ := by ring

/-- Helper generalizing `succProbability_fullType1Game_le_sdh` to an arbitrary `unitLaw`
within `CloseTo` distance `δ₁` of uniform, incurring `(qₛ + 2) * δ₁` additional loss. -/
private theorem succProbability_fullType1Game_le_sdh_of_laws {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ)
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ) {δ₁ : ℝ≥0}
    (hunit : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) unitLaw (δ₁ : ℝ≥0∞)) :
    Game.succProbability (fullType1Game P desc A) ≤
      Game.succProbability (sdhGame P desc d (fun inp =>
        fullType1ToSDH P desc d qₛ A inp unitLaw)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
        (((qₛ + 2 : ℕ) : ℝ≥0) * δ₁) :=
  succProbability_le_sdh_of_closeTo P desc (succProbability_fullType1Game_le_sdh P desc hq hA)
    fun inp => closeTo_fullType1ToSDH P desc A inp unitLaw hunit

/-- Helper generalizing `succProbability_fullType2Game_le_sdh` to arbitrary `(expLaw, unitLaw)`
within `CloseTo` distance `(δ₂, δ₁)` of uniform, incurring `qₛ * δ₂ + 2 * δ₁` additional loss. -/
private theorem succProbability_fullType2Game_le_sdh_of_laws {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ)
    (expLaw : PMF (ZMod (P.G₀.order desc))) {δ₂ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) expLaw (δ₂ : ℝ≥0∞))
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ) {δ₁ : ℝ≥0}
    (hunit : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) unitLaw (δ₁ : ℝ≥0∞)) :
    Game.succProbability (fullType2Game P desc A) ≤
      Game.succProbability (sdhGame P desc d (fun inp =>
        fullType2ToSDH P desc d qₛ A inp expLaw unitLaw)) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) +
        ((qₛ : ℝ≥0) * δ₂ + 2 * δ₁) :=
  succProbability_le_sdh_of_closeTo P desc (succProbability_fullType2Game_le_sdh P desc hq hA)
    fun inp => closeTo_fullType2ToSDH P desc A inp expLaw hexp unitLaw hunit

/-- Helper generalizing `succProbability_fullSufCmaGame_le_sdh` to arbitrary `(unitLaw, expLaw)`
within `CloseTo` distance `(δ₁, δ₂)` of uniform. -/
theorem succProbability_fullSufCmaGame_le_sdh_of_laws {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ)
    (unitLaw : PMF (ZMod (P.G₀.order desc))ˣ) {δ₁ : ℝ≥0}
    (hunit : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) unitLaw (δ₁ : ℝ≥0∞))
    (expLaw : PMF (ZMod (P.G₀.order desc))) {δ₂ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) expLaw (δ₂ : ℝ≥0∞)) :
    Game.succProbability (fullSufCmaGame P desc A) ≤
      Game.succProbability (sdhGame P desc d (fun inp =>
        fullType1ToSDH P desc d qₛ A inp unitLaw)) +
        Game.succProbability (sdhGame P desc d (fun inp =>
          fullType2ToSDH P desc d qₛ A inp expLaw unitLaw)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) +
        (((qₛ + 4 : ℕ) : ℝ≥0) * δ₁ + (qₛ : ℝ≥0) * δ₂) := by
  have h1 := succProbability_fullType1Game_le_sdh_of_laws P desc hq hA unitLaw hunit
  have h2 := succProbability_fullType2Game_le_sdh_of_laws P desc hq hA expLaw hexp unitLaw hunit
  calc
    Game.succProbability (fullSufCmaGame P desc A)
      ≤ Game.succProbability (fullType1Game P desc A) +
          Game.succProbability (fullType2Game P desc A) :=
        succProbability_fullSufCmaGame_le_add P desc A
    _ ≤ (Game.succProbability (sdhGame P desc d (fun inp =>
          fullType1ToSDH P desc d qₛ A inp unitLaw)) +
          (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
          (((qₛ + 2 : ℕ) : ℝ≥0) * δ₁)) +
        (Game.succProbability (sdhGame P desc d (fun inp =>
          fullType2ToSDH P desc d qₛ A inp expLaw unitLaw)) +
          ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) +
          ((qₛ : ℝ≥0) * δ₂ + 2 * δ₁)) := add_le_add h1 h2
    _ = _ := by push_cast; ring

/-- **Adaptive `sEUF-CMA` reduction for Full Boneh–Boyen** (fixed-group unilateral `d`-SDH step;
word-level strict-PPT certification and asymptotic `QSDHHard` security live in
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity`):
for every adaptive forger `A` making at most `qₛ` signing queries (`qₛ ≤ d`),
`succProb(fullSufCmaGame) ≤ succProb(sdhGame (fullType1ToSDH)) + succProb(sdhGame (fullType2ToSDH))
+ qₛ / (q - 1) + (2 * qₛ) / q`. -/
theorem succProbability_fullSufCmaGame_le_sdh {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullSufCmaGame P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A ·)) +
        Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A ·)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  simpa only [mul_zero, add_zero] using succProbability_fullSufCmaGame_le_sdh_of_laws P desc hq hA
    (PMF.uniformOfFintype _) (δ₁ := 0) (CloseTo.refl _)
    (PMF.uniformOfFintype _) (δ₂ := 0) (CloseTo.refl _)

/-- **Adaptive `EUF-CMA` reduction for Full Boneh–Boyen** (fixed-group unilateral `d`-SDH step;
word-level strict-PPT certification and asymptotic `QSDHHard` security live in
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity`):
for every adaptive forger `A` making at most `qₛ` signing queries (`qₛ ≤ d`),
`succProb(fullEufCmaGame) ≤ succProb(sdhGame (fullType1ToSDH)) + succProb(sdhGame (fullType2ToSDH))
+ qₛ / (q - 1) + (2 * qₛ) / q`. -/
theorem succProbability_fullEufCmaGame_le_sdh {d qₛ : ℕ} (hq : qₛ ≤ d)
    {A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
      (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullEufCmaGame P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A ·)) +
        Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A ·)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  let _ : Inhabited (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := ⟨⟨0, 0⟩⟩
  exact ((fullScheme P desc).succProbability_eufCmaExperiment_le A).trans
    (succProbability_fullSufCmaGame_le_sdh P desc hq hA)

end CombinedBounds

end Cslib.Crypto.BonehBoyenSig
