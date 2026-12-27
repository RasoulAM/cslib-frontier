/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.KZG.Scheme
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Asymptotic and Finite-Control Concrete t-SDH and KZG Evaluation-Binding Security

This module formalizes the novel bilateral `t`-Strong Diffie-Hellman (`TSDH`) assumption,
typed-output single-point evaluation-binding security (`EvalBindingSecure`), membership-checked
raw-word single-point evaluation binding (`evalBindingWordGame`), finite-control concrete
`Game.SuccWithin` transfers, and fixed-group refutations over any
`P : Cslib.Crypto.PairingGroupFamily`:

* **`PairingGroupFamily.TSDH`**: novel to this library; asymptotic bilateral `t`-SDH assumption
  parameterized by an arbitrary group setup law `setup : ℕ → PMF P.G₀.Desc` and arbitrary degree
  schedule `deg : ℕ → ℕ`. Given `[τ ^ i]₀, [τ ^ i]₁` for `0 ≤ i ≤ deg n` and `g1Tau = τ • g₁`
  (even at `deg n = 0`) for uniform `τ : ZMod q` (including `0`), a uniform strict PPT adversary
  outputs `(z, w)` with `e(w, [τ]₁ - z • g₁) = g_T` (matching `(τ + c)⁻¹ • g₀` under `c = -z`).
* **`PairingGroupFamily.EvalBindingSecure`**: novel to this library; asymptotic typed-output
  single-point evaluation-binding security for any SRS distribution
  `srsSetup : ℕ → PMF (KZGInstance P)`, requiring negligible probability that a uniform strict PPT
  adversary outputs a typed `EvalEquivocation` `(comm, z, y₁, π₁, y₂, π₂)` with `y₁ ≠ y₂` where
  both openings pass `kzgVerifySingle`.
* **`PairingGroupFamily.evalBindingToTSDH` & `evalBindingSecure_of_tSDH`**: explicit certified PPT
  reduction step via `extractTrapdoor_of_equivocation` and statistical closeness of
  `kzgSampleInstance` to uniform `τ : ZMod q` within `1 / 2 ^ n`.
* **Finite-control concrete security (`WithinTSDHControl`, `WithinEvalBindingControl`,
  `exists_evalBinding_succWithin_of_tSDHControlWithin`, `tSDH_of_controlWithin`,
  `evalBindingSecure_of_controlWithin`):** lifts `evalBindingToTSDH` through finite-control
  `ControlProfile` budgets with uniform overheads hoisted outside `setup`, `deg`, and `εTSDH`,
  yielding non-vacuous `< 1` concrete bounds (`kzgEvalBindingConcreteBound_lt_one`) on every
  setup including fixed pairing curves (`setup := fun _ => PMF.pure d₀`), together with asymptotic
  recovery on growing-order pairing group families.
* **Membership-checked raw-word evaluation binding (`EvalBindingWordAdversary`,
  `evalBindingWordGame`, `evalBindingWordToTSDH`,
  `exists_evalBindingWord_succWithin_of_tSDHControlWithin`,
  `evalBindingWord_indistinguishable_of_tSDH`):** pairs raw bit-string adversary outputs directly
  with `kzgVerifySingleWord cm` under `cm : CanonicalElemMembership P.G₀` and reduces both
  concretely and asymptotically to `TSDH`.
* **Fixed-group concrete lower bounds and asymptotic refutations (`zeroTauTSDHAdversary`,
  `zeroTauEvalEquivocator`, `zeroTauEvalWordEquivocator`, `not_tSDH_succWithin_const_lt`,
  `not_tSDH_const_group`, `not_evalBinding_succWithin_const_lt`,
  `not_evalBindingSecure_kzgHonestSetup_const`, `not_evalBindingWord_succWithin_const_lt`,
  `not_evalBindingWord_const_group`):** proves that asymptotic `TSDH`, `EvalBindingSecure`, and
  raw-word binding fail on every fixed pairing group `d₀` at the `1 / P.G₀.order d₀` guessing
  floor, so asymptotic statements require a growing-order `PairingGroupFamily` while fixed curves
  use the concrete `Game.SuccWithin` transfers.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Protocols.KZG Turing.MultiTapeTM
open scoped ENNReal NNReal

section TSDH

/-- Public input passed to an asymptotic `t`-SDH or KZG evaluation-binding adversary: unary
security parameter `n`, group parameters `d`, unary degree bound `deg n`, and the SRS. -/
structure TSDHInput (P : PairingGroupFamily) where
  /-- Security parameter passed in unary. -/
  secParam : ℕ
  /-- Public pairing-group parameters. -/
  groupParameters : P.G₀.Desc
  /-- Supported maximum degree passed in unary. -/
  degree : ℕ
  /-- Degree-`degree` structured reference string. -/
  srs : KZGSRS P groupParameters degree

/-- Framed encoding of `TSDHInput P`. -/
enc_structure encTSDHInput (P : PairingGroupFamily) : TSDHInput P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  degree : encUnary,
  srs : (encKZGSRS P groupParameters degree) using (encKZGSRS P groupParameters degree).injective

/-- Typed output of a `t`-SDH adversary: a shift scalar `point` and group element `witness`. -/
@[ext] structure TSDHOutput (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Scalar shift `z : ZMod q` targeting `(τ - z)⁻¹ • g₀`. -/
  point : ZMod (P.G₀.order d)
  /-- Witness group element in `P.G₀`. -/
  witness : P.G₀.Carrier d

/-- Raw bit-string representation of `TSDHOutput`: binary scalar followed by encoded `G₀` element.
-/
@[ext] structure TSDHOutputWord where
  /-- Binary natural representative of `point`. -/
  point : ℕ
  /-- Encoded group element in `P.G₀`. -/
  witness : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `TSDHOutputWord`. -/
enc_structure encTSDHOutputWord : TSDHOutputWord where
  point : encNat,
  witness : encBits

/-- Encode a typed `TSDHOutput` into `TSDHOutputWord`. -/
@[expose] def TSDHOutput.encode {P : PairingGroupFamily} (d : P.G₀.Desc)
    (out : TSDHOutput P d) : TSDHOutputWord where
  point := out.point.val
  witness := P.G₀.encode d out.witness

/-- An asymptotic `t`-SDH adversary over `P`. -/
abbrev TSDHAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp (TSDHOutput P d)

/-- Uniform strict-PPT efficiency predicate for `TSDHAdversary`. -/
@[expose] def TSDHAdversary.IsPPT {P : PairingGroupFamily} (adversary : P.TSDHAdversary) : Prop :=
  IsPPTOn (P.encTSDHInput) encTSDHOutputWord fun x =>
    TSDHOutput.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Asymptotic `t`-SDH experiment for group setup `setup` and degree schedule `deg`: draws `d`,
samples uniform trapdoor `τ`, gives `KZGSRS.setup P d (deg n) τ`, and accepts when
`e(out.witness, [τ]₁ - out.point • g₁) = g_T`. -/
@[expose] noncomputable def tsdhGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (adversary : P.TSDHAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let srs := KZGSRS.setup P d (deg n) τ
  let out ← ProbComp.eval (adversary n d (deg n) srs)
  return decide (P.pair d out.witness (srs.g1Tau - out.point • P.G₁.generator d) = P.GT.generator d)

/-- The asymptotic bilateral `t`-Strong Diffie–Hellman assumption (`t`-SDH) over a pairing group
family `P` for setup law `setup` and degree schedule `deg`: novel to this library, asking every
uniform strict PPT adversary given `(1^n, d, 1^(deg n), KZGSRS.setup P d (deg n) τ)` for uniform
`τ : ZMod (P.G₀.order d)` to find `(z, w)` with `e(w, [τ]₁ - z • g₁) = g_T` (matching
`(τ + c)⁻¹ • g₀` under `c = -z`, cf. [KateZaveruchaGoldberg2010] and Boneh–Boyen 2004/2008) with
only negligible probability.

Differs from asymmetric Boneh–Boyen `q`-SDH (and `BonehBoyenSig.QSDHHard`) in three respects:
1. `KZGSRS.setup` exposes `[τ ^ i]₁` for all `0 ≤ i ≤ deg n` in `G₁` (bilateral `t`-SDH, strictly
   stronger than asymmetric `q`-SDH which only gives `[τ]₁`) and still exposes `g1Tau = τ • g₁`
   when `deg n = 0`;
2. `τ` is sampled from `ZMod q` including `0` (where recognizing `g1Tau = 0` lets a PPT adversary
   win via `(1, -g₀)` with probability `1 / q`) rather than `(ZMod q)ˣ`;
3. `setup` and `deg` are arbitrary (superpolynomial `deg n` grants PPT adversaries superpolynomial
   time via unary `degree`/`srs`, and `setup` need not be efficiently samplable) against uniform
   strict PPT adversaries.

Computing `τ` solves `TSDH` for any `z ≠ τ`, so `TSDH` is stronger than
`PrimeOrderGroupFamily.DiscreteLog`; no formal implication to or from `DiscreteLog`, `CDH`,
`CoCDH`, `DecisionBDH`, or `BonehBoyenSig.QSDHHard` is proved here. Plausible in the generic
bilinear group model on cryptographic pairing families for polynomially bounded `deg`, efficiently
samplable nondegenerate `setup`, and superpolynomially growing `q`. This is a hypothesis, not a
theorem. -/
@[expose] def TSDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) : Prop :=
  ∀ adversary : P.TSDHAdversary, adversary.IsPPT →
    Negligible fun n => (P.tsdhGame setup deg adversary n).succProbability

end TSDH

section EvalBinding

/-- Typed output of a KZG single-point evaluation-binding adversary: commitment, evaluation point,
and two candidate openings `(value₁, proof₁)` and `(value₂, proof₂)`. -/
@[ext] structure EvalEquivocation (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Target KZG commitment in `P.G₀`. -/
  commitment : P.G₀.Carrier d
  /-- Evaluation point in `ZMod (P.G₀.order d)`. -/
  point : ZMod (P.G₀.order d)
  /-- First claimed evaluation value. -/
  value₁ : ZMod (P.G₀.order d)
  /-- First evaluation proof in `P.G₀`. -/
  proof₁ : P.G₀.Carrier d
  /-- Second claimed evaluation value. -/
  value₂ : ZMod (P.G₀.order d)
  /-- Second evaluation proof in `P.G₀`. -/
  proof₂ : P.G₀.Carrier d

/-- Raw bit-string representation of `EvalEquivocation`. -/
@[ext] structure EvalEquivocationWord where
  /-- Encoded commitment in `P.G₀`. -/
  commitment : List Bool
  /-- Binary natural representative of `point`. -/
  point : ℕ
  /-- Binary natural representative of `value₁`. -/
  value₁ : ℕ
  /-- Encoded first proof in `P.G₀`. -/
  proof₁ : List Bool
  /-- Binary natural representative of `value₂`. -/
  value₂ : ℕ
  /-- Encoded second proof in `P.G₀`. -/
  proof₂ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `EvalEquivocationWord`. -/
enc_structure encEvalEquivocationWord : EvalEquivocationWord where
  commitment : encBits,
  point : encNat,
  value₁ : encNat,
  proof₁ : encBits,
  value₂ : encNat,
  proof₂ : encBits

/-- Encode a typed `EvalEquivocation` into `EvalEquivocationWord`. -/
@[expose] def EvalEquivocation.encode {P : PairingGroupFamily} (d : P.G₀.Desc)
    (e : EvalEquivocation P d) : EvalEquivocationWord where
  commitment := P.G₀.encode d e.commitment
  point := e.point.val
  value₁ := e.value₁.val
  proof₁ := P.G₀.encode d e.proof₁
  value₂ := e.value₂.val
  proof₂ := P.G₀.encode d e.proof₂

/-- An evaluation-binding adversary against KZG over `P`. -/
abbrev EvalBindingAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp (EvalEquivocation P d)

/-- Uniform strict-PPT efficiency predicate for `EvalBindingAdversary`. -/
@[expose] def EvalBindingAdversary.IsPPT {P : PairingGroupFamily}
    (adversary : P.EvalBindingAdversary) : Prop :=
  IsPPTOn P.encTSDHInput encEvalEquivocationWord fun x =>
    EvalEquivocation.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Honest PPT KZG SRS generator: draws group parameters from `setup n` and samples a degree-`deg n`
SRS using `kzgSampleInstance P n d (deg n)`. -/
@[expose] noncomputable def kzgHonestSetup (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) : PMF (KZGInstance P) := do
  let d ← setup n
  ProbComp.eval (P.kzgSampleInstance n d (deg n))

/-- Ideal typed-SRS setup distribution used in security proofs: draws group parameters from
`setup n` and samples a uniform trapdoor `τ : ZMod (P.G₀.order d)`. -/
@[expose] noncomputable def kzgIdealSetup (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) : PMF (KZGInstance P) := do
  let d ← setup n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
    ⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩

/-- Asymptotic single-point evaluation-binding game for an SRS distribution `srsSetup`: draws a
`KZGInstance`, runs the adversary on `(n, inst.desc, inst.degree, inst.srs)`, and accepts when two
distinct values `e.value₁ ≠ e.value₂` both verify against the same commitment and point. -/
@[expose] noncomputable def evalBindingGame (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) (adversary : P.EvalBindingAdversary) (n : ℕ) : Game := do
  let inst ← srsSetup n
  let e ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
  return decide (e.value₁ ≠ e.value₂ ∧
    kzgVerifySingle inst.srs e.commitment e.point e.value₁ e.proof₁ = true ∧
    kzgVerifySingle inst.srs e.commitment e.point e.value₂ e.proof₂ = true)

/-- Asymptotic single-point evaluation-binding security for KZG polynomial commitments over `P`
under SRS setup distribution `srsSetup`: novel to this library, requiring that every uniform strict
PPT adversary produces a valid typed `EvalEquivocation` with negligible probability.

Differs from standard KZG evaluation binding (cf. [KateZaveruchaGoldberg2010]) by covering
single-point evaluation binding only (leaving polynomial binding, multi-point binding, and hiding
outside its scope), quantifying over typed `EvalEquivocation` outputs (valid group encodings)
rather than arbitrary words passed to `kzgVerifySingleWord`, allowing arbitrary `srsSetup`, and
clocking adversaries in `|(1^n, d, 1^deg, srs)|`. Plausible under `kzgHonestSetup setup deg`
whenever `TSDH setup deg` holds (`evalBindingSecure_of_tSDH`). This is a security definition
(hypothesis/target property), not a theorem. -/
@[expose] def EvalBindingSecure (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) : Prop :=
  ∀ adversary : P.EvalBindingAdversary, adversary.IsPPT →
    Negligible fun n => (P.evalBindingGame srsSetup adversary n).succProbability

end EvalBinding

section Reduction

/-- Explicit `t`-SDH reduction built from any single-point evaluation-binding adversary `A`: runs
`A` to obtain `(comm, z, y₁, π₁, y₂, π₂)` and outputs `(z, kzgExtractTrapdoor y₁ π₁ y₂ π₂)`. -/
@[expose] def evalBindingToTSDH (P : PairingGroupFamily) (adversary : P.EvalBindingAdversary) :
    P.TSDHAdversary :=
  fun n d deg srs => do
    let e ← adversary n d deg srs
    return ⟨e.point, kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂⟩

private def evalEquivocationWordExtract (P : PairingGroupFamily) (d : P.G₀.Desc)
    (w : EvalEquivocationWord) : TSDHOutputWord :=
  let q := P.G₀.order d
  let invDiff := PrimeOrderGroupFamily.extractNatOrZero q w.value₂ 1 w.value₁ 0
  let negProof₂ := P.G₀.smul (d, q - 1, w.proof₂)
  let diffProof := P.G₀.add (d, w.proof₁, negProof₂)
  ⟨w.point, P.G₀.smul (d, invDiff, diffProof)⟩

private theorem evalEquivocationWordExtract_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (e : EvalEquivocation P d) :
    evalEquivocationWordExtract P d (EvalEquivocation.encode d e) =
      TSDHOutput.encode d ⟨e.point, kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂⟩ := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have hinv : ((PrimeOrderGroupFamily.extractNatOrZero (P.G₀.order d) e.value₂.val 1
      e.value₁.val 0 : ℕ) : ZMod (P.G₀.order d)) = (e.value₂ - e.value₁)⁻¹ := by
    simp [PrimeOrderGroupFamily.extractNatOrZero_cast]
  unfold evalEquivocationWordExtract
  dsimp only [EvalEquivocation.encode, TSDHOutput.encode, kzgExtractTrapdoor]
  rw [P.G₀.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg,
    P.G₀.smul_encode, hinv]

private theorem computableInPolyTime_evalEquivocationWordExtract (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.TSDHInput × EvalEquivocationWord =>
        evalEquivocationWordExtract P p.1.groupParameters p.2)
      (encProd P.encTSDHInput encEvalEquivocationWord) encTSDHOutputWord := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_smul
  realize_ppt [evalEquivocationWordExtract]

/-- Converting an evaluation-binding adversary to a `t`-SDH adversary via `evalBindingToTSDH`
preserves uniform strict PPT. -/
theorem isPPT_evalBindingToTSDH (P : PairingGroupFamily) {adversary : P.EvalBindingAdversary}
    (hA : adversary.IsPPT) : (P.evalBindingToTSDH adversary).IsPPT := by
  have heq :
      (fun x : P.TSDHInput => TSDHOutput.encode x.groupParameters <$>
        P.evalBindingToTSDH adversary x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => evalEquivocationWordExtract P x.groupParameters <$>
        (EvalEquivocation.encode x.groupParameters <$>
          adversary x.secParam x.groupParameters x.degree x.srs) := by
    funext x
    simp only [evalBindingToTSDH, Functor.map_map, evalEquivocationWordExtract_encode,
      bind_pure_comp]
  rw [TSDHAdversary.IsPPT, heq]
  exact hA.map_with (computableInPolyTime_evalEquivocationWordExtract P)

theorem evalBindingGame_honest_ideal_advantage_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    Game.advantage (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
      (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) ≤ (1 / 2 ^ n : ℝ≥0) := by
  let test : KZGInstance P → Game := fun inst => do
    let e ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
    return decide (e.value₁ ≠ e.value₂ ∧
      kzgVerifySingle inst.srs e.commitment e.point e.value₁ e.proof₁ = true ∧
      kzgVerifySingle inst.srs e.commitment e.point e.value₂ e.proof₂ = true)
  have hhon : P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n =
      (setup n).bind fun d => (ProbComp.eval (P.kzgSampleInstance n d (deg n))).bind test := by
    simp only [evalBindingGame, kzgHonestSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  have hideal : P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n =
      (setup n).bind fun d => ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
        (⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩ : KZGInstance P)).bind test := by
    simp only [evalBindingGame, kzgIdealSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  rw [hhon, hideal]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [Game.advantage_comm]
  exact Game.advantage_bind_le_of_closeTo (P.closeTo_kzgSampleInstance n d (deg n)) test

theorem succProbability_evalBindingGame_ideal_le_tsdhGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n).succProbability := by
  let μ : PMF (Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) :=
    (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ => ⟨d, τ⟩
  let run : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → PMF (P.EvalEquivocation x.1) :=
    fun x => ProbComp.eval (adversary n x.1 (deg n) (KZGSRS.setup P x.1 (deg n) x.2))
  let p : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → P.EvalEquivocation x.1 → Prop :=
    fun x e => e.value₁ ≠ e.value₂ ∧
      kzgVerifySingle (KZGSRS.setup P x.1 (deg n) x.2)
        e.commitment e.point e.value₁ e.proof₁ = true ∧
      kzgVerifySingle (KZGSRS.setup P x.1 (deg n) x.2)
        e.commitment e.point e.value₂ e.proof₂ = true
  let q : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → P.EvalEquivocation x.1 → Prop :=
    fun x e =>
      P.pair x.1 (kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂)
        ((KZGSRS.setup P x.1 (deg n) x.2).g1Tau - e.point • P.G₁.generator x.1) =
        P.GT.generator x.1
  have hdecide {P : Prop} {inst₁ inst₂ : Decidable P} :
      @decide P inst₁ = @decide P inst₂ := decide_eq_decide.mpr Iff.rfl
  have h1 : P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n =
      μ.bind fun x => (run x).map fun e => @decide (p x e) (Classical.propDecidable _) := by
    simp only [evalBindingGame, kzgIdealSetup, μ, run, p, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure hdecide)))
  have h2 : P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n =
      μ.bind fun x => (run x).map fun e => @decide (q x e) (Classical.propDecidable _) := by
    simp only [tsdhGame, evalBindingToTSDH, μ, run, q, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure hdecide)))
  rw [h1, h2]
  refine Game.succProbability_bind_le_of_imp μ run p q fun ⟨d, τ⟩ _ e _ h => ?_
  exact (extractTrapdoor_of_equivocation (P := P) (desc := d) (d := deg n) τ e.commitment e.point
    e.value₁ e.proof₁ e.value₂ e.proof₂ h.1 h.2.1 h.2.2).2.2

theorem succProbability_evalBindingGame_le_tsdhGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n).succProbability +
        (1 / 2 ^ n : ℝ≥0) := by
  have hadv := P.evalBindingGame_honest_ideal_advantage_le setup deg adversary n
  have hdist : (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n).succProbability +
        Game.advantage (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
          (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) := by
    simpa only [Game.advantage_pure_false, add_comm] using
      Game.advantage_triangle
        (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
        (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) (PMF.pure false)
  exact hdist.trans (add_le_add (P.succProbability_evalBindingGame_ideal_le_tsdhGame setup deg
    adversary n) hadv)

/-- Single-point typed-output evaluation-binding reduction step under the novel bilateral `TSDH`
assumption (leaving polynomial binding, multi-point binding, hiding, and arbitrary-word
verification outside its scope; `#5293`): for any group setup `setup` and degree schedule `deg`,
`P.TSDH setup deg` implies `P.EvalBindingSecure (P.kzgHonestSetup setup deg)`.

Requires a growing-order `PairingGroupFamily` so that `P.TSDH setup deg` and
`P.EvalBindingSecure (P.kzgHonestSetup setup deg)` are satisfiable: on any fixed pairing group
`setup := fun _ => PMF.pure d₀` (such as a concrete pairing curve), both premise and conclusion are
provably `False` (`not_tSDH_const_group`, `not_evalBindingSecure_kzgHonestSetup_const`). For fixed
pairing groups and non-asymptotic parameter regimes, use the finite-control concrete
`Game.SuccWithin` transfer (`exists_evalBinding_succWithin_of_tSDHControlWithin`), and for raw
bit-string outputs under `kzgVerifySingleWord cm`, use
`exists_evalBindingWord_succWithin_of_tSDHControlWithin` or
`evalBindingWord_indistinguishable_of_tSDH`. -/
theorem evalBindingSecure_of_tSDH {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {deg : ℕ → ℕ} (hTSDH : P.TSDH setup deg) :
    P.EvalBindingSecure (P.kzgHonestSetup setup deg) := by
  intro adversary hA
  have htsdhNeg := hTSDH (P.evalBindingToTSDH adversary) (P.isPPT_evalBindingToTSDH hA)
  negligible using fun n => P.succProbability_evalBindingGame_le_tsdhGame setup deg adversary n

end Reduction

section Concrete

open Probability.ControlTime

/-- Finite-control concrete admissibility predicate for `TSDHAdversary`: bounds machine work tapes,
control-state cardinality, and encoded-input-length step schedule by `B : ControlProfile`. -/
abbrev WithinTSDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : P.TSDHAdversary) : Prop :=
  WithinControlProfile P.encTSDHInput encTSDHOutputWord n B fun x =>
    TSDHOutput.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Finite-control concrete admissibility predicate for typed-output `EvalBindingAdversary`. -/
abbrev WithinEvalBindingControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : P.EvalBindingAdversary) : Prop :=
  WithinControlProfile P.encTSDHInput encEvalEquivocationWord n B fun x =>
    EvalEquivocation.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Recover asymptotic `P.TSDH setup deg` from finite-control `WithinTSDHControl` bounds that are
negligible along every polynomially bounded step profile (applicable on growing-order pairing
families). -/
theorem tSDH_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {deg : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hTSDH : Game.SuccWithin (P.tsdhGame setup deg) (WithinTSDHControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    P.TSDH setup deg := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hTSDH n B adversary (hw n)

/-- Recover asymptotic `P.EvalBindingSecure srsSetup` from finite-control
`WithinEvalBindingControl` bounds that are negligible along every polynomially bounded step
profile (applicable on growing-order pairing families). -/
theorem evalBindingSecure_of_controlWithin {P : PairingGroupFamily}
    {srsSetup : ℕ → PMF (KZGInstance P)} {ε : ℕ → ControlProfile → ℝ≥0}
    (hEB : Game.SuccWithin (P.evalBindingGame srsSetup) (WithinEvalBindingControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    P.EvalBindingSecure srsSetup := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hEB n B adversary (hw n)

/-- Uniform finite-control reduction lift for `evalBindingToTSDH`: fixed overheads
`(kGlue, sGlue, c, d)` depending only on `P` lift any `WithinEvalBindingControl` budget `B` to
`WithinTSDHControl` at `keepPrepPostControlProfile kGlue sGlue c d B`. -/
theorem exists_withinTSDHControl_evalBindingToTSDH (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : P.EvalBindingAdversary),
        WithinEvalBindingControl P n B adversary →
        WithinTSDHControl P n (keepPrepPostControlProfile kGlue sGlue c d B)
          (P.evalBindingToTSDH adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_keepPrepPost
    (ComputableInPolyTime.id' (encIn := P.encTSDHInput))
    (ComputableInPolyTime.id' (encIn := P.encTSDHInput))
    (computableInPolyTime_evalEquivocationWordExtract P)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw => ?_⟩
  refine (hwrap n B _ hw).congr fun x => ?_
  simp only [evalBindingToTSDH, pmf_norm, evalEquivocationWordExtract_encode]

/-- Hoisted finite-control concrete transfer from `tsdhGame` to typed-output `evalBindingGame`:
reduction overheads `(kGlue, sGlue, c, d)` depend only on `P` (hoisted outside `setup`, `deg`,
and `εTSDH`) and yield `εTSDH n (keepPrepPostControlProfile kGlue sGlue c d B) + 1 / 2 ^ n` for
every `setup`, including fixed pairing curves `setup := fun _ => PMF.pure d₀`. -/
theorem exists_evalBinding_succWithin_of_tSDHControlWithin (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (εTSDH : ℕ → ControlProfile → ℝ≥0),
        Game.SuccWithin (P.tsdhGame setup deg) (WithinTSDHControl P) εTSDH →
        Game.SuccWithin (P.evalBindingGame (P.kzgHonestSetup setup deg))
          (WithinEvalBindingControl P)
          (fun n B => εTSDH n (keepPrepPostControlProfile kGlue sGlue c d B) +
            (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hLift⟩ := exists_withinTSDHControl_evalBindingToTSDH P
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun setup deg εTSDH hTSDH n B adversary hw =>
    (P.succProbability_evalBindingGame_le_tsdhGame setup deg adversary n).trans
      (add_le_add (hTSDH n _ (P.evalBindingToTSDH adversary) (hLift n B adversary hw)) le_rfl)⟩

/-- Non-vacuous `< 1` regime criterion for the concrete KZG evaluation-binding bound
`ε + 1 / 2 ^ n`: whenever `1 ≤ n` and `ε < 1 / 2`, the bound is strictly below `1`. -/
theorem kzgEvalBindingConcreteBound_lt_one {n : ℕ} {ε : ℝ≥0} (hn : 1 ≤ n) (hε : ε < 1 / 2) :
    ε + (1 / 2 ^ n : ℝ≥0) < 1 := by
  have hpow : (2 : ℝ≥0) ≤ 2 ^ n := by
    have hnat : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
    exact_mod_cast hnat
  have hslack : (1 / 2 ^ n : ℝ≥0) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  have hhalf : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    norm_num
  calc
    ε + (1 / 2 ^ n : ℝ≥0) < (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) :=
      add_lt_add_of_lt_of_le hε hslack
    _ = 1 := hhalf

end Concrete

section WordEvalBinding

open Probability.ControlTime

/-- Raw-word single-point KZG evaluation-binding adversary outputting arbitrary bit strings in
`EvalEquivocationWord`. -/
abbrev EvalBindingWordAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp EvalEquivocationWord

/-- Uniform strict-PPT efficiency predicate for raw-word `EvalBindingWordAdversary`. -/
@[expose] def EvalBindingWordAdversary.IsPPT {P : PairingGroupFamily}
    (adversary : P.EvalBindingWordAdversary) : Prop :=
  IsPPTOn P.encTSDHInput encEvalEquivocationWord fun x =>
    adversary x.secParam x.groupParameters x.degree x.srs

/-- Finite-control concrete admissibility predicate for raw-word `EvalBindingWordAdversary`. -/
abbrev WithinEvalBindingWordControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : P.EvalBindingWordAdversary) : Prop :=
  WithinControlProfile P.encTSDHInput encEvalEquivocationWord n B fun x =>
    adversary x.secParam x.groupParameters x.degree x.srs

/-- Raw-word single-point KZG evaluation-binding game using the membership-checked verifier
`kzgVerifySingleWord cm`: accepts when the adversary outputs two values incongruent modulo
`P.G₀.order inst.desc` whose raw bit-string openings both pass `kzgVerifySingleWord cm`. -/
@[expose] noncomputable def evalBindingWordGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (srsSetup : ℕ → PMF (KZGInstance P))
    (adversary : P.EvalBindingWordAdversary) (n : ℕ) : Game := do
  let inst ← srsSetup n
  let w ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
  let srsW := kzgSRSToWord inst.srs
  return decide (w.value₁ % P.G₀.order inst.desc ≠ w.value₂ % P.G₀.order inst.desc ∧
    P.kzgVerifySingleWord cm inst.desc srsW w.commitment w.point w.value₁ w.proof₁ = true ∧
    P.kzgVerifySingleWord cm inst.desc srsW w.commitment w.point w.value₂ w.proof₂ = true)

private noncomputable def evalBindingWordExtractTyped (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (d : P.G₀.Desc) (w : EvalEquivocationWord) :
    TSDHOutput P d :=
  let q := P.G₀.order d
  if h : cm.isElem d w.proof₁ = true ∧ cm.isElem d w.proof₂ = true then
    let p₁ := ((cm.isElem_iff d w.proof₁).mp h.1).choose
    let p₂ := ((cm.isElem_iff d w.proof₂).mp h.2).choose
    ⟨(w.point : ZMod q), kzgExtractTrapdoor (w.value₁ : ZMod q) p₁ (w.value₂ : ZMod q) p₂⟩
  else
    ⟨0, 0⟩

private def evalEquivocationWordExtractGuarded (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (d : P.G₀.Desc) (w : EvalEquivocationWord) :
    TSDHOutputWord :=
  if cm.isElem d w.proof₁ && cm.isElem d w.proof₂ then
    let raw := evalEquivocationWordExtract P d w
    ⟨raw.point % P.G₀.order d, raw.witness⟩
  else
    ⟨0, P.G₀.smul (d, 0, P.G₀.encode d (P.G₀.generator d))⟩

private theorem evalEquivocationWordExtractGuarded_eq (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (d : P.G₀.Desc) (w : EvalEquivocationWord) :
    evalEquivocationWordExtractGuarded P cm d w =
      TSDHOutput.encode d (evalBindingWordExtractTyped P cm d w) := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  by_cases h : cm.isElem d w.proof₁ = true ∧ cm.isElem d w.proof₂ = true
  · let p₁ := ((cm.isElem_iff d w.proof₁).mp h.1).choose
    let p₂ := ((cm.isElem_iff d w.proof₂).mp h.2).choose
    have hp₁ : w.proof₁ = P.G₀.encode d p₁ := ((cm.isElem_iff d w.proof₁).mp h.1).choose_spec
    have hp₂ : w.proof₂ = P.G₀.encode d p₂ := ((cm.isElem_iff d w.proof₂).mp h.2).choose_spec
    have hcond : (cm.isElem d w.proof₁ && cm.isElem d w.proof₂) = true :=
      Bool.and_eq_true_iff.mpr h
    have htyped : evalBindingWordExtractTyped P cm d w =
        ⟨(w.point : ZMod (P.G₀.order d)),
          kzgExtractTrapdoor (w.value₁ : ZMod (P.G₀.order d)) p₁
            (w.value₂ : ZMod (P.G₀.order d)) p₂⟩ := by
      dsimp only [evalBindingWordExtractTyped]
      split_ifs
      rfl
    have hinv : ((PrimeOrderGroupFamily.extractNatOrZero (P.G₀.order d) w.value₂ 1
        w.value₁ 0 : ℕ) : ZMod (P.G₀.order d)) =
        ((w.value₂ : ZMod (P.G₀.order d)) - (w.value₁ : ZMod (P.G₀.order d)))⁻¹ := by
      simp only [PrimeOrderGroupFamily.extractNatOrZero_cast, Nat.cast_one, Nat.cast_zero,
        sub_zero, mul_one]
    rw [htyped]
    simp only [evalEquivocationWordExtractGuarded, hcond, ↓reduceIte, evalEquivocationWordExtract,
      TSDHOutput.encode, kzgExtractTrapdoor, ZMod.val_natCast]
    refine TSDHOutputWord.ext rfl ?_
    rw [hp₁, hp₂, P.G₀.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₀.add_encode,
      ← sub_eq_add_neg, P.G₀.smul_encode, hinv]
  · have hcond : (cm.isElem d w.proof₁ && cm.isElem d w.proof₂) = false :=
      Bool.eq_false_iff.mpr fun hc => h (Bool.and_eq_true_iff.mp hc)
    have htyped : evalBindingWordExtractTyped P cm d w = ⟨0, 0⟩ := by
      dsimp only [evalBindingWordExtractTyped]
      split_ifs
      rfl
    rw [htyped]
    simp only [evalEquivocationWordExtractGuarded, hcond, Bool.false_eq_true, ↓reduceIte,
      TSDHOutput.encode, ZMod.val_zero, P.G₀.smul_encode, Nat.cast_zero, zero_smul]

private theorem computableInPolyTime_evalEquivocationWordExtractGuarded (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) :
    ComputableInPolyTime
      (fun p : P.TSDHInput × EvalEquivocationWord =>
        evalEquivocationWordExtractGuarded P cm p.1.groupParameters p.2)
      (encProd P.encTSDHInput encEvalEquivocationWord) encTSDHOutputWord := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_generator
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_smul
  have _ := cm.computableInPolyTime_isElem
  realize_ppt [evalEquivocationWordExtractGuarded, evalEquivocationWordExtract]

/-- Explicit `t`-SDH reduction built from any raw-word evaluation-binding adversary using
`cm : CanonicalElemMembership P.G₀` to guard off-range proof words without requiring a group
decoder. -/
noncomputable def evalBindingWordToTSDH (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (adversary : P.EvalBindingWordAdversary) :
    P.TSDHAdversary :=
  fun n d deg srs =>
    evalBindingWordExtractTyped P cm d <$> adversary n d deg srs

/-- Converting a raw-word evaluation-binding adversary via `evalBindingWordToTSDH` preserves
uniform strict PPT. -/
theorem isPPT_evalBindingWordToTSDH (P : PairingGroupFamily) (cm : CanonicalElemMembership P.G₀)
    {adversary : P.EvalBindingWordAdversary} (hA : adversary.IsPPT) :
    (P.evalBindingWordToTSDH cm adversary).IsPPT := by
  have heq :
      (fun x : P.TSDHInput => TSDHOutput.encode x.groupParameters <$>
        P.evalBindingWordToTSDH cm adversary x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => evalEquivocationWordExtractGuarded P cm x.groupParameters <$>
        adversary x.secParam x.groupParameters x.degree x.srs := by
    funext x
    simp only [evalBindingWordToTSDH, Functor.map_map, ← evalEquivocationWordExtractGuarded_eq]
  rw [TSDHAdversary.IsPPT, heq]
  exact hA.map_with (computableInPolyTime_evalEquivocationWordExtractGuarded P cm)

/-- Uniform finite-control reduction lift for `evalBindingWordToTSDH`: fixed overheads
`(kGlue, sGlue, c, d)` depending only on `(P, cm)` lift any `WithinEvalBindingWordControl` budget
`B` to `WithinTSDHControl` at `keepPrepPostControlProfile kGlue sGlue c d B`. -/
theorem exists_withinTSDHControl_evalBindingWordToTSDH (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : P.EvalBindingWordAdversary),
        WithinEvalBindingWordControl P n B adversary →
        WithinTSDHControl P n (keepPrepPostControlProfile kGlue sGlue c d B)
          (P.evalBindingWordToTSDH cm adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_keepPrepPost
    (ComputableInPolyTime.id' (encIn := P.encTSDHInput))
    (ComputableInPolyTime.id' (encIn := P.encTSDHInput))
    (computableInPolyTime_evalEquivocationWordExtractGuarded P cm)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw => ?_⟩
  refine (hwrap n B _ hw).congr fun x => ?_
  simp only [evalBindingWordToTSDH, pmf_norm, evalEquivocationWordExtractGuarded_eq,
    ← PMF.bind_pure_comp]

theorem evalBindingWordGame_honest_ideal_advantage_le (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ)
    (adversary : P.EvalBindingWordAdversary) (n : ℕ) :
    Game.advantage (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n)
      (P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n) ≤ (1 / 2 ^ n : ℝ≥0) := by
  let test : KZGInstance P → Game := fun inst => do
    let w ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
    let srsW := kzgSRSToWord inst.srs
    return decide (w.value₁ % P.G₀.order inst.desc ≠ w.value₂ % P.G₀.order inst.desc ∧
      P.kzgVerifySingleWord cm inst.desc srsW w.commitment w.point w.value₁ w.proof₁ = true ∧
      P.kzgVerifySingleWord cm inst.desc srsW w.commitment w.point w.value₂ w.proof₂ = true)
  have hhon : P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n =
      (setup n).bind fun d => (ProbComp.eval (P.kzgSampleInstance n d (deg n))).bind test := by
    simp only [evalBindingWordGame, kzgHonestSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  have hideal : P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n =
      (setup n).bind fun d => ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
        (⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩ : KZGInstance P)).bind test := by
    simp only [evalBindingWordGame, kzgIdealSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  rw [hhon, hideal]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [Game.advantage_comm]
  exact Game.advantage_bind_le_of_closeTo (P.closeTo_kzgSampleInstance n d (deg n)) test

private theorem evalBindingWordExtract_wins_of_verify {P : PairingGroupFamily}
    {cm : CanonicalElemMembership P.G₀} {d : P.G₀.Desc} {deg : ℕ}
    {τ : ZMod (P.G₀.order d)} {w : EvalEquivocationWord}
    (hne : w.value₁ % P.G₀.order d ≠ w.value₂ % P.G₀.order d)
    (hv₁ : P.kzgVerifySingleWord cm d (kzgSRSToWord (KZGSRS.setup P d deg τ))
      w.commitment w.point w.value₁ w.proof₁ = true)
    (hv₂ : P.kzgVerifySingleWord cm d (kzgSRSToWord (KZGSRS.setup P d deg τ))
      w.commitment w.point w.value₂ w.proof₂ = true) :
    let out := evalBindingWordExtractTyped P cm d w
    P.pair d out.witness ((KZGSRS.setup P d deg τ).g1Tau - out.point • P.G₁.generator d) =
      P.GT.generator d := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  obtain ⟨c₁, p₁, hc₁, hp₁, hvs₁⟩ := (P.kzgVerifySingleWord_eq_true_iff cm d deg _ _ _ _ _).mp hv₁
  obtain ⟨c₂, p₂, hc₂, hp₂, hvs₂⟩ := (P.kzgVerifySingleWord_eq_true_iff cm d deg _ _ _ _ _).mp hv₂
  have hceq : c₂ = c₁ := P.G₀.encode_injective d (hc₂.symm.trans hc₁)
  rw [hceq] at hvs₂
  have hmem₁ : cm.isElem d w.proof₁ = true := (cm.isElem_iff d w.proof₁).mpr ⟨p₁, hp₁⟩
  have hmem₂ : cm.isElem d w.proof₂ = true := (cm.isElem_iff d w.proof₂).mpr ⟨p₂, hp₂⟩
  have hch₁ : ((cm.isElem_iff d w.proof₁).mp hmem₁).choose = p₁ :=
    P.G₀.encode_injective d (((cm.isElem_iff d w.proof₁).mp hmem₁).choose_spec.symm.trans hp₁)
  have hch₂ : ((cm.isElem_iff d w.proof₂).mp hmem₂).choose = p₂ :=
    P.G₀.encode_injective d (((cm.isElem_iff d w.proof₂).mp hmem₂).choose_spec.symm.trans hp₂)
  have hvne : (w.value₁ : ZMod (P.G₀.order d)) ≠ (w.value₂ : ZMod (P.G₀.order d)) := fun heq =>
    hne ((ZMod.natCast_eq_natCast_iff' w.value₁ w.value₂ (P.G₀.order d)).mp heq)
  simp only [evalBindingWordExtractTyped, hmem₁, hmem₂, and_self, ↓reduceDIte, hch₁, hch₂]
  exact (extractTrapdoor_of_equivocation (P := P) (desc := d) (d := deg) τ c₁
    (w.point : ZMod (P.G₀.order d)) (w.value₁ : ZMod (P.G₀.order d)) p₁
    (w.value₂ : ZMod (P.G₀.order d)) p₂ hvne hvs₁ hvs₂).2.2

theorem succProbability_evalBindingWordGame_ideal_le_tsdhGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ)
    (adversary : P.EvalBindingWordAdversary) (n : ℕ) :
    (P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingWordToTSDH cm adversary) n).succProbability := by
  let μ : PMF (Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) :=
    (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ => ⟨d, τ⟩
  let run : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → PMF EvalEquivocationWord :=
    fun x => ProbComp.eval (adversary n x.1 (deg n) (KZGSRS.setup P x.1 (deg n) x.2))
  let p : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → EvalEquivocationWord → Prop :=
    fun x w => w.value₁ % P.G₀.order x.1 ≠ w.value₂ % P.G₀.order x.1 ∧
      P.kzgVerifySingleWord cm x.1 (kzgSRSToWord (KZGSRS.setup P x.1 (deg n) x.2))
        w.commitment w.point w.value₁ w.proof₁ = true ∧
      P.kzgVerifySingleWord cm x.1 (kzgSRSToWord (KZGSRS.setup P x.1 (deg n) x.2))
        w.commitment w.point w.value₂ w.proof₂ = true
  let q : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → EvalEquivocationWord → Prop :=
    fun x w =>
      let out := evalBindingWordExtractTyped P cm x.1 w
      P.pair x.1 out.witness
        ((KZGSRS.setup P x.1 (deg n) x.2).g1Tau - out.point • P.G₁.generator x.1) =
        P.GT.generator x.1
  have hdecide {R : Prop} {inst₁ inst₂ : Decidable R} :
      @decide R inst₁ = @decide R inst₂ := decide_eq_decide.mpr Iff.rfl
  have h1 : P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n =
      μ.bind fun x => (run x).map fun w => @decide (p x w) (Classical.propDecidable _) := by
    simp only [evalBindingWordGame, kzgIdealSetup, μ, run, p, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure hdecide)))
  have h2 : P.tsdhGame setup deg (P.evalBindingWordToTSDH cm adversary) n =
      μ.bind fun x => (run x).map fun w => @decide (q x w) (Classical.propDecidable _) := by
    simp only [tsdhGame, evalBindingWordToTSDH, μ, run, q, pmf_norm, ← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure hdecide)))
  rw [h1, h2]
  exact Game.succProbability_bind_le_of_imp μ run p q fun _ _ _ _ h =>
    evalBindingWordExtract_wins_of_verify h.1 h.2.1 h.2.2

theorem succProbability_evalBindingWordGame_le_tsdhGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ)
    (adversary : P.EvalBindingWordAdversary) (n : ℕ) :
    (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingWordToTSDH cm adversary) n).succProbability +
        (1 / 2 ^ n : ℝ≥0) := by
  have hadv := P.evalBindingWordGame_honest_ideal_advantage_le cm setup deg adversary n
  have hdist : (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n).succProbability +
        Game.advantage (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n)
          (P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n) := by
    simpa only [Game.advantage_pure_false, add_comm] using
      Game.advantage_triangle
        (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n)
        (P.evalBindingWordGame cm (P.kzgIdealSetup setup deg) adversary n) (PMF.pure false)
  exact hdist.trans (add_le_add (P.succProbability_evalBindingWordGame_ideal_le_tsdhGame cm setup
    deg adversary n) hadv)

/-- Hoisted finite-control concrete transfer from `tsdhGame` to raw-word `evalBindingWordGame cm`:
overheads `(kGlue, sGlue, c, d)` depend only on `(P, cm)` and apply to every `setup` (including
fixed pairing curves `setup := fun _ => PMF.pure d₀`) and degree schedule `deg`. -/
theorem exists_evalBindingWord_succWithin_of_tSDHControlWithin (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (εTSDH : ℕ → ControlProfile → ℝ≥0),
        Game.SuccWithin (P.tsdhGame setup deg) (WithinTSDHControl P) εTSDH →
        Game.SuccWithin (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg))
          (WithinEvalBindingWordControl P)
          (fun n B => εTSDH n (keepPrepPostControlProfile kGlue sGlue c d B) +
            (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hLift⟩ :=
    exists_withinTSDHControl_evalBindingWordToTSDH P cm
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun setup deg εTSDH hTSDH n B adversary hw =>
    (P.succProbability_evalBindingWordGame_le_tsdhGame cm setup deg adversary n).trans
      (add_le_add (hTSDH n _ (P.evalBindingWordToTSDH cm adversary) (hLift n B adversary hw))
        le_rfl)⟩

/-- Raw-word single-point evaluation-binding reduction step under the novel bilateral `TSDH`
assumption and `cm : CanonicalElemMembership P.G₀`: for any growing-order setup `setup` and degree
schedule `deg`, `P.TSDH setup deg` implies asymptotic indistinguishability of
`P.evalBindingWordGame cm (P.kzgHonestSetup setup deg)` from `PMF.pure false` against uniform
strict-PPT raw-word adversaries. On fixed pairing curves, use
`exists_evalBindingWord_succWithin_of_tSDHControlWithin`. -/
theorem evalBindingWord_indistinguishable_of_tSDH {P : PairingGroupFamily}
    (cm : CanonicalElemMembership P.G₀) {setup : ℕ → PMF P.G₀.Desc} {deg : ℕ → ℕ}
    (hTSDH : P.TSDH setup deg) :
    Game.Indistinguishable (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg))
      (fun _ _ => PMF.pure false) EvalBindingWordAdversary.IsPPT := by
  intro adversary hA
  have htsdhNeg := hTSDH (P.evalBindingWordToTSDH cm adversary)
    (P.isPPT_evalBindingWordToTSDH cm hA)
  have hle : ∀ n, Game.advantage (P.evalBindingWordGame cm (P.kzgHonestSetup setup deg) adversary n)
      (PMF.pure false) ≤
      (P.tsdhGame setup deg (P.evalBindingWordToTSDH cm adversary) n).succProbability +
        (1 / 2 ^ n : ℝ≥0) := fun n => by
    simpa only [Game.advantage_pure_false] using
      P.succProbability_evalBindingWordGame_le_tsdhGame cm setup deg adversary n
  negligible using hle

end WordEvalBinding

section FixedGroupRefutations

/-- `0`-coin deterministic `t`-SDH adversary targeting `τ = 0`: outputs `(z = 1, w = -g₀)`. -/
@[expose] def zeroTauTSDHAdversary (P : PairingGroupFamily) : P.TSDHAdversary :=
  fun _ d _ _ => pure ⟨1, -(P.G₀.generator d)⟩

/-- `zeroTauTSDHAdversary` is uniform strict PPT. -/
theorem isPPT_zeroTauTSDHAdversary (P : PairingGroupFamily) :
    (zeroTauTSDHAdversary P).IsPPT := by
  have hd := encTSDHInput_groupParameters_polyTime P .id'
  have hneg := P.G₀.computableInPolyTime_encode_neg hd
    (P.G₀.computableInPolyTime_encode_generator hd)
  refine ((encTSDHOutputWord_mk_polyTime (.const 1) hneg).of_enc_eq fun _ => rfl).isPPTOn.congr
    fun x => ?_
  have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
  simp only [zeroTauTSDHAdversary, TSDHOutput.encode, ZMod.val_one, map_pure, ProbComp.eval_pure]

/-- Concrete lower bound for `zeroTauTSDHAdversary` on any fixed pairing group `d₀`: wins
`tsdhGame` with probability at least `(P.G₀.order d₀ : ℝ≥0)⁻¹`. -/
theorem inv_order_le_succProbability_tsdhGame_zeroTau (P : PairingGroupFamily) (d₀ : P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) :
    (P.G₀.order d₀ : ℝ≥0)⁻¹ ≤
      (P.tsdhGame (fun _ => PMF.pure d₀) deg (zeroTauTSDHAdversary P) n).succProbability := by
  have : NeZero (P.G₀.order d₀) := ⟨(P.G₀.prime_order d₀).ne_zero⟩
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [tsdhGame, zeroTauTSDHAdversary, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
  refine le_trans ?_ (le_tsum (f := fun τ : ZMod (P.G₀.order d₀) =>
    PMF.uniformOfFintype (ZMod (P.G₀.order d₀)) τ *
      PMF.pure (decide (P.pair d₀ (-(P.G₀.generator d₀))
        ((KZGSRS.setup P d₀ (deg n) τ).g1Tau - (1 : ZMod (P.G₀.order d₀)) • P.G₁.generator d₀) =
        P.GT.generator d₀)) true) 0)
  have hwin : P.pair d₀ (-(P.G₀.generator d₀))
      ((KZGSRS.setup P d₀ (deg n) 0).g1Tau - (1 : ZMod (P.G₀.order d₀)) • P.G₁.generator d₀) =
      P.GT.generator d₀ := by
    simp only [KZGSRS.setup, zero_smul, zero_sub, one_smul]
    rw [← neg_one_smul (ZMod (P.G₀.order d₀)) (P.G₀.generator d₀),
      ← neg_one_smul (ZMod (P.G₀.order d₀)) (P.G₁.generator d₀),
      P.pair_smul_generator_smul_generator]
    simp
  simp only [hwin, decide_true, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply,
    ZMod.card, ENNReal.coe_natCast, le_refl]

/-- Concrete `Game.SuccWithin` sharpness floor for `tsdhGame` on any fixed pairing group `d₀`:
no concrete bound admitting `zeroTauTSDHAdversary P` at `(n, r)` can be strictly below
`(P.G₀.order d₀ : ℝ≥0)⁻¹`. -/
theorem not_tSDH_succWithin_const_lt (P : PairingGroupFamily) (d₀ : P.G₀.Desc) (deg : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → P.TSDHAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (zeroTauTSDHAdversary P)) (hε : ε n r < (P.G₀.order d₀ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (P.tsdhGame (fun _ => PMF.pure d₀) deg) Within ε :=
  Game.SuccWithin.not_of_lt n r (zeroTauTSDHAdversary P) hw
    (hε.trans_le (inv_order_le_succProbability_tsdhGame_zeroTau P d₀ deg n))

/-- Asymptotic `TSDH` fails on every fixed pairing group `d₀` and every degree schedule `deg`. -/
theorem not_tSDH_const_group (P : PairingGroupFamily) (d₀ : P.G₀.Desc) (deg : ℕ → ℕ) :
    ¬ P.TSDH (fun _ => PMF.pure d₀) deg := by
  intro hTSDH
  have hpos : (0 : ℝ≥0) < (P.G₀.order d₀ : ℝ≥0)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (P.G₀.prime_order d₀).pos)
  exact not_negligible_const hpos.ne' (negligible_of_le
    (hTSDH (zeroTauTSDHAdversary P) (isPPT_zeroTauTSDHAdversary P))
    (inv_order_le_succProbability_tsdhGame_zeroTau P d₀ deg))

/-- `0`-coin deterministic typed KZG evaluation-binding attacker targeting `τ = 0`: emits
commitment `0`, point `1`, and openings `(0, 0)` and `(1, g₀)`. -/
@[expose] def zeroTauEvalEquivocator (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ d _ _ => pure ⟨0, 1, 0, 0, 1, P.G₀.generator d⟩

/-- `zeroTauEvalEquivocator` is uniform strict PPT. -/
theorem isPPT_zeroTauEvalEquivocator (P : PairingGroupFamily) :
    (zeroTauEvalEquivocator P).IsPPT := by
  have hd := encTSDHInput_groupParameters_polyTime P .id'
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  have hg := P.G₀.computableInPolyTime_encode_generator hd
  refine ((encEvalEquivocationWord_mk_polyTime h0 (.const 1) (.const 0) h0 (.const 1) hg).of_enc_eq
    fun _ => rfl).isPPTOn.congr fun x => ?_
  have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
  simp only [zeroTauEvalEquivocator, EvalEquivocation.encode, ZMod.val_zero, ZMod.val_one,
    map_pure, ProbComp.eval_pure]

private theorem not_negligible_of_inv_sub_two_pow {q : ℕ} (hq : 0 < q) {f : ℕ → ℝ≥0}
    (hge : ∀ n, (q : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤ f n) : ¬ Negligible f := by
  intro hf
  have h2 : Negligible fun n => (1 / 2 ^ n : ℝ≥0) := by
    negligible using fun _ => le_rfl
  have hpos : (0 : ℝ≥0) < (q : ℝ≥0)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hq)
  exact not_negligible_const hpos.ne'
    (negligible_of_le (hf.add h2) fun n => tsub_le_iff_right.mp (hge n))

/-- Concrete lower bound for `zeroTauEvalEquivocator` against `kzgHonestSetup` on any fixed
pairing group `d₀`: wins `evalBindingGame` with probability at least
`(P.G₀.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_evalBindingGame_zeroTau (P : PairingGroupFamily)
    (d₀ : P.G₀.Desc) (deg : ℕ → ℕ) (n : ℕ) :
    (P.G₀.order d₀ : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤
      (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalEquivocator P) n).succProbability := by
  have : Fact (Nat.Prime (P.G₀.order d₀)) := ⟨P.G₀.prime_order d₀⟩
  have hideal : (P.G₀.order d₀ : ℝ≥0)⁻¹ ≤
      (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalEquivocator P) n).succProbability := by
    refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
    simp only [evalBindingGame, kzgIdealSetup, zeroTauEvalEquivocator, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, PMF.bind_apply,
      Function.comp_def]
    refine le_trans ?_ (le_tsum (f := fun τ : ZMod (P.G₀.order d₀) =>
      PMF.uniformOfFintype (ZMod (P.G₀.order d₀)) τ *
        PMF.pure (decide ((0 : ZMod (P.G₀.order d₀)) ≠ 1 ∧
          kzgVerifySingle (KZGSRS.setup P d₀ (deg n) τ) 0 1 0 0 = true ∧
          kzgVerifySingle (KZGSRS.setup P d₀ (deg n) τ) 0 1 1 (P.G₀.generator d₀) = true)) true)
      0)
    have hv1 : kzgVerifySingle (KZGSRS.setup P d₀ (deg n) 0) 0 1 0 0 = true := by
      rw [kzgVerifySingle_eq_true_iff]
      simp [KZGSRS.setup]
    have hv2 : kzgVerifySingle (KZGSRS.setup P d₀ (deg n) 0) 0 1 1 (P.G₀.generator d₀) = true := by
      rw [kzgVerifySingle_eq_true_iff]
      simp only [KZGSRS.setup, zero_smul, one_smul, zero_sub, map_neg, LinearMap.neg_apply]
    simp only [zero_ne_one, hv1, hv2, and_self, ne_eq, not_false_eq_true, decide_true,
      PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.coe_natCast, le_refl]
  have hadv := P.evalBindingGame_honest_ideal_advantage_le (fun _ => PMF.pure d₀) deg
    (zeroTauEvalEquivocator P) n
  have htri :
      (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalEquivocator P) n).succProbability ≤
      (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalEquivocator P) n).succProbability + (1 / 2 ^ n : ℝ≥0) :=
    Game.succProbability_le_add_of_advantage_le (Game.advantage_comm _ _ ▸ hadv)
  exact tsub_le_iff_right.mpr (hideal.trans htri)

/-- Concrete `Game.SuccWithin` sharpness floor for `evalBindingGame (P.kzgHonestSetup ...)` on any
fixed pairing group `d₀`: no concrete bound admitting `zeroTauEvalEquivocator P` at `(n, r)` can be
strictly below `(P.G₀.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n`. -/
theorem not_evalBinding_succWithin_const_lt (P : PairingGroupFamily) (d₀ : P.G₀.Desc)
    (deg : ℕ → ℕ) {Resource : Type*} {Within : ℕ → Resource → P.EvalBindingAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (zeroTauEvalEquivocator P))
    (hε : ε n r < (P.G₀.order d₀ : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (zeroTauEvalEquivocator P) hw
    (hε.trans_le (inv_order_sub_le_succProbability_evalBindingGame_zeroTau P d₀ deg n))

/-- Asymptotic `EvalBindingSecure` for `kzgHonestSetup` fails on every fixed pairing group `d₀`
and every degree schedule `deg`. -/
theorem not_evalBindingSecure_kzgHonestSetup_const (P : PairingGroupFamily) (d₀ : P.G₀.Desc)
    (deg : ℕ → ℕ) :
    ¬ P.EvalBindingSecure (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg) := fun hEB =>
  not_negligible_of_inv_sub_two_pow (P.G₀.prime_order d₀).pos
    (inv_order_sub_le_succProbability_evalBindingGame_zeroTau P d₀ deg)
    (hEB (zeroTauEvalEquivocator P) (isPPT_zeroTauEvalEquivocator P))

/-- `0`-coin deterministic raw-word KZG evaluation-binding attacker targeting `τ = 0`: emits
canonical encodings of commitment `0`, point `1`, and openings `(0, 0)` and `(1, g₀)`. -/
@[expose] def zeroTauEvalWordEquivocator (P : PairingGroupFamily) : P.EvalBindingWordAdversary :=
  fun _ d _ _ =>
    let g0 := P.G₀.encode d (P.G₀.generator d)
    let zero := P.G₀.smul (d, 0, g0)
    pure ⟨zero, 1, 0, zero, 1, g0⟩

/-- `zeroTauEvalWordEquivocator` is uniform strict PPT. -/
theorem isPPT_zeroTauEvalWordEquivocator (P : PairingGroupFamily) :
    (zeroTauEvalWordEquivocator P).IsPPT := by
  rw [EvalBindingWordAdversary.IsPPT]
  have _ := P.G₀.computableInPolyTime_generator
  have _ := P.G₀.computableInPolyTime_smul
  exact (by realize_ppt : ComputableInPolyTime
    (fun x : P.TSDHInput =>
      let g0 := P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)
      let zero := P.G₀.smul (x.groupParameters, 0, g0)
      ({ commitment := zero, point := 1, value₁ := 0, proof₁ := zero, value₂ := 1,
         proof₂ := g0 } : EvalEquivocationWord))
    P.encTSDHInput encEvalEquivocationWord).isPPTOn

/-- Concrete lower bound for `zeroTauEvalWordEquivocator` against `evalBindingWordGame` and
`kzgHonestSetup` on any fixed pairing group `d₀`: wins with probability at least
`(P.G₀.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_evalBindingWordGame_zeroTau (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (d₀ : P.G₀.Desc) (deg : ℕ → ℕ) (n : ℕ) :
    (P.G₀.order d₀ : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤
      (P.evalBindingWordGame cm (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalWordEquivocator P) n).succProbability := by
  have : Fact (Nat.Prime (P.G₀.order d₀)) := ⟨P.G₀.prime_order d₀⟩
  have hzero : P.G₀.smul (d₀, 0, P.G₀.encode d₀ (P.G₀.generator d₀)) = P.G₀.encode d₀ 0 := by
    rw [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  have hideal : (P.G₀.order d₀ : ℝ≥0)⁻¹ ≤
      (P.evalBindingWordGame cm (P.kzgIdealSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalWordEquivocator P) n).succProbability := by
    refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
    simp only [evalBindingWordGame, kzgIdealSetup, zeroTauEvalWordEquivocator,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_map, PMF.bind_apply, Function.comp_def]
    refine le_trans ?_ (le_tsum (f := fun τ : ZMod (P.G₀.order d₀) =>
      PMF.uniformOfFintype (ZMod (P.G₀.order d₀)) τ *
        PMF.pure (decide (0 % P.G₀.order d₀ ≠ 1 % P.G₀.order d₀ ∧
          P.kzgVerifySingleWord cm d₀ (kzgSRSToWord (KZGSRS.setup P d₀ (deg n) τ))
            (P.G₀.smul (d₀, 0, P.G₀.encode d₀ (P.G₀.generator d₀))) 1 0
            (P.G₀.smul (d₀, 0, P.G₀.encode d₀ (P.G₀.generator d₀))) = true ∧
          P.kzgVerifySingleWord cm d₀ (kzgSRSToWord (KZGSRS.setup P d₀ (deg n) τ))
            (P.G₀.smul (d₀, 0, P.G₀.encode d₀ (P.G₀.generator d₀))) 1 1
            (P.G₀.encode d₀ (P.G₀.generator d₀)) = true)) true) 0)
    have h01 : 0 % P.G₀.order d₀ ≠ 1 % P.G₀.order d₀ := by
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (P.G₀.prime_order d₀).one_lt]
      exact Nat.zero_ne_one
    have hv1 : P.kzgVerifySingleWord cm d₀ (kzgSRSToWord (KZGSRS.setup P d₀ (deg n) 0))
        (P.G₀.encode d₀ 0) 1 0 (P.G₀.encode d₀ 0) = true := by
      rw [P.kzgVerifySingleWord_eq, kzgVerifySingle_eq_true_iff]
      simp [KZGSRS.setup]
    have hv2 : P.kzgVerifySingleWord cm d₀ (kzgSRSToWord (KZGSRS.setup P d₀ (deg n) 0))
        (P.G₀.encode d₀ 0) 1 1 (P.G₀.encode d₀ (P.G₀.generator d₀)) = true := by
      rw [P.kzgVerifySingleWord_eq, kzgVerifySingle_eq_true_iff]
      simp only [KZGSRS.setup, Nat.cast_one, zero_smul, one_smul, zero_sub, map_neg,
        LinearMap.neg_apply]
    simp only [hzero, h01, hv1, hv2, and_self, ne_eq, not_false_eq_true, decide_true,
      PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.coe_natCast, le_refl]
  have hadv := P.evalBindingWordGame_honest_ideal_advantage_le cm (fun _ => PMF.pure d₀) deg
    (zeroTauEvalWordEquivocator P) n
  have htri :
      (P.evalBindingWordGame cm (P.kzgIdealSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalWordEquivocator P) n).succProbability ≤
      (P.evalBindingWordGame cm (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg)
        (zeroTauEvalWordEquivocator P) n).succProbability + (1 / 2 ^ n : ℝ≥0) :=
    Game.succProbability_le_add_of_advantage_le (Game.advantage_comm _ _ ▸ hadv)
  exact tsub_le_iff_right.mpr (hideal.trans htri)

/-- Concrete `Game.SuccWithin` sharpness floor for raw-word `evalBindingWordGame` on any fixed
pairing group `d₀`. -/
theorem not_evalBindingWord_succWithin_const_lt (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (d₀ : P.G₀.Desc) (deg : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → P.EvalBindingWordAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (zeroTauEvalWordEquivocator P))
    (hε : ε n r < (P.G₀.order d₀ : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin (P.evalBindingWordGame cm (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (zeroTauEvalWordEquivocator P) hw
    (hε.trans_le (inv_order_sub_le_succProbability_evalBindingWordGame_zeroTau P cm d₀ deg n))

/-- Asymptotic raw-word KZG evaluation binding fails on every fixed pairing group `d₀` and every
degree schedule `deg`. -/
theorem not_evalBindingWord_const_group (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.G₀) (d₀ : P.G₀.Desc) (deg : ℕ → ℕ) :
    ¬ Game.Indistinguishable
        (P.evalBindingWordGame cm (P.kzgHonestSetup (fun _ => PMF.pure d₀) deg))
        (fun _ _ => PMF.pure false) EvalBindingWordAdversary.IsPPT := fun hInd =>
  not_negligible_of_inv_sub_two_pow (P.G₀.prime_order d₀).pos
    (inv_order_sub_le_succProbability_evalBindingWordGame_zeroTau P cm d₀ deg)
    (by
      have hneg := hInd (zeroTauEvalWordEquivocator P) (isPPT_zeroTauEvalWordEquivocator P)
      simpa only [Game.advantage_pure_false] using hneg)

end FixedGroupRefutations

end Cslib.Crypto.PairingGroupFamily
