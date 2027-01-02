/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.OneMoreGapDH
public import CslibFrontier.Crypto.Models.AGM
import Mathlib.Data.List.GetD
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# Algebraic One-More Gap Diffie-Hellman in the Algebraic Group Model

Original formalization of an algebraic-adversary restriction (`AGMOneMoreGapDH`) of the
interactive word-level One-More Gap Diffie-Hellman game `oneMoreGapDHGame` of
`CslibFrontier/Crypto/Computational/DiffieHellman/OneMoreGapDH.lean`, using the linear
representation conventions (`IsValidWordAlgebraicRep`, `evalLinearRep`) of
`CslibFrontier/Crypto/Models/AGM.lean`.

## Model

* **Same interface and replies.** An algebraic adversary has the input
  `OneMoreGapDHInput` and the three oracle channels `OneMoreGapDHOp` (`.challenge`, `.dhEval`,
  `.ddh`) of `OneMoreGapDH`. The challenger `agmOneMoreGapDHOracle` answers every query exactly as
  `DecodablePrimeOrderGroupFamily.oneMoreGapDHOracle` does; it additionally records the view
  (the chronological list of challenges and valid evaluation answers) and a log of the `.dhEval`
  query words together with the view length at query time.
* **Representations.** The adversary outputs, besides its claims, a coefficient vector for every
  `.dhEval` query word over `[g, pk]` followed by the view at query time, and a coefficient vector
  for every claimed word over `[g, pk]` followed by the final view (`IsAGMOneMoreGapDHAlgebraic`).
  Supplying these vectors with the output preserves the `OneMoreGapDHOp` oracle interface and is a
  relaxation relative to inline per-query representations: checking each vector against the view
  prefix recorded at query time restricts its basis, not its dependence on later oracle replies or
  its online availability when answering queries, so this only helps the adversary.
* **Winning.** `agmOneMoreGapDHAccept` requires the `OneMoreGapDH` conditions (pairwise distinct
  claimed indices, every claimed word equal to `sk` times its challenge, and strictly more claims
  than `.dhEval` queries) and algebraicity. Inputs of `.ddh` queries need no representation; this
  relaxation only helps the adversary.

## Scope

The results relate `AGMOneMoreGapDH` to the existing assumptions from both sides:
`OneMoreGapDH -> AGMOneMoreGapDH -> DiscreteLog`. No reduction of `AGMOneMoreGapDH` to
`DiscreteLog`, `q`-DLOG, or `q`-SDH is claimed, and none is known to us: one-more problems are
interactive, and the algebraic representations alone do not let a reduction answer evaluation
queries without the secret key. This module also does not prove the standard-model
`OneMoreGapDH` assumption.

## Main definitions

* `Cslib.Crypto.Models.AGM.AGMOneMoreGapDHOutput`, `Cslib.Crypto.Models.AGM.AGMOneMoreGapDHState`,
  `Cslib.Crypto.Models.AGM.agmOneMoreGapDHOracle`: output record, tracked state, and challenger.
* `Cslib.Crypto.Models.AGM.IsAGMOneMoreGapDHAlgebraic`,
  `Cslib.Crypto.Models.AGM.IsAGMOneMoreGapDHValid`, `Cslib.Crypto.Models.AGM.agmOneMoreGapDHAccept`,
  `Cslib.Crypto.Models.AGM.agmOneMoreGapDHGame`, `Cslib.Crypto.Models.AGM.AGMOneMoreGapDH`:
  winning predicate, game, and uniform strict oracle-PPT assumption.
* `Cslib.Crypto.Models.AGM.AGMOneMoreGapDHAdversary.strip`,
  `Cslib.Crypto.Models.AGM.dlToAGMOneMoreGapDH`, `Cslib.Crypto.Models.AGM.agmOneMoreGapDHGuessZero`,
  `Cslib.Crypto.Models.AGM.agmOneMoreGapDHEcho`: representation stripping, the lift of a
  discrete-logarithm adversary, the zero-key guesser, and the `k`-query echo adversary.

## Main results

* `Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_le_oneMoreGapDHAdvantage`,
  `Cslib.Crypto.Models.AGM.agmOneMoreGapDH_of_oneMoreGapDH`: concrete and asymptotic bridge from
  `OneMoreGapDH`.
* `Cslib.Crypto.Models.AGM.succProbability_discreteLogGame_le_agmOneMoreGapDHGame`,
  `Cslib.Crypto.Models.AGM.discreteLog_of_agmOneMoreGapDH`: concrete and asymptotic converse to
  `DiscreteLog`.
* `Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_guessZero`,
  `Cslib.Crypto.Models.AGM.not_agmOneMoreGapDH_const`: exact zero-key baseline and failure on
  every fixed group.
* `Cslib.Crypto.Models.AGM.agmOneMoreGapDHEcho_spec`,
  `Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_echo`: sharpness of the one-more
  threshold; `k` evaluation queries answer `k` challenges with valid representations.

## References

Background only; no theorem or section locators are claimed:

* [G. Fuchsbauer, E. Kiltz, and J. Loss, *The Algebraic Group Model and its
  Applications*][FuchsbauerKiltzLoss2018], IACR ePrint 2017/620.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014].
-/

public section

namespace Cslib.Crypto.Models.AGM

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Unit representations -/

/-- The coefficient vector of length `len` with a single `1` at position `pos` (all zeros when
`len <= pos`). -/
@[expose] def agmUnitRep : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, 0 => 1 :: List.replicate len 0
  | len + 1, pos + 1 => 0 :: agmUnitRep len pos

@[simp]
theorem length_agmUnitRep (len pos : ℕ) : (agmUnitRep len pos).length = len := by
  induction len generalizing pos with
  | zero => rfl
  | succ len ih => cases pos <;> simp [agmUnitRep, ih]

/-- The unit representation at position `pos` evaluates to the `pos`-th basis element. -/
theorem evalLinearRep_agmUnitRep {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (basis : List G) (pos : ℕ) (h : pos < basis.length) :
    evalLinearRep ((agmUnitRep basis.length pos).map (Nat.cast : ℕ → ZMod q)) basis =
      basis[pos] := by
  have hzero : ∀ (len : ℕ) (bs : List G),
      evalLinearRep (List.replicate len (0 : ZMod q)) bs = 0 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih => intro bs; cases bs <;> simp [List.replicate_succ, ih]
  induction basis generalizing pos with
  | nil => simp at h
  | cons b bs ih =>
    cases pos with
    | zero => simp [agmUnitRep, hzero]
    | succ pos => simp [agmUnitRep, ih pos (by simpa using h)]

/-- A unit representation of the `pos`-th basis element is a valid word-level representation. -/
theorem isValidWordAlgebraicRep_agmUnitRep (P : PrimeOrderGroupFamily) (d : P.Desc)
    (basis : List (P.Carrier d)) {len pos : ℕ} (hlen : basis.length = len) (hpos : pos < len)
    {w : List Bool} (hw : w = P.encode d (basis.getD pos 0)) :
    IsValidWordAlgebraicRep P d basis ⟨w, agmUnitRep len pos⟩ := by
  subst hlen hw
  rw [isValidWordAlgebraicRep_iff]
  refine ⟨basis.getD pos 0, rfl, by simp, ?_⟩
  rw [List.getD_eq_getElem _ _ hpos]
  exact evalLinearRep_agmUnitRep basis pos hpos

/-! ### Output records -/

/-- Output of an algebraic One-More Gap Diffie-Hellman adversary: the usual claims, one
coefficient vector per claim (a representation of its `dhWord` over the final view), and one
coefficient vector per `.dhEval` query (a representation of the queried word over the view at the
time of the query). -/
structure AGMOneMoreGapDHOutput where
  /-- Claims `(challengeIndex, dhWord)` as in `OneMoreGapDH`. -/
  claims : List OneMoreGapDHClaim
  /-- Representations of the claimed words over the final view. -/
  claimReps : List (List ℕ)
  /-- Representations of the `.dhEval` query words, in query order. -/
  evalReps : List (List ℕ)

/-- Framed encoding of `AGMOneMoreGapDHOutput`. -/
enc_structure encAGMOneMoreGapDHOutput : AGMOneMoreGapDHOutput where
  claims : (encList encOneMoreGapDHClaim),
  claimReps : (encList (encList encNat)),
  evalReps : (encList (encList encNat))

/-! ### Representation-tracking oracle -/

variable (F : DecodablePrimeOrderGroupFamily)

/-- Challenger state of the algebraic game: the `OneMoreGapDH` state together with the
chronological view of group elements returned to the adversary and the log of `.dhEval` query
words, each paired with the length of the view when it was asked. -/
structure AGMOneMoreGapDHState (d : F.Desc) : Type where
  /-- Chronological list of issued challenge elements. -/
  challenges : List (F.Carrier d) := []
  /-- Number of `.dhEval` queries. -/
  evalCount : ℕ := 0
  /-- Group elements returned so far (challenges and valid evaluation answers), in order. -/
  view : List (F.Carrier d) := []
  /-- `.dhEval` query words with the view length at query time. -/
  evalLog : List (List Bool × ℕ) := []

variable {F} in
/-- Forget the representation-tracking components. -/
@[expose] def AGMOneMoreGapDHState.toStd {d : F.Desc} (st : AGMOneMoreGapDHState F d) :
    F.OneMoreGapDHState d :=
  ⟨st.challenges, st.evalCount⟩

/-- The oracle of the algebraic game. Its replies are exactly those of
`DecodablePrimeOrderGroupFamily.oneMoreGapDHOracle`; it additionally records the view and the
`.dhEval` query log. -/
@[expose] noncomputable def agmOneMoreGapDHOracle (d : F.Desc) (sk : ZMod (F.order d)) :
    OneMoreGapDHOp × List Bool → StateT (AGMOneMoreGapDHState F d) PMF (List Bool)
  | (.challenge, _), st =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
        (F.encode d (u • F.generator d),
          { st with challenges := st.challenges ++ [u • F.generator d],
                    view := st.view ++ [u • F.generator d] })
  | (.dhEval, w), st =>
      PMF.pure (if F.isElem (d, w) then F.smul (d, sk.val, w) else [],
        { st with evalCount := st.evalCount + 1,
                  view := st.view ++ ((F.decode d w).map (sk • ·)).toList,
                  evalLog := st.evalLog ++ [(w, st.view.length)] })
  | (.ddh, w), st => PMF.pure (F.ddhFunctionOracle d sk w, st)

/-- Forgetting the tracked components commutes with every oracle step. -/
theorem map_agmOneMoreGapDHOracle_toStd (d : F.Desc) (sk : ZMod (F.order d))
    (q : OneMoreGapDHOp × List Bool) (st : AGMOneMoreGapDHState F d) :
    (agmOneMoreGapDHOracle F d sk q st).map (fun (a, s') => (a, s'.toStd)) =
      F.oneMoreGapDHOracle d sk q st.toStd := by
  rcases q with ⟨_ | _ | _, w⟩ <;>
    simp [agmOneMoreGapDHOracle, DecodablePrimeOrderGroupFamily.oneMoreGapDHOracle,
      AGMOneMoreGapDHState.toStd, PMF.map_comp, Function.comp_def]

/-- A challenge query appends a uniform nonzero challenge to both the challenge log and the view. -/
theorem runWith_agmOneMoreGapDHOracle_queryOMChallenge (d : F.Desc) (sk : ZMod (F.order d))
    (lenBound : ℕ) (st : AGMOneMoreGapDHState F d) :
    ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk) (queryOMChallenge lenBound) st =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
        ((F.encode d (u • F.generator d)).take lenBound,
          { st with challenges := st.challenges ++ [u • F.generator d],
                    view := st.view ++ [u • F.generator d] }) := by
  simp only [queryOMChallenge, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    agmOneMoreGapDHOracle, PMF.map_comp]
  rfl

/-- An evaluation query on an encoded element `U` returns `sk * U`, appends it to the view, and
logs the query. -/
theorem runWith_agmOneMoreGapDHOracle_queryOMDHEval (d : F.Desc) (sk : ZMod (F.order d))
    {lenBound : ℕ} (hlen : F.elemLenBound d ≤ lenBound) (U : F.Carrier d)
    (st : AGMOneMoreGapDHState F d) :
    ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk) (queryOMDHEval lenBound (F.encode d U))
        st =
      PMF.pure (F.encode d (sk • U),
        { st with evalCount := st.evalCount + 1, view := st.view ++ [sk • U],
                  evalLog := st.evalLog ++ [(F.encode d U, st.view.length)] }) := by
  simp only [queryOMDHEval, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    agmOneMoreGapDHOracle, F.isElem_encode, ↓reduceIte, F.decode_encode, Option.map_some,
    Option.toList_some, PMF.pure_map, Prod.map, id_eq, F.smul_encode, ZMod.natCast_zmod_val]
  rw [List.take_of_length_le ((F.length_encode_le_elemLenBound d _).trans hlen)]

/-! ### Algebraic acceptance, game, and assumption -/

/-- The basis over which the adversary's representations are checked: `g`, the public key
`sk * g`, and the view. -/
@[expose] def agmOneMoreGapDHBasis (d : F.Desc) (sk : ZMod (F.order d))
    (st : AGMOneMoreGapDHState F d) : List (F.Carrier d) :=
  F.generator d :: (sk • F.generator d) :: st.view

/-- Algebraicity of an output: every `.dhEval` query word has a valid representation over the
basis available at query time, and every claimed word has a valid representation over the final
basis. -/
@[expose] def IsAGMOneMoreGapDHAlgebraic (d : F.Desc) (sk : ZMod (F.order d))
    (st : AGMOneMoreGapDHState F d) (out : AGMOneMoreGapDHOutput) : Prop :=
  List.Forall₂ (fun cs (e : List Bool × ℕ) =>
      IsValidWordAlgebraicRep F.toPrimeOrderGroupFamily d
        ((agmOneMoreGapDHBasis F d sk st).take (e.2 + 2)) ⟨e.1, cs⟩)
    out.evalReps st.evalLog ∧
  List.Forall₂ (fun (c : OneMoreGapDHClaim) cs =>
      IsValidWordAlgebraicRep F.toPrimeOrderGroupFamily d (agmOneMoreGapDHBasis F d sk st)
        ⟨c.dhWord, cs⟩)
    out.claims out.claimReps

/-- Every condition of the algebraic winning predicate except the one-more count: distinct claimed
indices, correct claimed words, and algebraicity. -/
@[expose] def IsAGMOneMoreGapDHValid (d : F.Desc) (sk : ZMod (F.order d))
    (st : AGMOneMoreGapDHState F d) (out : AGMOneMoreGapDHOutput) : Prop :=
  (out.claims.map OneMoreGapDHClaim.challengeIndex).Nodup ∧
    (∀ c ∈ out.claims, ∃ h : F.Carrier d,
      st.challenges[c.challengeIndex]? = some h ∧ c.dhWord = F.encode d (sk • h)) ∧
    IsAGMOneMoreGapDHAlgebraic F d sk st out

/-- The algebraic winning predicate: strictly more valid claims than `.dhEval` queries. -/
@[expose] noncomputable def agmOneMoreGapDHAccept (d : F.Desc) (sk : ZMod (F.order d))
    (st : AGMOneMoreGapDHState F d) (out : AGMOneMoreGapDHOutput) : Bool :=
  @decide (st.evalCount < out.claims.length ∧ IsAGMOneMoreGapDHValid F d sk st out)
    (Classical.propDecidable _)

/-- Characterization of `agmOneMoreGapDHAccept = true`. -/
theorem agmOneMoreGapDHAccept_eq_true_iff (d : F.Desc) (sk : ZMod (F.order d))
    (st : AGMOneMoreGapDHState F d) (out : AGMOneMoreGapDHOutput) :
    agmOneMoreGapDHAccept F d sk st out = true ↔
      st.evalCount < out.claims.length ∧ IsAGMOneMoreGapDHValid F d sk st out :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Algebraic acceptance implies acceptance of the claims in `OneMoreGapDH`. -/
theorem oneMoreGapDHAccept_of_agmOneMoreGapDHAccept {d : F.Desc} {sk : ZMod (F.order d)}
    {st : AGMOneMoreGapDHState F d} {out : AGMOneMoreGapDHOutput}
    (h : agmOneMoreGapDHAccept F d sk st out = true) :
    F.oneMoreGapDHAccept d sk st.toStd out.claims = true := by
  obtain ⟨hlt, hnodup, hclaims, -⟩ := (agmOneMoreGapDHAccept_eq_true_iff F d sk st out).mp h
  exact (F.oneMoreGapDHAccept_eq_true_iff d sk st.toStd out.claims).mpr ⟨hnodup, hlt, hclaims⟩

/-- An algebraic One-More Gap Diffie-Hellman adversary: same input and oracle interface as a
`OneMoreGapDHAdversary`, returning an `AGMOneMoreGapDHOutput`. -/
abbrev AGMOneMoreGapDHAdversary : Type :=
  OneMoreGapDHInput F.toPrimeOrderGroupFamily →
    FunctionOracleComp OneMoreGapDHOp AGMOneMoreGapDHOutput

/-- Single-group algebraic experiment: uniform `sk`, run the adversary against
`agmOneMoreGapDHOracle`, and evaluate `agmOneMoreGapDHAccept`. -/
@[expose] noncomputable def agmOneMoreGapDHExperiment (d : F.Desc)
    (A : AGMOneMoreGapDHAdversary F) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
    (ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
      (A (F.oneMoreGapDHPublicInput n d sk)) {}).map fun (out, st) =>
        agmOneMoreGapDHAccept F d sk st out

/-- Asymptotic algebraic One-More Gap Diffie-Hellman game for setup law `setup`. -/
@[expose] noncomputable def agmOneMoreGapDHGame (setup : ℕ → PMF F.Desc)
    (A : AGMOneMoreGapDHAdversary F) (n : ℕ) : Game :=
  (setup n).bind fun d => agmOneMoreGapDHExperiment F d A n

/-- **Algebraic One-More Gap Diffie-Hellman** (`AGMOneMoreGapDH`), novel to this library: an
algebraic restriction of `DecodablePrimeOrderGroupFamily.OneMoreGapDH` where every uniform strict
oracle-PPT algebraic adversary wins `agmOneMoreGapDHGame` with negligible probability.

**Relation to standard assumptions:** implied by `OneMoreGapDH`
(`agmOneMoreGapDH_of_oneMoreGapDH`) and implies `DiscreteLog`
(`discreteLog_of_agmOneMoreGapDH`). It fails for every fixed group descriptor
(`not_agmOneMoreGapDH_const`). -/
@[expose] def AGMOneMoreGapDH (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ A : AGMOneMoreGapDHAdversary F,
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encAGMOneMoreGapDHOutput A →
      Negligible fun n => Game.succProbability (agmOneMoreGapDHGame F setup A n)

/-! ### Bridge to the standard `OneMoreGapDH` game -/

variable {F} in
/-- Forget the representations of an algebraic adversary. -/
@[expose] def AGMOneMoreGapDHAdversary.strip (A : AGMOneMoreGapDHAdversary F) :
    F.OneMoreGapDHAdversary :=
  fun inp => AGMOneMoreGapDHOutput.claims <$> A inp

/-- Stripping representations preserves uniform strict oracle PPT. -/
theorem isOraclePPTOn_strip {A : AGMOneMoreGapDHAdversary F}
    (hA : IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      encAGMOneMoreGapDHOutput A) :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      (encList encOneMoreGapDHClaim) A.strip :=
  hA.map (by realize_ppt)

/-- The `OneMoreGapDH` experiment of a stripped adversary, rewritten over the tracking oracle. -/
theorem oneMoreGapDHExperiment_strip (d : F.Desc) (A : AGMOneMoreGapDHAdversary F) (n : ℕ) :
    F.oneMoreGapDHExperiment d A.strip n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
        (ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
          (A (F.oneMoreGapDHPublicInput n d sk)) {}).map fun (out, st) =>
            F.oneMoreGapDHAccept d sk st.toStd out.claims := by
  unfold DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment AGMOneMoreGapDHAdversary.strip
  refine congrArg _ (funext fun sk => ?_)
  rw [ProbOracleComp.runWith_map,
    show ({} : F.OneMoreGapDHState d) = ({} : AGMOneMoreGapDHState F d).toStd from rfl,
    ← ProbOracleComp.runWith_map_state (agmOneMoreGapDHOracle F d sk) _
      AGMOneMoreGapDHState.toStd (map_agmOneMoreGapDHOracle_toStd F d sk)]
  simp only [PMF.map_comp]
  rfl

/-- **Concrete bridge**: the algebraic experiment is dominated by the `OneMoreGapDH` experiment
of the stripped adversary. -/
private theorem agmOneMoreGapDHExperiment_le (d : F.Desc) (A : AGMOneMoreGapDHAdversary F) (n : ℕ) :
    agmOneMoreGapDHExperiment F d A n true ≤ F.oneMoreGapDHExperiment d A.strip n true := by
  rw [oneMoreGapDHExperiment_strip, agmOneMoreGapDHExperiment]
  refine PMF.bind_apply_mono_on_support _ _ fun sk _ => ?_
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  by_cases h : agmOneMoreGapDHAccept F d sk x.2 x.1 = true
  · simp [h, oneMoreGapDHAccept_of_agmOneMoreGapDHAccept F h]
  · simp [Bool.eq_false_iff.mpr h]

/-- **Concrete bridge (advantage form)**: algebraic advantage is at most the `OneMoreGapDH`
advantage of the stripped adversary. -/
theorem succProbability_agmOneMoreGapDHGame_le_oneMoreGapDHAdvantage (setup : ℕ → PMF F.Desc)
    (A : AGMOneMoreGapDHAdversary F) (n : ℕ) :
    Game.succProbability (agmOneMoreGapDHGame F setup A n) ≤
      F.oneMoreGapDHAdvantage setup A.strip n :=
  Game.succProbability_mono
    (PMF.bind_apply_mono_on_support _ _ fun d _ => agmOneMoreGapDHExperiment_le F d A n)

/-- `OneMoreGapDH` implies its algebraic restriction `AGMOneMoreGapDH`. -/
theorem agmOneMoreGapDH_of_oneMoreGapDH {setup : ℕ → PMF F.Desc} (h : F.OneMoreGapDH setup) :
    AGMOneMoreGapDH F setup := fun A hA =>
  negligible_of_le (h _ (isOraclePPTOn_strip F hA))
    (succProbability_agmOneMoreGapDHGame_le_oneMoreGapDHAdvantage F setup A)

/-- If every reachable output is algebraic, the algebraic experiment equals the `OneMoreGapDH`
experiment of the stripped adversary. -/
theorem agmOneMoreGapDHExperiment_eq_of_algebraic (d : F.Desc) (A : AGMOneMoreGapDHAdversary F)
    (n : ℕ) (halg : ∀ sk, ∀ x ∈ (ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
      (A (F.oneMoreGapDHPublicInput n d sk)) {}).support,
        IsAGMOneMoreGapDHAlgebraic F d sk x.2 x.1) :
    agmOneMoreGapDHExperiment F d A n = F.oneMoreGapDHExperiment d A.strip n := by
  rw [oneMoreGapDHExperiment_strip, agmOneMoreGapDHExperiment]
  refine congrArg _ (funext fun sk => PMF.map_congr_on_support _ _ _ fun ⟨out, st⟩ hx => ?_)
  dsimp only
  rw [Bool.eq_iff_iff, agmOneMoreGapDHAccept_eq_true_iff, F.oneMoreGapDHAccept_eq_true_iff]
  exact ⟨fun ⟨hlt, hn, hc, _⟩ => ⟨hn, hlt, hc⟩,
    fun ⟨hn, hlt, hc⟩ => ⟨hlt, hn, hc, halg sk _ hx⟩⟩

/-! ### Converse: `AGMOneMoreGapDH` implies `DiscreteLog` -/

/-- Algebraic adversary built from a discrete-logarithm adversary `B`: request one challenge `h`,
run `B` on the public key to obtain `a`, and claim `a * h` with representation `[0, 0, a]` over
`[g, pk, h]`. It makes `0` evaluation queries. -/
@[expose] noncomputable def dlToAGMOneMoreGapDH
    (B : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : AGMOneMoreGapDHAdversary F :=
  fun inp => do
    let hWord ← queryOMChallenge (F.elemLenBound inp.groupParameters)
    let guess ← ProbOracleComp.sample (B inp.secParam (inp.groupParameters, inp.publicKey))
    return ⟨[⟨0, F.smul (inp.groupParameters, ofBits guess, hWord)⟩], [[0, 0, ofBits guess]], []⟩

/-- `dlToAGMOneMoreGapDH` preserves uniform strict PPT. -/
theorem isOraclePPTOn_dlToAGMOneMoreGapDH {B : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    (hB : IsPPTOn F.encDiscreteLogInput encBits fun input => B input.1 input.2) :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encAGMOneMoreGapDHOutput
      (dlToAGMOneMoreGapDH F B) := by
  realize_oracle_ppt [dlToAGMOneMoreGapDH, queryOMChallenge]

/-- The output of `dlToAGMOneMoreGapDH` is accepted whenever the discrete-logarithm guess `a`
is correct. -/
theorem agmOneMoreGapDHAccept_dlToAGMOneMoreGapDH (d : F.Desc) (sk : ZMod (F.order d))
    (u : (ZMod (F.order d))ˣ) {a : ℕ} (ha : (a : ZMod (F.order d)) = sk) :
    agmOneMoreGapDHAccept F d sk
      { challenges := [u • F.generator d], view := [u • F.generator d] }
      ⟨[⟨0, F.smul (d, a, F.encode d (u • F.generator d))⟩], [[0, 0, a]], []⟩ = true := by
  rw [agmOneMoreGapDHAccept_eq_true_iff]
  refine ⟨by simp, by simp, ?_, List.Forall₂.nil, List.Forall₂.cons ?_ List.Forall₂.nil⟩
  · simp [F.smul_encode, ha]
  · refine (isValidWordAlgebraicRep_iff _ d _ _).mpr
      ⟨sk • (u • F.generator d), by simp [F.smul_encode, ha], rfl, ?_⟩
    simp [agmOneMoreGapDHBasis, ha]

/-- **Concrete converse bound**: every discrete-logarithm adversary `B` yields the algebraic
adversary `dlToAGMOneMoreGapDH F B` (one challenge, zero evaluations) with at least the same
success probability. -/
theorem succProbability_discreteLogGame_le_agmOneMoreGapDHGame (setup : ℕ → PMF F.Desc)
    (B : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (F.discreteLogGame setup B n) ≤
      Game.succProbability (agmOneMoreGapDHGame F setup (dlToAGMOneMoreGapDH F B) n) := by
  refine Game.succProbability_mono ?_
  unfold PrimeOrderGroupFamily.discreteLogGame agmOneMoreGapDHGame agmOneMoreGapDHExperiment
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun sk _ => ?_
  simp only [dlToAGMOneMoreGapDH, ProbOracleComp.runWith_bind,
    runWith_agmOneMoreGapDHOracle_queryOMChallenge,
    List.take_of_length_le (F.length_encode_le_elemLenBound d _),
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
    Function.comp_def, PMF.pure_map]
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))ˣ) ((ProbComp.eval _).bind _)]
  refine PMF.bind_apply_mono_on_support _ _ fun u _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun guess _ => ?_
  by_cases hg : (ofBits guess : ZMod (F.order d)) = sk
  · simp [hg, agmOneMoreGapDHAccept_dlToAGMOneMoreGapDH F d sk u hg]
  · simp [hg]

/-- `AGMOneMoreGapDH` implies `DiscreteLog`. -/
theorem discreteLog_of_agmOneMoreGapDH {setup : ℕ → PMF F.Desc} (h : AGMOneMoreGapDH F setup) :
    F.DiscreteLog setup := fun B hB =>
  negligible_of_le (h _ (isOraclePPTOn_dlToAGMOneMoreGapDH F hB))
    (succProbability_discreteLogGame_le_agmOneMoreGapDHGame F setup B)

/-! ### Zero-key guesser and fixed-group refutation -/

/-- Algebraic zero-key guesser: request one challenge and claim `F.encode d 0` with the zero
representation `[0, 0, 0]`; it wins iff `sk = 0`. -/
@[expose] noncomputable def agmOneMoreGapDHGuessZero : AGMOneMoreGapDHAdversary F := fun inp => do
  let _ ← queryOMChallenge 0
  return ⟨[⟨0, F.encode inp.groupParameters 0⟩], [[0, 0, 0]], []⟩

/-- `agmOneMoreGapDHGuessZero` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_agmOneMoreGapDHGuessZero :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encAGMOneMoreGapDHOutput
      (agmOneMoreGapDHGuessZero F) := by
  have hzero : ComputableInPolyTime
      (fun p : OneMoreGapDHInput F.toPrimeOrderGroupFamily × List Bool =>
        F.encode p.1.groupParameters 0)
      (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBits) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero (by fun_prop)
  realize_oracle_ppt [agmOneMoreGapDHGuessZero, queryOMChallenge]

/-- Stripping the zero-key guesser gives `oneMoreGapDHGuessZero`. -/
theorem strip_agmOneMoreGapDHGuessZero :
    (agmOneMoreGapDHGuessZero F).strip = F.oneMoreGapDHGuessZero := by
  funext inp
  simp [AGMOneMoreGapDHAdversary.strip, agmOneMoreGapDHGuessZero,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHGuessZero]

/-- The algebraic zero-key guesser has exactly the `OneMoreGapDH` advantage of
`oneMoreGapDHGuessZero`. -/
theorem succProbability_agmOneMoreGapDHGame_guessZero (setup : ℕ → PMF F.Desc) (n : ℕ) :
    Game.succProbability (agmOneMoreGapDHGame F setup (agmOneMoreGapDHGuessZero F) n) =
      F.oneMoreGapDHAdvantage setup F.oneMoreGapDHGuessZero n := by
  have hexp (d : F.Desc) : agmOneMoreGapDHExperiment F d (agmOneMoreGapDHGuessZero F) n =
      F.oneMoreGapDHExperiment d F.oneMoreGapDHGuessZero n := by
    rw [agmOneMoreGapDHExperiment_eq_of_algebraic, strip_agmOneMoreGapDHGuessZero]
    intro sk x hx
    simp only [agmOneMoreGapDHGuessZero, ProbOracleComp.runWith_bind,
      runWith_agmOneMoreGapDHOracle_queryOMChallenge, ProbOracleComp.runWith_pure,
      PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨u, -, rfl⟩ := hx
    refine ⟨List.Forall₂.nil, List.Forall₂.cons ?_ List.Forall₂.nil⟩
    exact (isValidWordAlgebraicRep_iff _ d _ _).mpr ⟨0, rfl, rfl, by simp [agmOneMoreGapDHBasis]⟩
  simp only [agmOneMoreGapDHGame, hexp,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHGame]

/-- On a fixed group `d`, the algebraic zero-key guesser wins with probability `1 / F.order d`. -/
theorem succProbability_agmOneMoreGapDHGame_guessZero_const (d : F.Desc) (n : ℕ) :
    Game.succProbability
        (agmOneMoreGapDHGame F (fun _ => PMF.pure d) (agmOneMoreGapDHGuessZero F) n) =
      (F.order d : ℝ≥0)⁻¹ := by
  rw [succProbability_agmOneMoreGapDHGame_guessZero, F.oneMoreGapDHAdvantage_guessZero_const]

/-- Under `AGMOneMoreGapDH`, the `OneMoreGapDH` zero-key baseline is negligible; by
`DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero` this baseline is the expected
inverse group order. -/
theorem AGMOneMoreGapDH.negligible_oneMoreGapDHAdvantage_guessZero {setup : ℕ → PMF F.Desc}
    (h : AGMOneMoreGapDH F setup) :
    Negligible fun n => F.oneMoreGapDHAdvantage setup F.oneMoreGapDHGuessZero n :=
  (h _ (isOraclePPTOn_agmOneMoreGapDHGuessZero F)).congr fun n =>
    succProbability_agmOneMoreGapDHGame_guessZero F setup n

/-- **Boundary**: no fixed group descriptor satisfies `AGMOneMoreGapDH`. -/
theorem not_agmOneMoreGapDH_const (d : F.Desc) : ¬ AGMOneMoreGapDH F (fun _ => PMF.pure d) :=
  fun h => not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))
    ((h _ (isOraclePPTOn_agmOneMoreGapDHGuessZero F)).congr fun n =>
      succProbability_agmOneMoreGapDHGame_guessZero_const F d n)

/-! ### Sharpness: `k` evaluation queries answer `k` challenges -/

/-- Echo rounds `i, ..., i + j - 1`: request a challenge, query `.dhEval` on it, and claim the
answer; claim representations are unit vectors over a final basis of `2 * tot + 2` elements. -/
@[expose] noncomputable def agmOneMoreGapDHEchoLoop (lenBound tot : ℕ) :
    ℕ → ℕ → FunctionOracleComp OneMoreGapDHOp AGMOneMoreGapDHOutput
  | _, 0 => pure ⟨[], [], []⟩
  | i, j + 1 => do
      let h ← queryOMChallenge lenBound
      let a ← queryOMDHEval lenBound h
      let rest ← agmOneMoreGapDHEchoLoop lenBound tot (i + 1) j
      return ⟨⟨i, a⟩ :: rest.claims, agmUnitRep (2 * tot + 2) (2 * i + 3) :: rest.claimReps,
        agmUnitRep (2 * i + 3) (2 * i + 2) :: rest.evalReps⟩

/-- The `k`-query echo adversary: `k` rounds of challenge, evaluation, and claim. -/
@[expose] noncomputable def agmOneMoreGapDHEcho (k : ℕ) : AGMOneMoreGapDHAdversary F :=
  fun inp => agmOneMoreGapDHEchoLoop (F.elemLenBound inp.groupParameters) k 0 k

/-- One echo round: a uniform challenge `h`, its evaluation `sk * h`, then the remaining rounds
from the updated state. -/
theorem runWith_agmOneMoreGapDHEchoLoop_succ (d : F.Desc) (sk : ZMod (F.order d))
    (tot i j : ℕ) (s : AGMOneMoreGapDHState F d) :
    ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
        (agmOneMoreGapDHEchoLoop (F.elemLenBound d) tot i (j + 1)) s =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
        (ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
          (agmOneMoreGapDHEchoLoop (F.elemLenBound d) tot (i + 1) j)
          { challenges := s.challenges ++ [u • F.generator d], evalCount := s.evalCount + 1,
            view := s.view ++ [u • F.generator d, sk • u • F.generator d],
            evalLog := s.evalLog ++ [(F.encode d (u • F.generator d), s.view.length + 1)] }).map
          fun y => (⟨⟨i, F.encode d (sk • u • F.generator d)⟩ :: y.1.claims,
            agmUnitRep (2 * tot + 2) (2 * i + 3) :: y.1.claimReps,
            agmUnitRep (2 * i + 3) (2 * i + 2) :: y.1.evalReps⟩, y.2) := by
  simp only [agmOneMoreGapDHEchoLoop, ProbOracleComp.runWith_bind,
    runWith_agmOneMoreGapDHOracle_queryOMChallenge,
    List.take_of_length_le (F.length_encode_le_elemLenBound d _),
    ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    runWith_agmOneMoreGapDHOracle_queryOMDHEval F d sk le_rfl, ProbOracleComp.runWith_pure,
    List.append_assoc, List.length_append, List.length_singleton, List.singleton_append]

/-- Support invariant of `j` echo rounds started at index `i` from state `s`. -/
theorem mem_support_runWith_agmOneMoreGapDHEchoLoop (d : F.Desc) (sk : ZMod (F.order d))
    (tot j : ℕ) : ∀ (i : ℕ) (s : AGMOneMoreGapDHState F d)
      (x : AGMOneMoreGapDHOutput × AGMOneMoreGapDHState F d),
      x ∈ (ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
        (agmOneMoreGapDHEchoLoop (F.elemLenBound d) tot i j) s).support →
      ∃ hs : List (F.Carrier d), hs.length = j ∧
        x.1.claims = (List.range j).map (fun t => ⟨i + t, F.encode d (sk • hs.getD t 0)⟩) ∧
        x.1.claimReps =
          (List.range j).map (fun t => agmUnitRep (2 * tot + 2) (2 * (i + t) + 3)) ∧
        x.1.evalReps =
          (List.range j).map (fun t => agmUnitRep (2 * (i + t) + 3) (2 * (i + t) + 2)) ∧
        x.2.challenges = s.challenges ++ hs ∧ x.2.evalCount = s.evalCount + j ∧
        x.2.view = s.view ++ hs.flatMap (fun h => [h, sk • h]) ∧
        x.2.evalLog = s.evalLog ++
          (List.range j).map (fun t => (F.encode d (hs.getD t 0), s.view.length + 2 * t + 1)) := by
  induction j with
  | zero =>
    intro i s x hx
    simp only [agmOneMoreGapDHEchoLoop, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨[], rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ j ih =>
    intro i s x hx
    rw [runWith_agmOneMoreGapDHEchoLoop_succ] at hx
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
    obtain ⟨u, -, y, hy, rfl⟩ := hx
    obtain ⟨hs, hlen, h1, h2, h3, h4, h5, h6, h7⟩ := ih (i + 1) _ y hy
    have hcons {α : Type} (a : α) (f g : ℕ → α)
        (h0 : a = g 0) (hstep : ∀ t < j, f t = g (t + 1)) :
        a :: (List.range j).map f = (List.range (j + 1)).map g := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg₂ List.cons h0 (List.map_congr_left fun t ht => hstep t (List.mem_range.mp ht))
    refine ⟨u • F.generator d :: hs, by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [h1]
      exact hcons _ _ _ (by simp) fun t _ => by simp only [List.getD_cons_succ]; congr 1; omega
    · dsimp only
      rw [h2]
      exact hcons _ _ _ (by simp) fun t _ => by congr 2; omega
    · dsimp only
      rw [h3]
      exact hcons _ _ _ (by simp) fun t _ => by congr 1 <;> omega
    · simp [h4]
    · simp only [h5]; omega
    · simp [h6]
    · rw [h7, List.append_assoc, List.singleton_append]
      exact congrArg (s.evalLog ++ ·) <| hcons _ _ _ (by simp) fun t _ => by
        simp only [List.getD_cons_succ, List.length_append, List.length_cons, List.length_nil]
        congr 1; omega

/-- **Sharpness (`k` queries answer `k` challenges)**: every execution of the `k`-query echo
adversary makes exactly `k` evaluation queries and outputs exactly `k` claims satisfying every
winning condition except the strict one-more count. -/
theorem agmOneMoreGapDHEcho_spec (d : F.Desc) (sk : ZMod (F.order d)) (n k : ℕ)
    {x : AGMOneMoreGapDHOutput × AGMOneMoreGapDHState F d}
    (hx : x ∈ (ProbOracleComp.runWith (agmOneMoreGapDHOracle F d sk)
      (agmOneMoreGapDHEcho F k (F.oneMoreGapDHPublicInput n d sk)) {}).support) :
    x.1.claims.length = k ∧ x.2.evalCount = k ∧ IsAGMOneMoreGapDHValid F d sk x.2 x.1 := by
  obtain ⟨hs, hlen, h1, h2, h3, h4, h5, h6, h7⟩ :=
    mem_support_runWith_agmOneMoreGapDHEchoLoop F d sk k k 0 {} x hx
  simp only [zero_add] at h1 h2 h3
  simp only [List.nil_append, zero_add, List.length_nil] at h4 h5 h6 h7
  have hview : ∀ (l : List (F.Carrier d)) (t : ℕ), t < l.length →
      (l.flatMap fun h => [h, sk • h]).getD (2 * t) 0 = l.getD t 0 ∧
        (l.flatMap fun h => [h, sk • h]).getD (2 * t + 1) 0 = sk • l.getD t 0 := by
    intro l
    induction l with
    | nil => simp
    | cons h l ih =>
      intro t ht
      cases t with
      | zero => simp
      | succ t => simpa [Nat.mul_succ] using ih t (by simpa using ht)
  have hblen : (agmOneMoreGapDHBasis F d sk x.2).length = 2 * k + 2 := by
    simp only [agmOneMoreGapDHBasis, h6, List.length_cons, List.length_flatMap, List.length_nil,
      zero_add, List.map_const', List.sum_replicate, smul_eq_mul, hlen]
    omega
  have hbasis : agmOneMoreGapDHBasis F d sk x.2 =
      F.generator d :: sk • F.generator d :: hs.flatMap (fun h => [h, sk • h]) := by
    simp [agmOneMoreGapDHBasis, h6]
  refine ⟨by simp [h1], by simp [h5], ?_, ?_, ?_, ?_⟩
  · rw [h1, List.map_map]
    simpa [Function.comp_def] using List.nodup_range
  · intro c hc
    rw [h1, List.mem_map] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    rw [List.mem_range] at ht
    refine ⟨hs.getD t 0, ?_, rfl⟩
    simp [h4, List.getElem?_eq_getElem (show t < hs.length by omega)]
  · rw [h3, h7, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro t ht
    rw [List.mem_range] at ht
    refine isValidWordAlgebraicRep_agmUnitRep _ d _
      (by simp only [List.length_take, hblen]; omega) (by omega) ?_
    dsimp only
    rw [List.getD_eq_getElem?_getD (l := List.take _ _), List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD, hbasis, List.getD_cons_succ, List.getD_cons_succ,
      (hview hs t (by omega)).1]
  · rw [h1, h2, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro t ht
    rw [List.mem_range] at ht
    refine isValidWordAlgebraicRep_agmUnitRep _ d _ hblen (by omega) ?_
    rw [hbasis, List.getD_cons_succ, List.getD_cons_succ, (hview hs t (by omega)).2]

/-- The `k`-query echo adversary is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_agmOneMoreGapDHEcho (k : ℕ) :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encAGMOneMoreGapDHOutput
      (agmOneMoreGapDHEcho F k) := by
  have hloop : ∀ j i, IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
      encAGMOneMoreGapDHOutput
        fun inp => agmOneMoreGapDHEchoLoop (F.elemLenBound inp.groupParameters) k i j := by
    intro j
    induction j with
    | zero => intro i; realize_oracle_ppt [agmOneMoreGapDHEchoLoop]
    | succ j ih =>
      intro i
      have hrest := ih (i + 1)
      realize_oracle_ppt [agmOneMoreGapDHEchoLoop, queryOMChallenge, queryOMDHEval]
  exact hloop k 0

/-- The `k`-query echo adversary never wins the strict one-more game. -/
theorem succProbability_agmOneMoreGapDHGame_echo (setup : ℕ → PMF F.Desc) (k n : ℕ) :
    Game.succProbability (agmOneMoreGapDHGame F setup (agmOneMoreGapDHEcho F k) n) = 0 := by
  have hexp (d : F.Desc) :
      agmOneMoreGapDHExperiment F d (agmOneMoreGapDHEcho F k) n = PMF.pure false := by
    refine (congrArg _ (funext fun sk => ?_)).trans (PMF.bind_const _ _)
    refine (PMF.map_congr_on_support _ _ (fun _ => false) fun x hx => ?_).trans (PMF.map_const _ _)
    obtain ⟨hlen, hcount, -⟩ := agmOneMoreGapDHEcho_spec F d sk n k hx
    rw [Bool.eq_false_iff, Ne, agmOneMoreGapDHAccept_eq_true_iff]
    exact fun h => absurd h.1 (by omega)
  simp [agmOneMoreGapDHGame, hexp, Game.succProbability]

/-! ### Closed witnesses on a concrete Schnorr group -/

/-- The order-`11` subgroup of the units of `ZMod 23` generated by `2`. -/
private noncomputable def agmExD23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- Positive closed witness: on the fixed order-`11` group the strict oracle-PPT algebraic
zero-key guesser wins with probability exactly `1 / 11`. -/
private example (n : ℕ) :
    Game.succProbability (agmOneMoreGapDHGame schnorrDecodableGroups (fun _ => PMF.pure agmExD23)
        (agmOneMoreGapDHGuessZero schnorrDecodableGroups) n) = (11 : ℝ≥0)⁻¹ ∧
      IsOraclePPTOn (encOneMoreGapDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily)
        encAGMOneMoreGapDHOutput (agmOneMoreGapDHGuessZero schnorrDecodableGroups) := by
  refine ⟨?_, isOraclePPTOn_agmOneMoreGapDHGuessZero _⟩
  rw [succProbability_agmOneMoreGapDHGame_guessZero_const,
    show schnorrDecodableGroups.order agmExD23 = 11 from rfl]
  norm_num

/-- Boundary witness: the fixed order-`11` group does not satisfy `AGMOneMoreGapDH`. -/
private example : ¬ AGMOneMoreGapDH schnorrDecodableGroups (fun _ => PMF.pure agmExD23) :=
  not_agmOneMoreGapDH_const _ _

/-- Sharpness witness on the order-`11` group: for every key, the strict oracle-PPT `2`-query
echo adversary has a run (indeed every run) with exactly `2` evaluation queries and `2` claims
meeting every winning condition except the strict count, and its one-more advantage is `0`. -/
private example (n : ℕ) :
    (∀ sk, ∃ x ∈ (ProbOracleComp.runWith (agmOneMoreGapDHOracle schnorrDecodableGroups agmExD23 sk)
        (agmOneMoreGapDHEcho schnorrDecodableGroups 2
          (schnorrDecodableGroups.oneMoreGapDHPublicInput n agmExD23 sk)) {}).support,
      x.1.claims.length = 2 ∧ x.2.evalCount = 2 ∧
        IsAGMOneMoreGapDHValid schnorrDecodableGroups agmExD23 sk x.2 x.1) ∧
      IsOraclePPTOn (encOneMoreGapDHInput schnorrDecodableGroups.toPrimeOrderGroupFamily)
        encAGMOneMoreGapDHOutput (agmOneMoreGapDHEcho schnorrDecodableGroups 2) ∧
      Game.succProbability (agmOneMoreGapDHGame schnorrDecodableGroups (fun _ => PMF.pure agmExD23)
        (agmOneMoreGapDHEcho schnorrDecodableGroups 2) n) = 0 := by
  refine ⟨fun sk => ?_, isOraclePPTOn_agmOneMoreGapDHEcho _ 2,
    succProbability_agmOneMoreGapDHGame_echo _ _ 2 n⟩
  obtain ⟨x, hx⟩ := PMF.support_nonempty
    (ProbOracleComp.runWith (agmOneMoreGapDHOracle schnorrDecodableGroups agmExD23 sk)
      (agmOneMoreGapDHEcho schnorrDecodableGroups 2
        (schnorrDecodableGroups.oneMoreGapDHPublicInput n agmExD23 sk)) {})
  exact ⟨x, hx, agmOneMoreGapDHEcho_spec _ _ sk n 2 hx⟩

/-- Parametric sandwich on Schnorr groups: for every setup law, `OneMoreGapDH` implies
`AGMOneMoreGapDH`, which implies `DiscreteLog`. -/
private example (setup : ℕ → PMF schnorrDecodableGroups.Desc)
    (h : schnorrDecodableGroups.OneMoreGapDH setup) :
    AGMOneMoreGapDH schnorrDecodableGroups setup ∧
      schnorrDecodableGroups.toPrimeOrderGroupFamily.DiscreteLog setup :=
  ⟨agmOneMoreGapDH_of_oneMoreGapDH _ h,
    discreteLog_of_agmOneMoreGapDH _ (agmOneMoreGapDH_of_oneMoreGapDH _ h)⟩

end Cslib.Crypto.Models.AGM
