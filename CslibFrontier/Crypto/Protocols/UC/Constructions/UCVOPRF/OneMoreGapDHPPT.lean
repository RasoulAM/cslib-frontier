/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.OneMoreGapDHReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.OneMoreGapDHPPT
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Certificate for the `C = {1}` `UCVOPRF` One-More Gap-DH Reduction

Intermediate step toward `#8377` and `#11047`: reply-windowed `C = {1}` One-More Gap-DH reduction
`voprfOMGapDHRedCut`, total and `.dhEval` oracle-call budgets, concrete sampled bound, unconditional
uniform strict oracle-PPT certificate (via file-private state encoding, step-indexed growth
invariant, word-handler PPT, and linear encoded-state growth proofs), and the asymptotic `C = {1}`
sampled distinguishing-advantage step under `DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

## Model boundary

* Only the reply-windowed reduction `voprfOMGapDHRedCut` is certified `IsOraclePPTOn`.
* `voprfSim.IsPPT`, `voprfReal.IsPPT`, `Computational.Witness`, `Computational.EmulatesOn`, and
  `Computational.BoundedEmulation` are **not** proved here (`voprfSim` and `voprfReal` use exact
  non-dyadic `ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ`).
* Assuming `(absorbAdversary {1} A Z).IsPPT` directly does not imply that `A` is PPT or
  `(compSim (voprfSim F outBits) A).IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfOMGapDHRedCut`: reply-windowed `C = {1}` One-More Gap-DH
  reduction.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.isQueryBounded_voprfOMGapDHRed`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isCostBounded_omDHEval_voprfOMGapDHRed`: `max 1 (2 * q)` total
  oracle-call budget (`2 * q` for `q ≥ 1`) and `q` `.dhEval` call budget.
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_sampled_corruptClient_le_oneMoreGapDH`: concrete
  sampled `C = {1}` bound against `voprfOMGapDHRedCut` and the expected inverse group order.
* `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_voprfOMGapDHRedCut`: unconditional uniform strict
  oracle-PPT certificate for `voprfOMGapDHRedCut` (no `VOPRFElemBoundedAt` premise).
* `VOPRF.negligible_sampled_advantage_voprf_corruptClient_of_oneMoreGapDH`: asymptotic `C = {1}`
  sampled distinguishing-advantage step under `DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

Original formalization for this library's local pull-based programmable-RO UC model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open scoped ENNReal NNReal

/-! ### Reply-windowed wrapper, query budgets, and sampled bound -/

/-- Reply-windowed `C = {1}` One-More Gap-DH reduction running `voprfOMGapDHRed` through
`voprfWindowProg` at `voprfReplyCap F outBits elemCap`. Certified unconditionally strict oracle-PPT
by `isOraclePPTOn_voprfOMGapDHRedCut`. -/
@[expose] noncomputable def voprfOMGapDHRedCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) : F.OneMoreGapDHAdversary := fun inp =>
  voprfOMGapDHRed F outBits (dummyAdversary 2 _ _)
    (fun κ z => voprfWindowProg F descDecoder
      (voprfReplyCap F outBits elemCap κ inp.groupParameters)
      (absorbAdversary {1} A Z κ z))
    draw inp

/-! ### Explicit query-budget bounds on `voprfOMGapDHRed` -/

private theorem isQueryBoundedBy_voprfOMROStep (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily)
    (roQ : VOPRFROQuery F) (st : VOMRedState) :
    ProbOracleComp.IsQueryBoundedBy Prod.fst (fun op => if op = .dhEval then 0 else 1)
      (voprfOMROStep F outBits inp roQ st) := by
  cases roQ with
  | hashGroup _ x =>
    dsimp only [voprfOMROStep]
    split_ifs
    · exact ((isQueryBoundedBy_ensureOMH1 F inp.groupParameters x st.nextIdx st.h1).bind
        (B₂ := fun _ => 0) fun _ => by simp).mono fun op => by cases op <;> decide
    · exact .sample_bind fun _ => by simp
  | hashChal _ _ =>
    dsimp only [voprfOMROStep]
    split_ifs <;> exact .sample_bind fun _ => by simp
  | hashOut x u =>
    dsimp only [voprfOMROStep]
    cases st.h2.lookup (x, u) with
    | some _ => simp
    | none =>
      refine ((isQueryBoundedBy_ensureOMH1 F inp.groupParameters x st.nextIdx st.h1).bind
        (B₂ := fun op => if op = .ddh then 1 else 0) fun _ => ?_).mono
          fun op => by cases op <;> decide
      simp only [queryOMDDH, bind_map_left, ProbOracleComp.isQueryBoundedBy_query_bind_iff,
        ↓reduceIte, Nat.zero_lt_one, true_and]
      intro _
      split_ifs <;> exact .sample_bind fun _ => by simp

private theorem isQueryBoundedBy_voprfOMStep (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VOMRedState) :
    ProbOracleComp.IsQueryBoundedBy Prod.fst
      (fun op => match q with
        | .inr (.inr (.inl _)) => if op = .dhEval then 1 else 0
        | _ => if op = .dhEval then 0 else 1)
      (voprfOMStep F outBits inp q st) := by
  dsimp only [voprfOMStep]
  by_cases hwon : st.won = true
  · rw [ite_eq_left hwon]
    exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
  · rw [ite_eq_right hwon]
    rcases q with ⟨i, x⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ))) <;>
      try exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
    · dsimp only
      by_cases hi : i = 1
      · rw [ite_eq_left hi]
        exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
      rw [ite_eq_right hi]
      cases x <;> try exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
      exact ((isQueryBoundedBy_ensureOMH1 F inp.groupParameters _ st.nextIdx st.h1).bind
        (B₂ := fun _ => 0) fun _ => .sample_bind fun _ => by simp).mono
          fun op => by cases op <;> decide
    · cases nq <;> try exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
      dsimp only
      split_ifs
      · simp only [queryOMDHEval, bind_map_left, ProbOracleComp.isQueryBoundedBy_query_bind_iff,
          ↓reduceIte, Nat.zero_lt_one, true_and]
        exact fun _ => .sample_bind fun _ => by simp
      · exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
    all_goals
      dsimp only
      try split_ifs <;> try exact ProbOracleComp.isQueryBoundedBy_pure _ _ _
      exact ((isQueryBoundedBy_voprfOMROStep F outBits inp roQ st).bind
        (B₂ := fun _ => 0) fun _ => by simp).mono fun _ => by simp

/-- Each UC query handled by `voprfOMGapDHRed` issues at most `2` `OneMoreGapDHOp` oracle calls, and
the `pk = 0` shortcut (`oneMoreGapDHGuessZero`) issues `1` `.challenge` call, giving total budget
`max 1 (2 * q)` (equal to `2 * q` for every `q ≥ 1`). -/
theorem isQueryBounded_voprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary {1} A Z inp.secParam z).IsQueryBounded q) :
    (voprfOMGapDHRed F outBits A Z draw inp).IsQueryBounded (max 1 (2 * q)) := by
  let _ : Fintype OneMoreGapDHOp :=
    ⟨{.challenge, .dhEval, .ddh}, by rintro (_ | _ | _) <;> simp⟩
  unfold voprfOMGapDHRed
  dsimp only
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · exact ((isQueryBounded_queryOMChallenge 0).bind_pure).mono (le_max_left _ _)
  · refine (ProbOracleComp.isCostBounded_sample_bind fun z =>
      (ProbOracleComp.simulateState_isQueryBounded (voprfOMStep F outBits inp) (fun req st => ?_)
        (hQ z) {}).bind_pure).mono (le_max_right 1 (2 * q))
    refine (isQueryBoundedBy_voprfOMStep F outBits inp req st).to_isQueryBounded.mono ?_
    rcases req with _ | (_ | (_ | _)) <;> dsimp only <;> decide

/-- A `q`-query-bounded absorbed execution yields a `voprfOMGapDHRed` adversary making at most `q`
`.dhEval` oracle calls in total (the `pk = 0` shortcut makes `0` `.dhEval` calls). -/
theorem isCostBounded_omDHEval_voprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary {1} A Z inp.secParam z).IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) omDHEvalCost)
      (voprfOMGapDHRed F outBits A Z draw inp) q := by
  unfold voprfOMGapDHRed
  dsimp only
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ q
  · exact ((isCostBounded_omDHEval_queryOMChallenge 0).bind_pure).mono (Nat.zero_le q)
  · refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
    have hsim := (ProbOracleComp.IsQueryBoundedBy.of_isQueryBounded (tag := fun _ => ())
      (hQ z)).simulateState (voprfOMStep F outBits inp) (fun _ _ => 1)
        (fun req st => (isQueryBoundedBy_voprfOMStep F outBits inp req st).mono
          fun op => by rcases req with _ | (_ | (_ | _)) <;> cases op <;> simp) {}
    exact ((hsim .dhEval).bind_pure.mono (m := q) (by simp)).of_le fun
      | .inl _ | .inr (.challenge, _) | .inr (.dhEval, _) | .inr (.ddh, _) => le_rfl

/-- Concrete sampled `C = {1}` UC distinguishing advantage bound directly against the
reply-windowed reduction `voprfOMGapDHRedCut` and expected inverse group order. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_voprf_sampled_corruptClient_le_oneMoreGapDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ q : ℕ)
    (helem : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary {1} A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      ((absorbAdversary {1} A Z κ z).lowerWith (voprfExecWire F descDecoder)
        (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A {1} Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) {1} Z) draw κ) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (voprfOMGapDHRedCut F descDecoder outBits elemCap A Z draw) κ +
        ((2 * q : ℝ≥0) / 2 ^ κ +
          ((q * (q + 1) / 2 : ℕ) : ℝ≥0) *
            (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := by
  have hdraw_eq : F.oneMoreGapDHGame (fun n => (gen n).eval)
        (voprfOMGapDHRedCut F descDecoder outBits elemCap A Z draw) κ =
      (draw κ).eval.bind fun z => F.oneMoreGapDHGame (fun n => (gen n).eval)
        (voprfOMGapDHRedCut F descDecoder outBits elemCap A Z (fun _ => pure z)) κ := by
    simp only [DecodablePrimeOrderGroupFamily.oneMoreGapDHGame,
      DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment]
    pmf_swap with d sk
    simp only [DecodablePrimeOrderGroupFamily.oneMoreGapDHPublicInput, voprfOMGapDHRedCut,
      voprfOMGapDHRed, F.isElem_encode, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact (PMF.bind_const _ _).symm
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, pmf_norm]
  rw [DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage, hdraw_eq]
  simp only [DecodablePrimeOrderGroupFamily.oneMoreGapDHGame]
  refine advantage_voprf_sampled_le_of_slice F descDecoder gen outBits elemCap A {1} Z draw κ q
    _ _ _ helem hQ fun d _ z _ hqcut => ?_
  simpa only [DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHGame,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHPublicInput, voprfOMGapDHRedCut,
    ProbComp.eval_pure, PMF.pure_bind] using
    succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH F (fun _ => pure d) outBits
      (dummyAdversary 2 _ _) _ κ z (F.prime_order d).pos
      (fun d' hd' => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd'
        exact hd' ▸ le_rfl) hqcut

/-! ### Strict oracle-PPT certificate and asymptotic `C = {1}` step -/

/-- Canonical binary encoding of `VOMRedState` (fields in declaration order). -/
private enc_structure encVOMRedState : VOMRedState where
  pkPublished : encBool,
  allowed : encNat,
  used : encNat,
  serverUsed : encNat,
  resp : (encOption encVOPRFServerResp),
  nextIdx : encNat,
  h1 : (encList (encProd encBits (encProd encNat encBits))),
  h1Other : (encList (encProd (encProd encBits encBits) encBits)),
  hChal : encVHChalList,
  hChalOther : encVHChalOtherList,
  h2 : (encList (encProd (encProd encBits encBits) encNat)),
  solved : (encList encOneMoreGapDHClaim),
  won : encBool,
  table : (encList (encProd encBits encNat))

/-- Step-indexed growth invariant on `VOMRedState` after `k` handled UC queries, bounding allocated
challenge indices by `k` and cached `fvoprf` digests by `outBits κ` bits. -/
private structure VOMGrowthInv (outBits : ℕ → ℕ) (κ k : ℕ) (st : VOMRedState) : Prop where
  /-- At most one fresh challenge index is allocated per handled query. -/
  nextIdx : st.nextIdx ≤ k
  /-- Every cached `H₁` challenge index is strictly below `st.nextIdx`. -/
  h1 : ∀ x idx w, (x, (idx, w)) ∈ st.h1 → idx < st.nextIdx
  /-- Every cached `fvoprf` table digest encodes in at most `outBits κ` bits. -/
  table : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits κ

/-- Uniform strict oracle-PPT certificate for the guarded `voprfOMStep` word handler. -/
private theorem isOraclePPTOn_voprfOMWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encOneMoreGapDHInput F.toPrimeOrderGroupFamily)
        (encFinite (voprfExecWire F descDecoder).Channel) encVOMRedState)
      (encProd encBits encVOMRedState)
      (fun ⟨inp, req, st⟩ =>
        voprfExecWordHandler F descDecoder
          (fun inp => F.isElem (inp.groupParameters, inp.publicKey))
          (voprfOMStep F outBits) inp req st) := by
  classical
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc},
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime (fun a => F.elemLenBound (d a)) enc encUnary :=
    fun hd => F.computableInPolyTime_elemLenBound hd
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc},
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime (fun a => F.encode (d a) 0) enc encBits :=
    fun hd => computableInPolyTime_encode_zero F hd
  have hroBase : IsOraclePPTOn
      (encProd (encProd (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encVOMRedState)
        (voprfROPort F descDecoder).query)
      (encProd (voprfROPort F descDecoder).reply encVOMRedState)
      (fun ⟨⟨inp, st⟩, roQ⟩ => voprfOMROStep F outBits inp roQ st) := by
    refine isOraclePPTOn_of_voprfROQuery_snd descDecoder ?_ ?_ ?_
    all_goals
      dsimp only [voprfOMROStep]
      realize_ppt
  have _ : ∀ {α : Type} {enc : α ↪ List Bool}
      {inp : α → OneMoreGapDHInput F.toPrimeOrderGroupFamily}
      {roQ : α → VOPRFROQuery F} {st : α → VOMRedState},
      ComputableInPolyTime inp enc (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) →
      ComputableInPolyTime roQ enc (voprfROPort F descDecoder).query →
      ComputableInPolyTime st enc encVOMRedState →
      IsOraclePPTOn enc (encProd (voprfROPort F descDecoder).reply encVOMRedState)
        (fun a => voprfOMROStep F outBits (inp a) (roQ a) (st a)) :=
    fun hinp hroQ hst => hroBase.preprocess ((hinp.prod hst).prod hroQ)
  refine isOraclePPTOn_voprfExecWordHandler descDecoder (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · refine isOraclePPTOn_of_voprfInput_snd descDecoder ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp only [voprfOMStep, voprfDummyReply]
      simp only [Fin.reduceEq, ↓reduceIte]
      realize_ppt
  · dsimp only [voprfOMStep, voprfDummyReply]
    simp only [↓reduceIte]
    realize_ppt
  · dsimp only [voprfOMStep, voprfDummyReply]
    realize_ppt [voprfRealNetPort, WordPort.sum]
  · refine isOraclePPTOn_of_voprfNetQ_snd descDecoder ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp only [voprfOMStep, voprfDummyReply]
      realize_ppt [voprfRealNetPort, WordPort.sum]
  · dsimp only [voprfOMStep, voprfDummyReply]
    realize_ppt [voprfRealNetPort, WordPort.sum, WordPort.party]
  · dsimp only [voprfOMStep]
    refine IsOraclePPTOn.cond (by fun_prop) ?_ ?_
    · refine isOraclePPTOn_of_voprfROQuery_snd descDecoder ?_ ?_ ?_
      all_goals
        dsimp only [voprfDummyReply]
        realize_ppt [voprfRealNetPort, WordPort.sum]
    · realize_ppt [voprfRealNetPort, WordPort.sum]

private theorem mem_support_ensureOMH1_len (F : DecodablePrimeOrderGroupFamily) {outBits : ℕ → ℕ}
    {κ k Q : ℕ} (hk : k < Q) {d : F.Desc} {m : List Bool} {st : VOMRedState}
    (hst : VOMGrowthInv outBits κ k st) {ExtState : Type}
    (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {p : ℕ × List Bool} {nextIdx' : ℕ} {h1' : List (List Bool × (ℕ × List Bool))} {ext' : ExtState}
    (hm : ((p, nextIdx', h1'), ext') ∈
      (ProbOracleComp.runWith oracle (ensureOMH1 F d m st.nextIdx st.h1) ext).support) :
    p.1 ≤ Q ∧ nextIdx' ≤ k + 1 ∧
      (∀ x' idx' w', (x', (idx', w')) ∈ h1' → idx' < nextIdx') ∧
      (encNat nextIdx').length ≤ (encNat st.nextIdx).length + 1 ∧
      (encList (encProd encBits (encProd encNat encBits)) h1').length ≤
        (encList (encProd encBits (encProd encNat encBits)) st.h1).length +
          4 * m.length + 4 * Q + 2 * F.elemLenBound d + 12 := by
  have hni := hst.nextIdx
  simp only [ensureOMH1] at hm
  cases hlu : st.h1.lookup m with
  | some _ =>
    supp_cases hm [hlu, runWith_norm, Prod.mk.injEq]
    have _ := hst.h1 m p.1 p.2 (mem_of_lookup_eq_some hlu)
    exact ⟨by omega, Nat.le_succ_of_le hni, hst.h1, Nat.le_succ _, by omega⟩
  | none =>
    supp_cases hm [hlu, queryOMChallenge, runWith_norm, pmf_norm, Prod.mk.injEq] with
      ⟨⟨w, _⟩, -, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hsucc := length_encNat_add_le st.nextIdx 1
    have _ : (encNat st.nextIdx).length ≤ Q := (length_encNat_le_self st.nextIdx).trans (by omega)
    have _ : (List.take (F.elemLenBound d) w).length ≤ F.elemLenBound d := List.length_take_le _ _
    refine ⟨by omega, by omega, fun x' idx' w' hmem => (List.mem_cons.mp hmem).elim
      (fun hEq => (Prod.mk.inj (Prod.mk.inj hEq).2).1 ▸ Nat.lt_succ_self _)
      (fun hm' => Nat.lt_succ_of_lt (hst.h1 x' idx' w' hm')), hsucc, by enc_len⟩

private theorem vOM_runWith_same {R ExtState : Type} {outBits : ℕ → ℕ} {κ k g : ℕ}
    {oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool)} {ext ext' : ExtState}
    {rep r : R} {st st' : VOMRedState} (hst : VOMGrowthInv outBits κ k st)
    (h : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (pure (r, st)) ext).support) :
    VOMGrowthInv outBits κ (k + 1) st' ∧
      (encVOMRedState st').length ≤ (encVOMRedState st).length + g := by
  supp_cases h [runWith_norm]
  exact ⟨⟨Nat.le_succ_of_le hst.nextIdx, hst.h1, hst.table⟩, Nat.le_add_right _ _⟩

/-- Every supported `voprfOMROStep` transition at step `k < Q` advances `VOMGrowthInv` to `k + 1`
and grows `encVOMRedState` by at most `64 * voprfROPayloadLen F roQ + voprfRedBaseGrowth ... Q`. -/
private theorem voprfOMROStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (k Q : ℕ) (hk : k < Q)
    (roQ : VOPRFROQuery F) (st : VOMRedState) (hst : VOMGrowthInv outBits inp.secParam k st)
    {ExtState : Type} (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {v : VOPRFROValue} {st' : VOMRedState} {ext' : ExtState}
    (hro : ((v, st'), ext') ∈
      (ProbOracleComp.runWith oracle (voprfOMROStep F outBits inp roQ st) ext).support) :
    VOMGrowthInv outBits inp.secParam (k + 1) st' ∧
      (encVOMRedState st').length ≤ (encVOMRedState st).length +
        (64 * voprfROPayloadLen F roQ +
          voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters Q) := by
  have hkeep : VOMGrowthInv outBits inp.secParam (k + 1) st :=
    ⟨Nat.le_succ_of_le hst.nextIdx, hst.h1, hst.table⟩
  cases roQ with
  | hashGroup _ _ =>
    simp only [voprfOMROStep] at hro
    split_ifs at hro
    · supp_cases hro [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq] with
        ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, rfl⟩, rfl⟩
      obtain ⟨_, hni', hh1', _, _⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
      exact ⟨⟨hni', hh1', hst.table⟩,
        by enc_len [encVOMRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
    · supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hho, ⟨_, rfl⟩, rfl⟩
      have hhoL := mem_support_stepH1OtherList_len hho
      dsimp only at hhoL
      exact ⟨{ hkeep with },
        by enc_len [encVOMRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
  | hashChal _ _ =>
    simp only [voprfOMROStep] at hro
    split_ifs at hro
    · supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hc, ⟨_, rfl⟩, rfl⟩
      have hcL := mem_support_stepVHChalList_len hc
      dsimp only at hcL
      exact ⟨{ hkeep with },
        by enc_len [encVOMRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
    · supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hco, ⟨_, rfl⟩, rfl⟩
      have hcoL := mem_support_stepVHChalOtherList_len hco
      dsimp only at hcoL
      exact ⟨{ hkeep with },
        by enc_len [encVOMRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
  | hashOut x u =>
    simp only [voprfOMROStep] at hro
    cases hlu : st.h2.lookup (x, u) with
    | some _ => exact vOM_runWith_same hst (by simpa only [hlu] using hro)
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hro
      rcases hro with ⟨⟨⟨p, _, _⟩, _⟩, hm, ⟨_, _⟩, -, hrest⟩
      obtain ⟨hpQ, hni', hh1', _, _⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
      have _ : (encNat p.1).length ≤ Q := (length_encNat_le_self p.1).trans hpQ
      split_ifs at hrest
      · supp_cases hrest [runWith_norm, pmf_norm, Prod.mk.injEq] with
          ⟨⟨_, _⟩, htab, ⟨_, rfl⟩, rfl⟩
        obtain ⟨hyL, htabInv, htabL⟩ := mem_support_stepTableList_len hst.table htab
        dsimp only at hyL htabInv htabL
        have _ := length_encNat_add_le st.used 1
        exact ⟨⟨hni', hh1', htabInv⟩, by enc_len [encVOMRedState_apply, encOneMoreGapDHClaim_apply,
          voprfROPayloadLen, voprfRedBaseGrowth]⟩
      all_goals
        supp_cases hrest [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨_, hy, ⟨_, rfl⟩, rfl⟩
        have _ := mem_support_dyadicSample_length outBits inp.secParam hy
        exact ⟨⟨hni', hh1', hst.table⟩, by enc_len [encVOMRedState_apply,
          encOneMoreGapDHClaim_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩

private theorem voprfOMStep_deliverToServer_preserve (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily)
    (hpk : F.isElem (inp.groupParameters, inp.publicKey) = true) (k Q : ℕ) (a : List Bool)
    (st : VOMRedState) (hwon : st.won ≠ true) (hst : VOMGrowthInv outBits inp.secParam k st)
    {ExtState : Type} (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {rep : VOPRFExecSpec F (.inr (.inr (.inl (.deliverToServer a))))}
    {st' : VOMRedState} {ext' : ExtState}
    (hstep : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle
      (voprfOMStep F outBits inp (.inr (.inr (.inl (.deliverToServer a)))) st) ext).support) :
    VOMGrowthInv outBits inp.secParam (k + 1) st' ∧
      (encVOMRedState st').length ≤ (encVOMRedState st).length +
        (64 * voprfExecPayloadLen F (.inr (.inr (.inl (.deliverToServer a)))) +
          voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters Q) := by
  dsimp only [voprfOMStep] at hstep
  rw [ite_eq_right hwon] at hstep
  split_ifs at hstep with hall
  · have ha : F.isElem (inp.groupParameters, a) = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hall).1).2
    supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, pmf_norm, Prod.mk.injEq] with
      ⟨⟨bRaw, _⟩, -, ⟨_, _⟩, hsim, ⟨_, rfl⟩, rfl⟩
    let b := if F.isElem (inp.groupParameters, bRaw) then bRaw else F.encode inp.groupParameters 0
    have hb : F.isElem (inp.groupParameters, b) = true := by
      dsimp only [b]
      split_ifs with h <;> first | exact h | exact F.isElem_encode _ 0
    obtain ⟨B, -, hBenc⟩ := F.exists_decode_eq_some_of_isElem hb
    have _ : (if F.isElem (inp.groupParameters, bRaw) = true then bRaw
        else F.encode inp.groupParameters 0).length ≤ F.elemLenBound inp.groupParameters :=
      show b.length ≤ _ from hBenc ▸ F.length_encode_le_elemLenBound _ B
    obtain ⟨_, _⟩ := mem_support_simDLEQProof_len hpk ha hb hsim
    have _ := length_encNat_add_le st.serverUsed 1
    refine ⟨⟨Nat.le_succ_of_le hst.nextIdx, hst.h1, hst.table⟩, ?_⟩
    dsimp only
    enc_len [encVOMRedState_apply, encVOPRFServerResp_apply, voprfExecPayloadLen,
      voprfRedBaseGrowth]
  · exact vOM_runWith_same hst hstep

/-- Whenever `inp.publicKey` is a valid group element, every supported `voprfOMStep` transition at
step `k < Q` advances `VOMGrowthInv` to `k + 1` and grows `encVOMRedState` by at most
`64 * voprfExecPayloadLen F q + voprfRedBaseGrowth ... Q`. -/
private theorem voprfOMStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily)
    (hpk : F.isElem (inp.groupParameters, inp.publicKey) = true) (k Q : ℕ) (hk : k < Q)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VOMRedState)
    (hst : VOMGrowthInv outBits inp.secParam k st) {ExtState : Type}
    (oracle : OneMoreGapDHOp × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {rep : VOPRFExecSpec F q} {st' : VOMRedState} {ext' : ExtState}
    (hstep : ((rep, st'), ext') ∈
      (ProbOracleComp.runWith oracle (voprfOMStep F outBits inp q st) ext).support) :
    VOMGrowthInv outBits inp.secParam (k + 1) st' ∧
      (encVOMRedState st').length ≤ (encVOMRedState st).length +
        (64 * voprfExecPayloadLen F q +
          voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters Q) := by
  have hkeep : VOMGrowthInv outBits inp.secParam (k + 1) st :=
    ⟨Nat.le_succ_of_le hst.nextIdx, hst.h1, hst.table⟩
  by_cases hwon : st.won = true
  · exact vOM_runWith_same hst (by simpa only [voprfOMStep, hwon, ↓reduceIte] using hstep)
  rcases q with ⟨i, xq⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ)))
  · dsimp only [voprfOMStep] at hstep
    rw [ite_eq_right hwon] at hstep
    by_cases hi : i = 1
    · exact vOM_runWith_same hst (by rwa [ite_eq_left hi] at hstep)
    rw [ite_eq_right hi] at hstep
    cases xq with
    | allow =>
      supp_cases hstep [runWith_norm, Prod.mk.injEq]
      have _ := length_encNat_add_le st.allowed 1
      exact ⟨{ hkeep with },
        by enc_len [encVOMRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
    | serverEval _ =>
      supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.mk.injEq] with
        ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, _⟩, htab, ⟨_, rfl⟩, rfl⟩
      obtain ⟨_, hni', hh1', _, _⟩ := mem_support_ensureOMH1_len F hk hst oracle ext hm
      obtain ⟨_, htabInv, htabL⟩ := mem_support_stepTableList_len hst.table htab
      dsimp only at htabInv htabL
      exact ⟨⟨hni', hh1', htabInv⟩,
        by enc_len [encVOMRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
    | _ => exact vOM_runWith_same hst hstep
  · exact vOM_runWith_same hst (by simpa only [voprfOMStep, ite_eq_right hwon] using hstep)
  · cases nq with
    | publishPK =>
      supp_cases hstep [voprfOMStep, ite_eq_right hwon, runWith_norm, Prod.mk.injEq]
      exact ⟨{ hkeep with },
        by enc_len [encVOMRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
    | deliverToServer a =>
      exact voprfOMStep_deliverToServer_preserve F outBits inp hpk k Q a st hwon hst oracle ext
        hstep
    | _ => exact vOM_runWith_same hst (by simpa only [voprfOMStep, ite_eq_right hwon] using hstep)
  all_goals
    dsimp only [voprfOMStep] at hstep
    rw [ite_eq_right hwon] at hstep
    try split_ifs at hstep <;> try exact vOM_runWith_same hst hstep
    supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq] with
      ⟨⟨⟨_, _⟩, _⟩, hro, ⟨_, rfl⟩, rfl⟩
    exact voprfOMROStep_state_preserve F outBits inp k Q hk roQ st hst oracle ext hro

/-- Unconditional uniform strict oracle-PPT efficiency certificate for the reply-windowed reduction
`voprfOMGapDHRedCut` (no `VOPRFElemBoundedAt` premise). -/
theorem isOraclePPTOn_voprfOMGapDHRedCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary {1} A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw) :
    IsOraclePPTOn (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) (encList encOneMoreGapDHClaim)
      (voprfOMGapDHRedCut F descDecoder outBits elemCap A Z draw) := by
  let guard (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) : Bool :=
    F.isElem (inp.groupParameters, inp.publicKey)
  have hguard : ComputableInPolyTime guard
      (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBool := by
    dsimp only [guard]
    fun_prop
  have hcore := isOraclePPTOn_voprfGuardedWindowDrawRun descDecoder outBits elemCap A Z draw {1}
    (encState := encVOMRedState) (secParam := OneMoreGapDHInput.secParam)
    (desc := OneMoreGapDHInput.groupParameters) (guard := guard)
    (step := voprfOMStep F outBits) ({} : VOMRedState) (extract := VOMRedState.solved) []
    houtBits helemCap hZ' hdraw (by fun_prop) (by fun_prop) hguard (by fun_prop)
    (isOraclePPTOn_voprfOMWordHandler F descDecoder outBits houtBits)
    (fun inp => VOMGrowthInv outBits inp.secParam)
    (fun _ _ => ⟨Nat.zero_le 0, (fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩) 64
    (fun inp Q => voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters Q)
    (computableInPolyTime_voprfRedBaseGrowth F outBits houtBits
      (by fun_prop) (by fun_prop) (by fun_prop))
    (fun inp k Q q st hg hk hinv _ oracle ext _ _ _ hx =>
      voprfOMStep_state_preserve F outBits inp hg k Q hk q st hinv oracle ext hx)
  have _ : ComputableInPolyTime
      (fun inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily => F.encode inp.groupParameters 0)
      (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBits :=
    computableInPolyTime_encode_zero F (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily =>
        guard inp && (inp.publicKey == F.encode inp.groupParameters 0))
      (encOneMoreGapDHInput F.toPrimeOrderGroupFamily) encBool := by fun_prop
  refine (IsOraclePPTOn.cond hcond F.isOraclePPTOn_oneMoreGapDHGuessZero hcore).of_eq fun inp => by
    dsimp only [voprfOMGapDHRedCut, voprfOMGapDHRed, voprfGuardedWindowDrawRun, guard]
    simp only [absorbAdversary_dummy]
    split_ifs <;> simp_all

/-- Sampled distinguishing-advantage step at `C = {1}` (toward `#8377` / `#11047`): under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH`, a directly assumed `(absorbAdversary {1} A Z).IsPPT`,
and `VOPRFElemBoundedAt` on the supports of `gen κ` and `draw κ`, `voprfReal` and
`(fvoprf, compSim voprfSim A)` have negligible sampled distinguishing advantage. Does not prove
`voprfSim.IsPPT`, `voprfReal.IsPPT`, or `Computational.EmulatesOn`. -/
theorem negligible_sampled_advantage_voprf_corruptClient_of_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hOM : F.OneMoreGapDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary {1} A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (helem : ∀ κ, ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary {1} A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A {1} Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) {1} Z)
            draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_voprfLowerWith F descDecoder gen outBits elemCap
    A Z draw {1} hgen hdraw houtBits helemCap hZ'
  have hnegRed := hOM _ (isOraclePPTOn_voprfOMGapDHRedCut F descDecoder outBits elemCap A Z draw
    houtBits helemCap hZ' hdraw)
  let err : ℕ → ℝ≥0 := fun κ =>
    (2 * Q κ : ℝ≥0) / 2 ^ κ +
      ((Q κ * (Q κ + 1) / 2 : ℕ) : ℝ≥0) *
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  have hnegErr : Negligible err :=
    negligible_voprf_honest_err hQpoly hOM.negligible_expected_inv_order
  have hle : ∀ κ, _ ≤ _ + err κ := fun κ =>
    advantage_voprf_sampled_corruptClient_le_oneMoreGapDH F descDecoder gen
      outBits elemCap A Z draw κ (Q κ) (helem κ) (fun d hd z hz => hQ κ d z hd hz)
  generalize err = e at hnegErr hle
  negligible using hle

end Cslib.Crypto.Protocols.UC.VOPRF

end
