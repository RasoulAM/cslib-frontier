/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.GapCDHReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.GapCDHPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnifiedRO
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Certificate for the `C = ∅` `UCVOPRF` Gap-CDH Reduction

Intermediate step toward `#8377` and `#11047`: reply-windowed `C = ∅` Gap-CDH reduction
`voprfGapCDHRedCut`, DDH query-budget bound, concrete sampled bound, unconditional uniform strict
oracle-PPT certificate (via file-private state encoding, word-handler PPT, and linear
encoded-state growth proofs), and the asymptotic `C = ∅` sampled distinguishing-advantage step under
`DecodablePrimeOrderGroupFamily.GapCDH`.

## Model boundary

* Only the reply-windowed reduction `voprfGapCDHRedCut` is certified `IsOraclePPTOn`.
* `voprfSim.IsPPT`, `voprfReal.IsPPT`, `Computational.Witness`, `Computational.EmulatesOn`, and
  `Computational.BoundedEmulation` are **not** proved here (`voprfSim` and `voprfReal` use exact
  non-dyadic `ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ`).
* Assuming `(absorbAdversary ∅ A Z).IsPPT` directly does not imply that `A` is PPT or
  `(compSim (voprfSim F outBits) A).IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfGapCDHRedCut`: reply-windowed `C = ∅` Gap-CDH reduction.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.isQueryBounded_voprfGapCDHRed`: `q`-query DDH oracle budget.
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_sampled_empty_le_gapCDH`: concrete sampled
  `C = ∅` bound against `voprfGapCDHRedCut` and the expected inverse group order.
* `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_voprfGapCDHRedCut`: unconditional uniform strict
  oracle-PPT certificate for `voprfGapCDHRedCut` (no `VOPRFElemBoundedAt` premise).
* `Cslib.Crypto.Protocols.UC.VOPRF.negligible_sampled_advantage_voprf_empty_of_gapCDH`: asymptotic
  `C = ∅` sampled distinguishing-advantage step under `DecodablePrimeOrderGroupFamily.GapCDH`.

Original formalization for this library's local pull-based programmable-RO UC model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open scoped ENNReal NNReal

/-! ### Reply-windowed wrapper, query bound, and sampled bound -/

/-- Reply-windowed `C = ∅` Gap-CDH reduction running `voprfGapCDHRed` through `voprfWindowProg` at
`voprfReplyCap F outBits elemCap`. Certified unconditionally strict oracle-PPT by
`isOraclePPTOn_voprfGapCDHRedCut`. -/
@[expose] noncomputable def voprfGapCDHRedCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) : F.GapCDHAdversary := fun inp =>
  voprfGapCDHRed F outBits (dummyAdversary 2 _ _)
    (fun κ z => voprfWindowProg F descDecoder
      (voprfReplyCap F outBits elemCap κ inp.groupParameters)
      (absorbAdversary ∅ A Z κ z))
    draw inp

/-! ### Query bound -/

private theorem isQueryBounded_voprfGapStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VGapRedState) :
    (voprfGapStep F outBits inp q st).IsQueryBounded 1 := by
  dsimp only [voprfGapStep]
  by_cases hsol : st.solution.isSome = true
  · rw [ite_eq_left hsol]
    exact OracleComp.IsCostBounded.pure _ 1
  · rw [ite_eq_right hsol]
    rcases q with ⟨i, x⟩ | (_ | (nq | (_ | roQ))) <;>
      try exact OracleComp.IsCostBounded.pure _ 1
    · dsimp only
      by_cases hi : i = 0
      · rw [ite_eq_left hi]
        cases x <;> try exact OracleComp.IsCostBounded.pure _ 1
        exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
      · rw [ite_eq_right hi]
        cases x <;> try exact OracleComp.IsCostBounded.pure _ 1
        cases st.pending <;> try exact OracleComp.IsCostBounded.pure _ 1
        exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
    · dsimp only
      cases nq <;> dsimp only <;> try exact OracleComp.IsCostBounded.pure _ 1
      · by_cases hpk : st.pkPublished = true
        · rw [ite_eq_left hpk]
          cases st.pending <;> dsimp only <;> try exact OracleComp.IsCostBounded.pure _ 1
          split_ifs <;> try exact OracleComp.IsCostBounded.pure _ 1
          exact ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
        · rw [ite_eq_right hpk]
          exact OracleComp.IsCostBounded.pure _ 1
      · by_cases hpk : st.pkPublished = true
        · rw [ite_eq_left hpk]
          cases st.pending <;> dsimp only <;> try exact OracleComp.IsCostBounded.pure _ 1
          split_ifs <;> try exact OracleComp.IsCostBounded.pure _ 1
          refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
          split_ifs
          · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
              OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
        · rw [ite_eq_right hpk]
          exact OracleComp.IsCostBounded.pure _ 1
    · refine OracleComp.IsCostBounded.bind_pure ?_
      cases roQ with
      | hashGroup _ _ | hashChal _ _ =>
        dsimp only [voprfGapROStep]
        split_ifs <;>
          exact ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 1
      | hashOut x w =>
        dsimp only [voprfGapROStep]
        cases st.h2.lookup (x, w) with
        | some _ => exact OracleComp.IsCostBounded.pure _ 1
        | none =>
          refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
          rw [← Nat.add_zero 1]
          exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query ((), _))).bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Each UC query handled by `voprfGapCDHRed` issues at most `1` DDH oracle call, so a
`q`-query-bounded absorbed execution yields a `q`-query `GapCDH` adversary. -/
theorem isQueryBounded_voprfGapCDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (inp : GapCDHInput F.toPrimeOrderGroupFamily) (q : ℕ)
    (hQ : ∀ z, (absorbAdversary ∅ A Z inp.secParam z).IsQueryBounded q) :
    (voprfGapCDHRed F outBits A Z draw inp).IsQueryBounded q := by
  unfold voprfGapCDHRed oprfRunInterpret
  dsimp only
  split_ifs <;> try exact OracleComp.IsCostBounded.pure _ q
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) => 1)
    (cost' := fun _ : Unit × List Bool => 1)
    (fun req st => isQueryBounded_voprfGapStep F outBits inp req st)
    (hQ z) ({} : VGapRedState)
  exact hrun.bind_pure

/-- Concrete sampled `C = ∅` UC distinguishing advantage bound directly against the
reply-windowed reduction `voprfGapCDHRedCut` and expected inverse group order. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_voprf_sampled_empty_le_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ q : ℕ)
    (helem : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      ((absorbAdversary ∅ A Z κ z).lowerWith (voprfExecWire F descDecoder)
        (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A ∅ Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) ∅ Z) draw κ) ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRedCut F descDecoder outBits elemCap A Z draw) κ) +
        ((2 * q : ℝ≥0) / 2 ^ κ +
          ((q * (q + 1) / 2 : ℕ) : ℝ≥0) *
            (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := by
  have hdraw_eq : F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRedCut F descDecoder outBits elemCap A Z draw) κ =
      (draw κ).eval.bind fun z => F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRedCut F descDecoder outBits elemCap A Z (fun _ => pure z)) κ := by
    simp only [DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    pmf_swap with d a b
    simp only [voprfGapCDHRedCut, voprfGapCDHRed, F.isElem_encode, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;>
      simp only [ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        pmf_norm, PMF.bind_const]
  rw [hdraw_eq]
  simp only [DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup]
  refine advantage_voprf_sampled_le_of_slice F descDecoder gen outBits elemCap A ∅ Z draw κ q
    _ _ _ helem hQ fun d _ z _ hqcut => ?_
  simpa only [DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup, voprfGapCDHRedCut,
    ProbComp.eval_pure, PMF.pure_bind] using
    succProbability_voprfBadGame_empty_le_gapCDH F (fun _ => pure d) outBits
      (dummyAdversary 2 _ _) _ κ z (F.prime_order d).pos
      (fun d' hd' => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd'
        exact hd' ▸ le_rfl) hqcut

/-! ### Strict oracle-PPT certificate and asymptotic `C = ∅` step -/

/-- Canonical binary encoding of `VGapRedState` (fields in declaration order, with `table` last so
clearing `pending` on `deliverToClient` pays for inserting the pending input into `table`). -/
private enc_structure encVGapRedState : VGapRedState where
  pkPublished : encBool,
  allowed : encNat,
  serverUsed : encNat,
  pending : (encOption (encProd encBits encNat)),
  resp : (encOption encVOPRFServerResp),
  ready : (encOption encNat),
  h1 : (encList (encProd encBits encNat)),
  h1Other : (encList (encProd (encProd encBits encBits) encBits)),
  hChal : encVHChalList,
  hChalOther : encVHChalOtherList,
  h2 : (encList (encProd (encProd encBits encBits) encNat)),
  solution : (encOption encBits),
  table : (encList (encProd encBits encNat))

/-- Uniform strict oracle-PPT certificate for the guarded `voprfGapStep` word handler. -/
private theorem isOraclePPTOn_voprfGapWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encGapCDHInput F.toPrimeOrderGroupFamily)
        (encFinite (voprfExecWire F descDecoder).Channel) encVGapRedState)
      (encProd encBits encVGapRedState)
      (fun ⟨inp, req, st⟩ =>
        voprfExecWordHandler F descDecoder
          (fun inp => F.isElem (inp.groupParameters, inp.leftPublic) &&
            F.isElem (inp.groupParameters, inp.rightPublic))
          (voprfGapStep F outBits) inp req st) := by
  classical
  have _ := @computableInPolyTime_powMod
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc},
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime (fun a => F.encode (d a) 0) enc encBits :=
    fun hd => computableInPolyTime_encode_zero F hd
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc},
      ComputableInPolyTime κ enc encUnary → ComputableInPolyTime d enc F.encDesc →
      IsPPTOn enc encNat (fun a => F.toPrimeOrderGroupFamily.sampleNonzeroExp (κ a) (d a)) :=
    fun hκ hd => F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hκ hd
  refine isOraclePPTOn_voprfExecWordHandler descDecoder (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · refine isOraclePPTOn_of_voprfInput_snd descDecoder ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp only [voprfGapStep, voprfDummyReply]
      simp only [↓reduceIte]
      realize_ppt
  · refine isOraclePPTOn_of_voprfInput_snd descDecoder ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp only [voprfGapStep, voprfDummyReply]
      simp only [Fin.reduceEq, ↓reduceIte]
      realize_ppt
  · dsimp only [voprfGapStep, voprfDummyReply]
    realize_ppt [voprfRealNetPort, WordPort.sum]
  · refine isOraclePPTOn_of_voprfNetQ_snd descDecoder ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp only [voprfGapStep, voprfDummyReply, allowVDeliverToServer, allowVDeliverToClient]
      try simp only [Finset.notMem_empty, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
      realize_ppt [voprfRealNetPort, WordPort.sum]
  · dsimp only [voprfGapStep, voprfDummyReply]
    realize_ppt [voprfRealNetPort, WordPort.sum]
  · dsimp only [voprfGapStep]
    refine IsOraclePPTOn.cond (by fun_prop) ?_ ?_
    · refine isOraclePPTOn_of_voprfROQuery_snd descDecoder ?_ ?_ ?_
      all_goals
        dsimp only [voprfDummyReply]
        realize_ppt [voprfRealNetPort, WordPort.sum]
    · refine IsOraclePPTOn.bind (Operation := Unit)
        (middle := encProd (voprfROPort F descDecoder).reply encVGapRedState)
        (output := encProd (voprfRealNetPort F descDecoder).reply encVGapRedState)
        (second := fun x : VOPRFROValue × VGapRedState =>
          pure (Sum.inr (Sum.inr (Sum.inr x.1)), x.2)) ?_
        (by realize_ppt [voprfRealNetPort, WordPort.sum])
      refine isOraclePPTOn_of_voprfROQuery_snd descDecoder ?_ ?_ ?_
      all_goals
        dsimp only [voprfGapROStep]
        realize_ppt

private theorem vGap_runWith_same {R ExtState : Type} {m g : ℕ}
    {oracle : Unit × List Bool → StateT ExtState PMF (List Bool)} {ext ext' : ExtState}
    {rep r : R} {st st' : VGapRedState}
    (hst : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ m)
    (h : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (pure (r, st)) ext).support) :
    (∀ x y, (x, y) ∈ st'.table → (encNat y).length ≤ m) ∧
      (encVGapRedState st').length ≤ (encVGapRedState st).length + g := by
  supp_cases h [runWith_norm]
  exact ⟨hst, Nat.le_add_right _ _⟩

/-- Every supported `voprfGapROStep` transition leaves `table` unchanged and grows
`encVGapRedState` by at most `64 * voprfROPayloadLen F roQ + voprfRedBaseGrowth ... 0`. -/
private theorem voprfGapROStep_state_preserve (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (inp : GapCDHInput F.toPrimeOrderGroupFamily) (roQ : VOPRFROQuery F)
    (st : VGapRedState) {ExtState : Type}
    (oracle : Unit × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {v : VOPRFROValue} {st' : VGapRedState} {ext' : ExtState}
    (hro : ((v, st'), ext') ∈
      (ProbOracleComp.runWith oracle (voprfGapROStep F outBits inp roQ st) ext).support) :
    st'.table = st.table ∧ (encVGapRedState st').length ≤
      (encVGapRedState st).length + (64 * voprfROPayloadLen F roQ +
        voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters 0) := by
  cases roQ with
  | hashGroup _ _ =>
    simp only [voprfGapROStep] at hro
    split_ifs at hro <;>
      supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hm, ⟨_, rfl⟩, rfl⟩
    · have _ := mem_support_ensureGapH1_len F hm
      exact ⟨rfl, by enc_len [encVGapRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
    · have hL := mem_support_stepH1OtherList_len hm
      dsimp only at hL
      exact ⟨rfl, by enc_len [encVGapRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
  | hashChal _ _ =>
    simp only [voprfGapROStep] at hro
    split_ifs at hro <;>
      supp_cases hro [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hm, ⟨_, rfl⟩, rfl⟩
    · have hL := mem_support_stepVHChalList_len hm
      dsimp only at hL
      exact ⟨rfl, by enc_len [encVGapRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
    · have hL := mem_support_stepVHChalOtherList_len hm
      dsimp only at hL
      exact ⟨rfl, by enc_len [encVGapRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩
  | hashOut x w =>
    simp only [voprfGapROStep] at hro
    cases hlu : st.h2.lookup (x, w) with
    | some _ =>
      supp_cases hro [hlu, runWith_norm]
      exact ⟨rfl, Nat.le_add_right _ _⟩
    | none =>
      supp_cases hro [hlu, runWith_norm, pmf_norm, Prod.mk.injEq] with
        ⟨⟨r, _⟩, hr, ⟨isDH, _⟩, -, _, hy, ⟨_, rfl⟩, rfl⟩
      have _ := mem_support_ensureGapH1_len F hr
      have _ := mem_support_dyadicSample_length outBits inp.secParam hy
      have _ : (encOption encBits (if isDH && F.isElem (inp.groupParameters, w) then
            some (F.smul (inp.groupParameters,
              powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2), w))
            else none)).length ≤ F.elemLenBound inp.groupParameters + 4 := by
        split_ifs with hcond
        · have _ := length_smul_le_elemLenBound_of_isElem F
            (a := powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2))
            ((Bool.and_eq_true _ _).mp hcond).2
          enc_len
        · enc_len
      exact ⟨rfl, by enc_len [encVGapRedState_apply, voprfROPayloadLen, voprfRedBaseGrowth]⟩

private theorem voprfGapStep_net_state_preserve (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (hr : F.isElem (inp.groupParameters, inp.rightPublic) = true)
    (nq : VOPRFNetQ) (st : VGapRedState) (hsol : st.solution.isSome ≠ true)
    (hst : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits inp.secParam)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {rep : VOPRFExecSpec F (.inr (.inr (.inl nq)))} {st' : VGapRedState} {ext' : ExtState}
    (hstep : ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle
      (voprfGapStep F outBits inp (.inr (.inr (.inl nq))) st) ext).support) :
    (∀ x' y', (x', y') ∈ st'.table → (encNat y').length ≤ outBits inp.secParam) ∧
      (encVGapRedState st').length ≤ (encVGapRedState st).length +
        (64 * voprfExecPayloadLen F (.inr (.inr (.inl nq))) +
          voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters 0) := by
  dsimp only [voprfGapStep] at hstep
  rw [ite_eq_right hsol] at hstep
  cases nq with
  | publishPK =>
    supp_cases hstep [runWith_norm, Prod.mk.injEq]
    exact ⟨hst, by enc_len [encVGapRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
  | deliverToServer _ =>
    dsimp only at hstep
    cases hpk : st.pkPublished <;> simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hstep
    · exact vGap_runWith_same hst hstep
    rcases hp : st.pending with _ | ⟨_, rSim⟩ <;> simp only [hp] at hstep
    · exact vGap_runWith_same hst hstep
    split_ifs at hstep with hall
    · supp_cases hstep [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hsim, ⟨_, rfl⟩, rfl⟩
      obtain ⟨_, _⟩ := mem_support_simDLEQProof_len hr (allowVDeliverToServer_honest hall).2
        (F.isElem_smul_of_isElem rSim hr) hsim
      have _ := length_smul_le_elemLenBound_of_isElem F (a := rSim) hr
      have _ := length_encNat_add_le st.serverUsed 1
      exact ⟨hst, by enc_len [encVGapRedState_apply, encVOPRFServerResp_apply,
        voprfExecPayloadLen, voprfRedBaseGrowth, hp]⟩
    · exact vGap_runWith_same hst hstep
  | deliverToClient resp =>
    dsimp only at hstep
    cases hpk : st.pkPublished <;> simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hstep
    · exact vGap_runWith_same hst hstep
    rcases hp : st.pending with _ | ⟨msg, rSim⟩ <;> simp only [hp] at hstep
    · exact vGap_runWith_same hst hstep
    split_ifs at hstep with hall
    · have _ := length_encDLEQTranscript_dleqVerifyTranscript_le F resp.proof hr
        (F.isElem_smul_of_isElem rSim (F.isElem_encode _ (F.generator _)))
        (allowVDeliverToClient_parts hall).2.2
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
        PMF.mem_support_bind_iff] at hstep
      rcases hstep with ⟨⟨_, _⟩, hc, hrest⟩
      have hcL := mem_support_stepVHChalList_len hc
      dsimp only at hcL hrest
      split_ifs at hrest
      · supp_cases hrest [runWith_norm, pmf_norm, Prod.mk.injEq] with
          ⟨⟨_, _⟩, htab, ⟨_, rfl⟩, rfl⟩
        obtain ⟨hy, htabInv, htabL⟩ := mem_support_stepTableList_len hst htab
        dsimp only at hy htabInv htabL
        have _ : 2 * msg.length ≤ (encOption (encProd encBits encNat) st.pending).length := by
          rw [hp]
          enc_len
        exact ⟨htabInv, by
          enc_len [encVGapRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
      · supp_cases hrest [runWith_norm, Prod.mk.injEq]
        exact ⟨hst, by
          enc_len [encVGapRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth, hp]⟩
    · exact vGap_runWith_same hst hstep
  | _ => exact vGap_runWith_same hst hstep

/-- Whenever `inp.rightPublic` is a valid group element, every supported `voprfGapStep` transition
preserves the `outBits inp.secParam` digest-length bound on `table` and grows `encVGapRedState` by
at most `64 * voprfExecPayloadLen F q + voprfRedBaseGrowth ... 0`. -/
private theorem voprfGapStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (hr : F.isElem (inp.groupParameters, inp.rightPublic) = true)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VGapRedState)
    (hst : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits inp.secParam)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    {rep : VOPRFExecSpec F q} {st' : VGapRedState} {ext' : ExtState}
    (hstep : ((rep, st'), ext') ∈
      (ProbOracleComp.runWith oracle (voprfGapStep F outBits inp q st) ext).support) :
    (∀ x' y', (x', y') ∈ st'.table → (encNat y').length ≤ outBits inp.secParam) ∧
      (encVGapRedState st').length ≤ (encVGapRedState st).length +
        (64 * voprfExecPayloadLen F q +
          voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters 0) := by
  by_cases hsol : st.solution.isSome = true
  · exact vGap_runWith_same hst (by simpa only [voprfGapStep, hsol, ↓reduceIte] using hstep)
  rcases q with ⟨i, xq⟩ | (_ | (nq | (_ | roQ)))
  · dsimp only [voprfGapStep] at hstep
    rw [ite_eq_right hsol] at hstep
    by_cases hi : i = 0
    · rw [ite_eq_left hi] at hstep
      cases xq <;> try exact vGap_runWith_same hst hstep
      · supp_cases hstep [runWith_norm, pmf_norm, Prod.mk.injEq] with
          ⟨⟨_, _⟩, hh1, ⟨_, _⟩, htab, ⟨_, rfl⟩, rfl⟩
        have _ := mem_support_ensureGapH1_len F hh1
        obtain ⟨_, htabInv, htabL⟩ := mem_support_stepTableList_len hst htab
        dsimp only at htabInv htabL
        exact ⟨htabInv, by enc_len [encVGapRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
      · supp_cases hstep [runWith_norm, Prod.mk.injEq]
        have _ := length_encNat_add_le st.allowed 1
        exact ⟨hst, by enc_len [encVGapRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth]⟩
    · rw [ite_eq_right hi] at hstep
      cases xq <;> try exact vGap_runWith_same hst hstep
      cases hp : st.pending <;> simp only [hp] at hstep <;> try exact vGap_runWith_same hst hstep
      supp_cases hstep [runWith_norm, pmf_norm, Prod.mk.injEq] with
        ⟨⟨_, _⟩, hh1, _, hrSim, ⟨_, rfl⟩, rfl⟩
      have _ := mem_support_ensureGapH1_len F hh1
      have _ := length_encNat_mono (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp
        inp.secParam inp.groupParameters hrSim).2.le
      exact ⟨hst, by enc_len [encVGapRedState_apply, voprfExecPayloadLen, voprfRedBaseGrowth, hp]⟩
  · exact vGap_runWith_same hst (by simpa only [voprfGapStep, ite_eq_right hsol] using hstep)
  · exact voprfGapStep_net_state_preserve F outBits inp hr nq st hsol hst oracle ext hstep
  · exact vGap_runWith_same hst (by simpa only [voprfGapStep, ite_eq_right hsol] using hstep)
  · supp_cases hstep [voprfGapStep, ite_eq_right hsol, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, Prod.mk.injEq] with ⟨⟨⟨_, _⟩, _⟩, hro, ⟨_, rfl⟩, rfl⟩
    obtain ⟨htab, hlen⟩ := voprfGapROStep_state_preserve F outBits inp roQ st oracle ext hro
    exact ⟨htab ▸ hst, hlen⟩

/-- Unconditional uniform strict oracle-PPT efficiency certificate for the reply-windowed reduction
`voprfGapCDHRedCut` (no `VOPRFElemBoundedAt` premise). -/
theorem isOraclePPTOn_voprfGapCDHRedCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary ∅ A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (voprfGapCDHRedCut F descDecoder outBits elemCap A Z draw) := by
  let guard (inp : GapCDHInput F.toPrimeOrderGroupFamily) : Bool :=
    F.isElem (inp.groupParameters, inp.leftPublic) &&
      F.isElem (inp.groupParameters, inp.rightPublic)
  have hguard : ComputableInPolyTime guard (encGapCDHInput F.toPrimeOrderGroupFamily) encBool := by
    dsimp only [guard]
    fun_prop
  have hcore := isOraclePPTOn_voprfGuardedWindowDrawRun descDecoder outBits elemCap A Z draw ∅
    (encState := encVGapRedState) (secParam := GapCDHInput.secParam)
    (desc := GapCDHInput.groupParameters) (guard := guard)
    (step := voprfGapStep F outBits) ({} : VGapRedState) (extract := fun st => st.solution.getD [])
    ([] : List Bool) houtBits helemCap hZ' hdraw (by fun_prop) (by fun_prop) hguard (by fun_prop)
    (isOraclePPTOn_voprfGapWordHandler F descDecoder outBits houtBits)
    (fun inp _ st => ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits inp.secParam)
    (fun _ _ _ _ h => nomatch h) 64
    (fun inp _ => voprfRedBaseGrowth F outBits inp.secParam inp.groupParameters 0)
    (computableInPolyTime_voprfRedBaseGrowth F outBits houtBits
      (by fun_prop) (by fun_prop) (.const 0))
    (fun inp _ _ q st hg _ hst _ oracle ext _ _ _ hx =>
      voprfGapStep_state_preserve F outBits inp ((Bool.and_eq_true _ _).mp hg).2 q st hst
        oracle ext hx)
  have hzero : ComputableInPolyTime
      (fun inp : GapCDHInput F.toPrimeOrderGroupFamily => F.encode inp.groupParameters 0)
      (encGapCDHInput F.toPrimeOrderGroupFamily) encBits :=
    computableInPolyTime_encode_zero F (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun inp : GapCDHInput F.toPrimeOrderGroupFamily =>
        guard inp && (inp.leftPublic == F.encode inp.groupParameters 0 ||
          inp.rightPublic == F.encode inp.groupParameters 0))
      (encGapCDHInput F.toPrimeOrderGroupFamily) encBool := by fun_prop
  refine (IsOraclePPTOn.cond hcond
    (hzero.isOraclePPTOn (Operation := Unit)) hcore).of_eq fun inp => by
    dsimp only [voprfGapCDHRedCut, voprfGapCDHRed, voprfGuardedWindowDrawRun, guard]
    simp only [absorbAdversary_dummy]
    split_ifs <;> simp_all

/-- Sampled distinguishing-advantage step at `C = ∅` (toward `#8377` / `#11047`): under
`DecodablePrimeOrderGroupFamily.GapCDH`, a directly assumed `(absorbAdversary ∅ A Z).IsPPT`, and
`VOPRFElemBoundedAt` on the supports of `gen κ` and `draw κ`, `voprfReal` and
`(fvoprf, compSim voprfSim A)` have negligible sampled distinguishing advantage. Does not prove
`voprfSim.IsPPT`, `voprfReal.IsPPT`, or `Computational.EmulatesOn`. -/
theorem negligible_sampled_advantage_voprf_empty_of_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hgap : F.GapCDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary ∅ A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (helem : ∀ κ, ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A ∅ Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) ∅ Z) draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_voprfLowerWith F descDecoder gen outBits elemCap
    A Z draw ∅ hgen hdraw houtBits helemCap hZ'
  have hnegRed := hgap _ (isOraclePPTOn_voprfGapCDHRedCut F descDecoder outBits elemCap A Z draw
    houtBits helemCap hZ' hdraw)
  let err : ℕ → ℝ≥0 := fun κ =>
    (2 * Q κ : ℝ≥0) / 2 ^ κ +
      ((Q κ * (Q κ + 1) / 2 : ℕ) : ℝ≥0) *
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  have hnegErr : Negligible err :=
    negligible_voprf_honest_err hQpoly hgap.cdh.negligible_expected_inv_order
  have hle : ∀ κ, _ ≤ _ + err κ := fun κ =>
    advantage_voprf_sampled_empty_le_gapCDH F descDecoder gen outBits elemCap
      A Z draw κ (Q κ) (helem κ) (fun d hd z hz => hQ κ d z hd hz)
  generalize err = e at hnegErr hle
  negligible using hle

end Cslib.Crypto.Protocols.UC.VOPRF

end
