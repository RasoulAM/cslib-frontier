/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveDummy
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSync
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Tactic.SuppCases

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: realization against `fsmtGroupAdaptive`

Original results in this library's model (not cited theorems), completing the simulator-to-hybrid
step left open in `UCAdaptiveOTPChannel.ErasingSim` and chaining it with the DDH hybrid hop of
`UCAdaptiveOTPChannel.ErasingDDH` and `UCAdaptiveOTPChannel.ErasingPPT` (#8377, #10559, #11047).

First we prove post-sync `bhSimBody` (`.inr`) step specifications against `bhPlainHandle` on
`bhSimReconstruct`, covering corrupt-party forwarding, adaptive corruptions (including lazy `c - m`
receiver-key equivocation and post-delivery disclosure), and all `BHNetQ` slots (including
pre-`live` corrupt-sender message overwrite). Combining these with the synchronization kernel and
honest-party steps of `UCAdaptiveOTPChannel.ErasingSync` via `Machine.eval_run_eq_of_kernel` gives
exact `0`-error equality between `bhMidPlainMachine` and `(fsmtGroupAdaptive, bhOTPSim)` across all
adaptive corruption trajectories. Chaining with `eval_bhMid_true_eq_plain`,
`advantage_bhReal_bhMid_true_le_ddh`, `advantage_bhReal_bhMid_true_sampled_le_ddh`, and
`close_bhReal_bhMid_true_of_ddh` yields concrete zero-slack DDH bounds and asymptotic
`Computational.Close` for both `adaptiveDummyAdversary` and strict-PPT adversaries via
`compAdaptiveSim`.

## Model boundary and remaining gaps

* **Local pull-only snapshot adaptive UC port model (#6043, #8377, #11047):** single-session, fixed
  two-party, pull-only, snapshot-corruption model of `UC.Adaptive` with `PartyMemory.erasing`
  (following [BeaverHaber1992]), not Canetti's ITM UC model [Canetti2020] and not write-once
  non-erasing storage (where `UCAdaptiveOTPChannel.Separation` proves unconditional impossibility).
* **Fixed group family and schedule:** `F : DecodablePrimeOrderGroupFamily` and deterministic
  `d : ℕ → F.Desc` are fixed; `fsmtGroupAdaptive` lets a sender corrupted before `live` and
  `delivered` overwrite the pending message, with no liveness guarantee (see
  `eval_adaptiveExec_bhOTP_honest_complete` and `eval_adaptiveExec_fsmt_bhOTPSim_honest_complete`).
* **Call-bounded vs. strict-PPT scope:** `AdaptiveEmulatesDummyWithin` and `AdaptiveEmulatesWithin`
  quantify over computationally unbounded call-bounded environments, so they are proved with error
  `0` for the non-local random-key hybrid `bhMidPlainProtocol` (whose honest sender step jointly
  overwrites `recvKey`), not as negligible-error bounds for `bhOTPChannel` (an unbounded environment
  can solve discrete log, and `8`-call `bhZeroPadEnv` gets `(q - 1) / q ^ 2` against `bhOTPSim`).
  `close_bhOTPChannel_fsmt_of_ddh` and `close_bhOTPChannel_fsmt_compAdaptiveSim_of_ddh` quantify
  over uniform strict oracle-PPT environments and uniform strict-PPT auxiliary-input samplers (not
  non-uniform advice).
* **Simulator and protocol efficiency (#8377):** `bhOTPSim` is call-bounded at `Polynomial.C 9`
  (`bhOTPSim_polyBounded`). Strict-PPT certificates for `bhOTPChannel` and `bhOTPSim` (which draw
  exact `ProbComp.unifFin (F.order (d κ) - 1)`) and an adaptive `Computational.EmulatesOn` packaging
  remain open under #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhMidPlainProtocol`: idealized random-key erasing hybrid
  `AdaptiveProtocol` packaging `bhMidPlainMachine` (not `bhOTPChannel`).

## Main results

* `Cslib.Crypto.Protocols.UC.close_bhOTPChannel_fsmt_of_ddh`,
  `Cslib.Crypto.Protocols.UC.close_bhOTPChannel_fsmt_compAdaptiveSim_of_ddh`: asymptotic
  `Computational.Close` under `PrimeOrderGroupFamily.DDH` (dummy and strict-PPT adversaries via
  `compAdaptiveSim` under `Computational.ReplyCapOn`).
* `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannel_fsmt_sampled_le_ddh`,
  `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannel_fsmt_le_ddh`,
  `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannel_fsmt_compAdaptiveSim_le_ddh`: concrete
  zero-slack DDH reduction bounds.
* `Cslib.Crypto.Protocols.UC.eval_bhMidPlain_eq_fsmt_bhOTPSim`,
  `Cslib.Crypto.Protocols.UC.eval_bhMid_true_eq_fsmt_bhOTPSim`: exact `0`-error simulation of
  `bhMidPlainMachine` and `bhMidMachine` (`true`).
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhMidPlainProtocol_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.bhMidPlainProtocol_adaptiveEmulatesDummyWithin`,
  `Cslib.Crypto.Protocols.UC.bhMidPlainProtocol_adaptiveEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.bhMidPlainProtocol_adaptiveEmulates`: unconditional `0`-error
  call-bounded adaptive emulation for the random-key hybrid `bhMidPlainProtocol`.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhOTPChannel_eq_fsmt_of_nonempty`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannel_fsmt_indistinguishableWithin_of_nonempty`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_fsmt_advantage_eq`: unconditional `0`-error agreement on
  nonempty initial corruption sets and exact `(q - 1) / q ^ 2` zero-padding boundary at `C₀ = ∅`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, DDH).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 4.3, 7.1.1, and 7.2 (adaptive UC context; not equivalent to this pull-only port model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Machine (closeEval closeEval_pure closeEval_bind closeEval_sample)
open scoped NNReal

attribute [local simp] bhEvalFsmtNet_pure bhEvalFsmtNet_bind bhEvalFsmtNet_map
  bhEvalFsmtNet_backdoor bhEvalFsmtNet_party_mem bhEvalFsmtNet_corrupt_notMem
  bhEvalFsmtNet_recvDerive closeEval_bhRecvDerive

/-! ### Post-sync adversary-port (`bhSimBody`) specifications -/

private def BHSimBodySpec (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C₀ : Finset (Fin 2)) (q : AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHSimState) (rs : BHFsmtRS F d κ) : Prop :=
  let res := bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) q st) rs
  closeEval (bhPlainHandle F (d κ) (.inr q) (bhSimReconstruct F (d κ) st rs.inner.smt.msg)) =
      res.map (fun x => match x with
        | ((r, st'), rs') => (r, bhSimReconstruct F (d κ) st' rs'.inner.smt.msg)) ∧
    ∀ r st' rs', ((r, st'), rs') ∈ res.support → BHIdealSynced F d κ st' rs'

private theorem BHSimBodySpec.of_pure {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C₀ : Finset (Fin 2)} {q : AdaptiveNetQ 2 SmtInput BHNetQ}
    {st st' : BHSimState} {rs rs' : BHFsmtRS F d κ} {r : AdaptiveNetR (List Bool) BHNetR BHView}
    (h2 : bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) q st) rs = PMF.pure ((r, st'), rs'))
    (h1 : closeEval (bhPlainHandle F (d κ) (.inr q)
        (bhSimReconstruct F (d κ) st rs.inner.smt.msg)) =
      PMF.pure (r, bhSimReconstruct F (d κ) st' rs'.inner.smt.msg))
    (h3 : BHIdealSynced F d κ st' rs') : BHSimBodySpec F d κ C₀ q st rs := by
  refine ⟨by rw [h1, h2, PMF.pure_map], fun _ _ _ hm => ?_⟩
  simp only [h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
  exact h3

private theorem BHSimBodySpec.of_sample {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C₀ : Finset (Fin 2)} {q : AdaptiveNetQ 2 SmtInput BHNetQ}
    {st : BHSimState} {st' : ℕ → BHSimState} {rs : BHFsmtRS F d κ}
    {r : AdaptiveNetR (List Bool) BHNetR BHView}
    (h2 : bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) q st) rs =
      (bhUnifExp F (d κ)).map fun n => ((r, st' n), rs))
    (h1 : closeEval (bhPlainHandle F (d κ) (.inr q)
        (bhSimReconstruct F (d κ) st rs.inner.smt.msg)) =
      (bhUnifExp F (d κ)).map fun n => (r, bhSimReconstruct F (d κ) (st' n) rs.inner.smt.msg))
    (h3 : ∀ n, BHIdealSynced F d κ (st' n) rs) : BHSimBodySpec F d κ C₀ q st rs := by
  refine ⟨by simp [h1, h2, PMF.map_comp, Function.comp_def], fun _ _ _ hm => ?_⟩
  simp only [h2, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨n, -, ⟨rfl, rfl⟩, rfl⟩
  exact h3 n

section Body

variable {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ} {C₀ : Finset (Fin 2)}

private theorem body_party0 (x : SmtInput) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hS : BHIdealSynced F d κ st rs) (h0 : (0 : Fin 2) ∈ st.bh.corrupted) :
    BHSimBodySpec F d κ C₀ (.party 0 x) st rs := by
  cases hs : st.bh.senderSent with
  | true =>
    exact .of_pure (r := .party none) (by cases x <;> simp [bhSimBody, bhFinishSender, h0, hs])
      (by cases x <;> simp [bhPlainHandle, bhSenderStep, bhFinishSender, bhSimReconstruct, h0, hs])
      hS
  | false =>
    obtain ⟨⟨hcor, hsc, hinv⟩, hsy⟩ := hS
    obtain ⟨hl, hd⟩ := hinv.flags_unsent hs
    have hrecOf (u : BHState) (hu : (0 : Fin 2) ∈ u.corrupted) :
        bhSimReconstruct F (d κ) { st with bh := u } rs.inner.smt.msg = u := by
      ext <;> simp [bhSimReconstruct, hu, hl, hd]
    have hfin (t : BHState) (hIt : BHSimInv F (d κ) κ { st with bh := t } rs.inner.smt)
        (hct : t.corrupted = st.bh.corrupted) (hr : t.recvActive = st.bh.recvActive)
        (hpB : t.pubB = st.bh.pubB) (hdA : t.deliveredA = st.bh.deliveredA) :
        bhSimReconstruct F (d κ) { st with bh := bhFinishSender F (d κ) t } rs.inner.smt.msg =
            bhFinishSender F (d κ) t ∧
          BHIdealSynced F d κ { st with bh := bhFinishSender F (d κ) t } rs := by
      have h0t : (0 : Fin 2) ∈ t.corrupted := hct.symm ▸ h0
      have hsp : bhFinishSender F (d κ) t = t ∨ ∃ c, bhFinishSender F (d κ) t =
          { t with senderExp := none, pendingMsg := none, senderSent := true, pubC := some c } := by
        dsimp only [bhFinishSender]
        split_ifs <;> try exact Or.inl rfl
        rcases t.senderExp with _ | _ <;> rcases t.pendingMsg with _ | wM <;>
          rcases t.deliveredB with _ | wB <;> try exact Or.inl rfl
        cases h1 : F.decode (d κ) wM <;> cases h2 : F.decode (d κ) wB <;> simp [h1, h2]
      rcases hsp with heq | ⟨_, heq⟩ <;> rw [heq] <;>
        refine ⟨hrecOf _ h0t, ⟨⟨hcor.trans hct.symm, by rw [hsc, hct], ?_⟩,
          ⟨fun h => absurd h0t h, by simpa only [hct, hr, hpB, hdA] using hsy.recv,
            fun h => absurd h0t h⟩⟩⟩
      · exact hIt
      · cases hIt
        constructor <;> simp_all
    obtain ⟨hfr0, hS0⟩ := hfin st.bh hinv rfl rfl rfl rfl
    have hrec := hrecOf st.bh h0
    cases x with
    | recv =>
      exact .of_pure (r := .party none) (by simp [bhSimBody, h0])
        (by simp [bhPlainHandle, bhSenderStep, hrec, h0, hfr0]) hS0
    | send w =>
      by_cases hc : (st.bh.pendingMsg.isNone && !st.bh.senderSent && F.isElem (d κ, w)) = true
      · let ta (a : ℕ) : BHState := { bhInitSender F (d κ) st.bh a with pendingMsg := some w }
        have hta (a : ℕ) := hfin (ta a) (by
          cases hinv.initSender (fun h => absurd h0 h) a
          constructor <;> simp_all [ta]) rfl rfl rfl rfl
        refine .of_sample (r := .party none)
          (st' := fun a => { st with bh := bhFinishSender F (d κ) (ta a) }) ?_ ?_ fun a => (hta a).2
        · simp only [bhSimBody, h0, ite_eq_left hc, ↓reduceIte]
          exact bhEvalFsmtNet_sample_pure _ _ rs
        · simp only [bhPlainHandle, hrec, h0, ite_eq_left hc, ↓reduceIte, bhSenderStep,
            closeEval_bind, closeEval_sample, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
          exact PMF.bind_congr_on_support _ _ _ fun a _ =>
            congrArg PMF.pure (Prod.ext rfl (hta a).1.symm)
      · exact .of_pure (r := .party none)
          (by simp only [bhSimBody, h0, ite_eq_right hc, ↓reduceIte, bhEvalFsmtNet_pure])
          (by simp only [bhPlainHandle, bhSenderStep, hrec, h0, ite_eq_right hc, ↓reduceIte,
            closeEval_bind, closeEval_pure, PMF.pure_bind, hfr0]) hS0

private theorem body_party1 (x : SmtInput) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hS : BHIdealSynced F d κ st rs) (h1 : (1 : Fin 2) ∈ st.bh.corrupted) :
    BHSimBodySpec F d κ C₀ (.party 1 x) st rs := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨⟨hcor, hsc, hinv⟩, hsy⟩ := hS
  obtain ⟨hl, hd⟩ := hinv.flags_mem1 h1
  let s₁ := { st.bh with recvActive := true }
  have hI₁ := hinv.setRecvAct (fun h => absurd h1 h)
  have hS₁ : BHIdealSynced F d κ { st with bh := s₁ } rs :=
    ⟨⟨hcor, hsc, hI₁⟩, ⟨hsy.sender, fun h => absurd h1 h, hsy.deliver⟩⟩
  have hpl : closeEval (bhPlainHandle F (d κ) (.inr (.party 1 x))
      (bhSimReconstruct F (d κ) st rs.inner.smt.msg)) =
      (closeEval (bhRecvStep F (d κ) (bhSimReconstruct F (d κ) st rs.inner.smt.msg))).map
        fun p => (.party p.1, p.2) := by
    simp only [bhPlainHandle, bhSimReconstruct, h1, h10, ↓reduceIte, closeEval_bind, closeEval_pure]
    rfl
  cases hB : st.bh.pubB.isNone
  · exact .of_pure (r := .party st.bh.delivered) (by simp [bhSimBody, h1, h10, hB, s₁])
      (by simp [hpl, closeEval_bhRecvStep_rec _ hl, hB, hd, s₁]) hS₁
  · cases hdA : st.bh.deliveredA.bind (F.decode (d κ)) with
    | none =>
      exact .of_pure (r := .party st.bh.delivered) (by simp [bhSimBody, h1, h10, hB, hdA, s₁])
        (by simp [hpl, closeEval_bhRecvStep_rec _ hl, hB, hdA, hd, s₁]) hS₁
    | some aElem =>
      exact .of_sample (r := .party st.bh.delivered)
        (st' := fun b => { st with bh := bhDeriveState F (d κ) aElem s₁ b })
        (by simp [bhSimBody, h1, h10, hB, hdA, PMF.map_comp, Function.comp_def, s₁])
        (by simp [hpl, closeEval_bhRecvStep_rec _ hl, hB, hdA, hd, PMF.map_comp,
          Function.comp_def, s₁])
        fun b => ⟨⟨hcor, hsc, hI₁.derive hB (fun _ => rfl) aElem b⟩,
          ⟨hsy.sender, fun h => absurd h1 h, hsy.deliver⟩⟩

private theorem body_corrupt1 {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hS : BHIdealSynced F d κ st rs) (h1 : (1 : Fin 2) ∉ st.bh.corrupted) :
    BHSimBodySpec F d κ C₀ (.corrupt 1) st rs := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := h10.symm
  obtain ⟨⟨hcor, hsc, hinv⟩, hsy⟩ := hS
  have h1r : (1 : Fin 2) ∉ rs.corrupted := hcor.symm ▸ h1
  have hmk (rk del : Option (List Bool)) (fdel fra : Bool)
      (hfd : fdel = true → rs.inner.smt.live = true) (tr : Fin 2 → List (Option (List Bool))) :
      BHIdealSynced F d κ
        { bh := { st.bh with corrupted := insert 1 st.bh.corrupted, recvKey := rk,
                             delivered := del }, lazyRecvKey := false, simDelivered := false }
        { inner := { rs.inner with smt := { rs.inner.smt with delivered := fdel,
                                                              receiverActive := fra } }
          corrupted := insert 1 rs.corrupted, trace := tr } := by
    refine ⟨⟨congrArg (insert 1) hcor, by simp [hsc, h01], ?_⟩,
      ⟨fun h0 hm => hsy.sender (fun h => h0 (Finset.mem_insert_of_mem h)) hm,
       fun h => absurd (Finset.mem_insert_self _ _) h,
       fun h0 hl => hsy.deliver (fun h => h0 (Finset.mem_insert_of_mem h)) hl⟩⟩
    cases hinv
    constructor <;> simp_all
  cases hlz : st.lazyRecvKey with
  | true =>
    obtain ⟨-, hsd, hlv, -⟩ := hinv.lazy_spec hlz
    apply BHSimBodySpec.of_pure
    · simp only [bhSimBody, h1, ↓reduceIte, bhEvalFsmtNet_bind,
        bhEvalFsmtNet_corrupt_notMem 1 rs h1r, PMF.pure_bind, h10, hlz, bhEvalFsmtNet_backdoor,
        AdaptiveSmtState.backdoor, SmtState.backdoor, hlv, AdaptiveProtocol.recordSnapshot,
        bhEvalFsmtNet_party_mem, Finset.mem_insert_self, AdaptiveSmtState.input, fsmtPartyOutOf,
        bhEvalFsmtNet_pure]
      rfl
    · cases hc : st.bh.pubC.bind (F.decode (d κ)) <;>
        cases hm : rs.inner.smt.msg.bind (F.decode (d κ)) <;>
        simp [bhPlainHandle, bhSimReconstruct, bhViewOf, h1, h10, h01, hlz, hsd, hc, hm]
    · simp only [hsd]
      have hres (rk tr) := hmk rk st.bh.delivered true true (fun _ => hlv) tr
      simp only [hlv] at hres
      exact hres _ _
  | false =>
    cases hsd : st.simDelivered with
    | true =>
      obtain ⟨-, -, hfd, -⟩ := hinv.simDel_spec hsd
      apply BHSimBodySpec.of_pure
      · simp only [bhSimBody, h1, h10, hlz, hsd, Bool.false_eq_true, ↓reduceIte,
          bhEvalFsmtNet_bind, bhEvalFsmtNet_corrupt_notMem 1 rs h1r, PMF.pure_bind,
          fsmtCorruptMsgOf, fsmtGroupReveal, hfd, bhEvalFsmtNet_pure]
        rfl
      · simp [bhPlainHandle, bhSimReconstruct, bhViewOf, h1, h10, h01, hlz, hsd]
      · exact hmk st.bh.recvKey rs.inner.smt.msg _ _ hinv.delImpLive rs.trace
    | false =>
      apply BHSimBodySpec.of_pure
      · simp only [bhSimBody, h1, h10, hlz, hsd, Bool.false_eq_true, ↓reduceIte,
          bhEvalFsmtNet_bind, bhEvalFsmtNet_corrupt_notMem 1 rs h1r, PMF.pure_bind,
          bhEvalFsmtNet_pure]
        rfl
      · simp [bhPlainHandle, bhSimReconstruct, bhViewOf, h1, h10, h01, hlz, hsd]
      · exact hmk st.bh.recvKey st.bh.delivered _ _ hinv.delImpLive rs.trace

private theorem body_deliverC_plain (w : List Bool) {bh : BHState} {rs : BHFsmtRS F d κ}
    (hS : BHIdealSynced F d κ { bh := bh } rs) :
    BHSimBodySpec F d κ C₀ (.net (.deliverC w)) { bh := bh } rs := by
  have hnoop (hEq : bhDeliverC F (d κ) w bh = bh)
      (hEqR : bhDeliverC F (d κ) w (bhSimReconstruct F (d κ) { bh := bh } rs.inner.smt.msg) =
        bhSimReconstruct F (d κ) { bh := bh } rs.inner.smt.msg) :
      BHSimBodySpec F d κ C₀ (.net (.deliverC w)) { bh := bh } rs :=
    .of_pure (r := .net .ack)
      (by cases hdn : bh.delivered <;> by_cases h1 : (1 : Fin 2) ∉ bh.corrupted <;>
        simp [bhSimBody, bhSimDeliverC, hEq, hdn, h1])
      (by simp [bhPlainHandle, bhNetStep, hEqR]) hS
  by_cases hg : bh.delivered = none ∧
      (bh.pubC = some w ∨ bh.pubC = none ∧ (0 : Fin 2) ∈ bh.corrupted)
  · obtain ⟨hdn, hsrc⟩ := hg
    rcases hrk : bh.recvKey.bind (F.decode (d κ)) with _ | kElem
    · exact hnoop (by simp [bhDeliverC, hdn, hsrc, hrk])
        (by simp [bhDeliverC, bhSimReconstruct, hdn, hsrc, hrk])
    · rcases hdw : F.decode (d κ) w with _ | cElem
      · exact hnoop (by simp [bhDeliverC, hdn, hsrc, hrk, hdw])
          (by simp [bhDeliverC, bhSimReconstruct, hdn, hsrc, hrk, hdw])
      · obtain ⟨⟨hcor, hsc0, hinv⟩, hsy⟩ := hS
        by_cases h1 : (1 : Fin 2) ∉ bh.corrupted
        · obtain ⟨hlk0, hlk1⟩ := hinv.h1_lock h1 rfl rfl hdn
          have h0 : (0 : Fin 2) ∈ bh.corrupted := by
            by_contra h0n
            have hpC := hinv.pubC_iff
            rcases hsrc with h | ⟨-, h⟩ <;> simp_all
          have hsrc' : bh.pubC = some w ∨ bh.pubC = none := hsrc.imp_right And.left
          have h0r : (0 : Fin 2) ∈ rs.corrupted := hcor.symm ▸ h0
          have hsc : rs.inner.senderCorrupt = true := by simp [hsc0, h0]
          have hlv0 : rs.inner.smt.live = false := hlk1 h0
          have hfd0 := Bool.eq_false_iff.mpr fun h => by simpa [hlv0] using hinv.delImpLive h
          apply BHSimBodySpec.of_pure
          · simp only [bhSimBody, bhSimDeliverC, bhDeliverC, hdn, hrk, hdw, h1, h0,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_none,
              Option.isNone_iff_eq_none, and_true, true_and, hsrc', not_false_eq_true,
              Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_bind, bhEvalFsmtNet_party_mem, h0r,
              PMF.pure_bind, AdaptiveSmtState.input, hsc, hlv0, hfd0, Bool.not_false, Bool.or_true,
              hinv.secParam, F.isElem_encode, Option.isSome_some, Bool.and_true,
              AdaptiveProtocol.recordSnapshot, bhEvalFsmtNet_backdoor, AdaptiveSmtState.backdoor,
              SmtState.backdoor, bhEvalFsmtNet_pure]
            rfl
          · simp [bhPlainHandle, bhNetStep, bhDeliverC, bhSimReconstruct, hdn, hsrc', hrk, hdw, h0]
          · refine ⟨⟨hcor, by simp [h0], ?_⟩, ⟨fun h => absurd h0 h, ?_, fun h => absurd h0 h⟩⟩
            · cases hinv
              cases rs.inner.smt.armed <;> constructor <;> simp_all [F.isElem_encode]
            · cases rs.inner.smt.armed <;> exact hsy.recv
        · apply BHSimBodySpec.of_pure
          · simp only [bhSimBody, bhSimDeliverC, bhDeliverC, hdn, hrk, hdw, h1, Bool.and_eq_true,
              Bool.or_eq_true, decide_eq_true_eq, Option.isNone_none, Option.isNone_iff_eq_none,
              hsrc, and_self, and_false, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure]
            rfl
          · simp [bhPlainHandle, bhNetStep, bhDeliverC, bhSimReconstruct, hdn, hsrc, hrk, hdw]
          · refine ⟨⟨hcor, hsc0, ?_⟩, ⟨hsy.sender, hsy.recv, hsy.deliver⟩⟩
            cases hinv
            constructor <;> simp_all
  · exact hnoop (by simp [bhDeliverC, hg]) (by simp [bhDeliverC, bhSimReconstruct, hg])

variable (F d κ C₀)

private theorem bhSimBody_spec_party (i : Fin 2) (x : SmtInput) (st : BHSimState)
    (rs : BHFsmtRS F d κ)
    (hS : BHIdealSynced F d κ st rs) : BHSimBodySpec F d κ C₀ (.party i x) st rs := by
  by_cases hi : i ∈ st.bh.corrupted
  · fin_cases i
    · exact body_party0 x hS hi
    · exact body_party1 x hS hi
  · exact .of_pure (r := .party none) (by simp [bhSimBody, hi])
      (by simp [bhPlainHandle, bhSimReconstruct, hi]) hS

private theorem bhSimBody_spec_corrupt (i : Fin 2) (st : BHSimState) (rs : BHFsmtRS F d κ)
    (hS : BHIdealSynced F d κ st rs) : BHSimBodySpec F d κ C₀ (.corrupt i) st rs := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  by_cases hi : i ∈ st.bh.corrupted
  · refine .of_pure (r := .corrupt (some { current := bhViewOf i st.bh, history := none }))
      (by simp [bhSimBody, hi]) ?_ hS
    rcases hi01 with rfl | rfl
    · simp [bhPlainHandle, bhSimReconstruct, bhViewOf, hi]
    · obtain ⟨⟨-, -, hinv⟩, -⟩ := hS
      obtain ⟨hl, hd⟩ := hinv.flags_mem1 hi
      simp [bhPlainHandle, bhSimReconstruct, bhViewOf, hi, h10, hl, hd]
  · rcases hi01 with rfl | rfl
    · obtain ⟨⟨hcor, -, hinv⟩, hsy⟩ := hS
      have h0r : (0 : Fin 2) ∉ rs.corrupted := hcor.symm ▸ hi
      apply BHSimBodySpec.of_pure
      · simp only [bhSimBody, hi, ↓reduceIte, bhEvalFsmtNet_bind,
          bhEvalFsmtNet_corrupt_notMem 0 rs h0r, PMF.pure_bind, fsmtCorruptMsgOf, fsmtGroupReveal,
          bhEvalFsmtNet_pure]
        rfl
      · cases hs : st.bh.senderSent <;> simp [bhPlainHandle, bhSimReconstruct, bhViewOf, hi, hs]
      · have hlock (h1 : (1 : Fin 2) ∉ st.bh.corrupted) (hl : st.lazyRecvKey = false)
            (hd : st.simDelivered = false) (hdn : st.bh.delivered = none) :
            rs.inner.smt.live = false := Bool.eq_false_iff.mpr fun hlv => by
          simpa [hsy.deliver hi hlv] using (hinv.h1_lock h1 hl hd hdn).1 hi
        have hrec := hsy.recv
        cases hinv
        cases hs : st.bh.senderSent <;>
          refine ⟨⟨by simp [hcor], by simp, by constructor <;> simp_all⟩,
            ⟨by simp, fun h1 hra => by simp_all, by simp⟩⟩
    · exact body_corrupt1 hS hi

private theorem bhSimBody_spec_deliverA (w : List Bool) (st : BHSimState) (rs : BHFsmtRS F d κ)
    (hS : BHIdealSynced F d κ st rs) : BHSimBodySpec F d κ C₀ (.net (.deliverA w)) st rs := by
  by_cases hg : st.bh.deliveredA = none ∧
      (st.bh.pubA = some w ∨ st.bh.pubA = none ∧ (0 : Fin 2) ∈ st.bh.corrupted)
  · obtain ⟨hdA, hsrc⟩ := hg
    cases hdw : F.decode (d κ) w with
    | none =>
      exact .of_pure (r := .net .ack) (by simp [bhSimBody, hdA, hsrc, hdw])
        (by simp [bhPlainHandle, bhNetStep, bhDeliverA, bhSimReconstruct, hdA, hsrc, hdw]) hS
    | some aElem =>
      obtain ⟨⟨hcor, hsc, hinv⟩, hsy⟩ := hS
      let s₁ := { st.bh with deliveredA := some w }
      have hpA : (0 : Fin 2) ∉ st.bh.corrupted → st.bh.pubA.isSome = true := fun h0 => by
        rcases hsrc with h | ⟨-, h⟩ <;> simp_all
      have hI₁ : BHSimInv F (d κ) κ { st with bh := s₁ } rs.inner.smt := by
        cases hinv
        constructor <;> simp_all [s₁]
      by_cases hd : (st.bh.recvActive = true ∧ (1 : Fin 2) ∉ st.bh.corrupted) ∧ st.bh.pubB = none
      · obtain ⟨⟨hra, h1⟩, hBn⟩ := hd
        have hB : st.bh.pubB.isNone = true := by simp [hBn]
        obtain ⟨hl, -⟩ := hinv.flags_pubB_none hB
        exact .of_sample (r := .net .ack)
          (st' := fun b => { st with bh := bhDeriveState F (d κ) aElem s₁ b })
          (by simp [bhSimBody, hdA, hsrc, hdw, hra, h1, hBn, PMF.map_comp, Function.comp_def, s₁])
          (by simp [bhPlainHandle, bhNetStep, bhDeliverA, bhSimReconstruct, hdA, hsrc, hdw, hra, h1,
            hBn, hl, bhDeriveState, PMF.map_comp, Function.comp_def, s₁])
          fun b => ⟨⟨hcor, hsc, hI₁.derive hB (fun _ => hra) aElem b⟩,
            ⟨hsy.sender, fun _ _ => ⟨hra, by simp [bhDeriveState]⟩, hsy.deliver⟩⟩
      · refine .of_pure (r := .net .ack) (st' := { st with bh := s₁ })
          (by simp [bhSimBody, hdA, hsrc, hdw, hd, s₁])
          (by simp [bhPlainHandle, bhNetStep, bhDeliverA, bhSimReconstruct, hdA, hsrc, hdw, hd, s₁])
          ⟨⟨hcor, hsc, hI₁⟩, ⟨hsy.sender, fun h1 hfr => ?_, hsy.deliver⟩⟩
        have hr := (hsy.recv h1 hfr).1
        exact ⟨hr, fun hB => absurd ⟨⟨hr, h1⟩, Option.isNone_iff_eq_none.mp hB⟩ hd⟩
  · exact .of_pure (r := .net .ack) (by simp [bhSimBody, hg])
      (by
        dsimp only [bhPlainHandle, bhNetStep, bhDeliverA, bhSimReconstruct]
        simp [hg]) hS

private theorem bhSimBody_spec_deliverB (w : List Bool) (st : BHSimState) (rs : BHFsmtRS F d κ)
    (hS : BHIdealSynced F d κ st rs) : BHSimBodySpec F d κ C₀ (.net (.deliverB w)) st rs := by
  by_cases hg : (st.bh.deliveredB = none ∧ F.isElem (d κ, w) = true) ∧
      (st.bh.pubB = some w ∨ st.bh.pubB = none ∧ (1 : Fin 2) ∈ st.bh.corrupted)
  · obtain ⟨⟨hdB, hw⟩, hsrc⟩ := hg
    obtain ⟨⟨hcor, hsc, hinv⟩, hsy⟩ := hS
    have hpB : (1 : Fin 2) ∉ st.bh.corrupted → st.bh.pubB.isSome = true := fun h1 => by
      rcases hsrc with h | ⟨-, h⟩ <;> simp_all
    apply BHSimBodySpec.of_pure
    · simp only [bhSimBody, bhDeliverB, hdB, hw, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Option.isNone_none, Option.isNone_iff_eq_none, hsrc, and_self,
        ↓reduceIte, Option.isSome_some, bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor, PMF.pure_bind,
        AdaptiveSmtState.backdoor, SmtState.backdoor, bhEvalFsmtNet_pure]
      rfl
    · simp [bhPlainHandle, bhNetStep, bhDeliverB, bhSimReconstruct, hdB, hw, hsrc,
        AdaptiveProtocol.recordSnapshot]
    · refine ⟨⟨hcor, hsc, ?_⟩, ⟨hsy.sender, hsy.recv, hsy.deliver⟩⟩
      cases hinv
      constructor <;> simp_all [AdaptiveProtocol.recordSnapshot]
  · have hno : (st.bh.deliveredB.isNone && st.bh.deliveredB.isSome) = false := by
      cases st.bh.deliveredB <;> rfl
    exact .of_pure (r := .net .ack) (by simp [bhSimBody, bhDeliverB, hg, hno])
      (by
        dsimp only [bhPlainHandle, bhNetStep, bhDeliverB, bhSimReconstruct]
        simp [hg]) hS

private theorem bhSimBody_spec_deliverC (w : List Bool) (st : BHSimState) (rs : BHFsmtRS F d κ)
    (hS : BHIdealSynced F d κ st rs) : BHSimBodySpec F d κ C₀ (.net (.deliverC w)) st rs := by
  rcases st with ⟨bh, lz, sd⟩
  obtain ⟨⟨hcor, hsc, hinv⟩, hsy⟩ := hS
  cases sd with
  | true =>
    obtain ⟨-, -, hfd, -⟩ := hinv.simDel_spec rfl
    obtain ⟨wM, hwM⟩ := Option.isSome_iff_exists.mp (hinv.liveImp (hinv.delImpLive hfd)).2
    exact .of_pure (r := .net .ack) (by simp [bhSimBody, bhSimDeliverC])
      (by simp [bhPlainHandle, bhNetStep, bhDeliverC, bhSimReconstruct, hwM])
      ⟨⟨hcor, hsc, hinv⟩, hsy⟩
  | false =>
    cases lz with
    | false => exact body_deliverC_plain w ⟨⟨hcor, hsc, hinv⟩, hsy⟩
    | true =>
      obtain ⟨h1, -, hlv, -, hss, hpB, hrk, hdn, cElem, hpC⟩ := hinv.lazy_spec rfl
      dsimp only at h1 hss hpB hrk hdn hpC hcor hsc
      obtain ⟨wM, hwM⟩ := Option.isSome_iff_exists.mp (hinv.liveImp hlv).2
      obtain ⟨mElem, hdm, hem⟩ := F.exists_decode_eq_some_of_isElem (hinv.msgValid wM hwM)
      by_cases hw : bh.pubC = some w
      · have hweq : w = F.encode (d κ) cElem := Option.some.inj (hw.symm.trans hpC)
        apply BHSimBodySpec.of_pure
        · simp only [bhSimBody, bhSimDeliverC, hdn, hw, Bool.false_eq_true, Option.isNone_none,
            decide_true, Bool.and_self, ↓reduceIte, bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor,
            PMF.pure_bind, AdaptiveSmtState.backdoor, SmtState.backdoor, hlv, bhEvalFsmtNet_pure]
          rfl
        · simp [bhPlainHandle, bhNetStep, bhDeliverC, bhSimReconstruct, hdn, hpC, hweq, hwM, hdm,
            F.decode_encode, sub_sub_cancel, hem, hrk, AdaptiveProtocol.recordSnapshot]
        · refine ⟨⟨hcor, hsc, ?_⟩, ⟨hsy.sender, hsy.recv, fun _ _ => hss⟩⟩
          cases hinv
          constructor <;> simp_all [AdaptiveProtocol.recordSnapshot]
      · have hw' : F.encode (d κ) cElem ≠ w := fun h => hw (by rw [hpC, h])
        exact .of_pure (r := .net .ack) (by simp [bhSimBody, bhSimDeliverC, hdn, hw])
          (by simp [bhPlainHandle, bhNetStep, bhDeliverC, bhSimReconstruct, hdn, hpC, hw'])
          ⟨⟨hcor, hsc, hinv⟩, hsy⟩

private theorem bhSimBody_spec_net (nq : BHNetQ) (st : BHSimState) (rs : BHFsmtRS F d κ)
    (hS : BHIdealSynced F d κ st rs) : BHSimBodySpec F d κ C₀ (.net nq) st rs := by
  cases nq with
  | deliverA w => exact bhSimBody_spec_deliverA F d κ C₀ w st rs hS
  | deliverB w => exact bhSimBody_spec_deliverB F d κ C₀ w st rs hS
  | deliverC w => exact bhSimBody_spec_deliverC F d κ C₀ w st rs hS
  | _ =>
    apply BHSimBodySpec.of_pure (st' := st) (rs' := rs)
    · simp only [bhSimBody, bhEvalFsmtNet_pure]
      rfl
    · simp [bhPlainHandle, bhNetStep, bhSimReconstruct]
    · exact hS

end Body

/-! ### Exact `0`-error simulation of the random-key erasing hybrid -/

private theorem kernel_pure_step {R S₁ S₂ : Type} (μ : S₂ → PMF S₁) (Inv : S₂ → Prop)
    {lhs : PMF (R × S₁)} {m : PMF (R × S₂)} {r : R} {s' : S₂}
    (hm : m = PMF.pure (r, s')) (hs : lhs = (μ s').map fun s₁ => (r, s₁)) (hk : Inv s') :
    lhs = m.bind (fun y => (μ y.2).map fun s₁ => (y.1, s₁)) ∧ ∀ y ∈ m.support, Inv y.2 := by
  subst hm
  exact ⟨by rw [hs, PMF.pure_bind], fun _ hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ hk⟩

private theorem bhSimKernel_step_and_keep (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHSimState) (rs : BHFsmtRS F d κ) (hI : BHIdealInv F d κ st rs) :
    let M₂ := adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ
    let μ : BHSimState × BHFsmtRS F d κ → PMF BHState :=
      fun s => bhSimKernel F (d κ) s.1 s.2.inner.smt
    let Inv : BHSimState × BHFsmtRS F d κ → Prop := fun s => BHIdealInv F d κ s.1 s.2
    let m : PMF (BHDummySpec q × (BHSimState × BHFsmtRS F d κ)) :=
      closeEval ((M₂.handle q).run (st, rs))
    ((μ (st, rs)).bind fun s₁ => closeEval (bhPlainHandle F (d κ) q s₁)) =
        m.bind (fun y => (μ y.2).map fun s₁ => (y.1, s₁)) ∧ ∀ y ∈ m.support, Inv y.2 := by
  intro M₂ μ Inv m
  rcases q with (⟨i, x⟩ | _) | nq
  · have hP := congrArg closeEval (adaptiveExecMachine_handle_inl_party .adaptive
      (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ i x st rs)
    by_cases hi : i ∈ st.bh.corrupted
    · refine kernel_pure_step μ Inv (r := none) (s' := (st, rs)) (hP.trans (by
          simp only [show i ∈ rs.corrupted from hI.1.symm ▸ hi, ↓reduceIte]
          exact closeEval_pure _)) ?_ hI
      exact PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ => by
        simp [bhPlainHandle, bhSimKernel_mem_corrupted hI.2.2 hs₁, hi]
    · let r := AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) i x rs.inner
      have hM : m = PMF.pure (r.1, (st,
          (fsmtGroupAdaptive F d).recordSnapshot κ r.2 rs.corrupted rs.trace)) :=
        hP.trans (by
          simp only [show i ∉ rs.corrupted from hI.1.symm ▸ hi, ↓reduceIte, fsmtGroupAdaptive,
            StateT.run, pure_bind]
          exact closeEval_pure _)
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · obtain ⟨hs, hk⟩ := bhSimKernel_step_inl_party0 F d κ x st rs hI hi
        exact kernel_pure_step μ Inv hM hs hk
      · obtain ⟨hs, hk⟩ := bhSimKernel_step_inl_party1 F d κ x st rs hI hi
        exact kernel_pure_step μ Inv hM hs hk
  · refine kernel_pure_step μ Inv (r := rs.corrupted) (s' := (st, rs))
      ((congrArg closeEval (adaptiveExecMachine_handle_inl_status .adaptive
        (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ st rs)).trans (closeEval_pure _)) ?_ hI
    exact PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ => by
      simp [bhPlainHandle, bhSimKernel_mem_corrupted hI.2.2 hs₁, hI.1]
  · let assoc := Equiv.prodAssoc (AdaptiveNetR (List Bool) BHNetR BHView) BHSimState
      (BHFsmtRS F d κ)
    let rhs := (bhEvalFsmtNet F d κ (C₀ κ) (bhSimSync F (d κ) st) rs).bind fun x =>
      (bhEvalFsmtNet F d κ (C₀ κ) (bhSimBody F (d κ) nq x.1) x.2).map assoc
    have hM2 : m = rhs :=
      (Machine.closeEval_comp_handle (liftAdaptiveAdversary ((bhOTPSim F d C₀).machine κ))
        (adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ (C₀ κ)) (.inr nq) st rs).trans
        ((congrArg (PMF.map assoc) (bhEvalFsmtNet_bind (bhSimSync F (d κ) st)
          (fun st₁ => bhSimBody F (d κ) nq st₁) rs)).trans (PMF.map_bind _ _ _))
    have hbody (st₁ : BHSimState) (rs₁ : BHFsmtRS F d κ) (hS₁ : BHIdealSynced F d κ st₁ rs₁) :
        BHSimBodySpec F d κ (C₀ κ) nq st₁ rs₁ :=
      match nq with
      | .party i x => bhSimBody_spec_party F d κ (C₀ κ) i x st₁ rs₁ hS₁
      | .corrupt i => bhSimBody_spec_corrupt F d κ (C₀ κ) i st₁ rs₁ hS₁
      | .net qn => bhSimBody_spec_net F d κ (C₀ κ) qn st₁ rs₁ hS₁
    obtain ⟨hsync_eq, hsync_sup⟩ := bhEvalFsmtNet_bhSimSync_spec F d κ (C₀ κ) st rs hI
    rw [hM2]
    refine ⟨?_, fun y hy => ?_⟩
    · refine Eq.trans ?_ (PMF.bind_bind _ _ _).symm
      dsimp only [μ]
      rw [← hsync_eq, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨st₁, rs₁⟩ h1 => ?_
      obtain ⟨hbeq, hbsup⟩ := hbody st₁ rs₁ (hsync_sup st₁ rs₁ h1)
      dsimp only [Function.comp_def]
      rw [PMF.bind_map]
      refine hbeq.trans (PMF.bind_congr_on_support _ _ _ fun ⟨⟨r, st₂⟩, rs₂⟩ h2 => ?_)
      simp [assoc, bhSimKernel_eq_pure_of_synced (hbsup r st₂ rs₂ h2).2]
    · supp_cases hy [rhs] with ⟨⟨st₁, rs₁⟩, h1, ⟨⟨r, st₂⟩, rs₂⟩, h2, rfl⟩
      exact ((hbody st₁ rs₁ (hsync_sup st₁ rs₁ h1)).2 r st₂ rs₂ h2).1

/-- Original result in this library's model: across all adaptive corruption trajectories and every
program `prog` over `BHDummySpec`, the ghost-free random-key erasing hybrid `bhMidPlainMachine` has
the exact same output distribution as the ideal execution of `fsmtGroupAdaptive` with `bhOTPSim`. -/
theorem eval_bhMidPlain_eq_fsmt_bhOTPSim {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) (prog : ProbOracleComp BHDummySpec α) :
    ((bhMidPlainMachine F (d κ) (C₀ κ)).run prog).eval =
      ((adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d)
        (bhOTPSim F d C₀) κ).run prog).eval := by
  let M₂ := adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ
  let inn₀ : AdaptiveSmtState :=
    { smt := { secParam := κ }, senderCorrupt := decide ((0 : Fin 2) ∈ C₀ κ) }
  let p₀ : M₂.State := ({ bh := { corrupted := C₀ κ } },
    { inner := inn₀, corrupted := C₀ κ, trace := fun i => [fsmtGroupReveal κ inn₀ i] })
  have happ : (fsmtGroupAdaptive F d).applyInitialCorruptions κ (C₀ κ)
      { smt := { secParam := κ } } = inn₀ := by
    by_cases h0 : (0 : Fin 2) ∈ C₀ κ <;> by_cases h1 : (1 : Fin 2) ∈ C₀ κ <;>
      simp [AdaptiveProtocol.applyInitialCorruptions, show List.finRange 2 = [0, 1] by decide,
        fsmtGroupAdaptive, inn₀, h0, h1, show (1 : Fin 2) ≠ 0 by decide]
  have hinit2 : M₂.init.eval = PMF.pure p₀ := by
    let mkR (s₀ : ((fsmtGroupAdaptive F d).machine κ).State) : BHFsmtRS F d κ :=
      let s₁ := (fsmtGroupAdaptive F d).applyInitialCorruptions κ (C₀ κ) s₀
      { inner := s₁, corrupted := C₀ κ, trace := fun i => [(fsmtGroupAdaptive F d).view κ i s₁] }
    have hR : (adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ (C₀ κ)).init =
        pure (mkR { smt := { secParam := κ } }) := pure_bind _ _
    have hM : M₂.init = pure ({ bh := { corrupted := C₀ κ } },
        mkR { smt := { secParam := κ } }) :=
      (congrArg (fun c => c >>= fun sP =>
        pure ({ bh := { corrupted := C₀ κ } } : BHSimState) >>= fun sA => pure (sA, sP)) hR).trans
        ((pure_bind _ _).trans (pure_bind _ _))
    refine (congrArg ProbComp.eval hM).trans ((ProbComp.eval_pure _).trans ?_)
    simp only [mkR, happ]
    rfl
  let μ : M₂.State → PMF BHState := fun p => bhSimKernel F (d κ) p.1 p.2.inner.smt
  exact Machine.eval_run_eq_of_kernel (bhMidPlainMachine F (d κ) (C₀ κ)) M₂
    (fun p => BHIdealInv F d κ p.1 p.2) μ
    (fun q p hp => (bhSimKernel_step_and_keep F d C₀ κ q p.1 p.2 hp).1)
    (fun q p hp y hy => (bhSimKernel_step_and_keep F d C₀ κ q p.1 p.2 hp).2 y hy)
    (((ProbComp.eval_pure _).trans (bhSimKernel_init F (d κ) κ (C₀ κ)).symm).trans
      ((congrArg (fun m => PMF.bind m μ) hinit2).trans (PMF.pure_bind p₀ μ)).symm)
    (fun p hp => (PMF.mem_support_pure_iff _ _).mp (hinit2 ▸ hp) ▸
      bhIdealInv_init F d κ (C₀ κ) _) prog

/-- Original result in this library's model: `bhMidMachine F (d κ) (C₀ κ) true` has the exact same
output distribution as the ideal adaptive execution of `fsmtGroupAdaptive F d` with
`bhOTPSim F d C₀`. -/
theorem eval_bhMid_true_eq_fsmt_bhOTPSim
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    ((bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)).eval =
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) Z κ z).eval :=
  (eval_bhMid_true_eq_plain F (d κ) (C₀ κ) (Z κ z)).trans
    (eval_bhMidPlain_eq_fsmt_bhOTPSim F d C₀ κ (Z κ z))

/-! ### Unconditional `0`-error `AdaptiveEmulatesWithin` for the random-key hybrid -/

/-- Idealized random-key erasing hybrid `AdaptiveProtocol` packaging `bhMidPlainMachine` (not
`bhOTPChannel` and not a distributed protocol: when both parties are honest at encryption, sender
`0`'s activation delegates to `bhPlainHandle`, drawing an independent uniform `z • g` and jointly
overwriting `recvKey`, matching `bhMidMachine ... true`). Provided as the information-theoretic
hybrid endpoint for `AdaptiveEmulatesDummyWithin` and `AdaptiveEmulatesWithin` (#8377). -/
@[expose] def bhMidPlainProtocol (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveProtocol 2 SmtInput (List Bool) BHNetQ BHNetR BHView where
  machine κ := {
    State := BHState
    init := pure {}
    handle
      | .inl (i, x) => fun s =>
          if i = 0 then
            if (0 : Fin 2) ∈ s.corrupted then bhSenderStep F (d κ) x s
            else bhPlainHandle F (d κ) (.inl (.party 0 x)) s
          else bhRecvStep F (d κ) s
      | .inr q => fun s => bhNetStep F (d κ) q s }
  view _ i s := bhViewOf i s
  onCorrupt _ i s := { s with corrupted := insert i s.corrupted }
  memory := .erasing

private theorem bhPlainHandle_p0_corrupted (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (x : SmtInput) (s : BHState) (h0 : (0 : Fin 2) ∉ s.corrupted)
    (p : Option (List Bool) × BHState)
    (hp : p ∈ (closeEval (bhPlainHandle F desc (.inl (.party 0 x)) s)).support) :
    p.2.corrupted = s.corrupted := by
  have hf {t t' : BHState} (ht : t' ∈ (closeEval (bhPlainFinish F desc t)).support) :
      t'.corrupted = t.corrupted := by
    cases hfa : bhFinishArgs F desc t with
    | none => exact congrArg BHState.corrupted (by simpa [bhPlainFinish, hfa] using ht)
    | some _ =>
      simp only [bhPlainFinish, hfa] at ht
      split_ifs at ht
      · supp_cases ht [closeEval_bind, closeEval_pure] with ⟨_, -, rfl⟩
        rfl
      · supp_cases ht [closeEval_pure]
        rw [bhFinishSender_eq_some F desc hfa]
  cases x with
  | recv =>
    supp_cases hp [bhPlainHandle, h0, ↓reduceIte, closeEval_bind, closeEval_pure] with ⟨_, h, rfl⟩
    exact hf h
  | send _ =>
    simp only [bhPlainHandle, h0, ↓reduceIte] at hp
    split_ifs at hp
    · supp_cases hp [closeEval_bind, closeEval_pure] with ⟨_, -, _, h, rfl⟩
      exact (hf h).trans rfl
    · supp_cases hp [closeEval_bind, closeEval_pure] with ⟨_, h, rfl⟩
      exact hf h

private theorem bhMidPlain_router_step (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : Finset (Fin 2)) (κ : ℕ)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (rs : AdaptiveRouterState BHState BHView 2) (hrs : rs.corrupted = rs.inner.corrupted) :
    let R := adaptiveRouter .adaptive (bhMidPlainProtocol F d) κ C₀
    let m : PMF (BHDummySpec q × AdaptiveRouterState BHState BHView 2) :=
      closeEval ((R.handle q).run rs)
    ((PMF.pure rs.inner).bind fun s₁ => closeEval (bhPlainHandle F (d κ) q s₁)) =
        m.bind (fun y => (PMF.pure y.2.inner).map fun s₁ => (y.1, s₁)) ∧
      ∀ y ∈ m.support, y.2.corrupted = y.2.inner.corrupted := by
  intro R m
  obtain ⟨hpcS, hpcR, hpcN⟩ := bhStep_preserves_corrupted F (d κ)
  let μ : AdaptiveRouterState BHState BHView 2 → PMF BHState := fun s => PMF.pure s.inner
  let Inv : AdaptiveRouterState BHState BHView 2 → Prop := fun s => s.corrupted = s.inner.corrupted
  let recS (s : BHState) : AdaptiveRouterState BHState BHView 2 :=
    (bhMidPlainProtocol F d).recordSnapshot κ s rs.corrupted rs.trace
  have hlift {α : Type} (g : α → BHDummySpec q) (c : ProbOracleComp OracleSpec.empty (α × BHState))
      (hL : bhPlainHandle F (d κ) q rs.inner = c >>= fun p => pure (g p.1, p.2))
      (hR : m = closeEval (c >>= fun p => pure (g p.1, recS p.2)))
      (hc : ∀ p ∈ (closeEval c).support, p.2.corrupted = rs.inner.corrupted) :
      ((PMF.pure rs.inner).bind fun s₁ => closeEval (bhPlainHandle F (d κ) q s₁)) =
          m.bind (fun y => (μ y.2).map fun s₁ => (y.1, s₁)) ∧ ∀ y ∈ m.support, Inv y.2 := by
    rw [PMF.pure_bind, hL, hR]
    refine ⟨by simp only [closeEval_bind, closeEval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.pure_map, μ, recS, AdaptiveProtocol.recordSnapshot], fun y hy => ?_⟩
    supp_cases hy [closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
    exact hrs.trans (hc p hp).symm
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let pstep (i) (x) : ProbOracleComp OracleSpec.empty (Option (List Bool) × BHState) :=
    ((bhMidPlainProtocol F d).machine κ).handle (.inl (i, x)) rs.inner
  have hpc (i) (x) : ∀ p ∈ (closeEval (pstep i x)).support, p.2.corrupted = rs.inner.corrupted := by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · by_cases h0 : (0 : Fin 2) ∈ rs.inner.corrupted
      · simpa only [pstep, bhMidPlainProtocol, h0, ↓reduceIte] using hpcS x rs.inner
      · simp only [pstep, bhMidPlainProtocol, h0, ↓reduceIte]
        exact bhPlainHandle_p0_corrupted F (d κ) x rs.inner h0
    · simpa only [pstep, bhMidPlainProtocol, h10, ↓reduceIte] using hpcR rs.inner
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · by_cases hi : i ∈ rs.inner.corrupted
    · exact kernel_pure_step μ Inv (r := none) (s' := rs)
        (by simp [m, R, adaptiveRouter, bhMidPlainProtocol, StateT.run, hrs, hi])
        (by simp [bhPlainHandle, hi, μ]) hrs
    · refine hlift id (pstep i x) (Eq.trans ?_ (bind_pure (pstep i x)).symm) ?_ (hpc i x)
      · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp only [pstep, bhMidPlainProtocol, bhPlainHandle, hi, h10, ↓reduceIte]
        rfl
      · simp only [m, R, adaptiveRouter, StateT.run, hrs, hi, ↓reduceIte, recS]
        rfl
  · exact kernel_pure_step μ Inv (r := rs.inner.corrupted) (s' := rs)
      (by simp [m, R, adaptiveRouter, bhMidPlainProtocol, StateT.run, hrs])
      (by simp [bhPlainHandle, μ]) hrs
  · by_cases hi : i ∈ rs.inner.corrupted
    · refine hlift .party (pstep i x) (by rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with
          rfl | rfl <;> simp [pstep, bhMidPlainProtocol, bhPlainHandle, hi, h10]) ?_ (hpc i x)
      simp only [m, R, adaptiveRouter, StateT.run, hrs, hi, ↓reduceIte, recS]
      rfl
    · exact kernel_pure_step μ Inv (r := .party none) (s' := rs)
        (by simp [m, R, adaptiveRouter, bhMidPlainProtocol, StateT.run, hrs, hi])
        (by simp [bhPlainHandle, hi, μ]) hrs
  · by_cases hi : i ∈ rs.inner.corrupted
    · exact kernel_pure_step μ Inv (r := .corrupt (some ⟨bhViewOf i rs.inner, none⟩)) (s' := rs)
        (by simp [m, R, adaptiveRouter, bhMidPlainProtocol, AdaptiveProtocol.corruptionReport,
          StateT.run, hrs, hi]) (by simp [bhPlainHandle, hi, μ]) hrs
    · let s' : BHState := { rs.inner with corrupted := insert i rs.inner.corrupted }
      exact kernel_pure_step μ Inv (r := .corrupt (some ⟨bhViewOf i s', none⟩))
        (s' := ⟨s', insert i rs.corrupted, rs.trace⟩)
        (by simp [m, R, adaptiveRouter, bhMidPlainProtocol, AdaptiveProtocol.corruptionReport,
          StateT.run, hrs, hi, s']) (by simp [bhPlainHandle, hi, μ, s']) (congrArg (insert i) hrs)
  · exact hlift .net (bhNetStep F (d κ) nq rs.inner) rfl rfl (hpcN nq rs.inner)

/-- Running `bhMidPlainProtocol` against `adaptiveDummyAdversary` has the exact same output law as
`bhMidPlainMachine`. -/
theorem eval_adaptiveExec_bhMidPlainProtocol_dummy_eq (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhMidPlainProtocol F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval =
      ((bhMidPlainMachine F (d κ) (C₀ κ)).run (Z κ z)).eval := by
  rw [adaptiveExec_dummyAdversary]
  let R := adaptiveRouter .adaptive (bhMidPlainProtocol F d) κ (C₀ κ)
  let mkR (s : BHState) : R.State :=
    { inner := s, corrupted := C₀ κ, trace := fun i => [bhViewOf i s] }
  let rs₀ : R.State := mkR { corrupted := C₀ κ }
  have hinitR : R.init.eval = PMF.pure rs₀ := by
    have hR : R.init =
        pure (mkR ((bhMidPlainProtocol F d).applyInitialCorruptions κ (C₀ κ) {})) := pure_bind _ _
    refine (congrArg ProbComp.eval hR).trans ((ProbComp.eval_pure _).trans ?_)
    exact congrArg (fun s => PMF.pure (mkR s)) (applyInitialCorruptions_bhOTPChannel F d κ (C₀ κ))
  exact (Machine.eval_run_eq_of_kernel (bhMidPlainMachine F (d κ) (C₀ κ)) R
    (fun rs => rs.corrupted = rs.inner.corrupted) (fun rs => PMF.pure rs.inner)
    (fun q rs hrs => (bhMidPlain_router_step F d (C₀ κ) κ q rs hrs).1)
    (fun q rs hrs y hy => (bhMidPlain_router_step F d (C₀ κ) κ q rs hrs).2 y hy)
    ((ProbComp.eval_pure _).trans ((congrArg
      (fun m => PMF.bind m fun rs : R.State => PMF.pure rs.inner) hinitR).trans
      (PMF.pure_bind rs₀ _)).symm)
    (fun rs hrs => (PMF.mem_support_pure_iff _ _).mp (hinitR ▸ hrs) ▸ rfl) (Z κ z)).symm

/-- Unconditional `0`-error call-bounded adaptive dummy-adversary emulation of `fsmtGroupAdaptive`
by the idealized random-key erasing hybrid `bhMidPlainProtocol` (not `bhOTPChannel`), witnessed by
`bhOTPSim` with constant per-activation call budget `Polynomial.C 9` (#8377). -/
theorem bhMidPlainProtocol_adaptiveEmulatesDummyWithin
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEmulatesDummyWithin .adaptive (bhMidPlainProtocol F d) (fsmtGroupAdaptive F d)
      (Polynomial.C 9) (fun _ _ => 0) := fun C₀ =>
  ⟨bhOTPSim F d C₀, bhOTPSim_polyBounded F d C₀, fun Z _ _ κ z => by
    rw [adaptiveAdvantage, eval_adaptiveExec_bhMidPlainProtocol_dummy_eq F d C₀ Z κ z,
      eval_bhMidPlain_eq_fsmt_bhOTPSim F d C₀ κ (Z κ z)]
    exact (Game.advantage_self _).le⟩

/-- Unconditional `0`-error call-bounded adaptive UC emulation of `fsmtGroupAdaptive` by the
idealized random-key erasing hybrid `bhMidPlainProtocol` (not `bhOTPChannel`), with simulator
overhead `compSimPoly (Polynomial.C 9)` via `compAdaptiveSim` (#8377). -/
theorem bhMidPlainProtocol_adaptiveEmulatesWithin
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEmulatesWithin .adaptive (bhMidPlainProtocol F d) (fsmtGroupAdaptive F d)
      (compSimPoly (Polynomial.C 9)) (fun _ _ _ => 0) :=
  (bhMidPlainProtocol_adaptiveEmulatesDummyWithin F d).emulatesWithin

/-- Unconditional call-bounded asymptotic adaptive UC emulation of `fsmtGroupAdaptive` by the
idealized random-key erasing hybrid `bhMidPlainProtocol` (not `bhOTPChannel`; #8377). -/
theorem bhMidPlainProtocol_adaptiveEmulates
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEmulates .adaptive (bhMidPlainProtocol F d) (fsmtGroupAdaptive F d) :=
  (bhMidPlainProtocol_adaptiveEmulatesWithin F d).emulates fun _ _ => negligible_zero

/-! ### Real `bhOTPChannel` vs. `fsmtGroupAdaptive` -/

/-- Original result in this library's model: whenever `A.initial κ ≠ ∅`, `bhOTPChannel F d` with
any adaptive adversary `A` has the exact same output distribution as `fsmtGroupAdaptive F d` with
`compAdaptiveSim (bhOTPSim F d A.initial) A`, with zero error and no DDH assumption. -/
theorem eval_adaptiveExec_bhOTPChannel_eq_fsmt_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (hC₀ : A.initial κ ≠ ∅) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel F d) A Z κ z).eval =
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSim F d A.initial) A) Z κ z).eval := by
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_compAdaptiveSim,
    eval_bhReal_eq_bhMid_false, bhMid_nonempty_eq F (d κ) (A.initial κ) hC₀,
    eval_bhMid_true_eq_fsmt_bhOTPSim]

/-- Unconditional `0`-error concrete `Game.IndistinguishableWithin` between `bhOTPChannel F d` and
`fsmtGroupAdaptive F d` (with `compAdaptiveSim (bhOTPSim F d A.initial) A`) whenever
`∀ κ, A.initial κ ≠ ∅`, over any environment resource predicate `Within` (#11047). -/
theorem bhOTPChannel_fsmt_indistinguishableWithin_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (hC₀ : ∀ κ, A.initial κ ≠ ∅) {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest 2 SmtInput (List Bool) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (adaptiveWorld .adaptive (bhOTPChannel F d) A)
      (adaptiveWorld .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSim F d A.initial) A))
      Within (fun _ _ => 0) := fun κ _ test _ => by
  dsimp only [adaptiveWorld]
  rw [eval_adaptiveExec_bhOTPChannel_eq_fsmt_of_nonempty F d A test.env κ (hC₀ κ) test.aux,
    Game.advantage_self]

/-- Concrete zero-slack DDH reduction lemma (sampled auxiliary input, dummy adversary): the sampled
distinguishing advantage between `(bhOTPChannel F d, adaptiveDummyAdversary C₀)` and
`(fsmtGroupAdaptive F d, bhOTPSim F d C₀)` (call budget `Polynomial.C 9`) is at most the DDH
advantage of `bhDDHDistinguisherSampled F C₀ Z draw` (strict PPT by
`isPPT_bhDDHDistinguisherSampled`). -/
theorem advantage_bhOTPChannel_fsmt_sampled_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled
          (adaptiveExec .adaptive (bhOTPChannel F d)
            (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z) draw κ)
        (Computational.sampled
          (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) Z) draw κ) ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ) := by
  dsimp only [Computational.sampled]
  simp_rw [← eval_bhMid_true_eq_fsmt_bhOTPSim F d C₀ Z κ]
  exact advantage_bhReal_bhMid_true_sampled_le_ddh F d C₀ Z draw κ

/-- Concrete zero-slack DDH reduction lemma (fixed auxiliary input, dummy adversary): the adaptive
distinguishing advantage between `(bhOTPChannel F d, adaptiveDummyAdversary C₀)` and
`(fsmtGroupAdaptive F d, bhOTPSim F d C₀)` (call budget `Polynomial.C 9`) is at most the DDH
advantage of `bhDDHDistinguisher F C₀ Z z` (strict PPT by `isPPT_bhDDHDistinguisher`). -/
theorem advantage_bhOTPChannel_fsmt_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive (bhOTPChannel F d) (fsmtGroupAdaptive F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (bhOTPSim F d C₀) Z κ z ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ) := by
  rw [adaptiveAdvantage, ← eval_bhMid_true_eq_fsmt_bhOTPSim F d C₀ Z κ z]
  exact advantage_bhReal_bhMid_true_le_ddh F d C₀ Z κ z

/-- Concrete zero-slack DDH reduction lemma (fixed auxiliary input, arbitrary adaptive adversary `A`
via `compAdaptiveSim`): the adaptive advantage between `(bhOTPChannel F d, A)` and
`(fsmtGroupAdaptive F d, compAdaptiveSim (bhOTPSim F d A.initial) A)` is at most the DDH advantage
of `bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z`. When `A.PolyBounded pA`, the
composed simulator has call budget `pA * (Polynomial.C 9 + 1) + Polynomial.C 9` by
`compAdaptiveSim_polyBounded` and `bhOTPSim_polyBounded` (pointwise `adaptiveCompSimBound 9 qA` by
`compAdaptiveSim_isBounded`). -/
theorem advantage_bhOTPChannel_fsmt_compAdaptiveSim_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive (bhOTPChannel F d) (fsmtGroupAdaptive F d)
        A (compAdaptiveSim (bhOTPSim F d A.initial) A) Z κ z ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z) κ) := by
  rw [adaptiveAdvantage_compAdaptiveSim]
  exact advantage_bhOTPChannel_fsmt_le_ddh F d A.initial (absorbAdaptiveAdversary A Z) κ z

/-- Exact distinguishing advantage `(q - 1) / q ^ 2` (`q = F.order (d κ)`) achieved by the
`8`-call environment `bhZeroPadEnv F d` between `bhOTPChannel F d` (with
`adaptiveDummyAdversary (fun _ => ∅)`) and `fsmtGroupAdaptive F d` (with `bhOTPSim`), showing that
`0`-error agreement does not extend to `C₀ = ∅`. -/
theorem bhZeroPadEnv_fsmt_advantage_eq (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    adaptiveAdvantage .adaptive (bhOTPChannel F d) (fsmtGroupAdaptive F d)
        (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
        (bhOTPSim F d (fun _ => ∅)) (bhZeroPadEnv F d) κ z =
      ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 := by
  rw [adaptiveAdvantage, ← eval_bhMid_true_eq_fsmt_bhOTPSim]
  exact bhZeroPadEnv_advantage_eq F d z κ

/-- Original result in this library's pull-only, snapshot, erasing adaptive UC word model (not ITM
UC [Canetti2020]; `bhOTPSim` is call-bounded at `Polynomial.C 9`, while strict-PPT certification of
`bhOTPChannel` and `bhOTPSim` remains open under #8377): under `PrimeOrderGroupFamily.DDH` for
`fun n => PMF.pure (d n)`, `(bhOTPChannel F d, adaptiveDummyAdversary C₀)` is `Computational.Close`
to `(fsmtGroupAdaptive F d, bhOTPSim F d C₀)` for every initial corruption schedule `C₀` (no
computability hypothesis on `C₀`) and every uniform strict oracle-PPT environment `Z` over
`bhDummyInterface`. -/
theorem close_bhOTPChannel_fsmt_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux)) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) Z) := by
  intro draw hdraw
  simpa only [Computational.sampled, eval_bhMid_true_eq_fsmt_bhOTPSim] using
    close_bhReal_bhMid_true_of_ddh F (C₀ := C₀) hddh hZ draw hdraw

/-- Original result in this library's pull-only, snapshot, erasing adaptive UC word model (not ITM
UC [Canetti2020]; `bhOTPSim` is call-bounded at `Polynomial.C 9`, while strict-PPT certification of
`bhOTPChannel` and `bhOTPSim` remains open under #8377): under `PrimeOrderGroupFamily.DDH` for
`fun n => PMF.pure (d n)`, for every strict-PPT adaptive adversary `A` over `bhAdaptiveNetPort` and
`control` and every uniform strict oracle-PPT environment `Z` over
`bhAdaptivePartyInterface.sum (WordInterface.net control)` with a reachable reply cap `hcap` on
`liftAdaptiveAdversary (A.machine ·)`, `(bhOTPChannel F d, A)` is `Computational.Close` to
`(fsmtGroupAdaptive F d, compAdaptiveSim (bhOTPSim F d A.initial) A)`. -/
theorem close_bhOTPChannel_fsmt_compAdaptiveSim_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : A.IsPPT bhAdaptiveNetPort control)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith (bhAdaptivePartyInterface.sum (WordInterface.net control))
        e.replyBound (Z e.secParam e.aux))
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => liftAdaptiveAdversary (A.machine κ))
      bhDummyInterface (bhAdaptivePartyInterface.sum (WordInterface.net control)) ∅ Z) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannel F d) A Z)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSim F d A.initial) A) Z) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  have hAZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound
        (absorbAdaptiveAdversary A Z e.secParam e.aux) :=
    Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
      (hA.liftRight (iL := bhAdaptivePartyInterface)) ∅ cap hcapPoly hreach
  intro draw hdraw
  dsimp only [Computational.sampled]
  simp_rw [adaptiveExec_eq_adaptiveExec_dummy .adaptive (bhOTPChannel F d) A Z,
    adaptiveExec_compAdaptiveSim .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d A.initial) A Z]
  exact close_bhOTPChannel_fsmt_of_ddh F (C₀ := A.initial) hddh hAZ draw hdraw

end Cslib.Crypto.Protocols.UC
