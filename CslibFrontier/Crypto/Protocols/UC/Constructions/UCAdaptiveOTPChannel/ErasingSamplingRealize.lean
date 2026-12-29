/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSampling
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSync
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Statistical closeness and DDH realization for `bhOTPChannelSampled` and `bhOTPSimSampled`

Original formalization in this library's pull-only, snapshot, erasing adaptive UC word model
(not a cited theorem and not Canetti's ITM UC model [Canetti2020]; part of `#8377`, `#10559`,
`#10521`). Because each execution path draws at most `2` exponents in `bhOTPChannelSampled`
(sender `a` and receiver `b`) and at most `3` exponents in `bhOTPSimSampled` (`a`, `b`, and lazy
ciphertext exponent `z`, dropping to at most `2` whenever `C₀ κ ≠ ∅`), `Machine.closeTo_eval_run`
gives call-budget-free statistical closeness bounds across all adaptive environments and
adversaries, which chain with `UCAdaptiveOTPChannel.ErasingRealize` to yield DDH-free nonempty
realization and concrete/asymptotic DDH realization.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_eval_adaptiveExec_bhOTPChannelSampled`,
  `Cslib.Crypto.Protocols.UC.closeTo_eval_adaptiveExec_bhOTPSimSampled`,
  `Cslib.Crypto.Protocols.UC.closeTo_eval_adaptiveExec_compAdaptiveSim_bhOTPSimSampled`:
  call-budget-free statistical closeness bounds (`2 / 2 ^ κ` and `3 / 2 ^ κ`).
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhOTPChannelSampled_honest_complete`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_fsmt_bhOTPSimSampled_honest_complete`: exact
  probability-`1` honest-run completeness on `bhHonestEnv`.
* `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannelSampled_fsmt_of_nonempty`,
  `Cslib.Crypto.Protocols.UC.bhOTPChannelSampled_fsmt_indistinguishableWithin_of_nonempty`,
  `Cslib.Crypto.Protocols.UC.close_bhOTPChannelSampled_fsmt_of_nonempty`: DDH-free `4 / 2 ^ κ`
  realization when `A.initial κ ≠ ∅`.
* `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannelSampled_fsmt_sampled_le_ddh`,
  `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannelSampled_fsmt_le_ddh`,
  `Cslib.Crypto.Protocols.UC.advantage_bhOTPChannelSampled_fsmt_compAdaptiveSim_le_ddh`,
  `Cslib.Crypto.Protocols.UC.close_bhOTPChannelSampled_fsmt_of_ddh`,
  `Cslib.Crypto.Protocols.UC.close_bhOTPChannelSampled_fsmt_compAdaptiveSim_of_ddh`: concrete
  `DDH + 5 / 2 ^ κ` bounds and asymptotic `Computational.Close` under `PrimeOrderGroupFamily.DDH`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, DDH).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 7.1.1 and 7.2 (context only; not claimed equivalent to this pull-only word model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped ENNReal NNReal

private theorem bind_congr_closeTo {γ α : Type} {μ μ' ν ν' : PMF γ} (k₁ k₂ : γ → PMF α)
    {ε : ℝ≥0∞} (h₁ : μ = μ') (h₂ : ν = ν') (h : CloseTo (μ'.bind k₁) (ν'.bind k₂) ε) :
    CloseTo (μ.bind k₁) (ν.bind k₂) ε :=
  h₁ ▸ h₂ ▸ h

private theorem pure_bind_closeTo {γ α : Type} {μ ν : PMF γ} {x : γ} (k₁ k₂ : γ → PMF α)
    {ε : ℝ≥0∞} (h₁ : μ = PMF.pure x) (h₂ : ν = PMF.pure x) (h : CloseTo (k₁ x) (k₂ x) ε) :
    CloseTo (μ.bind k₁) (ν.bind k₂) ε := by
  rw [h₁, h₂, PMF.pure_bind, PMF.pure_bind]
  exact h

/-! ### Budgeted step-closeness combinators -/

private noncomputable abbrev dyadicErr (k κ : ℕ) : ℝ≥0∞ :=
  (((k : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private theorem dyadicErr_mono {k₁ k₂ κ : ℕ} (h : k₁ ≤ k₂) : dyadicErr k₁ κ ≤ dyadicErr k₂ κ :=
  ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le)

private theorem closeTo_sampleExp_bhUnifExp (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) :
    CloseTo (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval (bhUnifExp F desc)
      (1 / 2 ^ κ : ℝ≥0) := by
  have hL : (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval =
      ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map
        (Nat.cast : ℕ → ZMod (F.order desc))).map ZMod.val := by
    rw [PMF.map_comp]
    conv_lhs => rw [← PMF.map_id (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval]
    exact PMF.map_congr_on_support _ _ _ fun r hr =>
      (ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hr)).symm
  rw [hL, bhUnifExp, ProbComp.eval_map_unifFinVal (F.order desc)]
  exact (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ desc).symm.map ZMod.val

private def StepClose {α β : Type} (Inv : α → Prop) (bud : α → ℕ) (κ : ℕ)
    (μ ν : PMF α) (b₀ : ℕ) : Prop :=
  ∀ (c : ℕ) (k₁ k₂ : α → PMF β),
    (∀ x, Inv x → CloseTo (k₁ x) (k₂ x) (dyadicErr (c + bud x) κ)) →
    CloseTo (μ.bind k₁) (ν.bind k₂) (dyadicErr (c + b₀) κ)

private theorem stepClose_pure {α β : Type} {Inv : α → Prop} {bud : α → ℕ} {κ b₀ : ℕ} {x : α}
    (hI : Inv x) (hb : bud x ≤ b₀) : StepClose (β := β) Inv bud κ (PMF.pure x) (PMF.pure x) b₀ :=
  fun _ k₁ k₂ hk => by
    rw [PMF.pure_bind, PMF.pure_bind]
    exact (hk x hI).mono (dyadicErr_mono (by omega))

private theorem stepClose_sampleExp {α β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) {Inv : α → Prop} {bud : α → ℕ} {κ b₀ : ℕ} (f : ℕ → α)
    (hf : ∀ a < F.order desc, Inv (f a) ∧ bud (f a) + 1 ≤ b₀) :
    StepClose (β := β) Inv bud κ
      ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map f) ((bhUnifExp F desc).map f) b₀ :=
  fun c k₁ k₂ hk => by
    rw [PMF.bind_map, PMF.bind_map]
    refine ((closeTo_sampleExp_bhUnifExp F κ desc).bind (f := fun a => k₁ (f a))
      (g := fun a => k₂ (f a)) (δ := dyadicErr (c + (b₀ - 1)) κ) fun a ha => ?_).mono ?_
    · rw [bhUnifExp, ProbComp.eval_map_unifFinVal, PMF.mem_support_map_iff] at ha
      obtain ⟨z, -, rfl⟩ := ha
      obtain ⟨hI, hb⟩ := hf z.val z.val_lt
      exact (hk (f z.val) hI).mono (dyadicErr_mono (by omega))
    · obtain ⟨-, hb0⟩ := hf 0 (F.prime_order desc).pos
      rw [dyadicErr, dyadicErr, ← ENNReal.coe_add, ← add_div]
      exact ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 1 + (c + (b₀ - 1)) ≤ c + b₀)) zero_le)

private theorem stepClose_bind {α γ β : Type} {Inv₁ : α → Prop} {Inv₂ : γ → Prop}
    {bud₁ : α → ℕ} {bud₂ : γ → ℕ} {κ b₀ : ℕ} {μ ν : PMF α} {f g : α → PMF γ}
    (h₁ : StepClose (β := β) Inv₁ bud₁ κ μ ν b₀)
    (h₂ : ∀ x, Inv₁ x → StepClose (β := β) Inv₂ bud₂ κ (f x) (g x) (bud₁ x)) :
    StepClose (β := β) Inv₂ bud₂ κ (μ.bind f) (ν.bind g) b₀ :=
  fun c k₁ k₂ hk => by
    rw [PMF.bind_bind, PMF.bind_bind]
    exact h₁ c (fun x => (f x).bind k₁) (fun x => (g x).bind k₂) fun x hx => h₂ x hx c k₁ k₂ hk

private theorem stepClose_map {α γ β : Type} {Inv₁ : α → Prop} {Inv₂ : γ → Prop}
    {bud₁ : α → ℕ} {bud₂ : γ → ℕ} {κ b₀ b₁ : ℕ} {μ ν : PMF α} (g : α → γ)
    (h : StepClose (β := β) Inv₁ bud₁ κ μ ν b₀) (hb : b₀ ≤ b₁)
    (hg : ∀ x, Inv₁ x → Inv₂ (g x) ∧ bud₂ (g x) ≤ bud₁ x) :
    StepClose (β := β) Inv₂ bud₂ κ (μ.map g) (ν.map g) b₁ := fun c k₁ k₂ hk => by
  rw [PMF.bind_map, PMF.bind_map]
  exact (h c (k₁ ∘ g) (k₂ ∘ g) fun x hx =>
    (hk (g x) (hg x hx).1).mono (dyadicErr_mono (Nat.add_le_add_left (hg x hx).2 c))).mono
    (dyadicErr_mono (by omega))

private theorem stepClose_shift {α β : Type} {Inv : α → Prop} {bud : α → ℕ} {κ b₀ : ℕ}
    {μ ν : PMF α} (d₀ : ℕ) (h : StepClose (β := β) Inv bud κ μ ν b₀) :
    StepClose (β := β) Inv (fun x => d₀ + bud x) κ μ ν (d₀ + b₀) := fun c k₁ k₂ hk => by
  simpa only [Nat.add_assoc] using
    h (c + d₀) k₁ k₂ fun x hx => by simpa only [Nat.add_assoc] using hk x hx

/-! ### Shared step-closeness lemmas for protocol and simulator -/

private def BhSameCore (s₀ s : BHState) : Prop :=
  s.pubA = s₀.pubA ∧ s.senderSent = s₀.senderSent ∧ s.pendingMsg = s₀.pendingMsg ∧
    s.corrupted = s₀.corrupted ∧ s.delivered = s₀.delivered

private def pubBBud (s : BHState) : ℕ := if s.pubB.isNone then 1 else 0

private theorem bhRecvDeriveSampled_eval (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) {wA : List Bool} {aElem : F.Carrier desc}
    (hdec : F.decode desc wA = some aElem) (s : BHState) :
    (bhRecvDeriveSampled F κ desc wA s).eval =
      (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map (bhDeriveState F desc aElem s) := by
  have henc := F.encode_eq_of_decode_eq_some hdec
  simp only [bhRecvDeriveSampled, ProbComp.eval_bind, ProbComp.eval_pure, henc, F.smul_encode]
  rfl

private theorem bhRecvDerive_stepClose {β : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) {wA : List Bool} {aElem : F.Carrier desc}
    (hdec : F.decode desc wA = some aElem) {s : BHState} (hs : bhSanitizeState F desc s = s)
    (hB : s.pubB.isNone = true) :
    StepClose (β := β) (fun t => bhSanitizeState F desc t = t ∧ BhSameCore s t) pubBBud κ
      (bhRecvDeriveSampled F κ desc wA s).eval (closeEval (bhRecvDerive F desc aElem s))
      (pubBBud s) := by
  have henc := F.encode_eq_of_decode_eq_some hdec
  rw [bhRecvDeriveSampled_eval F κ desc hdec s, closeEval_bhRecvDerive]
  refine stepClose_sampleExp F desc _ fun b _ => ⟨⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  · simpa only [bhDeriveState, ← henc, ← F.smul_encode] using
      bhSanitizeState_recvDerive hs (isElem_of_decode_eq_some hdec) b
  · simp [pubBBud, bhDeriveState, hB]

private theorem bhRecvStep_stepClose {β : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    StepClose (β := β) (fun p => bhSanitizeState F desc p.2 = p.2 ∧ BhSameCore s p.2)
      (fun p => pubBBud p.2) κ
      (bhRecvStepSampled F κ desc s).eval (closeEval (bhRecvStep F desc s)) (pubBBud s) := by
  have hs₁ := bhSanitizeState_withFlags hs true s.corrupted
  rcases s with ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩
  dsimp only [bhRecvStepSampled, bhRecvStep]
  by_cases hB : pB.isNone = true
  · simp only [hB, ↓reduceIte]
    cases dA with
    | none =>
      simp only [Option.bind_none, ProbComp.eval_pure, closeEval_pure]
      exact stepClose_pure ⟨hs₁, rfl, rfl, rfl, rfl, rfl⟩ le_rfl
    | some wA =>
      cases hdec : F.decode desc wA with
      | none =>
        simp only [isElem_of_decode_eq_none hdec, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, hdec, ProbComp.eval_pure, closeEval_pure]
        exact stepClose_pure ⟨hs₁, rfl, rfl, rfl, rfl, rfl⟩ le_rfl
      | some aElem =>
        simp only [isElem_of_decode_eq_some hdec, ↓reduceIte, Option.bind_some, hdec,
          ProbComp.eval_bind, closeEval_bind]
        exact stepClose_bind (bhRecvDerive_stepClose F κ desc hdec hs₁ hB) fun s₂ ⟨hsa, hsc⟩ => by
          simp only [ProbComp.eval_pure, closeEval_pure]
          exact stepClose_pure ⟨hsa, hsc⟩ le_rfl
  · simp only [eq_false hB, ↓reduceIte, ProbComp.eval_pure, closeEval_pure]
    exact stepClose_pure ⟨hs₁, rfl, rfl, rfl, rfl, rfl⟩ le_rfl

private theorem bhDeliverA_stepClose {β : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (w : List Bool) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    StepClose (β := β) (fun p => bhSanitizeState F desc p.2 = p.2 ∧ BhSameCore s p.2)
      (fun p => pubBBud p.2) κ
      (bhDeliverASampled F κ desc w s).eval (closeEval (bhDeliverA F desc w s)) (pubBBud s) := by
  dsimp only [bhDeliverASampled, bhDeliverA]
  by_cases hg : (s.deliveredA.isNone &&
      (decide (s.pubA = some w) || (s.pubA.isNone && decide ((0 : Fin 2) ∈ s.corrupted)))) = true
  · simp only [hg, ↓reduceIte]
    cases hdec : F.decode desc w with
    | none =>
      simp only [isElem_of_decode_eq_none hdec, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, closeEval_pure]
      exact stepClose_pure ⟨hs, rfl, rfl, rfl, rfl, rfl⟩ le_rfl
    | some aElem =>
      simp only [isElem_of_decode_eq_some hdec, ↓reduceIte]
      have hs₁ := bhSanitizeState_setDeliveredA hs (isElem_of_decode_eq_some hdec)
      by_cases ha : (s.recvActive && decide ((1 : Fin 2) ∉ s.corrupted) && s.pubB.isNone) = true
      · simp only [ha, ↓reduceIte, ProbComp.eval_bind, closeEval_bind]
        have hB := (Bool.and_eq_true _ _ |>.mp ha).2
        exact stepClose_bind (bhRecvDerive_stepClose F κ desc hdec hs₁ hB) fun s₂ ⟨hsa, hsc⟩ => by
          simp only [ProbComp.eval_pure, closeEval_pure]
          exact stepClose_pure ⟨hsa, hsc⟩ le_rfl
      · simp only [eq_false ha, ↓reduceIte, ProbComp.eval_pure, closeEval_pure]
        exact stepClose_pure ⟨hs₁, rfl, rfl, rfl, rfl, rfl⟩ le_rfl
  · simp only [eq_false hg, ↓reduceIte, ProbComp.eval_pure, closeEval_pure]
    exact stepClose_pure ⟨hs, rfl, rfl, rfl, rfl, rfl⟩ le_rfl

private theorem bhSenderStep_stepClose {β : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) {Inv : BHState → Prop} {bud : BHState → ℕ} (x : SmtInput) {s : BHState}
    (hfin : ∀ t, Inv t → Inv (bhFinishSender F desc t) ∧ bud (bhFinishSender F desc t) ≤ bud t)
    (hs : Inv s)
    (hdraw : ∀ w, (s.pendingMsg.isNone && !s.senderSent && F.isElem (desc, w)) = true →
      ∀ a < F.order desc,
        let s₁ := { s with
          pubA := some (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc))
          senderExp := some a, pendingMsg := some w }
        Inv s₁ ∧ bud s₁ + 1 ≤ bud s) :
    StepClose (β := β) (fun p => Inv p.2) (fun p => bud p.2) κ
      (bhSenderStepSampled F κ desc x s).eval (closeEval (bhSenderStep F desc x s)) (bud s) := by
  cases x with
  | recv =>
    simp only [bhSenderStepSampled, bhSenderStep, ProbComp.eval_pure, closeEval_pure,
      bhFinishSenderWord_eq]
    exact stepClose_pure (hfin s hs).1 (hfin s hs).2
  | send w =>
    dsimp only [bhSenderStepSampled, bhSenderStep]
    by_cases h : (s.pendingMsg.isNone && !s.senderSent && F.isElem (desc, w)) = true
    · simp only [h, ↓reduceIte, ProbComp.eval_bind, closeEval_bind, closeEval_sample,
        bhFinishSenderWord_eq, F.smul_encode]
      have hR : ∀ (μ : PMF ℕ) (f : ℕ → Option (List Bool) × BHState),
          μ.bind (fun a => closeEval (pure (f a))) = μ.map f := fun _ _ => by
        simp only [closeEval_pure]
        rfl
      rw [hR]
      refine stepClose_sampleExp F desc _ fun a ha => ?_
      obtain ⟨hI₁, hb₁⟩ := hdraw w h a ha
      obtain ⟨hIf, hbf⟩ := hfin _ hI₁
      exact ⟨hIf, (Nat.add_le_add_right hbf 1).trans hb₁⟩
    · simp only [eq_false h, ↓reduceIte, ProbComp.eval_pure, closeEval_pure, bhFinishSenderWord_eq]
      exact stepClose_pure (hfin s hs).1 (hfin s hs).2

private theorem bhFinishSender_fields (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) :
    let t := bhFinishSender F desc s
    t = s ∨ (t.pubA = s.pubA ∧ t.pubB = s.pubB ∧ t.senderSent = true ∧
      t.pendingMsg = none ∧ t.corrupted = s.corrupted) := by
  rcases s with ⟨pA, dA, pB, dB, pC, se, pm, ss, ra, rk, del, cor⟩
  dsimp only [bhFinishSender]
  split_ifs <;> try exact Or.inl rfl
  rcases se with _ | a <;> rcases pm with _ | wM <;> rcases dB with _ | wB <;> try exact Or.inl rfl
  dsimp only
  cases F.decode desc wM <;> cases F.decode desc wB <;> try exact Or.inl rfl
  exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem bhDeliverB_fields (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (s : BHState) :
    let t := bhDeliverB F desc w s
    BhSameCore s t ∧ t.pubB = s.pubB := by
  dsimp only [bhDeliverB]
  split_ifs <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem bhDeliverC_fields (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (s : BHState) :
    let t := bhDeliverC F desc w s
    t.pubA = s.pubA ∧ t.pubB = s.pubB ∧ t.senderSent = s.senderSent ∧
      t.pendingMsg = s.pendingMsg ∧ t.corrupted = s.corrupted := by
  dsimp only [bhDeliverC]
  split_ifs <;> try exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases s.recvKey.bind (F.decode desc) <;> cases F.decode desc w <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Protocol closeness (`2 / 2 ^ κ`) -/

private def bhProtoBudget (s : BHState) : ℕ :=
  (if s.pendingMsg.isNone && !s.senderSent then 1 else 0) + pubBBud s

private theorem bhProtoStep_fin {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    (t : BHState) (ht : bhSanitizeState F desc t = t) :
    bhSanitizeState F desc (bhFinishSender F desc t) = bhFinishSender F desc t ∧
      bhProtoBudget (bhFinishSender F desc t) ≤ bhProtoBudget t := by
  refine ⟨bhFinishSenderWord_eq F desc t ▸ bhSanitizeState_bhFinishSenderWord ht, ?_⟩
  rcases bhFinishSender_fields F desc t with heq | ⟨_, hB, hss, _, _⟩
  · simp [heq]
  · simp [bhProtoBudget, pubBBud, hB, hss]

private theorem bhProtoStep_lift {α β : Type} {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {κ : ℕ} {s : BHState} {μ ν : PMF (α × BHState)}
    (h : StepClose (β := β) (fun p => bhSanitizeState F desc p.2 = p.2 ∧ BhSameCore s p.2)
      (fun p => pubBBud p.2) κ μ ν (pubBBud s)) :
    StepClose (β := β) (fun p => bhSanitizeState F desc p.2 = p.2) (fun p => bhProtoBudget p.2) κ
      μ ν (bhProtoBudget s) := fun c k₁ k₂ hk =>
  stepClose_shift (if s.pendingMsg.isNone && !s.senderSent then 1 else 0) h c k₁ k₂
    fun p ⟨hsa, hsc⟩ => by simpa only [bhProtoBudget, hsc.2.1, hsc.2.2.1] using hk p hsa

private theorem bhProtoRouter_init (mode : CorruptionMode)
    (P : AdaptiveProtocol 2 SmtInput (List Bool) BHNetQ BHNetR BHView)
    (κ : ℕ) (C₀ : Finset (Fin 2)) (s₀ : (P.machine κ).State) (hinit : (P.machine κ).init = pure s₀)
    (s₁ : (P.machine κ).State) (happ : P.applyInitialCorruptions κ C₀ s₀ = s₁) :
    (adaptiveRouter mode P κ C₀).init.eval =
      PMF.pure { inner := s₁, corrupted := C₀, trace := fun i => [P.view κ i s₁] } := by
  simp only [adaptiveRouter, hinit, pure_bind, happ, ProbComp.eval_pure]

private def bhRouterSnap (rs : AdaptiveRouterState BHState BHView 2) (φ : BHState → BHState)
    (b : BHState) : AdaptiveRouterState BHState BHView 2 :=
  { inner := b, corrupted := rs.corrupted, trace := fun j => rs.trace j ++ [bhViewOf j (φ b)] }

private theorem bhProtoRouter_snap {R Q α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (rs : AdaptiveRouterState BHState BHView 2) (g : R → Q)
    {p₁ : ProbComp (R × BHState)} {p₂ : ProbOracleComp OracleSpec.empty (R × BHState)}
    {μ₁ μ₂ : ProbOracleComp OracleSpec.empty (Q × AdaptiveRouterState BHState BHView 2)}
    (h₁ : μ₁ = ProbOracleComp.sample p₁ >>= fun p =>
      pure (g p.1, bhRouterSnap rs (bhSanitizeState F (d κ)) p.2))
    (h₂ : μ₂ = p₂ >>= fun p => pure (g p.1, bhRouterSnap rs id p.2))
    (k₁ k₂ : Q × AdaptiveRouterState BHState BHView 2 → PMF α)
    (hk : ∀ r s, bhSanitizeState F (d κ) s.inner = s.inner →
      CloseTo (k₁ (r, s)) (k₂ (r, s)) (dyadicErr (bhProtoBudget s.inner) κ))
    (hsc : StepClose (β := α) (fun p => bhSanitizeState F (d κ) p.2 = p.2)
      (fun p => bhProtoBudget p.2) κ p₁.eval (closeEval p₂) (bhProtoBudget rs.inner)) :
    CloseTo ((closeEval μ₁).bind k₁) ((closeEval μ₂).bind k₂)
      (dyadicErr (bhProtoBudget rs.inner) κ) := by
  rw [h₁, h₂]
  simp only [closeEval_bind, closeEval_sample, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
  simpa only [Nat.zero_add] using hsc 0
    (fun p => k₁ (g p.1, bhRouterSnap rs (bhSanitizeState F (d κ)) p.2))
    (fun p => k₂ (g p.1, bhRouterSnap rs id p.2))
    fun p hp => by
      have hr : bhRouterSnap rs (bhSanitizeState F (d κ)) p.2 = bhRouterSnap rs id p.2 := by
        simp [bhRouterSnap, hp]
      rw [hr, Nat.zero_add]
      exact hk (g p.1) (bhRouterSnap rs id p.2) hp

private theorem bhProtoStep_party {β : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (i : Fin 2) (x : SmtInput) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    StepClose (β := β) (fun p => bhSanitizeState F desc p.2 = p.2) (fun p => bhProtoBudget p.2) κ
      (if i = 0 then bhSenderStepSampled F κ desc x s else bhRecvStepSampled F κ desc s).eval
      (closeEval (if i = 0 then bhSenderStep F desc x s else bhRecvStep F desc s))
      (bhProtoBudget s) := by
  split_ifs
  · refine bhSenderStep_stepClose F κ desc x bhProtoStep_fin hs fun w hw a ha => ⟨?_, ?_⟩
    · simpa only [F.smul_encode] using bhSanitizeState_senderInit hs ha
        (bhSanitizeOpt_some_of_isElem (Bool.and_eq_true _ _ |>.mp hw).2)
    · simp [bhProtoBudget, pubBBud, (Bool.and_eq_true _ _ |>.mp hw).1]
  · exact bhProtoStep_lift (bhRecvStep_stepClose F κ desc hs)

private theorem bhProtoStep_net {β : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (nq : BHNetQ) {s : BHState} (hs : bhSanitizeState F desc s = s) :
    StepClose (β := β) (fun p => bhSanitizeState F desc p.2 = p.2) (fun p => bhProtoBudget p.2) κ
      (bhNetStepSampled F κ desc nq s).eval (closeEval (bhNetStep F desc nq s))
      (bhProtoBudget s) := by
  cases nq with
  | leakA | leakB | leakC =>
    simp only [bhNetStepSampled, bhNetStep, ProbComp.eval_pure, closeEval_pure]
    exact stepClose_pure hs le_rfl
  | deliverA w => exact bhProtoStep_lift (bhDeliverA_stepClose F κ desc w hs)
  | deliverB w =>
    have hf := bhDeliverB_fields F desc w s
    simp only [bhNetStepSampled, bhNetStep, ProbComp.eval_pure, closeEval_pure]
    exact stepClose_pure (bhSanitizeState_bhDeliverB w hs)
      (by simp [bhProtoBudget, pubBBud, hf.1.2.1, hf.1.2.2.1, hf.2])
  | deliverC w =>
    have hf := bhDeliverC_fields F desc w s
    simp only [bhNetStepSampled, bhNetStep, ProbComp.eval_pure, closeEval_pure, bhDeliverCWord_eq]
    exact stepClose_pure (bhDeliverCWord_eq F desc w s ▸ bhSanitizeState_bhDeliverCWord w hs)
      (by simp [bhProtoBudget, pubBBud, hf.2.1, hf.2.2.1, hf.2.2.2.1])

private def bhCorruptOut (mode : CorruptionMode) (i : Fin 2)
    (rs : AdaptiveRouterState BHState BHView 2) :
    AdaptiveNetR (List Bool) BHNetR BHView × AdaptiveRouterState BHState BHView 2 :=
  let rs' : AdaptiveRouterState BHState BHView 2 :=
    { inner := { rs.inner with corrupted := insert i rs.inner.corrupted }
      corrupted := insert i rs.corrupted, trace := rs.trace }
  match mode with
  | .static => if i ∈ rs.corrupted then (.corrupt (some ⟨bhViewOf i rs.inner, none⟩), rs)
      else (.corrupt none, rs)
  | .adaptive => if i ∈ rs.corrupted then (.corrupt (some ⟨bhViewOf i rs.inner, none⟩), rs)
      else (.corrupt (some ⟨bhViewOf i rs'.inner, none⟩), rs')

private theorem bhProtoRouter_corrupt_eval (mode : CorruptionMode) (C : Finset (Fin 2)) (κ : ℕ)
    (i : Fin 2) (φ : BHState → BHState)
    (hdl : (q : Fin 2 × SmtInput ⊕ BHNetQ) → StateT BHState (ProbOracleComp OracleSpec.empty)
      (protocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR q))
    (rs : AdaptiveRouterState BHState BHView 2) (hφ : φ rs.inner = rs.inner) :
    let P : AdaptiveProtocol 2 SmtInput (List Bool) BHNetQ BHNetR BHView :=
      { machine := fun _ => { State := BHState, init := pure {}, handle := hdl }
        view := fun _ j s => bhViewOf j (φ s)
        onCorrupt := fun _ j s => { φ s with corrupted := insert j s.corrupted }
        memory := .erasing }
    φ { rs.inner with corrupted := insert i rs.inner.corrupted } =
        { rs.inner with corrupted := insert i rs.inner.corrupted } →
      ((adaptiveRouter mode P κ C).handle (.inr (.corrupt i))).run rs =
        pure (bhCorruptOut mode i rs) := by
  intro P hc
  cases mode <;> by_cases hi : i ∈ rs.corrupted <;>
    simp only [P, bhCorruptOut, adaptiveRouter, AdaptiveProtocol.corruptionReport, StateT.run,
      hi, ↓reduceIte, hφ, hc]
  all_goals rfl

private theorem bhProtoRouter_skip_eval (mode : CorruptionMode)
    (P : AdaptiveProtocol 2 SmtInput (List Bool) BHNetQ BHNetR BHView) (C : Finset (Fin 2)) (κ : ℕ)
    (rs : (adaptiveRouter mode P κ C).State) (i : Fin 2) (x : SmtInput) :
    (i ∈ rs.corrupted → ((adaptiveRouter mode P κ C).handle (.inl (.party i x))).run rs =
        pure (none, rs)) ∧
      (i ∉ rs.corrupted → ((adaptiveRouter mode P κ C).handle (.inr (.party i x))).run rs =
        pure (.party none, rs)) :=
  ⟨fun hi => by
      simp only [adaptiveRouter, StateT.run, hi, ↓reduceIte]
      rfl,
    fun hi => by
      simp only [adaptiveRouter, StateT.run, eq_false hi, ↓reduceIte]⟩

private theorem closeTo_eval_bhOTPChannelSampled_router (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp BHDummySpec α) :
    CloseTo ((adaptiveRouter mode (bhOTPChannelSampled F d) κ (C₀ κ)).run prog).eval
      ((adaptiveRouter mode (bhOTPChannel F d) κ (C₀ κ)).run prog).eval (2 / 2 ^ κ : ℝ≥0) := by
  refine (Machine.closeTo_eval_run (adaptiveRouter mode (bhOTPChannelSampled F d) κ (C₀ κ))
    (adaptiveRouter mode (bhOTPChannel F d) κ (C₀ κ))
    (fun s₁ s₂ => s₁ = s₂ ∧ bhSanitizeState F (d κ) s₁.inner = s₁.inner)
    (fun s => dyadicErr (bhProtoBudget s.inner) κ) (dyadicErr 2 κ) prog (fun k₁ k₂ hk => ?_)
    ?_).mono (by simp [dyadicErr])
  · let rs₀ : AdaptiveRouterState BHState BHView 2 :=
      { inner := { corrupted := C₀ κ }, corrupted := C₀ κ,
        trace := fun i => [bhViewOf i { corrupted := C₀ κ }] }
    exact pure_bind_closeTo (x := rs₀) (k₁ : AdaptiveRouterState BHState BHView 2 → PMF α) k₂
      (bhProtoRouter_init mode (bhOTPChannelSampled F d) κ (C₀ κ) {} rfl { corrupted := C₀ κ }
        (applyInitialCorruptions_bhOTPChannelSampled F d κ (C₀ κ)))
      (bhProtoRouter_init mode (bhOTPChannel F d) κ (C₀ κ) {} rfl { corrupted := C₀ κ }
        (applyInitialCorruptions_bhOTPChannel F d κ (C₀ κ)))
      (hk rs₀ rs₀ ⟨rfl, bhSanitizeState_empty F (d κ) (C₀ κ)⟩)
  · intro q (rs : AdaptiveRouterState BHState BHView 2) _ k₁ k₂ ⟨rfl, hI⟩ hk
    have hk' := fun r (s : AdaptiveRouterState BHState BHView 2) hs => hk r s s ⟨rfl, hs⟩
    have mkP := fun (r : BHDummySpec q) (rs' : AdaptiveRouterState BHState BHView 2)
        (h₁ : ((adaptiveRouter mode (bhOTPChannelSampled F d) κ (C₀ κ)).handle q).run rs =
          pure (r, rs'))
        (h₂ : ((adaptiveRouter mode (bhOTPChannel F d) κ (C₀ κ)).handle q).run rs =
          pure (r, rs')) hs =>
      pure_bind_closeTo (x := (r, rs')) k₁ k₂ ((congrArg closeEval h₁).trans (closeEval_pure _))
        ((congrArg closeEval h₂).trans (closeEval_pure _)) (hk' r rs' hs)
    rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
    · by_cases hi : i ∈ rs.corrupted
      · exact mkP none rs ((bhProtoRouter_skip_eval ..).1 hi) ((bhProtoRouter_skip_eval ..).1 hi) hI
      · exact bhProtoRouter_snap F d κ rs id
          (by simp only [adaptiveRouter, bhOTPChannelSampled, AdaptiveProtocol.recordSnapshot,
                StateT.run, StateT.mk, eq_false hi, ↓reduceIte, hI, bhRouterSnap]
              rfl)
          (by simp only [adaptiveRouter, bhOTPChannel, AdaptiveProtocol.recordSnapshot,
                StateT.run, eq_false hi, ↓reduceIte, bhRouterSnap, id_eq]
              rfl)
          k₁ k₂ hk' (bhProtoStep_party F κ (d κ) i x hI)
    · exact mkP rs.corrupted rs rfl rfl hI
    · by_cases hi : i ∈ rs.corrupted
      · exact bhProtoRouter_snap F d κ rs .party
          (by simp only [adaptiveRouter, bhOTPChannelSampled, AdaptiveProtocol.recordSnapshot,
                StateT.run, StateT.mk, hi, ↓reduceIte, hI, bhRouterSnap])
          (by simp only [adaptiveRouter, bhOTPChannel, AdaptiveProtocol.recordSnapshot,
                StateT.run, hi, ↓reduceIte, bhRouterSnap, id_eq])
          k₁ k₂ hk' (bhProtoStep_party F κ (d κ) i x hI)
      · exact mkP (.party none) rs
          ((bhProtoRouter_skip_eval ..).2 hi) ((bhProtoRouter_skip_eval ..).2 hi) hI
    · have hc := bhSanitizeState_withFlags hI rs.inner.recvActive (insert i rs.inner.corrupted)
      exact (mkP (bhCorruptOut mode i rs).1 (bhCorruptOut mode i rs).2
        (bhProtoRouter_corrupt_eval mode (C₀ κ) κ i (bhSanitizeState F (d κ)) _ rs hI hc)
        (bhProtoRouter_corrupt_eval mode (C₀ κ) κ i id _ rs rfl rfl)
        (by cases mode <;> by_cases hi : i ∈ rs.corrupted <;> simp [bhCorruptOut, hi, hI, hc])).mono
        (dyadicErr_mono (by cases mode <;> by_cases hi : i ∈ rs.corrupted <;>
          simp [bhCorruptOut, hi, bhProtoBudget, pubBBud]))
    · exact bhProtoRouter_snap F d κ rs .net
        (by simp only [adaptiveRouter, bhOTPChannelSampled, AdaptiveProtocol.recordSnapshot,
              StateT.run, StateT.mk, hI, bhRouterSnap])
        (by simp only [adaptiveRouter, bhOTPChannel, AdaptiveProtocol.recordSnapshot,
              StateT.run, bhRouterSnap, id_eq])
        k₁ k₂ hk' (bhProtoStep_net F κ (d κ) nq hI)

/-- Original result in this library's model: `bhOTPChannelSampled F d` is within statistical
distance `2 / 2 ^ κ` of `bhOTPChannel F d` for every corruption mode, adaptive adversary `A`,
environment `Z` (with no query bound), security parameter `κ`, and auxiliary input `z`. -/
theorem closeTo_eval_adaptiveExec_bhOTPChannelSampled (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    CloseTo (adaptiveExec mode (bhOTPChannelSampled F d) A Z κ z).eval
      (adaptiveExec mode (bhOTPChannel F d) A Z κ z).eval (2 / 2 ^ κ : ℝ≥0) := by
  rw [adaptiveExec_eq_adaptiveExec_dummy mode (bhOTPChannelSampled F d),
    adaptiveExec_eq_adaptiveExec_dummy mode (bhOTPChannel F d),
    adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary]
  exact closeTo_eval_bhOTPChannelSampled_router mode F d A.initial κ
    (absorbAdaptiveAdversary A Z κ z)

/-! ### Simulator closeness (`3 / 2 ^ κ`, and `2 / 2 ^ κ` when `C₀ κ ≠ ∅`) -/

private structure SimSampleInv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (st : BHSimState) (rs : BHFsmtRS F d κ) : Prop where
  sec : rs.inner.smt.secParam = κ
  san : bhSanitizeState F (d κ) st.bh = st.bh
  cor : st.bh.corrupted = rs.corrupted
  msgValid : ∀ w, rs.inner.smt.msg = some w → F.isElem (d κ, w) = true
  pubA_ok : st.bh.pubA.isSome = true → st.bh.senderSent = true ∨
    ((0 : Fin 2) ∉ st.bh.corrupted ∧ rs.inner.smt.msg.isSome = true) ∨
    ((0 : Fin 2) ∈ st.bh.corrupted ∧ st.bh.pendingMsg.isSome = true)

private def bhSimBudgetRest (bh : BHState) : ℕ :=
  (if bh.pubA.isNone then 1 else 0) + (if !bh.senderSent && decide (bh.corrupted = ∅) then 1 else 0)

private def bhSimBudgetCount (st : BHSimState) : ℕ :=
  bhSimBudgetRest st.bh + pubBBud st.bh

private theorem SimSampleInv.sanOpt_msg {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) :
    bhSanitizeOpt F (d κ) rs.inner.smt.msg = rs.inner.smt.msg := by
  cases hm : rs.inner.smt.msg with
  | none => rfl
  | some w => exact bhSanitizeOpt_some_of_isElem (hI.msgValid w hm)

private theorem SimSampleInv.sanOpt_reveal {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs)
    (sc : Bool) (i : Fin 2) :
    bhSanitizeOpt F (d κ) (fsmtGroupReveal κ { rs.inner with senderCorrupt := sc } i) =
      fsmtGroupReveal κ { rs.inner with senderCorrupt := sc } i := by
  dsimp only [fsmtGroupReveal]
  split_ifs <;> first | exact hI.sanOpt_msg | rfl

private theorem SimSampleInv.withBh {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) (bh : BHState)
    (hsan : bhSanitizeState F (d κ) bh = bh)
    (hf : bh.pubA = st.bh.pubA ∧ bh.senderSent = st.bh.senderSent ∧
      bh.pendingMsg = st.bh.pendingMsg ∧ bh.corrupted = st.bh.corrupted) :
    SimSampleInv F d κ { st with bh := bh } rs ∧ bhSimBudgetRest bh = bhSimBudgetRest st.bh :=
  ⟨⟨hI.sec, hsan, hf.2.2.2.trans hI.cor, hI.msgValid,
    by simpa only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2] using hI.pubA_ok⟩,
   by simp only [bhSimBudgetRest, hf.1, hf.2.1, hf.2.2.2]⟩

private theorem SimSampleInv.finish {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) :
    SimSampleInv F d κ { st with bh := bhFinishSender F (d κ) st.bh } rs ∧
      bhSimBudgetCount { st with bh := bhFinishSender F (d κ) st.bh } ≤ bhSimBudgetCount st := by
  have hsan := bhFinishSenderWord_eq F (d κ) st.bh ▸ bhSanitizeState_bhFinishSenderWord hI.san
  rcases bhFinishSender_fields F (d κ) st.bh with heq | ⟨hA, hB, hss, _, hcor⟩
  · simpa only [heq] using And.intro hI le_rfl
  · refine ⟨⟨hI.sec, hsan, hcor.trans hI.cor, hI.msgValid, fun _ => Or.inl hss⟩, ?_⟩
    simp [bhSimBudgetCount, bhSimBudgetRest, pubBBud, hA, hB, hss]

private theorem SimSampleInv.backdoor {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs)
    (q : SmtBackdoor) :
    SimSampleInv F d κ st ((fsmtGroupAdaptive F d).recordSnapshot κ
      (AdaptiveSmtState.backdoor q rs.inner).2 rs.corrupted rs.trace) := by
  cases q <;>
    dsimp only [AdaptiveProtocol.recordSnapshot, AdaptiveSmtState.backdoor, SmtState.backdoor]
  · exact ⟨hI.sec, hI.san, hI.cor, hI.msgValid, hI.pubA_ok⟩
  · exact ⟨hI.sec, hI.san, hI.cor, hI.msgValid, hI.pubA_ok⟩
  · by_cases hl : rs.inner.smt.live = true <;> simp only [hl, ↓reduceIte] <;>
      exact ⟨hI.sec, hI.san, hI.cor, hI.msgValid, hI.pubA_ok⟩

private theorem SimSampleInv.smtInput {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) (i : Fin 2)
    (x : SmtInput) :
    SimSampleInv F d κ st ((fsmtGroupAdaptive F d).recordSnapshot κ
      (AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) i x rs.inner).2
      rs.corrupted rs.trace) := by
  have hlive (smt : SmtState) (hs : smt.secParam = κ)
      (hm : ∀ w, smt.msg = some w → F.isElem (d κ, w) = true)
      (hp : rs.inner.smt.msg.isSome = true → smt.msg.isSome = true) :
      SimSampleInv F d κ st ((fsmtGroupAdaptive F d).recordSnapshot κ
        { rs.inner with smt := if smt.armed && smt.msg.isSome then { smt with live := true }
          else smt } rs.corrupted rs.trace) := by
    by_cases h : (smt.armed && smt.msg.isSome) = true <;> simp only [h, ↓reduceIte] <;>
      exact ⟨hs, hI.san, hI.cor, hm,
        fun hpA => (hI.pubA_ok hpA).imp_right (Or.imp_left fun hc => ⟨hc.1, hp hc.2⟩)⟩
  dsimp only [AdaptiveSmtState.input]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases x with
    | recv => exact hlive rs.inner.smt hI.sec hI.msgValid id
    | send m =>
      by_cases hg : ((rs.inner.smt.msg.isNone || (rs.inner.senderCorrupt && !rs.inner.smt.live &&
          !rs.inner.smt.delivered)) && F.isElem (d rs.inner.smt.secParam, m)) = true
      · simp only [hg, ↓reduceIte]
        have he : F.isElem (d κ, m) = true := hI.sec ▸ (Bool.and_eq_true _ _ |>.mp hg).2
        exact hlive { rs.inner.smt with msg := some m } hI.sec
          (fun _ hu => Option.some.inj hu ▸ he) (fun _ => rfl)
      · simp only [eq_false hg, ↓reduceIte]
        exact hlive rs.inner.smt hI.sec hI.msgValid id
  · simp only [eq_false hi0, ↓reduceIte, AdaptiveProtocol.recordSnapshot]
    exact ⟨hI.sec, hI.san, hI.cor, hI.msgValid, hI.pubA_ok⟩

private theorem SimSampleInv.senderInit {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs)
    {a : ℕ} (ha : a < F.order (d κ)) {pm : Option (List Bool)}
    (hpm : bhSanitizeOpt F (d κ) pm = pm) (hA : st.bh.pubA.isNone = true)
    (hpok : ((0 : Fin 2) ∉ st.bh.corrupted ∧ rs.inner.smt.msg.isSome = true) ∨
      ((0 : Fin 2) ∈ st.bh.corrupted ∧ pm.isSome = true)) :
    let bh₁ : BHState := { st.bh with
      pubA := some (F.encode (d κ) ((a : ZMod (F.order (d κ))) • F.generator (d κ)))
      senderExp := some a, pendingMsg := pm }
    SimSampleInv F d κ { st with bh := bh₁ } rs ∧
      bhSimBudgetCount { st with bh := bh₁ } + 1 ≤ bhSimBudgetCount st := by
  refine ⟨⟨hI.sec, ?_, hI.cor, hI.msgValid, fun _ => Or.inr hpok⟩, ?_⟩
  · simpa only [F.smul_encode] using bhSanitizeState_senderInit hI.san ha hpm
  · simp [bhSimBudgetCount, bhSimBudgetRest, pubBBud, hA]

private theorem SimSampleInv.setCorrupt1 {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs)
    {rk del : Option (List Bool)} (hrk : bhSanitizeOpt F (d κ) rk = rk)
    (hdel : bhSanitizeOpt F (d κ) del = del) (lz sd : Bool) :
    let st' : BHSimState := {
      bh := { st.bh with corrupted := insert 1 st.bh.corrupted, recvKey := rk, delivered := del }
      lazyRecvKey := lz, simDelivered := sd }
    SimSampleInv F d κ st' { rs with corrupted := insert 1 rs.corrupted } ∧
      bhSimBudgetCount st' ≤ bhSimBudgetCount st := by
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  have hne := (Finset.insert_nonempty (1 : Fin 2) st.bh.corrupted).ne_empty
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, _, _⟩ := bhSanitizeState_iff.mp hI.san
  refine ⟨⟨hI.sec, bhSanitizeState_with s1 s2 s3 s4 s5 s6 s7 hrk hdel, by simp [hI.cor],
    hI.msgValid, fun hpA => by simpa [h10] using hI.pubA_ok hpA⟩, ?_⟩
  simp [bhSimBudgetCount, bhSimBudgetRest, pubBBud, hne]

private theorem SimSampleInv.withFlags {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs)
    (lz sd : Bool) : SimSampleInv F d κ { st with lazyRecvKey := lz, simDelivered := sd } rs :=
  ⟨hI.sec, hI.san, hI.cor, hI.msgValid, hI.pubA_ok⟩

private theorem bhEvalFsmtNet_sample {α : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ : ℕ} {C₀ : Finset (Fin 2)} (p : ProbComp α) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (ProbOracleComp.sample p) rs = p.eval.map (·, rs) := by
  rw [← bind_pure (ProbOracleComp.sample (spec := FsmtNetSpec) p)]
  exact bhEvalFsmtNet_sample_pure (F := F) (d := d) (κ := κ) (C₀ := C₀) p id rs

private theorem bhSimStep_liftCore {α γ β : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) {μ ν : PMF (α × BHState)} (g : α → BHState → γ)
    {Inv : γ → BHFsmtRS F d κ → Prop} {bud : γ → ℕ}
    (h : StepClose (β := β) (fun p => bhSanitizeState F (d κ) p.2 = p.2 ∧ BhSameCore st.bh p.2)
      (fun p => pubBBud p.2) κ μ ν (pubBBud st.bh))
    (hg : ∀ (p : α × BHState), SimSampleInv F d κ { st with bh := p.2 } rs →
      Inv (g p.1 p.2) rs ∧ bud (g p.1 p.2) ≤ bhSimBudgetCount { st with bh := p.2 }) :
    StepClose (β := β) (fun q => Inv q.1 q.2) (fun q => bud q.1) κ
      (μ.map fun p : α × BHState => (g p.1 p.2, rs))
      (ν.map fun p : α × BHState => (g p.1 p.2, rs)) (bhSimBudgetCount st) :=
  stepClose_map (fun p : α × BHState => (g p.1 p.2, rs))
    (stepClose_shift (bhSimBudgetRest st.bh) h) le_rfl fun (p : α × BHState) ⟨hsa, hsc⟩ => by
      obtain ⟨hI', hb'⟩ := hI.withBh p.2 hsa ⟨hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1⟩
      obtain ⟨hIg, hbg⟩ := hg p hI'
      exact ⟨hIg, hbg.trans (by simp [bhSimBudgetCount, hb'])⟩

private theorem bhSimSyncRecv_eq {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {C₀ : Finset (Fin 2)} (sm : SmtStatus) (bh : BHState) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (bhSimSyncRecvSampled F κ (d κ) sm bh) rs =
      (if (1 : Fin 2) ∉ bh.corrupted && sm.receiverActive then
        (bhRecvStepSampled F κ (d κ) bh).eval.map fun p => (p.2, rs)
      else PMF.pure (bh, rs)) ∧
    bhEvalFsmtNet F d κ C₀ (bhSimSyncRecv F (d κ) sm bh) rs =
      (if (1 : Fin 2) ∉ bh.corrupted && sm.receiverActive then
        (closeEval (bhRecvStep F (d κ) bh)).map fun p => (p.2, rs)
      else PMF.pure (bh, rs)) := by
  dsimp only [bhSimSyncRecvSampled, bhSimSyncRecv, bhRecvStep]
  by_cases h1 : ((1 : Fin 2) ∉ bh.corrupted && sm.receiverActive) = true
  · simp only [h1, ↓reduceIte, bhEvalFsmtNet_sample, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def, true_and]
    by_cases hB : bh.pubB.isNone = true
    · simp only [hB, ↓reduceIte]
      cases bh.deliveredA.bind (F.decode (d κ)) with
      | none => simp [bhEvalFsmtNet_pure, closeEval_pure]
      | some aElem =>
        simp [bhEvalFsmtNet_recvDerive, closeEval_bhRecvDerive,
          Function.comp_def, PMF.map_comp, bhDeriveState]
    · simp only [hB, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure, closeEval_pure,
        PMF.pure_map]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure, and_self]

private theorem bhSimBody_party0_eq {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {C₀ : Finset (Fin 2)} (x : SmtInput) (st : BHSimState) (h0 : (0 : Fin 2) ∈ st.bh.corrupted)
    (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (bhSimBodySampled F κ (d κ) (.party 0 x) st) rs =
      (bhSenderStepSampled F κ (d κ) x st.bh).eval.map
        (fun p => ((.party p.1, { st with bh := p.2 }), rs)) ∧
    bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) (.party 0 x) st) rs =
      (closeEval (bhSenderStep F (d κ) x st.bh)).map
        (fun p => ((.party p.1, { st with bh := p.2 }), rs)) := by
  simp only [bhSimBodySampled, bhSimBody, h0, ↓reduceIte, bhEvalFsmtNet_sample_pure, true_and]
  cases x with
  | recv => simp [bhSenderStep, bhEvalFsmtNet_pure, closeEval_pure]
  | send w =>
    dsimp only [bhSenderStep]
    by_cases h : (st.bh.pendingMsg.isNone && !st.bh.senderSent && F.isElem (d κ, w)) = true
    · simp only [h, ↓reduceIte, bhEvalFsmtNet_sample_pure, closeEval_bind, closeEval_sample,
        closeEval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure, closeEval_pure,
        PMF.pure_map]

private theorem bhSimBody_party1_eq {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {C₀ : Finset (Fin 2)} (i : Fin 2) (x : SmtInput) (st : BHSimState)
    (hi : i ∈ st.bh.corrupted) (hi0 : i ≠ 0) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (bhSimBodySampled F κ (d κ) (.party i x) st) rs =
      (bhRecvStepSampled F κ (d κ) st.bh).eval.map
        (fun p => ((.party p.1, { st with bh := p.2 }), rs)) ∧
    bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) (.party i x) st) rs =
      (closeEval (bhRecvStep F (d κ) st.bh)).map
        (fun p => ((.party p.1, { st with bh := p.2 }), rs)) := by
  simp only [bhSimBodySampled, bhSimBody, hi, hi0, ↓reduceIte, bhEvalFsmtNet_sample_pure,
    true_and]
  dsimp only [bhRecvStep]
  by_cases hB : st.bh.pubB.isNone = true
  · simp only [hB, ↓reduceIte]
    cases st.bh.deliveredA.bind (F.decode (d κ)) with
    | none => simp only [bhEvalFsmtNet_pure, closeEval_pure, PMF.pure_map]
    | some aElem =>
      simp only [bhEvalFsmtNet_bind, bhEvalFsmtNet_recvDerive, bhEvalFsmtNet_pure, closeEval_bind,
        closeEval_bhRecvDerive, closeEval_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
        Function.comp_def]
      rfl
  · simp only [hB, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure, closeEval_pure,
      PMF.pure_map]

private theorem bhSimBody_deliverA_eq {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {C₀ : Finset (Fin 2)} (w : List Bool) (st : BHSimState) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (bhSimBodySampled F κ (d κ) (.net (.deliverA w)) st) rs =
      (bhDeliverASampled F κ (d κ) w st.bh).eval.map
        (fun p => ((.net p.1, { st with bh := p.2 }), rs)) ∧
    bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) (.net (.deliverA w)) st) rs =
      (closeEval (bhDeliverA F (d κ) w st.bh)).map
        (fun p => ((.net p.1, { st with bh := p.2 }), rs)) := by
  simp only [bhSimBodySampled, bhSimBody, bhEvalFsmtNet_sample_pure, true_and]
  dsimp only [bhDeliverA]
  by_cases hg : (st.bh.deliveredA.isNone && (decide (st.bh.pubA = some w) ||
      (st.bh.pubA.isNone && decide ((0 : Fin 2) ∈ st.bh.corrupted)))) = true
  · simp only [hg, ↓reduceIte]
    cases F.decode (d κ) w with
    | none => simp [bhEvalFsmtNet_pure, closeEval_pure]
    | some aElem =>
      by_cases ha : (st.bh.recvActive && decide ((1 : Fin 2) ∉ st.bh.corrupted) &&
          st.bh.pubB.isNone) = true
      · simp only [ha, ↓reduceIte, bhEvalFsmtNet_bind, bhEvalFsmtNet_recvDerive, bhEvalFsmtNet_pure,
          closeEval_bind, closeEval_bhRecvDerive, closeEval_pure, PMF.bind_map, PMF.map_bind,
          PMF.pure_map, Function.comp_def]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure, closeEval_pure,
          PMF.pure_map]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, bhEvalFsmtNet_pure, closeEval_pure,
      PMF.pure_map]

private theorem bhSimDeliver_recv1_san {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) :
    let out := (AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) 1 .recv
      (AdaptiveSmtState.backdoor .deliver rs.inner).2).1
    bhSanitizeOpt F (d κ) out = out := by
  simp only [AdaptiveSmtState.input, AdaptiveSmtState.backdoor, SmtState.backdoor,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  split_ifs <;> first | exact hI.sanOpt_msg | rfl

private theorem bhSimStep_syncSender {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) :
    let sm := (AdaptiveSmtState.backdoor .status rs.inner).1
    let rs₀ := (fsmtGroupAdaptive F d).recordSnapshot κ
      (AdaptiveSmtState.backdoor .status rs.inner).2 rs.corrupted rs.trace
    StepClose (β := β) (fun p => SimSampleInv F d κ { st with bh := p.1 } p.2)
      (fun p => bhSimBudgetCount { st with bh := p.1 }) κ
      (bhEvalFsmtNet F d κ C₀ (bhSimSyncSenderSampled F κ (d κ) sm st.bh) rs₀)
      (bhEvalFsmtNet F d κ C₀ (bhSimSyncSender F (d κ) sm st.bh) rs₀) (bhSimBudgetCount st) := by
  have hI₀ := hI.backdoor .status
  dsimp only [bhSimSyncSenderSampled, bhSimSyncSender]
  split_ifs with h
  · obtain ⟨⟨h0, hsub⟩, hA⟩ : ((0 : Fin 2) ∉ st.bh.corrupted ∧ rs.inner.smt.msg.isSome = true) ∧
        st.bh.pubA.isNone = true := by
      simpa [AdaptiveSmtState.backdoor, SmtState.backdoor, Bool.and_eq_true] using h
    simp only [bhEvalFsmtNet_sample_pure, F.smul_encode]
    exact stepClose_sampleExp F (d κ) _ fun a ha =>
      hI₀.senderInit ha (bhSanitizeState_iff.mp hI.san).2.2.2.2.2.2.1 hA (Or.inl ⟨h0, hsub⟩)
  · simp only [bhEvalFsmtNet_pure]
    exact stepClose_pure hI₀ le_rfl

private abbrev SimClose {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (μ ν : PMF (BHSimState × BHFsmtRS F d κ)) (b₀ : ℕ) : Prop :=
  StepClose (β := β) (fun p => SimSampleInv F d κ p.1 p.2) (fun p => bhSimBudgetCount p.1) κ μ ν b₀

private abbrev SimResClose {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ)
    (μ ν : PMF ((AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) × BHFsmtRS F d κ))
    (b₀ : ℕ) : Prop :=
  StepClose (β := β) (fun p => SimSampleInv F d κ p.1.2 p.2) (fun p => bhSimBudgetCount p.1.2)
    κ μ ν b₀

private theorem simPureEval {β : Type} {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C₀ : Finset (Fin 2)} {r : AdaptiveNetR (List Bool) BHNetR BHView} {st : BHSimState}
    {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) (b₀ : ℕ := bhSimBudgetCount st)
    (hb : bhSimBudgetCount st ≤ b₀ := by exact le_rfl) :
    SimResClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (pure (r, st)) rs)
      (bhEvalFsmtNet F d κ C₀ (pure (r, st)) rs) b₀ := by
  simp only [bhEvalFsmtNet_pure]
  exact stepClose_pure
    (Inv := fun p : (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) × BHFsmtRS F d κ =>
      SimSampleInv F d κ p.1.2 p.2)
    (bud := fun p : (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) × BHFsmtRS F d κ =>
      bhSimBudgetCount p.1.2) (x := ((r, st), rs)) hI hb

private theorem simBackdoorEval {β : Type} {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ b₀ : ℕ} {C₀ : Finset (Fin 2)} (q : SmtBackdoor)
    {r : AdaptiveNetR (List Bool) BHNetR BHView} {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st ((fsmtGroupAdaptive F d).recordSnapshot κ
      (AdaptiveSmtState.backdoor q rs.inner).2 rs.corrupted rs.trace))
    (hb : bhSimBudgetCount st ≤ b₀) :
    let prog : ProbOracleComp FsmtNetSpec _ := queryNet (.net q) >>= fun _ => pure (r, st)
    SimResClose (β := β) F d κ (bhEvalFsmtNet F d κ C₀ prog rs)
      (bhEvalFsmtNet F d κ C₀ prog rs) b₀ := by
  simp only [bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor, PMF.pure_bind, bhEvalFsmtNet_pure]
  exact stepClose_pure
    (Inv := fun p : (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) × BHFsmtRS F d κ =>
      SimSampleInv F d κ p.1.2 p.2)
    (bud := fun p : (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) × BHFsmtRS F d κ =>
      bhSimBudgetCount p.1.2) hI hb

private theorem simWithBhBud {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) (bh : BHState)
    (hsan : bhSanitizeState F (d κ) bh = bh)
    (hf : bh.pubA = st.bh.pubA ∧ bh.senderSent = st.bh.senderSent ∧
      bh.pendingMsg = st.bh.pendingMsg ∧ bh.corrupted = st.bh.corrupted)
    (hB : bh.pubB = st.bh.pubB) :
    SimSampleInv F d κ { st with bh := bh } rs ∧
      bhSimBudgetCount { st with bh := bh } ≤ bhSimBudgetCount st :=
  let ⟨hI', hb'⟩ := hI.withBh bh hsan hf
  ⟨hI', by simp [bhSimBudgetCount, pubBBud, hb', hB]⟩

private theorem bhSimStep_liftRes {α β : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ : ℕ} {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) (tag : α → AdaptiveNetR (List Bool) BHNetR BHView)
    {μ ν : PMF (α × BHState)}
    (h : StepClose (β := β) (fun p => bhSanitizeState F (d κ) p.2 = p.2 ∧ BhSameCore st.bh p.2)
      (fun p => pubBBud p.2) κ μ ν (pubBBud st.bh)) :
    SimResClose (β := β) F d κ
      (μ.map fun p : α × BHState => ((tag p.1, { st with bh := p.2 }), rs))
      (ν.map fun p : α × BHState => ((tag p.1, { st with bh := p.2 }), rs))
      (bhSimBudgetCount st) :=
  @bhSimStep_liftCore α (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) β F d κ st rs hI μ ν
    (fun r b => (tag r, { st with bh := b })) (fun q rs' => SimSampleInv F d κ q.2 rs')
    (fun q => bhSimBudgetCount q.2) h fun _ hp => ⟨hp, le_rfl⟩

private theorem simStep_deliverRecv1 {α β : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ b₀ : ℕ} {C₀ : Finset (Fin 2)} (getSt : α → BHSimState)
    {rs : BHFsmtRS F d κ} (h1 : (1 : Fin 2) ∈ rs.corrupted) (f g : Option (List Bool) → α) :
    let rs₁ := (fsmtGroupAdaptive F d).recordSnapshot κ
      (AdaptiveSmtState.backdoor .deliver rs.inner).2 rs.corrupted rs.trace
    let inp := AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) 1 .recv rs₁.inner
    let rs₂ := (fsmtGroupAdaptive F d).recordSnapshot κ inp.2 rs₁.corrupted rs₁.trace
    let mk (h : Option (List Bool) → α) : ProbOracleComp FsmtNetSpec α :=
      queryNet (.net .deliver) >>= fun _ => queryNet (.party 1 .recv) >>= fun rM =>
        pure (h (fsmtPartyOutOf rM))
    f inp.1 = g inp.1 → SimSampleInv F d κ (getSt (g inp.1)) rs₂ →
      bhSimBudgetCount (getSt (g inp.1)) ≤ b₀ →
      StepClose (β := β) (fun p : α × BHFsmtRS F d κ => SimSampleInv F d κ (getSt p.1) p.2)
        (fun p => bhSimBudgetCount (getSt p.1)) κ
        (bhEvalFsmtNet F d κ C₀ (mk f) rs) (bhEvalFsmtNet F d κ C₀ (mk g) rs) b₀ := by
  intro rs₁ inp rs₂ mk heq hI hb
  have ev (h : Option (List Bool) → α) :
      bhEvalFsmtNet F d κ C₀ (mk h) rs = PMF.pure (h inp.1, rs₂) := by
    simp only [mk, bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor, PMF.pure_bind]
    rw [bhEvalFsmtNet_party_mem 1 .recv _ (by simpa [AdaptiveProtocol.recordSnapshot] using h1)]
    simp only [PMF.pure_bind, fsmtPartyOutOf, bhEvalFsmtNet_pure, inp, rs₁, rs₂]
  rw [ev f, ev g, heq]
  exact stepClose_pure hI hb

private theorem bhSimStep_syncDeliver {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) (sm : SmtStatus) (st : BHSimState)
    {bh : BHState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ { st with bh := bh } rs) :
    SimClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (bhSimSyncDeliverSampled F κ (d κ) sm st bh) rs)
      (bhEvalFsmtNet F d κ C₀ (bhSimSyncDeliver F (d κ) sm st bh) rs)
      (bhSimBudgetCount { st with bh := bh }) := by
  dsimp only [bhSimSyncDeliverSampled, bhSimSyncDeliver]
  by_cases h : ((0 : Fin 2) ∉ bh.corrupted && sm.live && !bh.senderSent) = true
  · obtain ⟨⟨h0, _⟩, hss⟩ : ((0 : Fin 2) ∉ bh.corrupted ∧ sm.live = true) ∧ bh.senderSent = false :=
      by simpa [Bool.and_eq_true] using h
    simp only [eq_true h, ↓reduceIte]
    by_cases h1 : (1 : Fin 2) ∉ bh.corrupted
    · have hem : bh.corrupted = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun j => by fin_cases j <;> assumption
      simp only [eq_true h1, ↓reduceIte, bhEvalFsmtNet_sample_pure, F.smul_encode]
      exact stepClose_sampleExp F (d κ) _ fun z _ => ⟨⟨hI.sec,
        bhSanitizeState_setLazyPubC hI.san (bhSanitizeOpt_some_of_isElem (F.isElem_encode _ _)),
        hI.cor, hI.msgValid, fun _ => Or.inl rfl⟩,
        by simp [bhSimBudgetCount, bhSimBudgetRest, pubBBud, hss, hem]⟩
    · have hI₃ := (hI.backdoor .deliver).smtInput 1 .recv
      have hIp : SimSampleInv F d κ { st with bh := { bh with pendingMsg := _ } } _ :=
        ⟨hI₃.sec, bhSanitizeState_setPendingMsg hI.san (bhSimDeliver_recv1_san hI), hI₃.cor,
          hI₃.msgValid,
          fun hpA => (hI₃.pubA_ok hpA).imp_right (Or.imp_right fun hc => absurd hc.1 h0)⟩
      simp only [eq_false h1, ↓reduceIte]
      exact simStep_deliverRecv1 id (hI.cor ▸ not_not.mp h1)
        (fun m => { st with
          bh := bhFinishSenderWord F (d κ) { bh with pendingMsg := bhSanitizeOpt F (d κ) m } })
        (fun m => { st with bh := bhFinishSender F (d κ) { bh with pendingMsg := m } })
        (by simp only [AdaptiveProtocol.recordSnapshot, bhSimDeliver_recv1_san hI,
          bhFinishSenderWord_eq]) hIp.finish.1 hIp.finish.2
  · simp only [eq_false h, ↓reduceIte, bhEvalFsmtNet_pure]
    exact stepClose_pure hI le_rfl

private theorem bhSimStep_party0 {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2)) (x : SmtInput) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) (hi : (0 : Fin 2) ∈ st.bh.corrupted) :
    SimResClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (bhSimBodySampled F κ (d κ) (.party 0 x) st) rs)
      (bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) (.party 0 x) st) rs) (bhSimBudgetCount st) := by
  rw [(bhSimBody_party0_eq x st hi rs).1, (bhSimBody_party0_eq x st hi rs).2]
  refine stepClose_map _ (bhSenderStep_stepClose F κ (d κ)
    (Inv := fun bh => SimSampleInv F d κ { st with bh := bh } rs)
    (bud := fun bh => bhSimBudgetCount { st with bh := bh }) x
    (fun _ ht => ht.finish) hI fun w hw a ha => ?_) le_rfl fun _ h => ⟨h, le_rfl⟩
  obtain ⟨⟨hpm, hss⟩, hwe⟩ : (st.bh.pendingMsg.isNone = true ∧ st.bh.senderSent = false) ∧
      F.isElem (d κ, w) = true := by simpa [Bool.and_eq_true] using hw
  refine hI.senderInit ha (bhSanitizeOpt_some_of_isElem hwe) ?_ (Or.inr ⟨hi, rfl⟩)
  cases hA : st.bh.pubA
  · rfl
  · rcases hI.pubA_ok (by simp [hA]) with hs | ⟨h0, _⟩ | ⟨_, hp⟩
    · exact absurd (hs.symm.trans hss) (by decide)
    · exact absurd hi h0
    · simp [Option.isNone_iff_eq_none.mp hpm] at hp

private theorem bhSimStep_corrupt0Pure {β : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ : ℕ} {C₀ : Finset (Fin 2)} {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) {pm : Option (List Bool)}
    (hpm : bhSanitizeOpt F (d κ) pm = pm)
    (hpok : st.bh.pubA.isSome = true → st.bh.senderSent = true ∨ pm.isSome = true) :
    let bh' : BHState := { st.bh with corrupted := insert 0 st.bh.corrupted, pendingMsg := pm }
    let r : AdaptiveNetR (List Bool) BHNetR BHView :=
      .corrupt (some { current := bhViewOf 0 bh', history := none })
    let st' : BHSimState := { st with bh := bh' }
    let rs' : BHFsmtRS F d κ :=
      { rs with inner := { rs.inner with senderCorrupt := true }
                corrupted := insert 0 rs.corrupted }
    SimResClose (β := β) F d κ (bhEvalFsmtNet F d κ C₀ (pure (r, st')) rs')
      (bhEvalFsmtNet F d κ C₀ (pure (r, st')) rs') (bhSimBudgetCount st) := by
  intro bh' r st' rs'
  have hI' : SimSampleInv F d κ st' rs' :=
    ⟨hI.sec, bhSanitizeState_setPendingMsg
        (bhSanitizeState_withFlags hI.san st.bh.recvActive (insert 0 st.bh.corrupted)) hpm,
      congrArg (insert 0) hI.cor, hI.msgValid,
      fun hpA => (hpok hpA).imp_right fun hp => Or.inr ⟨Finset.mem_insert_self 0 _, hp⟩⟩
  exact simPureEval hI' (bhSimBudgetCount st) (by simp [st', bh', bhSimBudgetCount,
    bhSimBudgetRest, pubBBud])

private theorem bhSimStep_corrupt {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2)) (i : Fin 2) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) (hi : i ∉ st.bh.corrupted) :
    SimResClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (bhSimBodySampled F κ (d κ) (.corrupt i) st) rs)
      (bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) (.corrupt i) st) rs) (bhSimBudgetCount st) := by
  rcases st with ⟨bh, lz, sd⟩
  simp only [bhSimBodySampled, bhSimBody, eq_false hi, ↓reduceIte, bhEvalFsmtNet_bind,
    bhEvalFsmtNet_corrupt_notMem i rs (hI.cor ▸ hi), PMF.pure_bind, fsmtCorruptMsgOf]
  fin_cases i
  · have hrv := hI.sanOpt_reveal true 0
    simp only [Fin.zero_eta, ↓reduceIte, hrv]
    split_ifs with hss
    · exact bhSimStep_corrupt0Pure hI hrv fun hpA => (hI.pubA_ok hpA).imp_right fun h =>
        h.elim (fun hc => by simpa [fsmtGroupReveal] using hc.2) (fun hc => absurd hc.1 hi)
    · exact bhSimStep_corrupt0Pure hI (congrArg BHState.pendingMsg hI.san)
        fun _ => Or.inl (by simpa using hss)
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rcases lz with _ | _
    · rcases sd with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have hc := hI.setCorrupt1 (by exact congrArg BHState.recvKey hI.san)
          (congrArg BHState.delivered hI.san) false false
        exact simPureEval hc.1 _ hc.2
      · rcases rs with ⟨⟨smt, sc⟩, cor, tr⟩
        have hrv := hI.sanOpt_reveal sc 1
        have hc := hI.setCorrupt1 (by exact congrArg BHState.recvKey hI.san) hrv false false
        dsimp only
        rw [hrv]
        exact simPureEval hc.1 _ hc.2
    · simp only [↓reduceIte]
      let mk (rk : Option (List Bool)) : AdaptiveNetR (List Bool) BHNetR BHView × BHSimState :=
        let b := { bh with corrupted := insert 1 bh.corrupted, recvKey := rk }
        (AdaptiveNetR.corrupt (some ⟨bhViewOf 1 b, none⟩), ⟨b, false, sd⟩)
      let rs₁ := (fsmtGroupAdaptive F d).recordSnapshot κ
        (AdaptiveSmtState.backdoor .deliver rs.inner).2 (insert 1 rs.corrupted) rs.trace
      let inp₁ := (AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) 1 .recv rs₁.inner).1
      have hc := hI.setCorrupt1 (bhWordSubOpt_san F (d κ) bh.pubC inp₁)
        (congrArg BHState.delivered hI.san) false sd
      have hres := simStep_deliverRecv1 (β := β) (C₀ := C₀)
        (rs := { inner := rs.inner, corrupted := insert 1 rs.corrupted, trace := rs.trace })
        Prod.snd (by simp) (fun o => mk (bhWordSubOpt F (d κ) bh.pubC o))
        (fun o => mk (bhWordSubOpt F (d κ) bh.pubC o)) rfl
        ((hc.1.backdoor .deliver).smtInput 1 .recv) hc.2
      dsimp only [SimResClose, mk] at hres ⊢
      convert hres using 1
      refine congrArg (bhEvalFsmtNet F d κ C₀ · _) (congrArg _ (funext fun _ =>
        congrArg _ (funext fun rM => ?_)))
      rw [bhWordSubOpt_eq]
      cases bh.pubC.bind (F.decode (d κ)) <;>
        cases (fsmtPartyOutOf rM).bind (F.decode (d κ)) <;> rfl

private theorem simBackdoorOrPure {β : Type} {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ b₀ : ℕ} {C₀ : Finset (Fin 2)} (c : Prop) [Decidable c] (q : SmtBackdoor)
    {r : AdaptiveNetR (List Bool) BHNetR BHView} {st₁ st₂ : BHSimState} {rs : BHFsmtRS F d κ}
    (h1 : SimSampleInv F d κ st₁ ((fsmtGroupAdaptive F d).recordSnapshot κ
      (AdaptiveSmtState.backdoor q rs.inner).2 rs.corrupted rs.trace))
    (hb1 : bhSimBudgetCount st₁ ≤ b₀) (h2 : SimSampleInv F d κ st₂ rs)
    (hb2 : bhSimBudgetCount st₂ ≤ b₀) :
    let prog : ProbOracleComp FsmtNetSpec _ :=
      if c then queryNet (.net q) >>= fun _ => pure (r, st₁) else pure (r, st₂)
    SimResClose (β := β) F d κ (bhEvalFsmtNet F d κ C₀ prog rs)
      (bhEvalFsmtNet F d κ C₀ prog rs) b₀ := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact simBackdoorEval q h1 hb1
  · exact simPureEval h2 b₀ hb2

private theorem bhSimStep_deliverC {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2)) (w : List Bool) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) :
    SimResClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (bhSimDeliverCSampled F (d κ) w st) rs)
      (bhEvalFsmtNet F d κ C₀ (bhSimDeliverC F (d κ) w st) rs) (bhSimBudgetCount st) := by
  rcases st with ⟨bh, lz, _ | _⟩
  · rcases lz with _ | _ <;> dsimp only [bhSimDeliverCSampled, bhSimDeliverC] at hI ⊢
    · simp only [Bool.false_eq_true, ↓reduceIte, bhDeliverCWord_eq]
      have hf := bhDeliverC_fields F (d κ) w bh
      obtain ⟨hI', hbl⟩ := simWithBhBud hI _
        (bhDeliverCWord_eq F (d κ) w bh ▸ bhSanitizeState_bhDeliverCWord w hI.san)
        ⟨hf.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩ hf.2.1
      split_ifs with hc h0
      · rcases hdel : (bhDeliverC F (d κ) w bh).delivered with _ | wM'
        · exact simPureEval hI' _ hbl
        · simp only [bhEvalFsmtNet_bind, PMF.pure_bind,
            bhEvalFsmtNet_party_mem 0 (.send wM') rs (hI.cor ▸ h0), bhEvalFsmtNet_backdoor]
          rw [bhEvalFsmtNet_party_mem 0 .recv _ (by simpa [AdaptiveProtocol.recordSnapshot] using
            hI.cor ▸ h0), PMF.pure_bind]
          exact simBackdoorEval .deliver ((((hI'.smtInput 0 (.send wM')).backdoor .arm).smtInput 0
            .recv).backdoor .deliver) hbl
      · rcases (bhDeliverC F (d κ) w bh).delivered with _ | _
        · exact simPureEval hI' _ hbl
        · exact simBackdoorEval .deliver (hI'.backdoor .deliver) hbl
      · exact simPureEval hI' _ hbl
    · simpa only [Bool.false_eq_true, ↓reduceIte] using simBackdoorOrPure (C₀ := C₀)
        (b₀ := bhSimBudgetCount { bh := bh, lazyRecvKey := true })
        ((bh.delivered.isNone && decide (bh.pubC = some w)) = true) .deliver
        ((hI.backdoor .deliver).withFlags false true)
        (by simp [bhSimBudgetCount, bhSimBudgetRest]) hI le_rfl
  · simpa only [bhSimDeliverCSampled, bhSimDeliverC, ↓reduceIte] using simPureEval hI

private theorem bhSimStep_body {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2)) (q : AdaptiveNetQ 2 SmtInput BHNetQ)
    {st : BHSimState} {rs : BHFsmtRS F d κ} (hI : SimSampleInv F d κ st rs) :
    SimResClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (bhSimBodySampled F κ (d κ) q st) rs)
      (bhEvalFsmtNet F d κ C₀ (bhSimBody F (d κ) q st) rs) (bhSimBudgetCount st) := by
  cases q with
  | party i x =>
    by_cases hi : i ∈ st.bh.corrupted
    · by_cases hi0 : i = 0
      · exact hi0 ▸ bhSimStep_party0 F d κ C₀ x hI (hi0 ▸ hi)
      · rw [(bhSimBody_party1_eq i x st hi hi0 rs).1, (bhSimBody_party1_eq i x st hi hi0 rs).2]
        exact bhSimStep_liftRes hI .party (bhRecvStep_stepClose F κ (d κ) hI.san)
    · simpa only [bhSimBodySampled, bhSimBody, eq_false hi, ↓reduceIte] using simPureEval hI
  | corrupt i =>
    by_cases hi : i ∈ st.bh.corrupted
    · simpa only [bhSimBodySampled, bhSimBody, eq_true hi, ↓reduceIte] using simPureEval hI
    · exact bhSimStep_corrupt F d κ C₀ i hI hi
  | net nq =>
    cases nq with
    | leakA | leakB | leakC => exact simPureEval hI
    | deliverA w =>
      rw [(bhSimBody_deliverA_eq w st rs).1, (bhSimBody_deliverA_eq w st rs).2]
      exact bhSimStep_liftRes hI .net (bhDeliverA_stepClose F κ (d κ) w hI.san)
    | deliverB w =>
      have hf := bhDeliverB_fields F (d κ) w st.bh
      obtain ⟨hI', hbl⟩ := simWithBhBud hI _ (bhSanitizeState_bhDeliverB w hI.san)
        ⟨hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2.1⟩ hf.2
      exact simBackdoorOrPure (C₀ := C₀) _ .arm (hI'.backdoor .arm) hbl hI' hbl
    | deliverC w => exact bhSimStep_deliverC F d κ C₀ w hI

private theorem bhSimExec_init (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ)
    (hdl : (q : AdaptiveNetQ 2 SmtInput BHNetQ) →
      StateT BHSimState (ProbOracleComp FsmtNetSpec) (AdaptiveNetR (List Bool) BHNetR BHView)) :
    let S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
      { initial := C₀
        machine := fun _ =>
          { State := BHSimState, init := pure { bh := { corrupted := C₀ κ } }, handle := hdl } }
    let s₀ := (fsmtGroupAdaptive F d).applyInitialCorruptions κ (C₀ κ) { smt := { secParam := κ } }
    let p₀ : BHSimState × BHFsmtRS F d κ := ({ bh := { corrupted := C₀ κ } },
      { inner := s₀, corrupted := C₀ κ, trace := fun i => [fsmtGroupReveal κ s₀ i] })
    (adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d) S κ).init.eval = PMF.pure p₀ ∧
      SimSampleInv F d κ p₀.1 p₀.2 ∧
      bhSimBudgetCount p₀.1 ≤ if C₀ κ = ∅ then 3 else 2 := by
  intro S s₀ p₀
  have hsec : s₀.smt.secParam = κ ∧ s₀.smt.msg = none := by
    simp only [s₀, AdaptiveProtocol.applyInitialCorruptions,
      show List.finRange 2 = [0, 1] by decide, List.foldl_cons, List.foldl_nil, fsmtGroupAdaptive]
    split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨by
      simp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
        adaptiveRouter, fsmtGroupAdaptive, S, s₀, p₀, pure_bind, ProbComp.eval_pure]
      rfl,
    ⟨hsec.1, bhSanitizeState_empty F (d κ) (C₀ κ), rfl, fun _ h => by simp [p₀, hsec.2] at h,
      fun h => by cases h⟩,
    by by_cases hC : C₀ κ = ∅ <;> simp [p₀, bhSimBudgetCount, bhSimBudgetRest, pubBBud, hC]⟩

private theorem simClose_bind {α γ β : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ b₀ : ℕ} {C₀ : Finset (Fin 2)}
    {Inv₁ : α × BHFsmtRS F d κ → Prop} {Inv₂ : γ × BHFsmtRS F d κ → Prop}
    {bud₁ : α × BHFsmtRS F d κ → ℕ} {bud₂ : γ × BHFsmtRS F d κ → ℕ}
    {p₁ p₂ : ProbOracleComp FsmtNetSpec α} {f₁ f₂ : α → ProbOracleComp FsmtNetSpec γ}
    {rs : BHFsmtRS F d κ}
    (h₁ : StepClose (β := β) Inv₁ bud₁ κ (bhEvalFsmtNet F d κ C₀ p₁ rs)
      (bhEvalFsmtNet F d κ C₀ p₂ rs) b₀)
    (h₂ : ∀ x, Inv₁ x → StepClose (β := β) Inv₂ bud₂ κ
      (bhEvalFsmtNet F d κ C₀ (f₁ x.1) x.2) (bhEvalFsmtNet F d κ C₀ (f₂ x.1) x.2) (bud₁ x)) :
    StepClose (β := β) Inv₂ bud₂ κ (bhEvalFsmtNet F d κ C₀ (p₁ >>= f₁) rs)
      (bhEvalFsmtNet F d κ C₀ (p₂ >>= f₂) rs) b₀ := by
  rw [bhEvalFsmtNet_bind, bhEvalFsmtNet_bind]
  exact stepClose_bind h₁ h₂

private theorem simBind_bh {β : Type} {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C₀ : Finset (Fin 2)} {st : BHSimState} {p₁ p₂ : ProbOracleComp FsmtNetSpec BHState}
    {f₁ f₂ : BHState → ProbOracleComp FsmtNetSpec BHSimState} {rs : BHFsmtRS F d κ}
    (h₁ : StepClose (β := β) (fun p => SimSampleInv F d κ { st with bh := p.1 } p.2)
      (fun p => bhSimBudgetCount { st with bh := p.1 }) κ
      (bhEvalFsmtNet F d κ C₀ p₁ rs) (bhEvalFsmtNet F d κ C₀ p₂ rs) (bhSimBudgetCount st))
    (h₂ : ∀ bh₁ rs₁, SimSampleInv F d κ { st with bh := bh₁ } rs₁ →
      SimClose (β := β) F d κ (bhEvalFsmtNet F d κ C₀ (f₁ bh₁) rs₁)
        (bhEvalFsmtNet F d κ C₀ (f₂ bh₁) rs₁) (bhSimBudgetCount { st with bh := bh₁ })) :
    SimClose (β := β) F d κ (bhEvalFsmtNet F d κ C₀ (p₁ >>= f₁) rs)
      (bhEvalFsmtNet F d κ C₀ (p₂ >>= f₂) rs) (bhSimBudgetCount st) :=
  simClose_bind h₁ fun p hp => h₂ p.1 p.2 hp

private theorem bhSimStep_sync {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2)) {st : BHSimState} {rs : BHFsmtRS F d κ}
    (hI : SimSampleInv F d κ st rs) :
    SimClose (β := β) F d κ
      (bhEvalFsmtNet F d κ C₀ (bhSimSyncSampled F κ (d κ) st) rs)
      (bhEvalFsmtNet F d κ C₀ (bhSimSync F (d κ) st) rs) (bhSimBudgetCount st) := by
  dsimp only [bhSimSyncSampled, bhSimSync]
  rw [bhEvalFsmtNet_bind (p := queryNet (.net .status)),
    bhEvalFsmtNet_bind (p := queryNet (.net .status))]
  simp only [bhEvalFsmtNet_backdoor, PMF.pure_bind]
  refine simBind_bh (bhSimStep_syncSender F d κ C₀ hI) fun bh₁ rs₁ hI₁ =>
    simBind_bh (st := { st with bh := bh₁ }) ?_ fun _ _ hI₂ =>
      bhSimStep_syncDeliver F d κ C₀ _ st hI₂
  rw [(bhSimSyncRecv_eq (C₀ := C₀) _ bh₁ rs₁).1, (bhSimSyncRecv_eq (C₀ := C₀) _ bh₁ rs₁).2]
  split_ifs
  · exact @bhSimStep_liftCore (Option (List Bool)) BHState β F d κ { st with bh := bh₁ } rs₁ hI₁ _ _
      (fun _ b => b) (fun b rs' => SimSampleInv F d κ { st with bh := b } rs')
      (fun b => bhSimBudgetCount { st with bh := b }) (bhRecvStep_stepClose F κ (d κ) hI₁.san)
      fun _ hb => ⟨hb, le_rfl⟩
  · exact stepClose_pure (Inv := fun p : BHState × BHFsmtRS F d κ =>
      SimSampleInv F d κ { st with bh := p.1 } p.2)
      (bud := fun p => bhSimBudgetCount { st with bh := p.1 }) hI₁ le_rfl

private theorem closeTo_eval_bhOTPSimSampled_core (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp BHDummySpec α) :
    CloseTo ((adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d)
        (bhOTPSimSampled F d C₀) κ).run prog).eval
      ((adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d)
        (bhOTPSim F d C₀) κ).run prog).eval
      (((if C₀ κ = ∅ then 3 else 2 : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  let hS := ((bhOTPSimSampled F d C₀).machine κ).handle
  let hU := ((bhOTPSim F d C₀).machine κ).handle
  refine Machine.closeTo_eval_run
    (adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) κ)
    (adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ)
    (fun (s₁ s₂ : BHSimState × BHFsmtRS F d κ) => s₁ = s₂ ∧ SimSampleInv F d κ s₁.1 s₁.2)
    (fun (s : BHSimState × BHFsmtRS F d κ) => dyadicErr (bhSimBudgetCount s.1) κ)
    (dyadicErr (if C₀ κ = ∅ then 3 else 2) κ) prog (fun k₁ k₂ hk => ?_) ?_
  · obtain ⟨he₁, hI₀, hb₀⟩ := bhSimExec_init F d C₀ κ hS
    exact pure_bind_closeTo (k₁ : BHSimState × BHFsmtRS F d κ → PMF α) k₂ he₁
      (bhSimExec_init F d C₀ κ hU).1 ((hk _ _ ⟨rfl, hI₀⟩).mono (dyadicErr_mono hb₀))
  · intro q (⟨st, rs⟩ : BHSimState × BHFsmtRS F d κ) _
      (k₁ : BHDummySpec q × (BHSimState × BHFsmtRS F d κ) → PMF α)
      (k₂ : BHDummySpec q × (BHSimState × BHFsmtRS F d κ) → PMF α)
      ⟨rfl, hI⟩ hk
    rcases q with (⟨i, x⟩ | ⟨⟩) | nq
    · have hpS := congrArg closeEval (adaptiveExecMachine_handle_inl_party .adaptive
        (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) κ i x st rs)
      have hpU := congrArg closeEval (adaptiveExecMachine_handle_inl_party .adaptive
        (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ i x st rs)
      by_cases hi : i ∈ rs.corrupted
      · simp only [hi, ↓reduceIte] at hpS hpU
        exact @pure_bind_closeTo (BHDummySpec (.inl (.party i x)) ×
            (BHSimState × BHFsmtRS F d κ)) α _ _ ((none : Option (List Bool)), (st, rs)) k₁ k₂ _
          (hpS.trans (closeEval_pure _)) (hpU.trans (closeEval_pure _))
          (hk _ (st, rs) (st, rs) ⟨rfl, hI⟩)
      · simp only [fsmtGroupAdaptive, StateT.run, eq_false hi, ↓reduceIte, pure_bind] at hpS hpU
        exact @pure_bind_closeTo (BHDummySpec (.inl (.party i x)) ×
            (BHSimState × BHFsmtRS F d κ)) α _ _ _ k₁ k₂ _ (hpS.trans (closeEval_pure _))
          (hpU.trans (closeEval_pure _)) (hk _ _ _ ⟨rfl, hI.smtInput i x⟩)
    · exact @pure_bind_closeTo (BHDummySpec (.inl .status) ×
          (BHSimState × BHFsmtRS F d κ)) α _ _ (rs.corrupted, (st, rs)) k₁ k₂ _
        ((congrArg closeEval (adaptiveExecMachine_handle_inl_status .adaptive
          (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) κ st rs)).trans (closeEval_pure _))
        ((congrArg closeEval (adaptiveExecMachine_handle_inl_status .adaptive
          (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) κ st rs)).trans (closeEval_pure _))
        (hk _ (st, rs) (st, rs) ⟨rfl, hI⟩)
    · rcases st with ⟨bh, lz, sd⟩
      have hnet (m : (q : AdaptiveNetQ 2 SmtInput BHNetQ) →
          StateT BHSimState (ProbOracleComp FsmtNetSpec) (AdaptiveNetR (List Bool) BHNetR BHView)) :
          closeEval ((Machine.comp (liftAdaptiveAdversary (Machine.mk BHSimState
              (pure { bh := { corrupted := C₀ κ } }) m))
            (adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ (C₀ κ))).handle (.inr nq)
              |>.run (⟨bh, lz, sd⟩, rs)) =
            (bhEvalFsmtNet F d κ (C₀ κ) ((m nq).run ⟨bh, lz, sd⟩) rs).map
              fun p => (p.1.1, (p.1.2, p.2)) :=
        Machine.closeEval_comp_handle (liftAdaptiveAdversary (Machine.mk BHSimState
          (pure { bh := { corrupted := C₀ κ } }) m))
          (adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ (C₀ κ)) (.inr nq) ⟨bh, lz, sd⟩ rs
      refine bind_congr_closeTo k₁ k₂ (hnet hS) (hnet hU) ?_
      dsimp only [hS, hU, bhOTPSimSampled, bhOTPSim, StateT.run, StateT.mk]
      rw [show bhSanitizeState F (d κ) bh = bh from hI.san, PMF.bind_map, PMF.bind_map]
      simpa only [Function.comp_def, Nat.zero_add] using simClose_bind
        (bhSimStep_sync F d κ (C₀ κ) (st := ⟨bh, lz, sd⟩) hI)
        (fun p hI₁ => bhSimStep_body F d κ (C₀ κ) nq (st := p.1) (rs := p.2) hI₁) 0
        (fun p => k₁ (p.1.1, (p.1.2, p.2))) (fun p => k₂ (p.1.1, (p.1.2, p.2)))
        (fun p hI₂ => (hk p.1.1 (p.1.2, p.2) _ ⟨rfl, hI₂⟩).mono
          (dyadicErr_mono (Nat.le_add_left _ _)))

/-- Original result in this library's model: `bhOTPSimSampled F d C₀` against `fsmtGroupAdaptive`
is within statistical distance `3 / 2 ^ κ` of `bhOTPSim F d C₀` for every adaptive environment `Z`
(with no query bound), security parameter `κ`, and auxiliary input `z`. -/
theorem closeTo_eval_adaptiveExec_bhOTPSimSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    CloseTo (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) Z κ z).eval
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) Z κ z).eval
      (3 / 2 ^ κ : ℝ≥0) := by
  refine (closeTo_eval_bhOTPSimSampled_core F d C₀ κ (Z κ z)).mono ?_
  by_cases hC : C₀ κ = ∅ <;> simp only [hC, ↓reduceIte, Nat.cast_ofNat, le_rfl]
  exact ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (by norm_num) zero_le)

/-- Original result in this library's model: `compAdaptiveSim (bhOTPSimSampled F d C₀) A` against
`fsmtGroupAdaptive` is within statistical distance `3 / 2 ^ κ` of
`compAdaptiveSim (bhOTPSim F d C₀) A` for every adaptive adversary `A` and environment `Z`. -/
theorem closeTo_eval_adaptiveExec_compAdaptiveSim_bhOTPSimSampled
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    CloseTo
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d C₀) A) Z κ z).eval
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSim F d C₀) A) Z κ z).eval
      (3 / 2 ^ κ : ℝ≥0) := by
  rw [adaptiveExec_compAdaptiveSim, adaptiveExec_compAdaptiveSim]
  exact closeTo_eval_adaptiveExec_bhOTPSimSampled F d C₀ (absorbAdaptiveAdversary A Z) κ z

/-! ### Exact honest-run completeness -/

private noncomputable def bhRunS {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (prog : ProbOracleComp BHDummySpec α) (s : BHState) (tr : Fin 2 → List BHView) :
    ProbOracleComp OracleSpec.empty (α × AdaptiveRouterState BHState BHView 2) :=
  (adaptiveRouter .adaptive (bhOTPChannelSampled F d) κ ∅).runFrom prog
    { inner := s, corrupted := ∅, trace := tr }

private theorem bhRunS_party {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (i : Fin 2) (x : SmtInput) (s : BHState) (tr : Fin 2 → List BHView)
    (k : Option (List Bool) → ProbOracleComp BHDummySpec α) :
    bhRunS F d κ (ProbOracleComp.query (spec := BHDummySpec) (.inl (.party i x)) >>= k) s tr =
      ProbOracleComp.sample (if i = 0 then
          bhSenderStepSampled F κ (d κ) x (bhSanitizeState F (d κ) s)
        else bhRecvStepSampled F κ (d κ) (bhSanitizeState F (d κ) s)) >>=
        fun p => bhRunS F d κ (k p.1) p.2
          (fun j => tr j ++ [bhViewOf j (bhSanitizeState F (d κ) p.2)]) :=
  (Machine.runFrom_bind _ _ _ _).trans (by
    simp only [Machine.runFrom_query, adaptiveRouter, bhOTPChannelSampled,
      AdaptiveProtocol.recordSnapshot, StateT.run, Finset.notMem_empty, ↓reduceIte, bind_assoc,
      pure_bind]
    rfl)

private theorem bhRunS_net {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (nq : BHNetQ) (s : BHState) (tr : Fin 2 → List BHView)
    (k : AdaptiveNetR (List Bool) BHNetR BHView → ProbOracleComp BHDummySpec α) :
    bhRunS F d κ (ProbOracleComp.query (spec := BHDummySpec) (.inr (.net nq)) >>= k) s tr =
      ProbOracleComp.sample (bhNetStepSampled F κ (d κ) nq (bhSanitizeState F (d κ) s)) >>=
        fun p => bhRunS F d κ (k (.net p.1)) p.2
          (fun j => tr j ++ [bhViewOf j (bhSanitizeState F (d κ) p.2)]) :=
  (Machine.runFrom_bind _ _ _ _).trans (by
    simp only [Machine.runFrom_query, adaptiveRouter, bhOTPChannelSampled,
      AdaptiveProtocol.recordSnapshot, StateT.run, bind_assoc, pure_bind]
    rfl)

private theorem bhRunS_pure {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (a : α) (s : BHState) (tr : Fin 2 → List BHView) :
    bhRunS F d κ (pure a) s tr = pure (a, { inner := s, corrupted := ∅, trace := tr }) :=
  Machine.runFrom_pure _ a _

attribute [local uc_norm] bhRunS_party bhRunS_net bhRunS_pure

/-- Original result in this library's model: honest-run completeness of `bhOTPChannelSampled F d`
on `bhHonestEnv` holds with exact probability `1`. -/
theorem eval_adaptiveExec_bhOTPChannelSampled_honest_complete
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : (κ : ℕ) → F.Carrier (d κ))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannelSampled F d)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhHonestEnv F d m) κ z).eval = PMF.pure true := by
  rw [adaptiveExec_dummyAdversary]
  change closeEval ((adaptiveRouter .adaptive (bhOTPChannelSampled F d) κ ∅).link
    (bhHonestEnv F d m κ z)) = PMF.pure true
  rw [show (adaptiveRouter .adaptive (bhOTPChannelSampled F d) κ ∅).link (bhHonestEnv F d m κ z) =
      Prod.fst <$> bhRunS F d κ (bhHonestEnv F d m κ z) {} (fun j => [bhViewOf j {}]) by
    simp only [Machine.link, bhRunS, adaptiveRouter, bhOTPChannelSampled,
      AdaptiveProtocol.applyInitialCorruptions, Finset.notMem_empty, ↓reduceIte,
      ProbOracleComp.sample_pure, pure_bind]
    rfl]
  uc_norm [bhHonestEnv, bhSenderStepSampled, bhFinishSenderWord, bhSanitizeState, bhSanitizeOpt,
    F.isElem_encode, F.smul_encode, Option.isNone_none, Option.map_none, Bool.not_false,
    Bool.and_self, Bool.and_false, ↓reduceIte, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_const _ _)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have ha' : a % F.order (d κ) = a := Nat.mod_eq_of_lt (F.lt_order_of_mem_support_sampleExp ha)
  uc_norm [bhNetStepSampled, bhDeliverASampled, bhRecvStepSampled, bhRecvDeriveSampled,
    bhSanitizeState, bhSanitizeOpt, F.isElem_encode, F.smul_encode, ha', hne, Finset.notMem_empty,
    not_false_eq_true, decide_true, Option.isNone_none, Option.isNone_some, Option.map_some,
    Option.map_none, Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false,
    Bool.false_and, Bool.and_self, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  uc_norm [bhNetStepSampled, bhDeliverB, bhSenderStepSampled, bhFinishSenderWord, bhDeliverCWord,
    bhWordSubOpt, bhRecvStepSampled, bhSanitizeState, bhSanitizeOpt, F.isElem_encode, F.smul_encode,
    F.add_encode, PrimeOrderGroupFamily.wordSub_encode, smul_smul, mul_comm, add_sub_cancel_right,
    ha', hne, decide_true, Option.isNone_none, Option.isNone_some, Option.map_some, Option.map_none,
    Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and,
    Bool.and_self, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, ProbComp.eval_bind, ProbComp.eval_pure]

attribute [local uc_norm] fsmtRun_party fsmtRun_backdoor fsmtRun_sample fsmtRun_pure

/-- Original result in this library's model: honest-run completeness of `bhOTPSimSampled` against
`fsmtGroupAdaptive` on `bhHonestEnv` holds with exact probability `1`. -/
theorem eval_adaptiveExec_fsmt_bhOTPSimSampled_honest_complete
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : (κ : ℕ) → F.Carrier (d κ))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
      (bhOTPSimSampled F d (fun _ => ∅)) (bhHonestEnv F d m) κ z).eval = PMF.pure true := by
  rw [eval_adaptiveExec_fsmt_eq_fsmtRun _ _ _ _ _ _ rfl]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [Machine.link, bhHonestEnv, liftAdaptiveAdversary, Machine.liftRight, bhOTPSimSampled,
    StateT.run_lift, StateT.run, StateT.mk, queryNet, AdaptiveSmtState.input,
    AdaptiveSmtState.backdoor, SmtState.backdoor, bhSanitizeState_empty, bhSanitizeState,
    bhSanitizeOpt, bhSimSyncSampled, bhSimSyncSenderSampled, F.isElem_encode, Finset.notMem_empty,
    not_false_eq_true, decide_true, ↓reduceIte, Option.isNone_none, Option.isNone_some,
    Option.isSome_some, Option.bind_some, Option.map_none, Bool.not_false, Bool.not_true,
    Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and,
    Bool.and_self, Bool.false_eq_true]
  refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_const _ _)
  have ha' : a % F.order (d κ) = a := Nat.mod_eq_of_lt (F.lt_order_of_mem_support_sampleExp ha)
  uc_norm [queryNet, AdaptiveSmtState.input, AdaptiveSmtState.backdoor, SmtState.backdoor,
    bhSanitizeState, bhSanitizeOpt, bhSimSyncSampled, bhSimSyncSenderSampled, bhSimSyncRecvSampled,
    bhRecvStepSampled, bhSimSyncDeliverSampled, bhSimBodySampled, bhDeliverASampled,
    bhRecvDeriveSampled, F.smul_encode, F.isElem_encode, ha', Finset.notMem_empty,
    not_false_eq_true, hne, decide_true, Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true,
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, Option.isNone_none, Option.isNone_some, Option.isSome_some,
    Option.bind_some, Option.map_some, Option.map_none, ↓reduceIte, map_pure, map_bind,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  uc_norm [queryNet, AdaptiveSmtState.input, AdaptiveSmtState.backdoor, SmtState.backdoor,
    bhSanitizeState, bhSanitizeOpt, bhSimSyncSampled, bhSimSyncSenderSampled, bhSimSyncRecvSampled,
    bhRecvStepSampled, bhSimSyncDeliverSampled, bhSimBodySampled, bhDeliverB, F.smul_encode,
    F.isElem_encode, ha', Finset.notMem_empty, not_false_eq_true, decide_true, Bool.true_or,
    Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and, Bool.and_self,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Option.isNone_none, Option.isNone_some,
    Option.isSome_some, Option.bind_some, Option.map_some, Option.map_none, ↓reduceIte, map_pure,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun c _ => ?_).trans (PMF.bind_const _ _)
  uc_norm [queryNet, AdaptiveSmtState.input, AdaptiveSmtState.backdoor, SmtState.backdoor,
    bhSanitizeState, bhSanitizeOpt, bhSimSyncSampled, bhSimSyncSenderSampled, bhSimSyncRecvSampled,
    bhRecvStepSampled, bhSimSyncDeliverSampled, bhSimBodySampled, bhSimDeliverCSampled,
    F.smul_encode, F.isElem_encode, Finset.notMem_empty, not_false_eq_true, hne, decide_true,
    Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and,
    Bool.and_self, Bool.not_false, Bool.not_true, Bool.false_eq_true, Option.isNone_none,
    Option.isNone_some, Option.isSome_some, Option.bind_some, Option.map_some, Option.map_none,
    ↓reduceIte, map_pure, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]

/-! ### Chained concrete and asymptotic realization bounds -/

/-- Original result in this library's model: whenever `A.initial κ ≠ ∅`, `bhOTPChannelSampled F d`
with `A` is within concrete advantage `4 / 2 ^ κ` of `(fsmtGroupAdaptive F d,
compAdaptiveSim (bhOTPSimSampled F d A.initial) A)`, with no DDH assumption and no query bound. -/
theorem advantage_bhOTPChannelSampled_fsmt_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (hC₀ : A.initial κ ≠ ∅) (z : List Bool) :
    adaptiveAdvantage .adaptive (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
      A (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ z ≤ (4 : ℝ≥0) / 2 ^ κ := by
  have hL := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_adaptiveExec_bhOTPChannelSampled .adaptive F d A Z κ z)
  have hM := eval_adaptiveExec_bhOTPChannel_eq_fsmt_of_nonempty F d A Z κ hC₀ z
  have hR : Game.advantage
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSim F d A.initial) A) Z κ z).eval
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ z).eval ≤ (2 : ℝ≥0) / 2 ^ κ := by
    refine Game.closeTo_iff_advantage_le.mp ?_
    rw [adaptiveExec_compAdaptiveSim, adaptiveExec_compAdaptiveSim]
    have hc := closeTo_eval_bhOTPSimSampled_core F d A.initial κ (absorbAdaptiveAdversary A Z κ z)
    simp only [hC₀, ↓reduceIte, Nat.cast_ofNat] at hc
    exact hc.symm
  dsimp only [adaptiveAdvantage]
  rw [hM] at hL
  game_trans using [hL, hR]

/-- Original result in this library's model: DDH-free concrete `Game.IndistinguishableWithin` at
error `4 / 2 ^ κ` whenever `∀ κ, A.initial κ ≠ ∅`, over any environment resource predicate
`Within`. -/
theorem bhOTPChannelSampled_fsmt_indistinguishableWithin_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (hC₀ : ∀ κ, A.initial κ ≠ ∅) {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest 2 SmtInput (List Bool) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (adaptiveWorld .adaptive (bhOTPChannelSampled F d) A)
      (adaptiveWorld .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A))
      Within (fun κ _ => (4 : ℝ≥0) / 2 ^ κ) :=
  fun κ _ test _ =>
    advantage_bhOTPChannelSampled_fsmt_of_nonempty F d A test.env κ (hC₀ κ) test.aux

/-- Original result in this library's model: unconditional `Computational.Close` (no DDH assumption
and no PPT hypotheses) whenever `∀ κ, A.initial κ ≠ ∅`. -/
theorem close_bhOTPChannelSampled_fsmt_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (hC₀ : ∀ κ, A.initial κ ≠ ∅)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z) := fun draw _ => by
  have hle : ∀ κ, Game.advantage
      (Computational.sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z) draw κ)
      (Computational.sampled (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z) draw κ) ≤
      (4 : ℝ≥0) / 2 ^ κ := fun κ =>
    Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z _ =>
      Game.closeTo_iff_advantage_le.mpr
        (advantage_bhOTPChannelSampled_fsmt_of_nonempty F d A Z κ (hC₀ κ) z)
  have hneg := Cslib.Crypto.negligible_const_div_two_pow 4
  negligible using hle

private theorem sampled_close_bridge (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d)
          (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z) draw κ)
        (Computational.sampled
          (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) Z) draw κ) ≤
      Game.advantage
        (Computational.sampled (adaptiveExec .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z) draw κ)
        (Computational.sampled
          (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) Z) draw κ) +
        (5 : ℝ≥0) / 2 ^ κ := by
  have hL : Game.advantage
      (Computational.sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z) draw κ)
      (Computational.sampled (adaptiveExec .adaptive (bhOTPChannel F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z) draw κ) ≤ (2 : ℝ≥0) / 2 ^ κ :=
    Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z _ =>
      closeTo_eval_adaptiveExec_bhOTPChannelSampled .adaptive F d _ Z κ z
  have hR : Game.advantage
      (Computational.sampled
        (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSim F d C₀) Z) draw κ)
      (Computational.sampled
        (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) Z) draw κ) ≤
      (3 : ℝ≥0) / 2 ^ κ :=
    Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z _ =>
      (closeTo_eval_adaptiveExec_bhOTPSimSampled F d C₀ Z κ z).symm
  game_trans using [hL, le_rfl, hR]

/-- Concrete DDH + sampling reduction lemma (sampled auxiliary input, dummy adversary): the sampled
distinguishing advantage between `(bhOTPChannelSampled F d, adaptiveDummyAdversary C₀)` and
`(fsmtGroupAdaptive F d, bhOTPSimSampled F d C₀)` is at most the DDH advantage of
`bhDDHDistinguisherSampled F C₀ Z draw` plus `5 / 2 ^ κ`. -/
theorem advantage_bhOTPChannelSampled_fsmt_sampled_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled
          (adaptiveExec .adaptive (bhOTPChannelSampled F d)
            (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z) draw κ)
        (Computational.sampled
          (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) Z) draw κ) ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisherSampled F C₀ Z draw) κ) +
        (5 : ℝ≥0) / 2 ^ κ :=
  (sampled_close_bridge F d C₀ Z draw κ).trans
    (add_le_add_left (advantage_bhOTPChannel_fsmt_sampled_le_ddh F d C₀ Z draw κ) _)

/-- Concrete DDH + sampling reduction lemma (fixed auxiliary input, dummy adversary): the adaptive
advantage between `(bhOTPChannelSampled F d, adaptiveDummyAdversary C₀)` and
`(fsmtGroupAdaptive F d, bhOTPSimSampled F d C₀)` is at most the DDH advantage of
`bhDDHDistinguisher F C₀ Z z` plus `5 / 2 ^ κ`. -/
theorem advantage_bhOTPChannelSampled_fsmt_le_ddh (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (bhOTPSimSampled F d C₀) Z κ z ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (bhDDHDistinguisher F C₀ Z z) κ) +
        (5 : ℝ≥0) / 2 ^ κ := by
  have hL := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_adaptiveExec_bhOTPChannelSampled .adaptive F d
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z)
  have hM := advantage_bhOTPChannel_fsmt_le_ddh F d C₀ Z κ z
  have hR := Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_adaptiveExec_bhOTPSimSampled F d C₀ Z κ z).symm
  dsimp only [adaptiveAdvantage] at hM ⊢
  game_trans using [hL, hM, hR]

/-- Concrete DDH + sampling reduction lemma (fixed auxiliary input, arbitrary adaptive adversary `A`
via `compAdaptiveSim`): bounded by the DDH advantage of
`bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z` plus `5 / 2 ^ κ`. -/
theorem advantage_bhOTPChannelSampled_fsmt_compAdaptiveSim_le_ddh
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive (bhOTPChannelSampled F d) (fsmtGroupAdaptive F d)
        A (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ z ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z) κ) +
        (5 : ℝ≥0) / 2 ^ κ := by
  rw [adaptiveAdvantage_compAdaptiveSim]
  exact advantage_bhOTPChannelSampled_fsmt_le_ddh F d A.initial (absorbAdaptiveAdversary A Z) κ z

/-- Original result in this library's pull-only, snapshot, erasing adaptive UC word model (not ITM
UC [Canetti2020]): under `PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`,
`(bhOTPChannelSampled F d, adaptiveDummyAdversary C₀)` is `Computational.Close` to
`(fsmtGroupAdaptive F d, bhOTPSimSampled F d C₀)` for every initial corruption schedule `C₀` (no
computability hypothesis on `d` or `C₀`) and every uniform strict oracle-PPT environment `Z` over
`bhDummyInterface`. -/
theorem close_bhOTPChannelSampled_fsmt_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux)) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannelSampled F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d C₀) Z) := by
  intro draw hdraw
  have hmid := close_bhOTPChannel_fsmt_of_ddh F (C₀ := C₀) hddh hZ draw hdraw
  have hneg5 := Cslib.Crypto.negligible_const_div_two_pow 5
  have hle := sampled_close_bridge F d C₀ Z draw
  negligible using hle

/-- Original result in this library's pull-only, snapshot, erasing adaptive UC word model (not ITM
UC [Canetti2020]): under `PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`, for every
strict-PPT adaptive adversary `A` over `bhAdaptiveNetPort` and `control` and every uniform strict
oracle-PPT environment `Z` over `bhAdaptivePartyInterface.sum (WordInterface.net control)` with a
reachable reply cap `hcap` on `liftAdaptiveAdversary (A.machine ·)`, `(bhOTPChannelSampled F d, A)`
is `Computational.Close` to
`(fsmtGroupAdaptive F d, compAdaptiveSim (bhOTPSimSampled F d A.initial) A)`. -/
theorem close_bhOTPChannelSampled_fsmt_compAdaptiveSim_of_ddh (F : DecodablePrimeOrderGroupFamily)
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
      (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z) :=
  close_compAdaptiveSim_of_dummy hA hZ hcap (close_bhOTPChannelSampled_fsmt_of_ddh F hddh)

end Cslib.Crypto.Protocols.UC
