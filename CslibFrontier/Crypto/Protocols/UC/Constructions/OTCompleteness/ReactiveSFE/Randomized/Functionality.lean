/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Semantics
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Ideal Randomized Multi-Round Reactive Secure Function Evaluation with Abort

Original library construction (no cited external theorem; historical background `#1212` and
`#5285`) proving the top-level certificates for `fReactiveRandSFE` (defined in
`ReactiveSFE.Randomized.Semantics`): uniform strict PPT, reachable reply-length caps, and exact
zero-tape (`wRand = 0`) recovery of deterministic `fReactiveSFE` with `Profile.execCut` witness
transport.

## Model boundary and design notes

* **Placeholder tape pre-allocation.** Because `IdealFunctionality.PPTCertificate`'s additive state
  growth depends only on the activating request word (not on `κ`), `tapes` is initialized with
  `cfg.maxRounds κ` `false`-filled words of length `wRand κ` and overwritten in place via `List.set`
  when each round's final party submits, adding zero encoded state bits per tape draw (so
  `fReactiveRandSFE_isPPT` requires unary-to-unary `cfg.maxRounds` and `wRand`, binary-output
  `cfg.wIn`, and unary-to-unary `cfg.wState` and `cfg.wOut`). Because `query r` requires
  `prefixSubmitted r`, every round `t ≤ r` has completed before its tape is read, so no placeholder
  is ever observed.
* **Exact uniform per-round coins.** `BitString.uniformBits` draws exact uniform bit strings per
  round (independent across rounds and inputs); non-dyadic distributions are not modeled.
* **Scope.** Fixed constant party count `n` (`[NeZero n]` for word ports, strict PPT, and reply
  caps; all `n : ℕ` for definitions and zero-tape execution equality), single session, static
  corruption, corruption-gated abort, pull-based binary word-port UC model; no equivalence with
  interactive Turing machine UC [Canetti2020] is claimed. The coin-sharing hybrid, multi-round
  coupling, UC emulation, and bit-OT composition live in `ReactiveSFE.Randomized.Hybrid` and
  `ReactiveSFE.Randomized`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandExecCutTarget`: execution-cut target profile for
  `fReactiveRandSFE`.

## Main results

* `Cslib.Crypto.Protocols.UC.fReactiveRandSFE_isPPT`,
  `Cslib.Crypto.Protocols.UC.fReactiveRandSFE_replyCap`,
  `Cslib.Crypto.Protocols.UC.execCap_fReactiveRandSFE_of_cost`: uniform strict-PPT certificate,
  reachable `Computational.ReplyCap`, and ideal-side `Computational.ExecCap`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fReactiveRandSFE_eq_fReactiveSFE_of_wRand_eq_zero`,
  `Cslib.Crypto.Protocols.UC.witness_fReactiveRandSFE_fReactiveSFE_of_wRand_eq_zero`: exact
  zero-tape recovery of deterministic `fReactiveSFE` and `Profile.execCut` witness transport.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): randomized functionalities on shared random tapes.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  single-shot ideal SFE with abort adapted by `fReactiveSFE`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Uniform strict-PPT certificate and reply cap for `fReactiveRandSFE` -/

private theorem isPPTOn_randOnInput (m : ℕ) {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hwOut : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    IsPPTOn (encProd (reactiveSFEPartyPort (m + 1)).query (encReactiveRandSFEState m))
      (encProd (reactiveSFEPartyPort (m + 1)).reply (encReactiveRandSFEState m))
      (fun ⟨⟨i, x⟩, s⟩ => s.onInput cfg F i x) := by
  open ComputableInPolyTime in
  let eIn := encProd (reactiveSFEPartyPort (m + 1)).query (encReactiveRandSFEState m)
  let eSR := encProd (encReactiveRandSFEState m) encNat
  have hq : ComputableInPolyTime (fun ⟨⟨i, x⟩, _⟩ => (i, reactiveSFEInputEquiv x))
      eIn (encProd (encFinEnum (Fin (m + 1))) (encProd encNat (encSilentOption encBits))) :=
    (fst _ _).of_enc_eq fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun ⟨⟨_, x⟩, s⟩ => ((s, (reactiveSFEInputEquiv x).1), (reactiveSFEInputEquiv x).2))
      eIn (encProd eSR (encSilentOption encBits)) :=
    ((snd _ _).prod hq.snd'.fst').prod hq.snd'.snd'
  refine (IsPPTOn.finite_cases (tag := fun ⟨⟨i, _⟩, _⟩ => i)
    (branch := fun i ⟨⟨_, x⟩, s⟩ =>
      let (r, opt) := reactiveSFEInputEquiv x
      if opt.isSome then s.onInput cfg F i (.input r (opt.getD []))
      else s.onInput cfg F i (.query r))
    hq.fst' fun i =>
    (IsPPTOn.cond (snd eSR (encSilentOption encBits)).optionIsSome
      (isPPTOn_reactiveRandOnInput_submit (F := F) hR hwIn i)
      (isPPTOn_reactiveRandOnInput_query hR hwState hwOut hF i)).preprocess hprep).congr
    fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

/-- For every fixed `n ≥ 1`, `fReactiveRandSFE n cfg wRand F` is uniform strict PPT over
`(reactiveSFEPartyPort n, reactiveSFEBackPort n)` whenever `maxRounds`, `wState`, `wRand`, and
`wOut` are unary-to-unary, `wIn` is unary-to-binary, and `F` is polynomial-time computable from
`(1^κ, u)` (static-corruption, pull-based word-port UC model; not ITM UC [Canetti2020]). -/
theorem fReactiveRandSFE_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    (fReactiveRandSFE n cfg wRand F).IsPPT (reactiveSFEPartyPort n) (reactiveSFEBackPort n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    let dec := reactiveRandSFEStateDecoder m
    let pp := reactiveSFEPartyPort (m + 1)
    let bp := reactiveSFEBackPort (m + 1)
    have hRB := ComputableInPolyTime.unary_to_binary.comp hR
    have hκ := ComputableInPolyTime.fst encUnary (encFinite (Finset (Fin (m + 1))))
    have hca : ComputableInPolyTime
        (fun p : ℕ × Finset (Fin (m + 1)) => decide p.2.Nonempty)
        (encProd encUnary (encFinite (Finset (Fin (m + 1))))) encBool :=
      (ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.snd _ _).decide_eq' (.const ∅))).of_enc_eq fun ⟨_, C⟩ =>
        congrArg encBool (by by_cases h : C = ∅ <;> simp [h, ← Finset.ne_empty_iff_nonempty])
    have hinit : ComputableInPolyTime (fun p : ℕ × Finset (Fin (m + 1)) =>
        ({ base := { secParam := p.1, canAbort := decide p.2.Nonempty }
           tapes := List.replicate (cfg.maxRounds p.1) (List.replicate (wRand p.1) false) } :
          ReactiveRandSFEState (m + 1)))
        (encProd encUnary (encFinite (Finset (Fin (m + 1))))) (encReactiveRandSFEState m) :=
      encReactiveRandSFEState_mk_polyTime m
        (encReactiveSFEState_mk_polyTime m hκ (.const []) (.const []) (.const false) hca)
        (ComputableInPolyTime.replicate (hR.comp hκ)
          ((ComputableInPolyTime.bitsReplicate false).comp (hwRand.comp hκ)))
    have hdec := (pp.queryDecoder.computableInPolyTime.comp (.fst encBits encBits)).prod
      (dec.computableInPolyTime.comp (.snd encBits encBits))
    refine ⟨{
      stateCodec := WordCodec.ofDecoder dec
      init := isPPTOn_iff_encoded.mp hinit.isPPTOn
      onInput := ((isPPTOn_randOnInput m hRB hwState hwIn hwOut hF).map
        (f := fun r => (pp.reply r.1, encReactiveRandSFEState m r.2))
        (.of_eq fun _ => rfl)).preprocess hdec
      onBackdoor := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
        (comp_reactiveRandOnBackdoor m hRB)
      normalize := dec.computableInPolyTime.encoding_comp
      growth := fun req => 32 * ((pp.query (pp.queryDecoder.decode req)).length +
        (bp.query (bp.queryDecoder.decode req)).length) + (32 * (m + 1) + 64)
      growth_poly := ((PolyBounded.const 32).mul
        (pp.queryDecoder.computableInPolyTime.polyBounded_length.add
          bp.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const _)
      preserve_onInput := fun req s res hres => by
        have h := length_reactiveRandOnInput_le cfg F (pp.queryDecoder.decode req).1
          (pp.queryDecoder.decode req).2 s res.1 res.2 hres
        rw [Prod.mk.eta] at h
        dsimp only [pp, bp, WordCodec.ofDecoder, dec] at h ⊢
        omega
      preserve_onBackdoor := fun req s res hres => by
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
        have h := length_reactiveRandOnBackdoor_le cfg (bp.queryDecoder.decode req) s
        dsimp only [pp, bp, WordCodec.ofDecoder, dec] at h ⊢
        omega }⟩

private theorem randOnInput_reply_and_sec {n : ℕ} [NeZero n] (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (i : Fin n) (x : ReactiveSFEInput)
    (s : ReactiveRandSFEState n) :
    ∀ res ∈ (s.onInput cfg F i x).eval.support,
      ((reactiveSFEPartyPort n).reply res.1).length ≤ cfg.wOut s.base.secParam + 2 ∧
        res.2.base.secParam = s.base.secParam := by
  intro res hres
  change ((sfeFamilyPartyPort n).reply res.1).length ≤ _ ∧ _
  rw [length_sfeFamilyPartyPort_reply]
  cases x with
  | input r val =>
    dsimp only [ReactiveRandSFEState.onInput] at hres
    split_ifs at hres
    · rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hres
      obtain ⟨_, _, rfl⟩ := hres
      exact ⟨Nat.zero_le _, rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact ⟨Nat.zero_le _, rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact ⟨Nat.zero_le _, rfl⟩
  | query r =>
    dsimp only [ReactiveRandSFEState.onInput] at hres
    split_ifs at hres <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres <;> simp

/-- Uniform reachable `Computational.ReplyCap` for statically routed
`fReactiveRandSFE n cfg wRand F` whenever `cfg.wOut` is `PolynomiallyBounded` (no assumption on
`maxRounds`, `wState`, `wIn`, `wRand`, or `F`), for every corruption set and environment. -/
theorem fReactiveRandSFE_replyCap (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (hwOut : PolynomiallyBounded cfg.wOut)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) :
    Computational.ReplyCap
      (fun κ set => corruptRouter set ((fReactiveRandSFE n cfg wRand F).toProtocol κ set))
      WordInterface.empty (reactiveSFEPartyPort n) (reactiveSFEIdealNetPort n) Cset Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hwOut
  let cap : EnvParam → ℕ := fun e => max (c * (e.secParam + 1) ^ d + 2) (4 * n + 8) + 1
  refine ⟨cap, by realize_ppt [cap], fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl : s0 = { base := { secParam := e.secParam, canAbort := decide Cset.Nonempty }
                      tapes := List.replicate (cfg.maxRounds e.secParam)
                        (List.replicate (wRand e.secParam) false) } :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  refine RepliesFitOn.of_inv _ WordInterface.empty
    (WordInterface.protocol (reactiveSFEPartyPort n) (reactiveSFEIdealNetPort n))
    e.replyBound (cap e) (fun s : ReactiveRandSFEState n => s.base.secParam = e.secParam)
    (fun q s y hs hy => ?_) oracle (Z e.secParam e.aux) _ rfl sO
  have hy' := mem_closeEval_of_mem_lowerWith_empty hy
  have hle := hcd e.secParam
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · erw [closeEval_corruptRouter_inl] at hy'
    split_ifs at hy' with hi
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      exact ⟨Nat.zero_le _, hs⟩
    · obtain ⟨hr, hsec⟩ := randOnInput_reply_and_sec cfg F i x s y
        ((congrArg (y ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hy')
      rw [hs] at hr
      exact ⟨by dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, cap]
                omega, hsec.trans hs⟩
  · by_cases hi : i ∈ Cset
    · erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, PMF.mem_support_map_iff] at hy'
      obtain ⟨r, hr, rfl⟩ := hy'
      obtain ⟨hrep, hsec⟩ := randOnInput_reply_and_sec cfg F i x s r
        ((congrArg (r ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hr)
      rw [hs] at hrep
      refine ⟨?_, hsec.trans hs⟩
      change (encSum (reactiveSFEPartyPort n).reply (reactiveSFEBackPort n).reply
        (Sum.inl r.1)).length ≤ cap e
      enc_len [cap]
    · erw [closeEval_corruptRouter_inr_inl_notMem _ _ hi] at hy'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      refine ⟨?_, hs⟩
      change (encSum (sfeFamilyPartyPort n).reply (reactiveSFEBackPort n).reply
        (Sum.inl none)).length ≤ cap e
      enc_len [length_sfeFamilyPartyPort_reply, cap]
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hy'
    obtain ⟨r, hr, rfl⟩ := hy'
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      ((congrArg (r ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hr)
    have hrep := length_sfeBackPort_reply_le n (s.base.onBackdoor cfg bq).1
    have hsec : (s.base.onBackdoor cfg bq).2.secParam = s.base.secParam := by
      cases bq <;> dsimp only [ReactiveSFEState.onBackdoor] <;> split_ifs <;> rfl
    refine ⟨?_, hsec.trans hs⟩
    change (encSum (reactiveSFEPartyPort n).reply (sfeBackPort n).reply
      (Sum.inr (s.base.onBackdoor cfg bq).1)).length ≤ cap e
    enc_len [cap]

/-! ### Exact zero-tape (`wRand = 0`) recovery of deterministic `fReactiveSFE` -/

private theorem reactiveRandEvalAt_nil {n : ℕ} (wState wOut : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (r : ℕ) (i : Fin n) :
    reactiveRandEvalAt wState wOut F xs (fun _ => []) r i =
      reactiveSFEEvalAt wState wOut F xs r i := by
  have hst : ∀ t, reactiveRandStateAt wState F xs (fun _ => []) t =
      reactiveSFEStateAt wState F xs t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [reactiveRandStateAt, reactiveRandNextState, reactiveSFEStateAt,
        reactiveSFENextState, ih]
  simp [reactiveRandEvalAt, reactiveSFEEvalAt, hst]

private theorem eval_randOnInput_of_tapes_nil {n : ℕ} (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (i : Fin n) (r : ℕ) (v : List Bool)
    {s : ReactiveRandSFEState n} (hs : ∀ t, s.tapes.getD t [] = []) :
    (s.onInput cfg F i (.input r v)).eval =
      PMF.pure (none,
        { base := (s.base.onInput cfg F i (.input r v)).2
          tapes := if decide (r < cfg.maxRounds s.base.secParam) &&
              decide (v.length = cfg.wIn s.base.secParam) &&
              (s.base.inputs.lookup (r, i)).isNone &&
              ({ s.base with inputs := ((r, i), v) :: s.base.inputs } :
                ReactiveSFEState n).roundSubmitted r then
            s.tapes.set r [] else s.tapes }) := by
  dsimp only [ReactiveRandSFEState.onInput, ReactiveSFEState.onInput]
  by_cases h1 : (decide (r < cfg.maxRounds s.base.secParam) &&
      decide (v.length = cfg.wIn s.base.secParam) && (s.base.inputs.lookup (r, i)).isNone) = true
  · rw [hs r]
    by_cases h2 : ({ s.base with inputs := ((r, i), v) :: s.base.inputs } :
        ReactiveSFEState n).roundSubmitted r = true <;> simp [h1, h2]
  · simp [h1]

/-- At any security parameter `κ` with empty random tapes (`wRand κ = 0`), `fReactiveRandSFE` has
the exact same execution output law as deterministic `fReactiveSFE`, regardless of `wRand` at
`κ' ≠ κ`. Holds for every `n : ℕ` (including `n = 0`), with no computability assumption and for
arbitrary adversaries and environments. -/
theorem eval_exec_fReactiveRandSFE_eq_fReactiveSFE_of_wRand_eq_zero {n : ℕ}
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} (F : ℕ × List Bool → List Bool) {κ : ℕ}
    (hwRand : wRand κ = 0) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (fReactiveRandSFE n cfg wRand F).toProtocol A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol A Cset Z κ z).eval := by
  let Inv (s : ReactiveRandSFEState n) : Prop := ∀ t, s.tapes.getD t [] = []
  refine eval_exec_eq_of_kernel (π₁ := (fReactiveRandSFE n cfg wRand F).toProtocol)
    (π₂ := (fReactiveSFE n cfg F).toProtocol) A Cset Z κ z Inv
    (fun s => (PMF.pure s.base : PMF (ReactiveSFEState n))) (PMF.pure_bind _ _) ?_ ?_ ?_
  · intro s hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    intro t
    by_cases ht : t < cfg.maxRounds κ <;> simp [hwRand, ht, List.getD_eq_getElem?_getD]
  · rintro (⟨i, ⟨r, v⟩ | ⟨r⟩⟩ | q) (s : ReactiveRandSFEState n) hs
    · change (Machine.closeEval (ProbOracleComp.sample (s.onInput cfg F i (.input r v)))).bind
          (fun y => (PMF.pure y.2.base).map (y.1, ·)) =
        (PMF.pure s.base).bind fun b => PMF.pure (b.onInput cfg F i (.input r v))
      rw [Machine.closeEval_sample, eval_randOnInput_of_tapes_nil cfg F i r v hs, PMF.pure_bind,
        PMF.pure_map, PMF.pure_bind]
      dsimp only [ReactiveSFEState.onInput]
      split_ifs <;> rfl
    · change (Machine.closeEval (ProbOracleComp.sample (s.onInput cfg F i (.query r)))).bind
          (fun y => (PMF.pure y.2.base).map (y.1, ·)) =
        (PMF.pure s.base).bind fun b => PMF.pure (b.onInput cfg F i (.query r))
      rw [Machine.closeEval_sample, PMF.pure_bind]
      dsimp only [ReactiveRandSFEState.onInput, ReactiveSFEState.onInput]
      split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
      rw [show (fun t => s.tapes.getD t []) = fun _ => [] from funext hs, reactiveRandEvalAt_nil]
    · change (PMF.pure (s.onBackdoor cfg q)).bind (fun y => (PMF.pure y.2.base).map (y.1, ·)) =
        (PMF.pure s.base).bind fun b => PMF.pure (b.onBackdoor cfg q)
      simp only [PMF.pure_bind, PMF.pure_map]
      rfl
  · rintro (⟨i, ⟨r, v⟩ | ⟨r⟩⟩ | q) (s : ReactiveRandSFEState n) hs
    · intro (y : Option (SFEOutput (List Bool)) × ReactiveRandSFEState n) hy
      have hy' : y ∈ (s.onInput cfg F i (.input r v)).eval.support :=
        (congrArg (y ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hy
      rw [eval_randOnInput_of_tapes_nil cfg F i r v hs, PMF.mem_support_pure_iff] at hy'
      subst hy'
      intro t
      dsimp only
      split_ifs
      · by_cases hrt : r = t
        · subst hrt
          by_cases hl : r < s.tapes.length
          · exact Cslib.ForMathlib.List.getD_set_self hl
          · simpa [List.set_eq_of_length_le (Nat.le_of_not_lt hl)] using hs r
        · exact (Cslib.ForMathlib.List.getD_set_ne hrt).trans (hs t)
      · exact hs t
    · intro (y : Option (SFEOutput (List Bool)) × ReactiveRandSFEState n) hy
      have hy' : y ∈ (s.onInput cfg F i (.query r)).eval.support :=
        (congrArg (y ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hy
      dsimp only [ReactiveRandSFEState.onInput] at hy'
      split_ifs at hy' <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy' <;> exact hs
    · intro (y : SFEBackdoorReply n × ReactiveRandSFEState n) hy
      exact (PMF.mem_support_pure_iff _ _).mp hy ▸ hs

/-- Exact simulator-preserving `Computational.Profile.execCut` witness transporting
`fReactiveRandSFE` directly to deterministic `fReactiveSFE` whenever `∀ κ, wRand κ = 0`. -/
theorem witness_fReactiveRandSFE_fReactiveSFE_of_wRand_eq_zero {n : ℕ} [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} (F : ℕ × List Bool → List Bool)
    (hwRand : ∀ κ, wRand κ = 0) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) ctl) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveRandSFE n cfg wRand F).toProtocol)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (fReactiveRandSFE n cfg wRand F).toProtocol (fReactiveSFE n cfg F).toProtocol S S where
  eligible := ⟨hS, trivial⟩
  carry Cset Z hZ := by
    obtain ⟨hZ, hA, cap, hcap, hfit⟩ := hZ
    refine ⟨hZ, hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
    apply RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter Cset
      ((fReactiveRandSFE n cfg wRand F).toProtocol e.secParam Cset)) _ hs (hfit e σ oracle t)
    intro p
    simpa only [exec_dummyAdversary] using
      (eval_exec_fReactiveRandSFE_eq_fReactiveSFE_of_wRand_eq_zero F (hwRand e.secParam)
        (dummyAdversary n _ _) Cset (fun _ _ => p) []).symm
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_fReactiveRandSFE_eq_fReactiveSFE_of_wRand_eq_zero F (hwRand κ) S Cset Z

/-! ### Execution-cut target profile and ideal-side `ExecCap` -/

/-- Execution-cut target profile for `fReactiveRandSFE n cfg wRand F`, admitting only environments
with polynomially bounded untruncated ideal executions (`Computational.ExecCap`). -/
@[expose] def reactiveRandExecCutTarget (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR :=
  Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
    (fReactiveRandSFE n cfg wRand F).toProtocol

/-- Ideal-side `Computational.ExecCap` of `fReactiveRandSFE n cfg wRand F` for every strict-PPT
simulator and every `HasPolyRequestCost` environment, assuming only `PolynomiallyBounded cfg.wOut`
(no uniformity on `maxRounds`, `wState`, `wIn`, `wRand`, or `F`). -/
theorem execCap_fReactiveRandSFE_of_cost (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool) (hwOut : PolynomiallyBounded cfg.wOut)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) ctl) (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z :=
  ⟨(hS.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hZ,
    fReactiveRandSFE_replyCap n cfg wRand F hwOut Cset _⟩

end Cslib.Crypto.Protocols.UC

end
