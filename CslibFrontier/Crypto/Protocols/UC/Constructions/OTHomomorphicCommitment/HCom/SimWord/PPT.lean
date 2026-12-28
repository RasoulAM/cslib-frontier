/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for `hComSim0Word`

Certifies uniform strict PPT (`hComSim0Word_isPPT`) for the computable word-state straight-line
simulator `hComSim0Word cap` (`HCom.SimWord.Core`, #1212; exact execution equivalence with
`hComSim0 cap` is `eval_exec_hComSim0Word_eq` in `HCom.SimWord.Equiv`) over `hComIdealNetPort` and
`hComRealNetPort`.

The per-activation handler strict oracle-PPT certificate is
`HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle` (`HCom.SimWord.PolyTime`), and the
reply-bound-independent single-activation state-growth and reply-length bounds are proved in
`HCom.SimWord.Growth` (`length_hComSim0Word_handle_le`). This module assembles
`hComSim0WordCertificate` (`PPTCertificate`, with `hComSim0WordCertificate_codec`), packages
`hComSim0Word_isPPT`, lifts uniform strict-PPT closure to `compSim (hComSim0Word cap) A` for every
`SteadyAdversaryAdmissible` adversary `A` (`isPPT_compSim_hComSim0Word`), and certifies
`steadyAdversaryAdmissible_hComSim0Word` by bounding each activation's outgoing ideal-network
request cost linearly in the incoming query length.

## Main results

* `Cslib.Crypto.Protocols.UC.hComSim0Word_isPPT`: uniform strict-PPT certificate for
  `hComSim0Word cap` (`Adversary.IsPPT (hComSim0Word cap) hComIdealNetPort hComRealNetPort`),
  matching `hComNetPort` inside `hComRealNetPort` and `fHComWord`'s ideal network port
  `hComIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComSim0Word`: uniform strict-PPT closure of
  `compSim (hComSim0Word cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.
* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hComSim0Word`: per-activation outgoing
  ideal-network `WordInterface.requestCost` bound (`3 * |q| + 20`) for `hComSim0Word cap`, holding
  for an arbitrary capacity schedule `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_hComSim0Word`: `hComSim0Word cap` is itself
  `SteadyAdversaryAdmissible`, so it composes with any outer strict-PPT simulator over
  `hComIdealNetPort` and discharges the simulator-steadiness premise of parallel-session
  composition.

## Scope and guarantees

`adversaryRequestCostBounded_hComSim0Word` holds for every capacity schedule `cap : ℕ → ℕ` (with
no computability or growth premise). For any capacity schedule `cap : ℕ → ℕ` computable in
polynomial time from unary `κ` to unary `cap κ`, `hComSim0Word_isPPT`, `isPPT_compSim_hComSim0Word`,
and `steadyAdversaryAdmissible_hComSim0Word` operate inside this library's
two-party, static-corruption, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`), with `isPPT_compSim_hComSim0Word`
requiring `SteadyAdversaryAdmissible` and full word-level HCom realization composition in
unresolved scope tracked under `#1212` / `#5293` / `#10521`; no equivalence with [Canetti2020]
interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability HCom HComWordInternal

private noncomputable def hComSimGrowth (cap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  16 * (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode w)).length +
    368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128

private theorem polyBounded_hComSimGrowth {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => hComSimGrowth cap pair.1 pair.2) := by
  have hqDec := hComRealNetPort.queryDecoder.computableInPolyTime
  have hq : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool =>
        hComRealNetPort.query (hComRealNetPort.queryDecoder.decode pair.2))
      (encProd (encPPTParam 2) encBits) encBits := by
    realize_ppt
  have hκ : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt
  obtain ⟨gq, hgq_poly, hgq⟩ := hq.polyBounded_length
  obtain ⟨gκ, hgκ_poly, hgκ⟩ := hκ.polyBounded_length
  obtain ⟨gc, hgc_poly, hgc⟩ := (hcap.comp hκ).polyBounded_length
  let boundFn : PPTParam 2 × List Bool → ℕ := fun pair =>
    let n := (encProd (encPPTParam 2) encBits pair).length
    16 * gq n + 368 * (gκ n + 1) * (gc n + gκ n + 1) + 128
  have hb_poly : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      boundFn := by
    dsimp only [boundFn]
    growth_poly [hgq_poly, hgκ_poly, hgc_poly]
  refine hb_poly.mono fun pair => ?_
  have h1 := hgq pair
  have h2 := hgκ pair
  have h3 := hgc pair
  dsimp only [Function.comp_apply] at h3
  simp only [encBits_apply, encUnary_apply, List.length_replicate] at h1 h2 h3
  have hmul : 368 * (pair.1.secParam + 1) * (cap pair.1.secParam + pair.1.secParam + 1) ≤
      368 * (gκ (encProd (encPPTParam 2) encBits pair).length + 1) *
        (gc (encProd (encPPTParam 2) encBits pair).length +
          gκ (encProd (encPPTParam 2) encBits pair).length + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ h2)) (by omega)
  set ql := (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode pair.2)).length
  have h1' : ql ≤ gq ((encProd (encPPTParam 2) encBits) pair).length := h1
  dsimp only [hComSimGrowth, boundFn]
  change 16 * ql + 368 * (pair.1.secParam + 1) * (cap pair.1.secParam + pair.1.secParam + 1) + 128 ≤
    _
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h1') hmul) le_rfl

private theorem preserve_hComSim0WordCertificate (cap : ℕ → ℕ)
    (p : PPTParam 2) (request : (WordInterface.net hComRealNetPort).Channel × List Bool)
    (s : HComSimWordState) (result : List Bool × List Bool)
    (hr : result ∈ OracleComp.support (wordHandle (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort)
      (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder) p request
      ((WordCodec.ofDecoder hComSimWordStateDecoder).enc s))) :
    result.2.length ≤ ((WordCodec.ofDecoder hComSimWordStateDecoder).enc s).length +
      hComSimGrowth cap p request.2 := by
  dsimp only [wordHandle] at hr
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  have hdec : hComSimWordStateDecoder.decode (encHComSimWordState s) = s :=
    hComSimWordStateDecoder.decode_enc s
  have hq : (WordInterface.net hComRealNetPort).decodeQuery request.1 request.2 =
      hComRealNetPort.queryDecoder.decode request.2 := rfl
  rw [hdec, hq] at hy
  have hle := (length_hComSim0Word_handle_le cap p.secParam p.replyBound p.corrupted
    (hComRealNetPort.queryDecoder.decode request.2) s hy).2
  change (encHComSimWordState y.2).length ≤ (encHComSimWordState s).length +
    hComSimGrowth cap p request.2
  dsimp only [hComSimGrowth]
  simp only [Nat.add_assoc] at hle ⊢
  exact hle

/-- Uniform strict-PPT `PPTCertificate` for `hComSim0Word cap` over `hComIdealNetPort` and
`hComRealNetPort`, whenever `cap` is computable in polynomial time from unary `κ` to unary
`cap κ`. -/
noncomputable def hComSim0WordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PPTCertificate (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort) where
  codec := fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder
  init := by
    refine (ComputableInPolyTime.const (encHComSimWordState {})).isPPTOn.congr fun _ => ?_
    change (ProbComp.eval (encHComSimWordState <$> pure {}) : PMF (List Bool)) = _
    rw [map_pure, ProbComp.eval_pure]
    rfl
  handle := isOraclePPTOn_hComSim0Word_wordHandle hcap
  normalize := WordCodec.computable_normalize_ofDecoder hComSimWordStateDecoder
  growth := hComSimGrowth cap
  growth_poly := polyBounded_hComSimGrowth hcap
  preserve := preserve_hComSim0WordCertificate cap

/-- Codec equation for `hComSim0WordCertificate`. -/
@[simp] theorem hComSim0WordCertificate_codec {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComSim0WordCertificate hcap).codec κ C = WordCodec.ofDecoder hComSimWordStateDecoder := by
  rfl

/-- Uniform strict-PPT theorem for `hComSim0Word cap` over `hComIdealNetPort` and
`hComRealNetPort`, for any capacity schedule `cap` computable in polynomial time from unary `κ` to
unary `cap κ`. -/
theorem hComSim0Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComSim0Word cap).IsPPT hComIdealNetPort hComRealNetPort :=
  ⟨hComSim0WordCertificate hcap⟩

/-- Uniform strict-PPT closure of the composed simulator `compSim (hComSim0Word cap) A` for
every `SteadyAdversaryAdmissible` adversary `A` targeting `hComRealNetPort`, via
`SteadyAdversaryAdmissible.isPPT_compSim`. -/
theorem isPPT_compSim_hComSim0Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : Adversary 2 AdvQ AdvR (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR)}
    (hA : SteadyAdversaryAdmissible hComRealNetPort control A) :
    (compSim (hComSim0Word cap) A).IsPPT hComIdealNetPort control :=
  hA.isPPT_compSim (hComSim0Word_isPPT hcap)

/-! ### Outgoing request cost and steady admissibility -/

private abbrev simCost : ℕ ⊕ RoutedNetQ 2 HComInput HComBackdoor → ℕ :=
  (WordInterface.net hComIdealNetPort).requestCost

private theorem cost_qIdeal (q : RoutedNetQ 2 HComInput HComBackdoor) :
    (qIdeal q).IsCostBounded simCost ((hComIdealNetPort.query q).length + 1) :=
  OracleComp.IsCostBounded.query (cost := simCost) (Sum.inr q)

private theorem cost_ite {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp HComIdealNetSpec α} {B : ℕ}
    (ha : P → a.IsCostBounded simCost B) (hb : ¬P → b.IsCostBounded simCost B) :
    (if P then a else b).IsCostBounded simCost B :=
  iteInduction (motive := (OracleComp.IsCostBounded simCost · B)) ha hb

private theorem length_ideal_back_le (bq : HComBackdoor) :
    (hComIdealNetPort.query (.inr bq)).length ≤ match bq with
      | .queryCommit id | .deliverCommit id => (encNat id).length + 8
      | .queryOpen ids | .deliverOpen ids => (encList encNat ids).length + 8
      | .abort => 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  cases bq <;>
  · change (true :: encHComBackdoor _).length ≤ _
    rw [encHComBackdoor_apply]
    enc_len [encHComBackdoor_toSum, hu]

private theorem length_ideal_party_le (id : ℕ) (b : Bool) (ids : List ℕ) :
    (hComIdealNetPort.query (.inl (0, .commit id b))).length ≤ 2 * (encNat id).length + 8 ∧
      (hComIdealNetPort.query (.inl (0, .openLin ids))).length ≤
        (encList encNat ids).length + 8 := by
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  refine ⟨?_, ?_⟩ <;>
  · change (false :: encProd (encFinEnum (Fin 2)) encHComInput (0, _)).length ≤ _
    enc_len [encFinEnum_fin_apply, encHComInput_apply, encHComInput_toSum, hb]

private theorem cost_abort_pure {α : Type}
    (f : RoutedNetR HComOutput (Option HComOutput) → α) {B : ℕ} (hB : 9 ≤ B) :
    (qIdeal (.inr .abort) >>= fun r => pure (f r)).IsCostBounded simCost B :=
  ((cost_qIdeal _).mono
    ((Nat.add_le_add_right (length_ideal_back_le .abort) 1).trans hB)).bind_pure

private theorem cost_settleOpen (κ : ℕ) (ids : List ℕ) (y : Bool) (tag delta : List Bool)
    (s : HComSimWordState) :
    (s.settleOpen κ ids y tag delta).IsCostBounded simCost
      (2 * (encList encNat ids).length + 20) := by
  dsimp only [HComSimWordState.settleOpen]
  refine cost_ite (fun _ => ?_) (fun _ => cost_abort_pure _ (by omega))
  have h1 := (length_ideal_party_le 0 false ids).2
  have h2 := length_ideal_back_le (.deliverOpen ids)
  dsimp only at h2
  exact ((cost_qIdeal _).bind fun _ => (cost_qIdeal _).bind_pure).mono (by omega)

private theorem cost_skip_query {β : Type} (skip : Bool) (bq : HComBackdoor) (miss : β)
    (cont : RoutedNetR HComOutput (Option HComOutput) → ProbOracleComp HComIdealNetSpec β)
    {B : ℕ} (hB : (hComIdealNetPort.query (.inr bq)).length + 1 ≤ B)
    (hcont : ∀ r, (cont r).IsCostBounded simCost 0) :
    (if skip then pure miss else qIdeal (.inr bq) >>= cont).IsCostBounded simCost B :=
  cost_ite (fun _ => .pure _ _) fun _ => ((cost_qIdeal _).bind_zero_right hcont).mono hB

private theorem cost_netSendSetupChallenge (c κ : ℕ) (C : Finset (Fin 2))
    (s : HComSimWordState) {B : ℕ} (hB : 9 ≤ B) :
    (s.netSendSetupChallenge c κ C).IsCostBounded simCost B := by
  dsimp only [HComSimWordState.netSendSetupChallenge]
  refine cost_ite (fun _ => .pure _ _) fun _ => ?_
  cases s.chalEs with
  | some _ => exact .pure _ _
  | none =>
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
    | aborted => exact cost_abort_pure _ hB
    | pending => exact .pure _ _
    | ready _ => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _

private theorem cost_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimWordState) :
    (s.netHandle c κ C nq).IsCostBounded simCost (3 * (hComNetPort.query nq).length + 20) := by
  cases nq with
  | startCommitterSetup | startVerifierSetup => exact .pure _ _
  | sendSetupChallenge => exact cost_netSendSetupChallenge c κ C s (by omega)
  | sendSetupResponse _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendSetupResponse]
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases s.setupResp with
    | some _ => exact .pure _ _
    | none =>
      exact cost_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _) fun _ => .pure _ _
  | verifySetup _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netVerifySetup]
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases s.chalEs with
    | none => exact .pure _ _
    | some _ =>
      exact cost_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
        cost_ite (fun _ => .pure _ _) fun _ => cost_abort_pure _ (by omega)) fun _ =>
        cost_ite (fun _ => .pure _ _) fun _ => .pure _ _
  | sendCommit id =>
    have hq := length_sendCommit_le_hComNetPort id
    have hb := length_ideal_back_le (.queryCommit id)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendCommit] at hb ⊢
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases s.sentD.lookup id with
    | some _ => exact .pure _ _
    | none =>
      refine cost_skip_query _ _ _ _ (by omega) fun r => ?_
      rcases r with _ | (_ | (_ | _ | _)) <;>
        first | exact .pure _ _ | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  | recvCommit id d =>
    have hq := length_recvCommit_le_hComNetPort id d
    have hp := (length_ideal_party_le id (d ^^ (s.extractedU.getD []).getD id false) []).1
    have hb := length_ideal_back_le (.deliverCommit id)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netRecvCommit] at hb ⊢
    exact cost_ite (fun _ => .pure _ _) fun _ =>
      cost_ite (fun _ => ((cost_qIdeal _).bind fun _ => (cost_qIdeal _).bind_pure).mono (by omega))
        fun _ => cost_ite (fun _ => ((cost_qIdeal _).mono (by omega)).bind_pure) fun _ => .pure _ _
  | sendOpen ids =>
    have hq := length_sendOpen_le_hComNetPort ids
    have hb := length_ideal_back_le (.queryOpen ids)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendOpen] at hb ⊢
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases s.sentOpen.lookup ids with
    | some _ => exact .pure _ _
    | none =>
      refine cost_skip_query _ _ _ _ (by omega) fun r => ?_
      rcases r with _ | (_ | (_ | _ | _)) <;>
        first | exact .pure _ _ | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  | recvOpen ids y tag =>
    have hq := length_recvOpen_le_hComNetPort ids y tag
    have hb := length_ideal_back_le (.deliverOpen ids)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netRecvOpen] at hb ⊢
    exact cost_ite (fun _ => .pure _ _) fun _ =>
      cost_ite (fun _ => cost_ite (fun _ => (cost_settleOpen κ ids y tag _ _).mono (by omega))
        fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (cost_settleOpen κ ids y tag _ _).mono (by omega))
        fun _ => cost_ite (fun _ => ((cost_qIdeal _).mono (by omega)).bind_pure) fun _ => .pure _ _

private theorem hComSim0Word_sends (cap : ℕ → ℕ) :
    ∃ budget : PPTParam 2 → List Bool → ℕ,
      ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
        (encProd (encPPTParam 2) encBits) encUnary ∧
      ∀ (p : PPTParam 2) (req : List Bool) (s : HComSimWordState),
        OracleComp.IsCostBounded simCost
          (((hComSim0Word cap p.secParam p.corrupted).handle
            (hComRealNetPort.queryDecoder.decode req)).run s)
          (budget p req) := by
  refine ⟨fun _ w => 3 * (hComRealNetPort.query
    (hComRealNetPort.queryDecoder.decode w)).length + 20, ?_, fun p w s => ?_⟩
  · have _ := hComRealNetPort.queryDecoder.computableInPolyTime
    realize_ppt
  · dsimp only
    generalize hComRealNetPort.queryDecoder.decode w = q
    rcases q with _ | nq | ⟨sid, rq⟩
    · exact .pure _ _
    · have hq : (hComNetPort.query nq).length ≤
          (hComRealNetPort.query (.inr (.outer nq))).length := by
        change _ ≤ (true :: false :: hComNetPort.query nq).length
        simp only [List.length_cons]
        omega
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((cost_netHandle (cap p.secParam) p.secParam p.corrupted nq s).mono (by omega))
    · dsimp only [hComSim0Word, StateT.run]
      exact cost_ite (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _))) fun _ => .pure _ _

/-- `hComSim0Word cap` satisfies `AdversaryRequestCostBounded` over `hComIdealNetPort` and
`hComRealNetPort` for every capacity schedule `cap : ℕ → ℕ`, with no computability or growth
assumption on `cap`: each activation's outgoing ideal-network request cost is bounded by
`3 * |q| + 20` uniformly in the stored state and reply bound. -/
theorem adversaryRequestCostBounded_hComSim0Word (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded hComIdealNetPort hComRealNetPort (hComSim0Word cap) :=
  let ⟨budget, hbudget, hsends⟩ := hComSim0Word_sends cap
  ⟨budget, hbudget.polyBounded, hsends⟩

/-- `hComSim0Word cap` is `SteadyAdversaryAdmissible` over `hComIdealNetPort` and
`hComRealNetPort` whenever `cap` is computable in polynomial time from unary `κ` to unary `cap κ`:
its encoded-state growth ignores `PPTParam.replyBound`, and each activation's outgoing ideal-network
request cost is bounded by `3 * |q| + 20` uniformly in the stored state and reply bound. -/
theorem steadyAdversaryAdmissible_hComSim0Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible hComIdealNetPort hComRealNetPort (hComSim0Word cap) where
  steady := ⟨hComSim0WordCertificate hcap, fun _ _ _ => le_rfl⟩
  sends := hComSim0Word_sends cap

/-! ### Inline instantiation witnesses -/

private example :
    (hComSim0Word fun κ => κ).IsPPT hComIdealNetPort hComRealNetPort :=
  hComSim0Word_isPPT ComputableInPolyTime.id'

private example :
    (compSim (hComSim0Word fun κ => κ)
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR))).IsPPT hComIdealNetPort hComRealNetPort :=
  isPPT_compSim_hComSim0Word ComputableInPolyTime.id'
    (steadyAdversaryAdmissible_dummy 2 hComRealNetPort)

private example (s : HComSimWordState) :
    hComSimWordStateDecoder.decode (encHComSimWordState s) = s :=
  hComSimWordStateDecoder.decode_enc s

end Cslib.Crypto.Protocols.UC

end
