/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Layout
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# `fAuthGMWWord`-Hybrid Protocol for Multi-Round Reactive SFE

Original library construction (no cited external theorem; part of `#1212`, `#5285`, and `#10521`)
defining the `n`-party hybrid protocol `reactiveSFEHybrid` and its `fAuthGMWWord`-composed protocol
`reactiveSFEProtocol` over the round-strided wire layout of `ReactiveSFE.Layout`, together with
query-budget bounds, the exact `fAuthGMWWord` ↔ `fAuthGMW` execution bridge, uniform strict-PPT
certificates (including generic steady-cost composition over any strict-PPT `fAuthGMW` subroutine),
and global reply-length bounds.

Each party tracks only its submitted `(round, party)` pairs (`State := List (ℕ × Fin n)`), keeping
all `wState κ` hidden next-state wire handles live and unopened inside `fAuthGMWWord` across rounds.
Strict-PPT certificates hold for fixed `n ≥ 1` (`[NeZero n]`) in the static-corruption, pull-based
word-port UC model (not ITM UC [Canetti2020]) and require only unary-to-binary `cfg.maxRounds`
(because binary wire IDs below `M = reactiveSFECap` have length at most `(encNat M).length`, and
each activation emits commands for a single round), unary-to-unary `cfg.wState` and `cfg.wIn`, and
polynomial-time `κ ↦ (C κ).code`. Reply bounds require only `PolynomiallyBounded cfg.wOut`. The
uniform simulator, UC realization of `fReactiveSFE`, and OT-hybrid composition of `fAuthGMWWord`
remain separate steps under `#1212`, `#5285`, and `#10521`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFEHybridBudget`: per-activation subroutine-call bound
  (`0` when `cfg.maxRounds κ = 0`, else `stride + n * (wOut κ + 1)`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEHybridHandle`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEHybrid`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEProtocol`: hybrid handler, hybrid protocol, and
  `fAuthGMWWord`-composed real protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveSFEHybridHandle`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEHybridBudget_le`: per-activation call-budget bound and
  capacity upper bound (all `n`).
* `Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFEProtocol_eq_fAuthGMW`: exact `fAuthGMWWord` ↔
  `fAuthGMW` execution equality (all `n`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEHybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEHybrid_isCostBounded`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEHybrid_isPPT_compose`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEProtocol_isPPT`: uniform strict-PPT certificates and
  explicit per-activation encoded request-cost bound (logarithmic in `reactiveSFECap`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEHybrid_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEProtocol_replyCap`: global reply-length bounds and
  `Computational.ReplyCap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Hybrid protocol, call budget, and `fAuthGMW` bridge -/

/-- Per-activation `fAuthGMW` query budget of `reactiveSFEHybrid` at security parameter `κ`. -/
@[expose] def reactiveSFEHybridBudget (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) : ℕ :=
  if cfg.maxRounds κ = 0 then 0
  else reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code + n * (cfg.wOut κ + 1)

/-- Single-activation handler of `reactiveSFEHybrid` at security parameter `κ`. Rejects
out-of-range rounds, wrong-length inputs, and duplicate `(r, i)` submissions as pure no-ops with
zero oracle calls; otherwise sends `reactiveSFERoundPartyCmds` and records `(r, i)`. On in-range
`.query r`, polls `reactiveSFERoundOpenWires` and decodes via `gmwDecodeOpenReplies`. -/
@[expose] def reactiveSFEHybridHandle (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ)
    (q : (Fin n × ReactiveSFEInput) ⊕ Unit) :
    StateT (List (ℕ × Fin n)) (ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput))
      (protocolSpec n ReactiveSFEInput (SFEOutput (List Bool)) Unit Unit q) :=
  match q with
  | .inl (i, .input r val) => fun st =>
    if decide (r < cfg.maxRounds κ) && decide (val.length = cfg.wIn κ) && !st.contains (r, i) then
      do
        let _ ← (reactiveSFERoundPartyCmds n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i val).mapM
          fun cmd =>
            ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd)
        return (none, (r, i) :: st)
    else pure (none, st)
  | .inl (i, .query r) => fun st =>
    if decide (r < cfg.maxRounds κ) then do
      let rs ← (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i).mapM
        fun w =>
          ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput)
            (i, .queryOpen w)
      return (gmwDecodeOpenReplies rs, st)
    else pure (none, st)
  | .inr () => fun st => pure ((), st)

/-- Uniform `n`-party multi-round reactive SFE hybrid protocol over `fAuthGMW`, storing submitted
`(round, party)` pairs with a trivial `Unit` outer network channel. -/
@[expose] def reactiveSFEHybrid (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    HybridProtocol n ReactiveSFEInput (SFEOutput (List Bool))
      Unit Unit (AuthGMWInput n) AuthGMWOutput := fun κ _ => {
  State := List (ℕ × Fin n)
  init := pure []
  handle := reactiveSFEHybridHandle n cfg C κ
}

/-- Uniform `n`-party multi-round reactive SFE protocol over the word-state reactive ABB
`fAuthGMWWord n (reactiveSFECap n cfg C)`. -/
@[expose] def reactiveSFEProtocol (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) :=
  compose (reactiveSFEHybrid n cfg C) (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol

/-- Every activation of `reactiveSFEHybridHandle` issues at most `reactiveSFEHybridBudget n cfg C κ`
oracle queries (and zero private samples), for every `n : ℕ` (including `n = 0`). -/
theorem isQueryBounded_reactiveSFEHybridHandle (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ)
    (q : (Fin n × ReactiveSFEInput) ⊕ Unit) (st : List (ℕ × Fin n)) :
    OracleComp.IsQueryBounded ((reactiveSFEHybridHandle n cfg C κ q).run st)
      (reactiveSFEHybridBudget n cfg C κ) := by
  rcases q with ⟨i, (⟨r, val⟩ | ⟨r⟩)⟩ | ⟨⟩ <;> dsimp only [reactiveSFEHybridHandle, StateT.run]
  · split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hdiv : ((C κ).code.2.length - cfg.wState κ) / n = cfg.wOut κ := by
        simp [Circuit.code, Nat.mul_div_right _ i.pos]
      refine OracleComp.IsCostBounded.mono (cost := fun _ => 1)
        ((OracleComp.IsCostBounded.mapM (n := 1) fun cmd _ =>
          OracleComp.IsCostBounded.query (Sum.inr (i, cmd))).bind fun _ => .pure _ 0) ?_
      have hlen := length_reactiveSFERoundPartyCmds_le n (cfg.wState κ) (cfg.wIn κ)
        (C κ).code r i val
      rw [hdiv] at hlen
      simp only [reactiveSFEHybridBudget, show cfg.maxRounds κ ≠ 0 by omega, ↓reduceIte,
        Nat.mul_one, Nat.add_zero]
      exact hlen
    · exact .pure _ _
  · split_ifs with hc
    · rw [decide_eq_true_eq] at hc
      have hdiv : ((C κ).code.2.length - cfg.wState κ) / n = cfg.wOut κ := by
        simp [Circuit.code, Nat.mul_div_right _ i.pos]
      refine OracleComp.IsCostBounded.mono (cost := fun _ => 1)
        ((OracleComp.IsCostBounded.mapM (n := 1) fun w _ =>
          OracleComp.IsCostBounded.query (Sum.inr (i, AuthGMWInput.queryOpen w))).bind
          fun _ => .pure _ 0) ?_
      have hmul : cfg.wOut κ + 1 ≤ n * (cfg.wOut κ + 1) := Nat.le_mul_of_pos_left _ i.pos
      simp only [reactiveSFEHybridBudget, show cfg.maxRounds κ ≠ 0 by omega, ↓reduceIte,
        length_reactiveSFERoundOpenWires, hdiv, Nat.mul_one, Nat.add_zero]
      omega
    · exact .pure _ _
  · exact .pure _ _

/-- Upper bound relating `reactiveSFEHybridBudget` to `reactiveSFECap` for every `n : ℕ`
(including `n = 0` and `cfg.maxRounds κ = 0`). -/
theorem reactiveSFEHybridBudget_le (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) :
    reactiveSFEHybridBudget n cfg C κ ≤ 2 * reactiveSFECap n cfg C κ + n := by
  dsimp only [reactiveSFEHybridBudget, reactiveSFECap]
  split_ifs with hR
  · exact Nat.zero_le _
  · have h1 : reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code ≤
        cfg.maxRounds κ * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)
    have h2 := reactiveSFECodeStride_eq (C κ)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Replacing `fAuthGMWWord` with `fAuthGMW` inside `reactiveSFEProtocol` preserves the exact
`ProbComp.eval` execution distribution for every `n : ℕ` (including `n = 0`), adversary, corruption
set, environment, security parameter, and auxiliary word. -/
theorem eval_exec_reactiveSFEProtocol_eq_fAuthGMW (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (reactiveSFEProtocol n cfg C) A Cset Z κ z).eval =
      (exec (compose (reactiveSFEHybrid n cfg C)
        (fAuthGMW n (reactiveSFECap n cfg C)).toProtocol) A Cset Z κ z).eval := by
  rw [reactiveSFEProtocol, exec_eq_exec_dummy, exec_compose_dummy,
    exec_eq_exec_dummy (compose _ (fAuthGMW n _).toProtocol), exec_compose_dummy]
  exact eval_exec_fAuthGMWWord_eq n (reactiveSFECap n cfg C) (dummyAdversary n _ _) Cset _ κ z

/-! ### Uniform strict-PPT certificate and steady-cost composition -/

private abbrev encHybState (n : ℕ) : List (ℕ × Fin n) ↪ List Bool :=
  encList (encProd encNat (encFinEnum (Fin n)))

private def hybStateDecoder (n : ℕ) [NeZero n] : Decoder (encHybState n) :=
  Decoder.list (Decoder.nat.pair (WordPort.finDecoder n))

private abbrev rhybIface (n : ℕ) [NeZero n] :=
  WordInterface.protocol (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit)

section PolyTime

open ComputableInPolyTime ProbOracleComp

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

include hR hwS hwI hC

private theorem isOraclePPTOn_rhyb_handle :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite (rhybIface n).Channel) encBits)
      (encProd encBits encBits) (fun (p, req, sw) =>
        wordHandle (reactiveSFEHybrid n cfg C) (WordInterface.net (authGMWPartyPort n))
          (rhybIface n) (fun _ _ => WordCodec.ofDecoder (hybStateDecoder n)) p req sw) := by
  let port := authGMWPartyPort n
  let eR := encProd (encProd (encFinite (Unit ⊕ Unit)) encBits) encBits
  let eH := encProd (encPPTParam n) eR
  have hrest := snd (encPPTParam n) eR
  have hκ := encPPTParam_secParam_polyTime n (fst (encPPTParam n) eR)
  have hlim := encPPTParam_replyBound_polyTime n (fst (encPPTParam n) eR)
  have hst := (hybStateDecoder n).computableInPolyTime.comp hrest.snd'
  let dq := (reactiveSFEPartyPort n).queryDecoder.decode
  have hq : ComputableInPolyTime (fun (_, (_, req), _) =>
      ((dq req).1, reactiveSFEInputEquiv (dq req).2)) eH
      (encProd (encFinEnum (Fin n)) (encProd encNat (encSilentOption encBits))) :=
    ((reactiveSFEPartyPort n).queryDecoder.computableInPolyTime.comp hrest.fst'.snd').of_enc_eq
      fun _ => rfl
  have hlt := binary_lt' hq.snd'.fst' (hR.comp hκ)
  have hopt : IsOraclePPTOn (Operation := Unit) (encProd eH (encSilentOption encBits))
      (encProd (reactiveSFEPartyPort n).reply (encHybState n)) fun ((p, (_, req), sw), ov) =>
        lowerWith (WordInterface.net port) p.replyBound ((reactiveSFEHybridHandle n cfg C
          p.secParam (.inl ((dq req).1, reactiveSFEInputEquiv.symm
            ((reactiveSFEInputEquiv (dq req).2).1, ov)))).run ((hybStateDecoder n).decode sw)) := by
    refine IsOraclePPTOn.of_option_snd ?_ ?_
    · refine port.lowerWith_cond hlt ?_ (port.lowerWith_pure ((const none).prod hst))
      exact ((IsOraclePPTOn.mapMWith (computableInPolyTime_reactiveSFERoundOpenWires n
          (hwS.comp hκ) (hwI.comp hκ) (hC.comp hκ) hq.snd'.fst' hq.fst')
        (port.isOraclePPTOn_netCall ((hq.fst'.comp (fst eH encNat)).prod
          (computable_authGMWInput_queryOpen (snd eH encNat))) (hlim.comp (fst eH encNat))))
        |>.map_with (f := fun (_, _, sw) rs => (gmwDecodeOpenReplies rs,
          (hybStateDecoder n).decode sw))
          (((computableInPolyTime_gmwDecodeOpenReplies n).comp (snd _ _)).prod
            (hst.comp (fst _ _)))).of_eq fun _ => by
        simp only [lowerWith, simulate_bind, simulate_pure, simulate_mapM, Function.comp_def,
          map_eq_bind_pure_comp]
        rfl
    · have hc := fst eH encBits
      have hκ' := hκ.comp hc
      have hkey := (hq.snd'.fst'.comp hc).prod (hq.fst'.comp hc)
      refine port.lowerWith_cond (bool_and' (bool_and' (hlt.comp hc)
          ((length_bits_comp (snd eH encBits)).decide_eq' (hwI.comp hκ')))
          (bool_not.comp (contains (hst.comp hc) hkey))) ?_
        (port.lowerWith_pure ((const none).prod (hst.comp hc)))
      exact ((IsOraclePPTOn.mapMWith (computableInPolyTime_reactiveSFERoundPartyCmds n
          (hwS.comp hκ') (hwI.comp hκ') (hC.comp hκ') (hq.snd'.fst'.comp hc) (hq.fst'.comp hc)
          (snd eH encBits))
        (port.isOraclePPTOn_netCall (((hq.fst'.comp hc).comp (fst (encProd eH encBits) _)).prod
          (snd (encProd eH encBits) _)) ((hlim.comp hc).comp (fst (encProd eH encBits) _))))
        |>.map_discard ((const none).prod (cons' hkey (hst.comp hc)))).of_eq fun _ => by
        simp only [lowerWith, simulate_bind, simulate_pure, simulate_mapM, Function.comp_def,
          map_eq_bind_pure_comp]
        rfl
  have hparty := (hopt.map (of_eq (encOut := encProd encBits encBits)
    (f := fun r => ((reactiveSFEPartyPort n).reply r.1, encHybState n r.2))
    fun _ => rfl)).preprocess (id'.prod hq.snd'.snd')
  refine (IsOraclePPTOn.cond (hrest.fst'.fst'.decide_eq' (const (Sum.inl ()))) hparty
    (((const (encOut := encBits) []).prod hst.encoding_comp).isOraclePPTOn)).of_eq ?_
  rintro ⟨_, ⟨⟨⟩ | ⟨⟩, req⟩, _⟩
  · rw [ite_eq_left (by simp)]
    dsimp only [wordHandle, reactiveSFEHybrid, WordCodec.ofDecoder, rhybIface,
      WordInterface.protocol, WordInterface.sum, WordInterface.net, dq]
    rcases (reactiveSFEPartyPort n).queryDecoder.decode req with ⟨_, _ | _⟩ <;> rfl
  · rw [ite_eq_right (by simp)]
    rfl

private def reactiveSFEHybridCert :
    PPTCertificate (reactiveSFEHybrid n cfg C) (WordInterface.net (authGMWPartyPort n))
      (rhybIface n) where
  codec _ _ := WordCodec.ofDecoder (hybStateDecoder n)
  init := (const (encHybState n [])).isPPTOn
  handle := isOraclePPTOn_rhyb_handle n C hR hwS hwI hC
  normalize := WordCodec.computable_normalize_ofDecoder (hybStateDecoder n)
  growth p _ := 4 * (encNat (cfg.maxRounds p.secParam)).length + (2 * n + 4)
  growth_poly := ((PolyBounded.const 4).mul (hR.comp ((encPPTParam_secParam_polyTime n .id').comp
    (fst (encPPTParam n) encBits))).polyBounded_length).add (.const _)
  preserve p req (s : List (ℕ × Fin n)) _ h := by
    obtain ⟨⟨rep, (st' : List (ℕ × Fin n))⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    have hsup : (rep, st') ∈ OracleComp.support
        ((reactiveSFEHybridHandle n cfg C p.secParam ((rhybIface n).decodeQuery req.1 req.2)).run
          ((hybStateDecoder n).decode (encHybState n s))) := support_lowerWith_subset _ _ _ hy
    rw [(hybStateDecoder n).decode_enc] at hsup
    change (encHybState n st').length ≤ (encHybState n s).length + _
    clear h hy
    generalize (rhybIface n).decodeQuery req.1 req.2 = q at rep hsup
    rcases q with ⟨i, ⟨r, _⟩ | ⟨r⟩⟩ | ⟨⟩ <;>
      dsimp only [reactiveSFEHybridHandle, StateT.run] at hsup <;>
      (try split_ifs at hsup with hc) <;>
      try exact (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hsup)).2 ▸ Nat.le_add_right _ _
    · obtain ⟨_, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hsup
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have := length_encNat_mono hc.1.1.le
      have := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le
      rw [(Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h')).2, encHybState, encList_cons]
      enc_len
    · obtain ⟨_, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hsup
      exact (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h')).2 ▸ Nat.le_add_right _ _

end PolyTime

/-- Uniform strict-PPT certificate for `reactiveSFEHybrid n cfg C` (fixed `n ≥ 1`, static-corruption
pull-based word-port UC model; not ITM UC [Canetti2020]). Requires only binary-output
`cfg.maxRounds`. -/
theorem reactiveSFEHybrid_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFEHybrid n cfg C).IsPPT (reactiveSFEPartyPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWPartyPort n) :=
  ⟨reactiveSFEHybridCert n C hR hwS hwI hC⟩

/-- Explicit per-activation encoded request-cost bound for `reactiveSFEHybrid` over
`authGMWPartyPort n` (mirroring `maliciousGMWCircuitFamilyHybrid_isCostBounded`, sharpened to
logarithmic `(encNat M).length` per wire ID so binary-output `cfg.maxRounds` suffices): writing
`stride` for the per-round stride and `M := reactiveSFECap n cfg C κ`, every activation spends at
most `(2 * stride + n) * (5 * (encNat M).length + 4 * n + 10)` units of `WordInterface.requestCost`,
independent of the request word, state, and oracle replies. -/
theorem reactiveSFEHybrid_isCostBounded (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ)
    (q : (Fin n × ReactiveSFEInput) ⊕ Unit) (st : List (ℕ × Fin n)) :
    let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let M := reactiveSFECap n cfg C κ
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun pq => ((authGMWPartyPort n).query pq).length + 1)
      ((reactiveSFEHybridHandle n cfg C κ q).run st)
      ((2 * stride + n) * (5 * (encNat M).length + 4 * n + 10)) := by
  intro stride M
  let K := 5 * (encNat M).length + 4 * n + 10
  have hst := reactiveSFECodeStride_eq (C κ)
  have hdiv : ((C κ).code.2.length - cfg.wState κ) / n = cfg.wOut κ := by
    simp [Circuit.code, Nat.mul_div_right _ (NeZero.pos n)]
  have hmap {α β : Type} (i : Fin n) (l : List α) (f : α → AuthGMWInput n)
      (ret : List (Option AuthGMWOutput) → β)
      (hw : ∀ x ∈ l, (f x).wiresLt M) (hl : l.length ≤ 2 * stride + n) :
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) fun pq => ((authGMWPartyPort n).query pq).length + 1)
        ((l.mapM fun x => ProbOracleComp.query
          (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, f x)) >>=
            fun rs => pure (ret rs))
        ((2 * stride + n) * K) :=
    ((OracleComp.IsCostBounded.mapM (n := K) fun x hx =>
      (OracleComp.IsCostBounded.query (Sum.inr (i, f x))).mono
        (length_authGMWPartyPort_query_le_of_wiresLt i (hw x hx))).bind fun _ => .pure _ 0).mono
      (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K hl)
  rcases q with ⟨i, ⟨r, val⟩ | ⟨r⟩⟩ | ⟨⟩ <;> dsimp only [reactiveSFEHybridHandle, StateT.run] <;>
    (try split_ifs with hc) <;> try exact .pure _ _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hlen := length_reactiveSFERoundPartyCmds_le n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i val
    rw [hdiv, Nat.mul_add, Nat.mul_one] at hlen
    exact hmap i _ id _ (fun _ h => reactiveSFERoundPartyCmds_wiresLt (C κ) hc.1.1 i val h)
      (by omega)
  · have hmul : cfg.wOut κ + 1 ≤ n * (cfg.wOut κ + 1) := Nat.le_mul_of_pos_left _ i.pos
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact hmap i _ .queryOpen _
      (fun _ h => (reactiveSFERoundOpenWires_bounds (C κ).code r i h).2.trans_le
        (Nat.mul_le_mul_right stride (decide_eq_true_eq.mp hc)))
      (by
        rw [length_reactiveSFERoundOpenWires, hdiv]
        omega)

/-- Composing `reactiveSFEHybrid n cfg C` with **any** uniform strict-PPT protocol `π` over
`authGMWPartyPort n` yields a uniform strict-PPT protocol (fixed `n ≥ 1`, binary-output
`cfg.maxRounds`, steady additive state growth + logarithmic-in-capacity request-cost bound). -/
theorem reactiveSFEHybrid_isPPT_compose (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {NQ NR : Type} {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR} {net : WordPort NQ NR}
    (hπ : π.IsPPT (authGMWPartyPort n) net) :
    (compose (reactiveSFEHybrid n cfg C) π).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (WordPort.sum (authGMWPartyPort n) net)) := by
  let nq := WordPort.sum (authGMWPartyPort n) net
  let compNet := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) nq
  let hybCost (κ : ℕ) : ℕ :=
    (2 * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code + n) *
      (5 * (encNat (reactiveSFECap n cfg C κ)).length + 4 * n + 10)
  let a := (reactiveSFEHybridCert n C hR hwS hwI hC).hybridWrap (nq := nq)
  refine a.isPPT_comp_of_steady_cost
    (hπ.corruptRouter (WordPort.computable_partyIndex (authGMWInputPort n)))
    (fun _ _ _ => le_rfl)
    (fun p w => hybCost p.secParam + (compNet.query (compNet.queryDecoder.decode w)).length) ?_
    fun p req st => ?_
  · have hq := compNet.queryDecoder.computableInPolyTime.encoding_comp
    have hstr := computableInPolyTime_reactiveSFECodeStride n hwS hwI hC
    have hcapW : ComputableInPolyTime (fun κ => encNat (reactiveSFECap n cfg C κ))
        encUnary encBits :=
      (ComputableInPolyTime.binary_mul' hR
        (ComputableInPolyTime.unary_to_binary.comp hstr)).encoding_comp
    realize_ppt [hybCost]
  · exact (isCostBounded_hybridWrap (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWPartyPort n) nq _ (reactiveSFEHybrid_isCostBounded n cfg C p.secParam) _ st).mono
      (Nat.add_le_add_left (by
        cases req.1 <;>
          simp [compNet, WordInterface.protocol, WordInterface.sum, WordInterface.net]) _)

/-- Uniform strict-PPT certificate for `reactiveSFEProtocol n cfg C` over `fAuthGMWWord` (fixed
`n ≥ 1`, binary-output `cfg.maxRounds`, static-corruption pull-based word-port UC model; not ITM UC
[Canetti2020]). -/
theorem reactiveSFEProtocol_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFEProtocol n cfg C).IsPPT (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n) :=
  reactiveSFEHybrid_isPPT_compose n C hR hwS hwI hC
    (fAuthGMWWord_isPPT n (ComputableInPolyTime.binary_mul' hR
      (ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_reactiveSFECodeStride n hwS hwI hC)))).toProtocol

/-! ### Global reply-length bounds and `Computational.ReplyCap` -/

/-- Global (all-state) `Machine.IsReplyBounded` for `reactiveSFEHybrid` whenever `cfg.wOut` is
`PolynomiallyBounded` (no assumption on `maxRounds`, `wState`, `wIn`, or `C`). -/
theorem reactiveSFEHybrid_isReplyBounded (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (hwOut : PolynomiallyBounded cfg.wOut) :
    Machine.IsReplyBounded (reactiveSFEHybrid n cfg C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (reactiveSFEPartyPort n)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) := by
  have hpoly : PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => cfg.wOut p.secParam + 2) :=
    (PolyBounded.of_polynomiallyBounded_comp hwOut
      (encPPTParam_secParam_polyTime n .id').polyBounded).add (.const 2)
  refine ⟨fun p => cfg.wOut p.secParam + 2, hpoly, fun p q st y hy => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · have hsup := ProbOracleComp.support_lowerWith_subset _ _ _ hy
    change ((sfeFamilyPartyPort n).reply y.1).length ≤ _
    rw [length_sfeFamilyPartyPort_reply]
    rcases y with ⟨_ | (v | _), st'⟩ <;> dsimp only
    · exact Nat.zero_le _
    · cases x with
      | input _ _ =>
        dsimp only [reactiveSFEHybrid, reactiveSFEHybridHandle, StateT.run] at hsup
        split_ifs at hsup
        · obtain ⟨_, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hsup
          cases OracleComp.eq_of_mem_supportWith_pure h'
        · cases OracleComp.eq_of_mem_supportWith_pure hsup
      | query r =>
        dsimp only [reactiveSFEHybrid, reactiveSFEHybridHandle, StateT.run] at hsup
        split_ifs at hsup
        · obtain ⟨rs, hrs, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hsup
          have hdec := (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h')).1.symm
          have hlen := ((OracleComp.mem_supportWith_mapM_iff _ _ _ rs).mp hrs).length_eq
          rw [length_eq_of_gmwDecodeOpenReplies hdec, ← hlen, length_reactiveSFERoundOpenWires]
          simp [Circuit.code, Nat.mul_div_right _ i.pos]
        · cases OracleComp.eq_of_mem_supportWith_pure hsup
    · omega
  · simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.ofDecoder]

/-- Global (all-state) `Machine.IsReplyBounded` for `reactiveSFEProtocol` whenever `cfg.wOut` is
`PolynomiallyBounded`. -/
theorem reactiveSFEProtocol_isReplyBounded (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (hwOut : PolynomiallyBounded cfg.wOut) :
    Machine.IsReplyBounded (reactiveSFEProtocol n cfg C) WordInterface.empty
      (WordInterface.protocol (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n)) :=
  ((reactiveSFEHybrid_isReplyBounded n C hwOut).hybridWrap (nq := authGMWIdealNetPort n)).comp
    (fAuthGMWWord_routed_isReplyBounded n (reactiveSFECap n cfg C))

/-- Uniform `Computational.ReplyCap` for statically routed `reactiveSFEProtocol` whenever `cfg.wOut`
is `PolynomiallyBounded`, for every corruption set and environment. -/
theorem reactiveSFEProtocol_replyCap (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (hwOut : PolynomiallyBounded cfg.wOut)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFERealQ n) (ReactiveSFERealR n)) :
    Computational.ReplyCap
      (fun κ set => corruptRouter set (reactiveSFEProtocol n cfg C κ set))
      WordInterface.empty (reactiveSFEPartyPort n) (reactiveSFERealNetPort n) Cset Z :=
  Computational.ReplyCap.of_global Z Cset
    (reactiveSFEProtocol_isReplyBounded n C hwOut).routeCorrupt

end Cslib.Crypto.Protocols.UC

end
