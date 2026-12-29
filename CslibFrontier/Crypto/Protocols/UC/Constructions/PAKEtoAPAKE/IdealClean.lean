/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReserveCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen

/-!
# Sanitized Ideal `fapake` Proxy, State Codec, and Reserve-Growth Bounds

Because `PPTCertificate.preserve` quantifies over every state `s : APAKEState (List Bool)`
(including unreachable states whose stored `secParam` differs from `κ` or whose stored session
outcomes exceed `keyLen κ` bits), this module defines the sanitized ideal-protocol proxy
`fapakeCleanProto allowEnvCompromise keyLen`, which resets `secParam := κ` and clamps stored
`.key` outcomes to `keyLen κ` via `clampWord` before running `selectFapake`.

* On all reachable states (`APAKECleanInv`), `cleanAPAKEState` is the identity, giving exact
  output-law equality `eval_exec_fapakeCleanProto_eq` against
  `(selectFapake allow keyLen).toProtocol` for every adversary, corruption set, environment,
  security parameter, and auxiliary input.
* `encAPAKEState`, `decAPAKEState`, and `apakeReserve` encode `APAKEState (List Bool)` with a unary
  reserve of `8 * reg.password.length` on each undelivered staged registration, paying for the
  one-shot copy of `reg.password` into `files` during `deliverRegister`.

The companion module `IdealCertificate.lean` proves the polynomial-time transition certificates and
assembles `fapakeCleanProto_isPPT`. Library infrastructure (no cited result) for this library's
word-port UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanAPAKEOutput`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanAPAKEState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.APAKECleanInv`: state sanitization and reachable invariant.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeCleanProto`: sanitized ideal protocol matching
  `selectFapake` (`false` = `fapakeStaticUniform`, `true` = `fapakeUniform`).
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encAPAKEState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.decAPAKEState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeReserve`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeResLen`: binary state encoding, total decoder, unary
  reserve potential, and reserve-encoded bit length for `APAKEState (List Bool)`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanAPAKEState_inv`: sanitization establishes
  `APAKECleanInv`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeOnInput_preserves_cleanInv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeOnBackdoor_preserves_cleanInv`: invariant
  preservation across party and backdoor transitions.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapakeCleanProto_eq`: exact execution equality
  with `(selectFapake allowEnvCompromise keyLen).toProtocol`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_cleanAPAKEState_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeOnInput_reserve_growth`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeOnBackdoor_reserve_growth`: additive reserve-encoded
  state-growth bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open List (mem_of_lookup_eq_some)

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (assocWeightSum assocWeightSum_upsertAssoc_of_none
  assocWeightSum_upsertAssoc_of_some mem_upsertAssoc_cases)

/-! ### 1. Sanitization, reachable invariant, and exact execution equality -/

/-- Clamp a `.key` outcome to `bound` bits via `clampWord`, leaving `.abort` unchanged. -/
@[expose] def cleanAPAKEOutput (bound : ℕ) : APAKEOutput (List Bool) → APAKEOutput (List Bool)
  | .key k => .key (clampWord bound k)
  | .abort => .abort

/-- Sanitize an arbitrary `APAKEState (List Bool)` to `secParam := κ` and `.key` outcomes of length
at most `keyLen κ`. -/
@[expose] def cleanAPAKEState (keyLen : ℕ → ℕ) (κ : ℕ) (s : APAKEState (List Bool)) :
    APAKEState (List Bool) :=
  { s with
    secParam := κ
    sessions := s.sessions.map fun e =>
      (e.1, { e.2 with outcome := e.2.outcome.map (cleanAPAKEOutput (keyLen κ)) }) }

/-- Reachable-state invariant of `selectFapake allow keyLen`: `secParam = κ` and every stored
session key has length at most `keyLen κ`. -/
@[expose] def APAKECleanInv (keyLen : ℕ → ℕ) (κ : ℕ) (s : APAKEState (List Bool)) : Prop :=
  s.secParam = κ ∧
    ∀ e ∈ s.sessions, ∀ k, e.2.outcome = some (.key k) → k.length ≤ keyLen κ

/-- `cleanAPAKEState` always satisfies `APAKECleanInv`. -/
theorem cleanAPAKEState_inv (keyLen : ℕ → ℕ) (κ : ℕ) (s : APAKEState (List Bool)) :
    APAKECleanInv keyLen κ (cleanAPAKEState keyLen κ s) := by
  refine ⟨rfl, fun e he k hk => ?_⟩
  obtain ⟨⟨_, r⟩, -, rfl⟩ := List.mem_map.mp he
  cases ho : r.outcome with
  | none => simp [ho] at hk
  | some o =>
    cases o with
    | abort => simp [ho, cleanAPAKEOutput] at hk
    | key k₀ =>
      simp only [ho, Option.map_some, cleanAPAKEOutput, Option.some.injEq,
        APAKEOutput.key.injEq] at hk
      exact hk ▸ length_clampWord_le (keyLen κ) k₀

private theorem cleanAPAKEState_eq_of_inv {keyLen : ℕ → ℕ} {κ : ℕ} {s : APAKEState (List Bool)}
    (h : APAKECleanInv keyLen κ s) : cleanAPAKEState keyLen κ s = s := by
  rcases s with ⟨sp, sc, cc, fs, pr, ss⟩
  obtain ⟨rfl, hss⟩ := h
  simp only [cleanAPAKEState, APAKEState.mk.injEq, true_and]
  refine (List.map_congr_left fun ⟨sk, r⟩ hr => ?_).trans (List.map_id _)
  rcases r with ⟨u, pw, st, out⟩
  cases out with
  | none => rfl
  | some o =>
    cases o with
    | abort => rfl
    | key k =>
      simp only [Option.map_some, cleanAPAKEOutput, clampWord_of_le (hss _ hr k rfl), id_eq]

private theorem apakeCleanInv_setRecord {keyLen : ℕ → ℕ} {κ : ℕ} {s : APAKEState (List Bool)}
    (h : APAKECleanInv keyLen κ s) (p : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord (List Bool))
    (hr : ∀ k, r.outcome = some (.key k) → k.length ≤ keyLen κ) :
    APAKECleanInv keyLen κ (s.setRecord p sid r) := by
  refine ⟨h.1, fun e he k hk => ?_⟩
  rcases mem_upsertAssoc_cases he with rfl | hmem
  · exact hr k hk
  · exact h.2 e hmem k hk

/-- `fapakeOnInput` preserves `APAKECleanInv`. -/
theorem fapakeOnInput_preserves_cleanInv {keyLen : ℕ → ℕ} {κ : ℕ}
    (i : Fin 2) (x : APAKEInput) {s : APAKEState (List Bool)}
    (h : APAKECleanInv keyLen κ s) :
    APAKECleanInv keyLen κ (fapakeOnInput i x s).2 := by
  dsimp only [fapakeOnInput]
  repeat' split
  all_goals first
    | exact h
    | exact apakeCleanInv_setRecord h _ _ _ (fun _ hk => nomatch hk)

/-- `fapakeOnBackdoor` (with uniform `keyLen`-bit sampler and exact-length `keyDom`) preserves
`APAKECleanInv`. -/
theorem fapakeOnBackdoor_preserves_cleanInv {keyLen : ℕ → ℕ} {κ : ℕ}
    (q : APAKEBackQ (List Bool)) {s : APAKEState (List Bool)}
    (h : APAKECleanInv keyLen κ s) {y : APAKEBackR × APAKEState (List Bool)}
    (hy : y ∈ (fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) q s
      (fun k key => decide (key.length = keyLen k))).eval.support) :
    APAKECleanInv keyLen κ y.2 := by
  have hp : ∀ {z}, y ∈ (pure z : ProbComp _).eval.support → y = z := fun hy' => by
    rwa [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy'
  cases q with
  | newKey sid p chosen? =>
    dsimp only [fapakeOnBackdoor] at hy
    cases hrec : s.getRecord p sid <;> rw [hrec] at hy <;> dsimp only at hy
    · exact hp hy ▸ h
    · rename_i rec
      cases ho : rec.outcome.isSome <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at hy
      · split at hy
        · rename_i out hout
          rw [hp hy]
          refine apakeCleanInv_setRecord h p sid _ fun k hk => ?_
          cases hk
          cases hst : rec.status <;> simp only [hst] at hout
          · dsimp only [APAKEState.freshPartnerOutcome] at hout
            repeat' split at hout
            all_goals simp only [Option.some.injEq, APAKEOutput.key.injEq, reduceCtorEq] at hout
            subst hout
            exact h.2 _ (mem_of_lookup_eq_some ‹_›) _ ‹_›
          · cases chosen? with
            | none => simp at hout
            | some c =>
              by_cases hd : c.length = keyLen s.secParam
              · simp only [hd, decide_true, ↓reduceIte, Option.some.injEq,
                  APAKEOutput.key.injEq] at hout
                exact hout ▸ hd.le.trans_eq (congrArg keyLen h.1)
              · simp [hd] at hout
          · simp at hout
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
          rcases hy with ⟨k, hk, rfl⟩
          refine apakeCleanInv_setRecord h p sid _ fun k' hk' => ?_
          cases hk'
          exact (BitString.length_of_mem_support_uniformList hk).le.trans_eq (congrArg keyLen h.1)
      · exact hp hy ▸ h
  | testPwd sid p _ =>
    rw [hp (by simpa only [fapakeOnBackdoor] using hy)]
    cases hr : s.getRecord p sid <;> dsimp only <;> try exact h
    split_ifs <;> try exact h
    cases s.sessionPassword p _ <;>
      first | exact h | exact apakeCleanInv_setRecord h p sid _ (h.2 _ (mem_of_lookup_eq_some hr))
  | impersonate sid u =>
    rw [hp (by simpa only [fapakeOnBackdoor] using hy)]
    cases s.getFile u <;> cases hr : s.getRecord 1 sid <;> dsimp only <;> try exact h
    split_ifs <;>
      first | exact h | exact apakeCleanInv_setRecord h 1 sid _ (h.2 _ (mem_of_lookup_eq_some hr))
  | abort sid p =>
    rw [hp (by simpa only [fapakeOnBackdoor] using hy)]
    cases s.getRecord p sid <;> dsimp only <;> try exact h
    split_ifs <;> first | exact h | exact apakeCleanInv_setRecord h p sid _ (fun _ hk => nomatch hk)
  | _ =>
    rw [hp (by simpa only [fapakeOnBackdoor] using hy)]
    repeat' split
    all_goals exact h

/-- Sanitized ideal protocol proxy for `selectFapake allowEnvCompromise keyLen`. -/
@[expose] def fapakeCleanProto (allowEnvCompromise : Bool) (keyLen : ℕ → ℕ) :
    Protocol 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR :=
  fun κ C =>
    { State := APAKEState (List Bool)
      init := pure {
        secParam := κ
        serverCorrupt := decide ((0 : Fin 2) ∈ C)
        clientCorrupt := decide ((1 : Fin 2) ∈ C)
      }
      handle := fun q s => match q with
        | .inl pq => ProbOracleComp.sample (pure (if allowEnvCompromise then
            fapakeOnInput pq.1 pq.2 (cleanAPAKEState keyLen κ s)
            else fapakeStaticOnInput pq.1 pq.2 (cleanAPAKEState keyLen κ s)))
        | .inr bq => ProbOracleComp.sample (fapakeOnBackdoor
            (fun k => BitString.uniformBits (keyLen k)) bq (cleanAPAKEState keyLen κ s)
            (fun k key => decide (key.length = keyLen k))) }

/-- `fapakeCleanProto` has the exact same evaluated `exec` output distribution as
`(selectFapake allowEnvCompromise keyLen).toProtocol` for every adversary, corruption set,
environment, security parameter, and auxiliary input. -/
theorem eval_exec_fapakeCleanProto_eq (allowEnvCompromise : Bool) (keyLen : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fapakeCleanProto allowEnvCompromise keyLen) S C Z κ z).eval =
      (exec (selectFapake allowEnvCompromise keyLen).toProtocol S C Z κ z).eval := by
  rw [exec_eq_exec_dummy (fapakeCleanProto allowEnvCompromise keyLen),
    exec_eq_exec_dummy (selectFapake allowEnvCompromise keyLen).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  let P₁ := fapakeCleanProto allowEnvCompromise keyLen κ C
  let P₂ := (selectFapake allowEnvCompromise keyLen).toProtocol κ C
  let s₀ : APAKEState (List Bool) :=
    ⟨κ, decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C), [], [], []⟩
  rw [Machine.eval_run_of_init_pure (corruptRouter C P₁) _ (ProbComp.eval_pure s₀),
    Machine.eval_run_of_init_pure (corruptRouter C P₂) _ (ProbComp.eval_pure s₀)]
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom (corruptRouter C P₁) _ s₀)).trans
    (Eq.trans ?_
      (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom (corruptRouter C P₂) _ s₀)).symm)
  have hP : ∀ q (s : APAKEState (List Bool)), APAKECleanInv keyLen κ s →
      (P₁.handle q).run s = (P₂.handle q).run s := fun q s hs => by
    rcases q with ⟨i, x⟩ | bq <;> dsimp only [P₁, P₂, fapakeCleanProto, selectFapake,
      IdealFunctionality.toProtocol, StateT.run] <;> rw [cleanAPAKEState_eq_of_inv hs]
  have hinvP : ∀ q (s : APAKEState (List Bool)) r,
      r ∈ (Machine.closeEval ((P₁.handle q).run s)).support → APAKECleanInv keyLen κ r.2 := by
    intro q s r hr
    have hci := cleanAPAKEState_inv keyLen κ s
    rcases q with ⟨i, x⟩ | bq
    · let v := if allowEnvCompromise then fapakeOnInput i x (cleanAPAKEState keyLen κ s)
        else fapakeStaticOnInput i x (cleanAPAKEState keyLen κ s)
      have heq : (r : Option (APAKEOutput (List Bool)) × APAKEState (List Bool)) = v :=
        (PMF.mem_support_pure_iff v _).mp
          (Eq.mp (congrArg (fun p : PMF _ => r ∈ p.support)
            ((Machine.closeEval_sample (pure v)).trans (ProbComp.eval_pure v))) hr)
      change APAKECleanInv keyLen κ (r : _ × APAKEState (List Bool)).2
      rw [heq]
      cases allowEnvCompromise <;> simp only [v, Bool.false_eq_true, ↓reduceIte]
      · cases x <;> first | exact hci | exact fapakeOnInput_preserves_cleanInv i _ hci
      · exact fapakeOnInput_preserves_cleanInv i x hci
    · exact fapakeOnBackdoor_preserves_cleanInv bq hci (Machine.closeEval_sample _ ▸ hr)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ id (APAKECleanInv keyLen κ)
    (fun q s hs a s' hm => ?_) (fun q s hs => (PMF.map_id _).trans ?_) _ s₀ ⟨rfl, by simp [s₀]⟩
  · exact corruptRouter_invariant_of_mem_support_runFrom C P₁
      (fun u v => APAKECleanInv keyLen κ u → APAKECleanInv keyLen κ v)
      (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) (fun q₀ u r hr _ => hinvP q₀ u r hr)
      (ProbOracleComp.query q) s (x := (a, s'))
      (Eq.mp (congrArg (fun m => (a, s') ∈ (Machine.closeEval m).support)
        (Machine.runFrom_query (corruptRouter C P₁) q s).symm) hm) hs
  · rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · by_cases hi : i ∈ C
      · exact congrArg (fun h => Machine.closeEval (h.run s))
          ((corruptRouter_handle_inl_of_mem C P₁ hi x).trans
            (corruptRouter_handle_inl_of_mem C P₂ hi x).symm)
      · exact congrArg Machine.closeEval
          ((congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem C P₁ hi x)) s).trans
            ((hP (.inl (i, x)) s hs).trans
              (congrFun (congrArg StateT.run
                (corruptRouter_handle_inl_of_notMem C P₂ hi x)) s).symm))
    · by_cases hi : i ∈ C
      · exact (closeEval_corruptRouter_inr_inl_mem C P₁ hi x s).trans
          ((congrArg (fun m => (Machine.closeEval m).map _) (hP (.inl (i, x)) s hs)).trans
            (closeEval_corruptRouter_inr_inl_mem C P₂ hi x s).symm)
      · exact (closeEval_corruptRouter_inr_inl_notMem C P₁ hi x s).trans
          (closeEval_corruptRouter_inr_inl_notMem C P₂ hi x s).symm
    · exact (closeEval_corruptRouter_inr_inr C P₁ bq s).trans
        ((congrArg (fun m => (Machine.closeEval m).map _) (hP (.inr bq) s hs)).trans
          (closeEval_corruptRouter_inr_inr C P₂ bq s).symm)

/-! ### 2. State encoding, decoder, and unary reserve -/

/-- Equivalence unpacking `APAKEFileRecord` into `(password, compromised)`. -/
@[expose] port_equiv apakeFileRecordEquiv : APAKEFileRecord ≃ List Bool × Bool where
  | ⟨password, compromised⟩ <=> (password, compromised)

/-- Framed pair encoding of `APAKEFileRecord`. -/
abbrev encAPAKEFileRecord : APAKEFileRecord ↪ List Bool :=
  apakeFileRecordEquiv.toEmbedding.trans (encProd encBits encBool)

private def decAPAKEFileRecord : Decoder encAPAKEFileRecord :=
  (Decoder.bits.pair Decoder.bool).mapEquiv apakeFileRecordEquiv

/-- Equivalence unpacking `APAKESessionRecord (List Bool)`. -/
@[expose] port_equiv apakeSessionRecordEquiv :
    APAKESessionRecord (List Bool) ≃
      APAKEUserId × Option (List Bool) × PAKEStatus × Option (APAKEOutput (List Bool)) where
  | ⟨uid, password, status, outcome⟩ <=> (uid, password, status, outcome)

/-- Framed tuple encoding of `APAKESessionRecord (List Bool)`. -/
abbrev encAPAKESessionRecord : APAKESessionRecord (List Bool) ↪ List Bool :=
  apakeSessionRecordEquiv.toEmbedding.trans
    (encProd encAPAKEUserId (encProd encOptBits
      (encProd encPAKEStatus (encSilentOption encAPAKEOutputBits))))

private def decAPAKESessionRecord : Decoder encAPAKESessionRecord :=
  (decAPAKEUserId.pair ((Decoder.option .bits).pair
    (decPAKEStatus.pair (Decoder.option decAPAKEOutputBits)))).mapEquiv apakeSessionRecordEquiv

/-- Framed association-list encoding of `APAKEState.files`. -/
abbrev encAPAKEFiles : List (APAKEUserId × APAKEFileRecord) ↪ List Bool :=
  encList (encProd encAPAKEUserId encAPAKEFileRecord)

/-- Framed association-list encoding of `APAKEState.sessions`. -/
abbrev encAPAKESessions : List (PAKESessionKey × APAKESessionRecord (List Bool)) ↪ List Bool :=
  encList (encProd encPAKESessionKey encAPAKESessionRecord)

/-- Equivalence unpacking `APAKEState (List Bool)` in field order. -/
@[expose] port_equiv apakeStateEquiv :
    APAKEState (List Bool) ≃
      ℕ × Bool × Bool × List (APAKEUserId × APAKEFileRecord) ×
        List (APAKEUserId × APAKEPendingReg) ×
        List (PAKESessionKey × APAKESessionRecord (List Bool)) where
  | ⟨sp, sc, cc, fs, pr, ss⟩ <=> (sp, sc, cc, fs, pr, ss)

/-- Framed tuple encoding of the unpacked `APAKEState (List Bool)` fields. -/
abbrev encAPAKEStateTuple :
    ℕ × Bool × Bool × List (APAKEUserId × APAKEFileRecord) ×
      List (APAKEUserId × APAKEPendingReg) ×
      List (PAKESessionKey × APAKESessionRecord (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encBool (encProd encBool
    (encProd encAPAKEFiles (encProd encAPAKEPendingRegs encAPAKESessions))))

/-- Framed tuple encoding of `APAKEState (List Bool)` in field order (`secParam` in unary). -/
abbrev encAPAKEState : APAKEState (List Bool) ↪ List Bool :=
  apakeStateEquiv.toEmbedding.trans encAPAKEStateTuple

/-- Total decoder for `encAPAKEState`. -/
def decAPAKEState : Decoder encAPAKEState :=
  (Decoder.unary.pair (Decoder.bool.pair (Decoder.bool.pair
    ((Decoder.list (decAPAKEUserId.pair decAPAKEFileRecord)).pair
      ((Decoder.list (decAPAKEUserId.pair decAPAKEPendingReg)).pair
        (Decoder.list (decPAKESessionKey.pair decAPAKESessionRecord))))))).mapEquiv apakeStateEquiv

/-- Unary reserve potential of `APAKEState (List Bool)`: `8` bits per password bit of each
undelivered staged registration, paying for the one-shot copy into `files` on `deliverRegister`. -/
@[expose] def apakeReserve (s : APAKEState (List Bool)) : ℕ :=
  8 * assocWeightSum (fun _ reg => if reg.delivered then 0 else reg.password.length) s.pendingRegs

/-- Reserve-encoded bit length of an `APAKEState (List Bool)`. -/
abbrev apakeResLen (s : APAKEState (List Bool)) : ℕ :=
  (encWithReserve encAPAKEState apakeReserve s).length

/-! ### 3. Encoded-length identities and additive reserve-growth bounds -/

private theorem length_encAPAKEState (s : APAKEState (List Bool)) :
    (encAPAKEState s).length =
      2 * s.secParam + 2 * (encAPAKEFiles s.files).length +
        2 * (encAPAKEPendingRegs s.pendingRegs).length +
        (encAPAKESessions s.sessions).length + 9 := by
  change (encAPAKEStateTuple (s.secParam, s.serverCorrupt, s.clientCorrupt,
    s.files, s.pendingRegs, s.sessions)).length = _
  enc_len

private theorem length_encAPAKESessionRecord (r : APAKESessionRecord (List Bool)) :
    (encAPAKESessionRecord r).length =
      2 * r.uid.raw.length + 2 * (encOptBits r.password).length +
        2 * (encPAKEStatus r.status).length +
        (encSilentOption encAPAKEOutputBits r.outcome).length + 3 := by
  have hu : (encAPAKEUserId r.uid).length = r.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encOptBits
    (encProd encPAKEStatus (encSilentOption encAPAKEOutputBits)))
    (r.uid, r.password, r.status, r.outcome)).length = _
  enc_len

/-- `cleanAPAKEState` increases `apakeResLen` by at most `2 * κ`. -/
theorem length_cleanAPAKEState_le (keyLen : ℕ → ℕ) (κ : ℕ) (s : APAKEState (List Bool)) :
    apakeResLen (cleanAPAKEState keyLen κ s) ≤ apakeResLen s + 2 * κ := by
  have hss : (encAPAKESessions (cleanAPAKEState keyLen κ s).sessions).length ≤
      (encAPAKESessions s.sessions).length :=
    length_encList_map_le _ _ fun ⟨sk, r⟩ _ => by
      have ho : (encSilentOption encAPAKEOutputBits
          (r.outcome.map (cleanAPAKEOutput (keyLen κ)))).length ≤
          (encSilentOption encAPAKEOutputBits r.outcome).length := by
        cases r.outcome with
        | none => exact le_rfl
        | some o =>
          cases o with
          | abort => exact le_rfl
          | key k =>
            have hc := length_clampWord_le_self (keyLen κ) k
            change (encSilentOption encAPAKEOutputBits
              (some (.key (clampWord (keyLen κ) k)))).length ≤
              (encSilentOption encAPAKEOutputBits (some (.key k))).length
            simp only [encSilentOption_some, List.length_cons, encAPAKEOutputBits,
              Function.Embedding.trans_apply, Equiv.coe_toEmbedding, apakeOutputBitsEquiv,
              Equiv.coe_fn_mk, encOptBits, encBits_apply]
            omega
      have h1 := length_encAPAKESessionRecord
        { r with outcome := r.outcome.map (cleanAPAKEOutput (keyLen κ)) }
      have h2 := length_encAPAKESessionRecord r
      dsimp only at h1
      enc_len
  have hres : apakeReserve (cleanAPAKEState keyLen κ s) = apakeReserve s := rfl
  simp only [apakeResLen, length_encWithReserve, hres, length_encAPAKEState]
  dsimp only [cleanAPAKEState] at hss ⊢
  omega

private theorem apake_setFile_none_eq {s : APAKEState (List Bool)} {u : APAKEUserId}
    (f : APAKEFileRecord) (hf : s.getFile u = none) :
    apakeResLen (s.setFile u f) =
      apakeResLen s + 8 * u.raw.length + 8 * f.password.length + 14 := by
  have hl := length_encList_upsertAssoc_of_none (encProd encAPAKEUserId encAPAKEFileRecord) f hf
  have he : (encProd encAPAKEUserId encAPAKEFileRecord (u, f)).length =
      2 * u.raw.length + 2 * f.password.length + 3 := by
    have : (encAPAKEUserId u).length = u.raw.length := rfl
    change (encProd encAPAKEUserId (encProd encBits encBool)
      (u, (f.password, f.compromised))).length = _
    enc_len
  simp only [apakeResLen, length_encWithReserve, length_encAPAKEState, apakeReserve,
    APAKEState.setFile, encAPAKEFiles] at hl ⊢
  omega

private theorem apake_setFile_comp_eq {s : APAKEState (List Bool)} {u : APAKEUserId}
    {f : APAKEFileRecord} (hf : s.getFile u = some f) :
    apakeResLen (s.setFile u { f with compromised := true }) = apakeResLen s := by
  have hl := length_encList_upsertAssoc_of_some (encProd encAPAKEUserId encAPAKEFileRecord)
    { f with compromised := true } hf
  have he : (encProd encAPAKEUserId encAPAKEFileRecord
      (u, { f with compromised := true })).length =
      (encProd encAPAKEUserId encAPAKEFileRecord (u, f)).length := by
    change (encProd encAPAKEUserId (encProd encBits encBool) (u, (f.password, true))).length =
      (encProd encAPAKEUserId (encProd encBits encBool) (u, (f.password, f.compromised))).length
    enc_len
  simp only [apakeResLen, length_encWithReserve, length_encAPAKEState, apakeReserve,
    APAKEState.setFile, encAPAKEFiles] at hl ⊢
  omega

private theorem apake_setRecord_none_le {s : APAKEState (List Bool)} {p : Fin 2}
    {sid : PAKESessionId} (u : APAKEUserId) (pw? : Option (List Bool))
    (hr : s.getRecord p sid = none) :
    apakeResLen (s.setRecord p sid { uid := u, password := pw? }) ≤
      apakeResLen s + 4 * sid.raw.length + 4 * u.raw.length +
        4 * (encOptBits pw?).length + 29 := by
  have hl := length_encList_upsertAssoc_of_none (encProd encPAKESessionKey encAPAKESessionRecord)
    { uid := u, password := pw? } hr
  have hk := length_encPAKESessionKey_le { party := p, sid := sid }
  have hrec := length_encAPAKESessionRecord { uid := u, password := pw? }
  have hst := length_encPAKEStatus_le .fresh
  dsimp only at hk hrec
  simp only [encSilentOption_none, List.length_nil] at hrec
  have he : (encProd encPAKESessionKey encAPAKESessionRecord
      ({ party := p, sid := sid }, { uid := u, password := pw? })).length ≤
      2 * sid.raw.length + 2 * u.raw.length + 2 * (encOptBits pw?).length + 14 := by enc_len
  simp only [apakeResLen, length_encWithReserve, length_encAPAKEState, apakeReserve,
    APAKEState.setRecord, encAPAKESessions] at hl ⊢
  omega

private theorem apake_setRecord_some_le {s : APAKEState (List Bool)} {p : Fin 2}
    {sid : PAKESessionId} {r : APAKESessionRecord (List Bool)}
    (r' : APAKESessionRecord (List Bool)) (d : ℕ) (hr : s.getRecord p sid = some r)
    (hdiff : (encAPAKESessionRecord r').length ≤ (encAPAKESessionRecord r).length + d) :
    apakeResLen (s.setRecord p sid r') ≤ apakeResLen s + 2 * d := by
  have hl := length_encList_upsertAssoc_of_some
    (encProd encPAKESessionKey encAPAKESessionRecord) r' hr
  let k : PAKESessionKey := { party := p, sid := sid }
  have hp1 : (encProd encPAKESessionKey encAPAKESessionRecord (k, r')).length ≤
      (encProd encPAKESessionKey encAPAKESessionRecord (k, r)).length + d := by enc_len
  simp only [apakeResLen, length_encWithReserve, length_encAPAKEState, apakeReserve,
    APAKEState.setRecord, encAPAKESessions, k] at hl hp1 ⊢
  omega

private theorem apake_setRecord_outcome_le {s : APAKEState (List Bool)} {p : Fin 2}
    {sid : PAKESessionId} {r : APAKESessionRecord (List Bool)} {B : ℕ}
    (o : APAKEOutput (List Bool)) (hr : s.getRecord p sid = some r)
    (ho : ∀ k, o = .key k → k.length ≤ B) :
    apakeResLen (s.setRecord p sid { r with outcome := some o }) ≤ apakeResLen s + 2 * (B + 2) :=
  apake_setRecord_some_le _ (B + 2) hr (by
    have := length_encAPAKEOutputBits_le ho
    simp only [length_encAPAKESessionRecord, encSilentOption_some, List.length_cons]
    omega)

/-- Additive reserve-encoded state-growth bound for `fapakeOnInput` (and `fapakeStaticOnInput`). -/
theorem fapakeOnInput_reserve_growth (allowEnvCompromise : Bool) (i : Fin 2) (x : APAKEInput)
    (s : APAKEState (List Bool)) :
    apakeResLen (if allowEnvCompromise then fapakeOnInput i x s else fapakeStaticOnInput i x s).2 ≤
      apakeResLen s + (24 * (apakePartyPort.query (i, x)).length + 40) := by
  have hq := apakeInputSize_le_partyQuery i x
  suffices h : apakeResLen (fapakeOnInput i x s).2 ≤ apakeResLen s + (24 * apakeInputSize x + 40) by
    cases allowEnvCompromise <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · cases x <;> first | exact Nat.le_add_right _ _ | exact h.trans (by omega)
    · exact h.trans (by omega)
  dsimp only [fapakeOnInput]
  cases s.isCorrupt i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try omega
  cases x with
  | storePwdFile u pw =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hf : s.getFile u <;> dsimp only <;> try omega
    have := apake_setFile_none_eq { password := pw, compromised := s.serverCorrupt } hf
    dsimp only at this
    omega
  | register u pw =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 1 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hp : s.getPendingReg u <;> dsimp only <;> try omega
    let reg : APAKEPendingReg := { password := pw, delivered := false }
    have hl := length_encList_upsertAssoc_of_none
      (encProd encAPAKEUserId encAPAKEPendingReg) reg hp
    have hw := assocWeightSum_upsertAssoc_of_none
      (fun (_ : APAKEUserId) (r : APAKEPendingReg) =>
        if r.delivered then 0 else r.password.length) reg hp
    have hr : (encAPAKEPendingReg reg).length = 2 * pw.length + 2 := length_encAPAKEPendingReg reg
    have he : (encProd encAPAKEUserId encAPAKEPendingReg (u, reg)).length =
        2 * u.raw.length + 2 * pw.length + 3 := by
      have : (encAPAKEUserId u).length = u.raw.length := rfl
      enc_len
    simp only [apakeResLen, length_encWithReserve, length_encAPAKEState, apakeReserve,
      APAKEState.setPendingReg, encAPAKEPendingRegs, reg, Bool.false_eq_true,
      ↓reduceIte] at hl hw he ⊢
    omega
  | compromiseFile u =>
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hf : s.getFile u <;> dsimp only <;> try omega
    exact (apake_setFile_comp_eq hf).le.trans (Nat.le_add_right _ _)
  | serverSession sid u =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases s.getFile u <;> cases hr : s.getRecord 0 sid <;> dsimp only <;> try omega
    have := apake_setRecord_none_le u none hr
    simp only [encOptBits, encSilentOption_none, List.length_nil] at this
    exact this.trans (by omega)
  | clientSession sid u pw =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 1 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hr : s.getRecord 1 sid <;> dsimp only <;> try omega
    have := apake_setRecord_none_le u (some pw) hr
    simp only [encOptBits, encSilentOption_some, List.length_cons, encBits_apply] at this
    exact this.trans (by omega)
  | poll _ => exact Nat.le_add_right _ _

private theorem fapakeOnBackdoor_deliverRegister_growth {sampleKey : ℕ → ProbComp (List Bool)}
    {keyDom : ℕ → List Bool → Bool} (u : APAKEUserId) (s : APAKEState (List Bool))
    {y : APAKEBackR × APAKEState (List Bool)}
    (hy : y ∈ (fapakeOnBackdoor sampleKey (.deliverRegister u) s keyDom).eval.support) :
    apakeResLen y.2 ≤ apakeResLen s + 8 * u.raw.length + 14 := by
  simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  cases hp : s.getPendingReg u with
  | none =>
    dsimp only
    omega
  | some reg =>
    dsimp only
    cases hd : reg.delivered with
    | true =>
      simp only [↓reduceIte]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      set s₁ := s.setPendingReg u { reg with delivered := true } with hs₁_def
      have hlp := length_encList_upsertAssoc_of_some
        (encProd encAPAKEUserId encAPAKEPendingReg) { reg with delivered := true } hp
      have hep : (encProd encAPAKEUserId encAPAKEPendingReg
          (u, { reg with delivered := true })).length =
          (encProd encAPAKEUserId encAPAKEPendingReg (u, reg)).length := by
        have h1 : (encAPAKEPendingReg { reg with delivered := true }).length =
            2 * reg.password.length + 2 := length_encAPAKEPendingReg _
        have h2 := length_encAPAKEPendingReg reg
        enc_len
      have hwp := assocWeightSum_upsertAssoc_of_some
        (fun (_ : APAKEUserId) (r : APAKEPendingReg) =>
          if r.delivered then 0 else r.password.length) { reg with delivered := true } hp
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwp
      have hs₁ : apakeResLen s₁ + 16 * reg.password.length = apakeResLen s := by
        simp only [hs₁_def, apakeResLen, length_encWithReserve, length_encAPAKEState, apakeReserve,
          APAKEState.setPendingReg, encAPAKEPendingRegs] at hlp ⊢
        omega
      cases hf : s₁.getFile u with
      | some _ =>
        dsimp only
        omega
      | none =>
        have hlf := apake_setFile_none_eq
          { password := reg.password, compromised := s₁.serverCorrupt } hf
        dsimp only at hlf ⊢
        omega

private theorem fapakeOnBackdoor_newKey_growth {keyLen : ℕ → ℕ} {κ : ℕ}
    (sid : PAKESessionId) (p : Fin 2) (chosen? : Option (List Bool))
    {s : APAKEState (List Bool)} (hinv : APAKECleanInv keyLen κ s)
    {y : APAKEBackR × APAKEState (List Bool)}
    (hy : y ∈ (fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k))
      (.newKey sid p chosen?) s (fun k key => decide (key.length = keyLen k))).eval.support) :
    apakeResLen y.2 ≤ apakeResLen s + (2 * keyLen κ + 4) := by
  have hinv' := fapakeOnBackdoor_preserves_cleanInv (.newKey sid p chosen?) hinv hy
  dsimp only [fapakeOnBackdoor] at hy
  cases hr : s.getRecord p sid with
  | none =>
    simp only [hr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    exact hy ▸ Nat.le_add_right _ _
  | some rec =>
    rw [hr] at hy
    dsimp only at hy
    cases ho : rec.outcome.isSome
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hy
      split at hy
      · rename_i out _
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
        subst hy
        have hmem := mem_of_lookup_eq_some (by
          simpa [APAKEState.getRecord] using
            s.getRecord_setRecord p p sid sid { rec with outcome := some out })
        exact (apake_setRecord_outcome_le out hr fun k hk =>
          hinv'.2 _ hmem k (congrArg some hk)).trans (by omega)
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
        rcases hy with ⟨k, hk, rfl⟩
        exact (apake_setRecord_outcome_le (.key k) hr fun k' hk' => by
          cases hk'
          exact (BitString.length_of_mem_support_uniformList hk).le.trans_eq
            (congrArg keyLen hinv.1)).trans (by omega)
    · simp only [ho, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      exact hy ▸ Nat.le_add_right _ _

/-- Additive reserve-encoded state-growth bound for `fapakeOnBackdoor` from any `APAKECleanInv`
state. -/
theorem fapakeOnBackdoor_reserve_growth {keyLen : ℕ → ℕ} {κ : ℕ}
    (q : APAKEBackQ (List Bool)) {s : APAKEState (List Bool)}
    (hinv : APAKECleanInv keyLen κ s) {y : APAKEBackR × APAKEState (List Bool)}
    (hy : y ∈ (fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) q s
      (fun k key => decide (key.length = keyLen k))).eval.support) :
    apakeResLen y.2 ≤
      apakeResLen s + (24 * (apakeBackPort.query q).length + (2 * keyLen κ + 40)) := by
  have hq := apakeBackQSize_le_query q
  have hstUpd : ∀ {p sid r} (st : PAKEStatus), s.getRecord p sid = some r →
      apakeResLen (s.setRecord p sid { r with status := st }) ≤ apakeResLen s + 8 := fun st hr =>
    apake_setRecord_some_le _ 4 hr (by
      have := length_encPAKEStatus_le st
      simp only [length_encAPAKESessionRecord]
      omega)
  cases q with
  | deliverRegister u =>
    dsimp only [apakeBackQSize] at hq
    exact (fapakeOnBackdoor_deliverRegister_growth u s hy).trans (by omega)
  | newKey sid p chosen? =>
    exact (fapakeOnBackdoor_newKey_growth sid p chosen? hinv hy).trans (by omega)
  | stealPwdFile u =>
    simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    cases s.serverCorrupt <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      try exact Nat.le_add_right _ _
    cases hf : s.getFile u <;> try exact Nat.le_add_right _ _
    exact (apake_setFile_comp_eq hf).le.trans (Nat.le_add_right _ _)
  | testPwd sid p _ =>
    simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    cases hr : s.getRecord p sid <;> dsimp only <;> try exact Nat.le_add_right _ _
    split_ifs <;> try exact Nat.le_add_right _ _
    cases s.sessionPassword p _ <;> first
      | exact Nat.le_add_right _ _
      | exact (hstUpd _ hr).trans (by omega)
  | impersonate sid u =>
    simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    cases s.getFile u <;> cases hr : s.getRecord 1 sid <;> dsimp only <;>
      try exact Nat.le_add_right _ _
    split_ifs <;> first | exact Nat.le_add_right _ _ | exact (hstUpd _ hr).trans (by omega)
  | abort sid p =>
    simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    cases hr : s.getRecord p sid <;> dsimp only <;> try exact Nat.le_add_right _ _
    split_ifs
    · exact (apake_setRecord_outcome_le (B := 0) .abort hr fun _ hk => nomatch hk).trans (by omega)
    · exact Nat.le_add_right _ _
  | _ =>
    simp only [fapakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    exact hy ▸ Nat.le_add_right _ _

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
