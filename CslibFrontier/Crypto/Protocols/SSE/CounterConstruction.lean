/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.SSE.Core
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Forward-Private Counter-Based Dynamic SSE

This module constructs a per-keyword counter-PRF forward-private dynamic SSE scheme with `O(|W|)`
client state and `O(a_w)` search tokens, inspired by [Bost2016]'s per-keyword counter paradigm
without Sophos's `O(1)` trapdoor-permutation compression, in two models:
* `counterIdealSSE`: indexes every initial `(w, ind)` pair in `db₀` during `setup` and draws a fresh
  uniform `(tag, mask)` in `Tag × Mask` on each initial entry and subsequent update, storing
  `⟨tag, mask + codec.encode kind ind⟩` at the server and emitting `some entry`; `search(w)` reveals
  the chronological `(tag, mask)` list for `w`.
* `counterPRFSSE`: stores only `(key, ctr : W → ℕ)` at the client (`O(|W|)` client storage), derives
  `(tag, mask) = F key (w, c)` via a finite PRF `F : Key → (W × Fin C) → Tag × Mask`
  for `c < C` during both `setup` and `update`, and fails closed when a keyword reaches capacity `C`
  (leaving client/server state unchanged and emitting `none` on overflowing updates without ever
  publishing unmasked payloads or fallback tags).

## Main definitions

* `Cslib.Crypto.Protocols.SSE.PayloadCodec`, `zmodPayloadCodec`: reversible encoding of
  `(UpdateKind, Id)` payloads into a finite additive mask group.
* `Cslib.Crypto.Protocols.SSE.CounterEntry`, `CounterToken`, `CounterServerState`,
  `CounterIdealClientState`, `CounterPRFClientState`: encrypted table and client state structures.
* `Cslib.Crypto.Protocols.SSE.counterIdealSSE`, `counterForwardLeakage`, `counterSSESimulator`,
  `counterDetEval`, `counterDetEvalImpl`: idealized uniform-tag/one-time-pad forward-private
  dynamic SSE, its explicit simulator, and its verified incremental deterministic evaluator.
* `Cslib.Crypto.Protocols.SSE.counterPRFSSE`, `counterSSEPRFReduction`, `counterPRFEvalOps`,
  `counterPRFCorrectnessAdv`: PRF-derived dynamic SSE and its explicit finite-PRF distinguishers
  for forward privacy and correctness.

## Main results

* `Cslib.Crypto.Protocols.SSE.counterIdealSSE_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_forwardPrivate`: exact `Game.advantage = 0`
  adaptive forward privacy in the uniform-tag/OTP model for arbitrary initial databases.
* `Cslib.Crypto.Protocols.SSE.counterDetEval_eq_counterDetEvalImpl`,
  `Cslib.Crypto.Protocols.SSE.counterDetEval_eq_evalResults_of_inj`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_evalOps_eq_counterDetEval`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_correctness_failure_le`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_correct_of_size_add_numUpdates_le_one`: deterministic
  collision-free correctness, exact birthday-bound correctness
  (`≤ ((db₀.size + u).choose 2) / |Tag|`), and probability-`1` correctness when `db₀.size + u ≤ 1`.
* `Cslib.Crypto.Protocols.SSE.isQueryBounded_counterSSEPRFReduction`,
  `Cslib.Crypto.Protocols.SSE.eval_prfRealExperiment_counterSSEPRFReduction`,
  `Cslib.Crypto.Protocols.SSE.eval_prfIdealExperiment_counterSSEPRFReduction`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_advantage_le_of_prf_queryBound`: exact two-world PRF
  law equivalence, `A.initDB.size + A.numSteps` query bound, and query-only finite-type
  forward-privacy transfer lemma within per-keyword capacity `C` (see `## Scope` and `#5293`).
* `Cslib.Crypto.Protocols.SSE.isQueryBounded_counterPRFCorrectnessAdv`,
  `Cslib.Crypto.Protocols.SSE.eval_prfRealExperiment_counterPRFCorrectnessAdv`,
  `Cslib.Crypto.Protocols.SSE.eval_prfIdealExperiment_counterPRFCorrectnessAdv`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_correctness_failure_le_add_prf_advantage`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_correctness_failure_le_of_prf_queryBound`: exact
  `(db₀.size + numUpdates ops)`-query direct reduction bound and query-only finite-type
  correctness-failure transfer lemma (`≤ ((db₀.size + u).choose 2) / |Tag| + ε`) for
  `counterPRFSSE` within per-keyword capacity `C` (see `## Scope` and `#5293`).

## Scope

* Both `counterIdealSSE` and `counterPRFSSE` index their initial database `db₀` during `setup`
  (emitting the initial encrypted server table as `setupView`, with `counterForwardLeakage.lSetup`
  leaking only `db₀.size`); `counterPRFSSE` enforces the per-keyword PRF domain bound `C` by
  failing closed once `ctr w ≥ C` (no state mutation and `updateView = none`).
* `counterPRFSSE` transmits all `min (ctr w) C` search tokens (`O(a_w)` search communication)
  derived from a plain finite PRF rather than [Bost2016] Sophos's `O(1)` trapdoor-permutation
  chain.
* `Cslib.Crypto.PRF` quantifies over computationally unbounded (time-unbounded) `q`-query adaptive
  oracle distinguishers (`PRF.Adversary`), so `counterPRFSSE_advantage_le_of_prf_queryBound` and
  `counterPRFSSE_correctness_failure_le_of_prf_queryBound` are query-only finite-type transfer
  lemmas (unsatisfiable with small `ε` for short-key PRFs once `q * log |Tag × Mask| > log |Key|`,
  not uniform PPT computational security theorems). Uniform PPT machine-time certification is
  tracked in `#5293`.

## References

* [Bost2016] Raphaël Bost, *Σoφoς: Forward Secure Searchable Encryption*, ACM CCS 2016.
-/

public section

namespace Cslib.Crypto.Protocols.SSE

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Payload Masking and Table Replay -/

/-- Encoding and decoding of `(UpdateKind, Id)` payloads into a finite additive mask group
`Mask`. -/
structure PayloadCodec (Id Mask : Type) where
  /-- Encode an update kind and document identifier into `Mask`. -/
  encode : UpdateKind → Id → Mask
  /-- Decode a mask-group element back into `(UpdateKind, Id)`. -/
  decode : Mask → UpdateKind × Id
  /-- Decoding is a left inverse to encoding. -/
  decode_encode : ∀ kind ind, decode (encode kind ind) = (kind, ind)

attribute [simp, scoped grind =] PayloadCodec.decode_encode

/-- Concrete `PayloadCodec` encoding `(UpdateKind, ZMod M)` into the additive group
`ZMod 2 × ZMod M`. -/
@[expose] def zmodPayloadCodec (M : ℕ) : PayloadCodec (ZMod M) (ZMod 2 × ZMod M) where
  encode kind ind := (match kind with | .add => 0 | .del => 1, ind)
  decode p := (if p.1 = 0 then .add else .del, p.2)
  decode_encode kind ind := by cases kind <;> simp

/-- Encrypted server-table entry `(tag, ciphertext)` stored by the counter-based SSE schemes. -/
@[ext]
structure CounterEntry (Tag Mask : Type) where
  /-- Pseudorandom or uniform slot tag addressing this update. -/
  tag : Tag
  /-- One-time-masked update payload `mask + encode(kind, ind)`. -/
  ciphertext : Mask
  deriving DecidableEq, Repr

/-- Per-update search token `(tag, mask)` revealed during `search(w)`. -/
@[ext]
structure CounterToken (Tag Mask : Type) where
  /-- Slot tag to look up in the server table. -/
  tag : Tag
  /-- Mask cancelling the one-time pad on the stored ciphertext. -/
  mask : Mask
  deriving DecidableEq, Repr

/-- Server state of the counter-based SSE schemes: append-only list of encrypted entries. -/
structure CounterServerState (Tag Mask : Type) where
  /-- Encrypted table entries stored on the server. -/
  table : List (CounterEntry Tag Mask)
  deriving DecidableEq

/-- Client state for the ideal uniform-tag/OTP counter SSE storing per-keyword token lists. -/
structure CounterIdealClientState (W Tag Mask : Type) where
  /-- Chronological list of `(tag, mask)` tokens generated for each keyword. -/
  entries : W → List (CounterToken Tag Mask)

/-- Apply one search token `tok` by looking up `tok.tag` in `table`, unmasking its ciphertext, and
updating the active document set `acc`. -/
@[expose] def applyCounterToken {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (acc : Finset Id) (tok : CounterToken Tag Mask) : Finset Id :=
  match table.find? fun e => e.tag == tok.tag with
  | none => acc
  | some e =>
    match codec.decode (e.ciphertext - tok.mask) with
    | (.add, ind) => insert ind acc
    | (.del, ind) => acc.erase ind

/-- Reconstruct the matching document set for a keyword by replaying its chronological token list
against `table`. -/
@[expose] def evalCounterSearch {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (tokens : List (CounterToken Tag Mask)) : Finset Id :=
  tokens.foldl (applyCounterToken codec table) ∅

/-! ### Ideal Uniform-Tag / OTP Forward-Private Counter SSE -/

/-- **Ideal uniform-tag / OTP forward-private dynamic SSE (`counterIdealSSE`)**: `setup db₀`
indexes every `(w, ind) ∈ db₀.entries` with a fresh uniform `(tag, mask)` in `Tag × Mask`,
emitting the resulting encrypted server table as `setupView`; each update draws a fresh uniform
`(tag, mask)`, masks `(kind, ind)` via `mask + codec.encode kind ind`, prepends `⟨tag, ct⟩` to
the server table, and emits `some ⟨tag, ct⟩`; `search(w)` reveals the chronological list of
`(tag, mask)` pairs for `w` ([Bost2016] idealized counter-based paradigm). -/
@[expose] noncomputable def counterIdealSSE {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) :
    DynamicSSEScheme W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask)) where
  ClientState := CounterIdealClientState W Tag Mask
  ServerState := CounterServerState Tag Mask
  setup db₀ :=
    db₀.entries.toList.foldlM
      (fun (out : SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
          (List (CounterEntry Tag Mask))) (p : W × Id) =>
        (PMF.uniformOfFintype (Tag × Mask)).map fun q =>
          let tok : CounterToken Tag Mask := ⟨q.1, q.2⟩
          let entry : CounterEntry Tag Mask := ⟨q.1, q.2 + codec.encode .add p.2⟩
          ⟨⟨Function.update out.clientState.entries p.1 (out.clientState.entries p.1 ++ [tok])⟩,
            ⟨entry :: out.serverState.table⟩,
            entry :: out.setupView⟩)
      ⟨⟨fun _ => []⟩, ⟨[]⟩, []⟩
  update cSt sSt kind w ind :=
    (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
      let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
      let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
      { clientState := ⟨Function.update cSt.entries w (cSt.entries w ++ [tok])⟩
        serverState := ⟨entry :: sSt.table⟩
        updateView := some entry }
  search cSt sSt w :=
    let tokens := cSt.entries w
    PMF.pure
      { result := evalCounterSearch codec sSt.table tokens
        clientState := cSt
        serverState := sSt
        searchView := tokens }

/-- Forward-private leakage profile for `counterIdealSSE` and `counterPRFSSE`: `setup` leaks only
`db₀.size`, `update` leaks only `Unit`, and `search(w)` leaks the chronological list of update
records on `w` across the initial entries of `db₀` followed by `hist`. -/
@[expose] noncomputable def counterForwardLeakage (W Id : Type) [DecidableEq W] :
    LeakageProfile W Id ℕ (List (UpdateRecord Id)) Unit where
  lSetup db₀ := db₀.size
  lSearch db₀ hist w :=
    histUpdateRecords ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ hist) w
  lUpdate _ _ _ _ _ := ()

/-- `counterForwardLeakage` is strictly forward-private (update leakage is constant `()`). -/
theorem isForwardPrivate_counterForwardLeakage (W Id : Type) [DecidableEq W] :
    IsForwardPrivateLeakage (counterForwardLeakage W Id) :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Explicit stateful simulator for `counterIdealSSE` and `counterPRFSSE` using strictly
forward-private leakage `counterForwardLeakage`: samples `db₀.size` uniform `(tag, ct)` entries
during setup, samples one uniform `(tag, ct)` emitting `some entry` on every update, and
reconstructs `mask = ct - codec.encode kind ind` on search. -/
@[expose] noncomputable def counterSSESimulator {Id Tag Mask : Type}
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) :
    SSESimulator ℕ (List (UpdateRecord Id)) Unit
      (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask)) where
  SimState := List (Option (CounterEntry Tag Mask))
  simSetup n :=
    (List.replicate n ()).foldlM
      (fun (out : SimSetupOut (List (Option (CounterEntry Tag Mask)))
          (List (CounterEntry Tag Mask))) _ =>
        (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
          let entry : CounterEntry Tag Mask := ⟨p.1, p.2⟩
          ⟨out.simState ++ [some entry], entry :: out.setupView⟩)
      ⟨[], []⟩
  simUpdate simSt _ :=
    (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
      let entry : CounterEntry Tag Mask := ⟨p.1, p.2⟩
      ⟨simSt ++ [some entry], some entry⟩
  simSearch simSt recs :=
    let tokens := recs.filterMap fun rec =>
      (simSt[rec.timestamp]?.join).map fun e =>
        CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)
    PMF.pure ⟨simSt ++ [none], tokens⟩

private def CounterSimRel {W Id Tag Mask : Type} [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (cSt : CounterIdealClientState W Tag Mask)
    (simSt : List (Option (CounterEntry Tag Mask))) (hist : List (SSEOp W Id)) : Prop :=
  simSt.length = hist.length ∧
  ∀ w, cSt.entries w = (histUpdateRecords hist w).filterMap fun rec =>
    (simSt[rec.timestamp]?.join).map fun e =>
      CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)

private lemma filterMap_append_of_lt {Id Tag Mask : Type} [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (recs : List (UpdateRecord Id))
    (simSt extra : List (Option (CounterEntry Tag Mask)))
    (hlt : ∀ r ∈ recs, r.timestamp < simSt.length) :
    (recs.filterMap fun rec =>
      ((simSt ++ extra)[rec.timestamp]?.join).map fun e =>
        CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)) =
    (recs.filterMap fun rec =>
      (simSt[rec.timestamp]?.join).map fun e =>
        CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)) := by
  induction recs with
  | nil => rfl
  | cons r rest ih =>
    have hr := hlt r List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.timestamp < simSt.length :=
      fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.filterMap_cons, List.getElem?_append_left hr, ih hrest]

private lemma counterSimRel_append_update {W Id Tag Mask : Type} [DecidableEq W]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    {cSt : CounterIdealClientState W Tag Mask}
    {simSt : List (Option (CounterEntry Tag Mask))} {hist : List (SSEOp W Id)}
    (hrel : CounterSimRel codec cSt simSt hist) (kind : UpdateKind) (w : W) (ind : Id)
    (p : Tag × Mask) :
    CounterSimRel codec
      ⟨Function.update cSt.entries w (cSt.entries w ++ [⟨p.1, p.2⟩])⟩
      (simSt ++ [some ⟨p.1, p.2 + codec.encode kind ind⟩])
      (hist ++ [.update kind w ind]) := by
  refine ⟨by simp [hrel.1], fun w' => ?_⟩
  rw [histUpdateRecords_append_update, List.filterMap_append,
    filterMap_append_of_lt codec _ simSt [some ⟨p.1, p.2 + codec.encode kind ind⟩] fun r hr => by
      rw [hrel.1]; exact timestamp_lt_length_of_mem_histUpdateRecords hr]
  by_cases hw : w' = w
  · subst hw
    simp [Function.update, hrel.2 w', ← hrel.1]
  · simp [Function.update, hw, Ne.symm hw, hrel.2 w']

private noncomputable abbrev counterIdealInitStep {W Id Tag Mask : Type}
    [DecidableEq W] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask)
    (out : SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask))) (p : W × Id) :
    PMF (SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask))) :=
  (PMF.uniformOfFintype (Tag × Mask)).map fun q =>
    let tok : CounterToken Tag Mask := ⟨q.1, q.2⟩
    let entry : CounterEntry Tag Mask := ⟨q.1, q.2 + codec.encode .add p.2⟩
    ⟨⟨Function.update out.clientState.entries p.1 (out.clientState.entries p.1 ++ [tok])⟩,
      ⟨entry :: out.serverState.table⟩,
      entry :: out.setupView⟩

private noncomputable abbrev counterSimInitStep {Tag Mask : Type}
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (out : SimSetupOut (List (Option (CounterEntry Tag Mask))) (List (CounterEntry Tag Mask)))
    (_ : Unit) :
    PMF (SimSetupOut (List (Option (CounterEntry Tag Mask))) (List (CounterEntry Tag Mask))) :=
  (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
    let entry : CounterEntry Tag Mask := ⟨p.1, p.2⟩
    ⟨out.simState ++ [some entry], entry :: out.setupView⟩

private lemma sseRealSteps_counterIdeal_eq_ideal {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (db₀ : Database W Id)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (setupView : List (CounterEntry Tag Mask))
    (remaining : ℕ) (cSt : CounterIdealClientState W Tag Mask)
    (sSt : CounterServerState Tag Mask) (simSt : List (Option (CounterEntry Tag Mask)))
    (hist : List (SSEOp W Id))
    (views : List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))))
    (hrel : CounterSimRel codec cSt simSt
      ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ hist)) :
    sseRealSteps (counterIdealSSE codec) nextOp setupView remaining cSt sSt views =
      sseIdealSteps (counterForwardLeakage W Id) (counterSSESimulator codec) db₀ nextOp setupView
        remaining simSt hist views := by
  induction remaining generalizing cSt sSt simSt hist views with
  | zero => rfl
  | succ m ih =>
    dsimp only [sseRealSteps, sseIdealSteps]
    cases nextOp setupView views with
    | search w =>
      dsimp only [counterIdealSSE, counterSSESimulator, counterForwardLeakage]
      simp only [PMF.pure_bind]
      rw [← hrel.2 w]
      refine ih cSt sSt (simSt ++ [none]) (hist ++ [.search w]) _
        ⟨by simp [hrel.1, Nat.add_assoc], fun w' => ?_⟩
      rw [← List.append_assoc, histUpdateRecords_append_search,
        filterMap_append_of_lt codec _ simSt [none] fun r hr => by
          rw [hrel.1]; exact timestamp_lt_length_of_mem_histUpdateRecords hr]
      exact hrel.2 w'
    | update kind w ind =>
      dsimp only [counterIdealSSE, counterSSESimulator, counterForwardLeakage]
      simp only [PMF.bind_map, Function.comp_def]
      let e : (Tag × Mask) ≃ (Tag × Mask) :=
        Equiv.prodCongr (Equiv.refl Tag) (Equiv.addRight (codec.encode kind ind))
      relabel_uniform e with p
      refine ih _ _ (simSt ++ [some ⟨(e p).1, (e p).2⟩]) (hist ++ [.update kind w ind]) _ ?_
      rw [← List.append_assoc]
      exact counterSimRel_append_update codec hrel kind w ind p

private lemma counterIdealSSE_setup_eq_ideal_aux {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (db₀ : Database W Id)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (numSteps : ℕ) (l : List (W × Id)) (initHist : List (SSEOp W Id))
    (hfull : initHist ++ (l.map fun p => SSEOp.add p.1 p.2) =
      db₀.entries.toList.map fun p => SSEOp.add p.1 p.2)
    (cSt : CounterIdealClientState W Tag Mask) (sSt : CounterServerState Tag Mask)
    (simSt : List (Option (CounterEntry Tag Mask))) (setupView : List (CounterEntry Tag Mask))
    (hrel : CounterSimRel codec cSt simSt initHist) :
    (l.foldlM (counterIdealInitStep codec) ⟨cSt, sSt, setupView⟩).bind (fun init =>
        sseRealSteps (counterIdealSSE codec) nextOp init.setupView numSteps
          init.clientState init.serverState []) =
    ((List.replicate l.length ()).foldlM counterSimInitStep ⟨simSt, setupView⟩).bind (fun init =>
        sseIdealSteps (counterForwardLeakage W Id) (counterSSESimulator codec) db₀ nextOp
          init.setupView numSteps init.simState [] []) := by
  induction l generalizing initHist cSt sSt simSt setupView with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.foldlM_nil, pmf_norm]
    have hinit : initHist = (db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ [] := by
      simpa using hfull
    exact sseRealSteps_counterIdeal_eq_ideal codec db₀ nextOp setupView numSteps cSt sSt simSt [] []
      (hinit ▸ hrel)
  | cons p rest ih =>
    simp only [List.length_cons, List.replicate_succ, List.foldlM_cons, counterIdealInitStep,
      counterSimInitStep, pmf_norm]
    let e : (Tag × Mask) ≃ (Tag × Mask) :=
      Equiv.prodCongr (Equiv.refl Tag) (Equiv.addRight (codec.encode .add p.2))
    relabel_uniform e with q
    exact ih (initHist ++ [.add p.1 p.2]) (by simpa [List.append_assoc] using hfull) _ _ _ _
      (by simpa [e] using counterSimRel_append_update codec hrel .add p.1 p.2 q)

/-- **Exact transcript equality for `counterIdealSSE`**: for every adaptive adversary `A` (with
arbitrary initial database `A.initDB`), the real-world transcript distribution of `counterIdealSSE`
coincides identically with the ideal-world transcript of `counterSSESimulator` under strictly
forward-private leakage `counterForwardLeakage`. -/
theorem sseRealTranscript_counterIdealSSE_eq_ideal {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask))) :
    sseRealTranscript (counterIdealSSE codec) A =
      sseIdealTranscript (counterForwardLeakage W Id) (counterSSESimulator codec) A := by
  have hsetup : (counterIdealSSE (W := W) (Tag := Tag) codec).setup A.initDB =
      A.initDB.entries.toList.foldlM (counterIdealInitStep codec) ⟨⟨fun _ => []⟩, ⟨[]⟩, []⟩ := rfl
  have hsim : (counterSSESimulator (Tag := Tag) codec).simSetup
      ((counterForwardLeakage W Id).lSetup A.initDB) =
      (List.replicate A.initDB.entries.toList.length ()).foldlM counterSimInitStep ⟨[], []⟩ := by
    change (List.replicate A.initDB.size ()).foldlM counterSimInitStep ⟨[], []⟩ = _
    rw [Finset.length_toList]
    rfl
  rw [sseRealTranscript, sseIdealTranscript, hsetup, hsim]
  exact counterIdealSSE_setup_eq_ideal_aux codec A.initDB A.nextOp A.numSteps
    A.initDB.entries.toList [] rfl ⟨fun _ => []⟩ ⟨[]⟩ [] [] ⟨rfl, fun _ => rfl⟩

/-- **Exact `0`-advantage adaptive forward privacy of `counterIdealSSE`**: every adaptive adversary
has distinguishing advantage `0` between `counterIdealSSE` and `counterSSESimulator`. -/
theorem counterIdealSSE_advantage_eq_zero {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask))) :
    Game.advantage (sseRealGame (counterIdealSSE codec) A)
      (sseIdealGame (counterForwardLeakage W Id) (counterSSESimulator codec) A) = 0 := by
  simp [sseRealGame, sseIdealGame, sseRealTranscript_counterIdealSSE_eq_ideal]

/-- **Asymptotic forward privacy of `counterIdealSSE` families**: across any parameter families
`(W, Id, Tag, Mask, codec)` and any admissibility predicate, `counterIdealSSE` satisfies
`ForwardPrivate` with exact `0` error. -/
theorem counterIdealSSE_forwardPrivate
    {W Id Tag Mask : ℕ → Type}
    [∀ n, DecidableEq (W n)] [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    [∀ n, AddCommGroup (Mask n)] [∀ n, Fintype (Mask n)]
    (codec : ∀ n, PayloadCodec (Id n) (Mask n))
    (Admissible : (∀ n, SSEAdversary (W n) (Id n) (List (CounterEntry (Tag n) (Mask n)))
      (Option (CounterEntry (Tag n) (Mask n))) (List (CounterToken (Tag n) (Mask n)))) → Prop) :
    ForwardPrivate (fun n => counterIdealSSE (W := W n) (codec n))
      (fun n => counterForwardLeakage (W n) (Id n)) Admissible :=
  ⟨fun n => isForwardPrivate_counterForwardLeakage (W n) (Id n),
    fun n => counterSSESimulator (codec n),
    fun A _ => by simp [counterIdealSSE_advantage_eq_zero]⟩

/-! ### Deterministic and Probabilistic Correctness of `counterIdealSSE` -/

/-- Deterministic replay of `ops` under pre-sampled update `(tag, mask)` vectors. -/
@[expose] def counterDetEval {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask) :
    (ops : List (SSEOp W Id)) → (Fin (numUpdates ops) → Tag × Mask) →
      CounterIdealClientState W Tag Mask → CounterServerState Tag Mask →
      List (Option (Finset Id))
  | [], _, _, _ => []
  | .update kind w ind :: rest, draws, cSt, sSt =>
    let p := draws ⟨0, Nat.succ_pos _⟩
    let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
    let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
    none :: counterDetEval codec rest (fun i => draws i.succ)
      ⟨Function.update cSt.entries w (cSt.entries w ++ [tok])⟩ ⟨entry :: sSt.table⟩
  | .search w :: rest, draws, cSt, sSt =>
    some (evalCounterSearch codec sSt.table (cSt.entries w)) ::
      counterDetEval codec rest draws cSt sSt

private lemma evalCounterSearch_of_nodup {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (tokens : List (CounterToken Tag Mask)) (acc : Finset Id)
    (e : CounterEntry Tag Mask)
    (hmem : ∀ tok ∈ tokens, tok.tag ≠ e.tag) :
    tokens.foldl (applyCounterToken codec (e :: table)) acc =
      tokens.foldl (applyCounterToken codec table) acc := by
  induction tokens generalizing acc with
  | nil => rfl
  | cons tok rest ih =>
    have hne : (e.tag == tok.tag) = false :=
      beq_false_of_ne (Ne.symm (hmem tok List.mem_cons_self))
    simp only [List.foldl_cons, applyCounterToken, List.find?_cons, hne]
    exact ih _ fun t ht => hmem t (List.mem_cons_of_mem _ ht)

private structure CounterKwState (Id Tag Mask : Type) where
  initTokens : List (CounterToken Tag Mask)
  revAdded : List (CounterToken Tag Mask)
  cachedDocs : Option (Finset Id)

private def CounterKwState.allTokens {Id Tag Mask : Type} (ks : CounterKwState Id Tag Mask) :
    List (CounterToken Tag Mask) :=
  ks.initTokens ++ ks.revAdded.reverse

private structure CounterStepState (W Id Tag Mask : Type) where
  table : List (CounterEntry Tag Mask)
  seenTags : Array Tag
  kwArr : Array (W × CounterKwState Id Tag Mask)

private def applyUpdateDoc {Id : Type} [DecidableEq Id] (kind : UpdateKind) (ind : Id)
    (acc : Finset Id) : Finset Id :=
  match kind with
  | .add => insert ind acc
  | .del => acc.erase ind

private def pushTokenTags {Tag Mask : Type} (arr : Array Tag) :
    List (CounterToken Tag Mask) → Array Tag
  | [] => arr
  | t :: rest => pushTokenTags (arr.push t.tag) rest

private lemma mem_pushTokenTags {Tag Mask : Type} (arr : Array Tag)
    (toks : List (CounterToken Tag Mask)) (x : Tag) :
    x ∈ (pushTokenTags arr toks).toList ↔ x ∈ arr.toList ∨ ∃ t ∈ toks, t.tag = x := by
  induction toks generalizing arr with
  | nil => simp [pushTokenTags]
  | cons t rest ih =>
    simp only [pushTokenTags, ih, Array.toList_push, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ((hx | rfl) | ⟨t', ht', rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨t, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨t', Or.inr ht', rfl⟩
    · rintro (hx | ⟨t', rfl | ht', rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨t', ht', rfl⟩

private lemma applyCounterToken_head {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (kind : UpdateKind) (ind : Id) (p : Tag × Mask) (acc : Finset Id) :
    applyCounterToken codec (⟨p.1, p.2 + codec.encode kind ind⟩ :: table) acc ⟨p.1, p.2⟩ =
      applyUpdateDoc kind ind acc := by
  cases kind <;> simp [applyCounterToken, applyUpdateDoc, codec.decode_encode]

private def counterSearchStep {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    (cSt₀ : CounterIdealClientState W Tag Mask) (st : CounterStepState W Id Tag Mask) (w : W) :
    Finset Id × CounterStepState W Id Tag Mask :=
  match st.kwArr.findFinIdx? fun q => decide (q.1 = w) with
  | some idx =>
    let ks := st.kwArr[idx.val].2
    match ks.cachedDocs with
    | some d => (d, st)
    | none =>
      let d := evalCounterSearch codec st.table ks.allTokens
      (d, { st with
        kwArr := st.kwArr.set idx.val (w, { ks with cachedDocs := some d }) idx.isLt })
  | none =>
    let initToks := cSt₀.entries w
    let d := evalCounterSearch codec st.table initToks
    (d, { st with
      seenTags := pushTokenTags st.seenTags initToks
      kwArr := st.kwArr.push (w, ⟨initToks, [], some d⟩) })

private def counterUpdateArr {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    (cSt₀ : CounterIdealClientState W Tag Mask) (st₁ : CounterStepState W Id Tag Mask)
    (kind : UpdateKind) (w : W) (ind : Id) (p : Tag × Mask) :
    CounterStepState W Id Tag Mask :=
  let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
  match st₁.kwArr.findFinIdx? fun q => decide (q.1 = w) with
  | some idx =>
    let ks := st₁.kwArr[idx.val].2
    let ks' : CounterKwState Id Tag Mask :=
      { ks with
        revAdded := tok :: ks.revAdded
        cachedDocs := ks.cachedDocs.map (applyUpdateDoc kind ind) }
    { st₁ with kwArr := st₁.kwArr.set idx.val (w, ks') idx.isLt }
  | none =>
    let initToks := cSt₀.entries w
    let cached := if initToks.isEmpty then some (applyUpdateDoc kind ind ∅) else none
    ⟨st₁.table, pushTokenTags st₁.seenTags initToks, st₁.kwArr.push (w, ⟨initToks, [tok], cached⟩)⟩

private def counterUpdateStep {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    (cSt₀ : CounterIdealClientState W Tag Mask) (st : CounterStepState W Id Tag Mask)
    (kind : UpdateKind) (w : W) (ind : Id) (p : Tag × Mask) :
    CounterStepState W Id Tag Mask :=
  let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
  let collided := st.seenTags.any fun t => decide (t = p.1)
  let seenTags₁ := if collided then st.seenTags else st.seenTags.push p.1
  let kwArr₁ :=
    if collided then st.kwArr.map fun q => (q.1, { q.2 with cachedDocs := none })
    else st.kwArr
  counterUpdateArr cSt₀ ⟨entry :: st.table, seenTags₁, kwArr₁⟩ kind w ind p

private def counterDetEvalGo {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    {total : ℕ} (draws : Fin total → Tag × Mask) (cSt₀ : CounterIdealClientState W Tag Mask) :
    (ops : List (SSEOp W Id)) → (idx : ℕ) → (idx + numUpdates ops = total) →
      CounterStepState W Id Tag Mask → List (Option (Finset Id)) → List (Option (Finset Id))
  | [], _, _, _, acc => acc.reverse
  | .search w :: rest, idx, hidx, st, acc =>
    let (res, st') := counterSearchStep codec cSt₀ st w
    counterDetEvalGo codec draws cSt₀ rest idx hidx st' (some res :: acc)
  | .update kind w ind :: rest, idx, hidx, st, acc =>
    have hlt : idx < total := by
      simp only [numUpdates] at hidx
      omega
    have hidx' : idx + 1 + numUpdates rest = total := by
      simp only [numUpdates] at hidx
      omega
    let st' := counterUpdateStep codec cSt₀ st kind w ind (draws ⟨idx, hlt⟩)
    counterDetEvalGo codec draws cSt₀ rest (idx + 1) hidx' st' (none :: acc)

private structure CounterEvalInv {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    (cSt₀ cSt : CounterIdealClientState W Tag Mask) (st : CounterStepState W Id Tag Mask) : Prop
    where
  nodup : ∀ (i j : ℕ) (hi : i < st.kwArr.size) (hj : j < st.kwArr.size),
    st.kwArr[i].1 = st.kwArr[j].1 → i = j
  entries_hit : ∀ (i : ℕ) (hi : i < st.kwArr.size),
    cSt.entries st.kwArr[i].1 = st.kwArr[i].2.allTokens
  entries_miss : ∀ w, (∀ (i : ℕ) (hi : i < st.kwArr.size), st.kwArr[i].1 ≠ w) →
    cSt.entries w = cSt₀.entries w
  seen_kw : ∀ (i : ℕ) (hi : i < st.kwArr.size), ∀ t ∈ st.kwArr[i].2.allTokens,
    t.tag ∈ st.seenTags.toList
  cache_ok : ∀ (i : ℕ) (hi : i < st.kwArr.size), ∀ d, st.kwArr[i].2.cachedDocs = some d →
    d = evalCounterSearch codec st.table st.kwArr[i].2.allTokens

private lemma counterEvalInv_set {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] {codec : PayloadCodec Id Mask}
    {cSt₀ cSt cSt' : CounterIdealClientState W Tag Mask} {st : CounterStepState W Id Tag Mask}
    {idx : Fin st.kwArr.size} {w : W} {ks' : CounterKwState Id Tag Mask}
    (hinv : CounterEvalInv codec cSt₀ cSt st) (hidx : st.kwArr[idx.val].1 = w)
    (hother : ∀ w', w' ≠ w → cSt'.entries w' = cSt.entries w')
    (hent : cSt'.entries w = ks'.allTokens)
    (hseen : ∀ t ∈ ks'.allTokens, t.tag ∈ st.seenTags.toList)
    (hcache : ∀ d, ks'.cachedDocs = some d → d = evalCounterSearch codec st.table ks'.allTokens) :
    CounterEvalInv codec cSt₀ cSt' { st with kwArr := st.kwArr.set idx.val (w, ks') idx.isLt } := by
  have hkey : ∀ (i : ℕ) (hi : i < st.kwArr.size),
      ((st.kwArr.set idx.val (w, ks') idx.isLt)[i]'(by simp [hi])).1 = st.kwArr[i].1 :=
    fun i hi => by
      by_cases heq : i = idx.val
      · subst heq
        simp [hidx]
      · simp [Array.getElem_set, Ne.symm heq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    simp only [Array.size_set] at hi hj
    exact hinv.nodup i j hi hj (by rwa [hkey i hi, hkey j hj] at hij)
  · intro i hi
    simp only [Array.size_set] at hi
    by_cases heq : i = idx.val
    · subst heq
      simpa using hent
    · have hne : st.kwArr[i].1 ≠ w := fun hw =>
        heq (hinv.nodup i idx.val hi idx.isLt (hw.trans hidx.symm))
      simpa [Array.getElem_set, Ne.symm heq, hother _ hne] using hinv.entries_hit i hi
  · intro w' hw'
    have hne : w' ≠ w := fun hw => by
      have h0 := hw' idx.val (by simp [idx.isLt])
      simp [hw] at h0
    rw [hother w' hne]
    exact hinv.entries_miss w' fun i hi => by
      have h0 := hw' i (by simp [hi])
      rwa [hkey i hi] at h0
  · intro i hi t ht
    simp only [Array.size_set] at hi
    by_cases heq : i = idx.val
    · subst heq
      exact hseen t (by simpa using ht)
    · exact hinv.seen_kw i hi t (by simpa [Array.getElem_set, Ne.symm heq] using ht)
  · intro i hi d hd
    simp only [Array.size_set] at hi
    by_cases heq : i = idx.val
    · subst heq
      simpa using hcache d (by simpa using hd)
    · simpa [Array.getElem_set, Ne.symm heq] using
        hinv.cache_ok i hi d (by simpa [Array.getElem_set, Ne.symm heq] using hd)

private lemma CounterEvalInv.findFinIdx?_some {W Id Tag Mask : Type} [DecidableEq W]
    [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask] {codec : PayloadCodec Id Mask}
    {cSt₀ cSt : CounterIdealClientState W Tag Mask} {st : CounterStepState W Id Tag Mask}
    {w : W} {idx : Fin st.kwArr.size}
    (hinv : CounterEvalInv codec cSt₀ cSt st)
    (hf : (st.kwArr.findFinIdx? fun q => decide (q.1 = w)) = some idx) :
    st.kwArr[idx.val].1 = w ∧ cSt.entries w = st.kwArr[idx.val].2.allTokens := by
  have hidx : st.kwArr[idx.val].1 = w :=
    of_decide_eq_true (Array.findFinIdx?_eq_some_iff.mp hf).1
  exact ⟨hidx, hidx ▸ hinv.entries_hit idx.val idx.isLt⟩

private lemma CounterEvalInv.findFinIdx?_none {W Id Tag Mask : Type} [DecidableEq W]
    [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask] {codec : PayloadCodec Id Mask}
    {cSt₀ cSt : CounterIdealClientState W Tag Mask} {st : CounterStepState W Id Tag Mask}
    {w : W} (hinv : CounterEvalInv codec cSt₀ cSt st)
    (hf : (st.kwArr.findFinIdx? fun q => decide (q.1 = w)) = none) :
    (∀ (i : ℕ) (hi : i < st.kwArr.size), st.kwArr[i].1 ≠ w) ∧
      cSt.entries w = cSt₀.entries w := by
  have hne : ∀ (i : ℕ) (hi : i < st.kwArr.size), st.kwArr[i].1 ≠ w := fun i hi h =>
    (Array.findFinIdx?_eq_none_iff.mp hf) st.kwArr[i] (Array.getElem_mem hi) (decide_eq_true h)
  exact ⟨hne, hinv.entries_miss w hne⟩

private lemma counterEvalInv_push {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] {codec : PayloadCodec Id Mask}
    {cSt₀ cSt cSt' : CounterIdealClientState W Tag Mask} {st : CounterStepState W Id Tag Mask}
    {w : W} {initToks revAdded : List (CounterToken Tag Mask)} {cached : Option (Finset Id)}
    (hinv : CounterEvalInv codec cSt₀ cSt st)
    (hne : ∀ (i : ℕ) (hi : i < st.kwArr.size), st.kwArr[i].1 ≠ w)
    (hother : ∀ w', w' ≠ w → cSt'.entries w' = cSt.entries w')
    (hent : cSt'.entries w = initToks ++ revAdded.reverse)
    (hadded : ∀ t ∈ revAdded, t.tag ∈ st.seenTags.toList)
    (hcache : ∀ d, cached = some d →
      d = evalCounterSearch codec st.table (initToks ++ revAdded.reverse)) :
    CounterEvalInv codec cSt₀ cSt'
      ⟨st.table, pushTokenTags st.seenTags initToks,
        st.kwArr.push (w, ⟨initToks, revAdded, cached⟩)⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    simp only [Array.size_push] at hi hj
    by_cases hil : i < st.kwArr.size <;> by_cases hjl : j < st.kwArr.size
    · exact hinv.nodup i j hil hjl (by
        simpa [Array.getElem_push_lt hil, Array.getElem_push_lt hjl] using hij)
    · exact absurd (by simpa [Array.getElem_push_lt hil, show j = st.kwArr.size by omega] using hij)
        (hne i hil)
    · exact absurd (by
        simpa [Array.getElem_push_lt hjl, show i = st.kwArr.size by omega] using hij.symm)
        (hne j hjl)
    · omega
  · intro i hi
    simp only [Array.size_push] at hi
    by_cases hil : i < st.kwArr.size
    · simpa [Array.getElem_push_lt hil, hother _ (hne i hil)] using hinv.entries_hit i hil
    · simpa [show i = st.kwArr.size by omega, CounterKwState.allTokens] using hent
  · intro w' hw'
    have hwne : w' ≠ w := fun hw => by
      have hlast := hw' st.kwArr.size (by simp)
      simp [hw] at hlast
    rw [hother w' hwne]
    exact hinv.entries_miss w' fun i hi => by
      simpa [Array.getElem_push_lt hi] using
        hw' i (by simpa [Array.size_push] using Nat.lt_succ_of_lt hi)
  · intro i hi t ht
    simp only [Array.size_push] at hi
    by_cases hil : i < st.kwArr.size
    · exact (mem_pushTokenTags _ _ _).mpr
        (Or.inl (hinv.seen_kw i hil t (by simpa [Array.getElem_push_lt hil] using ht)))
    · simp only [show i = st.kwArr.size by omega, Array.getElem_push_eq,
        CounterKwState.allTokens, List.mem_append, List.mem_reverse] at ht
      exact ht.elim (fun h => (mem_pushTokenTags _ _ _).mpr (Or.inr ⟨t, h, rfl⟩))
        fun h => (mem_pushTokenTags _ _ _).mpr (Or.inl (hadded t h))
  · intro i hi d hd
    simp only [Array.size_push] at hi
    by_cases hil : i < st.kwArr.size
    · simpa [Array.getElem_push_lt hil] using
        hinv.cache_ok i hil d (by simpa [Array.getElem_push_lt hil] using hd)
    · simpa [show i = st.kwArr.size by omega, CounterKwState.allTokens] using
        hcache d (by simpa [show i = st.kwArr.size by omega] using hd)

private lemma counterSearchStep_spec {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    {cSt₀ cSt : CounterIdealClientState W Tag Mask} {st : CounterStepState W Id Tag Mask}
    (hinv : CounterEvalInv codec cSt₀ cSt st) (w : W) :
    (counterSearchStep codec cSt₀ st w).1 = evalCounterSearch codec st.table (cSt.entries w) ∧
    (counterSearchStep codec cSt₀ st w).2.table = st.table ∧
    CounterEvalInv codec cSt₀ cSt (counterSearchStep codec cSt₀ st w).2 := by
  simp only [counterSearchStep]
  cases hf : st.kwArr.findFinIdx? fun q => decide (q.1 = w) with
  | some idx =>
    dsimp only
    obtain ⟨hidx, hent⟩ := hinv.findFinIdx?_some hf
    cases hc : st.kwArr[idx.val].2.cachedDocs with
    | some d => exact ⟨by rw [hent, hinv.cache_ok idx.val idx.isLt d hc], rfl, hinv⟩
    | none =>
      dsimp only
      refine ⟨by rw [hent], rfl, counterEvalInv_set hinv hidx (fun _ _ => rfl) hent
        (hinv.seen_kw idx.val idx.isLt) fun d hd => (Option.some.inj hd).symm⟩
  | none =>
    dsimp only
    obtain ⟨hne, hent⟩ := hinv.findFinIdx?_none hf
    refine ⟨by rw [hent], rfl, counterEvalInv_push hinv hne (fun _ _ => rfl)
      (by simp [hent]) (by simp) fun d hd => by simp_all⟩

private lemma counterEvalInv_preUpdate {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    {cSt₀ cSt : CounterIdealClientState W Tag Mask} {st : CounterStepState W Id Tag Mask}
    (hinv : CounterEvalInv codec cSt₀ cSt st) (kind : UpdateKind) (ind : Id) (p : Tag × Mask) :
    let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
    let collided := st.seenTags.any fun t => decide (t = p.1)
    let seenTags₁ := if collided then st.seenTags else st.seenTags.push p.1
    let kwArr₁ :=
      if collided then st.kwArr.map fun q => (q.1, { q.2 with cachedDocs := none })
      else st.kwArr
    p.1 ∈ seenTags₁.toList ∧
      CounterEvalInv codec cSt₀ cSt ⟨entry :: st.table, seenTags₁, kwArr₁⟩ := by
  dsimp only
  by_cases hcol : (st.seenTags.any fun t => decide (t = p.1)) = true
  · obtain ⟨k, hk, htk⟩ := Array.any_eq_true.mp hcol
    simp only [hcol, ↓reduceIte]
    refine ⟨(of_decide_eq_true htk) ▸ Array.getElem_mem_toList hk,
      ⟨fun i j hi hj hij => by
          simpa using hinv.nodup i j (by simpa using hi) (by simpa using hj) (by simpa using hij),
        fun i hi => by
          simpa [CounterKwState.allTokens] using hinv.entries_hit i (by simpa using hi),
        fun w' hw' => hinv.entries_miss w' fun i hi => by
          have h0 := hw' i (by simpa using hi)
          simpa using h0,
        fun i hi t ht => hinv.seen_kw i (by simpa using hi) t
          (by simpa [CounterKwState.allTokens] using ht),
        fun _ _ _ hd => by simp at hd⟩⟩
  · have hcolF : (st.seenTags.any fun t => decide (t = p.1)) = false := Bool.eq_false_iff.mpr hcol
    have hpNotMem : p.1 ∉ st.seenTags.toList := fun hm => by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm
      exact hcol (Array.any_eq_true.mpr ⟨k, by simpa using hk, decide_eq_true (by simpa using heq)⟩)
    simp only [hcolF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, ⟨hinv.nodup, hinv.entries_hit, hinv.entries_miss,
      fun i hi t ht => by simp [hinv.seen_kw i hi t ht], fun i hi d hd => ?_⟩⟩
    rw [evalCounterSearch, evalCounterSearch_of_nodup codec st.table _ ∅
      ⟨p.1, p.2 + codec.encode kind ind⟩ fun t ht heq =>
        hpNotMem (by simpa [heq] using hinv.seen_kw i hi t ht)]
    exact hinv.cache_ok i hi d hd

private lemma counterUpdateArr_spec {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    {cSt₀ cSt : CounterIdealClientState W Tag Mask} {st₁ : CounterStepState W Id Tag Mask}
    {table : List (CounterEntry Tag Mask)} (kind : UpdateKind) (w : W) (ind : Id) (p : Tag × Mask)
    (htab : st₁.table = ⟨p.1, p.2 + codec.encode kind ind⟩ :: table)
    (hpMem : p.1 ∈ st₁.seenTags.toList)
    (hpre : CounterEvalInv codec cSt₀ cSt st₁) :
    let st' := counterUpdateArr cSt₀ st₁ kind w ind p
    st'.table = ⟨p.1, p.2 + codec.encode kind ind⟩ :: table ∧
    CounterEvalInv codec cSt₀ ⟨Function.update cSt.entries w (cSt.entries w ++ [⟨p.1, p.2⟩])⟩
      st' := by
  set tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
  dsimp only [counterUpdateArr]
  cases hf : st₁.kwArr.findFinIdx? fun q => decide (q.1 = w) with
  | some idx =>
    dsimp only
    obtain ⟨hidx, hent⟩ := hpre.findFinIdx?_some hf
    refine ⟨htab, counterEvalInv_set hpre hidx (fun _ hne => Function.update_of_ne hne _ _)
      (by simp [CounterKwState.allTokens, hent, tok]) (fun t ht => ?_) (fun d hd => ?_)⟩
    · simp only [CounterKwState.allTokens, List.reverse_cons, ← List.append_assoc,
        List.mem_append, List.mem_singleton] at ht
      exact ht.elim (fun h => hpre.seen_kw idx.val idx.isLt t (List.mem_append.mpr h))
        (· ▸ hpMem)
    · rcases Option.map_eq_some_iff.mp hd with ⟨d₀, hd₀, rfl⟩
      simp only [CounterKwState.allTokens, List.reverse_cons, ← List.append_assoc,
        evalCounterSearch, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [← List.foldl_append]
      change applyUpdateDoc kind ind d₀ = applyCounterToken codec st₁.table
        (evalCounterSearch codec st₁.table st₁.kwArr[idx.val].2.allTokens) tok
      rw [← hpre.cache_ok idx.val idx.isLt d₀ hd₀, htab, applyCounterToken_head]
  | none =>
    dsimp only
    obtain ⟨hne, hent⟩ := hpre.findFinIdx?_none hf
    refine ⟨htab, counterEvalInv_push hpre hne (fun _ h => Function.update_of_ne h _ _)
      (by simp [hent, tok]) (by simpa [tok] using hpMem) fun d hd => ?_⟩
    split_ifs at hd with hemp
    rw [← Option.some.inj hd]
    simp [List.isEmpty_iff.mp hemp, evalCounterSearch, htab, applyCounterToken_head]

private lemma counterDetEvalGo_eq {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    {total : ℕ} (draws : Fin total → Tag × Mask) (cSt₀ : CounterIdealClientState W Tag Mask)
    (ops : List (SSEOp W Id)) (idx : ℕ) (hidx : idx + numUpdates ops = total)
    (cSt : CounterIdealClientState W Tag Mask) (st : CounterStepState W Id Tag Mask)
    (acc : List (Option (Finset Id))) (hinv : CounterEvalInv codec cSt₀ cSt st) :
    counterDetEvalGo codec draws cSt₀ ops idx hidx st acc =
      acc.reverse ++ counterDetEval codec ops
        (fun i => draws ⟨idx + i.val, by omega⟩) cSt ⟨st.table⟩ := by
  induction ops generalizing idx cSt st acc with
  | nil => simp [counterDetEvalGo, counterDetEval]
  | cons op rest ih =>
    cases op with
    | search w =>
      obtain ⟨hres, htab, hinv'⟩ := counterSearchStep_spec codec hinv w
      simp only [counterDetEvalGo, counterDetEval, hres]
      rw [ih idx hidx cSt (counterSearchStep codec cSt₀ st w).2 _ hinv', htab]
      simp [List.append_assoc]
    | update kind w ind =>
      simp only [numUpdates] at hidx
      obtain ⟨hpMem, hpre⟩ := counterEvalInv_preUpdate codec hinv kind ind (draws ⟨idx, by omega⟩)
      obtain ⟨htab, hinv'⟩ :=
        counterUpdateArr_spec codec kind w ind (draws ⟨idx, by omega⟩) rfl hpMem hpre
      simp only [counterDetEvalGo, counterUpdateStep, counterDetEval]
      rw [ih (idx + 1) (by omega) _ _ (none :: acc) hinv', htab]
      have hshift : (fun i : Fin (numUpdates rest) => draws ⟨idx + 1 + i.val, by omega⟩) =
          (fun i : Fin (numUpdates rest) => draws ⟨idx + i.succ.val, by omega⟩) :=
        funext fun i => congrArg draws
          (Fin.ext ((Nat.add_right_comm idx 1 i.val).trans (Nat.add_assoc idx i.val 1)))
      simp [hshift, List.append_assoc]

/-- Tail-recursive incremental implementation of `counterDetEval` eliminating `entries ++ [tok]`
list snocs, chained `draws` closures, and repeated full-table search scans on collision-free
prefixes. -/
def counterDetEvalImpl {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask)
    (ops : List (SSEOp W Id)) (draws : Fin (numUpdates ops) → Tag × Mask)
    (cSt : CounterIdealClientState W Tag Mask) (sSt : CounterServerState Tag Mask) :
    List (Option (Finset Id)) :=
  counterDetEvalGo codec draws cSt ops 0 (Nat.zero_add _) ⟨sSt.table, #[], #[]⟩ []

/-- Compiler replacement for `counterDetEval` using `counterDetEvalImpl`. -/
@[csimp] theorem counterDetEval_eq_counterDetEvalImpl :
    @counterDetEval = @counterDetEvalImpl := by
  funext W Id Tag Mask _ _ _ _ codec ops draws cSt sSt
  have hinv : CounterEvalInv codec cSt cSt ⟨sSt.table, #[], #[]⟩ :=
    ⟨fun _ _ hi => by simp at hi, fun _ hi => by simp at hi, fun _ _ => rfl,
      fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  simpa [counterDetEvalImpl] using
    (counterDetEvalGo_eq codec draws cSt ops 0 (Nat.zero_add _) cSt ⟨sSt.table, #[], #[]⟩ []
      hinv).symm

/-- **Deterministic collision-free correctness**: whenever the update tags drawn for `ops` are
pairwise distinct and disjoint from all tags already in `sSt.table`, `counterDetEval` returns the
exact plaintext database results `db.evalResults ops`. -/
theorem counterDetEval_eq_evalResults_of_inj {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (ops : List (SSEOp W Id))
    (draws : Fin (numUpdates ops) → Tag × Mask)
    (db : Database W Id) (cSt : CounterIdealClientState W Tag Mask)
    (sSt : CounterServerState Tag Mask)
    (hdb : ∀ w, evalCounterSearch codec sSt.table (cSt.entries w) = db.docs w)
    (hseen : ∀ w, ∀ tok ∈ cSt.entries w, ∃ e ∈ sSt.table, e.tag = tok.tag)
    (hfresh : ∀ i : Fin (numUpdates ops), ∀ e ∈ sSt.table, e.tag ≠ (draws i).1)
    (hinj : Function.Injective (fun i => (draws i).1)) :
    counterDetEval codec ops draws cSt sSt = db.evalResults ops := by
  induction ops generalizing db cSt sSt with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | search w =>
      simp only [counterDetEval, Database.evalResults_cons_search, hdb w]
      exact congrArg _ (ih draws db cSt sSt hdb hseen hfresh hinj)
    | update kind w ind =>
      dsimp only [numUpdates] at draws hfresh hinj ⊢
      simp only [counterDetEval, Database.evalResults_cons_update]
      congr 1
      let p := draws ⟨0, Nat.succ_pos _⟩
      let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
      let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
      have hne_table : ∀ e ∈ sSt.table, e.tag ≠ entry.tag :=
        fun e he => hfresh ⟨0, Nat.succ_pos _⟩ e he
      have hne_tok : ∀ w', ∀ t ∈ cSt.entries w', t.tag ≠ entry.tag := fun w' t ht => by
        obtain ⟨e, he, hte⟩ := hseen w' t ht
        rw [← hte]
        exact hne_table e he
      refine ih (fun i => draws i.succ) (db.applyOp (.update kind w ind)) _ _ ?_ ?_ ?_ ?_
      · intro w'
        have hprev :
            evalCounterSearch codec (entry :: sSt.table) (cSt.entries w') = db.docs w' := by
          rw [evalCounterSearch, evalCounterSearch_of_nodup codec sSt.table _ ∅ entry (hne_tok w')]
          exact hdb w'
        by_cases hw : w' = w
        · subst hw
          simp only [Function.update_self, evalCounterSearch, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          change applyCounterToken codec (entry :: sSt.table)
            (evalCounterSearch codec (entry :: sSt.table) (cSt.entries w')) tok = _
          rw [hprev]
          cases kind <;> simp [applyCounterToken, entry, tok, codec.decode_encode]
        · simp only [Function.update_of_ne hw]
          change evalCounterSearch codec (entry :: sSt.table) (cSt.entries w') = _
          rw [hprev]
          cases kind <;> simp [hw]
      · intro w' t ht
        by_cases hw : w' = w
        · subst hw
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · obtain ⟨e, he, hte⟩ := hseen w' t ht
            exact ⟨e, List.mem_cons_of_mem _ he, hte⟩
          · exact ⟨entry, List.mem_cons_self, rfl⟩
        · simp only [Function.update_of_ne hw] at ht
          obtain ⟨e, he, hte⟩ := hseen w' t ht
          exact ⟨e, List.mem_cons_of_mem _ he, hte⟩
      · intro i e he
        rcases List.mem_cons.mp he with rfl | he
        · intro heq
          exact Fin.succ_ne_zero i (hinj heq.symm)
        · exact hfresh i.succ e he
      · intro i j hij
        exact Fin.succ_injective _ (hinj hij)

/-- `counterIdealSSE.evalOps` has the exact same output distribution as running `counterDetEval`
over `numUpdates ops` independent uniform `(Tag × Mask)` draws. -/
theorem counterIdealSSE_evalOps_eq_counterDetEval {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (ops : List (SSEOp W Id)) (cSt : CounterIdealClientState W Tag Mask)
    (sSt : CounterServerState Tag Mask) :
    (counterIdealSSE codec).evalOps cSt sSt ops =
      (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).map fun draws =>
        counterDetEval codec ops draws cSt sSt := by
  induction ops generalizing cSt sSt with
  | nil =>
    exact (PMF.map_const _ _).symm
  | cons op rest ih =>
    cases op with
    | search w =>
      simp only [DynamicSSEScheme.evalOps]
      have hstep : (counterIdealSSE codec).search cSt sSt w =
          PMF.pure ⟨evalCounterSearch codec sSt.table (cSt.entries w), cSt, sSt, cSt.entries w⟩ :=
        rfl
      rw [hstep, PMF.pure_bind, ih, PMF.map_comp]
      rfl
    | update kind w ind =>
      simp only [DynamicSSEScheme.evalOps]
      have hstep : (counterIdealSSE codec).update cSt sSt kind w ind =
          (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
            ⟨⟨Function.update cSt.entries w (cSt.entries w ++ [⟨p.1, p.2⟩])⟩,
              ⟨⟨p.1, p.2 + codec.encode kind ind⟩ :: sSt.table⟩,
              some ⟨p.1, p.2 + codec.encode kind ind⟩⟩ := rfl
      rw [hstep, PMF.bind_map]
      have hright :
          (PMF.uniformOfFintype (Fin (numUpdates (.update kind w ind :: rest)) → Tag × Mask)).map
              (fun draws => counterDetEval codec (.update kind w ind :: rest) draws cSt sSt) =
            (PMF.uniformOfFintype (Fin (numUpdates rest + 1) → Tag × Mask)).map
              (fun draws =>
                let p := draws 0
                none :: counterDetEval codec rest (fun i => draws i.succ)
                  ⟨Function.update cSt.entries w (cSt.entries w ++ [⟨p.1, p.2⟩])⟩
                  ⟨⟨p.1, p.2 + codec.encode kind ind⟩ :: sSt.table⟩) := rfl
      rw [hright, Probability.PMF.uniformOfFintype_fin_succ, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun p => ?_)
      dsimp only [Function.comp_def]
      rw [ih, PMF.map_comp, PMF.map_comp]
      rfl

private lemma numUpdates_map_add_append {W Id : Type} (l : List (W × Id))
    (ops : List (SSEOp W Id)) :
    numUpdates ((l.map fun p => SSEOp.add p.1 p.2) ++ ops) = l.length + numUpdates ops := by
  induction l with
  | nil => simp
  | cons p rest ih => simp [ih]; omega

private lemma evalDatabase_map_add {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (l : List (W × Id)) :
    (db.evalDatabase (l.map fun p => SSEOp.add p.1 p.2)).entries = db.entries ∪ l.toFinset := by
  induction l generalizing db with
  | nil => simp
  | cons p rest ih =>
    ext x
    simp [Database.applyOp, ih]

private lemma evalDatabase_initOps {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) :
    Database.empty.evalDatabase (db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) = db₀ := by
  ext x
  simp [evalDatabase_map_add, Database.empty]

private lemma evalResults_map_add_append {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db : Database W Id) (l : List (W × Id)) (ops : List (SSEOp W Id)) :
    db.evalResults ((l.map fun p => SSEOp.add p.1 p.2) ++ ops) =
      List.replicate l.length none ++
        (db.evalDatabase (l.map fun p => SSEOp.add p.1 p.2)).evalResults ops := by
  induction l generalizing db with
  | nil => simp
  | cons p rest ih => simp [List.replicate_succ, ih]

private lemma counterIdealSSE_init_bind_evalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (l : List (W × Id)) (ops : List (SSEOp W Id))
    (cSt : CounterIdealClientState W Tag Mask) (sSt : CounterServerState Tag Mask)
    (setupView : List (CounterEntry Tag Mask)) :
    (l.foldlM (counterIdealInitStep codec) ⟨cSt, sSt, setupView⟩).bind (fun init =>
        (counterIdealSSE codec).evalOps init.clientState init.serverState ops) =
    ((counterIdealSSE codec).evalOps cSt sSt ((l.map fun p => SSEOp.add p.1 p.2) ++ ops)).map
      (List.drop l.length) := by
  induction l generalizing cSt sSt setupView with
  | nil =>
    have hdrop : (List.drop 0 : List (Option (Finset Id)) → List (Option (Finset Id))) = id :=
      funext fun _ => List.drop_zero
    change (PMF.pure _).bind _ = _
    simp [PMF.pure_bind, hdrop, PMF.map_id]
  | cons p rest ih =>
    simp only [List.foldlM_cons, List.map_cons, List.cons_append, List.length_cons,
      DynamicSSEScheme.evalOps, counterIdealInitStep]
    have hupd : (counterIdealSSE codec).update cSt sSt .add p.1 p.2 =
        (PMF.uniformOfFintype (Tag × Mask)).map fun q =>
          ⟨⟨Function.update cSt.entries p.1 (cSt.entries p.1 ++ [⟨q.1, q.2⟩])⟩,
            ⟨⟨q.1, q.2 + codec.encode .add p.2⟩ :: sSt.table⟩,
            some ⟨q.1, q.2 + codec.encode .add p.2⟩⟩ := rfl
    rw [hupd]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun q => ?_)
    rw [ih]
    rfl

private lemma counterIdealSSE_runResults_eq_evalOps_drop {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) :
    (counterIdealSSE (Tag := Tag) codec).runResults db₀ ops =
      ((counterIdealSSE (Tag := Tag) codec).evalOps ⟨fun _ => []⟩ ⟨[]⟩
        ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ ops)).map
        (List.drop db₀.size) := by
  have hlen : db₀.entries.toList.length = db₀.size := Finset.length_toList _
  simpa only [DynamicSSEScheme.runResults, counterIdealSSE, hlen] using
    counterIdealSSE_init_bind_evalOps codec db₀.entries.toList ops ⟨fun _ => []⟩ ⟨[]⟩ []

/-- **Probabilistic correctness bound for `counterIdealSSE`**: over any initial database `db₀` and
operation list `ops` with `u = numUpdates ops` updates, the probability that any search fails to
match the exact plaintext database `db₀.evalResults ops` is at most
`((db₀.size + u).choose 2 : ℝ) / Fintype.card Tag` (the exact tag-collision birthday bound across
all initial and dynamic entries). -/
theorem counterIdealSSE_correctness_failure_le {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) :
    Pr[((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops).map Bool.not] ≤
      ((db₀.size + numUpdates ops).choose 2 : ℝ) / Fintype.card Tag := by
  let fullOps := (db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ ops
  have hnum : numUpdates fullOps = db₀.size + numUpdates ops := by
    simp [fullOps, numUpdates_map_add_append, Database.size]
  have hmap :
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops).map Bool.not =
      (PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag × Mask)).map fun draws =>
        decide ((counterDetEval codec fullOps draws ⟨fun _ => []⟩ ⟨[]⟩).drop db₀.size ≠
          db₀.evalResults ops) := by
    simp only [DynamicSSEScheme.correctnessGame, counterIdealSSE_runResults_eq_evalOps_drop,
      counterIdealSSE_evalOps_eq_counterDetEval, PMF.map_comp]
    rfl
  rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hsub : (fun draws : Fin (numUpdates fullOps) → Tag × Mask =>
      decide ((counterDetEval codec fullOps draws ⟨fun _ => []⟩ ⟨[]⟩).drop db₀.size ≠
        db₀.evalResults ops)) ⁻¹' {true} ⊆
      (fun draws : Fin (numUpdates fullOps) → Tag × Mask => fun i => (draws i).1) ⁻¹'
        {f | ¬ Function.Injective f} := fun draws hdraws => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hdraws ⊢
    intro hinj
    have hdet := counterDetEval_eq_evalResults_of_inj codec fullOps draws Database.empty
      ⟨fun _ => []⟩ ⟨[]⟩ (fun w => by simp [evalCounterSearch])
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) hinj
    have hdrop : (Database.empty.evalResults fullOps).drop db₀.size = db₀.evalResults ops := by
      simp [fullOps, evalResults_map_add_append, evalDatabase_initOps, Database.size]
    exact hdraws (by rw [hdet, hdrop])
  have hfst : (PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag × Mask)).map
      (fun draws i => (draws i).1) = PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag) := by
    let e :=
      (Equiv.arrowProdEquivProdArrow (Fin (numUpdates fullOps)) (fun _ => Tag) (fun _ => Mask)).symm
    have hprod : (PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag × Mask)) =
        (PMF.uniformOfFintype ((Fin (numUpdates fullOps) → Tag) ×
          (Fin (numUpdates fullOps) → Mask))).map e := by relabel_uniform e
    rw [hprod, PMF.map_comp]
    exact Probability.PMF.uniformOfFintype_prod_map_fst
  have hle_enn :
      ((PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag × Mask)).toOuterMeasure
        ((fun draws => decide ((counterDetEval codec fullOps draws ⟨fun _ => []⟩ ⟨[]⟩).drop
          db₀.size ≠ db₀.evalResults ops)) ⁻¹' {true})) ≤
      (((db₀.size + numUpdates ops).choose 2 : ENNReal) / Fintype.card Tag) := by
    calc _ ≤ (PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag × Mask)).toOuterMeasure
          ((fun draws i => (draws i).1) ⁻¹' {f | ¬ Function.Injective f}) :=
        MeasureTheory.measure_mono hsub
      _ = (PMF.uniformOfFintype (Fin (numUpdates fullOps) → Tag)).toOuterMeasure
          {f | ¬ Function.Injective f} := by rw [← PMF.toOuterMeasure_map_apply, hfst]
      _ ≤ (((db₀.size + numUpdates ops).choose 2 : ENNReal) / Fintype.card Tag) := by
        simpa [Fintype.card_fin, hnum] using
          Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le
            (Fin (numUpdates fullOps)) Tag
  have hcard : (Fintype.card Tag : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at hle_enn
  exact hle_enn

/-- Exact correctness of `counterIdealSSE` whenever `db₀.size + numUpdates ops ≤ 1` (at most one
initial entry and update combined, so no tag collision is possible). -/
theorem counterIdealSSE_correct_of_size_add_numUpdates_le_one {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (db₀ : Database W Id) {ops : List (SSEOp W Id)} (hu : db₀.size + numUpdates ops ≤ 1) :
    Pr[(counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops] = 1 := by
  have hfail := counterIdealSSE_correctness_failure_le (Tag := Tag) codec db₀ ops
  have hch : (db₀.size + numUpdates ops).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hch, Nat.cast_zero, zero_div] at hfail
  have hfail0 :
      Pr[((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops).map Bool.not] = 0 :=
    le_antisymm hfail ENNReal.toReal_nonneg
  have hsum := congrArg (fun x : ℝ≥0 => (x : ℝ))
    (Game.succProbability_add_failProbability
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops))
  have hnot : (Game.failProbability
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops) : ℝ) = 0 := by
    rw [← Game.succProbability_not, Game.coe_succProbability]
    exact hfail0
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability] at hsum
  linarith

/-! ### PRF-Derived Counter SSE and Concrete Finite-PRF Reduction -/

/-- Client state for the PRF-based counter SSE holding only the secret PRF key and per-keyword
update counter (`O(|W|)` client storage, storing no document identifiers or past tags). -/
structure CounterPRFClientState (Key W : Type) where
  /-- Secret key for the pseudorandom function `F`. -/
  key : Key
  /-- Per-keyword update counter. -/
  ctr : W → ℕ

/-- **PRF-derived counter-based dynamic SSE (`counterPRFSSE`)**: stores only `(key, ctr)` at the
client (`O(|W|)` client storage), indexes `db₀` during `setup` and derives `(tag, mask) = F key
(w, c)` for the `c`-th entry on keyword `w` (`c < C`), failing closed without modifying state or
emitting any payload (`updateView = none`) once `ctr w ≥ C`, and sends all `min (ctr w) C` valid
PRF tokens (`O(a_w)` search tokens) on `search(w)` (inspired by [Bost2016]'s per-keyword counter
paradigm without Sophos's trapdoor-permutation compression). -/
@[expose] noncomputable def counterPRFSSE {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) :
    DynamicSSEScheme W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask)) where
  ClientState := CounterPRFClientState Key W
  ServerState := CounterServerState Tag Mask
  setup db₀ :=
    (PMF.uniformOfFintype Key).map fun key =>
      db₀.entries.toList.foldl
        (fun out p =>
          if h : out.clientState.ctr p.1 < C then
            let pair := F key (p.1, ⟨out.clientState.ctr p.1, h⟩)
            let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode .add p.2⟩
            { clientState :=
                ⟨key, Function.update out.clientState.ctr p.1 (out.clientState.ctr p.1 + 1)⟩
              serverState := ⟨entry :: out.serverState.table⟩
              setupView := entry :: out.setupView }
          else out)
        ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, []⟩
  update cSt sSt kind w ind :=
    if h : cSt.ctr w < C then
      let pair := F cSt.key (w, ⟨cSt.ctr w, h⟩)
      let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
      PMF.pure
        { clientState := ⟨cSt.key, Function.update cSt.ctr w (cSt.ctr w + 1)⟩
          serverState := ⟨entry :: sSt.table⟩
          updateView := some entry }
    else
      PMF.pure
        { clientState := cSt
          serverState := sSt
          updateView := none }
  search cSt sSt w :=
    let tokens := ((List.finRange C).take (cSt.ctr w)).map fun i =>
      let pair := F cSt.key (w, i)
      CounterToken.mk pair.1 pair.2
    PMF.pure
      { result := evalCounterSearch codec sSt.table tokens
        clientState := cSt
        serverState := sSt
        searchView := tokens }

/-- Adaptive oracle transcript runner for the PRF reduction: queries the PRF oracle once per
in-capacity update at `(w, (entries w).length)`, fails closed emitting `none` once `(entries
w).length ≥ C`, and caches the resulting tokens locally so searches issue zero queries. -/
@[expose] noncomputable def counterSSEPRFSteps {W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (setupView : List (CounterEntry Tag Mask)) :
    ℕ → (W → List (CounterToken Tag Mask)) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      ProbOracleComp (fun _ : W × Fin C => Tag × Mask)
        (SSETranscript (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
          (List (CounterToken Tag Mask)))
  | 0, _, views => pure ⟨setupView, views⟩
  | remaining + 1, entries, views =>
    match nextOp setupView views with
    | .update kind w ind =>
      if h : (entries w).length < C then do
        let pair ← ProbOracleComp.query (w, ⟨(entries w).length, h⟩)
        let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
        let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
        counterSSEPRFSteps codec C nextOp setupView remaining
          (Function.update entries w (entries w ++ [tok]))
          (views ++ [.update (some entry)])
      else
        counterSSEPRFSteps codec C nextOp setupView remaining entries
          (views ++ [.update none])
    | .search w =>
      counterSSEPRFSteps codec C nextOp setupView remaining entries
        (views ++ [.search (entries w)])

/-- Explicit finite-PRF distinguisher built from an adaptive SSE adversary `A`: indexes
`A.initDB` via the PRF oracle (failing closed on per-keyword overflow) and then runs
`counterSSEPRFSteps`. -/
@[expose] noncomputable def counterSSEPRFReduction {W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask))) :
    ProbOracleComp (fun _ : W × Fin C => Tag × Mask) Bool := do
  let init ← A.initDB.entries.toList.foldlM
    (fun (st : SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
        (List (CounterEntry Tag Mask))) (p : W × Id) =>
      if h : (st.clientState.entries p.1).length < C then do
        let pair ← ProbOracleComp.query (p.1, ⟨(st.clientState.entries p.1).length, h⟩)
        let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
        let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode .add p.2⟩
        pure
          { clientState := ⟨Function.update st.clientState.entries p.1
              (st.clientState.entries p.1 ++ [tok])⟩
            serverState := ⟨entry :: st.serverState.table⟩
            setupView := entry :: st.setupView }
      else
        pure st)
    ⟨⟨fun _ => []⟩, ⟨[]⟩, []⟩
  let tr ← counterSSEPRFSteps codec C A.nextOp init.setupView A.numSteps init.clientState.entries []
  ProbOracleComp.sample (A.distinguish tr)

private lemma isQueryBounded_counterSSEPRFSteps {W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (setupView : List (CounterEntry Tag Mask))
    (remaining : ℕ) (entries : W → List (CounterToken Tag Mask))
    (views : List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask)))) :
    (counterSSEPRFSteps codec C nextOp setupView remaining entries views).IsQueryBounded
      remaining := by
  induction remaining generalizing entries views with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ m ih =>
    dsimp only [counterSSEPRFSteps]
    cases nextOp setupView views with
    | search w =>
      dsimp only
      exact (ih entries _).mono (Nat.le_succ m)
    | update kind w ind =>
      dsimp only
      split_ifs with h
      · simpa only [Nat.add_comm 1 m] using
          (ProbOracleComp.IsQueryBounded.query (w, ⟨(entries w).length, h⟩)).bind fun _ => ih _ _
      · exact (ih entries _).mono (Nat.le_succ m)

private abbrev counterPRFInitStep {Key W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (out : SetupOut (CounterPRFClientState Key W) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask))) (p : W × Id) :
    SetupOut (CounterPRFClientState Key W) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask)) :=
  if h : out.clientState.ctr p.1 < C then
    let pair := F key (p.1, ⟨out.clientState.ctr p.1, h⟩)
    let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode .add p.2⟩
    { clientState :=
        ⟨key, Function.update out.clientState.ctr p.1 (out.clientState.ctr p.1 + 1)⟩
      serverState := ⟨entry :: out.serverState.table⟩
      setupView := entry :: out.setupView }
  else out

private abbrev counterSSEPRFInitStep {W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (st : SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask))) (p : W × Id) :
    ProbOracleComp (fun _ : W × Fin C => Tag × Mask)
      (SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
        (List (CounterEntry Tag Mask))) :=
  if h : (st.clientState.entries p.1).length < C then do
    let pair ← ProbOracleComp.query (p.1, (⟨(st.clientState.entries p.1).length, h⟩ : Fin C))
    let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
    let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode .add p.2⟩
    pure
      { clientState := ⟨Function.update st.clientState.entries p.1
          (st.clientState.entries p.1 ++ [tok])⟩
        serverState := ⟨entry :: st.serverState.table⟩
        setupView := entry :: st.setupView }
  else
    pure st

private lemma isQueryBounded_counterSSEPRFInit {W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (l : List (W × Id))
    (st : SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask))) :
    (l.foldlM (counterSSEPRFInitStep codec C) st).IsQueryBounded l.length := by
  induction l generalizing st with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons p rest ih =>
    simp only [List.foldlM_cons, List.length_cons, counterSSEPRFInitStep]
    split_ifs with h
    · simpa only [Nat.add_zero, Nat.add_comm 1 rest.length] using
        ((ProbOracleComp.IsQueryBounded.query
          (p.1, (⟨(st.clientState.entries p.1).length, h⟩ : Fin C))).bind
          fun _ => OracleComp.IsCostBounded.pure _ 0).bind fun st' => ih st'
    · exact ((OracleComp.IsCostBounded.pure st 0).bind fun st' => ih st').mono (by omega)

/-- `counterSSEPRFReduction` makes at most `A.initDB.size + A.numSteps` PRF oracle queries on every
execution path (at most one query per initial database entry and per SSE update, and zero queries
per search). -/
theorem isQueryBounded_counterSSEPRFReduction {W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask))) :
    (counterSSEPRFReduction codec C A).IsQueryBounded (A.initDB.size + A.numSteps) := by
  have hlen : A.initDB.entries.toList.length = A.initDB.size := Finset.length_toList _
  simpa only [counterSSEPRFReduction, hlen, Nat.add_zero] using
    (isQueryBounded_counterSSEPRFInit codec C A.initDB.entries.toList
      ⟨⟨fun _ => []⟩, ⟨[]⟩, []⟩).bind fun init =>
      (isQueryBounded_counterSSEPRFSteps codec C A.nextOp init.setupView A.numSteps
        init.clientState.entries []).bind fun tr =>
          ProbOracleComp.isCostBounded_sample (fun _ => 1) (A.distinguish tr)

private lemma length_entries_of_inv {Key W Tag Mask : Type}
    (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    {ctr : W → ℕ} {entries : W → List (CounterToken Tag Mask)}
    (hinv : ∀ w, entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2) (w : W) :
    (entries w).length = min (ctr w) C := by
  rw [hinv w]
  simp

private lemma counterPRFSSE_search_eq {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) (w : W)
    (hw : entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2) :
    (counterPRFSSE codec C F).search ⟨key, ctr⟩ sSt w =
      PMF.pure ⟨evalCounterSearch codec sSt.table (entries w), ⟨key, ctr⟩, sSt, entries w⟩ := by
  simp only [counterPRFSSE, hw]

private lemma counterPRF_entries_inv_update {Key W Tag Mask : Type}
    [DecidableEq W] (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    {ctr : W → ℕ} {entries : W → List (CounterToken Tag Mask)}
    (hinv : ∀ w, entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2)
    {w : W} (h : ctr w < C) :
    ∀ w', Function.update entries w (entries w ++ [
        let pair := F key (w, ⟨ctr w, h⟩)
        CounterToken.mk pair.1 pair.2]) w' =
      ((List.finRange C).take (Function.update ctr w (ctr w + 1) w')).map fun i =>
        let pair := F key (w', i)
        CounterToken.mk pair.1 pair.2 := fun w' => by
  by_cases hw : w' = w
  · subst hw
    simp [Function.update, hinv w', List.take_add_one, h]
  · simp [Function.update, hw, hinv w']

private lemma eval_run_counterSSEPRFSteps {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (setupView : List (CounterEntry Tag Mask))
    (remaining : ℕ) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask)
    (views : List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))))
    (hinv : ∀ w, entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2) :
    ProbComp.eval ((counterSSEPRFSteps codec C nextOp setupView remaining entries views).run
      fun x => pure (F key x)) =
      sseRealSteps (counterPRFSSE codec C F) nextOp setupView remaining ⟨key, ctr⟩ sSt views := by
  induction remaining generalizing ctr entries sSt views with
  | zero => simp [counterSSEPRFSteps, sseRealSteps, ProbOracleComp.run_pure, ProbComp.eval_pure]
  | succ m ih =>
    dsimp only [counterSSEPRFSteps, sseRealSteps]
    cases nextOp setupView views with
    | search w =>
      dsimp only
      rw [counterPRFSSE_search_eq codec C F key ctr entries sSt w (hinv w), PMF.pure_bind]
      exact ih ctr entries sSt _ hinv
    | update kind w ind =>
      dsimp only [counterPRFSSE]
      have hlen := length_entries_of_inv C F key hinv w
      by_cases h : ctr w < C
      · have h' : (entries w).length < C := by omega
        have hfin : (⟨(entries w).length, h'⟩ : Fin C) = ⟨ctr w, h⟩ := Fin.ext (by dsimp; omega)
        simp only [h, h', ↓reduceDIte, hfin, ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact ih _ _ _ _ (counterPRF_entries_inv_update C F key hinv h)
      · have h' : ¬ (entries w).length < C := by omega
        simp only [h, h', ↓reduceDIte, PMF.pure_bind]
        exact ih ctr entries sSt _ hinv

private lemma counterPRFInit_key_eq {Key W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (l : List (W × Id))
    (init : SetupOut (CounterPRFClientState Key W) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask)))
    (hk : init.clientState.key = key) :
    (l.foldl (counterPRFInitStep codec C F key) init).clientState.key = key := by
  induction l generalizing init with
  | nil => exact hk
  | cons p rest ih =>
    simp only [List.foldl_cons, counterPRFInitStep]
    split_ifs
    · exact ih _ rfl
    · exact ih _ hk

private lemma eval_run_counterSSEPRFInit {Key W Id Tag Mask : Type}
    [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (l : List (W × Id))
    (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) (setupView : List (CounterEntry Tag Mask))
    (hinv : ∀ w, entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2) :
    let init := l.foldl (counterPRFInitStep codec C F key) ⟨⟨key, ctr⟩, sSt, setupView⟩
    ProbComp.eval ((l.foldlM (counterSSEPRFInitStep codec C)
        ⟨⟨entries⟩, sSt, setupView⟩).run fun x => pure (F key x)) =
      PMF.pure
        ⟨⟨fun w => ((List.finRange C).take (init.clientState.ctr w)).map fun i =>
            let pair := F key (w, i)
            CounterToken.mk pair.1 pair.2⟩,
          init.serverState, init.setupView⟩ := by
  induction l generalizing ctr entries sSt setupView with
  | nil => simp [funext hinv, ProbOracleComp.run_pure, ProbComp.eval_pure]
  | cons p rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons, counterPRFInitStep, counterSSEPRFInitStep]
    have hlen := length_entries_of_inv C F key hinv p.1
    by_cases h : ctr p.1 < C
    · have h' : (entries p.1).length < C := by omega
      have hfin : (⟨(entries p.1).length, h'⟩ : Fin C) = ⟨ctr p.1, h⟩ := Fin.ext (by dsimp; omega)
      simp only [h, h', ↓reduceDIte, hfin, ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      exact ih _ _ _ _ (counterPRF_entries_inv_update C F key hinv h)
    · have h' : ¬ (entries p.1).length < C := by omega
      simp only [h, h', ↓reduceDIte, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      exact ih ctr entries sSt setupView hinv

/-- **Exact real-world PRF law**: running `PRF.realExperiment F` on `counterSSEPRFReduction` has
the exact same distribution as `sseRealGame (counterPRFSSE codec C F) A` for every adaptive
adversary `A` (including arbitrary initial databases and overflowing query budgets). -/
theorem eval_prfRealExperiment_counterSSEPRFReduction {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask))) :
    ProbComp.eval (PRF.realExperiment F (counterSSEPRFReduction codec C A)) =
      sseRealGame (counterPRFSSE codec C F) A := by
  have hsetup : (counterPRFSSE codec C F).setup A.initDB =
      (PMF.uniformOfFintype Key).map
        (fun key => (A.initDB.entries.toList.foldl (counterPRFInitStep codec C F key)
          ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, []⟩ : SetupOut (counterPRFSSE codec C F).ClientState
            (counterPRFSSE codec C F).ServerState (List (CounterEntry Tag Mask)))) := rfl
  simp only [PRF.realExperiment, counterSSEPRFReduction, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, sseRealGame, sseRealTranscript, hsetup,
    pmf_norm]
  refine congrArg (PMF.bind _) (funext fun key => ?_)
  rw [eval_run_counterSSEPRFInit codec C F key A.initDB.entries.toList (fun _ => 0) (fun _ => [])
    ⟨[]⟩ [] fun _ => rfl, PMF.pure_bind]
  have hkey := counterPRFInit_key_eq codec C F key A.initDB.entries.toList
    ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, []⟩ rfl
  set init := A.initDB.entries.toList.foldl (counterPRFInitStep codec C F key)
    ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, []⟩
  have hcs : (⟨key, init.clientState.ctr⟩ : CounterPRFClientState Key W) = init.clientState := by
    cases hc : init.clientState with
    | mk k c =>
      rw [hc] at hkey
      exact congrArg (fun k' => CounterPRFClientState.mk k' c) hkey.symm
  have hsteps := eval_run_counterSSEPRFSteps codec C F key A.nextOp init.setupView A.numSteps
    init.clientState.ctr _ init.serverState [] fun _ => rfl
  rw [hcs] at hsteps
  exact congrArg (fun m => m.bind fun tr => ProbComp.eval (A.distinguish tr)) hsteps

private lemma cache_lookup_none_of_lt_len {W Val Tag Mask : Type} [DecidableEq W] {C : ℕ}
    {entries : W → List (CounterToken Tag Mask)} {cache : List ((W × Fin C) × Val)}
    (hcache : ∀ p ∈ cache, p.1.2.val < (entries p.1.1).length) {w : W}
    (hlt : (entries w).length < C) :
    cache.lookup (w, ⟨(entries w).length, hlt⟩) = none :=
  List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun heq => by
    have hlt' := hcache p hp
    rw [← heq] at hlt'
    dsimp only at hlt'
    omega

private lemma len_cap_update {W Tag Mask : Type} [DecidableEq W] {C rem : ℕ}
    {entries : W → List (CounterToken Tag Mask)}
    (hcap : ∀ w, (entries w).length + (rem + 1) ≤ C) (w : W) (tok : CounterToken Tag Mask) :
    ∀ w', (Function.update entries w (entries w ++ [tok]) w').length + rem ≤ C := fun w' => by
  have hcw := hcap w'
  by_cases hw : w' = w
  · subst hw
    simp only [Function.update_self, List.length_append, List.length_singleton]
    omega
  · simp only [Function.update_of_ne hw]
    omega

private lemma cache_inv_cons_update {W Val Tag Mask : Type} [DecidableEq W] {C : ℕ}
    {entries : W → List (CounterToken Tag Mask)} {cache : List ((W × Fin C) × Val)}
    (hcache : ∀ p ∈ cache, p.1.2.val < (entries p.1.1).length) {w : W}
    (hlt : (entries w).length < C) (tok : CounterToken Tag Mask) (v : Val) :
    ∀ p ∈ (((w, ⟨(entries w).length, hlt⟩), v) :: cache),
      p.1.2.val < (Function.update entries w (entries w ++ [tok]) p.1.1).length := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · simp [Function.update]
  · have hlt' := hcache p hp
    by_cases hw : p.1.1 = w
    · rw [hw, Function.update_self, List.length_append, List.length_singleton]
      rw [hw] at hlt'
      omega
    · simp [Function.update, hw, hlt']

private lemma runWith_memoize_counterSSEPRFSteps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (setupView : List (CounterEntry Tag Mask))
    (remaining : ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask)
    (views : List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))))
    (cache : List ((W × Fin C) × (Tag × Mask)))
    (hcap : ∀ w, (entries w).length + remaining ≤ C)
    (hcache : ∀ p ∈ cache, p.1.2.val < (entries p.1.1).length) :
    (ProbOracleComp.runWith
        (memoize fun _ : W × Fin C => PMF.uniformOfFintype (Tag × Mask))
        (counterSSEPRFSteps codec C nextOp setupView remaining entries views) cache).map
        Prod.fst =
      sseRealSteps (counterIdealSSE codec) nextOp setupView remaining ⟨entries⟩ sSt views := by
  induction remaining generalizing entries sSt views cache with
  | zero => simp [counterSSEPRFSteps, sseRealSteps, runWith_norm, pmf_norm]
  | succ m ih =>
    dsimp only [counterSSEPRFSteps, sseRealSteps]
    cases nextOp setupView views with
    | search w =>
      dsimp only [counterIdealSSE]
      simp only [PMF.pure_bind]
      exact ih entries sSt _ cache (fun w' => by have := hcap w'; omega) hcache
    | update kind w ind =>
      have hlt : (entries w).length < C := by have := hcap w; omega
      have hnone := cache_lookup_none_of_lt_len hcache hlt
      dsimp only [counterIdealSSE]
      simp only [hlt, ↓reduceDIte, runWith_norm, pmf_norm, Cslib.memoize_of_none _ _ _ hnone]
      refine congrArg (PMF.bind _) (funext fun pair => ?_)
      exact ih (Function.update entries w (entries w ++ [⟨pair.1, pair.2⟩])) _ _
        (((w, ⟨(entries w).length, hlt⟩), pair) :: cache)
        (len_cap_update hcap w _) (cache_inv_cons_update hcache hlt _ pair)

private lemma count_toList_eq_card_docs {W Id : Type} [DecidableEq W] [DecidableEq Id]
    (db₀ : Database W Id) (w : W) :
    (db₀.entries.toList.filter fun p => decide (p.1 = w)).length = (db₀.docs w).card := by
  have hnd : (db₀.entries.toList.filter fun p => decide (p.1 = w)).Nodup :=
    (db₀.entries.nodup_toList).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : (db₀.entries.toList.filter fun p => decide (p.1 = w)).toFinset =
      db₀.entries.filter fun p => p.1 = w := by
    ext p
    simp
  rw [hset, Database.docs, Finset.card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ h2
  simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
  exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2

private lemma len_filter_cap_update {W Id Tag Mask : Type} [DecidableEq W] {C numSteps : ℕ}
    {entries : W → List (CounterToken Tag Mask)} {p : W × Id} {rest : List (W × Id)}
    (hcap : ∀ w, (entries w).length +
      ((p :: rest).filter fun q => decide (q.1 = w)).length + numSteps ≤ C)
    (tok : CounterToken Tag Mask) :
    ∀ w', (Function.update entries p.1 (entries p.1 ++ [tok]) w').length +
      (rest.filter fun q => decide (q.1 = w')).length + numSteps ≤ C := fun w' => by
  have hw := hcap w'
  by_cases heq : w' = p.1
  · subst heq
    simp only [Function.update_self, List.length_append, List.length_singleton]
    simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hw
    omega
  · simp only [Function.update_of_ne heq]
    simp only [List.filter_cons, decide_eq_false (Ne.symm heq), Bool.false_eq_true,
      ↓reduceIte] at hw
    omega

private lemma runWith_memoize_counterSSEPRFInit {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : List (CounterEntry Tag Mask) →
      List (StepView (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (numSteps : ℕ) (l : List (W × Id))
    (st : SetupOut (CounterIdealClientState W Tag Mask) (CounterServerState Tag Mask)
      (List (CounterEntry Tag Mask)))
    (cache : List ((W × Fin C) × (Tag × Mask)))
    (hcap : ∀ w, (st.clientState.entries w).length +
      (l.filter fun p => decide (p.1 = w)).length + numSteps ≤ C)
    (hcache : ∀ p ∈ cache, p.1.2.val < (st.clientState.entries p.1.1).length) :
    (ProbOracleComp.runWith
        (memoize fun _ : W × Fin C => PMF.uniformOfFintype (Tag × Mask))
        (do
          let init ← l.foldlM (counterSSEPRFInitStep codec C) st
          counterSSEPRFSteps codec C nextOp init.setupView numSteps init.clientState.entries [])
        cache).map Prod.fst =
      (l.foldlM (counterIdealInitStep codec) st).bind fun init =>
        sseRealSteps (counterIdealSSE codec) nextOp init.setupView numSteps
          init.clientState init.serverState [] := by
  induction l generalizing st cache with
  | nil =>
    simp only [List.foldlM_nil, pure_bind, pmf_norm]
    exact runWith_memoize_counterSSEPRFSteps codec C nextOp st.setupView numSteps
      st.clientState.entries st.serverState [] cache (fun w => by simpa using hcap w) hcache
  | cons p rest ih =>
    have hlt : (st.clientState.entries p.1).length < C := by
      have hp := hcap p.1
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hp
      omega
    have hnone := cache_lookup_none_of_lt_len hcache hlt
    simp only [List.foldlM_cons, counterSSEPRFInitStep, counterIdealInitStep, hlt, ↓reduceDIte,
      bind_assoc, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, Cslib.memoize_of_none _ _ _ hnone, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun pair => ?_)
    have hstep := ih
      ⟨⟨Function.update st.clientState.entries p.1
          (st.clientState.entries p.1 ++ [⟨pair.1, pair.2⟩])⟩,
        ⟨⟨pair.1, pair.2 + codec.encode .add p.2⟩ :: st.serverState.table⟩,
        ⟨pair.1, pair.2 + codec.encode .add p.2⟩ :: st.setupView⟩
      (((p.1, ⟨(st.clientState.entries p.1).length, hlt⟩), pair) :: cache)
      (len_filter_cap_update hcap _) (cache_inv_cons_update hcache hlt _ pair)
    simpa only [ProbOracleComp.runWith_bind, PMF.map_bind] using hstep

/-- **Exact ideal-world PRF law**: whenever every keyword stays within capacity `C`
(`∀ w, (A.initDB.docs w).card + A.numSteps ≤ C`), running `PRF.idealExperiment` on
`counterSSEPRFReduction` has the exact same distribution as `sseIdealGame counterForwardLeakage
(counterSSESimulator codec) A`. -/
theorem eval_prfIdealExperiment_counterSSEPRFReduction {W Id Tag Mask : Type}
    [Fintype W] [DecidableEq W] [DecidableEq Id] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask)))
    (hcap : ∀ w, (A.initDB.docs w).card + A.numSteps ≤ C) :
    ProbComp.eval (PRF.idealExperiment (counterSSEPRFReduction codec C A)) =
      sseIdealGame (counterForwardLeakage W Id) (counterSSESimulator codec) A := by
  classical
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, counterSSEPRFReduction, ← bind_assoc,
    ProbOracleComp.runWith_bind, PMF.map_bind]
  have hsample : ∀ p : SSETranscript (List (CounterEntry Tag Mask))
      (Option (CounterEntry Tag Mask)) (List (CounterToken Tag Mask)) ×
      List ((W × Fin C) × (Tag × Mask)),
      (ProbOracleComp.runWith (memoize fun _ : W × Fin C => PMF.uniformOfFintype (Tag × Mask))
        (ProbOracleComp.sample (A.distinguish p.1)) p.2).map Prod.fst =
      ProbComp.eval (A.distinguish p.1) := fun p => by simp [runWith_norm, pmf_norm]
  simp only [hsample]
  change (PMF.bind _ ((fun tr => ProbComp.eval (A.distinguish tr)) ∘ Prod.fst)) = _
  rw [← PMF.bind_map,
    runWith_memoize_counterSSEPRFInit codec C A.nextOp A.numSteps A.initDB.entries.toList
      ⟨⟨fun _ => []⟩, ⟨[]⟩, []⟩ []
      (fun w => by simpa [count_toList_eq_card_docs] using hcap w) (fun _ h => by cases h)]
  change sseRealGame (counterIdealSSE codec) A = _
  rw [sseRealGame, sseRealTranscript_counterIdealSSE_eq_ideal]
  rfl

/-- **Query-only finite-type forward-privacy transfer lemma for `counterPRFSSE`** (not a uniform
PPT computational security theorem; uniform PPT machine-time certification is tracked in `#5293`):
if every computationally unbounded (time-unbounded) `(A.initDB.size + A.numSteps)`-query adaptive
`PRF.Adversary` distinguisher `B` against `F` has `PRF.advantage F B ≤ ε`, then for any adaptive
SSE adversary `A` staying within per-keyword capacity `C`
(`∀ w, (A.initDB.docs w).card + A.numSteps ≤ C`), the forward-private simulation advantage of `A`
against `counterPRFSSE codec C F` (relative to `counterSSESimulator codec`) is at most `ε`. The
time-unbounded premise `hprf` is unsatisfiable with small `ε` for short-key PRFs once
`(A.initDB.size + A.numSteps) * log |Tag × Mask| > log |Key|`. -/
theorem counterPRFSSE_advantage_le_of_prf_queryBound {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [Fintype W] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (A : SSEAdversary W Id (List (CounterEntry Tag Mask)) (Option (CounterEntry Tag Mask))
      (List (CounterToken Tag Mask)))
    (hcap : ∀ w, (A.initDB.docs w).card + A.numSteps ≤ C) {ε : ℝ≥0}
    (hprf : ∀ B : PRF.Adversary (W × Fin C) (Tag × Mask),
      B.IsQueryBounded (A.initDB.size + A.numSteps) → PRF.advantage F B ≤ ε) :
    Game.advantage (sseRealGame (counterPRFSSE codec C F) A)
      (sseIdealGame (counterForwardLeakage W Id) (counterSSESimulator codec) A) ≤ ε := by
  rw [← eval_prfRealExperiment_counterSSEPRFReduction codec C F A,
    ← eval_prfIdealExperiment_counterSSEPRFReduction codec C A hcap]
  exact hprf (counterSSEPRFReduction codec C A) (isQueryBounded_counterSSEPRFReduction codec C A)

/-! ### Finite-PRF Correctness Bound for `counterPRFSSE` -/

/-- Non-adaptive oracle evaluation runner for `counterPRFSSE`: executes a fixed operation list
`ops` by issuing one PRF oracle query at `(w, (entries w).length)` per in-capacity update, failing
closed without mutating state when `(entries w).length ≥ C`, and issuing zero queries per
search. -/
@[expose] noncomputable def counterPRFEvalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) :
    List (SSEOp W Id) → (W → List (CounterToken Tag Mask)) →
      CounterServerState Tag Mask →
      ProbOracleComp (fun _ : W × Fin C => Tag × Mask) (List (Option (Finset Id)))
  | [], _, _ => pure []
  | .search w :: rest, entries, sSt => do
    let tail ← counterPRFEvalOps codec C rest entries sSt
    pure (some (evalCounterSearch codec sSt.table (entries w)) :: tail)
  | .update kind w ind :: rest, entries, sSt =>
    if h : (entries w).length < C then do
      let pair ← ProbOracleComp.query (w, ⟨(entries w).length, h⟩)
      let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
      let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
      let tail ← counterPRFEvalOps codec C rest
        (Function.update entries w (entries w ++ [tok]))
        ⟨entry :: sSt.table⟩
      pure (none :: tail)
    else do
      let tail ← counterPRFEvalOps codec C rest entries sSt
      pure (none :: tail)

/-- Explicit finite-PRF distinguisher testing whether indexing `db₀` and executing `ops` under the
oracle fails to match the exact plaintext search results `db₀.evalResults ops`. -/
@[expose] noncomputable def counterPRFCorrectnessAdv {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (db₀ : Database W Id) (ops : List (SSEOp W Id)) :
    ProbOracleComp (fun _ : W × Fin C => Tag × Mask) Bool :=
  counterPRFEvalOps codec C ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ ops)
      (fun _ => []) ⟨[]⟩ >>= fun res =>
    pure (decide (res.drop db₀.size ≠ db₀.evalResults ops))

private lemma isQueryBounded_counterPRFEvalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (ops : List (SSEOp W Id))
    (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) :
    (counterPRFEvalOps codec C ops entries sSt).IsQueryBounded (numUpdates ops) := by
  induction ops generalizing entries sSt with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons op rest ih =>
    cases op with
    | search w =>
      simpa only [counterPRFEvalOps, numUpdates, Nat.add_zero] using
        (ih entries sSt).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    | update kind w ind =>
      dsimp only [counterPRFEvalOps]
      split_ifs with h
      · simpa only [numUpdates, Nat.add_zero, Nat.add_comm 1 (numUpdates rest)] using
          (ProbOracleComp.IsQueryBounded.query (w, ⟨(entries w).length, h⟩)).bind fun _ =>
            (ih _ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
      · exact ((ih entries sSt).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
          (by simp [numUpdates])

/-- `counterPRFCorrectnessAdv` makes at most `db₀.size + numUpdates ops` PRF oracle queries. -/
theorem isQueryBounded_counterPRFCorrectnessAdv {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (db₀ : Database W Id) (ops : List (SSEOp W Id)) :
    (counterPRFCorrectnessAdv (Tag := Tag) codec C db₀ ops).IsQueryBounded
      (db₀.size + numUpdates ops) := by
  have hnum : numUpdates ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ ops) =
      db₀.size + numUpdates ops := by
    simp [numUpdates_map_add_append, Database.size]
  simpa only [counterPRFCorrectnessAdv, hnum, Nat.add_zero] using
    (isQueryBounded_counterPRFEvalOps (Tag := Tag) codec C
      ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ ops) (fun _ => [])
      ⟨[]⟩).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private lemma eval_run_counterPRFEvalOps {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (ops : List (SSEOp W Id)) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask)
    (hinv : ∀ w, entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2) :
    ProbComp.eval ((counterPRFEvalOps codec C ops entries sSt).run fun x => pure (F key x)) =
      (counterPRFSSE codec C F).evalOps ⟨key, ctr⟩ sSt ops := by
  induction ops generalizing ctr entries sSt with
  | nil => simp [counterPRFEvalOps, DynamicSSEScheme.evalOps, ProbOracleComp.run_pure,
      ProbComp.eval_pure]
  | cons op rest ih =>
    cases op with
    | search w =>
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps,
        counterPRFSSE_search_eq codec C F key ctr entries sSt w (hinv w), ProbOracleComp.run_bind,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ih ctr entries sSt hinv]
      rfl
    | update kind w ind =>
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps, counterPRFSSE]
      have hlen := length_entries_of_inv C F key hinv w
      by_cases h : ctr w < C
      · have h' : (entries w).length < C := by omega
        have hfin : (⟨(entries w).length, h'⟩ : Fin C) = ⟨ctr w, h⟩ := Fin.ext (by dsimp; omega)
        simp only [h, h', ↓reduceDIte, hfin, ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          ih _ _ _ (counterPRF_entries_inv_update C F key hinv h)]
        rfl
      · simp only [h, show ¬ (entries w).length < C by omega, ↓reduceDIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          ih ctr entries sSt hinv]
        rfl

private lemma eval_run_counterPRFEvalOps_init {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (l : List (W × Id)) (ops : List (SSEOp W Id))
    (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) (setupView : List (CounterEntry Tag Mask))
    (hinv : ∀ w, entries w = ((List.finRange C).take (ctr w)).map fun i =>
      let pair := F key (w, i)
      CounterToken.mk pair.1 pair.2) :
    let init := l.foldl (counterPRFInitStep codec C F key) ⟨⟨key, ctr⟩, sSt, setupView⟩
    (ProbComp.eval ((counterPRFEvalOps codec C ((l.map fun p => SSEOp.add p.1 p.2) ++ ops)
        entries sSt).run fun x => pure (F key x))).map (List.drop l.length) =
      (counterPRFSSE codec C F).evalOps init.clientState init.serverState ops := by
  induction l generalizing ctr entries sSt setupView with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, List.foldl_nil]
    rw [show (List.drop 0 : List (Option (Finset Id)) → _) = id from funext fun _ => List.drop_zero,
      PMF.map_id]
    exact eval_run_counterPRFEvalOps codec C F key ops ctr entries sSt hinv
  | cons p rest ih =>
    simp only [List.map_cons, List.cons_append, List.length_cons, List.foldl_cons,
      counterPRFEvalOps, counterPRFInitStep]
    have hlen := length_entries_of_inv C F key hinv p.1
    by_cases h : ctr p.1 < C
    · have h' : (entries p.1).length < C := by omega
      have hfin : (⟨(entries p.1).length, h'⟩ : Fin C) = ⟨ctr p.1, h⟩ := Fin.ext (by dsimp; omega)
      simp only [h, h', ↓reduceDIte, hfin, ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.map_bind, PMF.pure_map, List.drop_succ_cons]
      exact ih _ _ _ _ (counterPRF_entries_inv_update C F key hinv h)
    · simp only [h, show ¬ (entries p.1).length < C by omega, ↓reduceDIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, List.drop_succ_cons]
      exact ih ctr entries sSt setupView hinv

/-- **Exact real-world PRF law for correctness failure**: running `PRF.realExperiment F` on
`counterPRFCorrectnessAdv` matches the correctness-failure event of `counterPRFSSE codec C F` for
every initial database `db₀` and operation list `ops`. -/
theorem eval_prfRealExperiment_counterPRFCorrectnessAdv {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (db₀ : Database W Id) (ops : List (SSEOp W Id)) :
    ProbComp.eval (PRF.realExperiment F (counterPRFCorrectnessAdv codec C db₀ ops)) =
      ((counterPRFSSE codec C F).correctnessGame db₀ ops).map Bool.not := by
  have hlen : db₀.entries.toList.length = db₀.size := Finset.length_toList _
  have hsetup : (counterPRFSSE codec C F).setup db₀ = (PMF.uniformOfFintype Key).map
      (fun key => (db₀.entries.toList.foldl (counterPRFInitStep codec C F key)
        ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, []⟩ : SetupOut (counterPRFSSE codec C F).ClientState
          (counterPRFSSE codec C F).ServerState (List (CounterEntry Tag Mask)))) := rfl
  simp only [PRF.realExperiment, counterPRFCorrectnessAdv, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_pure,
    DynamicSSEScheme.correctnessGame, DynamicSSEScheme.runResults, hsetup, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun key => ?_)
  refine Eq.trans ?_ (congrArg (PMF.map _) (eval_run_counterPRFEvalOps_init codec C F key
    db₀.entries.toList ops (fun _ => 0) (fun _ => []) ⟨[]⟩ [] fun _ => rfl))
  rw [PMF.map_comp, hlen]
  change PMF.map _ _ = PMF.map _ _
  exact congrArg (fun f => PMF.map f _) (funext fun res => by simp)

private lemma length_histUpdateRecordsAux_shift {W Id : Type} [DecidableEq W]
    (w : W) (t : ℕ) (ops : List (SSEOp W Id)) :
    (histUpdateRecordsAux w t ops).length = (histUpdateRecordsAux w 0 ops).length := by
  induction ops generalizing t with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | search _ =>
      simp only [histUpdateRecordsAux]
      rw [ih (t + 1), ih 1]
    | update _ _ _ =>
      simp only [histUpdateRecordsAux]
      split_ifs <;> simp [ih (t + 1), ih 1]

private lemma updateCountOn_cons_search {W Id : Type} [DecidableEq W]
    (w' w : W) (rest : List (SSEOp W Id)) :
    updateCountOn (.search w' :: rest) w = updateCountOn rest w := by
  simp only [updateCountOn, updatesOn, List.length_map, histUpdateRecords, histUpdateRecordsAux]
  exact length_histUpdateRecordsAux_shift w 1 rest

private lemma updateCountOn_cons_update {W Id : Type} [DecidableEq W]
    (kind : UpdateKind) (w' w : W) (ind : Id) (rest : List (SSEOp W Id)) :
    updateCountOn (.update kind w' ind :: rest) w =
      updateCountOn rest w + if w' = w then 1 else 0 := by
  simp only [updateCountOn, updatesOn, List.length_map, histUpdateRecords, histUpdateRecordsAux]
  split_ifs <;> simp [length_histUpdateRecordsAux_shift w 1 rest]

private lemma updateCountOn_map_add_append {W Id : Type} [DecidableEq W]
    (l : List (W × Id)) (ops : List (SSEOp W Id)) (w : W) :
    updateCountOn ((l.map fun p => SSEOp.add p.1 p.2) ++ ops) w =
      (l.filter fun p => decide (p.1 = w)).length + updateCountOn ops w := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.cons_append, updateCountOn_cons_update, ih, List.filter_cons]
    by_cases hp : p.1 = w
    · simp only [hp, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp [hp]

private lemma len_updateCountOn_cap_update {W Id Tag Mask : Type} [DecidableEq W] {C : ℕ}
    {entries : W → List (CounterToken Tag Mask)} {kind : UpdateKind} {w : W} {ind : Id}
    {rest : List (SSEOp W Id)}
    (hcap : ∀ w', (entries w').length + updateCountOn (.update kind w ind :: rest) w' ≤ C)
    (tok : CounterToken Tag Mask) :
    ∀ w', (Function.update entries w (entries w ++ [tok]) w').length +
      updateCountOn rest w' ≤ C := fun w' => by
  have hcw := hcap w'
  rw [updateCountOn_cons_update] at hcw
  by_cases hw : w' = w
  · subst hw
    simp only [Function.update_self, List.length_append, List.length_singleton]
    simp only [↓reduceIte] at hcw
    omega
  · simp only [Function.update_of_ne hw]
    simp only [Ne.symm hw, ↓reduceIte, Nat.add_zero] at hcw
    exact hcw

private lemma runWith_memoize_counterPRFEvalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (ops : List (SSEOp W Id)) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) (cache : List ((W × Fin C) × (Tag × Mask)))
    (hcap : ∀ w, (entries w).length + updateCountOn ops w ≤ C)
    (hcache : ∀ p ∈ cache, p.1.2.val < (entries p.1.1).length) :
    (ProbOracleComp.runWith
        (memoize fun _ : W × Fin C => PMF.uniformOfFintype (Tag × Mask))
        (counterPRFEvalOps codec C ops entries sSt) cache).map Prod.fst =
      (counterIdealSSE codec).evalOps ⟨entries⟩ sSt ops := by
  induction ops generalizing entries sSt cache with
  | nil => simp [counterPRFEvalOps, DynamicSSEScheme.evalOps, runWith_norm, pmf_norm]
  | cons op rest ih =>
    cases op with
    | search w =>
      have hstep : (counterIdealSSE codec).search ⟨entries⟩ sSt w =
          PMF.pure ⟨evalCounterSearch codec sSt.table (entries w), ⟨entries⟩, sSt, entries w⟩ := rfl
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps, hstep, runWith_norm, pmf_norm]
      change PMF.map ((fun tail => some (evalCounterSearch codec sSt.table (entries w)) :: tail) ∘
        Prod.fst) _ = _
      have hcap' : ∀ w', (entries w').length + updateCountOn rest w' ≤ C := fun w' => by
        simpa only [updateCountOn_cons_search] using hcap w'
      rw [← PMF.map_comp, ih entries sSt cache hcap' hcache]
    | update kind w ind =>
      have hlt : (entries w).length < C := by
        have hcw := hcap w
        rw [updateCountOn_cons_update] at hcw
        simp only [↓reduceIte] at hcw
        omega
      have hnone := cache_lookup_none_of_lt_len hcache hlt
      have hstep : (counterIdealSSE codec).update ⟨entries⟩ sSt kind w ind =
          (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
            ⟨⟨Function.update entries w (entries w ++ [⟨p.1, p.2⟩])⟩,
              ⟨⟨p.1, p.2 + codec.encode kind ind⟩ :: sSt.table⟩,
              some ⟨p.1, p.2 + codec.encode kind ind⟩⟩ := rfl
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps, hstep, hlt, ↓reduceDIte,
        runWith_norm, pmf_norm, Cslib.memoize_of_none _ _ _ hnone]
      refine congrArg (PMF.bind _) (funext fun pair => ?_)
      change PMF.map ((fun tail => none :: tail) ∘ Prod.fst) _ = _
      rw [← PMF.map_comp]
      exact congrArg (PMF.map _) (ih (Function.update entries w (entries w ++ [⟨pair.1, pair.2⟩]))
        _ (((w, ⟨(entries w).length, hlt⟩), pair) :: cache)
        (len_updateCountOn_cap_update hcap _) (cache_inv_cons_update hcache hlt _ pair))

/-- **Exact ideal-world PRF law for correctness failure**: whenever every keyword stays within
capacity `C` (`∀ w, (db₀.docs w).card + updateCountOn ops w ≤ C`), running `PRF.idealExperiment` on
`counterPRFCorrectnessAdv` matches the correctness-failure event of `counterIdealSSE codec` on
`(db₀, ops)`. -/
theorem eval_prfIdealExperiment_counterPRFCorrectnessAdv {W Id Tag Mask : Type}
    [Fintype W] [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (db₀ : Database W Id) (ops : List (SSEOp W Id))
    (hcap : ∀ w, (db₀.docs w).card + updateCountOn ops w ≤ C) :
    ProbComp.eval (PRF.idealExperiment (counterPRFCorrectnessAdv (Tag := Tag) codec C db₀ ops)) =
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops).map Bool.not := by
  classical
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, counterPRFCorrectnessAdv]
  simp only [runWith_norm, pmf_norm]
  change PMF.map ((fun res : List (Option (Finset Id)) =>
    decide (res.drop db₀.size ≠ db₀.evalResults ops)) ∘ Prod.fst) _ = _
  rw [← PMF.map_comp,
    runWith_memoize_counterPRFEvalOps codec C
      ((db₀.entries.toList.map fun p => SSEOp.add p.1 p.2) ++ ops) (fun _ => []) ⟨[]⟩ []
      (fun w => by
        rw [List.length_nil, Nat.zero_add, updateCountOn_map_add_append, count_toList_eq_card_docs]
        exact hcap w)
      (fun _ h => by cases h)]
  simp only [DynamicSSEScheme.correctnessGame, counterIdealSSE_runResults_eq_evalOps_drop,
    PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext fun res => by simp)

/-- **Direct finite-PRF correctness-failure reduction bound for `counterPRFSSE`**: whenever every
keyword stays within capacity `C` (`∀ w, (db₀.docs w).card + updateCountOn ops w ≤ C`), the
correctness-failure probability of `counterPRFSSE codec C F` on `(db₀, ops)` is at most the
tag-collision birthday bound plus the exact PRF distinguishing advantage of the explicit
`(db₀.size + numUpdates ops)`-query distinguisher `counterPRFCorrectnessAdv codec C db₀ ops`. -/
theorem counterPRFSSE_correctness_failure_le_add_prf_advantage {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [Fintype W] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (db₀ : Database W Id) (ops : List (SSEOp W Id))
    (hcap : ∀ w, (db₀.docs w).card + updateCountOn ops w ≤ C) :
    Pr[((counterPRFSSE codec C F).correctnessGame db₀ ops).map Bool.not] ≤
      ((db₀.size + numUpdates ops).choose 2 : ℝ) / Fintype.card Tag +
        (PRF.advantage F (counterPRFCorrectnessAdv codec C db₀ ops) : ℝ) := by
  have hadvR : |(Game.succProbability
        (((counterPRFSSE codec C F).correctnessGame db₀ ops).map Bool.not) : ℝ) -
      Game.succProbability
        (((counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ ops).map
          Bool.not)| =
      (PRF.advantage F (counterPRFCorrectnessAdv codec C db₀ ops) : ℝ) := by
    rw [PRF.advantage, eval_prfRealExperiment_counterPRFCorrectnessAdv,
      eval_prfIdealExperiment_counterPRFCorrectnessAdv codec C db₀ ops hcap, Game.coe_advantage]
  have hideal := counterIdealSSE_correctness_failure_le (Tag := Tag) codec db₀ ops
  rw [← Game.coe_succProbability] at hideal ⊢
  linarith [(abs_le.mp hadvR.le).2]

/-- **Query-only finite-type correctness-failure transfer lemma for `counterPRFSSE`** (not a
uniform PPT computational security theorem; uniform PPT machine-time certification is tracked in
`#5293`): whenever every keyword stays within capacity `C`
(`∀ w, (db₀.docs w).card + updateCountOn ops w ≤ C`) and every computationally unbounded
(time-unbounded) `(db₀.size + numUpdates ops)`-query `PRF.Adversary` distinguisher `B` against `F`
has `PRF.advantage F B ≤ ε`, the probability that `counterPRFSSE codec C F` fails to match
`db₀.evalResults ops` is at most `(db₀.size + numUpdates ops).choose 2 / Fintype.card Tag + ε`.
The time-unbounded premise `hprf` is unsatisfiable with small `ε` for short-key PRFs once
`(db₀.size + numUpdates ops) * log |Tag × Mask| > log |Key|`. -/
theorem counterPRFSSE_correctness_failure_le_of_prf_queryBound {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [Fintype W] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (db₀ : Database W Id) (ops : List (SSEOp W Id))
    (hcap : ∀ w, (db₀.docs w).card + updateCountOn ops w ≤ C) {ε : ℝ≥0}
    (hprf : ∀ B : PRF.Adversary (W × Fin C) (Tag × Mask),
      B.IsQueryBounded (db₀.size + numUpdates ops) → PRF.advantage F B ≤ ε) :
    Pr[((counterPRFSSE codec C F).correctnessGame db₀ ops).map Bool.not] ≤
      ((db₀.size + numUpdates ops).choose 2 : ℝ) / Fintype.card Tag + ε := by
  have hle := counterPRFSSE_correctness_failure_le_add_prf_advantage codec C F db₀ ops hcap
  have hadv : (PRF.advantage F (counterPRFCorrectnessAdv codec C db₀ ops) : ℝ) ≤ ε := by
    exact_mod_cast hprf (counterPRFCorrectnessAdv codec C db₀ ops)
      (isQueryBounded_counterPRFCorrectnessAdv codec C db₀ ops)
  linarith

/-! ### Boundary and Fail-Closed Witnesses -/

-- Overflow updates fail closed: no state mutation, no cleartext/tag publication, and output is
-- completely independent of `(kind, ind)`.
private example {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (cSt : CounterPRFClientState Key W) (sSt : CounterServerState Tag Mask)
    (kind₁ kind₂ : UpdateKind) (w : W) (ind₁ ind₂ : Id) (hge : C ≤ cSt.ctr w) :
    (counterPRFSSE codec C F).update cSt sSt kind₁ w ind₁ = PMF.pure ⟨cSt, sSt, none⟩ ∧
    (counterPRFSSE codec C F).update cSt sSt kind₁ w ind₁ =
      (counterPRFSSE codec C F).update cSt sSt kind₂ w ind₂ := by
  have hnot : ¬ cSt.ctr w < C := Nat.not_lt.mpr hge
  simp [counterPRFSSE, hnot]

-- Search never synthesizes out-of-range fallback tokens even if `cSt.ctr w > C`; at `C = 0` it
-- emits `[]` and returns `∅`.
private example {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (F : Key → (W × Fin 0) → (Tag × Mask))
    (cSt : CounterPRFClientState Key W) (sSt : CounterServerState Tag Mask) (w : W) :
    (counterPRFSSE codec 0 F).search cSt sSt w = PMF.pure ⟨∅, cSt, sSt, []⟩ := by
  simp [counterPRFSSE, evalCounterSearch]

-- At capacity `C = 1`, an overflow update `add w d₂` after `add w d₁` leaves the stored document
-- `d₁` intact rather than shadowing or erasing it.
private example {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (F : Key → (W × Fin 1) → (Tag × Mask))
    (w : W) (d₁ d₂ : Id) :
    (counterPRFSSE codec 1 F).runResults Database.empty [.add w d₁, .add w d₂, .search w] =
      PMF.pure [none, none, some {d₁}] := by
  have hfin1 : List.finRange 1 = [0] := rfl
  simp [DynamicSSEScheme.runResults, DynamicSSEScheme.evalOps, counterPRFSSE, Database.empty,
    evalCounterSearch, applyCounterToken, Function.update, Function.comp_def, hfin1, PMF.bind_map,
    PMF.bind_const]

-- At capacity `C = 0`, setup fails closed without writing unmasked entries and consecutive
-- overflow updates leave `serverState` empty (never shadowing `d₁` with `d₂`).
private example {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (F : Key → (W × Fin 0) → (Tag × Mask))
    (db₀ : Database W Id) (w : W) (d₁ d₂ : Id) :
    (counterPRFSSE codec 0 F).setup db₀ =
      (PMF.uniformOfFintype Key).map (fun key => ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, []⟩) ∧
    (counterPRFSSE codec 0 F).runResults Database.empty [.add w d₁, .add w d₂, .search w] =
      PMF.pure [none, none, some ∅] := by
  constructor
  · simp [counterPRFSSE]
  · simp [DynamicSSEScheme.runResults, DynamicSSEScheme.evalOps, counterPRFSSE, Database.empty,
      evalCounterSearch, PMF.bind_const]

-- Both `counterIdealSSE.setup` and `counterPRFSSE.setup` index a nonempty initial database `db₀`
-- so searching `w` immediately after setup returns `db₀.docs w` with probability `1`.
private example {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) {C : ℕ} (hC : 1 ≤ C) (F : Key → (W × Fin C) → (Tag × Mask))
    (w : W) (d : Id) :
    let db₀ : Database W Id := ⟨{(w, d)}⟩
    Pr[(counterIdealSSE (Tag := Tag) codec).correctnessGame db₀ [.search w]] = 1 ∧
      Pr[(counterPRFSSE codec C F).correctnessGame db₀ [.search w]] = 1 := by
  intro db₀
  have hlist : db₀.entries.toList = [(w, d)] := by
    have hlen : db₀.entries.toList.length = 1 := by simp [db₀]
    rcases List.length_eq_one_iff.mp hlen with ⟨x, hx⟩
    have hmem : x ∈ db₀.entries := by
      rw [← Finset.mem_toList, hx]
      exact List.mem_cons_self
    have hxeq : x = (w, d) := by simpa [db₀] using hmem
    simpa [hxeq] using hx
  have hdocs : db₀.docs w = {d} := by ext x; simp [db₀]
  constructor
  · exact counterIdealSSE_correct_of_size_add_numUpdates_le_one (Tag := Tag) codec db₀
      (by simp [db₀, Database.size])
  · have hpos : 0 < C := by omega
    have htake : (List.finRange C).take 1 = [⟨0, hpos⟩] := by
      simp [List.take_add_one, hpos]
    have hgame : (counterPRFSSE codec C F).correctnessGame db₀ [.search w] = PMF.pure true := by
      simp [DynamicSSEScheme.correctnessGame, DynamicSSEScheme.runResults,
        DynamicSSEScheme.evalOps, counterPRFSSE, hlist, hpos, hdocs, -List.map_take, htake,
        evalCounterSearch, applyCounterToken, Function.update, Function.comp_def, PMF.bind_map,
        PMF.bind_const]
    simp [hgame]

end Cslib.Crypto.Protocols.SSE
