/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.CodeLayout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Uniform Circuit-Family Malicious GMW Hybrid Protocol and Execution Bridges

Original library infrastructure (no cited external theorem) defining the uniform `n`-party
`fAuthGMW`-hybrid malicious GMW protocol `maliciousGMWCircuitFamilyHybrid` and its
`fAuthGMWWord`-composed protocol `maliciousGMWCircuitFamilyProtocol` for a `κ`-indexed family of
De Morgan Boolean circuits `C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` over
`κ`-independent `List Bool` SFE party ports (part of `#1212`), together with query-count bounds,
fixed-`κ` typed-interface adapters (`sfeInputToBitString?`, `sfePartyToTypedEnv`, `gmwToTypedAdv`,
`gmwToTypedRealEnv`), and exact zero-error `ProbComp.eval` execution bridges (Hops 1 and 2) to the
fixed-circuit `maliciousGMWAuthProtocol n (wIn κ) (wOut κ) (C κ)`.

Strict-PPT certificates (`HybridProtocol.IsPPT`, `Protocol.IsPPT`), global `Machine.IsReplyBounded`
bounds, and `Computational.ReplyCap` live in the sibling module
`CircuitFamily.HybridPPT`.

## Model boundary and design notes

* **Scope (`#1212`).** Every result in this file holds for every `n : ℕ` (including `n = 0`), every
  static corruption set `Cset : Finset (Fin n)`, and arbitrary (unbounded) adversaries and
  environments in this library's static-corruption, pull-based UC execution model; no equivalence
  with interactive Turing machine UC ([Canetti2020]) is claimed. The uniform simulator, top-level
  UC realization of `fsfeCircuitFamily`, and OT-hybrid realization of `fAuthGMWWord` remain separate
  steps under `#1212`.
* **Per-party submission-flag state.** Matching `maliciousGMWAuthHybrid` (whose handler is
  unexposed in `MaliciousGMW.Hybrid`), `maliciousGMWCircuitFamilyHybrid` maintains
  `State := Fin n → Bool` (one write-once submission flag per party, flipped from `false` to `true`
  at most once per party) and a trivial `Unit` outer network channel. It uses `List.mapM` over
  `gmwCodePartyCmds` and `gmwCodePartyOpenWires` paired with the pure decoder
  `gmwDecodeOpenReplies` so `HybridPPT.lean` can certify traversals compositionally without
  `Fin`-indexed wire types or `of_finite`.
* **Wrong-length input rejection.** Matching `fsfeCircuitFamily`, an `.input val` activation with
  `val.length ≠ wIn κ` is a strict no-op returning `pure (none, st)` with zero subroutine queries,
  leaving party `i`'s write-once submission flag unchanged so a later length-`wIn κ` input is still
  accepted. Both `sfePartyToTypedEnv` and `gmwToTypedAdv` short-circuit wrong-length `.input`
  queries locally to `none` / `.inl none` without querying the fixed-width typed interface.
* **Exact two-hop bridge without `import all`.** Hop 1
  (`eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW`) replaces `fAuthGMWWord` with
  `fAuthGMW` directly via `exec_eq_exec_dummy`, `exec_compose_dummy`, and
  `eval_exec_fAuthGMWWord_eq`. Hop 2 (`eval_exec_maliciousGMWCircuitFamily_fAuthGMW_eq_typed`)
  reduces general `(A, Z)` to `dummyAdversary` via `absorbAdversary_gmwToTypedAdv` and intertwines
  the routed `fAuthGMW`-composed family machine with `gmwRealMachine` strictly through the public
  `gmwRealMachine_*` and `gmwDecodedOpenOut_*` equations of `MaliciousGMW.Hybrid`.
* **Call-budget scope.** `maliciousGMWCircuitFamilyHybrid_polyBounded` and
  `maliciousGMWCircuitFamilyHybrid_fAuthGMW_polyBounded` bound oracle calls for the hybrid and its
  composition with `fAuthGMW`; because `fAuthGMWWord` is unexposed in `AuthGMW.WordState`
  without a `Protocol.PolyBounded` lemma, call-budget `Protocol.PolyBounded` is stated for the
  `fAuthGMW`-composed protocol while strict-PPT `Protocol.IsPPT` for
  `maliciousGMWCircuitFamilyProtocol` is proved in `HybridPPT.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwCodePartyCmds`: raw-code compiler producing party `i`'s full list of
  `AuthGMWInput n` wire-definition and opening-vote commands from `wIn`, `CircuitCode`, and `val`.
* `Cslib.Crypto.Protocols.UC.gmwDecodeOpenReplies`: pure decoder turning the list of `queryOpen`
  replies (barrier wire followed by output wires) into `Option (SFEOutput (List Bool))`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocol`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyAuthMachine`: uniform circuit-family hybrid handler,
  hybrid protocol, `fAuthGMWWord`-composed protocol, and statically routed `fAuthGMW`-composed
  machine (mirroring `gmwRealMachine`).
* `Cslib.Crypto.Protocols.UC.sfePartyToTypedEnv`,
  `Cslib.Crypto.Protocols.UC.gmwToTypedAdv`,
  `Cslib.Crypto.Protocols.UC.gmwToTypedRealEnv`: fixed-width `List Bool`-to-`BitString` adapters for
  SFE inputs, general environments, real-world adversaries, and dummy-adversary real environments.

## Main results

* `Cslib.Crypto.Protocols.UC.length_gmwCodePartyCmds_le`,
  `Cslib.Crypto.Protocols.UC.gmwCodePartyCmds_wiresLt`,
  `Cslib.Crypto.Protocols.UC.foldl_openTo`,
  `Cslib.Crypto.Protocols.UC.foldl_gmwCodePartyCmds`,
  `Cslib.Crypto.Protocols.UC.length_eq_of_gmwDecodeOpenReplies`,
  `Cslib.Crypto.Protocols.UC.gmwDecodeOpenReplies_eq_gmwDecodedOpenOut`: command-list length,
  wire-ID bounds, and exact `AuthGMWState` fold semantics, plus exact decoded output length and
  agreement with `gmwDecodedOpenOut`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybridHandle_input_of_length_ne`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybridHandle_input_of_submitted`,
  `Cslib.Crypto.Protocols.UC.queriesSatisfy_maliciousGMWCircuitFamilyHybridHandle`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_maliciousGMWCircuitFamilyHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid_fAuthGMW_polyBounded`: no-op guards,
  coin-freeness, and per-activation / polynomial query-count bounds.
* `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyAuthMachine_handle_inl_notMem_input`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyAuthMachine_handle_inl_notMem_query`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyAuthMachine_handle_inr_inl`: single-step transition
  equations for honest-party valid-length inputs, honest-party output queries, and routed
  corrupted-party outer-port queries on `gmwCircuitFamilyAuthMachine`.
* `Cslib.Crypto.Protocols.UC.absorbAdversary_gmwToTypedAdv`: absorbing `gmwToTypedAdv` into
  `sfePartyToTypedEnv` equals applying `gmwToTypedRealEnv` to `absorbAdversary`.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWCircuitFamily_fAuthGMW_eq_typed`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed`: exact zero-error
  Hop 1, Hop 2, and combined Hops 1–2 execution bridges.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open Cslib.Complexity (CircuitCode)

/-! ### Raw-code command compiler, reply decoder, and hybrid protocol -/

/-- Compile party `i`'s `AuthGMWInput n` submission commands directly from input width `wIn`, a raw
`CircuitCode` `code`, and raw input bits `val`: one `.commitInput` or `.gate` command per entry of
`gmwCodeWireSpec n wIn code` (reading `val.getD (w - i.val * wIn) false` on input wires owned by
`i` with `i.val * wIn ≤ w`, and dummy `false` otherwise), followed by `.openTo w r` for every
recipient `r : Fin n` and every `w ∈ gmwCodePartyOpenWires n wIn code r`. Total on arbitrary
`CircuitCode` and `val` inputs; wire-bound guarantees hold on serialized typed circuits `C.code`
(`gmwCodePartyCmds_wiresLt`). -/
@[expose] def gmwCodePartyCmds (n wIn : ℕ) (code : CircuitCode) (i : Fin n)
    (val : List Bool) : List (AuthGMWInput n) :=
  (gmwCodeWireSpec n wIn code).map (fun
    | (w, .input owner) =>
      .commitInput w owner
        (if owner = i ∧ i.val * wIn ≤ w then val.getD (w - i.val * wIn) false else false)
    | (w, .gate g) => .gate w g) ++
  (List.finRange n).flatMap fun r =>
    (gmwCodePartyOpenWires n wIn code r).map fun w => .openTo w r

/-- Decode the list of `queryOpen` replies on a party's opening list (the zero-barrier wire followed
by its masked output wires). When `rs` is nonempty and every entry is `some (.opened _)`, drops the
leading barrier reply and returns `some (.output bs)` of length `rs.length - 1`; otherwise returns
`some .aborted` if any entry is `some .aborted`, and `none` otherwise. -/
@[expose] def gmwDecodeOpenReplies (rs : List (Option AuthGMWOutput)) :
    Option (SFEOutput (List Bool)) :=
  if !rs.isEmpty &&
      rs.all (fun r => r == some (.opened false) || r == some (.opened true)) then
    some (.output (rs.tail.map (· == some (.opened true))))
  else if rs.any (· == some .aborted) then
    some .aborted
  else
    none

/-- Single-activation handler of `maliciousGMWCircuitFamilyHybrid` at security parameter `κ`.
Rejects wrong-length `.input val` (`val.length ≠ wIn κ`) and duplicate submissions (`st i = true`)
as pure no-ops returning `(none, st)` with zero oracle calls; otherwise sends
`gmwCodePartyCmds n (wIn κ) (C κ).code i val` via `List.mapM` and sets `st i := true`. On `.query`,
polls `gmwCodePartyOpenWires n (wIn κ) (C κ).code i` via `List.mapM` and decodes with
`gmwDecodeOpenReplies`. On the trivial `Unit` network channel, returns `((), st)`. -/
@[expose] def maliciousGMWCircuitFamilyHybridHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ)
    (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) :
    StateT (Fin n → Bool) (ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput))
      (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) Unit Unit q) :=
  match q with
  | .inl (i, .input val) => fun st =>
    if decide (val.length = wIn κ) && !st i then do
      let _ ← (gmwCodePartyCmds n (wIn κ) (C κ).code i val).mapM fun cmd =>
        ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd)
      return (none, Function.update st i true)
    else
      pure (none, st)
  | .inl (i, .query) => fun st => do
    let rs ← (gmwCodePartyOpenWires n (wIn κ) (C κ).code i).mapM fun w =>
      ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, .queryOpen w)
    return (gmwDecodeOpenReplies rs, st)
  | .inr () => fun st => pure ((), st)

/-- Uniform `n`-party malicious GMW hybrid protocol for a `κ`-indexed family of De Morgan Boolean
circuits `C` over `κ`-independent `List Bool` SFE ports in the `fAuthGMW`-hybrid model. Each party
maintains only its own write-once `Bool` submission flag (`State := Fin n → Bool`), matching
`maliciousGMWAuthHybrid`, with no extra outer network channel (`Unit`). -/
@[expose] def maliciousGMWCircuitFamilyHybrid (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    HybridProtocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      Unit Unit (AuthGMWInput n) AuthGMWOutput := fun κ _ => {
  State := Fin n → Bool
  init := pure (fun _ => false)
  handle := maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ
}

/-- Uniform `n`-party malicious GMW protocol for a `κ`-indexed family of De Morgan Boolean circuits
`C`, composing `maliciousGMWCircuitFamilyHybrid` with the word-state ideal functionality
`fAuthGMWWord n (gmwCircuitFamilyCap n wIn wOut C)`. -/
@[expose] def maliciousGMWCircuitFamilyProtocol (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) :=
  compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (fAuthGMWWord n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol

/-! ### Command-list, decoder, and query-budget bounds -/

/-- For every raw `CircuitCode`, `gmwCodePartyCmds` emits at most
`gmwCodeCap n wIn code + n * (code.2.length / n + 1)` commands. -/
theorem length_gmwCodePartyCmds_le (n wIn : ℕ) (code : CircuitCode) (i : Fin n)
    (val : List Bool) :
    (gmwCodePartyCmds n wIn code i val).length ≤
      gmwCodeCap n wIn code + n * (code.2.length / n + 1) := by
  have hin : ((List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k => (owner.val * wIn + k, AuthGMWWireOp.input owner)).length ≤
      n * wIn :=
    (List.length_flatMap_le (k := wIn) fun _ _ => by simp).trans_eq
      (by simp only [List.length_finRange])
  have hopen : ((List.finRange n).flatMap fun r =>
      (gmwCodePartyOpenWires n wIn code r).map fun w => AuthGMWInput.openTo w r).length ≤
      n * (code.2.length / n + 1) :=
    (List.length_flatMap_le (k := code.2.length / n + 1) fun _ _ => by simp).trans_eq
      (by simp only [List.length_finRange])
  have hbar : (gmwBarrierSpec n wIn).length = n * wIn + 2 := by
    simp only [gmwBarrierSpec, List.length_append, List.length_cons, List.length_map,
      List.length_range, List.length_nil]
  simp only [gmwCodePartyCmds, gmwCodeWireSpec, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
    List.length_append, List.length_map, List.length_zipIdx]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (by omega) ?_) _) hopen
  exact (List.length_flatMap_le (k := 3) fun ⟨g, _⟩ _ => by
    cases g.1 <;> simp [gmwGateEntries]).trans_eq (by simp only [List.length_zipIdx, Nat.mul_comm])

/-- On the serialized code `C.code` of a typed De Morgan circuit, every command produced by
`gmwCodePartyCmds` references only wire IDs strictly below `gmwCapVal n wIn wOut C`. -/
theorem gmwCodePartyCmds_wiresLt {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (val : List Bool)
    {cmd : AuthGMWInput n} (hcmd : cmd ∈ gmwCodePartyCmds n wIn C.code i val) :
    cmd.wiresLt (gmwCapVal n wIn wOut C) := by
  simp only [gmwCodePartyCmds, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hcmd
  rcases hcmd with ⟨⟨w, op⟩, hmem, rfl⟩ | ⟨r, w, hw, rfl⟩
  · rw [gmwCodeWireSpec_eq_gmwWireSpec] at hmem
    obtain ⟨hw, hop⟩ := gmwWireSpec_inBounds hmem
    cases op with
    | input _ => exact hw
    | gate _ => exact ⟨hw, hop⟩
  · rw [gmwCodePartyOpenWires_eq_gmwPartyOpenWires] at hw
    exact gmwPartyOpenWires_lt_cap hw

/-- Whenever `gmwDecodeOpenReplies rs` yields `some (.output v)`, `v` has exact length
`rs.length - 1` (the leading barrier reply is stripped). -/
theorem length_eq_of_gmwDecodeOpenReplies {rs : List (Option AuthGMWOutput)} {v : List Bool}
    (h : gmwDecodeOpenReplies rs = some (.output v)) : v.length = rs.length - 1 := by
  dsimp only [gmwDecodeOpenReplies] at h
  split_ifs at h
  · obtain rfl := SFEOutput.output.inj (Option.some.inj h)
    simp only [List.length_map, List.length_tail]
  · cases h

/-- Wrong-length `.input val` activations are strict no-ops issuing zero oracle calls and leaving
party `i`'s write-once submission flag unchanged. -/
theorem maliciousGMWCircuitFamilyHybridHandle_input_of_length_ne (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ)
    (i : Fin n) {val : List Bool} (hne : val.length ≠ wIn κ) (st : Fin n → Bool) :
    (maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ (.inl (i, .input val))).run st =
      pure (none, st) := by
  simp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run, decide_eq_false hne,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Duplicate `.input val` activations after `st i = true` are strict no-ops issuing zero oracle
calls and leaving `st` unchanged. -/
theorem maliciousGMWCircuitFamilyHybridHandle_input_of_submitted (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ)
    (i : Fin n) (val : List Bool) {st : Fin n → Bool} (hst : st i = true) :
    (maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ (.inl (i, .input val))).run st =
      pure (none, st) := by
  simp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run, hst, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Every activation of `maliciousGMWCircuitFamilyHybridHandle` queries only `fAuthGMW` party ports
and samples no private coins. -/
theorem queriesSatisfy_maliciousGMWCircuitFamilyHybridHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ)
    (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) (st : Fin n → Bool) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ q).run st) := by
  rcases q with ⟨i, val | _⟩ | ⟨⟩ <;>
    dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
  · split_ifs
    · exact OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.mapM fun cmd _ =>
          OracleComp.QueriesSatisfy.query (q := Sum.inr (i, cmd)) trivial)
        fun _ => .pure _
    · exact .pure _
  · exact OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.mapM fun w _ =>
        OracleComp.QueriesSatisfy.query (q := Sum.inr (i, AuthGMWInput.queryOpen w)) trivial)
      fun _ => .pure _
  · exact .pure _

/-- Every activation of `maliciousGMWCircuitFamilyHybridHandle` at security parameter `κ` issues at
most `gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1)` oracle queries (and zero private
samples). -/
theorem isQueryBounded_maliciousGMWCircuitFamilyHybridHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ)
    (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) (st : Fin n → Bool) :
    OracleComp.IsQueryBounded
      ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ q).run st)
      (gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1)) := by
  rcases q with ⟨i, val | _⟩ | ⟨⟩ <;>
    dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
  · split_ifs
    · refine OracleComp.IsCostBounded.mono (cost := fun _ => 1)
        (OracleComp.IsCostBounded.bind
          (OracleComp.IsCostBounded.mapM (n := 1) fun cmd _ =>
            OracleComp.IsCostBounded.query (Sum.inr (i, cmd)))
          fun _ => .pure _ 0) ?_
      have hlen := length_gmwCodePartyCmds_le n (wIn κ) (C κ).code i val
      rw [← gmwCircuitFamilyCap_eq_code] at hlen
      have hdiv : (C κ).code.2.length / n = wOut κ := by
        simp only [Circuit.code, List.length_ofFn, Nat.mul_div_right _ i.pos]
      simpa only [Nat.mul_one, Nat.add_zero, hdiv] using hlen
    · exact .pure _ _
  · refine OracleComp.IsCostBounded.mono (cost := fun _ => 1)
      (OracleComp.IsCostBounded.bind
        (OracleComp.IsCostBounded.mapM (n := 1) fun w _ =>
          OracleComp.IsCostBounded.query (Sum.inr (i, AuthGMWInput.queryOpen w)))
        fun _ => .pure _ 0) ?_
    have hdiv : (C κ).code.2.length / n = wOut κ := by
      simp only [Circuit.code, List.length_ofFn, Nat.mul_div_right _ i.pos]
    have hmul : wOut κ + 1 ≤ n * (wOut κ + 1) := Nat.le_mul_of_pos_left _ i.pos
    simp only [length_gmwCodePartyOpenWires, hdiv, Nat.mul_one, Nat.add_zero]
    omega
  · exact .pure _ _

/-- Whenever `p : Polynomial ℕ` bounds `gmwCircuitFamilyCap n wIn wOut C`,
`maliciousGMWCircuitFamilyHybrid` is call-bounded by `2 * p + Polynomial.C n`. -/
theorem maliciousGMWCircuitFamilyHybrid_polyBounded (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {p : Polynomial ℕ} (hp : ∀ κ, gmwCircuitFamilyCap n wIn wOut C κ ≤ p.eval κ) :
    (maliciousGMWCircuitFamilyHybrid n wIn wOut C).PolyBounded (2 * p + Polynomial.C n) := by
  intro κ _
  refine ⟨.pure _ _, fun q st =>
    (isQueryBounded_maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ q st).mono ?_⟩
  have hcap := gmwCapVal_eq n (wIn κ) (wOut κ) (C κ)
  have hle := hp κ
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C,
    gmwCircuitFamilyCap, Nat.mul_add, Nat.mul_one] at hle ⊢
  omega

/-- Whenever `p : Polynomial ℕ` bounds `gmwCircuitFamilyCap n wIn wOut C`, composing
`maliciousGMWCircuitFamilyHybrid` with `(fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol`
is call-bounded by `2 * p + Polynomial.C n + 1`. -/
theorem maliciousGMWCircuitFamilyHybrid_fAuthGMW_polyBounded (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {p : Polynomial ℕ} (hp : ∀ κ, gmwCircuitFamilyCap n wIn wOut C κ ≤ p.eval κ) :
    (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
      (fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol).PolyBounded
      (2 * p + Polynomial.C n + 1) := by
  simpa only [zero_add, mul_one, add_zero] using
    compose_polyBounded (maliciousGMWCircuitFamilyHybrid_polyBounded n wIn wOut C hp)
      (fAuthGMW_polyBounded n (gmwCircuitFamilyCap n wIn wOut C))

/-! ### Fixed-width `List Bool`-to-`BitString` adapters -/

/-- Lower a `List Bool` SFE environment with an arbitrary adversary control interface
`(AdvQ, AdvR)` to the fixed-width `BitString` SFE party interface `(wIn₀, wOut₀)`. Party
`.input v` queries of length `wIn₀` are forwarded via `BitString.ofList wIn₀`, wrong-length
`.input v` queries short-circuit locally to `none`, typed party outputs are embedded via
`sfeOutputOfBitString`, and adversary control queries pass through unchanged. -/
@[expose] def sfePartyToTypedEnv {n : ℕ} {AdvQ AdvR : Type} (wIn₀ wOut₀ : ℕ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :
    Environment n (SFEInput (BitString wIn₀)) (SFEOutput (BitString wOut₀)) AdvQ AdvR :=
  fun κ z =>
    ProbOracleComp.simulate (fun q =>
      match q with
      | .inl (i, x) =>
        match sfeInputToBitString? wIn₀ x with
        | some x' => Option.map sfeOutputOfBitString <$> queryParty i x'
        | none => pure none
      | .inr aq => queryAdv aq) (Z κ z)

/-- Statelessly adapt a circuit-family real-world adversary `A` (calling `GMWCircuitFamilyRealQ n`)
to the fixed-width typed real-world interface `GMWAuthRealQ n wIn₀` / `GMWAuthRealR n wOut₀`,
keeping `A`'s state and initialization unchanged. Corrupted-party `.inl (i, .input v)` queries with
`v.length = wIn₀` are forwarded via `BitString.ofList wIn₀`; wrong-length `.inl (i, .input v)`
queries short-circuit locally to `.inl none` without calling the typed oracle; `.inl (i, .query)`
and `.inr cq` are forwarded with replies mapped via
`Sum.map (Option.map sfeOutputOfBitString) _root_.id`. -/
@[expose] def gmwToTypedAdv (n wIn₀ wOut₀ : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR) :
    ExecAdversary n (SFEInput (BitString wIn₀)) (SFEOutput (BitString wOut₀))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR :=
  fun κ Cset =>
    let mapR : GMWAuthRealR n wOut₀ → GMWCircuitFamilyRealR n :=
      Sum.map (Option.map sfeOutputOfBitString) _root_.id
    { State := (A κ Cset).State
      init := (A κ Cset).init
      handle := fun q s =>
        ProbOracleComp.simulate (fun rq =>
          match rq with
          | .inl (i, x) =>
            match sfeInputToBitString? wIn₀ x with
            | some x' => mapR <$> queryNet (Sum.inl (i, x'))
            | none => pure (.inl none)
          | .inr cq => mapR <$> queryNet (Sum.inr cq))
          (((A κ Cset).handle q).run s) }

/-- Lower a dummy-adversary circuit-family real-world environment to the fixed-width typed
`GMWAuthRealQ n wIn₀` / `GMWAuthRealR n wOut₀` interface, translating both the honest party port and
the routed corrupted-party port via `sfeInputToBitString?` and `sfeOutputOfBitString` (short-
circuiting wrong-length `.input` queries to `none` / `.inl none`) and forwarding
`GMWAuthComposeNetQ n` queries unchanged. -/
@[expose] def gmwToTypedRealEnv {n : ℕ} (wIn₀ wOut₀ : ℕ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n)) :
    Environment n (SFEInput (BitString wIn₀)) (SFEOutput (BitString wOut₀))
      (GMWAuthRealQ n wIn₀) (GMWAuthRealR n wOut₀) :=
  fun κ z =>
    let mapR : GMWAuthRealR n wOut₀ → GMWCircuitFamilyRealR n :=
      Sum.map (Option.map sfeOutputOfBitString) _root_.id
    ProbOracleComp.simulate (fun q =>
      match q with
      | .inl (i, x) =>
        match sfeInputToBitString? wIn₀ x with
        | some x' => Option.map sfeOutputOfBitString <$> queryParty i x'
        | none => pure none
      | .inr (.inl (i, x)) =>
        match sfeInputToBitString? wIn₀ x with
        | some x' => mapR <$> queryAdv (Sum.inl (i, x'))
        | none => pure (.inl none)
      | .inr (.inr cq) => mapR <$> queryAdv (Sum.inr cq)) (Z κ z)

/-- Absorbing `gmwToTypedAdv n wIn₀ wOut₀ A` into `sfePartyToTypedEnv wIn₀ wOut₀ Z` equals applying
`gmwToTypedRealEnv wIn₀ wOut₀` to `absorbAdversary Cset A Z`. -/
theorem absorbAdversary_gmwToTypedAdv {n : ℕ} {AdvQ AdvR : Type} (wIn₀ wOut₀ : ℕ)
    (Cset : Finset (Fin n))
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :
    absorbAdversary Cset (gmwToTypedAdv n wIn₀ wOut₀ A) (sfePartyToTypedEnv wIn₀ wOut₀ Z) =
      gmwToTypedRealEnv wIn₀ wOut₀ (absorbAdversary Cset A Z) := by
  funext κ z
  dsimp only [absorbAdversary, sfePartyToTypedEnv, gmwToTypedRealEnv]
  refine Machine.link_simulate_left
    (liftAdversary (gmwToTypedAdv n wIn₀ wOut₀ A κ Cset))
    (liftAdversary (A κ Cset)) _root_.id _ _ (id_map _).symm (fun q s => ?_) (Z κ z)
  rcases q with ⟨i, x⟩ | aq
  · dsimp only [liftAdversary, Machine.liftRight, StateT.run, StateT.lift, queryParty]
    cases hx : sfeInputToBitString? wIn₀ x with
    | none =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, hx, pure_bind, map_pure]
      rfl
    | some x' =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, hx, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      rfl
  · dsimp only [liftAdversary, Machine.liftRight, gmwToTypedAdv, StateT.run, queryAdv]
    rw [Machine.runFrom_query, Prod.map_id, id_map]
    dsimp only [StateT.run]
    rw [Machine.liftRightProgram_eq_simulate, Machine.liftRightProgram_eq_simulate,
      ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    refine congrArg (ProbOracleComp.simulate · (((A κ Cset).handle aq).run s)) (funext fun rq => ?_)
    rcases rq with ⟨i, x⟩ | cq
    · cases hx : sfeInputToBitString? wIn₀ x <;>
        simp [queryNet, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, hx]
    · simp [queryNet, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]

/-! ### Hop 1: `fAuthGMWWord` to `fAuthGMW` -/

/-- **Hop 1 (`fAuthGMWWord` ↔ `fAuthGMW`):** replacing `fAuthGMWWord` with `fAuthGMW` inside
`maliciousGMWCircuitFamilyProtocol` preserves the exact `ProbComp.eval` execution distribution for
every party count `n` (including `n = 0`), adversary `A`, corruption set `Cset`, environment `Z`,
security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
        (fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol) A Cset Z κ z).eval := by
  rw [maliciousGMWCircuitFamilyProtocol, exec_eq_exec_dummy, exec_compose_dummy,
    exec_eq_exec_dummy (compose _ (fAuthGMW n _).toProtocol), exec_compose_dummy]
  exact eval_exec_fAuthGMWWord_eq n (gmwCircuitFamilyCap n wIn wOut C)
    (dummyAdversary n _ _) Cset _ κ z

/-! ### Hop 2: `List Bool` circuit-family hybrid to fixed-`κ` `maliciousGMWAuthProtocol` -/

private def codeWireCmd {n : ℕ} (wIn : ℕ) (i : Fin n) (val : List Bool) :
    ℕ × AuthGMWWireOp n → AuthGMWInput n
  | (w, .input owner) =>
    .commitInput w owner
      (if owner = i ∧ i.val * wIn ≤ w then val.getD (w - i.val * wIn) false else false)
  | (w, .gate g) => .gate w g

private def codeWireInVal {n : ℕ} (wIn : ℕ) (i : Fin n) (val : List Bool)
    (L : List (ℕ × AuthGMWWireOp n)) (s : AuthGMWState n) (w : ℕ) (j : Fin n) : Option Bool :=
  if j = i then
    match (L.find? (·.1 == w)).map Prod.snd with
    | some (.input owner) =>
      if i = owner then
        some (if owner = i ∧ i.val * wIn ≤ w then val.getD (w - i.val * wIn) false else false)
      else s.inputVal w i
    | _ => s.inputVal w i
  else s.inputVal w j

private theorem onInput_codeWireCmd {n : ℕ} (wIn : ℕ) (i : Fin n) (val : List Bool)
    (w₀ : ℕ) (op₀ : AuthGMWWireOp n) (s : AuthGMWState n)
    (hw₀ : w₀ < s.cap) (hop₀ : op₀.inBounds s.cap = true) (hf₀ : s.wireCmd w₀ i = none) :
    (s.onInput i (codeWireCmd wIn i val (w₀, op₀))).2 =
      { s with
        wireCmd := fun w j => if w = w₀ ∧ j = i then some op₀ else s.wireCmd w j
        inputVal := codeWireInVal wIn i val [(w₀, op₀)] s } := by
  have hfn : (s.wireCmd w₀ i).isNone = true := by simp [hf₀]
  cases op₀ with
  | input owner =>
    simp only [codeWireCmd, AuthGMWState.onInput, hw₀, hfn, and_self, ↓reduceIte,
      AuthGMWState.mk.injEq, true_and, and_true]
    funext w j
    by_cases hww : w = w₀ <;> by_cases hio : i = owner <;> by_cases hji : j = i <;>
      simp_all [codeWireInVal, Ne.symm]
  | gate g =>
    have hg : g.inBounds s.cap = true := hop₀
    simp only [codeWireCmd, AuthGMWState.onInput, hw₀, hg, hfn, and_self, ↓reduceIte,
      AuthGMWState.mk.injEq, true_and, and_true]
    funext w j
    by_cases hww : w = w₀ <;> by_cases hji : j = i <;> simp [codeWireInVal, hww, hji, Ne.symm]

private theorem foldl_codeWireCmd {n : ℕ} (wIn : ℕ) (i : Fin n) (val : List Bool)
    (L : List (ℕ × AuthGMWWireOp n)) (s : AuthGMWState n)
    (hbnd : ∀ p ∈ L, p.1 < s.cap ∧ p.2.inBounds s.cap = true)
    (hnodup : (L.map Prod.fst).Nodup) (hfree : ∀ p ∈ L, s.wireCmd p.1 i = none) :
    L.foldl (fun st p => (st.onInput i (codeWireCmd wIn i val p)).2) s =
      { s with
        wireCmd := fun w j =>
          if j = i then ((L.find? (·.1 == w)).map Prod.snd).elim (s.wireCmd w i) some
          else s.wireCmd w j
        inputVal := codeWireInVal wIn i val L s } := by
  induction L generalizing s with
  | nil =>
    cases s
    simp only [List.foldl_nil, List.find?_nil, Option.map_none, Option.elim_none,
      AuthGMWState.mk.injEq, true_and, and_true]
    exact ⟨funext₂ fun _ j => by by_cases h : j = i <;> simp [codeWireInVal, h],
      funext₂ fun _ j => by by_cases h : j = i <;> simp [h]⟩
  | cons hd rest ih =>
    rcases hd with ⟨w₀, op₀⟩
    obtain ⟨hnm, hnd⟩ := List.nodup_cons.mp (by simpa only [List.map_cons] using hnodup)
    have h0 := hbnd (w₀, op₀) List.mem_cons_self
    set s₁ : AuthGMWState n :=
      { s with
        wireCmd := fun w j => if w = w₀ ∧ j = i then some op₀ else s.wireCmd w j
        inputVal := codeWireInVal wIn i val [(w₀, op₀)] s }
    have hnone : rest.find? (·.1 == w₀) = none := List.find?_eq_none.mpr fun p hp h =>
      hnm (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp h⟩)
    rw [List.foldl_cons, onInput_codeWireCmd wIn i val w₀ op₀ s h0.1 h0.2
        (hfree _ List.mem_cons_self),
      ih s₁ (fun p hp => hbnd p (List.mem_cons_of_mem _ hp)) hnd fun p hp => by
        have hne : p.1 ≠ w₀ := fun h => hnm (List.mem_map.mpr ⟨p, hp, h⟩)
        simp [s₁, hne, hfree p (List.mem_cons_of_mem _ hp)]]
    simp only [s₁, AuthGMWState.mk.injEq, true_and, and_true]
    constructor <;> funext w j <;> by_cases hji : j = i <;> by_cases hww : w = w₀ <;>
      simp [codeWireInVal, hji, hww, hnone, Ne.symm]

/-- Exact `AuthGMWState` effect of folding a list of in-bounds `AuthGMWInput.openTo` commands from
party `i`: sets `openVote w r i := true` for every `(w, r) ∈ L` and leaves all other entries and
fields unchanged. -/
theorem foldl_openTo {n : ℕ} (i : Fin n) (L : List (ℕ × Fin n)) (s : AuthGMWState n)
    (hbnd : ∀ p ∈ L, p.1 < s.cap) :
    L.foldl (fun st p => (st.onInput i (.openTo p.1 p.2)).2) s =
      { s with openVote := fun w r j =>
          if j = i ∧ (w, r) ∈ L then true else s.openVote w r j } := by
  induction L generalizing s with
  | nil =>
    cases s
    simp
  | cons hd rest ih =>
    rcases hd with ⟨w₀, r₀⟩
    let s₁ : AuthGMWState n := { s with openVote := fun w r j =>
      if w = w₀ ∧ r = r₀ ∧ j = i then true else s.openVote w r j }
    have hs : (s.onInput i (.openTo w₀ r₀)).2 = s₁ := by
      simp [s₁, AuthGMWState.onInput, hbnd (w₀, r₀) List.mem_cons_self]
    rw [List.foldl_cons, hs, ih s₁ fun p hp => hbnd p (List.mem_cons_of_mem _ hp)]
    simp only [s₁, AuthGMWState.mk.injEq, true_and, and_true]
    funext w r j
    by_cases hji : j = i <;> by_cases hwr : w = w₀ ∧ r = r₀ <;> simp [hji, hwr]

private theorem codeWireInVal_gmwWireSpec {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (val : List Bool)
    {s : AuthGMWState n} (hin0 : ∀ w, s.inputVal w i = none) (w : ℕ) :
    codeWireInVal wIn i val (gmwWireSpec n wIn wOut C) s w i =
      if h : w < n * wIn then
        if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then
          some (BitString.ofList wIn val (finProdFinEquiv.symm ⟨w, h⟩).2)
        else none
      else none := by
  simp only [codeWireInVal, ↓reduceIte, ← gmwSpecOp_eq]
  by_cases hw : w < n * wIn
  · rw [gmwSpecOp_eq_some_iff.mpr (mem_gmwWireSpec_input_iff.mpr ⟨hw, rfl⟩), dite_eq_left hw]
    by_cases ho : (finProdFinEquiv.symm ⟨w, hw⟩).1 = i
    · have hdiv : w / wIn = i.val := by simpa [finProdFinEquiv] using congrArg Fin.val ho
      have hdm : i.val * wIn + w % wIn = w := by rw [← hdiv, Nat.mul_comm, Nat.div_add_mod]
      simp [Fin.ext_iff, hdiv, show i.val * wIn ≤ w by omega,
        show w - i.val * wIn = w % wIn by omega, BitString.ofList, finProdFinEquiv]
    · simp only [ho, Ne.symm ho, ↓reduceIte, hin0]
  · rw [dite_eq_right hw]
    match hspec : gmwSpecOp n wIn wOut C w with
    | some (.input _) =>
      exact absurd (mem_gmwWireSpec_input_iff.mp (gmwSpecOp_eq_some_iff.mp hspec)).1 hw
    | none | some (.gate _) => exact hin0 w

/-- Exact `AuthGMWState` effect of folding `gmwCodePartyCmds n wIn C.code i val` for a party `i`
with no prior wire commands, committed input bits, or opening votes at capacity
`gmwCapVal n wIn wOut C`: populates party `i`'s `wireCmd` with `gmwSpecOp`, its `inputVal` with
`BitString.ofList wIn val` on its owned input wires, and its `openVote` with membership in
`gmwPartyOpenWires`, leaving every other party and field untouched. -/
theorem foldl_gmwCodePartyCmds {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (val : List Bool)
    {s : AuthGMWState n} (hcap : s.cap = gmwCapVal n wIn wOut C)
    (hfree : ∀ w, s.wireCmd w i = none) (hin0 : ∀ w, s.inputVal w i = none)
    (hov0 : ∀ w r, s.openVote w r i = false) :
    (gmwCodePartyCmds n wIn C.code i val).foldl (fun st cmd => (st.onInput i cmd).2) s =
      { s with
        wireCmd := fun w j => if j = i then gmwSpecOp n wIn wOut C w else s.wireCmd w j
        inputVal := fun w j =>
          if j = i then
            if h : w < n * wIn then
              if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then
                some (BitString.ofList wIn val (finProdFinEquiv.symm ⟨w, h⟩).2)
              else none
            else none
          else s.inputVal w j
        openVote := fun w r j =>
          if j = i then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else s.openVote w r j } := by
  let opens : List (ℕ × Fin n) :=
    (List.finRange n).flatMap fun r => (gmwPartyOpenWires n wIn wOut C r).map (·, r)
  have hcmds : gmwCodePartyCmds n wIn C.code i val =
      (gmwWireSpec n wIn wOut C).map (codeWireCmd wIn i val) ++
        opens.map fun p => AuthGMWInput.openTo p.1 p.2 := by
    simp only [gmwCodePartyCmds, gmwCodeWireSpec_eq_gmwWireSpec,
      gmwCodePartyOpenWires_eq_gmwPartyOpenWires, opens, List.map_flatMap, List.map_map]
    rfl
  rw [hcmds, List.foldl_append, List.foldl_map, List.foldl_map,
    foldl_codeWireCmd wIn i val _ s (fun _ hp => hcap ▸ gmwWireSpec_inBounds hp)
      ((gmwWireSpec_sorted n wIn wOut C).imp Nat.ne_of_lt) (fun p _ => hfree p.1),
    foldl_openTo i opens _ (fun ⟨w, r⟩ hp => by
      simp only [opens, List.mem_flatMap, List.mem_finRange, List.mem_map, Prod.mk.injEq,
        true_and] at hp
      obtain ⟨_, _, hw, rfl, rfl⟩ := hp
      exact hcap ▸ gmwPartyOpenWires_lt_cap hw)]
  simp only [AuthGMWState.mk.injEq, true_and, and_true]
  refine ⟨funext₂ fun w j => ?_, funext₂ fun w j => ?_, funext fun w => funext₂ fun r j => ?_⟩
  · by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, codeWireInVal_gmwWireSpec C j val hin0 w]
    · simp only [codeWireInVal, hji, ↓reduceIte]
  · by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, ← gmwSpecOp_eq, hfree]
      cases gmwSpecOp n wIn wOut C w <;> rfl
    · simp only [hji, ↓reduceIte]
  · by_cases hji : j = i <;> simp [opens, hji, hov0]

/-- On any `AuthGMWState n` at capacity `gmwCapVal n wIn wOut C` whose wires opened to party `i`
carry defined values, `gmwDecodeOpenReplies` applied to the `queryOpen` replies on
`gmwPartyOpenWires n wIn wOut C i` matches `gmwDecodedOpenOut` embedded via
`sfeOutputOfBitString`. -/
theorem gmwDecodeOpenReplies_eq_gmwDecodedOpenOut {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hdef : ∀ w, a.opened w i = true → (a.wires w).isSome = true) :
    gmwDecodeOpenReplies
        ((gmwPartyOpenWires n wIn wOut C i).map fun w => (a.onInput i (.queryOpen w)).1) =
      (gmwDecodedOpenOut n wIn wOut C i a).map sfeOutputOfBitString := by
  set ws := gmwPartyOpenWires n wIn wOut C i
  have hne : ws.isEmpty = false := by simp [ws, gmwPartyOpenWires_eq]
  by_cases hall : ∀ w ∈ ws, a.opened w i = true
  · have hopen : ∀ w ∈ ws,
        (a.onInput i (.queryOpen w)).1 = some (.opened ((a.wires w).getD false)) := fun w hw => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdef w (hall w hw))
      simp [AuthGMWState.onInput, hcap ▸ gmwPartyOpenWires_lt_cap hw, hall w hw, hb]
    have hallB : (ws.map fun w => (a.onInput i (.queryOpen w)).1).all
        (fun r => r == some (.opened false) || r == some (.opened true)) = true :=
      List.all_eq_true.mpr fun _ hr => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
        rw [hopen w hw]
        cases (a.wires w).getD false <;> rfl
    rw [gmwDecodedOpenOut_eq_output
      (y := fun j => (a.wires (gmwOutWire n wIn wOut C i j)).getD false) hall fun j => by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
          (hdef _ (hall _ (mem_gmwPartyOpenWires_iff.mpr (.inr ⟨j, rfl⟩))))
        simp [hb]]
    simp only [gmwDecodeOpenReplies, List.isEmpty_map, hne, Bool.not_false, hallB, Bool.and_self,
      ↓reduceIte, Option.map_some, sfeOutputOfBitString]
    congr 2
    rw [← List.map_tail, show ws.tail = (List.finRange wOut).map (gmwOutWire n wIn wOut C i) by
      simp [ws, gmwPartyOpenWires_eq], List.map_map, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun j _ => ?_
    dsimp only [Function.comp_apply]
    rw [hopen _ (mem_gmwPartyOpenWires_iff.mpr (.inr ⟨j, rfl⟩))]
    cases (a.wires (gmwOutWire n wIn wOut C i j)).getD false <;> rfl
  · rw [gmwDecodedOpenOut_of_not_all hall]
    push Not at hall
    obtain ⟨w₀, hw₀, hop₀⟩ := hall
    have hr₀ : (a.onInput i (.queryOpen w₀)).1 = if a.aborted then some .aborted else none := by
      cases hab : a.aborted <;> simp [AuthGMWState.onInput, hop₀, hab]
    have hnotAll : (ws.map fun w => (a.onInput i (.queryOpen w)).1).all
        (fun r => r == some (.opened false) || r == some (.opened true)) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h0 := List.all_eq_true.mp h _ (List.mem_map_of_mem hw₀)
        rw [hr₀] at h0
        cases a.aborted <;> simp at h0
    simp only [gmwDecodeOpenReplies, hnotAll, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases hab : a.aborted
    · have hnoAb : (ws.map fun w => (a.onInput i (.queryOpen w)).1).any
          (· == some .aborted) = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨_, hr, heq⟩ := List.any_eq_true.mp h
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
        dsimp only [AuthGMWState.onInput] at heq
        split_ifs at heq with _ h2
        · cases a.wires w <;> simp at heq
        · simp [hab] at h2
        · simp at heq
      simp [hnoAb]
    · have hyes : (ws.map fun w => (a.onInput i (.queryOpen w)).1).any
          (· == some .aborted) = true :=
        List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw₀, by simp [hr₀, hab]⟩
      simp [hyes, sfeOutputOfBitString]

private theorem fAuthGMW_routed_handle_inl_notMem {n : ℕ} {cap : ℕ → ℕ}
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset)
    (cmd : AuthGMWInput n) (a : AuthGMWState n) :
    ((corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).handle (.inl (i, cmd))).run a =
      pure (a.onInput i cmd) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  exact ProbOracleComp.sample_pure _

private theorem runFrom_mapM_party_notMem {n : ℕ} {cap : ℕ → ℕ}
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset)
    (xs : List (AuthGMWInput n)) (a : AuthGMWState n) :
    ∃ rs : List (Option AuthGMWOutput),
      (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
        (liftParty (xs.mapM fun cmd =>
          ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd))) a =
        pure (rs, xs.foldl (fun s cmd => (s.onInput i cmd).2) a) := by
  induction xs generalizing a with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    obtain ⟨rs, hrs⟩ := ih (a.onInput i x).2
    refine ⟨(a.onInput i x).1 :: rs, ?_⟩
    simp only [List.mapM_cons, List.foldl_cons]
    uc_norm [fAuthGMW_routed_handle_inl_notMem κ Cset hi, hrs]

private theorem runFrom_mapM_queryOpen_notMem {n : ℕ} {cap : ℕ → ℕ}
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset)
    (ws : List ℕ) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (ws.mapM fun w =>
        ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput)
          (i, .queryOpen w))) a =
      pure (ws.map fun w => (a.onInput i (.queryOpen w)).1, a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.mapM_cons, List.map_cons]
    uc_norm [fAuthGMW_routed_handle_inl_notMem κ Cset hi, a.onInput_queryOpen_snd i w, ih]

private theorem runFrom_mapM_party_mem {n : ℕ} {α : Type} {cap : ℕ → ℕ}
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∈ Cset)
    (f : α → AuthGMWInput n) (xs : List α) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (xs.mapM fun x =>
        ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, f x))) a =
      pure (List.replicate xs.length none, a) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, List.length_cons, List.replicate_succ]
    uc_norm [corruptRouter_handle_inl_of_mem _ _ hi, ih]

private structure GMWBridgeInv {n : ℕ} (M : ℕ) (Cset : Finset (Fin n))
    (st₁ st₂ : Fin n → Bool) (a : AuthGMWState n) : Prop where
  cap_eq : a.cap = M
  st_honest : ∀ h ∉ Cset, st₁ h = st₂ h
  cmd_free : ∀ h ∉ Cset, st₁ h = false → ∀ w, a.wireCmd w h = none
  in_free : ∀ h ∉ Cset, st₁ h = false → ∀ w, a.inputVal w h = none
  ov_free : ∀ h ∉ Cset, st₁ h = false → ∀ w r, a.openVote w r h = false
  opened_def : ∀ w r, a.opened w r = true → (a.wires w).isSome = true

private theorem GMWBridgeInv.keep_honest {n M : ℕ} {Cset : Finset (Fin n)}
    {st₁ st₂ st₁' st₂' : Fin n → Bool} {a : AuthGMWState n}
    (hI : GMWBridgeInv M Cset st₁ st₂ a)
    (h1 : ∀ h ∉ Cset, st₁' h = st₁ h) (h2 : ∀ h ∉ Cset, st₂' h = st₂ h) :
    GMWBridgeInv M Cset st₁' st₂' a :=
  ⟨hI.cap_eq, fun h hh => (h1 h hh).trans ((hI.st_honest h hh).trans (h2 h hh).symm),
    fun h hh hs => hI.cmd_free h hh ((h1 h hh).symm.trans hs),
    fun h hh hs => hI.in_free h hh ((h1 h hh).symm.trans hs),
    fun h hh hs => hI.ov_free h hh ((h1 h hh).symm.trans hs), hI.opened_def⟩

private theorem GMWBridgeInv.onInput_corrupt {n M : ℕ} {Cset : Finset (Fin n)}
    {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n} (hI : GMWBridgeInv M Cset st₁ st₂ a)
    {i : Fin n} (hi : i ∈ Cset) (x : AuthGMWInput n) :
    GMWBridgeInv M Cset st₁ st₂ (a.onInput i x).2 := by
  obtain ⟨hc, hw, ho, _, hcmd, hin, hov, _, _⟩ := AuthGMWState.onInput_frame i x a
  have hne : ∀ {h}, h ∉ Cset → h ≠ i := fun hh heq => hh (heq ▸ hi)
  exact ⟨hc.trans hI.cap_eq, hI.st_honest,
    fun h hh hs w => (hcmd w h (hne hh)).trans (hI.cmd_free h hh hs w),
    fun h hh hs w => (hin w h (hne hh)).trans (hI.in_free h hh hs w),
    fun h hh hs w r => (hov w r h (hne hh)).trans (hI.ov_free h hh hs w r),
    fun w r hr => hw ▸ hI.opened_def w r (ho ▸ hr)⟩

private theorem GMWBridgeInv.onSubmit_honest {n M : ℕ} {Cset : Finset (Fin n)}
    {st₁ st₂ : Fin n → Bool} {a a' : AuthGMWState n} (hI : GMWBridgeInv M Cset st₁ st₂ a)
    (i : Fin n) (hc : a'.cap = a.cap) (hw : a'.wires = a.wires) (ho : a'.opened = a.opened)
    (hcmd : ∀ w j, j ≠ i → a'.wireCmd w j = a.wireCmd w j)
    (hin : ∀ w j, j ≠ i → a'.inputVal w j = a.inputVal w j)
    (hov : ∀ w r j, j ≠ i → a'.openVote w r j = a.openVote w r j) :
    GMWBridgeInv M Cset (Function.update st₁ i true) (Function.update st₂ i true) a' := by
  have hne : ∀ {h}, Function.update st₁ i true h = false → h ≠ i := fun hf heq => by
    subst heq
    simp at hf
  exact ⟨hc.trans hI.cap_eq,
    fun h hh => by by_cases hhi : h = i <;> simp [hhi, hI.st_honest h hh],
    fun h hh hf w => (hcmd w h (hne hf)).trans (hI.cmd_free h hh (by simpa [hne hf] using hf) w),
    fun h hh hf w => (hin w h (hne hf)).trans (hI.in_free h hh (by simpa [hne hf] using hf) w),
    fun h hh hf w r => (hov w r h (hne hf)).trans
      (hI.ov_free h hh (by simpa [hne hf] using hf) w r),
    fun w r hr => hw ▸ hI.opened_def w r (ho ▸ hr)⟩

private theorem GMWBridgeInv.onBackdoor {n M : ℕ} {Cset : Finset (Fin n)}
    {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n} (hI : GMWBridgeInv M Cset st₁ st₂ a)
    (bq : AuthGMWBackQ n) : GMWBridgeInv M Cset st₁ st₂ (a.onBackdoor bq).2 := by
  obtain ⟨hc, hcmd, hin, hov⟩ := AuthGMWState.onBackdoor_fields bq a
  refine ⟨hc.trans hI.cap_eq, hI.st_honest, fun h hh hs w => hcmd ▸ hI.cmd_free h hh hs w,
    fun h hh hs w => hin ▸ hI.in_free h hh hs w, fun h hh hs w r => hov ▸ hI.ov_free h hh hs w r,
    fun w r hr => ?_⟩
  cases bq with
  | deliverWire w₀ op =>
    dsimp only [AuthGMWState.onBackdoor] at hr ⊢
    split_ifs at hr ⊢
    · cases hev : a.evalWireOp w₀ op <;> simp only [hev] at hr ⊢
      · exact hI.opened_def w r hr
      · by_cases hww : w = w₀ <;> simp [hww, hI.opened_def w r hr]
    · exact hI.opened_def w r hr
  | deliverOpen w₀ r₀ =>
    dsimp only [AuthGMWState.onBackdoor] at hr ⊢
    split_ifs at hr ⊢ with hcond
    · by_cases hwr : w = w₀ ∧ r = r₀
      · exact hwr.1 ▸ hcond.2.2.1
      · exact hI.opened_def w r (by simpa [hwr] using hr)
    · exact hI.opened_def w r hr
  | queryWire _ _ | queryOpen _ _ | abort =>
    dsimp only [AuthGMWState.onBackdoor] at hr ⊢
    split_ifs at hr ⊢ <;> exact hI.opened_def w r hr

/-- Statically routed `fAuthGMW`-composed execution machine for `maliciousGMWCircuitFamilyHybrid` at
security parameter `κ` and corruption set `Cset`, mirroring `gmwRealMachine`. -/
abbrev gmwCircuitFamilyAuthMachine (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol κ Cset)

private theorem runFrom_map_query_eq {ι α : Type} {E : ι → Type}
    {M : Machine OracleSpec.empty E} {q : ι} {s s' : M.State} {r : E q}
    (h : (M.handle q).run s = pure (r, s')) (f : E q → α) :
    M.runFrom (f <$> ProbOracleComp.query q) s = pure (f r, s') := by
  rw [Machine.runFrom_map, Machine.runFrom_query, h, map_pure]
  rfl

private theorem gmwFam_handle_inl_notMem {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (List Bool))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (st, a) =
      (fun ((r, st'), a') => (r, (st', a'))) <$>
        (corruptRouter Cset
          ((fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ
            (.inl (i, x))).run st)) a := by
  dsimp only [gmwCircuitFamilyAuthMachine]
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  rfl

private theorem gmwFam_handle_inr_inr_inr {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (sq : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (st : Fin n → Bool) (a : AuthGMWState n)
    {sr : RoutedNetR AuthGMWOutput (AuthGMWBackR n)} {a' : AuthGMWState n}
    (h : ((corruptRouter Cset
        ((fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol κ Cset)).handle
        (.inr sq)).run a = pure (sr, a')) :
    ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr sq)))).run (st, a) =
      pure (.inr (.inr sr), (st, a')) := by
  dsimp only [gmwCircuitFamilyAuthMachine]
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [compose, Machine.comp, hybridWrap, hybridWrapWith, StateT.run, StateT.lift]
  uc_norm [h]

/-- Honest-party valid-length `.input val` transition on `gmwCircuitFamilyAuthMachine`: returns
`none` and is a no-op when `st i = true`, and otherwise sets `st i := true` and folds
`gmwCodePartyCmds n (wIn κ) (C κ).code i val` into the `AuthGMWState`. -/
theorem gmwCircuitFamilyAuthMachine_handle_inl_notMem_input {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset) {val : List Bool}
    (hlen : val.length = wIn κ) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle (.inl (i, .input val))).run (st, a) =
      if st i then pure (none, (st, a))
      else pure (none, (Function.update st i true,
        (gmwCodePartyCmds n (wIn κ) (C κ).code i val).foldl
          (fun s cmd => (s.onInput i cmd).2) a)) := by
  cases hs : st i with
  | true =>
    simp only [↓reduceIte, gmwFam_handle_inl_notMem _ _ _ _ _ hi,
      maliciousGMWCircuitFamilyHybridHandle_input_of_submitted _ _ _ _ _ i val hs]
    uc_norm
  | false =>
    obtain ⟨_, hrs⟩ := runFrom_mapM_party_notMem (cap := gmwCircuitFamilyCap n wIn wOut C)
      κ Cset hi (gmwCodePartyCmds n (wIn κ) (C κ).code i val) a
    rw [gmwFam_handle_inl_notMem _ _ _ _ _ hi]
    dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
    simp only [decide_eq_true hlen, hs, Bool.not_false, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte]
    uc_norm [hrs]

/-- Honest-party `.query` transition on `gmwCircuitFamilyAuthMachine`: polls
`gmwPartyOpenWires n (wIn κ) (wOut κ) (C κ) i` without modifying `(st, a)` and returns
`gmwDecodeOpenReplies` of the `queryOpen` replies. -/
theorem gmwCircuitFamilyAuthMachine_handle_inl_notMem_query {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset)
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle (.inl (i, .query))).run (st, a) =
      pure (gmwDecodeOpenReplies ((gmwPartyOpenWires n (wIn κ) (wOut κ) (C κ) i).map fun w =>
        (a.onInput i (.queryOpen w)).1), (st, a)) := by
  rw [gmwFam_handle_inl_notMem _ _ _ _ _ hi]
  dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
  uc_norm [runFrom_mapM_queryOpen_notMem κ Cset hi]
  rw [gmwCodePartyOpenWires_eq_gmwPartyOpenWires]
  rfl

private theorem gmwFam_handle_inr_inl_mem {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (List Bool))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run (st, a) =
      (fun ((r, st'), a') => ((.inl r : GMWCircuitFamilyRealR n), (st', a'))) <$>
        (corruptRouter Cset
          ((fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ
            (.inl (i, x))).run st)) a := by
  dsimp only [gmwCircuitFamilyAuthMachine]
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [compose, Machine.comp, hybridWrap, hybridWrapWith,
    maliciousGMWCircuitFamilyHybrid, StateT.run]
  uc_norm

/-- Routed corrupted-party outer-port transition on `gmwCircuitFamilyAuthMachine`: because the
inner `corruptRouter` drops subroutine calls from `i ∈ Cset` to `none` (and the outer router drops
calls for `i ∉ Cset`), every `.inr (.inl (i, x))` query (including wrong-length `.input` payloads)
returns `.inl none`, leaves `AuthGMWState` unchanged, and preserves every honest party's submission
flag. -/
theorem gmwCircuitFamilyAuthMachine_handle_inr_inl {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (i : Fin n) (x : SFEInput (List Bool))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ∃ st', (∀ h ∉ Cset, st' h = st h) ∧
      ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run (st, a) =
        pure (.inl none, (st', a)) := by
  by_cases hi : i ∈ Cset
  · cases x with
    | input val =>
      by_cases hc : (decide (val.length = wIn κ) && !st i) = true
      · refine ⟨Function.update st i true,
          fun h hh => Function.update_of_ne (fun heq : h = i => hh (heq ▸ hi)) _ _, ?_⟩
        rw [gmwFam_handle_inr_inl_mem _ _ _ _ _ hi]
        dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
        rw [ite_eq_left hc]
        uc_norm [runFrom_mapM_party_mem κ Cset hi (fun cmd => cmd)]
      · refine ⟨st, fun _ _ => rfl, ?_⟩
        rw [gmwFam_handle_inr_inl_mem _ _ _ _ _ hi]
        dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
        rw [ite_eq_right hc]
        uc_norm
    | query =>
      refine ⟨st, fun _ _ => rfl, ?_⟩
      rw [gmwFam_handle_inr_inl_mem _ _ _ _ _ hi]
      dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
      uc_norm [runFrom_mapM_party_mem κ Cset hi AuthGMWInput.queryOpen]
      have hdec : gmwDecodeOpenReplies
          (List.replicate (gmwCodePartyOpenWires n (wIn κ) (C κ).code i).length none) = none := by
        simp [gmwDecodeOpenReplies, length_gmwCodePartyOpenWires, List.replicate_succ]
      rw [hdec]
      rfl
  · exact ⟨st, fun _ _ => rfl, by
      dsimp only [gmwCircuitFamilyAuthMachine]
      rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      rfl⟩

private def gmwRealQueryToTyped {n : ℕ} (wIn₀ wOut₀ : ℕ) :
    (q : (Fin n × SFEInput (List Bool)) ⊕ GMWCircuitFamilyRealQ n) →
      ProbOracleComp (execSpec n (SFEInput (BitString wIn₀)) (SFEOutput (BitString wOut₀))
        (GMWAuthRealQ n wIn₀) (GMWAuthRealR n wOut₀))
        (execSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) q)
  | .inl (i, x) =>
    match sfeInputToBitString? wIn₀ x with
    | some x' => Option.map sfeOutputOfBitString <$> queryParty i x'
    | none => pure none
  | .inr (.inl (i, x)) =>
    match sfeInputToBitString? wIn₀ x with
    | some x' => Sum.map (Option.map sfeOutputOfBitString) _root_.id <$> queryAdv (Sum.inl (i, x'))
    | none => pure (.inl none)
  | .inr (.inr cq) =>
    Sum.map (Option.map sfeOutputOfBitString) _root_.id <$> queryAdv (Sum.inr cq)

private abbrev GMWStepMatch {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n))
    (q : (Fin n × SFEInput (List Bool)) ⊕ GMWCircuitFamilyRealQ n)
    (st₁ st₂ : Fin n → Bool) (a : AuthGMWState n) : Prop :=
  ∃ r st₁' st₂' a',
    ((gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset).handle q).run (st₁, a) =
      pure (r, (st₁', a')) ∧
    (gmwRealMachine n (wIn κ) (wOut κ) (C κ) κ Cset).runFrom
      (gmwRealQueryToTyped (wIn κ) (wOut κ) q)
      (gmwRealState (C κ) κ Cset st₂ a) =
      pure (r, gmwRealState (C κ) κ Cset st₂' a') ∧
    GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁' st₂' a'

private theorem gmwFam_step_honest_input {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset) {val : List Bool}
    (hlen : val.length = wIn κ) {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n}
    (hI : GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁ st₂ a) :
    GMWStepMatch wIn wOut C κ Cset (.inl (i, .input val)) st₁ st₂ a := by
  have hstEq := hI.st_honest i hi
  have hF := gmwCircuitFamilyAuthMachine_handle_inl_notMem_input wIn wOut C κ Cset hi hlen st₁ a
  obtain ⟨a', hR, haT, haF⟩ := gmwRealMachine_handle_inl_notMem_input (C κ) κ Cset hi
    (BitString.ofList (wIn κ) val) st₂ a hI.cap_eq (fun hs => hI.cmd_free i hi (hstEq.trans hs))
    (fun hs => hI.in_free i hi (hstEq.trans hs)) (fun hs => hI.ov_free i hi (hstEq.trans hs))
  cases hs1 : st₁ i with
  | true =>
    have hs2 := hstEq.symm.trans hs1
    refine ⟨none, st₁, st₂, a, ?_, ?_, hI⟩
    · rw [hF, ite_eq_left hs1]
      rfl
    · simp only [gmwRealQueryToTyped, sfeInputToBitString?, hlen, ↓reduceIte]
      exact runFrom_map_query_eq (by rw [hR, ite_eq_left hs2, haT hs2])
        (Option.map sfeOutputOfBitString)
  | false =>
    have hs2 := hstEq.symm.trans hs1
    obtain ⟨hc, hw, ho, hab, hca, _, hcmd, hin, hov⟩ := haF hs2
    have haEq : (gmwCodePartyCmds n (wIn κ) (C κ).code i val).foldl
        (fun st cmd => (st.onInput i cmd).2) a = a' := by
      rw [foldl_gmwCodePartyCmds (C κ) i val hI.cap_eq
        (hI.cmd_free i hi hs1) (hI.in_free i hi hs1) (hI.ov_free i hi hs1)]
      cases a'
      simp only [AuthGMWState.mk.injEq]
      exact ⟨hc.symm, hw.symm, funext₂ fun w j => (hin w j).symm,
        funext₂ fun w j => (hcmd w j).symm, funext fun w => funext₂ fun r j => (hov w r j).symm,
        ho.symm, hab.symm, hca.symm⟩
    refine ⟨none, Function.update st₁ i true, Function.update st₂ i true, a', ?_, ?_,
      hI.onSubmit_honest i hc hw ho (fun w j hj => by simp [hcmd, hj])
        (fun w j hj => by simp [hin, hj]) (fun w r j hj => by simp [hov, hj])⟩
    · rw [hF, ite_eq_right (by simp [hs1]), haEq]
      rfl
    · simp only [gmwRealQueryToTyped, sfeInputToBitString?, hlen, ↓reduceIte]
      exact runFrom_map_query_eq (by rw [hR, ite_eq_right (by simp [hs2])])
        (Option.map sfeOutputOfBitString)

private theorem gmwFam_step_inl_corrupt {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (List Bool))
    {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n}
    (hI : GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁ st₂ a) :
    GMWStepMatch wIn wOut C κ Cset (.inl (i, x)) st₁ st₂ a := by
  refine ⟨none, st₁, st₂, a, by
    dsimp only [gmwCircuitFamilyAuthMachine]
    rw [corruptRouter_handle_inl_of_mem _ _ hi]
    rfl, ?_, hI⟩
  cases hx : sfeInputToBitString? (wIn κ) x with
  | none => simp [gmwRealQueryToTyped, hx]
  | some x' =>
    simp only [gmwRealQueryToTyped, hx]
    exact runFrom_map_query_eq (gmwRealMachine_handle_inl_mem (C κ) κ Cset hi x' st₂ a)
      (Option.map sfeOutputOfBitString)

private theorem gmwFam_step_inl_honest {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (List Bool))
    {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n}
    (hI : GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁ st₂ a) :
    GMWStepMatch wIn wOut C κ Cset (.inl (i, x)) st₁ st₂ a := by
  cases x with
  | input val =>
    by_cases hlen : val.length = wIn κ
    · exact gmwFam_step_honest_input wIn wOut C κ Cset hi hlen hI
    · refine ⟨none, st₁, st₂, a, ?_, by simp [gmwRealQueryToTyped, sfeInputToBitString?, hlen], hI⟩
      rw [gmwFam_handle_inl_notMem _ _ _ _ _ hi,
        maliciousGMWCircuitFamilyHybridHandle_input_of_length_ne _ _ _ _ _ i hlen st₁]
      uc_norm
  | query =>
    refine ⟨_, st₁, st₂, a, ?_, runFrom_map_query_eq (gmwRealMachine_handle_inl_notMem_query (C κ) κ
      Cset hi st₂ a hI.cap_eq fun w _ => hI.opened_def w i) (Option.map sfeOutputOfBitString), hI⟩
    rw [gmwCircuitFamilyAuthMachine_handle_inl_notMem_query wIn wOut C κ Cset hi,
      gmwDecodeOpenReplies_eq_gmwDecodedOpenOut (C κ) i a hI.cap_eq fun w => hI.opened_def w i]
    rfl

private theorem gmwFam_step_inr_inl {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (i : Fin n) (x : SFEInput (List Bool))
    {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n}
    (hI : GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁ st₂ a) :
    GMWStepMatch wIn wOut C κ Cset (.inr (.inl (i, x))) st₁ st₂ a := by
  obtain ⟨st₁', h1, hF⟩ := gmwCircuitFamilyAuthMachine_handle_inr_inl wIn wOut C κ Cset i x st₁ a
  cases hx : sfeInputToBitString? (wIn κ) x with
  | none =>
    exact ⟨.inl none, st₁', st₂, a, hF, by simp [gmwRealQueryToTyped, hx],
      hI.keep_honest h1 fun _ _ => rfl⟩
  | some x' =>
    obtain ⟨st₂', h2, hR⟩ := gmwRealMachine_handle_inr_inl (C κ) κ Cset i x' st₂ a
    refine ⟨.inl none, st₁', st₂', a, hF, ?_, hI.keep_honest h1 h2⟩
    simp only [gmwRealQueryToTyped, hx]
    exact runFrom_map_query_eq hR (Sum.map (Option.map sfeOutputOfBitString) _root_.id)

private theorem gmwFam_step_inr_sub_of {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (sq : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    {st₁ st₂ : Fin n → Bool} {a a' : AuthGMWState n}
    {sr : RoutedNetR AuthGMWOutput (AuthGMWBackR n)}
    (h1 : ((corruptRouter Cset ((fAuthGMW n
      (gmwCircuitFamilyCap n wIn wOut C)).toProtocol κ Cset)).handle (.inr sq)).run a =
      pure (sr, a'))
    (h2 : ((gmwRealMachine n (wIn κ) (wOut κ) (C κ) κ Cset).handle (.inr (.inr (.inr sq)))).run
      (gmwRealState (C κ) κ Cset st₂ a) =
      pure (.inr (.inr sr), gmwRealState (C κ) κ Cset st₂ a'))
    (hI' : GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁ st₂ a') :
    GMWStepMatch wIn wOut C κ Cset (.inr (.inr (.inr sq))) st₁ st₂ a :=
  ⟨.inr (.inr sr), st₁, st₂, a', gmwFam_handle_inr_inr_inr _ _ _ _ _ sq st₁ a h1,
    runFrom_map_query_eq h2 (Sum.map (Option.map sfeOutputOfBitString) _root_.id), hI'⟩

private theorem gmwFam_step_inr_sub {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (sq : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    {st₁ st₂ : Fin n → Bool} {a : AuthGMWState n}
    (hI : GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset st₁ st₂ a) :
    GMWStepMatch wIn wOut C κ Cset (.inr (.inr (.inr sq))) st₁ st₂ a := by
  rcases sq with ⟨i, x⟩ | bq
  · have hR := gmwRealMachine_handle_inr_inr_inr_inl (C κ) κ Cset i x st₂ a
    by_cases hi : i ∈ Cset
    · refine gmwFam_step_inr_sub_of wIn wOut C κ Cset _ ?_ (by rw [hR, ite_eq_left hi])
        (hI.onInput_corrupt hi x)
      rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
      rfl
    · refine gmwFam_step_inr_sub_of wIn wOut C κ Cset _ ?_ (by rw [hR, ite_eq_right hi]) hI
      rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · refine gmwFam_step_inr_sub_of wIn wOut C κ Cset _ ?_
      (gmwRealMachine_handle_inr_inr_inr_inr (C κ) κ Cset bq st₂ a) (hI.onBackdoor bq)
    rw [corruptRouter_handle_inr_inr]
    rfl

private theorem runFrom_fst_eq_simulate_of_rel {ι₁ ι₂ α : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    (M₁ : Machine OracleSpec.empty E₁) (M₂ : Machine OracleSpec.empty E₂)
    (σ : (q : ι₁) → ProbOracleComp E₂ (E₁ q)) (R : M₁.State → M₂.State → Prop)
    (hstep : ∀ q s₁ s₂, R s₁ s₂ → ∃ r s₁' s₂',
      (M₁.handle q).run s₁ = pure (r, s₁') ∧ M₂.runFrom (σ q) s₂ = pure (r, s₂') ∧ R s₁' s₂')
    (prog : ProbOracleComp E₁ α) :
    ∀ s₁ s₂, R s₁ s₂ →
      Prod.fst <$> M₁.runFrom prog s₁ =
        Prod.fst <$> M₂.runFrom (ProbOracleComp.simulate σ prog) s₂ := by
  induction prog using ProbOracleComp.induction with
  | pure _ => exact fun _ _ _ => rfl
  | sample_bind _ _ ih =>
    intro s₁ s₂ hR
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, map_bind]
    exact bind_congr fun u => ih u s₁ s₂ hR
  | query_bind q _ ih =>
    intro s₁ s₂ hR
    obtain ⟨r, s₁', s₂', h1, h2, hR'⟩ := hstep q s₁ s₂ hR
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind,
      Machine.runFrom_query, h1, h2, pure_bind]
    exact ih r s₁' s₂' hR'

/-- **Hop 2 (`List Bool` circuit-family hybrid ↔ fixed-`κ` `maliciousGMWAuthProtocol`):** at every
fixed security parameter `κ`, executing `maliciousGMWCircuitFamilyHybrid` composed with
`fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)` against any `(A, Z)` produces the exact same
`ProbComp.eval` output distribution as executing the fixed-circuit
`maliciousGMWAuthProtocol n (wIn κ) (wOut κ) (C κ)` against
`gmwToTypedAdv n (wIn κ) (wOut κ) A` and `sfePartyToTypedEnv (wIn κ) (wOut κ) Z` (for every `n : ℕ`,
including `n = 0`, and including environments or adversaries sending wrong-length inputs). -/
theorem eval_exec_maliciousGMWCircuitFamily_fAuthGMW_eq_typed (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
        (fAuthGMW n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol) A Cset Z κ z).eval =
      (exec (maliciousGMWAuthProtocol n (wIn κ) (wOut κ) (C κ))
        (gmwToTypedAdv n (wIn κ) (wOut κ) A) Cset
        (sfePartyToTypedEnv (wIn κ) (wOut κ) Z) κ z).eval := by
  rw [exec_eq_exec_dummy, exec_eq_exec_dummy (maliciousGMWAuthProtocol _ _ _ _),
    absorbAdversary_gmwToTypedAdv, exec_dummyAdversary, exec_dummyAdversary]
  refine congrArg (fun p => (Machine.closeProgram p).eval) ?_
  let M₁ := gmwCircuitFamilyAuthMachine n wIn wOut C κ Cset
  let M₂ := gmwRealMachine n (wIn κ) (wOut κ) (C κ) κ Cset
  let a₀ : AuthGMWState n :=
    { cap := gmwCapVal n (wIn κ) (wOut κ) (C κ), canAbort := decide Cset.Nonempty }
  have hinit₁ : M₁.init = pure ((fun _ : Fin n => false), a₀) := by
    dsimp only [M₁, gmwCircuitFamilyAuthMachine, corruptRouter, compose, Machine.comp, hybridWrap,
      hybridWrapWith, maliciousGMWCircuitFamilyHybrid, IdealFunctionality.toProtocol, fAuthGMW,
      gmwCircuitFamilyCap, a₀]
    simp only [pure_bind]
  change M₁.link (absorbAdversary Cset A Z κ z) =
    M₂.link (ProbOracleComp.simulate (gmwRealQueryToTyped (wIn κ) (wOut κ))
      (absorbAdversary Cset A Z κ z))
  simp only [Machine.link, hinit₁, show M₂.init = pure (gmwRealState (C κ) κ Cset (fun _ => false)
      a₀) from gmwRealMachine_init (C κ) κ Cset, ProbOracleComp.sample_pure, pure_bind]
  refine runFrom_fst_eq_simulate_of_rel M₁ M₂ (gmwRealQueryToTyped (wIn κ) (wOut κ))
    (fun s₁ s₂ => ∃ st₂, s₂ = gmwRealState (C κ) κ Cset st₂ s₁.2 ∧
      GMWBridgeInv (gmwCapVal n (wIn κ) (wOut κ) (C κ)) Cset s₁.1 st₂ s₁.2)
    ?_ _ _ _ ⟨fun _ => false, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ h => by cases h⟩
  rintro q ⟨st₁, a⟩ _ ⟨st₂, rfl, hI⟩
  suffices h : GMWStepMatch wIn wOut C κ Cset q st₁ st₂ a by
    obtain ⟨r, st₁', st₂', a', h1, h2, hI'⟩ := h
    exact ⟨r, (st₁', a'), gmwRealState (C κ) κ Cset st₂' a', h1, h2, st₂', rfl, hI'⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | sq))
  · by_cases hi : i ∈ Cset
    · exact gmwFam_step_inl_corrupt wIn wOut C κ Cset hi x hI
    · exact gmwFam_step_inl_honest wIn wOut C κ Cset hi x hI
  · exact gmwFam_step_inr_inl wIn wOut C κ Cset i x hI
  · refine ⟨.inr (.inl ()), st₁, st₂, a, ?_,
      runFrom_map_query_eq (gmwRealMachine_handle_inr_inr_inl (C κ) κ Cset st₂ a)
        (Sum.map (Option.map sfeOutputOfBitString) _root_.id), hI⟩
    dsimp only [gmwCircuitFamilyAuthMachine]
    rw [corruptRouter_handle_inr_inr]
    rfl
  · exact gmwFam_step_inr_sub wIn wOut C κ Cset sq hI

/-- **Combined Hops 1–2 (`maliciousGMWCircuitFamilyProtocol` ↔ fixed-`κ`
`maliciousGMWAuthProtocol`):** at every fixed security parameter `κ`, executing
`maliciousGMWCircuitFamilyProtocol` (over `fAuthGMWWord`) against any `(A, Z)` has the exact same
`ProbComp.eval` output distribution as executing `maliciousGMWAuthProtocol n (wIn κ) (wOut κ) (C κ)`
against `gmwToTypedAdv n (wIn κ) (wOut κ) A` and `sfePartyToTypedEnv (wIn κ) (wOut κ) Z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (maliciousGMWAuthProtocol n (wIn κ) (wOut κ) (C κ))
        (gmwToTypedAdv n (wIn κ) (wOut κ) A) Cset
        (sfePartyToTypedEnv (wIn κ) (wOut κ) Z) κ z).eval :=
  (eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW n wIn wOut C A Cset Z κ z).trans
    (eval_exec_maliciousGMWCircuitFamily_fAuthGMW_eq_typed n wIn wOut C A Cset Z κ z)

end Cslib.Crypto.Protocols.UC

end
