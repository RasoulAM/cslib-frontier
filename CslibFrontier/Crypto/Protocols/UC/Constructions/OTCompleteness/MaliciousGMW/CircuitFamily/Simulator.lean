/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.DenseAuthState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Uniform Circuit-Family Malicious GMW Simulator and Ideal-World Execution Bridge

Original library infrastructure (no cited external theorem) defining the uniform straight-line
`n`-party UC simulator `maliciousGMWCircuitFamilySim` over `DenseAuthState n` for a `κ`-indexed
family of De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` interacting with
`fsfeCircuitFamily n wIn wOut C` over `κ`-independent `List Bool` SFE ports (part of `#1212` /
`#5285`), together with unconditional post-state validity and reply-shape invariants, coin-freeness,
the constant `n + 2` per-activation ideal-query bound, and the exact zero-error `ProbComp.eval`
execution bridge (Hop 4) to the fixed-circuit `maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ)`.

Uniform strict-PPT certification (`Adversary.IsPPT`), unconditional encoded-state bounds, global
`Machine.IsReplyBounded`, and unrestricted `compSim` closure live in the sibling module
`CircuitFamily.SimPPT`.

## Model boundary and design notes

* **Scope (`#1212` / `#5285`).** Every result in this file holds for every `n : ℕ` (including
  `n = 0`), every static corruption set `Cset : Finset (Fin n)`, and arbitrary (unbounded)
  adversaries and environments in this library's static-corruption, pull-based UC execution model;
  no equivalence with interactive Turing machine UC ([Canetti2020]) is claimed. Top-level UC
  realization gluing Hops 1–4 and OT-hybrid realization of `fAuthGMWWord` remain separate steps
  under `#1212`.
* **Non-dependent state and unconditional normalization.** `maliciousGMWCircuitFamilySim` stores a
  single `κ`-independent `DenseAuthState n` (no `Fin M` wire-table type and no import of
  `MaliciousGMW.Certificates` or `MaliciousGMW.SimStep`). Every activation begins with
  `s₀ := s.normalizeCap (gmwCodeCap n (wIn κ) (C κ).code)`, ensuring every supported successor state
  is `DenseAuthState.Valid (gmwCircuitFamilyCap n wIn wOut C κ)` even from unreachable pre-states
  and against arbitrary oracle replies (`allOut_maliciousGMWCircuitFamilySimHandle`), while acting
  as the identity on already-valid states.
* **Outer-port isolation and wrong-length inputs.** Matching `maliciousGMWAuthSim` (and
  `gmwCircuitFamilyAuthMachine_handle_inr_inl`), every routed outer-port query `.inl (i, x)`
  (including wrong-length `.input val` payloads with `val.length ≠ wIn κ`) immediately returns
  `(.inl none, s₀)` with zero ideal-functionality queries. Consequently, no supported reply of
  `maliciousGMWCircuitFamilySim` ever carries `.inl (some (.output _))`.
* **Extraction and corrupted-party opening readout.** `gmwFamilyExtractInput` reads a corrupted
  party's `wIn` committed input bits in row-major order `c.val * wIn + k`, always producing a list
  of exact length `wIn` (so `fsfeCircuitFamily` never rejects an extracted input for length
  mismatch). `gmwFamilyCorruptOpenReply` reads `y.getD ((w - outBase) % wOut) false` on an ideal
  `.inl (some (.output y))` reply, defaulting to `false` on short replies from an arbitrary
  (e.g., reply-truncated) oracle; `fsfeCircuitFamily` always emits exact length `wOut`.
* **Exact Hop 4 bridge without `import all`.** Because `normalizeCap` preserves
  `DenseAuthState.toBoundedAuthState`, `absorbAdversary_maliciousGMWCircuitFamilySim` intertwines
  `liftAdversary (maliciousGMWAuthSim ...)` and `liftAdversary (maliciousGMWCircuitFamilySim ...)`
  directly via `Machine.link_simulate_left` on *all* `DenseAuthState n` states (no separate
  reachability invariant), and `eval_exec_maliciousGMWCircuitFamilySim_eq_typed` /
  `eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed` combine it with
  `eval_exec_fsfeCircuitFamily_eq_fsfe`, `exec_compSim`, `exec_eq_exec_dummy`, and
  `absorbAdversary_gmwToTypedAdv`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyIdealQ`,
  `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyIdealR`: `κ`-independent routed ideal-network query
  and reply types matching `sfeFamilyIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.gmwFamilyPollSubmitted`: polls `fsfeCircuitFamily`'s backdoor status
  and extracts the `submitted` bitvector.
* `Cslib.Crypto.Protocols.UC.gmwFamilyExtractInput`: extracts a party's `wIn`-bit committed input
  from `DenseAuthState.inputVal` as a `List Bool`.
* `Cslib.Crypto.Protocols.UC.gmwFamilyFlushCorrupt`: submits all corrupted parties' extracted inputs
  to `fsfeCircuitFamily` via a monadic left fold over `List.finRange n`.
* `Cslib.Crypto.Protocols.UC.gmwFamilyCorruptOpenReply`: simulated `queryOpen` reply for a corrupted
  party when `Cset ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.UC.gmwFamilyDeliverOpenSync`: ideal-world flush-and-deliver sync
  triggered when `deliverOpen w r` newly opens wire `w` to party `r`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim`: uniform straight-line simulator handler
  and `Adversary` over `DenseAuthState n`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_gmwFamilyExtractInput`,
  `Cslib.Crypto.Protocols.UC.gmwFamilyExtractInput_eq_ofFn`: exact extracted input length and
  agreement with `gmwInputWire` on `DenseAuthState.Valid` states.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimHandle_inl`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimHandle_inl_of_valid`: zero-query
  outer-port no-op (and unreachable-state normalization) equations.
* `Cslib.Crypto.Protocols.UC.allOut_maliciousGMWCircuitFamilySimHandle`: unconditional post-state
  `DenseAuthState.Valid` and absence of `.inl (some (.output _))` replies for all pre-states and
  oracle replies.
* `Cslib.Crypto.Protocols.UC.queriesSatisfy_maliciousGMWCircuitFamilySimHandle`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_maliciousGMWCircuitFamilySimHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_polyBounded`: coin-freeness and constant
  `n + 2` ideal-query budget per activation.
* `Cslib.Crypto.Protocols.UC.absorbAdversary_maliciousGMWCircuitFamilySim`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWCircuitFamilySim_eq_typed`,
  `Cslib.Crypto.Protocols.UC.eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed`: exact
  zero-error Hop 4 intertwining and execution bridges to `maliciousGMWAuthSim`.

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

/-! ### Ideal-network message types and simulator components -/

/-- Routed ideal-network query type for `maliciousGMWCircuitFamilySim` talking to
`fsfeCircuitFamily` (matching `sfeFamilyIdealNetPort n`). -/
abbrev GMWCircuitFamilyIdealQ (n : ℕ) : Type :=
  RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n)

/-- Routed ideal-network reply type for `maliciousGMWCircuitFamilySim` talking to
`fsfeCircuitFamily` (matching `sfeFamilyIdealNetPort n`). -/
abbrev GMWCircuitFamilyIdealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)

/-- Poll `fsfeCircuitFamily`'s backdoor status and return its `submitted` flag vector, defaulting to
all `false` on any non-status reply from an arbitrary oracle. -/
@[expose] def gmwFamilyPollSubmitted (n : ℕ) :
    ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
      (Fin n → Bool) := do
  let r ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
    (.inr .query)
  match r with
  | .inr (.status st) => pure st.submitted
  | _ => pure (fun _ => false)

/-- Extract party `c`'s `wIn`-bit committed input from `s.inputVal` in row-major order
`c.val * wIn + k` (matching `gmwInputWire`), defaulting uncommitted or out-of-range slots to
`false`. Materializes `s.inputVal.toArray` once so compiled execution runs in `O(s.inputVal.length
+ wIn)` rather than repeated linked-list indexing. -/
@[expose] def gmwFamilyExtractInput {n : ℕ} (wIn : ℕ) (s : DenseAuthState n) (c : Fin n) :
    List Bool :=
  let rows := s.inputVal.toArray
  (List.range wIn).map fun k => (rows.getD (c.val * wIn + k) (fun _ => none) c).getD false

/-- Submit every corrupted party's extracted `wIn`-bit input from `s` to `fsfeCircuitFamily` in
canonical `List.finRange n` order. -/
@[expose] def gmwFamilyFlushCorrupt {n : ℕ} (wIn : ℕ) (Cset : Finset (Fin n))
    (s : DenseAuthState n) :
    ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) Unit :=
  (List.finRange n).foldlM (fun _ c =>
    if c ∈ Cset then do
      let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
        (.inl (c, .input (gmwFamilyExtractInput wIn s c)))
      pure ()
    else
      pure ()) ()

/-- Compute the simulated `queryOpen w` reply for a corrupted party `i ∈ Cset` when
`Cset ≠ Finset.univ` directly from `wIn` and a raw `CircuitCode`: `gmwZeroBarrier n wIn` returns
`some (.opened false)`, masked output wires
(`gmwCodeOutBase n wIn code ≤ w < gmwCodeCap n wIn code`)
poll `fsfeCircuitFamily` for party `i`'s output and read index
`(w - outBase) % (code.2.length / n)` (defaulting to `false` on short replies from an arbitrary
oracle, and falling back to `(s.wires.getD w none).map .opened` on non-output replies), other opened
wires read `s.wires`, and unopened wires return `some .aborted` or `none`. -/
@[expose] def gmwFamilyCorruptOpenReply {n : ℕ} (wIn : ℕ) (code : CircuitCode)
    (s : DenseAuthState n) (i : Fin n) (w : ℕ) :
    ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
      (Option AuthGMWOutput) :=
  let M := gmwCodeCap n wIn code
  let outBase := gmwCodeOutBase n wIn code
  let wOut := code.2.length / n
  if decide (w < M) && s.opened.getD w (fun _ => false) i then
    if w = gmwZeroBarrier n wIn then
      pure (some (.opened false))
    else if outBase ≤ w then do
      let r ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
        (.inl (i, .query))
      match r with
      | .inl (some (.output y)) => pure (some (.opened (y.getD ((w - outBase) % wOut) false)))
      | _ => pure ((s.wires.getD w none).map .opened)
    else
      pure ((s.wires.getD w none).map .opened)
  else if s.aborted then
    pure (some .aborted)
  else
    pure none

/-- Ideal-world synchronization after `deliverOpen w r` transitions `s₁` to `s₂`: when wire `w`
newly becomes opened to party `r`, flush all corrupted parties' extracted `wIn`-bit inputs from
`s₁`, and if `r ∈ Cset` or every wire in `gmwCodePartyOpenWires n wIn code r` is now opened to `r`
in `s₂`, send `.inr (.deliver r)` to `fsfeCircuitFamily`. -/
@[expose] def gmwFamilyDeliverOpenSync {n : ℕ} (wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (s₁ s₂ : DenseAuthState n) (w : ℕ) (r : Fin n) :
    ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) Unit :=
  if s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r then do
    gmwFamilyFlushCorrupt wIn Cset s₁
    let opened := s₂.opened.toArray
    if decide (r ∈ Cset) || (gmwCodePartyOpenWires n wIn code r).all
        (fun u => opened.getD u (fun _ => false) r) then do
      let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n)
        (NetR := GMWCircuitFamilyIdealR n) (.inr (.deliver r))
      pure ()
    else
      pure ()
  else
    pure ()

/-- Single-activation handler of `maliciousGMWCircuitFamilySim` at security parameter `κ` and static
corruption set `Cset`. Always normalizes the incoming `DenseAuthState n` to capacity
`M := gmwCodeCap n (wIn κ) (C κ).code` first, then mirrors `maliciousGMWAuthSim` using
`DenseAuthState.stepInput`, `DenseAuthState.stepBackdoor`, and `DenseAuthState.syncHonest` over the
raw-code compilers `gmwCodeWireSpec` and `gmwCodePartyOpenWires`. -/
@[expose] def maliciousGMWCircuitFamilySimHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) :
    StateT (DenseAuthState n)
      (ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)))
      (GMWCircuitFamilyRealR n) := fun s =>
  let wI := wIn κ
  let code := (C κ).code
  let M := gmwCodeCap n wI code
  let s₀ := s.normalizeCap M
  match q with
  | .inl _ => pure (.inl none, s₀)
  | .inr (.inl ()) => pure (.inr (.inl ()), s₀)
  | .inr (.inr (.inl (i, x))) =>
    if Cset = Finset.univ then
      let (rep, s') := s₀.stepInput M i x
      pure (.inr (.inr (.inl rep)), s')
    else if i ∈ Cset then do
      let sub ← gmwFamilyPollSubmitted n
      let s₁ := s₀.syncHonest M wI (gmwCodeWireSpec n wI code)
        (gmwCodePartyOpenWires n wI code) Cset sub
      match x with
      | .queryOpen w => do
        let rep ← gmwFamilyCorruptOpenReply wI code s₁ i w
        return (.inr (.inr (.inl rep)), s₁)
      | _ =>
        let (rep, s₂) := s₁.stepInput M i x
        return (.inr (.inr (.inl rep)), s₂)
    else
      pure (.inr (.inr (.inl none)), s₀)
  | .inr (.inr (.inr bq)) =>
    if Cset = Finset.univ then
      let (rep, s') := s₀.stepBackdoor M bq
      pure (.inr (.inr (.inr rep)), s')
    else do
      let sub ← gmwFamilyPollSubmitted n
      let s₁ := s₀.syncHonest M wI (gmwCodeWireSpec n wI code)
        (gmwCodePartyOpenWires n wI code) Cset sub
      match bq with
      | .abort =>
        if Cset.Nonempty then do
          let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
            (.inr .abort)
          return (.inr (.inr (.inr .ack)), { s₁ with aborted := true })
        else
          return (.inr (.inr (.inr .ack)), s₁)
      | .deliverOpen w r =>
        let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
        do
          gmwFamilyDeliverOpenSync wI code Cset s₁ s₂ w r
          return (.inr (.inr (.inr .ack)), s₂)
      | _ =>
        let (rep, s₂) := s₁.stepBackdoor M bq
        return (.inr (.inr (.inr rep)), s₂)

/-- Uniform straight-line UC simulator for `maliciousGMWCircuitFamilyProtocol n wIn wOut C` against
`fsfeCircuitFamily n wIn wOut C`, carrying the `κ`-independent non-dependent state
`DenseAuthState n` initialized to `DenseAuthState.empty (gmwCodeCap n (wIn κ) (C κ).code)
(decide Cset.Nonempty)`. -/
@[expose] def maliciousGMWCircuitFamilySim (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Adversary n (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n)
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) := fun κ Cset => {
  State := DenseAuthState n
  init := pure (DenseAuthState.empty (gmwCodeCap n (wIn κ) (C κ).code) (decide Cset.Nonempty))
  handle := maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset
}

/-! ### Extraction, outer-port guard, unconditional validity, and call budget -/

/-- `gmwFamilyExtractInput` always returns a bit list of exact length `wIn`. -/
@[simp] theorem length_gmwFamilyExtractInput {n : ℕ} (wIn : ℕ) (s : DenseAuthState n) (c : Fin n) :
    (gmwFamilyExtractInput wIn s c).length = wIn := by
  simp only [gmwFamilyExtractInput, List.length_map, List.length_range]

/-- On any `DenseAuthState.Valid M` state, `gmwFamilyExtractInput` equals `List.ofFn` of the typed
`gmwInputWire`-indexed input vector extracted from `(s.toBoundedAuthState M).toAuthState`. -/
theorem gmwFamilyExtractInput_eq_ofFn {n M : ℕ} (wIn : ℕ) {s : DenseAuthState n}
    (hs : s.Valid M) (c : Fin n) :
    gmwFamilyExtractInput wIn s c =
      List.ofFn (fun k : Fin wIn =>
        ((s.toBoundedAuthState M).toAuthState.inputVal (gmwInputWire n wIn c k) c).getD false) := by
  rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hs]
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [gmwFamilyExtractInput, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    gmwInputWire_eq, finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm, Nat.add_comm]

/-- Every routed outer-port query `.inl (i, x)` (including wrong-length `.input` payloads) returns
`.inl none` with zero ideal-functionality queries and normalizes `s` to
`gmwCircuitFamilyCap n wIn wOut C κ`. -/
theorem maliciousGMWCircuitFamilySimHandle_inl (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (i : Fin n) (x : SFEInput (List Bool))
    (s : DenseAuthState n) :
    (maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset (.inl (i, x))).run s =
      pure (.inl none, s.normalizeCap (gmwCircuitFamilyCap n wIn wOut C κ)) := by
  rw [gmwCircuitFamilyCap_eq_code]
  rfl

/-- On any already-valid state `s`, every routed outer-port query `.inl (i, x)` (including
wrong-length `.input` payloads) is a strict no-op returning `pure (.inl none, s)`. -/
theorem maliciousGMWCircuitFamilySimHandle_inl_of_valid (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (i : Fin n) (x : SFEInput (List Bool))
    {s : DenseAuthState n} (hs : s.Valid (gmwCircuitFamilyCap n wIn wOut C κ)) :
    (maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset (.inl (i, x))).run s =
      pure (.inl none, s) := by
  rw [maliciousGMWCircuitFamilySimHandle_inl, DenseAuthState.normalizeCap_eq_self_of_valid hs]

/-- **Unconditional post-state validity and reply shape:** starting from *any* (possibly
unreachable) `s : DenseAuthState n` and against arbitrary oracle replies, every supported outcome
`(r, s')` of `maliciousGMWCircuitFamilySimHandle` satisfies
`s'.Valid (gmwCircuitFamilyCap n wIn wOut C κ)` and never outputs `.inl (some (.output v))`. -/
theorem allOut_maliciousGMWCircuitFamilySimHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    AllOut (fun y => y.2.Valid (gmwCircuitFamilyCap n wIn wOut C κ) ∧
        ∀ v, y.1 ≠ .inl (some (.output v)))
      ((maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q).run s) := by
  rw [gmwCircuitFamilyCap_eq_code]
  set M := gmwCodeCap n (wIn κ) (C κ).code
  have hs₀ : (s.normalizeCap M).Valid M := DenseAuthState.valid_normalizeCap M s
  have hsync (sub : Fin n → Bool) :
      ((s.normalizeCap M).syncHonest M (wIn κ) (gmwCodeWireSpec n (wIn κ) (C κ).code)
        (gmwCodePartyOpenWires n (wIn κ) (C κ).code) Cset sub).Valid M :=
    hs₀.syncHonest _ _ _ _ _
  dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run]
  rcases q with _ | (⟨⟩ | (⟨i, x⟩ | bq))
  · exact allOut_pure ⟨hs₀, fun _ h => by cases h⟩
  · exact allOut_pure ⟨hs₀, fun _ h => by cases h⟩
  · refine allOut_ite (allOut_pure ⟨hs₀.stepInput i x, fun _ h => by cases h⟩)
      (allOut_ite (allOut_bind fun sub => ?_) (allOut_pure ⟨hs₀, fun _ h => by cases h⟩))
    cases x with
    | queryOpen _ => exact allOut_bind fun _ => allOut_pure ⟨hsync sub, fun _ h => by cases h⟩
    | _ => exact allOut_pure ⟨(hsync sub).stepInput i _, fun _ h => by cases h⟩
  · refine allOut_ite (allOut_pure ⟨hs₀.stepBackdoor bq, fun _ h => by cases h⟩)
      (allOut_bind fun sub => ?_)
    cases bq with
    | abort =>
      exact allOut_ite
        (allOut_bind fun _ => allOut_pure ⟨(hsync sub).with_aborted true, fun _ h => by cases h⟩)
        (allOut_pure ⟨hsync sub, fun _ h => by cases h⟩)
    | deliverOpen w r =>
      exact allOut_bind fun _ =>
        allOut_pure ⟨(hsync sub).stepBackdoor (.deliverOpen w r), fun _ h => by cases h⟩
    | _ => exact allOut_pure ⟨(hsync sub).stepBackdoor _, fun _ h => by cases h⟩

private theorem flushCorrupt_foldlM_props {n : ℕ} (wIn : ℕ) (Cset : Finset (Fin n))
    (s : DenseAuthState n) (L : List (Fin n)) :
    let prog := L.foldlM (fun _ c =>
      if c ∈ Cset then do
        let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
          (.inl (c, .input (gmwFamilyExtractInput wIn s c)))
        pure ()
      else pure ()) ()
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) prog ∧
      OracleComp.IsQueryBounded prog L.length := by
  induction L with
  | nil => exact ⟨.pure _, .pure _ 0⟩
  | cons c cs ih =>
    simp only [List.foldlM_cons, List.length_cons]
    split_ifs
    · exact ⟨((OracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _).bind fun _ => ih.1,
        (((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).bind fun _ => ih.2).mono
          (by omega)⟩
    · exact ⟨(OracleComp.QueriesSatisfy.pure _).bind fun _ => ih.1,
        ((OracleComp.IsCostBounded.pure _ 0).bind fun _ => ih.2).mono (by omega)⟩

private theorem pollSubmitted_props (n : ℕ) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
        (gmwFamilyPollSubmitted n) ∧
      OracleComp.IsQueryBounded (gmwFamilyPollSubmitted n) 1 :=
  ⟨(OracleComp.QueriesSatisfy.query trivial).bind fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _,
   ((OracleComp.IsCostBounded.query _).bind fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)⟩

private theorem corruptOpenReply_props {n : ℕ} (wIn : ℕ) (code : CircuitCode)
    (s : DenseAuthState n) (i : Fin n) (w : ℕ) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
        (gmwFamilyCorruptOpenReply wIn code s i w) ∧
      OracleComp.IsQueryBounded (gmwFamilyCorruptOpenReply wIn code s i w) 1 := by
  dsimp only [gmwFamilyCorruptOpenReply]
  split_ifs <;> try exact ⟨.pure _, .pure _ 1⟩
  exact ⟨(OracleComp.QueriesSatisfy.query trivial).bind fun r => by
      rcases r with (_ | (_ | _)) | _ <;> exact .pure _,
    ((OracleComp.IsCostBounded.query _).bind fun r => by
      rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0).mono (by omega)⟩

/-- Every activation of `maliciousGMWCircuitFamilySimHandle` is deterministic (samples no private
coins) and queries only the ideal network port. -/
theorem queriesSatisfy_maliciousGMWCircuitFamilySimHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q).run s) := by
  rcases q with _ | (⟨⟩ | (⟨i, x⟩ | bq)) <;>
    dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run]
  · exact .pure _
  · exact .pure _
  · split_ifs <;> try exact .pure _
    refine (pollSubmitted_props n).1.bind fun _ => ?_
    cases x with
    | queryOpen w => exact (corruptOpenReply_props _ _ _ i w).1.bind fun _ => .pure _
    | _ => exact .pure _
  · by_cases hU : Cset = Finset.univ
    · simp only [hU, ↓reduceIte]
      exact .pure _
    · simp only [hU, ↓reduceIte]
      refine (pollSubmitted_props n).1.bind fun _ => ?_
      cases bq with
      | abort =>
        dsimp only
        split_ifs
        · exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _
        · exact .pure _
      | deliverOpen _ _ =>
        refine OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
        dsimp only [gmwFamilyDeliverOpenSync]
        split_ifs
        · exact (flushCorrupt_foldlM_props _ _ _ _).1.bind fun _ =>
            (OracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _
        · exact (flushCorrupt_foldlM_props _ _ _ _).1.bind fun _ => .pure _
        · exact .pure _
      | _ => exact .pure _

/-- Every activation of `maliciousGMWCircuitFamilySimHandle` issues at most `n + 2` ideal-network
queries (and zero private samples), independently of `κ`, `wIn`, `wOut`, `C`, and `s`. -/
theorem isQueryBounded_maliciousGMWCircuitFamilySimHandle (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    OracleComp.IsQueryBounded
      ((maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q).run s) (n + 2) := by
  rcases q with _ | (⟨⟩ | (⟨i, x⟩ | bq)) <;>
    dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run]
  · exact .pure _ _
  · exact .pure _ _
  · split_ifs <;> try exact .pure _ _
    refine ((pollSubmitted_props n).2.bind fun _ => ?_).mono (by omega : 1 + 1 ≤ n + 2)
    cases x with
    | queryOpen w =>
      exact ((corruptOpenReply_props _ _ _ i w).2.bind fun _ => .pure _ 0).mono (by omega)
    | _ => exact .pure _ 1
  · by_cases hU : Cset = Finset.univ
    · simp only [hU, ↓reduceIte]
      exact .pure _ _
    · simp only [hU, ↓reduceIte]
      refine ((pollSubmitted_props n).2.bind fun sub => ?_).mono (by omega : 1 + (n + 1) ≤ n + 2)
      cases bq with
      | abort =>
        dsimp only
        split_ifs
        · exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
        · exact .pure _ (n + 1)
      | deliverOpen _ _ =>
        refine (OracleComp.IsCostBounded.bind ?_ fun _ => .pure _ 0).mono
          (by omega : (n + 1) + 0 ≤ n + 1)
        have hfl := (flushCorrupt_foldlM_props (wIn κ) Cset
          ((s.normalizeCap (gmwCodeCap n (wIn κ) (C κ).code)).syncHonest
            (gmwCodeCap n (wIn κ) (C κ).code) (wIn κ) (gmwCodeWireSpec n (wIn κ) (C κ).code)
            (gmwCodePartyOpenWires n (wIn κ) (C κ).code) Cset sub) (List.finRange n)).2
        rw [List.length_finRange] at hfl
        dsimp only [gmwFamilyDeliverOpenSync]
        split_ifs
        · exact hfl.bind fun _ =>
            ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
              (by omega : 1 + 0 ≤ 1)
        · exact hfl.bind fun _ => .pure _ 1
        · exact .pure _ (n + 1)
      | _ => exact .pure _ (n + 1)

/-- `maliciousGMWCircuitFamilySim` has constant polynomial oracle-call budget `Polynomial.C (n + 2)`
for every circuit family and every `n : ℕ` (matching `maliciousGMWAuthSim_polyBounded`). -/
theorem maliciousGMWCircuitFamilySim_polyBounded (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    (maliciousGMWCircuitFamilySim n wIn wOut C).PolyBounded (Polynomial.C (n + 2)) :=
  fun κ Cset => by
    rw [Polynomial.eval_C]
    exact ⟨.pure _ _, isQueryBounded_maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset⟩

/-! ### Hop 4: exact fixed-`κ` bridge to `maliciousGMWAuthSim` -/

section Hop4

open ProbOracleComp DenseAuthState

/-- Fixed-width ideal-network oracle adapter translating `GMWCircuitFamilyIdealQ n` queries to
`GMWAuthIdealQ n wIn₀` (short-circuiting wrong-length `.input` payloads to `pure (.inl none)`) and
embedding `BitString wOut₀` outputs back via `sfeOutputOfBitString`. -/
private def gmwFamilyIdealToTyped {n : ℕ} (wIn₀ wOut₀ : ℕ) :
    GMWCircuitFamilyIdealQ n →
      ProbOracleComp (netSpec (GMWAuthIdealQ n wIn₀) (GMWAuthIdealR n wOut₀))
        (GMWCircuitFamilyIdealR n)
  | .inl (i, x) =>
    match sfeInputToBitString? wIn₀ x with
    | some x' => Sum.map (Option.map sfeOutputOfBitString) _root_.id <$> queryNet (.inl (i, x'))
    | none => pure (.inl none)
  | .inr bq => Sum.map (Option.map sfeOutputOfBitString) _root_.id <$> queryNet (.inr bq)

private theorem simulate_pollSubmitted {n : ℕ} (wIn₀ wOut₀ : ℕ) :
    ProbOracleComp.simulate (gmwFamilyIdealToTyped wIn₀ wOut₀) (gmwFamilyPollSubmitted n) =
      SFEStatus.submitted <$> gmwPollSFEStatus (n := n) (wIn := wIn₀) (wOut := wOut₀) := by
  simp only [gmwFamilyPollSubmitted, gmwPollSFEStatus, queryNet, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, gmwFamilyIdealToTyped, bind_map_left, map_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | (_ | _) <;> rfl

private theorem simulate_flushCorrupt_list {n M : ℕ} (wIn₀ wOut₀ : ℕ) (Cset : Finset (Fin n))
    {s : DenseAuthState n} (hs : s.Valid M) (L : List (Fin n)) :
    ProbOracleComp.simulate (gmwFamilyIdealToTyped wIn₀ wOut₀)
        (L.foldlM (fun _ c =>
          if c ∈ Cset then do
            let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
              (.inl (c, .input (gmwFamilyExtractInput wIn₀ s c)))
            pure ()
          else pure ()) ()) =
      gmwSimFlushCorruptAux (wIn := wIn₀) (wOut := wOut₀) Cset
        (s.toBoundedAuthState M).toAuthState L := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ Cset <;>
      simp only [List.foldlM_cons, gmwSimFlushCorruptAux, hc, ↓reduceIte, bind_assoc, pure_bind,
        simulate_bind, queryNet, simulate_query, gmwFamilyIdealToTyped, sfeInputToBitString?,
        gmwFamilyExtractInput_eq_ofFn wIn₀ hs c, List.length_ofFn, BitString.ofList_ofFn,
        bind_map_left, ih]

private theorem simulate_corruptOpenReply {n wIn₀ wOut₀ : ℕ}
    (C₀ : Circuit Boolean.signature (n * wIn₀) (n * wOut₀))
    {s : DenseAuthState n} (hs : s.Valid (gmwCapVal n wIn₀ wOut₀ C₀)) (i : Fin n) (w : ℕ) :
    ProbOracleComp.simulate (gmwFamilyIdealToTyped wIn₀ wOut₀)
        (gmwFamilyCorruptOpenReply wIn₀ C₀.code s i w) =
      gmwSimCorruptOpenReply C₀ (s.toBoundedAuthState (gmwCapVal n wIn₀ wOut₀ C₀)).toAuthState
        i w := by
  have hdiv : C₀.code.2.length / n = wOut₀ := by simp [Circuit.code, Nat.mul_div_right _ i.pos]
  dsimp only [gmwFamilyCorruptOpenReply, gmwSimCorruptOpenReply]
  rw [gmwCodeCap_eq_gmwCapVal, gmwCodeOutBase_eq_gmwOutBase, hdiv,
    toAuthState_toBoundedAuthState_of_valid hs]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h1 h2 h3 h4 h4 <;> try first | rfl | tauto
  have hcap := gmwCapVal_eq n wIn₀ wOut₀ C₀
  have hj : (w - gmwOutBase n wIn₀ C₀) % wOut₀ < wOut₀ :=
    Nat.mod_lt _ (Nat.pos_of_mul_pos_left (by omega : 0 < n * wOut₀))
  simp only [queryNet, simulate_bind, simulate_query, gmwFamilyIdealToTyped, sfeInputToBitString?,
    bind_map_left]
  refine bind_congr fun r => ?_
  rcases r with (_ | (y | _)) | _ <;> try rfl
  simp only [Sum.map_inl, Option.map_some, sfeOutputOfBitString, simulate_pure,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]
  rfl

private theorem sync_code_eq {n wIn₀ wOut₀ : ℕ}
    (C₀ : Circuit Boolean.signature (n * wIn₀) (n * wOut₀)) (Cset : Finset (Fin n))
    (sub : Fin n → Bool) (s : DenseAuthState n) :
    let M := gmwCapVal n wIn₀ wOut₀ C₀
    let s₁ := (s.normalizeCap M).syncHonest M wIn₀ (gmwCodeWireSpec n wIn₀ C₀.code)
      (gmwCodePartyOpenWires n wIn₀ C₀.code) Cset sub
    let a₁ := gmwSimSyncHonest C₀ Cset sub (s.toBoundedAuthState M).toAuthState
    s₁.Valid M ∧ s₁.toBoundedAuthState M = BoundedAuthState.ofAuthState M a₁ ∧
      (s₁.toBoundedAuthState M).toAuthState = a₁ := by
  intro M s₁ a₁
  have hopen : gmwCodePartyOpenWires n wIn₀ C₀.code = gmwPartyOpenWires n wIn₀ wOut₀ C₀ :=
    funext (gmwCodePartyOpenWires_eq_gmwPartyOpenWires n wIn₀ wOut₀ C₀)
  have hcode : s₁ = (s.normalizeCap M).syncHonest M wIn₀ (gmwWireSpec n wIn₀ wOut₀ C₀)
      (gmwPartyOpenWires n wIn₀ wOut₀ C₀) Cset sub := by
    simp only [s₁, gmwCodeWireSpec_eq_gmwWireSpec, hopen]
  refine ⟨(DenseAuthState.valid_normalizeCap M s).syncHonest _ _ _ _ _, ?_, ?_⟩
  · rw [hcode, DenseAuthState.toBoundedAuthState_syncHonest C₀ Cset sub,
      DenseAuthState.toBoundedAuthState_normalizeCap]
  · rw [hcode, DenseAuthState.toAuthState_syncHonest C₀ Cset sub,
      DenseAuthState.toBoundedAuthState_normalizeCap]

private theorem simulate_deliverOpen_sync {n wIn₀ wOut₀ : ℕ}
    (C₀ : Circuit Boolean.signature (n * wIn₀) (n * wOut₀)) (Cset : Finset (Fin n))
    {s₁ : DenseAuthState n} (hs₁ : s₁.Valid (gmwCapVal n wIn₀ wOut₀ C₀))
    (w : ℕ) (r : Fin n) :
    let M := gmwCapVal n wIn₀ wOut₀ C₀
    let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
    let a₁ := (s₁.toBoundedAuthState M).toAuthState
    let a₂ := (a₁.onBackdoor (.deliverOpen w r)).2
    ProbOracleComp.simulate (gmwFamilyIdealToTyped wIn₀ wOut₀)
        (gmwFamilyDeliverOpenSync wIn₀ C₀.code Cset s₁ s₂ w r) =
      (if a₂.opened w r && !a₁.opened w r then do
        gmwSimFlushCorrupt Cset a₁
        if r ∈ Cset ∨ (gmwPartyOpenWires n wIn₀ wOut₀ C₀ r).all (a₂.opened · r) then do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn₀) (NetR := GMWAuthIdealR n wOut₀)
            (.inr (.deliver r))
          pure ()
        else pure ()
      else pure ()) := by
  intro M s₂ a₁ a₂
  have ho₁ : a₁.opened = fun u j => s₁.opened.getD u (fun _ => false) j :=
    congrArg AuthGMWState.opened (toAuthState_toBoundedAuthState_of_valid hs₁)
  have h₂ : (s₂.toBoundedAuthState M).toAuthState = a₂ :=
    congrArg Prod.snd (stepBackdoor_toAuthState hs₁ (.deliverOpen w r))
  have ho₂ : a₂.opened = fun u j => s₂.opened.getD u (fun _ => false) j :=
    h₂ ▸ congrArg AuthGMWState.opened (toAuthState_toBoundedAuthState_of_valid (hs₁.stepBackdoor _))
  dsimp only [gmwFamilyDeliverOpenSync, gmwFamilyFlushCorrupt, gmwSimFlushCorrupt]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    ho₁, ho₂, gmwCodePartyOpenWires_eq_gmwPartyOpenWires, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> simp only [simulate_bind, simulate_flushCorrupt_list wIn₀ wOut₀ Cset hs₁, queryNet,
    simulate_query, gmwFamilyIdealToTyped, simulate_pure, bind_map_left, a₁, M]

private theorem map_simulate_pure_step {n M wIn₀ wOut₀ : ℕ} {R : Type}
    (tag : R → GMWAuthComposeNetR n) {p : R × DenseAuthState n} {q : R × AuthGMWState n}
    (h : Prod.map _root_.id (DenseAuthState.toBoundedAuthState M) p =
      Prod.map _root_.id (BoundedAuthState.ofAuthState M) q) :
    Prod.map _root_.id (DenseAuthState.toBoundedAuthState M) <$>
        ProbOracleComp.simulate (gmwFamilyIdealToTyped wIn₀ wOut₀)
          (pure (Sum.inr (tag p.1), p.2) :
            ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
              (GMWCircuitFamilyRealR n × DenseAuthState n)) =
      Prod.map (Sum.map (Option.map sfeOutputOfBitString) _root_.id) _root_.id <$>
        (pure (Sum.inr (tag q.1), BoundedAuthState.ofAuthState M q.2) :
          ProbOracleComp (netSpec (GMWAuthIdealQ n wIn₀) (GMWAuthIdealR n wOut₀))
            (GMWAuthRealR n wOut₀ × BoundedAuthState n M)) := by
  rcases p with ⟨r₁, s₁⟩
  rcases q with ⟨r₂, s₂⟩
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
  simp only [ProbOracleComp.simulate_pure, map_pure, Prod.map_apply, id_eq, Sum.map_inr, h.1, h.2]

private theorem simulate_maliciousGMWCircuitFamilySimHandle_inr {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (cq : GMWAuthComposeNetQ n) (s : DenseAuthState n) :
    let M := gmwCapVal n (wIn κ) (wOut κ) (C κ)
    Prod.map _root_.id (DenseAuthState.toBoundedAuthState M) <$>
        ProbOracleComp.simulate (gmwFamilyIdealToTyped (wIn κ) (wOut κ))
          (maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset (.inr cq) s) =
      Prod.map (Sum.map (Option.map sfeOutputOfBitString) _root_.id) _root_.id <$>
        (maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ) κ Cset).handle (.inr cq)
          (s.toBoundedAuthState M) := by
  dsimp only [maliciousGMWCircuitFamilySimHandle, maliciousGMWAuthSim, StateT.run]
  rw [gmwCodeCap_eq_gmwCapVal n (wIn κ) (wOut κ) (C κ)]
  set M := gmwCapVal n (wIn κ) (wOut κ) (C κ)
  have hs₀ := valid_normalizeCap M s
  have hnorm := toBoundedAuthState_normalizeCap M s
  rcases cq with ⟨⟩ | (⟨i, x⟩ | bq) <;> dsimp only
  · simp [hnorm]
  · split_ifs
    · exact map_simulate_pure_step (.inr ∘ .inl) (hnorm ▸ stepInput_toBoundedAuthState hs₀ i x)
    · simp only [simulate_bind, simulate_pollSubmitted, bind_map_left, map_bind]
      refine bind_congr fun st => ?_
      obtain ⟨hs₁, hb₁, ha₁⟩ := sync_code_eq (C κ) Cset st.submitted s
      cases x with
      | queryOpen w => simp [simulate_corruptOpenReply (C κ) hs₁ i w, hb₁, hb₁ ▸ ha₁, M]
      | _ => exact map_simulate_pure_step (.inr ∘ .inl) (ha₁ ▸ stepInput_toBoundedAuthState hs₁ i _)
    · simp [hnorm]
  · by_cases hU : Cset = Finset.univ
    · simpa only [hU, ↓reduceIte, Function.comp_apply] using
        map_simulate_pure_step (.inr ∘ .inr) (hnorm ▸ stepBackdoor_toBoundedAuthState hs₀ bq)
    · simp only [hU, ↓reduceIte, simulate_bind, simulate_pollSubmitted, bind_map_left, map_bind]
      refine bind_congr fun st => ?_
      obtain ⟨hs₁, hb₁, ha₁⟩ := sync_code_eq (C κ) Cset st.submitted s
      cases bq with
      | abort =>
        by_cases hne : Cset.Nonempty <;> simp [hne, queryNet, gmwFamilyIdealToTyped,
          toBoundedAuthState_with_aborted, hb₁, hb₁ ▸ ha₁, M]
      | deliverOpen w r =>
        simp only [simulate_bind, simulate_deliverOpen_sync (C κ) Cset hs₁ w r, ha₁, map_bind, M]
        exact bind_congr fun _ => map_simulate_pure_step (fun _ => .inr (.inr .ack))
          (ha₁ ▸ stepBackdoor_toBoundedAuthState hs₁ (.deliverOpen w r))
      | _ =>
        exact map_simulate_pure_step (.inr ∘ .inr) (ha₁ ▸ stepBackdoor_toBoundedAuthState hs₁ _)

/-- At every fixed security parameter `κ`, absorbing the fixed-circuit
`maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ)` into `gmwToTypedRealEnv (wIn κ) (wOut κ) Z` produces
the exact same ideal-world `ProbOracleComp` at `(κ, z)` as applying
`sfeToTypedEnv (wIn κ) (wOut κ)` to
`absorbAdversary Cset (maliciousGMWCircuitFamilySim n wIn wOut C) Z`. -/
theorem absorbAdversary_maliciousGMWCircuitFamilySim (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
    (κ : ℕ) (z : List Bool) :
    absorbAdversary Cset (maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ))
        (gmwToTypedRealEnv (wIn κ) (wOut κ) Z) κ z =
      sfeToTypedEnv (wIn κ) (wOut κ)
        (absorbAdversary Cset (maliciousGMWCircuitFamilySim n wIn wOut C) Z) κ z := by
  have hcap := gmwCodeCap_eq_gmwCapVal n (wIn κ) (wOut κ) (C κ)
  dsimp only [absorbAdversary, gmwToTypedRealEnv, sfeToTypedEnv]
  refine Machine.link_simulate_left _ _ (toBoundedAuthState (gmwCapVal n (wIn κ) (wOut κ) (C κ)))
    _ _ (by simp [liftAdversary, Machine.liftRight, maliciousGMWAuthSim,
      maliciousGMWCircuitFamilySim, hcap, toBoundedAuthState_empty]) (fun q s => ?_) (Z κ z)
  change DenseAuthState n at s
  match q with
  | .inl (i, x) | .inr (.inl (i, x)) =>
    cases hx : sfeInputToBitString? (wIn κ) x <;>
      simp [queryParty, queryAdv, liftAdversary, Machine.liftRight, maliciousGMWAuthSim,
        maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, StateT.lift,
        Machine.runFrom_pure, Machine.runFrom_query, Machine.liftRightProgram_pure, hx, hcap,
        DenseAuthState.toBoundedAuthState_normalizeCap, map_eq_bind_pure_comp, bind_assoc]
  | .inr (.inr cq) =>
    let M₁ := liftAdversary (n := n) (In := SFEInput (BitString (wIn κ)))
      (Out := SFEOutput (BitString (wOut κ))) (maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ) κ Cset)
    let f : GMWAuthRealR n (wOut κ) → GMWCircuitFamilyRealR n :=
      Sum.map (Option.map sfeOutputOfBitString) _root_.id
    refine (Machine.runFrom_map M₁ f (query (Sum.inr (Sum.inr cq))) _).trans
      ((congrArg (fun p => Prod.map f _root_.id <$> p)
        (Machine.runFrom_query M₁ (.inr (.inr cq)) (s.toBoundedAuthState _))).trans ?_)
    dsimp only [M₁, f, liftAdversary, Machine.liftRight, maliciousGMWCircuitFamilySim, StateT.run]
    rw [Machine.liftRightProgram_eq_simulate, Machine.liftRightProgram_eq_simulate, ← simulate_map,
      ← simulate_maliciousGMWCircuitFamilySimHandle_inr wIn wOut C κ Cset cq s]
    refine (simulate_map ..).trans (congrArg (Functor.map _)
      ((simulate_simulate ..).trans (Eq.trans ?_ (simulate_simulate ..).symm)))
    refine congrArg (ProbOracleComp.simulate · _) (funext fun iq => ?_)
    rcases iq with ⟨i, x⟩ | bq <;>
      simp only [gmwFamilyIdealToTyped, queryNet, simulate_map, simulate_query]
    cases sfeInputToBitString? (wIn κ) x <;> simp

/-- **Hop 4 (direct simulator bridge):** at every fixed security parameter `κ`, executing
`fsfeCircuitFamily n wIn wOut C` with `maliciousGMWCircuitFamilySim n wIn wOut C` against any
environment `Z` yields the exact same `ProbComp.eval` distribution as executing
`fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))` with
`maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ)` against `gmwToTypedRealEnv (wIn κ) (wOut κ) Z` (for
every `n : ℕ`, including `n = 0`). -/
theorem eval_exec_maliciousGMWCircuitFamilySim_eq_typed (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySim n wIn wOut C) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))).toProtocol
        (maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ)) Cset
        (gmwToTypedRealEnv (wIn κ) (wOut κ) Z) κ z).eval := by
  rw [exec_eq_exec_dummy, eval_exec_fsfeCircuitFamily_eq_fsfe,
    exec_eq_exec_dummy (fsfe _).toProtocol (maliciousGMWAuthSim _ _ _ _),
    exec_dummyAdversary, exec_dummyAdversary,
    ← absorbAdversary_maliciousGMWCircuitFamilySim n wIn wOut C Cset Z κ z]

/-- **Hop 4 (general-adversary `compSim` bridge):** at every fixed security parameter `κ`, executing
`fsfeCircuitFamily n wIn wOut C` with `compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`
against any adversary `A` and environment `Z` yields the exact same `ProbComp.eval` distribution as
executing `fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))` with
`compSim (maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ)) (gmwToTypedAdv n (wIn κ) (wOut κ) A)`
against `sfePartyToTypedEnv (wIn κ) (wOut κ) Z` (for every `n : ℕ`, including `n = 0`, and
including wrong-length inputs from `A` or `Z`). -/
theorem eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n (wIn κ) (wOut κ) (C κ))).toProtocol
        (compSim (maliciousGMWAuthSim n (wIn κ) (wOut κ) (C κ))
          (gmwToTypedAdv n (wIn κ) (wOut κ) A))
        Cset (sfePartyToTypedEnv (wIn κ) (wOut κ) Z) κ z).eval := by
  rw [exec_compSim, exec_compSim (fsfe _).toProtocol, absorbAdversary_gmwToTypedAdv,
    eval_exec_maliciousGMWCircuitFamilySim_eq_typed]

end Hop4

end Cslib.Crypto.Protocols.UC

end
