/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.CodeLayout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Functionality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.RealizePPT

/-!
# Round-Strided `fAuthGMW` Wire Layout for Multi-Round Reactive SFE

Original library infrastructure (no cited external theorem; part of `#1212` and `#5285`) laying out
`R` sequential rounds of a single De Morgan transition circuit
`C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)` inside one `fAuthGMW`
instance at fixed stride `stride := gmwCodeCap 1 (wState + n * wIn) C.code` (total capacity
`R * stride`), reusing `gmwCodeWireSpec 1` and `evalWireOp_eq_gmwExpectedVal` with no duplicate
gate-level circuit compiler.

In round `r`, block `[r * stride, (r + 1) * stride)` starts at `base := r * stride` (with
`mIn := wState + n * wIn`, `zb := gmwZeroBarrier 1 mIn`, `outBase := gmwCodeOutBase 1 mIn code`):

* `base + k` (`k < wState`): incoming hidden state, `.const false` at `r = 0` and
  `.xor ((r - 1) * stride + outBase + k) ((r - 1) * stride + zb)` at `r > 0` (copying round
  `r - 1`'s unopened next-state wire, since `zb` always evaluates to `false`).
* `base + wState + owner * wIn + k` (`owner : Fin n`, `k < wIn`): `.input owner`.
* `base + mIn` (barrier head): `.const false` at `r = 0` and
  `.xor ((r - 1) * stride + zb) ((r - 1) * stride + zb)` at `r > 0`, chaining round `r`'s zero
  barrier to round `r - 1`'s zero barrier even when `wState = 0`.
* Remaining entries: `(gmwCodeWireSpec 1 mIn code).drop (mIn + 1)` with all wire IDs and gate
  operands shifted by `+ base`. The first `wState` masked outputs (`base + outBase + k`) hold the
  next hidden state and are **never** included in `reactiveSFERoundOpenWires`; only `base + zb` and
  party `i`'s `wOut` output wires `base + outBase + wState + i * wOut + j` are opened to party `i`.

On arbitrary raw `CircuitCode` inputs, `reactiveSFERoundWireSpec` is a total translation without
acyclicity, arity, or wire-bound validation (matching `gmwCodeWireSpec`); strict ordering,
dependency bounds, evaluation soundness, and barrier chaining are proved on serialized typed
circuits, while `reactiveSFECodeStride_pos`, `length_reactiveSFERoundOpenWires`,
`length_reactiveSFERoundPartyCmds_le`, `mem_reactiveSFERoundWireSpec_input_iff`, and
`reactiveSFERoundOpenWires_bounds` hold on every raw `CircuitCode`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReactiveSFERealQ`, `Cslib.Crypto.Protocols.UC.ReactiveSFERealR`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERealNetPort`: `κ`-independent routed real-network message
  types and binary word port pairing `reactiveSFEPartyPort` with `gmwAuthComposeNetPort` (mirroring
  `gmwCircuitFamilyRealNetPort` in `CircuitFamily.CodeLayout`).
* `Cslib.Crypto.Protocols.UC.reactiveSFECodeStride`,
  `Cslib.Crypto.Protocols.UC.reactiveSFECap`: per-round wire stride and total capacity schedule.
* `Cslib.Crypto.Protocols.UC.reactiveSFEShiftGate`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERoundWireSpec`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERoundOpenWires`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERoundPartyCmds`: gate shifter, per-round wire spec, opening
  list, and per-party command compiler.
* `Cslib.Crypto.Protocols.UC.reactiveSFEExpectedVal`,
  `Cslib.Crypto.Protocols.UC.ReactiveWireDeps`: expected logical wire values and dependency-closure
  invariant across rounds.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveSFECodeStride_eq`,
  `Cslib.Crypto.Protocols.UC.length_reactiveSFERoundPartyCmds_le`: exact typed-circuit stride and
  raw-code command-count bound (paired with interface lemmas `reactiveSFECodeStride_pos`, ensuring
  `w / stride` and `w % stride` never divide by zero, and `length_reactiveSFERoundOpenWires`).
* `Cslib.Crypto.Protocols.UC.reactiveSFERoundWireSpec_sorted`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERoundWireSpec_bounds`,
  `Cslib.Crypto.Protocols.UC.mem_reactiveSFERoundWireSpec_input_iff`,
  `Cslib.Crypto.Protocols.UC.mem_reactiveSFERoundOpenWires_iff`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERoundOpenWires_bounds`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERoundPartyCmds_wiresLt`: ordering, block-range, membership,
  and wire-bound laws (input membership and open-wire block bounds hold for arbitrary raw
  `CircuitCode`).
* `Cslib.Crypto.Protocols.UC.div_mod_stride`: quotient and remainder recovery for strided indices
  `r * stride + loc` with `loc < stride`.
* `Cslib.Crypto.Protocols.UC.reactiveSFEExpectedVal_zeroBarrier`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEExpectedVal_outWire`,
  `Cslib.Crypto.Protocols.UC.evalWireOp_eq_reactiveSFEExpectedVal`: evaluation soundness via a
  one-party round slice into `evalWireOp_eq_gmwExpectedVal`.
* `Cslib.Crypto.Protocols.UC.ReactiveWireDeps.of_zeroBarrier`,
  `Cslib.Crypto.Protocols.UC.ReactiveWireDeps.zeroBarrier_of_openWire`: input completeness and
  cross-round zero-barrier chaining.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_reactiveSFECodeStride`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_reactiveSFERoundWireSpec`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_reactiveSFERoundOpenWires`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_reactiveSFERoundPartyCmds`: polynomial-time
  compilation certificates (with binary `encNat` round index and no `of_finite` on wires/circuits).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM
open Cslib.Complexity (CircuitCode)

/-! ### Routed real-network word port -/

/-- Routed real-network query type of the `fAuthGMWWord`-hybrid reactive SFE protocol. -/
abbrev ReactiveSFERealQ (n : ℕ) : Type :=
  RoutedNetQ n ReactiveSFEInput (GMWAuthComposeNetQ n)

/-- Routed real-network reply type of the `fAuthGMWWord`-hybrid reactive SFE protocol. -/
abbrev ReactiveSFERealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (GMWAuthComposeNetR n)

/-- Total binary routed real-network word port for the `fAuthGMWWord`-hybrid reactive SFE protocol
(`[NeZero n]`), pairing `reactiveSFEPartyPort n` with `gmwAuthComposeNetPort n`. -/
abbrev reactiveSFERealNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveSFERealQ n) (ReactiveSFERealR n) :=
  WordPort.sum (reactiveSFEPartyPort n) (gmwAuthComposeNetPort n)

/-! ### Raw-code round-strided layout -/

/-- Per-round wire-ID stride for a transition circuit code: `gmwCodeCap 1 (wState + n * wIn) code`.
-/
@[expose] def reactiveSFECodeStride (n wState wIn : ℕ) (code : CircuitCode) : ℕ :=
  gmwCodeCap 1 (wState + n * wIn) code

/-- Total `fAuthGMW` wire-ID capacity schedule `κ ↦ maxRounds κ * stride κ`. -/
@[expose] def reactiveSFECap (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) : ℕ :=
  cfg.maxRounds κ * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code

/-- Shift every operand wire ID of an `AuthGMWGateOp` by `+ base`. -/
@[expose] def reactiveSFEShiftGate (base : ℕ) : AuthGMWGateOp → AuthGMWGateOp
  | .const b => .const b
  | .not u => .not (base + u)
  | .xor u v => .xor (base + u) (base + v)
  | .and u v => .and (base + u) (base + v)

/-- Wire specification for round `r`, occupying `[r * stride, (r + 1) * stride)` and reusing
`(gmwCodeWireSpec 1 (wState + n * wIn) code).drop (mIn + 1)` for the barrier tail, gates, and
masked outputs. -/
@[expose] def reactiveSFERoundWireSpec (n wState wIn : ℕ) (code : CircuitCode) (r : ℕ) :
    List (ℕ × AuthGMWWireOp n) :=
  let mIn := wState + n * wIn
  let stride := gmwCodeCap 1 mIn code
  let outBase := gmwCodeOutBase 1 mIn code
  let zb := gmwZeroBarrier 1 mIn
  let base := r * stride
  let prev := (r - 1) * stride
  let stateIn : List (ℕ × AuthGMWWireOp n) :=
    (List.range wState).map fun k =>
      (base + k, .gate (if r = 0 then .const false else .xor (prev + outBase + k) (prev + zb)))
  let partyIn : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k => (base + wState + owner.val * wIn + k, .input owner)
  let bar0 : ℕ × AuthGMWWireOp n :=
    (base + mIn, .gate (if r = 0 then .const false else .xor (prev + zb) (prev + zb)))
  let tail : List (ℕ × AuthGMWWireOp n) :=
    ((gmwCodeWireSpec 1 mIn code).drop (mIn + 1)).map fun
      | (loc, .gate g) => (base + loc, .gate (reactiveSFEShiftGate base g))
      | (loc, .input _) => (base + loc, .gate (.const false))
  stateIn ++ partyIn ++ bar0 :: tail

/-- Wires opened to party `i` in round `r`: round `r`'s zero barrier followed by party `i`'s
`(code.2.length - wState) / n` masked output wires (skipping the `wState` hidden next-state wires).
-/
@[expose] def reactiveSFERoundOpenWires (n wState wIn : ℕ) (code : CircuitCode) (r : ℕ)
    (i : Fin n) : List ℕ :=
  let mIn := wState + n * wIn
  let base := r * gmwCodeCap 1 mIn code
  let outBase := gmwCodeOutBase 1 mIn code
  let wOut := (code.2.length - wState) / n
  (base + gmwZeroBarrier 1 mIn) ::
    (List.range wOut).map fun j => base + (outBase + wState + (i.val * wOut + j))

/-- Party `i`'s `fAuthGMW` submission commands for round `r` with raw input bits `val`. -/
@[expose] def reactiveSFERoundPartyCmds (n wState wIn : ℕ) (code : CircuitCode) (r : ℕ)
    (i : Fin n) (val : List Bool) : List (AuthGMWInput n) :=
  let off := r * reactiveSFECodeStride n wState wIn code + wState + i.val * wIn
  (reactiveSFERoundWireSpec n wState wIn code r).map (fun
    | (w, .input owner) =>
      .commitInput w owner (if owner = i ∧ off ≤ w then val.getD (w - off) false else false)
    | (w, .gate g) => .gate w g) ++
  (List.finRange n).flatMap fun p =>
    (reactiveSFERoundOpenWires n wState wIn code r p).map fun w => .openTo w p

/-- `reactiveSFECodeStride` is always strictly positive (in fact at least `2`). -/
theorem reactiveSFECodeStride_pos (n wState wIn : ℕ) (code : CircuitCode) :
    0 < reactiveSFECodeStride n wState wIn code := by
  simp only [reactiveSFECodeStride, gmwCodeCap, gmwCodeOutBase, gmwGateBase]
  omega

/-- Exact formula for `reactiveSFECodeStride` on a typed transition circuit `C`. -/
theorem reactiveSFECodeStride_eq {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)) :
    reactiveSFECodeStride n wState wIn C.code =
      2 * (wState + n * wIn) + 2 + 3 * C.size + (wState + n * wOut) := by
  rw [reactiveSFECodeStride, gmwCodeCap, gmwCodeOutBase, gmwGateBase, Circuit.length_code_fst,
    Nat.one_mul]
  simp only [Circuit.code, List.length_ofFn]

/-- Exact length of `reactiveSFERoundOpenWires`. -/
@[simp] theorem length_reactiveSFERoundOpenWires (n wState wIn : ℕ) (code : CircuitCode) (r : ℕ)
    (i : Fin n) :
    (reactiveSFERoundOpenWires n wState wIn code r i).length =
      (code.2.length - wState) / n + 1 := by
  simp [reactiveSFERoundOpenWires]

/-- Command-count bound for `reactiveSFERoundPartyCmds` on any raw `CircuitCode`. -/
theorem length_reactiveSFERoundPartyCmds_le (n wState wIn : ℕ) (code : CircuitCode) (r : ℕ)
    (i : Fin n) (val : List Bool) :
    (reactiveSFERoundPartyCmds n wState wIn code r i val).length ≤
      reactiveSFECodeStride n wState wIn code + n * ((code.2.length - wState) / n + 1) := by
  let mIn := wState + n * wIn
  have hpi : ((List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k =>
        (r * gmwCodeCap 1 mIn code + wState + owner.val * wIn + k,
          AuthGMWWireOp.input owner)).length ≤ n * wIn :=
    (List.length_flatMap_le (k := wIn) fun _ _ => by simp).trans_eq (by simp)
  have hgmw : (gmwCodeWireSpec 1 mIn code).length ≤ gmwCodeCap 1 mIn code := by
    have hbar : (gmwBarrierSpec 1 mIn).length = 1 * mIn + 2 := by
      simp only [gmwBarrierSpec, List.length_append, List.length_cons, List.length_map,
        List.length_range, List.length_nil]
    have hfr : List.finRange 1 = [0] := rfl
    simp only [gmwCodeWireSpec, gmwCodeCap, gmwCodeOutBase, gmwGateBase, hfr, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_range,
      List.length_zipIdx, hbar]
    refine Nat.add_le_add_right (Nat.add_le_add (by omega) ?_) _
    exact (List.length_flatMap_le (k := 3) fun ⟨⟨op, _⟩, _⟩ _ => by
      cases op <;> simp [gmwGateEntries]).trans_eq (by simp [Nat.mul_comm])
  have hopen : ((List.finRange n).flatMap fun p =>
      (reactiveSFERoundOpenWires n wState wIn code r p).map fun w =>
        AuthGMWInput.openTo w p).length ≤ n * ((code.2.length - wState) / n + 1) :=
    (List.length_flatMap_le (k := (code.2.length - wState) / n + 1) fun _ _ => by simp).trans_eq
      (by simp)
  have hcap : mIn + 1 ≤ gmwCodeCap 1 mIn code := by
    simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase, Nat.one_mul]
    omega
  dsimp only [mIn] at hpi hgmw hcap
  simp only [reactiveSFERoundPartyCmds, reactiveSFERoundWireSpec, reactiveSFECodeStride,
    List.length_append, List.length_map, List.length_range, List.length_cons, List.length_drop]
  omega

/-! ### One-party cast and structural properties on typed circuits -/

private def castCircuit {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (C : Circuit Boolean.signature a b) : Circuit Boolean.signature a' b' :=
  ha ▸ hb ▸ C

private theorem code_castCircuit {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (C : Circuit Boolean.signature a b) : (castCircuit ha hb C).code = C.code := by
  subst ha
  subst hb
  rfl

private theorem eval_castCircuit {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (C : Circuit Boolean.signature a b) (x : Fin a' → Bool) (j : Fin b') :
    (castCircuit ha hb C).eval Boolean.interpretation x j =
      C.eval Boolean.interpretation (fun i => x (i.cast ha)) (j.cast hb.symm) := by
  subst ha
  subst hb
  rfl

private abbrev toOneParty {mIn mOut : ℕ} (C : Circuit Boolean.signature mIn mOut) :
    Circuit Boolean.signature (1 * mIn) (1 * mOut) :=
  castCircuit (Nat.one_mul mIn).symm (Nat.one_mul mOut).symm C

private theorem gmwCodeWireSpec_one_eq {mIn mOut : ℕ} (C : Circuit Boolean.signature mIn mOut) :
    gmwCodeWireSpec 1 mIn C.code = gmwWireSpec 1 mIn mOut (toOneParty C) := by
  rw [← code_castCircuit (Nat.one_mul mIn).symm (Nat.one_mul mOut).symm C]
  exact gmwCodeWireSpec_eq_gmwWireSpec 1 mIn mOut (toOneParty C)

private theorem gmwCodeCap_one_eq {mIn mOut : ℕ} (C : Circuit Boolean.signature mIn mOut) :
    gmwCodeCap 1 mIn C.code = gmwCapVal 1 mIn mOut (toOneParty C) := by
  rw [← code_castCircuit (Nat.one_mul mIn).symm (Nat.one_mul mOut).symm C]
  exact gmwCodeCap_eq_gmwCapVal 1 mIn mOut (toOneParty C)

private theorem gmwCodeOutBase_one_eq {mIn mOut : ℕ} (C : Circuit Boolean.signature mIn mOut) :
    gmwCodeOutBase 1 mIn C.code = gmwOutBase 1 mIn (toOneParty C) := by
  rw [← code_castCircuit (Nat.one_mul mIn).symm (Nat.one_mul mOut).symm C]
  exact gmwCodeOutBase_eq_gmwOutBase 1 mIn (toOneParty C)

private theorem gmwCodeWireSpec_one_prefix (mIn : ℕ) (code : CircuitCode) :
    (gmwCodeWireSpec 1 mIn code).take (mIn + 1) =
      (List.range mIn).map (fun k => (k, AuthGMWWireOp.input (0 : Fin 1))) ++
        [(mIn, AuthGMWWireOp.gate (.const false))] := by
  have hfr : List.finRange 1 = [0] := rfl
  simp only [gmwCodeWireSpec, gmwBarrierSpec, gmwBarrier, hfr, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul,
    Nat.add_zero, List.append_assoc, List.cons_append]
  rw [List.take_append]
  simp

private theorem gmwCodeWireSpec_one_drop_props {mIn mOut : ℕ}
    (C : Circuit Boolean.signature mIn mOut) {p : ℕ × AuthGMWWireOp 1}
    (hp : p ∈ (gmwCodeWireSpec 1 mIn C.code).drop (mIn + 1)) :
    p ∈ gmwWireSpec 1 mIn mOut (toOneParty C) ∧ mIn < p.1 ∧
      p.1 < gmwCodeCap 1 mIn C.code ∧ (∃ g, p.2 = .gate g) ∧ ∀ u ∈ p.2.deps, u < p.1 := by
  have hmem : p ∈ gmwWireSpec 1 mIn mOut (toOneParty C) :=
    gmwCodeWireSpec_one_eq C ▸ List.mem_of_mem_drop hp
  have hsort : ((gmwCodeWireSpec 1 mIn C.code).map Prod.fst).Pairwise (· < ·) :=
    gmwCodeWireSpec_one_eq C ▸ gmwWireSpec_sorted 1 mIn mOut (toOneParty C)
  have hsplit := (List.take_append_drop (mIn + 1) (gmwCodeWireSpec 1 mIn C.code)).symm
  rw [hsplit, List.map_append, List.pairwise_append] at hsort
  have hbar : mIn ∈ ((gmwCodeWireSpec 1 mIn C.code).take (mIn + 1)).map Prod.fst := by
    rw [gmwCodeWireSpec_one_prefix]
    simp
  have hgt : mIn < p.1 := hsort.2.2 mIn hbar p.1 (List.mem_map_of_mem hp)
  obtain ⟨hlt, hdeps⟩ := gmwWireSpec_mem_lt_cap hmem
  refine ⟨hmem, hgt, gmwCodeCap_one_eq C ▸ hlt, ?_, hdeps⟩
  rcases p with ⟨pw, pop⟩
  cases pop with
  | gate g => exact ⟨g, rfl⟩
  | input _ =>
    have hin := (mem_gmwWireSpec_input_iff.mp hmem).1
    dsimp only at hgt
    omega

private theorem gmwCodeWireSpec_one_mem_drop {mIn mOut : ℕ}
    (C : Circuit Boolean.signature mIn mOut) {p : ℕ × AuthGMWWireOp 1}
    (hp : p ∈ gmwWireSpec 1 mIn mOut (toOneParty C)) (hgt : mIn < p.1) :
    p ∈ (gmwCodeWireSpec 1 mIn C.code).drop (mIn + 1) := by
  have hmem : p ∈ (gmwCodeWireSpec 1 mIn C.code).take (mIn + 1) ++
      (gmwCodeWireSpec 1 mIn C.code).drop (mIn + 1) := by
    rwa [List.take_append_drop, gmwCodeWireSpec_one_eq]
  rcases List.mem_append.mp hmem with htake | hdrop
  · rw [gmwCodeWireSpec_one_prefix] at htake
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at htake
    rcases htake with ⟨k, hk, rfl⟩ | rfl <;> omega
  · exact hdrop

private theorem fin_mul_add_lt {n w k : ℕ} (i : Fin n) (hk : k < w) :
    i.val * w + k < n * w := by
  have h := Nat.mul_le_mul_right w i.isLt
  rw [Nat.succ_mul] at h
  omega

private theorem deps_shiftGate {n : ℕ} (base : ℕ) (g : AuthGMWGateOp) :
    (AuthGMWWireOp.gate (n := n) (reactiveSFEShiftGate base g)).deps =
      (AuthGMWWireOp.gate (n := 1) g).deps.map (base + ·) := by
  cases g <;> rfl

private theorem roundPartyIn_fsts (n wState wIn base : ℕ) :
    ((List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k =>
        (base + wState + owner.val * wIn + k, AuthGMWWireOp.input owner)).map Prod.fst
      |>.Pairwise (· < ·) := by
  rw [List.map_flatMap, List.pairwise_flatMap]
  refine ⟨fun o _ => ?_, (List.pairwise_lt_finRange n).imp fun {a b} hab x hx y hy => ?_⟩
  · simp only [List.map_map, Function.comp_def, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  · simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hx hy
    obtain ⟨ka, hka, rfl⟩ := hx
    obtain ⟨kb, _, rfl⟩ := hy
    have hmul : (a.val + 1) * wIn ≤ b.val * wIn := Nat.mul_le_mul_right wIn hab
    rw [Nat.succ_mul] at hmul
    omega

/-- On a serialized typed transition circuit, `reactiveSFERoundWireSpec` lists wire IDs in strictly
increasing order. -/
theorem reactiveSFERoundWireSpec_sorted {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)) (r : ℕ) :
    ((reactiveSFERoundWireSpec n wState wIn C.code r).map Prod.fst).Pairwise (· < ·) := by
  let mIn := wState + n * wIn
  let base := r * gmwCodeCap 1 (wState + n * wIn) C.code
  have hdrop_sort : (((gmwCodeWireSpec 1 mIn C.code).drop (mIn + 1)).map Prod.fst).Pairwise
      (· < ·) := by
    rw [List.map_drop]
    exact (gmwCodeWireSpec_one_eq C ▸ gmwWireSpec_sorted 1 mIn _ (toOneParty C)).drop
  dsimp only [reactiveSFERoundWireSpec]
  simp only [List.map_append, List.map_cons]
  have htail_fst : (((gmwCodeWireSpec 1 (wState + n * wIn) C.code).drop
      (wState + n * wIn + 1)).map (fun (p : ℕ × AuthGMWWireOp 1) => match p with
        | (loc, .gate g) => (r * gmwCodeCap 1 (wState + n * wIn) C.code + loc,
            AuthGMWWireOp.gate (n := n)
              (reactiveSFEShiftGate (r * gmwCodeCap 1 (wState + n * wIn) C.code) g))
        | (loc, .input _) => (r * gmwCodeCap 1 (wState + n * wIn) C.code + loc,
            AuthGMWWireOp.gate (.const false)))).map Prod.fst =
      (((gmwCodeWireSpec 1 mIn C.code).drop (mIn + 1)).map Prod.fst).map (base + ·) := by
    simp only [List.map_map]
    exact List.map_congr_left fun ⟨_, op⟩ _ => by cases op <;> rfl
  rw [htail_fst]
  simp only [List.pairwise_append, List.pairwise_cons]
  refine ⟨⟨?_, roundPartyIn_fsts n wState wIn base, ?_⟩,
    ⟨?_, List.pairwise_map.mpr (hdrop_sort.imp fun h => by omega)⟩, ?_⟩
  · simp only [List.map_map, Function.comp_def, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  · intro x hx y hy
    simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_finRange, true_and] at hx hy
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨_, ⟨_, _, _, rfl⟩, rfl⟩ := hy
    omega
  · intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hy
    have := (gmwCodeWireSpec_one_drop_props C hp).2.1
    omega
  · intro x hx y hy
    have hxlt : x < base + mIn := by
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
        List.mem_finRange, true_and] at hx
      rcases hx with ⟨_, ⟨k, hk, rfl⟩, rfl⟩ | ⟨_, ⟨o, k, hk, rfl⟩, rfl⟩
      · omega
      · have := fin_mul_add_lt o hk
        omega
    have hyge : base + mIn ≤ y := by
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      · exact le_rfl
      · have := (gmwCodeWireSpec_one_drop_props C hp).2.1
        omega
    omega

/-- Every entry of `reactiveSFERoundWireSpec` on `C.code` lies in `[r * stride, (r + 1) * stride)`
and depends only on strictly earlier wires. -/
theorem reactiveSFERoundWireSpec_bounds {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)) (r : ℕ)
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ reactiveSFERoundWireSpec n wState wIn C.code r) :
    let stride := reactiveSFECodeStride n wState wIn C.code
    r * stride ≤ p.1 ∧ p.1 < (r + 1) * stride ∧ ∀ u ∈ p.2.deps, u < p.1 := by
  dsimp only [reactiveSFECodeStride]
  dsimp only [reactiveSFERoundWireSpec] at hp
  set stride := gmwCodeCap 1 (wState + n * wIn) C.code
  set outBase := gmwCodeOutBase 1 (wState + n * wIn) C.code
  set zb := gmwZeroBarrier 1 (wState + n * wIn)
  have hzb : zb < outBase := by
    simp only [zb, outBase, gmwZeroBarrier, gmwCodeOutBase, gmwGateBase]
    omega
  have hout : outBase + wState ≤ stride := by
    simp only [stride, outBase, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hmIn : wState + n * wIn < zb := by
    simp only [zb, gmwZeroBarrier, Nat.one_mul]
    omega
  have hprev : r ≠ 0 → (r - 1) * stride + stride = r * stride := fun hr => by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)]
  have hsucc : (r + 1) * stride = r * stride + stride := Nat.add_one_mul r stride
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons] at hp
  rcases hp with (⟨k, hk, rfl⟩ | ⟨o, k, hk, rfl⟩) | (rfl | ⟨⟨loc, op⟩, hdrop, rfl⟩)
  · refine ⟨by omega, by omega, fun u hu => ?_⟩
    by_cases hr : r = 0
    · simp [hr, AuthGMWWireOp.deps] at hu
    · have := hprev hr
      simp only [hr, ↓reduceIte, AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl <;> omega
  · have ho := fin_mul_add_lt o hk
    exact ⟨by omega, by omega, fun _ h => nomatch h⟩
  · refine ⟨by omega, by omega, fun u hu => ?_⟩
    by_cases hr : r = 0
    · simp [hr, AuthGMWWireOp.deps] at hu
    · have := hprev hr
      simp only [hr, ↓reduceIte, AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl <;> omega
  · obtain ⟨_, _, hlt, ⟨g, rfl⟩, hdeps⟩ := gmwCodeWireSpec_one_drop_props C hdrop
    dsimp only
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rw [deps_shiftGate, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have := hdeps v hv
    omega

private theorem roundWireSpec_unique {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {r w : ℕ} {op₁ op₂ : AuthGMWWireOp n}
    (h₁ : (w, op₁) ∈ reactiveSFERoundWireSpec n wState wIn C.code r)
    (h₂ : (w, op₂) ∈ reactiveSFERoundWireSpec n wState wIn C.code r) : op₁ = op₂ := by
  have hnd : ((reactiveSFERoundWireSpec n wState wIn C.code r).map Prod.fst).Nodup :=
    (reactiveSFERoundWireSpec_sorted C r).imp Nat.ne_of_lt
  have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnd)).mp hnd
  exact (Prod.mk.inj (hinj (w, op₁) h₁ (w, op₂) h₂ rfl)).2

/-- Input-wire membership characterization for `reactiveSFERoundWireSpec` on any raw `CircuitCode`.
-/
theorem mem_reactiveSFERoundWireSpec_input_iff {n wState wIn : ℕ} {code : CircuitCode}
    {r w : ℕ} {owner : Fin n} :
    (w, AuthGMWWireOp.input owner) ∈ reactiveSFERoundWireSpec n wState wIn code r ↔
      ∃ k < wIn, w = r * reactiveSFECodeStride n wState wIn code + wState +
        owner.val * wIn + k := by
  dsimp only [reactiveSFERoundWireSpec, reactiveSFECodeStride]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, false_or,
    AuthGMWWireOp.input.injEq]
  constructor
  · rintro (⟨o, k, hk, rfl, rfl⟩ | ⟨⟨_, op⟩, _, h⟩)
    · exact ⟨k, hk, rfl⟩
    · cases op <;> cases h
  · rintro ⟨k, hk, rfl⟩
    exact .inl ⟨owner, k, hk, rfl, rfl⟩

/-- Membership characterization for `reactiveSFERoundOpenWires` on `C.code`. -/
theorem mem_reactiveSFERoundOpenWires_iff {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {r w : ℕ} {i : Fin n} :
    w ∈ reactiveSFERoundOpenWires n wState wIn C.code r i ↔
      let mIn := wState + n * wIn
      let base := r * reactiveSFECodeStride n wState wIn C.code
      w = base + gmwZeroBarrier 1 mIn ∨
        ∃ j < wOut, w = base + (gmwCodeOutBase 1 mIn C.code + wState + (i.val * wOut + j)) := by
  have hdiv : (C.code.2.length - wState) / n = wOut := by
    simp [Circuit.code, Nat.mul_div_right _ i.pos]
  simp [reactiveSFERoundOpenWires, reactiveSFECodeStride, hdiv, eq_comm]

/-- Every wire in `reactiveSFERoundOpenWires` on any raw `CircuitCode` lies in
`[r * stride, (r + 1) * stride)`. -/
theorem reactiveSFERoundOpenWires_bounds {n wState wIn : ℕ} (code : CircuitCode)
    (r : ℕ) (i : Fin n) {w : ℕ}
    (hw : w ∈ reactiveSFERoundOpenWires n wState wIn code r i) :
    let stride := reactiveSFECodeStride n wState wIn code
    r * stride ≤ w ∧ w < (r + 1) * stride := by
  have hsucc := Nat.add_one_mul r (reactiveSFECodeStride n wState wIn code)
  simp only [reactiveSFERoundOpenWires, List.mem_cons, List.mem_map, List.mem_range] at hw
  rcases hw with rfl | ⟨j, hj, rfl⟩
  · simp only [reactiveSFECodeStride, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      gmwZeroBarrier] at hsucc ⊢
    omega
  · have hi := (fin_mul_add_lt i hj).trans_le (Nat.mul_div_le (code.2.length - wState) n)
    simp only [reactiveSFECodeStride, gmwCodeCap] at hsucc ⊢
    omega

/-- For `r < R`, every command emitted by `reactiveSFERoundPartyCmds` on `C.code` references only
wire IDs strictly below `R * stride`. -/
theorem reactiveSFERoundPartyCmds_wiresLt {n wState wIn wOut R r : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    (hr : r < R) (i : Fin n) (val : List Bool) {cmd : AuthGMWInput n}
    (hcmd : cmd ∈ reactiveSFERoundPartyCmds n wState wIn C.code r i val) :
    cmd.wiresLt (R * reactiveSFECodeStride n wState wIn C.code) := by
  set stride := reactiveSFECodeStride n wState wIn C.code
  have hR : (r + 1) * stride ≤ R * stride := Nat.mul_le_mul_right stride hr
  simp only [reactiveSFERoundPartyCmds, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hcmd
  rcases hcmd with ⟨⟨w, op⟩, hmem, rfl⟩ | ⟨p, w, hw, rfl⟩
  · obtain ⟨_, hlt, hdeps⟩ := reactiveSFERoundWireSpec_bounds C r hmem
    have hwM : w < R * stride := hlt.trans_le hR
    cases op with
    | input _ => exact hwM
    | gate g =>
      exact ⟨hwM, (AuthGMWWireOp.inBounds_iff_deps (R * stride) (.gate (n := n) g)).mpr
        fun u hu => (hdeps u hu).trans hwM⟩
  · exact (reactiveSFERoundOpenWires_bounds C.code r p hw).2.trans_le hR

/-! ### Expected wire values and evaluation soundness -/

private def roundFlatIn {n wState wIn : ℕ} (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (r : ℕ) : BitString (wState + n * wIn) :=
  Fin.append (BitString.ofList wState (reactiveSFEStateAt wState F xs r))
    (BitString.blocksEquiv.symm fun i => BitString.ofList wIn (xs r i))

/-- Expected logical Boolean value of wire `w` across all rounds for transition circuit `C` and
per-round inputs `xs`, delegating each round's block to `gmwExpectedVal 1`. -/
def reactiveSFEExpectedVal {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    (xs : ℕ → Fin n → List Bool) (w : ℕ) : Bool :=
  let stride := reactiveSFECodeStride n wState wIn C.code
  let FC := fun u => Cslib.Complexity.evalCircuitOutputs C.code u
  gmwExpectedVal 1 (wState + n * wIn) (wState + n * wOut) (toOneParty C)
    (fun _ => roundFlatIn FC xs (w / stride)) (w % stride)

private theorem gmwExpectedVal_one_input {mIn mOut : ℕ}
    (C : Circuit Boolean.signature mIn mOut) (x : BitString mIn) (u : Fin mIn) :
    gmwExpectedVal 1 mIn mOut (toOneParty C) (fun _ => x) u.val = x u :=
  (evalWireOp_eq_gmwExpectedVal (x := fun _ => x)
    (a := { cap := 0, inputVal := fun w _ => if h : w < mIn then some (x ⟨w, h⟩) else none })
    (fun i k _ hb => by simpa [gmwInputWire_eq, Fin.eq_zero i, k.isLt] using hb)
    (fun _ _ h => nomatch h) (mem_gmwWireSpec_input_iff.mpr ⟨by omega, Fin.eq_zero _⟩)
    (by simp [AuthGMWState.evalWireOp, u.isLt])).symm

private theorem gmwExpectedVal_one_out {mIn mOut : ℕ}
    (C : Circuit Boolean.signature mIn mOut) (x : BitString mIn) (j : Fin mOut) :
    gmwExpectedVal 1 mIn mOut (toOneParty C) (fun _ => x)
        (gmwCodeOutBase 1 mIn C.code + j.val) = C.eval Boolean.interpretation x j := by
  have hpos : gmwCodeOutBase 1 mIn C.code + j.val =
      gmwOutWire 1 mIn mOut (toOneParty C) 0 j := by
    rw [gmwCodeOutBase_one_eq]
    have hsub := gmwOutWire_sub_outBase 1 mIn mOut (toOneParty C) 0 j
    have hle := (gmwOutWire_bounds 1 mIn mOut (toOneParty C) 0 j).1
    simp only [finProdFinEquiv_apply_val, Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hsub
    omega
  rw [hpos, gmwExpectedVal_outWire, MPC.circuitFunctionality, BitString.block_apply,
    eval_castCircuit]
  congr 1
  funext i
  simp only [BitString.blocksEquiv_symm_apply, finProdFinEquiv, Equiv.coe_fn_symm_mk]
  exact congrArg x (Fin.ext (by simp [Fin.modNat, Nat.mod_eq_of_lt i.isLt]))

/-- Recover the round quotient `r` and in-round offset `loc` from a strided wire index
`r * stride + loc` when `loc < stride`. -/
theorem div_mod_stride {stride r loc : ℕ} (hloc : loc < stride) :
    (r * stride + loc) / stride = r ∧ (r * stride + loc) % stride = loc := by
  have hpos : 0 < stride := Nat.lt_of_le_of_lt (Nat.zero_le _) hloc
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hloc, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hloc]
  exact ⟨rfl, rfl⟩

private theorem expectedVal_add {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    (xs : ℕ → Fin n → List Bool) (r : ℕ) {loc : ℕ}
    (hloc : loc < reactiveSFECodeStride n wState wIn C.code) :
    reactiveSFEExpectedVal C xs (r * reactiveSFECodeStride n wState wIn C.code + loc) =
      gmwExpectedVal 1 (wState + n * wIn) (wState + n * wOut) (toOneParty C)
        (fun _ => roundFlatIn (fun u => Cslib.Complexity.evalCircuitOutputs C.code u) xs r)
        loc := by
  obtain ⟨hd, hm⟩ := div_mod_stride (r := r) hloc
  simp only [reactiveSFEExpectedVal, hd, hm]

private theorem ofFn_roundFlatIn {n wState wIn : ℕ} (F : List Bool → List Bool)
    {xs : ℕ → Fin n → List Bool} {r : ℕ} (hx : ∀ i, (xs r i).length = wIn) :
    List.ofFn (roundFlatIn (wState := wState) (wIn := wIn) F xs r) =
      reactiveSFEStateAt wState F xs r ++ (List.ofFn (xs r)).flatten := by
  simp only [roundFlatIn, List.ofFn_fin_append,
    BitString.ofFn_ofList (length_reactiveSFEStateAt ..),
    BitString.ofFn_blocksEquiv_symm, BitString.ofFn_ofList (hx _)]

/-- Round `r`'s zero-barrier wire always has expected value `false`. -/
theorem reactiveSFEExpectedVal_zeroBarrier {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    (xs : ℕ → Fin n → List Bool) (r : ℕ) :
    reactiveSFEExpectedVal C xs
        (r * reactiveSFECodeStride n wState wIn C.code + gmwZeroBarrier 1 (wState + n * wIn)) =
      false := by
  have hlt : gmwZeroBarrier 1 (wState + n * wIn) < reactiveSFECodeStride n wState wIn C.code := by
    rw [reactiveSFECodeStride_eq]
    simp only [gmwZeroBarrier, Nat.one_mul]
    omega
  rw [expectedVal_add C xs r hlt, gmwExpectedVal_zeroBarrier]

/-- Round `r`'s output wire for party `i`, bit `j < wOut`, has expected value matching
`reactiveSFEEvalAt` whenever `C` computes the padded output bits of `F` and all inputs through
round `r` have length `wIn`. -/
theorem reactiveSFEExpectedVal_outWire {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {F : List Bool → List Bool}
    (hC : ∀ x j, C.eval Boolean.interpretation x j = (F (List.ofFn x)).getD j.val false)
    {xs : ℕ → Fin n → List Bool} {r : ℕ} (hlen : ∀ t ≤ r, ∀ k, (xs t k).length = wIn)
    (i : Fin n) {j : ℕ} (hj : j < wOut) :
    reactiveSFEExpectedVal C xs
        (r * reactiveSFECodeStride n wState wIn C.code +
          (gmwCodeOutBase 1 (wState + n * wIn) C.code + wState + (i.val * wOut + j))) =
      (reactiveSFEEvalAt wState wOut F xs r i).getD j false := by
  let FC := fun u => Cslib.Complexity.evalCircuitOutputs C.code u
  have hij := fin_mul_add_lt i hj
  have hloc : gmwCodeOutBase 1 (wState + n * wIn) C.code + wState + (i.val * wOut + j) <
      reactiveSFECodeStride n wState wIn C.code := by
    simp only [reactiveSFECodeStride, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hFC : ∀ u : List Bool, u.length = wState + n * wIn → ∀ k < wState + n * wOut,
      (FC u).getD k false = (F u).getD k false := fun u hu k hk => by
    let x : Fin (wState + n * wIn) → Bool := fun t => u[t.val]'(by omega)
    have hx : List.ofFn x = u := List.ext_getElem (by simp [hu]) fun _ _ _ => by simp [x]
    dsimp only [FC]
    rw [← hx, Cslib.Complexity.evalCircuitOutputs_code, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dite_eq_left hk, Option.getD_some, hC x ⟨k, hk⟩]
  rw [← reactiveSFEEvalAt_congr hFC (fun _ _ => rfl) hlen i, expectedVal_add C xs r hloc,
    Nat.add_assoc, gmwExpectedVal_one_out C _ ⟨wState + (i.val * wOut + j), by omega⟩]
  simp only [reactiveSFEEvalAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
    Option.getD_some, ← ofFn_roundFlatIn FC (hlen r le_rfl)]
  dsimp only [FC]
  rw [Cslib.Complexity.evalCircuitOutputs_code, List.getElem?_ofFn,
    dite_eq_left (by omega : wState + (i.val * wOut + j) < wState + n * wOut), Option.getD_some]

private theorem evalWireOp_shiftGate {n : ℕ} (a : AuthGMWState n) (base stride loc : ℕ)
    (g : AuthGMWGateOp) (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := 1) g).deps, u < stride) :
    ({ cap := stride, wires := fun u => if u < stride then a.wires (base + u) else none } :
      AuthGMWState 1).evalWireOp loc (.gate g) =
      a.evalWireOp (base + loc) (.gate (reactiveSFEShiftGate base g)) := by
  cases g <;> simp_all [AuthGMWState.evalWireOp, reactiveSFEShiftGate, AuthGMWWireOp.deps]

private theorem expectedVal_stateIn_succ {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    {xs : ℕ → Fin n → List Bool} {r k : ℕ} (hlen : ∀ i, (xs r i).length = wIn) (hk : k < wState) :
    reactiveSFEExpectedVal C xs ((r + 1) * reactiveSFECodeStride n wState wIn C.code + k) =
      reactiveSFEExpectedVal C xs (r * reactiveSFECodeStride n wState wIn C.code +
        (gmwCodeOutBase 1 (wState + n * wIn) C.code + k)) := by
  have hst : gmwCodeOutBase 1 (wState + n * wIn) C.code + wState ≤
      reactiveSFECodeStride n wState wIn C.code := by
    simp [reactiveSFECodeStride, gmwCodeCap, Circuit.code]
  rw [expectedVal_add C xs (r + 1) (by omega), expectedVal_add C xs r (by omega),
    gmwExpectedVal_one_input C _ ⟨k, by omega⟩, gmwExpectedVal_one_out C _ ⟨k, by omega⟩]
  change Fin.append _ _ (Fin.castAdd (n * wIn) ⟨k, hk⟩) = _
  rw [Fin.append_left]
  simp only [BitString.ofList, reactiveSFEStateAt, reactiveSFENextState, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some,
    ← ofFn_roundFlatIn (fun u => Cslib.Complexity.evalCircuitOutputs C.code u) hlen,
    Cslib.Complexity.evalCircuitOutputs_code, show k < wState + n * wOut by omega]

/-- Evaluating any wire operation in round `r`'s `reactiveSFERoundWireSpec` against consistent wire
values and round-`r` committed input bits produces `reactiveSFEExpectedVal` (assuming the
immediately preceding round's `xs t i`, when `t + 1 = r`, has length `wIn`). -/
theorem evalWireOp_eq_reactiveSFEExpectedVal {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {a : AuthGMWState n} {xs : ℕ → Fin n → List Bool} {r w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hlen : ∀ t, t + 1 = r → ∀ i, (xs t i).length = wIn)
    (hin : ∀ (i : Fin n) (k : ℕ), k < wIn → ∀ b,
      a.inputVal (r * reactiveSFECodeStride n wState wIn C.code + wState + i.val * wIn + k) i =
        some b → (xs r i).getD k false = b)
    (hw : ∀ u b, a.wires u = some b → b = reactiveSFEExpectedVal C xs u)
    (hspec : (w, op) ∈ reactiveSFERoundWireSpec n wState wIn C.code r)
    (heval : a.evalWireOp w op = some v) : v = reactiveSFEExpectedVal C xs w := by
  let stride := reactiveSFECodeStride n wState wIn C.code
  have hmIn : wState + n * wIn < stride := by
    have := reactiveSFECodeStride_eq C
    omega
  have hst : gmwCodeCap 1 (wState + n * wIn) C.code = stride := rfl
  simp only [reactiveSFERoundWireSpec, hst, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons] at hspec
  rcases hspec with (⟨k, hk, h⟩ | ⟨o, k, hk, h⟩) | (h | ⟨⟨loc, op₁⟩, hdrop, h⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases r with
    | zero =>
      simp only [↓reduceIte, AuthGMWState.evalWireOp, Option.some.injEq] at heval
      rw [← heval, expectedVal_add C xs 0 (by omega), gmwExpectedVal_one_input C _ ⟨k, by omega⟩]
      change false = Fin.append _ _ (Fin.castAdd (n * wIn) ⟨k, hk⟩)
      rw [Fin.append_left]
      simp [BitString.ofList, reactiveSFEStateAt, hk]
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, AuthGMWState.evalWireOp] at heval
      cases h1 : a.wires (r' * stride + gmwCodeOutBase 1 (wState + n * wIn) C.code + k) <;>
        cases h2 : a.wires (r' * stride + gmwZeroBarrier 1 (wState + n * wIn)) <;>
        simp only [h1, h2, Option.some.injEq, reduceCtorEq] at heval
      rw [← heval, hw _ _ h1, Nat.add_assoc,
        (hw _ _ h2).trans (reactiveSFEExpectedVal_zeroBarrier C xs r'),
        Bool.xor_false, expectedVal_stateIn_succ C (hlen r' rfl) hk]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hok := fin_mul_add_lt o hk
    rw [show r * stride + wState + o.val * wIn + k = r * stride + (wState + (o.val * wIn + k)) by
        omega, expectedVal_add C xs r (by omega), gmwExpectedVal_one_input C _ ⟨_, by omega⟩]
    change v = Fin.append _ _ (Fin.natAdd wState ⟨o.val * wIn + k, hok⟩)
    have hfe : finProdFinEquiv.symm (⟨o.val * wIn + k, hok⟩ : Fin (n * wIn)) = (o, ⟨k, hk⟩) :=
      finProdFinEquiv.injective (Fin.ext (by
        simp only [Equiv.apply_symm_apply, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]))
    rw [Fin.append_right, BitString.blocksEquiv_symm_apply, hfe]
    exact (hin o k hk v heval).symm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    rw [expectedVal_add C xs r hmIn]
    refine Eq.trans ?_ (evalWireOp_eq_gmwExpectedVal (a := { cap := 0 }) (fun _ _ _ h => nomatch h)
      (fun _ _ h => nomatch h) (op := .gate (.const false))
      (by simp [gmwWireSpec_eq, gmwBarrierSpec, gmwBarrier]) rfl)
    cases r with
    | zero => simpa [AuthGMWState.evalWireOp] using heval.symm
    | succ r' =>
      cases h1 : a.wires (r' * stride + gmwZeroBarrier 1 (wState + n * wIn)) with
      | none => simp [AuthGMWState.evalWireOp, h1] at heval
      | some _ => simpa [AuthGMWState.evalWireOp, h1] using heval.symm
  · obtain ⟨hmem, _, hlt, ⟨g, rfl⟩, hdeps⟩ := gmwCodeWireSpec_one_drop_props C hdrop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [expectedVal_add C xs r hlt]
    refine evalWireOp_eq_gmwExpectedVal (a := {
        cap := stride, wires := fun u => if u < stride then a.wires (r * stride + u) else none })
      (fun _ _ _ h0 => nomatch h0) (fun u b hu => ?_) hmem
      ((evalWireOp_shiftGate a (r * stride) stride loc g
        fun u hu => (hdeps u hu).trans hlt).trans heval)
    dsimp only at hu
    split_ifs at hu with hult
    exact (hw _ _ hu).trans (expectedVal_add C xs r hult)

/-! ### Cross-round dependency closure -/

/-- Dependency-closure invariant for `fAuthGMW` across reactive rounds of `C` (like `WireDeps`):
every defined wire belongs to its round's `reactiveSFERoundWireSpec`, has all operand wires defined,
and (if an input wire) has its owner's committed bit recorded. -/
structure ReactiveWireDeps {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    (a : AuthGMWState n) : Prop where
  /-- Per-defined-wire specification and dependency witness. -/
  spec : ∀ w, (a.wires w).isSome = true →
    ∃ op, (w, op) ∈ reactiveSFERoundWireSpec n wState wIn C.code
        (w / reactiveSFECodeStride n wState wIn C.code) ∧
      (∀ u ∈ op.deps, (a.wires u).isSome = true) ∧
      (∀ owner, op = .input owner → (a.inputVal w owner).isSome = true)

private theorem mem_roundSpec_of_gmw_gate {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)) (r : ℕ)
    {loc : ℕ} {g : AuthGMWGateOp}
    (hmem : (loc, AuthGMWWireOp.gate g) ∈
      gmwWireSpec 1 (wState + n * wIn) (wState + n * wOut) (toOneParty C))
    (hgt : wState + n * wIn < loc) :
    let base := r * reactiveSFECodeStride n wState wIn C.code
    (base + loc, AuthGMWWireOp.gate (reactiveSFEShiftGate base g)) ∈
      reactiveSFERoundWireSpec n wState wIn C.code r := by
  have hd := gmwCodeWireSpec_one_mem_drop C hmem hgt
  simp only [reactiveSFERoundWireSpec, reactiveSFECodeStride, List.mem_append, List.mem_cons]
  exact .inr (.inr (List.mem_map.mpr ⟨(loc, .gate g), hd, rfl⟩))

private theorem ReactiveWireDeps.deps_of_mem {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {a : AuthGMWState n} (hd : ReactiveWireDeps C a) {r w : ℕ} {op : AuthGMWWireOp n}
    (hmem : (w, op) ∈ reactiveSFERoundWireSpec n wState wIn C.code r)
    (hdef : (a.wires w).isSome = true) :
    ∀ u ∈ op.deps, (a.wires u).isSome = true := by
  obtain ⟨hlo, hhi, _⟩ := reactiveSFERoundWireSpec_bounds C r hmem
  have hdiv : w / reactiveSFECodeStride n wState wIn C.code = r := Nat.div_eq_of_lt_le hlo hhi
  obtain ⟨op', hop', hdeps, _⟩ := hd.spec w hdef
  rw [hdiv] at hop'
  exact roundWireSpec_unique hop' hmem ▸ hdeps

/-- Once round `r`'s zero barrier is defined under `ReactiveWireDeps`, every party has committed
all `wIn` of its round-`r` input bits and every earlier round `t ≤ r` also has its zero barrier
defined. -/
theorem ReactiveWireDeps.of_zeroBarrier {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {a : AuthGMWState n} (hd : ReactiveWireDeps C a) :
    ∀ r, (a.wires (r * reactiveSFECodeStride n wState wIn C.code +
        gmwZeroBarrier 1 (wState + n * wIn))).isSome = true →
      (∀ (i : Fin n) (k : ℕ), k < wIn →
        (a.inputVal (r * reactiveSFECodeStride n wState wIn C.code + wState +
          i.val * wIn + k) i).isSome = true) ∧
      ∀ t ≤ r, (a.wires (t * reactiveSFECodeStride n wState wIn C.code +
        gmwZeroBarrier 1 (wState + n * wIn))).isSome = true := by
  let mIn := wState + n * wIn
  let stride := reactiveSFECodeStride n wState wIn C.code
  let zb := gmwZeroBarrier 1 mIn
  have hchain (r : ℕ) (hzb : (a.wires (r * stride + zb)).isSome = true) :
      (a.wires (r * stride + mIn)).isSome = true ∧
        ∀ s < mIn, (a.wires (r * stride + s)).isSome = true := by
    have hzb_mem : (zb, AuthGMWWireOp.gate (.xor (mIn + mIn) (mIn + mIn))) ∈
        gmwWireSpec 1 mIn (wState + n * wOut) (toOneParty C) := by
      rw [gmwWireSpec_eq]
      simp [gmwBarrierSpec, gmwBarrier, zb]
    have hzb_gt : mIn < zb := by simp [zb, gmwZeroBarrier, Nat.two_mul]
    have htop := hd.deps_of_mem (mem_roundSpec_of_gmw_gate C r hzb_mem hzb_gt) hzb
      (r * stride + (mIn + mIn)) (by simp [reactiveSFEShiftGate, AuthGMWWireOp.deps, stride])
    have hbar : ∀ t, t ≤ mIn → (a.wires (r * stride + (mIn + t))).isSome = true →
        (a.wires (r * stride + mIn)).isSome = true ∧
          ∀ s < t, (a.wires (r * stride + s)).isSome = true := fun t => by
      induction t with
      | zero => exact fun _ h0 => ⟨h0, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
      | succ t ih =>
        intro ht hdt
        have hm : (mIn + (t + 1), AuthGMWWireOp.gate (.xor (mIn + t) t)) ∈
            gmwWireSpec 1 mIn (wState + n * wOut) (toOneParty C) := by
          rw [gmwWireSpec_eq]
          simp only [gmwBarrierSpec, gmwBarrier, Nat.one_mul, List.mem_append, List.mem_cons,
            List.mem_map, List.mem_range]
          exact .inl (.inl (.inr (.inl (.inr ⟨t, ht, rfl⟩))))
        have hdp := hd.deps_of_mem (mem_roundSpec_of_gmw_gate C r hm (by omega)) hdt
        obtain ⟨hb0, hlt⟩ := ih (Nat.le_of_succ_le ht)
          (hdp _ (by simp [reactiveSFEShiftGate, AuthGMWWireOp.deps, stride]))
        exact ⟨hb0, fun s hs => (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (hlt s)
          fun h => h ▸ hdp _ (by simp [reactiveSFEShiftGate, AuthGMWWireOp.deps, stride])⟩
    exact hbar mIn le_rfl htop
  have hpre : ∀ r, (a.wires (r * stride + zb)).isSome = true →
      ∀ t ≤ r, (a.wires (t * stride + zb)).isSome = true := fun r => by
    induction r with
    | zero => exact fun hzb t ht => Nat.eq_zero_of_le_zero ht ▸ hzb
    | succ r' ih =>
      intro hzb t ht
      have hb0_mem : ((r' + 1) * stride + mIn,
          AuthGMWWireOp.gate (.xor (r' * stride + zb) (r' * stride + zb))) ∈
          reactiveSFERoundWireSpec n wState wIn C.code (r' + 1) := by
        simp [reactiveSFERoundWireSpec, stride, reactiveSFECodeStride, mIn, zb]
      have hprev := hd.deps_of_mem hb0_mem (hchain _ hzb).1 (r' * stride + zb)
        (by simp [AuthGMWWireOp.deps])
      exact (Nat.le_succ_iff.mp ht).elim (ih hprev t) fun h => h ▸ hzb
  intro r hzb
  refine ⟨fun i k hk => ?_, hpre r hzb⟩
  have hmem := (mem_reactiveSFERoundWireSpec_input_iff (wState := wState) (code := C.code)
    (r := r) (owner := i)).mpr ⟨k, hk, rfl⟩
  have hdef : (a.wires (r * stride + wState + i.val * wIn + k)).isSome = true := by
    simpa only [Nat.add_assoc] using
      (hchain r hzb).2 _ (Nat.add_lt_add_left (fin_mul_add_lt i hk) _)
  obtain ⟨hlo, hhi, _⟩ := reactiveSFERoundWireSpec_bounds C r hmem
  obtain ⟨op', hop', _, hin⟩ := hd.spec _ hdef
  rw [Nat.div_eq_of_lt_le hlo hhi] at hop'
  exact hin i (roundWireSpec_unique hop' hmem)

/-- Once any wire in `reactiveSFERoundOpenWires` for round `r` is defined under `ReactiveWireDeps`,
round `r`'s zero barrier is defined. -/
theorem ReactiveWireDeps.zeroBarrier_of_openWire {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {a : AuthGMWState n} (hd : ReactiveWireDeps C a) {r w : ℕ} {i : Fin n}
    (hopen : w ∈ reactiveSFERoundOpenWires n wState wIn C.code r i)
    (hdef : (a.wires w).isSome = true) :
    (a.wires (r * reactiveSFECodeStride n wState wIn C.code +
      gmwZeroBarrier 1 (wState + n * wIn))).isSome = true := by
  let mIn := wState + n * wIn
  rcases mem_reactiveSFERoundOpenWires_iff.mp hopen with rfl | ⟨j, hj, rfl⟩
  · exact hdef
  · have hu : wState + (i.val * wOut + j) < 1 * (wState + n * wOut) := by
      have := fin_mul_add_lt i hj
      omega
    let u : Fin (1 * (wState + n * wOut)) := ⟨wState + (i.val * wOut + j), hu⟩
    let src : ℕ := match (toOneParty C).outputs u with
      | .input t => t.val
      | .gate k => gmwGateOut 1 mIn k.val
    have hmem : (gmwCodeOutBase 1 mIn C.code + u.val,
        AuthGMWWireOp.gate (.xor src (gmwZeroBarrier 1 mIn))) ∈
        gmwWireSpec 1 mIn (wState + n * wOut) (toOneParty C) := by
      rw [gmwCodeOutBase_one_eq, gmwWireSpec_eq]
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, gmwOutEntry]
      exact .inr ⟨u, by
        dsimp only [src]
        cases (toOneParty C).outputs u <;> rfl⟩
    have hgt : mIn < gmwCodeOutBase 1 mIn C.code + u.val := by
      simp only [gmwCodeOutBase, gmwGateBase, Nat.one_mul]
      omega
    have hrm := mem_roundSpec_of_gmw_gate C r hmem hgt
    rw [Nat.add_assoc (gmwCodeOutBase 1 mIn C.code)] at hdef
    exact hd.deps_of_mem hrm hdef _ (by simp [reactiveSFEShiftGate, AuthGMWWireOp.deps, mIn])

/-! ### Polynomial-time compilation certificates -/

section PolyTime

open ComputableInPolyTime

private theorem computable_shiftGate {γ : Type} {e : γ ↪ List Bool}
    {base : γ → ℕ} {g : γ → AuthGMWGateOp}
    (hb : ComputableInPolyTime base e encNat) (hg : ComputableInPolyTime g e encAuthGMWGateOp) :
    ComputableInPolyTime (fun a => reactiveSFEShiftGate (base a) (g a)) e encAuthGMWGateOp := by
  refine ((authGMWGateOp_elim_poly (eg := e) (ed := encAuthGMWGateOp)
    (fC := fun _ b => .const b) (fN := fun a u => .not (base a + u))
    (fX := fun a p => .xor (base a + p.1) (base a + p.2))
    (fA := fun a p => .and (base a + p.1) (base a + p.2))
    (computable_authGMWGateOp_of_sum (s := fun p => .inl p.2) (fun _ => rfl) (by realize_ppt))
    (computable_authGMWGateOp_not (by realize_ppt))
    (computable_authGMWGateOp_xor (by realize_ppt) (by realize_ppt))
    (computable_authGMWGateOp_and (by realize_ppt) (by realize_ppt))).comp (id'.prod hg)).of_enc_eq
    fun a => by
      dsimp only [Function.comp_apply]
      cases g a <;> rfl

/-- `reactiveSFECodeStride n` is unary-output polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_reactiveSFECodeStride (n : ℕ) {γ : Type}
    {e : γ ↪ List Bool} {wState wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwS : ComputableInPolyTime wState e encUnary)
    (hwI : ComputableInPolyTime wIn e encUnary)
    (hcode : ComputableInPolyTime code e Boolean.encCode) :
    ComputableInPolyTime (fun a => reactiveSFECodeStride n (wState a) (wIn a) (code a))
      e encUnary :=
  computableInPolyTime_gmwCodeCap 1 (unary_add' hwS (unary_mul' (const n) hwI)) hcode

/-- `reactiveSFERoundWireSpec n` is polynomial-time computable from unary `(wState, wIn)`,
`Boolean.encCode`, and binary `encNat` round index `r`. -/
@[fun_prop] theorem computableInPolyTime_reactiveSFERoundWireSpec (n : ℕ) {γ : Type}
    {e : γ ↪ List Bool} {wState wIn r : γ → ℕ} {code : γ → CircuitCode}
    (hwS : ComputableInPolyTime wState e encUnary)
    (hwI : ComputableInPolyTime wIn e encUnary)
    (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hr : ComputableInPolyTime r e encNat) :
    ComputableInPolyTime (fun a => reactiveSFERoundWireSpec n (wState a) (wIn a) (code a) (r a))
      e (encGMWWireSpec n) := by
  let m (a : γ) := wState a + n * wIn a
  let st (a : γ) := gmwCodeCap 1 (m a) (code a)
  have hmU := unary_add' hwS (unary_mul' (const n) hwI)
  have hmB := unary_to_binary.comp hmU
  have hstB := unary_to_binary.comp (computableInPolyTime_gmwCodeCap 1 hmU hcode)
  have hobB := unary_to_binary.comp (computableInPolyTime_gmwCodeOutBase 1 hmU hcode)
  have hzbB : ComputableInPolyTime (fun a => gmwZeroBarrier 1 (m a)) e encNat :=
    binary_add' (binary_mul' (const 2) (binary_mul' (const 1) hmB)) (const 1)
  have hbase := binary_mul' hr hstB
  have hprev := binary_mul' (binary_sub' hr (const 1)) hstB
  have hpzb := binary_add' hprev hzbB
  have hr0 := hr.decide_eq' (const 0)
  have hf := fst e encUnary
  have hkB := unary_to_binary.comp (snd e encUnary)
  have hstateIn : ComputableInPolyTime (fun a => (List.range (wState a)).map fun k =>
      (r a * st a + k, AuthGMWWireOp.gate (n := n) (if r a = 0 then .const false else
        .xor ((r a - 1) * st a + gmwCodeOutBase 1 (m a) (code a) + k)
          ((r a - 1) * st a + gmwZeroBarrier 1 (m a))))) e (encGMWWireSpec n) :=
    listTabulate hwS <| (binary_add' (hbase.comp hf) hkB).prod
      ((computable_authGMWWireOp_gate n).comp ((hr0.comp hf).ite_decide
        (const (AuthGMWGateOp.const false))
        (computable_authGMWGateOp_xor
          (binary_add' ((binary_add' hprev hobB).comp hf) hkB) (hpzb.comp hf))))
  have hpartyIn : ComputableInPolyTime (fun a => (List.finRange n).flatMap fun o =>
      (List.range (wIn a)).map fun k =>
        (r a * st a + wState a + o.val * wIn a + k, AuthGMWWireOp.input o))
      e (encGMWWireSpec n) :=
    flatMapConst (List.finRange n) fun o _ => listTabulate hwI <|
      (binary_add' ((binary_add' (binary_add' hbase (unary_to_binary.comp hwS))
        (binary_mul' (const o.val) (unary_to_binary.comp hwI))).comp hf) hkB).prod
        (const (AuthGMWWireOp.input o))
  have hbar0 := (binary_add' hbase hmB).prod ((computable_authGMWWireOp_gate n).comp
    (hr0.ite_decide (const (AuthGMWGateOp.const false)) (computable_authGMWGateOp_xor hpzb hpzb)))
  have htail := mapWithInput
    (f := fun a (p : ℕ × AuthGMWWireOp 1) => match p with
      | (loc, .gate g) =>
        (r a * st a + loc, AuthGMWWireOp.gate (n := n) (reactiveSFEShiftGate (r a * st a) g))
      | (loc, .input _) => (r a * st a + loc, AuthGMWWireOp.gate (.const false)))
    (listDropWithInput (computableInPolyTime_gmwCodeWireSpec 1 hmU hcode)
      (unary_add' hmU (const 1))) <| by
      have ha := fst e (encProd encNat (encAuthGMWWireOp 1))
      have hp := snd e (encProd encNat (encAuthGMWWireOp 1))
      have hop := (authGMWWireOp_elim_poly 1 (eg := e) (ed := encAuthGMWWireOp n)
        (fI := fun _ _ => .gate (.const false))
        (fG := fun a g => .gate (reactiveSFEShiftGate (r a * st a) g))
        (const (AuthGMWWireOp.gate (n := n) (.const false)))
        ((computable_authGMWWireOp_gate n).comp
          (computable_shiftGate (hbase.comp (fst e encAuthGMWGateOp))
            (snd e encAuthGMWGateOp)))).comp (ha.prod hp.snd')
      exact ((binary_add' (hbase.comp ha) hp.fst').prod hop).of_enc_eq fun ⟨_, _, op⟩ => by
        cases op <;> rfl
  exact listAppend' (listAppend' hstateIn hpartyIn) (cons' hbar0 htail)

/-- `reactiveSFERoundOpenWires n` is polynomial-time computable from unary `(wState, wIn)`,
`Boolean.encCode`, binary `encNat` round index `r`, and unary `Fin n` party index `i`. -/
@[fun_prop] theorem computableInPolyTime_reactiveSFERoundOpenWires (n : ℕ) {γ : Type}
    {e : γ ↪ List Bool} {wState wIn r : γ → ℕ} {code : γ → CircuitCode} {i : γ → Fin n}
    (hwS : ComputableInPolyTime wState e encUnary)
    (hwI : ComputableInPolyTime wIn e encUnary)
    (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hr : ComputableInPolyTime r e encNat)
    (hi : ComputableInPolyTime i e (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun a => reactiveSFERoundOpenWires n (wState a) (wIn a) (code a) (r a) (i a))
      e (encList encNat) := by
  have hmU := unary_add' hwS (unary_mul' (const n) hwI)
  have hbase := binary_mul' hr (unary_to_binary.comp (computableInPolyTime_gmwCodeCap 1 hmU hcode))
  have hob := unary_to_binary.comp (computableInPolyTime_gmwCodeOutBase 1 hmU hcode)
  have hwO := (unary_div_const n).comp (unary_sub' (length_list' hcode.snd') hwS)
  have hzb := binary_add'
    (binary_mul' (const 2) (binary_mul' (const 1) (unary_to_binary.comp hmU))) (const 1)
  have hstart := binary_add' hob (unary_to_binary.comp hwS)
  have hiOff := binary_mul' (unary_to_binary.comp (finVal hi)) (unary_to_binary.comp hwO)
  have hf := fst e encUnary
  have htail : ComputableInPolyTime
      (fun a => (List.range (((code a).2.length - wState a) / n)).map fun j =>
        let m := wState a + n * wIn a
        r a * gmwCodeCap 1 m (code a) +
          (gmwCodeOutBase 1 m (code a) + wState a +
            ((i a).val * (((code a).2.length - wState a) / n) + j))) e (encList encNat) :=
    listTabulate hwO <|
      binary_add' (hbase.comp hf)
        (binary_add' (hstart.comp hf)
          (binary_add' (hiOff.comp hf) (unary_to_binary.comp (snd e encUnary))))
  exact cons' (binary_add' hbase hzb) htail

/-- `reactiveSFERoundPartyCmds n` is polynomial-time computable for fixed `n ≥ 1`. -/
@[fun_prop] theorem computableInPolyTime_reactiveSFERoundPartyCmds (n : ℕ) [NeZero n] {γ : Type}
    {e : γ ↪ List Bool} {wState wIn r : γ → ℕ} {code : γ → CircuitCode}
    {i : γ → Fin n} {val : γ → List Bool}
    (hwS : ComputableInPolyTime wState e encUnary)
    (hwI : ComputableInPolyTime wIn e encUnary)
    (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hr : ComputableInPolyTime r e encNat)
    (hi : ComputableInPolyTime i e (encFinEnum (Fin n)))
    (hval : ComputableInPolyTime val e encBits) :
    ComputableInPolyTime
      (fun a => reactiveSFERoundPartyCmds n (wState a) (wIn a) (code a) (r a) (i a) (val a))
      e (encList (authGMWInputPort n).query) := by
  have hoff := binary_add'
    (binary_add'
      (binary_mul' hr (unary_to_binary.comp
        (computableInPolyTime_reactiveSFECodeStride n hwS hwI hcode)))
      (unary_to_binary.comp hwS))
    (binary_mul' (unary_to_binary.comp (finVal hi)) (unary_to_binary.comp hwI))
  have hwires := mapWithInput
    (f := fun a (p : ℕ × AuthGMWWireOp n) =>
      match p with
      | (w, .input o) =>
        let off := r a * reactiveSFECodeStride n (wState a) (wIn a) (code a) +
          wState a + (i a).val * wIn a
        AuthGMWInput.commitInput w o (if o = i a ∧ off ≤ w then (val a).getD (w - off) false
          else false)
      | (w, .gate g) => .gate w g)
    (computableInPolyTime_reactiveSFERoundWireSpec n hwS hwI hcode hr)
    (computable_authGMWInput_wireCmd n hoff hi hval)
  have hopens := flatMapConst (List.finRange n) fun p _ =>
    mapWithInput (f := fun _ w => AuthGMWInput.openTo w p)
      (computableInPolyTime_reactiveSFERoundOpenWires n hwS hwI hcode hr (const p))
      (computable_authGMWInput_openTo (snd e encNat) (const p))
  exact listAppend' hwires hopens

end PolyTime

end Cslib.Crypto.Protocols.UC

end
