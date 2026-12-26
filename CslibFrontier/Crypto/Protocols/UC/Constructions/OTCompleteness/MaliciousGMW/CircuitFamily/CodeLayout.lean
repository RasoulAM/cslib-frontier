/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Raw-Code GMW Wire-Layout Compilation and Word Ports for Circuit Families

Original library infrastructure (no cited external theorem) providing `κ`-independent binary word
ports and polynomial-time raw-code compilers for the `fAuthGMW`-hybrid malicious GMW wire layout
over growing `κ`-indexed families of De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)`.

Given a fixed party count `n`, an input width `wIn : ℕ`, and an arbitrary
`code : Cslib.Complexity.CircuitCode` (`List (Boolean.Op × List ℕ) × List ℕ`), the compilers
`gmwCodeOutBase`, `gmwCodeCap`, `gmwCodeWireSpec`, `gmwCodePartyOpenWires`, and `gmwCodeSpecOp`
provide total translations over `code` without depending on `Fin` wire or circuit types, calling
the shared layout constructors of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/Layout.lean`. On the
serialized code (`Circuit.code`) of a typed De Morgan circuit `C`, they reproduce the exact wire-ID
layout, strictly increasing topological wire specification (`gmwWireSpec`), and per-party opening
lists (`gmwPartyOpenWires`). On arbitrary `CircuitCode` inputs, no acyclicity, arity, or wire-bound
validation is performed: wire IDs are emitted in order, but translated operand references may be
self-referential, forward-pointing, or out of range.

## Model boundary and encoding choices

* **Fixed party count and word-port UC.** All word ports and polynomial-time certificates hold for a
  fixed constant party count `n` (`[NeZero n]` where a total `Fin n`-indexed `WordPort` or division
  by `n` to recover `wOut` is required), in this library's static-corruption, pull-based, uniform
  strict-PPT word-port UC model; no equivalence with interactive Turing machine UC ([Canetti2020])
  is claimed.
* **Uniformity premises and encodings.** Input width `wIn` is supplied in **unary** (`encUnary`)
  because compiling `gmwCodeWireSpec` enumerates all `n * wIn` input and barrier wires. Circuit
  codes use `Boolean.encCode` (unary `Boolean.Op.toNat` gate tags, framed little-endian **binary**
  `encNat` wire indices). Output wire IDs in `encGMWWireSpec n` and `gmwCodePartyOpenWires` use
  little-endian binary `encNat`, and `gmwCodeWireSpec` translates raw operand wire numbers using
  binary arithmetic so even malformed codes with large binary wire indices run in polynomial time.
  No `ComputableInPolyTime.of_finite` or `Decoder.finite` is used on wires, circuits, or gate
  operations (gate-tag dispatch branches directly on `Boolean.Op.toNat` via equality tests).
* **Shared layout constructors and public-interface agreement.** Both `Layout.lean` and the
  raw-code compilers call the same exposed layout constructors in `Layout.lean` (`gmwZeroBarrier`,
  `gmwGateBase`, `gmwGateOut`, `gmwBarrierSpec`, `gmwGateEntries`, `gmwOutEntry`, `gmwOpenWires`),
  keeping only the typed and coded traversal adapters separate. Exact agreement on serialized typed
  circuits (`Circuit.code`) goes strictly through those shared constructors and `Layout.lean`'s
  public interface equations (`gmwOutBase_eq`, `gmwCapVal_eq`, `gmwWireSpec_eq`,
  `gmwPartyOpenWires_eq_openWires`, and `gmwSpecOp_eq`). Unary
  output-width computability is reused directly from `computable_wOut_of_code` in
  `CircuitFamily.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyRealQ`,
  `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyRealR`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyRealNetPort`: `κ`-independent routed real-network
  message types and binary word port reusing `sfeFamilyPartyPort` and the circuit-independent
  `gmwAuthComposeNetPort` of `MaliciousGMW.Ports`.
* `Cslib.Crypto.Protocols.UC.encGMWWireSpec`: framed binary encoding of
  `List (ℕ × AuthGMWWireOp n)`.
* `Cslib.Crypto.Protocols.UC.gmwCodeOutBase`, `Cslib.Crypto.Protocols.UC.gmwCodeCap`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap`, `Cslib.Crypto.Protocols.UC.gmwCodeWireSpec`,
  `Cslib.Crypto.Protocols.UC.gmwCodePartyOpenWires`, `Cslib.Crypto.Protocols.UC.gmwCodeSpecOp`:
  raw-code wire-layout, capacity, wire-specification, opening-list, and lookup compilers.

## Main results

* `Cslib.Crypto.Protocols.UC.length_gmwCircuitFamilyRealNetPort_reply_le`: encoded reply-length
  bound for the routed real-network word port.
* `Cslib.Crypto.Protocols.UC.gmwCodeOutBase_eq_gmwOutBase`,
  `Cslib.Crypto.Protocols.UC.gmwCodeCap_eq_gmwCapVal`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap_eq_code`,
  `Cslib.Crypto.Protocols.UC.gmwCodeWireSpec_eq_gmwWireSpec`,
  `Cslib.Crypto.Protocols.UC.gmwCodePartyOpenWires_eq_gmwPartyOpenWires`,
  `Cslib.Crypto.Protocols.UC.gmwCodeSpecOp_eq_gmwSpecOp`: exact agreement with the typed layout.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeOutBase`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeCap`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeWireSpec`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodePartyOpenWires`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeSpecOp`: compositional polynomial-time
  certificates for the raw-code compilers.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_wOut`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamilyCap_unary`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamilyCap`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_wireSpec`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_partyOpenWires`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_specOp`: uniform circuit-family
  polynomial-time certificates (binary for output width, paired with `computable_wOut_of_code` for
  unary; both unary and binary for capacity).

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

open Cslib.Circuits Turing.MultiTapeTM
open Cslib.Complexity (CircuitCode)

/-! ### `κ`-independent binary word ports -/

/-- Routed real-network query type for circuit-family malicious GMW over `List Bool` SFE inputs. -/
abbrev GMWCircuitFamilyRealQ (n : ℕ) : Type :=
  RoutedNetQ n (SFEInput (List Bool)) (GMWAuthComposeNetQ n)

/-- Routed real-network reply type for circuit-family malicious GMW over `List Bool` SFE outputs. -/
abbrev GMWCircuitFamilyRealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (GMWAuthComposeNetR n)

/-- Total binary routed real-network word port for circuit-family malicious GMW (`[NeZero n]`),
combining `sfeFamilyPartyPort n` with `gmwAuthComposeNetPort n` via `WordPort.sum`. -/
abbrev gmwCircuitFamilyRealNetPort (n : ℕ) [NeZero n] :
    WordPort (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) :=
  WordPort.sum (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n)

/-- Any reply of `gmwCircuitFamilyRealNetPort n` whose party-output payload (if any) has length at
most `B` encodes in at most `max (B + 3) (3 * n + 14)` bits. -/
theorem length_gmwCircuitFamilyRealNetPort_reply_le (n : ℕ) [NeZero n]
    (r : GMWCircuitFamilyRealR n) {B : ℕ}
    (hB : ∀ v, r = .inl (some (.output v)) → v.length ≤ B) :
    ((gmwCircuitFamilyRealNetPort n).reply r).length ≤ max (B + 3) (3 * n + 14) := by
  rcases r with rP | rC
  · have hP := length_sfeFamilyPartyPort_reply n rP
    rcases rP with _ | (v | _)
    · enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hP ⊢
    · have hv := hB v rfl
      enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hP ⊢
    · enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hP ⊢
  · have hC := length_gmwAuthComposeNetPort_reply_le n rC
    enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hC ⊢

/-- Framed binary encoding of a GMW wire specification `List (ℕ × AuthGMWWireOp n)`: each framed
entry pairs a framed little-endian **binary** `encNat` wire ID with `encAuthGMWWireOp n` (unary
`Fin n` owner or tagged binary-indexed gate operation). -/
abbrev encGMWWireSpec (n : ℕ) : List (ℕ × AuthGMWWireOp n) ↪ List Bool :=
  encList (encProd encNat (encAuthGMWWireOp n))

/-! ### Raw-code wire-layout and specification compilers -/

/-- Starting wire ID for masked circuit output wires computed from a raw `CircuitCode`:
`gmwGateBase n wIn + 3 * code.1.length`. -/
@[expose] def gmwCodeOutBase (n wIn : ℕ) (code : CircuitCode) : ℕ :=
  gmwGateBase n wIn + 3 * code.1.length

/-- Wire-ID capacity computed from a raw `CircuitCode`: `gmwCodeOutBase n wIn code + code.2.length`.
-/
@[expose] def gmwCodeCap (n wIn : ℕ) (code : CircuitCode) : ℕ :=
  gmwCodeOutBase n wIn code + code.2.length

/-- Wire-ID capacity schedule `κ ↦ gmwCapVal n (wIn κ) (wOut κ) (C κ)` of a `κ`-indexed family of
De Morgan Boolean circuits. -/
@[expose] def gmwCircuitFamilyCap (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ) : ℕ :=
  gmwCapVal n (wIn κ) (wOut κ) (C κ)

/-- Total translation of party count `n`, input width `wIn`, and a raw `CircuitCode` `code` into a
`(wireId, wireOp)` list. Input wires are emitted in row-major order `owner.val * wIn + k`
(matching `finProdFinEquiv`), followed by `gmwBarrierSpec n wIn`, `gmwGateEntries` for each gate
in `code.1` (missing operand entries default to raw wire `0`; extra operands beyond the operator's
arity are ignored), and `gmwOutEntry` for each output in `code.2`. Each raw operand wire `raw`
maps to `raw` if `raw < n * wIn` and to `gmwGateOut n wIn (raw - n * wIn)` otherwise.

On `C.code` for a typed De Morgan circuit `C`, `gmwCodeWireSpec` equals `gmwWireSpec n wIn wOut C`
(`gmwCodeWireSpec_eq_gmwWireSpec`), so operand references are strictly topological and below
`gmwCodeCap`. Arbitrary `CircuitCode` inputs are not checked for acyclicity, arity, or wire bounds
and need not yield a topological specification: for instance, with `wIn = 0`, a single gate
`(.not, [0])` translates raw wire `0` to `gmwGateOut n 0 0 = 4`, producing `(4, .gate (.not 4))`
(a `NOT` gate referencing its own output wire). Gates and outputs are traversed once each via
`List.zipIdx` after emitting the `n * wIn` inputs and `gmwBarrierSpec n wIn`. -/
@[expose] def gmwCodeWireSpec (n wIn : ℕ) (code : CircuitCode) :
    List (ℕ × AuthGMWWireOp n) :=
  let mIn := n * wIn
  let wireId (raw : ℕ) : ℕ :=
    if raw < mIn then raw else gmwGateOut n wIn (raw - mIn)
  let inSpec : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k => (owner.val * wIn + k, .input owner)
  let gateSpec : List (ℕ × AuthGMWWireOp n) :=
    code.1.zipIdx.flatMap fun (g, k) =>
      gmwGateEntries n wIn k g.1 (wireId (g.2.getD 0 0)) (wireId (g.2.getD 1 0))
  let outBase := gmwCodeOutBase n wIn code
  let outSpec : List (ℕ × AuthGMWWireOp n) :=
    code.2.zipIdx.map fun (v, u) => gmwOutEntry n wIn outBase u (wireId v)
  inSpec ++ gmwBarrierSpec n wIn ++ gateSpec ++ outSpec

/-- Compile the list of wires opened to party `i` directly from `wIn` and a raw `CircuitCode` via
`gmwOpenWires`: `gmwZeroBarrier n wIn` followed by party `i`'s `code.2.length / n` masked output
wires in row-major order (exact `wOut` on `C.code`; natural-number floor division on arbitrary
codes). -/
@[expose] def gmwCodePartyOpenWires (n wIn : ℕ) (code : CircuitCode) (i : Fin n) : List ℕ :=
  gmwOpenWires n wIn (code.2.length / n) (gmwCodeOutBase n wIn code) i

/-- Look up the wire operation prescribed for wire `w` in `gmwCodeWireSpec n wIn code`. -/
@[expose] def gmwCodeSpecOp (n wIn : ℕ) (code : CircuitCode) (w : ℕ) :
    Option (AuthGMWWireOp n) :=
  ((gmwCodeWireSpec n wIn code).find? (·.1 == w)).map Prod.snd

/-- Exact length of `gmwCodePartyOpenWires n wIn code i`. -/
@[simp] theorem length_gmwCodePartyOpenWires (n wIn : ℕ) (code : CircuitCode) (i : Fin n) :
    (gmwCodePartyOpenWires n wIn code i).length = code.2.length / n + 1 := by
  simp [gmwCodePartyOpenWires, gmwOpenWires]

/-! ### Exact agreement with `MaliciousGMW.Layout` -/

/-- `gmwCodeOutBase` on `C.code` equals `gmwOutBase n wIn C`. -/
theorem gmwCodeOutBase_eq_gmwOutBase (n wIn : ℕ) {mOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) mOut) :
    gmwCodeOutBase n wIn C.code = gmwOutBase n wIn C := by
  rw [gmwCodeOutBase, gmwGateBase, Circuit.length_code_fst, gmwOutBase_eq]

/-- `gmwCodeCap` on `C.code` equals `gmwCapVal n wIn wOut C`. -/
theorem gmwCodeCap_eq_gmwCapVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    gmwCodeCap n wIn C.code = gmwCapVal n wIn wOut C := by
  rw [gmwCodeCap, gmwCodeOutBase_eq_gmwOutBase, gmwCapVal_eq]
  simp only [Circuit.code, List.length_ofFn]

/-- `gmwCircuitFamilyCap` evaluates to `gmwCodeCap` on `(C κ).code`. -/
theorem gmwCircuitFamilyCap_eq_code (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ) :
    gmwCircuitFamilyCap n wIn wOut C κ = gmwCodeCap n (wIn κ) (C κ).code :=
  (gmwCodeCap_eq_gmwCapVal n (wIn κ) (wOut κ) (C κ)).symm

private theorem codeInSpec_eq (n wIn : ℕ) :
    ((List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k => (owner.val * wIn + k, AuthGMWWireOp.input owner)) =
      (List.finRange (n * wIn)).map fun u =>
        (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1) := by
  have hrow : ∀ owner : Fin n,
      (List.range wIn).map (fun k => (owner.val * wIn + k, AuthGMWWireOp.input owner)) =
        List.ofFn (fun k : Fin wIn =>
          ((finProdFinEquiv (owner, k)).val, AuthGMWWireOp.input owner)) := fun owner => by
    refine List.ext_getElem (by simp) fun k _ _ => ?_
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp_rw [hrow]
  rw [List.flatMap_ofFn_prod, List.ofFn_eq_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- On the serialized code `C.code` of any typed De Morgan circuit, `gmwCodeWireSpec` agrees
exactly with `gmwWireSpec` (and hence is strictly increasing and topological). -/
theorem gmwCodeWireSpec_eq_gmwWireSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    gmwCodeWireSpec n wIn C.code = gmwWireSpec n wIn wOut C := by
  rw [gmwWireSpec_eq]
  dsimp only [gmwCodeWireSpec]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (codeInSpec_eq n wIn) rfl) ?_) ?_
  · have hzip : C.code.1.zipIdx =
        (List.finRange C.size).map fun k => ((C.program.lines k).code, k.val) :=
      List.ext_getElem (by simp [Circuit.code, Program.code_eq_ofFn_lines]) fun k _ _ => by
        simp [Circuit.code, Program.code_eq_ofFn_lines]
    rw [hzip, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    dsimp only [Function.comp_apply]
    rcases C.program.lines k with ⟨op, ws⟩
    cases op with
    | const _ => rfl
    | not =>
      cases h0 : ws 0 <;>
        simp [gmwGateEntries, Line.code, List.getD_eq_getElem?_getD, h0, Fin.is_lt]
    | and | or =>
      cases h0 : ws 0 <;> cases h1 : ws 1 <;>
        simp [Line.code, List.getD_eq_getElem?_getD, h0, h1, Fin.is_lt]
  · rw [gmwCodeOutBase_eq_gmwOutBase]
    refine List.ext_getElem (by simp [Circuit.code]) fun u hu _ => ?_
    simp only [Circuit.code, List.length_map, List.length_zipIdx, List.length_ofFn] at hu
    cases h : C.outputs ⟨u, hu⟩ <;> simp [Circuit.code, h, Fin.is_lt]

/-- On the serialized code `C.code` of any typed De Morgan circuit, `gmwCodePartyOpenWires` agrees
exactly with `gmwPartyOpenWires` for every party `i : Fin n`. -/
theorem gmwCodePartyOpenWires_eq_gmwPartyOpenWires (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) :
    gmwCodePartyOpenWires n wIn C.code i = gmwPartyOpenWires n wIn wOut C i := by
  rw [gmwCodePartyOpenWires, gmwPartyOpenWires_eq_openWires, gmwCodeOutBase_eq_gmwOutBase]
  simp only [Circuit.code, List.length_ofFn, Nat.mul_div_right _ i.pos]

/-- On the serialized code `C.code` of any typed De Morgan circuit, `gmwCodeSpecOp` agrees exactly
with `gmwSpecOp` at every wire ID `w`. -/
theorem gmwCodeSpecOp_eq_gmwSpecOp (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : ℕ) :
    gmwCodeSpecOp n wIn C.code w = gmwSpecOp n wIn wOut C w := by
  rw [gmwCodeSpecOp, gmwCodeWireSpec_eq_gmwWireSpec, gmwSpecOp_eq]

/-! ### Polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

private abbrev encGateSum : (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) ↪ List Bool :=
  encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat)))

private theorem computable_wireOp_of_gateSum (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → AuthGMWGateOp} {s : γ → Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)))}
    (hgs : ∀ a, authGMWGateOpEquiv (g a) = s a)
    (hs : ComputableInPolyTime s encIn encGateSum) :
    ComputableInPolyTime (fun a => (AuthGMWWireOp.gate (g a) : AuthGMWWireOp n))
      encIn (encAuthGMWWireOp n) :=
  (computable_authGMWWireOp_gate n).comp (hs.of_enc_eq fun a => by
    simp only [encAuthGMWGateOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hgs])

private theorem computable_wireOp_xor (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => (AuthGMWWireOp.gate (.xor (u a) (v a)) : AuthGMWWireOp n))
      encIn (encAuthGMWWireOp n) :=
  computable_wireOp_of_gateSum n (s := fun a => .inr (.inr (.inl (u a, v a))))
    (fun _ => rfl) (by realize_ppt)

private theorem computable_wireOp_and (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => (AuthGMWWireOp.gate (.and (u a) (v a)) : AuthGMWWireOp n))
      encIn (encAuthGMWWireOp n) :=
  computable_wireOp_of_gateSum n (s := fun a => .inr (.inr (.inr (u a, v a))))
    (fun _ => rfl) (by realize_ppt)

private theorem computable_rawWireId {γ : Type} {encIn : γ ↪ List Bool}
    {mIn raw : γ → ℕ} (hm : ComputableInPolyTime mIn encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encNat) :
    ComputableInPolyTime
      (fun a => if raw a < mIn a then raw a else 2 * mIn a + 2 + 3 * (raw a - mIn a) + 2)
      encIn encNat := by
  have hgate : ComputableInPolyTime
      (fun a => 2 * mIn a + 2 + 3 * (raw a - mIn a) + 2) encIn encNat := by
    realize_ppt
  exact (binary_lt' hraw hm).ite_decide hraw hgate

/-- Computing `gmwCodeOutBase n` in unary from a unary input width and a `Boolean.encCode` circuit
code is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_gmwCodeOutBase (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => gmwCodeOutBase n (wIn a) (code a)) encIn encUnary := by
  have hgates := hcode.fst'
  dsimp only [gmwCodeOutBase, gmwGateBase]
  realize_ppt

/-- Computing `gmwCodeCap n` in unary from a unary input width and a `Boolean.encCode` circuit code
is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_gmwCodeCap (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => gmwCodeCap n (wIn a) (code a)) encIn encUnary := by
  have hbase := computableInPolyTime_gmwCodeOutBase n hwIn hcode
  have houts := hcode.snd'
  dsimp only [gmwCodeCap]
  realize_ppt

private theorem computable_codeGateLine (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {wIn k : γ → ℕ} {g : γ → Boolean.Op × List ℕ}
    (hm : ComputableInPolyTime (fun a => n * wIn a) encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hg : ComputableInPolyTime g encIn Boolean.encGate) :
    ComputableInPolyTime
      (fun a =>
        let wireId (raw : ℕ) : ℕ :=
          if raw < n * wIn a then raw else gmwGateOut n (wIn a) (raw - n * wIn a)
        gmwGateEntries n (wIn a) (k a) (g a).1
          (wireId ((g a).2.getD 0 0)) (wireId ((g a).2.getD 1 0)))
      encIn (encGMWWireSpec n) := by
  have hb := binary_add' (binary_add' (binary_mul' (const 2) hm) (const 2))
    (binary_mul' (const 3) hk)
  have hb1 := binary_add' hb (const 1)
  have hb2 := binary_add' hb (const 2)
  let u1 (a : γ) : ℕ :=
    if (g a).2.getD 0 0 < n * wIn a then (g a).2.getD 0 0
    else 2 * (n * wIn a) + 2 + 3 * ((g a).2.getD 0 0 - n * wIn a) + 2
  have hu1 : ComputableInPolyTime u1 encIn encNat :=
    computable_rawWireId hm (listGetDWithInput hg.snd' (const 0) 0)
  have hu2 := computable_rawWireId hm (listGetDWithInput hg.snd' (const 1) 0)
  have hnot := computable_wireOp_of_gateSum n (s := fun a => .inr (.inl (u1 a)))
    (g := fun a => .not (u1 a)) (fun _ => rfl) (by realize_ppt)
  have htag : ComputableInPolyTime (fun a => (g a).1.toNat) encIn encUnary :=
    hg.fst'.of_enc_eq fun _ => rfl
  let sing {w : γ → ℕ} {op : γ → AuthGMWWireOp n}
      (hw : ComputableInPolyTime w encIn encNat)
      (hop : ComputableInPolyTime op encIn (encAuthGMWWireOp n)) :=
    cons' (hw.prod hop) (const [])
  have hor := cons' (hb.prod (computable_wireOp_xor n hu1 hu2))
    (cons' (hb1.prod (computable_wireOp_and n hu1 hu2))
      (sing hb2 (computable_wireOp_xor n hb hb1)))
  refine ((htag.decide_eq' (const 0)).ite' (sing hb2 (const (.gate (.const false))))
    ((htag.decide_eq' (const 1)).ite' (sing hb2 (const (.gate (.const true))))
      ((htag.decide_eq' (const 2)).ite' (sing hb2 hnot)
        ((htag.decide_eq' (const 3)).ite' (sing hb2 (computable_wireOp_and n hu1 hu2))
          hor)))).of_enc_eq fun a => congrArg (encGMWWireSpec n) ?_
  rcases (g a).1 with (_ | _) | _ | _ | _ <;> rfl

/-- Compiling `gmwCodeWireSpec n` from a unary input width and a `Boolean.encCode` circuit code is
polynomial-time, outputting `encGMWWireSpec n` (binary wire IDs, no `of_finite` on wires, circuits,
or gate tags). -/
@[fun_prop] theorem computableInPolyTime_gmwCodeWireSpec (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => gmwCodeWireSpec n (wIn a) (code a))
      encIn (encGMWWireSpec n) := by
  have hmU : ComputableInPolyTime (fun a => n * wIn a) encIn encUnary := by realize_ppt
  have hmB : ComputableInPolyTime (fun a => n * wIn a) encIn encNat := unary_to_binary.comp hmU
  have hzbB : ComputableInPolyTime (fun a => 2 * (n * wIn a) + 1) encIn encNat := by realize_ppt
  have hfst := fst encIn encUnary
  have hsnd := snd encIn encUnary
  have hsndB : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encProd encIn encUnary) encNat :=
    unary_to_binary.comp hsnd
  have hmP : ComputableInPolyTime (fun p : γ × ℕ => n * wIn p.1) (encProd encIn encUnary) encNat :=
    hmB.comp hfst
  have hin : ComputableInPolyTime (fun a => (List.finRange n).flatMap fun owner =>
      (List.range (wIn a)).map fun k => (owner.val * wIn a + k, AuthGMWWireOp.input owner))
      encIn (encGMWWireSpec n) :=
    flatMapConst (List.finRange n) fun owner _ =>
      listTabulate (g := fun a k => (owner.val * wIn a + k, AuthGMWWireOp.input owner)) hwIn <|
        (unary_to_binary.comp (unary_add' (unary_mul' (const owner.val) (hwIn.comp hfst))
          hsnd)).prod (const (AuthGMWWireOp.input owner))
  have hbarMid := listTabulate
    (g := fun a t => (n * wIn a + (t + 1), AuthGMWWireOp.gate (.xor (n * wIn a + t) t))) hmU <|
    (binary_add' hmP (binary_add' hsndB (const 1))).prod
      (computable_wireOp_xor n (binary_add' hmP hsndB) hsndB)
  have hbar := listAppend'
    (cons' (hmB.prod (const (AuthGMWWireOp.gate (.const false)))) hbarMid)
    (cons' (hzbB.prod (computable_wireOp_xor n (binary_add' hmB hmB) (binary_add' hmB hmB)))
      (const []))
  have hzipU {α : Type} (enc : α ↪ List Bool) :
      ComputableInPolyTime (fun p : γ × (α × ℕ) => p.2.2)
        (encProd encIn (encProd enc encUnary)) encNat :=
    unary_to_binary.comp (snd encIn _).snd'
  refine listAppend' (listAppend' (listAppend' hin hbar) ?_) ?_
  · exact flatMapWithInput ((zipIdx _).comp hcode.fst') <|
      computable_codeGateLine n (hmB.comp (fst encIn (encProd Boolean.encGate encUnary)))
        (hzipU _) (snd encIn _).fst'
  · have hfstO := fst encIn (encProd encNat encUnary)
    have houtBase := (unary_to_binary.comp
      (computableInPolyTime_gmwCodeOutBase n hwIn hcode)).comp hfstO
    exact mapWithInput ((zipIdx _).comp hcode.snd') <|
      (binary_add' houtBase (hzipU _)).prod
        (computable_wireOp_xor n
          (computable_rawWireId (hmB.comp hfstO) (snd encIn _).fst') (hzbB.comp hfstO))

/-- Compiling `gmwCodePartyOpenWires n` from a unary input width, a `Boolean.encCode` circuit code,
and a unary `Fin n` party index is polynomial-time, outputting framed binary `encNat` wire IDs. -/
@[fun_prop] theorem computableInPolyTime_gmwCodePartyOpenWires (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode} {i : γ → Fin n}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => gmwCodePartyOpenWires n (wIn a) (code a) (i a))
      encIn (encList encNat) := by
  have houts := hcode.snd'
  have hwOut : ComputableInPolyTime (fun a => (code a).2.length / n) encIn encUnary :=
    (unary_div_const n).comp (by realize_ppt)
  have hbase := computableInPolyTime_gmwCodeOutBase n hwIn hcode
  have hzb : ComputableInPolyTime (fun a => 2 * (n * wIn a) + 1) encIn encNat :=
    unary_to_binary.comp (by realize_ppt)
  have hfst := fst encIn encUnary
  have htail := listTabulate
    (g := fun a j => gmwCodeOutBase n (wIn a) (code a) +
      ((i a).val * ((code a).2.length / n) + j)) hwOut <| unary_to_binary.comp <|
    unary_add' (hbase.comp hfst)
      (unary_add' (unary_mul' ((finVal hi).comp hfst) (hwOut.comp hfst)) (snd encIn encUnary))
  exact cons' hzb htail

/-- Looking up `gmwCodeSpecOp n` at a binary-encoded wire ID `w` from a unary input width and a
`Boolean.encCode` circuit code is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_gmwCodeSpecOp (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode} {w : γ → ℕ}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => gmwCodeSpecOp n (wIn a) (code a) (w a))
      encIn (encSilentOption (encAuthGMWWireOp n)) := by
  have hspec := computableInPolyTime_gmwCodeWireSpec n hwIn hcode
  have hfind := findWithInput (test := fun a (p : ℕ × AuthGMWWireOp n) => p.1 == w a) hspec
    (ComputableInPolyTime.beq (snd encIn (encProd encNat (encAuthGMWWireOp n))).fst'
      (by realize_ppt))
  exact optionMapWithInput hfind (by realize_ppt)

/-! ### Circuit-family uniformity certificates -/

/-- For fixed `n ≥ 1` (`[NeZero n]`), the per-party output width `wOut` of a polynomial-time
uniform circuit family is computable in polynomial time from unary `κ` to binary `encNat` (the
unary-output counterpart is `computable_wOut_of_code`). -/
theorem computableInPolyTime_gmwCircuitFamily_wOut (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime wOut encUnary encNat :=
  unary_to_binary.comp (computable_wOut_of_code n hC)

/-- The wire-ID capacity schedule `gmwCircuitFamilyCap n wIn wOut C` is computable in polynomial
time from unary `κ` to unary `encUnary` whenever `wIn` is unary-to-unary and `κ ↦ (C κ).code` is
polynomial-time computable. -/
theorem computableInPolyTime_gmwCircuitFamilyCap_unary (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (gmwCircuitFamilyCap n wIn wOut C) encUnary encUnary :=
  (computableInPolyTime_gmwCodeCap n hwIn hC).of_enc_eq fun κ =>
    congrArg encUnary (gmwCircuitFamilyCap_eq_code n wIn wOut C κ)

/-- The wire-ID capacity schedule `gmwCircuitFamilyCap n wIn wOut C` is computable in polynomial
time from unary `κ` to binary `encNat` (directly discharging `fAuthGMWWord_isPPT`). -/
theorem computableInPolyTime_gmwCircuitFamilyCap (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (gmwCircuitFamilyCap n wIn wOut C) encUnary encNat :=
  unary_to_binary.comp (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC)

/-- For a uniform circuit family with unary-computable `wIn`, compiling the typed
`gmwWireSpec n (wIn κ) (wOut κ) (C κ)` from unary `κ` is polynomial-time. -/
theorem computableInPolyTime_gmwCircuitFamily_wireSpec (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (fun κ => gmwWireSpec n (wIn κ) (wOut κ) (C κ))
      encUnary (encGMWWireSpec n) :=
  (computableInPolyTime_gmwCodeWireSpec n hwIn hC).of_enc_eq fun κ =>
    congrArg (encGMWWireSpec n) (gmwCodeWireSpec_eq_gmwWireSpec n (wIn κ) (wOut κ) (C κ)).symm

/-- For a uniform circuit family with unary-computable `wIn`, compiling
`gmwPartyOpenWires n (wIn κ) (wOut κ) (C κ) i` from `(κ, i)` (unary `κ`, unary `Fin n` index `i`)
is polynomial-time. -/
theorem computableInPolyTime_gmwCircuitFamily_partyOpenWires (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime
      (fun p : ℕ × Fin n => gmwPartyOpenWires n (wIn p.1) (wOut p.1) (C p.1) p.2)
      (encProd encUnary (encFinEnum (Fin n))) (encList encNat) := by
  have h : ComputableInPolyTime
      (fun p : ℕ × Fin n => gmwCodePartyOpenWires n (wIn p.1) (C p.1).code p.2)
      (encProd encUnary (encFinEnum (Fin n))) (encList encNat) := by
    realize_ppt
  exact h.of_enc_eq fun ⟨κ, i⟩ => congrArg (encList encNat)
    (gmwCodePartyOpenWires_eq_gmwPartyOpenWires n (wIn κ) (wOut κ) (C κ) i).symm

/-- For a uniform circuit family with unary-computable `wIn`, evaluating
`gmwSpecOp n (wIn κ) (wOut κ) (C κ) w` from `(κ, w)` (unary `κ`, binary `encNat` wire ID `w`) is
polynomial-time. -/
theorem computableInPolyTime_gmwCircuitFamily_specOp (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => gmwSpecOp n (wIn p.1) (wOut p.1) (C p.1) p.2)
      (encProd encUnary encNat) (encSilentOption (encAuthGMWWireOp n)) := by
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ => gmwCodeSpecOp n (wIn p.1) (C p.1).code p.2)
      (encProd encUnary encNat) (encSilentOption (encAuthGMWWireOp n)) := by
    realize_ppt
  exact h.of_enc_eq fun ⟨κ, w⟩ => congrArg (encSilentOption (encAuthGMWWireOp n))
    (gmwCodeSpecOp_eq_gmwSpecOp n (wIn κ) (wOut κ) (C κ) w).symm

end PolyTime

end Cslib.Crypto.Protocols.UC

end
