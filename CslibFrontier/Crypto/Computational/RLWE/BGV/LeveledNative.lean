/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled BGV Circuit and DAG Evaluation

Full-input native residue-list evaluator, canonical post-order compiler from `BGV.Circuit`, exact
algebraic and decryption equivalences, and uniform `@[fun_prop]` `ComputableInPolyTime` certificates
for leveled Brakerski–Gentry–Vaikuntanathan (BGV) homomorphic evaluation over
`Negacyclic (ZMod q) d`, reusing `CslibFrontier/Crypto/Computational/RLWE/BGV/Native.lean` and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`:

1. **Key tables, gates, circuits, and canonical compiler** (`BGVLeveledKeysResidues`,
   `BGVLeveledGate`, `BGVCircuitResidues`, `bgvLeveledKeysResidues`, `Circuit.AllInputsLt`,
   `compileBGVCircuitGo`, `compileBGVCircuit`): packs per-level moduli, gadget parameters, and
   relinearization keys into binary-encoded records via `enc_structure`, represents arbitrary
   wire-sharing DAGs as gate lists with tags `0` (addition at `lvl`), `1` (relinearized
   multiply-and-switch from `lvl + 1` to `lvl`), and `2` (standalone modulus switch from `lvl + 1`
   to `lvl`), and compiles any `BGV.Circuit d t L ℓ` in post-order into a named
   `BGVCircuitResidues` record.
2. **Total native evaluators** (`bgvEvalGateResidues`, `bgvEvalTraceResidues`,
   `bgvEvalCircuitResidues`, `bgvEvalCircuitDecryptResidues`, `bgvEncryptEvalDecryptResidues`):
   evaluates gate lists against a growing trace of residue-pair ciphertexts (with fail-closed zero
   fallback `(List.replicate d 0, List.replicate d 0)` when `d = 0`, `qLvl = 0`, `qHi = 0` for
   level-dropping gates `1`/`2`, or `tag ≥ 3`, and out-of-range wire/level defaults of `0`/`[]`),
   reduces the integer secret key `s_key` modulo the active top and output level moduli, and runs
   end-to-end fresh encryption, leveled evaluation, and decryption.
3. **Exact semantic equivalences and polynomial-time certificates**: proves exact agreement with
   `BGV.Circuit.evalCt`, `BGV.decrypt`, and (via `BGV.leveledEval_correct_of_chain`)
   `BGV.Circuit.evalPlain`, together with uniform `@[fun_prop]` `ComputableInPolyTime` witnesses
   keeping **only** ring degree `d` unary (`encUnary`) and all moduli, keys, gates, wire indices,
   levels, masks, errors, and plaintexts binary.

## Scope

This module supplies native word-level evaluation, exact algebraic/decryption equivalences, and
uniform efficiency certificates for the deterministic leveled BGV circuits in
`CslibFrontier/Crypto/Computational/RLWE/BGV.lean`. All headline equivalences and polynomial-time
certificates are registered in `CslibFrontierResults.Entries.BGVLeveledNative`.

On all five `ComputableInPolyTime` certificates, only the polynomial ring degree `d` uses unary
encoding `encUnary`. Plaintext modulus `t`, level moduli `qs`, gadget parameters `bs` and `ksLens`,
relinearization keys `rlks`, integer secret key `s_key`, masks, errors, plaintexts, gate tables,
wire indices `outWire`/`lhs`/`rhs`, and level indices `topLvl`/`outLvl`/`lvl` are binary (`encNat` /
`encIntBin` / framed lists). `bgvEncryptEvalDecryptResidues` zips `(msgs, masks, errs)` pairwise,
truncating to the shortest list when lengths differ. Any gate with `tag ≥ 3`, `d = 0`, out-of-range
`lvl` (`qLvl = 0`), or out-of-range `lvl + 1` (`qHi = 0`) on tags `1` or `2` evaluates to
`(List.replicate d 0, List.replicate d 0)`. Out-of-range wire reads default to
`(List.replicate d 0, List.replicate d 0)`, and `s_key` is reduced modulo `keys.qs.getD topLvl 0`
(for encryption) and `keys.qs.getD outLvl 0` (for decryption).

No sampling claim, hardness assumption, NTT optimization, or cryptographic security claim is made.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.BGVLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.BGV.encBGVLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvLeveledKeysResidues`: per-level moduli, gadget parameters, and
  relinearization keys with `enc_structure` encoding and canonical projection from `LeveledParams`.
* `Cslib.Crypto.RLWE.BGV.BGVLeveledGate`, `Cslib.Crypto.RLWE.BGV.encBGVLeveledGate`: DAG gate
  record (`tag`, `lvl`, `lhs`, `rhs`) with `enc_structure` encoding.
* `Cslib.Crypto.RLWE.BGV.BGVCircuitResidues`, `Cslib.Crypto.RLWE.BGV.encBGVCircuitResidues`:
  named circuit record (`gates`, `outWire`) with `enc_structure` encoding.
* `Cslib.Crypto.RLWE.BGV.Circuit.AllInputsLt`, `Cslib.Crypto.RLWE.BGV.compileBGVCircuitGo`,
  `Cslib.Crypto.RLWE.BGV.compileBGVCircuit`: input-index bound predicate and canonical post-order
  compiler from `BGV.Circuit` to `BGVCircuitResidues`.
* `Cslib.Crypto.RLWE.BGV.bgvEvalGateResidues`, `Cslib.Crypto.RLWE.BGV.bgvEvalTraceResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvEvalCircuitDecryptResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvEncryptEvalDecryptResidues`: total native residue-list evaluators.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvEvalGateResidues_add_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvEvalGateResidues_mulModSwitch_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvEvalGateResidues_modSwitch_eq`: exact per-gate algebraic agreement for
  tags `0` (`+`), `1` (`modSwitch` after `mulRelin`), and `2` (`modSwitch`) on any wire-sharing
  DAG trace (holding unconditionally at `d = 0`, with `d ≠ 0 → ℓ ≤ L` or `d ≠ 0 → ℓ < L`).
* `Cslib.Crypto.RLWE.BGV.bgvEvalCircuitResidues_compile_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvEvalCircuitDecryptResidues_compile_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvEvalCircuitDecryptResidues_compile_eq_plain`,
  `Cslib.Crypto.RLWE.BGV.bgvEncryptEvalDecryptResidues_compile_eq_plain`: exact algebraic,
  decryption, and end-to-end plaintext recovery equivalences on compiled `BGV.Circuit`s (all
  redundant premises guarded on `d ≠ 0 →`).
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEvalGateResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEvalTraceResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEvalCircuitDecryptResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEncryptEvalDecryptResidues`: unconditional uniform
  `@[fun_prop]` polynomial-time Turing machine certificates.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in
  Computer Science, vol. 7237, pp. 465–482, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Tables, Gate Records, and Post-Order Circuit Compiler -/

/-- Native per-level moduli, gadget parameters, and relinearization keys for leveled BGV
evaluation across levels `0, …, L`. -/
@[ext] structure BGVLeveledKeysResidues where
  /-- Level moduli `q 0, …, q L`. -/
  qs : List ℕ
  /-- Base-`2^(b j)` gadget bit-widths `b 0, …, b L`. -/
  bs : List ℕ
  /-- Gadget decomposition lengths `ksLen 0, …, ksLen L`. -/
  ksLens : List ℕ
  /-- Relinearization keys `kskResidues (rlk j)` at each level `0, …, L`. -/
  rlks : List (List (List ℕ × List ℕ))

/-- Framed binary encoding for `BGVLeveledKeysResidues`. -/
enc_structure encBGVLeveledKeysResidues : BGVLeveledKeysResidues where
  qs : (encList encNat), bs : (encList encNat), ksLens : (encList encNat),
  rlks : (encList encKeySwitchKeyResidues)

/-- Canonical residue-list projection of `LeveledParams` and per-level relinearization keys across
levels `0, …, L`. -/
@[expose] def bgvLeveledKeysResidues {d t L : ℕ} (P : LeveledParams d t L)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j)) : BGVLeveledKeysResidues where
  qs := List.ofFn fun j : Fin (L + 1) => P.q j.val
  bs := List.ofFn fun j : Fin (L + 1) => P.b j.val
  ksLens := List.ofFn fun j : Fin (L + 1) => P.ksLen j.val
  rlks := List.ofFn fun j : Fin (L + 1) => kskResidues (rlk j.val)

/-- A single gate in a leveled BGV evaluation DAG. `tag = 0` adds `lhs` and `rhs` at level `lvl`,
`tag = 1` multiplies and relinearizes `lhs` and `rhs` at `lvl + 1` then switches down to `lvl`,
`tag = 2` switches `lhs` from `lvl + 1` down to `lvl` (ignoring `rhs`), and any `tag ≥ 3` yields
the zero ciphertext `(List.replicate d 0, List.replicate d 0)`. -/
@[ext] structure BGVLeveledGate where
  /-- Operation selector (`0 = add`, `1 = mulModSwitch`, `2 = modSwitch`, `≥ 3 = zero`). -/
  tag : ℕ
  /-- Target output level index into `BGVLeveledKeysResidues`. -/
  lvl : ℕ
  /-- First input wire index in the evaluation trace. -/
  lhs : ℕ
  /-- Second input wire index in the evaluation trace (ignored for `tag = 2`). -/
  rhs : ℕ
  deriving DecidableEq

/-- Framed binary encoding for `BGVLeveledGate`. -/
enc_structure encBGVLeveledGate : BGVLeveledGate where
  tag : encNat, lvl : encNat, lhs : encNat, rhs : encNat

/-- Native residue record for a topologically ordered leveled BGV DAG circuit. -/
@[ext] structure BGVCircuitResidues where
  /-- Gates in execution order. -/
  gates : List BGVLeveledGate
  /-- Output wire index into the flat trace `inputs ++ gateOutputs`. -/
  outWire : ℕ
  deriving DecidableEq

/-- Framed binary encoding for `BGVCircuitResidues`. -/
enc_structure encBGVCircuitResidues : BGVCircuitResidues where
  gates : (encList encBGVLeveledGate), outWire : encNat

/-- Predicate stating that every `.input idx` leaf of a leveled BGV circuit satisfies `idx < n`. -/
@[expose] def Circuit.AllInputsLt {d t L : ℕ} (n : ℕ) : {ℓ : ℕ} → Circuit d t L ℓ → Prop
  | _, .input idx => idx < n
  | _, .add c₁ c₂ => c₁.AllInputsLt n ∧ c₂.AllInputsLt n
  | _, .mulModSwitch _ c₁ c₂ => c₁.AllInputsLt n ∧ c₂.AllInputsLt n
  | _, .modSwitch _ c => c.AllInputsLt n

/-- Post-order accumulator compiler from `BGV.Circuit` to a flat gate list starting after
`baseLen` input wires, returning the extended gate list and the output wire index. -/
@[expose] def compileBGVCircuitGo {d t L : ℕ} (baseLen : ℕ) (acc : List BGVLeveledGate) :
    {ℓ : ℕ} → Circuit d t L ℓ → List BGVLeveledGate × ℕ
  | _, .input idx => (acc, idx)
  | ℓ, .add c₁ c₂ =>
      let r₁ := compileBGVCircuitGo baseLen acc c₁
      let r₂ := compileBGVCircuitGo baseLen r₁.1 c₂
      (r₂.1 ++ [⟨0, ℓ, r₁.2, r₂.2⟩], baseLen + r₂.1.length)
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      let r₁ := compileBGVCircuitGo baseLen acc c₁
      let r₂ := compileBGVCircuitGo baseLen r₁.1 c₂
      (r₂.1 ++ [⟨1, ℓ, r₁.2, r₂.2⟩], baseLen + r₂.1.length)
  | ℓ, .modSwitch _ c =>
      let r₁ := compileBGVCircuitGo baseLen acc c
      (r₁.1 ++ [⟨2, ℓ, r₁.2, 0⟩], baseLen + r₁.1.length)

/-- Canonical post-order compilation of a `BGV.Circuit` expecting `nInputs` input wires. -/
@[expose] def compileBGVCircuit {d t L : ℕ} (nInputs : ℕ) {ℓ : ℕ} (c : Circuit d t L ℓ) :
    BGVCircuitResidues :=
  let r := compileBGVCircuitGo nInputs [] c
  ⟨r.1, r.2⟩

/-! ### 2. Total Native Residue-List Evaluators -/

/-- Evaluate one `BGVLeveledGate` against the current ciphertext residue `trace`. Fails closed to
`(List.replicate d 0, List.replicate d 0)` when `d = 0`, `keys.qs.getD g.lvl 0 = 0`, `g.tag ≥ 3`,
or `keys.qs.getD (g.lvl + 1) 0 = 0` on level-dropping gates `g.tag ∈ {1, 2}`. Out-of-range wire
reads default to `(List.replicate d 0, List.replicate d 0)`. -/
@[expose] def bgvEvalGateResidues (d t : ℕ) (keys : BGVLeveledKeysResidues)
    (trace : List (List ℕ × List ℕ)) (g : BGVLeveledGate) : List ℕ × List ℕ :=
  let z := (List.replicate d 0, List.replicate d 0)
  let qLvl := keys.qs.getD g.lvl 0
  if d = 0 ∨ qLvl = 0 then z
  else
    let c₁ := trace.getD g.lhs z
    match g.tag with
    | 0 => ctAddResidues qLvl c₁ (trace.getD g.rhs z)
    | 1 =>
      let qHi := keys.qs.getD (g.lvl + 1) 0
      if qHi = 0 then z
      else bgvMulModSwitchResidues d t qHi qLvl
        (keys.bs.getD (g.lvl + 1) 0) (keys.ksLens.getD (g.lvl + 1) 0)
        (keys.rlks.getD (g.lvl + 1) []) c₁ (trace.getD g.rhs z)
    | 2 =>
      let qHi := keys.qs.getD (g.lvl + 1) 0
      if qHi = 0 then z
      else bgvModSwitchResidues t qHi qLvl c₁
    | _ => z

/-- Evaluate a list of `BGVLeveledGate`s sequentially starting from `inputs`, appending each gate's
output ciphertext residue pair to the trace. -/
@[expose] def bgvEvalTraceResidues (d t : ℕ) (keys : BGVLeveledKeysResidues)
    (gates : List BGVLeveledGate) (inputs : List (List ℕ × List ℕ)) :
    List (List ℕ × List ℕ) :=
  gates.foldl (fun acc g => acc ++ [bgvEvalGateResidues d t keys acc g]) inputs

/-- Evaluate a leveled BGV circuit record and read wire `circ.outWire` (defaulting to
`(List.replicate d 0, List.replicate d 0)` when `circ.outWire` is out of range). -/
@[expose] def bgvEvalCircuitResidues (d t : ℕ) (keys : BGVLeveledKeysResidues)
    (circ : BGVCircuitResidues) (inputs : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  (bgvEvalTraceResidues d t keys circ.gates inputs).getD circ.outWire
    (List.replicate d 0, List.replicate d 0)

/-- Evaluate a leveled BGV circuit record and decrypt wire `circ.outWire` at level `outLvl`,
reducing the signed integer secret key `s_key` modulo `keys.qs.getD outLvl 0`. -/
@[expose] def bgvEvalCircuitDecryptResidues (d t : ℕ) (keys : BGVLeveledKeysResidues)
    (circ : BGVCircuitResidues) (s_key : List ℤ) (inputs : List (List ℕ × List ℕ))
    (outLvl : ℕ) : List ℕ :=
  let qOut := keys.qs.getD outLvl 0
  bgvDecryptResidues d t qOut (s_key.map fun c => (c % (qOut : ℤ)).toNat)
    (bgvEvalCircuitResidues d t keys circ inputs)

/-- Encrypt `msgs` at level `topLvl` using `s_key` reduced modulo `keys.qs.getD topLvl 0`,
evaluate `circ`, and decrypt `circ.outWire` at level `outLvl` using `s_key` reduced modulo
`keys.qs.getD outLvl 0`. -/
@[expose] def bgvEncryptEvalDecryptResidues (d t : ℕ) (keys : BGVLeveledKeysResidues)
    (circ : BGVCircuitResidues) (s_key : List ℤ) (topLvl : ℕ) (masks : List (List ℕ))
    (errs : List (List ℤ)) (msgs : List (List ℕ)) (outLvl : ℕ) : List ℕ :=
  let qTop := keys.qs.getD topLvl 0
  let sTop := s_key.map fun c => (c % (qTop : ℤ)).toNat
  let inputs := ((msgs.zip masks).zip errs).map fun ((m, a), e) =>
    bgvEncryptResidues d t qTop sTop a e m
  bgvEvalCircuitDecryptResidues d t keys circ s_key inputs outLvl

/-! ### 3. Exact Algebraic and Decryption Equivalences -/

/-- Exact per-gate algebraic agreement for addition gates (`tag = 0`) on any wire-sharing DAG trace
(holding unconditionally at `d = 0`). -/
theorem bgvEvalGateResidues_add_eq {d t L ℓ : ℕ} (P : LeveledParams d t L)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (tr : List (List ℕ × List ℕ)) (w₁ w₂ : ℕ) (hℓ : d ≠ 0 → ℓ ≤ L)
    (ct₁ ct₂ : Ciphertext d (P.q ℓ))
    (h₁ : d ≠ 0 → tr.getD w₁ (List.replicate d 0, List.replicate d 0) = ctResidues ct₁)
    (h₂ : d ≠ 0 → tr.getD w₂ (List.replicate d 0, List.replicate d 0) = ctResidues ct₂) :
    bgvEvalGateResidues d t (bgvLeveledKeysResidues P rlk) tr ⟨0, ℓ, w₁, w₂⟩ =
      ctResidues (ct₁ + ct₂) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvEvalGateResidues, ctResidues, polyResidues]
  · simp only [bgvEvalGateResidues, bgvLeveledKeysResidues,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hd)), hd, P.q_ne_zero (hℓ hd), or_self,
      ↓reduceIte, h₁ hd, h₂ hd]
    exact @ctAddResidues_eq d (P.q ℓ) ⟨P.q_ne_zero (hℓ hd)⟩ ct₁ ct₂

/-- Exact per-gate algebraic agreement for relinearized multiply-and-switch gates (`tag = 1`) on
any wire-sharing DAG trace (holding unconditionally at `d = 0`). -/
theorem bgvEvalGateResidues_mulModSwitch_eq {d t L ℓ : ℕ} (P : LeveledParams d t L)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (tr : List (List ℕ × List ℕ)) (w₁ w₂ : ℕ) (hℓ : d ≠ 0 → ℓ < L)
    (ct₁ ct₂ : Ciphertext d (P.q (ℓ + 1)))
    (h₁ : d ≠ 0 → tr.getD w₁ (List.replicate d 0, List.replicate d 0) = ctResidues ct₁)
    (h₂ : d ≠ 0 → tr.getD w₂ (List.replicate d 0, List.replicate d 0) = ctResidues ct₂) :
    bgvEvalGateResidues d t (bgvLeveledKeysResidues P rlk) tr ⟨1, ℓ, w₁, w₂⟩ =
      ctResidues (modSwitch t (P.q (ℓ + 1)) (P.q ℓ)
        (mulRelin (P.b (ℓ + 1)) (P.ksLen (ℓ + 1)) (rlk (ℓ + 1)) ct₁ ct₂)) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvEvalGateResidues, ctResidues, polyResidues]
  · simp only [bgvEvalGateResidues, bgvLeveledKeysResidues,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hd).le),
      List.getD_ofFn_of_lt _ (Nat.succ_lt_succ (hℓ hd)), hd, P.q_ne_zero (hℓ hd).le,
      P.q_ne_zero (hℓ hd), or_self, ↓reduceIte, h₁ hd, h₂ hd]
    exact @bgvMulModSwitchResidues_eq d t _ _ _ _
      ⟨P.q_ne_zero (hℓ hd)⟩ ⟨P.q_ne_zero (hℓ hd).le⟩ _ ct₁ ct₂

/-- Exact per-gate algebraic agreement for standalone modulus-switch gates (`tag = 2`) on any
wire-sharing DAG trace and arbitrary second operand `w₂` (holding unconditionally at `d = 0`). -/
theorem bgvEvalGateResidues_modSwitch_eq {d t L ℓ : ℕ} (P : LeveledParams d t L)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (tr : List (List ℕ × List ℕ)) (w₁ w₂ : ℕ) (hℓ : d ≠ 0 → ℓ < L)
    (ct₁ : Ciphertext d (P.q (ℓ + 1)))
    (h₁ : d ≠ 0 → tr.getD w₁ (List.replicate d 0, List.replicate d 0) = ctResidues ct₁) :
    bgvEvalGateResidues d t (bgvLeveledKeysResidues P rlk) tr ⟨2, ℓ, w₁, w₂⟩ =
      ctResidues (modSwitch t (P.q (ℓ + 1)) (P.q ℓ) ct₁) := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvEvalGateResidues, ctResidues, polyResidues]
  · simp only [bgvEvalGateResidues, bgvLeveledKeysResidues,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hd).le),
      List.getD_ofFn_of_lt _ (Nat.succ_lt_succ (hℓ hd)), hd, P.q_ne_zero (hℓ hd).le,
      P.q_ne_zero (hℓ hd), or_self, ↓reduceIte, h₁ hd]
    exact @bgvModSwitchResidues_eq d t _ _ ⟨P.q_ne_zero (hℓ hd)⟩ ⟨P.q_ne_zero (hℓ hd).le⟩ ct₁

private theorem getD_foldl_snoc_lt {α : Type} {f : List α → BGVLeveledGate → α}
    (gs : List BGVLeveledGate) (init : List α) {i : ℕ} (hi : i < init.length) (z : α) :
    (gs.foldl (fun acc g => acc ++ [f acc g]) init).getD i z = init.getD i z := by
  induction gs generalizing init with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih _ (Nat.lt_of_lt_of_le hi (by simp))]
                   simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem bgvEvalTraceResidues_length (d t : ℕ) (keys : BGVLeveledKeysResidues)
    (gs : List BGVLeveledGate) (init : List (List ℕ × List ℕ)) :
    (bgvEvalTraceResidues d t keys gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [bgvEvalTraceResidues]
  | cons g _ ih =>
    simpa [bgvEvalTraceResidues, List.length_append, Nat.add_assoc, Nat.add_comm 1] using
      ih (init ++ [bgvEvalGateResidues d t keys init g])

private theorem compileBGVCircuitGo_sound {d t L n : ℕ}
    (P : LeveledParams d t L) (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (cts : ℕ → Ciphertext d (P.q L)) (acc : List BGVLeveledGate)
    {ℓ : ℕ} (c : Circuit d t L ℓ) (hIn : c.AllInputsLt n) :
    let inputs := List.ofFn fun i : Fin n => ctResidues (cts i.val)
    let r := compileBGVCircuitGo n acc c
    let tr := bgvEvalTraceResidues d t (bgvLeveledKeysResidues P rlk) r.1 inputs
    (∃ ext, r.1 = acc ++ ext) ∧ ℓ ≤ L ∧ r.2 < tr.length ∧
      tr.getD r.2 (List.replicate d 0, List.replicate d 0) = ctResidues (c.evalCt P rlk cts) := by
  let inputs := List.ofFn fun i : Fin n => ctResidues (cts i.val)
  let keys := bgvLeveledKeysResidues P rlk
  let z := (List.replicate d 0, List.replicate d 0)
  let tr gs := bgvEvalTraceResidues d t keys gs inputs
  have hsnoc gs g : n + gs.length < (tr (gs ++ [g])).length ∧ (tr (gs ++ [g])).getD
      (n + gs.length) z = bgvEvalGateResidues d t keys (tr gs) g :=
    ⟨by simp [tr, inputs, bgvEvalTraceResidues_length], by
      rw [← show (tr gs).length = n + gs.length by simp [tr, inputs, bgvEvalTraceResidues_length]]
      dsimp only [tr, bgvEvalTraceResidues]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact List.getD_append_cons_length _ [] _ z⟩
  have hkeep {g₁ g₂ w v} : (∃ e, g₂ = g₁ ++ e) → w < (tr g₁).length →
      (tr g₁).getD w z = v → (tr g₂).getD w z = v := fun ⟨e, h⟩ hw hv => by
    rw [h]
    dsimp only [tr, bgvEvalTraceResidues]
    exact (List.foldl_append ▸ getD_foldl_snoc_lt e _ hw z).trans hv
  induction c generalizing acc with
  | input idx => exact ⟨⟨[], by simp [compileBGVCircuitGo]⟩, le_rfl,
      by simpa [tr, inputs, bgvEvalTraceResidues_length, compileBGVCircuitGo] using
        Nat.lt_of_lt_of_le hIn (Nat.le_add_right _ _),
      (getD_foldl_snoc_lt acc inputs (List.length_ofFn ▸ hIn) z).trans
        (List.getD_ofFn_of_lt _ hIn z)⟩
  | @add ℓ c₁ c₂ ih₁ ih₂ =>
    obtain ⟨⟨_, p₁⟩, hℓ, w₁, v₁⟩ := ih₁ acc hIn.1
    obtain ⟨⟨e₂, p₂⟩, _, _, v₂⟩ := ih₂ (compileBGVCircuitGo n acc c₁).1 hIn.2
    exact ⟨⟨_, by dsimp only [compileBGVCircuitGo]
                  rw [p₂, p₁, List.append_assoc, List.append_assoc]⟩, hℓ, (hsnoc _ _).1,
      (hsnoc _ _).2.trans (bgvEvalGateResidues_add_eq P rlk _ _ _ (fun _ => hℓ) _ _
        (fun _ => hkeep ⟨e₂, p₂⟩ w₁ v₁) (fun _ => v₂))⟩
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
    obtain ⟨⟨_, p₁⟩, _, w₁, v₁⟩ := ih₁ acc hIn.1
    obtain ⟨⟨e₂, p₂⟩, _, _, v₂⟩ := ih₂ (compileBGVCircuitGo n acc c₁).1 hIn.2
    exact ⟨⟨_, by dsimp only [compileBGVCircuitGo]
                  rw [p₂, p₁, List.append_assoc, List.append_assoc]⟩, hℓ.le, (hsnoc _ _).1,
      (hsnoc _ _).2.trans (bgvEvalGateResidues_mulModSwitch_eq P rlk _ _ _ (fun _ => hℓ) _ _
        (fun _ => hkeep ⟨e₂, p₂⟩ w₁ v₁) (fun _ => v₂))⟩
  | @modSwitch ℓ hℓ c₁ ih =>
    obtain ⟨⟨_, p₁⟩, _, _, v₁⟩ := ih acc hIn
    exact ⟨⟨_, by dsimp only [compileBGVCircuitGo]
                  rw [p₁, List.append_assoc]⟩, hℓ.le, (hsnoc _ _).1,
      (hsnoc _ _).2.trans (bgvEvalGateResidues_modSwitch_eq P rlk _ _ _ (fun _ => hℓ) _
        (fun _ => v₁))⟩

/-- Evaluating the compiled post-order circuit of `c : Circuit d t L ℓ` on the canonical residue
inputs yields `ctResidues (c.evalCt P rlk cts)` (holding unconditionally at `d = 0`). -/
theorem bgvEvalCircuitResidues_compile_eq {d t L ℓ n : ℕ}
    (P : LeveledParams d t L) (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (cts : ℕ → Ciphertext d (P.q L)) (c : Circuit d t L ℓ) (hIn : d ≠ 0 → c.AllInputsLt n) :
    bgvEvalCircuitResidues d t (bgvLeveledKeysResidues P rlk) (compileBGVCircuit n c)
        (List.ofFn fun i : Fin n => ctResidues (cts i.val)) =
      ctResidues (c.evalCt P rlk cts) := by
  by_cases hd : d = 0
  · subst hd
    simpa [bgvEvalCircuitResidues, bgvEvalTraceResidues, ctResidues, polyResidues] using
      (List.getD_mem_or _ _ ([], [])).elim (List.foldlRecOn (l := (compileBGVCircuit n c).gates)
        (op := fun a g => a ++ [bgvEvalGateResidues 0 t (bgvLeveledKeysResidues P rlk) a g])
        (motive := fun l => ∀ x ∈ l, x = ([], [])) (fun _ h => List.eq_of_mem_replicate h)
        (fun _ ih _ _ x hx => (List.mem_append.mp hx).elim (ih x) fun h =>
          List.mem_singleton.mp h ▸ by simp [bgvEvalGateResidues]) _) id
  · obtain ⟨_, _, _, h⟩ := compileBGVCircuitGo_sound P rlk cts [] c (hIn hd)
    exact h

/-- Evaluating and decrypting the compiled circuit of `c : Circuit d t L ℓ` at level `ℓ` yields
`polyResidues (BGV.decrypt t (castPoly s_int) (c.evalCt P rlk cts)).coeffs` (unconditional at
`d = 0`). -/
theorem bgvEvalCircuitDecryptResidues_compile_eq {d t L ℓ n : ℕ}
    (P : LeveledParams d t L) (s_int : Negacyclic ℤ d)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (cts : ℕ → Ciphertext d (P.q L)) (c : Circuit d t L ℓ) (hIn : d ≠ 0 → c.AllInputsLt n) :
    bgvEvalCircuitDecryptResidues d t (bgvLeveledKeysResidues P rlk) (compileBGVCircuit n c)
        (List.ofFn s_int.coeffs) (List.ofFn fun i : Fin n => ctResidues (cts i.val)) ℓ =
      polyResidues (BGV.decrypt t (castPoly (q := P.q ℓ) s_int) (c.evalCt P rlk cts)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvEvalCircuitDecryptResidues, bgvDecryptResidues, padResidues, subResidues,
      polyResidues]
  · have hℓ : ℓ ≤ L := (compileBGVCircuitGo_sound P rlk cts [] c (hIn hd)).2.1
    have : NeZero (P.q ℓ) := ⟨P.q_ne_zero hℓ⟩
    have hq : (bgvLeveledKeysResidues P rlk).qs.getD ℓ 0 = P.q ℓ :=
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hℓ) 0
    dsimp only [bgvEvalCircuitDecryptResidues]
    rw [hq, intResidues_castPoly (fun _ => P.hq_pos ℓ hℓ) s_int,
      bgvEvalCircuitResidues_compile_eq P rlk cts c hIn]
    exact bgvDecryptResidues_eq (castPoly s_int) (c.evalCt P rlk cts)

/-- Evaluating and decrypting a compiled depth-`L` leveled BGV circuit `c : Circuit d t L 0`
recovers `polyResidues (c.evalPlain inputs).coeffs` under the chain-noise hypotheses of
`BGV.leveledEval_correct_of_chain` (all guarded on `d ≠ 0 →`). -/
theorem bgvEvalCircuitDecryptResidues_compile_eq_plain {d t L A n : ℕ}
    (P : LeveledParams d t L) {B : ℝ} (s_int : Negacyclic ℤ d)
    (hs : d ≠ 0 → ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : d ≠ 0 → P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → Ciphertext d (P.q L))
    (hfresh : d ≠ 0 → P.ValidFreshInputs s_int inputs cts)
    (hchain : d ≠ 0 → P.SatisfiesChain A B)
    (hdec : d ≠ 0 → 2 * ((A : ℝ) * B) < (P.q 0 : ℝ))
    (c : Circuit d t L 0) (hA : d ≠ 0 → c.maxAddFactor ≤ A)
    (hIn : d ≠ 0 → c.AllInputsLt n) :
    bgvEvalCircuitDecryptResidues d t (bgvLeveledKeysResidues P rlk) (compileBGVCircuit n c)
        (List.ofFn s_int.coeffs) (List.ofFn fun i : Fin n => ctResidues (cts i.val)) 0 =
      polyResidues (c.evalPlain inputs).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvEvalCircuitDecryptResidues, bgvDecryptResidues, padResidues, subResidues,
      polyResidues]
  · rw [bgvEvalCircuitDecryptResidues_compile_eq P s_int rlk cts c hIn,
      leveledEval_correct_of_chain P s_int (hs hd) rlk e_rlk (hrlk hd) inputs cts
        (hfresh hd) (hchain hd) (hdec hd) c (hA hd)]

/-- End-to-end native leveled BGV encryption at level `L`, compiled circuit evaluation, and
bottom-level decryption recovering `polyResidues (c.evalPlain msgs).coeffs` (all premises beyond
`LeveledParams` guarded on `d ≠ 0 →`). -/
theorem bgvEncryptEvalDecryptResidues_compile_eq_plain {d t L A n B_e : ℕ}
    (P : LeveledParams d t L) {B : ℝ} (s_int : Negacyclic ℤ d)
    (hs : d ≠ 0 → ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : d ≠ 0 → P.ValidRelinKeys s_int rlk e_rlk)
    (masks : ℕ → Negacyclic (ZMod (P.q L)) d) (errs : ℕ → Negacyclic ℤ d)
    (msgs : ℕ → Negacyclic (ZMod t) d)
    (he : d ≠ 0 → ∀ i < n, ∀ j : Fin d, |(errs i).coeffs j| ≤ B_e)
    (hfreshBd : d ≠ 0 → t / 2 + t * B_e ≤ P.freshBd)
    (hchain : d ≠ 0 → P.SatisfiesChain A B)
    (hdec : d ≠ 0 → 2 * ((A : ℝ) * B) < (P.q 0 : ℝ))
    (c : Circuit d t L 0) (hA : d ≠ 0 → c.maxAddFactor ≤ A)
    (hIn : d ≠ 0 → c.AllInputsLt n) :
    bgvEncryptEvalDecryptResidues d t (bgvLeveledKeysResidues P rlk) (compileBGVCircuit n c)
        (List.ofFn s_int.coeffs) L
        (List.ofFn fun i : Fin n => polyResidues (masks i.val).coeffs)
        (List.ofFn fun i : Fin n => List.ofFn (errs i.val).coeffs)
        (List.ofFn fun i : Fin n => polyResidues (msgs i.val).coeffs) 0 =
      polyResidues (c.evalPlain msgs).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [bgvEncryptEvalDecryptResidues, bgvEvalCircuitDecryptResidues, bgvDecryptResidues,
      padResidues, subResidues, polyResidues]
  · have : NeZero t := ⟨by
      have := P.ht
      omega⟩
    have : NeZero (P.q L) := ⟨P.q_ne_zero le_rfl⟩
    let sTop : Negacyclic (ZMod (P.q L)) d := castPoly s_int
    let errs' (i : ℕ) : Negacyclic ℤ d := if i < n then errs i else 0
    let cts (i : ℕ) : Ciphertext d (P.q L) := encrypt t sTop (masks i) (errs' i) (msgs i)
    have hqL : (bgvLeveledKeysResidues P rlk).qs.getD L 0 = P.q L :=
      List.getD_ofFn_of_lt _ (Nat.lt_succ_self L) 0
    have hinputs :
        (((List.ofFn fun i : Fin n => polyResidues (msgs i.val).coeffs).zip
            (List.ofFn fun i : Fin n => polyResidues (masks i.val).coeffs)).zip
          (List.ofFn fun i : Fin n => List.ofFn (errs i.val).coeffs)).map
          (fun ((m, a), e) => bgvEncryptResidues d t (P.q L) (polyResidues sTop.coeffs) a e m) =
          List.ofFn fun i : Fin n => ctResidues (cts i.val) := by
      rw [Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
      refine congrArg List.ofFn <| funext fun i => ?_
      simpa [cts, errs', i.isLt] using
        bgvEncryptResidues_eq sTop (masks i.val) (errs i.val) (msgs i.val)
    have hfresh : P.ValidFreshInputs s_int msgs cts := fun idx => by
      refine ⟨centerLiftPoly (msgs idx) + (t : ℤ) • errs' idx,
        phase_encrypt t sTop (masks idx) (errs' idx) (msgs idx),
        by rw [map_add, castPoly_smul_self, add_zero, castPoly_centerLiftPoly], fun j => ?_⟩
      have hbe : ∀ k : Fin d, |(errs' idx).coeffs k| ≤ B_e := fun k => by
        by_cases hlt : idx < n
        · simpa [errs', hlt] using he hd idx hlt k
        · simp [errs', hlt]
      exact (abs_encrypt_phase_le (msgs idx) hbe j).trans (Int.ofNat_le.mpr (hfreshBd hd))
    dsimp only [bgvEncryptEvalDecryptResidues]
    rw [hqL, intResidues_castPoly (fun _ => P.hq_pos L le_rfl) s_int, hinputs]
    exact bgvEvalCircuitDecryptResidues_compile_eq_plain P s_int hs rlk e_rlk hrlk msgs cts
      (fun _ => hfresh) hchain hdec c hA hIn

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem bgvEvalGateResidues_inv {d t M : ℕ} (hd : d ≤ M)
    (keys : BGVLeveledKeysResidues) (tr : List (List ℕ × List ℕ))
    (htr : ∀ c ∈ tr, c.1.length ≤ M ∧ c.2.length ≤ M) (g : BGVLeveledGate) :
    let out := bgvEvalGateResidues d t keys tr g
    let bQ := max 1 (keys.qs.getD g.lvl 0)
    out.1.length ≤ M ∧ out.2.length ≤ M ∧ (∀ r ∈ out.1, r < bQ) ∧ (∀ r ∈ out.2, r < bQ) := by
  let z := (List.replicate d 0, List.replicate d 0)
  let qL := keys.qs.getD g.lvl 0
  have hz : z.1.length ≤ M ∧ z.2.length ≤ M ∧ (∀ r ∈ z.1, r < max 1 qL) ∧
      (∀ r ∈ z.2, r < max 1 qL) := by simp [z, hd]
  have hms (hq : qL ≠ 0) {a : List ℕ} (ha : a.length ≤ M) :
      (bgvModSwitchPolyResidues t (keys.qs.getD (g.lvl + 1) 0) qL a).length ≤ M ∧
      ∀ r ∈ bgvModSwitchPolyResidues t (keys.qs.getD (g.lvl + 1) 0) qL a, r < max 1 qL :=
    have hqZ := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hq)
    ⟨by simpa [bgvModSwitchPolyResidues] using ha, fun _ hr => (List.mem_map.mp hr).elim
      fun _ ⟨_, e⟩ => e ▸ ((Int.toNat_lt (Int.emod_nonneg _ hqZ.ne')).mpr
        (Int.emod_lt_of_pos _ hqZ)).trans_le (le_max_right _ _)⟩
  have hc1 := (List.getD_mem_or tr g.lhs z).elim (htr _) fun h => h.symm ▸ ⟨hz.1, hz.1⟩
  rcases g with ⟨_ | _ | _ | _, lvl, lhs, rhs⟩ <;> simp only [bgvEvalGateResidues] <;>
    split_ifs with h0 <;> try exact hz
  · obtain ⟨h1, h2, r1, r2⟩ := ctAddResidues_bounds M _ (fun _ => (not_or.mp h0).2) _ _ hc1
    exact ⟨h1, h2, fun _ r => (r1 _ r).trans_le (le_max_right _ _),
      fun _ r => (r2 _ r).trans_le (le_max_right _ _)⟩
  · have hr := relinResidues_bounds d _ (keys.bs.getD (lvl + 1) 0) (keys.ksLens.getD (lvl + 1) 0)
      (fun _ => ‹¬keys.qs.getD (lvl + 1) 0 = 0›) (keys.rlks.getD (lvl + 1) [])
      (ctTensorResidues d (keys.qs.getD (lvl + 1) 0) (tr.getD lhs z) (tr.getD rhs z))
    exact ⟨(hms (not_or.mp h0).2 (hr.1.trans hd)).1, (hms (not_or.mp h0).2 (hr.2.1.trans hd)).1,
      (hms (not_or.mp h0).2 (hr.1.trans hd)).2, (hms (not_or.mp h0).2 (hr.2.1.trans hd)).2⟩
  · exact ⟨(hms (not_or.mp h0).2 hc1.1).1, (hms (not_or.mp h0).2 hc1.2).1,
      (hms (not_or.mp h0).2 hc1.1).2, (hms (not_or.mp h0).2 hc1.2).2⟩

/-- `bgvEvalGateResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`keys`, `trace`, and `g`. -/
@[fun_prop]
theorem computableInPolyTime_bgvEvalGateResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {keys : α → BGVLeveledKeysResidues}
    {trace : α → List (List ℕ × List ℕ)} {g : α → BGVLeveledGate}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBGVLeveledKeysResidues)
    (htrace : ComputableInPolyTime trace enc (encList encCtResidues))
    (hg : ComputableInPolyTime g enc encBGVLeveledGate) :
    ComputableInPolyTime (fun x => bgvEvalGateResidues (d x) (t x) (keys x) (trace x) (g x))
      enc encCtResidues := by
  let z x := (List.replicate (d x) 0, List.replicate (d x) 0)
  let qL x := (keys x).qs.getD (g x).lvl 0
  let qH x := (keys x).qs.getD ((g x).lvl + 1) 0
  let bH x := (keys x).bs.getD ((g x).lvl + 1) 0
  let ℓH x := (keys x).ksLens.getD ((g x).lvl + 1) 0
  let rH x := (keys x).rlks.getD ((g x).lvl + 1) []
  let c₁ x := (trace x).getD (g x).lhs (z x)
  let c₂ x := (trace x).getD (g x).rhs (z x)
  have hlvl : ComputableInPolyTime (fun x => (g x).lvl) enc encNat := by realize_ppt
  have hlvl1 : ComputableInPolyTime (fun x => (g x).lvl + 1) enc encNat := by realize_ppt
  have hqs := encBGVLeveledKeysResidues_qs_polyTime hkeys
  have hqL : ComputableInPolyTime qL enc encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0 hqs hlvl
  have hqH : ComputableInPolyTime qH enc encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0 hqs hlvl1
  have hbH : ComputableInPolyTime bH enc encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      (encBGVLeveledKeysResidues_bs_polyTime hkeys) hlvl1
  have hℓH : ComputableInPolyTime ℓH enc encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      (encBGVLeveledKeysResidues_ksLens_polyTime hkeys) hlvl1
  have hrH : ComputableInPolyTime rH enc encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues)
      (encL := encList encKeySwitchKeyResidues) []
      (encBGVLeveledKeysResidues_rlks_polyTime hkeys) hlvl1
  have htrLen := (ComputableInPolyTime.length encCtResidues).comp htrace
  have hz : ComputableInPolyTime z enc encCtResidues := by realize_ppt
  have hget (idx : α → ℕ) (hidx : ComputableInPolyTime idx enc encNat) :
      ComputableInPolyTime (fun x => (trace x).getD (idx x) (z x)) enc encCtResidues :=
    (ComputableInPolyTime.listGetD_dyn htrace
      (ComputableInPolyTime.binary_min_unary' htrLen hidx) hz).of_enc_eq fun x =>
        congrArg encCtResidues (by
          simp only [List.getD_eq_getElem?_getD, min_def]
          split_ifs with h
          · simp [List.getElem?_eq_none h]
          · rfl)
  have hc₁ : ComputableInPolyTime c₁ enc encCtResidues := hget _ (encBGVLeveledGate_lhs_polyTime hg)
  have hc₂ : ComputableInPolyTime c₂ enc encCtResidues := hget _ (encBGVLeveledGate_rhs_polyTime hg)
  have hbody : ComputableInPolyTime (fun x =>
      if d x = 0 ∨ qL x = 0 then z x
      else if (g x).tag = 0 then ctAddResidues (qL x) (c₁ x) (c₂ x)
      else if (g x).tag = 1 then
        if qH x = 0 then z x
        else bgvMulModSwitchResidues (d x) (t x) (qH x) (qL x) (bH x) (ℓH x) (rH x) (c₁ x) (c₂ x)
      else if (g x).tag = 2 then
        if qH x = 0 then z x else bgvModSwitchResidues (t x) (qH x) (qL x) (c₁ x)
      else z x) enc encCtResidues := by realize_ppt
  refine hbody.of_enc_eq fun x => congrArg encCtResidues ?_
  dsimp only [bgvEvalGateResidues, z, qL, qH, bH, ℓH, rH, c₁, c₂]
  by_cases h0x : d x = 0 ∨ (keys x).qs.getD (g x).lvl 0 = 0
  · simp only [h0x, ↓reduceIte]
  · simp only [h0x, ↓reduceIte]
    rcases (g x).tag with _ | _ | _ | _ <;> simp

/-- `bgvEvalTraceResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`keys`, `gates`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_bgvEvalTraceResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {keys : α → BGVLeveledKeysResidues}
    {gates : α → List BGVLeveledGate} {inputs : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBGVLeveledKeysResidues)
    (hgates : ComputableInPolyTime gates enc (encList encBGVLeveledGate))
    (hinputs : ComputableInPolyTime inputs enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bgvEvalTraceResidues (d x) (t x) (keys x) (gates x) (inputs x))
      enc (encList encCtResidues) := by
  let step (p : (ℕ × ℕ) × _) acc g := acc ++ [bgvEvalGateResidues p.1.1 p.1.2 p.2 acc g]
  have hstep : ComputableInPolyTime (fun w => step w.1.1 w.1.2 w.2) (encProd (encProd
      (encProd (encProd encUnary encNat) encBGVLeveledKeysResidues) (encList encCtResidues))
      encBGVLeveledGate) (encList encCtResidues) := by realize_ppt [step]
  let bQ x := (encList encNat (keys x).qs).length + (encNat 1).length
  let M x := d x + (encList encCtResidues (inputs x)).length
  let ctB x := (encList encCtResidues (inputs x)).length + (3 * (M x * (2 * bQ x + 1)) + 1)
  refine (ComputableInPolyTime.foldlWith_spec ((hd.prod ht).prod hkeys) hgates hinputs hstep
    (fun x cs acc => acc.length = (inputs x).length + cs.length ∧
      ∀ c ∈ acc, c.1.length ≤ M x ∧ c.2.length ≤ M x ∧ (encCtResidues c).length ≤ ctB x)
    (fun x => ⟨by simp, fun c hc => by
      have h1 := SizedListEncoding.length_elem_le (encA := encCtResidues)
        (encL := encList encCtResidues) _ c hc
      have h2 : (encCtResidues c).length = 2 * (encList encNat c.1).length + 1 +
          (encList encNat c.2).length := by simp [encCtResidues, encProd_apply, length_delimit]
      exact ⟨(length_le_length_encList encNat c.1).trans (Nat.le_trans (by omega)
        (Nat.le_add_left _ _)), (length_le_length_encList encNat c.2).trans
        (Nat.le_trans (by omega) (Nat.le_add_left _ _)), h1.trans (Nat.le_add_right _ _)⟩⟩)
    (fun x _ acc g _ ⟨hl, hm⟩ =>
      let hb := bgvEvalGateResidues_inv (d := d x) (t := t x) (M := M x) (Nat.le_add_right _ _)
        (keys x) acc (fun c hc => ⟨(hm c hc).1, (hm c hc).2.1⟩) g
      let hqB : (encNat (max 1 ((keys x).qs.getD g.lvl 0))).length ≤ bQ x :=
        (max_choice 1 _).elim (fun h => (congrArg (List.length ∘ encNat) h).trans_le
          (Nat.le_add_left _ _)) fun h => (congrArg (List.length ∘ encNat) h).trans_le
            ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) _ _
              ((List.getD_mem_or _ g.lvl 0).resolve_right (by omega))).trans (Nat.le_add_right _ _))
      ⟨by simp [step, hl, Nat.add_assoc], fun c hc => (List.mem_append.mp hc).elim (hm c)
        fun h => (List.mem_singleton.mp h) ▸ ⟨hb.1, hb.2.1, ((encCtResidues_length_le_of_bounds
          (M x) _ _ hb).trans (by gcongr)).trans (Nat.le_add_left _ _)⟩⟩)
    (size := fun x => ((inputs x).length + (gates x).length) * (2 * ctB x + 1))
    (by dsimp only [ctB, M, bQ]
        growth_poly)
    (fun x _ acc hpre ⟨hl, hm⟩ => length_encList_le_mul encCtResidues
      (hl.le.trans (Nat.add_le_add_left hpre.length_le _)) fun c hc => (hm c hc).2.2)).1

/-- `bgvEvalCircuitResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `keys`, `circ`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_bgvEvalCircuitResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {keys : α → BGVLeveledKeysResidues} {circ : α → BGVCircuitResidues}
    {inputs : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBGVLeveledKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encBGVCircuitResidues)
    (hinputs : ComputableInPolyTime inputs enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bgvEvalCircuitResidues (d x) (t x) (keys x) (circ x) (inputs x))
      enc encCtResidues := by
  have htr := computableInPolyTime_bgvEvalTraceResidues hd ht hkeys
    (encBGVCircuitResidues_gates_polyTime hcirc) hinputs
  have hz : ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues := by realize_ppt
  exact (ComputableInPolyTime.listGetD_dyn htr (ComputableInPolyTime.binary_min_unary'
    ((ComputableInPolyTime.length encCtResidues).comp htr)
    (encBGVCircuitResidues_outWire_polyTime hcirc)) hz).of_enc_eq fun x =>
      congrArg encCtResidues (by
        simp only [bgvEvalCircuitResidues, List.getD_eq_getElem?_getD, min_def]
        split_ifs with h
        · simp [List.getElem?_eq_none h]
        · rfl)

/-- `bgvEvalCircuitDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `keys`, `circ`, `s_key`, `inputs`, and `outLvl`. -/
@[fun_prop]
theorem computableInPolyTime_bgvEvalCircuitDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t outLvl : α → ℕ} {keys : α → BGVLeveledKeysResidues} {circ : α → BGVCircuitResidues}
    {s_key : α → List ℤ} {inputs : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBGVLeveledKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encBGVCircuitResidues)
    (hs : ComputableInPolyTime s_key enc (encList encIntBin))
    (hinputs : ComputableInPolyTime inputs enc (encList encCtResidues))
    (hlvl : ComputableInPolyTime outLvl enc encNat) :
    ComputableInPolyTime
      (fun x => bgvEvalCircuitDecryptResidues (d x) (t x) (keys x) (circ x) (s_key x)
        (inputs x) (outLvl x))
      enc (encList encNat) := by
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    (encBGVLeveledKeysResidues_qs_polyTime hkeys) hlvl
  have hsOut := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqOut.comp (ComputableInPolyTime.fst enc encIntBin)))
    (by fun_prop : ComputableInPolyTime (fun x : α => x) enc enc) hs
  realize_ppt [bgvEvalCircuitDecryptResidues]

/-- `bgvEncryptEvalDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `keys`, `circ`, `s_key`, `topLvl`, `masks`, `errs`, `msgs`, and `outLvl`. -/
@[fun_prop]
theorem computableInPolyTime_bgvEncryptEvalDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t topLvl outLvl : α → ℕ} {keys : α → BGVLeveledKeysResidues}
    {circ : α → BGVCircuitResidues} {s_key : α → List ℤ}
    {masks msgs : α → List (List ℕ)} {errs : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBGVLeveledKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encBGVCircuitResidues)
    (hs : ComputableInPolyTime s_key enc (encList encIntBin))
    (htop : ComputableInPolyTime topLvl enc encNat)
    (hmasks : ComputableInPolyTime masks enc (encList (encList encNat)))
    (herrs : ComputableInPolyTime errs enc (encList (encList encIntBin)))
    (hmsgs : ComputableInPolyTime msgs enc (encList (encList encNat)))
    (hlvl : ComputableInPolyTime outLvl enc encNat) :
    ComputableInPolyTime
      (fun x => bgvEncryptEvalDecryptResidues (d x) (t x) (keys x) (circ x) (s_key x)
        (topLvl x) (masks x) (errs x) (msgs x) (outLvl x))
      enc (encList encNat) := by
  have hqTop := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    (encBGVLeveledKeysResidues_qs_polyTime hkeys) htop
  have hsTop := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqTop.comp (ComputableInPolyTime.fst enc encIntBin)))
    (by fun_prop : ComputableInPolyTime (fun x : α => x) enc enc) hs
  have hinputs : ComputableInPolyTime
      (fun x => (((msgs x).zip (masks x)).zip (errs x)).map fun ((m, a), e) =>
        bgvEncryptResidues (d x) (t x) ((keys x).qs.getD (topLvl x) 0)
          ((s_key x).map fun c => (c % ((keys x).qs.getD (topLvl x) 0 : ℤ)).toNat) a e m)
      enc (encList encCtResidues) := by realize_ppt
  exact computableInPolyTime_bgvEvalCircuitDecryptResidues hd ht hkeys hcirc hs hinputs hlvl

end Cslib.Crypto.RLWE.BGV
