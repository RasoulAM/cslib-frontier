/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.WireNumber
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Polynomial-Time Leveled BFV DAG Circuit Evaluation

Full-input uniform polynomial-time native residue-list realizations, exact semantic equivalences,
end-to-end plaintext-recovery corollaries, and unconditional `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` certificates for the arbitrary-DAG leveled
scale-invariant BFV evaluator in `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`
(background: [Brakerski2012], [FanVercauteren2012]):

1. **Framed binary residue encodings** (`BFVGateResidues`, `BFVCircuitResidues`,
   `BFVLeveledEvalKeysResidues`): named records with `enc_structure` encodings for gates
   (`0` = add, `1` = mul, `2` = const, `3` = automorph), flat topologically ordered DAG circuits,
   and leveled evaluation keys (`b`, `ksLen`, `rlk`, `auts`, `autk`).
2. **Canonical projections** (`bfvLineResidues`, `bfvProgramResidues`,
   `bfvCircuitResidues`, `bfvLeveledEvalKeysResidues`): map `Cslib.Circuits.Program`,
   `Cslib.Circuits.Circuit`, `BFV.LeveledParams`, and key families to residue records using
   `Cslib.Circuits.Wire.toNat` from `CslibFrontier/Computability/Circuit/WireNumber.lean` in
   `Program.lines` execution order.
3. **Executable evaluators** (`bfvEvalGateResidues`, `bfvEvalTraceResidues`,
   `bfvEvalCircuitResidues`, `bfvEvalCircuitDecryptResidues`,
   `bfvEncryptEvalDecryptCircuitResidues`): single shared gate step folded over the circuit gate
   list to produce the flat wire trace `inCts ++ gateOutputs`, followed by output wire lookup,
   `bfvDecryptResidues`, and optional `bfvEncryptResidues` on zipped input lists. At `q = 0`,
   `bfvEvalGateResidues` returns the length-`d` zero ciphertext.
4. **Exact semantic equivalences and plaintext recovery**: agree with `BFV.ctInterpretation`,
   `Program.trace`, `Circuit.eval`, `BFV.decrypt`, and `BFV.plainInterpretation` (chaining
   `BFV.decrypt_circuit_eval`) under exact guards.
5. **Uniform polynomial-time certificates**: all five `computableInPolyTime_*` theorems are
   unconditional and keep only the ring degree `d` in unary (`encUnary`); plaintext modulus `t`,
   ciphertext modulus `q`, gadget parameters `b, ksLen`, evaluation keys, circuit gates and output
   indices, ciphertexts, secret key, masks, errors, and plaintexts all use binary encodings.

## Scope

This module realizes the deterministic arbitrary-DAG evaluation pipeline in
`CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`, reusing `Cslib.Circuits.Wire.toNat`
from `CslibFrontier/Computability/Circuit/WireNumber.lean`, `ctAddResidues`,
`automorphKeySwitchResidues`, `kskResidues`, `kskFamilyResidues`, `ctResidues`, `encCtResidues`,
and `encKeySwitchKeyResidues` from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`,
and `bfvEncryptResidues`, `bfvTrivialCtResidues`, `bfvMulResidues`, and `bfvDecryptResidues` from
`CslibFrontier/Crypto/Computational/RLWE/BFV/Native.lean`.

Agreement guards:
* `bfvEvalGateResidues_eq`:
  `d ≠ 0 → (line.op = .arith .add ∨ ∃ j, line.op = .automorph j) → 0 < q`.
* `bfvEvalTraceResidues_eq`:
  `d ≠ 0 → (∃ k : Fin g, (p.lines k).op = .arith .add ∨ ∃ j, (p.lines k).op = .automorph j) →
  0 < q`.
* `bfvEvalCircuitResidues_eq`:
  `d ≠ 0 → o ≠ 0 → (∃ k : Fin c.size, (c.program.lines k).op = .arith .add ∨
  ∃ j, (c.program.lines k).op = .automorph j) → 0 < q`.
* `bfvEvalCircuitDecryptResidues_eq`: unconditional for all parameters (including `d = 0`,
  `q = 0`, `q = 1`, `t = 0`, `t = 1`, `m = 0`, `g = 0`, `o = 0`, and `n = 0`).
* `bfvEvalCircuitDecryptResidues_eq_plain` and `bfvEncryptEvalDecryptCircuitResidues_eq_plain`:
  `o ≠ 0 → d ≠ 0 → t ≠ 0`, plus `o ≠ 0 → d ≠ 0 → t ≠ 1 →` guarding `P.ValidKeys`, fresh/input
  noise bounds, and the per-output decryption guard
  `∀ j : Fin o, 2 * (t * c.eval (noiseInterpretation P) B j + (q % t) * (t - 1)) < q`.

Key generation, noise sampling, RNS/NTT optimizations, bootstrapping, and security reductions are
not covered here. All 11 public theorems are registered in
`CslibFrontierResults.Entries.BFVLeveledNative`.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.BFVGateResidues`, `Cslib.Crypto.RLWE.BFV.encBFVGateResidues`:
  gate record and binary `enc_structure` encoding.
* `Cslib.Crypto.RLWE.BFV.BFVCircuitResidues`, `Cslib.Crypto.RLWE.BFV.encBFVCircuitResidues`:
  circuit DAG record and binary `enc_structure` encoding.
* `Cslib.Crypto.RLWE.BFV.BFVLeveledEvalKeysResidues`,
  `Cslib.Crypto.RLWE.BFV.encBFVLeveledEvalKeysResidues`: evaluation key bundle and binary
  `enc_structure` encoding.
* `Cslib.Crypto.RLWE.BFV.bfvLineResidues`, `Cslib.Crypto.RLWE.BFV.bfvProgramResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvCircuitResidues`, `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalKeysResidues`:
  canonical projections from `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`.
* `Cslib.Crypto.RLWE.BFV.bfvEvalGateResidues`, `Cslib.Crypto.RLWE.BFV.bfvEvalTraceResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvEvalCircuitDecryptResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvEncryptEvalDecryptCircuitResidues`: executable residue-list evaluators.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvEvalGateResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvEvalTraceResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvEvalCircuitResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvEvalCircuitDecryptResidues_eq`: exact semantic equivalences.
* `Cslib.Crypto.RLWE.BFV.bfvEvalCircuitDecryptResidues_eq_plain`,
  `Cslib.Crypto.RLWE.BFV.bfvEncryptEvalDecryptCircuitResidues_eq_plain`: exact end-to-end
  plaintext recovery chaining `BFV.decrypt_circuit_eval`.
* `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEvalGateResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEvalTraceResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEvalCircuitDecryptResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEncryptEvalDecryptCircuitResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine certificates with unary `d`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, LNCS 7417, pp. 868–886,
  Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Records and Binary Encodings -/

/-- Native residue record for one gate of a leveled BFV DAG circuit:
`tag = 0` for addition, `1` for relinearized multiplication, `2` for a lifted plaintext constant,
and `3` (or any tag `≥ 3`) for Galois automorphism with key-switching. -/
@[ext] structure BFVGateResidues where
  /-- Gate kind tag (`0` = add, `1` = mul, `2` = const, `3` = automorph). -/
  tag : ℕ
  /-- First operand wire index into the flat trace `inCts ++ gateOutputs`. -/
  w1 : ℕ
  /-- Second operand wire index into the flat trace `inCts ++ gateOutputs`. -/
  w2 : ℕ
  /-- Index into `keys.auts` and `keys.autk` for automorphism gates. -/
  autIdx : ℕ
  /-- Lifted integer plaintext coefficients for constant gates. -/
  constPoly : List ℤ
  deriving DecidableEq

/-- Binary encoding of `BFVGateResidues` via `enc_structure`. -/
enc_structure encBFVGateResidues : BFVGateResidues where
  tag : encNat, w1 : encNat, w2 : encNat, autIdx : encNat, constPoly : (encList encIntBin)

/-- Native residue record for a topologically ordered leveled BFV DAG circuit. -/
@[ext] structure BFVCircuitResidues where
  /-- Gates in execution order. -/
  gates : List BFVGateResidues
  /-- Output wire indices into the flat trace `inCts ++ gateOutputs`. -/
  outputs : List ℕ
  deriving DecidableEq

/-- Binary encoding of `BFVCircuitResidues` via `enc_structure`. -/
enc_structure encBFVCircuitResidues : BFVCircuitResidues where
  gates : (encList encBFVGateResidues), outputs : (encList encNat)

/-- Native residue bundle of leveled BFV evaluation keys and gadget parameters. -/
@[ext] structure BFVLeveledEvalKeysResidues where
  /-- Gadget digit bit-width. -/
  b : ℕ
  /-- Gadget decomposition length. -/
  ksLen : ℕ
  /-- Relinearization key residues. -/
  rlk : List (List ℕ × List ℕ)
  /-- Galois automorphism exponents. -/
  auts : List ℕ
  /-- Automorphism key-switching keys matching `auts`. -/
  autk : List (List (List ℕ × List ℕ))
  deriving DecidableEq

/-- Binary encoding of `BFVLeveledEvalKeysResidues` via `enc_structure`. -/
enc_structure encBFVLeveledEvalKeysResidues : BFVLeveledEvalKeysResidues where
  b : encNat, ksLen : encNat, rlk : encKeySwitchKeyResidues,
  auts : (encList encNat), autk : (encList encKeySwitchKeyResidues)

/-! ### 2. Canonical Projections from `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` -/

/-- Canonical gate residue record of one `Cslib.Circuits.Line` over `circuitSignature d t m`. -/
@[expose] def bfvLineResidues {d t m n g : ℕ} (line : Line (circuitSignature d t m) n g) :
    BFVGateResidues :=
  match line.op, line.wires with
  | .arith .add, w => ⟨0, (w 0).toNat, (w 1).toNat, 0, []⟩
  | .arith .mul, w => ⟨1, (w 0).toNat, (w 1).toNat, 0, []⟩
  | .arith (.const msg), _ => ⟨2, 0, 0, 0, List.ofFn (plainLift msg).coeffs⟩
  | .automorph j, w => ⟨3, (w 0).toNat, 0, j.val, []⟩

/-- Canonical gate list of a straight-line BFV program in execution order (`Program.lines`). -/
@[expose] def bfvProgramResidues {d t m n : ℕ} :
    ∀ {g : ℕ}, Program (circuitSignature d t m) n g → List BFVGateResidues
  | _, .empty => []
  | _, .gate p line => bfvProgramResidues p ++ [bfvLineResidues line]

/-- Canonical circuit residue record of a leveled BFV DAG circuit. -/
@[expose] def bfvCircuitResidues {d t m n o : ℕ}
    (c : Circuit (circuitSignature d t m) n o) : BFVCircuitResidues :=
  ⟨bfvProgramResidues c.program, List.ofFn fun j => (c.outputs j).toNat⟩

/-- Canonical evaluation-key residue bundle for leveled BFV evaluation. -/
@[expose] def bfvLeveledEvalKeysResidues {d q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (rlk : KeySwitchKey d q P.ksLen)
    (autk : Fin m → KeySwitchKey d q P.ksLen) : BFVLeveledEvalKeysResidues :=
  ⟨P.b, P.ksLen, kskResidues rlk, List.ofFn fun j => (auts j).val, kskFamilyResidues autk⟩

/-! ### 3. Shared Executable Evaluators -/

/-- Native evaluation of one gate against the current flat wire trace `trace`. Returns the
length-`d` zero ciphertext when `q = 0`. -/
@[expose] def bfvEvalGateResidues (d t q : ℕ) (keys : BFVLeveledEvalKeysResidues)
    (trace : List (List ℕ × List ℕ)) (gate : BFVGateResidues) : List ℕ × List ℕ :=
  let zCt := (List.replicate d 0, List.replicate d 0)
  if q = 0 then zCt
  else if gate.tag = 0 then
    ctAddResidues q (trace.getD gate.w1 zCt) (trace.getD gate.w2 zCt)
  else if gate.tag = 1 then
    bfvMulResidues d t q keys.b keys.ksLen keys.rlk
      (trace.getD gate.w1 zCt) (trace.getD gate.w2 zCt)
  else if gate.tag = 2 then
    bfvTrivialCtResidues d t q gate.constPoly
  else
    automorphKeySwitchResidues d q keys.b keys.ksLen
      (keys.auts.getD gate.autIdx 1) (keys.autk.getD gate.autIdx [])
      (trace.getD gate.w1 zCt)

/-- Native evaluation of a topologically ordered gate list starting from input ciphertexts
`inCts`, returning the flat wire trace `inCts ++ gateOutputs`. -/
@[expose] def bfvEvalTraceResidues (d t q : ℕ) (keys : BFVLeveledEvalKeysResidues)
    (gates : List BFVGateResidues) (inCts : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  gates.foldl (fun tr gate => tr ++ [bfvEvalGateResidues d t q keys tr gate]) inCts

/-- Native evaluation of a leveled BFV DAG circuit returning its designated output ciphertexts. -/
@[expose] def bfvEvalCircuitResidues (d t q : ℕ) (keys : BFVLeveledEvalKeysResidues)
    (circ : BFVCircuitResidues) (inCts : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  let tr := bfvEvalTraceResidues d t q keys circ.gates inCts
  circ.outputs.map fun w => tr.getD w (List.replicate d 0, List.replicate d 0)

/-- Native leveled BFV circuit evaluation followed by decryption of every output ciphertext. -/
@[expose] def bfvEvalCircuitDecryptResidues (d t q : ℕ) (keys : BFVLeveledEvalKeysResidues)
    (circ : BFVCircuitResidues) (s : List ℕ) (inCts : List (List ℕ × List ℕ)) :
    List (List ℕ) :=
  (bfvEvalCircuitResidues d t q keys circ inCts).map (bfvDecryptResidues d t q s)

/-- End-to-end native leveled BFV encrypt, evaluate, and decrypt pipeline zipping input masks,
signed error vectors, and plaintext residue lists linearly. -/
@[expose] def bfvEncryptEvalDecryptCircuitResidues (d t q : ℕ)
    (keys : BFVLeveledEvalKeysResidues) (circ : BFVCircuitResidues) (s : List ℕ)
    (inMasks : List (List ℕ)) (inErrs : List (List ℤ)) (inMsgs : List (List ℕ)) :
    List (List ℕ) :=
  let inCts := ((inMasks.zip inErrs).zip inMsgs).map fun ((a, v), m) =>
    bfvEncryptResidues d t q s a v m
  bfvEvalCircuitDecryptResidues d t q keys circ s inCts

/-! ### 4. Exact Semantic Equivalences and End-to-End Plaintext Recovery -/

private theorem traceList_getD {α : Type} {n g : ℕ} (f : Wire n g → α) (w : Wire n g)
    (dflt : α) :
    (List.ofFn (fun i : Fin n => f (.input i)) ++
      List.ofFn (fun k : Fin g => f (.gate k))).getD w.toNat dflt = f w := by
  cases w with
  | input i =>
    rw [Wire.toNat_input, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [i.isLt]), ← List.getD_eq_getElem?_getD]
    exact List.getD_ofFn_of_lt _ i.isLt dflt
  | gate k =>
    rw [Wire.toNat_gate, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
    exact List.getD_ofFn_of_lt _ k.isLt dflt

/-- `bfvEvalGateResidues` agrees with `BFV.ctInterpretation` on canonical residue traces whenever
`d ≠ 0 → (line.op = .arith .add ∨ ∃ j, line.op = .automorph j) → 0 < q` (multiplication and
constant gates hold unconditionally even at `q = 0`). -/
theorem bfvEvalGateResidues_eq {d t q m n g : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (rlk : KeySwitchKey d q P.ksLen) (autk : Fin m → KeySwitchKey d q P.ksLen)
    (line : Line (circuitSignature d t m) n g)
    (trVals : Wire n g → Ciphertext d q)
    (hq : d ≠ 0 → (line.op = .arith .add ∨ ∃ j, line.op = .automorph j) → 0 < q) :
    bfvEvalGateResidues d t q (bfvLeveledEvalKeysResidues P auts rlk autk)
        (List.ofFn (fun i : Fin n => ctResidues (trVals (.input i))) ++
          List.ofFn (fun k : Fin g => ctResidues (trVals (.gate k))))
        (bfvLineResidues line) =
      ctResidues (ctInterpretation P auts rlk autk line.op fun a => trVals (line.wires a)) := by
  by_cases hd : d = 0
  · subst hd
    have hrep (i : ℕ) : (List.replicate (n + g) (([], []) : List ℕ × List ℕ))[i]?.getD ([], []) =
        ([], []) := by by_cases hi : i < n + g <;> simp [hi]
    simp only [bfvEvalGateResidues, ctResidues, polyResidues]
    split_ifs <;> simp [hrep, ctAddResidues, addResidues, bfvMulResidues, relinResidues,
      keySwitchResidues, keySwitchWithResidues, ctSubResidues, subResidues,
      bfvTrivialCtResidues, automorphKeySwitchResidues, padResidues, negacyclicInnerResidues]
  rcases line with ⟨op, w⟩
  rcases op with (_ | _ | msg) | j
  · have : NeZero q := ⟨(hq hd (Or.inl rfl)).ne'⟩
    simp only [bfvEvalGateResidues, bfvLineResidues, NeZero.ne q, ↓reduceIte,
      traceList_getD (fun x => ctResidues (trVals x)), ctInterpretation,
      materializeCiphertext_eq]
    exact ctAddResidues_eq _ _
  · by_cases hq0 : q = 0
    · subst hq0
      simp only [bfvEvalGateResidues, ↓reduceIte, ctInterpretation, materializeCiphertext_eq,
        bfvMul_zero_q0, ctResidues_zero]
    · have : NeZero q := ⟨hq0⟩
      simp only [bfvEvalGateResidues, bfvLineResidues, bfvLeveledEvalKeysResidues, hq0,
        ↓reduceIte, one_ne_zero, traceList_getD (fun x => ctResidues (trVals x)),
        ctInterpretation, materializeCiphertext_eq]
      exact bfvMulResidues_eq rlk _ _
  · by_cases hq0 : q = 0
    · subst hq0
      simp [bfvEvalGateResidues, ctInterpretation, materializeCiphertext_eq,
        ctResidues, trivialCt, delta, polyResidues]
    · simp only [bfvEvalGateResidues, bfvLineResidues, hq0, ↓reduceIte,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ctInterpretation, materializeCiphertext_eq]
      exact bfvTrivialCtResidues_eq (plainLift msg)
  · have : NeZero q := ⟨(hq hd (Or.inr ⟨j, rfl⟩)).ne'⟩
    have haut : (List.ofFn fun i : Fin m => (auts i).val).getD j.val 1 = (auts j).val :=
      List.getD_ofFn_of_lt _ j.isLt 1
    simp only [bfvEvalGateResidues, bfvLineResidues, bfvLeveledEvalKeysResidues, NeZero.ne q,
      ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, traceList_getD (fun x => ctResidues (trVals x)),
      haut, kskFamilyResidues_getD autk j.isLt [], ctInterpretation, materializeCiphertext_eq]
    exact automorphKeySwitchResidues_eq P.b (auts j).val (auts j).property.1 (autk j) _

/-- `bfvEvalTraceResidues` produces the canonical flat trace of `p.trace` under
`BFV.ctInterpretation` whenever `d ≠ 0` and any gate of `p` is an addition or automorphism
implies `0 < q`. -/
theorem bfvEvalTraceResidues_eq {d t q m n g : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (rlk : KeySwitchKey d q P.ksLen) (autk : Fin m → KeySwitchKey d q P.ksLen)
    (p : Program (circuitSignature d t m) n g) (cts : Fin n → Ciphertext d q)
    (hq : d ≠ 0 →
      (∃ k : Fin g, (p.lines k).op = .arith .add ∨ ∃ j, (p.lines k).op = .automorph j) →
        0 < q) :
    bfvEvalTraceResidues d t q (bfvLeveledEvalKeysResidues P auts rlk autk)
        (bfvProgramResidues p) (List.ofFn fun i : Fin n => ctResidues (cts i)) =
      List.ofFn (fun i : Fin n => ctResidues (cts i)) ++
        List.ofFn (fun k : Fin g =>
          ctResidues (p.trace (ctInterpretation P auts rlk autk) cts (.gate k))) := by
  induction p with
  | empty => simp [bfvEvalTraceResidues, bfvProgramResidues]
  | @gate g p line ih =>
    have hq_pref : d ≠ 0 →
        (∃ k : Fin g, (p.lines k).op = .arith .add ∨ ∃ j, (p.lines k).op = .automorph j) →
          0 < q := fun hd ⟨k, hk⟩ => hq hd ⟨k.castSucc, by
      simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using hk⟩
    have hq_last : d ≠ 0 →
        (line.op = .arith .add ∨ ∃ j, line.op = .automorph j) → 0 < q :=
      fun hd h => hq hd ⟨Fin.last g, by
        simpa only [Program.lines_gate_last, Line.mapWires_op] using h⟩
    have htr_cast : List.ofFn (fun i : Fin n => ctResidues (cts i)) ++
        List.ofFn (fun k : Fin g =>
          ctResidues (p.trace (ctInterpretation P auts rlk autk) cts (.gate k))) =
        List.ofFn (fun i : Fin n =>
          ctResidues (p.trace (ctInterpretation P auts rlk autk) cts (.input i))) ++
        List.ofFn (fun k : Fin g =>
          ctResidues (p.trace (ctInterpretation P auts rlk autk) cts (.gate k))) := rfl
    rw [bfvProgramResidues, bfvEvalTraceResidues, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change bfvEvalTraceResidues d t q _ (bfvProgramResidues p) _ ++
      [bfvEvalGateResidues d t q _ (bfvEvalTraceResidues d t q _ (bfvProgramResidues p) _) _] = _
    rw [ih hq_pref, htr_cast, bfvEvalGateResidues_eq P auts rlk autk line _ hq_last,
      List.append_assoc, List.ofFn_succ', List.concat_eq_append]
    congr 1
    have hpref : (List.ofFn fun k : Fin g =>
        ctResidues (p.trace (ctInterpretation P auts rlk autk) cts (.gate k))) =
        List.ofFn fun k : Fin g =>
          ctResidues ((p.gate line).trace (ctInterpretation P auts rlk autk) cts
            (.gate k.castSucc)) :=
      congrArg List.ofFn <| funext fun k =>
        congrArg ctResidues
          (p.trace_gate_castSucc line (ctInterpretation P auts rlk autk) cts (.gate k)).symm
    have hlast : ctResidues (ctInterpretation P auts rlk autk line.op fun a =>
        p.trace (ctInterpretation P auts rlk autk) cts (line.wires a)) =
        ctResidues ((p.gate line).trace (ctInterpretation P auts rlk autk) cts
          (.gate (Fin.last g))) :=
      congrArg ctResidues (p.trace_gate_last line (ctInterpretation P auts rlk autk) cts).symm
    rw [hpref, hlast]

/-- `bfvEvalCircuitResidues` computes the canonical residue list of `c.eval` under
`BFV.ctInterpretation` whenever `d ≠ 0`, `o ≠ 0`, and `c` contains an addition or automorphism gate
implies `0 < q`. -/
theorem bfvEvalCircuitResidues_eq {d t q m n o : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (rlk : KeySwitchKey d q P.ksLen) (autk : Fin m → KeySwitchKey d q P.ksLen)
    (c : Circuit (circuitSignature d t m) n o) (cts : Fin n → Ciphertext d q)
    (hq : d ≠ 0 → o ≠ 0 →
      (∃ k : Fin c.size,
        (c.program.lines k).op = .arith .add ∨ ∃ j, (c.program.lines k).op = .automorph j) →
          0 < q) :
    bfvEvalCircuitResidues d t q (bfvLeveledEvalKeysResidues P auts rlk autk)
        (bfvCircuitResidues c) (List.ofFn fun i : Fin n => ctResidues (cts i)) =
      List.ofFn fun j : Fin o =>
        ctResidues (c.eval (ctInterpretation P auts rlk autk) cts j) := by
  by_cases ho : o = 0
  · subst ho
    simp [bfvEvalCircuitResidues, bfvCircuitResidues]
  · simp only [bfvEvalCircuitResidues, bfvCircuitResidues, List.map_ofFn]
    rw [bfvEvalTraceResidues_eq P auts rlk autk c.program cts (fun hd h => hq hd ho h)]
    refine congrArg List.ofFn <| funext fun j => ?_
    exact traceList_getD (fun w => ctResidues (c.program.trace (ctInterpretation P auts rlk autk)
      cts w)) (c.outputs j) _

/-- `bfvEvalCircuitDecryptResidues` agrees with `BFV.decrypt` on every output of `c.eval` for all
parameters `d, t, q, m, n, o` (including `q = 0`, `q = 1`, `t = 0`, `t = 1`, `d = 0`, `m = 0`,
`n = 0`, `o = 0`, and `c.size = 0`). -/
theorem bfvEvalCircuitDecryptResidues_eq {d t q m n o : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q P.ksLen) (autk : Fin m → KeySwitchKey d q P.ksLen)
    (c : Circuit (circuitSignature d t m) n o) (cts : Fin n → Ciphertext d q) :
    bfvEvalCircuitDecryptResidues d t q (bfvLeveledEvalKeysResidues P auts rlk autk)
        (bfvCircuitResidues c) (polyResidues s.coeffs)
        (List.ofFn fun i : Fin n => ctResidues (cts i)) =
      List.ofFn fun j : Fin o =>
        polyResidues (decrypt t s (c.eval (ctInterpretation P auts rlk autk) cts j)).coeffs := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [bfvEvalCircuitDecryptResidues, bfvEvalCircuitResidues, bfvCircuitResidues,
      List.map_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    simp only [Function.comp_apply,
      bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1))]
    have h0 := bfvDecryptResidues_eq (t := t) s (c.eval (ctInterpretation P auts rlk autk) cts j)
    rw [bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1))] at h0
    exact h0
  · rw [bfvEvalCircuitDecryptResidues,
      bfvEvalCircuitResidues_eq P auts rlk autk c cts (fun _ _ _ => Nat.pos_of_ne_zero hq0),
      List.map_ofFn]
    exact congrArg List.ofFn <| funext fun j => bfvDecryptResidues_eq s _

/-- End-to-end native evaluate-and-decrypt plaintext recovery chaining `BFV.decrypt_circuit_eval`,
with `t ≠ 0` guarded on `o ≠ 0 → d ≠ 0` and valid keys, input noise bounds, and the per-output
decryption guard guarded on `o ≠ 0 → d ≠ 0 → t ≠ 1`. -/
theorem bfvEvalCircuitDecryptResidues_eq_plain {d t q m n o : ℕ}
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {s : Negacyclic ℤ d}
    {rlk : KeySwitchKey d q P.ksLen} {e_rlk : Fin P.ksLen → Negacyclic ℤ d}
    {autk : Fin m → KeySwitchKey d q P.ksLen} {e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d}
    (hkeys : o ≠ 0 → d ≠ 0 → t ≠ 1 → P.ValidKeys auts s rlk e_rlk autk e_aut)
    {inputs : Fin n → Negacyclic (ZMod t) d} {cts : Fin n → Ciphertext d q} {B : Fin n → ℕ}
    (hin : o ≠ 0 → d ≠ 0 → t ≠ 1 → ∀ idx, ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (cts idx) (plainLift (inputs idx)) v ∧ ∀ i, |v.coeffs i| ≤ B idx)
    (c : Circuit (circuitSignature d t m) n o)
    (ht : o ≠ 0 → d ≠ 0 → t ≠ 0)
    (hdec : o ≠ 0 → d ≠ 0 → t ≠ 1 →
      ∀ j : Fin o, 2 * (t * c.eval (noiseInterpretation P) B j + (q % t) * (t - 1)) < q) :
    bfvEvalCircuitDecryptResidues d t q (bfvLeveledEvalKeysResidues P auts rlk autk)
        (bfvCircuitResidues c) (polyResidues (castPoly (q := q) s).coeffs)
        (List.ofFn fun i : Fin n => ctResidues (cts i)) =
      List.ofFn fun j : Fin o =>
        polyResidues (c.eval (plainInterpretation auts) inputs j).coeffs := by
  by_cases ho : o = 0
  · subst ho
    simp [bfvEvalCircuitDecryptResidues, bfvEvalCircuitResidues, bfvCircuitResidues]
  rw [bfvEvalCircuitDecryptResidues_eq]
  refine congrArg List.ofFn <| funext fun j => ?_
  by_cases hd : d = 0
  · subst hd
    simp [polyResidues]
  by_cases ht1 : t = 1
  · subst ht1
    have : Subsingleton (ZMod 1) := inferInstance
    congr 1
    ext i
    exact Subsingleton.elim _ _
  have : NeZero t := ⟨ht ho hd⟩
  rw [decrypt_circuit_eval P auts (hkeys ho hd ht1) (hin ho hd ht1) c j (hdec ho hd ht1 j)]

/-- End-to-end native encrypt, homomorphic DAG evaluate, and decrypt plaintext recovery chaining
`bfvEncryptResidues_eq` and `bfvEvalCircuitDecryptResidues_eq_plain` (no `[NeZero q]` hypothesis:
`hdec` implies `0 < q` whenever `o ≠ 0 ∧ d ≠ 0 ∧ t ≠ 1`; key validity, noise bounds, and `hdec`
are guarded on `o ≠ 0 → d ≠ 0 → t ≠ 1`). -/
theorem bfvEncryptEvalDecryptCircuitResidues_eq_plain {d t q m n o : ℕ}
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {s : Negacyclic ℤ d}
    {rlk : KeySwitchKey d q P.ksLen} {e_rlk : Fin P.ksLen → Negacyclic ℤ d}
    {autk : Fin m → KeySwitchKey d q P.ksLen} {e_aut : Fin m → Fin P.ksLen → Negacyclic ℤ d}
    (hkeys : o ≠ 0 → d ≠ 0 → t ≠ 1 → P.ValidKeys auts s rlk e_rlk autk e_aut)
    (a_in : Fin n → Negacyclic (ZMod q) d) (v_in : Fin n → Negacyclic ℤ d)
    (inputs : Fin n → Negacyclic (ZMod t) d) (B : Fin n → ℕ)
    (hv : o ≠ 0 → d ≠ 0 → t ≠ 1 → ∀ idx i, |(v_in idx).coeffs i| ≤ B idx)
    (c : Circuit (circuitSignature d t m) n o)
    (ht : o ≠ 0 → d ≠ 0 → t ≠ 0)
    (hdec : o ≠ 0 → d ≠ 0 → t ≠ 1 →
      ∀ j : Fin o, 2 * (t * c.eval (noiseInterpretation P) B j + (q % t) * (t - 1)) < q) :
    bfvEncryptEvalDecryptCircuitResidues d t q (bfvLeveledEvalKeysResidues P auts rlk autk)
        (bfvCircuitResidues c) (polyResidues (castPoly (q := q) s).coeffs)
        (List.ofFn fun i : Fin n => polyResidues (a_in i).coeffs)
        (List.ofFn fun i : Fin n => List.ofFn (v_in i).coeffs)
        (List.ofFn fun i : Fin n => polyResidues (inputs i).coeffs) =
      List.ofFn fun j : Fin o =>
        polyResidues (c.eval (plainInterpretation auts) inputs j).coeffs := by
  by_cases ho : o = 0
  · subst ho
    simp [bfvEncryptEvalDecryptCircuitResidues, bfvEvalCircuitDecryptResidues,
      bfvEvalCircuitResidues, bfvCircuitResidues]
  by_cases hd : d = 0
  · subst hd
    refine List.ext_getElem (by simp [bfvEncryptEvalDecryptCircuitResidues,
      bfvEvalCircuitDecryptResidues, bfvEvalCircuitResidues, bfvCircuitResidues])
      fun _ _ _ => by simp [bfvEncryptEvalDecryptCircuitResidues, bfvEvalCircuitDecryptResidues,
        bfvDecryptResidues, subResidues, padResidues, polyResidues]
  by_cases ht1 : t = 1
  · subst ht1
    refine List.ext_getElem (by simp [bfvEncryptEvalDecryptCircuitResidues,
      bfvEvalCircuitDecryptResidues, bfvEvalCircuitResidues, bfvCircuitResidues]) fun j _ _ => ?_
    simp only [bfvEncryptEvalDecryptCircuitResidues, bfvEvalCircuitDecryptResidues,
      List.getElem_map, List.getElem_ofFn,
      bfvDecryptResidues_eq_replicate_zero (Or.inr le_rfl)]
    exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim (α := ZMod 1) _ 0]
  have : NeZero q := ⟨by
    have := hdec ho hd ht1 ⟨0, Nat.pos_of_ne_zero ho⟩
    omega⟩
  have hcts : (((List.ofFn fun i : Fin n => polyResidues (a_in i).coeffs).zip
        (List.ofFn fun i : Fin n => List.ofFn (v_in i).coeffs)).zip
        (List.ofFn fun i : Fin n => polyResidues (inputs i).coeffs)).map
        (fun ((a, v), msg) =>
          bfvEncryptResidues d t q (polyResidues (castPoly (q := q) s).coeffs) a v msg) =
      List.ofFn fun i : Fin n =>
        ctResidues (encrypt t (castPoly (q := q) s) (a_in i) (v_in i) (inputs i)) :=
    List.ext_getElem (by simp) fun i _ hi₂ => by
      have hin : i < n := by simpa using hi₂
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      exact bfvEncryptResidues_eq (castPoly (q := q) s) (a_in ⟨i, hin⟩)
        (v_in ⟨i, hin⟩) (inputs ⟨i, hin⟩)
  rw [bfvEncryptEvalDecryptCircuitResidues, hcts]
  exact bfvEvalCircuitDecryptResidues_eq_plain P auts hkeys
    (fun ho' hd' ht1' idx => ⟨v_in idx, phase_encrypt t _ (a_in idx) (v_in idx) (inputs idx),
      hv ho' hd' ht1' idx⟩)
    c ht hdec

/-! ### 5. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem computableInPolyTime_traceGetD {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {tr : α → List (List ℕ × List ℕ)} {w : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (htr : ComputableInPolyTime tr enc (encList encCtResidues))
    (hw : ComputableInPolyTime w enc encNat) :
    ComputableInPolyTime
      (fun x => (tr x).getD (w x) (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues := by
  have heq : (fun x => (tr x).getD (w x) (List.replicate (d x) 0, List.replicate (d x) 0)) =
      fun x => if w x < (tr x).length then (tr x).getD (w x) ([], [])
        else (List.replicate (d x) 0, List.replicate (d x) 0) := funext fun x => by
    by_cases hlt : w x < (tr x).length
    · rw [ite_eq_left hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
      simp
    · rw [ite_eq_right hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
  have hget : ComputableInPolyTime (fun x => (tr x).getD (w x) ([], [])) enc encCtResidues :=
    ComputableInPolyTime.listGetD_binary ([], []) htr hw
  rw [heq]
  realize_ppt

/-- `bfvEvalGateResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `keys`, `trace`, and `gate`. -/
@[fun_prop]
theorem computableInPolyTime_bfvEvalGateResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {keys : α → BFVLeveledEvalKeysResidues}
    {tr : α → List (List ℕ × List ℕ)} {gate : α → BFVGateResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBFVLeveledEvalKeysResidues)
    (htr : ComputableInPolyTime tr enc (encList encCtResidues))
    (hgate : ComputableInPolyTime gate enc encBFVGateResidues) :
    ComputableInPolyTime (fun x => bfvEvalGateResidues (d x) (t x) (q x) (keys x) (tr x) (gate x))
      enc encCtResidues := by
  have _ := computableInPolyTime_traceGetD hd htr (by realize_ppt :
    ComputableInPolyTime (fun x => (gate x).w1) enc encNat)
  have _ := computableInPolyTime_traceGetD hd htr (by realize_ppt :
    ComputableInPolyTime (fun x => (gate x).w2) enc encNat)
  have _ : ComputableInPolyTime (fun x => (keys x).auts.getD (gate x).autIdx 1) enc encNat :=
    ComputableInPolyTime.listGetD_binary 1 (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime (fun x => (keys x).autk.getD (gate x).autIdx [])
      enc encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)
  realize_ppt [bfvEvalGateResidues]

private theorem bfvGate_bounds {d t q : ℕ} (keys : BFVLeveledEvalKeysResidues)
    (tr : List (List ℕ × List ℕ)) (gate : BFVGateResidues) {L : ℕ} (hd : d ≤ L)
    (htr : ∀ c ∈ tr, c.1.length ≤ L ∧ c.2.length ≤ L) :
    let out := bfvEvalGateResidues d t q keys tr gate
    out.1.length ≤ L ∧ out.2.length ≤ L ∧ ∀ r ∈ out.1 ++ out.2, r ≤ q := by
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨by simp [bfvEvalGateResidues, hd], by simp [bfvEvalGateResidues, hd], fun _ hr =>
      (by simpa [bfvEvalGateResidues] using hr : ¬d = 0 ∧ _ = 0).2.le⟩
  have hp {m : ℕ} (hm : m ≤ L) {o : List ℕ × List ℕ}
      (hb : o.1.length ≤ m ∧ o.2.length ≤ m ∧ (∀ r ∈ o.1, r < q) ∧ ∀ r ∈ o.2, r < q) :
      o.1.length ≤ L ∧ o.2.length ≤ L ∧ ∀ r ∈ o.1 ++ o.2, r ≤ q :=
    let ⟨h1, h2, r1, r2⟩ := hb
    ⟨h1.trans hm, h2.trans hm, fun r hr => ((List.mem_append.mp hr).elim (r1 r) (r2 r)).le⟩
  simp only [bfvEvalGateResidues, hq0, ↓reduceIte]
  split_ifs
  · exact hp le_rfl (ctAddResidues_bounds L q (fun _ => hq0) _ _ (by
      rw [List.getD_eq_getElem?_getD]
      exact match h : tr[gate.w1]? with
        | none => by simp [hd] | some c => htr c (List.mem_of_getElem? h)))
  · exact hp hd (relinResidues_bounds d q keys.b keys.ksLen (fun _ => hq0) keys.rlk _)
  · exact hp hd ⟨by simp [bfvTrivialCtResidues], by simp [bfvTrivialCtResidues],
      fun _ hr => List.eq_of_mem_replicate hr ▸ Nat.pos_of_ne_zero hq0, fun _ hr =>
      (List.mem_map.mp hr).elim fun _ ⟨_, e⟩ => e ▸ (Int.toNat_lt
        (Int.emod_nonneg _ (by positivity))).mpr (Int.emod_lt_of_pos _ (by positivity))⟩
  · exact hp hd (automorphKeySwitchResidues_bounds d q keys.b keys.ksLen _ (fun _ => hq0) _ _)

/-- `bfvEvalTraceResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, `keys`, `gates`, and `inCts`. -/
@[fun_prop]
theorem computableInPolyTime_bfvEvalTraceResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {keys : α → BFVLeveledEvalKeysResidues}
    {gates : α → List BFVGateResidues} {inCts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBFVLeveledEvalKeysResidues)
    (hgates : ComputableInPolyTime gates enc (encList encBFVGateResidues))
    (hin : ComputableInPolyTime inCts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bfvEvalTraceResidues (d x) (t x) (q x) (keys x) (gates x) (inCts x))
      enc (encList encCtResidues) := by
  let L (x : α) := d x + (encList encCtResidues (inCts x)).length
  let C (x : α) := (encNat (q x)).length + (encList encCtResidues (inCts x)).length
  exact (ComputableInPolyTime.foldlWith_spec (encIn := enc) (encA := encBFVGateResidues)
    (encB := encList encCtResidues) (par := fun x => ((d x, t x), (q x, keys x)))
    (encP := encProd (encProd encUnary encNat) (encProd encNat encBFVLeveledEvalKeysResidues))
    (list := gates) (init := inCts) (by realize_ppt) hgates hin
    (step := fun p tr gate => tr ++ [bfvEvalGateResidues p.1.1 p.1.2 p.2.1 p.2.2 tr gate])
    (by realize_ppt)
    (fun x pre tr => tr.length ≤ (inCts x).length + pre.length ∧
      ∀ c ∈ tr, c.1.length ≤ L x ∧ c.2.length ≤ L x ∧ ∀ r ∈ c.1 ++ c.2, (encNat r).length ≤ C x)
    (fun x => ⟨by simp, fun c hc => by
      have hce := length_le_encList_of_mem encCtResidues hc
      have h1 := (by enc_len [encCtResidues] : (encList encNat c.1).length ≤ _).trans hce
      have h2 := (by enc_len [encCtResidues] : (encList encNat c.2).length ≤ _).trans hce
      exact ⟨((length_le_length_encList encNat _).trans h1).trans (Nat.le_add_left _ _),
        ((length_le_length_encList encNat _).trans h2).trans (Nat.le_add_left _ _), fun _ hr =>
        ((List.mem_append.mp hr).elim (fun h => (length_le_encList_of_mem encNat h).trans h1)
          (fun h => (length_le_encList_of_mem encNat h).trans h2)).trans (Nat.le_add_left _ _)⟩⟩)
    (fun x _ tr gate _ ⟨hlen, hbd⟩ =>
      ⟨by simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using
          Nat.add_le_add_right hlen 1, fun c hc => (List.mem_append.mp hc).elim (hbd c) fun h =>
        let ⟨h1, h2, hr⟩ := List.mem_singleton.mp h ▸ bfvGate_bounds (keys x) tr gate
          (Nat.le_add_right _ _) fun u hu => ⟨(hbd u hu).1, (hbd u hu).2.1⟩
        ⟨h1, h2, fun r hrm => (length_encNat_mono (hr r hrm)).trans (Nat.le_add_right _ _)⟩⟩)
    (by growth_poly [hd.polyBounded_length.mono (fun x => by simp [encUnary_apply] : ∀ x, d x ≤ _),
      hq.polyBounded_length, hin.polyBounded_length, L, C,
      hin.polyBounded_length.mono (fun x => length_le_length_encList _ (inCts x)),
      hgates.polyBounded_length.mono (fun x => length_le_length_encList _ (gates x))] :
      PolyBounded (fun x => (enc x).length) fun x =>
        ((inCts x).length + (gates x).length) * (2 * (3 * (L x * (2 * C x + 1)) + 1) + 1))
    (fun x _ _ hpre ⟨hlen, hbd⟩ => length_encList_le_mul encCtResidues
      (hlen.trans (Nat.add_le_add_left hpre.length_le _)) fun c hc => by
        have ⟨h1l, h2l, hrb⟩ := hbd c hc
        have h1 := length_encList_le_mul encNat h1l fun r hr => hrb r (List.mem_append_left _ hr)
        have h2 := length_encList_le_mul encNat h2l fun r hr => hrb r (List.mem_append_right _ hr)
        enc_len [encCtResidues])).1

/-- `bfvEvalCircuitResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `keys`, `circ`, and `inCts`. -/
@[fun_prop]
theorem computableInPolyTime_bfvEvalCircuitResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {keys : α → BFVLeveledEvalKeysResidues}
    {circ : α → BFVCircuitResidues} {inCts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBFVLeveledEvalKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encBFVCircuitResidues)
    (hin : ComputableInPolyTime inCts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bfvEvalCircuitResidues (d x) (t x) (q x) (keys x) (circ x) (inCts x))
      enc (encList encCtResidues) := by
  let encCtx := encProd encUnary (encList encCtResidues)
  have htr : ComputableInPolyTime
      (fun x => bfvEvalTraceResidues (d x) (t x) (q x) (keys x) (circ x).gates (inCts x))
      enc (encList encCtResidues) := by realize_ppt
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ × List ℕ)) × ℕ =>
        p.1.2.getD p.2 (List.replicate p.1.1 0, List.replicate p.1.1 0))
      (encProd encCtx encNat) encCtResidues :=
    computableInPolyTime_traceGetD (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (ComputableInPolyTime.mapWith hstep (hd.prod htr) (by realize_ppt :
    ComputableInPolyTime (fun x => (circ x).outputs) enc (encList encNat)))

/-- `bfvEvalCircuitDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `keys`, `circ`, `s`, and `inCts`. -/
@[fun_prop]
theorem computableInPolyTime_bfvEvalCircuitDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {keys : α → BFVLeveledEvalKeysResidues}
    {circ : α → BFVCircuitResidues} {s : α → List ℕ} {inCts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBFVLeveledEvalKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encBFVCircuitResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hin : ComputableInPolyTime inCts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => bfvEvalCircuitDecryptResidues (d x) (t x) (q x) (keys x) (circ x) (s x) (inCts x))
      enc (encList (encList encNat)) := by
  let encCtx := encProd (encProd encUnary encNat) (encProd encNat (encList encNat))
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        bfvDecryptResidues p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encCtx encCtResidues) (encList encNat) := by realize_ppt
  exact ComputableInPolyTime.mapWith hstep ((hd.prod ht).prod (hq.prod hs))
    (by realize_ppt : ComputableInPolyTime
      (fun x => bfvEvalCircuitResidues (d x) (t x) (q x) (keys x) (circ x) (inCts x))
      enc (encList encCtResidues))

/-- `bfvEncryptEvalDecryptCircuitResidues` is computable in uniform polynomial time with unary `d`
and binary `t`, `q`, `keys`, `circ`, `s`, `inMasks`, `inErrs`, and `inMsgs`. -/
@[fun_prop]
theorem computableInPolyTime_bfvEncryptEvalDecryptCircuitResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {keys : α → BFVLeveledEvalKeysResidues}
    {circ : α → BFVCircuitResidues} {s : α → List ℕ}
    {inMasks : α → List (List ℕ)} {inErrs : α → List (List ℤ)} {inMsgs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBFVLeveledEvalKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encBFVCircuitResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime inMasks enc (encList (encList encNat)))
    (hv : ComputableInPolyTime inErrs enc (encList (encList encIntBin)))
    (hm : ComputableInPolyTime inMsgs enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => bfvEncryptEvalDecryptCircuitResidues (d x) (t x) (q x) (keys x) (circ x) (s x)
        (inMasks x) (inErrs x) (inMsgs x))
      enc (encList (encList encNat)) := by
  let encCtx := encProd (encProd encUnary encNat) (encProd encNat (encList encNat))
  let encRow := encProd (encProd (encList encNat) (encList encIntBin)) (encList encNat)
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List ℕ)) × ((List ℕ × List ℤ) × List ℕ) =>
        bfvEncryptResidues p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
      (encProd encCtx encRow) encCtResidues := by realize_ppt
  have hcts : ComputableInPolyTime
      (fun x => (((inMasks x).zip (inErrs x)).zip (inMsgs x)).map
        fun ((a, v), msg) => bfvEncryptResidues (d x) (t x) (q x) (s x) a v msg)
      enc (encList encCtResidues) :=
    ComputableInPolyTime.mapWith hstep ((hd.prod ht).prod (hq.prod hs)) (by realize_ppt)
  exact computableInPolyTime_bfvEvalCircuitDecryptResidues hd ht hq hkeys hcirc hs hcts

end Cslib.Crypto.RLWE.BFV
