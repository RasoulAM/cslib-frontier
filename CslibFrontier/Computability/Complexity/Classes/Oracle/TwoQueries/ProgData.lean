/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.TabCert
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ConfigChain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime

/-!
# The checking program of the win-win lemma

[Fortnow2026, Section 5.3]. The checking program `P` of the win-win lemma is a polynomial-time
function of its data. The data are the clock marker `s`, the program `e` itself, the input `x`, the
numbers `h` and `ℓ`, the number `i` of a step of the computation in binary, the code `c` of the
`i`th configuration, and the free part `π`. The program `e` is part of the data, so that no fixed
point theorem is needed: the program only builds the tableau of the program it is given, and the
runs that are searched for use the code of the machine of `P` itself.

For `i = 0` the program checks that `c` is the code of the first configuration. For `i > 0` it
parses the free part as the code `c'` of the previous configuration, the number `i - 1`, a
certificate of a circuit, and the witness of a proof in the proof system `E`, and checks that `c'`
has an edge to `c` and that the verifier of the proof system accepts the request that says that the
circuit of the certificate has no satisfying assignment, for the tableau of `P` itself on the
previous data.

This is the checker of this development, adapted from the one of the paper in six ways.
The paper fixes the length of the free part `π` from `h` and `n` and rejects malformed data before
it branches. Here `Pfun` takes typed data `PIn`: for `i = 0` it accepts every free part when the
other fields describe the first configuration, and for `i > 0` it builds the tableau of the previous
step for a free part of the length of the supplied one. The fixed length of the free part is
imposed by the later layer, whose statements are about free parts of one given length.
The clock guard `|s| = ℓ / 16` checks the encoding of the chosen clock marker; it does not enforce
the paper's `log₂ L ≤ h` (with `ℓ = log₂ L`), which holds on the intended inputs of the later layer
(there `ℓ < h`). The tableau of `PDat.tabArg` has `2 ^ (ℓ / 4)` steps, where Section 5.2 takes
`T = 2 ^ ⌊ℓ / 3⌋`. The certificate is that of a circuit with the gate budget `h + 2`, where the
paper bounds the number of gates by `g = ⌊h ^ (1 / 4)⌋`. The verifier of the proof system takes
`p_E(|request|)` bits from the slot of the witness, since the requests are padded to at least `h`
bits. And the program checks that the request is accepted by the verifier of the supplied `E`,
that is, that it lies in `E`; that it is unsatisfiable is the soundness premise on `E` of the later
layer.

## Main definitions

* `Cslib.Complexity.TwoQueries.PIngr`: the fixed ingredients of `P`.
* `Cslib.Complexity.TwoQueries.Pfun`: the checking program.

## Main results

* `Cslib.Complexity.TwoQueries.Pfun_polyTime`: `P` is computable in polynomial time.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.BitString (binaryValue)

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- **The fixed ingredients of the checking program**: the decoder of the tableau, the
configuration chain of the problem, the verifier of the proof system, and the requests. -/
structure PIngr (E A : Set Str) where
  /-- The decoder of the tableau of the checking program. -/
  K : TabData
  /-- The configuration chain of the problem. -/
  C : ConfigChain A
  /-- The length of the witnesses of the proof system. -/
  pE : Polynomial ℕ
  /-- The verifier of the proof system. -/
  VE : Str × Str → Bool
  VE_pt : ComputableInPolyTime VE (encProd encBits encBits) encBool
  VE_iff : ∀ a, a ∈ E ↔ ∃ w : Str, w.length = pE.eval a.length ∧ VE (a, w) = true
  /-- The requests. -/
  req : ReqArg → Str
  req_pt : ComputableInPolyTime req reqEnc encBits
  req_len : ∀ a cert s h, h ≤ (req ⟨a, cert, s, h⟩).length
  req_iff : ∀ a cert s h, req ⟨a, cert, s, h⟩ ∈ 𝒮 ↔
    (⟨K.q a, SuccinctVerifier.certificateCircuit (K.Dec a) s cert⟩ :
      Σ n, Circuit signature n 1) ∈ CircuitSAT

/-- The fixed part of the data of the checking program: the program, the input, `h`, `ℓ`, the
number of the step in binary with the most significant bit first, and the code of the
configuration. -/
structure PDat where
  /-- The program. -/
  prog : Str
  /-- The input of the problem. -/
  input : Str
  /-- The number `h`. -/
  h : ℕ
  /-- The number `ℓ`. -/
  ℓ : ℕ
  /-- The number of the step in binary, most significant bit first. -/
  step : Str
  /-- The code of the configuration. -/
  conf : Str

/-- The encoding of the fixed part of the data. -/
enc_structure pdEnc : PDat where
  prog : encBits, input : encBits, h : encUnary, ℓ : encUnary, step : encBits, conf : encBits

/-- The data of the checking program: the clock marker, the fixed part and the free part. -/
structure PIn where
  /-- The clock marker. -/
  clock : Str
  /-- The fixed part of the data. -/
  dat : PDat
  /-- The free part of the data. -/
  free : Str

/-- The encoding of the data of the checking program. -/
enc_structure pinEnc : PIn where
  clock : encBits, dat : pdEnc, free : encBits

/-- The fixed part of the input of the machine of the tableau, after the clock marker. -/
def vOf (d : PDat) : Str := Cslib.Encoding.delimit (pdEnc d)

/-- The argument of the tableau for the clock marker `s` and the fixed part `d` of the data of
the checking program, with a free part of length `m`. -/
def PDat.tabArg (d : PDat) (s : Str) (m : ℕ) : TabArg := ⟨d.prog, s, vOf d, m, d.ℓ / 4⟩

variable {E A : Set Str} (I : PIngr E A)

/-- The number of bits of a label of the decoder, for `ℓ`. -/
def PIngr.rr (ℓ : ℕ) : ℕ := I.K.S + 2 * (ℓ / 4) + 5

/-- The length of the certificate of a circuit with the gate budget `h + 2`. -/
def PIngr.certLen (h ℓ : ℕ) : ℕ := certLength (I.rr ℓ) (h + 2)

/-- The code of the previous configuration in the free part. -/
def pCm (w : ℕ) (π : Str) : Str := π.take w

/-- The number of the previous step in the free part. -/
def pIbp (w : ℕ) (π : Str) : Str := (π.drop w).take (w + 1)

/-- The certificate in the free part. -/
def pCert (w cl : ℕ) (π : Str) : Str := (π.drop (w + (w + 1))).take cl

/-- The slot of the witness of the proof in the free part. -/
def pSlot (w cl : ℕ) (π : Str) : Str := π.drop (w + (w + 1) + cl)

/-- The width of the codes of the configurations. -/
def PIngr.wd (p : PIn) : ℕ := I.C.width p.dat.input

/-- The code of the previous configuration in the free part of the data. -/
def PIngr.cmP (p : PIn) : Str := pCm (I.wd p) p.free

/-- The number of the previous step in the free part of the data. -/
def PIngr.ibpP (p : PIn) : Str := pIbp (I.wd p) p.free

/-- The slot of the witness of the proof in the free part of the data. -/
def PIngr.slotP (p : PIn) : Str :=
  pSlot (I.wd p) (I.certLen p.dat.h p.dat.ℓ) p.free

/-- The request of the step: the circuit of the certificate has no satisfying clause number, for
the tableau of the program on the previous data, with the free part of the length of the present
one. -/
def PIngr.stepReq (p : PIn) : Str :=
  I.req ⟨PDat.tabArg ⟨p.dat.prog, p.dat.input, p.dat.h, p.dat.ℓ, I.ibpP p, I.cmP p⟩ p.clock
      p.free.length, pCert (I.wd p) (I.certLen p.dat.h p.dat.ℓ) p.free, p.dat.h + 2, p.dat.h⟩

/-- The edge from the previous configuration. -/
def PIngr.stepEdge (p : PIn) : Bool :=
  I.C.edge (p.dat.input, I.cmP p, p.dat.conf) &&
  decide (binaryValue p.dat.step = binaryValue (I.ibpP p) + 1) &&
  decide ((I.ibpP p).length = I.wd p + 1)

/-- The proof of the request in the proof system. -/
def PIngr.stepVer (p : PIn) : Bool :=
  decide (I.pE.eval (I.stepReq p).length ≤ (I.slotP p).length) &&
  I.VE (I.stepReq p, (I.slotP p).take (I.pE.eval (I.stepReq p).length))

/-- The check of a step `i > 0`. -/
def PIngr.stepOk (p : PIn) : Bool := I.stepEdge p && I.stepVer p

/-- **The checking program** [Fortnow2026, Section 5.3], as adapted in this development (see the
module documentation for the differences from the paper). -/
def Pfun (p : PIn) : Bool :=
  decide (p.clock.length = p.dat.ℓ / 16) &&
  decide (p.dat.step.length = I.wd p + 1) &&
  decide (p.dat.conf.length = I.wd p) &&
  decide (binaryValue p.dat.step ≤ 2 ^ I.wd p) &&
  (if binaryValue p.dat.step = 0 then decide (p.dat.conf = I.C.start p.dat.input)
    else I.stepOk p)

/-- The fixed part `vOf d` of the input of the tableau machine is computed in polynomial time. -/
theorem vOf_pt : ComputableInPolyTime vOf pdEnc encBits := by
  have h1 : ComputableInPolyTime (fun d : PDat => pdEnc d) pdEnc encBits := .of_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun w : List Bool => Cslib.Encoding.delimit w) encBits encBits :=
    ComputableInPolyTime.delimit
  exact h2.comp h1

/-- The length `I.certLen h ℓ` of the certificates is computed in polynomial time from `h` and
`ℓ` in unary. -/
theorem certLen_pt : ComputableInPolyTime (fun p : ℕ × ℕ => I.certLen p.1 p.2)
    (encProd encUnary encUnary) encUnary := by
  unfold PIngr.certLen PIngr.rr certLength
  polytime

private theorem wd_pt : ComputableInPolyTime I.wd pinEnc encUnary := by
  have := I.C.width_polyTime
  unfold PIngr.wd
  polytime

private theorem cmP_pt : ComputableInPolyTime I.cmP pinEnc encBits := by
  have := wd_pt I
  unfold PIngr.cmP pCm
  polytime

private theorem ibpP_pt : ComputableInPolyTime I.ibpP pinEnc encBits := by
  have := wd_pt I
  unfold PIngr.ibpP pIbp
  polytime

private theorem slotP_pt : ComputableInPolyTime I.slotP pinEnc encBits := by
  have := wd_pt I
  have := certLen_pt I
  unfold PIngr.slotP pSlot
  polytime

private theorem stepReq_pt : ComputableInPolyTime I.stepReq pinEnc encBits := by
  have := I.req_pt
  have := vOf_pt
  have := cmP_pt I
  have := ibpP_pt I
  have := wd_pt I
  have := certLen_pt I
  unfold PIngr.stepReq PDat.tabArg pCert
  polytime

private theorem stepEdge_pt : ComputableInPolyTime I.stepEdge pinEnc encBool := by
  have := I.C.edge_polyTime
  have := ComputableInPolyTime.bitsBinaryValue
  have := wd_pt I
  have := cmP_pt I
  have := ibpP_pt I
  unfold PIngr.stepEdge
  polytime

private theorem stepVer_pt : ComputableInPolyTime I.stepVer pinEnc encBool := by
  have := I.VE_pt
  have := stepReq_pt I
  have := slotP_pt I
  unfold PIngr.stepVer
  polytime

private theorem stepOk_pt : ComputableInPolyTime I.stepOk pinEnc encBool := by
  have := stepEdge_pt I
  have := stepVer_pt I
  unfold PIngr.stepOk
  polytime

/-- **The checking program is computable in polynomial time.** -/
theorem Pfun_polyTime : ComputableInPolyTime (Pfun I) pinEnc encBool := by
  have := I.C.start_polyTime
  have := ComputableInPolyTime.bitsBinaryValue
  have := wd_pt I
  have := stepOk_pt I
  unfold Pfun
  polytime

end Cslib.Complexity.TwoQueries
