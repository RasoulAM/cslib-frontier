/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgRun
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWinCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime

/-!
# The accepting runs, as strings

[Fortnow2026, Section 5.4]. An accepting run of the checking program on the input
`u = dataStr x h ℓ` is a string `y` made of the complement of the number of the step in binary, the
code of the configuration, the free part of the data, the table of the tableau and a filler. This
file defines the relations and functions of `Cslib.Complexity.TwoQueries.WinWinCore` on these
strings and shows that they are computable in polynomial time.

## Main definitions

* `Cslib.Complexity.TwoQueries.WCtx`: the fixed ingredients of the runs.
* `Cslib.Complexity.TwoQueries.WCtx.accFn`: the check of an accepting run.
* `Cslib.Complexity.TwoQueries.WCtx.circFn`: the check of a certificate of a small circuit.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.BitString (binaryValue)

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

variable {E A : Set Str}

/-- The decoder of the input `dataStr x h ℓ`. -/
def dataDecoder : Decoder (encProd encBits (encProd encUnary encUnary)) :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.unary)

/-- The decoder of the strings `pairStr u y`. -/
def pairDecoder : Decoder (encProd encBits encBits) := Decoder.pair Decoder.bits Decoder.bits

private theorem dataDecoder_dataStr (x : Str) (h ℓ : ℕ) :
    dataDecoder.decode (dataStr x h ℓ) = (x, h, ℓ) :=
  dataDecoder.decode_enc _

theorem pairDecoder_pairStr (u y : Str) : pairDecoder.decode (pairStr u y) = (u, y) :=
  pairDecoder.decode_enc _

/-- The input of the problem in an input string. -/
def xu (u : Str) : Str := (dataDecoder.decode u).1

/-- The number `h` in an input string. -/
def hu (u : Str) : ℕ :=
  match dataDecoder.decode u with
  | (_, h, _) => h

/-- The number `ℓ` in an input string. -/
def lu (u : Str) : ℕ :=
  match dataDecoder.decode u with
  | (_, _, ℓ) => ℓ

/-- The clock marker of the data of the checking program, for an input string. -/
def s0u (u : Str) : Str := List.replicate (lu u / 16) false

theorem xu_dataStr (x : Str) (h ℓ : ℕ) : xu (dataStr x h ℓ) = x := by
  simp [xu, dataDecoder_dataStr]

theorem hu_dataStr (x : Str) (h ℓ : ℕ) : hu (dataStr x h ℓ) = h := by
  simp [hu, dataDecoder_dataStr]

theorem lu_dataStr (x : Str) (h ℓ : ℕ) : lu (dataStr x h ℓ) = ℓ := by
  simp [lu, dataDecoder_dataStr]

private theorem xu_pt : ComputableInPolyTime xu encBits encBits := by
  have := dataDecoder.computableInPolyTime
  unfold xu dataDecoder at *
  polytime

private theorem hu_pt : ComputableInPolyTime hu encBits encUnary := by
  have := dataDecoder.computableInPolyTime
  unfold hu dataDecoder at *
  polytime

private theorem lu_pt : ComputableInPolyTime lu encBits encUnary := by
  have := dataDecoder.computableInPolyTime
  unfold lu dataDecoder at *
  polytime

private theorem s0u_pt : ComputableInPolyTime s0u encBits encBits := by
  have := lu_pt
  unfold s0u
  polytime

/-- The number of bits of the table in a run, capped by the length of the run. -/
def zCnt (q : Str × Str) : ℕ := min q.2.length (2 ^ lu q.1)

private theorem zCnt_pt : ComputableInPolyTime zCnt (encProd encBits encBits) encUnary := by
  have := lu_pt
  have := binary_min_unary
  have := binary_two_pow
  unfold zCnt
  polytime

/-- **The fixed ingredients of the accepting runs**: the ingredients of the checking program, its
machine, the exponent of the length of the free part, the power `d` of the lemma, and the lengths
of the runs and of the circuits. -/
structure WCtx (E A : Set Str) where
  /-- The ingredients of the checking program. -/
  I : PIngr E A
  /-- The machine of the checking program. -/
  P : ProgCode I
  /-- The exponent of the length of the free part. -/
  μ : ℕ
  /-- The power of the lemma. -/
  d : ℕ
  /-- The length of the accepting runs. -/
  aLen : Polynomial ℕ
  /-- The length of the certificates of the circuits. -/
  cLen : Polynomial ℕ

namespace WCtx

variable (Z : WCtx E A)

/-- The width of the codes of the configurations, for an input string. -/
def wu (u : Str) : ℕ := Z.I.C.width (xu u)

/-- The length of the free part, for an input string. -/
def mu (u : Str) : ℕ := hu u ^ Z.μ

/-- The number of the step in a run: the complement of the first bits. -/
def yIb (q : Str × Str) : Str := (q.2.take (Z.wu q.1 + 1)).map not

/-- The code of the configuration in a run. -/
def yCd (q : Str × Str) : Str := (q.2.drop (Z.wu q.1 + 1)).take (Z.wu q.1)

/-- The free part of the data in a run. -/
def yPi (q : Str × Str) : Str := (q.2.drop (2 * Z.wu q.1 + 1)).take (Z.mu q.1)

/-- The table of the tableau in a run. -/
def yZ (q : Str × Str) : Str := (q.2.drop (2 * Z.wu q.1 + 1 + Z.mu q.1)).take (zCnt q)

/-- The argument of the tableau of a run. -/
def targ (q : Str × Str) : TabArg :=
  PDat.tabArg ⟨Z.P.e, xu q.1, hu q.1, lu q.1, Z.yIb q, Z.yCd q⟩ (s0u q.1) (Z.mu q.1)

/-- The data of the checking program in a run. -/
def datum (q : Str × Str) : PIn :=
  ⟨s0u q.1, ⟨Z.P.e, xu q.1, hu q.1, lu q.1, Z.yIb q, Z.yCd q⟩, Z.yPi q⟩

private theorem wu_pt :
    ComputableInPolyTime (fun q : Str × Str => Z.wu q.1) (encProd encBits encBits) encUnary := by
  have := Z.I.C.width_polyTime
  have := xu_pt
  unfold wu
  polytime

private theorem mu_pt :
    ComputableInPolyTime (fun q : Str × Str => Z.mu q.1) (encProd encBits encBits) encUnary := by
  have := hu_pt
  unfold mu
  polytime

private theorem yIb_pt : ComputableInPolyTime Z.yIb (encProd encBits encBits) encBits := by
  have := Z.wu_pt
  unfold yIb
  polytime

private theorem yCd_pt : ComputableInPolyTime Z.yCd (encProd encBits encBits) encBits := by
  have := Z.wu_pt
  unfold yCd
  polytime

private theorem yPi_pt : ComputableInPolyTime Z.yPi (encProd encBits encBits) encBits := by
  have := Z.wu_pt
  have := Z.mu_pt
  unfold yPi
  polytime

private theorem yZ_pt : ComputableInPolyTime Z.yZ (encProd encBits encBits) encBits := by
  have := Z.wu_pt
  have := Z.mu_pt
  have := zCnt_pt
  unfold yZ
  polytime

private theorem targ_pt : ComputableInPolyTime Z.targ (encProd encBits encBits) tabEnc := by
  have := Z.yIb_pt
  have := Z.yCd_pt
  have := Z.mu_pt
  have := xu_pt
  have := hu_pt
  have := lu_pt
  have := s0u_pt
  have := vOf_pt
  unfold targ PDat.tabArg
  polytime

private theorem datum_pt : ComputableInPolyTime Z.datum (encProd encBits encBits) pinEnc := by
  have := Z.yIb_pt
  have := Z.yCd_pt
  have := Z.yPi_pt
  have := xu_pt
  have := hu_pt
  have := lu_pt
  have := s0u_pt
  unfold datum
  polytime

/-- The check of an accepting run. -/
def accFn (q : Str × Str) : Bool :=
  decide (q.2.length = Z.aLen.eval q.1.length) &&
  decide (2 ^ lu q.1 ≤ q.2.length - (2 * Z.wu q.1 + 1 + Z.mu q.1)) &&
  Pfun Z.I (Z.datum q) && tabZOk Z.I.K ⟨Z.targ q, lu q.1, Z.yZ q⟩

theorem accFn_pt : ComputableInPolyTime Z.accFn (encProd encBits encBits) encBool := by
  have := Z.wu_pt
  have := Z.mu_pt
  have := lu_pt
  have := Z.yZ_pt
  have := Z.targ_pt
  have := Pfun_polyTime Z.I
  have := Z.datum_pt
  have := computableInPolyTime_tabZOk Z.I.K
  have := binary_two_pow
  unfold accFn
  have hz : ComputableInPolyTime (fun q : Str × Str => (⟨Z.targ q, lu q.1, Z.yZ q⟩ : ZArg))
      (encProd encBits encBits) zEnc := by
    polytime
  polytime

/-- The length of the certificate of the circuit, for a run. -/
def clen (q : Str × Str) : ℕ := Z.I.certLen (hu q.1) (lu q.1)

private theorem clen_pt : ComputableInPolyTime Z.clen (encProd encBits encBits) encUnary := by
  have := certLen_pt Z.I
  have := hu_pt
  have := lu_pt
  unfold clen
  polytime

/-- The argument of the request of a circuit of a run: the argument of the tableau, the
certificate in the first bits of the string `c`, the gate budget and the length of the formula. -/
def certArg (p : Str × Str) : ReqArg :=
  ⟨Z.targ (pairDecoder.decode p.1), p.2.take (Z.clen (pairDecoder.decode p.1)),
    hu (pairDecoder.decode p.1).1 + 2, hu (pairDecoder.decode p.1).1⟩

private theorem certArg_pt : ComputableInPolyTime Z.certArg (encProd encBits encBits) reqEnc := by
  have := pairDecoder.computableInPolyTime
  have := Z.targ_pt
  have := Z.clen_pt
  have := hu_pt
  unfold certArg
  polytime

/-- The check of the certificate of a circuit for a run. -/
def circFn (p : Str × Str) : Bool :=
  decide (p.2.length = Z.cLen.eval p.1.length) &&
  decide (Z.clen (pairDecoder.decode p.1) ≤ p.2.length) &&
  tabCertOk Z.I.K Z.d (Z.I.K.S + 7 + Z.d) (Z.certArg p)

theorem circFn_pt : ComputableInPolyTime Z.circFn (encProd encBits encBits) encBool := by
  have := pairDecoder.computableInPolyTime
  have := Z.clen_pt
  have := Z.certArg_pt
  have := computableInPolyTime_tabCertOk Z.I.K Z.d (Z.I.K.S + 7 + Z.d)
  unfold circFn
  polytime

/-- The formula that the circuit of a certificate makes of a run. -/
def gapFn (p : Str × Str) : Str := Z.I.req (Z.certArg p)

theorem gapFn_pt : ComputableInPolyTime Z.gapFn (encProd encBits encBits) encBits := by
  have := Z.I.req_pt
  have := Z.certArg_pt
  unfold gapFn
  polytime

/-- Whether a run has reached the last step. -/
def topFn (q : Str × Str) : Bool := decide (binaryValue (Z.yIb q) = 2 ^ Z.wu q.1)

theorem topFn_pt : ComputableInPolyTime Z.topFn (encProd encBits encBits) encBool := by
  have := Z.yIb_pt
  have := Z.wu_pt
  have := ComputableInPolyTime.bitsBinaryValue
  have := binary_two_pow
  unfold topFn
  polytime

/-- The answer that the last configuration of a run gives. -/
def finFn (q : Str × Str) : Bool := Z.I.C.done (xu q.1, Z.yCd q)

theorem finFn_pt : ComputableInPolyTime Z.finFn (encProd encBits encBits) encBool := by
  have := Z.I.C.done_polyTime
  have := Z.yCd_pt
  have := xu_pt
  unfold finFn
  polytime

/-- The table of a run, from the string of the pair. -/
def tableFn (v : Str) : Str := Z.yZ (pairDecoder.decode v)

theorem tableFn_pt : ComputableInPolyTime Z.tableFn encBits encBits := by
  have := pairDecoder.computableInPolyTime
  have := Z.yZ_pt
  unfold tableFn
  polytime

/-- The step that a run reaches. -/
def rankFn (q : Str × Str) : ℕ := 2 ^ (Z.wu q.1 + 1) - 1 - binaryValue (q.2.take (Z.wu q.1 + 1))

end WCtx

end Cslib.Complexity.TwoQueries
