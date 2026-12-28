/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Shared Dual-Mode DDH CRS Record, Clamping, and Binary Codec

This module factors out the shared word-level Common Reference String record `CRSTriple`,
length clamping `clampCRS`, exponent constructor `crsOfExponents`, and binary codec
`encCRSTriple` / `crsTripleDecoder` reused across dual-mode DDH constructions in
`CslibFrontier/Crypto/Protocols/UC/Constructions/` (`CRSCommitment`, `UCJointStateCRS`, and
`UCObliviousTransfer`, toward #8377 / #5293; inspired by the dual-mode CRS tuple `(h, u, v)` of
[PeikertVaikuntanathanWaters2008], Sections 3–5, locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.UC.CRSTriple`: three-word CRS tuple `(h, u, v)`.
* `Cslib.Crypto.Protocols.UC.clampCRS`: word-length clamping on each component of `CRSTriple`.
* `Cslib.Crypto.Protocols.UC.crsOfExponents`: canonical triple `(x • g, s • g, t • g)`.
* `Cslib.Crypto.Protocols.UC.ddhCRS`: CRS triple `(h, u, v)` carried by a `DDHInput`.
* `Cslib.Crypto.Protocols.UC.encCRSTriple`, `Cslib.Crypto.Protocols.UC.crsTripleDecoder`: binary
  framing codec `(h, (u, v))` over `encBits`.

## Main results

* `Cslib.Crypto.Protocols.UC.clampCRS_crsOfExponents`: canonical CRS triples already fit within
  `elemLenBound`.
* `Cslib.Crypto.Protocols.UC.length_encCRSTriple`, `Cslib.Crypto.Protocols.UC.length_clampCRS_le`:
  wire-length formula and component length bounds after clamping.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_clampCRS`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_ddhCRS`: polynomial-time clamping and DDH-input
  CRS extraction.
* `Cslib.Crypto.Protocols.UC.polyBounded_elemLenBound`,
  `Cslib.Crypto.Protocols.UC.polyBounded_length_order`,
  `Cslib.Crypto.Protocols.UC.polynomiallyBounded_elemLenBound`,
  `Cslib.Crypto.Protocols.UC.length_encNat_order_le_elemLenBound_succ`: polynomial and
  element-length bounds on `elemLenBound (d κ)` and `|encNat (order (d κ))|` along any
  polynomial-time group description schedule `d` (or pointwise on any group description).

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local
  $\mathcal{F}_{\mathrm{crs}}$ setup.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

/-- Common Reference String triple `(h, u, v)` represented as three bit words. -/
structure CRSTriple : Type where
  /-- First CRS element `h = x • g`. -/
  h : List Bool
  /-- Second CRS element `u = s • g`. -/
  u : List Bool
  /-- Third CRS element `v = t • g`. -/
  v : List Bool
  deriving DecidableEq, Repr

/-- Clamp each component of a `CRSTriple` to length at most `bound`. -/
def clampCRS (bound : ℕ) (crs : CRSTriple) : CRSTriple :=
  { h := clampWord bound crs.h, u := clampWord bound crs.u, v := clampWord bound crs.v }

/-- Canonical CRS triple `(x • g, s • g, t • g)` built from three exponents in `ZMod q`. -/
def crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) : CRSTriple :=
  { h := F.encode desc (x • F.generator desc)
    u := F.encode desc (s • F.generator desc)
    v := F.encode desc (t • F.generator desc) }

/-- Binary encoding of a `CRSTriple` in declaration field order `(h, u, v)` via
`encProd encBits (encProd encBits encBits)` (framing `h` and `u`, leaving `v` unframed). -/
enc_structure encCRSTriple : CRSTriple where
  h : encBits, u : encBits, v : encBits

/-- Total polynomial-time decoder for `encCRSTriple`. -/
def crsTripleDecoder : Decoder encCRSTriple :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (h, u, v) => { h := h, u := u, v := v }) (fun t => (t.h, t.u, t.v))
    (fun _ => rfl) (fun _ => rfl)

/-- The CRS triple `(h, u, v)` carried by a `PrimeOrderGroupFamily.DDHInput`. -/
def ddhCRS (F : PrimeOrderGroupFamily) (x : F.DDHInput) : CRSTriple :=
  { h := F.encode x.groupParameters x.leftPublic
    u := F.encode x.groupParameters x.rightPublic
    v := F.encode x.groupParameters x.candidateShared }

/-- Extracting `ddhCRS F` from a `DDHInput` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ddhCRS (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {x : α → F.DDHInput}
    (hx : ComputableInPolyTime x enc F.encDDHInput) :
    ComputableInPolyTime (fun a => ddhCRS F (x a)) enc encCRSTriple :=
  encCRSTriple_mk_polyTime (F.encDDHInput_leftPublic_polyTime hx)
    (F.encDDHInput_rightPublic_polyTime hx) (F.encDDHInput_candidateShared_polyTime hx)

/-- `F.elemLenBound (d p.secParam)` is bounded by a polynomial in the encoded `PPTParam`. -/
theorem polyBounded_elemLenBound {n : ℕ} (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => F.elemLenBound (d p.secParam)) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  simpa using (F.computableInPolyTime_elemLenBound (hd.comp hκ)).polyBounded_length

/-- `(encNat (F.order (d p.secParam))).length` is bounded by a polynomial in the encoded
`PPTParam`. -/
theorem polyBounded_length_order {n : ℕ} (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => (encNat (F.order (d p.secParam))).length) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  simpa using
    (PrimeOrderGroupFamily.computableInPolyTime_order_comp (hd.comp hκ)).polyBounded_length

/-- `F.elemLenBound (d κ)` is `PolynomiallyBounded` in `κ` whenever `d` is computable in
polynomial time from the unary security parameter. -/
theorem polynomiallyBounded_elemLenBound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolynomiallyBounded fun κ => F.elemLenBound (d κ) := by
  obtain ⟨c, k, hck⟩ := (F.computableInPolyTime_elemLenBound hd).polyBounded_length.exists_le
  exact polynomiallyBounded_iff_le.mpr ⟨c, k, fun κ => by
    simpa only [encUnary_apply, List.length_replicate] using hck κ⟩

/-- Because `F.encode desc` injects `F.Carrier desc` (of cardinality `F.order desc`) into bit
strings of length at most `F.elemLenBound desc`, `F.order desc < 2 ^ (F.elemLenBound desc + 1)`
and hence `(encNat (F.order desc)).length ≤ F.elemLenBound desc + 1`. -/
theorem length_encNat_order_le_elemLenBound_succ (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    (encNat (F.order desc)).length ≤ F.elemLenBound desc + 1 := by
  let B := F.elemLenBound desc
  let f : F.Carrier desc → Σ k : Fin (B + 1), Fin k.val → Bool := fun x =>
    ⟨⟨(F.encode desc x).length, Nat.lt_succ_of_le (F.length_encode_le_elemLenBound desc x)⟩,
      fun i => (F.encode desc x).get i⟩
  have hf : Function.Injective f := fun x y hxy => by
    apply F.encode_injective desc
    simpa [f] using congrArg (fun p : Σ k : Fin (B + 1), Fin k.val → Bool => List.ofFn p.2) hxy
  have : Finite (F.Carrier desc) := Finite.of_injective f hf
  have hcard :
      Nat.card (F.Carrier desc) ≤ Fintype.card (Σ k : Fin (B + 1), Fin k.val → Bool) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf
  rw [F.card_carrier desc] at hcard
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  refine length_encNat_le_of_lt_two_pow (hcard.trans_lt ?_)
  simpa [Fintype.card_sigma, Fintype.card_fun, Fin.sum_univ_eq_sum_range] using hsum (B + 1)

/-- Every canonical CRS triple fits within `elemLenBound`, so `clampCRS` leaves it unchanged. -/
theorem clampCRS_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) :
    clampCRS (F.elemLenBound desc) (crsOfExponents F desc x s t) = crsOfExponents F desc x s t := by
  simp only [clampCRS, crsOfExponents, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

/-- The encoded length of a `CRSTriple` in terms of its three words. -/
theorem length_encCRSTriple (t : CRSTriple) :
    (encCRSTriple t).length = 2 * t.h.length + 2 * t.u.length + t.v.length + 2 := by
  enc_len [encCRSTriple_apply, encCRSTripleFields]

/-- Component lengths after `clampCRS` are bounded by `bound`. -/
theorem length_clampCRS_le (bound : ℕ) (crs : CRSTriple) :
    (clampCRS bound crs).h.length ≤ bound ∧ (clampCRS bound crs).u.length ≤ bound ∧
      (clampCRS bound crs).v.length ≤ bound :=
  ⟨length_clampWord_le _ _, length_clampWord_le _ _, length_clampWord_le _ _⟩

/-- Clamping a computed CRS triple to a computed unary bound is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_clampCRS {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {crs : α → CRSTriple} (hb : ComputableInPolyTime bound enc encUnary)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple) :
    ComputableInPolyTime (fun a => clampCRS (bound a) (crs a)) enc encCRSTriple :=
  encCRSTriple_mk_polyTime (computableInPolyTime_clampWord hb (encCRSTriple_h_polyTime hcrs))
    (computableInPolyTime_clampWord hb (encCRSTriple_u_polyTime hcrs))
    (computableInPolyTime_clampWord hb (encCRSTriple_v_polyTime hcrs))

end Cslib.Crypto.Protocols.UC
