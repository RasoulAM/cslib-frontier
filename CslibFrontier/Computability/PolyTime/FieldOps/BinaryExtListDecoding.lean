/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FieldOps.ListDecodingBinary
public import CslibFrontier.Computability.PolyTime.GaloisRingInterpolation
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import CslibFrontier.Computability.PolyTime.GaloisRingUnits
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic polynomial-time Reed-Solomon list decoding over `F_{2^r}`

This module instantiates executable represented-field Reed-Solomon list decoding over binary
extension fields `F_{2^r} = (ZMod 2)[X] / (polyOfBits (tail ++ [true]))` (`r = tail.length =
log₂ q`) in **deterministic** multi-tape polynomial time `poly(n, k, r)`:

1. **Represented binary extension field (`gf2Ops`, `gf2ToField`, `gf2Ops_lawful`,
   `gf2Ops_isPolyTime`)**: wraps `GaloisRingArith.galoisOps 1 (tail.map Bool.toNat)` with
   `node 0 = 0` and `node 1 = 1` as a `Cslib.FieldOps.Lawful` instance over
   `AdjoinRoot (polyOfBits (tail ++ [true]))` whenever `polyOfBits (tail ++ [true])` is
   irreducible over `ZMod 2`, inheriting inversion via `GaloisRingArith.val_mul_inv_of_isUnit` and
   polynomial-time arithmetic in unary `r = tail.length` via `GaloisRingArith.galoisOps_isPolyTime`.
2. **Deterministic power-basis Frobenius-trace splitting (`gf2BasisSamples`,
   `span_gf2BasisSamples_eq_top`, `gf2Ops_rrRootsOfSamples_ne_none`)**: supplies the deterministic
   `r`-element power basis `1, α, …, α^{r-1}` to `FieldOps.rrRootsOfSamples (2 ^ r)`, invoking
   `Lawful.rrRootsOfSamples_charTwo_of_span_eq_top` so bivariate root finding succeeds
   deterministically (`≠ none`) with zero randomness and zero failure probability.
3. **Deterministic executable decoders (`sudanDecodeGF2`, `gsDecodeGF2`, `gsSoftDecodeGF2`,
   `rsListRecoverGF2`)**: reuse `FieldOps.rsDecodeOfSamples`, `FieldOps.gsDecodeOfSamples`,
   `FieldOps.gsSoftDecodeOfSamples`, and `FieldOps.rsListRecoverOfSamples` with exact membership,
   algebraic list-size bounds, and uniform deterministic `ComputableInPolyTime` certificates over
   documented `enc_structure` inputs `RSGF2Input`, `RSSoftGF2Input`, and `RSListRecoveryGF2Input`
   charging `r = tail.length = log₂ q`, dimension `k`, and soft weights `S₁` in unary while
   charging error/threshold bounds in binary.

## Scope and boundaries

* At the degenerate boundary `k = 1` with `T = 0` (or `e ≥ n`), support-only constant checking
  omits field elements absent from the received symbols to avoid `O(2^r)` output blowup; all four
  exactness theorems assume the standard Sudan, Johnson, weighted, or list-recovery inequalities,
  which force `1 ≤ T`.
* Polynomial-time certificates hold unconditionally for every modulus tail `tail : List Bool`
  without assuming irreducibility; exactness and list-size bounds assume
  `Fact (Irreducible (polyOfBits (tail ++ [true])))`.

## Main definitions

* `Cslib.FieldOps.encGF2Elem`, `Cslib.FieldOps.encGF2Decoded`, `Cslib.FieldOps.encGF2Received`,
  `Cslib.FieldOps.encGF2WeightedPoints`, `Cslib.FieldOps.encGF2RecoveryPoints`.
* `Cslib.FieldOps.gf2Ops`, `Cslib.FieldOps.gf2ToField`, `Cslib.FieldOps.gf2BasisSamples`.
* `Cslib.FieldOps.sudanDecodeGF2`, `Cslib.FieldOps.gsSoftDecodeGF2`,
  `Cslib.FieldOps.gsDecodeGF2`, `Cslib.FieldOps.rsListRecoverGF2`.
* `Cslib.FieldOps.RSGF2Input`, `Cslib.FieldOps.encRSGF2Input`,
  `Cslib.FieldOps.RSSoftGF2Input`, `Cslib.FieldOps.encRSSoftGF2Input`,
  `Cslib.FieldOps.RSListRecoveryGF2Input`, `Cslib.FieldOps.encRSListRecoveryGF2Input`.

## Main results

* `Cslib.FieldOps.gf2Ops_ringLawful`, `Cslib.FieldOps.gf2Ops_lawful`,
  `Cslib.FieldOps.gf2Ops_isPolyTime`.
* `Cslib.FieldOps.span_gf2BasisSamples_eq_top`, `Cslib.FieldOps.gf2Ops_rrRootsOfSamples_ne_none`.
* `Cslib.FieldOps.mem_sudanDecodeGF2_iff`, `Cslib.FieldOps.length_sudanDecodeGF2_mul_le`,
  `Cslib.FieldOps.mem_gsDecodeGF2_iff`, `Cslib.FieldOps.length_gsDecodeGF2_mul_le`,
  `Cslib.FieldOps.mem_gsSoftDecodeGF2_iff`, `Cslib.FieldOps.length_gsSoftDecodeGF2_mul_le`,
  `Cslib.FieldOps.mem_rsListRecoverGF2_iff`, `Cslib.FieldOps.length_rsListRecoverGF2_mul_le`.
* `Cslib.FieldOps.sudanDecodeGF2_polyTime`, `Cslib.FieldOps.gsDecodeGF2_polyTime`,
  `Cslib.FieldOps.gsSoftDecodeGF2_polyTime`, `Cslib.FieldOps.rsListRecoverGF2_polyTime`.

## References

* Built on `CslibFrontier.Computability.PolyTime.GaloisRingArithmetic` (Phillipp Schoppmann,
  Samuel Schlesinger), `CslibFrontier.Computability.PolyTime.GaloisRingInterpolation` and
  `GaloisRingUnits` (Samuel Schlesinger),
  `CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation` (Erik Demaine; reusing
  `Cslib.BinaryField.map_monicOf_bits` and `Cslib.BinaryField.galoisBinaryEquiv`),
  `CslibFrontier.Computability.PolyTime.BinaryField` and
  `CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable` (Samuel Schlesinger, Christian
  Reitwiessner), `CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial` (Samuel
  Schlesinger), `CslibFrontier.Computability.PolyTime.FieldOps.RothRuckensteinCZ` (Phillipp
  Schoppmann, Edward Lockhart, Samuel Schlesinger),
  `CslibFrontier.Computability.PolyTime.FieldOps.BivariateInterp` (Samuel Schlesinger, Phillipp
  Schoppmann), and `CslibFrontier.Computability.PolyTime.FieldOps.WeightedListDecoding` /
  `ListDecodingBinary` (Samuel Schlesinger) in `https://github.com/cslib-community/cslib-frontier`
  (Apache-2.0).
* [M. Sudan, *Decoding of Reed Solomon Codes beyond the Error-Correction Bound*][Sudan1997]
* [V. Guruswami, M. Sudan, *Improved Decoding of Reed-Solomon and Algebraic-Geometry Codes*]
  [GuruswamiSudan1999]
* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed-Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
-/

public section

namespace Cslib.FieldOps

open Finset Polynomial Turing.MultiTapeTM

/-! ### Encodings for `F_{2^r}` elements and decoder tables -/

/-- Framed list of binary natural coordinates representing an element of `F_{2^r}` in the power
basis `1, α, …, α^{r-1}`. -/
abbrev encGF2Elem : List ℕ ↪ List Bool :=
  encList encNat

/-- Framed list of decoded polynomials over `F_{2^r}`, each a constant-term-first list of
`encGF2Elem` coefficients. -/
abbrev encGF2Decoded : List (List (List ℕ)) ↪ List Bool :=
  encCoeffTable encGF2Elem

/-- Framed list of hard-decision `(point, symbol)` pairs over `F_{2^r}` with `encGF2Elem`
coordinates. -/
abbrev encGF2Received : List (List ℕ × List ℕ) ↪ List Bool :=
  encReceived encGF2Elem

/-- Framed list of weighted `(point, symbol, weight)` observations over `F_{2^r}` with `encGF2Elem`
elements and unary weights. -/
abbrev encGF2WeightedPoints : List (WeightedPoint (List ℕ)) ↪ List Bool :=
  encWeightedPoints encGF2Elem

/-- Framed list of coordinate symbol lists over `F_{2^r}` with `encGF2Elem` elements. -/
abbrev encGF2RecoveryPoints : List (RecoveryPoint (List ℕ)) ↪ List Bool :=
  encRecoveryPoints encGF2Elem

/-! ### Represented binary extension field `F_{2^r}` via `GaloisRingArith.galoisOps 1` -/

/-- Executable `Cslib.FieldOps (List ℕ)` for the binary extension field
`F_{2^r} = (ZMod 2)[X] / (polyOfBits (tail ++ [true]))` (`r = tail.length`), wrapping
`GaloisRingArith.galoisOps 1 (tail.map Bool.toNat)` with `node 0 = 0` and `node 1 = 1` so
`FieldOps.Lawful _ 2` holds whenever the modulus is irreducible. -/
@[expose] def gf2Ops (tail : List Bool) : FieldOps (List ℕ) :=
  let fl := tail.map Bool.toNat
  { GaloisRingArith.galoisOps 1 fl with
    node := fun i => if i = 0 then GaloisRingArith.zero fl else GaloisRingArith.one fl }

/-- Interpret a coordinate list `c : List ℕ` in the power basis `1, α, …, α^{r-1}` of
`AdjoinRoot (polyOfBits (tail ++ [true]))` (`r = tail.length`), reducing coordinates modulo `2`,
ignoring coordinates past `r`, and padding missing coordinates with `0`. -/
@[expose] noncomputable def gf2ToField (tail : List Bool) (c : List ℕ) :
    AdjoinRoot (polyOfBits (tail ++ [true])) :=
  ∑ i ∈ Finset.range tail.length,
    ((c.getD i 0 : ℕ) : AdjoinRoot (polyOfBits (tail ++ [true]))) *
      AdjoinRoot.root (polyOfBits (tail ++ [true])) ^ i

/-- Deterministic `r`-element power-basis sample list `[e_0, …, e_{r-1}]` representing
`1, α, …, α^{r-1}` in `F_{2^r}`, where `e_j` has `1` at coordinate `j` and `0` elsewhere. -/
@[expose] def gf2BasisSamples (r : ℕ) : List (List ℕ) :=
  (List.range r).map fun j => (List.range r).map fun i => if i = j then 1 else 0

/-- `gf2BasisSamples r` has exactly `r` basis vectors. -/
@[simp, scoped grind =]
theorem length_gf2BasisSamples (r : ℕ) : (gf2BasisSamples r).length = r := by
  simp [gf2BasisSamples]

private theorem galoisBinaryEquiv_val_gf2ToField (tail : List Bool) (c : List ℕ) :
    BinaryField.galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat) c) =
      gf2ToField tail c := by
  simp only [GaloisRingArith.val, GaloisRingArith.modVal, List.length_map, map_sum, map_mul,
    map_pow, map_natCast, BinaryField.galoisBinaryEquiv, AdjoinRoot.algEquivOfEq_root, gf2ToField]

/-- Ring-homomorphism correctness of `gf2Ops tail` into `AdjoinRoot (polyOfBits (tail ++ [true]))`,
valid for arbitrary (not necessarily irreducible) binary modulus tails. -/
theorem gf2Ops_ringLawful (tail : List Bool) : (gf2Ops tail).RingLawful (gf2ToField tail) := by
  have hl := GaloisRingArith.galoisOps_ringLawful 1 (tail.map Bool.toNat)
  refine
    { toRing_zero := by
        rw [← galoisBinaryEquiv_val_gf2ToField]
        exact (congrArg (BinaryField.galoisBinaryEquiv tail) hl.toRing_zero).trans (map_zero _)
      toRing_one := by
        rw [← galoisBinaryEquiv_val_gf2ToField]
        exact (congrArg (BinaryField.galoisBinaryEquiv tail) hl.toRing_one).trans (map_one _)
      toRing_norm := fun a => by
        rw [← galoisBinaryEquiv_val_gf2ToField, ← galoisBinaryEquiv_val_gf2ToField]
        exact congrArg (BinaryField.galoisBinaryEquiv tail) (hl.toRing_norm a)
      toRing_add := fun a b => by
        rw [← galoisBinaryEquiv_val_gf2ToField, ← galoisBinaryEquiv_val_gf2ToField,
          ← galoisBinaryEquiv_val_gf2ToField]
        exact (congrArg (BinaryField.galoisBinaryEquiv tail) (hl.toRing_add a b)).trans
          (map_add _ _ _)
      toRing_sub := fun a b => by
        rw [← galoisBinaryEquiv_val_gf2ToField, ← galoisBinaryEquiv_val_gf2ToField,
          ← galoisBinaryEquiv_val_gf2ToField]
        exact (congrArg (BinaryField.galoisBinaryEquiv tail) (hl.toRing_sub a b)).trans
          (map_sub _ _ _)
      toRing_mul := fun a b => by
        rw [← galoisBinaryEquiv_val_gf2ToField, ← galoisBinaryEquiv_val_gf2ToField,
          ← galoisBinaryEquiv_val_gf2ToField]
        exact (congrArg (BinaryField.galoisBinaryEquiv tail) (hl.toRing_mul a b)).trans
          (map_mul _ _ _) }

/-- **Field lawfulness of `gf2Ops tail`**: whenever `polyOfBits (tail ++ [true])` is irreducible
over `ZMod 2`, `gf2Ops tail` is a lawful `FieldOps` representation of
`AdjoinRoot (polyOfBits (tail ++ [true]))` with canonical normalization, unit inversion via
`GaloisRingArith.val_mul_inv_of_isUnit`, and `2` distinct nodes `{0, 1}`. -/
theorem gf2Ops_lawful (tail : List Bool)
    [hirr : Fact (Irreducible (polyOfBits (tail ++ [true])))] :
    (gf2Ops tail).Lawful (gf2ToField tail) 2 := by
  have hr := gf2Ops_ringLawful tail
  refine
    { toRingLawful := hr
      norm_eq_iff := fun a b => ⟨fun h => by rw [← hr.toRing_norm a, h, hr.toRing_norm b],
        fun h => by
          have hval : GaloisRingArith.val 1 (tail.map Bool.toNat) ((gf2Ops tail).norm a) =
              GaloisRingArith.val 1 (tail.map Bool.toNat) ((gf2Ops tail).norm b) :=
            (BinaryField.galoisBinaryEquiv tail).injective
              (by simpa only [galoisBinaryEquiv_val_gf2ToField, hr.toRing_norm] using h)
          exact GaloisRingArith.eq_of_modVal_eq (GaloisRingArith.length_add ..)
            (GaloisRingArith.length_add ..) (fun _ => GaloisRingArith.lt_of_mem_add)
            (fun _ => GaloisRingArith.lt_of_mem_add) hval⟩
      toField_inv := fun {a} ha => by
        have hu : IsUnit (GaloisRingArith.val 1 (tail.map Bool.toNat) a) :=
          (isUnit_map_iff (BinaryField.galoisBinaryEquiv tail) _).mp
            (by rw [galoisBinaryEquiv_val_gf2ToField]; exact ha.isUnit)
        have hmul := GaloisRingArith.val_mul_inv_of_isUnit (p := 1)
          (by rw [BinaryField.map_monicOf_bits]; exact hirr.out) hu
        have hmulF : gf2ToField tail a * gf2ToField tail ((gf2Ops tail).inv a) = 1 := by
          rw [← galoisBinaryEquiv_val_gf2ToField, ← galoisBinaryEquiv_val_gf2ToField, ← map_mul]
          change BinaryField.galoisBinaryEquiv tail (GaloisRingArith.val 1 (tail.map Bool.toNat) a *
            GaloisRingArith.val 1 (tail.map Bool.toNat)
              (GaloisRingArith.inv 1 (tail.map Bool.toNat) a)) = 1
          rw [hmul, map_one]
        exact eq_inv_of_mul_eq_one_right hmulF
      toField_node_zero := hr.toRing_zero
      toField_node_one := hr.toRing_one
      node_injOn := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        have hi01 : i = 0 ∨ i = 1 := by omega
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
        · rfl
        · exfalso
          change gf2ToField tail (gf2Ops tail).zero = gf2ToField tail (gf2Ops tail).one at hij
          rw [hr.toRing_zero, hr.toRing_one] at hij
          exact zero_ne_one hij
        · exfalso
          change gf2ToField tail (gf2Ops tail).one = gf2ToField tail (gf2Ops tail).zero at hij
          rw [hr.toRing_zero, hr.toRing_one] at hij
          exact one_ne_zero hij
        · rfl }

/-- **Unconditional polynomial-time certificate for `gf2Ops`** in unary degree
`r = tail.length = log₂ q` (`encBits`) and `encGF2Elem` field elements. -/
theorem gf2Ops_isPolyTime : FieldOps.IsPolyTime gf2Ops encBits encGF2Elem := by
  let toParam : List Bool → ℕ × List ℕ := fun tail => (1, tail.map Bool.toNat)
  have hfl : ComputableInPolyTime (List.map Bool.toNat) encBits encGF2Elem :=
    BinaryField.computableInPolyTime_boolToNatVector
  have hparam : ComputableInPolyTime toParam encBits (encProd encUnary encGF2Elem) := by
    change ComputableInPolyTime (fun tail => (1, List.map Bool.toNat tail)) _ _
    polytime
  have hg := GaloisRingArith.galoisOps_isPolyTime
  obtain ⟨B, hB, hnorm, hadd, hsub, hmul⟩ := hg.elemBound
  have hp1 : ComputableInPolyTime (fun t : List Bool × List ℕ => toParam t.1)
      (encProd encBits encGF2Elem) (encProd encUnary encGF2Elem) := by polytime
  have hp2 : ComputableInPolyTime (fun t : List Bool × (List ℕ × List ℕ) => toParam t.1)
      (encProd encBits (encProd encGF2Elem encGF2Elem)) (encProd encUnary encGF2Elem) := by polytime
  have hnode : ComputableInPolyTime (fun t : List Bool × ℕ => (gf2Ops t.1).node t.2)
      (encProd encBits encUnary) encGF2Elem := by
    have hp0 : ComputableInPolyTime (fun t : List Bool × ℕ => toParam t.1)
        (encProd encBits encUnary) (encProd encUnary encGF2Elem) := by polytime
    have hzero : ComputableInPolyTime (fun t : List Bool × ℕ => (gf2Ops t.1).zero)
        (encProd encBits encUnary) encGF2Elem := hg.zero hp0
    have hone : ComputableInPolyTime (fun t : List Bool × ℕ => (gf2Ops t.1).one)
        (encProd encBits encUnary) encGF2Elem := hg.one hp0
    change ComputableInPolyTime (fun t : List Bool × ℕ =>
      if t.2 = 0 then (gf2Ops t.1).zero else (gf2Ops t.1).one) _ _
    polytime
  exact
    { zero_pt := hg.zero hparam
      one_pt := hg.one hparam
      norm_pt := hg.norm hp1 (by polytime)
      inv_pt := hg.inv hp1 (by polytime)
      add_pt := hg.add hp2 (by polytime) (by polytime)
      sub_pt := hg.sub hp2 (by polytime) (by polytime)
      mul_pt := hg.mul hp2 (by polytime) (by polytime)
      node_pt := hnode
      elemBound := ⟨fun tail => B (toParam tail), hB.comp hparam.polyBounded_length,
        fun tail a => hnorm (toParam tail) a,
        fun tail a b => hadd (toParam tail) a b,
        fun tail a b => hsub (toParam tail) a b,
        fun tail a b => hmul (toParam tail) a b⟩ }

/-! ### Power-basis spanning and deterministic Roth-Ruckenstein completeness over `F_{2^r}` -/

private theorem gf2ToField_basisSample (tail : List Bool) {j : ℕ} (hj : j < tail.length) :
    gf2ToField tail ((List.range tail.length).map fun i => if i = j then 1 else 0) =
      AdjoinRoot.root (polyOfBits (tail ++ [true])) ^ j := by
  unfold gf2ToField
  rw [Finset.sum_eq_single j]
  · rw [List.getD_eq_getElem _ _ (by simp [hj])]
    simp
  · intro i hi hij
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [hij]
  · intro hj'
    exact absurd (Finset.mem_range.mpr hj) hj'

/-- **The deterministic power-basis sample list `gf2BasisSamples tail.length` spans
`AdjoinRoot (polyOfBits (tail ++ [true]))` over `ZMod 2`.** -/
theorem span_gf2BasisSamples_eq_top (tail : List Bool) :
    Submodule.span (ZMod 2)
      {x : AdjoinRoot (polyOfBits (tail ++ [true])) |
        ∃ a ∈ gf2BasisSamples tail.length, gf2ToField tail a = x} = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← (BinaryField.modulusBasis tail).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  rw [BinaryField.modulusBasis_apply]
  exact ⟨_, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩,
    gf2ToField_basisSample tail i.isLt⟩

@[instance_reducible]
private noncomputable def gf2Fintype (tail : List Bool) :
    Fintype (AdjoinRoot (polyOfBits (tail ++ [true]))) :=
  have : Finite (AdjoinRoot (polyOfBits (tail ++ [true]))) :=
    Nat.finite_of_card_ne_zero (by
      rw [BinaryField.natCard_adjoinRoot_append_true]
      positivity)
  Fintype.ofFinite _

private theorem card_gf2Fintype (tail : List Bool) :
    @Fintype.card _ (gf2Fintype tail) = 2 ^ tail.length := by
  let _ := gf2Fintype tail
  rw [Fintype.card_eq_nat_card, BinaryField.natCard_adjoinRoot_append_true]

/-- **Deterministic bivariate root-finding completeness over `F_{2^r}`**: passing
`gf2BasisSamples tail.length` into `(gf2Ops tail).rrRootsOfSamples (2 ^ tail.length)` succeeds
unconditionally (`≠ none`) for every bivariate coefficient table `Q` and every `k` whenever
`polyOfBits (tail ++ [true])` is irreducible over `ZMod 2`. -/
theorem gf2Ops_rrRootsOfSamples_ne_none (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))]
    (Q : List (List (List ℕ))) (k : ℕ) :
    (gf2Ops tail).rrRootsOfSamples (2 ^ tail.length) (gf2BasisSamples tail.length) Q k ≠ none := by
  let _ := gf2Fintype tail
  rw [← card_gf2Fintype tail]
  by_cases hQ : bivariateOfCoeffs (gf2ToField tail) Q = 0
  · rw [(gf2Ops_lawful tail).rrRootsOfSamples_eq_some_nil_of_zero _ _ hQ k]
    simp
  · obtain ⟨roots, hsome, _⟩ := (gf2Ops_lawful tail).rrRootsOfSamples_charTwo_of_span_eq_top
      (k := k) (span_gf2BasisSamples_eq_top tail) hQ
    simp [hsome]

/-! ### Deterministic executable `F_{2^r}` Reed-Solomon list decoders -/

section GF2Decoders

/-- Deterministic Sudan (`m = 1`) Reed-Solomon list decoder over
`F_{2^r} = (ZMod 2)[X] / (polyOfBits (tail ++ [true]))` in `poly(n, k, r)` time, using
support-only `k = 1` constant checking and deterministic `r`-basis Frobenius-trace splitting in
`FieldOps.rrRootsOfSamples`. -/
@[expose] def sudanDecodeGF2 (tail : List Bool) (k e : ℕ)
    (pts : List (List ℕ × List ℕ)) : List (List (List ℕ)) :=
  ((gf2Ops tail).rsDecodeOfSamples (2 ^ tail.length) k e 1
    (gf2BasisSamples tail.length) pts).getD []

/-- Deterministic weighted soft-decision Guruswami-Sudan decoder over
`F_{2^r} = (ZMod 2)[X] / (polyOfBits (tail ++ [true]))` in `poly(S₁, k, r)` time, guarding
impossible thresholds `softWeightSum pts < T`, using support-only `k = 1` constant checking, and
running deterministic `r`-basis Frobenius-trace splitting at `k ≠ 1`. -/
@[expose] def gsSoftDecodeGF2 (tail : List Bool) (k T : ℕ)
    (pts : List (WeightedPoint (List ℕ))) : List (List (List ℕ)) :=
  ((gf2Ops tail).gsSoftDecodeOfSamples (2 ^ tail.length) k T
    (gf2BasisSamples tail.length) pts).getD []

/-- Deterministic Johnson-radius Guruswami-Sudan decoder over `F_{2^r}` in `poly(n, k, r)` time,
reducing hard-decision pairs to unit-weight soft-decision decoding with threshold `pts.length - e`.
-/
@[expose] def gsDecodeGF2 (tail : List Bool) (k e : ℕ)
    (pts : List (List ℕ × List ℕ)) : List (List (List ℕ)) :=
  ((gf2Ops tail).gsDecodeOfSamples (2 ^ tail.length) k e
    (gf2BasisSamples tail.length) pts).getD []

/-- Deterministic Reed-Solomon list recovery over `F_{2^r}` in `poly(total symbols, k, r)` time,
reducing coordinate symbol lists to unit-weight soft-decision decoding with threshold
`pts.length - e`. -/
@[expose] def rsListRecoverGF2 (tail : List Bool) (k e : ℕ)
    (pts : List (RecoveryPoint (List ℕ))) : List (List (List ℕ)) :=
  ((gf2Ops tail).rsListRecoverOfSamples (2 ^ tail.length) k e
    (gf2BasisSamples tail.length) pts).getD []

/-- When `softWeightSum pts < T`, `gsSoftDecodeGF2` returns `[]` immediately. -/
@[simp, scoped grind =]
theorem gsSoftDecodeGF2_of_lt (tail : List Bool) (k T : ℕ)
    {pts : List (WeightedPoint (List ℕ))} (hlt : softWeightSum pts < T) :
    gsSoftDecodeGF2 tail k T pts = [] := by
  simp [gsSoftDecodeGF2, hlt]

private theorem rsDecodeOfSamples_gf2Ops_eq_some (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (k e : ℕ)
    (pts : List (List ℕ × List ℕ)) :
    (gf2Ops tail).rsDecodeOfSamples (2 ^ tail.length) k e 1
        (gf2BasisSamples tail.length) pts =
      some (sudanDecodeGF2 tail k e pts) := by
  unfold sudanDecodeGF2 rsDecodeOfSamples
  dsimp only
  split_ifs
  · rfl
  · cases hrr : (gf2Ops tail).rrRootsOfSamples (2 ^ tail.length) (gf2BasisSamples tail.length)
      ((gf2Ops tail).gsInterpolant 1 (k - 1) (1 * (pts.length - e) - 1) pts) k with
    | none => exact absurd hrr (gf2Ops_rrRootsOfSamples_ne_none tail _ k)
    | some roots => rfl

private theorem gsSoftDecodeOfSamples_gf2Ops_eq_some (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (k T : ℕ)
    (pts : List (WeightedPoint (List ℕ))) :
    (gf2Ops tail).gsSoftDecodeOfSamples (2 ^ tail.length) k T
        (gf2BasisSamples tail.length) pts =
      some (gsSoftDecodeGF2 tail k T pts) := by
  unfold gsSoftDecodeGF2 gsSoftDecodeOfSamples
  split_ifs
  · rfl
  · rfl
  · cases hrr : (gf2Ops tail).rrRootsOfSamples (2 ^ tail.length) (gf2BasisSamples tail.length)
      ((gf2Ops tail).softInterpolant k T pts) k with
    | none => exact absurd hrr (gf2Ops_rrRootsOfSamples_ne_none tail _ k)
    | some roots => rfl

/-- List-size bound for deterministic `F_{2^r}` Sudan decoding (`sudanDecodeGF2`). -/
theorem length_sudanDecodeGF2_mul_le {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (k e : ℕ)
    (pts : List (List ℕ × List ℕ)) :
    (sudanDecodeGF2 tail k e pts).length * (k - 1) ≤ pts.length - e - 1 := by
  let _ := gf2Fintype tail
  have h := (gf2Ops_lawful tail).length_rsDecodeOfSamples_mul_le
    ((card_gf2Fintype tail).symm ▸ rsDecodeOfSamples_gf2Ops_eq_some tail k e pts)
  simpa only [one_mul] using h

/-- **Deterministic exactness of `sudanDecodeGF2`**: over `F_{2^r}` with irreducible
`polyOfBits (tail ++ [true])`, `sudanDecodeGF2` returns exactly the polynomials of degree `< k`
within Hamming distance `e` of `pts` whenever `pts.length * (k - 1) * 2 < (pts.length - e) ^ 2`. -/
theorem mem_sudanDecodeGF2_iff {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] {k e : ℕ}
    {pts : List (List ℕ × List ℕ)}
    (hinj : Function.Injective fun i : Fin pts.length => gf2ToField tail pts[i].1)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * 2 < (pts.length - e) ^ 2)
    (P : (AdjoinRoot (polyOfBits (tail ++ [true])))[X]) :
    P ∈ (sudanDecodeGF2 tail k e pts).map
        (fun cs => ofCoeffList (cs.map (gf2ToField tail))) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (gf2ToField tail pts[i].1))
          (fun i => gf2ToField tail pts[i].2) ≤ e := by
  classical
  let _ := gf2Fintype tail
  exact (gf2Ops_lawful tail).mem_sudanDecodeOfSamples_iff hinj hk he
    ((card_gf2Fintype tail).symm ▸ rsDecodeOfSamples_gf2Ops_eq_some tail k e pts) P

/-- List-size bound for deterministic `F_{2^r}` weighted soft-decision Guruswami-Sudan decoding
(`gsSoftDecodeGF2`). -/
theorem length_gsSoftDecodeGF2_mul_le {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (k T : ℕ)
    (pts : List (WeightedPoint (List ℕ))) :
    (gsSoftDecodeGF2 tail k T pts).length * (k - 1) ≤ softDegreeBound k T pts := by
  let _ := gf2Fintype tail
  exact (gf2Ops_lawful tail).length_gsSoftDecodeOfSamples_mul_le
    ((card_gf2Fintype tail).symm ▸ gsSoftDecodeOfSamples_gf2Ops_eq_some tail k T pts)

/-- **Deterministic exactness of `gsSoftDecodeGF2`**: over `F_{2^r}` with irreducible
`polyOfBits (tail ++ [true])`, `gsSoftDecodeGF2` returns exactly the polynomials of degree `< k`
achieving weighted agreement score at least `T` whenever `(k - 1) * softWeightSqSum pts < T ^ 2`.
-/
theorem mem_gsSoftDecodeGF2_iff {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))]
    [DecidableEq (AdjoinRoot (polyOfBits (tail ++ [true])))] {k T : ℕ}
    {pts : List (WeightedPoint (List ℕ))}
    (hpair : Function.Injective fun i : Fin pts.length =>
      (gf2ToField tail pts[i].point, gf2ToField tail pts[i].symbol))
    (hk : 1 ≤ k) (hT : (k - 1) * softWeightSqSum pts < T ^ 2)
    (P : (AdjoinRoot (polyOfBits (tail ++ [true])))[X]) :
    P ∈ (gsSoftDecodeGF2 tail k T pts).map
        (fun cs => ofCoeffList (cs.map (gf2ToField tail))) ↔
      P.degree < k ∧
        T ≤ ∑ i ∈ {i : Fin pts.length |
            P.eval (gf2ToField tail pts[i].point) = gf2ToField tail pts[i].symbol},
          pts[i].weight := by
  let _ := gf2Fintype tail
  exact (gf2Ops_lawful tail).mem_gsSoftDecodeOfSamples_iff hpair hk hT
    ((card_gf2Fintype tail).symm ▸ gsSoftDecodeOfSamples_gf2Ops_eq_some tail k T pts) P

/-- List-size bound for deterministic `F_{2^r}` Johnson-radius Guruswami-Sudan decoding
(`gsDecodeGF2`). -/
theorem length_gsDecodeGF2_mul_le {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (k e : ℕ)
    (pts : List (List ℕ × List ℕ)) :
    let b := pts.length * (k - 1)
    (gsDecodeGF2 tail k e pts).length * (k - 1) ≤
      (b / ((pts.length - e) ^ 2 - b) + 1) * (pts.length - e) - 1 := by
  simpa only [gsDecodeGF2, gsDecodeOfSamples, gsSoftDecodeGF2,
    softDegreeBound_unitWeightedPoints] using
    length_gsSoftDecodeGF2_mul_le (tail := tail) k (pts.length - e) (unitWeightedPoints pts)

/-- **Deterministic exactness of `gsDecodeGF2`**: over `F_{2^r}` with irreducible
`polyOfBits (tail ++ [true])`, `gsDecodeGF2` returns exactly the polynomials of degree `< k`
within Hamming distance `e` of `pts` at every integer radius strictly below the Johnson bound. -/
theorem mem_gsDecodeGF2_iff {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] {k e : ℕ}
    {pts : List (List ℕ × List ℕ)}
    (hinj : Function.Injective fun i : Fin pts.length => gf2ToField tail pts[i].1)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) < (pts.length - e) ^ 2)
    (P : (AdjoinRoot (polyOfBits (tail ++ [true])))[X]) :
    P ∈ (gsDecodeGF2 tail k e pts).map
        (fun cs => ofCoeffList (cs.map (gf2ToField tail))) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (gf2ToField tail pts[i].1))
          (fun i => gf2ToField tail pts[i].2) ≤ e := by
  classical
  let _ := gf2Fintype tail
  exact (gf2Ops_lawful tail).mem_gsDecodeOfSamples_iff hinj hk he
    ((card_gf2Fintype tail).symm ▸ gsSoftDecodeOfSamples_gf2Ops_eq_some tail k (pts.length - e)
      (unitWeightedPoints pts)) P

/-- List-size bound for deterministic `F_{2^r}` Reed-Solomon list recovery (`rsListRecoverGF2`). -/
theorem length_rsListRecoverGF2_mul_le {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (k e : ℕ)
    (pts : List (RecoveryPoint (List ℕ))) :
    (rsListRecoverGF2 tail k e pts).length * (k - 1) ≤
      softDegreeBound k (pts.length - e) ((gf2Ops tail).recoveryWeightedPoints pts) :=
  length_gsSoftDecodeGF2_mul_le (tail := tail) k (pts.length - e)
    ((gf2Ops tail).recoveryWeightedPoints pts)

/-- **Deterministic exactness of `rsListRecoverGF2`**: over `F_{2^r}` with irreducible
`polyOfBits (tail ++ [true])`, `rsListRecoverGF2` returns exactly the polynomials of degree `< k`
disagreeing with the coordinate symbol lists on at most `e` coordinates whenever
`pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2`. -/
theorem mem_rsListRecoverGF2_iff {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))]
    [DecidableEq (AdjoinRoot (polyOfBits (tail ++ [true])))] {k e ℓ : ℕ}
    {pts : List (RecoveryPoint (List ℕ))}
    (hinj : Function.Injective fun i : Fin pts.length => gf2ToField tail pts[i].point)
    (hbound : ∀ i : Fin pts.length, (pts[i].symbols.map (gf2ToField tail)).toFinset.card ≤ ℓ)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2)
    (P : (AdjoinRoot (polyOfBits (tail ++ [true])))[X]) :
    P ∈ (rsListRecoverGF2 tail k e pts).map
        (fun cs => ofCoeffList (cs.map (gf2ToField tail))) ↔
      P.degree < k ∧
        #{i : Fin pts.length |
          P.eval (gf2ToField tail pts[i].point) ∉
            (pts[i].symbols.map (gf2ToField tail)).toFinset} ≤ e := by
  let _ := gf2Fintype tail
  exact (gf2Ops_lawful tail).mem_rsListRecoverOfSamples_iff hinj hbound hk he
    ((card_gf2Fintype tail).symm ▸ gsSoftDecodeOfSamples_gf2Ops_eq_some tail k (pts.length - e)
      ((gf2Ops tail).recoveryWeightedPoints pts)) P

end GF2Decoders

/-! ### Input structures and uniform deterministic `ComputableInPolyTime` certificates -/

section UniformPolyTime

open ComputableInPolyTime

/-- Input for deterministic `F_{2^r}` hard-decision Reed-Solomon list decoding (`sudanDecodeGF2`
and `gsDecodeGF2`). -/
structure RSGF2Input where
  /-- Lower `r = log₂ q` coefficient bits of the monic binary modulus `polyOfBits (tail ++ [true])`
  (encoded directly as `encBits`, length `r`). -/
  modulusTail : List Bool
  /-- Strict degree bound for messages (encoded in unary). -/
  dimension : ℕ
  /-- Maximum Hamming distance (encoded in binary). -/
  radius : ℕ
  /-- Evaluation points paired with received symbols in `F_{2^r}`. -/
  received : List (List ℕ × List ℕ)

/-- Framed binary modulus tail (`encBits`, length `r = log₂ q`), unary dimension, binary radius,
and `F_{2^r}` point/symbol pairs (`encGF2Received`). -/
enc_structure encRSGF2Input : RSGF2Input where
  modulusTail : encBits,
  dimension : encUnary,
  radius : encNat,
  received : encGF2Received

private example (x : RSGF2Input) : encRSGF2Input x =
    encProd encBits (encProd encUnary (encProd encNat encGF2Received))
      (x.modulusTail, x.dimension, x.radius, x.received) := rfl

/-- Input for deterministic `F_{2^r}` weighted soft-decision Guruswami-Sudan decoding
(`gsSoftDecodeGF2`). -/
structure RSSoftGF2Input where
  /-- Lower `r = log₂ q` coefficient bits of the monic binary modulus `polyOfBits (tail ++ [true])`
  (encoded directly as `encBits`, length `r`). -/
  modulusTail : List Bool
  /-- Strict degree bound for messages (encoded in unary). -/
  dimension : ℕ
  /-- Target weighted agreement threshold (encoded in binary). -/
  threshold : ℕ
  /-- Weighted `(point, symbol, weight)` observations over `F_{2^r}` (unary weights). -/
  points : List (WeightedPoint (List ℕ))

/-- Framed binary modulus tail (`encBits`, length `r = log₂ q`), unary dimension, binary threshold,
and weighted `F_{2^r}` observations (`encGF2WeightedPoints`). -/
enc_structure encRSSoftGF2Input : RSSoftGF2Input where
  modulusTail : encBits,
  dimension : encUnary,
  threshold : encNat,
  points : encGF2WeightedPoints

private example (x : RSSoftGF2Input) : encRSSoftGF2Input x =
    encProd encBits (encProd encUnary (encProd encNat encGF2WeightedPoints))
      (x.modulusTail, x.dimension, x.threshold, x.points) := rfl

/-- Input for deterministic `F_{2^r}` Reed-Solomon list recovery (`rsListRecoverGF2`). -/
structure RSListRecoveryGF2Input where
  /-- Lower `r = log₂ q` coefficient bits of the monic binary modulus `polyOfBits (tail ++ [true])`
  (encoded directly as `encBits`, length `r`). -/
  modulusTail : List Bool
  /-- Strict degree bound for messages (encoded in unary). -/
  dimension : ℕ
  /-- Maximum number of coordinates disagreeing with the coordinate symbol lists (encoded in
  binary). -/
  radius : ℕ
  /-- Evaluation points paired with candidate symbol lists over `F_{2^r}`. -/
  received : List (RecoveryPoint (List ℕ))

/-- Framed binary modulus tail (`encBits`, length `r = log₂ q`), unary dimension, binary error
budget, and `F_{2^r}` coordinate symbol lists (`encGF2RecoveryPoints`). -/
enc_structure encRSListRecoveryGF2Input : RSListRecoveryGF2Input where
  modulusTail : encBits,
  dimension : encUnary,
  radius : encNat,
  received : encGF2RecoveryPoints

private example (x : RSListRecoveryGF2Input) : encRSListRecoveryGF2Input x =
    encProd encBits (encProd encUnary (encProd encNat encGF2RecoveryPoints))
      (x.modulusTail, x.dimension, x.radius, x.received) := rfl

private theorem gf2BasisSamples_pt {γ : Type} {encIn : γ ↪ List Bool} {r : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => gf2BasisSamples (r x)) encIn (encList encGF2Elem) := by
  unfold gf2BasisSamples
  polytime

private theorem gsSoftDecodeGF2_eq_with (tail : List Bool) (k T : ℕ)
    (pts : List (WeightedPoint (List ℕ))) :
    gsSoftDecodeGF2 tail k T pts =
      (gf2Ops tail).gsSoftDecodeWith
        (fun Q k' => ((gf2Ops tail).rrRootsOfSamples (2 ^ tail.length)
          (gf2BasisSamples tail.length) Q k').getD [])
        k T pts := by
  unfold gsSoftDecodeGF2 gsSoftDecodeOfSamples gsSoftDecodeWith
  dsimp only
  split_ifs
  · rfl
  · rfl
  · generalize (gf2Ops tail).rrRootsOfSamples (2 ^ tail.length) (gf2BasisSamples tail.length)
      ((gf2Ops tail).softInterpolant k T pts) k = o
    cases o <;> simp [filterWeightedScore]

private theorem computableInPolyTime_gsSoftDecodeGF2 {γ : Type} {encIn : γ ↪ List Bool}
    {tail : γ → List Bool} {k T : γ → ℕ} {pts : γ → List (WeightedPoint (List ℕ))}
    (htail : ComputableInPolyTime tail encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn encGF2WeightedPoints) :
    ComputableInPolyTime (fun x => gsSoftDecodeGF2 (tail x) (k x) (T x) (pts x))
      encIn encGF2Decoded := by
  have hr : ComputableInPolyTime (fun x => (tail x).length) encIn encUnary := by polytime
  have hq : ComputableInPolyTime (fun x => 2 ^ (tail x).length) encIn encNat :=
    binary_two_pow.comp hr
  have hQ := gf2Ops_isPolyTime.softInterpolant htail hk hT hpts
  have hrr := gf2Ops_isPolyTime.rrRootsOfSamples htail hq (gf2BasisSamples_pt hr) hQ hk
  have hfind : ComputableInPolyTime
      (fun x => ((gf2Ops (tail x)).rrRootsOfSamples (2 ^ (tail x).length)
        (gf2BasisSamples (tail x).length)
        ((gf2Ops (tail x)).softInterpolant (k x) (T x) (pts x)) (k x)).getD [])
      encIn encGF2Decoded :=
    optionGetDWithInput hrr (by polytime)
  exact (gf2Ops_isPolyTime.gsSoftDecodeWith
    (findRoots := fun x Q k' => ((gf2Ops (tail x)).rrRootsOfSamples (2 ^ (tail x).length)
      (gf2BasisSamples (tail x).length) Q k').getD [])
    htail hk hT hpts hfind).of_enc_eq fun x =>
    congrArg encGF2Decoded (gsSoftDecodeGF2_eq_with (tail x) (k x) (T x) (pts x))

private theorem sudanDecodeGF2_eq_with (tail : List Bool) (k e : ℕ)
    (pts : List (List ℕ × List ℕ)) :
    sudanDecodeGF2 tail k e pts =
      if k = 1 then
        (gf2Ops tail).gsSoftDecodeWith (fun _ _ => []) 1 (pts.length - e) (unitWeightedPoints pts)
      else
        (gf2Ops tail).gsSoftDecodeWith
          (fun _ _ => ((gf2Ops tail).rrRootsOfSamples (2 ^ tail.length)
            (gf2BasisSamples tail.length)
            ((gf2Ops tail).gsInterpolant 1 (k - 1) (pts.length - e - 1) pts) k).getD [])
          2 (pts.length - e) (unitWeightedPoints pts) := by
  have hnot : ¬ softWeightSum (unitWeightedPoints pts) < pts.length - e := by simp
  unfold sudanDecodeGF2 rsDecodeOfSamples gsSoftDecodeWith
  dsimp only
  by_cases hk1 : k = 1
  · simp [hk1]
  · rw [ite_eq_right hk1, ite_eq_right hk1, ite_eq_right hnot,
      ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
    simp only [one_mul]
    generalize (gf2Ops tail).rrRootsOfSamples (2 ^ tail.length) (gf2BasisSamples tail.length)
      ((gf2Ops tail).gsInterpolant 1 (k - 1) (pts.length - e - 1) pts) k = o
    cases o <;> simp [filterWeightedScore]

private theorem gsSoftDecodeWith_cands_pt {γ : Type} {encIn : γ ↪ List Bool}
    {tail : γ → List Bool} {k T : γ → ℕ} {pts : γ → List (WeightedPoint (List ℕ))}
    {cands : γ → List (List (List ℕ))}
    (htail : ComputableInPolyTime tail encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn encGF2WeightedPoints)
    (hcands : ComputableInPolyTime cands encIn encGF2Decoded) :
    ComputableInPolyTime
      (fun x => (gf2Ops (tail x)).gsSoftDecodeWith (fun _ _ => cands x) (k x) (T x) (pts x))
      encIn encGF2Decoded :=
  gf2Ops_isPolyTime.gsSoftDecodeWith (findRoots := fun x _ _ => cands x) htail hk hT hpts hcands

private theorem sudanRootsGF2_pt :
    ComputableInPolyTime (fun x : RSGF2Input =>
      ((gf2Ops x.modulusTail).rrRootsOfSamples (2 ^ x.modulusTail.length)
        (gf2BasisSamples x.modulusTail.length)
        ((gf2Ops x.modulusTail).gsInterpolant 1 (x.dimension - 1)
          (x.received.length - x.radius - 1) x.received) x.dimension).getD [])
      encRSGF2Input encGF2Decoded := by
  have htail : ComputableInPolyTime RSGF2Input.modulusTail encRSGF2Input encBits := by polytime
  have hk : ComputableInPolyTime RSGF2Input.dimension encRSGF2Input encUnary := by polytime
  have hpts : ComputableInPolyTime RSGF2Input.received encRSGF2Input encGF2Received := by polytime
  have hTun : ComputableInPolyTime (fun x : RSGF2Input => x.received.length - x.radius)
      encRSGF2Input encUnary :=
    binary_to_unary_bounded (by polytime) hpts.length_list' fun _ => Nat.sub_le _ _
  have hr : ComputableInPolyTime (fun x : RSGF2Input => x.modulusTail.length)
      encRSGF2Input encUnary := by polytime
  have hQ := gf2Ops_isPolyTime.gsInterpolant htail (const 1) (unary_sub' hk (const 1))
    (unary_sub' hTun (const 1)) hpts
  exact (optionGetDWithInput (gf2Ops_isPolyTime.rrRootsOfSamples htail (binary_two_pow.comp hr)
    (gf2BasisSamples_pt hr) hQ hk) (const [])).of_enc_eq fun _ => rfl

/-- **Uniform deterministic multi-tape polynomial time for `F_{2^r}` Sudan decoding**
(`sudanDecodeGF2`), polynomial in `(n, k, r, log e)` where `r = modulusTail.length = log₂ q`. -/
theorem sudanDecodeGF2_polyTime :
    ComputableInPolyTime (fun x : RSGF2Input =>
      sudanDecodeGF2 x.modulusTail x.dimension x.radius x.received)
      encRSGF2Input encGF2Decoded := by
  have htail : ComputableInPolyTime RSGF2Input.modulusTail encRSGF2Input encBits := by polytime
  have hk : ComputableInPolyTime RSGF2Input.dimension encRSGF2Input encUnary := by polytime
  have hTbin : ComputableInPolyTime (fun x : RSGF2Input => x.received.length - x.radius)
      encRSGF2Input encNat := by polytime
  have hunit : ComputableInPolyTime (fun x : RSGF2Input => unitWeightedPoints x.received)
      encRSGF2Input encGF2WeightedPoints := by polytime
  have hbranch1 := gsSoftDecodeWith_cands_pt htail (const 1) hTbin hunit (const [])
  have hbranch2 := gsSoftDecodeWith_cands_pt htail (const 2) hTbin hunit sudanRootsGF2_pt
  exact (ite_decide (decide_eq' hk (const 1)) hbranch1 hbranch2).of_enc_eq fun x => by
    congr 1
    rw [sudanDecodeGF2_eq_with]

/-- **Uniform deterministic multi-tape polynomial time for `F_{2^r}` weighted soft-decision
Guruswami-Sudan decoding** (`gsSoftDecodeGF2`), polynomial in `(S₁, k, r, log T)` where
`r = modulusTail.length = log₂ q`. -/
theorem gsSoftDecodeGF2_polyTime :
    ComputableInPolyTime (fun x : RSSoftGF2Input =>
      gsSoftDecodeGF2 x.modulusTail x.dimension x.threshold x.points)
      encRSSoftGF2Input encGF2Decoded :=
  computableInPolyTime_gsSoftDecodeGF2 (by polytime) (by polytime) (by polytime) (by polytime)

/-- **Uniform deterministic multi-tape polynomial time for `F_{2^r}` Johnson-radius
Guruswami-Sudan decoding** (`gsDecodeGF2`), polynomial in `(n, k, r, log e)` where
`r = modulusTail.length = log₂ q`. -/
theorem gsDecodeGF2_polyTime :
    ComputableInPolyTime (fun x : RSGF2Input =>
      gsDecodeGF2 x.modulusTail x.dimension x.radius x.received)
      encRSGF2Input encGF2Decoded :=
  computableInPolyTime_gsSoftDecodeGF2 (by polytime) (by polytime) (by polytime) (by polytime)

/-- **Uniform deterministic multi-tape polynomial time for `F_{2^r}` Reed-Solomon list recovery**
(`rsListRecoverGF2`), polynomial in `(total symbols, k, r, log e)` where
`r = modulusTail.length = log₂ q`. -/
theorem rsListRecoverGF2_polyTime :
    ComputableInPolyTime (fun x : RSListRecoveryGF2Input =>
      rsListRecoverGF2 x.modulusTail x.dimension x.radius x.received)
      encRSListRecoveryGF2Input encGF2Decoded := by
  have htail : ComputableInPolyTime RSListRecoveryGF2Input.modulusTail
      encRSListRecoveryGF2Input encBits := by polytime
  have hrpts : ComputableInPolyTime RSListRecoveryGF2Input.received
      encRSListRecoveryGF2Input encGF2RecoveryPoints := by polytime
  have he : ComputableInPolyTime RSListRecoveryGF2Input.radius
      encRSListRecoveryGF2Input encNat := by polytime
  exact computableInPolyTime_gsSoftDecodeGF2 htail (by polytime) (by polytime)
    (gf2Ops_isPolyTime.recoveryWeightedPoints htail hrpts)

end UniformPolyTime

end Cslib.FieldOps
