/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Protocols.MPC.PSM
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.Data.BitString.EssentialVars
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.UniformRelabel

/-!
# Perfectly Private Boolean Randomized Encodings and AIK Locality Reduction

Defines perfectly private Boolean randomized encodings (`BitRandomizedEncoding`) with uniform
bit-string randomness, explicit constant-locality (`NC^0`, via `Cslib.BitString.essVars`),
input/randomness split locality (`HasSplitLocality`), and algebraic degree over `ZMod 2`
(`HasF2Degree`) and over `ℤ` (`HasZDegree`).

For downstream functional-encryption lifting (Jain-Lin-Sahai STOC 2021),
`HasSplitLocality.totalDegree_comp_rand_le` proves that substituting any degree-`d` integer
multilinear map `G : BitString s → BitString E.randLen` (such as an `NC^0` PRG) for the randomness
of an encoding with split locality `(cX, cR)` produces output bits of integer multilinear degree at
most `cX + cR * d` (in particular, `3 * d + 1` for `(cX, cR) = (1, 3)`).

Section 3 formalizes the Applebaum-Ishai-Kushilevitz (FOCS 2004 / SICOMP 2006) XOR-splitting
locality-reduction gadget (`xorSplitEncode`, `xorSplitDecode`, `xorSplitSim`), reusing
`kilianBoundary`, `kilianStep`, `kilianStep_prod`, and `kilianFiberEquiv` from
`CslibFrontier.Crypto.Protocols.MPC.PSM` directly over `Multiplicative (ZMod 2)`.

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding`: perfectly private Boolean randomized
  encoding with deterministic `encode`, `decode`, and probabilistic simulator `sim`.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding.HasLocality`,
  `HasSplitLocality`, `HasF2Degree`, `HasZDegree`: constant-locality (`NC^0`) and algebraic-degree
  properties over `ZMod 2` and `ℤ`.
* `Cslib.Crypto.RandomizedEncoding.AIK.xorSplitEncode`, `xorSplitDecode`, `xorSplitSim`:
  AIK XOR-splitting locality-reduction gadget built directly on `kilianStep` from `PSM.lean`.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding.HasSplitLocality.hasLocality`,
  `HasSplitLocality.totalDegree_comp_rand_le`, `HasSplitLocality.hasZDegree`: locality and composed
  integer-polynomial degree bounds under PRG coin substitution.
* `Cslib.Crypto.RandomizedEncoding.AIK.xorSplitDecode_encode`, `xorSplitDist_eq_sim`: exact
  decoding and perfect zero-distance simulation for AIK XOR-splitting.

## References

* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* [U. Feige, J. Kilian, M. Naor, *A minimal model for secure computation*][FeigeKilianNaor1994].
* [Y. Ishai, E. Kushilevitz, *Private simultaneous messages protocols with
  applications*][IshaiKushilevitz1997].
* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014].
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `1f3b8cd2505f40b405200935a2c6ad4ab6119073`):
  - Abdulrahman Diaa: `CslibFrontier/Crypto/Protocols/MPC/PSM.lean` (`kilianBoundary`,
    `kilianStep`, `kilianStep_prod`, `kilianFiberEquiv`).
  - Samuel Schlesinger and Devon Tuma: `CslibFrontier/Languages/Probabilistic/Basic.lean`
    (`ProbComp`, `ProbComp.uniform`, `ProbComp.eval`).
  - Samuel Schlesinger: `CslibFrontier/Foundations/Data/BitString/ZModTwo.lean`,
    `CslibFrontier/Foundations/Data/BitString/Parity.lean`,
    `CslibFrontier/Foundations/Data/BitString/EssentialVars.lean`,
    `CslibFrontier/Foundations/BooleanAnalysis/Degree.lean`, and
    `CslibFrontier/Foundations/BooleanAnalysis/Symmetrization.lean`.
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto.Protocols.MPC

/-! ### 1. Perfectly Private Boolean Randomized Encodings -/

/-- A randomized encoding of a Boolean function on `n`-bit inputs using `randLen` uniform random
bits and producing `outLen` encoded output bits, together with an explicit probabilistic simulator
`sim`. -/
structure BitRandomizedEncoding (n : ℕ) where
  /-- Number of uniform random bits consumed by the encoder. -/
  randLen : ℕ
  /-- Number of output bits produced by the encoder. -/
  outLen : ℕ
  /-- Deterministic encoding map `(x, r) ↦ E(x; r)`. -/
  encode : BitString n → BitString randLen → BitString outLen
  /-- Deterministic decoder recovering the Boolean output from an encoding. -/
  decode : BitString outLen → Bool
  /-- Probabilistic simulator sampling an encoding given only the output bit `b`. -/
  sim : Bool → ProbComp (BitString outLen)

namespace BitRandomizedEncoding

variable {n : ℕ}

/-- Randomized encoding computation on input `x` drawing uniform `BitString E.randLen`. -/
@[expose] noncomputable def encComp (E : BitRandomizedEncoding n) (x : BitString n) :
    ProbComp (BitString E.outLen) :=
  E.encode x <$> ProbComp.uniform (BitString E.randLen)

/-- Output distribution of `E.encode x` over uniform randomness `BitString E.randLen`. -/
@[expose] noncomputable def encDist (E : BitRandomizedEncoding n) (x : BitString n) :
    PMF (BitString E.outLen) :=
  (PMF.uniformOfFintype (BitString E.randLen)).map (E.encode x)

/-- Output distribution of the simulator `E.sim b`. -/
@[expose] noncomputable def simDist (E : BitRandomizedEncoding n) (b : Bool) :
    PMF (BitString E.outLen) :=
  ProbComp.eval (E.sim b)

/-- Evaluating `E.encComp x` yields `E.encDist x`. -/
@[simp, scoped grind =]
theorem eval_encComp (E : BitRandomizedEncoding n) (x : BitString n) :
    ProbComp.eval (E.encComp x) = E.encDist x := by
  simp [encComp, encDist, ProbComp.eval_map, ProbComp.eval_uniform]

/-- The `j`-th output bit of `E` viewed as a Boolean function on `Fin n ⊕ Fin E.randLen`. -/
@[expose] def outputBit (E : BitRandomizedEncoding n) (j : Fin E.outLen) :
    (Fin n ⊕ Fin E.randLen → Bool) → Bool :=
  fun xr => E.encode (xr ∘ Sum.inl) (xr ∘ Sum.inr) j

/-- Unfolding `outputBit` on `Sum.elim x r`. -/
@[simp, scoped grind =]
theorem outputBit_sumElim (E : BitRandomizedEncoding n) (j : Fin E.outLen)
    (x : BitString n) (r : BitString E.randLen) :
    E.outputBit j (Sum.elim x r) = E.encode x r j :=
  rfl

/-- Exact correctness of `E` for `f`: `decode (encode x r) = f x` for every input `x` and
randomness `r`. -/
@[expose] def IsCorrect (E : BitRandomizedEncoding n) (f : BitString n → Bool) : Prop :=
  ∀ x r, E.decode (E.encode x r) = f x

/-- Perfect information-theoretic simulation privacy of `E` for `f`: on every input `x`,
`E.encDist x` has exact zero-distance `PMF` equality with `E.simDist (f x)`. -/
@[expose] def IsPerfectlyPrivate (E : BitRandomizedEncoding n) (f : BitString n → Bool) : Prop :=
  ∀ x, E.encDist x = E.simDist (f x)

/-! ### 2. Constant Locality (`NC^0`), `𝔽₂`-Degree, and `ℤ`-Degree -/

/-- Every output bit of `E` has at most `c` essential variables (`NC^0_c`). -/
@[expose] def HasLocality (E : BitRandomizedEncoding n) (c : ℕ) : Prop :=
  ∀ j : Fin E.outLen, (essVars (E.outputBit j)).card ≤ c

/-- Every output bit of `E` depends on at most `cX` input coordinates and at most `cR` randomness
coordinates. -/
@[expose] def HasSplitLocality (E : BitRandomizedEncoding n) (cX cR : ℕ) : Prop :=
  ∀ j : Fin E.outLen,
    ∃ (SX : Finset (Fin n)) (SR : Finset (Fin E.randLen)),
      SX.card ≤ cX ∧ SR.card ≤ cR ∧
      ∀ (x x' : BitString n) (r r' : BitString E.randLen),
        (∀ i ∈ SX, x i = x' i) → (∀ k ∈ SR, r k = r' k) →
          E.encode x r j = E.encode x' r' j

/-- Every output bit of `E`, read as `0`/`1` in `ZMod 2`, has `𝔽₂`-degree at most `d`. -/
@[expose] def HasF2Degree (E : BitRandomizedEncoding n) (d : ℕ) : Prop :=
  ∀ j : Fin E.outLen, totalDegree (fun xr => bitVal (ZMod 2) (E.outputBit j xr)) ≤ d

/-- Every output bit of `E`, read as `0`/`1` in `ℤ`, has integer multilinear degree at most `d`. -/
@[expose] def HasZDegree (E : BitRandomizedEncoding n) (d : ℕ) : Prop :=
  ∀ j : Fin E.outLen, totalDegree (fun xr => bitVal ℤ (E.outputBit j xr)) ≤ d

end BitRandomizedEncoding

/-- Split locality `(cX, cR)` implies total locality `cX + cR`. -/
theorem BitRandomizedEncoding.HasSplitLocality.hasLocality {n cX cR : ℕ}
    {E : BitRandomizedEncoding n} (h : E.HasSplitLocality cX cR) :
    E.HasLocality (cX + cR) := by
  intro j
  obtain ⟨SX, SR, hSX, hSR, hdep⟩ := h j
  let S : Finset (Fin n ⊕ Fin E.randLen) := SX.disjSum SR
  have hsub : essVars (E.outputBit j) ⊆ S :=
    essVars_subset_of_dependsOn fun u v huv =>
      hdep (u ∘ Sum.inl) (v ∘ Sum.inl) (u ∘ Sum.inr) (v ∘ Sum.inr)
        (fun i hi => huv (.inl i) (Finset.mem_disjSum.2 (Or.inl ⟨i, hi, rfl⟩)))
        (fun k hk => huv (.inr k) (Finset.mem_disjSum.2 (Or.inr ⟨k, hk, rfl⟩)))
  calc (essVars (E.outputBit j)).card ≤ S.card := Finset.card_le_card hsub
    _ = SX.card + SR.card := Finset.card_disjSum SX SR
    _ ≤ cX + cR := Nat.add_le_add hSX hSR

/-- **PRG-substitution degree bound**: if `E` has split locality `(cX, cR)` and
`G : BitString s → BitString E.randLen` has `R`-multilinear degree at most `d` on every output bit,
then every output bit of `(x, u) ↦ E.encode x (G u)` has `R`-multilinear degree at most
`cX + cR * d`. -/
theorem BitRandomizedEncoding.HasSplitLocality.totalDegree_comp_rand_le {n s cX cR d : ℕ}
    {R : Type*} [CommRing R] {E : BitRandomizedEncoding n}
    (h : E.HasSplitLocality cX cR) {G : BitString s → BitString E.randLen}
    (hG : ∀ k, totalDegree (fun u => bitVal R (G u k)) ≤ d) (j : Fin E.outLen) :
    totalDegree (fun xu : Fin n ⊕ Fin s → Bool =>
      bitVal R (E.encode (xu ∘ Sum.inl) (G (xu ∘ Sum.inr)) j)) ≤ cX + cR * d := by
  obtain ⟨SX, SR, hSX, hSR, hdep⟩ := h j
  rw [totalDegree_le_iff_mem_lowDegree]
  let indX (a : SX → Bool) (xu : Fin n ⊕ Fin s → Bool) : R :=
    ∏ i : SX, if a i then bitVal R (xu (.inl i.val)) else 1 - bitVal R (xu (.inl i.val))
  let res (a : SX → Bool) (b : SR → Bool) : R :=
    bitVal R (E.encode (fun i => if hi : i ∈ SX then a ⟨i, hi⟩ else false)
      (fun k => if hk : k ∈ SR then b ⟨k, hk⟩ else false) j)
  let φ (xu : Fin n ⊕ Fin s → Bool) (k : SR) : Bool := G (xu ∘ Sum.inr) k.val
  have hφ : ∀ k : SR, (fun xu => bitVal R (φ xu k)) ∈ lowDegree R (Fin n ⊕ Fin s) d := fun k =>
    comp_mem_lowDegree (φ := fun xu : Fin n ⊕ Fin s → Bool => xu ∘ Sum.inr)
      (fun t => bitVal_mem_lowDegree (Sum.inr t)) (totalDegree_le_iff_mem_lowDegree.1 (hG k.val))
  have hexpand : (fun xu : Fin n ⊕ Fin s → Bool =>
      bitVal R (E.encode (xu ∘ Sum.inl) (G (xu ∘ Sum.inr)) j)) =
      ∑ a : SX → Bool, indX a * fun xu => res a (φ xu) := funext fun xu => by
    simp only [Finset.sum_apply, Pi.mul_apply]
    rw [Finset.sum_eq_single (fun i : SX => xu (.inl i.val)) (fun a _ ha => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      have h0 : indX a xu = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by cases ha' : a i <;> cases hx' : xu (.inl i.val) <;> simp_all [bitVal])
      simp [h0]) (by simp)]
    have h1 : indX (fun i : SX => xu (.inl i.val)) xu = 1 := by
      simp only [indX]
      exact Finset.prod_eq_one fun i _ => by
        by_cases hxi : xu (Sum.inl i.val) <;> simp [hxi, bitVal]
    rw [h1, one_mul]
    exact congrArg (bitVal R) (hdep (xu ∘ Sum.inl) _ (G (xu ∘ Sum.inr)) _
      (fun i hi => by simp [hi]) (fun k hk => by simp [hk, φ]))
  rw [hexpand]
  refine Submodule.sum_mem _ fun a _ => lowDegree_mono
    (Nat.add_le_add hSX (Nat.mul_le_mul_right d hSR)) ?_
  have hind : indX a ∈ lowDegree R (Fin n ⊕ Fin s) SX.card := by
    simpa [indX, Finset.prod_fn] using prod_mem_lowDegree (R := R) (ι := Fin n ⊕ Fin s)
      (Finset.univ : Finset SX) (a := 1)
      (f := fun i xu =>
        if a i then bitVal R (xu (Sum.inl i.val)) else 1 - bitVal R (xu (Sum.inl i.val)))
      fun i _ => by
        cases a i
        · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree (Sum.inl i.val))
        · exact bitVal_mem_lowDegree (Sum.inl i.val)
  have hres : (fun xu => res a (φ xu)) ∈ lowDegree R (Fin n ⊕ Fin s) (SR.card * d) := by
    simpa [Fintype.card_coe] using comp_mem_lowDegree_mul hφ (mem_lowDegree_self (res a))
  exact mul_mem_lowDegree hind hres

/-- Split locality `(cX, cR)` implies `ℤ`-degree at most `cX + cR`. -/
theorem BitRandomizedEncoding.HasSplitLocality.hasZDegree {n cX cR : ℕ}
    {E : BitRandomizedEncoding n} (h : E.HasSplitLocality cX cR) :
    E.HasZDegree (cX + cR) := fun j => by
  simpa only [mul_one, id_eq, BitRandomizedEncoding.outputBit] using
    h.totalDegree_comp_rand_le (R := ℤ) (G := id) (d := 1)
      (fun k => totalDegree_le_iff_mem_lowDegree.2 (bitVal_mem_lowDegree k)) j

/-! ### 3. AIK XOR-Splitting Locality Reduction (Reusing `PSM.lean` `kilianStep`) -/

private theorem ofAdd_bitEquiv_symm_xor (a b : Bool) :
    Multiplicative.ofAdd (bitEquiv.symm (xor a b)) =
      Multiplicative.ofAdd (bitEquiv.symm a) * Multiplicative.ofAdd (bitEquiv.symm b) := by
  cases a <;> cases b <;> decide

private theorem inv_ofAdd_bitEquiv_symm (a : Bool) :
    (Multiplicative.ofAdd (bitEquiv.symm a))⁻¹ = Multiplicative.ofAdd (bitEquiv.symm a) := by
  cases a <;> decide

private theorem ofAdd_bitEquiv_symm_parity {K : ℕ} (v : BitString K) :
    Multiplicative.ofAdd (bitEquiv.symm (parity K v)) =
      (List.ofFn (fun t => Multiplicative.ofAdd (bitEquiv.symm (v t)))).prod := by
  have h1 : bitEquiv.symm (parity K v) = (List.ofFn fun t => bitEquiv.symm (v t)).sum := by
    rw [parity, parityOn_eq_sum, map_sum, List.sum_ofFn]
  have hprod : ∀ l : List (ZMod 2),
      Multiplicative.ofAdd l.sum = (l.map Multiplicative.ofAdd).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa only [List.map_ofFn, Function.comp_def] using
    (congrArg Multiplicative.ofAdd h1).trans (hprod _)

/-- **AIK XOR-splitting encoder**: splits a parity `parity K T` of `K` terms using `K` mask bits
`w` and `K - 1` chain bits `z` into `(u, v)` where `u t = xor (T t) (w t)` and `v` is the
`PSM.lean` `kilianStep` chain on `w` blinded by `z` over `Multiplicative (ZMod 2)`. -/
@[expose] def xorSplitEncode {K : ℕ} (T : BitString K) (w : BitString K)
    (z : BitString (K - 1)) : BitString K × BitString K :=
  (fun t => xor (T t) (w t),
   fun t => bitEquiv (Multiplicative.toAdd
     (kilianStep (fun s => Multiplicative.ofAdd (bitEquiv.symm (w s)))
       (fun s => Multiplicative.ofAdd (bitEquiv.symm (z s))) t)))

/-- Explicit XOR formula for the second component of `xorSplitEncode` (at most 3 bits: `w t` and
up to two adjacent chain bits of `z`). -/
theorem xorSplitEncode_snd_eq {K : ℕ} (T : BitString K) (w : BitString K)
    (z : BitString (K - 1)) (t : Fin K) :
    (xorSplitEncode T w z).2 t =
      xor (xor (if h : 0 < t.val ∧ t.val < K then z ⟨t.val - 1, by omega⟩ else false) (w t))
        (if h : 0 < t.val + 1 ∧ t.val + 1 < K then z ⟨t.val, by omega⟩ else false) := by
  apply (bitEquiv.symm.toEquiv.trans Multiplicative.ofAdd).injective
  simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, xorSplitEncode,
    bitEquiv.symm_apply_apply, ofAdd_toAdd, kilianStep, ofAdd_bitEquiv_symm_xor, kilianBoundary]
  congr 1
  · congr 1
    split_ifs <;> simp [inv_ofAdd_bitEquiv_symm]
  · split_ifs <;> simp

/-- Decoder for `xorSplitEncode`: XOR the parities of `u` and `v`. -/
@[expose] def xorSplitDecode {K : ℕ} (uv : BitString K × BitString K) : Bool :=
  xor (parity K uv.1) (parity K uv.2)

private theorem parity_pointwise_xor {K : ℕ} (u v : BitString K) :
    parity K (fun t => xor (u t) (v t)) = xor (parity K u) (parity K v) := by
  rw [show (fun t => xor (u t) (v t)) = u + v from funext fun t => (Bool.add_eq_xor _ _).symm]
  exact parityOn_add _ u v

/-- Exact correctness of `xorSplitEncode` / `xorSplitDecode`, proved directly via `kilianStep_prod`
from `PSM.lean`. -/
@[simp, scoped grind =]
theorem xorSplitDecode_encode {K : ℕ} (T : BitString K) (w : BitString K)
    (z : BitString (K - 1)) :
    xorSplitDecode (xorSplitEncode T w z) = parity K T := by
  have hv : parity K (xorSplitEncode T w z).2 = parity K w := by
    apply (bitEquiv.symm.toEquiv.trans Multiplicative.ofAdd).injective
    simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [ofAdd_bitEquiv_symm_parity, ofAdd_bitEquiv_symm_parity]
    simpa [xorSplitEncode] using
      kilianStep_prod (fun s => Multiplicative.ofAdd (bitEquiv.symm (w s)))
        (fun s => Multiplicative.ofAdd (bitEquiv.symm (z s)))
  rw [xorSplitDecode, hv]
  change xor (parity K (fun t => xor (T t) (w t))) (parity K w) = parity K T
  rw [parity_pointwise_xor]
  cases parity K T <;> cases parity K w <;> rfl

private theorem xorSplitFiber_prod_eq {K : ℕ} (T u v : BitString K)
    (huv : xorSplitDecode (u, v) = parity K T) :
    (List.ofFn (fun t => Multiplicative.ofAdd (bitEquiv.symm (v t)))).prod =
      (List.ofFn (fun t => Multiplicative.ofAdd (bitEquiv.symm (xor (T t) (u t))))).prod := by
  rw [← ofAdd_bitEquiv_symm_parity, ← ofAdd_bitEquiv_symm_parity]
  congr 2
  rw [parity_pointwise_xor, ← huv, xorSplitDecode]
  cases parity K u <;> cases parity K v <;> rfl

private theorem xorSplitFiberEquiv_left_inv {K : ℕ} (T : BitString K)
    (wz : BitString K × BitString (K - 1)) :
    let w : BitString K := fun t => xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t)
    (w, fun s => bitEquiv (Multiplicative.toAdd
      ((kilianFiberEquiv (fun t => Multiplicative.ofAdd (bitEquiv.symm (w t)))).symm
        ⟨fun t => Multiplicative.ofAdd (bitEquiv.symm ((xorSplitEncode T wz.1 wz.2).2 t)),
          xorSplitFiber_prod_eq T (xorSplitEncode T wz.1 wz.2).1 (xorSplitEncode T wz.1 wz.2).2
            (xorSplitDecode_encode T wz.1 wz.2)⟩ s))) = wz := by
  have hw : (fun t => xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t)) = wz.1 := funext fun t => by
    simp only [xorSplitEncode]
    cases T t <;> cases wz.1 t <;> rfl
  refine Prod.ext hw (funext fun s => ?_)
  have hsymm : ∀ (a a' : Fin K → Multiplicative (ZMod 2)) (ha : a' = a)
      (r : Fin (K - 1) → Multiplicative (ZMod 2))
      (hprod : (List.ofFn (kilianStep a r)).prod = (List.ofFn a').prod),
      (kilianFiberEquiv a').symm ⟨kilianStep a r, hprod⟩ = r := by
    rintro _ a rfl r hprod
    exact (congrArg (kilianFiberEquiv a).symm (Subtype.ext (kilianFiberEquiv_apply a r).symm)).trans
      ((kilianFiberEquiv a).symm_apply_apply r)
  have harg : (fun t => Multiplicative.ofAdd (bitEquiv.symm ((xorSplitEncode T wz.1 wz.2).2 t))) =
      kilianStep (fun t => Multiplicative.ofAdd (bitEquiv.symm (wz.1 t)))
        (fun s => Multiplicative.ofAdd (bitEquiv.symm (wz.2 s))) :=
    funext fun t => by simp [xorSplitEncode]
  have ha : (fun t => Multiplicative.ofAdd
        (bitEquiv.symm (xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t)))) =
      fun t => Multiplicative.ofAdd (bitEquiv.symm (wz.1 t)) :=
    congrArg (fun f t => Multiplicative.ofAdd (bitEquiv.symm (f t))) hw
  have hp : (List.ofFn (kilianStep (fun t => Multiplicative.ofAdd (bitEquiv.symm (wz.1 t)))
      (fun s => Multiplicative.ofAdd (bitEquiv.symm (wz.2 s))))).prod =
      (List.ofFn (fun t => Multiplicative.ofAdd
        (bitEquiv.symm (xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t))))).prod := by
    rw [ha, kilianStep_prod]
  have heq : (⟨fun t => Multiplicative.ofAdd (bitEquiv.symm ((xorSplitEncode T wz.1 wz.2).2 t)),
      xorSplitFiber_prod_eq T (xorSplitEncode T wz.1 wz.2).1 (xorSplitEncode T wz.1 wz.2).2
        (xorSplitDecode_encode T wz.1 wz.2)⟩ :
      KilianFiber (Multiplicative (ZMod 2)) K _) = ⟨_, hp⟩ := Subtype.ext harg
  change bitEquiv (Multiplicative.toAdd ((kilianFiberEquiv _).symm _ s)) = wz.2 s
  rw [heq, hsymm _ _ ha _ hp]
  simp

/-- Exact fiber bijection for `xorSplitEncode`, built directly on `kilianFiberEquiv` from
`PSM.lean`: for any `T : BitString K`, `(w, z) ↦ xorSplitEncode T w z` maps bijectively onto
`{uv | xorSplitDecode uv = parity K T}`. -/
def xorSplitFiberEquiv {K : ℕ} (T : BitString K) :
    (BitString K × BitString (K - 1)) ≃
      {uv : BitString K × BitString K // xorSplitDecode uv = parity K T} where
  toFun wz := ⟨xorSplitEncode T wz.1 wz.2, xorSplitDecode_encode T wz.1 wz.2⟩
  invFun uv :=
    let w : BitString K := fun t => xor (T t) (uv.val.1 t)
    (w, fun s => bitEquiv (Multiplicative.toAdd
      ((kilianFiberEquiv (fun t => Multiplicative.ofAdd (bitEquiv.symm (w t)))).symm
        ⟨fun t => Multiplicative.ofAdd (bitEquiv.symm (uv.val.2 t)),
          xorSplitFiber_prod_eq T uv.val.1 uv.val.2 uv.property⟩ s)))
  left_inv wz := xorSplitFiberEquiv_left_inv T wz
  right_inv uv := Subtype.ext <| Prod.ext
    (funext fun t => by simp only [xorSplitEncode]; cases T t <;> cases uv.val.1 t <;> rfl)
    (funext fun t => by
      simp only [xorSplitEncode, bitEquiv.symm_apply_apply, ofAdd_toAdd]
      rw [← kilianFiberEquiv_apply, Equiv.apply_symm_apply]
      simp)

/-- Unfolding lemma for the underlying `(u, v)` value of `xorSplitFiberEquiv`. -/
@[simp]
theorem xorSplitFiberEquiv_val {K : ℕ} (T : BitString K) (wz : BitString K × BitString (K - 1)) :
    (xorSplitFiberEquiv T wz).val = xorSplitEncode T wz.1 wz.2 := by
  rfl

/-- Canonical `K`-term vector with total parity equal to `b` (for `K ≥ 1`: `b` at index `0`,
`false` elsewhere). -/
@[expose] def canonTerms (K : ℕ) (b : Bool) : BitString K :=
  fun t => if t.val = 0 then b else false

/-- For `1 ≤ K`, `parity K (canonTerms K b) = b`. -/
@[simp, scoped grind =]
theorem parity_canonTerms {K : ℕ} (hK : 1 ≤ K) (b : Bool) :
    parity K (canonTerms K b) = b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [parity, parityOn_eq_sum, Fin.sum_univ_succ]
  have hrest : ∑ _ : Fin k, (false : Bool) = 0 := Finset.sum_const_zero
  simp [canonTerms, hrest]

/-- Ideal simulator for `xorSplitEncode`: runs `xorSplitEncode` on `canonTerms K b` with uniform
randomness `(w, z)`. -/
@[expose] noncomputable def xorSplitSim (K : ℕ) (b : Bool) :
    ProbComp (BitString K × BitString K) :=
  (fun wz : BitString K × BitString (K - 1) => xorSplitEncode (canonTerms K b) wz.1 wz.2) <$>
    ProbComp.uniform (BitString K × BitString (K - 1))

/-- **Perfect simulation privacy of `xorSplitEncode`**: for any `K` and any `T : BitString K`, the
distribution of `xorSplitEncode T w z` on uniform `(w, z)` equals `xorSplitSim K (parity K T)`. -/
theorem xorSplitDist_eq_sim {K : ℕ} (T : BitString K) :
    (PMF.uniformOfFintype (BitString K × BitString (K - 1))).map
      (fun wz => xorSplitEncode T wz.1 wz.2) =
      ProbComp.eval (xorSplitSim K (parity K T)) := by
  rw [xorSplitSim, ProbComp.eval_map, ProbComp.eval_uniform]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact congrArg (fun f => (PMF.uniformOfFintype _).map f) (funext fun _ => Subsingleton.elim _ _)
  · have hcanon : parity K (canonTerms K (parity K T)) = parity K T := parity_canonTerms hK _
    let e : (BitString K × BitString (K - 1)) ≃ (BitString K × BitString (K - 1)) :=
      (xorSplitFiberEquiv T).trans
        ((Equiv.subtypeEquivRight fun _ => by rw [hcanon]).trans
          (xorSplitFiberEquiv (canonTerms K (parity K T))).symm)
    relabel_uniform e with wz
    exact (congrArg Subtype.val ((xorSplitFiberEquiv (canonTerms K (parity K T))).apply_symm_apply
      ⟨xorSplitEncode T wz.1 wz.2, by rw [hcanon]; exact xorSplitDecode_encode T wz.1 wz.2⟩)).symm

end Cslib.Crypto.RandomizedEncoding.AIK
