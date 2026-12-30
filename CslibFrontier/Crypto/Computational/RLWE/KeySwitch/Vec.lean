/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

import CslibFrontier.Foundations.Data.Fin.FoldSum

/-!
# Materialized `Vector`-Backed RLWE Key-Switching Primitives

Provides flat `Vector`-backed implementations of negacyclic polynomial conversion, fused negacyclic
multiply-add, base-`2^b` bitshift digit extraction, Galois automorphisms, gadget dot products,
and RLWE key-switching over `Negacyclic (ZMod q) d`, together with unconditional equivalence
lemmas relating them to the specifications in
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`.

## Scope

This module supplies shared low-level `Vector (ZMod q) d` computational primitives and algebraic
equivalence proofs for `@[csimp]` RLWE backends (`RGSW`, `TFHE.Automorphic`,
`TFHE.WindowedAutomorphic`, `SchemeSwitch`, `MultiKey.Basic`, `MultiKey.TFHE`,
`SlotBatching.Linear`, and sibling RLWE schemes). No asymptotic runtime
theorems, security reductions, or `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.vecGetFn`: non-inlined coefficient lookup function backed by a `Vector`.
* `Cslib.Crypto.RLWE.polyToVec`, `Cslib.Crypto.RLWE.vecToPoly`: conversion between
  `Negacyclic R d` and flat `Vector R d` coefficient buffers.
* `Cslib.Crypto.RLWE.CtVec`, `Cslib.Crypto.RLWE.ctToVec`, `Cslib.Crypto.RLWE.vecToCt`,
  `Cslib.Crypto.RLWE.ctVecZero`, `Cslib.Crypto.RLWE.ctVecAdd`, `Cslib.Crypto.RLWE.kskToVec`:
  flat `Vector (ZMod q) d` ciphertext pairs, zero/addition helpers, and key-switching key
  materialization.
* `Cslib.Crypto.RLWE.negacyclicMulAddVec`, `Cslib.Crypto.RLWE.negacyclicMulVec`,
  `Cslib.Crypto.RLWE.ctVecMulAdd`, `Cslib.Crypto.RLWE.negacyclicMulMonomialVec`,
  `Cslib.Crypto.RLWE.ctVecMulMonomial`: fused negacyclic multiply-add, negacyclic multiplication,
  fused ciphertext-pair multiply-add, and single-pass shifted-index negacyclic monomial
  multiplication over `Vector (ZMod q) d`.
* `Cslib.Crypto.RLWE.polyDigitVec`, `Cslib.Crypto.RLWE.gadgetDotVec`,
  `Cslib.Crypto.RLWE.keySwitchVec`, `Cslib.Crypto.RLWE.galoisAutomorphVec`,
  `Cslib.Crypto.RLWE.automorphKeySwitchVec`, `Cslib.Crypto.RLWE.conjKeySwitchVec`: bitshift
  base-`2^b` digit extraction, gadget dot product, RLWE key-switching, unconditional Galois
  automorphism, unconditional automorphism key-switching, and conjugation key-switching over flat
  `Vector (ZMod q) d` buffers.

## Main results

* `Cslib.Crypto.RLWE.vecToPoly_negacyclicMulAddVec`,
  `Cslib.Crypto.RLWE.vecToPoly_negacyclicMulVec`, `Cslib.Crypto.RLWE.vecToCt_ctVecMulAdd`,
  `Cslib.Crypto.RLWE.vecToPoly_negacyclicMulMonomialVec`,
  `Cslib.Crypto.RLWE.vecToCt_ctVecMulMonomial`: correctness of fused multiply-add, negacyclic
  multiplication, and negacyclic monomial multiplication over `Vector (ZMod q) d`.
* `Cslib.Crypto.RLWE.vecToPoly_polyDigitVec`, `Cslib.Crypto.RLWE.vecToCt_gadgetDotVec`,
  `Cslib.Crypto.RLWE.vecToCt_keySwitchVec`, `Cslib.Crypto.RLWE.vecToPoly_galoisAutomorphVec`,
  `Cslib.Crypto.RLWE.vecToCt_automorphKeySwitchVec`,
  `Cslib.Crypto.RLWE.vecToCt_conjKeySwitchVec`: unconditional equivalence of bitshift digit
  extraction, gadget accumulation, key-switching, Galois automorphisms, automorphism
  key-switching, and conjugation key-switching with their polynomial specifications.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Negacyclic

/-- Non-inlined `Vector` lookup function used to expose flat `Vector` buffers as `Fin n → α`
closures without duplicating array creation under Lean arity lifting. -/
@[noinline, expose] def vecGetFn {α : Type*} {n : ℕ} (v : Vector α n) : Fin n → α :=
  fun i => v[i.val]

/-- Evaluating `vecGetFn v` at `i` returns `v[i.val]`. -/
@[simp] theorem vecGetFn_apply {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    vecGetFn v i = v[i.val] := rfl

/-- Materialize a `Negacyclic` polynomial into a flat coefficient `Vector`. -/
@[expose] def polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) : Vector R d :=
  Vector.ofFn p.coeffs

/-- Reconstruct a `Negacyclic` polynomial from a flat coefficient `Vector`. -/
@[expose] def vecToPoly {R : Type*} {d : ℕ} (v : Vector R d) : Negacyclic R d :=
  Negacyclic.ofCoeffs (vecGetFn v)

/-- Round-trip identity `vecToPoly (polyToVec p) = p`. -/
theorem vecToPoly_polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) :
    vecToPoly (polyToVec p) = p := by
  ext i
  simp only [vecToPoly, polyToVec, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn]

/-- Reconstructing a zero-replicated `Vector` yields the zero polynomial. -/
theorem vecToPoly_replicate_zero {R : Type*} [Zero R] {d : ℕ} :
    vecToPoly (Vector.replicate d (0 : R)) = 0 := by
  ext i
  simp only [vecToPoly, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_replicate,
    Negacyclic.coeffs_zero, Pi.zero_apply]

/-- Flat `Vector (ZMod q) d` pair representing an RLWE ciphertext `(mask, body)`. -/
abbrev CtVec (d q : ℕ) := Vector (ZMod q) d × Vector (ZMod q) d

/-- Materialize an RLWE ciphertext into a pair of flat coefficient `Vector`s. -/
@[expose] def ctToVec {d q : ℕ} (ct : Ciphertext d q) : CtVec d q :=
  (polyToVec ct.mask, polyToVec ct.body)

/-- Reconstruct an RLWE ciphertext from a pair of flat coefficient `Vector`s. -/
@[expose] def vecToCt {d q : ℕ} (v : CtVec d q) : Ciphertext d q :=
  ⟨vecToPoly v.1, vecToPoly v.2⟩

/-- Round-trip identity `vecToCt (ctToVec ct) = ct`. -/
theorem vecToCt_ctToVec {d q : ℕ} (ct : Ciphertext d q) :
    vecToCt (ctToVec ct) = ct :=
  materializeCiphertext_eq ct

/-- Zero ciphertext represented as a pair of zero-replicated coefficient `Vector`s. -/
@[expose] def ctVecZero (d q : ℕ) : CtVec d q :=
  (Vector.replicate d 0, Vector.replicate d 0)

/-- `ctVecZero` represents the zero RLWE ciphertext. -/
theorem vecToCt_ctVecZero {d q : ℕ} :
    vecToCt (ctVecZero d q) = 0 := by
  simp only [vecToCt, ctVecZero, vecToPoly_replicate_zero]
  rfl

/-- Componentwise addition of two flat `CtVec` ciphertext pairs. -/
@[expose] def ctVecAdd {d q : ℕ} (a b : CtVec d q) : CtVec d q :=
  (Vector.ofFn fun i : Fin d => a.1[i.val] + b.1[i.val],
   Vector.ofFn fun i : Fin d => a.2[i.val] + b.2[i.val])

/-- `ctVecAdd` matches addition on `Ciphertext d q`. -/
theorem vecToCt_ctVecAdd {d q : ℕ} (a b : CtVec d q) :
    vecToCt (ctVecAdd a b) = vecToCt a + vecToCt b := by
  apply Ciphertext.ext <;> ext i <;>
    simp only [vecToCt, ctVecAdd, vecToPoly, Ciphertext.mask_add, Ciphertext.body_add,
      Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn,
      Negacyclic.coeffs_add, Pi.add_apply]

/-- Fused negacyclic multiply-add `acc + a * b` over `Vector (ZMod q) d`. -/
@[expose] def negacyclicMulAddVec {d q : ℕ} (acc a b : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Vector.ofFn fun i : Fin d =>
    Fin.foldl d (fun s k =>
      s + (if h : k.val ≤ i.val then a[i.val - k.val]'(by omega)
        else -a[d + i.val - k.val]'(by omega)) * b[k.val]) acc[i.val]

/-- `negacyclicMulAddVec` matches `vecToPoly acc + vecToPoly a * vecToPoly b`. -/
theorem vecToPoly_negacyclicMulAddVec {d q : ℕ} (acc a b : Vector (ZMod q) d) :
    vecToPoly (negacyclicMulAddVec acc a b) = vecToPoly acc + vecToPoly a * vecToPoly b := by
  ext i
  simp only [vecToPoly, negacyclicMulAddVec, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply,
    Vector.getElem_ofFn, Cslib.ForMathlib.Fin.foldl_add, Negacyclic.coeffs_add, Pi.add_apply,
    Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]

/-- Materialized negacyclic polynomial multiplication over `Vector (ZMod q) d`. -/
@[expose] def negacyclicMulVec {d q : ℕ} (a b : Vector (ZMod q) d) : Vector (ZMod q) d :=
  negacyclicMulAddVec (Vector.replicate d 0) a b

/-- `negacyclicMulVec` matches multiplication in `Negacyclic (ZMod q) d`. -/
theorem vecToPoly_negacyclicMulVec {d q : ℕ} (a b : Vector (ZMod q) d) :
    vecToPoly (negacyclicMulVec a b) = vecToPoly a * vecToPoly b := by
  rw [negacyclicMulVec, vecToPoly_negacyclicMulAddVec, vecToPoly_replicate_zero, zero_add]

/-- Fused ciphertext multiply-add `acc + u * rhs` over flat `CtVec` pairs. -/
@[expose] def ctVecMulAdd {d q : ℕ} (acc : CtVec d q) (u : Vector (ZMod q) d)
    (rhs : CtVec d q) : CtVec d q :=
  (negacyclicMulAddVec acc.1 u rhs.1, negacyclicMulAddVec acc.2 u rhs.2)

/-- `ctVecMulAdd` matches `vecToCt acc + (vecToCt rhs).mulConst (vecToPoly u)`. -/
theorem vecToCt_ctVecMulAdd {d q : ℕ} (acc : CtVec d q) (u : Vector (ZMod q) d)
    (rhs : CtVec d q) :
    vecToCt (ctVecMulAdd acc u rhs) = vecToCt acc + (vecToCt rhs).mulConst (vecToPoly u) := by
  apply Ciphertext.ext <;>
    simp only [vecToCt, ctVecMulAdd, Ciphertext.mask_add, Ciphertext.body_add, Ciphertext.mulConst,
      vecToPoly_negacyclicMulAddVec]

/-- Multiply a `Vector (ZMod q) d` polynomial by the negacyclic monomial `X^e` via a single
shifted-index pass (intended for `O(d)` compiled execution; no runtime bound is proved). -/
@[expose] def negacyclicMulMonomialVec {d q : ℕ} (e : ℕ) (v : Vector (ZMod q) d) :
    Vector (ZMod q) d :=
  if hd : d = 0 then v
  else
    let r := e % d
    let flip := (e / d) % 2 == 1
    Vector.ofFn fun i : Fin d =>
      let val :=
        if h : r ≤ i.val then v[i.val - r]'(by omega)
        else -v[d + i.val - r]'(by omega)
      if flip then -val else val

/-- `negacyclicMulMonomialVec` matches multiplication by `negacyclicMonomial e`. -/
theorem vecToPoly_negacyclicMulMonomialVec {d q : ℕ} (e : ℕ) (v : Vector (ZMod q) d) :
    vecToPoly (negacyclicMulMonomialVec e v) = negacyclicMonomial e * vecToPoly v := by
  ext i
  have hne : d ≠ 0 := (Fin.pos i).ne'
  have hpow : (-1 : ZMod q) ^ (e / d) = (-1 : ZMod q) ^ (e / d % 2) :=
    neg_one_pow_eq_pow_mod_two _
  rw [coeffs_negacyclicMonomial_mul]
  simp only [negacyclicMulMonomialVec, hne, ↓reduceDIte, vecToPoly, Negacyclic.coeffs_ofCoeffs,
    vecGetFn_apply, Vector.getElem_ofFn]
  rcases Nat.mod_two_eq_zero_or_one (e / d) with hpar | hpar <;>
    by_cases h : e % d ≤ i.val <;>
    simp [h, pow_succ, hpow, hpar]

/-- Multiply a materialized ciphertext `CtVec d q` by the negacyclic monomial `X^e` via a single
shifted-index pass per component (intended for `O(d)` compiled execution; no runtime bound is
proved). -/
@[expose] def ctVecMulMonomial {d q : ℕ} (e : ℕ) (c : CtVec d q) : CtVec d q :=
  (negacyclicMulMonomialVec e c.1, negacyclicMulMonomialVec e c.2)

/-- `ctVecMulMonomial` matches `Ciphertext.mulConst (negacyclicMonomial e)`. -/
theorem vecToCt_ctVecMulMonomial {d q : ℕ} (e : ℕ) (c : CtVec d q) :
    vecToCt (ctVecMulMonomial e c) = (vecToCt c).mulConst (negacyclicMonomial e) := by
  simp only [ctVecMulMonomial, vecToCt, Ciphertext.mulConst, vecToPoly_negacyclicMulMonomialVec]

/-- Extract the base-`2^b` digit vector at bit offset `shift` from a `Vector (ZMod q) d`,
hoisting the bitmask `2 ^ b - 1` outside the coefficient loop. -/
@[expose] def polyDigitVec {d q : ℕ} (b shift : ℕ) (a : Vector (ZMod q) d) : Vector (ZMod q) d :=
  let maskB := 2 ^ b - 1
  Vector.ofFn fun i : Fin d => (((a[i.val].val >>> shift) &&& maskB : ℕ) : ZMod q)

/-- `polyDigitVec` matches `castPoly (polyDecomp b ℓ (vecToPoly a) j)` at `shift = j.val * b`. -/
theorem vecToPoly_polyDigitVec {d q ℓ : ℕ} (b : ℕ) (a : Vector (ZMod q) d) (j : Fin ℓ) :
    vecToPoly (polyDigitVec b (j.val * b) a) = castPoly (polyDecomp b ℓ (vecToPoly a) j) := by
  ext i
  simp only [vecToPoly, polyDigitVec, castPoly, coeffs_mapPoly, coeffs_polyDecomp,
    Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_ofFn, Int.coe_castRingHom,
    Int.cast_natCast, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

/-- Materialize an RLWE key-switching key as a `Vector` of flat `CtVec` pairs. -/
@[expose] def kskToVec {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) : Vector (CtVec d q) ℓ :=
  Vector.ofFn fun j => ctToVec (ksk.entries j)

/-- Fused gadget dot product `∑ j, polyDigitVec b (j * b) a * ks[j]` over flat `CtVec` pairs. -/
@[expose] def gadgetDotVec {d q ℓ : ℕ} (b : ℕ) (a : Vector (ZMod q) d)
    (ks : Vector (CtVec d q) ℓ) : CtVec d q :=
  Fin.foldl ℓ (fun acc j =>
    ctVecMulAdd acc (polyDigitVec b (j.val * b) a) ks[j.val]) (ctVecZero d q)

/-- `gadgetDotVec` matches the base-`2^b` gadget linear combination of `f`. -/
theorem vecToCt_gadgetDotVec {d q ℓ : ℕ} (b : ℕ) (a : Vector (ZMod q) d)
    (f : Fin ℓ → Ciphertext d q) :
    vecToCt (gadgetDotVec b a (Vector.ofFn fun j => ctToVec (f j))) =
      ⟨∑ j : Fin ℓ, castPoly (polyDecomp b ℓ (vecToPoly a) j) * (f j).mask,
       ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ (vecToPoly a) j) * (f j).body⟩ := by
  have hfold := Cslib.ForMathlib.Fin.map_foldl_add
    (M := Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
    (fun c : CtVec d q => ((vecToCt c).mask, (vecToCt c).body))
    (fun acc j =>
      ctVecMulAdd acc (polyDigitVec b (j.val * b) a) (Vector.ofFn fun j => ctToVec (f j))[j.val])
    (fun j =>
      (castPoly (polyDecomp b ℓ (vecToPoly a) j) * (f j).mask,
       castPoly (polyDecomp b ℓ (vecToPoly a) j) * (f j).body))
    (fun acc j => by
      rw [vecToCt_ctVecMulAdd]
      simp only [Vector.getElem_ofFn, Fin.eta, vecToCt_ctToVec, vecToPoly_polyDigitVec,
        Ciphertext.mask_add, Ciphertext.body_add, Ciphertext.mulConst, Prod.mk_add_mk])
    (ctVecZero d q)
  apply Ciphertext.ext
  · simpa only [gadgetDotVec, vecToCt_ctVecZero, Ciphertext.mask_zero, Prod.fst_add,
      Prod.fst_sum, zero_add] using congrArg Prod.fst hfold
  · simpa only [gadgetDotVec, vecToCt_ctVecZero, Ciphertext.body_zero, Prod.snd_add,
      Prod.snd_sum, zero_add] using congrArg Prod.snd hfold

/-- Materialized base-`2^b` RLWE key-switching over flat `CtVec` pairs. -/
@[expose] def keySwitchVec {d q ℓ : ℕ} (b : ℕ)
    (ksk : Vector (CtVec d q) ℓ) (ct : CtVec d q) : CtVec d q :=
  let sums := gadgetDotVec b ct.1 ksk
  (Vector.ofFn fun i : Fin d => -sums.1[i.val],
   Vector.ofFn fun i : Fin d => ct.2[i.val] - sums.2[i.val])

/-- `keySwitchVec` matches `keySwitch` unconditionally. -/
theorem vecToCt_keySwitchVec {d q ℓ : ℕ} (b : ℕ) (ksk : KeySwitchKey d q ℓ) (ct : CtVec d q) :
    vecToCt (keySwitchVec b (kskToVec ksk) ct) = keySwitch b ℓ ksk (vecToCt ct) := by
  have hs := vecToCt_gadgetDotVec b ct.1 ksk.entries
  simp only [vecToCt, Ciphertext.mk.injEq] at hs
  apply Ciphertext.ext
  · ext i
    have hmi := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) hs.1
    simpa only [vecToCt, keySwitchVec, kskToVec, vecToPoly, Negacyclic.coeffs_ofCoeffs,
      vecGetFn_apply, Vector.getElem_ofFn, Negacyclic.coeffs_neg, Pi.neg_apply,
      keySwitch, keySwitchWith] using congrArg (- ·) hmi
  · ext i
    have hbi := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) hs.2
    simpa only [vecToCt, keySwitchVec, kskToVec, vecToPoly, Negacyclic.coeffs_ofCoeffs,
      vecGetFn_apply, Vector.getElem_ofFn, Negacyclic.coeffs_sub, Pi.sub_apply,
      keySwitch, keySwitchWith] using congrArg (ct.2[i.val] - ·) hbi

/-- Unconditional materialized Galois automorphism `τ_k` over `Vector (ZMod q) d`. -/
@[expose] def galoisAutomorphVec {d q : ℕ} (k : ℕ) (v : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Fin.foldl d (fun acc j =>
    let prod := j.val * k
    let hidx : prod % d < d := Nat.mod_lt prod (Nat.zero_lt_of_lt j.isLt)
    let idx := prod % d
    let term := if (prod / d) % 2 = 0 then v[j.val] else -v[j.val]
    acc.set idx (acc[idx]'hidx + term) hidx)
    (Vector.replicate d 0)

/-- `galoisAutomorphVec` matches `galoisAutomorph` for odd `k` without requiring `0 < d`. -/
theorem vecToPoly_galoisAutomorphVec {d q : ℕ} (k : ℕ) (hk : Odd k) (v : Vector (ZMod q) d) :
    vecToPoly (galoisAutomorphVec k v) = galoisAutomorph k hk (vecToPoly v) := by
  have hstep (acc : Vector (ZMod q) d) (j : Fin d) :
      vecToPoly (acc.set (j.val * k % d)
        (acc[j.val * k % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) +
          if j.val * k / d % 2 = 0 then v[j.val] else -v[j.val])
        (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) =
      vecToPoly acc + v[j.val] • negacyclicMonomial (j.val * k) := by
    ext i
    simp only [vecToPoly, Negacyclic.coeffs_ofCoeffs, vecGetFn_apply, Vector.getElem_set,
      Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      coeffs_negacyclicMonomial]
    by_cases h : j.val * k % d = i.val
    · rw [ite_eq_left h, ite_eq_left h]
      rcases Nat.mod_two_eq_zero_or_one (j.val * k / d) with h0 | h1
      · simp only [h, h0, ↓reduceIte, Even.neg_one_pow (Nat.even_iff.mpr h0), mul_one]
      · simp only [h, h1, one_ne_zero, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr h1),
          mul_neg_one]
    · simp only [ite_eq_right h, mul_zero, add_zero]
  rw [galoisAutomorphVec, Cslib.ForMathlib.Fin.map_foldl_add vecToPoly _ _ hstep,
    vecToPoly_replicate_zero, zero_add, galoisAutomorph_apply]
  rfl

/-- Unconditional materialized automorphism key-switch over flat `CtVec` pairs. -/
@[expose] def automorphKeySwitchVec {d q ℓ : ℕ} (b : ℕ) (k : ℕ)
    (ksk : Vector (CtVec d q) ℓ) (ct : CtVec d q) : CtVec d q :=
  keySwitchVec b ksk (galoisAutomorphVec k ct.1, galoisAutomorphVec k ct.2)

/-- `automorphKeySwitchVec` matches `automorphKeySwitch` for odd `k` without requiring `0 < d`. -/
theorem vecToCt_automorphKeySwitchVec {d q ℓ : ℕ} (b : ℕ) (k : ℕ) (hk : Odd k)
    (ksk : KeySwitchKey d q ℓ) (ct : CtVec d q) :
    vecToCt (automorphKeySwitchVec b k (kskToVec ksk) ct) =
      automorphKeySwitch b ℓ k hk ksk (vecToCt ct) := by
  rw [automorphKeySwitchVec, vecToCt_keySwitchVec, automorphKeySwitch]
  congr 1
  simp only [vecToCt, Ciphertext.mapAut, vecToPoly_galoisAutomorphVec k hk]

/-- Unconditional materialized conjugation (`τ_{2 * d - 1}`) key-switch over flat `CtVec` pairs. -/
@[expose] def conjKeySwitchVec {d q ℓ : ℕ} (b : ℕ)
    (ksk : Vector (CtVec d q) ℓ) (ct : CtVec d q) : CtVec d q :=
  automorphKeySwitchVec b (2 * d - 1) ksk ct

/-- `conjKeySwitchVec` matches `automorphKeySwitch` at `k = 2 * d - 1`. -/
theorem vecToCt_conjKeySwitchVec {d q ℓ : ℕ} (b : ℕ) (hk : Odd (2 * d - 1))
    (ksk : KeySwitchKey d q ℓ) (ct : CtVec d q) :
    vecToCt (conjKeySwitchVec b (kskToVec ksk) ct) =
      automorphKeySwitch b ℓ (2 * d - 1) hk ksk (vecToCt ct) :=
  vecToCt_automorphKeySwitchVec b (2 * d - 1) hk ksk ct

end Cslib.Crypto.RLWE
