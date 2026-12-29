/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.RealizePPT

/-!
# Bounded brute-force discrete logarithm in prime-order and pairing target groups

Provides an executable, uniform polynomial-time (in unary bound `B`) brute-force discrete logarithm
solver over the symmetric integer window `[-B, B]`, first generically on any
`PrimeOrderGroupFamily` (`PrimeOrderGroupFamily.boundedDLog`) and then specialized to the target
group `GT` of a `PairingGroupFamily` (`PairingGroupFamily.boundedDLogGT`).

This primitive supports decryption in pairing-based inner-product and partially-hiding functional
encryption schemes (e.g., [JainLinSahai2021], Appendix B, p. 40), where pairing decryption recovers
an encoded target group element `z • gT` with polynomially bounded integer exponent `|z| ≤ B` and
extracts `z` by exhaustive search over `[-B, B]`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog`: executable brute-force discrete logarithm over
  `[-B, B]` on encoded elements of a prime-order group family.
* `Cslib.Crypto.PairingGroupFamily.boundedDLogGT`: specialization of `boundedDLog` to the target
  group `P.GT.toFamily`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_sound`: every `some z` output satisfies `|z| ≤ B`
  and `target = F.encode d ((z : ZMod (F.order d)) • F.generator d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_eq_none_iff`: `boundedDLog` returns `none` if and
  only if no integer `z` with `|z| ≤ B` realizes `target`.
* `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_encode_smul`,
  `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_encode_zsmul`: exact recovery of `some z` for
  every `|z| ≤ B` whenever `2 * B < F.order d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_zero`: exact `B = 0` boundary equation.
* `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_eq_none_of_gt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.boundedDLog_eq_none_of_not_mem_range`: out-of-range and
  non-canonical word `none` characterizations.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_boundedDLog`: uniform polynomial-time
  certificate for `boundedDLog` with unary `B : encUnary` and signed binary output
  `encSilentOption encIntBin`.
* `Cslib.Crypto.PairingGroupFamily.boundedDLogGT_sound`,
  `Cslib.Crypto.PairingGroupFamily.boundedDLogGT_encode_smul`,
  `Cslib.Crypto.PairingGroupFamily.boundedDLogGT_pairEncoded_smul`,
  `Cslib.Crypto.PairingGroupFamily.boundedDLogGT_zero`,
  `Cslib.Crypto.PairingGroupFamily.boundedDLogGT_eq_none_iff`,
  `Cslib.Crypto.PairingGroupFamily.boundedDLogGT_eq_none_of_gt`,
  `Cslib.Crypto.PairingGroupFamily.computableInPolyTime_boundedDLogGT`: target-group `GT`
  correctness, pairing-product recovery, boundary lemmas, and polynomial-time certificate.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], Appendix B, p. 40 (arXiv:2008.09317v1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4, p. 625.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Executable brute-force discrete logarithm over `[-B, B]` on encoded elements of `F.Carrier d`:
first searches `k ∈ {0, …, B}` for `k • g`, and if not found searches `k ∈ {0, …, B - 1}` for
`-(k + 1) • g = (k + 1) • (-g)`. Returns `some z` with `|z| ≤ B` on match, or `none` if no
exponent in `[-B, B]` matches `target`. -/
@[expose] def boundedDLog (d : F.Desc) (B : ℕ) (target : List Bool) : Option ℤ :=
  let gWord := F.encode d (F.generator d)
  ((List.range (B + 1)).find? fun k => decide (F.smul (d, k, gWord) = target)).elim
    (((List.range B).find? fun k =>
        decide (F.smul (d, k + 1, F.encodeGroupNeg d gWord) = target)).map Int.negSucc)
    (fun k => some (k : ℤ))

private theorem smul_neg_generator_eq (d : F.Desc) (k : ℕ) :
    F.smul (d, k + 1, F.encodeGroupNeg d (F.encode d (F.generator d))) =
      F.encode d (((Int.negSucc k : ℤ) : ZMod (F.order d)) • F.generator d) := by
  rw [F.encodeGroupNeg_encode, F.smul_encode, smul_neg, ← neg_smul]
  congr 2
  rw [Int.negSucc_eq]
  push_cast
  rfl

private theorem intCast_zmod_injective_on_window {q B : ℕ} (hBq : 2 * B < q)
    {x y : ℤ} (hx : |x| ≤ (B : ℤ)) (hy : |y| ≤ (B : ℤ))
    (heq : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have hsub : ((x - y : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, heq, sub_self]
  have hdvd : (q : ℤ) ∣ x - y := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) q).mp hsub
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have habs : (x - y).natAbs < q := by omega
  have hdvdNat : q ∣ (x - y).natAbs := Int.natCast_dvd.mp hdvd
  have hzero : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdNat habs
  omega

/-- **Soundness of `boundedDLog`**: whenever `F.boundedDLog d B target = some z`, `|z| ≤ B` and
`target` equals `F.encode d ((z : ZMod (F.order d)) • F.generator d)`. -/
theorem boundedDLog_sound {d : F.Desc} {B : ℕ} {target : List Bool} {z : ℤ}
    (h : F.boundedDLog d B target = some z) :
    |z| ≤ (B : ℤ) ∧ target = F.encode d ((z : ZMod (F.order d)) • F.generator d) := by
  unfold boundedDLog at h
  dsimp only at h
  cases hpos : (List.range (B + 1)).find?
      (fun k => decide (F.smul (d, k, F.encode d (F.generator d)) = target)) with
  | some k =>
    rw [hpos, Option.elim_some, Option.some.injEq] at h
    subst h
    have hmem : k < B + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hpos)
    have heq : F.smul (d, k, F.encode d (F.generator d)) = target := by
      simpa using List.find?_some hpos
    rw [F.smul_encode] at heq
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, by simpa only [Int.cast_natCast] using heq.symm⟩
  | none =>
    rw [hpos, Option.elim_none] at h
    cases hneg : (List.range B).find?
        (fun k => decide (F.smul (d, k + 1,
          F.encodeGroupNeg d (F.encode d (F.generator d))) = target)) with
    | none => rw [hneg] at h; cases h
    | some k =>
      rw [hneg, Option.map_some, Option.some.injEq] at h
      subst h
      have hmem : k < B := List.mem_range.mp (List.mem_of_find?_eq_some hneg)
      have heq : F.smul (d, k + 1, F.encodeGroupNeg d (F.encode d (F.generator d))) = target := by
        simpa using List.find?_some hneg
      rw [F.smul_neg_generator_eq] at heq
      exact ⟨abs_le.mpr ⟨by omega, by omega⟩, heq.symm⟩

/-- **`boundedDLog` returns `none` iff no integer in `[-B, B]` hits `target`**. -/
theorem boundedDLog_eq_none_iff (d : F.Desc) (B : ℕ) (target : List Bool) :
    F.boundedDLog d B target = none ↔
      ∀ z : ℤ, |z| ≤ (B : ℤ) → target ≠ F.encode d ((z : ZMod (F.order d)) • F.generator d) := by
  constructor
  · intro hnone z hz heq
    unfold boundedDLog at hnone
    dsimp only at hnone
    have hz' := abs_le.mp hz
    cases hpos : (List.range (B + 1)).find?
        (fun k => decide (F.smul (d, k, F.encode d (F.generator d)) = target)) with
    | some k => simp [hpos] at hnone
    | none =>
      rw [hpos, Option.elim_none, Option.map_eq_none_iff] at hnone
      cases z with
      | ofNat k =>
        rw [Int.ofNat_eq_natCast] at hz'
        have hk : k ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
        have hfalse := List.find?_eq_none.mp hpos k hk
        simp only [decide_eq_true_eq, F.smul_encode] at hfalse
        exact hfalse (by simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using heq.symm)
      | negSucc k =>
        have hk : k ∈ List.range B := List.mem_range.mpr (by omega)
        have hfalse := List.find?_eq_none.mp hnone k hk
        simp only [decide_eq_true_eq, F.smul_neg_generator_eq] at hfalse
        exact hfalse heq.symm
  · intro hmiss
    cases h : F.boundedDLog d B target with
    | none => rfl
    | some z =>
      obtain ⟨hz, htarget⟩ := F.boundedDLog_sound h
      exact (hmiss z hz htarget).elim

/-- **Exact recovery of `boundedDLog`**: whenever `2 * B < F.order d` and `|z| ≤ B`,
`F.boundedDLog d B (F.encode d ((z : ZMod (F.order d)) • F.generator d)) = some z`. -/
@[scoped grind =]
theorem boundedDLog_encode_smul {d : F.Desc} {B : ℕ} (hBq : 2 * B < F.order d)
    {z : ℤ} (hz : |z| ≤ (B : ℤ)) :
    F.boundedDLog d B (F.encode d ((z : ZMod (F.order d)) • F.generator d)) = some z := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  cases h : F.boundedDLog d B (F.encode d ((z : ZMod (F.order d)) • F.generator d)) with
  | none =>
    exact ((F.boundedDLog_eq_none_iff d B _).mp h z hz rfl).elim
  | some z' =>
    obtain ⟨hz', htarget⟩ := F.boundedDLog_sound h
    have hsmul := F.encode_injective d htarget
    have hmod := F.smul_generator_injective d hsmul
    exact congrArg some (intCast_zmod_injective_on_window hBq hz' hz hmod.symm)

/-- Exact recovery stated with integer `zsmul` (`z • F.generator d`). -/
theorem boundedDLog_encode_zsmul {d : F.Desc} {B : ℕ} (hBq : 2 * B < F.order d)
    {z : ℤ} (hz : |z| ≤ (B : ℤ)) :
    F.boundedDLog d B (F.encode d (z • F.generator d)) = some z := by
  simpa only [Int.cast_smul_eq_zsmul] using F.boundedDLog_encode_smul hBq hz

/-- **Boundary `B = 0`**: `boundedDLog d 0 target` returns `some 0` iff `target = F.encode d 0`,
and `none` otherwise. -/
@[simp, scoped grind =]
theorem boundedDLog_zero (d : F.Desc) (target : List Bool) :
    F.boundedDLog d 0 target = if target = F.encode d 0 then some 0 else none := by
  by_cases h : target = F.encode d 0
  · subst h
    have h0 : (0 : F.Carrier d) = ((0 : ℤ) : ZMod (F.order d)) • F.generator d := by simp
    rw [ite_eq_left rfl, h0]
    exact F.boundedDLog_encode_smul (by have := (F.prime_order d).pos; omega) (by norm_num)
  · rw [ite_eq_right h, F.boundedDLog_eq_none_iff]
    intro z hz
    have hz' := abs_le.mp hz
    have hz0 : z = 0 := by omega
    subst hz0
    simpa only [Int.cast_zero, zero_smul] using h

/-- **Out-of-range `none`**: if `z` lies outside `[-B, B]` and does not wrap modulo `F.order d`
into `[-B, B]` (`B < z.natAbs` and `z.natAbs + B < F.order d`), `boundedDLog` returns `none`. -/
theorem boundedDLog_eq_none_of_gt {d : F.Desc} {B : ℕ} {z : ℤ}
    (hgt : B < z.natAbs) (hnowrap : z.natAbs + B < F.order d) :
    F.boundedDLog d B (F.encode d ((z : ZMod (F.order d)) • F.generator d)) = none := by
  rw [F.boundedDLog_eq_none_iff]
  intro y hy heq
  have hy' := abs_le.mp hy
  have hmod : (z : ZMod (F.order d)) = (y : ZMod (F.order d)) :=
    F.smul_generator_injective d (F.encode_injective d heq)
  have hdvd : (F.order d : ℤ) ∣ z - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z - y) (F.order d)).mp
      (by rw [Int.cast_sub, hmod, sub_self])
  have hdvdNat : F.order d ∣ (z - y).natAbs := Int.natCast_dvd.mp hdvd
  have hlt : (z - y).natAbs < F.order d := by omega
  have hzero : (z - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdNat hlt
  omega

/-- Any word outside `Set.range (F.encode d)` returns `none` from `boundedDLog`. -/
theorem boundedDLog_eq_none_of_not_mem_range {d : F.Desc} {B : ℕ} {target : List Bool}
    (h : target ∉ Set.range (F.encode d)) : F.boundedDLog d B target = none := by
  rw [F.boundedDLog_eq_none_iff]
  intro z _ heq
  exact h ⟨_, heq.symm⟩

/-- **Polynomial-time certificate for `boundedDLog`** with unary bound `B : encUnary` and signed
binary output `encSilentOption encIntBin`. -/
@[fun_prop] theorem computableInPolyTime_boundedDLog {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {B : α → ℕ} {target : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hB : ComputableInPolyTime B encIn encUnary)
    (htarget : ComputableInPolyTime target encIn encBits) :
    ComputableInPolyTime (fun a => F.boundedDLog (d a) (B a) (target a))
      encIn (encSilentOption encIntBin) := by
  have hposTest : ComputableInPolyTime
      (fun p : α × ℕ => decide (F.smul (d p.1, p.2, F.encode (d p.1) (F.generator (d p.1))) =
        target p.1))
      (encProd encIn encNat) encBool := by
    have h1 := hd.comp (ComputableInPolyTime.fst encIn encNat)
    have h2 := ComputableInPolyTime.snd encIn encNat
    have h3 := htarget.comp (ComputableInPolyTime.fst encIn encNat)
    realize_ppt
  have hpos : ComputableInPolyTime
      (fun a => (List.range (B a + 1)).find? fun k =>
        decide (F.smul (d a, k, F.encode (d a) (F.generator (d a))) = target a))
      encIn (encSilentOption encNat) :=
    ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range_binary' (hB.unary_add' (.const 1))) hposTest
  have hnegTest : ComputableInPolyTime
      (fun p : α × ℕ => decide (F.smul (d p.1, p.2 + 1,
        F.encodeGroupNeg (d p.1) (F.encode (d p.1) (F.generator (d p.1)))) = target p.1))
      (encProd encIn encNat) encBool := by
    have h1 := hd.comp (ComputableInPolyTime.fst encIn encNat)
    have h2 := (ComputableInPolyTime.snd encIn encNat).binary_add' (.const 1)
    have h3 := htarget.comp (ComputableInPolyTime.fst encIn encNat)
    realize_ppt
  have hneg : ComputableInPolyTime
      (fun a => (List.range (B a)).find? fun k =>
        decide (F.smul (d a, k + 1,
          F.encodeGroupNeg (d a) (F.encode (d a) (F.generator (d a)))) = target a))
      encIn (encSilentOption encNat) :=
    ComputableInPolyTime.findWithInput (ComputableInPolyTime.range_binary' hB) hnegTest
  have hnegSucc : ComputableInPolyTime (fun p : α × ℕ => Int.negSucc p.2)
      (encProd encIn encNat) encIntBin :=
    (ComputableInPolyTime.intBin_neg.comp
      (ComputableInPolyTime.intBin_natCast.comp
        ((ComputableInPolyTime.snd encIn encNat).binary_add' (.const 1)))).of_enc_eq fun p =>
      congrArg encIntBin (Int.negSucc_eq p.2).symm
  have hnegMapped : ComputableInPolyTime
      (fun a => ((List.range (B a)).find? fun k =>
        decide (F.smul (d a, k + 1,
          F.encodeGroupNeg (d a) (F.encode (d a) (F.generator (d a)))) = target a)).map
          Int.negSucc)
      encIn (encSilentOption encIntBin) :=
    hneg.optionMapWithInput hnegSucc
  have hposBody : ComputableInPolyTime (fun p : α × ℕ => some (p.2 : ℤ))
      (encProd encIn encNat) (encSilentOption encIntBin) :=
    (ComputableInPolyTime.optionSome encIntBin).comp
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encIn encNat))
  exact hpos.optionElimWithInput hnegMapped hposBody

end PrimeOrderGroupFamily

/-! ### Target-group `GT` specialization for `PairingGroupFamily` -/

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Executable brute-force discrete logarithm in the target group `P.GT` over `[-B, B]`
([JainLinSahai2021], Appendix B, p. 40). -/
@[expose] def boundedDLogGT (d : P.G₀.Desc) (B : ℕ) (target : List Bool) : Option ℤ :=
  P.GT.toFamily.boundedDLog d B target

/-- Soundness of `boundedDLogGT`: every `some z` output satisfies `|z| ≤ B` and
`target = P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d)`. -/
theorem boundedDLogGT_sound {d : P.G₀.Desc} {B : ℕ} {target : List Bool} {z : ℤ}
    (h : P.boundedDLogGT d B target = some z) :
    |z| ≤ (B : ℤ) ∧ target = P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d) :=
  P.GT.toFamily.boundedDLog_sound h

/-- `boundedDLogGT` returns `none` iff no integer `z` with `|z| ≤ B` matches `target`. -/
theorem boundedDLogGT_eq_none_iff (d : P.G₀.Desc) (B : ℕ) (target : List Bool) :
    P.boundedDLogGT d B target = none ↔
      ∀ z : ℤ, |z| ≤ (B : ℤ) →
        target ≠ P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d) :=
  P.GT.toFamily.boundedDLog_eq_none_iff d B target

/-- Exact target-group recovery whenever `2 * B < P.G₀.order d` and `|z| ≤ B`. -/
@[scoped grind =]
theorem boundedDLogGT_encode_smul {d : P.G₀.Desc} {B : ℕ} (hBq : 2 * B < P.G₀.order d)
    {z : ℤ} (hz : |z| ≤ (B : ℤ)) :
    P.boundedDLogGT d B (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d)) =
      some z :=
  P.GT.toFamily.boundedDLog_encode_smul hBq hz

/-- Exact target-group recovery stated with integer `zsmul` (`z • P.GT.generator d`). -/
theorem boundedDLogGT_encode_zsmul {d : P.G₀.Desc} {B : ℕ} (hBq : 2 * B < P.G₀.order d)
    {z : ℤ} (hz : |z| ≤ (B : ℤ)) :
    P.boundedDLogGT d B (P.GT.encode d (z • P.GT.generator d)) = some z :=
  P.GT.toFamily.boundedDLog_encode_zsmul hBq hz

/-- **Pairing-product discrete-log recovery**: applying `boundedDLogGT` to the encoded pairing
`P.pairEncoded (d, P.G₀.encode d (α • g₀), P.G₁.encode d (β • g₁))` recovers `some z` whenever
`α * β = (z : ZMod (P.G₀.order d))`, `|z| ≤ B`, and `2 * B < P.G₀.order d`. -/
theorem boundedDLogGT_pairEncoded_smul {d : P.G₀.Desc} {B : ℕ} (hBq : 2 * B < P.G₀.order d)
    {α β : ZMod (P.G₀.order d)} {z : ℤ} (hz : |z| ≤ (B : ℤ)) (hprod : α * β = z) :
    P.boundedDLogGT d B
      (P.pairEncoded (d, P.G₀.encode d (α • P.G₀.generator d),
        P.G₁.encode d (β • P.G₁.generator d))) = some z := by
  rw [P.pairEncoded_smul_generator_smul_generator, hprod]
  exact P.boundedDLogGT_encode_smul hBq hz

/-- Boundary `B = 0` equation for `boundedDLogGT`. -/
@[simp, scoped grind =]
theorem boundedDLogGT_zero (d : P.G₀.Desc) (target : List Bool) :
    P.boundedDLogGT d 0 target = if target = P.GT.encode d 0 then some 0 else none :=
  P.GT.toFamily.boundedDLog_zero d target

/-- Out-of-range target exponents return `none` from `boundedDLogGT`. -/
theorem boundedDLogGT_eq_none_of_gt {d : P.G₀.Desc} {B : ℕ} {z : ℤ}
    (hgt : B < z.natAbs) (hnowrap : z.natAbs + B < P.G₀.order d) :
    P.boundedDLogGT d B (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d)) = none :=
  P.GT.toFamily.boundedDLog_eq_none_of_gt hgt hnowrap

/-- Non-canonical target words outside `Set.range (P.GT.encode d)` return `none`. -/
theorem boundedDLogGT_eq_none_of_not_mem_range {d : P.G₀.Desc} {B : ℕ} {target : List Bool}
    (h : target ∉ Set.range (P.GT.encode d)) : P.boundedDLogGT d B target = none :=
  P.GT.toFamily.boundedDLog_eq_none_of_not_mem_range h

/-- **Polynomial-time certificate for `boundedDLogGT`** with unary bound `B : encUnary` and signed
binary output `encSilentOption encIntBin`. -/
@[fun_prop] theorem computableInPolyTime_boundedDLogGT {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {B : α → ℕ} {target : α → List Bool}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hB : ComputableInPolyTime B encIn encUnary)
    (htarget : ComputableInPolyTime target encIn encBits) :
    ComputableInPolyTime (fun a => P.boundedDLogGT (d a) (B a) (target a))
      encIn (encSilentOption encIntBin) :=
  P.GT.toFamily.computableInPolyTime_boundedDLog hd hB htarget

end PairingGroupFamily

end Cslib.Crypto
