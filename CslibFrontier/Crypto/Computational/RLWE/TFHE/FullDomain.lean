/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TFHE Full-Domain Programmable Bootstrapping (`fullDomainPBS`)

Formalizes deterministic algebraic full-domain programmable bootstrapping over `ZMod (2 * d) →
ZMod q` without the `IsNegacyclicLUT` restriction (`f (x + d) = -f x`) or the 1-bit padding
requirement (background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Negacyclic half-circle splitting** (`negacyclicLo`, `negacyclicHi`,
   `isNegacyclicLUT_negacyclicLo`, `isNegacyclicLUT_negacyclicHi`, `negacyclicSplit_eq`): splits an
   arbitrary lookup table `f : ZMod (2 * d) → ZMod q` into two negacyclic tables agreeing with `f`
   on `[0, d)` and `[d, 2 * d)` respectively.
2. **Full-domain PBS** (`fullDomainPBS`, `fullDomainPBSNoiseBound`,
   `rgswCMux_circuitBootstrap_zero_mask`, `fullDomainPBS_phase_of_pfksBody`, `fullDomainPBS_phase`,
   `fullDomainPBS_correct`, `fullDomainPBS_decode_correct`): composes a sign-extracting blind
   rotation (`constSignLUT`), one `circuitBootstrap` call (requiring `Odd q`), one `rgswCMux`
   selecting between `⟨0, testPoly (negacyclicHi d q f)⟩` and `⟨0, testPoly (negacyclicLo d q f)⟩`
   (which annihilates `c_bit.maskPart`, avoiding `S` and `pfksMask` bounds), and one
   encrypted-accumulator `blindRotateAcc` followed by `sampleExtract` and `lweKeySwitch`, yielding
   an input-independent output noise bound and rounded `ZMod.modulusSwitch p` decoding.

## Scope

All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
bounds over `Negacyclic (ZMod q) d`. `fullDomainPBS` removes the `IsNegacyclicLUT` / padding-bit
restriction by binding `let ct_ms := lweModSwitch (2 * d) ct` once, invoking `blindRotate` (with
`constSignLUT d q (q / 4)`), `sampleExtract`, `lweKeySwitch`, `circuitBootstrap` (requiring
`Odd q`), `rgswCMux`, `blindRotateAcc`, and a final `sampleExtract` + `lweKeySwitch`; no standalone
runtime cost certificate is claimed. By contrast,
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean` provides `pbs` restricted to `IsNegacyclicLUT`,
`CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrap.lean` provides `circuitBootstrap`
and `circuitBootstrap_cmuxTree_correct`, and
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean` treats Boolean `±(q / 8)` gate
bootstrapping. Multi-bit `extractBits` decomposition, two-PBS variants without `circuitBootstrap`,
probabilistic/sub-Gaussian noise bounds, and computational/circular security are out of scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.negacyclicLo`, `Cslib.Crypto.RLWE.TFHE.negacyclicHi`: negacyclic
  extensions agreeing with `f : ZMod (2 * d) → ZMod q` on `[0, d)` and `[d, 2 * d)` respectively.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS`: full-domain programmable bootstrapping for arbitrary
  lookup tables `f : ZMod (2 * d) → ZMod q`.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBSNoiseBound`: input-independent worst-case output noise bound
  of `fullDomainPBS`.
* `Cslib.Crypto.RLWE.TFHE.fullTorusLUT`, `Cslib.Crypto.RLWE.TFHE.TFHEFullDomainOp`,
  `Cslib.Crypto.RLWE.TFHE.tfheFullDomainEvalPlain`: full-domain torus lookup table, arbitrary-depth
  operation inductive, and plaintext evaluator shared across threshold TFHE schemes.
* `Cslib.Crypto.RLWE.TFHE.FullDomainTFHEParams`,
  `Cslib.Crypto.RLWE.TFHE.FullDomainTFHEParams.pbsNoiseBound`,
  `Cslib.Crypto.RLWE.TFHE.FullDomainTFHEParams.maxErrBd`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainTFHEEvalCt`,
  `Cslib.Crypto.RLWE.TFHE.ValidFullDomainTFHEKeys`,
  `Cslib.Crypto.RLWE.TFHE.ValidFullDomainTFHEBodyKeys`,
  `Cslib.Crypto.RLWE.TFHE.ValidFullDomainTFHEPair`: shared full-domain TFHE parameters, error
  bounds, materialized ciphertext evaluator, and full/minimal key and ciphertext invariants.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_negacyclicLo`,
  `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_negacyclicHi`: negacyclicity of `negacyclicLo` and
  `negacyclicHi` for `[NeZero d]`.
* `Cslib.Crypto.RLWE.TFHE.negacyclicSplit_eq`: `negacyclicLo` and `negacyclicHi` reconstruct `f` on
  `[0, d)` and `[d, 2 * d)` respectively.
* `Cslib.Crypto.RLWE.TFHE.rgswCMux_circuitBootstrap_zero_mask`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_phase_of_pfksBody`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_phase`: zero-mask `rgswCMux` elimination of `cbk.pfksMask`
  and `|S| ≤ B_S`, and exact phase and input-independent noise bounds for `fullDomainPBS` without
  requiring `IsNegacyclicLUT` (minimal `bk`/`pfksBody`/`ksk` form and full-key wrapper).
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_correct`: end-to-end correctness of `fullDomainPBS` under a
  modulo-`2 * d` input approximation tolerance (supporting centered negative inputs and wraparound)
  and LUT flatness.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_decode_correct`: rounded `ZMod.modulusSwitch p` decoding
  correctness for `fullDomainPBS` under the output noise budget.
* `Cslib.Crypto.RLWE.TFHE.modulusSwitch_lweModSwitch_eq_of_budget`,
  `Cslib.Crypto.RLWE.TFHE.add_sub_phase_wrap`,
  `Cslib.Crypto.RLWE.TFHE.validFullDomainTFHEPair_eval_of_bodyKeys`,
  `Cslib.Crypto.RLWE.TFHE.validFullDomainTFHEPair_eval`: modulus-switch decoding preservation,
  modular addition/subtraction wrap-noise bounds, and depth-independent invariant preservation for
  full-domain TFHE evaluation (minimal body-key form and full-key wrapper).

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Negacyclic Half-Circle Splitting -/

/-- Negacyclic lookup table agreeing with `f` on `[0, d)` and negating `f (x + d)` on
`[d, 2 * d)`. -/
@[expose] def negacyclicLo (d q : ℕ) (f : ZMod (2 * d) → ZMod q) (x : ZMod (2 * d)) : ZMod q :=
  if x.val < d then f x else -f (x + (d : ZMod (2 * d)))

/-- Negacyclic lookup table agreeing with `f` on `[d, 2 * d)` and negating `f (x + d)` on
`[0, d)`. -/
@[expose] def negacyclicHi (d q : ℕ) (f : ZMod (2 * d) → ZMod q) (x : ZMod (2 * d)) : ZMod q :=
  if x.val < d then -f (x + (d : ZMod (2 * d))) else f x

private theorem val_add_half {d : ℕ} [NeZero d] (k : ZMod (2 * d)) :
    (k + (d : ZMod (2 * d))).val = if k.val < d then k.val + d else k.val - d := by
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem add_half_twice {d : ℕ} (k : ZMod (2 * d)) :
    k + (d : ZMod (2 * d)) + (d : ZMod (2 * d)) = k := by
  rw [add_assoc, ← two_mul,
    show (2 : ZMod (2 * d)) * d = 0 by exact_mod_cast ZMod.natCast_self (2 * d), add_zero]

/-- `negacyclicLo` is negacyclic for every nonzero `d`. -/
theorem isNegacyclicLUT_negacyclicLo {d q : ℕ} [NeZero d] (f : ZMod (2 * d) → ZMod q) :
    IsNegacyclicLUT d q (negacyclicLo d q f) := by
  intro k
  unfold negacyclicLo
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  rw [val_add_half, add_half_twice]
  by_cases h : k.val < d
  · simp [h, show ¬ k.val + d < d by omega]
  · simp [h, show k.val - d < d by omega]

/-- `negacyclicHi` is negacyclic for every nonzero `d`. -/
theorem isNegacyclicLUT_negacyclicHi {d q : ℕ} [NeZero d] (f : ZMod (2 * d) → ZMod q) :
    IsNegacyclicLUT d q (negacyclicHi d q f) := by
  intro k
  unfold negacyclicHi
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  rw [val_add_half, add_half_twice]
  by_cases h : k.val < d
  · simp [h, show ¬ k.val + d < d by omega]
  · simp [h, show k.val - d < d by omega]

/-- Selecting `negacyclicLo` on `[0, d)` and `negacyclicHi` on `[d, 2 * d)` recovers `f`. -/
theorem negacyclicSplit_eq (d q : ℕ) (f : ZMod (2 * d) → ZMod q) (x : ZMod (2 * d)) :
    (if x.val < d then negacyclicLo d q f x else negacyclicHi d q f x) = f x := by
  unfold negacyclicLo negacyclicHi
  split_ifs <;> rfl

/-! ### 2. Full-Domain Programmable Bootstrapping -/

/-- **Full-domain programmable bootstrapping (`fullDomainPBS`)**: evaluates an arbitrary lookup
table `f : ZMod (2 * d) → ZMod q` on an LWE ciphertext `ct` by modulus-switching once to `2 * d`,
extracting the half-circle sign via `constSignLUT d q (q / 4)`, circuit-bootstrapping the selector
bit to RGSW, selecting between `testPoly (negacyclicHi d q f)` and `testPoly (negacyclicLo d q f)`
via `rgswCMux`, running `blindRotateAcc`, and finishing with `sampleExtract` and `lweKeySwitch`. -/
@[expose] def fullDomainPBS {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q)
    (ct : LWECiphertext n q) : LWECiphertext n q :=
  let ct_ms := lweModSwitch (2 * d) ct
  let ct_sgn := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br cbk.bk
    ct_ms.mask ct_ms.body (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q)))))
  let c_bit := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_sgn
  let acc₀ := rgswCMux b_out ℓ_out c_bit
    ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩
  let acc := blindRotateAcc b_br cbk.bk ct_ms.mask ct_ms.body acc₀
  lweKeySwitch b_ks ksk (sampleExtract acc)

/-- Input-independent worst-case output noise bound of `fullDomainPBS`:
`2 * ℓ_out * d * (2 ^ b_out - 1) * circuitBootNoiseBound ... + pbsNoiseBound ...`. -/
@[expose] def fullDomainPBSNoiseBound
    (n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) : ℕ :=
  2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf +
    pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks

private theorem circuitBoot_row_phase_le {n d q ℓ_br : ℕ} [NeZero d]
    (b_br b_out B_br : ℕ) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    {S : Negacyclic ℤ d} {s_in : Fin n → Bool}
    {bk : Fin n → RGSWCiphertext d q ℓ_br}
    {e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d}
    (hbk : ∀ i, IsRGSW b_br (castPoly S) (if s_in i then 1 else 0) (bk i) (e_br0 i) (e_br1 i))
    (he_br0 : ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (ct' : LWECiphertext n (2 * d)) (μ' : ZMod (2 * d)) (bit : Bool) {ℓ_out : ℕ} (j : Fin ℓ_out)
    (hμ'_ph : ct'.phase (binarySecret (2 * d) s_in) = μ')
    (hμ'_lt : decide (μ'.val < d) = bit) :
    let half : ZMod q := (2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)
    let lwe := sampleExtract
      (blindRotate b_br bk ct'.mask ct'.body (testPoly (constSignLUT d q half)))
    ∃ e_br : Negacyclic ℤ d,
      (LWECiphertext.mk lwe.mask (lwe.body + half)).phase (castPoly S).coeffs =
        (if bit then (2 ^ (j.val * b_out) : ZMod q) else 0) + (e_br.coeffs 0 : ZMod q) ∧
      |e_br.coeffs 0| ≤ (n * (2 * ℓ_br * d * (2 ^ b_br - 1 : ℕ) * B_br) : ℕ) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  dsimp only
  let half : ZMod q := (2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_br B_br hq_br (castPoly S)
    s_in bk e_br0 e_br1 hbk he_br0 he_br1 ct'.mask ct'.body
    (constSignLUT d q half) (isNegacyclicLUT_constSignLUT half)
  refine ⟨e_br, ?_, hbr_bd 0⟩
  have hse := phase_sampleExtract (castPoly S)
    (blindRotate b_br bk ct'.mask ct'.body (testPoly (constSignLUT d q half)))
  rw [hbr_ph, ← LWECiphertext.phase, hμ'_ph, coeffs_mapPoly, Int.coe_castRingHom] at hse
  have hlut : constSignLUT d q half μ' + half =
      if bit then (2 ^ (j.val * b_out) : ZMod q) else 0 := by
    cases bit
    · simp [constSignLUT, show ¬ μ'.val < d by simpa using hμ'_lt]
    · simp only [constSignLUT, show μ'.val < d by simpa using hμ'_lt, ↓reduceIte, half]
      linear_combination (2 ^ (j.val * b_out) : ZMod q) *
        ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr hq_odd)
  simp only [LWECiphertext.phase] at hse ⊢
  linear_combination hse + hlut

/-- **Zero-mask `rgswCMux` circuit bootstrapping (`rgswCMux_circuitBootstrap_zero_mask`)**: on
zero-mask inputs `⟨0, p₀⟩` and `⟨0, p₁⟩`, `rgswCMux` annihilates `c_bit.maskPart`, so the output
equals `rgswCMux` on a zero-mask RGSW ciphertext encrypting `if bit then 1 else 0` under
`castPoly S` with `ec0 = 0` and `|ec1| ≤ circuitBootNoiseBound ... B_S` for every `B_S : ℕ`,
requiring no bound on `S` or `cbk.pfksMask` (and guarding `em1` on `n ≠ 0 →`). -/
theorem rgswCMux_circuitBootstrap_zero_mask {n d q ℓ_br ℓ_pf : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out B_S B_br B_pf B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hbk : ∀ i, IsRGSW b_br (castPoly S) (if s_in i then 1 else 0) (cbk.bk i) (e_br0 i) (e_br1 i))
    (he_br0 : ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (hpb : IsPrivFuncKSK b_pf (castPoly S) (castPoly S).coeffs 1 cbk.pfksBody em1 eb1)
    (hem1 : n ≠ 0 → ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf)
    (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ct_sgn : LWECiphertext n q) (bit : Bool) (v : ℤ)
    (hct : ct_sgn.phase (binarySecret q s_in) =
      (if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v : ZMod q))
    (hv : |v| ≤ B_in)
    (hmargin : d * (4 * B_in + q % 4) + q * (1 + BitString.weight s_in) < d * q)
    (p₀ p₁ : Negacyclic (ZMod q) d) :
    ∃ (c' : RGSWCiphertext d q ℓ_out) (ec1 : Fin ℓ_out → Negacyclic ℤ d),
      rgswCMux b_out ℓ_out (circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_sgn)
        ⟨0, p₀⟩ ⟨0, p₁⟩ = rgswCMux b_out ℓ_out c' ⟨0, p₀⟩ ⟨0, p₁⟩ ∧
      IsRGSW b_out (castPoly S) (if bit then 1 else 0) c' 0 ec1 ∧
      ∀ j r, |(ec1 j).coeffs r| ≤
        circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  obtain ⟨μ', hμ'_ph, hμ'_lt⟩ :=
    circuitBootstrap_modSwitch_lt_d hq_odd.pos s_in ct_sgn bit v hct hv hmargin
  let ct' := lweModSwitch (2 * d) ct_sgn
  let row (j : Fin ℓ_out) : LWECiphertext d q :=
    let half : ZMod q := (2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)
    let lwe := sampleExtract
      (blindRotate b_br cbk.bk ct'.mask ct'.body (testPoly (constSignLUT d q half)))
    ⟨lwe.mask, lwe.body + half⟩
  choose e_br he_br_ph he_br_bd using fun j =>
    circuitBoot_row_phase_le b_br b_out B_br hq_odd hq_br hbk he_br0 he_br1 ct' μ' bit j
      hμ'_ph hμ'_lt
  let c' : RGSWCiphertext d q ℓ_out :=
    { maskPart := fun j => ⟨0, (2 ^ (j.val * b_out) : ZMod q) •
        (-(if bit then 1 else 0) * castPoly S)⟩
      bodyPart := fun j => privFuncKeySwitch b_pf cbk.pfksBody (row j) }
  refine ⟨c', fun j => (e_br j).coeffs 0 • 1 + privFuncKSNoise b_pf (row j) em1 eb1, ?_,
    ⟨fun j => by simp [c', Ciphertext.phase], fun j => ?_⟩, fun j r => ?_⟩
  · have hdec0 : polyDecomp b_out ℓ_out (0 : Negacyclic (ZMod q) d) = fun _ => 0 := by
      ext j r
      simp
    simp [rgswCMux_eq, rgswExternalProduct_eq, hdec0, c', circuitBootstrap, row, ct']
  · rw [phase_privFuncKeySwitch b_pf hq_pf _ _ _ cbk.pfksBody em1 eb1 hpb (row j),
      he_br_ph j, add_smul, map_add, mapPoly_smul, Int.coe_castRingHom, map_one]
    cases bit <;> simp [add_assoc]
  · have hpf : |(privFuncKSNoise b_pf (row j) em1 eb1).coeffs r| ≤
        ((d + 1) * ℓ_pf * (2 ^ b_pf - 1 : ℕ) * B_pf : ℕ) := by
      by_cases hn : n = 0
      · subst hn
        have hmask0 : (row j).mask = 0 := by
          ext i
          simp [row, blindRotate_eq, sampleExtract_mask]
        rw [show privFuncKSNoise b_pf (row j) em1 eb1 = privFuncKSNoise b_pf (row j) 0 eb1 by
          simp [privFuncKSNoise, hmask0, Radix.digit_eq_div_pow_mod]]
        exact abs_privFuncKSNoise_le b_pf B_pf (row j) 0 eb1 (fun _ _ _ => by simp) heb1 r
      · exact abs_privFuncKSNoise_le b_pf B_pf (row j) em1 eb1 (hem1 hn) heb1 r
    have h1le : |(1 : Negacyclic ℤ d).coeffs r| ≤ (max 1 B_S : ℕ) := by
      by_cases hr : r.val = 0 <;> simp [Negacyclic.coeffs_one, hr]
    have h2' := abs_mul ((e_br j).coeffs 0) ((1 : Negacyclic ℤ d).coeffs r) ▸
      mul_le_mul (he_br_bd j) h1le (abs_nonneg _) (Int.natCast_nonneg _)
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, circuitBootNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpf h2' ⊢
    linarith [abs_add_le ((e_br j).coeffs 0 * (1 : Negacyclic ℤ d).coeffs r)
      ((privFuncKSNoise b_pf (row j) em1 eb1).coeffs r)]

/-- **Minimal-key `fullDomainPBS` phase and noise bound (`fullDomainPBS_phase_of_pfksBody`)**:
stronger form of `fullDomainPBS_phase` requiring neither `|S.coeffs r| ≤ B_S` nor `cbk.pfksMask`
bounds (and guarding `em1` on `n ≠ 0 →`), because `fullDomainPBS` invokes `rgswCMux` on zero-mask
test polynomials. -/
theorem fullDomainPBS_phase_of_pfksBody {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hbk : ∀ i, IsRGSW b_br (castPoly S) (if s_in i then 1 else 0) (cbk.bk i) (e_br0 i) (e_br1 i))
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hpb : IsPrivFuncKSK b_pf (castPoly S) (castPoly S).coeffs 1 cbk.pfksBody em1 eb1)
    (hem1 : n ≠ 0 → ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf)
    (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in) =
        f ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)) + (e_out : ZMod q) ∧
      |e_out| ≤ (fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  set ct_ms := lweModSwitch (2 * d) ct
  set μ := ct_ms.phase (binarySecret (2 * d) s_in)
  obtain ⟨μ_ms, e_sgn, hμ_ms, _, hsgn_ph, hsgn_bd⟩ := phase_pbs b_br b_ks B_br B_ks hq_br hq_ks
    (castPoly S) s_in cbk.bk e_br0 e_br1 hbk he_br0 he_br1 ksk e_ksk hksk he_ksk
    (constSignLUT d q ((q / 4 : ℕ) : ZMod q)) (isNegacyclicLUT_constSignLUT _)
    ct (ct.phase (binarySecret q s_in)).val (by simp)
  set ct_sgn := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br cbk.bk
    ct_ms.mask ct_ms.body (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q)))))
  have hsgn_eq : ct_sgn.phase (binarySecret q s_in) =
      (if decide (μ.val < d) then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
        (e_sgn : ZMod q) := by
    rw [pbs_eq, ← hμ_ms] at hsgn_ph
    simpa only [ct_sgn, ct_ms, constSignLUT, decide_eq_true_eq] using hsgn_ph
  obtain ⟨c', ec1, hcmux_eq, hc', hec1⟩ := rgswCMux_circuitBootstrap_zero_mask b_br b_pf b_out
    ℓ_out B_S B_br B_pf (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) hq_odd hq_br hq_pf
    s_in S cbk e_br0 e_br1 em1 eb1 hbk he_br0 he_br1 hpb hem1 heb1 ct_sgn (decide (μ.val < d))
    e_sgn hsgn_eq hsgn_bd hmargin (testPoly (negacyclicHi d q f)) (testPoly (negacyclicLo d q f))
  have hcmux := phase_rgswCMux_bool b_out ℓ_out
    (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) hq_out (castPoly S)
    (decide (μ.val < d)) c' 0 ec1 hc' (fun _ _ => by simp) hec1
    ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩
  let g := if μ.val < d then negacyclicLo d q f else negacyclicHi d q f
  set acc₀ := rgswCMux b_out ℓ_out c'
    ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩
  have hacc₀ : acc₀.phase (castPoly S) = testPoly g + castPoly
      (rgswExtNoise b_out ℓ_out
        (⟨0, testPoly (negacyclicLo d q f)⟩ - ⟨0, testPoly (negacyclicHi d q f)⟩) 0 ec1) := by
    rw [hcmux.1]
    by_cases hlt : μ.val < d <;> simp [g, hlt, Ciphertext.phase]
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotateAcc b_br B_br
    (2 * ℓ_out * d * (2 ^ b_out - 1) * circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)
    hq_br (castPoly S) s_in cbk.bk e_br0 e_br1 hbk he_br0 he_br1 ct_ms.mask ct_ms.body
    acc₀ (testPoly g) _ hacc₀ (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcmux.2)
  set acc := blindRotateAcc b_br cbk.bk ct_ms.mask ct_ms.body acc₀
  have hg_lut : IsNegacyclicLUT d q g := by
    by_cases hlt : μ.val < d
    · simpa only [g, hlt, ↓reduceIte] using isNegacyclicLUT_negacyclicLo f
    · simpa only [g, hlt, ↓reduceIte] using isNegacyclicLUT_negacyclicHi f
  refine ⟨e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, ?_, ?_⟩
  · have hgu : g μ = f μ := by
      dsimp only [g]
      split_ifs with hlt <;> simp [negacyclicLo, negacyclicHi, hlt]
    unfold fullDomainPBS
    dsimp only
    rw [show rgswCMux b_out ℓ_out (circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_sgn)
        ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩ = acc₀
        from hcmux_eq,
      phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk hksk,
      phase_sampleExtract, hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
      coeffs_zero_negacyclicMonomial_mul_testPoly g hg_lut, ← LWECiphertext.phase, hgu,
      coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub, add_sub_assoc]
  · have hks_bd := abs_lweKSNoise_le b_ks B_ks (sampleExtract acc).mask e_ksk he_ksk
    have hbr0 := hbr_bd 0
    simp only [fullDomainPBSNoiseBound, pbsNoiseBound, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hks_bd hbr0 ⊢
    linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk)]

/-- **Raw `fullDomainPBS` phase and noise bound (`fullDomainPBS_phase`)**: for any arbitrary lookup
table `f : ZMod (2 * d) → ZMod q` (no `IsNegacyclicLUT` assumption), under `[NeZero d]`, `Odd q`,
the four gadget coverages, valid `cbk` and `ksk`, and the internal quarter-modulus sign-bit margin,
`fullDomainPBS` evaluates `f` at `(lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)` up
to additive integer noise whose magnitude is at most `fullDomainPBSNoiseBound`. -/
theorem fullDomainPBS_phase {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (_hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (_hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (_heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in) =
        f ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)) + (e_out : ZMod q) ∧
      |e_out| ≤ (fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) :=
  fullDomainPBS_phase_of_pfksBody b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hq_odd
    hq_br hq_ks hq_pf hq_out s_in S cbk e_br0 e_br1 em1 eb1 hcbk.1 he_br0 he_br1 hcbk.2.2
    (fun _ => hem1) heb1 ksk e_ksk hksk he_ksk f ct hmargin

/-- **End-to-end `fullDomainPBS` correctness (`fullDomainPBS_correct`)**: under a modulo-`2 * d`
input approximation tolerance `∃ k_wrap : ℤ, |(2 * d / q) * μ_q - (m.val + k_wrap * (2 * d))| ≤ tol`
(supporting centered negative inputs and torus wraparound) and LUT flatness on
`|δ| ≤ tol + (1 + BitString.weight s_in) / 2`, `fullDomainPBS` outputs a fresh LWE ciphertext of
`f m` with noise magnitude at most `fullDomainPBSNoiseBound`. -/
theorem fullDomainPBS_correct {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ :=
    phase_lweModSwitch_error_le (q' := 2 * d) hq_odd.pos s_in ct μ_q hct
  obtain ⟨e_out, hph, hbd⟩ := fullDomainPBS_phase b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hq_odd hq_br hq_ks hq_pf hq_out s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk f ct hmargin
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms m
    ((2 * d : ℚ) / q * μ_q) tol ((1 + (BitString.weight s_in : ℚ)) / 2)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htol)
  rw [hms_ph, hwrap, hflat δ hδ] at hph
  exact ⟨e_out, hph, hbd⟩

/-- **End-to-end `fullDomainPBS` decoding correctness (`fullDomainPBS_decode_correct`)**: when
`f m = ((outMsg.val * (q / p) : ℕ) : ZMod q)` and
`2 * p * fullDomainPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`, nearest-integer modulus-switch
decoding `ZMod.modulusSwitch p` recovers `outMsg`. -/
theorem fullDomainPBS_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf p : ℕ} [NeZero d] [NeZero p]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q)
    (hfm : f m = ((outMsg.val * (q / p) : ℕ) : ZMod q))
    (hbudget : 2 * p * fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out +
      2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in)) =
      outMsg := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  obtain ⟨e_out, hph, hbd⟩ := fullDomainPBS_correct b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hq_odd hq_br hq_ks hq_pf hq_out s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk f ct m μ_q tol hct htol hflat hmargin
  rw [hph, hfm, Nat.cast_mul, ← Int.cast_natCast outMsg.val, ← Int.cast_natCast (q / p),
    ← Int.cast_mul, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget

/-- Computable full-domain torus lookup table lifting arbitrary `g : ZMod p → ZMod p` without
any `IsNegacyclicLUT` restriction or `p ∣ 2 * d` divisibility assumption. -/
@[expose] def fullTorusLUT (d q p : ℕ) (g : ZMod p → ZMod p) (x : ZMod (2 * d)) : ZMod q :=
  (((g (ZMod.modulusSwitch p x)).val * (q / p) : ℕ) : ZMod q)

/-- Homomorphic operations supported at arbitrary depth by full-domain TFHE schemes (functionally
complete over any `p` via `const`, `bootUnary`, `bootAdd`, and `bootSub`). -/
inductive TFHEFullDomainOp (p : ℕ) : Type
  /-- Public constant ciphertext with zero error. -/
  | const (c : ZMod p)
  /-- Full-domain bootstrapped unary gate `g : ZMod p → ZMod p`. -/
  | bootUnary (g : ZMod p → ZMod p)
  /-- Full-domain bootstrapped modular addition. -/
  | bootAdd
  /-- Full-domain bootstrapped modular subtraction. -/
  | bootSub

/-- Plaintext semantics of `TFHEFullDomainOp` on `Option`-wrapped `ZMod p` messages. -/
@[expose] def tfheFullDomainEvalPlain (p : ℕ) (op : TFHEFullDomainOp p)
    (inputs : List (Option (ZMod p))) : Option (ZMod p) :=
  match op, inputs with
  | .const c, [] => some c
  | .bootUnary g, [some m] => some (g m)
  | .bootAdd, [some m₁, some m₂] => some (m₁ + m₂)
  | .bootSub, [some m₁, some m₂] => some (m₁ - m₂)
  | _, _ => none

/-- Modulus-switching a noisy `ZMod p` LWE ciphertext to `2 * d` and rounding back to `ZMod p`
recovers `m` exactly under the full-domain flatness budget. -/
theorem modulusSwitch_lweModSwitch_eq_of_budget {n_lwe d q p B_in : ℕ}
    [NeZero p] (s_in : Fin n_lwe → Bool) (ct : LWECiphertext n_lwe q)
    (m : ZMod p) (e_in : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m.val * (q / p) : ℕ) : ZMod q) + (e_in : ZMod q))
    (he : |e_in| ≤ (B_in : ℤ))
    (hflat : p * (1 + n_lwe) * q + 4 * d * (p * B_in + (p - 1) * (q % p)) < 2 * d * q) :
    ZMod.modulusSwitch p ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)) = m := by
  have hd_nat : 0 < d := by
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hflat
  have hq : 0 < q := by
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hflat
  have : NeZero d := ⟨hd_nat.ne'⟩
  let μ_q : ℤ := ((m.val * (q / p) : ℕ) : ℤ) + e_in
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (q' := 2 * d) hq s_in ct μ_q
    (by simpa only [μ_q, Int.cast_add, Int.cast_natCast] using hph)
  have h1 : |2 * (q : ℤ) * μ_ms - 4 * d * μ_q| ≤ q * (1 + n_lwe) := by
    have ⟨hq0, hw⟩ : (0 : ℚ) < q ∧ (BitString.weight s_in : ℚ) ≤ n_lwe :=
      ⟨Nat.cast_pos.mpr hq, Nat.cast_le.mpr (BitString.weight_le_length _)⟩
    have hmul : (q : ℚ) * ((2 * d : ℚ) / q * μ_q) = 2 * d * μ_q :=
      (mul_assoc (q : ℚ) _ _).symm.trans (by rw [mul_div_cancel₀ _ hq0.ne'])
    rw [Nat.cast_mul, Nat.cast_ofNat] at hms_bd
    have ⟨hl, hr⟩ := abs_le.mp hms_bd
    exact_mod_cast (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ :
      |2 * (q : ℚ) * μ_ms - 4 * d * μ_q| ≤ q * (1 + n_lwe))
  have hid : (q : ℤ) * (2 * p * μ_ms - 4 * d * m.val) =
      (p : ℤ) * (2 * q * μ_ms - 4 * d * μ_q) + 4 * d * ((p : ℤ) * e_in - m.val * (q % p : ℕ)) := by
    have hrem : (p : ℤ) * (q / p : ℕ) = q - (q % p : ℕ) :=
      eq_sub_of_add_eq (by exact_mod_cast Nat.div_add_mod q p)
    simp only [μ_q, Nat.cast_mul]
    linear_combination 4 * (d : ℤ) * m.val * hrem
  have hmv : (m.val : ℤ) ≤ (p - 1 : ℕ) := Int.ofNat_le.mpr (Nat.le_pred_of_lt m.val_lt)
  have h2 : |(p : ℤ) * e_in - m.val * (q % p : ℕ)| ≤ (p : ℤ) * B_in + (p - 1 : ℕ) * (q % p : ℕ) :=
    (abs_sub _ _).trans (by
      simp only [abs_mul, Int.abs_natCast]
      gcongr)
  have ⟨hbl, hbr⟩ := abs_lt.mp (show |2 * (p : ℤ) * μ_ms - 4 * d * m.val| < 2 * d by
    have hfl : (p : ℤ) * (1 + n_lwe) * q + 4 * d * ((p : ℤ) * B_in + (p - 1 : ℕ) * (q % p : ℕ)) <
        2 * d * q := by exact_mod_cast hflat
    have ha := abs_add_le ((p : ℤ) * (2 * q * μ_ms - 4 * d * μ_q))
      (4 * d * ((p : ℤ) * e_in - m.val * (q % p : ℕ)))
    rw [← hid, abs_mul, abs_mul, abs_mul, abs_of_pos (Int.natCast_pos.mpr hq), Int.abs_natCast,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * d)] at ha
    nlinarith [Int.natCast_pos.mpr hq])
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (NeZero.pos d)
  rw [hms_ph, ZMod.modulusSwitch_intCast (Nat.mul_ne_zero two_ne_zero (NeZero.ne d)),
    ZMod.round_scale_eq_div (Nat.mul_pos two_pos (NeZero.pos d)), Nat.cast_mul, Nat.cast_ofNat,
    show 2 * (p : ℤ) * μ_ms + 2 * d =
      (2 * p * μ_ms - 4 * d * m.val + 2 * d) + (2 * (2 * d)) * m.val by ring,
    Int.add_mul_ediv_left _ _ (by linarith), Int.ediv_eq_zero_of_lt (by linarith) (by linarith),
    zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Modular addition and subtraction of `B`-bounded `ZMod p`-encoded LWE ciphertexts incur error
at most `2 * B + q % p` after accounting for torus wrap-around. -/
theorem add_sub_phase_wrap {n_lwe p q B : ℕ}
    (s : Fin n_lwe → ZMod q) (c₁ c₂ : LWECiphertext n_lwe q) (m₁ m₂ : ZMod p) (e₁ e₂ : ℤ)
    (h1 : c₁.phase s = ((m₁.val * (q / p) : ℕ) : ZMod q) + (e₁ : ZMod q))
    (h2 : c₂.phase s = ((m₂.val * (q / p) : ℕ) : ZMod q) + (e₂ : ZMod q))
    (he₁ : |e₁| ≤ B) (he₂ : |e₂| ≤ B) :
    (∃ e : ℤ, (c₁ + c₂).phase s = (((m₁ + m₂).val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
      |e| ≤ (2 * B + q % p : ℕ)) ∧
    (∃ e : ℤ, (c₁ - c₂).phase s = (((m₁ - m₂).val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
      |e| ≤ (2 * B + q % p : ℕ)) := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨⟨e₁ + e₂, by rw [LWECiphertext.phase_add, h1, h2]; simp,
        (abs_add_le e₁ e₂).trans (by omega)⟩,
      ⟨e₁ - e₂, by rw [LWECiphertext.phase_sub, h1, h2]; simp,
        (abs_sub e₁ e₂).trans (by omega)⟩⟩
  have : NeZero p := ⟨hp⟩
  have hdiv : (p : ZMod q) * (q / p : ℕ) = -((q % p : ℕ) : ZMod q) := eq_neg_of_add_eq_zero_left
    (by simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using
      congrArg (fun n : ℕ => (n : ZMod q)) (Nat.div_add_mod q p))
  have hmod (a b : ZMod p) : ∃ k : ℤ, |k| ≤ 1 ∧ (a.val : ℤ) + b.val = (a + b).val + k * p :=
    ⟨((a.val + b.val) / p : ℕ),
      by exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith [a.val_lt, b.val_lt])),
      by
        rw [ZMod.val_add]
        exact_mod_cast (Nat.div_add_mod' (a.val + b.val) p).symm.trans (add_comm _ _)⟩
  have hz (m : ZMod p) (c : LWECiphertext n_lwe q) (k e₀ : ℤ) (hk : |k| ≤ 1) (he₀ : |e₀| ≤ 2 * B)
      (h : c.phase s = ((((m.val : ℤ) + k * p) * (q / p : ℕ) : ℤ) : ZMod q) + (e₀ : ZMod q)) :
      ∃ e : ℤ, c.phase s = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
        |e| ≤ (2 * B + q % p : ℕ) := ⟨e₀ - k * (q % p : ℕ),
      by
        rw [h]
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        linear_combination (k : ZMod q) * hdiv,
      by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith [abs_sub e₀ (k * (q % p : ℕ)), abs_mul k (q % p : ℕ), Int.abs_natCast (q % p)]⟩
  obtain ⟨k₁, hk₁, hm₁⟩ := hmod m₁ m₂
  obtain ⟨k₂, hk₂, hm₂⟩ := hmod (m₁ - m₂) m₂
  rw [sub_add_cancel] at hm₂
  exact ⟨hz (m₁ + m₂) (c₁ + c₂) k₁ (e₁ + e₂) hk₁ ((abs_add_le e₁ e₂).trans (by linarith)) (by
      rw [LWECiphertext.phase_add, h1, h2]
      simp only [← hm₁, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      ring),
    hz (m₁ - m₂) (c₁ - c₂) (-k₂) (e₁ - e₂) (by simpa only [abs_neg] using hk₂)
      ((abs_sub e₁ e₂).trans (by linarith)) (by
        rw [LWECiphertext.phase_sub, h1, h2, ← show (m₁.val : ℤ) - m₂.val =
          (m₁ - m₂).val + -k₂ * p by linarith]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        ring)⟩

/-- Shared full-domain TFHE parameters for arbitrary-depth schemes over `LWECiphertext n_lwe q`
with plaintext modulus `p` and bootstrapping ring dimension `d`. `Odd q` is required by
`fullDomainPBS` / `circuitBootstrap`. -/
structure FullDomainTFHEParams (d p q n_lwe : ℕ) where
  /-- Positivity of the bootstrapping ring dimension `d`. -/
  hd : 0 < d
  /-- Positivity of the plaintext modulus `p`. -/
  hp : 0 < p
  /-- Odd ciphertext modulus required by `fullDomainPBS`. -/
  hq_odd : Odd q
  /-- Gadget base exponent for bootstrapping keys. -/
  bBr : ℕ
  /-- Gadget digit count for bootstrapping keys. -/
  ℓBr : ℕ
  /-- Gadget base exponent for LWE key-switching keys. -/
  bKs : ℕ
  /-- Gadget digit count for LWE key-switching keys. -/
  ℓKs : ℕ
  /-- Gadget base exponent for PFKS keys. -/
  bPf : ℕ
  /-- Gadget digit count for PFKS keys. -/
  ℓPf : ℕ
  /-- Gadget base exponent for circuit-bootstrapped RGSW outputs. -/
  bOut : ℕ
  /-- Gadget digit count for circuit-bootstrapped RGSW outputs. -/
  ℓOut : ℕ
  /-- Bootstrapping gadget completeness. -/
  q_le_br : q ≤ 2 ^ (ℓBr * bBr)
  /-- LWE key-switching gadget completeness. -/
  q_le_ks : q ≤ 2 ^ (ℓKs * bKs)
  /-- PFKS gadget completeness. -/
  q_le_pf : q ≤ 2 ^ (ℓPf * bPf)
  /-- Output RGSW gadget completeness. -/
  q_le_out : q ≤ 2 ^ (ℓOut * bOut)
  /-- Coefficientwise `ℓ_∞` bound on the RLWE secret `S`. -/
  secretSBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on bootstrapping-key errors. -/
  brBd : ℕ
  /-- `ℓ_∞` bound on LWE key-switching-key errors. -/
  ksBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on PFKS errors. -/
  pfBd : ℕ
  /-- `ℓ_∞` bound on fresh encryption errors. -/
  freshErrBd : ℕ
  /-- Quarter-modulus sign-bit margin required by `fullDomainPBS`. -/
  signMargin :
    d * (4 * pbsNoiseBound n_lwe d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
      q * (1 + n_lwe) < d * q
  /-- Full-domain flatness budget covering `bootUnary`, `bootAdd`, and `bootSub` inputs. -/
  pbsFlatBudget :
    p * (1 + n_lwe) * q +
      4 * d * (p * (2 * max freshErrBd
        (fullDomainPBSNoiseBound n_lwe d bBr ℓBr brBd secretSBd bKs ℓKs ksBd
          bPf ℓPf pfBd bOut ℓOut) + q % p) + (p - 1) * (q % p)) < 2 * d * q

/-- Input-independent worst-case output noise bound of `fullDomainPBS` under `P`. -/
@[expose] def FullDomainTFHEParams.pbsNoiseBound {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe) : ℕ :=
  fullDomainPBSNoiseBound n_lwe d P.bBr P.ℓBr P.brBd P.secretSBd P.bKs P.ℓKs P.ksBd
    P.bPf P.ℓPf P.pfBd P.bOut P.ℓOut

/-- Depth-independent ciphertext error clamp `max P.freshErrBd P.pbsNoiseBound`. -/
@[expose] def FullDomainTFHEParams.maxErrBd {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe) : ℕ :=
  max P.freshErrBd P.pbsNoiseBound

/-- Homomorphic ciphertext evaluation for `TFHEFullDomainOp`, materializing every bootstrapped
output via `materializeLWECt` to prevent closure stacking across arbitrary depth. -/
@[expose] def fullDomainTFHEEvalCt {d p q n_lwe : ℕ} (P : FullDomainTFHEParams d p q n_lwe)
    (cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf) (ksk : LWEKeySwitchKey d n_lwe q P.ℓKs)
    (op : TFHEFullDomainOp p) (inputs : List (Option (LWECiphertext n_lwe q))) :
    Option (LWECiphertext n_lwe q) :=
  haveI : NeZero d := ⟨P.hd.ne'⟩
  match op, inputs with
  | .const c, [] => some ⟨0, ((c.val * (q / p) : ℕ) : ZMod q)⟩
  | .bootUnary g, [some ct] =>
      some (materializeLWECt (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut cbk ksk
        (fullTorusLUT d q p g) ct))
  | .bootAdd, [some ct₁, some ct₂] =>
      some (materializeLWECt (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut cbk ksk
        (fullTorusLUT d q p id) (ct₁ + ct₂)))
  | .bootSub, [some ct₁, some ct₂] =>
      some (materializeLWECt (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut cbk ksk
        (fullTorusLUT d q p id) (ct₁ - ct₂)))
  | _, _ => none

/-- Well-formedness and `ℓ_∞` error-bound invariant for `cbk` and `ksk` under `sIn`. -/
@[expose] def ValidFullDomainTFHEKeys {d p q n_lwe : ℕ} (P : FullDomainTFHEParams d p q n_lwe)
    (cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf) (ksk : LWEKeySwitchKey d n_lwe q P.ℓKs)
    (sIn : Fin n_lwe → Bool) : Prop :=
  ∃ (S : Negacyclic ℤ d)
    (e_br0 e_br1 : Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin P.ℓPf → Negacyclic ℤ d)
    (eb0 eb1 : Fin P.ℓPf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin P.ℓKs → ℤ),
    (∀ r : Fin d, |S.coeffs r| ≤ P.secretSBd) ∧
    IsCircuitBootKey P.bBr P.bPf sIn (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
    (∀ i j r, |(e_br0 i j).coeffs r| ≤ P.brBd) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ P.brBd) ∧
    (∀ i j r, |(em0 i j).coeffs r| ≤ P.pfBd) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ P.pfBd) ∧
    (∀ i j r, |(em1 i j).coeffs r| ≤ P.pfBd) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ P.pfBd) ∧
    IsLWEKeySwitchKey P.bKs (binarySecret q sIn) (castPoly S).coeffs ksk e_ksk ∧
    (∀ j r, |e_ksk j r| ≤ P.ksBd)

/-- Minimal well-formedness and `ℓ_∞` error-bound invariant for `cbk.bk`, `cbk.pfksBody` (with
`maskKeys` error guarded on `n_lwe ≠ 0 →`), and `ksk` under `sIn`. Requires no bound on `S` or
`cbk.pfksMask` because `fullDomainPBS` invokes `rgswCMux` on zero-mask test polynomials. -/
@[expose] def ValidFullDomainTFHEBodyKeys {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf) (ksk : LWEKeySwitchKey d n_lwe q P.ℓKs)
    (sIn : Fin n_lwe → Bool) : Prop :=
  ∃ (S : Negacyclic ℤ d)
    (e_br0 e_br1 : Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)
    (em1 : Fin d → Fin P.ℓPf → Negacyclic ℤ d)
    (eb1 : Fin P.ℓPf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin P.ℓKs → ℤ),
    (∀ i, IsRGSW P.bBr (castPoly S) (if sIn i then 1 else 0) (cbk.bk i) (e_br0 i) (e_br1 i)) ∧
    (∀ i j r, |(e_br0 i j).coeffs r| ≤ P.brBd) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ P.brBd) ∧
    IsPrivFuncKSK P.bPf (castPoly S) (castPoly S).coeffs 1 cbk.pfksBody em1 eb1 ∧
    (n_lwe ≠ 0 → ∀ i j r, |(em1 i j).coeffs r| ≤ P.pfBd) ∧
    (∀ j r, |(eb1 j).coeffs r| ≤ P.pfBd) ∧
    IsLWEKeySwitchKey P.bKs (binarySecret q sIn) (castPoly S).coeffs ksk e_ksk ∧
    (∀ j r, |e_ksk j r| ≤ P.ksBd)

/-- Depth-independent phase-error invariant pairing an optional `ZMod p` plaintext with an optional
LWE ciphertext whose error magnitude is at most `P.maxErrBd`. -/
@[expose] def ValidFullDomainTFHEPair {d p q n_lwe : ℕ} (P : FullDomainTFHEParams d p q n_lwe)
    (sIn : Fin n_lwe → Bool) (msg : Option (ZMod p)) (ct : Option (LWECiphertext n_lwe q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some m, some lct =>
      ∃ e : ℤ, lct.phase (binarySecret q sIn) = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
        |e| ≤ (P.maxErrBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem phase_fullDomainTFHE_pbs_step {d p q n_lwe : ℕ} [NeZero d]
    (P : FullDomainTFHEParams d p q n_lwe)
    {cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf} {ksk : LWEKeySwitchKey d n_lwe q P.ℓKs}
    {sIn : Fin n_lwe → Bool} (hpk : ValidFullDomainTFHEBodyKeys P cbk ksk sIn)
    (g : ZMod p → ZMod p) (ct : LWECiphertext n_lwe q) (m : ZMod p) (e_in : ℤ)
    (hph : ct.phase (binarySecret q sIn) = ((m.val * (q / p) : ℕ) : ZMod q) + (e_in : ZMod q))
    (he : |e_in| ≤ (2 * P.maxErrBd + q % p : ℕ)) :
    ValidFullDomainTFHEPair P sIn (some (g m)) (some (materializeLWECt
      (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut cbk ksk (fullTorusLUT d q p g) ct))) := by
  have : NeZero p := ⟨P.hp.ne'⟩
  obtain ⟨S, eb0', eb1', em1, eb1, ek, hbk, h0, h1, hpb, hm1, hb1, hk, hks⟩ := hpk
  have hmgn := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left (BitString.weight_le_length sIn) 1)) _) P.signMargin
  obtain ⟨e_out, hph_out, hbd_out⟩ := fullDomainPBS_phase_of_pfksBody P.bBr P.bKs P.bPf P.bOut
    P.ℓOut P.brBd P.secretSBd P.ksBd P.pfBd P.hq_odd P.q_le_br P.q_le_ks P.q_le_pf P.q_le_out sIn S
    cbk eb0' eb1' em1 eb1 hbk h0 h1 hpb hm1 hb1 ksk ek hk hks (fullTorusLUT d q p g) ct hmgn
  exact ⟨e_out, by simpa only [materializeLWECt_eq, fullTorusLUT,
      modulusSwitch_lweModSwitch_eq_of_budget sIn ct m e_in hph he P.pbsFlatBudget]
      using hph_out, hbd_out.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩

/-- Depth-independent preservation of `ValidFullDomainTFHEPair` across every `TFHEFullDomainOp p`
(`const`, `bootUnary g`, `bootAdd`, and `bootSub`) under the minimal `ValidFullDomainTFHEBodyKeys`
invariant. -/
theorem validFullDomainTFHEPair_eval_of_bodyKeys {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    {cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf} {ksk : LWEKeySwitchKey d n_lwe q P.ℓKs}
    {sIn : Fin n_lwe → Bool} (hpk : ValidFullDomainTFHEBodyKeys P cbk ksk sIn)
    (op : TFHEFullDomainOp p) (ms : List (Option (ZMod p)))
    (cts : List (Option (LWECiphertext n_lwe q)))
    (h : List.Forall₂ (ValidFullDomainTFHEPair P sIn) ms cts) :
    ValidFullDomainTFHEPair P sIn (tfheFullDomainEvalPlain p op ms)
      (fullDomainTFHEEvalCt P cbk ksk op cts) := by
  have : NeZero d := ⟨P.hd.ne'⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> try trivial
    exact ⟨0, by simp [LWECiphertext.phase], Int.natCast_nonneg _⟩
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    cases op <;> try trivial
    exact h1.elim fun e ⟨hp, hb⟩ =>
      phase_fullDomainTFHE_pbs_step P hpk _ _ _ e hp (hb.trans (by omega))
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    obtain ⟨e₁, hph₁, he₁⟩ := h1
    obtain ⟨e₂, hph₂, he₂⟩ := h2
    have hwrap := add_sub_phase_wrap (binarySecret q sIn) _ _ _ _ e₁ e₂ hph₁ hph₂ he₁ he₂
    cases op <;> try trivial
    · exact hwrap.1.elim fun e ⟨hph, hb⟩ => phase_fullDomainTFHE_pbs_step P hpk id _ _ e hph hb
    · exact hwrap.2.elim fun e ⟨hph, hb⟩ => phase_fullDomainTFHE_pbs_step P hpk id _ _ e hph hb
  · cases op <;> simp only [tfheFullDomainEvalPlain, fullDomainTFHEEvalCt, ValidFullDomainTFHEPair]

/-- Depth-independent preservation of `ValidFullDomainTFHEPair` across every `TFHEFullDomainOp p`
(`const`, `bootUnary g`, `bootAdd`, and `bootSub`). -/
theorem validFullDomainTFHEPair_eval {d p q n_lwe : ℕ} (P : FullDomainTFHEParams d p q n_lwe)
    {cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf} {ksk : LWEKeySwitchKey d n_lwe q P.ℓKs}
    {sIn : Fin n_lwe → Bool} (hpk : ValidFullDomainTFHEKeys P cbk ksk sIn)
    (op : TFHEFullDomainOp p) (ms : List (Option (ZMod p)))
    (cts : List (Option (LWECiphertext n_lwe q)))
    (h : List.Forall₂ (ValidFullDomainTFHEPair P sIn) ms cts) :
    ValidFullDomainTFHEPair P sIn (tfheFullDomainEvalPlain p op ms)
      (fullDomainTFHEEvalCt P cbk ksk op cts) := by
  obtain ⟨S, eb0', eb1', _, em1, _, eb1, ek, _, hcbk, h0, h1, _, _, hm1, hb1, hk, hks⟩ := hpk
  exact validFullDomainTFHEPair_eval_of_bodyKeys P
    ⟨S, eb0', eb1', em1, eb1, ek, hcbk.1, h0, h1, hcbk.2.2, fun _ => hm1, hb1, hk, hks⟩
    op ms cts h

/-! ### 3. Inline Witnesses -/

private def witF : ZMod (2 * 4) → ZMod 524287 :=
  fun x => if x.val < 4 then 0 else ((2 * (524287 / 3) : ℕ) : ZMod 524287)

private def witCBK : CircuitBootKey 1 4 524287 19 19 :=
  let S : Negacyclic (ZMod 524287) 4 := 1
  let e : Negacyclic ℤ 4 := 1
  let mkPFKS (out : Negacyclic (ZMod 524287) 4) : PrivFuncKSKey 4 4 524287 19 :=
    { maskKeys := fun i => ⟨fun j =>
        ⟨0, (2 ^ (j.val * 1) : ZMod 524287) • (S.coeffs i • out) + castPoly e⟩⟩
      bodyKey := ⟨fun j => ⟨0, (2 ^ (j.val * 1) : ZMod 524287) • out + castPoly e⟩⟩ }
  { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0
      (fun _ => e) (fun _ => e)
    pfksMask := mkPFKS (-S)
    pfksBody := mkPFKS 1 }

private def witKSK : LWEKeySwitchKey 4 1 524287 19 :=
  ⟨fun j r => ⟨0, (2 ^ (r.val * 1) : ZMod 524287) * (1 : Negacyclic (ZMod 524287) 4).coeffs j +
    (1 : ℤ)⟩⟩

-- Witness 1: Non-collapsed joint-satisfiability instantiation (not an independent evaluation) of
-- `fullDomainPBS_decode_correct` at `d = 4, p = 3, n = 1, q = 524287` (odd, `q % 3 = 1`,
-- `q % 4 = 3`), `b = 1, ℓ = 19`, `B_br = B_ks = B_pf = B_S = 1`, `s_in = ![true]`, `S = 1`, for
-- an explicit non-negacyclic `witF` (`¬ IsNegacyclicLUT 4 524287 witF`) at negative centered input
-- `μ_q = -131072` (`k_wrap = -1`, `m = 6 ∈ [4, 8)`), recovering `outMsg = 2 : ZMod 3`.
private example :
    ¬ IsNegacyclicLUT 4 524287 witF ∧
    Odd 524287 ∧
    524287 ≤ 2 ^ (19 * 1) ∧
    4 * (4 * pbsNoiseBound 1 4 1 19 1 1 19 1 + 524287 % 4) +
      524287 * (1 + BitString.weight (![true] : Fin 1 → Bool)) < 4 * 524287 ∧
    2 * 3 * fullDomainPBSNoiseBound 1 4 1 19 1 1 1 19 1 1 19 1 1 19 +
      2 * (3 - 1) * (524287 % 3) < 524287 ∧
    ZMod.modulusSwitch 3
      ((fullDomainPBS 1 1 1 1 19 witCBK witKSK witF ⟨0, ((-131072 : ℤ) : ZMod 524287)⟩).phase
        (binarySecret 524287 ![true])) = (2 : ZMod 3) := by
  have hnot : ¬ IsNegacyclicLUT 4 524287 witF := fun h => by
    have h1 := h 1
    revert h1
    decide
  have hodd : Odd 524287 := ⟨262143, by decide⟩
  have hcov : 524287 ≤ 2 ^ (19 * 1) := by decide
  have hmgn : 4 * (4 * pbsNoiseBound 1 4 1 19 1 1 19 1 + 524287 % 4) +
      524287 * (1 + BitString.weight (![true] : Fin 1 → Bool)) < 4 * 524287 := by decide
  have hbdg : 2 * 3 * fullDomainPBSNoiseBound 1 4 1 19 1 1 1 19 1 1 19 1 1 19 +
      2 * (3 - 1) * (524287 % 3) < 524287 := by decide
  have h1 : ∀ r : Fin 4, |(1 : Negacyclic ℤ 4).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hcbk : IsCircuitBootKey 1 1 ![true] (castPoly (q := 524287) (1 : Negacyclic ℤ 4)) witCBK
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => 1) (fun _ => 1) := by
    refine ⟨?_, ⟨fun _ _ => ?_, fun _ => ?_⟩, ⟨fun _ _ => ?_, fun _ => ?_⟩⟩
    · intro i
      simpa only [witCBK, map_one] using isRGSW_rgswEncrypt 1 (1 : Negacyclic (ZMod 524287) 4)
        (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0 (fun _ => 1) (fun _ => 1)
    all_goals simp [witCBK, Ciphertext.phase]
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 524287 ![true])
      (castPoly (q := 524287) (1 : Negacyclic ℤ 4)).coeffs witKSK (fun _ _ => 1) := fun _ _ => by
    simp [witKSK, LWECiphertext.phase]
  have htol : ∃ k_wrap : ℤ,
      |(2 * (4 : ℕ) : ℚ) / 524287 * (-131072 : ℤ) -
        (((6 : ZMod (2 * 4)).val : ℚ) + (k_wrap : ℚ) * (2 * (4 : ℕ) : ℚ))| ≤ (1 / 2 : ℚ) :=
    ⟨-1, by norm_num [show (6 : ZMod (2 * 4)).val = 6 by decide]⟩
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) +
      (1 + (BitString.weight (![true] : Fin 1 → Bool) : ℚ)) / 2 →
      witF (6 + (δ : ZMod (2 * 4))) = witF 6 := fun δ hδ => by
    have hw : BitString.weight (![true] : Fin 1 → Bool) = 1 := by decide
    rw [hw] at hδ
    have ⟨hlo, hhi⟩ := abs_le.mp hδ
    have hlo' : (-2 : ℤ) < δ := by exact_mod_cast (show (-2 : ℚ) < δ by linarith)
    have hhi' : δ < 2 := by exact_mod_cast (show (δ : ℚ) < 2 by linarith)
    have hfin : ∀ k : Fin 3, witF (6 + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)) = witF 6 := by decide
    have hk := hfin ⟨(δ + 1).toNat, by omega⟩
    dsimp only at hk
    rwa [show ((δ + 1).toNat : ℤ) - 1 = δ by omega] at hk
  refine ⟨hnot, hodd, hcov, hmgn, hbdg, ?_⟩
  exact fullDomainPBS_decode_correct 1 1 1 1 19 1 1 1 1 hodd hcov hcov hcov hcov ![true] 1 h1
    witCBK _ _ _ _ _ _ hcbk (fun _ _ => h1) (fun _ _ => h1) (fun _ _ => h1) (fun _ => h1)
    (fun _ _ => h1) (fun _ => h1) witKSK _ hksk (fun _ _ => by decide) witF
    ⟨0, ((-131072 : ℤ) : ZMod 524287)⟩ 6 (-131072) (1 / 2) 2 (by simp [LWECiphertext.phase])
    htol hflat hmgn (by decide) hbdg

-- Witness 2: Independent `decide` checks of `negacyclicLo` / `negacyclicHi` on lower half (`m = 1`)
-- vs upper half (`m = 6`) for `witF` (including disagreement of the wrong half), plus a concrete
-- `fullDomainPBSNoiseBound` budget failure at `q = 131071, ℓ = 17` breaking `ZMod.modulusSwitch`.
private example :
    negacyclicLo 4 524287 witF 1 = witF 1 ∧
    negacyclicHi 4 524287 witF 6 = witF 6 ∧
    negacyclicLo 4 524287 witF 6 ≠ witF 6 ∧
    ¬ (2 * 3 * fullDomainPBSNoiseBound 1 4 1 17 1 1 1 17 1 1 17 1 1 17 +
      2 * (3 - 1) * (131071 % 3) < 131071) ∧
    ZMod.modulusSwitch 3 (((2 * (131071 / 3) : ℕ) : ZMod 131071) +
      (fullDomainPBSNoiseBound 1 4 1 17 1 1 1 17 1 1 17 1 1 17 : ZMod 131071)) ≠ (2 : ZMod 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [show fullDomainPBSNoiseBound 1 4 1 17 1 1 1 17 1 1 17 1 1 17 = 30260 by decide,
    ← Nat.cast_add, ← Int.cast_natCast, ZMod.modulusSwitch_intCast (by decide),
    show round (((3 : ℕ) : ℚ) / (131071 : ℕ) * ((2 * (131071 / 3) + 30260 : ℕ) : ℤ)) = 3 by
      rw [round_eq]
      norm_num]
  decide

end Cslib.Crypto.RLWE.TFHE
