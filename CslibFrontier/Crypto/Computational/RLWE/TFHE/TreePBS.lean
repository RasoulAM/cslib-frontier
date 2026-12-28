/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
public import CslibFrontier.Init

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TFHE Tree-Based Large-Precision Programmable Bootstrapping (`Tree-PBS`)

Formalizes tree-based large-precision programmable bootstrapping over `Negacyclic (ZMod q) d`
(background: [GuimaraesBorinAranha2021, ChillottiGamaGeorgievaIzabachene2016,
ChillottiGamaGeorgievaIzabachene2017, GentrySahaiWaters2013]). Given `k` radix-`B` scalar LWE
ciphertexts and an arbitrary `B ^ k`-entry lookup table `table : (Fin k → Fin B) → ZMod q` with no
negacyclicity restriction, `treePBS` evaluates `table` using only standard blind rotations,
`sampleExtract`, `lweKeySwitch`, and LWE-to-RLWE private functional key switching (`PrivFuncKS`),
with zero `circuitBootstrap` calls and no `Odd q` requirement (working for every modulus `q > 0`,
including powers of two):

1. **Disjoint-support block indicator polynomials and leaf LUTs** (`treeBlockPolyInt`,
   `treeBlockPoly`, `treeLeafLUT`): under `B ∣ d` (and `[NeZero d]` for `treeLeafLUT`), partitions
   `[0, d)` into `B` disjoint equal-width contiguous blocks of positive width `d / B` with zero
   dead zone, proves `IsNegacyclicLUT`, and reduces block-sum rotation extraction directly to
   `TFHE.coeffs_zero_negacyclicMonomial_mul_testPoly`.
2. **Validated key bundle, encrypted `B`-way LWE packing, and blind-rotation selection**
   (`TreePFKSKey`, `treePackLWEs`, `treeSelectLWE`, `treeSelectNoiseBound`): bundles `B ∣ d` with
   `B` `PrivFuncKS` keys targeting `treeBlockPoly B d q dvd j`, packs `B` scalar LWE ciphertexts
   into one RLWE ciphertext (with `materializeCiphertext` at every fold step), and blind-rotates
   via `blindRotateAcc`. Pairwise disjoint block supports ensure input noise `≤ B_in` contributes
   `1 * B_in` rather than `B * B_in`, producing purely additive selection noise.
3. **Recursive `k`-digit `B`-ary `Tree-PBS`** (`treePBS`, `treePBSWithCount`, `treePBSNoiseBound`,
   `treePBS_correct`, `treePBS_decode_correct`): returns `⟨0, table Fin.elim0⟩` at `k = 0`, calls
   `pbs` with `treeLeafLUT` at `k = 1` (no `PrivFuncKS` keys needed), and folds `B` recursive
   sub-trees through `treeSelectLWE` for `k ≥ 2`, achieving purely additive depth-`k` noise
   `k * pbsNoiseBound + (k - 1) * B * (n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks` and exact PBS call
   count `∑ i : Fin k, B ^ i.val`.

## Scope

* All definitions in this module are computable (`0` `noncomputable` definitions) and all theorems
  are deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds. Probabilistic /
  sub-Gaussian noise bounds, computational/circular security, multi-output LUTs, and asymptotic
  runtime claims are out of scope.
* This module complements `CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecision.lean`
  (`wopPBS`), which requires `Odd q` and calls `circuitBootstrap` into a `cmuxTree`; `treePBS`
  works for arbitrary `q > 0` (including even / power-of-two moduli) and uses only blind rotations
  and `PrivFuncKSKey`.
* In `treePBS_correct`, `hq_pos`, `hbk`, `he₀`, and `he₁` are guarded on `k ≠ 0 →`,
  `hq_g` is guarded on `k ≠ 0 → n ≠ 0 →` (at `n = 0`, `blindRotateAcc` and `blindRotate` perform
  zero CMux steps), `hq_ks`, `hksk`, and `he_ksk` are guarded on `k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →` (at
  `k = 1, n = 0`, `pbs` starts from mask `0` so `lweKeySwitch` reads zero digits), and `hq_pf`,
  `hpfks`, `hem`, and `heb` are guarded on `2 ≤ k →` (not used at `k = 0` or `k = 1`).
  Every block builder and `TreePFKSKey` requires `B ∣ d`, which under `[NeZero d]` implies
  `0 < B`, `B ≤ d`, `0 < d / B`, and `B * (d / B) = d`, ruling out both over-radix collapse
  (`B > d`) and non-divisible positive-half dead zones (`[B * (d / B), d)`).
  `treePBS_decode_correct` drops `hq_pos` and derives `NeZero q` from `hbudget`. Note that
  selector ciphertexts must carry a padded scale (e.g. `⌊q / (2 * B)⌋`) keeping `m i + δ` inside
  block `idx i` in `[0, d)`.
* Concrete witnesses verify `W1` (`k = 2, B = 2, d = 8, n = 2`, even modulus `q = 2 ^ 20`, `p = 4`,
  non-negacyclic table, nonzero `s_in`, `S`, masks, and key noise) and `W2` (`k = 0` at `q = 0`
  and `k = 1` with `n = 0`, `b_g = ℓ_br = b_ks = ℓ_ks = b_pf = ℓ_pf = 0`, `q = 2 ^ 16`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.treeBlockPolyInt`, `Cslib.Crypto.RLWE.TFHE.treeBlockPoly`: integer and
  `ZMod q` disjoint-support block indicator polynomials of width `d / B`.
* `Cslib.Crypto.RLWE.TFHE.treeLeafLUT`: negacyclic lookup table mapping block `j` on `[0, d)` to
  `leaf j` and on `[d, 2 * d)` to `-leaf j`.
* `Cslib.Crypto.RLWE.TFHE.TreePFKSKey`: `B ∣ d`-validated bundle of `B` private functional
  key-switching keys targeting `treeBlockPoly B d q dvd j`.
* `Cslib.Crypto.RLWE.TFHE.treePackLWEs`: materialized `B`-way LWE-to-RLWE packer via
  `privFuncKeySwitch` over a `TreePFKSKey`.
* `Cslib.Crypto.RLWE.TFHE.treeSelectLWE`: encrypted-accumulator blind-rotation selector returning a
  refreshed scalar LWE ciphertext.
* `Cslib.Crypto.RLWE.TFHE.treeSelectNoiseBound`, `Cslib.Crypto.RLWE.TFHE.treePBSNoiseBound`:
  additive worst-case `ℓ_∞` noise bounds for `treeSelectLWE` and `treePBS`.
* `Cslib.Crypto.RLWE.TFHE.treePBS`, `Cslib.Crypto.RLWE.TFHE.treePBSWithCount`: computable recursive
  `k`-digit `B`-ary `Tree-PBS` evaluator and paired PBS-call counter.
* `Cslib.Crypto.RLWE.TFHE.treePBSImpl`, `Cslib.Crypto.RLWE.TFHE.treePBSWithCountImpl`:
  `Vector`-prefix compiler backends avoiding `Fin.cons` / `Fin.tail` closure stacking.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_treeLeafLUT`: `treeLeafLUT` satisfies `IsNegacyclicLUT`.
* `Cslib.Crypto.RLWE.TFHE.sum_smul_treeBlockPoly_eq_testPoly`: the block-weighted sum equals
  `testPoly (treeLeafLUT B d hBd vals)` under `B ∣ d` and `[NeZero d]`.
* `Cslib.Crypto.RLWE.TFHE.coeffs_zero_negacyclicMonomial_mul_treeBlockSum`: rotation by `X^{-x}`
  for `x.val` in block `j` places `vals j` at coefficient `0` under `B ∣ d`.
* `Cslib.Crypto.RLWE.TFHE.treePackLWEs_phase_and_noise_le`: disjoint-support packing phase and
  `1 * B_in + B * (n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks` noise bound.
* `Cslib.Crypto.RLWE.TFHE.treeSelectLWE_correct`: correctness and additive noise bound for
  `treeSelectLWE` (handling `n = 0` without `hq_g`).
* `Cslib.Crypto.RLWE.TFHE.treePBS_eq_treePBSImpl`,
  `Cslib.Crypto.RLWE.TFHE.treePBSWithCount_eq_treePBSWithCountImpl`: `@[csimp]` compiler-replacement
  equalities eliminating `Fin.cons` / `Fin.tail` overhead at runtime.
* `Cslib.Crypto.RLWE.TFHE.treePBSWithCount_fst`, `Cslib.Crypto.RLWE.TFHE.treePBSWithCount_snd`:
  `treePBSWithCount` matches `treePBS` and executes exactly `∑ i : Fin k, B ^ i.val` PBS calls.
* `Cslib.Crypto.RLWE.TFHE.treePBS_correct`, `Cslib.Crypto.RLWE.TFHE.treePBS_decode_correct`:
  end-to-end phase correctness and `ZMod.modulusSwitch p` decoding for arbitrary
  `table : (Fin k → Fin B) → ZMod q`.

## References

Background references only.

* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology –
  ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016][ChillottiGamaGeorgievaIzabachene2016].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Packed
  Homomorphic Operations and Efficient Circuit Bootstrapping for TFHE*, Advances in Cryptology –
  ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017][ChillottiGamaGeorgievaIzabachene2017].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology – CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013][GentrySahaiWaters2013].
* [Antonio Guimarães, Edson Borin, and Diego F. Aranha, *Revisiting the functional bootstrap in
  TFHE*, IACR Transactions on Cryptographic Hardware and Embedded Systems 2021(2), pp. 229–253,
  2021][GuimaraesBorinAranha2021].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto.RLWE Cslib.Negacyclic

/-! ### 1. Disjoint-Support Block Indicator Polynomials and Leaf LUTs -/

/-- Integer block indicator polynomial in `Negacyclic ℤ d` with coefficient `1` on
`[j * (d / B), (j + 1) * (d / B))` and `0` elsewhere, guarded by `hBd : B ∣ d` so the `B` blocks
partition `[0, d)` with zero dead zone. Public so that `@[expose]` `treeBlockPoly` elaborates
cleanly downstream. -/
@[expose] def treeBlockPolyInt (B d : ℕ) (hBd : B ∣ d) (j : Fin B) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun r : Fin d =>
    let hd := Nat.zero_lt_of_lt r.isLt
    let hw := Nat.div_pos (Nat.le_of_dvd hd hBd) (Nat.pos_of_dvd_of_pos hBd hd)
    let idx : Fin B :=
      ⟨r.val / (d / B),
        (Nat.div_lt_iff_lt_mul hw).mpr ((Nat.mul_div_cancel' hBd).symm ▸ r.isLt)⟩
    if idx = j then 1 else 0

/-- `ZMod q` block indicator polynomial in `Negacyclic (ZMod q) d` obtained by casting
`treeBlockPolyInt B d hBd j` modulo `q`. -/
@[expose] def treeBlockPoly (B d q : ℕ) (hBd : B ∣ d) (j : Fin B) : Negacyclic (ZMod q) d :=
  castPoly (treeBlockPolyInt B d hBd j)

/-- Negacyclic lookup table `ZMod (2 * d) → ZMod q` guarded by `[NeZero d]` and `hBd : B ∣ d`,
mapping block `j` of positive width `d / B` on `[0, d)` to `leaf j` and its half-period shift on
`[d, 2 * d)` to `-leaf j` with no dead zone. -/
@[expose] def treeLeafLUT (B d : ℕ) [NeZero d] (hBd : B ∣ d) {q : ℕ}
    (leaf : Fin B → ZMod q) : ZMod (2 * d) → ZMod q :=
  let _ : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  let hw :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hBd) (Nat.pos_of_dvd_of_pos hBd (NeZero.pos d))
  fun x =>
    if hx : x.val < d then
      leaf ⟨x.val / (d / B),
        (Nat.div_lt_iff_lt_mul hw).mpr ((Nat.mul_div_cancel' hBd).symm ▸ hx)⟩
    else
      -leaf ⟨(x.val - d) / (d / B),
        (Nat.div_lt_iff_lt_mul hw).mpr
          ((Nat.mul_div_cancel' hBd).symm ▸
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hx) (two_mul d ▸ ZMod.val_lt x))⟩

/-- `treeLeafLUT` satisfies `IsNegacyclicLUT d q` for all `B ∣ d`, `[NeZero d]`, `q`, and
arbitrary `leaf`. -/
theorem isNegacyclicLUT_treeLeafLUT {B d q : ℕ} [NeZero d] (hBd : B ∣ d)
    (leaf : Fin B → ZMod q) :
    IsNegacyclicLUT d q (treeLeafLUT B d hBd leaf) := by
  intro x
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  have hx : x.val < 2 * d := ZMod.val_lt x
  have hadd : (x + (d : ZMod (2 * d))).val = if x.val < d then x.val + d else x.val - d := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  unfold treeLeafLUT
  by_cases h : x.val < d
  · simp only [h, hadd, ↓reduceIte, ↓reduceDIte, show ¬ x.val + d < d by omega, Nat.add_sub_cancel]
  · simp only [h, hadd, ↓reduceIte, ↓reduceDIte, show x.val - d < d by omega, neg_neg]

/-- Weighting `treeBlockPoly B d q hBd j` by `vals j` yields `testPoly (treeLeafLUT B d hBd vals)`
under `[NeZero d]` and `hBd : B ∣ d`. -/
theorem sum_smul_treeBlockPoly_eq_testPoly {B d q : ℕ} [NeZero d] (hBd : B ∣ d)
    (vals : Fin B → ZMod q) :
    (∑ j : Fin B, vals j • treeBlockPoly B d q hBd j) = testPoly (treeLeafLUT B d hBd vals) := by
  ext r
  have hcast_r : ((r.val : ZMod (2 * d)).val) = r.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r.val < 2 * d)]
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    treeBlockPoly, coeffs_mapPoly, Int.coe_castRingHom, treeBlockPolyInt,
    coeffs_testPoly, treeLeafLUT, hcast_r, r.isLt, ↓reduceDIte,
    smul_eq_mul, apply_ite Int.cast, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Rotating `∑ u, vals u • treeBlockPoly B d q hBd u` by `X^{-x}` places `vals j` at coefficient
`0` whenever `x.val` lies in block `j` (`j * (d / B) ≤ x.val < (j + 1) * (d / B)`). -/
theorem coeffs_zero_negacyclicMonomial_mul_treeBlockSum {B d q : ℕ} [NeZero d] (hBd : B ∣ d)
    (vals : Fin B → ZMod q) (x : ZMod (2 * d)) (j : Fin B)
    (hlo : j.val * (d / B) ≤ x.val) (hhi : x.val < (j.val + 1) * (d / B)) :
    (negacyclicMonomial (2 * d - x.val) *
      ∑ u : Fin B, vals u • treeBlockPoly B d q hBd u).coeffs 0 = vals j := by
  have hw : 0 < d / B :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hBd) (Nat.pos_of_dvd_of_pos hBd (NeZero.pos d))
  have hx_lt : x.val < d := lt_of_lt_of_le hhi (by
    calc (j.val + 1) * (d / B) ≤ B * (d / B) := Nat.mul_le_mul_right _ j.isLt
      _ = d := Nat.mul_div_cancel' hBd)
  have hhi' : x.val < j.val * (d / B) + d / B := by
    simpa only [Nat.add_mul, one_mul] using hhi
  have hdiv : x.val / (d / B) = j.val :=
    (Nat.div_eq_iff hw).mpr ⟨hlo, by omega⟩
  rw [sum_smul_treeBlockPoly_eq_testPoly,
    coeffs_zero_negacyclicMonomial_mul_testPoly _ (isNegacyclicLUT_treeLeafLUT hBd vals)]
  simp only [treeLeafLUT, hx_lt, ↓reduceDIte]
  exact congrArg vals (Fin.ext hdiv)

private theorem abs_sum_smul_treeBlockPolyInt_le {B d B_in : ℕ} (hBd : B ∣ d) (e_in : Fin B → ℤ)
    (he : ∀ j : Fin B, |e_in j| ≤ B_in) (r : Fin d) :
    |(∑ j : Fin B, e_in j • treeBlockPolyInt B d hBd j).coeffs r| ≤ (B_in : ℤ) := by
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    treeBlockPolyInt, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact he _

/-! ### 2. Encrypted `B`-Way LWE Packing and Blind-Rotation Selection -/

/-- Validated bundle of `B` private functional key-switching keys for `Tree-PBS` over
`Negacyclic (ZMod q) d`, witnessing `B ∣ d` so the `B` block indicator polynomials
`treeBlockPoly B d q dvd j` partition `[0, d)` into `B` equal-width blocks with zero dead zone. -/
@[ext]
structure TreePFKSKey (n d q ℓ_pf B : ℕ) where
  /-- Divisibility witness ensuring `B` equal-width blocks partition `[0, d)`. -/
  dvd : B ∣ d
  /-- Private functional key-switching keys targeting `treeBlockPoly B d q dvd j`. -/
  keys : Fin B → PrivFuncKSKey n d q ℓ_pf

/-- Worst-case `ℓ_∞` noise bound for `treeSelectLWE`:
`B_in + B * (n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks + pbsNoiseBound ...`. -/
@[expose] def treeSelectNoiseBound (n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
    B_in : ℕ) : ℕ :=
  B_in + B * ((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks) +
    pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks

/-- Computable `B`-way LWE-to-RLWE packer: switches each `cts j` under `pfks.keys j` and
accumulates with `materializeCiphertext` at every fold step. -/
@[expose] def treePackLWEs {n d q ℓ_pf B : ℕ} (b_pf : ℕ)
    (pfks : TreePFKSKey n d q ℓ_pf B) (cts : Fin B → LWECiphertext n q) :
    Ciphertext d q :=
  Fin.foldl B
    (fun acc j => materializeCiphertext (acc + materializeCiphertext (privFuncKeySwitch b_pf
      (pfks.keys j) (cts j))))
    ⟨0, 0⟩

/-- Computable encrypted-accumulator blind-rotation selector: packs `cts` via `treePackLWEs` under
a `B ∣ d`-validated `TreePFKSKey`, blind-rotates the encrypted accumulator by
`lweModSwitch (2 * d) ct_sel`, sample-extracts, and key-switches back to `s_in`. -/
@[expose] def treeSelectLWE {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (pfks : TreePFKSKey n d q ℓ_pf B)
    (cts : Fin B → LWECiphertext n q) (ct_sel : LWECiphertext n q) : LWECiphertext n q :=
  let ct_pack := materializeCiphertext (treePackLWEs b_pf pfks cts)
  let ct_ms := lweModSwitch (2 * d) ct_sel
  let acc := blindRotateAcc b_g bk ct_ms.mask ct_ms.body ct_pack
  materializeLWECt (lweKeySwitch b_ks ksk (sampleExtract acc))

private theorem treePackLWEs_phase_eq {n d q ℓ_pf B : ℕ} (b_pf : ℕ)
    (S : Negacyclic (ZMod q) d) (pfks : TreePFKSKey n d q ℓ_pf B)
    (cts : Fin B → LWECiphertext n q) :
    (treePackLWEs b_pf pfks cts).phase S =
      ∑ j : Fin B, (privFuncKeySwitch b_pf (pfks.keys j) (cts j)).phase S := by
  have hfold (m : ℕ) (hm : m ≤ B) :
      (Fin.foldl m (fun acc (j : Fin m) =>
        materializeCiphertext (acc + materializeCiphertext
          (privFuncKeySwitch b_pf (pfks.keys ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
            (cts ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)))) ⟨0, 0⟩).phase S =
      ∑ j : Fin m, (privFuncKeySwitch b_pf (pfks.keys ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
        (cts ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)).phase S := by
    induction m with
    | zero => simp [Fin.foldl_zero, Ciphertext.phase]
    | succ m ih =>
        rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, materializeCiphertext_eq,
          materializeCiphertext_eq, Ciphertext.phase_add]
        exact congrArg (· + _) (ih (Nat.le_of_succ_le hm))
  simpa [treePackLWEs] using hfold B le_rfl

/-- **Disjoint-support packing phase and noise bound (`treePackLWEs_phase_and_noise_le`)**:
because `treeBlockPolyInt B d pfks.dvd j` have pairwise disjoint supports, input noise `≤ B_in`
contributes `1 * B_in` rather than `B * B_in`, giving total error at most
`B_in + B * (n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks`. -/
theorem treePackLWEs_phase_and_noise_le {n d q ℓ_pf B : ℕ}
    (b_pf B_pfks B_in : ℕ) (hq_pos : B ≠ 0 → 0 < q) (hq_pf : B ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
    (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d)
    (hpfks : ∀ j : Fin B,
      IsPrivFuncKSK b_pf S s_in (treeBlockPoly B d q pfks.dvd j) (pfks.keys j) (e_m j) (e_b j))
    (hem : ∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks)
    (heb : ∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks)
    (cts : Fin B → LWECiphertext n q) (vals : Fin B → ZMod q) (e_in : Fin B → ℤ)
    (hcts : ∀ j : Fin B, (cts j).phase s_in = vals j + (e_in j : ZMod q))
    (hein : ∀ j : Fin B, |e_in j| ≤ B_in) :
    ∃ e_pack : Negacyclic ℤ d,
      (treePackLWEs b_pf pfks cts).phase S =
        (∑ j : Fin B, vals j • treeBlockPoly B d q pfks.dvd j) + castPoly e_pack ∧
      ∀ r : Fin d,
        |e_pack.coeffs r| ≤
          ((B_in + B * ((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact ⟨0, by simp [treePackLWEs, Ciphertext.phase], fun _ => by simp⟩
  have : NeZero q := ⟨(hq_pos hB.ne').ne'⟩
  let e_pf : Negacyclic ℤ d := ∑ j : Fin B, privFuncKSNoise b_pf (cts j) (e_m j) (e_b j)
  let e_msg : Negacyclic ℤ d := ∑ j : Fin B, e_in j • treeBlockPolyInt B d pfks.dvd j
  refine ⟨e_msg + e_pf, ?_, ?_⟩
  · have hcast_smul (e : ℤ) (j : Fin B) :
        (e : ZMod q) • treeBlockPoly B d q pfks.dvd j =
          castPoly (e • treeBlockPolyInt B d pfks.dvd j) := by
      ext r
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, treeBlockPoly, coeffs_mapPoly,
        Int.coe_castRingHom, smul_eq_mul, Int.cast_mul]
    rw [treePackLWEs_phase_eq]
    simp_rw [phase_privFuncKeySwitch b_pf (hq_pf hB.ne') S s_in _ _ _ _ (hpfks _), hcts, add_smul,
      hcast_smul, Finset.sum_add_distrib, ← map_sum, e_msg, e_pf, map_add, add_assoc]
  · intro r
    have hmsg := abs_sum_smul_treeBlockPolyInt_le pfks.dvd e_in hein r
    have hpf : |e_pf.coeffs r| ≤ (B * ((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks) : ℕ) := by
      calc |e_pf.coeffs r|
          ≤ ∑ j : Fin B, |(privFuncKSNoise b_pf (cts j) (e_m j) (e_b j)).coeffs r| := by
            simpa only [e_pf, Negacyclic.coeffs_sum, Finset.sum_apply] using
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin B, (((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks : ℕ) : ℤ) :=
            Finset.sum_le_sum fun j _ =>
              abs_privFuncKSNoise_le b_pf B_pfks (cts j) (e_m j) (e_b j) (hem j) (heb j) r
        _ = _ := by simp [Nat.cast_mul]
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hsum := (abs_add_le (e_msg.coeffs r) (e_pf.coeffs r)).trans (add_le_add hmsg hpf)
    exact_mod_cast hsum

private theorem phase_blindRotateAcc_sharp {d q ℓ n : ℕ} [NeZero q]
    (b_g B_rgsw B_init : ℕ) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ i : Fin d, |e₀_init.coeffs i| ≤ B_init) :
    ∃ e_br : Negacyclic ℤ d,
      (blindRotateAcc b_g bk a b acc₀).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d,
        |e_br.coeffs i| ≤ B_init + n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨negacyclicMonomial (2 * d - b.val) * e₀_init, ?_, ?_⟩
    · rw [blindRotateAcc_eq, Fin.foldl_zero]
      simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        Ciphertext.phase_mulConst, hacc₀, mul_add, map_mul, mapPoly_negacyclicMonomial]
    · intro i
      simpa only [Nat.cast_zero, zero_mul, add_zero] using
        abs_negacyclicMonomial_mul_le (2 * d - b.val) he₀_init i
  · exact phase_blindRotateAcc b_g B_rgsw B_init (hq_g hn.ne') S s_in bk e₀ e₁ hbk he₀ he₁
      a b acc₀ tv e₀_init hacc₀ he₀_init

private theorem blindRotateAcc_select_correct {n d q ℓ_br ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks B_init : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hq_ks : (n ≠ 0 ∨ acc₀.mask ≠ 0) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hksk : (n ≠ 0 ∨ acc₀.mask ≠ 0) →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : (n ≠ 0 ∨ acc₀.mask ≠ 0) → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ i : Fin d, |e₀_init.coeffs i| ≤ B_init)
    (ct_sel : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outVal : ZMod q)
    (hsel : ct_sel.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hcoeff0 : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      (negacyclicMonomial (2 * d - (m + (δ : ZMod (2 * d))).val) * tv).coeffs 0 = outVal) :
    let ct_ms := lweModSwitch (2 * d) ct_sel
    let acc := blindRotateAcc b_g bk ct_ms.mask ct_ms.body acc₀
    ∃ e_out : ℤ,
      (lweKeySwitch b_ks ksk (sampleExtract acc)).phase (binarySecret q s_in) =
        outVal + (e_out : ZMod q) ∧
      |e_out| ≤ (B_init + pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  intro ct_ms acc
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q) s_in ct_sel μ_q hsel
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  have hms_bd' : |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤
      (1 + (BitString.weight s_in : ℚ)) / 2 := by
    have hq2 : ((2 * d : ℕ) : ℚ) = (2 * d : ℚ) := by
      push_cast
      rfl
    rwa [hq2] at hms_bd
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd'
    ⟨0, by simpa only [Int.cast_zero, zero_mul, add_zero] using htol⟩
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotateAcc_sharp b_g B_rgsw B_init hq_g S s_in bk
    e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body acc₀ tv e₀_init hacc₀ he₀_init
  have hms_eq : ct_ms.body - ct_ms.mask ⬝ᵥ binarySecret (2 * d) s_in = m + (δ : ZMod (2 * d)) :=
    hms_ph.trans hμ
  by_cases hact : n ≠ 0 ∨ acc₀.mask ≠ 0
  · refine ⟨e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, ?_, ?_⟩
    · rw [phase_lweKeySwitch b_ks (hq_ks hact) (binarySecret q s_in) S.coeffs ksk e_ksk (hksk hact),
        phase_sampleExtract, hbr_ph, hms_eq, Negacyclic.coeffs_add, Pi.add_apply,
        hcoeff0 δ hδ, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub]
      ring
    · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk (he_ksk hact)
      have hbr0 := hbr_bd 0
      simp only [pbsNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hks_bd hbr0 ⊢
      linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk)]
  · push Not at hact
    rcases hact with ⟨hn0, hmask0⟩
    subst hn0
    have hacc_mask : acc.mask = 0 := by
      simp [acc, blindRotateAcc_eq, Ciphertext.mulConst, hmask0]
    have hse_mask : (sampleExtract acc).mask = 0 := by
      ext j
      simp [sampleExtract_mask, hacc_mask]
    have hks_ph : (lweKeySwitch b_ks ksk (sampleExtract acc)).phase (binarySecret q s_in) =
        (acc.phase S).coeffs 0 := by
      rw [← phase_sampleExtract S acc]
      simp [LWECiphertext.phase, lweKeySwitch_mask, lweKeySwitch_body, hse_mask,
        Radix.digit_eq_div_pow_mod]
    refine ⟨e_br.coeffs 0, ?_, ?_⟩
    · rw [hks_ph, hbr_ph, hms_eq, Negacyclic.coeffs_add, Pi.add_apply, hcoeff0 δ hδ,
        coeffs_mapPoly, Int.coe_castRingHom]
    · have hbr0 := hbr_bd 0
      simp only [pbsNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_mul,
        zero_add, add_zero] at hbr0 ⊢
      exact hbr0.trans (le_add_of_nonneg_right (by positivity))

/-- **Purely additive selection correctness (`treeSelectLWE_correct`)**: selects `vals idx` from
`B` encrypted LWE ciphertexts `cts` using selector `ct_sel` with additive noise
`≤ treeSelectNoiseBound ... B_in` (requiring `hq_g` only when `n ≠ 0`). -/
theorem treeSelectLWE_correct {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
    (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d)
    (hpfks : ∀ j : Fin B,
      IsPrivFuncKSK b_pf S (binarySecret q s_in) (treeBlockPoly B d q pfks.dvd j) (pfks.keys j)
        (e_m j) (e_b j))
    (hem : ∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks)
    (heb : ∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks)
    (cts : Fin B → LWECiphertext n q) (vals : Fin B → ZMod q) (e_in : Fin B → ℤ)
    (hcts : ∀ j : Fin B, (cts j).phase (binarySecret q s_in) = vals j + (e_in j : ZMod q))
    (hein : ∀ j : Fin B, |e_in j| ≤ B_in)
    (ct_sel : LWECiphertext n q) (idx : Fin B) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hsel : ct_sel.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      idx.val * (d / B) ≤ (m + (δ : ZMod (2 * d))).val ∧
        (m + (δ : ZMod (2 * d))).val < (idx.val + 1) * (d / B)) :
    ∃ e_out : ℤ,
      (treeSelectLWE b_g b_ks b_pf bk ksk pfks cts ct_sel).phase (binarySecret q s_in) =
        vals idx + (e_out : ZMod q) ∧
      |e_out| ≤ (treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
        B_in : ℕ) := by
  obtain ⟨e_pack, hpack_ph, hpack_bd⟩ := treePackLWEs_phase_and_noise_le b_pf B_pfks B_in
    (fun _ => NeZero.pos q) (fun _ => hq_pf) S
    (binarySecret q s_in) pfks e_m e_b hpfks hem heb cts vals e_in hcts hein
  obtain ⟨e_out, hph, hbd⟩ := blindRotateAcc_select_correct b_g b_ks B_rgsw B_lweks
    (B_in + B * ((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks)) hq_g S s_in bk e₀ e₁ hbk he₀
    he₁ ksk e_ksk (treePackLWEs b_pf pfks cts)
    (∑ j : Fin B, vals j • treeBlockPoly B d q pfks.dvd j) e_pack (fun _ => hq_ks) (fun _ => hksk)
    (fun _ => he_ksk) hpack_ph hpack_bd ct_sel m μ_q tol
    (vals idx) hsel htol fun δ hδ =>
      coeffs_zero_negacyclicMonomial_mul_treeBlockSum pfks.dvd vals (m + (δ : ZMod (2 * d))) idx
        (hflat δ hδ).1 (hflat δ hδ).2
  refine ⟨e_out, ?_, ?_⟩
  · simpa only [treeSelectLWE, materializeLWECt_eq, materializeCiphertext_eq] using hph
  · have heq : B_in + B * ((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks) +
        pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks =
      treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks B_in := by
      simp only [treeSelectNoiseBound]
    exact heq ▸ hbd

/-! ### 3. Recursive `k`-Digit `B`-ary `Tree-PBS` -/

/-- Purely additive worst-case `ℓ_∞` noise bound for depth-`k` `B`-ary `treePBS`: `0` at `k = 0`,
and `(k + 1) * pbsNoiseBound + k * B * (n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks` at `k + 1`. -/
@[expose] def treePBSNoiseBound (n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) :
    ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      (k + 1) * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks +
        k * (B * ((n + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pfks))

private def treePBSGo {n d q ℓ_br ℓ_ks ℓ_pf B kTot : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Vector (LWECiphertext n q) kTot)
    (table : (Fin kTot → Fin B) → ZMod q) :
    ∀ (depth rem : ℕ), depth + rem = kTot → Vector (Fin B) depth → LWECiphertext n q
  | _, 0, h, pref => ⟨0, table fun i => pref[i.val]'(by omega)⟩
  | depth, 1, h, pref =>
      materializeLWECt (pbs b_g b_ks bk ksk
        (treeLeafLUT B d pfks.dvd fun j =>
          let full := pref.push j
          table fun i => full[i.val]'(by omega))
        (digits[depth]'(by omega)))
  | depth, rem + 2, h, pref =>
      let cts : Fin B → LWECiphertext n q := fun j =>
        treePBSGo b_g b_ks b_pf bk ksk pfks digits table (depth + 1) (rem + 1) (by omega)
          (pref.push j)
      treeSelectLWE b_g b_ks b_pf bk ksk pfks cts (digits[depth]'(by omega))

private def treePBSWithCountGo {n d q ℓ_br ℓ_ks ℓ_pf B kTot : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Vector (LWECiphertext n q) kTot)
    (table : (Fin kTot → Fin B) → ZMod q) :
    ∀ (depth rem : ℕ), depth + rem = kTot → Vector (Fin B) depth → LWECiphertext n q × ℕ
  | _, 0, h, pref => (⟨0, table fun i => pref[i.val]'(by omega)⟩, 0)
  | depth, 1, h, pref =>
      (materializeLWECt (pbs b_g b_ks bk ksk
        (treeLeafLUT B d pfks.dvd fun j =>
          let full := pref.push j
          table fun i => full[i.val]'(by omega))
        (digits[depth]'(by omega))), 1)
  | depth, rem + 2, h, pref =>
      let subs := Vector.ofFn fun j : Fin B =>
        treePBSWithCountGo b_g b_ks b_pf bk ksk pfks digits table (depth + 1) (rem + 1) (by omega)
          (pref.push j)
      (treeSelectLWE b_g b_ks b_pf bk ksk pfks (fun j => (subs[j.val]'j.isLt).1)
          (digits[depth]'(by omega)),
        1 + ∑ j : Fin B, (subs[j.val]'j.isLt).2)

/-- Computable recursive `k`-digit `B`-ary `Tree-PBS` evaluator for an arbitrary lookup table
`table : (Fin k → Fin B) → ZMod q` with no negacyclicity restriction and no `Odd q` requirement,
guarded by `pfks : TreePFKSKey n d q ℓ_pf B` (`B ∣ d`). Replaced at runtime by `treePBSImpl` via
`@[csimp]` `treePBS_eq_treePBSImpl`. -/
@[expose] def treePBS {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → ((Fin k → Fin B) → ZMod q) → LWECiphertext n q
  | 0, _, table => ⟨0, table Fin.elim0⟩
  | 1, digits, table =>
      materializeLWECt
        (pbs b_g b_ks bk ksk (treeLeafLUT B d pfks.dvd (fun j => table ![j])) (digits 0))
  | _ + 2, digits, table =>
      let cts : Fin B → LWECiphertext n q := fun j =>
        treePBS b_g b_ks b_pf bk ksk pfks (Fin.tail digits) (fun rest => table (Fin.cons j rest))
      treeSelectLWE b_g b_ks b_pf bk ksk pfks cts (digits 0)

/-- Counting twin of `treePBS` returning `(ct, pbsCalls)` where `pbsCalls` is the exact number of
blind-rotation / PBS invocations performed. Replaced at runtime by `treePBSWithCountImpl` via
`@[csimp]` `treePBSWithCount_eq_treePBSWithCountImpl`. -/
@[expose] def treePBSWithCount {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → ((Fin k → Fin B) → ZMod q) → LWECiphertext n q × ℕ
  | 0, _, table => (⟨0, table Fin.elim0⟩, 0)
  | 1, digits, table =>
      (materializeLWECt
        (pbs b_g b_ks bk ksk (treeLeafLUT B d pfks.dvd (fun j => table ![j])) (digits 0)), 1)
  | _ + 2, digits, table =>
      let subs := Vector.ofFn fun j : Fin B =>
        treePBSWithCount b_g b_ks b_pf bk ksk pfks (Fin.tail digits)
          (fun rest => table (Fin.cons j rest))
      (treeSelectLWE b_g b_ks b_pf bk ksk pfks (fun j => (subs[j.val]'j.isLt).1) (digits 0),
        1 + ∑ j : Fin B, (subs[j.val]'j.isLt).2)

/-- Materialized `Vector`-prefix compiler backend for `treePBS`: indexes `Vector.ofFn digits` by
offset and extends `pref : Vector (Fin B) depth` with `pref.push j` (zero `Fin.cons` / `Fin.tail`
closures). -/
def treePBSImpl {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    {k : ℕ} (digits : Fin k → LWECiphertext n q) (table : (Fin k → Fin B) → ZMod q) :
    LWECiphertext n q :=
  match k, digits, table with
  | 0, _, table => ⟨0, table Fin.elim0⟩
  | k + 1, digits, table =>
      treePBSGo b_g b_ks b_pf bk ksk pfks (Vector.ofFn digits) table 0 (k + 1) (by omega) #v[]

/-- Materialized `Vector`-prefix compiler backend for `treePBSWithCount`. -/
def treePBSWithCountImpl {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    {k : ℕ} (digits : Fin k → LWECiphertext n q) (table : (Fin k → Fin B) → ZMod q) :
    LWECiphertext n q × ℕ :=
  match k, digits, table with
  | 0, _, table => (⟨0, table Fin.elim0⟩, 0)
  | k + 1, digits, table =>
      treePBSWithCountGo b_g b_ks b_pf bk ksk pfks (Vector.ofFn digits) table 0 (k + 1)
        (by omega) #v[]

private theorem treePBSGo_eq {n d q ℓ_br ℓ_ks ℓ_pf B kTot : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Fin kTot → LWECiphertext n q) (table : (Fin kTot → Fin B) → ZMod q) :
    ∀ (rem depth : ℕ) (h : depth + rem = kTot) (pref : Vector (Fin B) depth),
      treePBSGo b_g b_ks b_pf bk ksk pfks (Vector.ofFn digits) table depth rem h pref =
        treePBS b_g b_ks b_pf bk ksk pfks
          (fun i : Fin rem => digits ⟨depth + i.val, by omega⟩)
          (fun rest : Fin rem → Fin B => table fun i : Fin kTot =>
            if hlt : i.val < depth then pref[i.val]'hlt
            else rest ⟨i.val - depth, by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
      intro depth h pref
      refine congrArg (LWECiphertext.mk 0) (congrArg table (funext fun i => ?_))
      simp [show i.val < depth by omega]
  | succ rem ih =>
      cases rem with
      | zero =>
          intro depth h pref
          simp only [treePBSGo, treePBS, Vector.getElem_ofFn, Fin.val_zero, Nat.add_zero]
          refine congrArg (fun f => materializeLWECt (pbs b_g b_ks bk ksk
            (treeLeafLUT B d pfks.dvd f) (digits ⟨depth, by omega⟩)))
            (funext fun j => congrArg table (funext fun i => ?_))
          rw [Vector.getElem_push]
          split_ifs with hlt
          · rfl
          · have : i.val - depth = 0 := by omega
            simp [this]
      | succ rem =>
          intro depth h pref
          simp only [treePBSGo, treePBS, Vector.getElem_ofFn, Fin.val_zero, Nat.add_zero]
          congr 1
          funext j
          rw [ih (depth + 1) (by omega) (pref.push j)]
          congr 1
          · funext i
            exact congrArg digits (Fin.ext (by dsimp only [Fin.tail]; rw [Fin.val_succ]; omega))
          · funext rest
            refine congrArg table (funext fun i => ?_)
            by_cases hlt : i.val < depth
            · simp [hlt, show i.val < depth + 1 by omega]
            · by_cases heq : i.val = depth
              · subst heq
                simp
              · rw [dite_eq_right (show ¬ i.val < depth + 1 by omega), dite_eq_right hlt,
                  show (⟨i.val - depth, by omega⟩ : Fin (rem + 2)) =
                    (⟨i.val - (depth + 1), by omega⟩ : Fin (rem + 1)).succ from
                    Fin.ext (by rw [Fin.val_succ]; dsimp only; omega), Fin.cons_succ]

private theorem treePBSWithCountGo_eq {n d q ℓ_br ℓ_ks ℓ_pf B kTot : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Fin kTot → LWECiphertext n q) (table : (Fin kTot → Fin B) → ZMod q) :
    ∀ (rem depth : ℕ) (h : depth + rem = kTot) (pref : Vector (Fin B) depth),
      treePBSWithCountGo b_g b_ks b_pf bk ksk pfks (Vector.ofFn digits) table depth rem h pref =
        treePBSWithCount b_g b_ks b_pf bk ksk pfks
          (fun i : Fin rem => digits ⟨depth + i.val, by omega⟩)
          (fun rest : Fin rem → Fin B => table fun i : Fin kTot =>
            if hlt : i.val < depth then pref[i.val]'hlt
            else rest ⟨i.val - depth, by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
      intro depth h pref
      refine Prod.ext (congrArg (LWECiphertext.mk 0) (congrArg table (funext fun i => ?_))) rfl
      simp [show i.val < depth by omega]
  | succ rem ih =>
      cases rem with
      | zero =>
          intro depth h pref
          refine Prod.ext ?_ rfl
          simp only [treePBSWithCountGo, treePBSWithCount, Vector.getElem_ofFn, Fin.val_zero,
            Nat.add_zero]
          refine congrArg (fun f => materializeLWECt (pbs b_g b_ks bk ksk
            (treeLeafLUT B d pfks.dvd f) (digits ⟨depth, by omega⟩)))
            (funext fun j => congrArg table (funext fun i => ?_))
          rw [Vector.getElem_push]
          split_ifs with hlt
          · rfl
          · have : i.val - depth = 0 := by omega
            simp [this]
      | succ rem =>
          intro depth h pref
          have hsub (j : Fin B) :
              treePBSWithCountGo b_g b_ks b_pf bk ksk pfks (Vector.ofFn digits) table
                (depth + 1) (rem + 1) (by omega) (pref.push j) =
              treePBSWithCount b_g b_ks b_pf bk ksk pfks
                (Fin.tail fun i : Fin (rem + 2) => digits ⟨depth + i.val, by omega⟩)
                (fun rest => table fun i : Fin kTot =>
                  if hlt : i.val < depth then pref[i.val]'hlt
                  else (Fin.cons j rest : Fin (rem + 2) → Fin B) ⟨i.val - depth, by omega⟩) := by
            rw [ih (depth + 1) (by omega) (pref.push j)]
            congr 1
            · funext i
              exact congrArg digits (Fin.ext (by dsimp only [Fin.tail]; rw [Fin.val_succ]; omega))
            · funext rest
              refine congrArg table (funext fun i => ?_)
              by_cases hlt : i.val < depth
              · simp [hlt, show i.val < depth + 1 by omega]
              · by_cases heq : i.val = depth
                · subst heq
                  simp
                · rw [dite_eq_right (show ¬ i.val < depth + 1 by omega), dite_eq_right hlt,
                    show (⟨i.val - depth, by omega⟩ : Fin (rem + 2)) =
                      (⟨i.val - (depth + 1), by omega⟩ : Fin (rem + 1)).succ from
                      Fin.ext (by rw [Fin.val_succ]; dsimp only; omega), Fin.cons_succ]
          simp only [treePBSWithCountGo, treePBSWithCount, Vector.getElem_ofFn, Fin.val_zero,
            Nat.add_zero, hsub]

/-- Compiled code replaces `treePBS` with `treePBSImpl`, eliminating exponential `Fin.cons` /
`Fin.tail` closure stacking across tree levels. -/
@[csimp] theorem treePBS_eq_treePBSImpl : @treePBS = @treePBSImpl := by
  funext n d q ℓ_br ℓ_ks ℓ_pf B _ b_g b_ks b_pf bk ksk pfks k digits table
  cases k with
  | zero => rfl
  | succ k =>
      simp only [treePBSImpl, treePBSGo_eq, Nat.zero_add, Nat.not_lt_zero, ↓reduceDIte,
        Nat.sub_zero, Fin.eta]

/-- Compiled code replaces `treePBSWithCount` with `treePBSWithCountImpl`. -/
@[csimp] theorem treePBSWithCount_eq_treePBSWithCountImpl :
    @treePBSWithCount = @treePBSWithCountImpl := by
  funext n d q ℓ_br ℓ_ks ℓ_pf B _ b_g b_ks b_pf bk ksk pfks k digits table
  cases k with
  | zero => rfl
  | succ k =>
      simp only [treePBSWithCountImpl, treePBSWithCountGo_eq, Nat.zero_add, Nat.not_lt_zero,
        ↓reduceDIte, Nat.sub_zero, Fin.eta]

/-- The ciphertext returned by `treePBSWithCount` equals `treePBS`. -/
theorem treePBSWithCount_fst {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Fin k → LWECiphertext n q) (table : (Fin k → Fin B) → ZMod q) :
    (treePBSWithCount b_g b_ks b_pf bk ksk pfks digits table).1 =
      treePBS b_g b_ks b_pf bk ksk pfks digits table := by
  induction k with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ _ =>
          simp only [treePBSWithCount, treePBS, Vector.getElem_ofFn, ih]

/-- `treePBSWithCount` executes exactly `∑ i : Fin k, B ^ i.val` blind-rotation / PBS calls. -/
theorem treePBSWithCount_snd {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Fin k → LWECiphertext n q) (table : (Fin k → Fin B) → ZMod q) :
    (treePBSWithCount b_g b_ks b_pf bk ksk pfks digits table).2 = ∑ i : Fin k, B ^ i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => simp [treePBSWithCount]
      | succ k =>
          have hstep : ∑ i : Fin (k + 2), B ^ i.val = 1 + B * ∑ i : Fin (k + 1), B ^ i.val := by
            rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ']
          rw [treePBSWithCount, hstep]
          simp only [Vector.getElem_ofFn, ih, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem treePBS_correct_one {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks b_pf B_rgsw B_lweks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw)
    (he₁ : ∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (digits : Fin 1 → LWECiphertext n q) (table : (Fin 1 → Fin B) → ZMod q)
    (idx : Fin 1 → Fin B) (m : Fin 1 → ZMod (2 * d)) (μ_q : Fin 1 → ℤ) (tol : Fin 1 → ℚ)
    (hct : ∀ i : Fin 1, (digits i).phase (binarySecret q s_in) = (μ_q i : ZMod q))
    (htol : ∀ i : Fin 1, |(2 * d : ℚ) / q * μ_q i - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin 1, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (1 + (BitString.weight s_in : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B)) :
    ∃ e_out : ℤ,
      (treePBS b_g b_ks b_pf bk ksk pfks digits table).phase (binarySecret q s_in) =
        table idx + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  let leaf : Fin B → ZMod q := fun j => table ![j]
  have hidx : leaf (idx 0) = table idx :=
    congrArg table (funext fun i => by
      fin_cases i
      rfl)
  obtain ⟨e_out, hph, hbd⟩ := blindRotateAcc_select_correct b_g b_ks B_rgsw B_lweks 0 hq_g S
    s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk ⟨0, testPoly (treeLeafLUT B d pfks.dvd leaf)⟩
    (testPoly (treeLeafLUT B d pfks.dvd leaf)) 0
    (fun h => hq_ks (h.resolve_right (by simp)))
    (fun h => hksk (h.resolve_right (by simp)))
    (fun h => he_ksk (h.resolve_right (by simp)))
    (by simp [Ciphertext.phase]) (fun _ => by simp)
    (digits 0) (m 0) (μ_q 0) (tol 0) (table idx) (hct 0) (htol 0) fun δ hδ => by
      rw [← sum_smul_treeBlockPoly_eq_testPoly pfks.dvd leaf, ← hidx]
      exact coeffs_zero_negacyclicMonomial_mul_treeBlockSum pfks.dvd leaf
        (m 0 + (δ : ZMod (2 * d))) (idx 0) (hflat 0 δ hδ).1 (hflat 0 δ hδ).2
  have hbr_eq : blindRotate b_g bk (lweModSwitch (2 * d) (digits 0)).mask
      (lweModSwitch (2 * d) (digits 0)).body (testPoly (treeLeafLUT B d pfks.dvd leaf)) =
      blindRotateAcc b_g bk (lweModSwitch (2 * d) (digits 0)).mask
        (lweModSwitch (2 * d) (digits 0)).body ⟨0, testPoly (treeLeafLUT B d pfks.dvd leaf)⟩ := by
    rw [blindRotate_eq, blindRotateAcc_eq, Ciphertext.mulConst]
    simp
  exact ⟨e_out, by simpa only [treePBS, materializeLWECt_eq, pbs_eq, hbr_eq, leaf] using hph,
    by simpa only [zero_add] using hbd⟩

/-- **End-to-end `Tree-PBS` phase and noise theorem (`treePBS_correct`)**: evaluates any
arbitrary table `table : (Fin k → Fin B) → ZMod q` on `k` radix-`B` LWE ciphertexts with purely
additive noise `≤ treePBSNoiseBound`, working for every `q > 0` (including even / power-of-two `q`)
and every radix `B ∣ d` witnessed by `pfks : TreePFKSKey`. All key and modulus premises are
guarded on `k ≠ 0 →` (`hq_g` on `k ≠ 0 → n ≠ 0 →`, `hq_ks`/`hksk`/`he_ksk` on
`k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →`, and `PrivFuncKS` premises on `2 ≤ k →`). -/
theorem treePBS_correct {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d]
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks : ℕ)
    (hq_pos : k ≠ 0 → 0 < q)
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : k ≠ 0 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : k ≠ 0 → ∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw)
    (he₁ : k ≠ 0 → ∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
    (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d)
    (hpfks : 2 ≤ k → ∀ j : Fin B,
      IsPrivFuncKSK b_pf S (binarySecret q s_in) (treeBlockPoly B d q pfks.dvd j) (pfks.keys j)
        (e_m j) (e_b j))
    (hem : 2 ≤ k → ∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks)
    (heb : 2 ≤ k → ∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks)
    (digits : Fin k → LWECiphertext n q) (table : (Fin k → Fin B) → ZMod q)
    (idx : Fin k → Fin B) (m : Fin k → ZMod (2 * d)) (μ_q : Fin k → ℤ) (tol : Fin k → ℚ)
    (hct : ∀ i : Fin k, (digits i).phase (binarySecret q s_in) = (μ_q i : ZMod q))
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / q * μ_q i - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (1 + (BitString.weight s_in : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B)) :
    ∃ e_out : ℤ,
      (treePBS b_g b_ks b_pf bk ksk pfks digits table).phase (binarySecret q s_in) =
        table idx + (e_out : ZMod q) ∧
      |e_out| ≤ (treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k :
        ℕ) := by
  induction k with
  | zero =>
      exact ⟨0, by simp [treePBS, LWECiphertext.phase, Subsingleton.elim Fin.elim0 idx], by simp⟩
  | succ k ih =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have : NeZero q := ⟨(hq_pos hk).ne'⟩
      cases k with
      | zero =>
          obtain ⟨e_out, hph, hbd⟩ := treePBS_correct_one b_g b_ks b_pf B_rgsw B_lweks
            (hq_g hk) (fun hn => hq_ks hk (Or.inl hn)) S s_in bk e₀ e₁ (hbk hk)
            (he₀ hk) (he₁ hk) ksk e_ksk (fun hn => hksk hk (Or.inl hn))
            (fun hn => he_ksk hk (Or.inl hn)) pfks digits table idx m μ_q tol hct htol hflat
          exact ⟨e_out, hph, by
            simpa only [treePBSNoiseBound, Nat.zero_add, one_mul, zero_mul, add_zero] using hbd⟩
      | succ k =>
          have hk2 : 2 ≤ k + 2 := by omega
          have hsub (j : Fin B) := ih (fun _ => hq_pos hk) (fun _ => hq_g hk)
            (fun _ _ => hq_ks hk (Or.inr hk2))
            (fun h2 => hq_pf (Nat.le_succ_of_le h2)) (fun _ => hbk hk)
            (fun _ => he₀ hk) (fun _ => he₁ hk) (fun _ _ => hksk hk (Or.inr hk2))
            (fun _ _ => he_ksk hk (Or.inr hk2))
            (fun h2 => hpfks (Nat.le_succ_of_le h2)) (fun h2 => hem (Nat.le_succ_of_le h2))
            (fun h2 => heb (Nat.le_succ_of_le h2)) (Fin.tail digits)
            (fun rest => table (Fin.cons j rest)) (Fin.tail idx) (Fin.tail m) (Fin.tail μ_q)
            (Fin.tail tol) (fun i => hct i.succ) (fun i => htol i.succ) (fun i => hflat i.succ)
          choose e_sub hsub_ph hsub_bd using hsub
          obtain ⟨e_out, hph, hbd⟩ := treeSelectLWE_correct b_g b_ks b_pf B_rgsw B_lweks B_pfks
            (treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks (k + 1))
            (hq_g hk) (hq_ks hk (Or.inr hk2)) (hq_pf hk2) S s_in bk e₀ e₁ (hbk hk)
            (he₀ hk) (he₁ hk) ksk e_ksk (hksk hk (Or.inr hk2)) (he_ksk hk (Or.inr hk2)) pfks e_m
            e_b (hpfks hk2) (hem hk2) (heb hk2)
            (fun j => treePBS b_g b_ks b_pf bk ksk pfks (Fin.tail digits)
              (fun rest => table (Fin.cons j rest)))
            (fun j => table (Fin.cons j (Fin.tail idx))) e_sub hsub_ph hsub_bd
            (digits 0) (idx 0) (m 0) (μ_q 0) (tol 0) (hct 0) (htol 0) (hflat 0)
          refine ⟨e_out, ?_, ?_⟩
          · simpa only [treePBS, Fin.cons_self_tail] using hph
          · have hnb :
                treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
                  (treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
                    (k + 1)) =
                treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
                  (k + 2) := by
              simp only [treeSelectNoiseBound, treePBSNoiseBound]
              ring
            exact hbd.trans_eq (congrArg Nat.cast hnb)

/-- **End-to-end `Tree-PBS` decoding correctness (`treePBS_decode_correct`)**: when
`table idx` encodes `outMsg : ZMod p` at scale `⌊q / p⌋` and `hbudget` holds (which also derives
`NeZero q`), `ZMod.modulusSwitch p` recovers `outMsg` from `treePBS ... digits table`. -/
theorem treePBS_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf B k p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks : ℕ)
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : k ≠ 0 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : k ≠ 0 → ∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw)
    (he₁ : k ≠ 0 → ∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (pfks : TreePFKSKey n d q ℓ_pf B)
    (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
    (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d)
    (hpfks : 2 ≤ k → ∀ j : Fin B,
      IsPrivFuncKSK b_pf S (binarySecret q s_in) (treeBlockPoly B d q pfks.dvd j) (pfks.keys j)
        (e_m j) (e_b j))
    (hem : 2 ≤ k → ∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks)
    (heb : 2 ≤ k → ∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks)
    (digits : Fin k → LWECiphertext n q) (table : (Fin k → Fin B) → ZMod q)
    (idx : Fin k → Fin B) (m : Fin k → ZMod (2 * d)) (μ_q : Fin k → ℤ) (tol : Fin k → ℚ)
    (outMsg : ZMod p)
    (hct : ∀ i : Fin k, (digits i).phase (binarySecret q s_in) = (μ_q i : ZMod q))
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / q * μ_q i - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (1 + (BitString.weight s_in : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B))
    (htable : table idx = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((treePBS b_g b_ks b_pf bk ksk pfks digits table).phase (binarySecret q s_in)) = outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_out, hph, hbd⟩ := treePBS_correct b_g b_ks b_pf B_rgsw B_lweks B_pfks
    (fun _ => NeZero.pos q) hq_g hq_ks hq_pf S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk
    he_ksk pfks e_m e_b hpfks hem heb digits table idx m μ_q tol hct htol hflat
  rw [hph, htable, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget

/-! ### 4. Concrete Non-Vacuous and Boundary Witnesses -/

private abbrev wit1Q : ℕ := 2 ^ 20

private abbrev wit1SIn : Fin 2 → Bool := ![true, true]

private def wit1S : Negacyclic (ZMod wit1Q) 8 := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]

private def wit1E : Negacyclic ℤ 8 := 1

private def wit1Bk : Fin 2 → RGSWCiphertext 8 wit1Q 10 := fun i =>
  rgswEncrypt 2 wit1S (if wit1SIn i then 1 else 0)
    (fun _ => 1) (fun _ => 1) (fun _ => wit1E) (fun _ => wit1E)

private def wit1Ksk : LWEKeySwitchKey 8 2 wit1Q 10 :=
  ⟨fun j r => ⟨![1, 1], ![1, 1] ⬝ᵥ binarySecret wit1Q wit1SIn +
    (2 ^ (r.val * 2) : ZMod wit1Q) * wit1S.coeffs j + 1⟩⟩

private def wit1Pfks : TreePFKSKey 2 8 wit1Q 10 2 :=
  ⟨by decide, fun j =>
    { maskKeys := fun i =>
        kskEncrypt 2 wit1S
          (binarySecret wit1Q wit1SIn i • treeBlockPoly 2 8 wit1Q (by decide) j)
          (fun _ => 1) (fun _ => wit1E)
      bodyKey := kskEncrypt 2 wit1S (treeBlockPoly 2 8 wit1Q (by decide) j)
        (fun _ => 1) (fun _ => wit1E) }⟩

private def wit1Table : (Fin 2 → Fin 2) → ZMod wit1Q := fun x =>
  if x 0 = 0 ∧ x 1 = 0 then ((1 * (wit1Q / 4) : ℕ) : ZMod wit1Q)
  else if x 0 = 0 ∧ x 1 = 1 then ((2 * (wit1Q / 4) : ℕ) : ZMod wit1Q)
  else if x 0 = 1 ∧ x 1 = 0 then ((1 * (wit1Q / 4) : ℕ) : ZMod wit1Q)
  else ((3 * (wit1Q / 4) : ℕ) : ZMod wit1Q)

private def wit1Digit : LWECiphertext 2 wit1Q :=
  ⟨![1, 2], ![1, 2] ⬝ᵥ binarySecret wit1Q wit1SIn + ((6 * (wit1Q / 16) : ℕ) : ZMod wit1Q)⟩

-- W1a: Non-negacyclicity, even `q = 2 ^ 20`, and exact PBS count `3` for `k = 2, B = 2`.
private example :
    ¬ Odd wit1Q ∧ wit1Table ![0, 0] ≠ -wit1Table ![1, 0] ∧ wit1Table ![0, 1] ≠ -wit1Table ![1, 1] ∧
      (treePBSWithCount 2 2 2 wit1Bk wit1Ksk wit1Pfks (fun _ => wit1Digit) wit1Table).2 = 3 := by
  have hne1 : wit1Table ![0, 0] ≠ -wit1Table ![1, 0] := fun h => by
    have hsum : ((524288 : ℕ) : ZMod wit1Q) = 0 := by
      have h0 : wit1Table ![0, 0] + wit1Table ![1, 0] = 0 := by rw [h, neg_add_cancel]
      have h1 : ((524288 : ℕ) : ZMod wit1Q) = wit1Table ![0, 0] + wit1Table ![1, 0] := by
        simp only [wit1Table, wit1Q]
        norm_num
      exact h1.trans h0
    have hv := congrArg ZMod.val hsum
    rw [ZMod.val_natCast_of_lt (by norm_num [wit1Q]), ZMod.val_zero] at hv
    omega
  have hne2 : wit1Table ![0, 1] ≠ -wit1Table ![1, 1] := fun h => by
    have hsum : ((262144 : ℕ) : ZMod wit1Q) = 0 := by
      have h0 : wit1Table ![0, 1] + wit1Table ![1, 1] = 0 := by rw [h, neg_add_cancel]
      have h1 : wit1Table ![0, 1] + wit1Table ![1, 1] = ((262144 : ℕ) : ZMod wit1Q) := by
        simp only [wit1Table, wit1Q]
        have hq0 : ((2 ^ 20 : ℕ) : ZMod wit1Q) = 0 := ZMod.natCast_self wit1Q
        norm_num
        have hsplit : (1310720 : ZMod wit1Q) = ((2 ^ 20 : ℕ) : ZMod wit1Q) + 262144 := by norm_num
        rw [hsplit, hq0, zero_add]
      exact h1.symm.trans h0
    have hv := congrArg ZMod.val hsum
    rw [ZMod.val_natCast_of_lt (by norm_num [wit1Q]), ZMod.val_zero] at hv
    omega
  exact ⟨by
      rintro ⟨t, ht⟩
      dsimp only [wit1Q] at ht
      omega, hne1, hne2, by
    rw [treePBSWithCount_snd]
    decide⟩

-- W1b: Active `k = 2, B = 2, d = 8, n = 2` decoding witness over EVEN `q = 2 ^ 20` (`p = 4`,
-- `b_g = b_ks = b_pf = 2`, `ℓ_br = ℓ_ks = ℓ_pf = 10`, `s_in = ![true, true]`, `S = X`, nonzero
-- masks and key errors) evaluating `wit1Table` at `idx = ![1, 1]` to `3 : ZMod 4`.
private example :
    ZMod.modulusSwitch 4
      ((treePBS 2 2 2 wit1Bk wit1Ksk wit1Pfks (fun _ => wit1Digit) wit1Table).phase
        (binarySecret wit1Q wit1SIn)) = (3 : ZMod 4) := by
  have he : ∀ r : Fin 8, |wit1E.coeffs r| ≤ (1 : ℕ) := fun r => by
    simpa only [wit1E, Nat.cast_one] using Negacyclic.abs_one_coeffs_le (d := 8) r
  have hbk : IsBootstrappingKey 2 wit1S wit1SIn wit1Bk (fun _ _ => wit1E) (fun _ _ => wit1E) :=
    fun i => isRGSW_rgswEncrypt 2 wit1S (if wit1SIn i then 1 else 0) _ _ _ _
  have hksk :
      IsLWEKeySwitchKey 2 (binarySecret wit1Q wit1SIn) wit1S.coeffs wit1Ksk (fun _ _ => 1) :=
    fun j r => by
      simp only [wit1Ksk, LWECiphertext.phase]
      ring
  have hpfks : ∀ j : Fin 2, IsPrivFuncKSK 2 wit1S (binarySecret wit1Q wit1SIn)
      (treeBlockPoly 2 8 wit1Q wit1Pfks.dvd j) (wit1Pfks.keys j) (fun _ _ => wit1E)
      (fun _ => wit1E) := fun j =>
    ⟨fun i => isKSK_kskEncrypt 2 wit1S _ _ _, isKSK_kskEncrypt 2 wit1S _ _ _⟩
  have hct : ∀ i : Fin 2,
      wit1Digit.phase (binarySecret wit1Q wit1SIn) =
        (((6 * (wit1Q / 16) : ℕ) : ℤ) : ZMod wit1Q) := fun _ => by
    simp only [wit1Digit, LWECiphertext.phase, add_sub_cancel_left, Int.cast_natCast]
  have hflat : ∀ i : Fin 2, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (1 + (BitString.weight wit1SIn : ℚ)) / 2 →
      ((![1, 1] : Fin 2 → Fin 2) i).val * (8 / 2) ≤ ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val ∧
        ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val <
          (((![1, 1] : Fin 2 → Fin 2) i).val + 1) * (8 / 2) := by
    intro i δ hδ
    have hi : (![1, 1] : Fin 2 → Fin 2) i = 1 := by
      fin_cases i <;> rfl
    rw [hi]
    have hw : BitString.weight wit1SIn = 2 := by decide
    have ⟨hl, hr⟩ := abs_le.mp (show |(δ : ℚ)| ≤ 3 / 2 by
      rw [hw] at hδ
      norm_num at hδ ⊢
      exact hδ)
    have hlo : -1 ≤ δ := by
      by_contra hc
      have : (δ : ℚ) ≤ -2 := by exact_mod_cast (by omega : δ ≤ -2)
      linarith
    have hhi : δ ≤ 1 := by
      by_contra hc
      have : (2 : ℚ) ≤ δ := by exact_mod_cast (by omega : 2 ≤ δ)
      linarith
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  have hval3 : (3 : ZMod 4).val = 3 := by decide
  have hval6 : (6 : ZMod (2 * 8)).val = 6 := by decide
  exact treePBS_decode_correct (p := 4) 2 2 2 1 1 1 (fun _ _ => by norm_num [wit1Q])
    (fun _ _ => by norm_num [wit1Q]) (fun _ => by norm_num [wit1Q])
    wit1S wit1SIn wit1Bk _ _ (fun _ => hbk) (fun _ _ _ => he) (fun _ _ _ => he)
    wit1Ksk _ (fun _ _ => hksk)
    (fun _ _ _ _ => by simp) wit1Pfks _ _ (fun _ => hpfks) (fun _ _ _ _ => he) (fun _ _ _ => he)
    (fun _ => wit1Digit) wit1Table ![1, 1] (fun _ => (6 : ZMod (2 * 8)))
    (fun _ => (6 * (wit1Q / 16) : ℕ))
    (fun _ => 0) (3 : ZMod 4) hct (fun _ => by
      simp only [hval6, wit1Q]
      norm_num) hflat
    (by simp [wit1Table, wit1Q, hval3])
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound, wit1Q]
      norm_num)

-- W2: Boundary witnesses showing `k ≠ 0 →` at `k = 0, q = 0` (`b_g = b_ks = b_pf = 0`,
-- `ℓ_br = ℓ_ks = ℓ_pf = 0`) and `2 ≤ k →` / `n ≠ 0 →` at `k = 1, n = 0, q = 2 ^ 16`
-- (`b_g = ℓ_br = b_ks = ℓ_ks = b_pf = ℓ_pf = 0`, so `hq_g`, `hq_ks`, and `hq_pf` are inactive).
private example :
    let ct0 : LWECiphertext 0 0 := ⟨Fin.elim0, 7⟩
    let bk0 : Fin 0 → RGSWCiphertext 8 0 0 := Fin.elim0
    let ksk0 : LWEKeySwitchKey 8 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let pfks0 : TreePFKSKey 0 8 0 0 1 := ⟨by decide, fun _ => ⟨Fin.elim0, ⟨Fin.elim0⟩⟩⟩
    let bk1 : Fin 0 → RGSWCiphertext 8 (2 ^ 16) 0 := Fin.elim0
    let ksk1 : LWEKeySwitchKey 8 0 (2 ^ 16) 0 := ⟨fun _ => Fin.elim0⟩
    let pfks1 : TreePFKSKey 0 8 (2 ^ 16) 0 2 := ⟨by decide, fun _ => ⟨Fin.elim0, ⟨Fin.elim0⟩⟩⟩
    let tbl1 : (Fin 1 → Fin 2) → ZMod (2 ^ 16) := fun x =>
      if x 0 = 0 then ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
      else ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
    let dig1 : Fin 1 → LWECiphertext 0 (2 ^ 16) := fun _ =>
      ⟨Fin.elim0, ((6 * (2 ^ 16 / 16) : ℕ) : ZMod (2 ^ 16))⟩
    (treePBS 0 0 0 bk0 ksk0 pfks0 (k := 0) Fin.elim0 (fun _ => 7) = ct0) ∧
    ((treePBSWithCount 0 0 0 bk0 ksk0 pfks0 (k := 0) Fin.elim0 (fun _ => 7)).2 = 0) ∧
    (¬ (2 ^ 16 ≤ 2 ^ (0 * 0))) ∧
    ((treePBSWithCount 0 0 0 bk1 ksk1 pfks1 dig1 tbl1).2 = 1) ∧
    ZMod.modulusSwitch 4
      ((treePBS 0 0 0 bk1 ksk1 pfks1 dig1 tbl1).phase (binarySecret (2 ^ 16) Fin.elim0)) =
        (3 : ZMod 4) := by
  intro ct0 bk0 ksk0 pfks0 bk1 ksk1 pfks1 tbl1 dig1
  have hflat1 : ∀ i : Fin 1, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (1 + (BitString.weight (Fin.elim0 : Fin 0 → Bool) : ℚ)) / 2 →
      ((![1] : Fin 1 → Fin 2) i).val * (8 / 2) ≤ ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val ∧
        ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val <
          (((![1] : Fin 1 → Fin 2) i).val + 1) * (8 / 2) := by
    intro i δ hδ
    have hi : (![1] : Fin 1 → Fin 2) i = 1 := by
      fin_cases i
      rfl
    rw [hi]
    have hw : BitString.weight (Fin.elim0 : Fin 0 → Bool) = 0 := by decide
    have hδ0 : δ = 0 := by
      have habs : |(δ : ℚ)| ≤ 1 / 2 := by simpa [hw] using hδ
      have ⟨hl, hr⟩ := abs_le.mp habs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (δ : ℚ) ≤ -1 := by exact_mod_cast (by omega : δ ≤ -1)
        linarith
      · have : (1 : ℚ) ≤ δ := by exact_mod_cast (by omega : 1 ≤ δ)
        linarith
    subst hδ0
    decide
  have hval6 : (6 : ZMod (2 * 8)).val = 6 := by decide
  have hval3 : (3 : ZMod 4).val = 3 := by decide
  have hdec1 := treePBS_decode_correct (p := 4) 0 0 0 0 0 0
    (fun _ hn => (hn rfl).elim) (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    (fun h2 => by omega)
    (1 : Negacyclic (ZMod (2 ^ 16)) 8) Fin.elim0 bk1 Fin.elim0 Fin.elim0
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    ksk1 (fun _ r => Fin.elim0 r) (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    pfks1 (fun _ i => Fin.elim0 i) (fun _ r => Fin.elim0 r)
    (fun h2 => by omega) (fun h2 => by omega) (fun h2 => by omega)
    dig1 tbl1 ![1] (fun _ => (6 : ZMod (2 * 8))) (fun _ => (6 * (2 ^ 16 / 16) : ℕ)) (fun _ => 0)
    (3 : ZMod 4) (fun _ => by simp [dig1, LWECiphertext.phase])
    (fun _ => by
      simp only [hval6]
      norm_num) hflat1 (by simp [tbl1, hval3])
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound]
      norm_num)
  exact ⟨LWECiphertext.ext (funext fun i => Fin.elim0 i) rfl, rfl, by norm_num,
    by
      rw [treePBSWithCount_snd]
      decide, hdec1⟩

end Cslib.Crypto.RLWE.TFHE
