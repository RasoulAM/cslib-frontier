/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Universal
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.CompactFE
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.UniformPTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Ring

/-!
# Fixed-point slowdown contraction and `CompactPKFE` tree schedule

Intermediate slowdown-contraction and scheduling step toward building indistinguishability
obfuscation from compact functional encryption (`CompactPKFE` with `HasSublinearEncTime`, following
Ananth-Jain, Bitansky-Vaikuntanathan, and Jain-Lin-Sahai).

Each level `i ∈ {0, ..., n - 1}` of the depth-`n` binary evaluation tree embeds the compiled
`O(T log² T)` encryption circuit (`ptmCircuit`) for level `i + 1`, inducing the backward size
recurrence `S_i ≤ C · S_{i+1}^{1 - σ} + S_base` (`0 < σ ≤ 1`). Because `1 - σ < 1`, the map
`x ↦ C · x^{1 - σ} + S_base` contracts above the uniform level-independent fixed point
`S_max := (4 · C)^{1 / σ} + 2 · S_base`, preventing exponential blow-up across the `n` levels.
This module handles contraction, log-factor absorption, and the uniform `CompactPKFE` tree schedule;
the tree construction, correctness, and PPT efficiency live in `FEToIO.Tree`, and security
against sub-exponential distinguishers is proved in downstream hybrid modules.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.realFixedPoint`, `ceilInvGap`, `natFixedPoint`: real and `ℕ`
  level-independent fixed-point bounds.
* `Cslib.Crypto.Obfuscation.FEToIO.innerSecParam`, `codeLen`, `nodeMsgLen`, `feEncCircuit`,
  `feEncRunCoins`, `treePtmCoeff`, `treeNodeCoeff`, `treeBaseSize`, `treeSizeMaxFor`,
  `treeEncTimeMaxFor`, `encUnaryTriple`: parameterized uniform level-independent `CompactPKFE` tree
  schedule and compiled encryption circuit.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.realFixedPoint_contraction`, `realLevelBound`,
  `le_gap_mul_ceilInvGap`, `natFixedPoint_contraction`, `natLevelBound`: real and pure-`ℕ`
  fixed-point contraction and uniform level bounds.
* `Cslib.Crypto.Obfuscation.FEToIO.isSublinearBound_add_const`, `isSublinearBound_mul_log`,
  `isSublinearBound_mul_log_sq`: pure-`ℕ` additive shift and `log` / `log²` absorption into
  `CompactFE.IsSublinearBound`.
* `Cslib.Crypto.Obfuscation.FEToIO.polynomiallyBounded_natFixedPoint`,
  `computableInPolyTime_natFixedPoint`: uniform polynomial-size and polynomial-time schedule
  closure.
* `Cslib.Crypto.Obfuscation.FEToIO.eval_feEncCircuit`, `length_feEncRunCoins_le`,
  `computableInPolyTime_code_feEncCircuit`, `size_feEncCircuit_le`,
  `universalCircuit_size_le_treeBaseSize`, `feEncRunCoins_mem_support`,
  `eval_feEncRunCoins_eq_enc`, `length_enc_le_treeEncTimeMaxFor`, `treeSizeMaxFor_contraction`,
  `computableInPolyTime_treeSizeMaxFor`, `computableInPolyTime_treeEncTimeMaxFor`: encryption
  circuit soundness, uniform-coin distributional law, ciphertext length bound, fixed-point
  contraction, and uniform polynomial-time schedule computation.

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1).
* Builds on existing `cslib-frontier` modules (https://github.com/cslib-community/cslib-frontier,
  Apache-2.0, commit `6a0124e409434758a4f803f7e3d6fc991d9b8b25`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/NthRoot.lean`
  (Christian Reitwiessner).
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Obfuscation.FE
open Cslib.Encoding Cslib.Probability Turing Turing.MultiTapeTM
open scoped BigOperators

/-! ### Real fixed-point contraction (`0 < σ ≤ 1`) -/

/-- Uniform level-independent fixed-point size bound `(4 * C) ^ (1 / σ) + 2 * Sbase` for the
recurrence `S_i ≤ C * S_{i+1} ^ (1 - σ) + Sbase`. -/
@[expose] noncomputable def realFixedPoint (σ C Sbase : ℝ) : ℝ :=
  (4 * C) ^ (1 / σ) + 2 * Sbase

/-- **Exact real fixed-point contraction**: for any `0 < σ`, `C ≥ 0`, and `Sbase ≥ 0`, the bound
`M := (4 * C) ^ (1 / σ) + 2 * Sbase` satisfies `C * M ^ (1 - σ) + Sbase ≤ M`. -/
theorem realFixedPoint_contraction {σ C Sbase : ℝ} (hσ0 : 0 < σ)
    (hC : 0 ≤ C) (hS : 0 ≤ Sbase) :
    C * (realFixedPoint σ C Sbase) ^ (1 - σ) + Sbase ≤ realFixedPoint σ C Sbase := by
  set M := realFixedPoint σ C Sbase
  have hpow_le : (4 * C) ^ (1 / σ) ≤ M := by simp only [M, realFixedPoint]; linarith
  have hS_le : 2 * Sbase ≤ M := by
    have : 0 ≤ (4 * C) ^ (1 / σ) := Real.rpow_nonneg (by linarith) _
    simp only [M, realFixedPoint]; linarith
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simp only [zero_mul, zero_add]; linarith
  · have h4Cpos : 0 < 4 * C := by linarith
    have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos h4Cpos _) hpow_le
    have h4C_eq : 4 * C = ((4 * C) ^ (1 / σ)) ^ σ := by
      rw [← Real.rpow_mul h4Cpos.le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
    have h4C_le : 4 * C ≤ M ^ σ := by
      rw [h4C_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg h4Cpos.le _) hpow_le hσ0.le
    have hterm : C * M ^ (1 - σ) ≤ M / 4 := by
      have hmul : 4 * (C * M ^ (1 - σ)) ≤ M := by
        calc 4 * (C * M ^ (1 - σ)) = (4 * C) * M ^ (1 - σ) := by ring
          _ ≤ M ^ σ * M ^ (1 - σ) :=
            mul_le_mul_of_nonneg_right h4C_le (Real.rpow_nonneg hMpos.le _)
          _ = M ^ (σ + (1 - σ)) := (Real.rpow_add hMpos _ _).symm
          _ = M := by simp
      linarith
    linarith

/-- **Uniform level-independent real tree size bound**: any backward sequence
`S : Fin (n + 1) → ℝ` satisfying `0 ≤ S i`, `S n ≤ Sbase`, and
`S i ≤ C * S (i + 1) ^ (1 - σ) + Sbase` is uniformly bounded by `realFixedPoint σ C Sbase`. -/
theorem realLevelBound {σ C Sbase : ℝ} {n : ℕ} {S : Fin (n + 1) → ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hS : 0 ≤ Sbase)
    (hnn : ∀ i, 0 ≤ S i) (hleaf : S (Fin.last n) ≤ Sbase)
    (hstep : ∀ i : Fin n, S i.castSucc ≤ C * (S i.succ) ^ (1 - σ) + Sbase) :
    ∀ i : Fin (n + 1), S i ≤ realFixedPoint σ C Sbase := by
  have haux : ∀ d : ℕ, ∀ i : Fin (n + 1), n - i.val = d →
      S i ≤ realFixedPoint σ C Sbase := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst hlast
      have hpow : 0 ≤ (4 * C) ^ (1 / σ) := Real.rpow_nonneg (by linarith) _
      exact hleaf.trans (by unfold realFixedPoint; linarith)
    | succ d ih =>
      intro i hi
      have hilt : i.val < n := by have := i.isLt; omega
      let j : Fin n := ⟨i.val, hilt⟩
      have hnext : S j.succ ≤ realFixedPoint σ C Sbase := ih j.succ (by simp [j]; omega)
      have hpow_mono : (S j.succ) ^ (1 - σ) ≤ (realFixedPoint σ C Sbase) ^ (1 - σ) :=
        Real.rpow_le_rpow (hnn j.succ) hnext (by linarith)
      calc S i = S j.castSucc := congrArg S (Fin.ext rfl)
        _ ≤ C * (S j.succ) ^ (1 - σ) + Sbase := hstep j
        _ ≤ C * (realFixedPoint σ C Sbase) ^ (1 - σ) + Sbase :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_mono hC) le_rfl
        _ ≤ realFixedPoint σ C Sbase := realFixedPoint_contraction hσ0 hC hS
  exact fun i => haux (n - i.val) i rfl

/-! ### Pure-`ℕ` rational-exponent fixed-point contraction -/

/-- Ceiling of `den / (den - num)` in `ℕ` for a rational exponent `num / den < 1`. -/
@[expose] def ceilInvGap (num den : ℕ) : ℕ :=
  (den + (den - num) - 1) / (den - num)

/-- `(den - num) * ceilInvGap num den ≥ den` whenever `num < den`. -/
theorem le_gap_mul_ceilInvGap {num den : ℕ} (hlt : num < den) :
    den ≤ (den - num) * ceilInvGap num den := by
  have hg : 0 < den - num := by omega
  have hdm := Nat.div_add_mod (den + (den - num) - 1) (den - num)
  have hmod : (den + (den - num) - 1) % (den - num) < den - num := Nat.mod_lt _ hg
  simp only [ceilInvGap]
  omega

/-- Uniform level-independent `ℕ` fixed-point size bound `(4 * C) ^ ⌈den / (den - num)⌉ + 2 * Sbase`
matching `CompactFE.IsSublinearBound num den`. -/
@[expose] def natFixedPoint (num den C Sbase : ℕ) : ℕ :=
  (4 * C) ^ ceilInvGap num den + 2 * Sbase

/-- **Exact pure-`ℕ` fixed-point contraction**: if `num < den`,
`x ≤ M := natFixedPoint num den C Sbase`, and `y ^ den ≤ C ^ den * (x + 1) ^ num`, then
`y + Sbase ≤ M`. -/
theorem natFixedPoint_contraction {num den C Sbase x y : ℕ} (hlt : num < den)
    (hx : x ≤ natFixedPoint num den C Sbase) (hy : y ^ den ≤ C ^ den * (x + 1) ^ num) :
    y + Sbase ≤ natFixedPoint num den C Sbase := by
  set M := natFixedPoint num den C Sbase
  have hden : 0 < den := by omega
  rcases Nat.eq_zero_or_pos C with rfl | hCpos
  · have hy0 : y ^ den = 0 := by simpa [zero_pow hden.ne'] using hy
    have hyz : y = 0 := by
      by_contra hne
      exact Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero hne)) hy0
    subst hyz; unfold M natFixedPoint; simp only [zero_add]
    exact (show Sbase ≤ 2 * Sbase by omega).trans (Nat.le_add_left _ _)
  · have h4C1 : 1 ≤ 4 * C := by omega
    have hM1 : 1 ≤ M := by
      have : 1 ≤ (4 * C) ^ ceilInvGap num den := Nat.one_le_pow _ _ h4C1
      unfold M natFixedPoint; omega
    have hx2 : x + 1 ≤ 2 * M := by omega
    have hpow4 : 2 ^ (den + num) ≤ 4 ^ den := by
      calc 2 ^ (den + num) ≤ 2 ^ (2 * den) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (2 ^ 2) ^ den := by rw [pow_mul]
        _ = 4 ^ den := by norm_num
    have hgap : (4 * C) ^ den ≤ M ^ (den - num) := by
      calc (4 * C) ^ den ≤ (4 * C) ^ ((den - num) * ceilInvGap num den) :=
            Nat.pow_le_pow_right h4C1 (le_gap_mul_ceilInvGap hlt)
        _ = ((4 * C) ^ ceilInvGap num den) ^ (den - num) := by
            rw [mul_comm (den - num), pow_mul]
        _ ≤ M ^ (den - num) := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    have h2y_pow : (2 * y) ^ den ≤ M ^ den := by
      calc (2 * y) ^ den = 2 ^ den * y ^ den := mul_pow 2 y den
        _ ≤ 2 ^ den * (C ^ den * (x + 1) ^ num) := Nat.mul_le_mul_left _ hy
        _ ≤ 2 ^ den * (C ^ den * (2 * M) ^ num) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx2 num))
        _ = 2 ^ (den + num) * C ^ den * M ^ num := by rw [mul_pow, pow_add]; ring
        _ ≤ 4 ^ den * C ^ den * M ^ num :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow4)
        _ = (4 * C) ^ den * M ^ num := by rw [mul_pow]
        _ ≤ M ^ (den - num) * M ^ num := Nat.mul_le_mul_right _ hgap
        _ = M ^ den := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have h2y : 2 * y ≤ M := by
      by_contra hgt
      exact (Nat.pow_lt_pow_left (not_le.mp hgt) hden.ne').not_ge h2y_pow
    have h2S : 2 * Sbase ≤ M := Nat.le_add_left _ _
    omega

/-- **Uniform level-independent pure-`ℕ` tree size bound**: any backward sequence
`S : Fin (n + 1) → ℕ` with `S n ≤ Sbase` and per-level sublinear bound
`S i ≤ y + Sbase` where `y ^ den ≤ C ^ den * (S (i + 1) + 1) ^ num` satisfies
`S i ≤ natFixedPoint num den C Sbase` at every level `i`. -/
theorem natLevelBound {num den C Sbase n : ℕ} {S : Fin (n + 1) → ℕ} (hlt : num < den)
    (hleaf : S (Fin.last n) ≤ Sbase)
    (hstep : ∀ i : Fin n,
      ∃ y, y ^ den ≤ C ^ den * (S i.succ + 1) ^ num ∧ S i.castSucc ≤ y + Sbase) :
    ∀ i : Fin (n + 1), S i ≤ natFixedPoint num den C Sbase := by
  have haux : ∀ d : ℕ, ∀ i : Fin (n + 1), n - i.val = d →
      S i ≤ natFixedPoint num den C Sbase := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst hlast; exact hleaf.trans (by unfold natFixedPoint; omega)
    | succ d ih =>
      intro i hi
      let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      obtain ⟨y, hy, hle⟩ := hstep j
      exact (show S i = S j.castSucc from congrArg S (Fin.ext rfl)) ▸
        hle.trans (natFixedPoint_contraction hlt (ih j.succ (by simp [j]; omega)) hy)
  exact fun i => haux (n - i.val) i rfl

/-! ### Pure-`ℕ` additive shift and log-factor absorption into `IsSublinearBound` -/

/-- Adding a constant `c` to a value bounded by `IsSublinearBound num den p` increases `p` by
`c` (holds for all `den : ℕ`, including `den = 0`). -/
theorem isSublinearBound_add_const {num den κ msgLen S T : ℕ} {p : ℕ → ℕ}
    (hT : IsSublinearBound num den p κ msgLen S T) (c : ℕ) :
    IsSublinearBound num den (fun m => p m + c) κ msgLen S (T + c) := by
  unfold IsSublinearBound at hT ⊢
  have hS1 : 1 ≤ (S + 1) ^ num := Nat.one_le_pow _ _ (Nat.succ_pos S)
  rcases Nat.eq_zero_or_pos den with rfl | hden
  · simpa only [pow_zero, one_mul] using hS1
  have hbin : (T + c) ^ den = ∑ i ∈ Finset.range (den + 1),
      Nat.choose den i * T ^ i * c ^ (den - i) := by
    rw [add_pow]; exact Finset.sum_congr rfl fun i _ => by simp only [Nat.cast_id]; ring
  have hbin2 : (p (κ + msgLen) + c) ^ den * (S + 1) ^ num =
      ∑ i ∈ Finset.range (den + 1),
        Nat.choose den i * (p (κ + msgLen) ^ i * (S + 1) ^ num) * c ^ (den - i) := by
    rw [add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Nat.cast_id]; ring
  rw [hbin, hbin2]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi_le : i ≤ den := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hTi : T ^ i ≤ p (κ + msgLen) ^ i * (S + 1) ^ num := by
    by_cases hi0 : i = 0
    · subst hi0; simpa using hS1
    · have hpow_le : (T ^ i) ^ den ≤ (p (κ + msgLen) ^ i * (S + 1) ^ num) ^ den := by
        calc (T ^ i) ^ den = (T ^ den) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (p (κ + msgLen) ^ den * (S + 1) ^ num) ^ i := Nat.pow_le_pow_left hT i
          _ = p (κ + msgLen) ^ (den * i) * (S + 1) ^ (num * i) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
          _ ≤ p (κ + msgLen) ^ (i * den) * (S + 1) ^ (num * den) := by
              rw [mul_comm den i]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos S)
                (Nat.mul_le_mul_left num hi_le))
          _ = (p (κ + msgLen) ^ i * (S + 1) ^ num) ^ den := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
      by_contra hgt
      exact (Nat.pow_lt_pow_left (not_le.mp hgt) hden.ne').not_ge hpow_le
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTi)

private theorem succ_pow_le_pow_mul_two_pow (q k : ℕ) :
    (k + 1) ^ q ≤ q ^ q * 2 ^ k := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using Nat.one_le_two_pow
  · set a := k / q
    have hk1 : k + 1 ≤ q * (a + 1) := Nat.succ_le_of_lt (Nat.lt_mul_div_succ k hq)
    have ha2 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have haq : a * q ≤ k := by simpa [a, mul_comm] using Nat.mul_div_le k q
    calc (k + 1) ^ q ≤ (q * 2 ^ a) ^ q :=
          Nat.pow_le_pow_left (hk1.trans (Nat.mul_le_mul_left q ha2)) q
      _ = q ^ q * (2 ^ a) ^ q := mul_pow q (2 ^ a) q
      _ = q ^ q * 2 ^ (a * q) := by rw [← pow_mul]
      _ ≤ q ^ q * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) haq)

private theorem log_succ_pow_le_mul (q T : ℕ) :
    (Nat.log 2 (T + 2) + 1) ^ q ≤ q ^ q * (T + 2) :=
  (succ_pow_le_pow_mul_two_pow q _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))

/-- **Pure-`ℕ` log-factor absorption**: if `T` satisfies `IsSublinearBound num den p κ msgLen S T`
with `num < den`, then `C * (T + 2) * (Nat.log 2 (T + 2) + 1)` satisfies
`IsSublinearBound ((num + 2) * num) ((num + 1) * den) p' κ msgLen S` where
`(num + 2) * num < (num + 1) * den` and `p' m = C * (num + 1) * (p m + 2) ^ 2`. -/
theorem isSublinearBound_mul_log {num den C κ msgLen S T : ℕ} {p : ℕ → ℕ}
    (hlt : num < den) (hT : IsSublinearBound num den p κ msgLen S T) :
    (num + 2) * num < (num + 1) * den ∧
    IsSublinearBound ((num + 2) * num) ((num + 1) * den)
      (fun m => C * (num + 1) * (p m + 2) ^ 2) κ msgLen S
      (C * (T + 2) * (Nat.log 2 (T + 2) + 1)) := by
  set q := num + 1
  have hexp : (num + 2) * num < q * den := by
    have : q * q ≤ q * den := Nat.mul_le_mul_left q hlt
    dsimp only [q] at this ⊢
    nlinarith
  refine ⟨hexp, ?_⟩
  have hT2 : (T + 2) ^ den ≤ (p (κ + msgLen) + 2) ^ den * (S + 1) ^ num :=
    isSublinearBound_add_const hT 2
  have hlog := log_succ_pow_le_mul q T
  have hq2 : q + 1 ≤ 2 * q := by omega
  have hpp : (p (κ + msgLen) + 2) ^ ((q + 1) * den) ≤ ((p (κ + msgLen) + 2) ^ 2) ^ (q * den) := by
    rw [← pow_mul, show 2 * (q * den) = (2 * q) * den by ring]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right den hq2)
  unfold IsSublinearBound
  calc (C * (T + 2) * (Nat.log 2 (T + 2) + 1)) ^ (q * den)
      = C ^ (q * den) * ((T + 2) ^ (q * den) * ((Nat.log 2 (T + 2) + 1) ^ q) ^ den) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
    _ ≤ C ^ (q * den) * ((T + 2) ^ (q * den) * (q ^ q * (T + 2)) ^ den) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog den))
    _ = C ^ (q * den) * q ^ (q * den) * ((T + 2) ^ den) ^ (q + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have hsum : (T + 2) ^ (q * den) * (T + 2) ^ den = (T + 2) ^ (den * (q + 1)) := by
          rw [← pow_add]; congr 1; ring
        calc C ^ (q * den) * ((T + 2) ^ (q * den) * (q ^ (q * den) * (T + 2) ^ den))
            = C ^ (q * den) * q ^ (q * den) * ((T + 2) ^ (q * den) * (T + 2) ^ den) := by ring
          _ = C ^ (q * den) * q ^ (q * den) * (T + 2) ^ (den * (q + 1)) := by rw [hsum]
    _ ≤ C ^ (q * den) * q ^ (q * den) * ((p (κ + msgLen) + 2) ^ den * (S + 1) ^ num) ^ (q + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT2 (q + 1))
    _ = C ^ (q * den) * q ^ (q * den) * (p (κ + msgLen) + 2) ^ ((q + 1) * den) *
          (S + 1) ^ ((num + 2) * num) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm den (q + 1), mul_comm num (q + 1)]
        simp only [q]; ring
    _ ≤ C ^ (q * den) * q ^ (q * den) * ((p (κ + msgLen) + 2) ^ 2) ^ (q * den) *
          (S + 1) ^ ((num + 2) * num) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpp)
    _ = (C * q * (p (κ + msgLen) + 2) ^ 2) ^ (q * den) * (S + 1) ^ ((num + 2) * num) := by
        rw [mul_pow, mul_pow]

/-- **Double log-factor absorption**: absorbs `C * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2` into a
strictly sublinear `IsSublinearBound` by applying `isSublinearBound_mul_log` twice. -/
theorem isSublinearBound_mul_log_sq {num den C κ msgLen S T : ℕ} {p : ℕ → ℕ}
    (hlt : num < den) (hT : IsSublinearBound num den p κ msgLen S T) :
    let num₁ := (num + 2) * num
    let den₁ := (num + 1) * den
    (num₁ + 2) * num₁ < (num₁ + 1) * den₁ ∧
    IsSublinearBound ((num₁ + 2) * num₁) ((num₁ + 1) * den₁)
      (fun m => C * (num₁ + 1) * ((num + 1) * (p m + 2) ^ 2 + 2) ^ 2) κ msgLen S
      (C * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2) := by
  intro num₁ den₁
  obtain ⟨hlt₁, hT₁⟩ := isSublinearBound_mul_log (C := 1) hlt hT
  obtain ⟨hlt₂, hT₂⟩ := isSublinearBound_mul_log (C := C) hlt₁ hT₁
  refine ⟨hlt₂, ?_⟩
  set T₁ := 1 * (T + 2) * (Nat.log 2 (T + 2) + 1)
  have hle1 : T + 2 ≤ T₁ + 2 := by
    have : 1 ≤ Nat.log 2 (T + 2) + 1 := Nat.succ_pos _
    dsimp [T₁]; nlinarith
  have hlog : Nat.log 2 (T + 2) + 1 ≤ Nat.log 2 (T₁ + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hle1) 1
  have hle : C * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 ≤ C * (T₁ + 2) * (Nat.log 2 (T₁ + 2) + 1) :=
    calc C * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2
        = C * T₁ * (Nat.log 2 (T + 2) + 1) := by dsimp [T₁]; ring
      _ ≤ C * (T₁ + 2) * (Nat.log 2 (T₁ + 2) + 1) := by gcongr; omega
  simpa only [one_mul] using hT₂.mono_val hle

/-! ### Polynomial-boundedness and uniform polynomial-time closure -/

/-- `natFixedPoint num den` preserves `PolynomiallyBounded` for any fixed rational exponent
`num / den < 1`. -/
theorem polynomiallyBounded_natFixedPoint {num den : ℕ} {C Sbase : ℕ → ℕ}
    (hC : PolynomiallyBounded C) (hS : PolynomiallyBounded Sbase) :
    PolynomiallyBounded fun m => natFixedPoint num den (C m) (Sbase m) := by
  unfold natFixedPoint
  fun_prop

/-- `natFixedPoint num den` preserves uniform unary `ComputableInPolyTime` for any fixed
`num, den`. -/
theorem computableInPolyTime_natFixedPoint {α : Type} {enc : α ↪ List Bool}
    {num den : ℕ} {C Sbase : α → ℕ}
    (hC : ComputableInPolyTime C enc encUnary)
    (hS : ComputableInPolyTime Sbase enc encUnary) :
    ComputableInPolyTime (fun a => natFixedPoint num den (C a) (Sbase a)) enc encUnary := by
  unfold natFixedPoint
  polytime

/-! ### Parameterized `CompactPKFE` fixed-point tree schedule -/

/-- Inner security parameter `(n + κ + 1) ^ κExp` used across all levels of the depth-`n` tree
(always at least `1`). -/
@[expose] def innerSecParam (κExp κ n : ℕ) : ℕ :=
  (n + κ + 1) ^ κExp

/-- `innerSecParam` is always at least `1`. -/
theorem one_le_innerSecParam (κExp κ n : ℕ) : 1 ≤ innerSecParam κExp κ n :=
  Nat.one_le_pow κExp (n + κ + 1) (by omega)

/-- Fixed padded circuit-code bit length `2 * encCircuitBound n S_C + 1`. -/
@[expose] def codeLen (n S_C : ℕ) : ℕ :=
  2 * encCircuitBound n S_C + 1

/-- Uniform FE message bit length `1 + n + codeLen n S_C + κ₂ + κ₂` at every level of the tree. -/
@[expose] def nodeMsgLen (κ₂ n S_C : ℕ) : ℕ :=
  1 + n + codeLen n S_C + κ₂ + κ₂

private structure FEEncArch (E : CompactPKFE) where
  num : ℕ
  den : ℕ
  hden : 0 < den
  hlt : num < den
  cP : ℕ
  dP : ℕ
  t : FEEncInput → ℕ
  k : ℕ
  State : Type
  [fin : Fintype State]
  machine : MultiTapePTM k Bool State
  hreal : RealizesInTimeOn machine encFEEncInput encBits t
    (fun x => E.enc x.secParam x.key x.msg)
  hbound : ∀ (κ msgLen sizeBound : ℕ) (msg : List Bool), msg.length = msgLen →
    ∀ kp ∈ (ProbComp.eval (E.setup κ msgLen sizeBound)).support,
      IsSublinearBound num den (fun m => cP * (m + 1) ^ dP) κ msgLen sizeBound
        (t ⟨κ, kp.mpk, msg⟩)
  Cptm : ℕ
  hCptm : ∀ T effLen,
    (ptmCircuit machine T effLen).size ≤ Cptm * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2
  cU : ℕ
  dU : ℕ
  hU : ∀ n S, (universalCircuit n S).size ≤ cU * (n + S + 1) ^ dU

private theorem exists_feEncArch {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) :
    Nonempty (FEEncArch E) := by
  obtain ⟨num, den, p, t, hden, hlt, hp, ⟨k, State, hfin, machine, hreal⟩, hbd⟩ := hEnc
  have := Fintype.ofFinite State
  obtain ⟨cP, dP, hP⟩ := polynomiallyBounded_iff_le.mp hp
  obtain ⟨Cptm, hCptm⟩ := exists_size_ptmCircuit_le machine
  obtain ⟨pU, hpU, _, hszU⟩ := exists_poly_size_universalCircuit
  obtain ⟨cU, dU, hcdU⟩ := polynomiallyBounded_iff_le.mp hpU
  refine ⟨⟨num, den, hden, hlt, cP, dP, t, k, State, machine, hreal, ?_, Cptm, hCptm,
    cU, dU, fun n S => (hszU n S).trans (hcdU _)⟩⟩
  intro κ msgLen sizeBound msg hmsg kp hkp
  have hmpk : kp.mpk ∈ (ProbComp.eval (MasterKeyPair.mpk <$> E.setup κ msgLen sizeBound)).support :=
    by rw [ProbComp.eval_map, PMF.mem_support_map_iff]; exact ⟨kp, hkp, rfl⟩
  exact (hbd κ msgLen sizeBound msg hmsg kp.mpk hmpk).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hP (κ + msgLen)) den))

/-- Compiled `O(T log² T)` De Morgan circuit for `E.enc` extracted from `hEnc`. -/
noncomputable def feEncCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (T effLen : ℕ) : Circuit signature (T + effLen) (2 * T + 1) :=
  let u := Classical.choice (exists_feEncArch hEnc)
  letI := u.fin
  ptmCircuit u.machine T effLen

/-- Closed coin-tape execution of `E.enc`'s sublinear-time machine extracted from `hEnc`. -/
noncomputable def feEncRunCoins {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (coins inp : List Bool) : List Bool :=
  MultiTapePTM.runClosedCoins (Classical.choice (exists_feEncArch hEnc)).machine coins inp

/-- `feEncCircuit` evaluates identically to `toFixedBitString T (feEncRunCoins ...)`. -/
@[simp, scoped grind =]
theorem eval_feEncCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (T effLen : ℕ) (coins : BitString T) (inp : BitString effLen) :
    (feEncCircuit hEnc T effLen).eval interpretation (Fin.append coins inp) =
      toFixedBitString T (feEncRunCoins hEnc (List.ofFn coins) (List.ofFn inp)) := by
  let u := Classical.choice (exists_feEncArch hEnc)
  exact @eval_ptmCircuit u.k u.State u.fin u.machine T effLen coins inp

/-- `feEncRunCoins` outputs at most `coins.length` bits. -/
theorem length_feEncRunCoins_le {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (coins inp : List Bool) : (feEncRunCoins hEnc coins inp).length ≤ coins.length := by
  let u := Classical.choice (exists_feEncArch hEnc)
  exact u.machine.length_output_eval_runClosed_le coins.length inp _
    (MultiTapePTM.runClosedCoins_mem_support u.machine coins inp)

/-- Uniform polynomial-time code generation for `feEncCircuit`. -/
theorem computableInPolyTime_code_feEncCircuit {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (feEncCircuit hEnc p.1 p.2).code)
      (encProd encUnary encUnary) encCode := by
  let u := Classical.choice (exists_feEncArch hEnc)
  exact @computableInPolyTime_code_ptmCircuit u.k u.State u.fin u.machine

private noncomputable def archNum1For {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) : ℕ :=
  let u := Classical.choice (exists_feEncArch hEnc)
  (u.num + 2) * u.num

private noncomputable def archDen1For {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) : ℕ :=
  let u := Classical.choice (exists_feEncArch hEnc)
  (u.num + 1) * u.den

private noncomputable def archNum2For {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) : ℕ :=
  let n₁ := archNum1For hEnc
  (n₁ + 2) * n₁

private noncomputable def archDen2For {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) : ℕ :=
  let n₁ := archNum1For hEnc
  (n₁ + 1) * archDen1For hEnc

/-- Gate-count multiplier `Cptm` of `feEncCircuit`. -/
noncomputable def treePtmCoeff {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) : ℕ :=
  (Classical.choice (exists_feEncArch hEnc)).Cptm

/-- `feEncCircuit` has gate count at most `treePtmCoeff hEnc * (T + 2) * (log₂(T + 2) + 1)^2`. -/
theorem size_feEncCircuit_le {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) (T effLen : ℕ) :
    (feEncCircuit hEnc T effLen).size ≤
      treePtmCoeff hEnc * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 :=
  (Classical.choice (exists_feEncArch hEnc)).hCptm T effLen

/-- Per-level node gate-count coefficient for PRG gate parameters `(cG, dG)`. -/
@[expose] noncomputable def treeNodeCoeff {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ : ℕ) : ℕ :=
  2 * treePtmCoeff hEnc + 16 * κ₂ * (cG * (κ₂ + 1) ^ dG) + 40

/-- Base leaf-circuit gate-count bound `2 * (2 + cU * (n + S_C + 1)^dU) + 1`. -/
noncomputable def treeBaseSize {E : CompactPKFE} (hEnc : E.HasSublinearEncTime) (n S_C : ℕ) : ℕ :=
  let u := Classical.choice (exists_feEncArch hEnc)
  2 * (2 + u.cU * (n + S_C + 1) ^ u.dU) + 1

/-- Universal circuit leaf size bound `2 * (2 + (universalCircuit n S_C).size) + 1 ≤ treeBaseSize`.
-/
theorem universalCircuit_size_le_treeBaseSize {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (n S_C : ℕ) :
    2 * (2 + (universalCircuit n S_C).size) + 1 ≤ treeBaseSize hEnc n S_C := by
  have := (Classical.choice (exists_feEncArch hEnc)).hU n S_C
  unfold treeBaseSize
  nlinarith

private noncomputable def treeEffCoeffFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) : ℕ :=
  let u := Classical.choice (exists_feEncArch hEnc)
  let pVal := 2 ^ u.num * (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP)
  treeNodeCoeff hEnc cG dG κ₂ * (archNum1For hEnc + 1) * ((u.num + 1) * (pVal + 2) ^ 2 + 2) ^ 2

/-- Parameterized uniform level-independent fixed-point circuit gate-count bound. -/
noncomputable def treeSizeMaxFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) : ℕ :=
  natFixedPoint (archNum2For hEnc) (archDen2For hEnc) (treeEffCoeffFor hEnc cG dG κ₂ n S_C)
    (treeBaseSize hEnc n S_C)

/-- Parameterized uniform level-independent encryption step bound matching `HasSublinearEncTime`. -/
noncomputable def treeEncTimeMaxFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) : ℕ :=
  let u := Classical.choice (exists_feEncArch hEnc)
  u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP *
    (Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) + 1) ^ u.num

private theorem treeEncTime_le_treeEncTimeMaxFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) (msg : List Bool) (hmsg : msg.length = nodeMsgLen κ₂ n S_C)
    {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMaxFor hEnc cG dG κ₂ n S_C))).support) :
    (Classical.choice (exists_feEncArch hEnc)).t ⟨κ₂, kp.mpk, msg⟩ ≤
      treeEncTimeMaxFor hEnc cG dG κ₂ n S_C := by
  let u := Classical.choice (exists_feEncArch hEnc)
  have hbd := u.hbound κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMaxFor hEnc cG dG κ₂ n S_C) msg hmsg kp hkp
  have hroot := Nat.lt_pow_nthRoot_add_one u.hden.ne' (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1)
  have hpow : (u.t ⟨κ₂, kp.mpk, msg⟩) ^ u.den ≤ (treeEncTimeMaxFor hEnc cG dG κ₂ n S_C) ^ u.den :=
    calc (u.t ⟨κ₂, kp.mpk, msg⟩) ^ u.den
        ≤ (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP) ^ u.den *
            (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) ^ u.num := hbd
      _ ≤ (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP) ^ u.den *
            ((Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) + 1) ^ u.den) ^ u.num :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot.le u.num)
      _ = (treeEncTimeMaxFor hEnc cG dG κ₂ n S_C) ^ u.den := by
          dsimp only [treeEncTimeMaxFor, u]; simp only [mul_pow, ← pow_mul]; ring
  by_contra hgt
  exact (Nat.pow_lt_pow_left (not_le.mp hgt) u.hden.ne').not_ge hpow

/-- **Uniform-coin distributional law for `feEncRunCoins`**: pushing `BitString.uniformList` of
length `treeEncTimeMaxFor` through `feEncRunCoins` reproduces `ProbComp.eval (E.enc κ₂ kp.mpk msg)`
identically. -/
theorem eval_feEncRunCoins_eq_enc {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) (msg : List Bool) (hmsg : msg.length = nodeMsgLen κ₂ n S_C)
    {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMaxFor hEnc cG dG κ₂ n S_C))).support) :
    (BitString.uniformList (treeEncTimeMaxFor hEnc cG dG κ₂ n S_C)).map
        (fun coins => feEncRunCoins hEnc coins (encFEEncInput ⟨κ₂, kp.mpk, msg⟩)) =
      ProbComp.eval (E.enc κ₂ kp.mpk msg) := by
  let u := Classical.choice (exists_feEncArch hEnc)
  obtain ⟨hout, hhalt⟩ := u.hreal ⟨κ₂, kp.mpk, msg⟩
  unfold feEncRunCoins
  rw [← MultiTapePTM.eval_runClosed_eq_map_coins,
    u.machine.eval_runClosed_eq_of_halted _
      (treeEncTime_le_treeEncTimeMaxFor hEnc cG dG κ₂ n S_C msg hmsg hkp) hhalt, ← hout,
    coe_encBits, PMF.map_id]

/-- Any coin string of length `treeEncTimeMaxFor` yields a supported ciphertext of `E.enc`. -/
theorem feEncRunCoins_mem_support {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) (msg : List Bool) (hmsg : msg.length = nodeMsgLen κ₂ n S_C)
    {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMaxFor hEnc cG dG κ₂ n S_C))).support)
    (coins : BitString (treeEncTimeMaxFor hEnc cG dG κ₂ n S_C)) :
    feEncRunCoins hEnc (List.ofFn coins) (encFEEncInput ⟨κ₂, kp.mpk, msg⟩) ∈
      (ProbComp.eval (E.enc κ₂ kp.mpk msg)).support := by
  rw [← eval_feEncRunCoins_eq_enc hEnc cG dG κ₂ n S_C msg hmsg hkp, PMF.mem_support_map_iff]
  exact ⟨List.ofFn coins, BitString.mem_support_uniformList_iff.mpr (by simp), rfl⟩

/-- Every honest `E.enc` ciphertext at `(κ₂, nodeMsgLen, treeSizeMaxFor)` has bit length at most
`treeEncTimeMaxFor`. -/
theorem length_enc_le_treeEncTimeMaxFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) (msg : List Bool) (hmsg : msg.length = nodeMsgLen κ₂ n S_C)
    {kp : MasterKeyPair}
    (hkp : kp ∈ (ProbComp.eval (E.setup κ₂ (nodeMsgLen κ₂ n S_C)
      (treeSizeMaxFor hEnc cG dG κ₂ n S_C))).support)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (E.enc κ₂ kp.mpk msg)).support) :
    ct.length ≤ treeEncTimeMaxFor hEnc cG dG κ₂ n S_C := by
  let u := Classical.choice (exists_feEncArch hEnc)
  have ht := treeEncTime_le_treeEncTimeMaxFor hEnc cG dG κ₂ n S_C msg hmsg hkp
  have hmem : ct ∈ (ProbComp.eval (u.machine.runClosed (u.t ⟨κ₂, kp.mpk, msg⟩)
      (encFEEncInput ⟨κ₂, kp.mpk, msg⟩))).support := by
    rw [← (u.hreal _).1]
    simpa only [coe_encBits, PMF.map_id] using hct
  exact (u.machine.length_output_eval_runClosed_le _ _ _ hmem).trans ht

/-- Fixed-point contraction for `treeSizeMaxFor` and `treeEncTimeMaxFor`. -/
theorem treeSizeMaxFor_contraction {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG κ₂ n S_C : ℕ) :
    let T := treeEncTimeMaxFor hEnc cG dG κ₂ n S_C
    treeNodeCoeff hEnc cG dG κ₂ * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 +
      treeBaseSize hEnc n S_C ≤ treeSizeMaxFor hEnc cG dG κ₂ n S_C := by
  let u := Classical.choice (exists_feEncArch hEnc)
  have hsub : IsSublinearBound u.num u.den (fun m => 2 ^ u.num * (u.cP * (m + 1) ^ u.dP))
      κ₂ (nodeMsgLen κ₂ n S_C) (treeSizeMaxFor hEnc cG dG κ₂ n S_C)
      (treeEncTimeMaxFor hEnc cG dG κ₂ n S_C) := by
    dsimp only [IsSublinearBound, treeEncTimeMaxFor]
    have hr1 : 1 ≤ Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) :=
      (Nat.le_nthRoot_iff u.hden.ne').2 (by simp)
    have h2r : Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) + 1 ≤
        2 * Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) := by omega
    have hrpow := Nat.pow_nthRoot_le (n := u.den) (a := treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1)
      (Or.inl u.hden.ne')
    calc (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP *
          (Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) + 1) ^ u.num) ^ u.den
        ≤ (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP *
            (2 * Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1)) ^ u.num) ^ u.den := by
          gcongr
      _ = (2 ^ u.num * (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP)) ^ u.den *
            ((Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1)) ^ u.den) ^ u.num := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ (2 ^ u.num * (u.cP * (κ₂ + nodeMsgLen κ₂ n S_C + 1) ^ u.dP)) ^ u.den *
            (treeSizeMaxFor hEnc cG dG κ₂ n S_C + 1) ^ u.num := by gcongr
  obtain ⟨hlt₂, hsub₂⟩ := isSublinearBound_mul_log_sq (C := treeNodeCoeff hEnc cG dG κ₂) u.hlt hsub
  exact natFixedPoint_contraction hlt₂ le_rfl hsub₂

/-- Framed triple unary encoding `(1^a, 1^b, 1^c)` for tree-schedule and circuit parameters. -/
abbrev encUnaryTriple : (ℕ × ℕ) × ℕ ↪ List Bool :=
  encProd (encProd encUnary encUnary) encUnary

/-- Uniform polynomial-time computation of `treeSizeMaxFor` into `encUnary`. -/
theorem computableInPolyTime_treeSizeMaxFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => treeSizeMaxFor hEnc cG dG p.1.1 p.1.2 p.2)
      encUnaryTriple encUnary := by
  have hEff : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => treeEffCoeffFor hEnc cG dG p.1.1 p.1.2 p.2)
      encUnaryTriple encUnary := by
    unfold treeEffCoeffFor treeNodeCoeff nodeMsgLen codeLen encCircuitBound
    polytime
  have hBase : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => treeBaseSize hEnc p.1.2 p.2)
      encUnaryTriple encUnary := by
    unfold treeBaseSize
    polytime
  exact computableInPolyTime_natFixedPoint (num := archNum2For hEnc) (den := archDen2For hEnc)
    hEff hBase

/-- Uniform polynomial-time computation of `treeEncTimeMaxFor` into `encUnary`. -/
theorem computableInPolyTime_treeEncTimeMaxFor {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (cG dG : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => treeEncTimeMaxFor hEnc cG dG p.1.1 p.1.2 p.2)
      encUnaryTriple encUnary := by
  let u := Classical.choice (exists_feEncArch hEnc)
  have hSz := computableInPolyTime_treeSizeMaxFor hEnc cG dG
  have hRoot : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => Nat.nthRoot u.den (treeSizeMaxFor hEnc cG dG p.1.1 p.1.2 p.2 + 1))
      encUnaryTriple encUnary :=
    (ComputableInPolyTime.unary_nthRoot u.den).comp
      (ComputableInPolyTime.unary_add' hSz (.const 1))
  have hMsg : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nodeMsgLen p.1.1 p.1.2 p.2)
      encUnaryTriple encUnary := by
    unfold nodeMsgLen codeLen encCircuitBound
    polytime
  have hk2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encUnaryTriple encUnary := by
    polytime
  unfold treeEncTimeMaxFor
  polytime

/-! ### Concrete positive and negative contraction witnesses -/

/-- Positive concrete `σ = 1/2` fixed point (`natFixedPoint 1 2 3 5 = 154`) and contraction at
`x = 154, y = 37`. -/
private example : natFixedPoint 1 2 3 5 = 154 ∧ 37 ^ 2 ≤ 3 ^ 2 * (154 + 1) ∧ 37 + 5 ≤ 154 := by
  decide

/-- Negative witness (`num = den = 1`, i.e., `σ = 0`): without strict sublinearity (`num < den`),
the linear recurrence `y ≤ 2 * (x + 1)` with `Sbase = 1` admits no finite fixed point in `ℕ`. -/
private example : ¬ ∃ M : ℕ, ∀ x ≤ M, ∀ y : ℕ, y ^ 1 ≤ 2 ^ 1 * (x + 1) ^ 1 → y + 1 ≤ M := by
  rintro ⟨M, hM⟩
  have h := hM M le_rfl (2 * (M + 1)) (by simp)
  omega

/-- Negative real witness (`σ = 0`): `2 * M ^ (1 - 0) + 1 ≤ M` fails for every `M ≥ 0`, showing
the strict positivity hypothesis `0 < σ` in `realFixedPoint_contraction` cannot be dropped. -/
private example : ¬ ∃ M : ℝ, 0 ≤ M ∧ 2 * M ^ (1 - (0 : ℝ)) + 1 ≤ M := by
  rintro ⟨M, hM0, hle⟩
  rw [sub_zero, Real.rpow_one] at hle
  linarith

end Cslib.Crypto.Obfuscation.FEToIO
