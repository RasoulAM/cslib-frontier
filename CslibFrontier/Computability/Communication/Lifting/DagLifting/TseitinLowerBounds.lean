/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.MonotoneCircuits
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `2 ^ (N ^ Ω(1))` Lower Bounds on Lifted Expander Tseitin Formulas

Instantiates the GGKS monotone Boolean circuit and unrestricted-weight Cutting Planes lifting
theorems on the non-constructively obtained expander Tseitin family (with explicit constants;
`Tseitin.exists_expander_tseitinFormula`), yielding unconditional `2 ^ (N ^ Ω(1))` size lower
bounds for both monotone Boolean circuits (`exists_tseitinExpander_monotone_circuit_lb`) and
arbitrary-weight semantic/syntactic Cutting Planes refutations
(`exists_tseitinExpander_cuttingPlanes_lb`) [GargGoosKamathSokolov2020].

## Main results

* `Cslib.Communication.Lifting.exists_tseitinExpander_monotone_circuit_lb`: unconditional
  `2 ^ (N ^ (1 / 120001) / 20000000)` and `2 ^ (n / 20000 - 8)` monotone Boolean circuit size
  lower bounds for lifted expander Tseitin CSPs.
* `Cslib.Communication.Lifting.exists_tseitinExpander_cuttingPlanes_lb`: unconditional
  `2 ^ (|V| ^ (1 / 1001) / 5000000)`, `2 ^ (|F| ^ (1 / 120001) / 20000000)`, and `2 ^ (n / 20000)`
  unrestricted-weight semantic and syntactic Cutting Planes size lower bounds for lifted expander
  Tseitin CNFs.

## Implementation notes

The expander Tseitin witness from `Tseitin.exists_expander_tseitinFormula` is bundled internally
into `ExpanderTseitinData` together with its `CNF.DuplicatorStrategy` before specializing the
lifted size bounds via elementary real-power estimates (`rpow_exp_lt_of_exp_lt`). Both public
headline statements express the lifted parameters directly without `let` bindings in their types.
The edge incidences `ends` and vertex charges `χ` are existentially quantified (obtained
non-constructively via a counting argument in `Tseitin.exists_expander_tseitinFormula`, with no
uniformity or `NP`/`mNP` membership proof and without exposing graph expansion in the
conclusions), and `aliceEncode`, `bobEncode`, and `liftedMonoFn` index coordinates via
`noncomputable` `Fintype.equivFin`. The lower bounds apply to the lifted formulas (`liftedMonoFn`
and `liftedCNF`), not to unlifted Tseitin CNFs.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.Circuits Cslib.Logic.PL
open Finset

/-! ### Parameter arithmetic helpers -/

section ArithmeticHelpers

private theorem pow_lifted_block_le {m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 120 * n) :
    2 ^ (1000 * Nat.clog 2 m) ≤ (240 * n) ^ 1000 := by
  have hKpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide)).1 (Nat.sub_lt hKpos (by decide))
  have h2K : 2 ^ Nat.clog 2 m ≤ 240 * n := by
    calc 2 ^ Nat.clog 2 m = 2 ^ (Nat.clog 2 m - 1 + 1) := by rw [Nat.sub_add_cancel hKpos]
      _ = 2 * 2 ^ (Nat.clog 2 m - 1) := by rw [pow_succ']
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hlt.le
      _ ≤ 2 * (120 * n) := Nat.mul_le_mul_left 2 hm
      _ = 240 * n := by ring
  calc 2 ^ (1000 * Nat.clog 2 m) = (2 ^ Nat.clog 2 m) ^ 1000 := by rw [mul_comm, pow_mul]
    _ ≤ (240 * n) ^ 1000 := by gcongr

private theorem pow_lifted_size_le {L m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 120 * n)
    (hL : L ≤ 2 ^ 120 * n) :
    L * (2 ^ (1000 * Nat.clog 2 m)) ^ 120 ≤ (480 * n) ^ 120001 := by
  have hb := pow_lifted_block_le hm2 hm
  have hb120 : (2 ^ (1000 * Nat.clog 2 m)) ^ 120 ≤ (240 * n) ^ 120000 := by
    calc (2 ^ (1000 * Nat.clog 2 m)) ^ 120
        ≤ ((240 * n) ^ 1000) ^ 120 := by gcongr
      _ = (240 * n) ^ 120000 := by rw [← pow_mul]
  have hcoeff : 2 ^ 120 ≤ 2 ^ 120001 * 240 := by
    have h1 : 2 ^ 120 ≤ 2 ^ 120001 := by
      gcongr
      decide
    exact h1.trans (Nat.le_mul_of_pos_right _ (by decide))
  have hpow : (480 * n) ^ 120001 = (2 ^ 120001 * 240) * (n * (240 * n) ^ 120000) := by
    have h480 : 480 * n = 2 * (240 * n) := by ring
    calc (480 * n) ^ 120001 = (2 * (240 * n)) ^ 120001 := by rw [h480]
      _ = 2 ^ 120001 * (240 * n) ^ 120001 := mul_pow _ _ _
      _ = 2 ^ 120001 * (240 * n * (240 * n) ^ 120000) := by rw [pow_succ' (240 * n) 120000]
      _ = (2 ^ 120001 * 240) * (n * (240 * n) ^ 120000) := by
          rw [mul_assoc 240 n _, ← mul_assoc (2 ^ 120001) 240 _]
  calc L * (2 ^ (1000 * Nat.clog 2 m)) ^ 120
      ≤ (2 ^ 120 * n) * (240 * n) ^ 120000 := Nat.mul_le_mul hL hb120
    _ = 2 ^ 120 * (n * (240 * n) ^ 120000) := mul_assoc _ _ _
    _ ≤ (2 ^ 120001 * 240) * (n * (240 * n) ^ 120000) := Nat.mul_le_mul_right _ hcoeff
    _ = (480 * n) ^ 120001 := hpow.symm

private theorem rpow_le_const_mul {N : ℕ} (C E n : ℕ) (hE : 0 < E)
    (hN : N ≤ (C * n) ^ E) : (N : ℝ) ^ ((1 : ℝ) / E) ≤ C * n := by
  have hNR : (N : ℝ) ≤ ((C : ℝ) * n) ^ E := by exact_mod_cast hN
  have hpos : (0 : ℝ) < E := Nat.cast_pos.2 hE
  calc (N : ℝ) ^ ((1 : ℝ) / E)
      ≤ (((C : ℝ) * n) ^ E) ^ ((1 : ℝ) / E) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hNR (by positivity)
    _ = (((C : ℝ) * n) ^ (E : ℝ)) ^ ((1 : ℝ) / E) := by rw [← Real.rpow_natCast]
    _ = ((C : ℝ) * n) ^ ((E : ℝ) * (1 / E)) := by rw [← Real.rpow_mul (by positivity)]
    _ = C * n := by rw [mul_one_div_cancel hpos.ne', Real.rpow_one]

private theorem lin_20000_sub {n : ℕ} (hn : 25000000 ≤ n) (C D s₀ : ℕ) (hD0 : 0 < D)
    (h1 : 20000 * C ≤ D) (h2 : (s₀ + 1) * 20000 * D ≤ (D - 20000 * C) * 25000000) :
    ((C : ℕ) : ℝ) * n / ((D : ℕ) : ℝ) ≤ ((n / 20000 : ℕ) : ℝ) - s₀ := by
  have hmul : 20000 * C * n + (s₀ + 1) * 20000 * D ≤ D * n := by
    have hdiff : (D - 20000 * C) * 25000000 ≤ (D - 20000 * C) * n :=
      Nat.mul_le_mul_left _ hn
    have hD_eq : D * n = 20000 * C * n + (D - 20000 * C) * n := by
      rw [← add_mul, Nat.add_sub_cancel' h1]
    omega
  have hdiv : n ≤ 20000 * (n / 20000) + 20000 := by
    have := Nat.lt_mul_div_succ n (by decide : 0 < 20000)
    omega
  have hmulR : (20000 : ℝ) * C * n + (s₀ + 1 : ℝ) * 20000 * D ≤ D * n := by exact_mod_cast hmul
  have hdivR : (n : ℝ) ≤ 20000 * ((n / 20000 : ℕ) : ℝ) + 20000 := by exact_mod_cast hdiv
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 hD0
  have hDn : (D : ℝ) * n ≤ D * (20000 * ((n / 20000 : ℕ) : ℝ) + 20000) :=
    mul_le_mul_of_nonneg_left hdivR hDpos.le
  rw [div_le_iff₀ hDpos]
  linarith

private theorem rpow_exp_lt_of_exp_lt {n N B K d : ℕ} (C E D s₀ : ℕ) (hE : 0 < E)
    (hK : 1 ≤ K) (hN : N ≤ (C * n) ^ E)
    (hLin : ((C : ℕ) : ℝ) * n / ((D : ℕ) : ℝ) ≤ (d : ℝ) - s₀) (hs₀ : s₀ ≤ K * d)
    (hB : 2 ^ (K * d - s₀) < B) :
    (2 : ℝ) ^ ((N : ℝ) ^ ((1 : ℝ) / ((E : ℕ) : ℝ)) / ((D : ℕ) : ℝ)) < B := by
  have hrp : (N : ℝ) ^ ((1 : ℝ) / ((E : ℕ) : ℝ)) / ((D : ℕ) : ℝ) ≤ (K * d - s₀ : ℕ) := by
    have h1 := rpow_le_const_mul C E n hE hN
    have h2 : (N : ℝ) ^ ((1 : ℝ) / ((E : ℕ) : ℝ)) / ((D : ℕ) : ℝ) ≤ (C : ℝ) * n / D :=
      div_le_div_of_nonneg_right h1 (Nat.cast_nonneg D)
    have hKd : (d : ℝ) ≤ (K * d : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left d hK
    have hcast : ((K * d - s₀ : ℕ) : ℝ) = (K * d : ℕ) - s₀ := Nat.cast_sub hs₀
    linarith [h2, hLin, hKd, hcast]
  have hpow : (2 : ℝ) ^ ((N : ℝ) ^ ((1 : ℝ) / E) / D) ≤ ((2 ^ (K * d - s₀) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((N : ℝ) ^ ((1 : ℝ) / E) / D)
        ≤ (2 : ℝ) ^ ((K * d - s₀ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hrp
      _ = ((2 ^ (K * d - s₀) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          norm_cast
  exact hpow.trans_lt (by exact_mod_cast hB)

private theorem pow_le_two_pow_block {d m : ℕ} (hd_m : d ≤ m) :
    d ^ 1000 ≤ 2 ^ (1000 * Nat.clog 2 m) := by
  have hm_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hdm : d ≤ 2 ^ Nat.clog 2 m := hd_m.trans hm_pow
  calc d ^ 1000 ≤ (2 ^ Nat.clog 2 m) ^ 1000 := by gcongr
    _ = 2 ^ (1000 * Nat.clog 2 m) := by rw [mul_comm, pow_mul]

private theorem card_liftedVar_le {m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 120 * n) :
    Fintype.card (liftedVar m (1000 * Nat.clog 2 m)) ≤ (240 * n) ^ 1001 := by
  let b := 1000 * Nat.clog 2 m
  have hb_le : b ≤ 2 ^ b := (Nat.lt_pow_self (a := 2) (n := b) (by decide)).le
  have h2b := pow_lifted_block_le hm2 hm
  have hcard : Fintype.card (liftedVar m b) = m * b + m * 2 ^ b := by
    simp only [liftedVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h240 : 2 * (120 * n) = 240 * n := by ring
  calc Fintype.card (liftedVar m b) = m * b + m * 2 ^ b := hcard
    _ ≤ m * 2 ^ b + m * 2 ^ b := by gcongr
    _ = 2 * m * 2 ^ b := by ring
    _ ≤ 2 * (120 * n) * (240 * n) ^ 1000 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) h2b
    _ = 240 * n * (240 * n) ^ 1000 := by rw [h240]
    _ = (240 * n) ^ 1001 := by rw [← pow_succ']

end ArithmeticHelpers

/-! ### Expander Tseitin witness and unconditional lower bounds -/

section ExpanderTseitin

/-- Bundled expander Tseitin formula and Duplicator strategy extracted from
`Tseitin.exists_expander_tseitinFormula`. -/
private structure ExpanderTseitinData (n : ℕ) where
  m : ℕ
  hm_le : m ≤ 120 * n
  ends : Fin m → Sym2 (Fin n)
  χ : Fin n → Bool
  w₀ : ℕ
  hm2 : 2 ≤ m
  hlen : (CNF.tseitinFormula ends χ).length ≤ 2 ^ 120 * n
  hclen : ∀ c ∈ CNF.tseitinFormula ends χ, c.length ≤ 120
  hcw : ∀ c ∈ CNF.tseitinFormula ends χ, c.width ≤ 120
  hunsat : ¬ (CNF.tseitinFormula ends χ).Satisfiable
  hd1 : 1 ≤ n / 20000
  hd_m : n / 20000 ≤ m
  hdc : n / 20000 + 120 ≤ w₀ + 1
  strategy : (CNF.tseitinFormula ends χ).DuplicatorStrategy (w₀ + 1)

private theorem exists_expander_tseitin_data (n : ℕ) (hn : 25000000 ≤ n) :
    Nonempty (ExpanderTseitinData n) := by
  obtain ⟨m, hm_le, ends, χ, _, hconn, hcut, hlen, hclen, hcw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  let φ := CNF.tseitinFormula ends χ
  have hV : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  obtain ⟨S_cut, _, _, hcard⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  let cut := (Multigraph.edgeCut ends S_cut).card
  have hm_cut : cut ≤ m :=
    (card_le_univ (Multigraph.edgeCut ends S_cut)).trans_eq (Fintype.card_fin m)
  have hn_cut : n ≤ 18000 * cut := by
    rw [← hcard] at hcut
    exact_mod_cast hcut
  have hcut_pos : 1 ≤ cut := by omega
  let w₀ := cut - 1
  have hw_eq : w₀ + 1 = cut := Nat.sub_add_cancel hcut_pos
  have hdc : n / 20000 + 120 ≤ w₀ + 1 := by
    have hdiv : 20000 * (n / 20000) ≤ n := Nat.mul_div_le n 20000
    omega
  have hc_ne : ∀ c ∈ φ, c.width ≠ w₀ + 1 := fun c hc => by
    have hw := hcw c hc
    omega
  have hnref : ¬ φ.RefutableInWidth w₀ := fun href => by
    have hle := Tseitin.minBalancedCut_le_of_refutableInWidth hconn hV href
    rw [← hcard] at hle
    have hnat : cut ≤ w₀ := Nat.cast_le.1 hle
    omega
  exact ⟨{
    m := m
    hm_le := hm_le
    ends := ends
    χ := χ
    w₀ := w₀
    hm2 := by omega
    hlen := hlen
    hclen := hclen
    hcw := hcw
    hunsat := hunsat
    hd1 := by omega
    hd_m := by omega
    hdc := hdc
    strategy := CNF.DuplicatorStrategy.ofNotRefutableInWidth hc_ne hnref }⟩

private theorem exists_nonempty_clause_of_duplicatorStrategy {m w₀ : ℕ} {φ : CNF (Fin m)}
    (hunsat : ¬ φ.Satisfiable) (S : φ.DuplicatorStrategy (w₀ + 1)) :
    ∃ c ∈ φ, c ≠ [] := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (CNF.ne_nil_of_not_satisfiable hunsat)
  refine ⟨c, by simp, fun hc => ?_⟩
  subst hc
  obtain ⟨σ, d, hσ⟩ := S.nonempty
  exact S.not_falsifies hσ [] (by simp) (CNF.falsifies_nil σ d)

/-- Unconditional `2 ^ (N ^ Ω(1))` (and `2 ^ (n / 20000 - 8)`) monotone Boolean circuit size lower
bound for the lifted expander Tseitin CSP (`liftedMonoFn`), with linearly growing edge count
`n / 20000 ≤ m ≤ 120 * n` and polynomially growing input dimension
`(n / 20000) ^ 1000 ≤ N ≤ (480 * n) ^ 120001`. -/
theorem exists_tseitinExpander_monotone_circuit_lb (n : ℕ) (hn : 25000000 ≤ n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool),
      n / 20000 ≤ m ∧
      ¬ (CNF.tseitinFormula ends χ).Satisfiable ∧
      (n / 20000) ^ 1000 ≤
        liftedMonoDim (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) ∧
      liftedMonoDim (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) ≤
        (480 * n) ^ 120001 ∧
      Monotone (liftedMonoFn (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m))) ∧
      (∀ x, liftedMonoFn (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m))
        (aliceEncode (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) x) = true) ∧
      (∀ y, liftedMonoFn (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m))
        (bobEncode (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) y) = false) ∧
      ∀ C : Circuit Monotone.signature
          (liftedMonoDim (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m))) 1,
        (∀ x, C.eval Monotone.interpretation
          (aliceEncode (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) x) 0 = true) →
        (∀ y, C.eval Monotone.interpretation
          (bobEncode (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) y) 0 = false) →
        2 ^ (n / 20000 - 8) < C.size ∧
        (2 : ℝ) ^
          ((liftedMonoDim (CNF.tseitinFormula ends χ) (2 ^ (1000 * Nat.clog 2 m)) : ℝ) ^
            (1 / 120001 : ℝ) / 20000000) < (C.size : ℝ) := by
  obtain ⟨data⟩ := exists_expander_tseitin_data n hn
  let m := data.m
  let ends := data.ends
  let χ := data.χ
  let φ := CNF.tseitinFormula ends χ
  let K := Nat.clog 2 m
  let b := 1000 * K
  let N := liftedMonoDim φ (2 ^ b)
  -- Establish polynomial lower and upper bounds on the lifted monotone input dimension `N`.
  have hN_ge : (n / 20000) ^ 1000 ≤ N :=
    (pow_le_two_pow_block data.hd_m).trans
      (le_liftedMonoDim_of_exists_nonempty
        (exists_nonempty_clause_of_duplicatorStrategy data.hunsat data.strategy))
  have hN_le : N ≤ (480 * n) ^ 120001 :=
    (liftedMonoDim_le φ (by positivity : 0 < 2 ^ b) 120 data.hclen).trans
      (pow_lifted_size_le data.hm2 data.hm_le data.hlen)
  refine ⟨m, data.hm_le, ends, χ, data.hd_m, data.hunsat, hN_ge, hN_le,
    monotone_liftedMonoFn φ (2 ^ b), liftedMonoFn_aliceEncode φ (2 ^ b),
    liftedMonoFn_bobEncode data.hunsat (2 ^ b), fun C hU hV => ?_⟩
  -- Apply GGKS lifting and translate the exponential lower bound into `n` and `N`.
  have hbig : 2 ^ (K * (n / 20000)) < (C.size * 8 + 1) * 16 :=
    two_pow_lt_monotone_circuit_size_of_duplicatorStrategy data.strategy data.hm2 data.hd1
      data.hd_m data.hdc data.hcw C hU hV
  have hKpos : 1 ≤ K := Nat.clog_pos (by decide) (Nat.lt_of_lt_of_le (by decide) data.hm2)
  have hKd8 : 8 ≤ K * (n / 20000) := by
    have h1 : 1250 ≤ n / 20000 := by omega
    nlinarith
  have hCsize : 2 ^ (K * (n / 20000) - 8) < C.size := by
    have hCpos : 1 ≤ C.size := by
      by_contra h0
      have hC0 : C.size = 0 := by omega
      rw [hC0] at hbig
      have h256 : 256 ≤ 2 ^ (K * (n / 20000)) := by
        calc 256 = 2 ^ 8 := by decide
          _ ≤ 2 ^ (K * (n / 20000)) := Nat.pow_le_pow_right (by decide) hKd8
      omega
    have hmul : (C.size * 8 + 1) * 16 ≤ 2 ^ 8 * C.size := by omega
    have hpow : 2 ^ (K * (n / 20000)) = 2 ^ 8 * 2 ^ (K * (n / 20000) - 8) := by
      rw [← pow_add, Nat.add_sub_cancel' hKd8]
    have hlt : 2 ^ 8 * 2 ^ (K * (n / 20000) - 8) < 2 ^ 8 * C.size := by
      rw [← hpow]
      exact lt_of_lt_of_le hbig hmul
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hCsize_n : 2 ^ (n / 20000 - 8) < C.size := by
    have hle : n / 20000 - 8 ≤ K * (n / 20000) - 8 :=
      Nat.sub_le_sub_right (Nat.le_mul_of_pos_left _ hKpos) 8
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) hCsize
  have hLin := lin_20000_sub hn 480 20000000 8 (by decide) (by decide) (by decide)
  have hres := rpow_exp_lt_of_exp_lt 480 120001 20000000 8 (by decide) hKpos hN_le hLin hKd8 hCsize
  exact ⟨hCsize_n, by simpa only [Nat.cast_ofNat] using hres⟩

/-- Unconditional `2 ^ (N ^ Ω(1))` (and `2 ^ (n / 20000)`) unrestricted-weight semantic AND
syntactic Cutting Planes refutation size lower bound for lifted expander Tseitin CNFs, with
linearly growing edge count `n / 20000 ≤ m ≤ 120 * n` and polynomially growing variable and clause
counts. -/
theorem exists_tseitinExpander_cuttingPlanes_lb (n : ℕ) (hn : 25000000 ≤ n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool),
      n / 20000 ≤ m ∧
      ¬ (liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).Satisfiable ∧
      (n / 20000) ^ 1001 ≤ Fintype.card (liftedVar m (1000 * Nat.clog 2 m)) ∧
      Fintype.card (liftedVar m (1000 * Nat.clog 2 m)) ≤ (240 * n) ^ 1001 ∧
      (n / 20000) ^ 1000 ≤ (liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).length ∧
      (liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).length ≤ (480 * n) ^ 120001 ∧
      (∀ {k : ℕ} {D : Fin k → Set (liftedVar m (1000 * Nat.clog 2 m) → Bool)}
          {I : Fin k → Ineq (liftedVar m (1000 * Nat.clog 2 m))},
        IsSemanticRefutation ((fun J : Ineq _ => {σ | J.Holds σ}) ''
          (liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).toIneqs) D →
        (∀ j, D j = {σ | (I j).Holds σ}) →
        2 ^ (n / 20000) < k ∧
        (2 : ℝ) ^ ((Fintype.card (liftedVar m (1000 * Nat.clog 2 m)) : ℝ) ^
          (1 / 1001 : ℝ) / 5000000) < k ∧
        (2 : ℝ) ^ (((liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).length : ℝ) ^
          (1 / 120001 : ℝ) / 20000000) < k) ∧
      (∀ {s : ℕ},
        CuttingPlanes.RefutableInSize
          (liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).toIneqs s →
        2 ^ (n / 20000) < s ∧
        (2 : ℝ) ^ ((Fintype.card (liftedVar m (1000 * Nat.clog 2 m)) : ℝ) ^
          (1 / 1001 : ℝ) / 5000000) < s ∧
        (2 : ℝ) ^ (((liftedCNF (CNF.tseitinFormula ends χ) (1000 * Nat.clog 2 m)).length : ℝ) ^
          (1 / 120001 : ℝ) / 20000000) < s) := by
  obtain ⟨data⟩ := exists_expander_tseitin_data n hn
  let m := data.m
  let ends := data.ends
  let χ := data.χ
  let φ := CNF.tseitinFormula ends χ
  let K := Nat.clog 2 m
  let b := 1000 * K
  let F := liftedCNF φ b
  have hKpos : 1 ≤ K := Nat.clog_pos (by decide) (Nat.lt_of_lt_of_le (by decide) data.hm2)
  -- Establish polynomial lower and upper bounds on the lifted variable and clause counts.
  have hV_ge : (n / 20000) ^ 1001 ≤ Fintype.card (liftedVar m b) := by
    have hcard : Fintype.card (liftedVar m b) = m * b + m * 2 ^ b := by
      simp only [liftedVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul : (n / 20000) * (n / 20000) ^ 1000 ≤ m * 2 ^ b :=
      Nat.mul_le_mul data.hd_m (pow_le_two_pow_block data.hd_m)
    rw [hcard, pow_succ']
    omega
  have hV_le : Fintype.card (liftedVar m b) ≤ (240 * n) ^ 1001 :=
    card_liftedVar_le data.hm2 data.hm_le
  have hF_ge : (n / 20000) ^ 1000 ≤ F.length :=
    (pow_le_two_pow_block data.hd_m).trans
      (two_pow_le_liftedCNF_length_of_exists_nonempty
        (exists_nonempty_clause_of_duplicatorStrategy data.hunsat data.strategy))
  have hF_le : F.length ≤ (480 * n) ^ 120001 :=
    (liftedCNF_length_le φ b 120 data.hclen).trans
      (pow_lifted_size_le data.hm2 data.hm_le data.hlen)
  -- Package the shared translation from `2 ^ (K * (n / 20000)) < u` to all three bounds.
  have hLinV := lin_20000_sub hn 240 5000000 0 (by decide) (by decide) (by decide)
  have hLinF := lin_20000_sub hn 480 20000000 0 (by decide) (by decide) (by decide)
  have fromPow : ∀ {u : ℕ}, 2 ^ (K * (n / 20000)) < u →
      2 ^ (n / 20000) < u ∧
      (2 : ℝ) ^ ((Fintype.card (liftedVar m b) : ℝ) ^ (1 / 1001 : ℝ) / 5000000) < u ∧
      (2 : ℝ) ^ ((F.length : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < u := fun {u} hu => by
    have hu_n : 2 ^ (n / 20000) < u :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hKpos)) hu
    have h1 := rpow_exp_lt_of_exp_lt 240 1001 5000000 0 (by decide) hKpos hV_le hLinV
      (Nat.zero_le _) (by simpa only [Nat.sub_zero] using hu)
    have h2 := rpow_exp_lt_of_exp_lt 480 120001 20000000 0 (by decide) hKpos hF_le hLinF
      (Nat.zero_le _) (by simpa only [Nat.sub_zero] using hu)
    exact ⟨hu_n, by simpa only [Nat.cast_ofNat] using h1, by simpa only [Nat.cast_ofNat] using h2⟩
  refine ⟨m, data.hm_le, ends, χ, data.hd_m, liftedCNF_not_satisfiable data.hunsat, hV_ge, hV_le,
    hF_ge, hF_le,
    fun hD hI => fromPow (two_pow_lt_of_isSemanticRefutation_liftedCNF data.strategy data.hm2
      data.hd1 data.hd_m data.hdc data.hcw hD hI),
    fun href => fromPow (two_pow_lt_of_cuttingPlanes_refutableInSize_liftedCNF data.strategy
      data.hm2 data.hd1 data.hd_m data.hdc data.hcw href)⟩

end ExpanderTseitin

end Cslib.Communication.Lifting
