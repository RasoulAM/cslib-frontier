/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard.Tables
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.ENNRealToReal

/-!
# FAEST v3 CRT witness-reuse hazard and witness-order repair for VOLE-ACT

This module formalizes the linear-algebraic parity leakage arising when FAEST-style CRT VOLE masks
reuse the first `lam` bits of a prover's witness as Free-XOR garbled-circuit label offsets,
together with the Issue-to-Spend and Spend-prefix unlinkability breaks under draft witness
ordering and the witness-order repair that places fresh uniform opening randomness first.

In `[VOLEACT2026]` (Protocol Specification / Initial Issuance and Spending), the Issuance witness
is listed as `(nf, r)` and the Spend witness as `(t, r, x, s, nf', t', r')`, without mandating
witness byte offsets or addressing CRT mask reuse (`[VOLEACT2026]` `#proof-status` leaves the
unlinkability proof open). When FAEST-style CRT VOLE masks (`[BaumEtAl2026FAEST]`, §§3.1–3.3 pp.
13–18, §6 pp. 35–43 / Figs. 6.1–6.3, and §10.10 Games `G6`–`G11` pp. 115–121 as background) reuse
the first `lam` witness bits as Free-XOR garbled-circuit label offsets, an `H5`-style garbling mask
check compressing `nMult` gate tables across `nMask` masks introduces an
`F : Matrix (Fin nMult) (Fin lam) (ZMod 2)` linear map. Whenever `F.rank < nMult` (in particular
whenever `lam < nMult`), `Fᵀ` has a nontrivial kernel of dimension at least `nMult - lam`, exposing
linear parity equations satisfied identically by any valid witness prefix and rejecting independent
random guesses with probability `(2 : ℝ≥0∞)⁻¹ ^ (nMask * r)` across `r` independent parity checks
(for example, `nMult = 312`, `lam = 128`, `nMask = 12`, `r = 14`, `kGates = 27` in illustrative CRT
parameters; FAEST-128s uses `nmult = 312` and `nmask = dzk + 3`).

This formalization, its matrix bounds, random-oracle `H5` distinguishers, query bounds,
unlinkability games, and witness-order repair statements are original to this library as finite,
query-bounded steps (`#7068`); asymptotic PPT certificates and concrete circuit lookup tables
are outside this module's scope. Empty/zero-width parameterizations (`nMask = 0`, `rSub = 0`, or
`nMult ≤ lam`) are admitted and degenerate to trivial `0 ≤ advantage` or `0 ≤ leftKernelDim`
bounds.

## Main definitions

* `CRTMaskTable`, `honestCRTMaskTable`, `candidateLabel`, `CRTMaskTable.reconstruct`,
  `runOnHonestCRTTable`: CRT garbled mask table model, active/complementary Free-XOR label
  reconstruction from prefix guess `wStar`, and honest-table oracle execution.
* `crtPrefixEval`, `crtPrefixTest`: deterministic evaluation and `kGates`-query `H5` parity test.
* `crtIssueSpendGame`, `crtIssueSpendAdversary`: Issue-to-Spend unlinkability break when `nf`
  occupies the CRT prefix.
* `crtSpendPrefixTest`, `packBalancePrefix`, `balancePrefixGuesses`,
  `crtSpendBalancePrefixGame`: Spend-time brute-force distinguisher over trailing randomness
  when public balance `t` enters the CRT prefix.
* `rFirstCRTMaskView`, `rFirstDecoupledView`, `witnessKnowingRealGame`,
  `witnessKnowingUniformSimGame`: zero-query witness-order repair view defined directly from
  `honestCRTMaskTable` placing fresh uniform `lam`-bit opening `r` first, and the witness-knowing
  real vs. unprogrammed uniform-`(d, cmult)` simulator distinguisher games.

## Main results

* `parityCheck_map_uniformOfFintype`, `parityCheck_uniform_zero_prob`,
  `multiMask_parityCheck_uniform_zero_prob`: exact uniform false-positive rates `(|K|⁻¹) ^ r` and
  `(2 : ℝ≥0∞)⁻¹ ^ (nMask * r)` (relying on generic `[Field K]` left-kernel results from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.LeftKernel`).
* `crtPrefixTest_isQueryBounded`, `crtPrefixTest_honest_true`, `crtPrefixTest_wrong_guess_prob`:
  `kGates`-query soundness and completeness of the `H5` prefix distinguisher.
* `crtIssueSpendAdversary_isQueryBounded`, `crtIssueSpendAdversary_advantage_ge`: Issue-to-Spend
  unlinkability break when `nf` sits in the CRT prefix (accounting for the `d₀ = nf₁` collision).
* `crtSpendPrefixTest_isQueryBounded`, `crtSpendPrefixTest_correct`,
  `crtSpendPrefixTest_wrong_t_le`, `crtSpendBalancePrefix_advantage_ge`: Spend-time `(t, r_lo)`
  brute-force distinguishing bound.
* `rFirstCRTMaskView_closeTo_decoupled`, `rFirstCRTMaskView_closeTo`,
  `rFirst_distinguishes_uniformSim`: placing uniform `r` first makes the zero-query
  `honestCRTMaskTable` CRT view `2⁻¹ ^ lam`-close in total variation (`CloseTo`) to
  `rFirstDecoupledView` and across distinct metadata (matching the `u = 0` offset collision where
  `L0 e + u = L0 e` cancels `H5` and exposes `F *ᵥ maskInput`), while a witness-knowing
  distinguisher given `r` still distinguishes real tables from the unprogrammed uniform-`(d, cmult)`
  simulator `witnessKnowingUniformSimGame`.

## Implementation notes

* Uniform parity rejection and CRT garbled mask tables are factored into
  `CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard.Tables` (`UniformParity` and
  `CRTTables`), re-exported here via `public import`.
* Honest-table oracle experiments factor through `runOnHonestCRTTable` so completeness,
  single-guess soundness, and exhaustive Spend-prefix bounds share one interface.
* Single-guess soundness (`crtPrefixTest_wrong_guess_prob`) and witness-knowing separation
  against the unprogrammed uniform simulator (`rFirst_distinguishes_uniformSim`) both reduce to
  `crtPrefixTest_uniform_shift_prob`, which pushes a uniform shifted parity-check evaluation
  through `multiMask_parityCheck_uniform_zero_prob`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`), Spending
  (`#spending`), and Proof status (`#proof-status`).
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], §§3.1–3.3 (pp. 13–18),
  §6 (pp. 35–43, Figs. 6.1–6.3), and §10.10 (pp. 115–121) for CRT VOLE masks and Free-XOR label
  derivation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.CRTHazard

open Probability
open Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv
  uniformOfFintype_pi_map_comp_embedding)
open scoped Matrix ENNReal NNReal

/-! ### Issue-to-Spend & Spend-prefix unlinkability breaks, and `r`-first repair -/

section UnlinkabilityBreaks

variable {IV Meta : Type} {nMult lam wBal wRand nMask kGates rSub : ℕ}

/-- Single-guess false-accept bound in the random `uPrefix` and `H5` model: for any `wStar ≠
wPrefix`, conditioning away the `2⁻¹ ^ lam` collision `wPrefix + uPrefix = wStar` bounds the
`crtPrefixTest` acceptance probability by `2⁻¹ ^ (nMask * rSub) + 2⁻¹ ^ lam`. -/
private theorem crtPrefixTest_wrong_guess_le [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (wPrefix wStar : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2)) (hne : wStar ≠ wPrefix) :
    ((uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
      (uniformOfFintype (Fin lam → ZMod 2)).bind fun uPrefix =>
        runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
          (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)) true ≤
      (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ lam := by
  rw [PMF.bind_comm, PMF.bind_apply]
  let badU : Fin lam → ZMod 2 := wPrefix + wStar
  calc (∑' uPrefix : Fin lam → ZMod 2,
        (uniformOfFintype (Fin lam → ZMod 2)) uPrefix *
        ((uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
          runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
            (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive wStar)) true)
      ≤ ∑' uPrefix : Fin lam → ZMod 2,
          (uniformOfFintype (Fin lam → ZMod 2)) uPrefix *
            ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + if uPrefix = badU then 1 else 0) := by
        refine tsum_le_tsum fun uPrefix => mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hu : uPrefix = badU
        · simp only [hu, ↓reduceIte]
          exact le_add_of_le_right (PMF.coe_le_one _ _)
        · have hnz : wPrefix + uPrefix + wStar ≠ 0 := fun h0 => hu (funext fun i =>
            CharTwo.add_eq_zero.mp (by
              simpa [badU, ← add_assoc, add_comm (uPrefix i) (wPrefix i)] using congrFun h0 i))
          simp [crtPrefixTest_wrong_guess_prob sub Hsub hsurj iv L0 uPrefix wPrefix wStar
            active F maskInput hne hnz, hu]
    _ = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (uniformOfFintype (Fin lam → ZMod 2)) badU := by
        simp_rw [mul_add, mul_ite, mul_one, mul_zero]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq, add_comm]
    _ = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ lam := by
        simp [uniformOfFintype_apply, ZMod.card, ENNReal.inv_pow]

/-- The Issue-to-Spend prefix-leakage experiment when `nf` sits in the first `lam` bits of the
issuance witness: two distinct nullifiers `nf₀ ≠ nf₁` are issued using random `u₀, u₁` and `H5`;
then `nf_b` (`nf₀` when `b = false`, `nf₁` when `b = true`) is revealed to the adversary together
with both issuance CRT tables and verifier active-label hashes. -/
noncomputable def crtIssueSpendGame [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (iv₀ iv₁ : IV)
    (L0₀ L0₁ : Fin nMult → (Fin lam → ZMod 2))
    (active₀ active₁ : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput₀ maskInput₁ : Fin nMask → (Fin lam → ZMod 2))
    (nf₀ nf₁ : Fin lam → ZMod 2)
    (A : CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
      CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
      (Fin lam → ZMod 2) → ProbOracleComp (H5Spec IV nMult lam nMask) Bool)
    (b : Bool) : Game :=
  (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
    (uniformOfFintype (Fin lam → ZMod 2)).bind fun u₀ =>
      (uniformOfFintype (Fin lam → ZMod 2)).bind fun u₁ =>
        let tbl₀ := honestCRTMaskTable iv₀ L0₀ u₀ nf₀ active₀ F maskInput₀ h5
        let tbl₁ := honestCRTMaskTable iv₁ L0₁ u₁ nf₁ active₁ F maskInput₁ h5
        ProbComp.eval
          ((A tbl₀ (fun i => h5 ⟨iv₀, sub i, tbl₀.activeLabel (sub i)⟩)
              tbl₁ (fun i => h5 ⟨iv₁, sub i, tbl₁.activeLabel (sub i)⟩)
              (if b then nf₁ else nf₀)).run fun q => pure (h5 q))

/-- The `kGates`-query Issue-to-Spend distinguisher testing the revealed spend nullifier `nf`
against client `0`'s issuance CRT table `tbl₀`. -/
def crtIssueSpendAdversary
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2)) :
    CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
    CRTMaskTable IV nMult lam nMask → (Fin kGates → Fin nMask → ZMod 2) →
    (Fin lam → ZMod 2) → ProbOracleComp (H5Spec IV nMult lam nMask) Bool :=
  fun tbl₀ hAct₀ _ _ nf => crtPrefixTest sub Hsub tbl₀ hAct₀ nf

/-- `crtIssueSpendAdversary` makes at most `kGates` queries to `H5`. -/
theorem crtIssueSpendAdversary_isQueryBounded
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl₀ : CRTMaskTable IV nMult lam nMask) (hAct₀ : Fin kGates → Fin nMask → ZMod 2)
    (tbl₁ : CRTMaskTable IV nMult lam nMask) (hAct₁ : Fin kGates → Fin nMask → ZMod 2)
    (nf : Fin lam → ZMod 2) :
    (crtIssueSpendAdversary sub Hsub tbl₀ hAct₀ tbl₁ hAct₁ nf).IsQueryBounded kGates :=
  crtPrefixTest_isQueryBounded sub Hsub tbl₀ hAct₀ nf

/-- Issue-to-Spend CRT prefix break: whenever `nf₀ ≠ nf₁` and `Hsub * (F.submatrix sub id) = 0`
with surjective `Hsub.mulVecLin`, `crtIssueSpendAdversary` accepts `b = false` with probability `1`
and accepts `b = true` with probability at most `(2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ lam`, achieving
two-world advantage at least `1 - ((2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ lam)`. -/
theorem crtIssueSpendAdversary_advantage_ge [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv₀ iv₁ : IV) (L0₀ L0₁ : Fin nMult → (Fin lam → ZMod 2))
    (active₀ active₁ : Fin nMult → Bool)
    (maskInput₀ maskInput₁ : Fin nMask → (Fin lam → ZMod 2))
    {nf₀ nf₁ : Fin lam → ZMod 2} (hne : nf₁ ≠ nf₀) :
    1 - ((2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ lam) ≤
      (Game.advantage
        (crtIssueSpendGame sub iv₀ iv₁ L0₀ L0₁ active₀ active₁ F maskInput₀ maskInput₁
          nf₀ nf₁ (crtIssueSpendAdversary sub Hsub) false)
        (crtIssueSpendGame sub iv₀ iv₁ L0₀ L0₁ active₀ active₁ F maskInput₀ maskInput₁
          nf₀ nf₁ (crtIssueSpendAdversary sub Hsub) true) : ℝ) := by
  let g := crtIssueSpendGame sub iv₀ iv₁ L0₀ L0₁ active₀ active₁ F maskInput₀ maskInput₁
    nf₀ nf₁ (crtIssueSpendAdversary sub Hsub)
  have hfalse_succ : Game.succProbability (g false) = 1 := by
    have hstep (h5 u₀) :=
      crtPrefixTest_honest_true sub Hsub F hHF iv₀ L0₀ u₀ nf₀ active₀ maskInput₀ h5
    dsimp only [runOnHonestCRTTable] at hstep
    simp [g, crtIssueSpendGame, crtIssueSpendAdversary, hstep, PMF.bind_const, Game.succProbability]
  have htrue_le : (g true true) ≤ (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ lam := by
    simp only [g, crtIssueSpendGame, crtIssueSpendAdversary, ↓reduceIte, PMF.bind_const]
    exact crtPrefixTest_wrong_guess_le sub Hsub hsurj iv₀ L0₀ nf₀ nf₁ active₀ F maskInput₀ hne
  have htrue_succR : (Game.succProbability (g true) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ lam := by
    rw [Game.coe_succProbability]
    ennreal_to_real using htrue_le
  rw [Game.coe_advantage, hfalse_succ, NNReal.coe_one]
  exact le_trans (by linarith) (le_abs_self _)

/-- Pack a `wBal`-bit balance prefix `tBits` and a `wRand`-bit randomness slice `rBits` into
`(wBal + wRand)` CRT witness prefix bits. -/
def packBalancePrefix
    (tBits : Fin wBal → ZMod 2) (rBits : Fin wRand → ZMod 2) :
    Fin (wBal + wRand) → ZMod 2 :=
  Fin.append tBits rBits

/-- Left-injectivity of `packBalancePrefix`: equal encodings imply `t₀ = t₁`. -/
theorem packBalancePrefix_inj_left
    {t₀ t₁ : Fin wBal → ZMod 2} {r₀ r₁ : Fin wRand → ZMod 2}
    (h : packBalancePrefix t₀ r₀ = packBalancePrefix t₁ r₁) : t₀ = t₁ := by
  funext i
  simpa [packBalancePrefix, Fin.append_left] using congrFun h (Fin.castAdd wRand i)

/-- Exhaustive Spend-prefix parity test across a list of `lam`-bit prefix guesses `guesses`. -/
def crtSpendPrefixTest
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2) :
    List (Fin lam → ZMod 2) → ProbOracleComp (H5Spec IV nMult lam nMask) Bool
  | [] => pure false
  | w :: ws => do
      let hit ← crtPrefixTest sub Hsub tbl hActive w
      if hit then pure true else crtSpendPrefixTest sub Hsub tbl hActive ws

/-- `crtSpendPrefixTest` issues at most `guesses.length * kGates` `H5` queries. -/
theorem crtSpendPrefixTest_isQueryBounded
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (guesses : List (Fin lam → ZMod 2)) :
    (crtSpendPrefixTest sub Hsub tbl hActive guesses).IsQueryBounded
      (guesses.length * kGates) := by
  induction guesses with
  | nil => simpa [crtSpendPrefixTest] using OracleComp.IsCostBounded.pure false 0
  | cons w ws ih =>
      simp only [crtSpendPrefixTest, List.length_cons, Nat.succ_mul]
      have h1 := crtPrefixTest_isQueryBounded sub Hsub tbl hActive w
      refine (h1.bind fun hit => ?_).mono (Nat.le_of_eq (Nat.add_comm _ _))
      cases hit
      · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
      · exact (OracleComp.IsCostBounded.pure true 0).mono (Nat.zero_le _)

/-- Deterministic execution of `crtSpendPrefixTest` returns `guesses.any (crtPrefixEval ...)`. -/
theorem crtSpendPrefixTest_run
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (tbl : CRTMaskTable IV nMult lam nMask) (hActive : Fin kGates → Fin nMask → ZMod 2)
    (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) (guesses : List (Fin lam → ZMod 2)) :
    (crtSpendPrefixTest sub Hsub tbl hActive guesses).run (fun q => pure (h5 q)) =
      pure (guesses.any fun w => crtPrefixEval sub Hsub tbl hActive h5 w) := by
  induction guesses with
  | nil => simp [crtSpendPrefixTest]
  | cons w ws ih =>
      simp only [crtSpendPrefixTest, ProbOracleComp.run_bind, crtPrefixTest_run, pure_bind,
        List.any_cons]
      cases crtPrefixEval sub Hsub tbl hActive h5 w <;> simp [ih, ProbOracleComp.run_pure]

/-- Enumerate all `2 ^ wRand` guesses `packBalancePrefix tStar r` in deterministic order. -/
noncomputable def balancePrefixGuesses (wBal wRand : ℕ) (tStar : Fin wBal → ZMod 2) :
    List (Fin (wBal + wRand) → ZMod 2) :=
  (List.finRange (2 ^ wRand)).map fun idx =>
    packBalancePrefix tStar
      ((Fintype.equivFin (Fin wRand → ZMod 2)).symm
        (Fin.cast (by simp [ZMod.card]) idx))

/-- `balancePrefixGuesses wBal wRand tStar` has length `2 ^ wRand`. -/
@[simp] theorem length_balancePrefixGuesses (wBal wRand : ℕ) (tStar : Fin wBal → ZMod 2) :
    (balancePrefixGuesses wBal wRand tStar).length = 2 ^ wRand := by
  simp [balancePrefixGuesses]

/-- Every `packBalancePrefix tStar r` is listed in `balancePrefixGuesses wBal wRand tStar`. -/
theorem mem_balancePrefixGuesses (tStar : Fin wBal → ZMod 2)
    (r : Fin wRand → ZMod 2) :
    packBalancePrefix tStar r ∈ balancePrefixGuesses wBal wRand tStar := by
  simp only [balancePrefixGuesses, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fin.cast (by simp [ZMod.card]) (Fintype.equivFin (Fin wRand → ZMod 2) r), by simp⟩

/-- Candidates in `balancePrefixGuesses wBal wRand tStar` are disjoint from
`packBalancePrefix tReal rReal` whenever `tStar ≠ tReal`. -/
theorem mem_balancePrefixGuesses_ne {tStar tReal : Fin wBal → ZMod 2}
    (hne : tStar ≠ tReal) (rReal : Fin wRand → ZMod 2) :
    ∀ w ∈ balancePrefixGuesses wBal wRand tStar, w ≠ packBalancePrefix tReal rReal := by
  intro w hw heq
  simp only [balancePrefixGuesses, List.mem_map, List.mem_finRange, true_and] at hw
  obtain ⟨idx, rfl⟩ := hw
  exact hne (packBalancePrefix_inj_left heq)

/-- When `tStar = tReal`, `crtSpendPrefixTest` over `balancePrefixGuesses` succeeds with probability
`1` in at most `2 ^ wRand * kGates` queries. -/
theorem crtSpendPrefixTest_correct
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (uPrefix : Fin (wBal + wRand) → ZMod 2) (tReal : Fin wBal → ZMod 2)
    (rReal : Fin wRand → ZMod 2) (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    (h5 : H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2) :
    runOnHonestCRTTable sub iv L0 uPrefix (packBalancePrefix tReal rReal) active F maskInput h5
        (fun tbl hActive => crtSpendPrefixTest sub Hsub tbl hActive
          (balancePrefixGuesses wBal wRand tReal)) =
      PMF.pure true := by
  dsimp only [runOnHonestCRTTable]
  rw [crtSpendPrefixTest_run, ProbComp.eval_pure]
  congr 1
  rw [List.any_eq_true]
  refine ⟨packBalancePrefix tReal rReal, mem_balancePrefixGuesses tReal rReal, ?_⟩
  have h1 := crtPrefixTest_honest_true sub Hsub F hHF iv L0 uPrefix (packBalancePrefix tReal rReal)
    active maskInput h5
  dsimp only [runOnHonestCRTTable] at h1
  rw [crtPrefixTest_run, ProbComp.eval_pure] at h1
  simpa using congrArg (· true) h1

/-- When `tReal` differs from every balance candidate in `guesses`, a `crtSpendPrefixTest` scan
false-accepts with probability at most
`guesses.length * ((2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ (wBal + wRand))` in the random `uPrefix` +
`H5` model. -/
theorem crtSpendPrefixTest_wrong_t_le [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (tReal : Fin wBal → ZMod 2) (rReal : Fin wRand → ZMod 2)
    (active : Fin nMult → Bool) (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    (guesses : List (Fin (wBal + wRand) → ZMod 2))
    (hguesses : ∀ w ∈ guesses, w ≠ packBalancePrefix tReal rReal) :
    ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
      (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
        runOnHonestCRTTable sub iv L0 uPrefix (packBalancePrefix tReal rReal) active F maskInput h5
          (fun tbl hActive => crtSpendPrefixTest sub Hsub tbl hActive guesses)) true ≤
      (guesses.length : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) := by
  let wPrefix := packBalancePrefix tReal rReal
  induction guesses with
  | nil =>
      simp [runOnHonestCRTTable, crtSpendPrefixTest, ProbOracleComp.run_pure, ProbComp.eval_pure]
  | cons w ws ih =>
      -- Union-bound head guess `w` and tail `ws` inside the `(h5, uPrefix)` draws.
      have hterm_le :
          ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
            (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
              runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
                (fun tbl hAct => crtSpendPrefixTest sub Hsub tbl hAct (w :: ws))) true ≤
          ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
            (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
              runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
                (fun tbl hAct => crtPrefixTest sub Hsub tbl hAct w)) true +
          ((uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
            (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun uPrefix =>
              runOnHonestCRTTable sub iv L0 uPrefix wPrefix active F maskInput h5
                (fun tbl hAct => crtSpendPrefixTest sub Hsub tbl hAct ws)) true := by
        simp only [PMF.bind_apply]
        rw [← tsum_add]
        refine tsum_le_tsum fun h5 => ?_
        rw [← mul_add, ← tsum_add]
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun u => ?_) zero_le
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        simp only [runOnHonestCRTTable, crtSpendPrefixTest_run, crtPrefixTest_run,
          ProbComp.eval_pure, List.any_cons, PMF.pure_apply]
        cases crtPrefixEval sub Hsub _ _ h5 w <;> cases List.any ws _ <;> simp
      calc _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) +
              (ws.length : ℝ≥0∞) *
                ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) :=
            hterm_le.trans (add_le_add
              (crtPrefixTest_wrong_guess_le sub Hsub hsurj iv L0 wPrefix w active F maskInput
                (hguesses w List.mem_cons_self))
              (ih fun u hu => hguesses u (List.mem_cons_of_mem w hu)))
        _ = ((w :: ws).length : ℝ≥0∞) *
              ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) := by
            simp [List.length_cons, Nat.cast_add, add_mul, one_mul, add_comm]

/-- Spend-balance CRT prefix experiment: two distinct candidate balances `t₀ ≠ t₁` pack into the
leading `wBal` bits of `(t_b, r)` (`wBal + wRand` prefix bits), and the distinguisher receives the
resulting Spend CRT table and tests `t₀` by enumerating all `2 ^ wRand` trailing randomness
slices. -/
noncomputable def crtSpendBalancePrefixGame [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (active : Fin nMult → Bool) (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    (t₀ t₁ : Fin wBal → ZMod 2) (rReal : Fin wRand → ZMod 2) (b : Bool) : Game :=
  (uniformOfFintype (H5Query IV nMult (wBal + wRand) → Fin nMask → ZMod 2)).bind fun h5 =>
    (uniformOfFintype (Fin (wBal + wRand) → ZMod 2)).bind fun u =>
      runOnHonestCRTTable sub iv L0 u (packBalancePrefix (if b then t₁ else t₀) rReal) active F
        maskInput h5 (fun tbl hAct => crtSpendPrefixTest sub Hsub tbl hAct
          (balancePrefixGuesses wBal wRand t₀))

/-- When `t₀ ≠ t₁`, testing `balancePrefixGuesses wBal wRand t₀` (`2 ^ wRand * kGates` `H5`
queries) accepts `b = false` with probability `1` and false-accepts `b = true` with probability at
most `2 ^ wRand * ((2⁻¹) ^ (nMask * rSub) + (2⁻¹) ^ (wBal + wRand))`. -/
theorem crtSpendBalancePrefix_advantage_ge [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin (wBal + wRand)) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin (wBal + wRand) → ZMod 2))
    (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin (wBal + wRand) → ZMod 2))
    {t₀ t₁ : Fin wBal → ZMod 2} (hne : t₀ ≠ t₁) (rReal : Fin wRand → ZMod 2) :
    1 - (2 : ℝ) ^ wRand * ((2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ (wBal + wRand)) ≤
      (Game.advantage
        (crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal false)
        (crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal true) : ℝ) := by
  let g := crtSpendBalancePrefixGame sub Hsub iv L0 active F maskInput t₀ t₁ rReal
  have hfalse_succ : Game.succProbability (g false) = 1 := by
    have h1 (h5 u) :=
      crtSpendPrefixTest_correct sub Hsub F hHF iv L0 u t₀ rReal active maskInput h5
    simp [g, crtSpendBalancePrefixGame, h1, PMF.bind_const, Game.succProbability]
  have htrue_le : (g true true) ≤
      ((2 ^ wRand : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) + (2 : ℝ≥0∞)⁻¹ ^ (wBal + wRand)) := by
    simpa only [g, crtSpendBalancePrefixGame, ↓reduceIte, length_balancePrefixGuesses] using
      crtSpendPrefixTest_wrong_t_le sub Hsub hsurj iv L0 t₁ rReal active F maskInput
        (balancePrefixGuesses wBal wRand t₀) (mem_balancePrefixGuesses_ne hne rReal)
  have htrue_succR : (Game.succProbability (g true) : ℝ) ≤
      (2 : ℝ) ^ wRand * ((2 : ℝ)⁻¹ ^ (nMask * rSub) + (2 : ℝ)⁻¹ ^ (wBal + wRand)) := by
    rw [Game.coe_succProbability]
    ennreal_to_real at htrue_le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using htrue_le
  rw [Game.coe_advantage, hfalse_succ, NNReal.coe_one]
  exact le_trans (by linarith) (le_abs_self _)

/-- Zero-query witness-order repair view (in the witness-reuse CRT mode placing fresh uniform
`lam`-bit opening `r` at bits `0..lam`), defined directly from `honestCRTMaskTable` with uniform
`H5` and uniform `(r, u)`. This zero-query view excludes adaptive `H5` oracle queries, commitment
`Com(metaData, r)`, and `metaData`-dependent `active` bits (handled by the `H5`-adaptive
commitment-hiding/binding decoupling hop in `CRTDecoupling`). On the `u = 0` offset collision
(probability `2⁻¹ ^ lam`), `L0 e + u = L0 e` cancels the `H5` mask pair in `honestCRTMaskTable`
and exposes `F *ᵥ maskInput metaData` directly. -/
@[expose] noncomputable def rFirstCRTMaskView [Fintype IV] [DecidableEq IV]
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (metaData : Meta) : PMF (CRTMaskTable IV nMult lam nMask) := do
  let r ← uniformOfFintype (Fin lam → ZMod 2)
  let u ← uniformOfFintype (Fin lam → ZMod 2)
  let h5 ← uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)
  return honestCRTMaskTable iv L0 u r active F (maskInput metaData) h5

/-- Idealized decoupled CRT table distribution (`G8.5`, this library's intermediate hop between
FAEST v3.0 Theorem 10.42's `G8` and `G9` in [BaumEtAl2026FAEST]) with uniform `dPrefix` and
`cmult`, independent of the witness opening `r`. -/
@[expose] noncomputable def rFirstDecoupledView
    (iv : IV) (activeLabel : Fin nMult → (Fin lam → ZMod 2)) :
    PMF (CRTMaskTable IV nMult lam nMask) := do
  let d ← uniformOfFintype (Fin lam → ZMod 2)
  let c ← uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)
  return ⟨iv, activeLabel, d, c⟩

/-- Conditioned on any nonzero offset `u ≠ 0`, the shifted `H5` queries `⟨iv, e, L0 e + u⟩` are
pairwise distinct and disjoint from `⟨iv, e, L0 e⟩`, so `honestCRTMaskTable` under uniform `(r, h5)`
coincides exactly with `rFirstDecoupledView`. -/
private lemma rFirstCRTMaskView_of_ne_zero [Fintype IV] [DecidableEq IV]
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (metaData : Meta) {u : Fin lam → ZMod 2} (hu : u ≠ 0) :
    ((uniformOfFintype (Fin lam → ZMod 2)).bind fun r =>
      (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
        PMF.pure (honestCRTMaskTable iv L0 u r active F (maskInput metaData) h5)) =
      rFirstDecoupledView iv (fun e => if active e then L0 e + u else L0 e) := by
  let emb : Fin nMult ↪ H5Query IV nMult lam :=
    ⟨fun e => ⟨iv, e, L0 e + u⟩, fun _ _ h => congrArg H5Query.gate h⟩
  set I : Finset (H5Query IV nMult lam) := Finset.univ.image emb
  have hnot0 (e : Fin nMult) : (⟨iv, e, L0 e⟩ : H5Query IV nMult lam) ∉ I := by
    intro hmem
    obtain ⟨e', -, he'⟩ := Finset.mem_image.mp hmem
    have hge : e' = e := congrArg H5Query.gate he'
    have hlb : L0 e' + u = L0 e := congrArg H5Query.label he'
    rw [hge] at hlb
    exact hu (add_left_cancel (hlb.trans (add_zero (L0 e)).symm))
  let eIdx : Fin nMult ≃ I := Equiv.ofBijective
    (fun e => ⟨emb e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe,
        Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
      exact ⟨fun _ _ h => emb.injective (congrArg Subtype.val h), rfl⟩)
  let eSplit := Equiv.piEquivPiSubtypeProd (fun q => q ∈ I)
    (fun _ : H5Query IV nMult lam => Fin nMask → ZMod 2)
  let eIn : (∀ _ : I, Fin nMask → ZMod 2) ≃ (Fin nMask → Fin nMult → ZMod 2) :=
    ⟨fun hIn mask e => hIn (eIdx e) mask, fun y q mask => y mask (eIdx.symm q),
      fun _ => funext fun _ => by simp, fun _ => funext fun _ => funext fun _ => by simp⟩
  dsimp only [rFirstDecoupledView, bind, pure]
  conv_rhs => rw [← uniformOfFintype_map_equiv (Equiv.addRight u), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  trans (uniformOfFintype (∀ _ : {q // q ∉ I}, Fin nMask → ZMod 2)).bind fun hOut =>
      (uniformOfFintype (∀ _ : I, Fin nMask → ZMod 2)).bind fun hIn =>
        PMF.pure (honestCRTMaskTable iv L0 u r active F (maskInput metaData)
          (eSplit.symm (hIn, hOut)))
  · relabel_uniform ((Equiv.prodComm _ _).trans eSplit.symm)
  · suffices ∀ hOut : ∀ _ : {q // q ∉ I}, Fin nMask → ZMod 2,
        ((uniformOfFintype (∀ _ : I, Fin nMask → ZMod 2)).bind fun hIn =>
          PMF.pure (honestCRTMaskTable iv L0 u r active F (maskInput metaData)
            (eSplit.symm (hIn, hOut)))) =
        (uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).bind fun c =>
          PMF.pure ⟨iv, (fun e => if active e then L0 e + u else L0 e), r + u, c⟩ by
      simp_rw [this, PMF.bind_const]
      rfl
    intro hOut
    let base : Fin nMask → Fin nMult → ZMod 2 := fun mask e =>
      hOut ⟨⟨iv, e, L0 e⟩, hnot0 e⟩ mask + (F *ᵥ maskInput metaData mask) e
    have htbl (hIn : ∀ _ : I, Fin nMask → ZMod 2) :
        honestCRTMaskTable iv L0 u r active F (maskInput metaData) (eSplit.symm (hIn, hOut)) =
        ⟨iv, (fun e => if active e then L0 e + u else L0 e), r + u, eIn hIn + base⟩ := by
      simp only [honestCRTMaskTable]
      congr 1
      funext mask e
      have hmem : emb e ∈ I := Finset.mem_image_of_mem emb (Finset.mem_univ e)
      have h1 : eSplit.symm (hIn, hOut) ⟨iv, e, L0 e⟩ mask = hOut ⟨_, hnot0 e⟩ mask := by
        simp [eSplit, hnot0 e]
      have h2 : eSplit.symm (hIn, hOut) ⟨iv, e, L0 e + u⟩ mask = hIn (eIdx e) mask := by
        change eSplit.symm (hIn, hOut) (emb e) mask = hIn (eIdx e) mask
        simp [eSplit, eIdx, hmem]
      rw [h1, h2]
      change _ = hIn (eIdx e) mask + base mask e
      dsimp only [base]
      ring
    simp_rw [htbl]
    relabel_uniform (eIn.trans (Equiv.addRight base))

/-- Swap the outer `r` and `u` draws in `rFirstCRTMaskView` so `u` is sampled first. -/
private lemma rFirstCRTMaskView_swap_u [Fintype IV] [DecidableEq IV]
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (metaData : Meta) :
    rFirstCRTMaskView iv L0 active F maskInput metaData =
      (uniformOfFintype (Fin lam → ZMod 2)).bind fun u =>
        (uniformOfFintype (Fin lam → ZMod 2)).bind fun r =>
          (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
            PMF.pure (honestCRTMaskTable iv L0 u r active F (maskInput metaData) h5) := by
  simpa [rFirstCRTMaskView, bind, pure] using
    PMF.bind_comm (uniformOfFintype (Fin lam → ZMod 2)) (uniformOfFintype (Fin lam → ZMod 2)) _

/-- In the zero-query `honestCRTMaskTable` model with uniform `H5` and fresh uniform `lam`-bit
opening `r` placed first, `rFirstCRTMaskView` is `2⁻¹ ^ lam`-close in total variation (`CloseTo`)
to `(uniformOfFintype _).bind (fun u => rFirstDecoupledView ...)`: on every `u ≠ 0` the two
distributions coincide identically, while the `u = 0` offset collision occurs with probability
`2⁻¹ ^ lam`. This excludes `H5` oracle queries, `Com(metaData, r)`, and `metaData`-dependent
`active` bits. -/
theorem rFirstCRTMaskView_closeTo_decoupled [Fintype IV] [DecidableEq IV]
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (metaData : Meta) :
    CloseTo
      (rFirstCRTMaskView iv L0 active F maskInput metaData)
      ((uniformOfFintype (Fin lam → ZMod 2)).bind fun u =>
        rFirstDecoupledView iv (fun e => if active e then L0 e + u else L0 e))
      (((2 : ℝ≥0)⁻¹ ^ lam : ℝ≥0)) := by
  rw [rFirstCRTMaskView_swap_u]
  have hcl := Interactive.CloseTo.bind_of_eq_on (uniformOfFintype (Fin lam → ZMod 2)) _ _
    ({0} : Set (Fin lam → ZMod 2)) fun u _ hu =>
      rFirstCRTMaskView_of_ne_zero iv L0 active F maskInput metaData hu
  simpa [PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply, ZMod.card,
    ENNReal.inv_pow] using hcl

/-- Zero-query metadata indistinguishability bound: across arbitrary semantic metadata `meta₀` and
`meta₁`, `rFirstCRTMaskView` differs in total variation (`CloseTo`) by at most `2⁻¹ ^ lam`, sharp
at the `u = 0` offset collision where `honestCRTMaskTable` leaks `F *ᵥ maskInput`. -/
theorem rFirstCRTMaskView_closeTo [Fintype IV] [DecidableEq IV]
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2)) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Meta → Fin nMask → (Fin lam → ZMod 2))
    (meta₀ meta₁ : Meta) :
    CloseTo
      (rFirstCRTMaskView iv L0 active F maskInput meta₀)
      (rFirstCRTMaskView iv L0 active F maskInput meta₁)
      (((2 : ℝ≥0)⁻¹ ^ lam : ℝ≥0)) := by
  rw [rFirstCRTMaskView_swap_u, rFirstCRTMaskView_swap_u]
  have hcl := Interactive.CloseTo.bind_of_eq_on (uniformOfFintype (Fin lam → ZMod 2)) _ _
    ({0} : Set (Fin lam → ZMod 2)) fun u _ hu =>
      (rFirstCRTMaskView_of_ne_zero iv L0 active F maskInput meta₀ hu).trans
        (rFirstCRTMaskView_of_ne_zero iv L0 active F maskInput meta₁ hu).symm
  simpa [PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply, ZMod.card,
    ENNReal.inv_pow] using hcl

/-- Real CRT experiment for a witness-knowing distinguisher supplied with `r`: runs
`crtPrefixTest` on `w* = r` against an honest CRT mask table under uniform `H5`. -/
@[expose] noncomputable def witnessKnowingRealGame [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix r : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (maskInput : Fin nMask → (Fin lam → ZMod 2)) : Game :=
  (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
    runOnHonestCRTTable sub iv L0 uPrefix r active F maskInput h5
      (fun tbl hActive => crtPrefixTest sub Hsub tbl hActive r)

/-- Unprogrammed uniform-`(d, cmult)` simulator experiment for a witness-knowing distinguisher
supplied with `r`: draws uniform `(cmultSim, dSim)` independently of an unprogrammed `H5` (the
`G8.5` uniform-table simulator) and runs `crtPrefixTest` on `w* = r`. -/
@[expose] noncomputable def witnessKnowingUniformSimGame [Fintype IV] [DecidableEq IV]
    (nMask : ℕ) (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix r : Fin lam → ZMod 2) (active : Fin nMult → Bool) : Game :=
  (uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).bind fun cmultSim =>
    (uniformOfFintype (Fin lam → ZMod 2)).bind fun dSim =>
      (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)).bind fun h5 =>
        let actL : Fin nMult → Fin lam → ZMod 2 :=
          fun e => if active e then L0 e + uPrefix else L0 e
        let tbl : CRTMaskTable IV nMult lam nMask := ⟨iv, actL, dSim, cmultSim⟩
        ProbComp.eval ((crtPrefixTest sub Hsub tbl
          (fun i => h5 ⟨iv, sub i, actL (sub i)⟩) r).run fun q => pure (h5 q))

/-- Even when `r` is placed first, a witness-knowing distinguisher supplied with `r` runs
`crtPrefixTest` on `w* = r` and distinguishes `witnessKnowingRealGame` (accepting with probability
`1`) from the single hardcoded unprogrammed uniform-`(d, cmult)` simulator
`witnessKnowingUniformSimGame` (accepting with probability `2⁻¹ ^ (nMask * rSub)`), achieving
`advantage ≥ 1 - 2⁻¹ ^ (nMask * rSub)`. This rules out only the unprogrammed uniform simulator and
does not quantify over arbitrary, `H5`-dependent, or programmable-RO simulators. -/
theorem rFirst_distinguishes_uniformSim [Fintype IV] [DecidableEq IV]
    (sub : Fin kGates ↪ Fin nMult) (Hsub : Matrix (Fin rSub) (Fin kGates) (ZMod 2))
    (F : Matrix (Fin nMult) (Fin lam) (ZMod 2))
    (hHF : Hsub * F.submatrix sub id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (iv : IV) (L0 : Fin nMult → (Fin lam → ZMod 2))
    (uPrefix r : Fin lam → ZMod 2) (active : Fin nMult → Bool)
    (maskInput : Fin nMask → (Fin lam → ZMod 2)) :
    1 - (2 : ℝ)⁻¹ ^ (nMask * rSub) ≤
      (Game.advantage
        (witnessKnowingRealGame sub Hsub iv L0 uPrefix r active F maskInput)
        (witnessKnowingUniformSimGame nMask sub Hsub iv L0 uPrefix r active) : ℝ) := by
  have hreal_succ :
      Game.succProbability (witnessKnowingRealGame sub Hsub iv L0 uPrefix r active F maskInput) =
        1 := by
    have h1 (h5) := crtPrefixTest_honest_true sub Hsub F hHF iv L0 uPrefix r active maskInput h5
    simp [witnessKnowingRealGame, h1, PMF.bind_const, Game.succProbability]
  -- Under `witnessKnowingUniformSimGame`, `cmultSim` is uniform and independent of `(hAct, h5)`.
  have hsim_val :
      witnessKnowingUniformSimGame nMask sub Hsub iv L0 uPrefix r active true =
        (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
    let actL : Fin nMult → Fin lam → ZMod 2 := fun e => if active e then L0 e + uPrefix else L0 e
    have hinner (dSim : Fin lam → ZMod 2)
        (h5 : H5Query IV nMult lam → Fin nMask → ZMod 2) :
        ((uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).bind fun cmultSim =>
          ProbComp.eval ((crtPrefixTest sub Hsub ⟨iv, actL, dSim, cmultSim⟩
            (fun i => h5 ⟨iv, sub i, actL (sub i)⟩) r).run fun q => pure (h5 q)))
            true = (2 : ℝ≥0∞)⁻¹ ^ (nMask * rSub) := by
      let hAct : Fin kGates → Fin nMask → ZMod 2 := fun i => h5 ⟨iv, sub i, actL (sub i)⟩
      let base : Fin nMask → Fin kGates → ZMod 2 := fun mask i =>
        hAct i mask + h5 ⟨iv, sub i, actL (sub i) + dSim + r⟩ mask
      have hperm :
          ((uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).map
            fun cmultSim mask i => cmultSim mask (sub i)) =
          uniformOfFintype (Fin nMask → Fin kGates → ZMod 2) := by
        change ((uniformOfFintype _).map
          (Equiv.piComm _ ∘ (fun f i => f (sub i)) ∘ Equiv.piComm _)) = _
        rw [← _root_.PMF.map_comp, ← _root_.PMF.map_comp,
          uniformOfFintype_map_equiv (Equiv.piComm _),
          uniformOfFintype_pi_map_comp_embedding (α := Fin nMask → ZMod 2) sub,
          uniformOfFintype_map_equiv (Equiv.piComm _)]
      exact crtPrefixTest_uniform_shift_prob sub Hsub hsurj
        (fun cmultSim => ⟨iv, actL, dSim, cmultSim⟩) (fun _ => hAct) (fun _ => h5) r
        (fun cmultSim mask i => cmultSim mask (sub i)) hperm base fun cmultSim mask i => by
          simp only [candidateLabel, actL, base, add_assoc]
    dsimp only [witnessKnowingUniformSimGame]
    dsimp only [actL] at hinner
    rw [PMF.bind_comm]
    simp only [PMF.bind_comm (uniformOfFintype (Fin nMask → Fin nMult → ZMod 2))]
    rw [PMF.bind_apply]
    simp_rw [PMF.bind_apply (uniformOfFintype (H5Query IV nMult lam → Fin nMask → ZMod 2)),
      hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsim_succR :
      (Game.succProbability
          (witnessKnowingUniformSimGame nMask sub Hsub iv L0 uPrefix r active) : ℝ) ≤
        (2 : ℝ)⁻¹ ^ (nMask * rSub) := by
    rw [Game.coe_succProbability]
    ennreal_to_real using hsim_val.le
  rw [Game.coe_advantage, hreal_succ, NNReal.coe_one]
  exact le_trans (by linarith) (le_abs_self _)

end UnlinkabilityBreaks

end Cslib.Crypto.AnonymousToken.CRTHazard
