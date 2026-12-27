/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.BinPuncture
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Pseudorandom
public import CslibFrontier.Crypto.Game.TwoStageControl
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.List.AllSome
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security for Programmable PRFs

Complements `CslibFrontier/Crypto/Computational/ProgrammablePRF/` with asymptotic recovery bridges
from `TwoStageControlWithin`, explicit error-regime bounds, and concrete necessity/sharpness
refutations (`[GhoshalZhouShiPeng2025]`, `[BonehShoup2023]`):

1. **Finite-control asymptotic recovery (`FunctionFamily.randomToRandom_of_controlWithin`,
   `ProgrammablePRF.functionalProgPrivateWith_of_controlWithin`,
   `ProgrammablePRF.functionalProgPrivate_of_controlWithin`,
   `ProgrammablePRF.xorFunctionalProgPrivate_of_controlWithin`):**
   Bridges `TwoStageControlWithin` bounds indexed by `TwoStageControlBudget` whose residual term
   is negligible along every polynomial budget schedule (`TwoStageControlBudget.IsPolynomial`) to
   `FunctionFamily.RandomToRandom`, `FunctionalProgPrivateWith`, `FunctionalProgPrivate`, and
   `XorFunctionalProgPrivate`.
2. **Concrete boundary for `ProgrammablePRF.parallel`
   (`failProbability_parallel_correctnessGame_zero`):**
   Gives the zero-output correctness boundary (complementing
   `failProbability_parallel_correctnessGame_le`).
3. **Concrete `< 1` regimes and boundary refutations (`GGM.binBallError_le_inv_two_pow`,
   `ProgrammablePRF.progFailAdversary`, `ProgrammablePRF.constHeadRtrAdv`,
   `ProgrammablePRF.firstBitConstQueryAdv`, `GGM.smallDomainEmptyBinAdv`,
   `GGM.not_smallDomainPRF_xorProgPrivate_of_tooFewBalls`):**
   Establishes explicit `< 1` inverse-power error regimes for `GGM.binBallError`, uniform polynomial
   `TwoStageControlWithin` and `Game.WithinQueries` refutations for `⊥`-failure (`= 1`),
   non-random-to-random function families (`2⁻¹`), and constant-eval PRFs (`2⁻¹`), and a
   strict-PPT empty-bin attack refuting `smallDomainPRF` XOR privacy whenever `ballBits n + 2 ≤
   binBits n`.

## Main definitions

* `Cslib.Crypto.ProgrammablePRF.progFailAdversary`: certified two-stage adversary witnessing
  `= 1` privacy failure when `prog` returns `none`.
* `Cslib.Crypto.ProgrammablePRF.constHeadRtrAdv`: certified two-stage adversary witnessing `2⁻¹`
  random-to-random failure when the first output bit is fixed.
* `Cslib.Crypto.ProgrammablePRF.firstBitConstQueryAdv`: `1`-query oracle distinguisher witnessing
  `2⁻¹` PRF failure when the first output bit is fixed.
* `Cslib.Crypto.GGM.smallDomainEmptyBinAdv`: strict-PPT empty-bin adversary witnessing privacy
  breakdown of `smallDomainPRF` when `ballBits n + 2 ≤ binBits n`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

public section

namespace Cslib.Crypto

open Probability BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Finite-control asymptotic recovery -/

namespace FunctionFamily

/-- Recover asymptotic `FunctionFamily.RandomToRandom` from `TwoStageControlWithin`
random-to-random bounds with error `δ n + ε n B` where `ε n (budget n)` is negligible along
every polynomial schedule `TwoStageControlBudget.IsPolynomial budget`. -/
theorem randomToRandom_of_controlWithin {Index : Type} (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (outLen : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (ε : ℕ → TwoStageControlBudget → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (F.randomToRandomRealGame outLen adversary n))
        (fun adversary n => ProbComp.eval (randomToRandomIdealGame outLen adversary n))
        (TwoStageControlWithin encUnit encIndex encBits encBool encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    F.RandomToRandom encIndex outLen δ := by
  intro σ encσ adversary hA
  obtain ⟨budget, hpoly, hw⟩ := twoStage_exists_polyControlSchedule hA
  exact ⟨fun n => ε n (budget n), hneg budget hpoly,
    fun n => hconc encσ n (budget n) adversary (hw n)⟩

end FunctionFamily

namespace ProgrammablePRF

/-- Recover `FunctionalProgPrivateWith` from `TwoStageControlWithin` privacy bounds `δ n + ε n B`
whose `ε` term is negligible along every polynomial `TwoStageControlBudget` schedule. -/
theorem functionalProgPrivateWith_of_controlWithin {MasterKey ProgKey Index : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) (sim : ℕ → ProbComp ProgKey)
    (δ : ℕ → ℝ≥0) (ε : ℕ → TwoStageControlBudget → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (P.progPrivRealGame F adversary n))
        (fun adversary n => ProbComp.eval (P.progPrivIdealGame sim adversary n))
        (TwoStageControlWithin encUnit (encProd encBits encIndex) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    P.FunctionalProgPrivateWith encProgKey encIndex F sim δ := by
  intro σ encσ adversary hA
  obtain ⟨budget, hpoly, hw⟩ := twoStage_exists_polyControlSchedule hA
  exact ⟨fun n => ε n (budget n), hneg budget hpoly,
    fun n => hconc encσ n (budget n) adversary (hw n)⟩

/-- Recover full `FunctionalProgPrivate` from `TwoStageControlWithin` privacy bounds together with
strict-PPT simulatability `IsPPTOn encUnary encProgKey sim`. -/
theorem functionalProgPrivate_of_controlWithin {MasterKey ProgKey Index : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) (sim : ℕ → ProbComp ProgKey)
    (hsim : IsPPTOn encUnary encProgKey sim) (δ : ℕ → ℝ≥0)
    (ε : ℕ → TwoStageControlBudget → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (P.progPrivRealGame F adversary n))
        (fun adversary n => ProbComp.eval (P.progPrivIdealGame sim adversary n))
        (TwoStageControlWithin encUnit (encProd encBits encIndex) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    P.FunctionalProgPrivate encProgKey encIndex F δ :=
  ⟨sim, hsim, functionalProgPrivateWith_of_controlWithin encProgKey P encIndex F sim δ ε hconc hneg⟩

/-- Recover `XorFunctionalProgPrivate` from `TwoStageControlWithin` privacy bounds for the XOR
family `xorFamily P.outLen` together with strict-PPT `sim`. -/
theorem xorFunctionalProgPrivate_of_controlWithin {MasterKey ProgKey : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (sim : ℕ → ProbComp ProgKey) (hsim : IsPPTOn encUnary encProgKey sim)
    (δ : ℕ → ℝ≥0) (ε : ℕ → TwoStageControlBudget → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen) adversary n))
        (fun adversary n => ProbComp.eval (P.progPrivIdealGame sim adversary n))
        (TwoStageControlWithin encUnit (encProd encBits encBits) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun n => ε n (budget n)) :
    P.XorFunctionalProgPrivate encProgKey δ :=
  functionalProgPrivate_of_controlWithin encProgKey P encBits (xorFamily P.outLen) sim hsim δ ε
    hconc hneg

/-! ### 2. Concrete zero-output boundary for `ProgrammablePRF.parallel` -/

/-- **Zero-output boundary for `parallel`:** when `outLen n = 0`, programming-correctness failure
is exact `0` regardless of `P`. -/
theorem failProbability_parallel_correctnessGame_zero {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    {n : ℕ} (h0 : outLen n = 0) {x : List Bool} :
    Game.failProbability (ProbComp.eval ((P.parallel outLen).correctnessGame n x [])) = 0 := by
  rw [← nonpos_iff_eq_zero, Game.failProbability_le_iff_apply_false_le]
  have hall : ([] : List (Option ProgKey)).allSome = some [] := List.allSome_map_some []
  simp [correctnessGame, parallel, h0, hall, BitString.listXor, pmf_norm, PMF.pure_apply]

end ProgrammablePRF

/-! ### 3. Concrete `< 1` regimes and boundary refutations -/

namespace GGM

/-- Explicit inverse-power `< 1` parameter regime for `binBallError`: whenever
`binBits n + 2 * k ≤ ballBits n`, the statistical privacy error
`√(2 ^ binBits n / 2 ^ ballBits n) / 2` is at most `(2 ^ (k + 1))⁻¹ < 1`. In particular,
`binBits n ≤ ballBits n` gives error `≤ 2⁻¹ < 1`. -/
theorem binBallError_le_inv_two_pow {binBits ballBits : ℕ → ℕ} {n k : ℕ}
    (hk : binBits n + 2 * k ≤ ballBits n) :
    binBallError binBits ballBits n ≤ ((2 : ℝ≥0) ^ (k + 1))⁻¹ := by
  rw [binBallError, div_le_iff₀ two_pos]
  have hmul : ((2 : ℝ≥0) ^ (k + 1))⁻¹ * 2 = ((2 : ℝ≥0) ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  rw [hmul, NNReal.sqrt_le_iff_le_sq, div_le_iff₀ (by positivity)]
  calc (2 : ℝ≥0) ^ binBits n
      ≤ (2 : ℝ≥0) ^ (binBits n + 2 * k) / (2 : ℝ≥0) ^ (2 * k) := by
          rw [pow_add, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (2 : ℝ≥0) ^ ballBits n / (2 : ℝ≥0) ^ (2 * k) := by
          gcongr
          norm_num
    _ = (((2 : ℝ≥0) ^ k)⁻¹) ^ 2 * (2 : ℝ≥0) ^ ballBits n := by
          rw [inv_pow, ← pow_mul, mul_comm k 2, div_eq_inv_mul]

end GGM

namespace ProgrammablePRF

/-! #### 3a. Concrete `⊥`-failure refutation (`= 1`) -/

/-- Uniform strict-PPT `TwoStage` adversary that chooses `(x₀ n, Δ₀ n)` and accepts iff the
received key is `none` (`⊥`). -/
@[expose] noncomputable def progFailAdversary {ProgKey : Type} (x₀ Δ₀ : ℕ → List Bool) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option ProgKey) Bool Unit :=
  fun n => ⟨fun _ => pure ((x₀ n, Δ₀ n), ()), fun _ sk => pure sk.isNone⟩

theorem isPPT_progFailAdversary {ProgKey : Type} (encProgKey : ProgKey ↪ List Bool)
    {x₀ Δ₀ : ℕ → List Bool} (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hΔ₀ : ComputableInPolyTime Δ₀ encUnary encBits) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encProgKey) encBool encUnit
      (progFailAdversary x₀ Δ₀) where
  choose := by realize_ppt [progFailAdversary]
  guess := by realize_ppt [progFailAdversary]

/-- **Exact `= 1` privacy break from `⊥` failure:** at any `(n, x₀ n, Δ₀ n)` where `P.prog`
outputs `none` with probability `1` on `xorFamily P.outLen` challenges, `progFailAdversary`
achieves advantage `1` against every simulator `sim`. -/
theorem advantage_progFailAdversary_eq_one {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (sim : ℕ → ProbComp ProgKey)
    (x₀ Δ₀ : ℕ → List Bool) (n : ℕ) (hvalid : P.valid n (x₀ n) = true)
    (hnone : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      ∀ v ∈ (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n) (P.eval n msk (x₀ n)))).support,
        ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none) :
    Game.advantage
      (ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen) (progFailAdversary x₀ Δ₀) n))
      (ProbComp.eval (P.progPrivIdealGame sim (progFailAdversary x₀ Δ₀) n)) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) (fun b hb => ?_)
  · supp_cases hb [progPrivRealGame, progFailAdversary, hvalid] with
      ⟨msk, hmsk, v, hv, sk, hsk, rfl⟩
    rw [hnone msk hmsk v hv, PMF.mem_support_pure_iff] at hsk
    simp [hsk]
  · supp_cases hb [progPrivIdealGame, progFailAdversary, hvalid] with ⟨_, _, rfl⟩
    rfl

/-- Uniform polynomial-schedule `TwoStageControlWithin` privacy refutation: for fixed poly-time
`(x₀, Δ₀)` there is one polynomial `TwoStageControlBudget` schedule `budget` that breaks any
concrete bound `ε` satisfying `ε n (budget n) < 1` at a `⊥`-failing point `(n, x₀ n, Δ₀ n)`. -/
theorem not_functionalProgPrivateWithin_of_prog_none {MasterKey ProgKey : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (sim : ℕ → ProbComp ProgKey) {x₀ Δ₀ : ℕ → List Bool}
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hΔ₀ : ComputableInPolyTime Δ₀ encUnary encBits) :
    ∃ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget ∧
      ∀ n, P.valid n (x₀ n) = true →
        (∀ msk ∈ (ProbComp.eval (P.gen n)).support,
          ∀ v ∈ (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n)
            (P.eval n msk (x₀ n)))).support,
            ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none) →
        ∀ {ε : ℕ → TwoStageControlBudget → ℝ≥0}, ε n (budget n) < 1 →
          ¬ Game.IndistinguishableWithin
            (fun adversary n => ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen) adversary n))
            (fun adversary n => ProbComp.eval (P.progPrivIdealGame sim adversary n))
            (TwoStageControlWithin encUnit (encProd encBits encBits) (encOption encProgKey)
              encBool encUnit) ε := by
  obtain ⟨budget, hpoly, hw⟩ :=
    twoStage_exists_polyControlSchedule (isPPT_progFailAdversary encProgKey hx₀ hΔ₀)
  refine ⟨budget, hpoly, fun n hvalid hnone ε hε hind => ?_⟩
  exact not_le_of_gt hε
    ((advantage_progFailAdversary_eq_one P sim x₀ Δ₀ n hvalid hnone).symm.trans_le
      (hind n (budget n) (progFailAdversary x₀ Δ₀) (hw n)))

/-! #### 3b. Concrete `TwoStageControlWithin` and `WithinQueries` refutations -/

private theorem map_beq_uniformBool (b : Bool) :
    ((PMF.uniformOfFintype Bool).bind fun c : Bool => PMF.pure (c == b)) =
      PMF.uniformOfFintype Bool := by
  change ((PMF.uniformOfFintype Bool).map fun c : Bool => c == b) = PMF.uniformOfFintype Bool
  cases b
  · exact Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm
  · have hid : (fun c : Bool => c == true) = id := by funext c; simp
    rw [hid, PMF.map_id]

/-- Certified `TwoStage` distinguisher for a fixed index sequence `i₀` testing `y.headD (!b) = b`.
-/
@[expose] def constHeadRtrAdv {Index : Type} (i₀ : ℕ → Index) (b : Bool) :
    ℕ → TwoStage Unit Index (List Bool) Bool Unit :=
  fun n => ⟨fun _ => pure (i₀ n, ()), fun _ y => pure (y.headD (!b) == b)⟩

theorem isPPT_constHeadRtrAdv {Index : Type} {encIndex : Index ↪ List Bool} {i₀ : ℕ → Index}
    (hi₀ : ComputableInPolyTime i₀ encUnary encIndex) (b : Bool) :
    TwoStage.IsPPT encUnit encIndex encBits encBool encUnit (constHeadRtrAdv i₀ b) where
  choose := by realize_ppt [constHeadRtrAdv]
  guess := by realize_ppt [constHeadRtrAdv]

/-- Whenever `F.apply n (i₀ n) u` always returns a word with first bit `b` on `outLen n`-bit
uniform inputs (`1 ≤ outLen n`), `constHeadRtrAdv i₀ b` achieves exact random-to-random advantage
`2⁻¹`, refuting any `TwoStageControlWithin` bound `< 2⁻¹`. -/
theorem advantage_constHeadRtrAdv_eq_half {Index : Type} {F : FunctionFamily Index}
    {outLen : ℕ → ℕ} {i₀ : ℕ → Index} {b : Bool} {n : ℕ} (hout : 1 ≤ outLen n)
    (hhead : ∀ u ∈ (BitString.uniformList (outLen n)).support,
      ∀ w ∈ (ProbComp.eval (F.apply n (i₀ n) u)).support, w.headD (!b) = b) :
    Game.advantage
      (ProbComp.eval (F.randomToRandomRealGame outLen (constHeadRtrAdv i₀ b) n))
      (ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen (constHeadRtrAdv i₀ b) n)) =
      2⁻¹ := by
  have hreal : ProbComp.eval (F.randomToRandomRealGame outLen (constHeadRtrAdv i₀ b) n) =
      PMF.pure true :=
    Game.succProbability_eq_one_iff.mp <| Game.succProbability_eq_one_of_support fun r hr => by
      supp_cases hr [FunctionFamily.randomToRandomRealGame, constHeadRtrAdv,
        BitString.eval_sampleList] with ⟨u, hu, w, hw, rfl⟩
      rw [hhead u hu w hw]
      simp
  have hsplit : BitString.uniformList (outLen n) =
      (PMF.uniformOfFintype Bool).bind fun c =>
        (BitString.uniformList (outLen n - 1)).map fun rest => c :: rest := by
    obtain ⟨m, hm⟩ : ∃ m, outLen n = m + 1 := ⟨outLen n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, BitString.uniformList_succ]
  have hideal : ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen
      (constHeadRtrAdv i₀ b) n) = PMF.uniformOfFintype Bool := by
    simp only [FunctionFamily.randomToRandomIdealGame, constHeadRtrAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    rw [hsplit]
    simp only [pmf_norm, Function.comp_def, List.headD_cons, PMF.bind_const]
    exact map_beq_uniformBool b
  rw [hreal, hideal, Game.advantage_pure_true_left]
  apply NNReal.eq
  rw [Game.coe_failProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

/-- Uniform polynomial-schedule `TwoStageControlWithin` refutation for any function family whose
member `i₀ n` has deterministic first output bit `b`: there is one polynomial
`TwoStageControlBudget` schedule `budget` that breaks any bound `ε` with `ε n (budget n) < 2⁻¹`.
-/
theorem not_randomToRandomWithin_of_constHead {Index : Type} {encIndex : Index ↪ List Bool}
    (F : FunctionFamily Index) (outLen : ℕ → ℕ) {i₀ : ℕ → Index}
    (hi₀ : ComputableInPolyTime i₀ encUnary encIndex) (b : Bool) :
    ∃ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget ∧
      ∀ n, 1 ≤ outLen n →
        (∀ u ∈ (BitString.uniformList (outLen n)).support,
          ∀ w ∈ (ProbComp.eval (F.apply n (i₀ n) u)).support, w.headD (!b) = b) →
        ∀ {ε : ℕ → TwoStageControlBudget → ℝ≥0}, ε n (budget n) < 2⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun adversary n => ProbComp.eval (F.randomToRandomRealGame outLen adversary n))
            (fun adversary n => ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen
              adversary n))
            (TwoStageControlWithin encUnit encIndex encBits encBool encUnit) ε := by
  obtain ⟨budget, hpoly, hw⟩ := twoStage_exists_polyControlSchedule (isPPT_constHeadRtrAdv hi₀ b)
  refine ⟨budget, hpoly, fun n hout hhead ε hε hind => ?_⟩
  exact not_le_of_gt hε
    ((advantage_constHeadRtrAdv_eq_half hout hhead).symm.trans_le
      (hind n (budget n) (constHeadRtrAdv i₀ b) (hw n)))

/-- Minimal `1`-query `OracleDistinguisher` querying `x₀ n` and checking whether its first bit
equals `b`. -/
@[expose] noncomputable def firstBitConstQueryAdv (x₀ : ℕ → List Bool) (b : Bool) :
    OracleDistinguisher :=
  fun n _ => do
    let reply ← List.take 1 <$> ProbOracleComp.query ((), x₀ n)
    return (reply.headD (!b) == b)

theorem isQueryBounded_firstBitConstQueryAdv (x₀ : ℕ → List Bool) (b : Bool) (n : ℕ) :
    (firstBitConstQueryAdv x₀ b n []).IsQueryBounded 1 := by
  unfold firstBitConstQueryAdv
  exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0)

/-- Concrete `1`-query PRF break: if `P.eval n msk (x₀ n)` has fixed first bit `b` at valid
point `x₀ n`, then `firstBitConstQueryAdv x₀ b` achieves advantage `2⁻¹`, refuting any
`Game.WithinQueries` bound `< 2⁻¹` at `q ≥ 1`. -/
theorem advantage_firstBitConstQueryAdv_eq_half {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (x₀ : ℕ → List Bool) (b : Bool) (n : ℕ)
    (hvalid : P.valid n (x₀ n) = true)
    (hhead : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      (P.eval n msk (x₀ n)).headD (!b) = b) :
    Game.advantage (ProbComp.eval (P.prfRealGame (firstBitConstQueryAdv x₀ b) n))
      (ProbComp.eval (prfIdealGameOn P.valid P.outLen (firstBitConstQueryAdv x₀ b) n)) = 2⁻¹ := by
  obtain ⟨msk₀, hmsk₀⟩ := (ProbComp.eval (P.gen n)).support_nonempty
  have hlen₀ := P.eval_length n msk₀ hmsk₀ (x₀ n) hvalid
  have hout : 1 ≤ P.outLen n := by
    by_contra h0
    have hz : P.outLen n = 0 := by omega
    have hnil : P.eval n msk₀ (x₀ n) = [] := List.eq_nil_of_length_eq_zero (hlen₀.trans hz)
    have hh := hhead msk₀ hmsk₀
    rw [hnil, List.headD_nil] at hh
    cases b <;> simp at hh
  have hreal : ProbComp.eval (P.prfRealGame (firstBitConstQueryAdv x₀ b) n) = PMF.pure true :=
    Game.succProbability_eq_one_iff.mp <| Game.succProbability_eq_one_of_support fun r hr => by
      supp_cases hr [prfRealGame, firstBitConstQueryAdv, ProbOracleComp.run_bind,
        ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, hvalid] with
        ⟨msk, hmsk, _, rfl, rfl⟩
      have hlen := P.eval_length n msk hmsk (x₀ n) hvalid
      have h' := hhead msk hmsk
      cases h : P.eval n msk (x₀ n) with
      | nil =>
        simp only [h, List.length_nil] at hlen
        omega
      | cons a rest =>
        simp only [h, List.headD_cons] at h'
        simp [h']
  have hideal : ProbComp.eval (prfIdealGameOn P.valid P.outLen (firstBitConstQueryAdv x₀ b) n) =
      PMF.uniformOfFintype Bool := by
    obtain ⟨m, hm⟩ : ∃ m, P.outLen n = m + 1 := ⟨P.outLen n - 1, by omega⟩
    rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    simp only [firstBitConstQueryAdv, cachedRandomFunctionOracle, hvalid, hm,
      eval_cachedSamplerOracle, cachedDistOracle, memoize, List.lookup_nil, ↓reduceIte,
      BitString.eval_sampleList, BitString.uniformList_succ m, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      Prod.map_apply, id_eq, Function.comp_def, List.take_succ_cons, List.take_zero,
      List.headD_cons, pmf_norm, PMF.bind_const]
    exact map_beq_uniformBool b
  rw [hreal, hideal, Game.advantage_pure_true_left]
  apply NNReal.eq
  rw [Game.coe_failProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

theorem not_pseudorandomWithin_queries_of_constEval {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (x₀ : ℕ → List Bool) (b : Bool) (n q : ℕ)
    (hq : 1 ≤ q) (hvalid : P.valid n (x₀ n) = true)
    (hhead : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      (P.eval n msk (x₀ n)).headD (!b) = b)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε n q < 2⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (P.prfRealGame adversary n))
        (fun adversary n => ProbComp.eval (prfIdealGameOn P.valid P.outLen adversary n))
        (Game.WithinQueries (Query := Unit × List Bool) (α := Bool) (spec := fun _ => List Bool))
        ε := by
  intro hind
  have hqb : (firstBitConstQueryAdv x₀ b n []).IsQueryBounded q :=
    (isQueryBounded_firstBitConstQueryAdv x₀ b n).mono hq
  exact not_le_of_gt hε
    ((advantage_firstBitConstQueryAdv_eq_half P x₀ b n hvalid hhead).symm.trans_le
      (hind n q (firstBitConstQueryAdv x₀ b) hqb))

end ProgrammablePRF

/-! #### 3c. Strict-PPT empty-bin necessity attack on `smallDomainPRF` (`m > n / 4`) -/

namespace GGM

/-- Uniform strict-PPT empty-bin adversary against `smallDomainPRF`: draws a random `binBits n`-bit
point `x`, requests programming to `Eval(x) ⊕ [true]` (so `smallDomainProg` punctures in bin `x`
rather than the special bin), and accepts iff programming returns `none` (`⊥`). -/
@[expose] noncomputable def smallDomainEmptyBinAdv (binBits : ℕ → ℕ) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool Unit :=
  fun n =>
    { choose := fun _ => do
        let x ← BitString.sampleList (binBits n)
        pure ((x, [true]), ())
      guess := fun _ sk => pure sk.isNone }

/-- `smallDomainEmptyBinAdv binBits` is uniform strict PPT whenever `binBits` is computable in
polynomial time in unary. -/
theorem isPPT_smallDomainEmptyBinAdv {binBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encSmallDomainProgKey) encBool
      encUnit (smallDomainEmptyBinAdv binBits) where
  choose := by
    have _ := hbinBits.polynomiallyBounded
    realize_ppt [smallDomainEmptyBinAdv]
  guess := by realize_ppt [smallDomainEmptyBinAdv]

private theorem card_good_emptyBins_ge (binBits ballBits : ℕ) (occupied : Finset ℕ)
    (hocc : occupied.card ≤ 2 ^ ballBits) :
    2 ^ binBits - 1 - 2 ^ ballBits ≤
      (Finset.univ.filter fun t : Fin (2 ^ binBits) =>
        t.val ≠ specialBin binBits ∧ t.val ∉ occupied).card := by
  let s1 := Finset.univ.filter fun t : Fin (2 ^ binBits) => t.val = specialBin binBits
  let s2 := Finset.univ.filter fun t : Fin (2 ^ binBits) => t.val ∈ occupied
  let good := Finset.univ.filter fun t : Fin (2 ^ binBits) =>
    t.val ≠ specialBin binBits ∧ t.val ∉ occupied
  have hs1 : s1.card ≤ 1 := Finset.card_le_one.mpr fun _ a _ b =>
    Fin.ext ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)
  have hs2 : s2.card ≤ occupied.card := Finset.card_le_card_of_injOn Fin.val
    (fun _ ht => (Finset.mem_filter.mp ht).2) fun _ _ _ _ h => Fin.ext h
  have hcov : Finset.univ ⊆ good ∪ s1 ∪ s2 := fun t _ => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, good, s1, s2]
    tauto
  change 2 ^ binBits - 1 - 2 ^ ballBits ≤ good.card
  finset_card [good, s1, s2]

private theorem emptyBin_inner_ge
    (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)
    (n : ℕ) (msk : SmallDomainKey) :
    (((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n : ℝ≥0∞) ≤
      ((BitString.uniformList (binBits n)).bind fun x =>
        if (x.length == binBits n && x != List.replicate (binBits n) true) = true then
          (ProbComp.eval (smallDomainProg generator binBits ballBits n msk x
            (BitString.listXor 1
              [smallDomainEval generator binBits ballBits n msk x, [true]]))).bind
            fun sk => PMF.pure sk.isNone
        else PMF.pure false) true := by
  rw [uniformList_eq_map_binaryWord, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  let occ : Finset ℕ := ((allWords (ballBits n)).map fun b =>
    shiftBin (binBits n) (leafBin (binBits n) (eval generator msk.puncturable (padTo n b)))
      msk.offset).toFinset
  let good : Finset (Fin (2 ^ binBits n)) :=
    Finset.univ.filter fun t => t.val ≠ specialBin (binBits n) ∧ t.val ∉ occ
  have hgood := card_good_emptyBins_ge (binBits n) (ballBits n) occ
    ((List.toFinset_card_le _).trans (by simp [allWords]))
  calc (((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n : ℝ≥0∞)
      = (2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) * ((2 ^ binBits n : ℕ) : ℝ≥0∞)⁻¹ := by
          simp only [ENNReal.coe_natCast, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ good.card * ((2 ^ binBits n : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ = ∑ _ ∈ good, ((2 ^ binBits n : ℕ) : ℝ≥0∞)⁻¹ := by rw [← nsmul_eq_mul, Finset.sum_const]
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun t ht => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => by simp)
      dsimp only [Function.comp_apply]
      set w := BitString.binaryWord (binBits n) t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at ht
      have hne : w ≠ List.replicate (binBits n) true := fun h => ht.1 <| by
        have hv := congrArg BitString.binaryValue h
        rw [BitString.binaryValue_binaryWord] at hv
        have hspec := BitString.binaryValue_replicate_true (binBits n)
        unfold specialBin
        omega
      have hv : (w.length == binBits n && w != List.replicate (binBits n) true) = true := by
        simp [w, BitString.length_binaryWord t.isLt, hne]
      have hxor : BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk w,
          [true]] ≠ smallDomainEval generator binBits ballBits n msk w := by
        simp [smallDomainEval, BitString.listXor]
      have hempty : ballsInBin generator binBits ballBits n msk.puncturable msk.offset
          (BitString.binaryValue w) = [] := by
        rw [BitString.binaryValue_binaryWord, List.eq_nil_iff_forall_not_mem]
        refine fun b hb => ht.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, ?_⟩))
        simpa only [ballsInBin, List.mem_filter, decide_eq_true_eq] using hb
      simp only [hv, ↓reduceIte, smallDomainProg, hxor, punctureInBin, hempty, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, Option.map_none, Option.isNone_none, PMF.pure_apply,
        mul_one, PMF.uniformOfFintype_apply, Fintype.card_fin, le_refl]

/-- Exact pigeonhole lower bound for `smallDomainEmptyBinAdv`: at any `n`, the real privacy game
outputs `true` with probability at least `((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) /
2 ^ binBits n`, refuting every simulator `sim` when `ballBits n + 2 ≤ binBits n`. -/
theorem advantage_smallDomainEmptyBinAdv_ge
    (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)
    (sim : ℕ → ProbComp SmallDomainProgKey) (n : ℕ) :
    ((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n ≤
      Game.advantage
        (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivRealGame
          (xorFamily (smallDomainPRF generator binBits ballBits).outLen)
          (smallDomainEmptyBinAdv binBits) n))
        (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame sim
          (smallDomainEmptyBinAdv binBits) n)) := by
  let P := smallDomainPRF generator binBits ballBits
  have hideal : ProbComp.eval (P.progPrivIdealGame sim (smallDomainEmptyBinAdv binBits) n) =
      PMF.pure false :=
    Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
      supp_cases hb [ProgrammablePRF.progPrivIdealGame, smallDomainEmptyBinAdv,
        apply_ite ProbComp.eval] with ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> rfl
  rw [hideal, Game.advantage_pure_false,
    ← NNReal.coe_le_coe, Game.coe_succProbability]
  simp only [ProgrammablePRF.progPrivRealGame, smallDomainEmptyBinAdv, xorFamily,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  refine (ENNReal.toNNReal_le_toNNReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _)).2 ?_
  suffices h : ((((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n : ℝ≥0) :
      ℝ≥0∞) ≤
      ((ProbComp.eval (P.gen n)).bind fun msk => (BitString.uniformList (binBits n)).bind fun a =>
        if (a.length == binBits n && a != List.replicate (binBits n) true) = true then
          (ProbComp.eval (smallDomainProg generator binBits ballBits n msk a
            (BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk a,
              [true]]))).bind fun sk => PMF.pure sk.isNone
        else PMF.pure false) true by
    refine h.trans_eq (DFunLike.congr_fun ((PMF.bind_comm _ _ _).trans
      (congrArg (BitString.uniformList (binBits n)).bind (funext fun a => by
        by_cases hv : (a.length == binBits n && a != List.replicate (binBits n) true) = true
        · simp only [P, smallDomainPRF, hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.pure_bind]
        · simp only [P, smallDomainPRF, hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.bind_const]))) true)
  rw [PMF.bind_apply]
  refine le_trans ?_ (tsum_le_tsum fun msk => mul_le_mul_of_nonneg_left
    (emptyBin_inner_ge generator binBits ballBits n msk) zero_le)
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.coe_div (by positivity)]
  norm_cast

private theorem half_le_emptyBin_ratio {binBits ballBits : ℕ} (hle : ballBits + 2 ≤ binBits) :
    (2⁻¹ : ℝ≥0) ≤ ((2 ^ binBits - 1 - 2 ^ ballBits : ℕ) : ℝ≥0) / 2 ^ binBits := by
  have hmul : 4 * 2 ^ ballBits ≤ 2 ^ binBits := by
    calc 4 * 2 ^ ballBits = 2 ^ (ballBits + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ binBits := Nat.pow_le_pow_right two_pos hle
  have hpos : 1 ≤ 2 ^ ballBits := Nat.one_le_two_pow
  have hcount : 2 ^ binBits ≤ 2 * (2 ^ binBits - 1 - 2 ^ ballBits) := by omega
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by simpa [mul_comm] using hcount :
    1 * 2 ^ binBits ≤ (2 ^ binBits - 1 - 2 ^ ballBits) * 2)

/-- Uniform polynomial-schedule `TwoStageControlWithin` privacy refutation for `smallDomainPRF`:
there is one polynomial `TwoStageControlBudget` schedule `budget` that breaks any bound `ε` with
`ε n (budget n) < 2⁻¹` whenever `ballBits n + 2 ≤ binBits n`. -/
theorem not_smallDomainPRF_xorProgPrivateWithWithin_of_tooFewBalls
    (generator : List Bool → List Bool) {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (sim : ℕ → ProbComp SmallDomainProgKey) :
    ∃ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget ∧
      ∀ n, ballBits n + 2 ≤ binBits n →
        ∀ {ε : ℕ → TwoStageControlBudget → ℝ≥0}, ε n (budget n) < 2⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun adversary n => ProbComp.eval
              ((smallDomainPRF generator binBits ballBits).progPrivRealGame
                (xorFamily (smallDomainPRF generator binBits ballBits).outLen) adversary n))
            (fun adversary n => ProbComp.eval
              ((smallDomainPRF generator binBits ballBits).progPrivIdealGame sim adversary n))
            (TwoStageControlWithin encUnit (encProd encBits encBits)
              (encOption encSmallDomainProgKey) encBool encUnit) ε := by
  obtain ⟨budget, hpoly, hw⟩ :=
    twoStage_exists_polyControlSchedule (isPPT_smallDomainEmptyBinAdv hbinBits)
  refine ⟨budget, hpoly, fun n hle ε hε hind => ?_⟩
  have hadv := (half_le_emptyBin_ratio hle).trans
    (advantage_smallDomainEmptyBinAdv_ge generator binBits ballBits sim n)
  exact not_le_of_gt hε (hadv.trans (hind n (budget n) (smallDomainEmptyBinAdv binBits) (hw n)))

/-- **Necessity of `m > n / 4` (`ballBits n + 2 > binBits n`) for asymptotic `smallDomainPRF`
privacy:** whenever `ballBits n + 2 ≤ binBits n` and `δ n + c ≤ 2⁻¹` hold infinitely often for
some positive margin `c > 0`, `smallDomainPRF` cannot satisfy `XorFunctionalProgPrivate` with error
`δ`. -/
theorem not_smallDomainPRF_xorProgPrivate_of_tooFewBalls
    (generator : List Bool → List Bool) {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    {δ : ℕ → ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∃ᶠ n in Filter.atTop, ballBits n + 2 ≤ binBits n ∧ δ n + c ≤ 2⁻¹) :
    ¬ (smallDomainPRF generator binBits ballBits).XorFunctionalProgPrivate
        encSmallDomainProgKey δ := by
  rintro ⟨sim, _, hpriv⟩
  obtain ⟨ν, hν, hle⟩ := hpriv encUnit (smallDomainEmptyBinAdv binBits)
    (isPPT_smallDomainEmptyBinAdv hbinBits)
  have hfreq : ∃ᶠ n in Filter.atTop, c ≤ ν n := by
    refine hreg.mono fun n ⟨hle_bits, hδ⟩ => ?_
    have hadv := (half_le_emptyBin_ratio hle_bits).trans
      (advantage_smallDomainEmptyBinAdv_ge generator binBits ballBits sim n)
    have hbound := hadv.trans (hle n)
    have hsum : δ n + c ≤ δ n + ν n := hδ.trans hbound
    exact le_of_add_le_add_left hsum
  obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 c hc
  obtain ⟨n, hcn, hnm⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop m)).exists
  have hlt := hm n hnm
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge hcn hlt

end GGM

end Cslib.Crypto
