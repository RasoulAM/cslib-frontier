/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Bounds
public import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Salted vs. Unsalted `AI-ROM` Separation for Linkable Ring Signatures

This module shows unconditionally that salting prevents whole-table preprocessing attacks against
zero-query adversaries for rings of size `1`.

* For rings of size `1` with an injective challenge decoder, every zero-query online adversary has
  salt-fresh forging probability at most `1 / |R|` (`saltFreshSearchBound_saltedLrsForge_zero`);
  the challenge query of verification is a fresh uniform coordinate.
* Without salt (`Salt = Unit`), a zero-query preprocessing adversary that stores the entire oracle
  in its advice via `Cslib.BitString.fintypeEncodingOfCardLe` and recovers secret keys through a
  discrete-logarithm map `dlog` signs honestly and forges with probability exactly `1`
  (`succProbability_unsaltedLrsTableAdversary_eq_one`).
* Over the toy parameters `K = G = R = Tg = ZMod 5` with generator `1`, advice `S = 1500` bits,
  and no signing queries, the unsalted forging probability is `1`, while with
  `Salt = BitString 20` every zero-query adversary forges with probability below `1 / 2`
  (`salted_vs_unsalted_lrs_separation`).
* Closed `private example` witnesses discharge the zero-query forging premise via
  `saltFreshSearchBound_saltedLrsForge_zero` and exhibit a concrete two-member-ring anonymity
  adversary whose salt-fresh advantage is provably `0`.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedLrsTableAdversary`: zero-query whole-oracle-table forger.
* `Cslib.Crypto.AIROM.toyLrsSpec`: toy parameters over `ZMod 5`.

## Main results

* `Cslib.Crypto.AIROM.saltFreshSearchBound_saltedLrsForge_zero`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedLrsTableAdversary_eq_one`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_lrs_separation`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Zero-Query Salt-Fresh Forging Bound -/

section SaltFreshZero

variable {Salt K G R Tg M State : Type}
  [Ring K] [AddCommGroup G] [Module K G] [DecidableEq K] [Fintype K] [Nonempty K]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Tg] [DecidableEq Tg]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]

omit [Fintype K] [Nonempty K] [Nonempty Salt] in
/-- The forgery check for ring size `1` at a salt-fresh oracle accepts with probability at most
`1 / |R|` when the challenge decoder is injective. -/
private theorem cylinderAcc_saltedLrsForgeCheck_le [DecidableEq R] {P : ℕ}
    (spec : SaltedLRSSpec K G R Tg)
    (hsc : Function.Injective spec.toSc)
    (O : BitFixingOracle (SaltedLRSDomain Salt Tg M G 1) R P) {a : Salt}
    (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (z : SaltedLRSDomain Salt Tg M G 1 → R)
    (ring : Fin 1 → G) (log : List M) (m : M) (σ : SaltedLRSSig K G 1) :
    cylinderAcc O.toPMF ∅ z (saltedLrsForgeCheck spec a ring log m σ) ≤
      1 / (Fintype.card R : ℝ) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  let q₁ : SaltedLRSDomain Salt Tg M G 1 := (a, .inl (spec.tagImg (ring 0)))
  let q₂ (v : R) : SaltedLRSDomain Salt Tg M G 1 :=
    (a, .inr (ring, σ.keyImage, m, σ.resp 0 • spec.g + σ.c0 • ring 0,
      σ.resp 0 • spec.toPt v + σ.c0 • σ.keyImage))
  let hit (w : R) : Prop := (decide (spec.toSc w = σ.c0) && decide (m ∉ log)) = true
  have hprog : saltedLrsForgeCheck spec a ring log m σ =
      ProbOracleComp.query q₁ >>= fun v => ProbOracleComp.query (q₂ v) >>= fun w =>
        @ite _ (hit w) (Classical.propDecidable _) (pure true) ((fun _ => pure false) w) := by
    simp only [saltedLrsForgeCheck, saltedLrsVerifyComp, saltedLrsWalkComp, bind_assoc,
      pure_bind, hit]
    refine congrArg _ (funext fun v => congrArg _ (funext fun w => ?_))
    split_ifs with h
    · rw [h]
    · rw [Bool.not_eq_true] at h
      rw [h]
  have hJ : Disjoint (insert q₁ (∅ : Finset (SaltedLRSDomain Salt Tg M G 1))) O.fixed :=
    Finset.disjoint_insert_left.mpr ⟨fun h => ha _ h rfl, Finset.disjoint_empty_left _⟩
  have hqJ (v : R) : q₂ v ∉ insert q₁ (∅ : Finset (SaltedLRSDomain Salt Tg M G 1)) := by
    rw [Finset.mem_insert, or_iff_left (Finset.notMem_empty (q₂ v))]
    exact fun h => Sum.inr_ne_inl (congrArg Prod.snd h)
  have huniq (w₁ w₂ : R) (h₁ : hit w₁) (h₂ : hit w₂) : w₁ = w₂ := by
    simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    exact hsc (h₁.1.trans h₂.1.symm)
  have hstep (v : R) : cylinderAcc O.toPMF (insert q₁ (∅ : Finset (SaltedLRSDomain Salt Tg M G 1)))
      (Function.update z q₁ v) (OracleComp.query (Sum.inr (q₂ v)) >>= fun w =>
        @ite _ (hit w) (Classical.propDecidable _) (pure true) ((fun _ => pure false) w)) ≤
      (((0 + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^
        (insert q₁ (∅ : Finset (SaltedLRSDomain Salt Tg M G 1))).card) := by
    refine cylinderAcc_query_inr_hit_le O hJ (fun h => ha _ h rfl) (hqJ v) hit huniq _ ?_
    intro _ _
    rw [cylinderAcc_pure_false, Nat.cast_zero, zero_div, zero_mul]
  rw [hprog]
  change cylinderAcc O.toPMF ∅ z (OracleComp.query (Sum.inr q₁) >>= _) ≤ _
  rw [cylinderAcc_split_coord _ z (Finset.notMem_empty q₁)]
  refine (Finset.sum_le_sum fun v _ => hstep v).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, insert_empty_eq,
    Finset.card_singleton, zero_add, Nat.cast_one, pow_one]
  field_simp

omit [Nonempty Salt] in
/-- **Zero-query salt-fresh forging bound.** For ring size `1`, an injective challenge decoder,
and any signing budget `0`, every zero-query online adversary forges against every salt-fresh
bit-fixing oracle with probability at most `1 / |R|`. -/
public theorem saltFreshSearchBound_saltedLrsForge_zero {P : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (hsc : Function.Injective spec.toSc) (keyGen : ProbComp (Fin 1 → K))
    {B : SaltedLRSOnline Salt Tg M K G R State 1} (hB : ∀ c, (B c).IsQueryBounded 0) :
    SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen 0 B) (1 / (Fintype.card R : ℝ)) :=
  fun O a ha => by
    classical
    let z : SaltedLRSDomain Salt Tg M G 1 → R := fun _ => Classical.arbitrary R
    rw [← cylinderAcc_empty O.toPMF z]
    refine cylinderAcc_bind_le_of_zero _ _ z (IsQueryBounded.sample keyGen) _ fun sk => ?_
    simp only [saltedLrsForgeLoop]
    refine cylinderAcc_bind_le_of_zero _ _ z (hB _) _ fun act => ?_
    cases act with
    | forge m σ => exact cylinderAcc_saltedLrsForgeCheck_le spec hsc O ha z _ [] m σ
    | sign _ _ _ =>
      rw [cylinderAcc_pure_false]
      positivity

end SaltFreshZero

/-! ### Unsalted Whole-Table Forger -/

section Unsalted

variable {K G R Tg M State : Type} {n : ℕ} [NeZero n]
  [Ring K] [AddCommGroup G] [Module K G] [DecidableEq K] [Fintype K] [Nonempty K]
  [Fintype Tg] [DecidableEq Tg] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
  [Fintype R] [Nonempty R]

/-- Zero-query unsalted forger: the advice stores the whole oracle `H` via
`Cslib.BitString.fintypeEncodingOfCardLe`; the online stage decodes `H`, recovers the secret key
of ring position `0` through `dlog`, and signs `m0` honestly. -/
@[expose] public noncomputable def unsaltedLrsTableAdversary (spec : SaltedLRSSpec K G R Tg)
    (dlog : G → K) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (SaltedLRSDomain Unit Tg M G n → R) ≤ 2 ^ S) :
    SaltedLRSForgeAdversary Unit Tg M K G R State n S where
  preprocess H := BitString.fintypeEncodingOfCardLe _ hS H
  online σ := fun (a, ring, _) => pure (.forge m₀ (saltedLrsSign spec
    (Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ) a ring m₀ 0 (dlog (ring 0)) 0 0))

omit [DecidableEq K] [Fintype K] [Nonempty K] in
/-- The whole-table forger makes no oracle query. -/
public theorem isQueryBounded_unsaltedLrsTableAdversary (spec : SaltedLRSSpec K G R Tg)
    (dlog : G → K) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (SaltedLRSDomain Unit Tg M G n → R) ≤ 2 ^ S) :
    (unsaltedLrsTableAdversary (State := State) spec dlog m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted forgery.** If `dlog` inverts `sk -> sk * g`, the whole-table forger wins the
unsalted unforgeability game with probability exactly `1`, for every key generator. -/
public theorem succProbability_unsaltedLrsTableAdversary_eq_one (spec : SaltedLRSSpec K G R Tg)
    {dlog : G → K} (hdlog : ∀ sk : K, dlog (sk • spec.g) = sk) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (SaltedLRSDomain Unit Tg M G n → R) ≤ 2 ^ S)
    (keyGen : ProbComp (Fin n → K)) :
    Game.succProbability (saltedLrsForgeGame spec keyGen 0
      (unsaltedLrsTableAdversary (State := State) spec dlog m₀ hS)) = 1 := by
  have hwin (H : SaltedLRSDomain Unit Tg M G n → R) (sk : Fin n → K) :
      saltedLrsVerify spec H () (fun j => sk j • spec.g) m₀
        (saltedLrsSign spec H () (fun j => sk j • spec.g) m₀ 0 (dlog (sk 0 • spec.g)) 0 0) =
        true :=
    saltedLrsVerify_sign spec H () _ m₀ 0 (by rw [hdlog]) 0 0
  have hrun (H : SaltedLRSDomain Unit Tg M G n → R) :
      ProbComp.eval ((saltedLrsForgeExperiment spec keyGen 0
        ((unsaltedLrsTableAdversary (State := State) spec dlog m₀ hS).online
          (BitString.fintypeEncodingOfCardLe _ hS H))).run fun x => pure (H x)) =
        PMF.pure true := by
    simp only [saltedLrsForgeExperiment, saltedLrsForgeBody, saltedLrsForgeLoop,
      saltedLrsForgeCheck, unsaltedLrsTableAdversary, run_bind, run_sample, run_pure, pure_bind,
      run_saltedLrsVerifyComp,
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe _ hS).injective H, hwin,
      List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_self, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const]
  rw [saltedLrsForgeGame, airomGame]
  simp only [unsaltedLrsTableAdversary] at hrun ⊢
  simp only [hrun, PMF.bind_const, Game.succProbability, PMF.pure_apply, ↓reduceIte]
  rfl

end Unsalted

/-! ### Concrete Separation Witness -/

/-- Toy parameters over `ZMod 5`: generator `1`, identity decoders and tag encoding. -/
@[expose] public def toyLrsSpec : SaltedLRSSpec (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
  ⟨1, id, id, id⟩

/-- **Salted vs. unsalted separation.** Over `toyLrsSpec` with uniform keys, advice `S = 1500`,
ring size `1`, and no signing queries: the zero-query whole-table forger wins the unsalted game
with probability exactly `1`, while with `Salt = BitString 20` every zero-query `AI-ROM` adversary
forges with probability below `1 / 2`. -/
public theorem salted_vs_unsalted_lrs_separation :
    (∃ hS : Fintype.card (SaltedLRSDomain Unit (ZMod 5) Unit (ZMod 5) 1 → ZMod 5) ≤ 2 ^ 1500,
      Game.succProbability (saltedLrsForgeGame toyLrsSpec ($ᵗ (Fin 1 → ZMod 5)) 0
        (unsaltedLrsTableAdversary (State := Unit) toyLrsSpec id () hS)) = 1) ∧
    ∀ {State : Type} (A : SaltedLRSForgeAdversary (BitString 20) (ZMod 5) Unit (ZMod 5) (ZMod 5)
        (ZMod 5) State 1 1500),
      A.IsQueryBounded 0 →
        (Game.succProbability (saltedLrsForgeGame toyLrsSpec ($ᵗ (Fin 1 → ZMod 5)) 0 A) : ℝ) <
          1 / 2 := by
  have hS : Fintype.card (SaltedLRSDomain Unit (ZMod 5) Unit (ZMod 5) 1 → ZMod 5) ≤ 2 ^ 1500 := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit,
      ZMod.card, Fintype.card_fin, pow_one, one_mul]
    rw [show 5 + 5 * (5 * (5 * 5)) = 3 * 210 from rfl, show 1500 = 7 * 210 + 30 from rfl,
      pow_mul, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left (by norm_num) 210).trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨⟨hS, succProbability_unsaltedLrsTableAdversary_eq_one toyLrsSpec
    (fun sk => by simp [toyLrsSpec]) () hS _⟩, fun A hA => ?_⟩
  have hb := airom_saltedLrsForge_le_two_of_saltFresh_le (P := 3008) toyLrsSpec
    ($ᵗ (Fin 1 → ZMod 5)) A hA (slack := 4) (by norm_num) (by norm_num) fun σ =>
      saltFreshSearchBound_saltedLrsForge_zero toyLrsSpec Function.injective_id _
        (hA.online_bounded σ)
  rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at hb
  simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  refine hb.trans_lt ?_
  norm_num

/-! ### Closed Non-Vacuity Witnesses -/

/-- Closed zero-query forging witness with all premises discharged via
`saltFreshSearchBound_saltedLrsForge_zero`. -/
private example :
    let A : SaltedLRSForgeAdversary (BitString 20) (ZMod 5) Unit (ZMod 5) (ZMod 5) (ZMod 5) Unit 1
        1500 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () ⟨0, 0, 0⟩) }
    A.IsQueryBounded 0 ∧
      (Game.succProbability (saltedLrsForgeGame toyLrsSpec ($ᵗ (Fin 1 → ZMod 5)) 0 A) : ℝ) <
        1 / 2 := by
  intro A
  have hA : A.IsQueryBounded 0 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0
  refine ⟨hA, ?_⟩
  have hb := airom_saltedLrsForge_le_two_of_saltFresh_le (P := 3008) toyLrsSpec
    ($ᵗ (Fin 1 → ZMod 5)) A hA (slack := 4) (by norm_num) (by norm_num) fun σ =>
      saltFreshSearchBound_saltedLrsForge_zero toyLrsSpec Function.injective_id _
        (hA.online_bounded σ)
  rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at hb
  simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  exact hb.trans_lt (by norm_num)

/-- Closed trivial-adversary anonymity witness on a two-member ring whose salt-fresh advantage is
provably `0`, discharging `SaltFreshDistBound` without assumption. -/
private example :
    let A : SaltedLRSAnonAdversary (BitString 20) (ZMod 5) Unit (ZMod 5) (ZMod 5) (ZMod 5) Unit 2
        8 :=
      { preprocess := fun _ _ => false
        online := fun _ (_, _, st) =>
          match st with
          | none => pure (.challenge () 0 1 ())
          | some _ => pure (.guess true) }
    A.IsQueryBounded 0 ∧
      (∀ σ : BitString 8, SaltFreshDistBound 16384
        (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) false (A.online σ))
        (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) true (A.online σ)) 0) ∧
      (Game.advantage (saltedLrsAnonGame toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) false A)
        (saltedLrsAnonGame toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) true A) : ℝ) < 1 / 16 := by
  intro A
  have hA : A.IsQueryBounded 0 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      rcases c with ⟨_, _, st⟩
      cases st <;> exact OracleComp.IsCostBounded.pure _ 0
  have hbody (σ : BitString 8) (b : Bool)
      (O : BitFixingOracle (SaltedLRSDomain (BitString 20) (ZMod 5) Unit (ZMod 5) 2) (ZMod 5) 16384)
      (a : BitString 20) :
      evalAgainstOracle O.toPMF
        (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) b (A.online σ) a) = PMF.pure true := by
    simp only [evalAgainstOracle, saltedLrsAnonBody, saltedLrsSignRand, A, run_bind, run_sample,
      run_pure, pure_bind, run_saltedLrsSignComp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]
  have hfresh (σ : BitString 8) : SaltFreshDistBound 16384
      (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) false (A.online σ))
      (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) true (A.online σ)) 0 :=
    fun O a _ => by rw [hbody σ false O a, hbody σ true O a, sub_self, abs_zero]
  refine ⟨hA, hfresh, ?_⟩
  have hb := airom_saltedLrsAnon_le_of_saltFresh_le (P := 16384) toyLrsSpec
    ($ᵗ (Fin 2 → ZMod 5)) A hA (by norm_num) (slack := 8) (by norm_num) hfresh
  rw [show (-(8 : ℝ)) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at hb
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine hb.trans_lt ?_
  norm_num
  linarith

end Cslib.Crypto.AIROM
