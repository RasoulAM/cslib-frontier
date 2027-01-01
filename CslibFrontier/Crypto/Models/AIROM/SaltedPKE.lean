/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.AIROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith

/-!
# Salted Random-Oracle Public-Key Encryption IND-CPA in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted hashed-trapdoor (Bellare-Rogaway-style) PKE scheme
`Enc(a, pk, m) = (f pk r, m + H(a, pk, r))` and its `BF-ROM`, `AI-ROM`, and asymptotic IND-CPA
security bounds from `CslibFrontier.Crypto.Models.AIROM.SaltedPKE.{Defs,BFROM,AIROM}`.

It also gives a concrete zero-online-RO-query preprocessing table attack against the unsalted
(`Salt = Unit`) variant whenever `|PK| * |C| <= S` and `f pk` is injective on every generated key
(achieving exact advantage `1 / 2` in real-vs-ideal and `1` in left-vs-right IND-CPA), together
with a concrete salted-versus-unsalted separation witness and closed non-vacuity checks.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedPKETableAdversary`: zero-RO-query preprocessing adversary against
  the unsalted (`Salt = Unit`) salted PKE scheme storing the one-bit pad table
  `(pk, c) |-> H((), pk, invFun (f pk) c) 0` in `S >= |PK| * |C|` bits.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedPKETableAdversary`: `unsaltedPKETableAdversary` makes
  zero online random-oracle queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedPKETableAdversary_realIdeal_eq`: exact real-vs-ideal
  advantage `1 / 2` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.advantage_unsaltedPKETableAdversary_lr_eq`: exact left-vs-right IND-CPA
  advantage `1` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_pke_separation`: concrete separation on `PK = Bool`,
  `R = C = BitString 2`, `mLen = 1`, `S = 8`, `T = 0` (`1 / 2` real-vs-ideal and `1` left-vs-right
  unsalted vs. strictly below `1 / 4` in both games for `Salt = BitString 20`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Attack -/

section UnsaltedAttack

variable {PK R C : Type} {mLen S : ℕ}

private noncomputable def unsaltedPKEEmb [Fintype PK] [Fintype C]
    (hS : Fintype.card PK * Fintype.card C ≤ S) : (PK × C → Bool) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    classical
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, BitString.card]
    exact Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedPKETable [Nonempty R] (f : PK → R → C)
    (H : SaltedPKEDomain Unit PK R → BitString (mLen + 1)) : PK × C → Bool :=
  open scoped Classical in
  fun p => H ((), p.1, Function.invFun (f p.1) p.2) 0

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) PKE scheme using
`S >= |PK| * |C|` advice bits. -/
public noncomputable def unsaltedPKETableAdversary {Req : Type}
    [Fintype PK] [Nonempty R] [Fintype C]
    (f : PK → R → C) (req : Req) (hS : Fintype.card PK * Fintype.card C ≤ S) :
    SaltedPKEAdversary Unit PK R C Unit Req (mLen + 1) S where
  preprocess H := unsaltedPKEEmb hS (unsaltedPKETable f H)
  online σ c := match c with
    | (_, _, none) => pure (.inl (req, ()))
    | (_, pk, some ((), ct)) =>
      pure (.inr (ct.body 0 == Function.invFun (unsaltedPKEEmb hS) σ (pk, ct.head)))

/-- `unsaltedPKETableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedPKETableAdversary {Req : Type}
    [Fintype PK] [Nonempty R] [Fintype C]
    (f : PK → R → C) (req : Req) (hS : Fintype.card PK * Fintype.card C ≤ S) :
    (unsaltedPKETableAdversary (mLen := mLen) f req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    rcases c with ⟨_, _, none | ⟨⟨⟩, _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_unsalted_realSel_eq {Req : Type}
    [Fintype PK] [DecidableEq PK] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C]
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hinj : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Injective (f pk))
    (sel : Req → BitString (mLen + 1)) (req : Req)
    (hS : Fintype.card PK * Fintype.card C ≤ S) :
    (Game.succProbability (airomGame (saltedPKERealSelExperiment pkGen f sel)
      (unsaltedPKETableAdversary (mLen := mLen) f req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  classical
  have hgame : airomGame (saltedPKERealSelExperiment pkGen f sel)
      (unsaltedPKETableAdversary (mLen := mLen) f req hS) =
      PMF.pure (!sel req 0) := by
    simp only [airomGame, saltedPKERealSelExperiment, saltedPKERealBody, saltedPKEStage2,
      unsaltedPKETableAdversary, run_bind, run_sample, run_pure, run_query, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
      fun H _ => (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
        fun a _ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
      fun pk hpk => (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
        fun r _ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    rw [Function.leftInverse_invFun (unsaltedPKEEmb hS).injective]
    have hinv : unsaltedPKETable f H (pk, f pk r) = H ((), pk, r) 0 := by
      simp [unsaltedPKETable, Function.leftInverse_invFun (hinj pk hpk) r]
    rw [hinv]
    have hbit : (sel req + H ((), pk, r)) 0 = xor (sel req 0) (H ((), pk, r) 0) := rfl
    rw [hbit]
    cases sel req 0 <;> cases H ((), pk, r) 0 <;> rfl
  rw [hgame, Game.coe_succProbability]
  cases sel req 0 <;> simp

private theorem succProb_unsalted_ideal_eq {Req : Type}
    [Fintype PK] [DecidableEq PK] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C]
    (pkGen : ProbComp PK) (f : PK → R → C) (req : Req)
    (hS : Fintype.card PK * Fintype.card C ≤ S) :
    (Game.succProbability (saltedPKEIdealGame pkGen f
      (unsaltedPKETableAdversary (mLen := mLen) f req hS)) : ℝ) = 1 / 2 := by
  have hbit (b : Bool) : ((PMF.uniformOfFintype (BitString (mLen + 1))).bind
      fun u => PMF.pure (u 0 == b)) true = 2⁻¹ := by
    have hm := Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (mLen + 1) => Bool) 0
    have hcomp : (fun u : BitString (mLen + 1) => PMF.pure (u 0 == b)) =
        (fun x : Bool => PMF.pure (x == b)) ∘ fun u => u 0 := rfl
    rw [hcomp, ← PMF.bind_map, hm, PMF.bind_apply, tsum_bool]
    cases b <;> simp [PMF.uniformOfFintype_apply]
  have hrun (H : SaltedPKEDomain Unit PK R → BitString (mLen + 1)) :
      ProbComp.eval ((saltedPKEIdealExperiment pkGen f
        ((unsaltedPKETableAdversary (mLen := mLen) f req hS).online
          ((unsaltedPKETableAdversary (mLen := mLen) f req hS).preprocess H))).run
        fun x => pure (H x)) true = 2⁻¹ := by
    simp only [saltedPKEIdealExperiment, saltedPKEBlindBody, saltedPKEStage2,
      unsaltedPKETableAdversary, run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    simp only [PMF.bind_apply]
    simp_rw [show ∀ (pk : PK) (r : R),
        (∑' u : BitString (mLen + 1), PMF.uniformOfFintype (BitString (mLen + 1)) u *
          PMF.pure (u 0 == Function.invFun (unsaltedPKEEmb hS)
            (unsaltedPKEEmb hS (unsaltedPKETable f H)) (pk, f pk r)) true) = 2⁻¹ from
      fun _ _ => by
        rw [← PMF.bind_apply]
        exact hbit _, ENNReal.tsum_mul_right, PMF.tsum_coe,
      one_mul]
  rw [Game.coe_succProbability, saltedPKEIdealGame, airomGame, PMF.bind_apply]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

/-- **Unsalted Real-vs-Ideal Constant-Advantage Break.** Exact advantage `1 / 2` with
`S >= |PK| * |C|` bits and zero online RO queries. -/
public theorem advantage_unsaltedPKETableAdversary_realIdeal_eq
    [Fintype PK] [DecidableEq PK] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C]
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hinj : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Injective (f pk))
    (hS : Fintype.card PK * Fintype.card C ≤ S) :
    (Game.advantage
      (saltedPKERealGame pkGen f
        (unsaltedPKETableAdversary (mLen := mLen) f (fun _ : Fin (mLen + 1) => false) hS))
      (saltedPKEIdealGame pkGen f
        (unsaltedPKETableAdversary (mLen := mLen) f (fun _ : Fin (mLen + 1) => false) hS)) : ℝ) =
      1 / 2 := by
  have hR := succProb_unsalted_realSel_eq (mLen := mLen) pkGen hinj id
    (fun _ : Fin (mLen + 1) => false) hS
  have hI := succProb_unsalted_ideal_eq (mLen := mLen) pkGen f
    (fun _ : Fin (mLen + 1) => false) hS
  have hR' : (Game.succProbability (saltedPKERealGame pkGen f
      (unsaltedPKETableAdversary (mLen := mLen) f (fun _ : Fin (mLen + 1) => false) hS)) : ℝ) =
      1 := by
    rw [show saltedPKERealGame pkGen f
        (unsaltedPKETableAdversary (mLen := mLen) f (fun _ : Fin (mLen + 1) => false) hS) =
        airomGame (saltedPKERealSelExperiment pkGen f id)
          (unsaltedPKETableAdversary (mLen := mLen) f (fun _ : Fin (mLen + 1) => false) hS) from
        congrArg (fun e => airomGame e _) (funext fun _ => rfl)]
    simpa only [id_eq, Bool.false_eq_true, ↓reduceIte] using hR
  rw [Game.coe_advantage, hR', hI]
  norm_num

/-- **Unsalted Left-vs-Right IND-CPA Break.** Exact advantage `1` with `S >= |PK| * |C|` bits and
zero online RO queries. -/
public theorem advantage_unsaltedPKETableAdversary_lr_eq
    [Fintype PK] [DecidableEq PK] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C]
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hinj : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Injective (f pk))
    (hS : Fintype.card PK * Fintype.card C ≤ S) :
    (Game.advantage
      (saltedPKELRGame pkGen f false
        (unsaltedPKETableAdversary (mLen := mLen) f
          (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS))
      (saltedPKELRGame pkGen f true
        (unsaltedPKETableAdversary (mLen := mLen) f
          (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS)) : ℝ) =
      1 := by
  let req : BitString (mLen + 1) × BitString (mLen + 1) := (fun _ => false, fun _ => true)
  have hL := succProb_unsalted_realSel_eq (mLen := mLen) pkGen hinj
    (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if false then p.2 else p.1) req hS
  have hR := succProb_unsalted_realSel_eq (mLen := mLen) pkGen hinj
    (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if true then p.2 else p.1) req hS
  have hL' : (Game.succProbability (saltedPKELRGame pkGen f false
      (unsaltedPKETableAdversary (mLen := mLen) f req hS)) : ℝ) = 1 := by
    rw [show saltedPKELRGame pkGen f false
        (unsaltedPKETableAdversary (mLen := mLen) f req hS) =
        airomGame (saltedPKERealSelExperiment pkGen f fun p => if false then p.2 else p.1)
          (unsaltedPKETableAdversary (mLen := mLen) f req hS) from
        congrArg (fun e => airomGame e _) (funext fun _ => rfl)]
    simpa only [req, Bool.false_eq_true, ↓reduceIte] using hL
  have hR' : (Game.succProbability (saltedPKELRGame pkGen f true
      (unsaltedPKETableAdversary (mLen := mLen) f req hS)) : ℝ) = 0 := by
    rw [show saltedPKELRGame pkGen f true
        (unsaltedPKETableAdversary (mLen := mLen) f req hS) =
        airomGame (saltedPKERealSelExperiment pkGen f fun p => if true then p.2 else p.1)
          (unsaltedPKETableAdversary (mLen := mLen) f req hS) from
        congrArg (fun e => airomGame e _) (funext fun _ => rfl)]
    simpa only [req, ↓reduceIte] using hR
  rw [Game.coe_advantage, show (Game.succProbability _ : ℝ) = 1 from hL',
    show (Game.succProbability _ : ℝ) = 0 from hR']
  norm_num

end UnsaltedAttack

/-! ### Concrete Salted-vs-Unsalted Separation and Non-Vacuity Witnesses -/

private theorem sep_arith {adv : ℝ}
    (h : adv ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (BitString 2) : ℝ)) +
      0 + 2 * Real.log 2 * ((8 : ℝ) + 4) * ((2 * 0 + 1 : ℕ) : ℝ) / (4096 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hR : Fintype.card (BitString 2) = 4 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hR, h2pow] at h
  linarith

private theorem sep_flip_inj (pk : Bool) :
    Function.Injective (fun r : BitString 2 => if pk then r + (fun _ => true) else r) := by
  cases pk
  · exact Function.injective_id
  · intro r₁ r₂ h
    funext i
    have hi := congrFun h i
    change xor (r₁ i) true = xor (r₂ i) true at hi
    cases hr₁ : r₁ i <;> cases hr₂ : r₂ i <;> simp_all

/-- **Salted vs. Unsalted PKE Separation Witness.** On `PK = Bool`, `R = C = BitString 2`,
keyed bijection `f pk r = if pk then r + 1 else r`, uniform `pkGen` on `Bool`, `mLen = 1`, `S = 8`,
and `T = 0`: the unsalted (`Salt = Unit`) scheme breaks with exact advantage `1 / 2` (real-vs-ideal)
and `1` (left-vs-right), whereas every `(8, 0)`-`AI-ROM` adversary against `Salt = BitString 20`
achieves advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_pke_separation :
    let f : Bool → BitString 2 → BitString 2 := fun pk r => if pk then r + (fun _ => true) else r
    (∃ (hS : Fintype.card Bool * Fintype.card (BitString 2) ≤ 8),
      (unsaltedPKETableAdversary (mLen := 0) f (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedPKERealGame ($ᵗ Bool) f
          (unsaltedPKETableAdversary (mLen := 0) f (fun _ : Fin 1 => false) hS))
        (saltedPKEIdealGame ($ᵗ Bool) f
          (unsaltedPKETableAdversary (mLen := 0) f (fun _ : Fin 1 => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedPKELRGame ($ᵗ Bool) f false
          (unsaltedPKETableAdversary (mLen := 0) f
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS))
        (saltedPKELRGame ($ᵗ Bool) f true
          (unsaltedPKETableAdversary (mLen := 0) f
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedPKEAdversary (BitString 20) Bool (BitString 2) (BitString 2) State
        (BitString 1) 1 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPKERealGame ($ᵗ Bool) f A)
        (saltedPKEIdealGame ($ᵗ Bool) f A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedPKEAdversary (BitString 20) Bool (BitString 2) (BitString 2) State
        (BitString 1 × BitString 1) 1 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPKELRGame ($ᵗ Bool) f false A)
        (saltedPKELRGame ($ᵗ Bool) f true A) : ℝ) < 1 / 4) := by
  intro f
  have hS : Fintype.card Bool * Fintype.card (BitString 2) ≤ 8 := by norm_num [BitString.card]
  refine ⟨⟨hS, isQueryBounded_unsaltedPKETableAdversary f _ hS,
    advantage_unsaltedPKETableAdversary_realIdeal_eq ($ᵗ Bool) (fun pk _ => sep_flip_inj pk) hS,
    advantage_unsaltedPKETableAdversary_lr_eq ($ᵗ Bool) (fun pk _ => sep_flip_inj pk) hS⟩,
    fun A hA => sep_arith <| by
      simpa only [Nat.cast_ofNat] using airom_saltedPKERealIdeal_le (P := 4096) (ε := 0)
        ($ᵗ Bool) f A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedPKEHit_eq_zero_of_zero_queries O ($ᵗ Bool) f
            (hA.online_bounded σ)]
          simp,
    fun A hA => sep_arith <| by
      simpa only [Nat.cast_ofNat, mul_zero] using airom_saltedPKELR_le (P := 4096) (ε := 0)
        ($ᵗ Bool) f A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedPKEHit_eq_zero_of_zero_queries O ($ᵗ Bool) f
            (hA.online_bounded σ)]
          simp⟩

/-- Non-vacuity check: boundary case `P = 0`, `T = 0`, `Salt = Unit` (`|Salt| = 1`). -/
private example :
    let O : BitFixingOracle (SaltedPKEDomain Unit Unit (BitString 4)) (BitString 2) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    let B : SaltedPKEOnline Unit Unit (BitString 4) (BitString 4) Unit (BitString 2) 2 :=
      fun _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedPKERealExperiment (pure ()) fun _ r => r) B)
      (bfromGame O (saltedPKEIdealExperiment (pure ()) fun _ r => r) B) : ℝ) ≤ 0 := by
  intro O B
  refine (bfrom_saltedPKERealIdeal_le O (pure ()) (fun _ r => r) B).trans_eq ?_
  rw [succProbability_saltedPKEHit_eq_zero_of_zero_queries O (pure ()) (fun _ r => r)
    fun _ => .pure _ 0]
  simp

private theorem succProb_stage2Invert_eq_zero_of_pure
    {Salt PK R C State Req : Type} {mLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
    [Fintype R] [Nonempty R] [DecidableEq R] [DecidableEq C]
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C) (b₀ : Bool)
    {B : SaltedPKEOnline Salt PK R C State Req mLen}
    (h2 : ∀ a pk st ct, B (a, pk, some (st, ct)) = pure (.inr b₀)) :
    Game.succProbability (bfromGame O (saltedPKEStage2InvertExperiment pkGen f) B) = 0 := by
  have hgame : bfromGame O (saltedPKEStage2InvertExperiment pkGen f) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedPKEStage2InvertExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind _) (funext fun _ =>
      (congrArg (PMF.bind _) (funext fun _ =>
        (congrArg (PMF.bind _) (funext fun _ =>
          (congrArg (PMF.bind _) (funext fun _ =>
            (congrArg (PMF.bind _) (funext fun _ =>
              (congrArg (PMF.bind _) (funext fun resp => ?_)).trans (PMF.bind_const _ _)
            )).trans (PMF.bind_const _ _)
          )).trans (PMF.bind_const _ _)
        )).trans (PMF.bind_const _ _)
      )).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
    cases resp with
    | inr _ => simp [run_pure, ProbComp.eval_pure]
    | inl p =>
      simp [h2, simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure]
  simp [hgame, Game.succProbability]

/-- Non-vacuity check: nonzero `P = 2`, `T = 1`, `Salt = BitString 8`, `R = BitString 6` with
strictly nontrivial `BF-ROM` bound `<= 2 / 16384 + 2 / 64 < 1 / 16`. -/
private example :
    let O : BitFixingOracle (SaltedPKEDomain (BitString 8) Bool (BitString 6)) (BitString 4) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ _ => false }
    let B : SaltedPKEOnline (BitString 8) Bool (BitString 6) (BitString 6) Unit
        (BitString 4 × BitString 4) 4 := fun c =>
      match c.2.2 with
      | none => ProbOracleComp.query (c.1, c.2.1, fun _ => false) >>=
          fun pad => pure (.inl ((pad, fun _ => false), ()))
      | some _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedPKELRExperiment ($ᵗ Bool) (fun _ r => r) false) B)
      (bfromGame O (saltedPKELRExperiment ($ᵗ Bool) (fun _ r => r) true) B) : ℝ) <
      1 / 16 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    rcases c with ⟨a, pk, none | ⟨⟨⟩, ct⟩⟩
    · exact ((IsQueryBounded.query (a, pk, fun _ => false)).bind (m := 0)
        fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 1
  have h := bfrom_saltedPKELR_le_stage2 O ($ᵗ Bool) (fun _ r => r) hB
  have h0 := succProb_stage2Invert_eq_zero_of_pure O ($ᵗ Bool) (fun _ r => r) false (B := B)
    fun _ _ _ _ => rfl
  have h8 : (Fintype.card (BitString 8) : ℝ) = 256 := by norm_num [BitString.card]
  have h6 : (Fintype.card (BitString 6) : ℝ) = 64 := by norm_num [BitString.card]
  rw [h0, NNReal.coe_zero, h8, h6] at h
  linarith

/-- Non-vacuity check: closed asymptotic instantiation with nonzero queries `T = 1`, `S = n`,
`Salt = R = BitString n`, and stage-1 hitting probability bounded by `1 / 2 ^ n`. -/
private example :
    let A : ∀ n, SaltedPKEAdversary (BitString n) Unit (BitString n) (BitString n) Unit
        (BitString 1) 1 n := fun _ =>
      { preprocess := fun _ _ => false
        online := fun _ c => match c.2.2 with
          | none => ProbOracleComp.query (c.1, c.2.1, fun _ => false) >>=
              fun pad => pure (.inl (pad, ()))
          | some _ => pure (.inr false) }
    Negligible fun n =>
      Game.advantage (saltedPKERealGame (pure ()) (fun _ r => r) (A n))
        (saltedPKEIdealGame (pure ()) (fun _ r => r) (A n)) := by
  intro A
  have hA (n : ℕ) : (A n).IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      rcases c with ⟨a, pk, none | ⟨⟨⟩, ct⟩⟩
      · exact ((IsQueryBounded.query (a, pk, fun _ => false)).bind (m := 0)
          fun _ => .pure _ 0).mono (by omega)
      · exact .pure _ 1
  refine negligible_airom_saltedPKERealIdeal (fun _ => pure ()) (fun _ _ r => r)
    (PolynomiallyBounded.const 1) ?_ (ε := fun _ n => ((2 : ℝ≥0) ^ n)⁻¹)
    (fun _ => by negligible) A (.of_forall hA) fun _ => .of_forall fun n O σ => ?_
  · have hle : ∀ n : ℕ, (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) *
        (Fintype.card (BitString n) : ℝ≥0)) ≤ (n : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
      simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Nat.cast_nonneg _)
    negligible using hle
  · have hs := succProbability_saltedPKEHit_le_stage2 O (pure ()) (fun _ r => r)
      ((hA n).online_bounded σ)
    have h2 : Game.succProbability (bfromGame O
        (saltedPKEStage2HitExperiment (pure ()) (fun _ r => r)) ((A n).online σ)) = 0 :=
      le_antisymm ((succProbability_saltedPKEStage2Hit_le_invert O (pure ()) (fun _ r => r)
        ((A n).online σ)).trans_eq (succProb_stage2Invert_eq_zero_of_pure O (pure ())
          (fun _ r => r) false fun _ _ _ _ => rfl)) zero_le
    rw [h2, NNReal.coe_zero, add_zero, BitString.card, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat, one_div] at hs
    exact NNReal.coe_le_coe.mp (by simpa using hs)

/-- Non-vacuity check: decryption correctness on the keyed flip bijection. -/
private example (H : SaltedPKEDomain (BitString 4) Bool (BitString 2) → BitString 3)
    (a : BitString 4) (pk : Bool) (r : BitString 2) (m : BitString 3) :
    let f : Bool → BitString 2 → BitString 2 := fun b x => if b then x + (fun _ => true) else x
    saltedPKEDecrypt (f pk) H a pk (saltedPKEEncrypt f H a pk r m) = m := by
  intro f
  refine saltedPKEDecrypt_encrypt H a pk r m ?_
  cases pk <;> simp [f, BitString.add_cancel_right]

end Cslib.Crypto.AIROM
