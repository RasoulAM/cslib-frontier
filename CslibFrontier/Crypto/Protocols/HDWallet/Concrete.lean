/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.HDWallet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder -- shake: keep
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.BitString -- shake: keep
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security, Runtime Bounds, and Separations for HD Key Derivation

Complements `CslibFrontier.Crypto.Protocols.HDWallet` with:

1. **Query-model hardened lower bounds and separations (`HardenedROM`)**:
   - Unconditional `0`-query hardened prediction bounds `≤ 1 / q`
     (`succProbability_hardenedPredict_zeroQuery_le`,
     `succProbability_hardenedSiblingPredict_zeroQuery_le`).
   - Exact `= 1 / q` `0`-query witness `doublePkHardAdv` (under injective `fun s => s • g` and
     `xprv.sk + xprv.sk ≠ 0`), `Game.SuccWithin` refutation below `1 / q`
     (`not_hardenedPredict_queryBounded_succWithin_of_lt`, under only `[SMul (ZMod q) G]`,
     `xprv.sk ≠ 0`, and `3 ≤ q`), noncomputable `1`-query discrete-log
     witness `dlogHardAdv` (`succProbability_hardenedPredict_dlogHardAdv_eq` achieving exact
     `((q - 2 : ℕ) : ℝ≥0) / q` under injective `fun s => s • g` and `xprv.sk ≠ 0`), and `1`-query
     `< ((q - 2 : ℕ) : ℝ≥0) / q` refutation
     (`not_hardenedPredict_queryBounded_succWithin_of_lt_noncanceling`, using an `xprv`-hardwired
     adversary without injectivity).
2. **Concrete multi-child PRF runtime compilation (`MultiChildConcrete`)**:
   - Adversary-independent halting oracle runtime compilation
     (`exists_computesOracleInTime_hdToPRFDistinguisher`) within
     `overhead (n + m) + ControlTime.stepEnvelope (TA n) (outBound n)`; per `#5285`,
     `ComputesOracleInTime` bounds halting step counts while leaving work-tape count and
     control-state cardinality existential.
3. **Word-level multi-child PPT breaks and separations (`WordSeparations`)**:
   - Total polynomial-time decoder `decHDMultiChildSample`.
   - `hdZeroChainCodeDist`: parameter-independent PPT distinguisher testing whether all surviving
     child chain codes are all-zero, achieving exact advantage
     `1 - ((2 + ((F.order (desc n) - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹) /`
     `F.order (desc n)) ^ ℓ n` when PRF outputs have all-zero chain code, refuting
     `WithinDistinguisherControl` (for a single hoisted `ControlProfile`) and asymptotic
     `ComputationallyIndistinguishable`.
   - `hdTweakLenZeroDist`: PPT distinguisher testing `s.children.isEmpty`, breaking insufficient
     tweak width `tweakLen n = 0` (where BIP-32 zero-tweak rejection aborts all real children) for
     every PRF family with exact advantage `1 - (2 / (F.order (desc n) : ℝ≥0)) ^ ℓ n`, refuting
     `WithinDistinguisherControl` (for a single hoisted `ControlProfile`) and asymptotic
     `ComputationallyIndistinguishable`.

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.doublePkHardAdv`,
  `Cslib.Crypto.Protocols.HDWallet.dlogHardAdv`.
* `Cslib.Crypto.Protocols.HDWallet.decHDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.hdZeroChainCodeDist`,
  `Cslib.Crypto.Protocols.HDWallet.hdTweakLenZeroDist`.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_zeroQuery_le`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedSiblingPredict_zeroQuery_le`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_doublePkHardAdv_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_queryBounded_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_dlogHardAdv_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_queryBounded_succWithin_of_lt_noncanceling`.
* `Cslib.Crypto.Protocols.HDWallet.exists_computesOracleInTime_hdToPRFDistinguisher`.
* `Cslib.Crypto.Protocols.HDWallet.advantage_hdZeroChainCodeDist_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_controlWithin_zeroChainCode`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_indistinguishable_zeroChainCode`,
  `Cslib.Crypto.Protocols.HDWallet.advantage_hdTweakLenZeroDist_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_controlWithin_tweakLenZero`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_indistinguishable_tweakLenZero`.

## References

* Original concrete security, runtime bounds, and separation witnesses extending
  `CslibFrontier.Crypto.Protocols.HDWallet`.
-/

public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Hardened ROM Concrete Bounds and Query Separations -/

section HardenedSharpness

private theorem succProbability_hitGame_zeroQuery {q : ℕ} {C Idx α : Type} [NeZero q]
    [Finite C] [Finite Idx] [Nonempty C]
    (adv : (HardQuery q C Idx → TweakOut q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) α)
    (h0 : ∀ H, (adv H).IsQueryBounded 0) (target : HardQuery q C Idx) (game : ProbComp Bool)
    (hgame : ∀ [Fintype C] [Fintype Idx],
      open Classical in
      ProbComp.eval game = (PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)).bind
        fun H => (ProbComp.eval ((adv H).runLog fun r => pure (H r))).bind
          fun ⟨_, log⟩ => PMF.pure (decide (target ∈ log.map Prod.fst))) :
    Game.succProbability (ProbComp.eval game) = 0 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Idx := Fintype.ofFinite Idx
  rw [Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_zero, PMF.apply_eq_zero_iff]
  intro hb
  rw [hgame] at hb
  supp_cases hb with ⟨H, _, hH⟩
  rcases hH with ⟨hlog, heq⟩
  have hnil := List.eq_nil_of_length_eq_zero
    (Nat.le_zero.mp ((h0 H).length_runLog_le (fun r => pure (H r)) _ hlog))
  simp [hnil] at heq

private theorem succProbability_hardenedPredictHitGame_zeroQuery {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C)
    (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : (adv (toExtPubKey g xprv) i).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i adv)) = 0 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_hitGame_zeroQuery (fun _ => adv (toExtPubKey g xprv) i) (fun _ => h0)
    ⟨xprv.sk, xprv.chainCode, i⟩ (hardenedPredictHitGame g xprv i adv)
    fun [Fintype C] [Fintype Idx] => ?_
  simp only [hardenedPredictHitGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- **Unconditional `0`-query hardened unpredictability bound:** without querying the hardened
oracle, any adversary (of unbounded local runtime) predicts a valid hardened child public key
`(toExtPubKey g ch).pk` (when `ckdPrivHardened H xprv i = some ch`) with probability at most
`1 / q`. -/
theorem succProbability_hardenedPredict_zeroQuery_le {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : (adv (toExtPubKey g xprv) i).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) ≤ 1 / q := by
  simpa only [succProbability_hardenedPredictHitGame_zeroQuery g xprv i adv h0, zero_add] using
    succProbability_hardenedPredict_le_hit g hg xprv i adv

private theorem succProbability_hardenedSiblingPredictHitGame_zeroQuery {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C)
    (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → Option (ExtPrivKey q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : ∀ childI, (adv (toExtPubKey g xprv) i j childI).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictHitGame g xprv i j adv)) = 0 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_hitGame_zeroQuery
    (fun H => adv (toExtPubKey g xprv) i j
      (ckdPrivHardened (fun sk cc idx => H ⟨sk, cc, idx⟩) xprv i))
    (fun _ => h0 _) ⟨xprv.sk, xprv.chainCode, j⟩
    (hardenedSiblingPredictHitGame g xprv i j adv)
    fun [Fintype C] [Fintype Idx] => ?_
  simp only [hardenedSiblingPredictHitGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- Even with a leaked hardened sibling `ckdPrivHardened H xprv i` (`i ≠ j`), any `0`-query
adversary succeeds in `hardenedSiblingPredictGame` with probability at most `1 / q`. -/
theorem succProbability_hardenedSiblingPredict_zeroQuery_le {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) {i j : Idx} (hne : i ≠ j)
    (adv : ExtPubKey G C → Idx → Idx → Option (ExtPrivKey q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : ∀ childI, (adv (toExtPubKey g xprv) i j childI).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j adv)) ≤ 1 / q := by
  simpa only [succProbability_hardenedSiblingPredictHitGame_zeroQuery g xprv i j adv h0,
    zero_add] using succProbability_hardenedSiblingPredict_le_hit g hg xprv hne adv

/-- Explicit `0`-query witness returning `xpub.pk + xpub.pk`, achieving exact success probability
`1 / q` when `fun s => s • g` is injective and `xprv.sk + xprv.sk ≠ 0` (`delta = xprv.sk`). -/
@[expose] def doublePkHardAdv {q : ℕ} {G C Idx : Type} [Add G] :
    ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
  fun xpub _ => pure (xpub.pk + xpub.pk)

/-- `doublePkHardAdv` makes `0` external queries. -/
theorem isQueryBounded_doublePkHardAdv {q : ℕ} {G C Idx : Type} [Add G]
    (xpub : ExtPubKey G C) (i : Idx) :
    (doublePkHardAdv (q := q) xpub i).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

private theorem uniform_map_tweakOut_delta (q : ℕ) (C : Type*) [NeZero q] [Fintype C]
    [Nonempty C] :
    (PMF.uniformOfFintype (TweakOut q C)).map TweakOut.delta =
      PMF.uniformOfFintype (ZMod q) := by
  let e : TweakOut q C ≃ ZMod q × C :=
    { toFun := fun v => (v.delta, v.chainCode)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun (_, _) => rfl }
  rw [← PMF.uniformOfFintype_prod_map_fst (α := ZMod q) (β := C)]
  relabel_uniform e

private theorem uniform_zmod_or_eq_zero_prob {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
      PMF.pure (decide (u = 0 ∨ u = a))) true = 2 / (q : ℝ≥0∞) := by
  classical
  rw [Probability.PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype]
  have hset : Finset.univ.filter (fun u : ZMod q => u ∈ {u : ZMod q | u = 0 ∨ u = a}) =
      ({0, a} : Finset (ZMod q)) := by
    ext u
    simp
  rw [hset, Finset.card_pair ha.symm, ZMod.card, Nat.cast_ofNat, div_eq_mul_inv]

private theorem uniform_zmod_ne_zero_and_ne_prob {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
      PMF.pure (decide (u ≠ 0 ∧ u ≠ a))) true = ((q - 2 : ℕ) : ℝ≥0∞) / q := by
  classical
  rw [Probability.PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype]
  have hset : Finset.univ.filter (fun u : ZMod q => u ∈ {u : ZMod q | u ≠ 0 ∧ u ≠ a}) =
      Finset.univ \ ({0, a} : Finset (ZMod q)) := by
    ext u
    simp [not_or]
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    ZMod.card, Finset.card_pair ha.symm, div_eq_mul_inv]

private theorem hardenedPredictGame_pure_eval {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (guess : G) (hadv : adv (toExtPubKey g xprv) i = pure guess) :
    ∀ [Fintype C] [Nonempty C],
    open Classical in
    ProbComp.eval (hardenedPredictGame g xprv i adv) =
      (PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide
          (some guess =
            (if xprv.sk == 0 || v.delta == 0 || (xprv.sk + v.delta) == 0 then none
            else some ⟨xprv.sk + v.delta, v.chainCode⟩).map fun ch => (toExtPubKey g ch).pk)) := by
  intro _ _
  classical
  let : Fintype Idx := Fintype.ofFinite Idx
  rw [← PMF.uniformOfFintype_pi_map_eval
    (π := fun _ : HardQuery q C Idx => TweakOut q C) ⟨xprv.sk, xprv.chainCode, i⟩,
    PMF.bind_map]
  rw [hardenedPredictGame, hadv]
  simp only [toExtPubKey, ckdPrivHardened, ProbOracleComp.runLog, ProbOracleComp.runState_pure,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
    Function.comp_def]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- **Sharp `0`-query bound (`= 1 / q`):** when `xprv.sk + xprv.sk ≠ 0`, `doublePkHardAdv` achieves
exact success probability `1 / q` in `hardenedPredictGame` whenever `fun s => s • g` is injective.
-/
theorem succProbability_hardenedPredict_doublePkHardAdv_eq {q : ℕ} {G C Idx : Type} [NeZero q]
    [AddCommMonoid G] [Module (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    {xprv : ExtPrivKey q C} (h2sk : xprv.sk + xprv.sk ≠ 0) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i doublePkHardAdv)) =
      1 / q := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Nonempty C := ⟨xprv.chainCode⟩
  have hsk : xprv.sk ≠ 0 := fun h => h2sk (by simp [h])
  rw [one_div, Game.succProbability_eq_iff_apply_true_eq,
    hardenedPredictGame_pure_eval g xprv i doublePkHardAdv (xprv.sk • g + xprv.sk • g) rfl]
  have hiff (v : TweakOut q C) :
      (some (xprv.sk • g + xprv.sk • g) =
        (if xprv.sk == 0 || v.delta == 0 || (xprv.sk + v.delta) == 0 then none
        else some ⟨xprv.sk + v.delta, v.chainCode⟩).map fun ch => (toExtPubKey g ch).pk) ↔
        v.delta = xprv.sk := by
    refine ⟨fun h => ?_, fun h => by simp [h, hsk, h2sk, toExtPubKey, add_smul]⟩
    split_ifs at h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq, toExtPubKey, ← add_smul] at h
      exact add_left_cancel (hg h).symm
  have hrew : ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide
          (some (xprv.sk • g + xprv.sk • g) =
            (if xprv.sk == 0 || v.delta == 0 || (xprv.sk + v.delta) == 0 then none
            else some ⟨xprv.sk + v.delta, v.chainCode⟩).map fun ch => (toExtPubKey g ch).pk))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun d => PMF.pure (decide (d = xprv.sk)) := by
    rw [← uniform_map_tweakOut_delta q C, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure (decide_eq_decide.mpr (hiff v)))
  rw [hrew, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_natCast]

/-- Query-bounded `Game.SuccWithin` refutation below `1 / q`: whenever `xprv.sk ≠ 0` and `3 ≤ q`,
for every query budget `Q : ℕ` (in particular `Q = 0`), a `0`-query adversary hardwiring a valid
non-canceling tweak achieves success probability at least `1 / q` for every `g` and
`[SMul (ZMod q) G]` without injectivity or `xprv.sk + xprv.sk ≠ 0`. -/
theorem not_hardenedPredict_queryBounded_succWithin_of_lt {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) {xprv : ExtPrivKey q C} (hsk : xprv.sk ≠ 0) (hq : 3 ≤ q) (i : Idx)
    {ε : ℕ → ℕ → ℝ≥0} {n Q : ℕ} (hlt : ε n Q < 1 / (q : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound) ε := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Nonempty C := ⟨xprv.chainCode⟩
  have hcast_ne {k : ℕ} (hk0 : 0 < k) (hkq : k < q) : (k : ZMod q) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k q).mp h)) (by omega)
  have h1 : (1 : ZMod q) ≠ 0 := by simpa using hcast_ne (by decide) (by omega : 1 < q)
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using hcast_ne (by decide) (by omega : 2 < q)
  let d0 : ZMod q := if xprv.sk + 1 = 0 then 2 else 1
  have hd0 : d0 ≠ 0 ∧ xprv.sk + d0 ≠ 0 := by
    dsimp only [d0]
    split_ifs with h
    · refine ⟨h2, ?_⟩
      rw [show (2 : ZMod q) = 1 + 1 from (one_add_one_eq_two).symm, ← add_assoc, h, zero_add]
      exact h1
    · exact ⟨h1, h⟩
  let adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
    fun _ _ => pure ((xprv.sk + d0) • g)
  have hdelta : ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide (v.delta = d0))) true = (q : ℝ≥0∞)⁻¹ := by
    have hrew : ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
          PMF.pure (decide (v.delta = d0))) =
        (PMF.uniformOfFintype (ZMod q)).bind fun d => PMF.pure (decide (d = d0)) := by
      rw [← uniform_map_tweakOut_delta q C, PMF.bind_map]
      rfl
    rw [hrew]
    exact (PMF.bind_pure_decide_eq_apply_true' _ d0).trans (by
      rw [PMF.uniformOfFintype_apply, ZMod.card])
  have hle : (q : ℝ≥0∞)⁻¹ ≤ (ProbComp.eval (hardenedPredictGame g xprv i adv)) true := by
    rw [← hdelta, hardenedPredictGame_pure_eval g xprv i adv ((xprv.sk + d0) • g) rfl,
      PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun v => mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hv : v.delta = d0
    · simp [hv, hsk, hd0.1, hd0.2, toExtPubKey]
    · simp [hv]
  have hge :
      1 / (q : ℝ≥0) ≤ Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) := by
    rw [one_div]
    ennreal_to_nnreal [Game.succProbability] using hle
  exact Game.SuccWithin.not_of_lt n Q (fun _ => adv)
    (fun _ _ _ => (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le Q)) (hlt.trans_le hge)

/-- Noncomputable `1`-query discrete-log / scalar-multiplication-inversion adversary in the query
ROM: chooses a scalar `s` with `s • g = xpub.pk`, queries `H ⟨s, xpub.chainCode, idx⟩`, and
outputs `(s + out.delta) • g`. -/
@[expose] noncomputable def dlogHardAdv {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G] (g : G) :
    ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
  fun xpub idx =>
    open Classical in
    let s := Classical.epsilon (fun sk : ZMod q => sk • g = xpub.pk)
    do
      let out ← ProbOracleComp.query ⟨s, xpub.chainCode, idx⟩
      return (s + out.delta) • g

/-- `dlogHardAdv g` makes at most `1` external oracle query. -/
theorem isQueryBounded_dlogHardAdv {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G] (g : G)
    (xpub : ExtPubKey G C) (i : Idx) :
    (dlogHardAdv (q := q) (C := C) g xpub i).IsQueryBounded 1 := by
  simpa only [dlogHardAdv, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem succProbability_hardenedPredict_querySelf_eq {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) {xprv : ExtPrivKey q C}
    (hsk : xprv.sk ≠ 0) (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (hadv : adv (toExtPubKey g xprv) i = do
      let out ← ProbOracleComp.query
        (spec := fun _ : HardQuery q C Idx => TweakOut q C) ⟨xprv.sk, xprv.chainCode, i⟩
      return (xprv.sk + out.delta) • g) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) =
      ((q - 2 : ℕ) : ℝ≥0) / q := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Idx := Fintype.ofFinite Idx
  let : Nonempty C := ⟨xprv.chainCode⟩
  rw [Game.succProbability_eq_iff_apply_true_eq]
  have hev : ProbComp.eval (hardenedPredictGame g xprv i adv) =
      (PMF.uniformOfFintype (ZMod q)).bind fun d =>
        PMF.pure (decide (d ≠ 0 ∧ d ≠ -xprv.sk)) := by
    rw [hardenedPredictGame, hadv, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hsub :
        (PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)).bind (fun H =>
          ProbComp.eval (do
            let (guess, _) ←
              (do
                let out ← ProbOracleComp.query
                  (spec := fun _ : HardQuery q C Idx => TweakOut q C) ⟨xprv.sk, xprv.chainCode, i⟩
                return (xprv.sk + out.delta) • g).runLog fun r => pure (H r)
            return decide (some guess =
              (ckdPrivHardened (fun s c k => H ⟨s, c, k⟩) xprv i).map
                fun ch => (toExtPubKey g ch).pk))) =
        (PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
          PMF.pure (decide (v.delta ≠ 0 ∧ v.delta ≠ -xprv.sk)) := by
      rw [← PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : HardQuery q C Idx => TweakOut q C) ⟨xprv.sk, xprv.chainCode, i⟩,
        PMF.bind_map]
      simp only [ckdPrivHardened, toExtPubKey, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure]
      simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        Function.comp_def]
      refine congrArg₂ PMF.bind
        (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        (funext fun H => congrArg PMF.pure (decide_eq_decide.mpr ?_))
      split_ifs with hbad
      · simp only [Bool.or_eq_true, beq_iff_eq, hsk, false_or] at hbad
        exact ⟨fun h => by simp at h,
          fun ⟨hd0, hneg⟩ =>
            False.elim (hneg (eq_neg_of_add_eq_zero_right (hbad.resolve_left hd0)))⟩
      · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        exact ⟨fun _ => ⟨hbad.1.2, fun h => hbad.2 (by simp [h])⟩, fun _ => rfl⟩
    rw [hsub, ← uniform_map_tweakOut_delta q C, PMF.bind_map]
    rfl
  rw [hev, uniform_zmod_ne_zero_and_ne_prob (neg_ne_zero.mpr hsk),
    ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_natCast, ENNReal.coe_natCast]

/-- **Unbounded-time `1`-query discrete-log success (`= (q - 2) / q`):** for `xprv`-independent
`dlogHardAdv`, under injective `fun s => s • g` and `xprv.sk ≠ 0`, `dlogHardAdv g` wins
`hardenedPredictGame` on every non-zero, non-canceling hardened tweak (`(q - 2) / q`). -/
theorem succProbability_hardenedPredict_dlogHardAdv_eq {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    {xprv : ExtPrivKey q C} (hsk : xprv.sk ≠ 0) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i (dlogHardAdv g))) =
      ((q - 2 : ℕ) : ℝ≥0) / q := by
  classical
  have hs : Classical.epsilon (fun s : ZMod q => s • g = xprv.sk • g) = xprv.sk :=
    hg (Classical.epsilon_spec (p := fun s : ZMod q => s • g = xprv.sk • g) ⟨xprv.sk, rfl⟩)
  exact succProbability_hardenedPredict_querySelf_eq g hsk i (dlogHardAdv g) (by
    dsimp only [dlogHardAdv, toExtPubKey]
    rw [hs])

/-- Query-only ROM bounds allowing `1 ≤ Q` queries cannot beat `(q - 2) / q` hardened prediction
security when `xprv.sk ≠ 0`: because `xprv` is fixed outside `Game.SuccWithin`, an `xprv`-hardwired
`1`-query adversary wins with probability `(q - 2) / q` for every `g` and `[SMul (ZMod q) G]`. -/
theorem not_hardenedPredict_queryBounded_succWithin_of_lt_noncanceling
    {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) {xprv : ExtPrivKey q C} (hsk : xprv.sk ≠ 0) (i : Idx)
    {ε : ℕ → ℕ → ℝ≥0} {n Q : ℕ} (hQ : 1 ≤ Q) (hlt : ε n Q < ((q - 2 : ℕ) : ℝ≥0) / q) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound) ε := by
  let adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
    fun xpub idx => do
      let out ← ProbOracleComp.query ⟨xprv.sk, xpub.chainCode, idx⟩
      return (xprv.sk + out.delta) • g
  have hqb : ∀ xpub idx, (adv xpub idx).IsQueryBounded Q := fun xpub idx => by
    simpa only [adv, Nat.add_zero] using
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono hQ
  have hwin : Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) =
      ((q - 2 : ℕ) : ℝ≥0) / q :=
    succProbability_hardenedPredict_querySelf_eq g hsk i adv rfl
  exact Game.SuccWithin.not_of_lt n Q (fun _ => adv) (fun _ => hqb) (hwin ▸ hlt)

end HardenedSharpness

/-! ### 2. Multi-Child PRF Runtime Compilation -/

section MultiChildConcrete

/-- **Adversary-independent halting runtime compilation:** extracts polynomially bounded
`overhead` and `outBound` (depending only on `F, desc, bound, tweakLen, ccLen, idxLen, ℓ, indices`)
so that every halting closed distinguisher `A` compiles to a halting `hdToPRFDistinguisher`
realization within `overhead (n + m) + stepEnvelope (TA n) (outBound n)`. Per `#5285`,
`ComputesOracleInTime` bounds halting step counts while leaving work-tape count and control-state
cardinality existential. -/
theorem exists_computesOracleInTime_hdToPRFDistinguisher
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
      encUnary (encList encBits)) :
    ∃ overhead outBound : ℕ → ℕ,
      PolynomiallyBounded overhead ∧ PolynomiallyBounded outBound ∧
        ∀ (A : Crypto.Distinguisher) (TA : ℕ → ℕ → ℕ), ComputesInTime encBool TA A →
          ComputesOracleInTime encBool
            (fun n m => overhead (n + m) + stepEnvelope (TA n) (outBound n))
            (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  obtain ⟨prefixProg, hprefPPT, hp1, hdecomp⟩ := exists_hdToPRFPrefix_isOraclePPTOn F desc bound
    tweakLen ccLen idxLen ℓ indices hdesc hbound htweak hcc hidx
  obtain ⟨tp₀, htp₀, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprefPPT
  obtain ⟨cp, dp, hlep⟩ := htp₀.exists_le
  have hcomp' : ComputesOracleInTimeOn (Operation := Unit) encUnary (encProd encUnary encBits)
      (gluePoly cp dp) prefixProg :=
    hcomp.mono fun n => by simpa only [gluePoly, encUnary_apply, List.length_replicate] using hlep n
  obtain ⟨tf, _, htf, _, hcompF⟩ := (ComputableInPolyTime.fst encUnary encBits).exists_bounds
  obtain ⟨cf, df, _, _, hlef⟩ := exists_le_gluePoly htf
  let overhead : ℕ → ℕ := fun u => 2 * (2 * gluePoly cf df (2 * u + 3) + gluePoly cp dp u + 4) + 4
  have hover : PolynomiallyBounded overhead := by
    dsimp only [overhead, gluePoly]
    fun_prop
  refine ⟨overhead, gluePoly cp dp, hover, polynomiallyBounded_gluePoly cp dp, fun A TA hA => ?_⟩
  have hcomb := (hcomp'.preprocess hcompF).bind_sample_right hA.on
    (t₂' := fun x : ℕ × List Bool => stepEnvelope (TA x.1) (gluePoly cp dp x.1))
    fun x State oracle s s' p hp => by
      have hp2 : p.2.length ≤ gluePoly cp dp x.1 :=
        (length_le_encProd_right encUnary encBits p).trans (hcomp'.length_le x.1 oracle s s' hp)
      rw [hp1 x.1 State oracle s s' p hp]
      exact le_stepEnvelope (TA x.1) hp2
  refine (hcomb.mono fun x => ?_).congr fun x State oracle s => ?_
  · have hlenX : (encProd encUnary encBits x).length ≤ 2 * (x.1 + x.2.length) + 3 := by enc_len
    have htfX := (hlef _).trans (gluePoly_mono_right cf df hlenX)
    have htpX := gluePoly_mono_right cp dp (Nat.le_add_right x.1 x.2.length)
    dsimp only [overhead]
    omega
  · exact congrArg (fun p => ProbOracleComp.runWith oracle p s) (hdecomp A x.1 x.2).symm

end MultiChildConcrete

/-! ### 3. Word-Level Multi-Child Concrete Breaks and Separations -/

section WordSeparations

private def decHDChildWord : Decoder encHDChildWord :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.pkWord, c.chainCode))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Total polynomial-time decoder for `encHDMultiChildSample`. -/
def decHDMultiChildSample : Decoder encHDMultiChildSample :=
  (Decoder.pair Decoder.bits (Decoder.list decHDChildWord)).map
    (fun p => ⟨p.1, p.2⟩) (fun s => (s.parentPk, s.children))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

private theorem isPPT_decodeTest (pred : ℕ → HDMultiChildSample → Bool)
    (hpred : ComputableInPolyTime (fun p : ℕ × HDMultiChildSample => pred p.1 p.2)
      (encProd encUnary encHDMultiChildSample) encBool) :
    IsPPT encBool (fun n w => pure (pred n (decHDMultiChildSample.decode w))) := by
  have hdec : ComputableInPolyTime decHDMultiChildSample.decode encBits encHDMultiChildSample :=
    decHDMultiChildSample.computableInPolyTime
  realize_ppt

/-- Parameter-independent PPT word distinguisher testing whether every surviving child's chain code
is all-zero (`ch.chainCode = List.replicate ch.chainCode.length false`). Breaks zero-chain-code /
degenerate PRF families without any computability assumption on `ccLen`. -/
@[expose] def hdZeroChainCodeDist : Crypto.Distinguisher := fun _ w =>
  pure ((decHDMultiChildSample.decode w).children.all fun ch =>
    decide (ch.chainCode = List.replicate ch.chainCode.length false))

/-- `hdZeroChainCodeDist` is uniform strict PPT. -/
theorem isPPT_hdZeroChainCodeDist : IsPPT encBool hdZeroChainCodeDist :=
  isPPT_decodeTest
    (fun _ s => s.children.all fun ch =>
      decide (ch.chainCode = List.replicate ch.chainCode.length false)) (by realize_ppt)

private theorem distinguishingGame_hdRealChildren_pure_true (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) (D : List Bool → ProbComp Bool)
    (hD : ∀ (skNat : ℕ) (cc : List Bool), cc.length = n →
      let d := desc n
      let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
      let xpub : ExtPubKey (F.Carrier d) (List Bool) := ⟨pk, cc⟩
      let children := (List.ofFn fun i : Fin (ℓ n) =>
        ckdPub (F.generator d) (hdPRFTweak F (bound n) (tweakLen n) family d) xpub
          (List.ofFn (indices n i))).filterMap fun ch? =>
        ch?.map fun ch => HDChildWord.mk (F.encode d ch.pk) ch.chainCode
      ProbComp.eval (D (encHDMultiChildSample ⟨F.encode d pk, children⟩)) = PMF.pure true) :
    distinguishingGame (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) D =
      PMF.pure true := by
  rw [distinguishingGame_eq_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw => ?_
  supp_cases hw [hdRealChildren] with ⟨skNat, -, cc, hcc, rfl⟩
  rw [BitString.eval_sampleList] at hcc
  exact hD skNat cc (BitString.length_of_mem_support_uniformList hcc)

private theorem filterMap_id_all {α : Type*} (p : α → Bool) :
    ∀ l : List (Option α), (l.filterMap id).all p = l.all (Option.all p)
  | [] => rfl
  | none :: rest => filterMap_id_all p rest
  | some x :: rest => congrArg (p x && ·) (filterMap_id_all p rest)

private theorem distinguishingGame_hdIdealChildren_all_succProbability (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (ccLen ℓ : ℕ → ℕ) (n : ℕ) (D : List Bool → ProbComp Bool)
    (pred : HDChildWord → Bool) (p : ℝ≥0)
    (hD : ∀ (parentPk : List Bool) (children : List HDChildWord),
      ProbComp.eval (D (encHDMultiChildSample ⟨parentPk, children⟩)) =
        PMF.pure (children.all pred))
    (hslot : ∀ {skNat : ℕ}, (skNat : ZMod (F.order (desc n))) ≠ 0 →
      (((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
        (BitString.uniformList (ccLen n)).map fun randCC =>
          if u == 0 ||
              u • F.generator (desc n) ==
                (skNat : ZMod (F.order (desc n))) • F.generator (desc n)
            then none
          else some (HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC)).bind
        fun opt => PMF.pure (opt.all pred)) true = (p : ℝ≥0∞)) :
    Game.succProbability (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) D) = p ^ ℓ n := by
  rw [distinguishingGame_eq_bind, hdIdealChildren]
  change Game.succProbability (PMF.bind (PMF.bind _ _) _) = p ^ ℓ n
  rw [PMF.bind_bind]
  refine Game.succProbability_bind_eq_of_support _ fun skNat hsk => ?_
  have hsk0 : (skNat : ZMod (F.order (desc n))) ≠ 0 :=
    F.natCast_ne_zero_of_mem_sampleNonzeroExp n (desc n) hsk
  rw [Game.succProbability_eq_iff_apply_true_eq, PMF.bind_map]
  let slotPMF : PMF (Option HDChildWord) :=
    (PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
      (BitString.uniformList (ccLen n)).map fun randCC =>
        if u == 0 ||
            u • F.generator (desc n) ==
              (skNat : ZMod (F.order (desc n))) • F.generator (desc n)
          then none
        else some (HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC)
  let E : Set (Option HDChildWord) := {opt | opt.all pred = true}
  have hrew : ((fun w => ProbComp.eval (D w)) ∘ fun children : Fin (ℓ n) → Option HDChildWord =>
      encHDMultiChildSample
        ⟨F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)),
          (List.ofFn children).filterMap id⟩) =
      fun children => PMF.pure (decide (∀ i, children i ∈ E)) := by
    funext children
    rw [Function.comp_apply, hD, filterMap_id_all]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq, E, Set.mem_ofPred_eq]
    exact ⟨fun h i => h (children i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩
  change ((PMF.iid slotPMF (ℓ n)).bind _) true = (p ^ ℓ n : ℝ≥0)
  rw [hrew, Probability.PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_iid_forall]
  have hone : slotPMF.toOuterMeasure E = (p : ℝ≥0∞) := by
    rw [← hslot hsk0, ← Probability.PMF.bind_pure_decide_apply_true]
    simp only [Bool.decide_coe]
    rfl
  rw [hone, ENNReal.coe_pow]

private theorem idealSlot_all_apply_true (F : PrimeOrderGroupFamily) (d : F.Desc) (ccLen : ℕ)
    (ccPred : List Bool → Bool) (r : ℝ≥0)
    (hr : ((BitString.uniformList ccLen).bind fun randCC => PMF.pure (ccPred randCC)) true =
      (r : ℝ≥0∞))
    {skNat : ℕ} (hsk0 : (skNat : ZMod (F.order d)) ≠ 0) :
    (((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
      (BitString.uniformList ccLen).map fun randCC =>
        if u == 0 || u • F.generator d == (skNat : ZMod (F.order d)) • F.generator d then none
        else some (HDChildWord.mk (F.encode d (u • F.generator d)) randCC)).bind
      fun opt => PMF.pure (opt.all fun ch => ccPred ch.chainCode)) true =
      (((2 + ((F.order d - 2 : ℕ) : ℝ≥0) * r) / F.order d : ℝ≥0) : ℝ≥0∞) := by
  set q := F.order d
  have huEq (u : ZMod q) :
      (u == 0 || u • F.generator d == (skNat : ZMod q) • F.generator d) =
        decide (u = 0 ∨ u = (skNat : ZMod q)) :=
    Bool.eq_iff_iff.mpr (by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        (F.smul_generator_injective d).eq_iff])
  simp only [pmf_norm, huEq]
  have hsplit :
      ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
        (BitString.uniformList ccLen).bind fun randCC =>
          PMF.pure ((if decide (u = 0 ∨ u = (skNat : ZMod q)) = true then none
            else some (HDChildWord.mk (F.encode d (u • F.generator d)) randCC)).all fun ch =>
            ccPred ch.chainCode)) true =
      ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
        PMF.pure (decide (u = 0 ∨ u = (skNat : ZMod q)))) true +
      ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
        PMF.pure (decide (u ≠ 0 ∧ u ≠ (skNat : ZMod q)))) true * (r : ℝ≥0∞) := by
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_congr fun u => ?_
    by_cases hu : u = 0 ∨ u = (skNat : ZMod q)
    · have hnot : ¬ (u ≠ 0 ∧ u ≠ (skNat : ZMod q)) := by tauto
      have h1 : ((BitString.uniformList ccLen).bind fun _ =>
          (PMF.pure true : PMF Bool)) true = 1 := by
        rw [PMF.bind_const, PMF.pure_apply_self]
      simp only [decide_eq_true hu, ↓reduceIte, Option.all, h1, decide_eq_false hnot,
        PMF.pure_apply, Bool.true_eq_false, mul_zero, zero_mul, add_zero]
    · have hand : u ≠ 0 ∧ u ≠ (skNat : ZMod q) := by tauto
      simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte, Option.all, hr,
        decide_eq_true hand, PMF.pure_apply, Bool.true_eq_false, mul_zero, zero_add, mul_one]
  rw [hsplit, uniform_zmod_or_eq_zero_prob hsk0, uniform_zmod_ne_zero_and_ne_prob hsk0]
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ (q : ℝ≥0∞)⁻¹, ← add_mul,
    ← div_eq_mul_inv, ENNReal.coe_div hq0]
  push_cast
  rfl

/-- Exact concrete distinguishing advantage of `hdZeroChainCodeDist` against any `family` whose
`tweakLen`-dropped outputs are all-zero. -/
theorem advantage_hdZeroChainCodeDist_eq (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ)
    (hzero : ∀ key query, key.length = n →
      (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
        (hdZeroChainCodeDist n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdZeroChainCodeDist n)) =
      1 - ((2 + ((F.order (desc n) - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹) /
        F.order (desc n)) ^ ℓ n := by
  have hreal : distinguishingGame
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
      (hdZeroChainCodeDist n) = PMF.pure true := by
    refine distinguishingGame_hdRealChildren_pure_true F desc bound tweakLen idxLen ℓ family
      indices n (hdZeroChainCodeDist n) fun skNat cc hccLen => ?_
    simp only [hdZeroChainCodeDist, decHDMultiChildSample.decode_enc, ProbComp.eval_pure]
    refine congrArg PMF.pure (List.all_eq_true.mpr fun ch hch => ?_)
    rw [List.mem_filterMap] at hch
    obtain ⟨_, hmem, hmap⟩ := hch
    rw [Option.map_eq_some_iff] at hmap
    obtain ⟨extCh, rfl, rfl⟩ := hmap
    rw [List.mem_ofFn] at hmem
    obtain ⟨i, hckd⟩ := hmem
    obtain ⟨_, _, _, hchEq⟩ := pk_ne_zero_of_ckdPub_eq_some hckd
    rw [hchEq]
    simp [hdPRFTweak, hzero cc _ hccLen]
  have hccProb :
      ((BitString.uniformList (ccLen n)).bind fun randCC =>
        PMF.pure (decide (randCC = List.replicate randCC.length false))) true =
        ENNReal.ofNNReal (((2 : ℝ≥0) ^ ccLen n)⁻¹) := by
    have hcongr :
        (BitString.uniformList (ccLen n)).map
          (fun randCC => decide (randCC = List.replicate randCC.length false)) =
        (BitString.uniformList (ccLen n)).map
          (fun randCC => decide (randCC = List.replicate (ccLen n) false)) :=
      PMF.map_congr_on_support _ _ _ fun randCC hmem => by
        rw [BitString.length_of_mem_support_uniformList hmem]
    change ((BitString.uniformList (ccLen n)).map
      fun randCC => decide (randCC = List.replicate randCC.length false)) true = _
    rw [hcongr, Probability.PMF.map_decide_eq_apply_true, BitString.uniformList_apply]
    push_cast
    simp
  have hideal := distinguishingGame_hdIdealChildren_all_succProbability F desc ccLen ℓ n
    (hdZeroChainCodeDist n)
    (fun ch => decide (ch.chainCode = List.replicate ch.chainCode.length false))
    ((2 + ((F.order (desc n) - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹) / F.order (desc n))
    (fun _ _ => by simp only [hdZeroChainCodeDist, decHDMultiChildSample.decode_enc,
      ProbComp.eval_pure])
    fun hsk0 => idealSlot_all_apply_true F (desc n) (ccLen n)
      (fun randCC => decide (randCC = List.replicate randCC.length false))
      ((2 : ℝ≥0) ^ ccLen n)⁻¹ hccProb hsk0
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- Concrete `WithinDistinguisherControl` refutation under a zero-chain-code / degenerate PRF: a
single hoisted `ControlProfile` `B` refutes any bound strictly below `hdZeroChainCodeDist`'s exact
advantage without requiring computability of `ccLen`. -/
theorem not_hdRealChildren_controlWithin_zeroChainCode :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
        (family : List Bool → List Bool → List Bool)
        (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
        {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ},
        (∀ key query, key.length = n →
          (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) →
        ε n B < 1 - ((2 + ((F.order (desc n) - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹) /
          F.order (desc n)) ^ ℓ n →
        ¬ Game.IndistinguishableWithin
            (fun A m => distinguishingGame
              (hdRealChildren F desc bound tweakLen idxLen ℓ family indices m) (A m))
            (fun A m => distinguishingGame (hdIdealChildren F desc ccLen ℓ m) (A m))
            WithinDistinguisherControl ε := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_hdZeroChainCodeDist
  exact ⟨B₀, hB₀, fun F desc bound tweakLen ccLen idxLen ℓ family indices ε n hzero hε =>
    Game.IndistinguishableWithin.not_of_lt n B₀ hdZeroChainCodeDist (hw n)
      (hε.trans_eq (advantage_hdZeroChainCodeDist_eq F desc bound tweakLen ccLen idxLen ℓ family
        indices n hzero).symm)⟩

/-- Asymptotic `ComputationallyIndistinguishable` refutation under zero-chain-code / degenerate
PRF outputs whenever `1 ≤ ℓ n`, `1 ≤ ccLen n`, `3 ≤ F.order (desc n)`, and all `n`-bit-key outputs
have zero chain codes frequently. -/
theorem not_hdRealChildren_indistinguishable_zeroChainCode (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ 1 ≤ ccLen n ∧ 3 ≤ F.order (desc n) ∧
      ∀ key query, key.length = n →
        (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) :
    ¬ ComputationallyIndistinguishable
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
        (hdIdealChildren F desc ccLen ℓ) := by
  intro hsec
  have hneg := hsec hdZeroChainCodeDist isPPT_hdZeroChainCodeDist
  refine not_negligible_of_frequently_ge (by norm_num : (1 / 6 : ℝ≥0) ≠ 0) ?_ hneg
  refine hfreq.mono fun n ⟨hℓ, hccPos, hq3, hzero⟩ => ?_
  rw [advantage_hdZeroChainCodeDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n hzero]
  set q := F.order (desc n)
  have hccInv : ((2 : ℝ≥0) ^ ccLen n)⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ≥0) ≤ 2 ^ ccLen n := by
      calc (2 : ℝ≥0) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ ccLen n := pow_le_pow_right₀ (by norm_num) hccPos
    simpa only [one_div] using inv_anti₀ (by norm_num) h2
  have hslot : (2 + ((q - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹) / q ≤ 5 / 6 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) hq3))]
    calc 2 + ((q - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹
        ≤ 2 + ((q - 2 : ℕ) : ℝ≥0) * (1 / 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hccInv zero_le)
      _ ≤ 5 / 6 * (q : ℝ≥0) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_natCast,
          Nat.cast_sub (le_trans (by decide : 2 ≤ 3) hq3)]
        push_cast
        have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq3
        linarith
  have hpow :
      ((2 + ((q - 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ ccLen n)⁻¹) / q) ^ ℓ n ≤ 5 / 6 := by
    rcases Nat.exists_eq_add_of_le' hℓ with ⟨m, hm⟩
    rw [hm, pow_add, pow_one]
    exact (mul_le_of_le_one_left zero_le
      (pow_le_one₀ zero_le
        (hslot.trans (div_le_one_of_le₀ (by norm_num) zero_le)))).trans hslot
  exact le_tsub_of_add_le_left ((add_le_add_left hpow (1 / 6)).trans_eq (by norm_num))

/-- Explicit PPT distinguisher checking whether no valid children were derived
(`s.children.isEmpty`). Breaks `tweakLen n = 0` (where zero-tweak rejection aborts every real
child) for **every** PRF family with exact advantage `1 - (2 / (F.order (desc n) : ℝ≥0)) ^ ℓ n`. -/
@[expose] def hdTweakLenZeroDist : Crypto.Distinguisher := fun _ w =>
  pure (decHDMultiChildSample.decode w).children.isEmpty

/-- `hdTweakLenZeroDist` is uniform strict PPT. -/
theorem isPPT_hdTweakLenZeroDist : IsPPT encBool hdTweakLenZeroDist :=
  isPPT_decodeTest (fun _ s => s.children.isEmpty) (by realize_ppt)

/-- **Exact `tweakLen = 0` break for EVERY `family`:** when `tweakLen n = 0`, `hdPRFTweak` outputs
`delta = 0` and `ckdPub` rejects every real child (`s.children = []`), so `hdTweakLenZeroDist`
achieves exact advantage `1 - (2 / (F.order (desc n) : ℝ≥0)) ^ ℓ n` against every PRF `family`. -/
theorem advantage_hdTweakLenZeroDist_eq (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ)
    (htweak : tweakLen n = 0) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
        (hdTweakLenZeroDist n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdTweakLenZeroDist n)) =
      1 - (2 / (F.order (desc n) : ℝ≥0)) ^ ℓ n := by
  have hisEmpty : ∀ l : List HDChildWord, l.isEmpty = l.all (fun _ => false)
    | [] => rfl
    | _ :: _ => rfl
  have hreal : distinguishingGame
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
      (hdTweakLenZeroDist n) = PMF.pure true := by
    refine distinguishingGame_hdRealChildren_pure_true F desc bound tweakLen idxLen ℓ family
      indices n (hdTweakLenZeroDist n) fun skNat cc _ => ?_
    have hnone : ∀ i : Fin (ℓ n),
        ckdPub (F.generator (desc n)) (hdPRFTweak F (bound n) (tweakLen n) family (desc n))
          ⟨(skNat : ZMod (F.order (desc n))) • F.generator (desc n), cc⟩
          (List.ofFn (indices n i)) = none := fun i => by
      simp [ckdPub, hdPRFTweak, htweak, Cslib.BitString.binaryValue]
    have hnil : ((List.ofFn fun i : Fin (ℓ n) =>
        ckdPub (F.generator (desc n)) (hdPRFTweak F (bound n) (tweakLen n) family (desc n))
          ⟨(skNat : ZMod (F.order (desc n))) • F.generator (desc n), cc⟩
          (List.ofFn (indices n i))).filterMap fun ch? =>
        ch?.map fun ch => HDChildWord.mk (F.encode (desc n) ch.pk) ch.chainCode) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ch? hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, rfl⟩ := hmem
      simp [hnone i]
    simp only [hdTweakLenZeroDist, decHDMultiChildSample.decode_enc, ProbComp.eval_pure, hnil,
      List.isEmpty_nil]
  have hfalseProb :
      ((BitString.uniformList (ccLen n)).bind fun _ => PMF.pure false) true =
        ((0 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_const, PMF.pure_apply]
    simp
  have hideal := distinguishingGame_hdIdealChildren_all_succProbability F desc ccLen ℓ n
    (hdTweakLenZeroDist n) (fun _ => false) (2 / (F.order (desc n) : ℝ≥0))
    (fun _ children => by
      simp only [hdTweakLenZeroDist, decHDMultiChildSample.decode_enc, ProbComp.eval_pure,
        hisEmpty children])
    fun hsk0 => by
      simpa only [mul_zero, add_zero] using
        idealSlot_all_apply_true F (desc n) (ccLen n) (fun _ => false) 0 hfalseProb hsk0
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- Concrete `WithinDistinguisherControl` refutation when `tweakLen n = 0` for any PRF `family`:
a single hoisted `ControlProfile` `B` refutes any bound
`< 1 - (2 / (F.order (desc n) : ℝ≥0)) ^ ℓ n`. -/
theorem not_hdRealChildren_controlWithin_tweakLenZero :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
        (family : List Bool → List Bool → List Bool)
        (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
        {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ},
        tweakLen n = 0 → ε n B < 1 - (2 / (F.order (desc n) : ℝ≥0)) ^ ℓ n →
        ¬ Game.IndistinguishableWithin
            (fun A m => distinguishingGame
              (hdRealChildren F desc bound tweakLen idxLen ℓ family indices m) (A m))
            (fun A m => distinguishingGame (hdIdealChildren F desc ccLen ℓ m) (A m))
            WithinDistinguisherControl ε := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_hdTweakLenZeroDist
  exact ⟨B₀, hB₀, fun F desc bound tweakLen ccLen idxLen ℓ family indices ε n htweak hε =>
    Game.IndistinguishableWithin.not_of_lt n B₀ hdTweakLenZeroDist (hw n)
      (hε.trans_eq (advantage_hdTweakLenZeroDist_eq F desc bound tweakLen ccLen idxLen ℓ family
        indices n htweak).symm)⟩

/-- Asymptotic `ComputationallyIndistinguishable` refutation when `tweakLen n = 0`, `1 ≤ ℓ n`, and
`3 ≤ F.order (desc n)` hold frequently, valid for **every** PRF `family`. -/
theorem not_hdRealChildren_indistinguishable_tweakLenZero (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hfreq : ∃ᶠ n in Filter.atTop, tweakLen n = 0 ∧ 1 ≤ ℓ n ∧ 3 ≤ F.order (desc n)) :
    ¬ ComputationallyIndistinguishable
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
        (hdIdealChildren F desc ccLen ℓ) := by
  intro hsec
  have hneg := hsec hdTweakLenZeroDist isPPT_hdTweakLenZeroDist
  refine not_negligible_of_frequently_ge (by norm_num : (1 / 3 : ℝ≥0) ≠ 0) ?_ hneg
  refine hfreq.mono fun n ⟨htweak, hℓ, hq3⟩ => ?_
  rw [advantage_hdTweakLenZeroDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n htweak]
  have hdiv : (2 : ℝ≥0) / F.order (desc n) ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hq3)
  have hpow : ((2 : ℝ≥0) / F.order (desc n)) ^ ℓ n ≤ 2 / 3 := by
    rcases Nat.exists_eq_add_of_le' hℓ with ⟨m, hm⟩
    rw [hm, pow_add, pow_one]
    exact (mul_le_of_le_one_left zero_le
      (pow_le_one₀ zero_le
        (hdiv.trans (div_le_one_of_le₀ (by norm_num) zero_le)))).trans hdiv
  exact le_tsub_of_add_le_left ((add_le_add_left hpow (1 / 3)).trans_eq (by norm_num))

end WordSeparations

end Cslib.Crypto.Protocols.HDWallet
