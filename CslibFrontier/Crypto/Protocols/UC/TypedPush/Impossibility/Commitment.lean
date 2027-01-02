/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentDefs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentBinding
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentLaws

/-!
# Canetti-Fischlin Plain-Model Impossibility in `UC.TypedPush`

This module lifts the plain-model UC bit-commitment impossibility results of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/Commitment.lean` and
`CslibFrontier/Crypto/Protocols/UC/Impossibility/CommitmentConcrete.lean` into the statically typed
single-token push runtime `Cslib.Crypto.Protocols.UC.TypedPush` (original library adaptation;
background context: [CanettiFischlin2001], Theorem 6, and [Canetti2020]), building on
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentDefs.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentStep.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentLaws.lean`, and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentBinding.lean`.

It provides both layers:

1. **Pull-bridge concrete trade-off:**
   `acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin` is the pull-bridge analogue of
   `acceptProb_add_le_of_indistinguishableWithin` for `ucTypedPushGame`, proved via
   `acceptProb_add_le_one_add_advantage` under fixed `(κ, z)` scheduler fuel hypotheses meeting
   `ucPullBridgeFuel 4 _`.
2. **Native push-semantics impossibility:** combines the ideal-world binding inequality
   `succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one` (for *every* native push
   adversary `S₀`, without call, cascade, or fuel hypotheses) with the execution laws to derive the
   quantitative trade-off plus concrete and asymptotic impossibility theorems for
   `ucPushProtocol scheme.toProtocol C` vs. `ucPushProtocol fcom.toProtocol C` under
   `PushEmulatesDummyWithin`, `PushEmulatesWithin`, and `PushEmulates`.

## Model and scope

This is an adaptation and special case of [CanettiFischlin2001], Theorem 6, in the **statistical,
unbounded-local-computation, call-bounded, single-token push runtime** with fixed static port
wiring (not Canetti's PPT ITM UC model). In particular:
- `PlainCommitmentScheme` sends exactly one commitment message and one opening message;
- budgets count sampling calls, external queries, reply-cascade rounds, and environment emissions,
  not Turing-machine or Word-RAM running time;
- the native push impossibility results allow *independent* simulators `S₁` (for `C = {1}`) and
  `S₀` (for `C = {0}`), and allow `S₁` and `S₀` to yield or halt freely, while still fixing each
  simulator before the environment is chosen (environment-dependent simulators are not covered);
- the asymptotic result assumes `1 + c ≤ scheme.acceptProb κ false + scheme.acceptProb κ true`
  eventually for a constant `c > 0`.

## Main results

* `acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin`:
  pull-bridge concrete trade-off for `ucTypedPushGame`.
* `Cslib.Crypto.Protocols.UC.TypedPush.acceptProb_add_le_one_add_pushAdvantage`: quantitative
  native `UC.TypedPush` Canetti-Fischlin trade-off.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_pushEmulatesDummyWithin_fcom`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_pushEmulatesWithin_fcom`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_pushEmulates_fcom`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_pushEmulates_fcom_of_perfectlyComplete`: concrete and
  asymptotic native `UC.TypedPush` impossibility of plain-model UC bit commitment.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2
  and Theorem 6 (background inspiration for this narrower statistical, call-bounded adaptation).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and single-token push
  activation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Pull-bridge concrete trade-off (`ucTypedPushGame`) -/

section PullBridgeConcrete

private theorem isQueryBounded_ext_corruptReceiverEnv {CommitMsg OpenMsg : Type}
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptReceiverEnv scheme b κ z) 4 := by
  rw [show (4 : ℕ) = 1 + (1 + (1 + (1 + 0))) from rfl]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try exact .pure _ _
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun r₂ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact .pure _ _
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

private theorem isQueryBounded_ext_corruptCommitterEnv {CommitMsg OpenMsg : Type}
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptCommitterEnv S₁ b κ z) 4 := by
  simp only [corruptCommitterEnv, corruptCommitterPrefix]
  rw [show (4 : ℕ) = (0 + 1) + (1 + (0 + (1 + 1))) from rfl]
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun x => ?_).bind fun pre => ?_
  · rcases x with ⟨⟨r₁, _⟩, _⟩
    rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> try exact .pure _ _
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  · rcases pre with _ | ⟨st₁, recDel₁⟩
    · exact .pure _ _
    · refine (ProbOracleComp.IsQueryBounded.query _).bind fun recOut => ?_
      split_ifs <;> try exact .pure _ _
      refine (ProbOracleComp.IsQueryBounded.sample _).bind fun r₂ => ?_
      rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact .pure _ _
      exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- Pull-bridge analogue of `acceptProb_add_le_of_indistinguishableWithin` for `ucTypedPushGame`,
proved via `acceptProb_add_le_one_add_advantage` under fixed `(κ, z)` scheduler fuel hypotheses
meeting `ucPullBridgeFuel 4 _`, since `corruptReceiverEnv` and `corruptCommitterEnv` issue at most
`4` external queries unconditionally. -/
theorem acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg} {κ pV tS tS₀ : ℕ} (z : List Bool)
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (hS : (S₁ κ {1}).IsBounded tS)
    (hS₀ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle q).run s) tS₀)
    {fuel₁R fuel₁I fuel₀R fuel₀I : ℕ → List Bool → ℕ}
    (hf₁R : ucPullBridgeFuel 4 1 ≤ fuel₁R κ z)
    (hf₁I : ucPullBridgeFuel 4 tS ≤ fuel₁I κ z)
    (hf₀R : ucPullBridgeFuel 4 1 ≤ fuel₀R κ z)
    (hf₀I : ucPullBridgeFuel 4 tS₀ ≤ fuel₀I κ z)
    {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuel₁R)
      (ucTypedPushGame fcom.toProtocol S₁ fuel₁I)
      (fun κ' q test => test.corrupted = {1} ∧ test.aux = z ∧ ucWithinCalls κ' q test) ε₁)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuel₀R)
      (ucTypedPushGame fcom.toProtocol S₀ fuel₀I)
      (fun κ' q test => test.corrupted = {0} ∧ test.aux = z ∧ ucWithinCalls κ' q test) ε₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by
  have hD : ∀ (C : Finset (Fin 2)) q s,
      ProbOracleComp.IsQueryBounded (((dummyAdversary 2
        (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) κ C).handle q).run s) 1 :=
    fun _ q s => by
      dsimp only [dummyAdversary, Machine.id, StateT.lift, StateT.run]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr q))
  have h1Eq (b : Bool) :
      Game.advantage
        (UC.exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptReceiverEnv scheme b) κ z).eval
        (UC.exec fcom.toProtocol S₁ {1} (corruptReceiverEnv scheme b) κ z).eval ≤
        ε₁ κ (pV + 4) := by
    have hZ := isQueryBounded_corruptReceiverEnv hV b z
    have hZE := isQueryBounded_ext_corruptReceiverEnv scheme b κ z
    have ht := h1 κ (pV + 4) ⟨{1}, corruptReceiverEnv scheme b, z⟩ ⟨rfl, rfl, hZ⟩
    rw [ucTypedPushGame_eq_ucGame _ _ _ hZE (hD {1}) hf₁R,
      ucTypedPushGame_eq_ucGame _ _ _ hZE
        (fun q s => (hS.2 q s).of_le fun q' => by cases q' <;> simp) hf₁I] at ht
    exact ht
  have h0Eq (b : Bool) :
      Game.advantage
        (UC.exec scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptCommitterEnv S₁ b) κ z).eval
        (UC.exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ b) κ z).eval ≤
        ε₀ κ (3 * tS + 4) := by
    have hZ := isQueryBounded_corruptCommitterEnv hS b z
    have hZE := isQueryBounded_ext_corruptCommitterEnv S₁ b κ z
    have ht := h0 κ (3 * tS + 4) ⟨{0}, corruptCommitterEnv S₁ b, z⟩ ⟨rfl, rfl, hZ⟩
    rw [ucTypedPushGame_eq_ucGame _ _ _ hZE (hD {0}) hf₀R,
      ucTypedPushGame_eq_ucGame _ _ _ hZE hS₀ hf₀I] at ht
    exact ht
  have htr := acceptProb_add_le_one_add_advantage scheme S₁ S₀ κ z
  have hrF := h1Eq false
  have hrT := h1Eq true
  have hcF := h0Eq false
  have hcT := h0Eq true
  calc
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
        1 + ε₁ κ (pV + 4) + ε₁ κ (pV + 4) + ε₀ κ (3 * tS + 4) + ε₀ κ (3 * tS + 4) :=
      htr.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT)
    _ = 1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by ring

end PullBridgeConcrete

/-! ### Quantitative trade-off and impossibility theorems in `UC.TypedPush` -/

section Impossibility

variable {CommitMsg OpenMsg : Type} [DecidableEq CommitMsg] [DecidableEq OpenMsg]

/-- **Native `UC.TypedPush` Canetti-Fischlin Quantitative Trade-Off** (adapted from
[CanettiFischlin2001], Theorem 6): for any plain-model scheme, any native push simulator `S₁`
(`C = {1}`) with cascade budget `t₁ κ`, and *any* native push simulator `S₀` (`C = {0}`, no budget
needed), at any `fuel₁ ≥ pushExecFuel 4 (t₁ κ)` and any `fuel₀ ≥ pushExecFuel 4 0`,
`scheme.acceptProb κ false + scheme.acceptProb κ true` is bounded by `1` plus the four
`pushAdvantage` terms on `pushCorruptReceiverEnv` and `pushCorruptCommitterEnv`. -/
theorem acceptProb_add_le_one_add_pushAdvantage
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ S₀ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₀ : ℕ}
    (hC₁ : (S₁ κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) (t₁ κ))
    (hf₁ : pushExecFuel 4 (t₁ κ) ≤ fuel₁) (hf₀ : pushExecFuel 4 0 ≤ fuel₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 +
      pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
        (pushDummyAdversary _ _) S₁ (pushCorruptReceiverEnv scheme false) κ z fuel₁ +
      pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
        (pushDummyAdversary _ _) S₁ (pushCorruptReceiverEnv scheme true) κ z fuel₁ +
      pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
        (pushDummyAdversary _ _) S₀ (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) false)
        κ z fuel₀ +
      pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
        (pushDummyAdversary _ _) S₀ (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) true)
        κ z fuel₀ := by
  have hbit (b : Bool) :
      scheme.acceptProb κ b ≤
        Game.succProbability (pushExec (ucPushProtocol fcom.toProtocol {0}) S₀
          (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b) κ z fuel₀).eval +
        pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
          (pushDummyAdversary _ _) S₁ (pushCorruptReceiverEnv scheme b) κ z fuel₁ +
        pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
          (pushDummyAdversary _ _) S₀ (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b)
          κ z fuel₀ := by
    have hf₁0 : pushExecFuel 4 0 ≤ fuel₁ := (pushExecFuel_mono le_rfl (Nat.zero_le _)).trans hf₁
    rw [PlainCommitmentScheme.acceptProb,
      ← eval_pushExec_real_pushCorruptReceiverEnv scheme b κ z hf₁0, pushAdvantage, pushAdvantage]
    rw [eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom scheme S₁ t₁ b κ z z hC₁ hf₀ hf₁,
      add_right_comm]
    refine (Game.succProbability_le_add_of_advantage_le
      (g₁ := (pushExec (ucPushProtocol fcom.toProtocol {1}) S₁
        (pushCorruptReceiverEnv scheme b) κ z fuel₁).eval) le_rfl).trans ?_
    exact add_le_add (Game.succProbability_le_add_of_advantage_le le_rfl) le_rfl
  have hF := hbit false
  have hT := hbit true
  have hideal := succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one
    (pullOfPushSim S₁ t₁) S₀ κ z fuel₀
  rw [← NNReal.coe_le_coe] at hF hT hideal ⊢
  push_cast at hF hT hideal ⊢
  linarith

private theorem acceptProb_add_le_of_sim_bounds
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    {S₁ S₀ : PushCommitmentSim CommitMsg OpenMsg} {pD₁ pD₀ : Polynomial ℕ}
    (hS₁ : S₁.PolyBounded pD₁) (κ : ℕ) {δ₁ δ₀ : ℝ≥0}
    (hadv₁ : ∀ (Z : PushEnvironment _ _ _ _), Z.PolyBounded (pV + 4) →
      pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
        (pushDummyAdversary _ _) S₁ Z κ [] (pushExecFuel ((pV + 4).eval κ) (pD₁.eval κ)) ≤ δ₁)
    (hadv₀ : ∀ (Z : PushEnvironment _ _ _ _), Z.PolyBounded (2 * pushSimToPullPoly pD₁ + 4) →
      pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
        (pushDummyAdversary _ _) S₀ Z κ []
        (pushExecFuel ((2 * pushSimToPullPoly pD₁ + 4).eval κ) (pD₀.eval κ)) ≤ δ₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤ 1 + 2 * δ₁ + 2 * δ₀ := by
  let f₁ := pushExecFuel ((pV + 4).eval κ) (pD₁.eval κ)
  let f₀ := pushExecFuel ((2 * pushSimToPullPoly pD₁ + 4).eval κ) (pD₀.eval κ)
  have hf₁ : pushExecFuel 4 (pD₁.eval κ) ≤ f₁ :=
    pushExecFuel_mono
      (by
        simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
        omega)
      le_rfl
  have hf₀ : pushExecFuel 4 0 ≤ f₀ :=
    pushExecFuel_mono
      (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        omega)
      (Nat.zero_le _)
  grw [acceptProb_add_le_one_add_pushAdvantage scheme S₁ S₀ pD₁.eval κ [] (hS₁ κ).2 hf₁ hf₀,
    hadv₁ _ (pushCorruptReceiverEnv_polyBounded hV false),
    hadv₁ _ (pushCorruptReceiverEnv_polyBounded hV true),
    hadv₀ _ (pushCorruptCommitterEnv_polyBounded
      (fun κ' => pullOfPushSim_polyBounded hS₁ κ' {1}) false),
    hadv₀ _ (pushCorruptCommitterEnv_polyBounded
      (fun κ' => pullOfPushSim_polyBounded hS₁ κ' {1}) true)]
  exact le_of_eq (by ring)

/-- **Concrete Native Push Impossibility against `pushDummyAdversary`:** if `scheme.verify` has
polynomial call budget `pV` and at `κ` the error bounds `ε₁, ε₀` leave a positive completeness gap
above `1 + 2 * ε₁ (pV + 4) κ + 2 * ε₀ (2 * pushSimToPullPoly pD₁ + 4) κ`, then `scheme.toProtocol`
cannot `PushEmulatesDummyWithin` `fcom.toProtocol` at both `C = {1}` and `C = {0}`. -/
theorem not_pushEmulatesDummyWithin_fcom
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (pD₁ pD₀ : Polynomial ℕ) (ε₁ ε₀ : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * ε₁ (pV + 4) κ + 2 * ε₀ (2 * pushSimToPullPoly pD₁ + 4) κ <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ (PushEmulatesDummyWithin (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) pD₁ ε₁ ∧
      PushEmulatesDummyWithin (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0}) pD₀ ε₀) := by
  rintro ⟨⟨S₁, hS₁, hadv₁⟩, ⟨S₀, _, hadv₀⟩⟩
  exact not_lt_of_ge (acceptProb_add_le_of_sim_bounds hV (S₀ := S₀) (pD₀ := pD₀) hS₁ κ
    (fun Z hZ => hadv₁ Z (pV + 4) hZ κ [] _ le_rfl)
    (fun Z hZ => hadv₀ Z (2 * pushSimToPullPoly pD₁ + 4) hZ κ [] _ le_rfl)) hgap

/-- **Concrete Native Push Impossibility (`PushEmulatesWithin`):** follows immediately from
`not_pushEmulatesDummyWithin_fcom` via `PushEmulatesWithin.pushEmulatesDummyWithin`. -/
theorem not_pushEmulatesWithin_fcom
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (g₁ g₀ : Polynomial ℕ) (ε₁ ε₀ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * ε₁ 0 (pV + 4) κ + 2 * ε₀ 0 (2 * pushSimToPullPoly g₁ + 4) κ <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ (PushEmulatesWithin (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) g₁ ε₁ ∧
      PushEmulatesWithin (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0}) g₀ ε₀) :=
  fun ⟨h₁, h₀⟩ => not_pushEmulatesDummyWithin_fcom hV g₁ g₀ (ε₁ 0) (ε₀ 0) κ hgap
    ⟨h₁.pushEmulatesDummyWithin, h₀.pushEmulatesDummyWithin⟩

/-- **Canetti-Fischlin Impossibility in Native `UC.TypedPush` (special case of
[CanettiFischlin2001], Theorem 6):** no plain-model single-commit single-open commitment scheme
with polynomial-call-bounded verification and eventual completeness sum `≥ 1 + c` (`0 < c`) can
satisfy `PushEmulates` against `fcom` at both `C = {1}` and `C = {0}` (statistical, call-bounded,
unbounded-local-computation single-token push runtime). -/
theorem not_pushEmulates_fcom
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ (PushEmulates (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) ∧
      PushEmulates (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0})) := by
  rintro ⟨h₁, h₀⟩
  obtain ⟨S₁, pD₁, hS₁, hsim₁⟩ := (pushEmulates_iff_pushEmulatesDummy _ _).mp h₁
  obtain ⟨S₀, pD₀, _, hsim₀⟩ := (pushEmulates_iff_pushEmulatesDummy _ _).mp h₀
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim₁ (pV + 4)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim₀ (2 * pushSimToPullPoly pD₁ + 4)
  have ht : Filter.Tendsto (fun κ => 2 * ε₁ κ + 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.const_mul 2).add (hε₀_neg.const_mul 2)) 0
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  have hle := acceptProb_add_le_of_sim_bounds hV (S₀ := S₀) (pD₀ := pD₀) hS₁ κ
    (fun Z hZ => hε₁ Z hZ κ [] _ le_rfl)
    (fun Z hZ => hε₀ Z hZ κ [] _ le_rfl)
  rw [add_assoc] at hle
  exact not_lt_of_ge (hκ_complete.trans hle) (add_lt_add_right hκ_lt 1)

/-- **Native `UC.TypedPush` Impossibility for Perfectly Complete Schemes:** no perfectly complete
plain-model commitment scheme with polynomial-call-bounded verification can `PushEmulates` `fcom` at
both `C = {1}` and `C = {0}`. -/
theorem not_pushEmulates_fcom_of_perfectlyComplete
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (hcomplete : scheme.PerfectlyComplete) :
    ¬ (PushEmulates (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) ∧
      PushEmulates (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0})) :=
  not_pushEmulates_fcom hV (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => by
    rw [hcomplete κ false, hcomplete κ true])

end Impossibility

/-! ### Inline non-vacuity and boundary witnesses -/

section Witnesses

private def trivialScheme : PlainCommitmentScheme Bool Unit where
  commit _ b := pure (b, ())
  verify _ c _ := pure (some c)

-- Non-vacuity: the trivial perfectly complete plain-model scheme satisfies the hypotheses of
-- `not_pushEmulates_fcom_of_perfectlyComplete` and cannot push-emulate `fcom` on `{1}` and `{0}`.
private example :
    ¬ (PushEmulates (ucPushProtocol trivialScheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) ∧
      PushEmulates (ucPushProtocol trivialScheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0})) :=
  not_pushEmulates_fcom_of_perfectlyComplete (pV := 0)
    (fun _ _ _ => by
      simp only [Polynomial.eval_zero]
      exact .pure _ 0) fun _ b => by
    simp [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, trivialScheme,
      Game.succProbability]

-- Boundary witness: a native push simulator that immediately halts on every activation satisfies
-- `eval_pushExec_fcom_pushCorruptReceiverEnv` and causes `pushCorruptReceiverEnv` to decide
-- `false` identically in both push and pull executions.
private example (b : Bool) (κ : ℕ) (z : List Bool) :
    let sHalt : PushCommitmentSim Bool Unit :=
      fun _ => PushComponent.stateless fun _ => .halt
    (pushExec (ucPushProtocol fcom.toProtocol {1}) sHalt
      (pushCorruptReceiverEnv trivialScheme b) κ z (pushExecFuel 4 0)).eval = PMF.pure false := by
  intro sHalt
  have hC : (sHalt κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) 0 :=
    ⟨fun _ _ => True, fun _ _ => trivial, fun {_ s inp out s'} _ hm => by
      have hm' : (out, s') = (.halt, s) := by
        change (out, s') ∈ (ProbComp.eval (pure (PushOutcome.halt, s))).support at hm
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
        exact hm
      rcases hm' with ⟨rfl, rfl⟩
      cases inp.1 <;> simp [pushAdvCascadeSpec]⟩
  have hrun :
      (Machine.closeProgram (fcomCommittedView.runFrom
        (pure (Sum.inl none, ()) :
          ProbOracleComp (UC.netSpec (UC.RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
            (UC.RoutedNetR CommitmentOutput (Option CommitmentOutput)))
            ((Option CommitmentOutput ⊕ PlainNetR Bool Unit) × Unit))
        (false : fcomCommittedView.State))).eval =
      PMF.pure ((Sum.inl none, ()), (false : fcomCommittedView.State)) :=
    (congrArg (fun q => (Machine.closeProgram q).eval)
      (Machine.runFrom_pure fcomCommittedView (Sum.inl none, ()) false)).trans
      (by
        rw [Machine.closeProgram_pure, ProbComp.eval_pure]
        rfl)
  rw [eval_pushExec_fcom_pushCorruptReceiverEnv trivialScheme sHalt (fun _ => 0) b κ z hC le_rfl,
    exec_fcom_corruptReceiverEnv_eq]
  simp only [simulatedTranscriptGame, simCommit, pullOfPushSim, pullOfPushAdvLoop?, sHalt,
    PushComponent.stateless, PushComponent.ofPure, StateT.run, ProbOracleComp.sample,
    OracleComp.substitute_pure, pure_bind, map_pure, Option.getD_none, ProbComp.eval_bind]
  change ((Machine.closeProgram (fcomCommittedView.runFrom
      (pure (Sum.inl none, ())) (false : fcomCommittedView.State))).eval.bind _) = PMF.pure false
  rw [hrun]
  exact (PMF.pure_bind ((Sum.inl none, ()), (false : fcomCommittedView.State)) _).trans
    (ProbComp.eval_pure false)

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
