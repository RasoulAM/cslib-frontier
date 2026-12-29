/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security and leakage refutations for OT combiners

This module lifts the exact semi-honest privacy and impossibility results from
`CslibFrontier/Crypto/Protocols/MPC/OTCombiner.lean` into concrete
`Game.IndistinguishableWithin` security bounds and protocol-level attacks over the shared
`m`-party `jointIdealGame` / `jointRealGame` interface of
`CslibFrontier/Crypto/Protocols/MPC/Advantage/Concrete.lean`.

* **Positive `0`-error bounds:** `robust23OTBatchProtocol` (under `AtMostOneFaulty mode`) achieves
  `Game.IndistinguishableWithin` with concrete error `0` over any resource predicate `Within`
  between `jointIdealGame` and `jointRealGame`, as well as `0`-error real-vs-real input privacy
  for agreeing functionality evaluations.
* **Protocol-level advantage-`1` attacks and simulator impossibility (`< 1 / 2`):** lifting
  `rcOfSCExtractChoice`, `senderBatchExtractUnchosen`, and `scOfRCExtractUnchosen` gives explicit
  computable distinguishers achieving exact advantage `1` on real protocol executions of
  `rcOfSCProtocol 1 (ZMod 2)`, `senderBatchOTCombiner Bool false true 1 (ZMod 2)`, and
  `scOfRCProtocol 1 (ZMod 2)`, refuting `Game.IndistinguishableWithin` against any coalition
  simulator below `1 / 2` whenever `Within` admits the single corresponding distinguisher.

## Scope

* **Ideal leaky-oracle hybrid model and uncertified simulator (`#5293`):** the positive security
  bounds hold in the ideal leaky-oracle hybrid model `otBehaviorWorld` against passive/semi-honest
  leakage (`OTLeakage`, `AtMostOneFaulty`) for an unrestricted `noncomputable` `ProbComp`
  coalition simulator `S` without a polynomial-time efficiency certificate (`#5293`). Active
  corruption and adaptive security remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.rcOfSCChoiceDistinguisher`: computable corrupt-sender distinguisher
  lifting `rcOfSCExtractChoice`.
* `Cslib.Crypto.Protocols.MPC.senderBatchUnchosenDistinguisher`: computable corrupt-receiver
  distinguisher lifting `senderBatchExtractUnchosen`.
* `Cslib.Crypto.Protocols.MPC.scOfRCUnchosenDistinguisher`: computable corrupt-receiver
  distinguisher lifting `scOfRCExtractUnchosen`.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_robust23OTBatchProtocol`: concrete `0`-error
  semi-honest privacy of `robust23OTBatchProtocol` under `AtMostOneFaulty mode`.
* `Cslib.Crypto.Protocols.MPC.inputIndistinguishableWithin_robust23OTBatchProtocol`: concrete
  `0`-error real-vs-real input indistinguishability for `robust23OTBatchProtocol`.
* `Cslib.Crypto.Protocols.MPC.advantage_rcOfSCReal_extractChoice_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_rcOfSCProtocol`: advantage-`1` real
  attack and `< 1 / 2` impossibility for `rcOfSCProtocol` under a `.receiverLeaky` candidate.
* `Cslib.Crypto.Protocols.MPC.advantage_senderBatchReal_extractUnchosen_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_senderBatchOTCombiner`: advantage-`1`
  real attack and `< 1 / 2` impossibility for `senderBatchOTCombiner` when both candidates leak
  to the receiver.
* `Cslib.Crypto.Protocols.MPC.advantage_scOfRCReal_extractUnchosen_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_scOfRCProtocol`: advantage-`1` real
  attack and `< 1 / 2` impossibility for `scOfRCProtocol` under a `.senderLeaky` candidate.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability
open scoped NNReal

/-! ### Positive `0`-error concrete bounds for `robust23OTBatchProtocol` -/

/-- Under `AtMostOneFaulty mode`, `robust23OTBatchProtocol` achieves `0`-error
`Game.IndistinguishableWithin` realizing `batchOTFunctionality k R` in the ideal
`otBehaviorWorld` hybrid model with an uncertified `noncomputable` `ProbComp` simulator
(`#5293`). -/
theorem indistinguishableWithin_robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode)
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      JointDistinguisher _ _ _ _ I → Prop) :
    ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality k R) I (S I) x)
        (jointRealGame (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode) I x)
        (Within I) (fun _ _ => 0) := by
  obtain ⟨S, hS⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol k R mode hfault
  exact ⟨S, fun I x => perfectSemiHonestPrivate_indistinguishableWithin hS I (Within I) x⟩

/-- Under `AtMostOneFaulty mode`, real executions of `robust23OTBatchProtocol` in
`otBehaviorWorld` on `x₀` and `x₁` are `0`-indistinguishable
whenever `I.restrict x₀ = I.restrict x₁` and `batchOTAnswer x₀ = batchOTAnswer x₁` (`#5293`). -/
theorem inputIndistinguishableWithin_robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode)
    {Resource : Type*} (I : Finset (Fin 2)) (Within : ℕ → Resource → _ → Prop)
    {x₀ x₁ : (i : Fin 2) → (batchOTSpec k R).Query () i}
    (hres : I.restrict x₀ = I.restrict x₁) (hans : batchOTAnswer x₀ = batchOTAnswer x₁) :
    Game.IndistinguishableWithin
      (jointRealGame (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode) I x₀)
      (jointRealGame (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode) I x₁)
      Within (fun _ _ => 0) := by
  obtain ⟨S, hS⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol k R mode hfault
  exact inputIndistinguishableWithin_of_perfectSemiHonestPrivate hS I Within hres
    (by simp [batchOTFunctionality, Functionality.ofDeterministic, hans])

/-! ### Protocol-level advantage-`1` attacks and simulator impossibility -/

private theorem advantage_jointRealGame_eq_one_of_extract {spec : MultiOracleSpec}
    {sc : Schedule 2 spec} {Coins In Out : Fin 2 → Type}
    (proto : Protocol 2 spec sc In Coins Out) (W : MultiOracleWorld spec) (I : Finset (Fin 2))
    (x₀ x₁ : (i : Fin 2) → In i) {α : Type}
    (extract : ((i : I) → PartyView In Coins sc i) → α)
    (D : JointDistinguisher sc In Coins Out I) {a₀ a₁ : α}
    (hD0 : ∀ r, extract r.1 = a₀ → D r = pure false)
    (hD1 : ∀ r, extract r.1 = a₁ → D r = pure true)
    (hext0 : ∀ y ∈ ((proto.realJoint W I x₀).map (extract ∘ Prod.fst)).support, y = a₀)
    (hext1 : ∀ y ∈ ((proto.realJoint W I x₁).map (extract ∘ Prod.fst)).support, y = a₁)
    (n : ℕ) :
    Game.advantage (jointRealGame proto W I x₀ D n) (jointRealGame proto W I x₁ D n) = 1 := by
  refine Game.advantage_eq_one_of_support (b₁ := false) (b₂ := true) (by decide)
    (fun b hb => by
      supp_cases hb [jointRealGame] with ⟨r, hr, hDb⟩
      simpa [hD0 r (hext0 _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩))] using hDb)
    (fun b hb => by
      supp_cases hb [jointRealGame] with ⟨r, hr, hDb⟩
      simpa [hD1 r (hext1 _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩))] using hDb)

private theorem not_batchOT_indistinguishableWithin_of_extract {spec : MultiOracleSpec}
    {sc : Schedule 2 spec} {Coins : Fin 2 → Type}
    {proto : Protocol 2 spec sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ())}
    {W : MultiOracleWorld spec} {I₀ : Finset (Fin 2)}
    {x₀ x₁ : (i : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () i}
    {D : JointDistinguisher sc _ Coins _ I₀}
    (hx : I₀.restrict x₀ = I₀.restrict x₁) (hans : batchOTAnswer x₀ = batchOTAnswer x₁)
    (hadv : ∀ n, Game.advantage (jointRealGame proto W I₀ x₀ D n)
      (jointRealGame proto W I₀ x₁ D n) = 1)
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource → JointDistinguisher sc _ Coins _ I → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hD : Within I₀ n₀ r₀ D) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator sc _ Coins _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame proto W I x) (Within I) ε := by
  rintro ⟨S, hS⟩
  have hid : jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I₀ (S I₀) x₀ D n₀ =
      jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I₀ (S I₀) x₁ D n₀ := by
    simp [jointIdealGame, idealJoint, batchOTFunctionality, Functionality.ofDeterministic,
      hx, hans]
  have hbad : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (jointRealGame proto W I₀ x₀ D n₀)
        (jointRealGame proto W I₀ x₁ D n₀) := by
    rw [hadv n₀]
    have hsum := add_lt_add hε hε
    norm_num at hsum
    exact hsum
  exact Game.IndistinguishableWithin.not_of_agreeing_ideal_lt n₀ r₀ D hD hid hbad
    ⟨hS I₀ x₀, hS I₀ x₁⟩

/-- Computable corrupt-sender distinguisher for `rcOfSCProtocol 1 (ZMod 2)` returning whether
`rcOfSCExtractChoice` recovers choice bit `true`. -/
@[expose] def rcOfSCChoiceDistinguisher :
    JointDistinguisher
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
          (receiverOTSchedule Bool false true 1 (ZMod 2)))
        (singleOTSchedule Unit () 1 (ZMod 2)))
      ((batchOTSpec 1 (ZMod 2)).Query ())
      (Schedule.ComposedCoins (fun _ =>
        Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2))
          (receiverOTCoins 1 (ZMod 2)) (receiverOTSchedule Bool false true 1 (ZMod 2)))
        (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
      ((batchOTSpec 1 (ZMod 2)).Answer ()) {0} :=
  fun r => pure (match rcOfSCExtractChoice r.1 with | some b => b | none => false)

/-- Exact advantage-`1` real attack on `rcOfSCProtocol 1 (ZMod 2)` when candidate `false` is
`.receiverLeaky` and candidate `true` is `.ideal`. -/
theorem advantage_rcOfSCReal_extractChoice_eq_one (n : ℕ) :
    Game.advantage
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => false) rcOfSCChoiceDistinguisher n)
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => true) rcOfSCChoiceDistinguisher n) = 1 :=
  advantage_jointRealGame_eq_one_of_extract _ _ _ _ _ rcOfSCExtractChoice
    rcOfSCChoiceDistinguisher
    (fun r hr => by simp [rcOfSCChoiceDistinguisher, hr])
    (fun r hr => by simp [rcOfSCChoiceDistinguisher, hr])
    (rcOfSC_extractChoice _) (rcOfSC_extractChoice _) n

/-- Concrete protocol-level impossibility for `rcOfSCProtocol 1 (ZMod 2)`: no coalition simulator
achieves `ε < 1 / 2` under any `Within` admitting `rcOfSCChoiceDistinguisher`. -/
theorem not_indistinguishableWithin_rcOfSCProtocol
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      JointDistinguisher _ _ _ _ I → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hD : Within {0} n₀ r₀ rcOfSCChoiceDistinguisher) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) I x)
        (Within I) ε :=
  not_batchOT_indistinguishableWithin_of_extract
    (rcOfSCInput_restrict_zero _ _) (rcOfSCInput_answer_eq _ _)
    advantage_rcOfSCReal_extractChoice_eq_one Within hD hε

/-- Computable corrupt-receiver distinguisher for `senderBatchOTCombiner` testing whether
`senderBatchExtractUnchosen` recovers unchosen message `1 : ZMod 2`. -/
@[expose] def senderBatchUnchosenDistinguisher :
    JointDistinguisher
      (Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
        (singleOTSchedule Unit () 1 (ZMod 2)))
      ((batchOTSpec 1 (ZMod 2)).Query ())
      (Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2)) (fun _ => Unit)
        (singleOTSchedule Unit () 1 (ZMod 2)))
      ((batchOTSpec 1 (ZMod 2)).Answer ()) {1} :=
  fun r =>
    pure (match senderBatchExtractUnchosen r.1 with | some v => decide (v = 1) | none => false)

/-- Exact advantage-`1` real attack on `senderBatchOTCombiner` when neither candidate is
sender-private (`senderPrivate = false`). -/
theorem advantage_senderBatchReal_extractUnchosen_eq_one (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false)
    (n : ℕ) :
    Game.advantage
      (jointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) mode) {1}
        (scOfRCInput fun _ _ => 0) senderBatchUnchosenDistinguisher n)
      (jointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) mode) {1}
        (scOfRCInput fun _ bit => if bit then 1 else 0)
        senderBatchUnchosenDistinguisher n) = 1 :=
  advantage_jointRealGame_eq_one_of_extract _ _ _ _ _ senderBatchExtractUnchosen
    senderBatchUnchosenDistinguisher
    (fun r hr => by simp [senderBatchUnchosenDistinguisher, hr])
    (fun r hr => by simp [senderBatchUnchosenDistinguisher, hr])
    (senderBatchOTCombiner_extractUnchosen mode hsp0 hsp1 (fun _ _ => 0))
    (senderBatchOTCombiner_extractUnchosen mode hsp0 hsp1
      (fun _ bit => if bit then 1 else 0)) n

/-- Concrete protocol-level impossibility for `senderBatchOTCombiner`: when both candidates leak to
the receiver (`senderPrivate = false`), no coalition simulator achieves `ε < 1 / 2` under any
`Within` admitting `senderBatchUnchosenDistinguisher`. -/
theorem not_indistinguishableWithin_senderBatchOTCombiner (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false)
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      JointDistinguisher _ _ _ _ I → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hD : Within {1} n₀ r₀ senderBatchUnchosenDistinguisher) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) mode) I x)
        (Within I) ε :=
  not_batchOT_indistinguishableWithin_of_extract
    (x₀ := scOfRCInput fun _ _ => 0) (x₁ := scOfRCInput fun _ bit => if bit then 1 else 0)
    (scOfRCInput_restrict_one _ _) (scOfRCInput_answer_eq _ _ rfl)
    (advantage_senderBatchReal_extractUnchosen_eq_one mode hsp0 hsp1) Within hD hε

/-- Computable corrupt-receiver distinguisher for `scOfRCProtocol 1 (ZMod 2)` testing whether
`scOfRCExtractUnchosen` recovers unchosen message `1 : ZMod 2`. -/
@[expose] def scOfRCUnchosenDistinguisher :
    JointDistinguisher
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => receiverOTSchedule Bool false true 1 (ZMod 2))
          (senderOTSchedule Bool false true 1 (ZMod 2)))
        (singleOTSchedule Unit () 1 (ZMod 2)))
      ((batchOTSpec 1 (ZMod 2)).Query ())
      (Schedule.ComposedCoins (fun _ =>
        Schedule.ComposedCoins (fun _ => receiverOTCoins 1 (ZMod 2))
          (senderOTCoins 1 (ZMod 2)) (senderOTSchedule Bool false true 1 (ZMod 2)))
        (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
      ((batchOTSpec 1 (ZMod 2)).Answer ()) {1} :=
  fun r => pure (match scOfRCExtractUnchosen r.1 with | some v => decide (v = 1) | none => false)

/-- Exact advantage-`1` real attack on `scOfRCProtocol 1 (ZMod 2)` when candidate `false` is
`.senderLeaky` and candidate `true` is `.ideal`. -/
theorem advantage_scOfRCReal_extractUnchosen_eq_one (n : ℕ) :
    Game.advantage
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ _ => 0) scOfRCUnchosenDistinguisher n)
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ bit => if bit then 1 else 0) scOfRCUnchosenDistinguisher n) = 1 :=
  advantage_jointRealGame_eq_one_of_extract _ _ _ _ _ scOfRCExtractUnchosen
    scOfRCUnchosenDistinguisher
    (fun r hr => by simp [scOfRCUnchosenDistinguisher, hr])
    (fun r hr => by simp [scOfRCUnchosenDistinguisher, hr])
    (fun y hy => scOfRC_extractUnchosen _ y hy)
    (fun y hy => scOfRC_extractUnchosen _ y hy) n

/-- Concrete protocol-level impossibility for `scOfRCProtocol 1 (ZMod 2)`: no coalition simulator
achieves `ε < 1 / 2` under any `Within` admitting `scOfRCUnchosenDistinguisher`. -/
theorem not_indistinguishableWithin_scOfRCProtocol
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      JointDistinguisher _ _ _ _ I → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hD : Within {1} n₀ r₀ scOfRCUnchosenDistinguisher) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (scOfRCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) I x)
        (Within I) ε :=
  not_batchOT_indistinguishableWithin_of_extract
    (x₀ := scOfRCInput fun _ _ => 0) (x₁ := scOfRCInput fun _ bit => if bit then 1 else 0)
    (scOfRCInput_restrict_one _ _) (scOfRCInput_answer_eq _ _ rfl)
    advantage_scOfRCReal_extractUnchosen_eq_one Within hD hε

end Cslib.Crypto.Protocols.MPC
