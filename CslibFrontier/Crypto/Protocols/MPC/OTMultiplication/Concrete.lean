/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security and Attacks for OT-Based Multiplication and Beaver Triples

Resource-indexed concrete semi-honest privacy (`Game.IndistinguishableWithin`), output uniformity,
correctness (`Game.SuccWithin`), and sharpness/counterexample breaks for
`CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean` in the **ideal-oracle hybrid model**
(`batchOTWorld (otBitWidth q) (ZMod q)`):

1. **Concrete `0`-error privacy and correctness:**
   `shareMulFromOTRealGame` vs. `shareMulFromOTIdealGame` and `tripleFromOTMulRealGame` vs.
   `tripleFromOTMulIdealGame` achieve exact `0`-error `Game.IndistinguishableWithin` for any
   coalition `I` and modulus `[NeZero q]`, with `0`-error equal-product input hiding
   (`indistinguishableWithin_shareMulFromOT_same_product`), `0`-error proper-coalition triple
   marginal uniformity (`indistinguishableWithin_tripleFromOTMul_restrict_output`), and `0`-error
   algebraic correctness (`succWithin_shareMulFromOTIncorrectGame_zero`,
   `succWithin_tripleFromOTMulIncorrectGame_zero`) over arbitrary `{Within}`.
   *Scope (`#5293`):* both simulators (`shareMulFromOTSim`, `tripleFromOTMulSim`) are unrestricted
   `noncomputable` `ProbComp` programs without PPT efficiency certificates.
2. **Concrete sharpness breaks (full coalition & zero-coin determinism):**
   - Full coalition (`I = Finset.univ`): `beaverEqDistinguisher` separates
     `tripleFromOTMulOutRealGame q Finset.univ` from uniform triples with exact advantage
     `1 - (q : ℝ≥0)⁻¹`.
   - Deterministic zero-coin failure (`sampleCoins := 0`): `zeroCoinsOTRecvDistinguisher`
     distinguishes proper-coalition (`1 ∈ I`) executions of `shareMulZeroCoinsRealGame` on inputs
     with `(x 0).1 * (x 1).2 ≠ (x' 0).1 * (x' 1).2` (even when global products and `I`-inputs
     match!) with exact advantage `1`, and `zeroTripleShareDistinguisher` distinguishes
     `tripleFromOTMulZeroCoinsRealGame q I` (whenever `1 ∈ I`) from `tripleFromOTMulRealGame q I`
     with exact advantage `1 - (q : ℝ≥0)⁻¹ ^ 3`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.shareMulFromOTRealGame`,
  `Cslib.Crypto.Protocols.MPC.shareMulFromOTIdealGame`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulRealGame`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulIdealGame`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulOutRealGame`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulOutUniformGame`: concrete indistinguishability
  games for OT-based multiplication and Beaver triple generation.
* `Cslib.Crypto.Protocols.MPC.shareMulFromOTIncorrectGame`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulIncorrectGame`: concrete algebraic-correctness
  games.
* `Cslib.Crypto.Protocols.MPC.shareMulZeroCoinsProtocol`,
  `Cslib.Crypto.Protocols.MPC.shareMulZeroCoinsRealGame`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulZeroCoinsProtocol`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulZeroCoinsRealGame`: deterministic zero-coin
  variants illustrating randomness failures.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_shareMulFromOT`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_shareMulFromOT_same_product`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_tripleFromOTMul`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_tripleFromOTMul_restrict_output`: exact
  `0`-error concrete privacy and uniformity theorems over arbitrary `{Within}` in the
  `batchOTWorld` hybrid model (with uncertified `noncomputable` `ProbComp` simulators, `#5293`).
* `Cslib.Crypto.Protocols.MPC.succWithin_shareMulFromOTIncorrectGame_zero`,
  `Cslib.Crypto.Protocols.MPC.succWithin_tripleFromOTMulIncorrectGame_zero`: exact `0`-error
  concrete correctness theorems over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_tripleFromOTMul_out_fullCoalition`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_shareMulZeroCoins_properCoalition`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_tripleFromOTMulZeroCoins`: exact
  concrete breaks over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

section Helpers

private theorem subsingleton_shareMulReceived {i : Fin 2} :
    Subsingleton ((shareMulFromOTSchedule 1).Received i) := by
  constructor
  intro ⟨a1, b1, u1⟩ ⟨a2, b2, u2⟩
  refine Prod.ext (Round.received_oracle_ext fun s _ => ?_)
    (Prod.ext (Round.received_oracle_ext fun s _ => ?_) rfl) <;>
  · fin_cases s
    · exact rfl
    · exact funext fun _ => Subsingleton.elim _ _

private theorem subsingleton_tripleFromOTMulCoins_one :
    Subsingleton (TripleFromOTMulCoins 1) := by
  constructor
  intro c1 c2
  cases c1; cases c2
  congr 1 <;> exact Subsingleton.elim _ _

end Helpers

section PrivacyAndCorrectness

/-- Real joint view-and-output concrete game for `shareMulFromOTProtocol q` in `batchOTWorld`. -/
@[expose] noncomputable def shareMulFromOTRealGame (q : ℕ) [NeZero q] (I : Finset (Fin 2))
    (x : Fin 2 → ZMod q × ZMod q)
    (D : ((i : I) → PartyView (fun _ => ZMod q × ZMod q)
      (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
      (Fin 2 → ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  ((shareMulFromOTProtocol q).realJoint (batchOTWorld (otBitWidth q) (ZMod q)) I x).bind fun res =>
    ProbComp.eval (D res)

/-- Ideal joint view-and-output concrete game for `sharedMulFunctionality 2` with simulator
`shareMulFromOTSim q I`. -/
@[expose] noncomputable def shareMulFromOTIdealGame (q : ℕ) [NeZero q] (I : Finset (Fin 2))
    (x : Fin 2 → ZMod q × ZMod q)
    (D : ((i : I) → PartyView (fun _ => ZMod q × ZMod q)
      (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
      (Fin 2 → ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint (sharedMulFunctionality 2) I (shareMulFromOTSim q I) x >>= D)

/-- **Concrete `0`-error semi-honest privacy of `shareMulFromOTProtocol`**: in the ideal-oracle
hybrid model (`batchOTWorld`), over arbitrary `{Within}`, `shareMulFromOTRealGame` and
`shareMulFromOTIdealGame` have advantage `0` (`shareMulFromOTSim` is an unrestricted
`noncomputable` `ProbComp` simulator without a PPT efficiency certificate, `#5293`). -/
theorem indistinguishableWithin_shareMulFromOT (q : ℕ) [NeZero q]
    (I : Finset (Fin 2)) (x : Fin 2 → ZMod q × ZMod q) {Resource : Type*}
    (Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => ZMod q × ZMod q)
        (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
        (Fin 2 → ZMod q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (shareMulFromOTRealGame q I x) (shareMulFromOTIdealGame q I x)
      Within (fun _ _ => 0) := by
  intro _ _ D _
  rcases Nat.lt_or_eq_of_le (Nat.pos_of_ne_zero (NeZero.ne q)) with hq | rfl
  · have hpriv := perfectSemiHonestPrivate_shareMulFromOT q hq I x
    rw [Protocol.realJoint] at hpriv
    simp only [shareMulFromOTRealGame, shareMulFromOTIdealGame, hpriv, ProbComp.eval_bind]
    exact (Game.advantage_self _).le
  · have _ : ∀ i : Fin 2, Subsingleton ((shareMulFromOTSchedule 1).Received i) :=
      fun _ => subsingleton_shareMulReceived
    have _ : Subsingleton
        (((i : I) → PartyView (fun _ => ZMod 1 × ZMod 1)
          (fun _ => Fin (otBitWidth 1) → ZMod 1) (shareMulFromOTSchedule 1) i.val) ×
          (Fin 2 → ZMod 1)) := by
      constructor
      intro ⟨v1, y1⟩ ⟨v2, y2⟩
      refine Prod.ext (funext fun i => ?_) (funext fun _ => Subsingleton.elim _ _)
      exact PartyView.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        (funext fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have heq :
        (shareMulFromOTProtocol 1).realJoint (batchOTWorld (otBitWidth 1) (ZMod 1)) I x =
          ProbComp.eval (idealJoint (sharedMulFunctionality 2) I (shareMulFromOTSim 1 I) x) :=
      PMF.eq_of_subsingleton _ _
    simp only [shareMulFromOTRealGame, shareMulFromOTIdealGame, heq, ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error equal-product input privacy for `shareMulFromOTProtocol`**: any two
input pairs agreeing on coalition `I` and sharing the same global product `(∑ i, a_i) * (∑ i, b_i)`
are `0`-indistinguishable in `shareMulFromOTRealGame` over arbitrary `{Within}` in the
`batchOTWorld` hybrid model (with uncertified `noncomputable` `ProbComp` simulator, `#5293`). -/
theorem indistinguishableWithin_shareMulFromOT_same_product (q : ℕ) [NeZero q]
    {I : Finset (Fin 2)} {x x' : Fin 2 → ZMod q × ZMod q}
    (hI_in : ∀ i : I, x i.val = x' i.val)
    (hprod : (∑ i : Fin 2, (x i).1) * (∑ i : Fin 2, (x i).2) =
      (∑ i : Fin 2, (x' i).1) * (∑ i : Fin 2, (x' i).2))
    {Resource : Type*}
    (Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => ZMod q × ZMod q)
        (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
        (Fin 2 → ZMod q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (shareMulFromOTRealGame q I x) (shareMulFromOTRealGame q I x')
      Within (fun _ _ => 0) := by
  have hideal : shareMulFromOTIdealGame q I x = shareMulFromOTIdealGame q I x' := by
    funext D _
    have hrest : I.restrict x = I.restrict x' := funext fun i => hI_in i
    have hfun : sharedMulFunctionality 2 x = sharedMulFunctionality 2 x' := by
      simp only [sharedMulFunctionality, hprod]
    simp only [shareMulFromOTIdealGame, idealJoint, hrest, hfun]
  have h1 := indistinguishableWithin_shareMulFromOT q I x Within
  have h2 := (indistinguishableWithin_shareMulFromOT q I x' Within).symm
  rw [hideal] at h1
  simpa using h1.trans h2

/-- Concrete product-sum correctness game for `shareMulFromOTProtocol q`: returns `false` when the
output shares sum to `(∑ i, (x i).1) * (∑ i, (x i).2)` and runs `A res.2` otherwise. -/
@[expose] noncomputable def shareMulFromOTIncorrectGame (q : ℕ) [NeZero q]
    (x : Fin 2 → ZMod q × ZMod q) (A : (Fin 2 → ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  ((shareMulFromOTProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q)) x).bind fun res =>
    if (∑ i : Fin 2, res.2 i) = (∑ i : Fin 2, (x i).1) * (∑ i : Fin 2, (x i).2) then
      PMF.pure false
    else
      ProbComp.eval (A res.2)

/-- **Concrete `0`-error product correctness of `shareMulFromOTProtocol`**: over arbitrary
`{Within}`, output shares always sum to `(∑ i, (x i).1) * (∑ i, (x i).2)`. -/
theorem succWithin_shareMulFromOTIncorrectGame_zero (q : ℕ) [NeZero q]
    (x : Fin 2 → ZMod q × ZMod q) {Resource : Type*}
    (Within : ℕ → Resource → ((Fin 2 → ZMod q) → ProbComp Bool) → Prop) :
    Game.SuccWithin (shareMulFromOTIncorrectGame q x) Within (fun _ _ => 0) := by
  intro _ _ A _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [shareMulFromOTIncorrectGame] with ⟨res, hres, hb⟩
  have hmem := mem_support_shareMulFromOTProtocol q x hres
  rw [sharedMulFunctionality, ProbComp.mem_support_sampleAdditiveShares_iff] at hmem
  simpa [hmem] using hb

/-- Real joint view-and-output concrete game for `tripleFromOTMulProtocol q` in
`batchOTWorld`. -/
@[expose] noncomputable def tripleFromOTMulRealGame (q : ℕ) [NeZero q] (I : Finset (Fin 2))
    (D : ((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (shareMulFromOTSchedule q) i.val) × (Fin 2 → Beaver.TripleShare (ZMod q)) →
      ProbComp Bool) (_n : ℕ) : Game :=
  ((tripleFromOTMulProtocol q).realJoint (batchOTWorld (otBitWidth q) (ZMod q)) I
    (fun _ => ())).bind fun res => ProbComp.eval (D res)

/-- Ideal joint view-and-output concrete game for `Beaver.beaverTripleFunctionality q 2` with
simulator `tripleFromOTMulSim q I`. -/
@[expose] noncomputable def tripleFromOTMulIdealGame (q : ℕ) [NeZero q] (I : Finset (Fin 2))
    (D : ((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (shareMulFromOTSchedule q) i.val) × (Fin 2 → Beaver.TripleShare (ZMod q)) →
      ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint (Beaver.beaverTripleFunctionality q 2) I (tripleFromOTMulSim q I)
    (fun _ => ()) >>= D)

/-- **Concrete `0`-error semi-honest privacy of `tripleFromOTMulProtocol`**: in the ideal-oracle
hybrid model (`batchOTWorld`), over arbitrary `{Within}`, `tripleFromOTMulRealGame` and
`tripleFromOTMulIdealGame` have advantage `0` (`tripleFromOTMulSim` is an unrestricted
`noncomputable` `ProbComp` simulator without a PPT efficiency certificate, `#5293`). -/
theorem indistinguishableWithin_tripleFromOTMul (q : ℕ) [NeZero q]
    (I : Finset (Fin 2)) {Resource : Type*}
    (Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
        (shareMulFromOTSchedule q) i.val) × (Fin 2 → Beaver.TripleShare (ZMod q)) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (tripleFromOTMulRealGame q I) (tripleFromOTMulIdealGame q I)
      Within (fun _ _ => 0) := by
  intro _ _ D _
  rcases Nat.lt_or_eq_of_le (Nat.pos_of_ne_zero (NeZero.ne q)) with hq | rfl
  · have hpriv := perfectSemiHonestPrivate_tripleFromOTMul q hq I (fun _ => ())
    rw [Protocol.realJoint] at hpriv
    simp only [tripleFromOTMulRealGame, tripleFromOTMulIdealGame, hpriv, ProbComp.eval_bind]
    exact (Game.advantage_self _).le
  · have hsubC : Subsingleton (TripleFromOTMulCoins 1) := subsingleton_tripleFromOTMulCoins_one
    have hsubR : ∀ i : Fin 2, Subsingleton ((shareMulFromOTSchedule 1).Received i) :=
      fun _ => subsingleton_shareMulReceived
    have hsubAll : Subsingleton
        (((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins 1)
          (shareMulFromOTSchedule 1) i.val) × (Fin 2 → Beaver.TripleShare (ZMod 1))) := by
      constructor
      intro ⟨v1, y1⟩ ⟨v2, y2⟩
      refine Prod.ext (funext fun i => ?_) (funext fun i =>
        Beaver.TripleShare.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          (Subsingleton.elim _ _))
      exact PartyView.ext rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have heq :
        (tripleFromOTMulProtocol 1).realJoint (batchOTWorld (otBitWidth 1) (ZMod 1)) I
          (fun _ => ()) =
          ProbComp.eval (idealJoint (Beaver.beaverTripleFunctionality 1 2) I
            (tripleFromOTMulSim 1 I) (fun _ => ())) :=
      PMF.eq_of_subsingleton _ _
    simp only [tripleFromOTMulRealGame, tripleFromOTMulIdealGame, heq, ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- Concrete game exposing the `I`-restricted output triple shares of
`tripleFromOTMulProtocol q`. -/
@[expose] noncomputable def tripleFromOTMulOutRealGame (q : ℕ) [NeZero q] (I : Finset (Fin 2))
    (D : ((i : I) → Beaver.TripleShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  (((tripleFromOTMulProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q))
    (fun _ => ())).map fun res => I.restrict res.2).bind fun tI => ProbComp.eval (D tI)

/-- Ideal uniform distribution game over `I`-restricted Beaver triple shares. -/
@[expose] noncomputable def tripleFromOTMulOutUniformGame (q : ℕ) [NeZero q] (I : Finset (Fin 2))
    (D : ((i : I) → Beaver.TripleShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((i : I) → Beaver.TripleShare (ZMod q))).bind fun tI => ProbComp.eval (D tI)

/-- **Concrete `0`-error proper-coalition triple-output uniformity**: for `I ≠ Finset.univ`,
`tripleFromOTMulOutRealGame` and `tripleFromOTMulOutUniformGame` have advantage `0` over
arbitrary `{Within}`. -/
theorem indistinguishableWithin_tripleFromOTMul_restrict_output (q : ℕ) [NeZero q]
    (I : Finset (Fin 2)) (hI : I ≠ Finset.univ) {Resource : Type*}
    (Within : ℕ → Resource → (((i : I) → Beaver.TripleShare (ZMod q)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (tripleFromOTMulOutRealGame q I)
      (tripleFromOTMulOutUniformGame q I) Within (fun _ _ => 0) := by
  intro _ _ D _
  rcases Nat.lt_or_eq_of_le (Nat.pos_of_ne_zero (NeZero.ne q)) with hq | rfl
  · have hgame : tripleFromOTMulOutRealGame q I D 0 = tripleFromOTMulOutUniformGame q I D 0 := by
      simp only [tripleFromOTMulOutRealGame, tripleFromOTMulOutUniformGame,
        eval_restrict_output_tripleFromOTMul q hq I hI]
    change Game.advantage (tripleFromOTMulOutRealGame q I D 0)
      (tripleFromOTMulOutUniformGame q I D 0) ≤ 0
    rw [hgame, Game.advantage_self]
  · have hsubT : Subsingleton ((i : I) → Beaver.TripleShare (ZMod 1)) := by
      constructor
      intro f1 f2
      exact funext fun i => Beaver.TripleShare.ext (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have heq :
        (((tripleFromOTMulProtocol 1).evalWith (batchOTWorld (otBitWidth 1) (ZMod 1))
          (fun _ => ())).map fun res => I.restrict res.2) =
          PMF.uniformOfFintype ((i : I) → Beaver.TripleShare (ZMod 1)) :=
      PMF.eq_of_subsingleton _ _
    simp only [tripleFromOTMulOutRealGame, tripleFromOTMulOutUniformGame, heq]
    exact (Game.advantage_self _).le

/-- Concrete Beaver-relation soundness game for `tripleFromOTMulProtocol q`: returns `false` when
`∑ i, (res.2 i).c = (∑ i, (res.2 i).a) * (∑ i, (res.2 i).b)` and runs `A res.2` otherwise. -/
@[expose] noncomputable def tripleFromOTMulIncorrectGame (q : ℕ) [NeZero q]
    (A : (Fin 2 → Beaver.TripleShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  ((tripleFromOTMulProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q))
    (fun _ => ())).bind fun res =>
      if (∑ i : Fin 2, (res.2 i).c) =
          (∑ i : Fin 2, (res.2 i).a) * (∑ i : Fin 2, (res.2 i).b) then
        PMF.pure false
      else
        ProbComp.eval (A res.2)

/-- **Concrete `0`-error Beaver-triple correctness of `tripleFromOTMulProtocol`**: over arbitrary
`{Within}`, generated triples always satisfy `c₀ + c₁ = (a₀ + a₁) * (b₀ + b₁)`. -/
theorem succWithin_tripleFromOTMulIncorrectGame_zero (q : ℕ) [NeZero q] {Resource : Type*}
    (Within : ℕ → Resource → ((Fin 2 → Beaver.TripleShare (ZMod q)) → ProbComp Bool) → Prop) :
    Game.SuccWithin (tripleFromOTMulIncorrectGame q) Within (fun _ _ => 0) := by
  intro _ _ A _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [tripleFromOTMulIncorrectGame] with ⟨res, hres, hb⟩
  have hc := Beaver.sum_c_of_mem_support_beaverTripleFunctionality
    (mem_support_tripleFromOTMulProtocol q hres)
  simpa [hc] using hb

end PrivacyAndCorrectness

section Attacks

/-- Full-coalition Beaver-equation distinguisher checking `c₀ + c₁ = (a₀ + a₁) * (b₀ + b₁)` on
the `Finset.univ`-restricted output triples. -/
@[expose] def beaverEqDistinguisher (q : ℕ)
    (tI : (i : (Finset.univ : Finset (Fin 2))) → Beaver.TripleShare (ZMod q)) : ProbComp Bool :=
  pure (decide
    ((∑ i : (Finset.univ : Finset (Fin 2)), (tI i).c) =
      (∑ i : (Finset.univ : Finset (Fin 2)), (tI i).a) *
        (∑ i : (Finset.univ : Finset (Fin 2)), (tI i).b)))

private theorem sum_univ_fin2 {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    (∑ i : (Finset.univ : Finset (Fin 2)), f i.val) = ∑ i : Fin 2, f i := by
  rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach (Finset.univ : Finset (Fin 2)) f]

private def beaverEqSplitEquiv (q : ℕ) :
    ((i : (Finset.univ : Finset (Fin 2))) → Beaver.TripleShare (ZMod q)) ≃
      (ZMod q × ZMod q × ZMod q × ZMod q × ZMod q) × ZMod q where
  toFun t :=
    let t0 := t ⟨0, Finset.mem_univ 0⟩
    let t1 := t ⟨1, Finset.mem_univ 1⟩
    ((t0.a, t0.b, t0.c, t1.a, t1.b), t1.c - ((t0.a + t1.a) * (t0.b + t1.b) - t0.c))
  invFun
    | ((a0, b0, c0, a1, b1), d), i =>
      if i.val = 0 then ⟨a0, b0, c0⟩ else ⟨a1, b1, d + ((a0 + a1) * (b0 + b1) - c0)⟩
  left_inv t := by
    refine funext fun ⟨i, hi⟩ => ?_
    fin_cases i <;> ext <;> simp
  right_inv
    | ((_, _, _, _, _), _) => by ext <;> simp

private theorem eval_beaverEqDistinguisher_uniform (q : ℕ) [NeZero q] :
    Game.succProbability
        (tripleFromOTMulOutUniformGame q Finset.univ (beaverEqDistinguisher q) 0) =
      (q : ℝ≥0)⁻¹ := by
  have hconst : ∀ p : (ZMod q × ZMod q × ZMod q × ZMod q × ZMod q) × ZMod q,
      beaverEqDistinguisher q ((beaverEqSplitEquiv q).symm p) = pure (decide (p.2 = 0)) := by
    rintro ⟨⟨a0, b0, c0, a1, b1⟩, d⟩
    let g : Fin 2 → Beaver.TripleShare (ZMod q) := fun j =>
      if j = 0 then ⟨a0, b0, c0⟩ else ⟨a1, b1, d + ((a0 + a1) * (b0 + b1) - c0)⟩
    have hpred :
        ((∑ i : (Finset.univ : Finset (Fin 2)), (g i.val).c) =
          (∑ i : (Finset.univ : Finset (Fin 2)), (g i.val).a) *
            (∑ i : (Finset.univ : Finset (Fin 2)), (g i.val).b)) ↔ d = 0 := by
      rw [sum_univ_fin2 (fun j => (g j).c), sum_univ_fin2 (fun j => (g j).a),
        sum_univ_fin2 (fun j => (g j).b)]
      simp only [Fin.sum_univ_two, g, ↓reduceIte, one_ne_zero]
      constructor <;> intro h
      · linear_combination h
      · rw [h, zero_add, add_sub_cancel]
    change pure (decide ((∑ i : (Finset.univ : Finset (Fin 2)), (g i.val).c) =
      (∑ i : (Finset.univ : Finset (Fin 2)), (g i.val).a) *
        (∑ i : (Finset.univ : Finset (Fin 2)), (g i.val).b))) = pure (decide (d = 0))
    rw [decide_eq_decide.mpr hpred]
  have hmap :
      tripleFromOTMulOutUniformGame q Finset.univ (beaverEqDistinguisher q) 0 =
        (PMF.uniformOfFintype (ZMod q)).map (fun d => decide (d = 0)) := by
    rw [tripleFromOTMulOutUniformGame,
      ← PMF.bind_const (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q × ZMod q × ZMod q))
        ((PMF.uniformOfFintype (ZMod q)).map (fun d => decide (d = 0)))]
    relabel_uniform (beaverEqSplitEquiv q) with x
    simpa only [Equiv.symm_apply_apply, Function.comp_apply, ProbComp.eval_pure] using
      congrArg ProbComp.eval (hconst (beaverEqSplitEquiv q x))
  rw [Game.succProbability, hmap]
  simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv,
    Cslib.Probability.PMF.map_decide_eq_apply_true (PMF.uniformOfFintype (ZMod q)) 0]

/-- **Sharp `1 - 1 / q` full-coalition output distinguisher for `tripleFromOTMulProtocol`**: when
both parties are corrupted (`I = Finset.univ`), `beaverEqDistinguisher` separates
`tripleFromOTMulOutRealGame` (`1`) from `tripleFromOTMulOutUniformGame` (`(q : ℝ≥0)⁻¹`) with exact
advantage `1 - (q : ℝ≥0)⁻¹` over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_tripleFromOTMul_out_fullCoalition (q : ℕ) [NeZero q]
    {Resource : Type*}
    {Within : ℕ → Resource → (((i : (Finset.univ : Finset (Fin 2))) →
      Beaver.TripleShare (ZMod q)) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (beaverEqDistinguisher q))
    (hε : ε n res < 1 - (q : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (tripleFromOTMulOutRealGame q Finset.univ)
      (tripleFromOTMulOutUniformGame q Finset.univ) Within ε := by
  exact Game.IndistinguishableWithin.not_of_lt n res _ hD <| hε.trans_le <|
    Game.tsub_le_advantage_of_le
      (Game.succProbability_eq_one_of_support fun b hb => by
        supp_cases hb [tripleFromOTMulOutRealGame, beaverEqDistinguisher]
          with ⟨_, ⟨res, hres, rfl⟩, rfl⟩
        simp only [Finset.restrict_def, sum_univ_fin2 (fun i => (res.2 i).c),
          sum_univ_fin2 (fun i => (res.2 i).a), sum_univ_fin2 (fun i => (res.2 i).b),
          decide_eq_true_eq]
        exact Beaver.sum_c_of_mem_support_beaverTripleFunctionality
          (mem_support_tripleFromOTMulProtocol q hres)).ge
      (eval_beaverEqDistinguisher_uniform q).le

/-- Deterministic zero-coin version of `shareMulFromOTProtocol` (`sampleCoins _ := pure 0`),
reusing `shareMulFromOTSteps q`. -/
@[expose] noncomputable def shareMulZeroCoinsProtocol (q : ℕ) :
    Protocol 2 (batchOTSpec (otBitWidth q) (ZMod q)) (shareMulFromOTSchedule q)
      (fun _ => ZMod q × ZMod q) (fun _ => Fin (otBitWidth q) → ZMod q) (fun _ => ZMod q) where
  sampleCoins _ := pure 0
  steps := shareMulFromOTSteps q

/-- Real game executing `shareMulZeroCoinsProtocol q` in `batchOTWorld`. -/
@[expose] noncomputable def shareMulZeroCoinsRealGame (q : ℕ) (I : Finset (Fin 2))
    (x : Fin 2 → ZMod q × ZMod q)
    (D : ((i : I) → PartyView (fun _ => ZMod q × ZMod q)
      (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
      (Fin 2 → ZMod q) → ProbComp Bool) (_n : ℕ) : Game :=
  ((shareMulZeroCoinsProtocol q).realJoint (batchOTWorld (otBitWidth q) (ZMod q)) I x).bind
    fun res => ProbComp.eval (D res)

/-- Proper-coalition distinguisher (`(1 : Fin 2) ∈ I`) summing Party `1`'s received round-0 OT
answer vector in `shareMulFromOTSchedule q` and comparing with `target`. -/
@[expose] def zeroCoinsOTRecvDistinguisher {q : ℕ} (I : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ I)
    (target : ZMod q)
    (res : ((i : I) → PartyView (fun _ => ZMod q × ZMod q)
      (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
      (Fin 2 → ZMod q)) : ProbComp Bool :=
  pure (decide (∑ k : Fin (otBitWidth q), (res.1 ⟨1, h1⟩).received.1 1 rfl k = target))

/-- **Exact `= 1` proper-coalition zero-coin leakage break on `shareMulZeroCoinsProtocol`**:
without randomizing OT masks (`sampleCoins := 0`), any coalition containing Party `1` (even the
proper coalition `I = {1}`) recovers `(x 0).1 * (x 1).2` from Party `1`'s OT answers with
advantage `1` over arbitrary `{Within}`, breaking pairs with identical global product and identical
`I`-inputs where `shareMulFromOTRealGame` has advantage `0`. -/
theorem not_indistinguishableWithin_shareMulZeroCoins_properCoalition {q : ℕ} [NeZero q]
    {I : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ I) {x x' : Fin 2 → ZMod q × ZMod q}
    (hne : (x 0).1 * (x 1).2 ≠ (x' 0).1 * (x' 1).2) {Resource : Type*}
    {Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => ZMod q × ZMod q)
        (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i.val) ×
        (Fin 2 → ZMod q) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (zeroCoinsOTRecvDistinguisher I h1 ((x 0).1 * (x 1).2)))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (shareMulZeroCoinsRealGame q I x)
      (shareMulZeroCoinsRealGame q I x') Within ε := by
  have hsupp (y : Fin 2 → ZMod q × ZMod q) (b : Bool)
      (hb : b ∈ (shareMulZeroCoinsRealGame q I y
        (zeroCoinsOTRecvDistinguisher I h1 ((x 0).1 * (x 1).2)) n).support) :
      b = decide ((y 0).1 * (y 1).2 = (x 0).1 * (x 1).2) := by
    supp_cases hb [shareMulZeroCoinsRealGame, Protocol.realJoint, Protocol.evalWith_eq,
      shareMulZeroCoinsProtocol, shareMulFromOTSteps, shareMulFromOTQuery0, shareMulFromOTQuery1,
      ProbComp.eval_pi_pure, Steps.evalWith_oracle, Steps.evalWith_done, batchOTWorld,
      zeroCoinsOTRecvDistinguisher, Finset.restrict_def]
    have hsum : (∑ k : Fin (otBitWidth q),
        otMul2SenderPairs (y 0).1 0 k (zmodToBits (y 1).2 k)) = (y 0).1 * (y 1).2 := by
      simpa only [Pi.zero_apply, Finset.sum_const_zero, zero_add] using
        otMul2ZMod_correct (q := q) (y 0).1 (y 1).2 0
    exact congrArg (fun s => decide (s = (x 0).1 * (x 1).2)) hsum
  refine Game.IndistinguishableWithin.not_of_lt n res _ hD (hε.trans_eq ?_)
  exact (Game.advantage_eq_one_of_support Bool.false_ne_true.symm
    (fun b hb => (hsupp x b hb).trans (decide_eq_true rfl))
    (fun b hb => (hsupp x' b hb).trans (decide_eq_false hne.symm))).symm

/-- Deterministic zero-coin version of `tripleFromOTMulProtocol` (`sampleCoins _ := pure default`),
reusing `tripleFromOTMulSteps q`. -/
@[expose] noncomputable def tripleFromOTMulZeroCoinsProtocol (q : ℕ) :
    Protocol 2 (batchOTSpec (otBitWidth q) (ZMod q)) (shareMulFromOTSchedule q)
      (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (fun _ => Beaver.TripleShare (ZMod q)) where
  sampleCoins _ := pure default
  steps := tripleFromOTMulSteps q

/-- Real game executing `tripleFromOTMulZeroCoinsProtocol q` in `batchOTWorld`. -/
@[expose] noncomputable def tripleFromOTMulZeroCoinsRealGame (q : ℕ)
    (I : Finset (Fin 2))
    (D : ((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (shareMulFromOTSchedule q) i.val) × (Fin 2 → Beaver.TripleShare (ZMod q)) →
      ProbComp Bool) (_n : ℕ) : Game :=
  ((tripleFromOTMulZeroCoinsProtocol q).realJoint (batchOTWorld (otBitWidth q) (ZMod q)) I
    (fun _ => ())).bind fun res => ProbComp.eval (D res)

/-- Proper-coalition distinguisher checking whether corrupted Party `1`'s generated Beaver triple
share (`I.restrict res.2 ⟨1, h1⟩`) is all-zero `⟨0, 0, 0⟩`. -/
@[expose] def zeroTripleShareDistinguisher {q : ℕ} (I : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ I)
    (res : ((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (shareMulFromOTSchedule q) i.val) × (Fin 2 → Beaver.TripleShare (ZMod q))) :
    ProbComp Bool :=
  pure (decide (I.restrict res.2 ⟨1, h1⟩ = ⟨0, 0, 0⟩))

private theorem eval_zeroTripleShare_zeroCoins (q : ℕ) (I : Finset (Fin 2))
    (h1 : (1 : Fin 2) ∈ I) :
    tripleFromOTMulZeroCoinsRealGame q I (zeroTripleShareDistinguisher I h1) 0 = PMF.pure true := by
  rw [tripleFromOTMulZeroCoinsRealGame, Protocol.realJoint, Protocol.evalWith_eq]
  simp only [tripleFromOTMulZeroCoinsProtocol, tripleFromOTMulSteps, shareMulFromOTQuery0,
    shareMulFromOTQuery1, shareMulFromOTOutput, ProbComp.eval_pi_pure, PMF.pure_bind,
    Steps.evalWith_oracle, Steps.evalWith_done, batchOTWorld, ProbComp.eval_pure, pmf_norm,
    Protocol.outputOfView, Steps.outputAt, zeroTripleShareDistinguisher, Prod.map_apply,
    Finset.restrict_def]
  have h0 : (default : TripleFromOTMulCoins q) = ⟨0, 0, 0⟩ := rfl
  rw [h0]
  change PMF.pure (decide ((⟨0, 0, shareMulFromOTOut (q := q) (0, 0) 0
    (fun k => otMul2SenderPairs (0 : ZMod q) 0 k (zmodToBits (0 : ZMod q) k))⟩ :
      Beaver.TripleShare (ZMod q)) = ⟨0, 0, 0⟩)) = PMF.pure true
  simp [shareMulFromOTOut, otMul2SenderPairs]

private theorem succ_zeroTripleShare_real (q : ℕ) [NeZero q] (hq : 1 < q)
    {I : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ I) :
    Game.succProbability (tripleFromOTMulRealGame q I (zeroTripleShareDistinguisher I h1) 0) =
      (q : ℝ≥0)⁻¹ ^ 3 := by
  let e1 : ((i : ({1} : Finset (Fin 2))) → Beaver.TripleShare (ZMod q)) ≃
      Beaver.TripleShare (ZMod q) :=
    { toFun := fun f => f ⟨1, Finset.mem_singleton_self 1⟩
      invFun := fun t _ => t
      left_inv := fun f => funext fun ⟨j, hj⟩ => by
        rcases Finset.mem_singleton.mp hj with rfl
        rfl
      right_inv := fun _ => rfl }
  have hmarg :
      ((tripleFromOTMulProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q))
        (fun _ => ())).map (fun res => res.2 1) =
        PMF.uniformOfFintype (Beaver.TripleShare (ZMod q)) := by
    have hm := congrArg (PMF.map fun tI => tI ⟨1, Finset.mem_singleton_self 1⟩)
      (eval_restrict_output_tripleFromOTMul q hq {1} (by decide))
    rw [PMF.map_comp] at hm
    exact hm.trans (PMF.uniformOfFintype_map_equiv e1)
  have hrealGame :
      tripleFromOTMulRealGame q I (zeroTripleShareDistinguisher I h1) 0 =
        (PMF.uniformOfFintype (Beaver.TripleShare (ZMod q))).map
          fun t => decide (t = ⟨0, 0, 0⟩) := by
    simp only [tripleFromOTMulRealGame, Protocol.realJoint, zeroTripleShareDistinguisher,
      ProbComp.eval_pure, pmf_norm, Finset.restrict_def, Function.comp_def]
    rw [← hmarg, PMF.map_comp]
    rfl
  have hcard : Fintype.card (Beaver.TripleShare (ZMod q)) = q ^ 3 := by
    let e : Beaver.TripleShare (ZMod q) ≃ ZMod q × ZMod q × ZMod q :=
      { toFun := fun t => (t.a, t.b, t.c)
        invFun := fun (a, b, c) => ⟨a, b, c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  rw [Game.succProbability, hrealGame]
  simp [PMF.uniformOfFintype_apply, hcard, ENNReal.toNNReal_inv, inv_pow,
    Cslib.Probability.PMF.map_decide_eq_apply_true
      (PMF.uniformOfFintype (Beaver.TripleShare (ZMod q))) ⟨0, 0, 0⟩]

/-- **Sharp `1 - 1 / q^3` proper-coalition zero-coin break for `tripleFromOTMulProtocol`**: in
`tripleFromOTMulZeroCoinsRealGame`, Party `1`'s triple share is always `⟨0, 0, 0⟩` (`1`), whereas
whenever `1 ∈ I`, `tripleFromOTMulRealGame` yields `⟨0, 0, 0⟩` with probability
`(q : ℝ≥0)⁻¹ ^ 3`, refuting indistinguishability below `1 - (q : ℝ≥0)⁻¹ ^ 3` over arbitrary
`{Within}`. -/
theorem not_indistinguishableWithin_tripleFromOTMulZeroCoins (q : ℕ) [NeZero q]
    {I : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ I)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
        (shareMulFromOTSchedule q) i.val) × (Fin 2 → Beaver.TripleShare (ZMod q)) →
        ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (zeroTripleShareDistinguisher I h1))
    (hε : ε n res < 1 - (q : ℝ≥0)⁻¹ ^ 3) :
    ¬ Game.IndistinguishableWithin (tripleFromOTMulZeroCoinsRealGame q I)
      (tripleFromOTMulRealGame q I) Within ε := by
  rcases Nat.lt_or_eq_of_le (Nat.pos_of_ne_zero (NeZero.ne q)) with hq | rfl
  · exact Game.IndistinguishableWithin.not_of_lt n res _ hD <| hε.trans_le <|
      Game.tsub_le_advantage_of_le
        (by rw [show tripleFromOTMulZeroCoinsRealGame q I (zeroTripleShareDistinguisher I h1) n =
              PMF.pure true from eval_zeroTripleShare_zeroCoins q I h1]
            simp [Game.succProbability])
        (succ_zeroTripleShare_real q hq h1).le
  · simp at hε

end Attacks

end Cslib.Crypto.Protocols.MPC
