/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ICSignature
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Security for Information-Checking Signature Games

Resource-indexed `Game.IndistinguishableWithin`, `Game.SuccWithin`, and sharp counterexample
separations for the standalone `(D, I, R)` information-checking (IC) signature games in
`CslibFrontier/Crypto/Protocols/MPC/ICSignature.lean`, specialized here to prime fields
`ZMod (q n)`:

* **Receiver privacy (`icGenViewGame`, `icBatchGenViewGame`):** Single-vector `icGen` and `k`-fold
  batched `icBatchGen` receiver views `(b, s + y * b)` achieve exact `0`-error
  `Game.IndistinguishableWithin` privacy across arbitrary secrets `s₁, s₂` and arbitrary `{Within}`.
  Removing the uniform blinding mask `y` (`icUnblindedCheckGame`) yields an exact advantage-`1`
  attack whenever `s₁ n ≠ s₂ n`.
* **Unit-key unforgeability (`icForgeUnitsConcreteGame`, `icBatchForgeUnitsGame`):** For prime
  `q n`, single-vector unforgeability satisfies `Game.SuccWithin` with exact bound
  `(q n - 1 : ℝ≥0)⁻¹`, sharply matched by `icForgeConstShiftAdv` (`⟨sig.val + 1, sig.mask + 1⟩`),
  and `k`-fold batch unforgeability satisfies `(((q n - 1) ^ k n : ℕ) : ℝ≥0)⁻¹` over arbitrary
  `{Within}`.
* **Dealer consistency check (`dealerCheckCheatGame`, `dealerCheckTranscriptRealGame`):**
  When `¬ (check n).Verify (sig n)`, any dishonest dealer strategy `(aux, auxTag)` passes
  `dealerCheckGame` with probability at most `(q n : ℝ≥0)⁻¹`, and constant `(⟨0, 0⟩, 0)` attains
  `(q n : ℝ≥0)⁻¹` exactly (while predictable challenge `d = 0` passes with probability `1`). When
  `(check n).Verify (sig n)`, `R`'s consistency-check transcript has `0`-error
  `Game.IndistinguishableWithin` zero-knowledge; when verification fails, the invariant-checking
  distinguisher achieves exact advantage `1 - (q n : ℝ≥0)⁻¹`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICSignature.icGenViewGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchGenViewGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icUnblindedCheckGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icUnblindedTagDistinguisher`: concrete single/batched
  receiver-view games and unblinded baseline attack.
* `Cslib.Crypto.Protocols.MPC.ICSignature.icForgeUnitsConcreteGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icForgeConstShiftAdv`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchForgeUnitsGame`: concrete single-vector and
  `k`-fold unit-key unforgeability games and shift adversary.
* `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckCheatGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckConstCheatAdv`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckZeroChallengeGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckTranscriptRealGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckTranscriptSimGame`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckTranscriptDistinguisher`: concrete
  dishonest-dealer soundness and transcript zero-knowledge games/adversaries.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICSignature.icGen_receiverPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchGen_receiverPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.advantage_icUnblindedCheckGame_eq_one`: exact `0`-error
  receiver privacy and `1`-advantage unblinded separation.
* `Cslib.Crypto.Protocols.MPC.ICSignature.icForgeUnits_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.succProbability_icForgeUnitsConcreteGame_const`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchForgeUnits_succWithin`: single/batched unit-key
  `Game.SuccWithin` bounds and exact sharpness.
* `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckCheat_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.succProbability_dealerCheckCheatGame_const`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.succProbability_dealerCheckZeroChallengeGame_const`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckTranscript_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.advantage_dealerCheckTranscript_cheat`: dealer-check
  soundness, predictable-challenge break (`1`), transcript zero-knowledge (`0`), and transcript
  attack (`1 - (q n)⁻¹`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICSignature

open Cslib.Probability Cslib.Crypto Cslib.ProbComp
open scoped ENNReal NNReal

/-! ### 1. Receiver privacy (`icGen`, `icBatchGen`) and unblinded baseline attack -/

/-- Concrete receiver-view distinguishing game for single-vector `icGen (ZMod (q n)) (s n)`. -/
noncomputable def icGenViewGame (q : ℕ → ℕ) [∀ n, NeZero (q n)] (s : ∀ n, ZMod (q n))
    (D : ∀ n, CheckVec (ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let pair ← icGen (ZMod (q n)) (s n)
    D n pair.snd

private theorem eval_bind_snd {α β : Type} (p : ProbComp (α × β)) (f : β → ProbComp Bool) :
    ProbComp.eval (do let pair ← p; f pair.snd) =
      ((ProbComp.eval p).map Prod.snd).bind fun y => ProbComp.eval (f y) := by
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_map]
  rfl

/-- Exact `0`-error concrete receiver privacy for `icGen` across arbitrary secrets and arbitrary
`{Within}`. -/
theorem icGen_receiverPrivacy_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (s₁ s₂ : ∀ n, ZMod (q n))
    (Within : ℕ → Resource → (∀ n, CheckVec (ZMod (q n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (icGenViewGame q s₁) (icGenViewGame q s₂) Within
      (fun _ _ => 0) := by
  intro n _ D _
  simp only [icGenViewGame, eval_bind_snd, icGen_receiverView_indep (s₁ n) (s₂ n)]
  exact (Game.advantage_self _).le

/-- Concrete receiver-view distinguishing game for `k`-fold batched
`icBatchGen (ZMod (q n)) (k n) (s n)`. -/
noncomputable def icBatchGenViewGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)] (s : ∀ n, ZMod (q n))
    (D : ∀ n, (Fin (k n) → CheckVec (ZMod (q n))) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let pair ← icBatchGen (ZMod (q n)) (k n) (s n)
    D n pair.snd

/-- Exact `0`-error concrete receiver privacy for `icBatchGen` across arbitrary `{Within}`. -/
theorem icBatchGen_receiverPrivacy_indistinguishableWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (s₁ s₂ : ∀ n, ZMod (q n))
    (Within : ℕ → Resource → (∀ n, (Fin (k n) → CheckVec (ZMod (q n))) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (icBatchGenViewGame q k s₁) (icBatchGenViewGame q k s₂)
      Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [icBatchGenViewGame, eval_bind_snd, icBatchGen_receiverView_indep (s₁ n) (s₂ n)]
  exact (Game.advantage_self _).le

/-- Unblinded check-vector baseline (`y = 0`, leaking `c = s`) used to witness the privacy break
when blinding is omitted. -/
noncomputable def icUnblindedCheckGame (q : ℕ → ℕ) [∀ n, NeZero (q n)] (s : ∀ n, ZMod (q n))
    (D : ∀ n, CheckVec (ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let b ← $ᵗ (ZMod (q n))ˣ
    D n ⟨b.val, s n⟩

/-- Distinguisher checking whether an unblinded check tag equals `s₁ n`. -/
@[expose] def icUnblindedTagDistinguisher (q : ℕ → ℕ) (s₁ : ∀ n, ZMod (q n)) :
    ∀ n, CheckVec (ZMod (q n)) → ProbComp Bool :=
  fun n cv => pure (decide (cv.tag = s₁ n))

/-- When `s₁ n ≠ s₂ n`, `icUnblindedTagDistinguisher` achieves advantage `1` on
`icUnblindedCheckGame`. -/
theorem advantage_icUnblindedCheckGame_eq_one (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    {s₁ s₂ : ∀ n, ZMod (q n)} {n : ℕ} (hne : s₁ n ≠ s₂ n) :
    Game.advantage
      (icUnblindedCheckGame q s₁ (icUnblindedTagDistinguisher q s₁) n)
      (icUnblindedCheckGame q s₂ (icUnblindedTagDistinguisher q s₁) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm ?_ ?_ <;>
    simp [icUnblindedCheckGame, icUnblindedTagDistinguisher, hne.symm]

/-! ### 2. Single-vector and batched unit-key unforgeability (`Game.SuccWithin`) -/

/-- Concrete single-vector unit-key forging game lifting `icForgeUnitsGame`: adversary `A n`
chooses `sig'` and wins iff `sig'.val ≠ (sig n).val` and `icForgeUnitsGame` accepts. -/
noncomputable def icForgeUnitsConcreteGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (sig : ∀ n, Signature (ZMod (q n))) (A : ∀ n, ProbComp (Signature (ZMod (q n)))) (n : ℕ) :
    Game :=
  ProbComp.eval do
    let sig' ← A n
    if sig'.val = (sig n).val then return false
    else icForgeUnitsGame (ZMod (q n)) (sig n) sig'

/-- Exact `(q n - 1 : ℝ≥0)⁻¹` single-vector unit-key unforgeability in `Game.SuccWithin` over
arbitrary `{Within}`. -/
theorem icForgeUnits_succWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (sig : ∀ n, Signature (ZMod (q n)))
    (Within : ℕ → Resource → (∀ n, ProbComp (Signature (ZMod (q n)))) → Prop) :
    Game.SuccWithin (icForgeUnitsConcreteGame q sig) Within
      (fun n _ => ((q n - 1 : ℕ) : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (icForgeUnitsConcreteGame q sig A n) true ≤ ((q n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [icForgeUnitsConcreteGame, ProbComp.eval_bind]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro sig' _
    by_cases h0 : sig'.val = (sig n).val
    · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, zero_le]
    · simp only [h0, ↓reduceIte, eval_icForgeUnitsGame_eq h0, ZMod.card]
      split_ifs <;> simp only [zero_le, le_rfl]
  have hne : q n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime (q n)).one_lt
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Shift adversary for `icForgeUnitsConcreteGame` returning `⟨(sig n).val + 1, (sig n).mask + 1⟩`.
-/
@[expose] def icForgeConstShiftAdv (q : ℕ → ℕ) (sig : ∀ n, Signature (ZMod (q n))) :
    ∀ n, ProbComp (Signature (ZMod (q n))) :=
  fun n => pure ⟨(sig n).val + 1, (sig n).mask + 1⟩

/-- `icForgeConstShiftAdv` achieves exact success probability `((q n - 1 : ℕ) : ℝ≥0)⁻¹` on
`icForgeUnitsConcreteGame` when `q n` is prime. -/
theorem succProbability_icForgeUnitsConcreteGame_const {q : ℕ → ℕ} [∀ n, Fact (Nat.Prime (q n))]
    (sig : ∀ n, Signature (ZMod (q n))) (n : ℕ) :
    Game.succProbability (icForgeUnitsConcreteGame q sig (icForgeConstShiftAdv q sig) n) =
      ((q n - 1 : ℕ) : ℝ≥0)⁻¹ := by
  have hs : (sig n).val + 1 ≠ (sig n).val := fun h =>
    one_ne_zero (by linear_combination h : (1 : ZMod (q n)) = 0)
  have hm : (sig n).mask + 1 ≠ (sig n).mask := fun h =>
    one_ne_zero (by linear_combination h : (1 : ZMod (q n)) = 0)
  simp only [Game.succProbability, icForgeUnitsConcreteGame, icForgeConstShiftAdv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hs, ↓reduceIte]
  rw [eval_icForgeUnitsGame_eq hs, ZMod.card, ite_eq_right hm]
  ennreal_to_nnreal

/-- Concrete `k`-fold batch unit-key forging game lifting `icBatchForgeUnitsAdvGame`. -/
noncomputable def icBatchForgeUnitsGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)]
    (s : ∀ n, ZMod (q n))
    (A : ∀ n, BatchSignature (ZMod (q n)) (k n) → ProbComp (BatchSignature (ZMod (q n)) (k n)))
    (n : ℕ) : Game :=
  ProbComp.eval (icBatchForgeUnitsAdvGame (ZMod (q n)) (k n) (s n) (A n))

/-- Concrete `k`-fold adaptive unforgeability bound `(((q n - 1) ^ k n : ℕ) : ℝ≥0)⁻¹` in
`Game.SuccWithin` over arbitrary `{Within}`. -/
theorem icBatchForgeUnits_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (s : ∀ n, ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, BatchSignature (ZMod (q n)) (k n) →
        ProbComp (BatchSignature (ZMod (q n)) (k n))) → Prop) :
    Game.SuccWithin (icBatchForgeUnitsGame q k s) Within
      (fun n _ => (((q n - 1) ^ k n : ℕ) : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hne : ((q n - 1) ^ k n : ℕ) ≠ 0 :=
    pow_ne_zero (k n) (Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime (q n)).one_lt)
  have hle := eval_icBatchForgeUnitsAdvGame_le (F := ZMod (q n)) (k := k n) (s n) (A n)
  rw [ZMod.card] at hle
  ennreal_to_nnreal [Game.succProbability, icBatchForgeUnitsGame] using hle

/-! ### 3. Dealer consistency-check soundness, transcript privacy, and sharpness -/

/-- Concrete dishonest-dealer game against `dealerCheckGame`: corrupt dealer `A` chooses the
auxiliary signature pair `(aux, auxTag)` before honest intermediary `I` draws challenge `d`. -/
noncomputable def dealerCheckCheatGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n)))
    (A : ∀ n, ProbComp (Signature (ZMod (q n)) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let auxPair ← A n
    dealerCheckGame (ZMod (q n)) (sig n) auxPair.1 (check n) auxPair.2

/-- Exact `(q n : ℝ≥0)⁻¹` soundness bound for `dealerCheckCheatGame` over arbitrary `{Within}`
whenever `∀ n, ¬ (check n).Verify (sig n)`. -/
theorem dealerCheckCheat_succWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n)))
    (hcheat : ∀ n, ¬ (check n).Verify (sig n))
    (Within : ℕ → Resource → (∀ n, ProbComp (Signature (ZMod (q n)) × ZMod (q n))) → Prop) :
    Game.SuccWithin (dealerCheckCheatGame q sig check) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (dealerCheckCheatGame q sig check A n) true ≤ ((q n : ℝ≥0∞)⁻¹) := by
    simp only [dealerCheckCheatGame, ProbComp.eval_bind]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro aux _
    simpa only [ZMod.card] using
      (eval_dealerCheckGame_cheat_eq (sig n) aux.1 (check n) aux.2 (hcheat n)).le
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Constant dishonest-dealer adversary choosing `(⟨0, 0⟩, 0)`. -/
@[expose] def dealerCheckConstCheatAdv (q : ℕ → ℕ) :
    ∀ n, ProbComp (Signature (ZMod (q n)) × ZMod (q n)) :=
  fun _ => pure (⟨0, 0⟩, 0)

/-- `dealerCheckConstCheatAdv` passes `dealerCheckCheatGame` with exact probability
`(q n : ℝ≥0)⁻¹` whenever `¬ (check n).Verify (sig n)`. -/
theorem succProbability_dealerCheckCheatGame_const (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n)))
    {n : ℕ} (hcheat : ¬ (check n).Verify (sig n)) :
    Game.succProbability (dealerCheckCheatGame q sig check (dealerCheckConstCheatAdv q) n) =
      (q n : ℝ≥0)⁻¹ := by
  have heq := eval_dealerCheckGame_cheat_eq (sig n) ⟨0, 0⟩ (check n) 0 hcheat
  rw [ZMod.card] at heq
  ennreal_to_nnreal [Game.succProbability, dealerCheckCheatGame, dealerCheckConstCheatAdv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using heq

/-- Predictable-challenge (`d = 0`) dealer-check baseline showing why `d` must be random. -/
noncomputable def dealerCheckZeroChallengeGame (q : ℕ → ℕ)
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n)))
    (A : ∀ n, ProbComp (Signature (ZMod (q n)) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let auxPair ← A n
    return dealerCheckAccept (sig n) auxPair.1 (check n) auxPair.2 0

/-- Under predictable challenge `d = 0`, `dealerCheckConstCheatAdv` passes unconditionally with
probability `1`. -/
theorem succProbability_dealerCheckZeroChallengeGame_const (q : ℕ → ℕ)
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n))) (n : ℕ) :
    Game.succProbability
        (dealerCheckZeroChallengeGame q sig check (dealerCheckConstCheatAdv q) n) = 1 := by
  exact Game.succProbability_eq_one_of_support (by
    simp [dealerCheckZeroChallengeGame, dealerCheckConstCheatAdv, dealerCheckAccept,
      CheckVec.Verify])

/-- Real transcript distinguishing game for the dealer consistency check. -/
noncomputable def dealerCheckTranscriptRealGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n)))
    (D : ∀ n, (ZMod (q n) × ZMod (q n) × Signature (ZMod (q n))) → ProbComp Bool) (n : ℕ) :
    Game :=
  ProbComp.eval do
    let s₀ ← $ᵗ ZMod (q n)
    let y₀ ← $ᵗ ZMod (q n)
    let d ← $ᵗ ZMod (q n)
    let sig₁ : Signature (ZMod (q n)) := ⟨s₀ + d * (sig n).val, y₀ + d * (sig n).mask⟩
    D n (s₀ + y₀ * (check n).key, d, sig₁)

/-- Simulated transcript distinguishing game for the dealer consistency check. -/
noncomputable def dealerCheckTranscriptSimGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (check : ∀ n, CheckVec (ZMod (q n)))
    (D : ∀ n, (ZMod (q n) × ZMod (q n) × Signature (ZMod (q n))) → ProbComp Bool) (n : ℕ) :
    Game :=
  ProbComp.eval do
    let d ← $ᵗ ZMod (q n)
    let s₁ ← $ᵗ ZMod (q n)
    let y₁ ← $ᵗ ZMod (q n)
    D n (s₁ + y₁ * (check n).key - d * (check n).tag, d, (⟨s₁, y₁⟩ : Signature (ZMod (q n))))

/-- Exact `0`-error concrete zero-knowledge of the dealer consistency-check transcript when
`∀ n, (check n).Verify (sig n)`. -/
theorem dealerCheckTranscript_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n)))
    (hprim : ∀ n, (check n).Verify (sig n))
    (Within : ℕ → Resource →
      (∀ n, (ZMod (q n) × ZMod (q n) × Signature (ZMod (q n))) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (dealerCheckTranscriptRealGame q sig check)
      (dealerCheckTranscriptSimGame q check) Within (fun _ _ => 0) := by
  intro n _ D _
  have heq := congrArg (·.bind fun tr => ProbComp.eval (D n tr))
    (eval_dealerCheckTranscript_eq (sig n) (check n) (hprim n))
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] at heq
  simp only [dealerCheckTranscriptRealGame, dealerCheckTranscriptSimGame, ProbComp.eval_bind]
  rw [heq]
  exact (Game.advantage_self _).le

/-- Distinguisher checking the simulator transcript relation
`auxTag = sig₁.val + sig₁.mask * check.key - d * check.tag`. -/
@[expose] def dealerCheckTranscriptDistinguisher (q : ℕ → ℕ) (check : ∀ n, CheckVec (ZMod (q n))) :
    ∀ n, (ZMod (q n) × ZMod (q n) × Signature (ZMod (q n))) → ProbComp Bool :=
  fun n (auxTag, d, sig₁) =>
    pure (decide (auxTag = sig₁.val + sig₁.mask * (check n).key - d * (check n).tag))

/-- When `¬ (check n).Verify (sig n)`, `dealerCheckTranscriptDistinguisher` achieves advantage
`1 - (q n : ℝ≥0)⁻¹` between real and simulated transcripts. -/
theorem advantage_dealerCheckTranscript_cheat (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (sig : ∀ n, Signature (ZMod (q n))) (check : ∀ n, CheckVec (ZMod (q n))) {n : ℕ}
    (hcheat : ¬ (check n).Verify (sig n)) :
    Game.advantage
      (dealerCheckTranscriptRealGame q sig check (dealerCheckTranscriptDistinguisher q check) n)
      (dealerCheckTranscriptSimGame q check (dealerCheckTranscriptDistinguisher q check) n) =
      1 - (q n : ℝ≥0)⁻¹ := by
  have hsim : dealerCheckTranscriptSimGame q check (dealerCheckTranscriptDistinguisher q check) n =
      PMF.pure true := by
    simp only [dealerCheckTranscriptSimGame, dealerCheckTranscriptDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, decide_true, PMF.bind_const]
  have hreal_true : (dealerCheckTranscriptRealGame q sig check
      (dealerCheckTranscriptDistinguisher q check) n) true = (q n : ℝ≥0∞)⁻¹ := by
    have hne : (sig n).val + (sig n).mask * (check n).key - (check n).tag ≠ 0 :=
      sub_ne_zero.mpr hcheat
    have heq (s₀ y₀ d : ZMod (q n)) :
        decide (s₀ + y₀ * (check n).key =
          (s₀ + d * (sig n).val) + (y₀ + d * (sig n).mask) * (check n).key - d * (check n).tag) =
          decide ((0 : ZMod (q n)) = d) := by
      rw [decide_eq_decide]
      have hid : (s₀ + d * (sig n).val) + (y₀ + d * (sig n).mask) * (check n).key -
          d * (check n).tag = (s₀ + y₀ * (check n).key) +
            d * ((sig n).val + (sig n).mask * (check n).key - (check n).tag) := by ring
      rw [hid, eq_comm, add_eq_left, mul_eq_zero, or_iff_left hne, eq_comm]
    simp only [dealerCheckTranscriptRealGame, dealerCheckTranscriptDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hconst : ∀ s₀ y₀ : ZMod (q n),
        ((PMF.uniformOfFintype (ZMod (q n))).bind fun d =>
          PMF.pure (decide (s₀ + y₀ * (check n).key =
            (s₀ + d * (sig n).val) + (y₀ + d * (sig n).mask) * (check n).key -
              d * (check n).tag))) true = (q n : ℝ≥0∞)⁻¹ := by
      intro s₀ y₀
      simp_rw [heq s₀ y₀]
      rw [Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun s₀ =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun y₀ => hconst s₀ y₀]
  rw [hsim, Game.advantage_comm, Game.advantage_pure_true_left, Game.failProbability_eq]
  ennreal_to_nnreal [Game.succProbability, hreal_true]

end Cslib.Crypto.Protocols.MPC.ICSignature
