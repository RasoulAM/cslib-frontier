/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep
public import CslibFrontier.Crypto.Computational.GenericGroup.DiffieHellman
public import CslibFrontier.Crypto.Computational.GenericGroup.DiscreteLog
public import CslibFrontier.Crypto.Computational.GenericGroup.LinearGame
public import CslibFrontier.Crypto.Computational.GenericGroup.Power
public import CslibFrontier.Crypto.Computational.GenericGroup.RecursiveDlog
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum

/-!
# Concrete query-bounded generic-group security and matching upper bounds

Packages Shoup's generic-group lower bounds (`dlogGame`, `cdhGame`, `linearGame`) into
resource-indexed `Game.SuccWithin` bounds (`[BonehShoup2023]`, §§16.3, 16.7), pairs them with
exact `succProbability = 1` solvers (`bsgsDlogAdversary`, `bsgsCdhAdversary`,
`recursiveDlogAdversary` on `q = 2 ^ ℓ`), and derives `¬ Game.SuccWithin` tightness and
power-of-two refutations.

## Main definitions

* `Cslib.Crypto.GenericGroup.dlogFamilyGame`, `Cslib.Crypto.GenericGroup.WithinGroupDlog`,
  `Cslib.Crypto.GenericGroup.cdhFamilyGame`, `Cslib.Crypto.GenericGroup.WithinGroupCdh`,
  `Cslib.Crypto.GenericGroup.linearFamilyGame`, `Cslib.Crypto.GenericGroup.WithinGroupLinear`:
  family-indexed generic-group games and query-budget admissibility predicates.
* `Cslib.Crypto.GenericGroup.bsgsDlogAdversary`, `Cslib.Crypto.GenericGroup.bsgsSqrtDlogAdversary`,
  `Cslib.Crypto.GenericGroup.bsgsCdhAdversary`, `Cslib.Crypto.GenericGroup.bsgsSqrtCdhAdversary`,
  `Cslib.Crypto.GenericGroup.recursiveDlogAdversary`: query-bounded generic-group solvers.

## Main results

* `Cslib.Crypto.GenericGroup.succWithin_dlogFamilyGame_choose`,
  `Cslib.Crypto.GenericGroup.succWithin_cdhFamilyGame_choose`,
  `Cslib.Crypto.GenericGroup.succWithin_linearFamilyGame`: concrete `Game.SuccWithin` query bounds
  packaging the sharp `.choose 2` / linear bounds from `DiscreteLog`, `DiffieHellman`, and
  `LinearGame` (where `generic-group-dlog-lower-bound` and `generic-group-cdh-lower-bound`
  register the rounded bounds and note the `.choose 2` bounds in scope, and `LinearGame` is
  unregistered).
* `Cslib.Crypto.GenericGroup.not_succWithin_dlogFamilyGame_of_bsgs`,
  `Cslib.Crypto.GenericGroup.not_succWithin_cdhFamilyGame_of_bsgs`,
  `Cslib.Crypto.GenericGroup.not_succWithin_dlogFamilyGame_of_two_pow`: unconditional
  `¬ Game.SuccWithin` tightness and power-of-two refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  16.1.1 (pp. 682-684; BSGS algorithm on pp. 682-683), Section 16.1.2.1-16.1.2.2 (pp. 684-686,
  Algorithm RDL / `recursiveDlog`), Section 16.3, Theorem 16.3 (pp. 693-695), and Section 16.7,
  Exercise 16.5(a) (p. 708).
-/

public section

namespace Cslib.Crypto.GenericGroup

open Cslib Probability OracleComp
open scoped NNReal

/-! ### Helpers for embedding pure oracle programs into `runLabeled` -/

private theorem runLabeled_liftRight {q : ℕ} {S α : Type} (L : ZMod q → S)
    (prog : OracleComp (GroupOracleSpec q S) α) :
    runLabeled L (OracleComp.liftRight (spec₁ := unifSpec) prog) =
      PMF.pure (prog.evalPure (answer L)) := by
  unfold runLabeled
  rw [OracleComp.interpret_sumHandler_liftRight, ← OracleComp.evalWith_eq_interpret,
    OracleComp.evalWith_pure_oracle]

private theorem succProbability_dlogGame_liftRight_eq_one {q : ℕ} {S : Type}
    [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (prog : S → S → OracleComp (GroupOracleSpec q S) (ZMod q))
    (heval : ∀ (L : ZMod q ↪ S) (α : ZMod q),
      (prog (L 1) (L α)).evalPure (answer (L : ZMod q → S)) = α) :
    (dlogGame (fun g u => OracleComp.liftRight (prog g u))).succProbability = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp [dlogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, runLabeled_liftRight, heval,
    PMF.bind_const]

private theorem le_succ_sqrt_mul_self {q : ℕ} [NeZero q] :
    q ≤ (Nat.sqrt (q - 1) + 1) * (Nat.sqrt (q - 1) + 1) := by
  have hlt := Nat.lt_succ_sqrt (q - 1)
  have hpos := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Nat.succ_eq_add_one] at hlt
  omega

/-! ### Family-indexed `Game.SuccWithin` query bounds -/

section FamilyBounds

variable (q : ℕ → ℕ) (S : ℕ → Type)

/-- Family-indexed generic-group discrete-logarithm game. -/
@[expose] noncomputable def dlogFamilyGame [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (ZMod (q n))) (n : ℕ) :
    Game :=
  dlogGame (A n)

/-- Query budget predicate for `dlogFamilyGame`. -/
@[expose] def WithinGroupDlog (n T : ℕ)
    (A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (ZMod (q n))) : Prop :=
  ∀ g u, (A n g u).IsQueryBounded T

/-- **Concrete DLOG query bound, sharp binomial form**: unregistered packaging of the pre-rounding
`.choose 2` bound `succProbability_dlogGame_le_choose` noted in the scope of
`generic-group-dlog-lower-bound` (which registers the rounded bound `succProbability_dlogGame_le`
for `[BonehShoup2023]`, Theorem 16.3, eq. (16.6)). -/
theorem succWithin_dlogFamilyGame_choose [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] (hq : ∀ n, (q n).Prime) :
    Game.SuccWithin (dlogFamilyGame q S) (WithinGroupDlog q S)
      (fun n T => (((3 * T + 2).choose 2 + 1 : ℕ) : ℝ≥0) / q n) :=
  fun n _ _ hA => succProbability_dlogGame_le_choose (hq n) hA

/-- Family-indexed generic-group CDH game. -/
@[expose] noncomputable def cdhFamilyGame [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (A : ∀ n, S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (S n)) (n : ℕ) :
    Game :=
  cdhGame (A n)

/-- Concrete query-budget admissibility predicate for `cdhFamilyGame`. -/
@[expose] def WithinGroupCdh (n T : ℕ)
    (A : ∀ n, S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (S n)) : Prop :=
  ∀ g u v, (A n g u v).IsQueryBounded T

/-- **Concrete CDH query bound, sharp binomial form**: unregistered packaging of the pre-rounding
`.choose 2` bound `succProbability_cdhGame_le_choose` noted in the scope of
`generic-group-cdh-lower-bound` (which registers the rounded bound `succProbability_cdhGame_le` for
`[BonehShoup2023]`, Section 16.7, Exercise 16.5(a), p. 708). -/
theorem succWithin_cdhFamilyGame_choose [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, Nonempty (ZMod (q n) ↪ S n)] (hq : ∀ n, (q n).Prime) :
    Game.SuccWithin (cdhFamilyGame q S) (WithinGroupCdh q S)
      (fun n T => (((3 * T + 4).choose 2 + 2 : ℕ) : ℝ≥0) / q n) :=
  fun n _ _ hA => succProbability_cdhGame_le_choose (hq n) hA

/-- Family-indexed generic-group game with linear inputs. -/
@[expose] noncomputable def linearFamilyGame {ι κ γ : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (W : ∀ n, (ι n → ZMod (q n)) → γ n → (κ n → ZMod (q n)) → Bool)
    (A : ∀ n, S n → (ι n → S n) →
      ProbOracleComp (GroupOracleSpec (q n) (S n)) (γ n × (κ n → S n))) (n : ℕ) : Game :=
  linearGame (W n) (A n)

/-- Concrete query-budget admissibility predicate for `linearFamilyGame`. -/
@[expose] def WithinGroupLinear {ι κ γ : ℕ → Type} (n T : ℕ)
    (A : ∀ n, S n → (ι n → S n) →
      ProbOracleComp (GroupOracleSpec (q n) (S n)) (γ n × (κ n → S n))) : Prop :=
  ∀ g u, (A n g u).IsQueryBounded T

/-- **Concrete linear-input generic-group query bound**: unregistered packaging of
`succProbability_linearGame_le` from `LinearGame`. -/
theorem succWithin_linearFamilyGame {ι κ γ : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] (hq : ∀ n, (q n).Prime)
    (W : ∀ n, (ι n → ZMod (q n)) → γ n → (κ n → ZMod (q n)) → Bool) (ε : ℕ → ℝ≥0)
    (hW : ∀ (n : ℕ) (o : γ n) (F : κ n → (ι n → ZMod (q n)) × ZMod (q n)),
      (((Finset.univ.filter fun x : ι n → ZMod (q n) =>
        W n x o fun k => ∑ i, (F k).1 i * x i + (F k).2).card : ℕ) : ℝ≥0) ≤
          ε n * (q n : ℝ≥0) ^ Fintype.card (ι n)) :
    Game.SuccWithin (linearFamilyGame q S W) (WithinGroupLinear q S) (fun n T =>
      (((3 * T + Fintype.card (ι n) + 1 + Fintype.card (κ n)).choose 2 : ℕ) : ℝ≥0) / q n + ε n) :=
  fun n _ _ hA => succProbability_linearGame_le (hq n) (W n) hA (ε n) (hW n)

end FamilyBounds

/-! ### Matching `O(√q)` BSGS upper bounds and tightness refutations -/

section BSGS

variable {q : ℕ} {S : Type}

/-- Baby-step/giant-step lifted into `ProbOracleComp (GroupOracleSpec q S)` for `dlogGame`. -/
@[expose] def bsgsDlogAdversary [DecidableEq S] (m n : ℕ) (g u : S) :
    ProbOracleComp (GroupOracleSpec q S) (ZMod q) :=
  OracleComp.liftRight (babyStepGiantStep m n g u)

/-- `bsgsDlogAdversary m n` makes at most `(m - 1) + (n - 1)` group oracle queries. -/
theorem isQueryBounded_bsgsDlogAdversary [DecidableEq S] (m n : ℕ) (g u : S) :
    (bsgsDlogAdversary (q := q) m n g u).IsQueryBounded ((m - 1) + (n - 1)) :=
  OracleComp.IsCostBounded.liftRight (isQueryBounded_babyStepGiantStep m n g u) fun _ => le_rfl

/-- Balanced `m = n = Nat.sqrt (q - 1) + 1` specialization of `bsgsDlogAdversary`. -/
@[expose] def bsgsSqrtDlogAdversary [DecidableEq S] (q : ℕ) (g u : S) :
    ProbOracleComp (GroupOracleSpec q S) (ZMod q) :=
  bsgsDlogAdversary (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u

/-- `bsgsSqrtDlogAdversary q` makes at most `2 * Nat.sqrt (q - 1)` queries. -/
theorem isQueryBounded_bsgsSqrtDlogAdversary [DecidableEq S] (g u : S) :
    (bsgsSqrtDlogAdversary (S := S) q g u).IsQueryBounded (2 * Nat.sqrt (q - 1)) := by
  simpa only [bsgsSqrtDlogAdversary, Nat.add_sub_cancel, Nat.two_mul] using
    isQueryBounded_bsgsDlogAdversary (q := q) (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u

/-- **Exact `dlogGame` success probability of BSGS**: whenever `q ≠ 0` and `q ≤ m * n`,
`bsgsDlogAdversary m n` wins `dlogGame` with probability `1`. -/
theorem succProbability_dlogGame_bsgs_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] {m n : ℕ} (hmn : q ≤ m * n) :
    (dlogGame (bsgsDlogAdversary (q := q) (S := S) m n)).succProbability = 1 :=
  succProbability_dlogGame_liftRight_eq_one _ fun L α =>
    evalPure_babyStepGiantStep L.injective hmn α

/-- `bsgsSqrtDlogAdversary q` wins `dlogGame` with probability `1` for every `q ≠ 0`. -/
theorem succProbability_dlogGame_bsgsSqrt_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] :
    (dlogGame (bsgsSqrtDlogAdversary (S := S) q)).succProbability = 1 :=
  succProbability_dlogGame_bsgs_eq_one le_succ_sqrt_mul_self

/-- **Tightness of the concrete generic-group DLOG bound**: any sub-`1` `Game.SuccWithin` bound on
`dlogFamilyGame` fails once the query budget reaches `2 * Nat.sqrt (q n₀ - 1)`. -/
theorem not_succWithin_dlogFamilyGame_of_bsgs {q : ℕ → ℕ} {S : ℕ → Type}
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] {ε : ℕ → ℕ → ℝ≥0} {n₀ T : ℕ}
    (hT : 2 * Nat.sqrt (q n₀ - 1) ≤ T) (hε : ε n₀ T < 1) :
    ¬ Game.SuccWithin (dlogFamilyGame q S) (WithinGroupDlog q S) ε := by
  classical
  intro h
  let A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (ZMod (q n)) :=
    fun n g u => bsgsSqrtDlogAdversary (q n) g u
  have hwithin : WithinGroupDlog q S n₀ T A := fun _ _ =>
    (isQueryBounded_bsgsSqrtDlogAdversary _ _).mono hT
  have h1 : (dlogFamilyGame q S A n₀).succProbability = 1 :=
    succProbability_dlogGame_bsgsSqrt_eq_one
  exact not_lt_of_ge (h1 ▸ h n₀ T A hwithin) hε

/-- Generic-group CDH solver built from `babyStepGiantStep` followed by `power` (or `.label 0` when
the recovered discrete logarithm is `0`). -/
@[expose] def bsgsCdhAdversary [DecidableEq S] (m n : ℕ) (g u v : S) :
    ProbOracleComp (GroupOracleSpec q S) S :=
  OracleComp.liftRight do
    let α ← babyStepGiantStep m n g u
    if α.val = 0 then OracleComp.query (GroupQuery.label 0) else power v α.val

/-- Query budget for `bsgsCdhAdversary m n`: `(m - 1) + (n - 1) + max 1 (2 * Nat.log 2 (q - 1))`. -/
theorem isQueryBounded_bsgsCdhAdversary [NeZero q] [DecidableEq S] (m n : ℕ) (g u v : S) :
    (bsgsCdhAdversary (q := q) m n g u v).IsQueryBounded
      ((m - 1) + (n - 1) + max 1 (2 * Nat.log 2 (q - 1))) := by
  refine OracleComp.IsCostBounded.liftRight ?_ fun _ => le_rfl
  refine (isQueryBounded_babyStepGiantStep m n g u).bind fun α => ?_
  split_ifs with h0
  · exact (OracleComp.IsCostBounded.query _).mono (le_max_left 1 _)
  · refine (isQueryBounded_power v α.val).mono (le_trans ?_ (le_max_right 1 _))
    exact Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.le_pred_of_lt (ZMod.val_lt α)))

/-- Balanced `m = n = Nat.sqrt (q - 1) + 1` specialization of `bsgsCdhAdversary`. -/
@[expose] def bsgsSqrtCdhAdversary [DecidableEq S] (q : ℕ) (g u v : S) :
    ProbOracleComp (GroupOracleSpec q S) S :=
  bsgsCdhAdversary (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u v

/-- Balanced `bsgsSqrtCdhAdversary q` query bound: at most
`2 * Nat.sqrt (q - 1) + max 1 (2 * Nat.log 2 (q - 1))`. -/
theorem isQueryBounded_bsgsSqrtCdhAdversary [NeZero q] [DecidableEq S] (g u v : S) :
    (bsgsSqrtCdhAdversary (S := S) q g u v).IsQueryBounded
      (2 * Nat.sqrt (q - 1) + max 1 (2 * Nat.log 2 (q - 1))) := by
  simpa only [bsgsSqrtCdhAdversary, Nat.add_sub_cancel, Nat.two_mul] using
    isQueryBounded_bsgsCdhAdversary (q := q) (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u v

/-- **Exact `cdhGame` success probability of BSGS + `power`** when `q ≠ 0` and `q ≤ m * n`. -/
theorem succProbability_cdhGame_bsgs_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] {m n : ℕ} (hmn : q ≤ m * n) :
    (cdhGame (bsgsCdhAdversary (q := q) (S := S) m n)).succProbability = 1 := by
  have heval (L : ZMod q ↪ S) (α β : ZMod q) :
      (do
        let a ← babyStepGiantStep m n (L 1) (L α)
        if a.val = 0 then OracleComp.query (GroupQuery.label 0)
        else power (L β) a.val).evalPure (answer (L : ZMod q → S)) = L (α * β) := by
    simp only [OracleComp.evalPure_bind, evalPure_babyStepGiantStep L.injective hmn α]
    split_ifs with h0
    · simp [show α = 0 by simpa [ZMod.val_eq_zero] using h0]
    · rw [evalPure_power (fun _ _ => by rw [answer_op_label L.injective, one_mul, one_mul]) β
        (Nat.pos_of_ne_zero h0), ZMod.natCast_zmod_val]
  rw [Game.succProbability_eq_one_iff]
  simp only [cdhGame, bsgsCdhAdversary, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    runLabeled_liftRight, PMF.pure_bind, heval, decide_true, PMF.bind_const]

/-- `bsgsSqrtCdhAdversary q` wins `cdhGame` with probability `1` for every `q ≠ 0`. -/
theorem succProbability_cdhGame_bsgsSqrt_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] :
    (cdhGame (bsgsSqrtCdhAdversary (S := S) q)).succProbability = 1 :=
  succProbability_cdhGame_bsgs_eq_one le_succ_sqrt_mul_self

/-- **Tightness of the concrete generic-group CDH bound**: any sub-`1` `Game.SuccWithin` bound on
`cdhFamilyGame` fails once the query budget reaches
`2 * Nat.sqrt (q n₀ - 1) + max 1 (2 * Nat.log 2 (q n₀ - 1))`. -/
theorem not_succWithin_cdhFamilyGame_of_bsgs {q : ℕ → ℕ} {S : ℕ → Type}
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] {ε : ℕ → ℕ → ℝ≥0} {n₀ T : ℕ}
    (hT : 2 * Nat.sqrt (q n₀ - 1) + max 1 (2 * Nat.log 2 (q n₀ - 1)) ≤ T) (hε : ε n₀ T < 1) :
    ¬ Game.SuccWithin (cdhFamilyGame q S) (WithinGroupCdh q S) ε := by
  intro h
  let A : ∀ n, S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (S n) :=
    fun n g u v => bsgsSqrtCdhAdversary (q n) g u v
  have hwithin : WithinGroupCdh q S n₀ T A := fun _ _ _ =>
    (isQueryBounded_bsgsSqrtCdhAdversary _ _ _).mono hT
  have h1 : (cdhFamilyGame q S A n₀).succProbability = 1 := succProbability_cdhGame_bsgsSqrt_eq_one
  exact not_lt_of_ge (h1 ▸ h n₀ T A hwithin) hε

end BSGS

/-! ### Power-of-two Pohlig–Hellman (`q = 2 ^ ℓ`) refutation of the prime bound -/

section CompositeOrderBreak

/-- Discrete-logarithm adversary running `recursiveDlog (subgroupDlog 2) 2 ℓ` in `ZMod (2 ^ ℓ)`. -/
@[expose] def recursiveDlogAdversary {S : Type} [DecidableEq S] (ℓ : ℕ) (g u : S) :
    ProbOracleComp (GroupOracleSpec (2 ^ ℓ) S) (ZMod (2 ^ ℓ)) :=
  OracleComp.liftRight ((fun k => (k : ZMod (2 ^ ℓ))) <$> recursiveDlog (subgroupDlog 2) 2 ℓ g u)

/-- `recursiveDlogAdversary ℓ` makes at most `2 * ℓ + 6 * ℓ * Nat.clog 2 ℓ` queries for `1 ≤ ℓ`. -/
theorem isQueryBounded_recursiveDlogAdversary {S : Type} [DecidableEq S] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (g u : S) :
    (recursiveDlogAdversary (S := S) ℓ g u).IsQueryBounded (2 * ℓ + 6 * ℓ * Nat.clog 2 ℓ) := by
  refine OracleComp.IsCostBounded.liftRight ((OracleComp.isCostBounded_map_iff _ _ _).mpr ?_)
    fun _ => le_rfl
  have hb : ∀ g u : S, OracleComp.IsQueryBounded (subgroupDlog (q := 2 ^ ℓ) 2 g u) 2 :=
    fun g u => by simpa using isQueryBounded_subgroupDlog (q := 2 ^ ℓ) 2 g u
  simpa [show Nat.clog 2 2 = 1 by decide, mul_one, Nat.mul_comm ℓ 2] using
    isQueryBounded_recursiveDlog hb (by omega : 2 ≤ 2) ℓ hℓ g u

/-- **Exact `dlogGame` success probability of `recursiveDlog` on `q = 2 ^ ℓ`** (`1 ≤ ℓ`): wins
with probability `1`. -/
theorem succProbability_dlogGame_recursive_two_pow_eq_one {S : Type} {ℓ : ℕ} [Fintype S]
    [DecidableEq S] [Nonempty (ZMod (2 ^ ℓ) ↪ S)] (hℓ : 1 ≤ ℓ) :
    (dlogGame (recursiveDlogAdversary (S := S) ℓ)).succProbability = 1 :=
  succProbability_dlogGame_liftRight_eq_one _ fun L α => by
    simp [(recursiveDlog_two_pow hℓ L.injective α).1]

/-- **Power-of-two Pohlig–Hellman refutation**: for a family of orders `2 ^ ℓ n` with `1 ≤ ℓ n₀`
(composite for `2 ≤ ℓ n₀`), any sub-`1` `Game.SuccWithin` bound on `dlogFamilyGame` fails once the
query budget reaches `2 * ℓ n₀ + 6 * ℓ n₀ * Nat.clog 2 (ℓ n₀)`. -/
theorem not_succWithin_dlogFamilyGame_of_two_pow {ℓ : ℕ → ℕ} {S : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, Nonempty (ZMod (2 ^ ℓ n) ↪ S n)]
    {ε : ℕ → ℕ → ℝ≥0} {n₀ T : ℕ} (hℓ : 1 ≤ ℓ n₀)
    (hT : 2 * ℓ n₀ + 6 * ℓ n₀ * Nat.clog 2 (ℓ n₀) ≤ T) (hε : ε n₀ T < 1) :
    ¬ Game.SuccWithin (dlogFamilyGame (fun n => 2 ^ ℓ n) S)
      (WithinGroupDlog (fun n => 2 ^ ℓ n) S) ε := by
  classical
  intro h
  let A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (2 ^ ℓ n) (S n)) (ZMod (2 ^ ℓ n)) :=
    fun n g u => recursiveDlogAdversary (ℓ n) g u
  have hwithin : WithinGroupDlog (fun n => 2 ^ ℓ n) S n₀ T A := fun g u =>
    (isQueryBounded_recursiveDlogAdversary hℓ g u).mono hT
  have h1 : (dlogFamilyGame (fun n => 2 ^ ℓ n) S A n₀).succProbability = 1 :=
    succProbability_dlogGame_recursive_two_pow_eq_one hℓ
  exact not_lt_of_ge (h1 ▸ h n₀ T A hwithin) hε

end CompositeOrderBreak

end Cslib.Crypto.GenericGroup
