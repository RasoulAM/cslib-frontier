/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Break and Salted Separation for Chameleon Hash

Without a public salt (`Salt = Unit`), an offline preprocessing adversary given
`H : Unit x (G x M) -> ZMod q` can store the table
`pk |-> H ((), (pk, m1)) - H ((), (pk, m0))` in `S` advice bits whenever `|G -> ZMod q| <= 2 ^ S`.
Online, given `pk = sk * g`, the unbounded adversary recovers a scalar `sk'` with `sk' * g = pk`,
decodes `delta = H ((), (pk, m1)) - H ((), (pk, m0))`, and outputs `(m0, delta * sk', m1, 0)` with
zero online random-oracle queries (`T = 0`), colliding with exact probability `1` (even without
assuming injectivity of `k |-> k * g` or any discrete-log assumption).

Because the oracle hashes `(pk, m)` (key-prefixing), a probability-`1` lookup table stores one
scalar per public key (`|G -> ZMod q| = q ^ |G|`). On `ZMod 17` with `M = Bool`, `S = 70`
(`17 ^ 17 <= 2 ^ 70`), and `T = 0`:

* Unsalted (`Salt = Unit`): `unsaltedChCollAdversary` succeeds with exact probability `1`.
* Salted (`Salt = BitString 16`): every `(70, 0)`-`AI-ROM` adversary succeeds with probability
  strictly below `1 / 4` unconditionally (via `airom_chColl_zero_queries_le_two`, no DL assumption).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChameleonHash.unsaltedChCollAdversary`: zero-RO-query preprocessing
  collision finder against unsalted (`Salt = Unit`) chameleon hash.

## Main results

* `Cslib.Crypto.AIROM.SaltedChameleonHash.isQueryBounded_unsaltedChCollAdversary`: zero online
  oracle queries.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.succProbability_unsaltedChCollAdversary_eq_one`: exact
  probability-`1` break without salt whenever `m0 != m1` and `|G -> ZMod q| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.salted_vs_unsalted_chameleon_hash_separation`:
  unconditional concrete `ZMod 17` separation witness (`= 1` unsalted vs `< 1 / 4` salted at
  `S = 70`, `T = 0`, `Salt = BitString 16`).
-/

namespace Cslib.Crypto.AIROM.SaltedChameleonHash

open Cslib.Probability Cslib.ProbOracleComp

private noncomputable def recoverScalar (q : ℕ) {G : Type} [SMul (ZMod q) G] (g pk : G) :
    ZMod q :=
  @Function.invFun (ZMod q) G ⟨0⟩ (fun k : ZMod q => k • g) pk

private theorem recoverScalar_smul {q : ℕ} {G : Type} [SMul (ZMod q) G] (g : G) (sk : ZMod q) :
    recoverScalar q g (sk • g) • g = sk • g :=
  @Function.invFun_eq (ZMod q) G ⟨0⟩ (fun k : ZMod q => k • g) (sk • g) ⟨sk, rfl⟩

/-- Zero-RO-query preprocessing collision adversary against unsalted (`Salt = Unit`) chameleon
hash: encodes `fun pk => H ((), (pk, m1)) - H ((), (pk, m0))` into `S` advice bits, then online
recovers a scalar `sk'` with `sk' * g = pk` and outputs `(m0, m1, delta pk * sk', 0)`. -/
public noncomputable def unsaltedChCollAdversary {G M : Type} {q S : ℕ}
    [SMul (ZMod q) G] [Fintype G] [DecidableEq G] [NeZero q]
    (g : G) (m0 m1 : M) (hS : Fintype.card (G → ZMod q) ≤ 2 ^ S) :
    ChAdversary G Unit M q S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (G → ZMod q) hS fun pk =>
      H ((), (pk, m1)) - H ((), (pk, m0))
  online σ c :=
    open scoped Classical in
    let tbl : G → ZMod q := Function.invFun (BitString.fintypeEncodingOfCardLe (G → ZMod q) hS) σ
    pure ⟨m0, m1, tbl c.pk * recoverScalar q g c.pk, 0⟩

/-- `unsaltedChCollAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedChCollAdversary {G M : Type} {q S : ℕ}
    [SMul (ZMod q) G] [Fintype G] [DecidableEq G] [NeZero q]
    (g : G) (m0 m1 : M) (hS : Fintype.card (G → ZMod q) ≤ 2 ^ S) :
    (unsaltedChCollAdversary g m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Chameleon-Hash Collision Break.** Without salt (`Salt = Unit`), whenever `m0 != m1`
and `|G -> ZMod q| <= 2 ^ S`, `unsaltedChCollAdversary` finds a valid collision with exact
probability `1` using zero online oracle queries and no discrete-log assumption. -/
public theorem succProbability_unsaltedChCollAdversary_eq_one {G M : Type} {q S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (g : G) {m0 m1 : M} (hm : m0 ≠ m1) (hS : Fintype.card (G → ZMod q) ≤ 2 ^ S) :
    Game.succProbability (chCollGame (Salt := Unit) g (unsaltedChCollAdversary g m0 m1 hS)) =
      1 := by
  have hgame :
      chCollGame (Salt := Unit) g (unsaltedChCollAdversary g m0 m1 hS) = PMF.pure true := by
    unfold chCollGame airomGame chCollExp unsaltedChCollAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    let pk : G := (sk : ZMod q) • g
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (G → ZMod q) hS)
        (BitString.fintypeEncodingOfCardLe (G → ZMod q) hS
          (fun pk' => H ((), (pk', m1)) - H ((), (pk', m0)))) =
        fun pk' => H ((), (pk', m1)) - H ((), (pk', m0)) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G → ZMod q) hS).injective _
    have hrec : recoverScalar q g pk • g = pk := recoverScalar_smul g (sk : ZMod q)
    have hcoll : chHashEval g pk ((H ((), (pk, m1)) - H ((), (pk, m0))) * recoverScalar q g pk)
        (H ((), (pk, m0))) = chHashEval g pk 0 (H ((), (pk, m1))) := by
      simp only [chHashEval, mul_smul, hrec, zero_smul, zero_add, sub_smul]
      abel
    change PMF.pure (decide (m0 ≠ m1 ∧ _)) = PMF.pure true
    rw [hinv]
    exact congrArg PMF.pure (decide_eq_true ⟨hm, hcoll⟩)
  rw [hgame]
  simp [Game.succProbability]

/-- **Unconditional Salted vs. Unsalted Chameleon-Hash Separation Witness.**
On `G = ZMod 17`, `g = 1`, `M = Bool`, `S = 70` (`17 ^ 17 <= 2 ^ 70`), and `T = 0` online oracle
queries: unsalted (`Salt = Unit`) chameleon hashing is broken with exact probability `1`, whereas
every `(70, 0)`-`AI-ROM` adversary against salted chameleon hashing with `Salt = BitString 16`
succeeds with probability strictly below `1 / 4` (with no discrete-log assumption). -/
public theorem salted_vs_unsalted_chameleon_hash_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    (∃ (hS : Fintype.card (ZMod 17 → ZMod 17) ≤ 2 ^ 70),
      (unsaltedChCollAdversary (1 : ZMod 17) false true hS).IsQueryBounded 0 ∧
      Game.succProbability (chCollGame (Salt := Unit) (1 : ZMod 17)
        (unsaltedChCollAdversary (1 : ZMod 17) false true hS)) = 1) ∧
    (∀ (A : ChAdversary (ZMod 17) (BitString 16) Bool 17 70),
      A.IsQueryBounded 0 →
      (Game.succProbability (chCollGame (1 : ZMod 17) A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  constructor
  · have hS : Fintype.card (ZMod 17 → ZMod 17) ≤ 2 ^ 70 := by
      rw [Fintype.card_fun, ZMod.card 17]
      norm_num
    exact ⟨hS, isQueryBounded_unsaltedChCollAdversary (1 : ZMod 17) false true hS,
      succProbability_unsaltedChCollAdversary_eq_one (1 : ZMod 17) Bool.false_ne_true hS⟩
  · intro A hA
    have hinj : Function.Injective fun k : ZMod 17 => k • (1 : ZMod 17) := fun x y h => by
      simpa [smul_eq_mul] using h
    have h := airom_chColl_zero_queries_le_two (S := 70) (P := 148) (slack := 4)
      (1 : ZMod 17) hinj A hA (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow] at h
    linarith

end Cslib.Crypto.AIROM.SaltedChameleonHash
