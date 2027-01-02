/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Salted-HORS Preprocessing Break, Separation Witness, and Non-Vacuity Examples

Constructs a zero-oracle-query, zero-signing-query preprocessing adversary against unsalted
(`Salt = Unit`) HORS reusing `Cslib.Crypto.AIROM.tableEmb`: storing a preimage table `R -> R`
for index `i0` breaks unsalted HORS with exact probability `1` whenever `k = 1`, `S m0 0 = i0`,
and `|R -> R| <= 2 ^ S_adv` (since `pk i0 = H ((), i0, sk i0)` always has a preimage).

Combines this with `airom_saltedHors_le_two` to yield a concrete few-time (`t = 3, k = 1, r = 2`)
salted-vs-unsalted separation (`= 1` unsalted vs `< 1 / 4` salted), plus closed non-vacuity and
boundary witnesses covering `t = 0, k = 0, r = 0, P = 0, T = 0`, nontrivial `k = 2, r = 1` subset
resilience, `T = 1` strictly below `1`, `S_adv = 0` pure-ROM, balanced square-root bounds, and
asymptotic `Negligible` security.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHORS.unsaltedHorsAdversary`: zero-query preprocessing forger against
  unsalted (`Salt = Unit`) HORS.

## Main results

* `Cslib.Crypto.AIROM.SaltedHORS.isQueryBounded_unsaltedHorsAdversary`: makes zero online queries.
* `Cslib.Crypto.AIROM.SaltedHORS.succProbability_unsaltedHors_eq_one`: exact probability-`1` break
  for unsalted HORS.
* `Cslib.Crypto.AIROM.SaltedHORS.salted_vs_unsalted_hors_separation`: concrete few-time
  (`t = 3, k = 1, r = 2`, `K = R = BitString 6`, `S_adv = 384`, `T = 0`) separation (`= 1` unsalted
  vs `< 1 / 4` salted with `Salt = BitString 12`).
-/

namespace Cslib.Crypto.AIROM.SaltedHORS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted (`Salt = Unit`) Preprocessing Attack -/

section Unsalted

variable {R Msg State : Type} {t : ℕ}

private noncomputable def unsaltedPreimgTable [Nonempty R]
    (i₀ : Fin t) (H : Unit × Fin t × R → R) : R → R :=
  open scoped Classical in
  fun y =>
    if h : ∃ x : R, H ((), i₀, x) = y then Classical.choose h else Classical.arbitrary R

/-- Zero-query preprocessing adversary against unsalted (`Salt = Unit`) `k = 1` HORS: stores a
lookup table mapping each digest `y : R` to a preimage under `x |-> H ((), i0, x)` when one exists,
and immediately outputs `.forge m0 (fun _ => table (pk i0))` with zero oracle or signing
queries. -/
public noncomputable def unsaltedHorsAdversary [Fintype R] [Nonempty R] [DecidableEq R]
    {S_adv : ℕ} (i₀ : Fin t) (m₀ : Msg) (hS : Fintype.card (R → R) ≤ 2 ^ S_adv) :
    AIROMAdversary (Unit × Fin t × R) R S_adv
      (HorsChallenge Unit t 1 R R State) (HorsQuery Msg 1 R State) where
  preprocess H := tableEmb hS (unsaltedPreimgTable i₀ H)
  online σ c := pure (.forge m₀ fun _ => Function.invFun (tableEmb hS) σ (c.pk i₀))

/-- `unsaltedHorsAdversary` makes zero online oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHorsAdversary [Fintype R] [Nonempty R] [DecidableEq R]
    {S_adv : ℕ} (i₀ : Fin t) (m₀ : Msg) (hS : Fintype.card (R → R) ≤ 2 ^ S_adv) :
    (unsaltedHorsAdversary (State := State) i₀ m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted HORS Exact Break.** Without salt (`Salt = Unit`), for `k = 1`, `K = R`, any
`r : Nat`, any subset map `S : Msg -> Fin 1 -> Fin t` with `S m0 0 = i0`, and
`|R -> R| <= 2 ^ S_adv`, `unsaltedHorsAdversary i0 m0 hS` wins the `EUF-r-CMA` game
`saltedHorsGame` with exact probability `1`. -/
public theorem succProbability_unsaltedHors_eq_one [Fintype R] [Nonempty R] [DecidableEq R]
    [DecidableEq Msg] {S_adv r : ℕ} (S : Msg → Fin 1 → Fin t)
    (i₀ : Fin t) (m₀ : Msg) (hm₀ : S m₀ 0 = i₀) (hS : Fintype.card (R → R) ≤ 2 ^ S_adv) :
    Game.succProbability (saltedHorsGame S r (unsaltedHorsAdversary (State := State) i₀ m₀ hS)) =
      1 := by
  have hgame : saltedHorsGame S r (unsaltedHorsAdversary (State := State) i₀ m₀ hS) =
      PMF.pure true := by
    unfold saltedHorsGame airomGame saltedHorsExp saltedHorsLoopWith unsaltedHorsAdversary
    simp only [run_bind, run_sample, run_horsPkM, run_horsVerifyM, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    cases a
    rw [Function.leftInverse_invFun (tableEmb hS).injective (unsaltedPreimgTable i₀ H)]
    have hex : ∃ x : R, H ((), i₀, x) = horsPk H () sk i₀ := ⟨sk i₀, rfl⟩
    have hspec : H ((), i₀, unsaltedPreimgTable i₀ H (horsPk H () sk i₀)) = horsPk H () sk i₀ := by
      unfold unsaltedPreimgTable
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have hver : horsVerify S H () (horsPk H () sk) m₀
        (fun _ => unsaltedPreimgTable i₀ H (horsPk H () sk i₀)) = true := by
      simp only [horsVerify, decide_eq_true_eq]
      intro j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simpa [hm₀] using hspec
    simp [hver]
  rw [hgame]
  simp [Game.succProbability]

end Unsalted

/-! ### Concrete Salted-vs-Unsalted Few-Time Separation Witness -/

/-- **Salted vs. Unsalted Few-Time HORS Separation Witness.**
On `t = 3, k = 1, r = 2, Msg = Fin 3, S m _ := m` (which is `2`-subset-resilient),
`K = R = BitString 6`, `S_adv = 384`, and `T = 0` online queries: the unsalted (`Salt = Unit`)
adversary wins with exact probability `1` (`>= 1 / 2`), whereas every `(384, 0)`-`AI-ROM` adversary
against salted HORS with `Salt = BitString 12` wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_hors_separation :
    let S : Fin 3 → Fin 1 → Fin 3 := fun m _ => m
    IsSubsetResilient S 2 ∧
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedHorsAdversary (State := Unit) (0 : Fin 3) (0 : Fin 3) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedHorsGame S 2
        (unsaltedHorsAdversary (State := Unit) (0 : Fin 3) (0 : Fin 3) hS)) = 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedHorsGame S 2
        (unsaltedHorsAdversary (State := Unit) (0 : Fin 3) (0 : Fin 3) hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 12 × Fin 3 × BitString 6) (BitString 6) 384
        (HorsChallenge (BitString 12) 3 1 (BitString 6) (BitString 6) State)
        (HorsQuery (Fin 3) 1 (BitString 6) State)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedHorsGame S 2 A) : ℝ) < 1 / 4) := by
  intro S
  have hres : IsSubsetResilient S 2 := fun log _ m hm =>
    ⟨0, fun m' hm' _ heq => hm ((show m' = m from heq) ▸ hm')⟩
  refine ⟨hres, ?_, ?_⟩
  · have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
      rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
        show 6 * 2 ^ 6 = 384 by norm_num]
    have h1 := succProbability_unsaltedHors_eq_one (State := Unit) (r := 2) S 0 0 rfl hS
    exact ⟨hS, isQueryBounded_unsaltedHorsAdversary 0 0 hS, h1, by norm_num [h1]⟩
  · intro State A hA
    have h := airom_saltedHors_le_two (S_adv := 384) (r := 2) (T := 0) (P := 1552)
      (slack := 4) hres A hA (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hKR : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hKR, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Closed Non-Vacuity and Boundary Witnesses -/

-- Boundary witness: `t = 0, k = 0, r = 0, P = 0, T = 0` in BF-ROM.
private example :
    let O : BitFixingOracle (Fin 1 × Fin 0 × Fin 4) (Fin 4) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let S : Fin 2 → Fin 0 → Fin 0 := fun _ j => Fin.elim0 j
    let B : HorsChallenge (Fin 1) 0 0 (Fin 4) (Fin 4) Unit →
        ProbOracleComp (fun _ : Fin 1 × Fin 0 × Fin 4 => Fin 4)
          (HorsQuery (Fin 2) 0 (Fin 4) Unit) :=
      fun _ => pure (.forge 0 Fin.elim0)
    (Game.succProbability (bfromGame O (saltedHorsUncoveredExp S 0) B) : ℝ) ≤ 1 / 2 := by
  intro O S B
  exact (bfrom_saltedHorsUncovered_le S O B fun _ => .pure _ 0).trans_eq (by
    simp
    norm_num)

-- Nontrivial `k = 2, t = 4, r = 1` subset-resilience witness (1-SR, NOT 2-SR) and `T = 1`
-- AI-ROM bound strictly below `1`.
private example :
    let S : Fin 3 → Fin 2 → Fin 4
      | 0, 0 => 0 | 0, 1 => 1
      | 1, 0 => 2 | 1, 1 => 3
      | 2, 0 => 0 | 2, 1 => 2
    IsSubsetResilient S 1 ∧ ¬ IsSubsetResilient S 2 ∧
    ∀ (A : AIROMAdversary (BitString 16 × Fin 4 × BitString 8) (BitString 8) 4
        (HorsChallenge (BitString 16) 4 2 (BitString 8) (BitString 8) Unit)
        (HorsQuery (Fin 3) 2 (BitString 8) Unit)),
      A.IsQueryBounded 1 →
      (Game.succProbability (saltedHorsGame S 1 A) : ℝ) < 1 := by
  intro S
  have hres1 : IsSubsetResilient S 1 := by
    have hpair : ∀ m m' : Fin 3, m ≠ m' → ∃ j : Fin 2, ∀ j' : Fin 2, S m' j' ≠ S m j := by decide
    intro log hlen m hm
    match log with
    | [] => exact ⟨0, fun _ h => nomatch h⟩
    | [m'] =>
      obtain ⟨j, hj⟩ := hpair m m' fun heq => hm (heq ▸ List.mem_singleton.mpr rfl)
      exact ⟨j, fun m'' hm'' j' => (List.mem_singleton.mp hm'').symm ▸ hj j'⟩
    | _ :: _ :: _ => simp at hlen
  have hnot2 : ¬ IsSubsetResilient S 2 := fun h2 => by
    obtain ⟨j, hj⟩ := h2 [0, 1] (by decide) 2 (by decide)
    fin_cases j
    · exact hj 0 (by decide) 0 rfl
    · exact hj 1 (by decide) 0 rfl
  refine ⟨hres1, hnot2, fun A hA => ?_⟩
  have h := airom_saltedHors_le_two (S_adv := 4) (r := 1) (T := 1) (P := 64)
    (slack := 4) hres1 A hA (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hKR : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hKR, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

-- Junk-free `S_adv = 0` pure-ROM witness at `T = 1` strictly below `1`.
private example
    (A : AIROMAdversary (Unit × Fin 2 × BitString 8) (BitString 8) 0
      (HorsChallenge Unit 2 1 (BitString 8) (BitString 8) Unit)
      (HorsQuery Bool 1 (BitString 8) Unit))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedHorsGame (fun b _ => if b then 1 else 0) 1 A) : ℝ) < 1 := by
  have hinj : ∀ m m' : Bool,
      (if m' then (1 : Fin 2) else 0) = (if m then 1 else 0) → m' = m := by decide
  have hres : IsSubsetResilient (fun (b : Bool) (_ : Fin 1) => if b then (1 : Fin 2) else 0) 1 :=
    fun log _ m hm => ⟨0, fun m' hm' _ heq => hm (hinj m m' heq ▸ hm')⟩
  have h := airom_saltedHors_zero_advice_le hres A hA
  have hKR : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hKR] at h
  exact lt_of_le_of_lt h (by norm_num)

-- Sharp balanced square-root witness (`airom_saltedHors_sqrt_exp_le`) at `T = 1` strictly `< 1`.
private example
    (A : AIROMAdversary (BitString 20 × Fin 2 × BitString 10) (BitString 10) 4
      (HorsChallenge (BitString 20) 2 1 (BitString 10) (BitString 10) Unit)
      (HorsQuery Bool 1 (BitString 10) Unit))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedHorsGame (fun b _ => if b then 1 else 0) 1 A) : ℝ) < 1 := by
  have hinj : ∀ m m' : Bool,
      (if m' then (1 : Fin 2) else 0) = (if m then 1 else 0) → m' = m := by decide
  have hres : IsSubsetResilient (fun (b : Bool) (_ : Fin 1) => if b then (1 : Fin 2) else 0) 1 :=
    fun log _ m hm => ⟨0, fun m' hm' _ heq => hm (hinj m m' heq ▸ hm')⟩
  have h := airom_saltedHors_sqrt_exp_le (slack := 4) hres A hA (by norm_num)
  dsimp only at h
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
  have hKR : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  rw [hSalt, hKR, h2pow] at h
  norm_num at h
  have hsqrt : Real.sqrt 5 / Real.sqrt 67108864 ≤ 1 / 100 := by
    rw [← Real.sqrt_div (by norm_num), Real.sqrt_le_left (by norm_num)]
    norm_num
  have hnn : 0 ≤ Real.sqrt 5 / Real.sqrt 67108864 := by positivity
  have hterm : (1 + 2 * Real.log 2) * (Real.sqrt 5 / Real.sqrt 67108864) ≤ 3 / 100 := by
    linarith [mul_le_mul (by linarith : 1 + 2 * Real.log 2 ≤ 3) hsqrt hnn (by norm_num)]
  exact lt_of_le_of_lt (h.trans (show _ ≤ (1 / 2 : ℝ) by linarith)) (by norm_num)

-- Asymptotic `Negligible` non-vacuity witness with `Salt n = Unit` and `S_adv n = 0`
-- (exercising absence of any `hSalt` lower bound) and `T n = 1`.
private example
    (A : ∀ n, AIROMAdversary (Unit × Fin (n + 1) × BitString n) (BitString n) 0
      (HorsChallenge Unit (n + 1) 1 (BitString n) (BitString n) Unit)
      (HorsQuery (Fin (n + 1)) 1 (BitString n) Unit))
    (hA : ∀ n, (A n).IsQueryBounded 1) :
    Negligible (fun n => Game.succProbability
      (saltedHorsGame (fun (m : Fin (n + 1)) (_ : Fin 1) => m) n (A n))) := by
  refine negligible_airom_saltedHors (t := fun n => n + 1) (k := fun _ => 1)
    (r := id) (T := fun _ => 1)
    ⟨2, Filter.eventually_atTop.mpr ⟨2, fun n hn => by simp only [pow_two]; nlinarith⟩⟩
    ⟨0, .of_forall fun _ => by simp⟩
    ⟨1, .of_forall fun _ => by simp⟩
    ⟨0, .of_forall fun _ => by simp⟩
    (by simp) (by simp)
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [BitString])
    (fun n m _ => m)
    (.of_forall fun n log _ m hm =>
      ⟨0, fun m' hm' _ heq => hm ((show m' = m from heq) ▸ hm')⟩)
    A (.of_forall hA)

end Cslib.Crypto.AIROM.SaltedHORS
