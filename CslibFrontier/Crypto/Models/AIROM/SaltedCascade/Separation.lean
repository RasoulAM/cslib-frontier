/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Security
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Cascade / NMAC Preprocessing Break and Separation Witness

Constructs a zero-RO-query, three-PRF-query preprocessing distinguisher against unsalted
(`Salt = Unit`) Cascade / NMAC (`L >= 2`, `|K|^3 <= S`) with advantage `>= 1 - 1 / |K|`,
instantiates a separation witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted), and gives closed
non-vacuity examples covering `T >= 1`, `L = 0`, `q = 0`, and canonical `n`-bit parameters.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Three-Query Table Distinguisher -/

private noncomputable def unsaltedTripleEmb {K : Type} [Fintype K]
    {S : ℕ} (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S) :
    ((Fin 3 → K) → Bool) ↪ BitString S :=
  letI := Classical.decEq K
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    have hpow : Fintype.card K ^ 3 = Fintype.card K * Fintype.card K * Fintype.card K := by ring
    rw [hpow]
    simpa [BitString] using Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedCascadeTable {K M : Type} (x0 : M)
    (H : OracleDom Unit K M → K) : (Fin 3 → K) → Bool :=
  open scoped Classical in
  fun v => decide (∃ k1 k2 : K,
    nmacEval H () k1 k2 [] = v 0 ∧
    nmacEval H () k1 k2 [x0] = v 1 ∧
    nmacEval H () k1 k2 [x0, x0] = v 2)

/-- Zero-RO-query, three-PRF-query preprocessing distinguisher against the unsalted (`Salt = Unit`)
variable-length Cascade / NMAC PRF (`L >= 2`): stores the Boolean image predicate of
`(k1, k2) |-> (F([]), F([x0]), F([x0, x0]))` in `S >= |K|^3` advice bits. -/
public noncomputable def unsaltedCascadeTableAdversary {K M : Type} [Fintype K]
    (x0 : M) {S : ℕ} (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S) :
    AIROMAdversary (OracleDom Unit K M) K S
      (Unit × Option (List K × K)) ((List M × List K) ⊕ Bool) where
  preprocess H := unsaltedTripleEmb hS (unsaltedCascadeTable x0 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl ([], []))
    | some ([], y0) => pure (Sum.inl ([x0], [y0]))
    | some ([y0], y1) => pure (Sum.inl ([x0, x0], [y1, y0]))
    | some (y1 :: y0 :: _, y2) =>
      pure (Sum.inr (Function.invFun (unsaltedTripleEmb hS) σ fun
        | 0 => y0 | 1 => y1 | 2 => y2))

/-- `unsaltedCascadeTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCascadeTableAdversary {K M : Type} [Fintype K]
    (x0 : M) {S : ℕ} (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S) :
    (unsaltedCascadeTableAdversary (K := K) x0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedCascadeTableAdversary]
    rcases c with ⟨_, _ | ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem len_one_le {M : Type} (x : M) {L : ℕ} (hL : 2 ≤ L) :
    ([x] : List M).length ≤ L := by
  simp only [List.length_singleton]
  omega

private theorem len_two_le {M : Type} (x : M) {L : ℕ} (hL : 2 ≤ L) :
    ([x, x] : List M).length ≤ L := by
  simp only [List.length_cons, List.length_nil]
  omega

private theorem run_unsalted_three_queries {K M : Type} [Fintype K]
    (x0 : M) {L S : ℕ} (hL : 2 ≤ L)
    (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S)
    (H : OracleDom Unit K M → K) (f : BlockMsg M L → K)
    (prf : BlockMsg M L → ProbOracleComp (fun _ : OracleDom Unit K M => K) K)
    (hprf : ∀ m, (prf m).run (fun x => pure (H x)) = pure (f m)) :
    let A := unsaltedCascadeTableAdversary (K := K) x0 hS
    (saltedCascadeLoop L () prf (A.online (A.preprocess H)) 3 none).run (fun x => pure (H x)) =
      pure (unsaltedCascadeTable x0 H fun
        | 0 => f ⟨[], Nat.zero_le L⟩
        | 1 => f ⟨[x0], len_one_le x0 hL⟩
        | 2 => f ⟨[x0, x0], len_two_le x0 hL⟩) := by
  intro A
  simp only [saltedCascadeLoop, A, unsaltedCascadeTableAdversary, pure_bind]
  rw [Function.leftInverse_invFun (unsaltedTripleEmb hS).injective (unsaltedCascadeTable x0 H)]
  simp only [List.length_nil, Nat.zero_le, len_one_le x0 hL, len_two_le x0 hL, ↓reduceDIte,
    run_bind, hprf, pure_bind, run_pure]

private theorem prob_unsaltedReal_eq_one {K M : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]
    (x0 : M) {L S : ℕ} (hL : 2 ≤ L)
    (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S) :
    Pr[saltedCascadeRealGame L 3 (unsaltedCascadeTableAdversary (K := K) x0 hS)] = 1 := by
  classical
  let A := unsaltedCascadeTableAdversary (K := K) x0 hS
  have hinner (H : OracleDom Unit K M → K) :
      Pr[(saltedCascadeRealExp L 3 (A.online (A.preprocess H))).run fun x => pure (H x)] = 1 := by
    have hrun (k1 k2 : K) :
        Pr[(saltedCascadeLoop L () (fun m => nmacEvalM () k1 k2 m.val)
            (A.online (A.preprocess H)) 3 none).run fun x => pure (H x)] = 1 := by
      rw [run_unsalted_three_queries x0 hL hS H (fun m => nmacEval H () k1 k2 m.val) _
        (fun m => run_nmacEvalM H () k1 k2 m.val)]
      simp only [ProbComp.eval_pure, PMF.pure_apply, unsaltedCascadeTable, Bool.true_eq,
        decide_eq_true_eq]
      exact (congrArg ENNReal.toReal (ite_eq_left ⟨k1, k2, rfl, rfl, rfl⟩)).trans ENNReal.toReal_one
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    simp only [saltedCascadeRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
      hrun, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.card_singleton]
    field_simp [hK_pos.ne']
  rw [saltedCascadeRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  dsimp only [A] at hinner
  simp_rw [hinner, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem uniform_triple_law {K M : Type} [Fintype K] [Nonempty K]
    [Fintype M] [DecidableEq M] (x0 : M) {L : ℕ} (hL : 2 ≤ L) :
    (PMF.uniformOfFintype (BlockMsg M L → K)).map
      (fun f : BlockMsg M L → K => (fun
        | 0 => f ⟨[], Nat.zero_le L⟩ | 1 => f ⟨[x0], len_one_le x0 hL⟩
        | 2 => f ⟨[x0, x0], len_two_le x0 hL⟩ : Fin 3 → K)) =
      PMF.uniformOfFintype (Fin 3 → K) := by
  let emb : Fin 3 ↪ BlockMsg M L :=
    ⟨fun | 0 => ⟨[], Nat.zero_le L⟩ | 1 => ⟨[x0], len_one_le x0 hL⟩
         | 2 => ⟨[x0, x0], len_two_le x0 hL⟩,
      fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  convert Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := K) emb using 2
  funext f i
  fin_cases i <;> rfl

private theorem prob_unsaltedIdeal_le {K M : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]
    (x0 : M) {L S : ℕ} (hL : 2 ≤ L)
    (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S) :
    Pr[saltedCascadeIdealGame L 3 (unsaltedCascadeTableAdversary (K := K) x0 hS)] ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let A := unsaltedCascadeTableAdversary (K := K) x0 hS
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hinner (H : OracleDom Unit K M → K) :
      Pr[(saltedCascadeIdealExp L 3 (A.online (A.preprocess H))).run fun x => pure (H x)] ≤
        1 / (Fintype.card K : ℝ) := by
    have hcard_img :
        ((Finset.univ.filter fun v : Fin 3 → K => unsaltedCascadeTable x0 H v = true).card : ℝ) ≤
          (Fintype.card K : ℝ) * (Fintype.card K : ℝ) := by
      have hsub : (Finset.univ.filter fun v : Fin 3 → K => unsaltedCascadeTable x0 H v = true) ⊆
          Finset.univ.image fun p : K × K =>
            (fun
              | 0 => nmacEval H () p.1 p.2 []
              | 1 => nmacEval H () p.1 p.2 [x0]
              | 2 => nmacEval H () p.1 p.2 [x0, x0] : Fin 3 → K) :=
        fun v hv => by
          have hv' := (Finset.mem_filter.mp hv).2
          simp only [unsaltedCascadeTable, decide_eq_true_eq] at hv'
          obtain ⟨k1, k2, h0, h1, h2⟩ := hv'
          exact Finset.mem_image.mpr ⟨(k1, k2), Finset.mem_univ _,
            funext fun i => by fin_cases i <;> assumption⟩
      simpa [Fintype.card_prod] using
        Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    unfold saltedCascadeIdealExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    have heq (u : Unit) (f : BlockMsg M L → K) :
        (saltedCascadeLoop L u (fun m => pure (f m))
          (A.online (A.preprocess H)) 3 none).run (fun x => pure (H x)) =
        pure (unsaltedCascadeTable x0 H fun
          | 0 => f ⟨[], Nat.zero_le L⟩
          | 1 => f ⟨[x0], len_one_le x0 hL⟩
          | 2 => f ⟨[x0, x0], len_two_le x0 hL⟩) := by
      cases u
      exact run_unsalted_three_queries x0 hL hS H f (fun m => pure (f m)) (fun _ => run_pure _ _)
    simp_rw [heq, ProbComp.eval_pure]
    rw [PMF.bind_const]
    have hmap : (PMF.uniformOfFintype (BlockMsg M L → K)).bind
        (fun f => PMF.pure (unsaltedCascadeTable x0 H fun
          | 0 => f ⟨[], Nat.zero_le L⟩
          | 1 => f ⟨[x0], len_one_le x0 hL⟩
          | 2 => f ⟨[x0, x0], len_two_le x0 hL⟩)) =
        (PMF.uniformOfFintype (Fin 3 → K)).bind (fun v =>
          PMF.pure (unsaltedCascadeTable x0 H v)) := by
      rw [← uniform_triple_law (K := K) x0 hL, PMF.bind_map]
      rfl
    rw [hmap, Probability.PMF.uniformOfFintype_bind_apply_toReal,
      show ∑ v : Fin 3 → K, ((PMF.pure (unsaltedCascadeTable x0 H v)) true).toReal =
        ((Finset.univ.filter fun v : Fin 3 → K => unsaltedCascadeTable x0 H v = true).card : ℝ) by
        simp [PMF.pure_apply, apply_ite ENNReal.toReal],
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact (div_le_div_of_nonneg_right hcard_img (by positivity)).trans_eq
      (by field_simp [hK_pos.ne'])
  rw [saltedCascadeIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  exact (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hinner H)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- **Unsalted Cascade / NMAC Fixed-Advice Break.** For any block-length cap `2 <= L`, block
`x0 : M`, and advice `|K|^3 <= S`, the zero-RO-query, three-PRF-query
`unsaltedCascadeTableAdversary` distinguishes the unsalted (`Salt = Unit`) Cascade / NMAC PRF from
a uniform random function with advantage at least `1 - 1 / |K|`. -/
public theorem advantage_unsaltedCascadeTableAdversary_ge {K M : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]
    (x0 : M) {L S : ℕ} (hL : 2 ≤ L)
    (hS : Fintype.card K * Fintype.card K * Fintype.card K ≤ S) :
    1 - 1 / (Fintype.card K : ℝ) ≤
      (Game.advantage
        (saltedCascadeRealGame (Salt := Unit) L 3 (unsaltedCascadeTableAdversary x0 hS))
        (saltedCascadeIdealGame (Salt := Unit) L 3 (unsaltedCascadeTableAdversary x0 hS)) : ℝ) := by
  have hr := prob_unsaltedReal_eq_one (K := K) x0 hL hS
  have hi := prob_unsaltedIdeal_le (K := K) x0 hL hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  linarith [le_abs_self (1 - Pr[saltedCascadeIdealGame (Salt := Unit) L 3
    (unsaltedCascadeTableAdversary x0 hS)])]

/-! ### Concrete Separation Witness -/

private theorem two_sqrt_le_of_rad {x r : ℝ} (hr : 0 ≤ r) (h : x ≤ r ^ 2) :
    2 * Real.sqrt x ≤ 2 * r :=
  mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hr)) zero_le_two

private theorem rpow_neg_nat_eq (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / (2 : ℝ) ^ k := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]

/-- **Salted vs. Unsalted Cascade / NMAC Separation Witness.** At `L = 2`, `K = BitString 8`,
`M = Unit`, `S = 2 ^ 24`, `q = 3`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) zero-query distinguisher achieves advantage at least `1 / 2` (in fact
`>= 255 / 256`), whereas every `(2 ^ 24, 0)`-`AI-ROM` adversary against the salted construction
with `Salt = BitString 64` has distinguishing advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_cascade_separation :
    (∃ (hS : Fintype.card (BitString 8) * Fintype.card (BitString 8) *
        Fintype.card (BitString 8) ≤ 2 ^ 24),
      (unsaltedCascadeTableAdversary (K := BitString 8) () hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedCascadeRealGame (Salt := Unit) 2 3 (unsaltedCascadeTableAdversary () hS))
        (saltedCascadeIdealGame (Salt := Unit) 2 3
          (unsaltedCascadeTableAdversary () hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (OracleDom (BitString 64) (BitString 8) Unit) (BitString 8) (2 ^ 24)
        (BitString 64 × Option (State × BitString 8)) ((List Unit × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCascadeRealGame 2 3 A) (saltedCascadeIdealGame 2 3 A) : ℝ) <
        1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 8) * Fintype.card (BitString 8) *
        Fintype.card (BitString 8) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedCascadeTableAdversary () hS, ?_⟩
    have h := advantage_unsaltedCascadeTableAdversary_ge (K := BitString 8) () (L := 2) le_rfl hS
    rw [show Fintype.card (BitString 8) = 256 by simp [BitString]] at h
    linarith
  · intro State A hA
    have h := airom_saltedCascade_sqrt_le (L := 2) (q := 3) (T := 0) (slack := (5 : ℕ))
      A hA (by norm_num)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [show Fintype.card (BitString 64) = 2 ^ 64 by simp [BitString],
      show Fintype.card (BitString 8) = 256 by simp [BitString], rpow_neg_nat_eq 5] at h
    have hch : (3 * 2 + 2) * ((3 + 1) * 0) + 3 * 2 + (3 * 2 + 1).choose 2 = 27 := by decide
    have hsq := two_sqrt_le_of_rad (r := 1 / 64) (by norm_num)
      (x := 2 * Real.log 2 * (((2 ^ 24 : ℕ) : ℝ) + ((5 : ℕ) : ℝ)) *
        (((3 + 1) * 0 + 3 * (2 + 1) : ℕ) : ℝ) * ((3 * 2 + 2 : ℕ) : ℝ) / ((2 ^ 64 : ℝ) * 256))
      (by
        have : 2 * Real.log 2 * (2 ^ 24 + 5) * 9 * 8 / ((2 ^ 64 : ℝ) * 256) ≤
            2 * 1 * (2 ^ 24 + 5) * 9 * 8 / ((2 ^ 64 : ℝ) * 256) := by gcongr
        norm_num at this ⊢
        exact this.trans (by norm_num))
    rw [hch] at h
    simp only [show (3 * 2 + 2 : ℕ) = 8 from rfl, show (3 + 1) * 0 + 3 * (2 + 1) = 9 from rfl,
      Nat.cast_pow, Nat.cast_ofNat] at h hsq
    linarith

/-! ### Non-vacuity and Edge-Case Witnesses -/

private def dummyAIROMAdv :
    AIROMAdversary (OracleDom (Fin 64) (Fin 64) Bool) (Fin 64) 1
      (Fin 64 × Option (Unit × Fin 64)) ((List Bool × Unit) ⊕ Bool) :=
  { preprocess := fun _ _ => false
    online := fun _ _ =>
      ProbOracleComp.query (0, Sum.inl (0, false)) >>= fun _ => pure (Sum.inr false) }

private theorem airom_sqrt_T1_lt_one (L : ℕ) (hL : L ≤ 1) :
    (Game.advantage (saltedCascadeRealGame L 1 dummyAIROMAdv)
      (saltedCascadeIdealGame L 1 dummyAIROMAdv) : ℝ) < 1 := by
  have h := airom_saltedCascade_sqrt_le (L := L) (q := 1) (T := 1) (slack := (4 : ℕ)) dummyAIROMAdv
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0) (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  simp only [Fintype.card_fin, rpow_neg_nat_eq 4] at h
  have hsq := two_sqrt_le_of_rad (r := 1 / 4) (by norm_num)
    (x := 2 * Real.log 2 * ((1 : ℝ) + ((4 : ℕ) : ℝ)) * (((1 + 1) * 1 + 1 * (L + 1) : ℕ) : ℝ) *
      ((1 * L + 2 : ℕ) : ℝ) / (64 * 64))
    (by
      have h1 : (((1 + 1) * 1 + 1 * (L + 1) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega)
      have h2 : ((1 * L + 2 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega)
      have : 2 * Real.log 2 * (1 + 4) * (((1 + 1) * 1 + 1 * (L + 1) : ℕ) : ℝ) *
          ((1 * L + 2 : ℕ) : ℝ) / (64 * 64) ≤ 2 * 1 * 5 * 4 * 3 / (64 * 64) := by
        gcongr
        norm_num
      norm_num at this ⊢
      exact this.trans (by norm_num))
  have hrem : ((L + 2) * 2 + L + (L + 1).choose 2 : ℝ) ≤ 8 := by
    have hch : (L + 1).choose 2 ≤ 1 := by interval_cases L <;> decide
    exact_mod_cast (by omega : (L + 2) * 2 + L + (L + 1).choose 2 ≤ 8)
  have hc : ((L : ℝ) + 2) ≤ 3 := by exact_mod_cast (by omega : L + 2 ≤ 3)
  simp only [one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h hsq
  have h1 : (((L : ℝ) + 2) * 2 + (L : ℝ) + ((L + 1).choose 2 : ℝ)) ≤ 8 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hrem
  linarith

private example :
    let O : BitFixingOracle (OracleDom (Fin 16) (Fin 64) Bool) (Fin 64) 1 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : Fin 16 × Option (Unit × Fin 64) →
        ProbOracleComp (fun _ : OracleDom (Fin 16) (Fin 64) Bool => Fin 64)
          ((List Bool × Unit) ⊕ Bool) :=
      fun _ => ProbOracleComp.query (0, Sum.inl (0, false)) >>= fun _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedCascadeRealExp (State := Unit) 1 1) B)
      (bfromGame O (saltedCascadeIdealExp (State := Unit) 1 1) B) : ℝ) < 1 := by
  intro O B
  have h := bfrom_saltedCascade_le O (L := 1) (q := 1) (T := 1) B
    (fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0)
  simp only [Fintype.card_fin] at h
  exact h.trans_lt (by norm_num)

private example : (Game.advantage (saltedCascadeRealGame 1 1 dummyAIROMAdv)
    (saltedCascadeIdealGame 1 1 dummyAIROMAdv) : ℝ) < 1 := airom_sqrt_T1_lt_one 1 le_rfl

private example : (Game.advantage (saltedCascadeRealGame 0 1 dummyAIROMAdv)
    (saltedCascadeIdealGame 0 1 dummyAIROMAdv) : ℝ) < 1 :=
  airom_sqrt_T1_lt_one 0 (Nat.zero_le 1)

private example :
    let A : AIROMAdversary (OracleDom (Fin 4) (Fin 4) Bool) (Fin 4) 1
        (Fin 4 × Option (Unit × Fin 4)) ((List Bool × Unit) ⊕ Bool) :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure (Sum.inr true) }
    (Game.advantage (saltedCascadeRealGame 2 0 A) (saltedCascadeIdealGame 2 0 A) : ℝ) < 1 := by
  intro A
  have h := airom_saltedCascade_sqrt_le (L := 2) (q := 0) (T := 0) (slack := (1 : ℕ)) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0) (by norm_num)
  simp only [Fintype.card_fin, rpow_neg_nat_eq 1] at h
  exact h.trans_lt (by norm_num)

private example
    (A : ∀ n, AIROMAdversary (OracleDom (BitString n) (BitString n) (BitString n))
      (BitString n) (2 ^ n)
      (BitString n × Option (Unit × BitString n)) ((List (BitString n) × Unit) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage
      (saltedCascadeRealGame n n (A n)) (saltedCascadeIdealGame n n (A n))) := by
  refine negligible_airom_saltedCascade PolynomiallyBounded.id PolynomiallyBounded.id
    PolynomiallyBounded.id ?_ (Filter.Eventually.of_forall fun n => by simp [BitString]) A hA
  have heq : (fun n : ℕ => ((2 ^ n : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) =
      fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹ := by
    funext n
    have hc : (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n := by simp [BitString]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (2 : ℝ≥0) ^ n ≠ 0)]
  rw [heq]
  negligible

private example :
    (3 / 4 : ℝ) ≤ (Game.advantage
      (saltedCascadeRealGame (Salt := Unit) 2 3
        (unsaltedCascadeTableAdversary (K := Fin 4) () (S := 64) (by decide)))
      (saltedCascadeIdealGame (Salt := Unit) 2 3
        (unsaltedCascadeTableAdversary (K := Fin 4) () (S := 64) (by decide))) : ℝ) :=
  (advantage_unsaltedCascadeTableAdversary_ge (K := Fin 4) () (L := 2) le_rfl
    (by decide)).trans_eq' (by
      simp
      norm_num)

end Cslib.Crypto.AIROM.SaltedCascade
