/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Planting, Interception, and Latch Helpers for Salted Lamport

Internal proof helpers supporting `CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Reduction`:

* Simultaneous public-key planting (`plantAll`) and expectation invariance under `O.toPMF`
  (`sum_toReal_plantAll_eq`) via `BitFixingOracle.toPMF_bind_bind_extend`.
* Revealed-coordinate oracle interception (`plantRevSq`, `interceptHandler` via
  `ProbOracleComp.simulate`) and key splitting (`mergeSK`, `splitSKEquiv`).
* Sticky-latch comparison (`evalLatch`, `run_plant_le_evalLatch`) and uniform hit averaging
  (`avg_evalLatch_le`) reusing `OracleComp.latchHandler`.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K R : Type} {L : ℕ}

/-! ### Oracle Planting and Key Splitting -/

/-- Replace all coordinates `(a, ib, sk ib)` of `H` with `y ib`. -/
@[expose] public def plantAll [DecidableEq Salt] [DecidableEq K] (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R) : LamportOracleDom Salt L K → R :=
  fun q =>
    let (a', ib, k) := q
    if a' = a ∧ k = sk ib then y ib else H q

/-- Replace only the revealed coordinates `(a, (i, m0 i), skRev i)` of `H` with `y (i, m0 i)`. -/
@[expose] public def plantRevSq [DecidableEq Salt] [DecidableEq K] (a : Salt) (m0 : BitString L)
    (skRev : LamportSig L K) (H : LamportOracleDom Salt L K → R) (y : LamportPK L R) :
    LamportOracleDom Salt L K → R :=
  fun q =>
    let (a', (i, b), k) := q
    if a' = a ∧ b = m0 i ∧ k = skRev i then y (i, b) else H q

/-- Combine revealed (`m0 i`) and unrevealed (`!m0 i`) half-keys into a full Lamport secret key. -/
@[expose] public def mergeSK (m0 : BitString L) (skRev skUnrev : LamportSig L K) : LamportSK L K :=
  fun (i, b) => if b = m0 i then skRev i else skUnrev i

/-- Equivalence decomposing a Lamport secret key along the message bits `m0`. -/
@[expose] public def splitSKEquiv (m0 : BitString L) :
    (LamportSig L K × LamportSig L K) ≃ LamportSK L K where
  toFun p := mergeSK m0 p.1 p.2
  invFun sk := (fun i => sk (i, m0 i), fun i => sk (i, !m0 i))
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [mergeSK]
    · simp [mergeSK]
  right_inv sk := by
    funext ⟨i, b⟩
    by_cases h : b = m0 i
    · simp [mergeSK, h]
    · have hb : b = !m0 i := by
        cases b
        · cases h0 : m0 i
          · exact absurd h0.symm h
          · rfl
        · cases h0 : m0 i
          · rfl
          · exact absurd h0.symm h
      simp [mergeSK, hb]

/-- Expectation invariance under resampling all unfixed coordinates `(a, ib, sk ib)` of `O.toPMF`
with an independent uniform public key `y`. -/
public theorem sum_toReal_plantAll_eq
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (LamportOracleDom Salt L K) R P) (a : Salt) (sk : LamportSK L K)
    (hfree : ∀ ib : Fin L × Bool, (a, ib, sk ib) ∉ O.fixed)
    (g : (LamportOracleDom Salt L K → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ y : LamportPK L R, (uniformOracle (Fin L × Bool) R y).toReal *
          g (plantAll a sk H y) := by
  classical
  let e : Fin L × Bool → LamportOracleDom Salt L K := fun ib => (a, ib, sk ib)
  have he : Function.Injective e := by
    intro x y h
    cases h
    rfl
  have hext (H : LamportOracleDom Salt L K → R) (y : LamportPK L R) :
      Function.extend e y H = plantAll a sk H y := by
    funext ⟨a', ib', k'⟩
    by_cases h : a' = a ∧ k' = sk ib'
    · rcases h with ⟨rfl, rfl⟩
      simpa [e, plantAll] using he.extend_apply y H ib'
    · have hnot : ¬ ∃ ib : Fin L × Bool, e ib = (a', ib', k') := by
        rintro ⟨_, hx⟩
        cases hx
        exact h ⟨rfl, rfl⟩
      simp [plantAll, h, Function.extend_apply' _ _ _ hnot]
  have hdist : (O.toPMF.bind fun H => (uniformOracle (Fin L × Bool) R).map fun y =>
      plantAll a sk H y) = O.toPMF := by
    simpa only [PMF.map, Function.comp_def, hext, PMF.bind_pure] using
      O.toPMF_bind_bind_extend he hfree PMF.pure
  conv_lhs => rw [← hdist]
  simp only [Probability.PMF.bind_apply_toReal, PMF.map_apply, tsum_fintype]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  calc _ = ∑ z, ∑ y : LamportPK L R,
          if z = plantAll a sk H y then
            (O.toPMF H).toReal * ((uniformOracle (Fin L × Bool) R y).toReal * g z)
          else 0 := Finset.sum_congr rfl fun z _ => by
        rw [ENNReal.toReal_sum fun y _ => by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by
          by_cases hz : z = plantAll a sk H y
          · simp [hz, mul_assoc]
          · simp [hz]
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (plantAll a sk H y)]
        · simp
        · intro z _ hz
          simp [hz]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-! ### Revealed-Coordinate Interception -/

/-- Oracle-only handler for `ProbOracleComp.simulate` answering revealed coordinates
`(a, (i, m0 i), skRev i)` with `y (i, m0 i)` and forwarding all other queries. -/
@[expose] public def interceptHandler [DecidableEq Salt] [DecidableEq K] (a : Salt)
    (m0 : BitString L) (skRev : LamportSig L K) (y : LamportPK L R)
    (x : LamportOracleDom Salt L K) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) R :=
  let (a', (i, b), k) := x
  if a' = a ∧ b = m0 i ∧ k = skRev i then pure (y (i, b))
  else ProbOracleComp.query x

/-- Running `ProbOracleComp.simulate (interceptHandler ...)` against `H` equals running `p`
against `plantRevSq`. -/
public theorem run_simulate_intercept [DecidableEq Salt] [DecidableEq K] (a : Salt)
    (m0 : BitString L) (skRev : LamportSig L K) (H : LamportOracleDom Salt L K → R)
    (y : LamportPK L R) {α : Type}
    (p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α) :
    (ProbOracleComp.simulate (interceptHandler a m0 skRev y) p).run (fun x => pure (H x)) =
      p.run (fun x => pure (plantRevSq a m0 skRev H y x)) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext ⟨a', ⟨i, b⟩, k⟩
  dsimp only [interceptHandler, plantRevSq]
  by_cases hx : a' = a ∧ b = m0 i ∧ k = skRev i
  · rw [ite_eq_left hx, ite_eq_left hx, run_pure]
  · rw [ite_eq_right hx, ite_eq_right hx, run_query]

/-- `ProbOracleComp.simulate (interceptHandler ...)` never increases the query bound. -/
public theorem isQueryBounded_simulate_intercept [DecidableEq Salt] [DecidableEq K] (a : Salt)
    (m0 : BitString L) (skRev : LamportSig L K) (y : LamportPK L R) {α : Type}
    {p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α} {k : ℕ}
    (hp : p.IsQueryBounded k) :
    (ProbOracleComp.simulate (interceptHandler a m0 skRev y) p).IsQueryBounded k :=
  ProbOracleComp.IsQueryBounded.simulate (fun ⟨a', ⟨i, b⟩, k⟩ => by
    dsimp only [interceptHandler]
    split_ifs
    · exact .pure _ 1
    · exact .query _) hp

/-! ### Reusable Sticky-Latch Comparison and Average Hit Bound -/

/-- Run `p` against `H` wrapped with `OracleComp.latchHandler` for predicate `bad`, returning `true`
if the latch fires and otherwise running `next`. -/
@[expose] public def evalLatch {α : Type} (H : LamportOracleDom Salt L K → R)
    (bad : LamportOracleDom Salt L K → Bool) (s : Bool)
    (p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α)
    (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p
    (OracleComp.latchHandler (fun q => (pure (H q) : ProbComp R)) (fun q _ => bad q))).run s >>=
    fun (v, hit) => if hit then pure true else next v

private theorem evalLatch_query_inr {α : Type} (H : LamportOracleDom Salt L K → R)
    (bad : LamportOracleDom Salt L K → Bool) (s : Bool) (q : LamportOracleDom Salt L K)
    (cont : R → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α)
    (next : α → ProbComp Bool) :
    evalLatch H bad s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalLatch H bad (s || bad q) (cont (H q)) next := by
  change evalLatch H bad s (ProbOracleComp.query q >>= cont) next = _
  rw [evalLatch, runState_bind, runState_query, evalLatch]
  congr 1

private theorem prob_evalLatch_inl {α : Type} (H : LamportOracleDom Salt L K → R)
    (bad : LamportOracleDom Salt L K → Bool) (s : Bool) (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalLatch H bad s (OracleComp.query (Sum.inl d) >>= cont) next] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), Pr[evalLatch H bad s (cont c) next] := by
  have heq : evalLatch H bad s (OracleComp.query (Sum.inl d) >>= cont) next =
      ProbComp.unifFin d >>= fun c => evalLatch H bad s (cont c) next := by
    simp only [evalLatch, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem evalLatch_true {α : Type} (H : LamportOracleDom Salt L K → R)
    (bad : LamportOracleDom Salt L K → Bool)
    (p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalLatch H bad true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalLatch, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      change Pr[evalLatch H bad true (OracleComp.query (Sum.inl d) >>= cont) next] = 1
      rw [prob_evalLatch_inl]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    | inr q =>
      change Pr[evalLatch H bad true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalLatch_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalLatch_inr {α : Type} (H : LamportOracleDom Salt L K → R)
    (bad : LamportOracleDom Salt L K → Bool) (q : LamportOracleDom Salt L K)
    (cont : R → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalLatch H bad false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if bad q then 1 else Pr[evalLatch H bad false (cont (H q)) next] := by
  rw [evalLatch_query_inr, Bool.false_or]
  cases bad q
  · simp
  · simp [evalLatch_true]

/-- Pointwise comparison bounding a run on `H1` by the sticky-latch probability plus a run on `H2`
whenever `H1` and `H2` agree off `bad`. -/
public theorem run_plant_le_evalLatch {α : Type}
    (H₁ H₂ : LamportOracleDom Salt L K → R) (bad : LamportOracleDom Salt L K → Bool)
    (hagree : ∀ q, bad q = false → H₁ q = H₂ q)
    {p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool)
    (h : α → ProbComp Bool)
    (hbase : ∀ v,
      Pr[(c₁ v).run fun x => pure (H₁ x)] ≤ Pr[h v] + Pr[(c₂ v).run fun x => pure (H₂ x)]) :
    Pr[(p >>= c₁).run fun x => pure (H₁ x)] ≤
      Pr[evalLatch H₂ bad false p h] + Pr[(p >>= c₂).run fun x => pure (H₂ x)] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalLatch, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      change Pr[ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= fun v => cont v >>= c₁) _] ≤
        Pr[evalLatch H₂ bad false (OracleComp.query (Sum.inl d) >>= cont) h] +
          Pr[ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= fun v => cont v >>= c₂) _]
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalLatch_inl, ← mul_add,
        ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      change Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= fun v => cont v >>= c₁) _] ≤
        Pr[evalLatch H₂ bad false (OracleComp.query (Sum.inr q) >>= cont) h] +
          Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= fun v => cont v >>= c₂) _]
      rw [prob_run_query_inr, prob_run_query_inr, prob_evalLatch_inr]
      cases hb : bad q
      · simp only [Bool.false_eq_true, ↓reduceIte, hagree q hb]
        exact ih (H₂ q)
      · simp only [↓reduceIte]
        linarith [Probability.PMF.toReal_apply_le_one
            (ProbComp.eval (ProbOracleComp.run (cont (H₁ q) >>= c₁) fun x => pure (H₁ x))) true,
          ENNReal.toReal_nonneg
            (a := ProbComp.eval (ProbOracleComp.run (cont (H₂ q) >>= c₂) fun x => pure (H₂ x))
              true)]

/-- Average sticky-latch hit bound over a finite family `iota` whose per-query hit rate is at most
`1 / |K|`. -/
public theorem avg_evalLatch_le {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype K] [Nonempty K]
    (H : LamportOracleDom Salt L K → R) (bad : ι → LamportOracleDom Salt L K → Bool)
    {p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : ι → α → ProbComp Bool) {C : ℝ}
    (hbad : ∀ q, (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, (if bad t q then (1 : ℝ) else 0) ≤
      1 / (Fintype.card K : ℝ))
    (hnext : ∀ v, (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, Pr[next t v] ≤ C) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, Pr[evalLatch H (bad t) false p (next t)] ≤
      (n : ℝ) / (Fintype.card K : ℝ) + C := by
  induction hp with
  | pure v m =>
    have hrew (t : ι) : Pr[evalLatch H (bad t) false (pure v) (next t)] = Pr[next t v] := by
      simp [evalLatch, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [hnext v, show (0 : ℝ) ≤ (m : ℝ) / (Fintype.card K : ℝ) by positivity]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      simp_rw [prob_evalLatch_inl H _ false d cont]
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      simp_rw [prob_evalLatch_inr H _ q cont]
      have hsplit (t : ι) :
          (if bad t q then (1 : ℝ) else Pr[evalLatch H (bad t) false (cont (H q)) (next t)]) ≤
            (if bad t q then (1 : ℝ) else 0) +
              Pr[evalLatch H (bad t) false (cont (H q)) (next t)] := by
        cases bad t q
        · simp
        · simp [ENNReal.toReal_nonneg]
      have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
        fun t _ => hsplit t) (show (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ by positivity)
      rw [Finset.sum_add_distrib, mul_add] at hsum
      have hcast : ((m + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) =
          1 / (Fintype.card K : ℝ) + (m : ℝ) / (Fintype.card K : ℝ) := by
        push_cast
        ring
      linarith [hbad q, ih (H q)]

end Cslib.Crypto.AIROM.SaltedLamport.Internal
