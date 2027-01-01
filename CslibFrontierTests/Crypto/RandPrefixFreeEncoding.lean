/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CMAC.Cascade
import CslibFrontier.Crypto.Computational.CMAC.Concrete
import CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.TwoQueryCollapse
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Last
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Tests for randomized prefix-free encodings

Checks the book's corollaries through the library theorems, pins `cmacRpf` to the two output lines
of Boneh–Shoup §6.10 on concrete inputs, and gives a counterexample for each hypothesis the library
adds: non-empty messages for the one-key encoding, `0 < n` and `1 ≤ ℓ` for CMAC, and two
independent CMAC keys, plus concrete security and two-query collision/extension breaks for
deterministic `Precomposition.Concrete` and randomized `RandomizedPrefixFree.Concrete`.
-/

set_option linter.privateModule false

namespace Cslib.Tests.RandPrefixFreeEncoding

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- The cascade key and reply width can be one bit smaller than the input block width.
The real game still samples two masks of the input block width. -/
example {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver (fun n => n + 1) id F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun i => BitString.sampleList ((i + 1) + (i + 1)))
        (boundedBitWordValid (fun i => i + 1) (fun _ => 2)) (fun i => cmacRpfWord (i + 1))
        (cascadeFamily (fun i => i + 1) F) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (boundedBitWordValid (fun i => i + 1) (fun _ => 2)) id A n))
      (IsOraclePPT (Operation := Unit) encBool) :=
  PseudorandomFunctionOver.cascade_cmacRpfWord_indistinguishable hF
    (ComputableInPolyTime.id'.unary_add' (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 2)
    (negligible_inv_two_pow_comp_of_le fun n => Nat.le_succ n)
/-! ### Concrete values -/

/-- With masks `01` and `10`, a full block uses the first mask and an empty message uses the
second mask after padding. A partial final block is padded while the earlier block is kept. -/
example : cmacRpfWord 2 [false, true, true, false] [true, false] = [true, true] ∧
    cmacRpfWord 2 [false, true, true, false] [] = [false, false] ∧
    cmacRpfWord 2 [false, true, true, false] [true, false, true] = [true, false, false, true] :=
  ⟨rfl, rfl, rfl⟩

/-- `+` on `BitString 2` is bitwise XOR: `01 + 11 = 10`. -/
example : (![false, true] + ![true, true] : BitString 2) = ![true, false] := by decide

/-- The book's first output line on `n = 2`: `|m| = 2` is a positive multiple of `n`, so `m` is one
block and `k₁` is added to it. (`List.modifyLast` does not reduce by `decide`, so the unkeyed part
is computed by `decide` and the last block by `List.modifyLast_concat`.) -/
example (k₁ k₂ : BitString 2) : cmacRpf 2 (k₁, k₂) [true, false] = [![true, false] + k₁] := by
  rw [cmacRpf, show cmacCore 2 [true, false] = (true, [] ++ [![true, false]]) by decide,
    List.modifyLast_concat]
  rfl

/-- The book's second output line on `n = 2`: `|m| = 3`, so `u = 1`, the blocks are `a₁ = 10` and
`a₂ = 1`, and the last block is `(a₂ ‖ 1 ‖ 0^(n-u-1)) ⊕ k₂ = 11 ⊕ k₂`. -/
example (k₁ k₂ : BitString 2) :
    cmacRpf 2 (k₁, k₂) [true, false, true] = [![true, false], ![true, true] + k₂] := by
  rw [cmacRpf, show cmacCore 2 [true, false, true] = (false, [![true, false]] ++ [![true, true]])
    by decide, List.modifyLast_concat]
  rfl

/-! ### Counterexamples for the added hypotheses -/

/-- On all lists, including `[]`, the one-key encoding is not `ε`-prefix-free for any `ε < 1`:
`[]` is a prefix of the encoding of `[0]` for every key. -/
example (X : Type*) [Fintype X] [Nonempty X] [AddGroup X] {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsRandPrefixFreeEncoding (PMF.uniformOfFintype X)
      (fun k (m : List X) => m.modifyLast (· + k)) ε := by
  intro h
  have hprob := h.prob_le (m₀ := []) (m₁ := [0]) (by simp)
  have hall : {k : X | PrefixCompatible (([] : List X).modifyLast (· + k))
      ([0].modifyLast (· + k))} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Or.inl (List.nil_prefix)
  rw [hall, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (by simp)] at hprob
  exact hprob.not_gt hε

/-- With `n = 0`, CMAC's encoding of `[]` is empty, so it is not randomized prefix-free. -/
example {ε : ℝ≥0∞} :
    ¬ IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString 0 × BitString 0)) (cmacRpf 0) ε :=
  fun h => h.ne_nil (0, 0) [] (by decide)

/-- With `ℓ = 0`, the empty message has at most `n * 0` bits but one block. -/
example : ([] : List Bool).length ≤ 2 * 0 ∧ ¬ (cmacRpf 2 (0, 0) []).length ≤ 0 := by
  rw [cmacRpf, List.length_modifyLast]
  decide

/-- With one key `k₁ = k₂ = k`, the empty message and `1 ‖ 0^(n-1)` have the same encoding for
every `k` (`10` under XOR with `k` on 2-bit blocks). -/
private theorem cmacRpf_nil_eq_single_key {n : ℕ} (hn : 0 < n) (k : BitString n) :
    cmacRpf n (k, k) [] = cmacRpf n (k, k) (true :: List.replicate (n - 1) false) := by
  have hpad : BitString.pad10star n [] = true :: List.replicate (n - 1) false :=
    BitString.pad10star_of_dvd hn (dvd_zero n)
  have hlen : (true :: List.replicate (n - 1) false).length = n := by simp; omega
  simp [cmacRpf, cmacCore, hpad, hlen, hn]

/-- Hence CMAC with a single key is not `ε`-prefix-free for any `ε < 1`. -/
example {n : ℕ} (hn : 0 < n) {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString n))
      (fun k m => cmacRpf n (k, k) m) ε := by
  intro h
  have hprob := h.prob_le (m₀ := []) (m₁ := true :: List.replicate (n - 1) false) (by simp)
  have hall : {k : BitString n | PrefixCompatible (cmacRpf n (k, k) [])
      (cmacRpf n (k, k) (true :: List.replicate (n - 1) false))} = Set.univ :=
    Set.eq_univ_of_forall fun k => Or.inl (by rw [cmacRpf_nil_eq_single_key hn])
  rw [hall, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (by simp)] at hprob
  exact hprob.not_gt hε

private def queryRepeatedEncoding : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [true])
  let malformed ← ProbOracleComp.query ((), [])
  let second ← ProbOracleComp.query ((), [true])
  return (first == [true, false]) && (first == second) && malformed.isEmpty

/-- The real game reuses both sampled keys for a repeated valid query and gives the empty reply
to a malformed query. The valid response reveals the two sampled bits in order. -/
example :
    ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
      (fun _ word => word == [true]) (fun _ key _ => key) (· ++ ·) queryRepeatedEncoding 1) =
      (BitString.uniformList 1).bind (fun k =>
        (BitString.uniformList 1).map (fun key => k ++ key == [true, false])) := by
  simp [randomizedPrecompositionRealGame, queryRepeatedEncoding, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, PMF.map, Function.comp_def]

/-! ### External-`module` transparency for `cmacSingleMaskCollisionAdv` -/

/-- Through a plain `import`, an external `module` can unfold `cmacSingleMaskCollisionAdv`
definitionally and inspect its two queries `[]` and `true :: List.replicate (n - 1) false`. -/
example (n : ℕ) (aux : List Bool) :
    cmacSingleMaskCollisionAdv n aux = (do
      let t₀ ← List.take n <$> ProbOracleComp.query ((), [])
      let t₁ ← List.take n <$> ProbOracleComp.query ((), true :: List.replicate (n - 1) false)
      return t₀ == t₁) :=
  rfl

/-- Through a plain `import`, an external `module` recovers the real (`1`) and ideal (`2 ^ (-n)`)
acceptance probabilities of `cmacSingleMaskCollisionAdv`, both in the positive regime (`n = 2`)
and at the `n = 0` boundary. -/
example :
    ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
      (boundedBitWordValid id (fun _ => 1)) cmacSingleMaskWord
      (cbcMacFamily fun _ m => m) cmacSingleMaskCollisionAdv 2) true = 1 ∧
    ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 1)) id
      cmacSingleMaskCollisionAdv 2) true = ((2 : ℝ≥0∞) ^ 2)⁻¹ ∧
    ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
      (boundedBitWordValid id (fun _ => 1)) cmacSingleMaskWord
      (cbcMacFamily fun _ m => m) cmacSingleMaskCollisionAdv 0) true = 1 ∧
    ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 1)) id
      cmacSingleMaskCollisionAdv 0) true = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [eval_cmacSingleMaskRealGame_collisionAdv (fun _ => 1) le_rfl]
  · exact eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (fun _ => 1) le_rfl
  · simp [eval_cmacSingleMaskRealGame_collisionAdv (fun _ => 1) le_rfl]
  · simp [eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (fun _ => 1) le_rfl]

end Cslib.Tests.RandPrefixFreeEncoding

section ConcretePrecompositionAndRandomizedPrefixFreeTests

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

private theorem eval_run_eq_runWith_of_zero {O : Unit × List Bool → ProbComp (List Bool)}
    {valid : List Bool → Bool} {n : ℕ}
    {prog : FunctionOracleComp Unit Bool} (hQ : prog.IsQueryBounded 0)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (prog.run O) =
      (ProbOracleComp.runWith
        (fun req => cachedDistOracle valid (BitString.uniformList n) req.2)
        prog cache).map Prod.fst := by
  induction prog using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind m cont ih =>
    rw [ProbOracleComp.sample_unifFin] at hQ
    obtain ⟨_, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff).mp hQ
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ih i (by simpa using hcont i)
  | query_bind q cont _ =>
    obtain ⟨hle, _⟩ := (OracleComp.IsCostBounded.liftBind_iff (q := Sum.inr q)).mp hQ
    simp at hle

private theorem eval_prfRealGameOn_constKey_eq_ideal
    {valid : ℕ → List Bool → Bool} {B : OracleDistinguisher} {n : ℕ}
    (hQ : (B n []).IsQueryBounded 1) :
    ProbComp.eval (prfRealGameOn valid (fun k _ => k) B n) =
      ProbComp.eval (prfIdealGameOn valid id B n) := by
  have hrun : ∀ prog : FunctionOracleComp Unit Bool, prog.IsQueryBounded 1 →
      ((BitString.uniformList n).bind fun k =>
        ProbComp.eval (prog.run fun req => pure (if valid n req.2 then k else []))) =
      (ProbOracleComp.runWith
        (fun req => cachedDistOracle (valid n) (BitString.uniformList n) req.2)
        prog []).map Prod.fst := by
    intro prog hprog
    induction prog using ProbOracleComp.induction with
    | pure a => simp
    | sample_bind m cont ih =>
      rw [ProbOracleComp.sample_unifFin] at hprog
      obtain ⟨_, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff).mp hprog
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ih i (by simpa using hcont i)
    | query_bind q cont _ =>
      obtain ⟨_, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff (q := Sum.inr q)).mp hprog
      have h0 : ∀ a, (cont a).IsQueryBounded 0 := fun a => by simpa using hcont a
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.map_bind]
      by_cases hv : valid n q.2 = true
      · simp only [cachedDistOracle, hv, ite_true, memoize, List.lookup_nil]
        change _ = ((BitString.uniformList n).bind fun value =>
          PMF.pure (value, [(q.2, value)])).bind _
        rw [PMF.bind_bind]
        simp only [PMF.pure_bind]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun k _ =>
          eval_run_eq_runWith_of_zero (h0 k) [(q.2, k)]
      · simp only [cachedDistOracle, ite_eq_right hv, PMF.pure_bind]
        rw [← eval_run_eq_runWith_of_zero
          (O := fun req => pure (if valid n req.2 then [] else [])) (valid := valid n) (n := n)
          (h0 []) []]
        trans ((BitString.uniformList n).bind fun _ => ProbComp.eval ((cont []).run
          fun req => pure (if valid n req.2 then [] else [])))
        · exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
            ProbOracleComp.IsQueryBounded.eval_run_eq_of_zero (h0 []) _ _
        · exact PMF.bind_const _ _
  have hideal :
      ProbComp.eval (prfIdealGameOn valid id B n) =
        (ProbOracleComp.runWith
          (fun req => cachedDistOracle (valid n) (BitString.uniformList n) req.2)
          (B n []) []).map Prod.fst := by
    rw [prfIdealGameOn, ProbComp.eval_map]
    change (ProbComp.eval (((B n []).runState
      fun req => cachedRandomFunctionOracle (valid n) (id n) req.2).run [])).map Prod.fst = _
    simp only [ProbOracleComp.eval_runState, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
      BitString.eval_sampleList, id_eq]
  rw [hideal, prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
  simpa only [prfOracleOn, ite_self] using hrun (B n []) hQ

private theorem indistinguishableWithin_constKey_queries (valid : ℕ → List Bool → Bool) :
    Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn valid (fun k _ => k) B n))
      (fun B n => ProbComp.eval (prfIdealGameOn valid id B n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) := by
  intro n q B hq
  by_cases h1 : q ≤ 1
  · simp only [h1, ↓reduceIte]
    rw [eval_prfRealGameOn_constKey_eq_ideal (hq.mono h1), Game.advantage_self]
  · simp only [h1, ↓reduceIte]
    exact Game.advantage_le_one _ _

private def tagEncode : ℕ → List Bool → List Bool :=
  fun _ w => [true] ++ w ++ [false]

private theorem computableInPolyTime_tagEncode :
    ComputableInPolyTime (fun p : ℕ × List Bool => tagEncode p.1 p.2)
      (encProd encUnary encBits) encBits := by
  polytime [tagEncode]

private theorem tagEncode_inj (n : ℕ) :
    Set.InjOn (tagEncode n) {q | decide (q.length ≤ n) = true} := by
  intro x _ y _ hxy
  simpa [tagEncode] using hxy

private theorem computableInPolyTime_boundedLen :
    ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ p.1))
      (encProd encUnary encBits) encBool := by
  polytime

/-- Genuine non-vacuous `Game.WithinQueries` injective precomposition transfer with `0 < 1`
advantage at every `(n, q)` for `q ≤ 1`, instantiated with `F k _ := k`, `outLen := id`, and
`tagEncode`. -/
example :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (fun n w => decide (w.length ≤ n))
          (fun k q => (fun k _ => k) k (tagEncode k.length q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (fun n w => decide (w.length ≤ n)) id A n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) ∧
    ((fun (_ : ℕ) (q : ℕ) => if q ≤ 1 then (0 : ℝ≥0) else 1) 2 1 = 0 ∧ (0 : ℝ≥0) < 1) := by
  refine ⟨precompose_injective_indistinguishableWithin_queries
    (valid := fun n w => decide (w.length ≤ n)) (encode := tagEncode) (outLen := id)
    (F := fun k _ => k) (ε := fun _ q => if q ≤ 1 then 0 else 1)
    (targetValid := fun n w => decide (w.length ≤ n + 2))
    (indistinguishableWithin_constKey_queries _)
    (fun _ q hq => by
      simp only [decide_eq_true_eq, tagEncode, List.length_append, List.length_singleton] at hq ⊢
      omega)
    tagEncode_inj, rfl, zero_lt_one⟩

/-- Genuine non-vacuous `Game.WithinQueries` bitwise (`BitString.pad10star`) transfer with `0 < 1`
at every `(n, q)` for `q ≤ 1`, instantiated with `F k _ := k` and `outLen := id`. -/
example :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid (fun _ => 2) (fun _ => 1))
          (fun k q => (fun k _ => k) k (BitString.pad10star 2 q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid (fun _ => 2) (fun _ => 1)) id A n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) ∧
    ((fun (_ : ℕ) (q : ℕ) => if q ≤ 1 then (0 : ℝ≥0) else 1) 2 1 = 0 ∧ (0 : ℝ≥0) < 1) :=
  ⟨toBitwise_indistinguishableWithin_queries (F := fun k _ => k) (outLen := id)
    (indistinguishableWithin_constKey_queries _), rfl, zero_lt_one⟩

/-- Uniform strict `IsOraclePPT` and query-budget checks for promoted `PRF.reduction` and
`twoQueryRelationDistinguisher`. -/
example :
    IsOraclePPT (Operation := Unit) encBool
      (PRF.reduction (fun n w => decide (w.length ≤ n)) tagEncode
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y))) ∧
    ∀ n aux, (PRF.reduction (fun n w => decide (w.length ≤ n)) tagEncode
      (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
        (fun _ y => y)) n aux).IsQueryBounded 2 := by
  have h2 : IsOraclePPT (Operation := Unit) encBool
      (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
        (fun _ y => y)) :=
    isOraclePPT_twoQueryRelationDistinguisher (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.snd encUnary encBits)
  exact ⟨PRF.isOraclePPT_reduction computableInPolyTime_boundedLen
      computableInPolyTime_tagEncode h2,
    fun n aux => PRF.isQueryBounded_reduction _ _ _
      (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ n aux)⟩

/-- Exact concrete collision advantage `1 - 2 ^ (-2) = 3 / 4` when `encode` collapses distinct
valid inputs `[false]` and `[true]`, with no redundant `hlen` hypothesis. -/
example :
    Game.advantage
      (ProbComp.eval (prfRealGameOn (fun _ w => decide (w.length ≤ 2))
        (fun k q => (fun _ _ => [true, false]) k
          ((fun _ (_ : List Bool) => ([] : List Bool)) k.length q))
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y)) 2))
      (ProbComp.eval (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2)
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y)) 2)) = 3 / 4 := by
  have hadv := advantage_twoQueryCollision_precompose_eq
    (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ (_ : List Bool) => ([] : List Bool)) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true]) (n := 2)
    (by decide) (by decide) (by decide) rfl
  norm_num at hadv
  have hrhs : (1 - 1 / 4 : ℝ≥0) = 3 / 4 := NNReal.coe_injective (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)
  dsimp only at hadv ⊢
  exact hadv.trans hrhs

/-- Concrete collision break refuting `Game.IndistinguishableWithin` over `Game.WithinQueries`
below `3 / 4`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (prfRealGameOn (fun _ w => decide (w.length ≤ 2))
            (fun k q => (fun _ _ => [true, false]) k
              ((fun _ (_ : List Bool) => ([] : List Bool)) k.length q)) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        Game.WithinQueries (fun _ _ => 1 / 2) :=
  not_precompose_indistinguishableWithin_of_collision
    (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ (_ : List Bool) => ([] : List Bool)) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true]) (n := 2)
    (r := 2) (by decide) (by decide) (by decide) rfl
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Concrete extension break (`F k [true, false] = F k [true]`, `outLen = 1`) refuting
`Game.IndistinguishableWithin` over `Game.WithinQueries` below `1 / 2`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (prfRealGameOn (fun _ w => decide (0 < w.length))
            (fun k q => (fun _ w => w.take 1) k ((fun _ w => w) k.length q)) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (0 < w.length)) (fun _ => 1) A m))
        Game.WithinQueries (fun _ _ => 1 / 4) :=
  not_precompose_indistinguishableWithin_of_extension
    (valid := fun _ w => decide (0 < w.length)) (encode := fun _ w => w) (outLen := fun _ => 1)
    (F := fun _ w => w.take 1) (x₀ := fun _ => [true]) (x₁ := fun _ => [true, false])
    (ext := fun _ y => y) (n := 1) (r := 2)
    (by decide) (by decide) (by decide) (fun _ _ => by simp) (fun _ _ => rfl)
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 1 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Non-vacuous finite `2 ^ (-2)` prefix-collision outer-measure check on a genuine `2`-query
program using `toOuterMeasure_prefixCompatible_cachedIdealQueries_le` and
`isRandPrefixFreeEncoding_append_singleton`. -/
example :
    let program : FunctionOracleComp Unit Bool := do
      let _ ← ProbOracleComp.query ((), [false, false])
      let _ ← ProbOracleComp.query ((), [true, true])
      return true
    let valid : List Bool → Bool := fun w => decide (w.length = 2)
    let enc : {w : List Bool // valid w = true} → List (BitString 2) := fun m =>
      [fun i => m.val[i.val]'(by
        have h := m.property
        simp only [valid, decide_eq_true_eq] at h
        omega)]
    let rpf : BitString 2 → {w : List Bool // valid w = true} → List (BitString 2) :=
      fun k msg => enc msg ++ [k]
    let queries := (ProbComp.eval ((program.runState fun req =>
      cachedRandomFunctionOracle valid 2 req.2).run [])).map
      (fun result => (result.2.map Prod.fst).toFinset.subtype (fun w => valid w = true))
    (queries.bind fun s => (PMF.uniformOfFintype (BitString 2)).map (s, ·)).toOuterMeasure
      {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
        PrefixCompatible (rpf outcome.2 a) (rpf outcome.2 b)} ≤
      ((2 : ℕ).choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 2)⁻¹ := by
  intro program valid enc rpf
  have hinj : Function.Injective enc := by
    intro a b hab
    have ha : a.val.length = 2 := by simpa [valid] using a.property
    have hb : b.val.length = 2 := by simpa [valid] using b.property
    have hget : (fun i : Fin 2 => a.val[i.val]'(by omega)) =
        (fun i : Fin 2 => b.val[i.val]'(by omega)) := by
      simpa [enc] using hab
    apply Subtype.ext
    refine List.ext_getElem (ha.trans hb.symm) fun i hi _ => ?_
    exact congrFun hget ⟨i, hi.trans_eq ha⟩
  have hbase : IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString 2))
      (fun k (m : List (BitString 2)) => m ++ [k]) ((2 : ℝ≥0∞) ^ 2)⁻¹ := by
    have h := isRandPrefixFreeEncoding_append_singleton (BitString 2)
    rw [show (Fintype.card (BitString 2) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 by
      simp [Fintype.card_bool, Fintype.card_fin]
      norm_num] at h
    exact h
  have hQ : program.IsQueryBounded 2 :=
    ((ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), [false, false])).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), [true, true])).bind fun _ => .pure _ 0).mono (by decide)
  exact toOuterMeasure_prefixCompatible_cachedIdealQueries_le valid (hbase.comp_injective hinj) 2 hQ

private def randBlockValid : ℕ → List Bool → Bool :=
  fun _ w => (w == []) || (w == [false, false])

private def randBlockRpf (n : ℕ) (seed : List Bool)
    (msg : {w : List Bool // randBlockValid n w = true}) :
    {blocks : List (BitString 2) // blocks.length ≤ 2} :=
  ⟨(if msg.val == [] then [] else [fun _ => false]) ++ [fun i : Fin 2 => seed.getD i.val false],
    by split_ifs <;> simp⟩

private def randBlockEncode (_ : ℕ) (seed w : List Bool) : List Bool :=
  (if w == [] then [] else [false, false]) ++ [seed.getD 0 false, seed.getD 1 false]

private theorem randBlockEncode_eq_flatMap (n : ℕ) (seed : List Bool)
    (msg : {w : List Bool // randBlockValid n w = true}) :
    randBlockEncode n seed msg.val = (randBlockRpf n seed msg).val.flatMap List.ofFn := by
  unfold randBlockEncode randBlockRpf
  by_cases h : msg.val == [] <;> simp [h, List.ofFn_succ]

private theorem isRandPrefixFreeEncoding_randBlockRpf (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList 2))
      (fun seed msg => (randBlockRpf n seed msg).val)
      (((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
  refine ⟨fun seed msg => ?_, fun {m₀ m₁} hne => ?_⟩
  · simp only [randBlockRpf]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  · have hmem : ∀ {s : List Bool}, PrefixCompatible (randBlockRpf n s m₀).val
        (randBlockRpf n s m₁).val →
        s.length = 2 → s = [false, false] := by
      intro s hpc hslen
      have hm₀ := m₀.property
      have hm₁ := m₁.property
      simp only [randBlockValid, Bool.or_eq_true, beq_iff_eq] at hm₀ hm₁
      have h0neq1 : m₀.val ≠ m₁.val := fun h => hne (Subtype.ext h)
      have hk : (fun i : Fin 2 => s.getD i.val false) = fun _ => false := by
        rcases hm₀ with h0 | h0 <;> rcases hm₁ with h1 | h1
        · exact (h0neq1 (h0.trans h1.symm)).elim
        · simp only [randBlockRpf, h0, h1, beq_self_eq_true, ↓reduceIte, List.nil_append] at hpc
          rcases hpc with ⟨t, ht⟩ | hp
          · simpa using congrArg List.head? ht
          · have hlen := hp.length_le
            simp at hlen
        · simp only [randBlockRpf, h0, h1, beq_self_eq_true, ↓reduceIte, List.nil_append] at hpc
          rcases hpc with hp | ⟨t, ht⟩
          · have hlen := hp.length_le
            simp at hlen
          · simpa using congrArg List.head? ht
        · exact (h0neq1 (h0.trans h1.symm)).elim
      rcases s with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp at hslen
      have ha : a = false := by simpa using congrFun hk 0
      have hb : b = false := by simpa using congrFun hk 1
      subst ha; subst hb; rfl
    have hsub : {seed : List Bool | PrefixCompatible (randBlockRpf n seed m₀).val
        (randBlockRpf n seed m₁).val} ∩ (ProbComp.eval (BitString.sampleList 2)).support ⊆
        {[false, false]} := by
      intro s ⟨hpc, hs⟩
      rw [BitString.eval_sampleList] at hs
      exact hmem hpc (BitString.length_of_mem_support_uniformList hs)
    rw [← PMF.toOuterMeasure_apply_inter_support]
    refine ((PMF.toOuterMeasure _).mono hsub).trans ?_
    change (ProbComp.eval (BitString.sampleList 2)).toOuterMeasure {[false, false]} ≤ _
    rw [PMF.toOuterMeasure_apply_singleton, BitString.eval_sampleList, BitString.uniformList_apply]
    norm_num

/-- Genuine non-vacuous `Game.WithinQueries` randomized precomposition and bounded-block
transfers (`0 < 1` at `q ≤ 1` with `F k _ := k`, `outLen := id`) using a genuinely randomized
prefix-free block encoding with nonempty conflict set `{[false, false]}` (error `1 / 4`), plus
`IsPrefixFreeOraclePPT` certificates for `guardedReduction` and `guardedConflictDistinguisher`. -/
example :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 2)
          randBlockValid randBlockEncode (fun k _ => k) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn randBlockValid id A n))
      Game.WithinQueries (fun _ q => 2 * (if q ≤ 1 then 0 else 1) + (q.choose 2 : ℝ≥0) * (1 / 4)) ∧
    ((fun (_ : ℕ) (q : ℕ) => 2 * (if q ≤ 1 then (0 : ℝ≥0) else 1) +
        (q.choose 2 : ℝ≥0) * (1 / 4)) 2 1 = 0 ∧ (0 : ℝ≥0) < 1) ∧
    (IsPrefixFreeOraclePPT (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2)) id
      (guardedReduction (fun _ => BitString.sampleList 2) randBlockValid randBlockEncode id
        (twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false]) (fun _ y => y))) ∧
    IsPrefixFreeOraclePPT (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2)) id
      (guardedConflictDistinguisher (fun _ => BitString.sampleList 2)
        randBlockValid randBlockEncode id
        (twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false])
          (fun _ y => y)))) := by
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => randBlockValid p.1 p.2)
      (encProd encUnary encBits) encBool := by
    unfold randBlockValid
    polytime
  have heval : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      randBlockEncode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits := by
    unfold randBlockEncode
    polytime
  have hA : IsOraclePPT (Operation := Unit) encBool
      (twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false]) (fun _ y => y)) :=
    isOraclePPT_twoQueryRelationDistinguisher .id' (ComputableInPolyTime.const [])
      (ComputableInPolyTime.const [false, false]) (ComputableInPolyTime.snd encUnary encBits)
  have hseed : IsPPTOn encUnary encBits (fun _ => BitString.sampleList 2) := by ppt
  let WithinPfx : ℕ → ℕ → OracleDistinguisher → Prop := fun n q B =>
    Game.WithinQueries n q B ∧
      IsPrefixFreeOn (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2) n) (id n) (B n [])
  refine ⟨randomizedBlockPrecomposition_indistinguishableWithin_of_reduction_within
    (WithinSrc := Game.WithinQueries) (WithinPfx := WithinPfx)
    (mapRes := fun _ q => q) (qBound := fun _ q => q)
    (blockWidth := fun _ => 2) (maxBlocks := fun _ => 2) (outLen := id)
    (fun _ _ _ => by decide) (rpf := randBlockRpf) (encode := randBlockEncode)
    (F := fun k _ => k) (ε := fun _ => 1 / 4) (δ := fun _ q => if q ≤ 1 then 0 else 1)
    isRandPrefixFreeEncoding_randBlockRpf randBlockEncode_eq_flatMap
    (fun _ _ _ => le_rfl) (fun _ _ _ h => h)
    (fun n _ A h =>
      ⟨isQueryBounded_guardedReduction _ _ _ _ _ h,
        isPrefixFreeOn_guardedReduction _ _ _ _ A _ _ n⟩)
    (fun n _ A h =>
      ⟨isQueryBounded_guardedConflictDistinguisher _ _ _ _ _ h,
        isPrefixFreeOn_guardedConflictDistinguisher _ _ _ _ A _ _ n⟩)
    ((indistinguishableWithin_constKey_queries _).of_within (fun _ q => q) fun _ _ _ h => h.1),
    ⟨by norm_num, zero_lt_one⟩,
    isPrefixFreeOraclePPT_guardedReduction hseed hvalid heval .id' hA _ _,
    isPrefixFreeOraclePPT_guardedConflictDistinguisher hseed hvalid heval .id' hA _ _⟩

/-- Direct test of `randomizedPrecomposition_indistinguishableWithin_of_reduction_within` with
`0 < 1` at `q ≤ 1` on prefix-free `WithinPfx` (`Game.WithinQueries ∧ IsPrefixFreeOn`), plus
external-`module` unfolding of `PRF.reduction_apply`. -/
example :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 2)
          randBlockValid randBlockEncode (fun k _ => k) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn randBlockValid id A n))
      Game.WithinQueries (fun _ q => 2 * (if q ≤ 1 then 0 else 1) + (q.choose 2 : ℝ≥0) * (1 / 4)) :=
  let WithinPfx : ℕ → ℕ → OracleDistinguisher → Prop := fun n q B =>
    Game.WithinQueries n q B ∧
      IsPrefixFreeOn (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2) n) (id n) (B n [])
  let hflat := fun n => isRandPrefixFreeEncoding_flatMap_ofFn (fun _ _ => by decide)
    (isRandPrefixFreeEncoding_randBlockRpf n) (randBlockEncode_eq_flatMap n)
  randomizedPrecomposition_indistinguishableWithin_of_reduction_within
    (WithinSrc := Game.WithinQueries) (WithinPfx := WithinPfx)
    (mapRes := fun _ q => q) (qBound := fun _ q => q)
    (seed := fun _ => BitString.sampleList 2) (valid := randBlockValid)
    (targetValid := nonemptyBlockWordValid (fun _ => 2) (fun _ => 2))
    (encode := randBlockEncode) (outLen := id) (F := fun k _ => k)
    (ε := fun _ => 1 / 4) (δ := fun _ q => if q ≤ 1 then 0 else 1)
    hflat
    (fun n key _ msg hmsg =>
      targetValid_flatMap_ofFn (randBlockEncode_eq_flatMap n) key msg hmsg
        ((hflat n).ne_nil key ⟨msg, hmsg⟩))
    (fun _ _ _ => le_rfl) (fun _ _ _ h => h)
    (fun n _ A h =>
      ⟨isQueryBounded_guardedReduction _ _ _ _ _ h,
        isPrefixFreeOn_guardedReduction _ _ _ _ A _ _ n⟩)
    (fun n _ A h =>
      ⟨isQueryBounded_guardedConflictDistinguisher _ _ _ _ _ h,
        isPrefixFreeOn_guardedConflictDistinguisher _ _ _ _ A _ _ n⟩)
    ((indistinguishableWithin_constKey_queries _).of_within (fun _ q => q) fun _ _ _ h => h.1)

example (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    reduction valid encode A n aux =
      ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          if valid n req.2 then ProbOracleComp.query ((), encode n req.2) else pure [])
        (A n aux) :=
  reduction_apply valid encode A n aux

/-- Concrete extension break against `randomizedPrecompositionRealGame` over `Game.WithinQueries`
below `1 / 2`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 1)
            (fun _ w => decide (0 < w.length)) (fun _ _ x => x)
            (fun _ w => w.take 1) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (0 < w.length)) (fun _ => 1) A m))
        Game.WithinQueries (fun _ _ => 1 / 4) :=
  not_randomizedPrecomposition_indistinguishableWithin_of_extension
    (seed := fun _ => BitString.sampleList 1) (valid := fun _ w => decide (0 < w.length))
    (encode := fun _ _ x => x) (outLen := fun _ => 1)
    (F := fun _ w => w.take 1) (x₀ := fun _ => [true]) (x₁ := fun _ => [true, false])
    (ext := fun _ y => y) (n := 1) (r := 2)
    (by decide) (by decide) (by decide)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => rfl)
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 1 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Zero-randomness (`r = 0`) deterministic collision break against
`randomizedPrecompositionRealGame` over `Game.WithinQueries`, via
`not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb` at `p = 1`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 0)
            (fun _ w => decide (w.length ≤ 2)) (fun _ _ _ => [true])
            (fun _ _ => [false, true]) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        Game.WithinQueries (fun _ _ => 1 / 2) :=
  not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    (seed := fun _ => BitString.sampleList 0) (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ _ _ => [true]) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true])
    (p := 1) (n := 2) (r := 2)
    (by decide) (by decide) (by decide) (by simp)
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Probabilistic `50%` (`1`-bit seed) collision break refuting `Game.IndistinguishableWithin` over
`Game.WithinQueries` below `1 / 2 - 1 / 4 = 1 / 4`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 1)
            (fun _ w => decide (w.length ≤ 2))
            (fun _ key x => if key == [false] then [true] else x)
            (fun _ _ => [false, true]) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        Game.WithinQueries (fun _ _ => 1 / 8) := by
  have hprob : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((ProbComp.eval (BitString.sampleList 1)).map fun key =>
      decide ((if key == [false] then [true] else [false]) =
        if key == [false] then [true] else [true])) true := by
    rw [BitString.eval_sampleList, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ [false])
    rw [BitString.uniformList_apply]
    norm_num
  exact not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    (seed := fun _ => BitString.sampleList 1) (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ key x => if key == [false] then [true] else x) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true])
    (p := 1 / 2) (n := 2) (r := 2)
    (by decide) (by decide) (by decide) hprob
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-! ### Explicit CMAC black-box reductions (`CMAC/Concrete.lean`) and Theorem 6.9 eq. (6.22) -/

/-- External-`module` definitional transparency for `cmacToPrfDistinguisher` and
`cmacToPrfConflictDistinguisher`. -/
example (ℓ : ℕ → ℕ) (A : OracleDistinguisher) :
    cmacToPrfDistinguisher ℓ A =
      cbcMacToPrfDistinguisher (fun i => ℓ i + 1)
        (guardedReduction (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ)
          cmacRpfWord id A) ∧
    cmacToPrfConflictDistinguisher ℓ A =
      cbcMacToPrfDistinguisher (fun i => ℓ i + 1)
        (guardedConflictDistinguisher (fun n => BitString.sampleList (n + n))
          (boundedBitWordValid id ℓ) cmacRpfWord id A) :=
  ⟨rfl, rfl⟩

/-- Non-uniform fixed-`n = 128` witness instantiating `advantage_cmacIndependentMasks_le` and
standalone black-box query bounds without `IsOraclePPT` or `ComputableInPolyTime ℓ`, with explicit
`< 1` additive loss `65 / 2 ^ 128 < 1` at `(q = 2, ℓ = 3)`. -/
example (P : ℕ → Prop) [DecidablePred P]
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length) :
    let adv : OracleDistinguisher := fun n _ => do
      let y₀ ← ProbOracleComp.query ((), if P n then [] else [true])
      let y₁ ← ProbOracleComp.query ((), [false])
      return y₀ == y₁
    (cmacToPrfDistinguisher (fun _ => 3) adv 128 []).IsQueryBounded 8 ∧
    (cmacToPrfConflictDistinguisher (fun _ => 3) adv 128 []).IsQueryBounded 8 ∧
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id (fun _ => 3))
          cmacRpfWord (cbcMacFamily family) adv 128))
        (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 3)) id adv 128)) ≤
      Game.advantage
          (ProbComp.eval (prfRealGame id family (cmacToPrfDistinguisher (fun _ => 3) adv) 128))
          (ProbComp.eval (prfIdealGame id id (cmacToPrfDistinguisher (fun _ => 3) adv) 128)) +
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family (cmacToPrfConflictDistinguisher (fun _ => 3) adv) 128))
          (ProbComp.eval
            (prfIdealGame id id (cmacToPrfConflictDistinguisher (fun _ => 3) adv) 128)) +
        (2 : ℝ≥0) ^ 2 * ((3 : ℝ≥0) + 1) ^ 2 / 2 ^ 128 + ((2 : ℕ).choose 2 : ℝ≥0) / 2 ^ 128 ∧
    ((2 : ℝ≥0) ^ 2 * ((3 : ℝ≥0) + 1) ^ 2 / 2 ^ 128 + ((2 : ℕ).choose 2 : ℝ≥0) / 2 ^ 128 < 1) := by
  intro adv
  have hq : (adv 128 []).IsQueryBounded 2 :=
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by decide)
  refine ⟨isQueryBounded_cmacToPrfDistinguisher (fun _ => 3) adv hq,
    isQueryBounded_cmacToPrfConflictDistinguisher (fun _ => 3) adv hq,
    advantage_cmacIndependentMasks_le hlen (fun _ => 3) adv hq, ?_⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

/-- Uniform strict `IsOraclePPT` certificates for `cmacToPrfDistinguisher` and
`cmacToPrfConflictDistinguisher`, plus `n = 128` negative refutations when mask independence is
dropped (`k₁ = k₂`) or when the block family is constant zero. -/
example :
    IsOraclePPT encBool (cmacToPrfDistinguisher (fun _ => 1) cmacSingleMaskCollisionAdv) ∧
    IsOraclePPT encBool (cmacToPrfConflictDistinguisher (fun _ => 1) cmacSingleMaskCollisionAdv) ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
        (boundedBitWordValid id (fun _ => 1)) cmacSingleMaskWord
        (cbcMacFamily fun k _ => k) A m))
      (fun A m => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 1)) id A m))
      Game.WithinQueries (fun _ _ => 1 / 2)) ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id (fun _ => 1))
        cmacRpfWord (cbcMacFamily fun k _ => List.replicate k.length false) A m))
      (fun A m => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 1)) id A m))
      Game.WithinQueries (fun _ _ => 1 / 2)) := by
  have hhalf : (1 / 2 : ℝ≥0) < 1 - ((2 : ℝ≥0) ^ 128)⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))]
    push_cast
    norm_num
  refine ⟨isOraclePPT_cmacToPrfDistinguisher (ComputableInPolyTime.const 1)
      isOraclePPT_cmacSingleMaskCollisionAdv,
    isOraclePPT_cmacToPrfConflictDistinguisher (ComputableInPolyTime.const 1)
      isOraclePPT_cmacSingleMaskCollisionAdv,
    not_indistinguishableWithin_cmacSingleMask_queries (fun _ => 1) (n := 128) le_rfl hhalf, ?_⟩
  have hconst (k w : List Bool) (hk : k.length = 128) (hw : 128 ∣ w.length) :
      cbcMacFamily (fun key _ => List.replicate key.length false) k w =
        List.replicate 128 false := by
    have hfold (bs : List (List Bool)) :
        bs.foldl (fun _ _ => (List.replicate 128 false).take 128) (List.replicate 128 false) =
          List.replicate 128 false := by
      induction bs with
      | nil => rfl
      | cons _ tl ih => simpa using ih
    rw [cbcMacFamily, cbcMacWord, hk, ite_eq_left (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hw))]
    exact hfold _
  refine not_randomizedPrecomposition_indistinguishableWithin_of_extension
    (x₀ := fun _ => []) (x₁ := fun _ => [false]) (ext := fun _ y => y) (n := 128) (r := 2)
    (by decide) (by decide) (by decide) ?_ ?_
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 128 []) hhalf
  · intro key _ k hk
    have hv0 := nonemptyBlockWordValid_spec.mp
      (nonemptyBlockWordValid_cmacRpfWord (blockWidth := id) (ℓ := fun _ => 1) (n := 128)
        key [] (by decide))
    have hv1 := nonemptyBlockWordValid_spec.mp
      (nonemptyBlockWordValid_cmacRpfWord (blockWidth := id) (ℓ := fun _ => 1) (n := 128)
        key [false] (by decide))
    dsimp only [id_eq] at hv0 hv1
    rw [hconst k _ hk hv0.2.1, hconst k _ hk hv1.2.1]
    simp
  · intro key _ k hk
    have hv0 := nonemptyBlockWordValid_spec.mp
      (nonemptyBlockWordValid_cmacRpfWord (blockWidth := id) (ℓ := fun _ => 1) (n := 128)
        key [] (by decide))
    have hv1 := nonemptyBlockWordValid_spec.mp
      (nonemptyBlockWordValid_cmacRpfWord (blockWidth := id) (ℓ := fun _ => 1) (n := 128)
        key [false] (by decide))
    dsimp only [id_eq] at hv0 hv1
    rw [hconst k _ hk hv0.2.1, hconst k _ hk hv1.2.1]

/-- Direct explicit-reduction check for Boneh-Shoup Theorem 6.9 eq. (6.22)
(`advantage_randomizedPrecomposition_le` alongside `isOraclePPT_guardedReduction` and
`isOraclePPT_guardedConflictDistinguisher`). -/
example :
    let seed := fun _ : ℕ => BitString.sampleList 2
    let A := twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false]) (fun _ y => y)
    IsOraclePPT encBool (guardedReduction seed randBlockValid randBlockEncode id A) ∧
    IsOraclePPT encBool (guardedConflictDistinguisher seed randBlockValid randBlockEncode id A) ∧
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame seed randBlockValid randBlockEncode
          (fun k _ => k) A 2))
        (ProbComp.eval (prfIdealGameOn randBlockValid id A 2)) ≤
      Game.advantage
          (ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2))
            (fun k _ => k) (guardedReduction seed randBlockValid randBlockEncode id A) 2))
          (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2)) id
            (guardedReduction seed randBlockValid randBlockEncode id A) 2)) +
        Game.advantage
          (ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2))
            (fun k _ => k)
            (guardedConflictDistinguisher seed randBlockValid randBlockEncode id A) 2))
          (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid (fun _ => 2) (fun _ => 2)) id
            (guardedConflictDistinguisher seed randBlockValid randBlockEncode id A) 2)) +
        ((2 : ℕ).choose 2 : ℝ≥0) * (1 / 4 : ℝ≥0) := by
  intro seed A
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => randBlockValid p.1 p.2)
      (encProd encUnary encBits) encBool := by
    unfold randBlockValid
    polytime
  have heval : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      randBlockEncode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits := by
    unfold randBlockEncode
    polytime
  have hA : IsOraclePPT (Operation := Unit) encBool A :=
    isOraclePPT_twoQueryRelationDistinguisher .id' (ComputableInPolyTime.const [])
      (ComputableInPolyTime.const [false, false]) (ComputableInPolyTime.snd encUnary encBits)
  have hseed : IsPPTOn encUnary encBits seed := by ppt
  have hflat := isRandPrefixFreeEncoding_flatMap_ofFn (fun _ _ => by decide)
    (isRandPrefixFreeEncoding_randBlockRpf 2) (randBlockEncode_eq_flatMap 2)
  refine ⟨isOraclePPT_guardedReduction hseed hvalid heval .id' hA,
    isOraclePPT_guardedConflictDistinguisher hseed hvalid heval .id' hA,
    advantage_randomizedPrecomposition_le (1 / 4 : ℝ≥0) hflat
      (fun key _ msg hmsg =>
        targetValid_flatMap_ofFn (randBlockEncode_eq_flatMap 2) key msg hmsg
          (hflat.ne_nil key ⟨msg, hmsg⟩))
      (fun _ _ hk _ => hk.le) (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])⟩

/-! ### `Precomposition/Concrete.lean` and `TwoQueryCollapse.lean` checks -/

/-- Pointwise black-box advantage equality `advantage_precompose_injective_eq` at arbitrary `A`. -/
example (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prfRealGameOn (fun m w => decide (w.length ≤ m))
          (fun k q => F k (tagEncode k.length q)) A n))
        (ProbComp.eval (prfIdealGameOn (fun m w => decide (w.length ≤ m)) id A n)) =
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun m w => decide (w.length ≤ m + 2)) F
          (PRF.reduction (fun m w => decide (w.length ≤ m)) tagEncode A) n))
        (ProbComp.eval (prfIdealGameOn (fun m w => decide (w.length ≤ m + 2)) id
          (PRF.reduction (fun m w => decide (w.length ≤ m)) tagEncode A) n)) :=
  advantage_precompose_injective_eq (fun q hq => by
    simp only [decide_eq_true_eq, tagEncode, List.length_append, List.length_singleton] at hq ⊢
    omega) (tagEncode_inj n) A

/-- Kernel-checked `2`-query Shannon key-length collapse on `prfRealGameOn` at `n = 128`, covering
both general length-preserving `prfRealGameOn` and the `toBitwise` target domain
`nonemptyBlockWordValid` on concrete single-block queries `0 ^ (blockWidth 128)` and
`1 :: 0 ^ (blockWidth 128 - 1)`. -/
example (F : List Bool → List Bool → List Bool) {blockWidth maxBlocks : ℕ → ℕ}
    (hw : 1 ≤ blockWidth 128) :
    let x₀ : ℕ → List Bool := fun m => List.replicate (blockWidth m) false
    let x₁ : ℕ → List Bool := fun m => true :: List.replicate (blockWidth m - 1) false
    let targetValid := PRF.nonemptyBlockWordValid blockWidth fun m => maxBlocks m + 1
    Game.WithinQueries 128 2 (prfOnTwoQueryKeyEnumDist F x₀ x₁) ∧
    ProbComp.eval (prfRealGameOn targetValid F (prfOnTwoQueryKeyEnumDist F x₀ x₁) 128) =
      PMF.pure true ∧
    Game.succProbability
        (ProbComp.eval (prfIdealGameOn targetValid id (prfOnTwoQueryKeyEnumDist F x₀ x₁) 128)) ≤
      (2 : ℝ≥0) ^ 128 / ((2 : ℝ≥0) ^ 128 * (2 : ℝ≥0) ^ 128) ∧
    1 - (2 : ℝ≥0) ^ 128 / ((2 : ℝ≥0) ^ 128 * (2 : ℝ≥0) ^ 128) ≤
      Game.advantage
        (ProbComp.eval (prfRealGameOn targetValid F (prfOnTwoQueryKeyEnumDist F x₀ x₁) 128))
        (ProbComp.eval (prfIdealGameOn targetValid id (prfOnTwoQueryKeyEnumDist F x₀ x₁) 128)) ∧
    (¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGameOn targetValid F B m))
      (fun B m => ProbComp.eval (prfIdealGameOn targetValid id B m))
      Game.WithinQueries (fun _ _ => 1 / 2)) := by
  intro x₀ x₁ targetValid
  have hv₀ : targetValid 128 (x₀ 128) = true := by
    rw [nonemptyBlockWordValid_spec]
    refine ⟨?_, by simp [x₀], ?_⟩
    · simp only [x₀, List.length_replicate]
      omega
    · simpa [x₀] using Nat.mul_le_mul_right (blockWidth 128) (Nat.succ_pos (maxBlocks 128))
  have hv₁ : targetValid 128 (x₁ 128) = true := by
    rw [nonemptyBlockWordValid_spec]
    have hlen : (x₁ 128).length = blockWidth 128 := by
      simp only [x₁, List.length_cons, List.length_replicate]
      omega
    rw [hlen]
    refine ⟨by omega, dvd_refl _, ?_⟩
    simpa using Nat.mul_le_mul_right (blockWidth 128) (Nat.succ_pos (maxBlocks 128))
  have hne : x₀ 128 ≠ x₁ 128 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : blockWidth 128 ≠ 0)
    intro heq
    simp only [x₀, x₁, hm, List.replicate_succ] at heq
    exact Bool.noConfusion (List.cons.inj heq).1
  have hlt : (1 / 2 : ℝ≥0) < 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ 128 := by
    have h2 : (2 : ℝ≥0) < (2 : ℝ≥0) ^ 128 := by
      calc (2 : ℝ≥0) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 128 := pow_le_pow_right₀ one_le_two (by decide)
    have hinv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ 128 < 1 / 2 :=
      div_lt_div_of_pos_left one_pos zero_lt_two h2
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (div_le_one_of_le₀ (one_le_pow₀ one_le_two) zero_le)]
    have hinv' : ((1 : ℝ≥0) / (2 : ℝ≥0) ^ 128 : ℝ) < (1 / 2 : ℝ≥0) := NNReal.coe_lt_coe.mpr hinv
    push_cast at hinv' ⊢
    linarith
  refine ⟨withinQueries_prfOnTwoQueryKeyEnumDist F x₀ x₁ le_rfl,
    eval_prfRealGameOn_prfOnTwoQueryKeyEnumDist hv₀ hv₁, ?_, ?_,
    not_prfOn_indistinguishableWithin_queries_of_le_outLen F hv₀ hv₁ hne le_rfl le_rfl hlt⟩
  · simpa only [id_eq] using
      succProbability_prfIdealGameOn_prfOnTwoQueryKeyEnumDist_le (outLen := id) F hv₀ hv₁ hne
  · simpa only [id_eq] using advantage_prfOnTwoQueryKeyEnumDist_ge (outLen := id)
      F hv₀ hv₁ hne

private def twoBitToOneBitTable : BitString 2 ≃ (BitString 1 → BitString 1) where
  toFun k x _ := if x 0 then k 1 else k 0
  invFun f i := if i = 0 then f (fun _ => false) 0 else f (fun _ => true) 0
  left_inv k := by
    funext i
    fin_cases i <;> rfl
  right_inv f := by
    funext x j
    fin_cases j
    have hx : x = (fun _ => x 0) := funext fun i => by
      fin_cases i
      rfl
    cases hb : x 0 <;> rw [hx, hb] <;> rfl

private def twoBitOneBitF (k q : List Bool) : List Bool :=
  if q == [false] then [k.headD false] else [(k.drop 1).headD false]

private theorem eval_prfRealGameOn_twoBitOneBit_eq_ideal (B : OracleDistinguisher) :
    ProbComp.eval (prfRealGameOn (fun _ w => w.length == 1) twoBitOneBitF B 2) =
      ProbComp.eval (prfIdealGameOn (fun _ w => w.length == 1) (fun _ => 1) B 2) := by
  rw [eval_prfIdealGameOn_length_eq (fun _ => 1) (fun _ => 1) B 2]
  simp only [prfRealGameOn, prfIdealGame, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, PMF.bind_map, Function.comp_def]
  rw [← PMF.uniformOfFintype_map_equiv twoBitToOneBitTable, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun k => congrArg ProbComp.eval (congrArg (B 2 []).run ?_))
  funext ⟨_, q⟩
  rcases q with _ | ⟨b, _ | ⟨b', rest⟩⟩
  · simp [prfOracleOn, randomFunctionOracle]
  · cases b <;> simp [prfOracleOn, randomFunctionOracle, twoBitOneBitF, twoBitToOneBitTable,
      BitString.ofList]
  · simp [prfOracleOn, randomFunctionOracle]

/-- Sharpness of the `q = 2` exact-zero (`2 * outLen n ≤ n`) Shannon key-length boundary:
at `n = 2`, `outLen = 1`, the `2`-bit-key `1`-bit-output family gives exact `0 < 1` distinguishing
error at `q = 2` queries under `precompose_injective_indistinguishableWithin_queries`. -/
example :
    let valid : ℕ → List Bool → Bool := fun _ w => (w == [false, false]) || (w == [true, true])
    let encode : ℕ → List Bool → List Bool := fun _ w => w.take 1
    let ε : ℕ → ℕ → ℝ≥0 := fun n _ => if n = 2 then 0 else 1
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => twoBitOneBitF k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid (fun _ => 1) A n))
      Game.WithinQueries ε ∧ (ε 2 2 = 0 ∧ (0 : ℝ≥0) < 1) := by
  intro valid encode ε
  have hbase : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn (fun _ w => w.length == 1) twoBitOneBitF B n))
      (fun B n => ProbComp.eval (prfIdealGameOn (fun _ w => w.length == 1) (fun _ => 1) B n))
      Game.WithinQueries ε := by
    intro n _ B _
    by_cases hn : n = 2
    · subst hn
      dsimp only [ε]
      rw [ite_eq_left rfl, eval_prfRealGameOn_twoBitOneBit_eq_ideal B, Game.advantage_self]
    · simp only [ε, hn, ↓reduceIte]
      exact Game.advantage_le_one _ _
  refine ⟨precompose_injective_indistinguishableWithin_queries hbase ?_ ?_, rfl, zero_lt_one⟩
  · intro _ q hq
    simp only [valid, Bool.or_eq_true, beq_iff_eq] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro _ x hx y hy hxy
    simp only [Set.mem_ofPred_eq, valid, Bool.or_eq_true, beq_iff_eq] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [encode]

end ConcretePrecompositionAndRandomizedPrefixFreeTests
