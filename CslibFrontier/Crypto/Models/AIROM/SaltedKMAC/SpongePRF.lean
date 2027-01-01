/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeCollision
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Through
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Blind Keyed-Sponge PRF Indistinguishability Bound

This internal module proves the adaptive `q`-query PRF distinguishing bound between the keyed
sponge slice oracle `m ↦ fTag (absorbList fCh m.blocks)` (where `f : KmacInput Ch Block → Ch × Tag`
is uniform) and a single uniform random function `rf : KmacMsg Block L → Tag`:

```
Adv(fTag ∘ absorbList fCh, rf) ≤ (q * L + 1).choose 2 / |Ch|.
```

It combines `Cslib.RandomOracle.closeTo_runWith_memoize_simulate_query`,
`Cslib.RandomOracle.memoize_cache_bounds_prob`, and
`Cslib.Crypto.AIROM.SaltedKMAC.prob_hasImageCollision_absorb_le` for all `q, L : ℕ` (including
`q = 0` and `L = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SpongePRF

variable {Ch Block Tag : Type}

private def kmacSplitEquiv :
    ((Unit ⊕ (Ch × Block) → Ch) × (Ch → Tag)) × ((Unit ⊕ (Ch × Block) → Tag) × (Ch → Ch)) ≃
      (KmacInput Ch Block → Ch × Tag) where
  toFun := fun ⟨⟨fCh, fTag⟩, ⟨g1, g2⟩⟩ q => match q with
    | .inl x => (fCh x, g1 x)
    | .inr s => (g2 s, fTag s)
  invFun := fun f =>
    ((fun x => (f (.inl x)).1, fun s => (f (.inr s)).2),
     (fun x => (f (.inl x)).2, fun s => (f (.inr s)).1))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun f => funext fun q => by cases q <;> rfl

private theorem bind_uniformOracle_kmacSplit {α : Type}
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag]
    (g : (Unit ⊕ (Ch × Block) → Ch) → (Ch → Tag) → PMF α) :
    (uniformOracle (KmacInput Ch Block) (Ch × Tag)).bind
        (fun f => g (fun x => (f (.inl x)).1) (fun s => (f (.inr s)).2)) =
      (uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
        (uniformOracle Ch Tag).bind fun fTag => g fCh fTag := by
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (kmacSplitEquiv (Ch := Ch)
    (Block := Block) (Tag := Tag)), PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod,
    PMF.bind_bind, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [uniformOracle, PMF.bind_map, Function.comp_def, kmacSplitEquiv, Equiv.coe_fn_mk,
    PMF.bind_const]

private theorem advantage_compose_det_le {M Mid Tag : Type}
    [Fintype M] [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (g : M → Mid) (P : ProbOracleComp (fun _ : M => Tag) Bool) :
    (Game.advantage
      ((uniformOracle Mid Tag).bind fun fOut => ProbComp.eval (P.run fun m => pure (fOut (g m))))
      ((uniformOracle M Tag).bind fun rf => ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤
      (ProbOracleComp.runWith (memoize fun _ : M => PMF.uniformOfFintype Tag) P []).toOuterMeasure
        {x | RandomOracle.HasImageCollision g x.2} := by
  have hm := RandomOracle.interpret_prob_eq_memoize (fun _ : M => PMF.uniformOfFintype Tag) P
  have hl := RandomOracle.uniform_interpret_prob_eq_lazy (Response := fun _ : Mid => Tag)
    (ProbOracleComp.simulate (fun m => ProbOracleComp.query (g m)) P)
  rw [Probability.PMF.pi_uniformOfFintype, Probability.PMF.monad_bind_eq_bind] at hm
  rw [Probability.PMF.monad_bind_eq_bind] at hl
  simp only [ProbOracleComp.interpret_pure_eq_eval_run, ProbOracleComp.run_simulate,
    ProbOracleComp.run_query] at hm hl
  rw [uniformOracle, uniformOracle, hm, hl, Game.advantage_comm,
    ← Game.closeTo_iff_coe_advantage_le]
  exact RandomOracle.closeTo_runWith_memoize_simulate_query g (PMF.uniformOfFintype Tag) P

private theorem advantage_compose_mix_le {Seed M Mid Tag : Type}
    [Fintype M] [DecidableEq M] [Fintype Mid] [DecidableEq Mid] [Fintype Tag] [Nonempty Tag]
    (seed : PMF Seed) (hash : Seed → M → Mid) {q : ℕ}
    (P : ProbOracleComp (fun _ : M => Tag) Bool) (hP : P.IsQueryBounded q) {B : ℝ≥0∞}
    (hcoll : ∀ cache : List (M × Tag), cache.length ≤ q →
      seed.toOuterMeasure {s | RandomOracle.HasImageCollision (hash s) cache} ≤ B) :
    (Game.advantage
      (seed.bind fun s => (uniformOracle Mid Tag).bind fun fOut =>
        ProbComp.eval (P.run fun m => pure (fOut (hash s m))))
      ((uniformOracle M Tag).bind fun rf =>
        ProbComp.eval (P.run fun m => pure (rf m))) : ℝ≥0∞) ≤ B := by
  let μ := ProbOracleComp.runWith (memoize fun _ : M => PMF.uniformOfFintype Tag) P []
  rw [← PMF.bind_const seed ((uniformOracle M Tag).bind _)]
  refine ((Game.coe_advantage_bind_le_tsum seed _ _).trans
    (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left
      (advantage_compose_det_le (hash s) P) zero_le)).trans ?_
  calc ∑' s, seed s * μ.toOuterMeasure {x | RandomOracle.HasImageCollision (hash s) x.2}
      = ∑' x, μ x * seed.toOuterMeasure {s | RandomOracle.HasImageCollision (hash s) x.2} := by
          simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          exact tsum_congr fun x => tsum_congr fun s => by
            by_cases h : RandomOracle.HasImageCollision (hash s) x.2 <;> simp [h, mul_comm]
    _ ≤ B := Probability.PMF.tsum_mul_le_of_support μ fun x hx =>
          hcoll x.2 <| by
            simpa using (RandomOracle.memoize_cache_bounds_prob
              (fun _ : M => PMF.uniformOfFintype Tag) P (fun _ => 0) q 0 hP
              (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) P) [] x.2 x.1 hx).1

/-- **Blind Keyed-Sponge PRF Indistinguishability Bound.** Any `q`-query Boolean oracle program
distinguishes the uniform keyed-sponge slice oracle `m ↦ fTag (absorbList fCh m.blocks)` from a
single uniform random function `rf : KmacMsg Block L → Tag` with advantage at most
`(q * L + 1).choose 2 / |Ch|`, valid for all `q, L : ℕ` (including `q = 0` and `L = 0`). -/
public theorem advantage_kmacBlind_le
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag]
    {L q : ℕ} (P : ProbOracleComp (fun _ : KmacMsg Block L => Tag) Bool)
    (hP : P.IsQueryBounded q) :
    |(∑ f : KmacInput Ch Block → Ch × Tag,
        (uniformOracle (KmacInput Ch Block) (Ch × Tag) f).toReal *
          Pr[P.run fun m => pure
            (f (Sum.inr (absorbList (fun x => (f (Sum.inl x)).1) m.blocks))).2]) -
      ∑ rf : KmacMsg Block L → Tag,
        (uniformOracle (KmacMsg Block L) Tag rf).toReal *
          Pr[P.run fun m => pure (rf m)]| ≤
      (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  have hbd := advantage_compose_mix_le (uniformOracle (Unit ⊕ (Ch × Block)) Ch)
    (fun fCh (m : KmacMsg Block L) => absorbList fCh m.blocks) P hP
    (B := (((q * L + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card Ch : ℝ≥0∞))
    fun cache hlen => by
      have hof := ENNReal.ofReal_le_ofReal (prob_hasImageCollision_absorb_le (Ch := Ch) cache hlen)
      rwa [ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _),
        ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos (α := Ch)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hof
  rw [← bind_uniformOracle_kmacSplit (Ch := Ch) (Block := Block) (Tag := Tag)
    (g := fun fCh fTag =>
      ProbComp.eval (P.run fun m => pure (fTag (absorbList fCh m.blocks))))] at hbd
  have htop : ((((q * L + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card Ch : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [Game.coe_advantage, Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.coe_toReal] using
    ENNReal.toReal_mono htop hbd

end SpongePRF

end Cslib.Crypto.AIROM.SaltedKMAC
