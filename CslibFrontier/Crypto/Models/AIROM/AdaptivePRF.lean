/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Adaptive PRF, PRF-to-MAC, and Separation Infrastructure for `AI-ROM`

This low-fan-in module factors domain-agnostic building blocks shared across adaptive salted
`AI-ROM` / `BF-ROM` PRF and EUF-CMA constructions (such as `SaltedHMAC` and `SaltedPMAC`):

* `BitFixingOracle.toPMF_apply_toReal`, `BitFixingOracle.reindex`, and
  `BitFixingOracle.sum_toReal_reindex`: pointwise mass and domain-reindexing for bit-fixing oracles.
* `AdaptivePRF.uniformOracle_sum_split`: splitting a uniform oracle on `A ⊕ B` into independent
  uniform oracles on `A` and `B`.
* `AdaptivePRF.saltedKeyedPairEquiv`: reindexing `Salt × (K ⊕ (K × X))` as `Salt × K × (Unit ⊕ X)`.
* `AdaptivePRF.negligible_inv_card_bitString`: `1 / |BitString n|` is negligible.
* `AdaptivePRF.bfrom_salted_adv_eq_reindex`: rewriting a salted `BF-ROM` distinguishing advantage as
  an averaged difference over `(salt, key, reindexed oracle)`.
* `AdaptivePRF.saltedPrfLoop`, `AdaptivePRF.saltedMacLoop`, `AdaptivePRF.saltedPrfRealExperiment`,
  `AdaptivePRF.saltedPrfRandExperiment`, `AdaptivePRF.saltedMacExperiment`, and their query bounds
  `AdaptivePRF.isQueryBounded_saltedPrfLoop`, `AdaptivePRF.isQueryBounded_saltedMacLoop`.
* `AdaptivePRF.compilePrfLoop` and `AdaptivePRF.compilePrfLoop_spec`: compiling a fixed-oracle
  adaptive PRF distinguisher into a direct `M → Tag` oracle program.
* `AdaptivePRF.bfrom_mac_of_prf_le`: generic `BF-ROM` PRF-to-MAC reduction
  (`Adv_PRF(q + 1) + 1 / |Tag|`).
* `AdaptivePRF.airom_search_le_two_of_le`, `AdaptivePRF.airom_prf_asymp_step`,
  `AdaptivePRF.airom_mac_negl_step`: concrete and asymptotic algebraic steps shared by PRF and
  EUF-CMA lifts.
* `AdaptivePRF.expected_image_card_of_equiv_prod`: shared expected-image helper for separation
  proofs.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `BitFixingOracle` Pointwise Mass and Reindexing -/

section BitFixingReindex

/-- Exact real-valued probability mass of `O.toPMF` at a single oracle table `H`. -/
public theorem BitFixingOracle.toPMF_apply_toReal {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    (O.toPMF H).toReal = if ∀ x ∈ O.fixed, H x = O.vals x then
      1 / (Fintype.card R : ℝ) ^ (O.fixedᶜ : Finset D).card else 0 := by
  have hzero {G : D → R} (hG : ¬ ∀ x ∈ O.fixed, G x = O.vals x) : O.toPMF G = 0 :=
    not_not.mp ((PMF.mem_support_iff _ _).not.mp (mt (O.mem_support_toPMF_iff G).mp hG))
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · have hcyl := O.toPMF_cylinder_toReal (disjoint_compl_left (a := O.fixed)) H
    have heq : O.toPMF.toOuterMeasure {G | ∀ x ∈ O.fixedᶜ, G x = H x} = O.toPMF H := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_single H]
      · simp
      · exact fun G hne => Set.indicator_apply_eq_zero.mpr fun hG => hzero fun hf =>
          hne <| funext fun x => if hx : x ∈ O.fixed then (hf x hx).trans (hH x hx).symm
            else hG x (Finset.mem_compl.mpr hx)
    rw [ite_eq_left hH, show (O.toPMF H).toReal =
      (O.toPMF.toOuterMeasure {G | ∀ x ∈ O.fixedᶜ, G x = H x}).toReal from congrArg _ heq.symm]
    exact hcyl
  · simp [hH, hzero hH]

/-- Reindex a `BitFixingOracle` along a domain equivalence `e : D' ≃ D`. -/
@[expose] public def BitFixingOracle.reindex {D D' R : Type} {P : ℕ} (e : D' ≃ D)
    (O : BitFixingOracle D R P) : BitFixingOracle D' R P where
  fixed := O.fixed.map e.symm.toEmbedding
  card_le := by simpa using O.card_le
  vals := O.vals ∘ e

/-- Reindexing a `BitFixingOracle` along `e : D' ≃ D` preserves real expectations. -/
public theorem BitFixingOracle.sum_toReal_reindex {D D' R : Type}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    [Fintype R] [Nonempty R] {P : ℕ} (e : D' ≃ D)
    (O : BitFixingOracle D R P) (g : (D → R) → ℝ) :
    ∑ H : D → R, (O.toPMF H).toReal * g H =
      ∑ H' : D' → R, ((O.reindex e).toPMF H').toReal * g (H' ∘ e.symm) := by
  classical
  exact (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl R)) _ _ fun H' => by
    have hcard : Fintype.card D' - (O.reindex e).fixed.card = Fintype.card D - O.fixed.card := by
      simp [BitFixingOracle.reindex, Fintype.card_congr e]
    rw [BitFixingOracle.toPMF_apply_toReal, BitFixingOracle.toPMF_apply_toReal]
    simp only [Finset.card_compl, hcard, Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_symm,
      Equiv.refl_apply, Function.comp_apply]
    exact congrArg (· * _) <| if_congr
      ⟨fun h x hx => by
          simpa [BitFixingOracle.reindex] using h (e.symm x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩),
       fun h x hx => by
         obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
         simpa [BitFixingOracle.reindex] using h y hy⟩ rfl rfl).symm

end BitFixingReindex

namespace AdaptivePRF

/-- Reindex `Salt × (K ⊕ (K × X))` as `Salt × K × (Unit ⊕ X)`. -/
@[expose] public def saltedKeyedPairEquiv (Salt K X : Type) :
    Salt × K × (Unit ⊕ X) ≃ Salt × (K ⊕ (K × X)) where
  toFun
    | (a, k, .inl ()) => (a, .inl k)
    | (a, k, .inr x) => (a, .inr (k, x))
  invFun
    | (a, .inl k) => (a, k, .inl ())
    | (a, .inr (k, x)) => (a, k, .inr x)
  left_inv := by
    rintro ⟨_, _, ⟨⟩ | _⟩
    · rfl
    · rfl
  right_inv := by
    rintro ⟨_, _ | ⟨_, _⟩⟩
    · rfl
    · rfl

/-- `1 / |BitString n| = 1 / 2 ^ n` is negligible. -/
public theorem negligible_inv_card_bitString :
    Negligible (fun n => (Fintype.card (BitString n) : ℝ≥0)⁻¹) := by
  have heq : (fun n => (Fintype.card (BitString n) : ℝ≥0)⁻¹) = fun n => (2 ^ n : ℝ≥0)⁻¹ :=
    funext fun n => by simp [BitString]
  rw [heq]
  negligible

/-- Splitting a uniform random oracle on `A ⊕ B` into two independent uniform random oracles on
`A` and `B`. -/
public theorem uniformOracle_sum_split {A B R ε : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [Nonempty R]
    (g : (A ⊕ B → R) → PMF ε) :
    (uniformOracle (A ⊕ B) R).bind g =
      (uniformOracle A R).bind fun fIn =>
        (uniformOracle B R).bind fun fOut => g (Sum.elim fIn fOut) := by
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.sumArrowEquivProdArrow A B R).symm, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

/-- Rewrite the `BF-ROM` distinguishing advantage between two salted `ProbOracleComp` experiments
as an averaged difference over `(salt, key, reindexed oracle)`. -/
public theorem bfrom_salted_adv_eq_reindex {D D' R Salt K Y : Type}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    [Fintype R] [Nonempty R]
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype Y] [Nonempty Y] {P : ℕ}
    (e : D' ≃ D) (O : BitFixingOracle D R P)
    (realLoop : Salt → K → ProbOracleComp (fun _ : D => R) Bool)
    (randLoop : Salt → Y → ProbOracleComp (fun _ : D => R) Bool) :
    (Game.advantage
      (evalAgainstOracle O.toPMF do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let k ← ProbOracleComp.sample ($ᵗ K)
        realLoop a k)
      (evalAgainstOracle O.toPMF do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let y ← ProbOracleComp.sample ($ᵗ Y)
        randLoop a y) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H' : D' → R, ((O.reindex e).toPMF H').toReal *
          (Pr[(realLoop a k).run fun x => pure (H' (e.symm x))] -
            Pr[(PMF.uniformOfFintype Y).bind fun y =>
              ProbComp.eval ((randLoop a y).run fun x => pure (H' (e.symm x)))])| := by
  have heval {Z : Type} [Fintype Z] [Nonempty Z]
      (loop : Salt → Z → ProbOracleComp (fun _ : D => R) Bool) :
      (Game.succProbability (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
          ProbOracleComp.sample ($ᵗ Z) >>= fun z => loop a z)) : ℝ) =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Z : ℝ)⁻¹ * ∑ z : Z,
          ∑ H' : D' → R, ((O.reindex e).toPMF H').toReal *
            Pr[(loop a z).run fun x => pure (H' (e.symm x))] := by
    rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      O.sum_toReal_reindex e]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun H' _ => by
        dsimp only [Function.comp_apply]
        ring))
  rw [Game.coe_advantage, heval realLoop, heval randLoop, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg abs (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
  rw [show (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, ∑ H' : D' → R,
        ((O.reindex e).toPMF H').toReal *
          Pr[(randLoop a y).run fun x => pure (H' (e.symm x))] =
      (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H' : D' → R, ((O.reindex e).toPMF H').toReal *
        Pr[(PMF.uniformOfFintype Y).bind fun y =>
          ProbComp.eval ((randLoop a y).run fun x => pure (H' (e.symm x)))] by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun H' _ => ?_
    rw [Finset.mul_sum, Probability.PMF.bind_apply_toReal,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

/-! ### Adaptive Salted PRF and MAC Loops -/

section AdaptiveLoops

variable {D R Salt K M Tag State : Type}

/-- Shared adaptive `r`-query interaction loop for a PRF distinguisher against a salted keyed
function implemented by the oracle program `f`. -/
@[expose] public noncomputable def saltedPrfLoop (a : Salt)
    (f : M → ProbOracleComp (fun _ : D => R) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : D => R) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        saltedPrfLoop a f B r' (some (st', t))

/-- Shared adaptive `r`-signing-query EUF-CMA interaction loop against a salted keyed function
implemented by the oracle program `f`. -/
@[expose] public noncomputable def saltedMacLoop [DecidableEq M] [DecidableEq Tag] (a : Salt)
    (f : M → ProbOracleComp (fun _ : D => R) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))) :
    ℕ → List M → Option (State × Tag) → ProbOracleComp (fun _ : D => R) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, t) =>
      let t' ← f m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        saltedMacLoop a f B r' (m :: log) (some (st', t))

/-- Standard real `q`-query PRF experiment for a salted keyed oracle evaluator `evalM`. -/
@[expose] public noncomputable def saltedPrfRealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (evalM : Salt → K → M → ProbOracleComp (fun _ : D => R) Tag) (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : D => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedPrfLoop a (evalM a k) B q none

/-- Standard ideal `q`-query PRF experiment sampling a uniform random function `rf : M → Tag`. -/
@[expose] public noncomputable def saltedPrfRandExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : D => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rf ← ProbOracleComp.sample ($ᵗ (M → Tag))
  saltedPrfLoop a (fun m => pure (rf m)) B q none

/-- Standard adaptive `q`-signing-query EUF-CMA experiment for a salted keyed oracle evaluator
`evalM`. -/
@[expose] public noncomputable def saltedMacExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq M] [DecidableEq Tag]
    (evalM : Salt → K → M → ProbOracleComp (fun _ : D => R) Tag) (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))) :
    ProbOracleComp (fun _ : D => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedMacLoop a (evalM a k) B q [] none

/-- `saltedPrfLoop` lifts a per-round `T`-query adversary and `cf`-query function evaluator to
`(r + 1) * T + r * cf` oracle queries. -/
public theorem isQueryBounded_saltedPrfLoop {T cf : ℕ} (a : Salt)
    {f : M → ProbOracleComp (fun _ : D => R) Tag} (hf : ∀ m, (f m).IsQueryBounded cf)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (saltedPrfLoop a f B r st).IsQueryBounded ((r + 1) * T + r * cf)
  | 0, st => by
    unfold saltedPrfLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold saltedPrfLoop
    refine ((hB (a, st)).bind (m := cf + ((r' + 1) * T + r' * cf)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (hf p.1).bind fun t => isQueryBounded_saltedPrfLoop a hf hB r' (some (p.2, t))

/-- `saltedMacLoop` lifts a per-round `T`-query adversary and `cf`-query function evaluator to
`(r + 1) * (T + cf)` oracle queries. -/
public theorem isQueryBounded_saltedMacLoop [DecidableEq M] [DecidableEq Tag] {T cf : ℕ} (a : Salt)
    {f : M → ProbOracleComp (fun _ : D => R) Tag} (hf : ∀ m, (f m).IsQueryBounded cf)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedMacLoop a f B r log st).IsQueryBounded ((r + 1) * (T + cf))
  | 0, log, st => by
    unfold saltedMacLoop
    refine ((hB (a, st)).bind (m := cf) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure false cf
    | inr p => exact (hf p.1).bind fun _ => .pure _ 0
  | r' + 1, log, st => by
    unfold saltedMacLoop
    refine ((hB (a, st)).bind (m := cf + (r' + 1) * (T + cf)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr p => exact ((hf p.1).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      exact (hf p.1).bind fun t =>
        isQueryBounded_saltedMacLoop a hf hB r' (p.1 :: log) (some (p.2, t))

/-- Compile an adaptive PRF distinguisher `B` with fixed oracle `H₀` and salt `a` into a direct
`M → Tag` oracle program. -/
@[expose] public noncomputable def compilePrfLoop (H₀ : D → R) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : M => Tag) Bool
  | r, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H₀ x)) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query m
        compilePrfLoop H₀ a B r' (some (st', t))

/-- `compilePrfLoop` makes at most `r` queries and matches `saltedPrfLoop` against every fixed
function `g : M → Tag`. -/
public theorem compilePrfLoop_spec (H₀ : D → R) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (compilePrfLoop H₀ a B r st).IsQueryBounded r ∧
      ∀ g : M → Tag,
        ProbComp.eval ((saltedPrfLoop a (fun m => pure (g m)) B r st).run fun x => pure (H₀ x)) =
          ProbComp.eval ((compilePrfLoop H₀ a B r st).run fun m => pure (g m))
  | r, st => by
    unfold saltedPrfLoop compilePrfLoop
    refine ⟨((IsQueryBounded.sample _).bind (m := r) fun resp => ?_).mono (by simp), fun g => ?_⟩
    · match resp, r with
      | .inr b, _ => exact .pure b _
      | .inl _, 0 => exact .pure false 0
      | .inl p, r' + 1 =>
        exact ((IsQueryBounded.query p.1).bind (m := r') fun t =>
          (compilePrfLoop_spec H₀ a B r' (some (p.2, t))).1).mono (Nat.add_comm 1 r').le
    · simp only [run_bind, run_sample, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by
        match resp, r with
        | .inr _, _ | .inl _, 0 => rfl
        | .inl p, r' + 1 =>
          simpa using (compilePrfLoop_spec H₀ a B r' (some (p.2, g p.1))).2 g)

end AdaptiveLoops

/-! ### Generic `BF-ROM` PRF-to-MAC Reduction -/

section PrfToMac

variable {D R Salt K M Tag State : Type}

private abbrev MacPrfState (M Tag State : Type) : Type :=
  (ℕ × List M × State) ⊕ (List M × M × Tag)

private noncomputable def macToPrfAdv [DecidableEq M] [DecidableEq Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))) :
    Salt × Option (MacPrfState M Tag State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × MacPrfState M Tag State) ⊕ Bool)
  | (_, some (Sum.inr (log, m, t), t')) => pure (Sum.inr (decide (m ∉ log ∧ t' = t)))
  | (a, none) => do
    match ← B (a, none) with
    | Sum.inr (m, t) => return Sum.inl (m, Sum.inr ([], m, t))
    | Sum.inl (m, st') =>
      match q with
      | 0 => return Sum.inr false
      | q' + 1 => return Sum.inl (m, Sum.inl (q', [m], st'))
  | (a, some (Sum.inl (r, log, st), t0)) => do
    match ← B (a, some (st, t0)) with
    | Sum.inr (m, t) => return Sum.inl (m, Sum.inr (log, m, t))
    | Sum.inl (m, st') =>
      match r with
      | 0 => return Sum.inr false
      | r' + 1 => return Sum.inl (m, Sum.inl (r', m :: log, st'))

private theorem isQueryBounded_macToPrfAdv [DecidableEq M] [DecidableEq Tag] {T : ℕ} (q : ℕ)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (macToPrfAdv q B c).IsQueryBounded T := by
  rintro ⟨a, _ | ⟨⟨r, log, st⟩ | ⟨log, m, t⟩, t0⟩⟩
  · refine ((hB (a, none)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases q <;> exact .pure _ 0
  · refine ((hB (a, some (st, t0))).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases r <;> exact .pure _ 0
  · exact .pure _ T

private theorem saltedPrfLoop_macToPrfAdv_aux [DecidableEq M] [DecidableEq Tag] (q : ℕ) (a : Salt)
    (f : M → ProbOracleComp (fun _ : D => R) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : State) (t0 : Tag),
      saltedPrfLoop a f (macToPrfAdv q B) (r + 1) (some (Sum.inl (r, log, st), t0)) =
        saltedMacLoop a f B r log (some (st, t0))
  | r, log, st, t0 => by
    unfold saltedPrfLoop macToPrfAdv saltedMacLoop
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [saltedPrfLoop]
      simp
    | inl p =>
      cases r with
      | zero => simp
      | succ r' =>
        simp only [pure_bind]
        exact congrArg (f p.1 >>= ·) (funext fun t =>
          saltedPrfLoop_macToPrfAdv_aux q a f B r' (p.1 :: log) p.2 t)

private theorem saltedPrfLoop_macToPrfAdv_init [DecidableEq M] [DecidableEq Tag] (q : ℕ) (a : Salt)
    (f : M → ProbOracleComp (fun _ : D => R) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))) :
    saltedPrfLoop a f (macToPrfAdv q B) (q + 1) none = saltedMacLoop a f B q [] none := by
  unfold saltedPrfLoop macToPrfAdv saltedMacLoop
  simp only [bind_assoc]
  refine congrArg (B (a, none) >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr p =>
    simp only [pure_bind]
    refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
    rw [saltedPrfLoop]
    simp
  | inl p =>
    cases q with
    | zero => simp
    | succ q' =>
      simp only [pure_bind]
      exact congrArg (f p.1 >>= ·) (funext fun t =>
        saltedPrfLoop_macToPrfAdv_aux (q' + 1) a f B q' [p.1] p.2 t)

private theorem eval_saltedMacLoop_rf_eq_blind [DecidableEq M] [DecidableEq Tag]
    (H₀ : D → R) (a : Salt) (rf : M → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      ProbComp.eval ((saltedMacLoop a (fun m => pure (rf m)) B r log st).run fun x => pure (H₀ x)) =
        ProbComp.eval ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x)) r log st).run
          fun m => pure (rf m))
  | r, log, st => by
    unfold saltedMacLoop blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    match resp, r with
    | .inr _, _ | .inl _, 0 => simp [run_query, run_pure]
    | .inl p, r' + 1 =>
      simp only [pure_bind]
      exact eval_saltedMacLoop_rf_eq_blind H₀ a rf B r' (p.1 :: log) (some (p.2, rf p.1))

/-- **Generic `BF-ROM` PRF-to-MAC Reduction.** Any `(P, T)`-`BF-ROM` `(q + 1)`-query PRF bound
`bound` for a salted keyed evaluator `evalM` implies a `(P, T)`-`BF-ROM` `q`-signing-query
EUF-CMA forgery bound `bound + 1 / |Tag|`. -/
public theorem bfrom_mac_of_prf_le
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {P q T : ℕ} {bound : ℝ}
    (O : BitFixingOracle D R P)
    (evalM : Salt → K → M → ProbOracleComp (fun _ : D => R) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : D => R) ((M × State) ⊕ (M × Tag)))
    (hB : ∀ c, (B c).IsQueryBounded T)
    (hprf : ∀ {State' : Type}
        (B' : Salt × Option (State' × Tag) →
          ProbOracleComp (fun _ : D => R) ((M × State') ⊕ Bool)),
      (∀ c, (B' c).IsQueryBounded T) →
      (Game.advantage (bfromGame O (saltedPrfRealExperiment evalM (q + 1)) B')
        (bfromGame O (saltedPrfRandExperiment (q + 1)) B') : ℝ) ≤ bound) :
    (Game.succProbability (bfromGame O (saltedMacExperiment evalM q) B) : ℝ) ≤
      bound + 1 / (Fintype.card Tag : ℝ) := by
  have hreal_eq : bfromGame O (saltedMacExperiment evalM q) B =
      bfromGame O (saltedPrfRealExperiment evalM (q + 1)) (macToPrfAdv q B) := by
    simp only [bfromGame, evalAgainstOracle, saltedMacExperiment, saltedPrfRealExperiment,
      saltedPrfLoop_macToPrfAdv_init]
  have hrand_le : (Game.succProbability
      (bfromGame O (saltedPrfRandExperiment (q + 1)) (macToPrfAdv q B)) : ℝ) ≤
      1 / (Fintype.card Tag : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine Probability.PMF.sum_mul_le O.toPMF _ (1 / (Fintype.card Tag : ℝ)) fun H₀ => ?_
    simp only [saltedPrfRandExperiment, saltedPrfLoop_macToPrfAdv_init, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ => 1 / (Fintype.card Tag : ℝ)) fun a _ => ?_)
        (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)).trans_eq ?_
    · simp_rw [eval_saltedMacLoop_rf_eq_blind H₀ a _ B q [] none]
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, List.toFinset_nil,
        Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le (fun s => (B (a, s)).run fun x => pure (H₀ x)) q [] none
          (fun _ => Classical.choice ‹Nonempty Tag›)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)), one_mul]
  have hprf' := hprf (macToPrfAdv q B) (isQueryBounded_macToPrfAdv q hB)
  rw [Game.coe_advantage] at hprf'
  rw [hreal_eq]
  linarith [(le_abs_self _).trans hprf', hrand_le]

end PrfToMac

/-! ### Concrete and Asymptotic Algebraic Helpers -/

section BoundsAndSeparation

/-- Factor-2 specialization of an exponential `AI-ROM` search bound under
`(S + slack) * Texp ≤ P`, handling arbitrary `slack : ℝ` (including `P = 0` when `slack ≤ 0`). -/
public theorem airom_search_le_two_of_le {S P Texp : ℕ} {adv base slack : ℝ}
    (hadv : adv ≤ 1) (hbase : 0 ≤ base) (hT : 0 < Texp)
    (hregime : ((S : ℝ) + slack) * (Texp : ℝ) ≤ (P : ℝ))
    (hbd : 1 ≤ P → 0 < slack →
      adv ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (Texp : ℝ) / (P : ℝ)) * base +
        (2 : ℝ) ^ (-slack)) :
    adv ≤ 2 * base + (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hP_pos : (0 : ℝ) < (P : ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast hT)) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le : Real.exp (Real.log 2 * ((S : ℝ) + slack) * (Texp : ℝ) / (P : ℝ)) ≤ 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (Texp : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (hbd hP hslack).trans (add_le_add (mul_le_mul_of_nonneg_right hexp_le hbase) le_rfl)
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith

/-- One-step asymptotic reduction from a balanced square-root `AI-ROM` PRF bound with general
query budget `Texp` and collision denominator `Tcard`. -/
public theorem airom_prf_asymp_step {S q T Texp Scard Kcard Tcard n : ℕ} {adv : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hT : 2 ^ n ≤ Tcard)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) / (Tcard : ℝ) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (Texp : ℝ)) +
      ((1 + (q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hS_pos)
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (Texp : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_one]
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht2 : (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  have hch : q.choose 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : (q.choose 2 : ℝ) / (Tcard : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hT))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n =
      ((1 + (q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n by
    push_cast
    ring]

/-- One-step asymptotic reduction from a factor-2 `AI-ROM` EUF-CMA bound at
`P = (S + n + 1) * Texp`. -/
public theorem airom_mac_negl_step {S q T Texp Scard Kcard Tcard n : ℕ} {adv : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hT : 2 ^ n ≤ Tcard)
    (hb : adv ≤ 2 * ((((S + (n + 1)) * Texp : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
          (((q + 2) * T : ℕ) : ℝ) / (Kcard : ℝ) +
          ((q + 1).choose 2 : ℝ) / (Tcard : ℝ) + 1 / (Tcard : ℝ)) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ (2 * Texp : ℕ) * ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) +
      (2 * (Texp * (n + 1) + (q + 2) * T + (q + 1) * (q + 1) + 1) : ℕ) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hS_pos)
  have ht1 : (((S + (n + 1)) * Texp : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) ≤
      (Texp : ℝ) * ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) +
        (Texp : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [show (((S + (n + 1)) * Texp : ℕ) : ℝ) = (Texp : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      push_cast
      ring, mul_div_assoc, add_div, mul_add, mul_div_assoc]
    gcongr
  have ht2 : (((q + 2) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤ (((q + 2) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  have hch : (q + 1).choose 2 ≤ (q + 1) * (q + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : ((q + 1).choose 2 : ℝ) / (Tcard : ℝ) ≤
      (((q + 1) * (q + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hT))
  have ht4 : 1 / (Tcard : ℝ) ≤ 1 / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hT
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  push_cast at hb ht1 ht2 ht3 ⊢
  linarith [ht1, ht2, ht3, ht4, show (2 : ℝ) * ((Texp : ℝ) * ((n : ℝ) + 1) +
      ((q : ℝ) + 2) * (T : ℝ) + ((q : ℝ) + 1) * ((q : ℝ) + 1) + 1) / (2 : ℝ) ^ n =
      2 * ((Texp : ℝ) * ((n : ℝ) + 1) / (2 : ℝ) ^ n + ((q : ℝ) + 2) * (T : ℝ) / (2 : ℝ) ^ n +
        ((q : ℝ) + 1) * ((q : ℝ) + 1) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) by ring]

/-- Expected image size of `k ↦ eval H k` when `H` decomposes via
`e : Rest × (K × Mid → Tag) ≃ (D → R)` with `eval (e (rest, fOut)) k = fOut (k, inner rest k)`,
delegating the inner sum directly to `SaltedSlice.expected_image_card_uniformOracle`. -/
public theorem expected_image_card_of_equiv_prod {D Rest K Mid Tag R : Type}
    [Fintype D] [DecidableEq D] [Finite Rest] [Nonempty Rest]
    [Fintype K] [Finite Mid] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [Fintype R] [Nonempty R]
    (e : Rest × (K × Mid → Tag) ≃ (D → R))
    (eval : (D → R) → K → Tag) (inner : Rest → K → Mid)
    (heval : ∀ rest fOut k, eval (e (rest, fOut)) k = fOut (k, inner rest k)) :
    ∑ H : D → R, (uniformOracle D R H).toReal *
        ((Finset.univ.image fun k : K => eval H k).card : ℝ) =
      (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) := by
  classical
  let _ : Fintype Rest := Fintype.ofFinite Rest
  let _ : Fintype Mid := Fintype.ofFinite Mid
  have hinner (rest : Rest) :
      ∑ fOut : K × Mid → Tag, (uniformOracle (K × Mid) Tag fOut).toReal *
          ((Finset.univ.image fun k : K => eval (e (rest, fOut)) k).card : ℝ) =
        (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) := by
    let emb : K ↪ K × Mid := ⟨fun k => (k, inner rest k), fun _ _ h => (Prod.mk.inj h).1⟩
    exact (Finset.sum_congr rfl fun fOut _ => by
      simp only [heval]
      rfl).trans (expected_image_card_uniformOracle (R := Tag) emb)
  calc ∑ H : D → R, (uniformOracle D R H).toReal *
          ((Finset.univ.image fun k : K => eval H k).card : ℝ)
      = ∑ p : Rest × (K × Mid → Tag), (uniformOracle D R (e p)).toReal *
          ((Finset.univ.image fun k : K => eval (e p) k).card : ℝ) :=
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ rest : Rest, (Fintype.card Rest : ℝ)⁻¹ *
          ∑ fOut : K × Mid → Tag, (uniformOracle (K × Mid) Tag fOut).toReal *
            ((Finset.univ.image fun k : K => eval (e (rest, fOut)) k).card : ℝ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rest _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun fOut _ => ?_
        simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, ← mul_assoc]
        congr 1
        rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_inv]
    _ = (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) := by
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end BoundsAndSeparation

end AdaptivePRF

end Cslib.Crypto.AIROM
