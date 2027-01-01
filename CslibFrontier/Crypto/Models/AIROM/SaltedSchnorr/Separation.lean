/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Forking
import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unsalted vs. Salted Separation and Non-Vacuity Witnesses for Salted Schnorr

Without a public salt (`Salt = Unit`), an offline preprocessing adversary with `S` bits of advice
satisfying `|G -> ZMod p| <= 2 ^ S` can precompute, for every `pk : G` in the span of `g`, a valid
forged response `H ((), pk, 0, m0) * sk` (with `sk * g = pk`) on a fixed message `m0`. Online,
`unsaltedSchnorrForgeAdversary` performs only a table lookup and forges with exact probability `1`
using zero random-oracle queries (`T = 0`) and zero signing queries.

In contrast, at `p = 257`, `G = ZMod 257`, `g = 1`, `M = Bool`, `S = 2313`, `q = 1`, and `T = 0`,
every `(2313, 0)`-`AI-ROM` adversary against salted Schnorr with `Salt = BitString 12` has forgery
probability strictly below `1 / 4` (`salted_vs_unsalted_schnorr_separation`), even though online
computation is unbounded.

This module also defines the genuine 1-query online adversary `echoSchnorrOnline` (which queries
`ch := H (a, pk, 0, m0)` and outputs `.forge m0 (0, ch)`), proves its exact forking-experiment
success probability `(p - 1) / p ^ 2` (strictly positive and at most `1 / p`), and records closed
non-vacuity examples covering `T = 1` (`BF-ROM` with nonempty `O.fixed`, `AI-ROM` with
`P = 32 < 257`, `S = 0` pure-ROM, and asymptotic), the boundary `P = 0, q = 0, T = 0, Salt = Unit`,
and the large-advice `S n = 2 ^ n, T n = 0` asymptotic regime.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSchnorr.unsaltedSchnorrForgeAdversary`: zero-RO-query preprocessing
  forger against unsalted (`Salt = Unit`) Schnorr signatures.
* `Cslib.Crypto.AIROM.SaltedSchnorr.echoSchnorrOnline`: genuine 1-query online adversary returning
  `(0, H (a, pk, 0, m0))` on `m0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_unsaltedSchnorrForgeAdversary`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.succProbability_unsaltedSchnorrForgeAdversary_eq_one`: exact
  probability-`1` unsalted forgery with `0` online oracle queries.
* `Cslib.Crypto.AIROM.SaltedSchnorr.salted_vs_unsalted_schnorr_separation`: concrete separation
  witness (`= 1`, hence `>= 1 / 2`, unsalted vs. `< 1 / 4` with `Salt = BitString 12`).
* `Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_echoSchnorrOnline`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.succProbability_saltedSchnorrForkDLogExperiment_echo_eq`: exact
  `((p - 1 : Nat) : Real) / (p : Real) ^ 2` forking probability for the 1-query witness.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal NNReal Probability

/-! ### Unsalted (`Salt = Unit`) Preprocessing Attack and Concrete Separation -/

private noncomputable def unsaltedSchnorrEmb {G : Type} {p S : ℕ}
    [Fintype G] [DecidableEq G] [NeZero p]
    (hS : Fintype.card (G → ZMod p) ≤ 2 ^ S) : (G → ZMod p) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) Schnorr signatures.
Whenever `|G -> ZMod p| <= 2 ^ S`, `preprocess` (computationally unbounded) stores for each `pk : G`
in the span of `g` the response `H ((), pk, 0, m0) * sk` for a chosen `sk` with `sk * g = pk`;
`online` looks up `c.pk` and outputs `.forge m0 (0, z)` with zero oracle or signing queries. -/
public noncomputable def unsaltedSchnorrForgeAdversary {G M State : Type} {p S : ℕ}
    [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [NeZero p]
    (g : G) (m₀ : M) (hS : Fintype.card (G → ZMod p) ≤ 2 ^ S) :
    SchnorrAdversary Unit G M State p S where
  preprocess H :=
    open scoped Classical in
    unsaltedSchnorrEmb hS fun pk =>
      if h : ∃ sk : ZMod p, sk • g = pk then H ((), pk, 0, m₀) * h.choose else 0
  online σ c := pure (.forge m₀ ⟨0, Function.invFun (unsaltedSchnorrEmb hS) σ c.pk⟩)

/-- `unsaltedSchnorrForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedSchnorrForgeAdversary {G M State : Type} {p S : ℕ}
    [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [NeZero p]
    (g : G) (m₀ : M) (hS : Fintype.card (G → ZMod p) ≤ 2 ^ S) :
    (unsaltedSchnorrForgeAdversary (State := State) g m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted `EUF-CMA` forgery break.** Without salt (`Salt = Unit`), whenever
`|G -> ZMod p| <= 2 ^ S`, `unsaltedSchnorrForgeAdversary` wins `saltedSchnorrGame` with exact
probability `1` using zero online random-oracle queries and zero signing queries. -/
public theorem succProbability_unsaltedSchnorrForgeAdversary_eq_one {G M State : Type} {p S : ℕ}
    [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero p]
    (g : G) (q : ℕ) (m₀ : M) (hS : Fintype.card (G → ZMod p) ≤ 2 ^ S) :
    Game.succProbability (saltedSchnorrGame (Salt := Unit) p g q
      (unsaltedSchnorrForgeAdversary (State := State) g m₀ hS)) = 1 := by
  have hgame : saltedSchnorrGame (Salt := Unit) p g q
      (unsaltedSchnorrForgeAdversary (State := State) g m₀ hS) = PMF.pure true := by
    unfold saltedSchnorrGame airomGame saltedSchnorrExperiment unsaltedSchnorrForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedSchnorrLoop]
    simp only [run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (unsaltedSchnorrEmb hS).injective]
    have hex : ∃ s : ZMod p, s • g = sk • g := ⟨sk, rfl⟩
    simp only [hex, ↓reduceDIte, List.not_mem_nil, not_false_eq_true, true_and, zero_add, mul_smul,
      hex.choose_spec, decide_true]
  simp [hgame, Game.succProbability]

private theorem prime_257 : Nat.Prime 257 := by norm_num

/-- **Unsalted vs. salted Schnorr separation witness.** At `p = 257`, `G = ZMod 257`, `g = 1`,
`M = Bool`, `S = 2313`, `q = 1`, and `T = 0` online random-oracle queries: unsalted (`Salt = Unit`)
Schnorr is forged with exact probability `1` (in particular `>= 1 / 2`) by
`unsaltedSchnorrForgeAdversary`, whereas every `(2313, 0)`-`AI-ROM` adversary against salted Schnorr
with `Salt = BitString 12` has forgery probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_schnorr_separation :
    (∃ (hS : Fintype.card (ZMod 257 → ZMod 257) ≤ 2 ^ 2313),
      (unsaltedSchnorrForgeAdversary (M := Bool) (State := Unit) (1 : ZMod 257) true
        hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedSchnorrGame (Salt := Unit) 257 (1 : ZMod 257) 1
        (unsaltedSchnorrForgeAdversary (M := Bool) (State := Unit) (1 : ZMod 257) true hS)) = 1) ∧
    (∀ {State : Type}
      (A : SchnorrAdversary (BitString 12) (ZMod 257) Bool State 257 2313),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedSchnorrGame 257 (1 : ZMod 257) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 257) := ⟨prime_257⟩
  constructor
  · have hS : Fintype.card (ZMod 257 → ZMod 257) ≤ 2 ^ 2313 := by
      have hcard : Fintype.card (ZMod 257 → ZMod 257) = 257 ^ 257 := by
        rw [Fintype.card_fun, ZMod.card]
      have hpow : ∀ k : ℕ, 257 ^ k ≤ 2 ^ (9 * k) := fun k => by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by norm_num : 257 ≤ 2 ^ 9) k
      have h2313 : (2 : ℕ) ^ (9 * 257) = 2 ^ 2313 := congrArg (2 ^ ·) (by norm_num)
      exact hcard.le.trans ((hpow 257).trans_eq h2313)
    exact ⟨hS, isQueryBounded_unsaltedSchnorrForgeAdversary (1 : ZMod 257) true hS,
      succProbability_unsaltedSchnorrForgeAdversary_eq_one (1 : ZMod 257) 1 true hS⟩
  · intro State A hA
    have hg : (1 : ZMod 257) ≠ 0 := one_ne_zero
    have h := airom_saltedSchnorr_le_two_of_forkDLog_le (q := 1) (T := 0) (P := 4636)
      (slack := 5) (eps_fork := 1 / 257) hg A hA (by norm_num) (by norm_num) fun O σ =>
        succProbability_saltedSchnorrForkDLogExperiment_zero_queries_le hg O (A.online σ)
          (hA.online_bounded σ)
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hsq : Real.sqrt ((((1 + 1) * 0 + 1 : ℕ) : ℝ) * (1 / 257 : ℝ)) ≤ 1 / 16 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hSalt, h2pow] at h
    linarith

/-! ### Genuine 1-Query Witness (`echoSchnorrOnline`) -/

/-- Genuine 1-query online adversary that queries `ch := H (c.salt, c.pk, 0, m0)` and outputs the
candidate forgery `(m0, (0, ch))`. -/
@[expose] public def echoSchnorrOnline {Salt G M State : Type} {p : ℕ} [Zero G] (m₀ : M) :
    SchnorrOnline Salt G M State p :=
  fun c => do
    let ch ← ProbOracleComp.query (c.salt, c.pk, 0, m₀)
    return .forge m₀ ⟨0, ch⟩

/-- `echoSchnorrOnline m0` makes at most `1` random-oracle query per round. -/
@[simp] public theorem isQueryBounded_echoSchnorrOnline {Salt G M State : Type} {p : ℕ} [Zero G]
    (m₀ : M) (c : SchnorrChallenge Salt G State p) :
    (echoSchnorrOnline m₀ c).IsQueryBounded 1 :=
  (IsQueryBounded.query (c.salt, c.pk, 0, m₀)).bind fun _ => .pure _ 0

private theorem echo_fork_iff {G : Type} {p : ℕ} [AddCommGroup G] [Fact p.Prime]
    [Module (ZMod p) G] {g : G} (hg : g ≠ 0) (sk c₁ c₂ : ZMod p) :
    (c₁ • g = c₁ • (sk • g) ∧ c₂ • g = c₂ • (sk • g) ∧ c₁ ≠ c₂) ↔
      (sk = 1 ∧ c₁ ≠ c₂) := by
  have heq : ∀ c : ZMod p, c • g = c • (sk • g) ↔ c = 0 ∨ sk = 1 := fun c => by
    rw [← mul_smul, (smul_left_injective (ZMod p) hg).eq_iff, ← sub_eq_zero,
      show c - c * sk = c * (1 - sk) by ring, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ZMod p))]
  rw [heq c₁, heq c₂]
  constructor
  · rintro ⟨rfl | hsk, rfl | hsk, hne⟩
    · exact (hne rfl).elim
    · exact ⟨hsk, hne⟩
    · exact ⟨hsk, hne⟩
    · exact ⟨hsk, hne⟩
  · rintro ⟨hsk, hne⟩
    exact ⟨Or.inr hsk, Or.inr hsk, hne⟩

private theorem echo_forkingAlgorithm_eq {Salt G M State : Type} {p : ℕ}
    [AddCommGroup G] [Module (ZMod p) G] [NeZero p]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    (g : G) (q T : ℕ) (m₀ : M) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (a : Salt) (pk : G)
    (ω : (sliceForger a pk H₀ q (echoSchnorrOnline (State := State) m₀)).Coins)
    (trs : List (G × ZMod p × ZMod p)) (h : Fin ((q + 1) * T + 1) → ZMod p) :
    OracleComp.forkingAlgorithm (0 : ZMod p) ((q + 1) * T + 1)
        (FiatShamir.forkingProgram (sliceHashPoint M G)
          (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g)
          (sliceForger a pk H₀ q (echoSchnorrOnline (State := State) m₀)))
        (pk, ω, trs) h =
      (if h 0 • g = h 0 • pk then some 0 else none,
        ((if h 0 • g = h 0 • pk then some 0 else none,
          ⟨decide (h 0 • g = h 0 • pk), m₀, 0, h 0, h 0⟩), [(0, m₀)])) := by
  let Q := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)
  have hgen : ∀ (p₀ : ProbOracleComp Q (M × (G × ZMod p))) (u : p₀.Coins),
      p₀ = (ProbOracleComp.query (spec := Q) (Sum.inr (a, pk, (0 : G), m₀)) >>= fun ch =>
        pure (m₀, ((0 : G), ch))) →
      OracleComp.substitute (routeSlice a pk H₀) (p₀.fixCoins u) =
        ((fun ch => (m₀, ((0 : G), ch))) <$> OracleComp.query (Sum.inr ((0 : G), m₀))) := by
    rintro _ u rfl
    have h0 := OracleComp.substitute_bind (routeSlice a pk H₀)
      (OracleComp.query (spec := Q) (Sum.inr (a, pk, (0 : G), m₀)))
      (fun ch => pure (m₀, ((0 : G), ch)))
    rw [OracleComp.substitute_query] at h0
    refine h0.trans ?_
    change (routeSlice a pk H₀ (Sum.inr (a, pk, (0 : G), m₀)) >>= fun ch =>
      OracleComp.substitute (routeSlice a pk H₀) (pure (m₀, ((0 : G), ch)))) = _
    simp only [routeSlice, and_self, ↓reduceIte, OracleComp.substitute_pure, bind_pure_comp]
  have hdet := hgen (toForgerLoop a pk (echoSchnorrOnline (State := State) m₀) q none) ω <| by
    rw [toForgerLoop, echoSchnorrOnline]
    simp only [simulate_bind, simulate_query, simulate_pure, bind_assoc, pure_bind]
    rfl
  have hv : (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g).verify pk 0 (h 0) (h 0) =
      decide (h 0 • g = h 0 • pk) :=
    Bool.eq_iff_iff.mpr <| by
      simpa [SigmaProtocol.Accepts, zero_add] using
        SigmaProtocol.schnorr_accepts_iff (ι := Function.Embedding.refl (ZMod p))
          (g := g) (u := pk) (t := (0 : G)) (c := h 0) (z := h 0)
  have hq : OracleComp.runWithAnswers (0 : ZMod p)
      (OracleComp.query (spec := fun _ : G × M => ZMod p) ((0 : G), m₀)) (List.ofFn h) =
      (h 0, [((0 : G), m₀)]) := by
    rw [List.ofFn_succ]
    rfl
  dsimp only [OracleComp.forkingAlgorithm, OracleComp.forkNamedPosition,
    OracleComp.runWithAnswersOutput, FiatShamir.forkingProgram, ForkingReduction.program,
    sliceForger]
  rw [hdet, OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
  simp only [ForkingReduction.handler, StateT.run, List.lookup, OracleComp.runWithAnswers_bind,
    OracleComp.runWithAnswers_map, hq, ForkingReduction.finish, FiatShamir.check, sliceHashPoint,
    Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk, beq_self_eq_true,
    ForkingReduction.verdict, hv, List.contains_nil, Bool.not_false, Bool.and_true,
    OracleComp.runWithAnswers_pure, List.append_nil, decide_eq_true_eq, List.length_singleton]
  by_cases hc : h 0 • g = h 0 • pk <;> simp [hc, OracleComp.validIndex]

private theorem prob_uniform_ne {p k : ℕ} [NeZero p] (c : ZMod p) :
    ((PMF.uniformOfFintype (Fin (k + 1) → ZMod p)).bind fun h' =>
      PMF.pure (decide (c ≠ h' 0))) true = ((p - 1 : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) := by
  have heval : (PMF.uniformOfFintype (Fin (k + 1) → ZMod p)).map (fun h' => h' 0) =
      PMF.uniformOfFintype (ZMod p) := by
    rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval]
  have hrew : ((PMF.uniformOfFintype (Fin (k + 1) → ZMod p)).bind fun h' =>
      PMF.pure (decide (c ≠ h' 0))) =
      (PMF.uniformOfFintype (ZMod p)).bind fun x => PMF.pure (decide (c ≠ x)) := by
    rw [← heval, PMF.bind_map]
    rfl
  rw [hrew, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard : (Finset.univ.filter fun x : ZMod p => c ≠ x).card = p - 1 := by
    rw [show Finset.univ.filter (fun x : ZMod p => c ≠ x) = Finset.univ.erase c by
      ext x
      simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      ZMod.card]
  rw [hcard]

private def checkExtracted {G : Type} {p : ℕ} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (g : G) (sk : ZMod p) : Option (ZMod p) → Bool
  | none => false
  | some sk' => decide (sk' • g = sk • g)

private theorem echo_onTapes_check {Salt G M State : Type} {p : ℕ}
    [AddCommGroup G] [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    {g : G} (hg : g ≠ 0) (q T : ℕ) (m₀ : M) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (a : Salt) (sk : ZMod p)
    (ω : (sliceForger a (sk • g) H₀ q (echoSchnorrOnline (State := State) m₀)).Coins)
    (trs : List (G × ZMod p × ZMod p)) (h h' : Fin ((q + 1) * T + 1) → ZMod p) :
    checkExtracted g sk (extractForkResult (Forking.onTapes
      (OracleComp.forkingAlgorithm (0 : ZMod p) ((q + 1) * T + 1)
        (FiatShamir.forkingProgram (sliceHashPoint M G)
          (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g)
          (sliceForger a (sk • g) H₀ q (echoSchnorrOnline (State := State) m₀))))
      (sk • g, ω, trs) h h')) = decide (sk = 1 ∧ h 0 ≠ h' 0) := by
  simp only [Forking.onTapes, echo_forkingAlgorithm_eq, Forking.splice]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  by_cases hsk : sk = 1
  · subst hsk
    by_cases hne : h 0 ≠ h' 0
    · simp [hne, extractForkResult, checkExtracted, div_self (sub_ne_zero.mpr hne)]
    · simp [hne, extractForkResult, checkExtracted]
  · have hnot := (echo_fork_iff hg sk (h 0) (h' 0)).not.mpr fun ⟨h1, _⟩ => hsk h1
    by_cases h1 : h 0 • g = h 0 • (sk • g)
    · by_cases h2 : h' 0 • g = h' 0 • (sk • g)
      · have heq : h 0 = h' 0 := by_contradiction fun hc => hnot ⟨h1, h2, hc⟩
        simp [hsk, h2, heq, extractForkResult, checkExtracted]
      · simp [hsk, h1, h2, extractForkResult, checkExtracted]
    · simp [hsk, h1, extractForkResult, checkExtracted]

private theorem echo_extractor_accept_eq {Salt G M State : Type} {p : ℕ}
    [AddCommGroup G] [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    {g : G} (hg : g ≠ 0) (q T : ℕ) (m₀ : M) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (a : Salt) (sk : ZMod p) :
    ((ProbComp.eval ((schnorrForkExtractor g q T (echoSchnorrOnline (State := State) m₀)
        a (sk • g)).run fun d => pure (H₀ d))).bind fun res =>
      PMF.pure (checkExtracted g sk res)) true =
      if sk = 1 then ((p - 1 : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) else 0 := by
  rw [eval_run_schnorrForkExtractor_eq_fork]
  simp only [Forking.fork, FiatShamir.coins, pmf_norm]
  simp_rw [echo_onTapes_check hg]
  simp only [PMF.bind_const]
  by_cases hsk : sk = 1
  · subst hsk
    rw [PMF.bind_apply]
    simp only [true_and, prob_uniform_ne, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ↓reduceIte]
  · simp [hsk]

/-- **Exact forking probability of `echoSchnorrOnline`.** For every prime `p`, nonzero generator
`g : G`, `P`-bit-fixing oracle `O`, signing budget `q`, and query parameter `T`,
`saltedSchnorrForkDLogExperiment` on `echoSchnorrOnline m0` succeeds with exact probability
`(p - 1) / p ^ 2` (strictly positive and at most `1 / p`). -/
public theorem succProbability_saltedSchnorrForkDLogExperiment_echo_eq
    {Salt G M State : Type} [AddCommGroup G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    {p P q T : ℕ} [Fact p.Prime] [Module (ZMod p) G] {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P) (m₀ : M) :
    (Game.succProbability (bfromGame O (saltedSchnorrForkDLogExperiment p g q T)
      (echoSchnorrOnline (State := State) m₀)) : ℝ) =
      ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
  have hsk_avg : ∀ (H₀ : SchnorrDomain Salt G M → ZMod p) (a : Salt),
      ((PMF.uniformOfFintype (ZMod p)).bind fun sk =>
        (ProbComp.eval ((schnorrForkExtractor g q T (echoSchnorrOnline (State := State) m₀)
          a (sk • g)).run fun d => pure (H₀ d))).bind fun res =>
          PMF.pure (checkExtracted g sk res)) true =
      (p : ℝ≥0∞)⁻¹ * (((p - 1 : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞)) := fun H₀ a => by
    rw [PMF.bind_apply, tsum_eq_single (1 : ZMod p)]
    · rw [echo_extractor_accept_eq hg, ite_eq_left rfl, PMF.uniformOfFintype_apply, ZMod.card]
    · intro sk hsk
      rw [echo_extractor_accept_eq hg, ite_eq_right hsk, mul_zero]
  have henn : bfromGame O (saltedSchnorrForkDLogExperiment p g q T)
      (echoSchnorrOnline (State := State) m₀) true =
      (p : ℝ≥0∞)⁻¹ * (((p - 1 : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞)) := by
    simp only [bfromGame, evalAgainstOracle, saltedSchnorrForkDLogExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_apply]
    refine (tsum_congr fun H₀ => congrArg (O.toPMF H₀ * ·) ?_).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    rw [PMF.bind_apply]
    refine (tsum_congr fun a => congrArg (PMF.uniformOfFintype Salt a * ·) ?_).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    refine (congrArg (fun μ : PMF Bool => μ true) (congrArg (PMF.bind _) (funext fun sk =>
      congrArg (PMF.bind _) (funext fun res => ?_)))).trans (hsk_avg H₀ a)
    cases res with
    | none => simp [checkExtracted]
    | some _ => simp [checkExtracted]
  rw [Game.coe_succProbability, henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

private theorem echo_fork_le_inv {Salt G M State : Type} [AddCommGroup G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    {p P q T : ℕ} [Fact p.Prime] [Module (ZMod p) G] {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P) (m₀ : M) :
    (Game.succProbability (bfromGame O (saltedSchnorrForkDLogExperiment p g q T)
      (echoSchnorrOnline (State := State) m₀)) : ℝ) ≤ 1 / (p : ℝ) := by
  rw [succProbability_saltedSchnorrForkDLogExperiment_echo_eq hg O m₀]
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  nlinarith

/-! ### Closed Non-Vacuity Witnesses -/

private local instance instFactPrime257 : Fact (Nat.Prime 257) := ⟨prime_257⟩

/-- Closed `T = 1` `BF-ROM` witness with nonempty `O.fixed` (`P = 4`, `p = 257`,
`Salt = BitString 8`, `q = 1`, `echoSchnorrOnline true`, `RHS < 1 / 4 < 1`). -/
private example :
    let O : BitFixingOracle (SchnorrDomain (BitString 8) (ZMod 257) Bool) (ZMod 257) 4 :=
      { fixed := {(fun _ => false, 0, 0, true)}, card_le := by simp, vals := fun _ => 7 }
    (Game.succProbability (bfromGame O (saltedSchnorrExperiment 257 (1 : ZMod 257) 1)
      (echoSchnorrOnline (State := Unit) true)) : ℝ) < 1 / 4 := by
  intro O
  have hg : (1 : ZMod 257) ≠ 0 := one_ne_zero
  have h := bfrom_saltedSchnorr_le (q := 1) (T := 1) hg O
    (echoSchnorrOnline (State := Unit) true) (isQueryBounded_echoSchnorrOnline true)
  have hf := echo_fork_le_inv (q := 1) (T := 1) (State := Unit) hg O true
  have hsq : Real.sqrt ((((1 + 1) * 1 + 1 : ℕ) : ℝ) *
      (Game.succProbability (bfromGame O (saltedSchnorrForkDLogExperiment 257 (1 : ZMod 257) 1 1)
        (echoSchnorrOnline (State := Unit) true)) : ℝ)) ≤ 1 / 9 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` witness (`p = 257`, `Salt = BitString 8`, `S = 4`, `q = 1`,
`T = 1`, `slack = 4`, `P = 32 < 257`, `eps_fork = 1 / 257`, `echoSchnorrOnline true`), exercising
`airom_saltedSchnorr_le_of_forkDLog_le` and `airom_saltedSchnorr_le_two_of_forkDLog_le` with
`RHS < 1 / 2 < 1` and strictly positive forking probability `256 / 257 ^ 2 > 0`. -/
private example :
    let A : SchnorrAdversary (BitString 8) (ZMod 257) Bool Unit 257 4 :=
      { preprocess := fun _ _ => false, online := fun _ => echoSchnorrOnline true }
    (0 : ℝ) < (Game.succProbability (bfromGame
      (⟨∅, Nat.zero_le 32, fun _ => 0⟩ :
        BitFixingOracle (SchnorrDomain (BitString 8) (ZMod 257) Bool) (ZMod 257) 32)
      (saltedSchnorrForkDLogExperiment 257 (1 : ZMod 257) 1 1) (A.online fun _ => false)) : ℝ) ∧
    (Game.succProbability (saltedSchnorrGame 257 (1 : ZMod 257) 1 A) : ℝ) < 1 / 2 := by
  intro A
  have hg : (1 : ZMod 257) ≠ 0 := one_ne_zero
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_echoSchnorrOnline true
  refine ⟨?_, ?_⟩
  · dsimp only [A]
    rw [succProbability_saltedSchnorrForkDLogExperiment_echo_eq hg _ true]
    norm_num
  · have _hgen := airom_saltedSchnorr_le_of_forkDLog_le (q := 1) (T := 1) (P := 32)
      (slack := 4) (eps_fork := 1 / 257) hg A hA (by norm_num) (by norm_num)
      fun O _ => echo_fork_le_inv hg O true
    have h := airom_saltedSchnorr_le_two_of_forkDLog_le (q := 1) (T := 1) (P := 32)
      (slack := 4) (eps_fork := 1 / 257) hg A hA (by norm_num) (by norm_num)
      fun O _ => echo_fork_le_inv hg O true
    have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hsq : Real.sqrt ((((1 + 1) * 1 + 1 : ℕ) : ℝ) * (1 / 257 : ℝ)) ≤ 1 / 9 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hSalt, h2pow] at h
    linarith

/-- Closed `T = 1`, `S = 0` pure-ROM witness (`p = 257`, `Salt = Unit`, `q = 1`,
`echoSchnorrOnline true`, `RHS < 1 / 4 < 1`). -/
private example :
    let A : SchnorrAdversary Unit (ZMod 257) Bool Unit 257 0 :=
      { preprocess := fun _ _ => false, online := fun _ => echoSchnorrOnline true }
    (Game.succProbability (saltedSchnorrGame 257 (1 : ZMod 257) 1 A) : ℝ) < 1 / 4 := by
  intro A
  have hg : (1 : ZMod 257) ≠ 0 := one_ne_zero
  have h := airom_saltedSchnorr_zero_advice_le (q := 1) (T := 1) hg A
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_echoSchnorrOnline true)
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) (fun _ => false)] at h
  have hf := echo_fork_le_inv (q := 1) (T := 1) (State := Unit) hg
    (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
      BitFixingOracle (SchnorrDomain Unit (ZMod 257) Bool) (ZMod 257) 0) true
  have hsq : Real.sqrt ((((1 + 1) * 1 + 1 : ℕ) : ℝ) *
      (Game.succProbability (bfromGame (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
          BitFixingOracle (SchnorrDomain Unit (ZMod 257) Bool) (ZMod 257) 0)
        (saltedSchnorrForkDLogExperiment 257 (1 : ZMod 257) 1 1)
        (A.online fun _ => false)) : ℝ)) ≤ 1 / 9 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      dsimp only [A]
      linarith⟩
  linarith

/-- Closed boundary `BF-ROM` witness at `P = 0`, `q = 0`, `T = 0`, `Salt = Unit` (`RHS < 1 / 8`). -/
private example :
    let O : BitFixingOracle (SchnorrDomain Unit (ZMod 257) Bool) (ZMod 257) 0 :=
      ⟨∅, Nat.zero_le 0, fun _ => 0⟩
    let B : SchnorrOnline Unit (ZMod 257) Bool Unit 257 := fun _ => pure (.forge true ⟨0, 0⟩)
    (Game.succProbability (bfromGame O (saltedSchnorrExperiment 257 (1 : ZMod 257) 0) B) : ℝ) <
      1 / 8 := by
  intro O B
  have hg : (1 : ZMod 257) ≠ 0 := one_ne_zero
  have hB : ∀ c, (B c).IsQueryBounded 0 := fun _ => .pure _ 0
  have h := bfrom_saltedSchnorr_le (q := 0) (T := 0) hg O B hB
  have hf := succProbability_saltedSchnorrForkDLogExperiment_zero_queries_le (q := 0) hg O B hB
  have hsq : Real.sqrt ((((0 + 1) * 0 + 1 : ℕ) : ℝ) *
      (Game.succProbability (bfromGame O (saltedSchnorrForkDLogExperiment 257 (1 : ZMod 257) 0 0)
        B) : ℝ)) ≤ 1 / 16 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  simp only [Fintype.card_unique] at h
  linarith

private noncomputable def witnessPrime (n : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (2 ^ n)).choose

private theorem witnessPrime_ge (n : ℕ) : 2 ^ n ≤ witnessPrime n :=
  (Nat.exists_infinite_primes (2 ^ n)).choose_spec.1

private theorem witnessPrime_prime (n : ℕ) : (witnessPrime n).Prime :=
  (Nat.exists_infinite_primes (2 ^ n)).choose_spec.2

private theorem negligible_inv_witnessPrime :
    Negligible (fun n => (1 : ℝ≥0) / (witnessPrime n : ℝ≥0)) := by
  have hle : ∀ n, (1 : ℝ≥0) / (witnessPrime n : ℝ≥0) ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n =>
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast witnessPrime_ge n)
  negligible using hle

private local instance instFactWitnessPrime (n : ℕ) : Fact (witnessPrime n).Prime :=
  ⟨witnessPrime_prime n⟩

/-- Closed `T = 1` asymptotic non-vacuity witness (`p n >= 2 ^ n` prime, `Salt n = BitString n`,
`S n = n`, `q n = n`, `T n = 1`, `eps_fork n = 1 / p n`, `echoSchnorrOnline true`). -/
private example :
    let A (n : ℕ) : SchnorrAdversary (BitString n) (ZMod (witnessPrime n)) Bool Unit
        (witnessPrime n) n :=
      { preprocess := fun _ _ => false, online := fun _ => echoSchnorrOnline true }
    Negligible (fun n => Game.succProbability
      (saltedSchnorrGame (witnessPrime n) (1 : ZMod (witnessPrime n)) n (A n))) := by
  intro A
  have hSaltS : Negligible (fun n =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (witnessPrime n : ℝ≥0))) := by
    have hle : ∀ n : ℕ,
        (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (witnessPrime n : ℝ≥0)) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hp1 : (1 : ℝ≥0) ≤ (witnessPrime n : ℝ≥0) := by
        exact_mod_cast (witnessPrime_prime n).pos
      have hcard : (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n := by simp [BitString]
      rw [hcard]
      exact div_le_div_of_nonneg_left zero_le (by positivity)
        (le_mul_of_one_le_right zero_le hp1)
    negligible using hle
  exact negligible_airom_saltedSchnorr_of_forkDLog_le
    (eps_fork := fun n => (1 : ℝ≥0) / (witnessPrime n : ℝ≥0))
    (fun n => (1 : ZMod (witnessPrime n))) (.of_forall fun _ => one_ne_zero)
    .id (.const 1) hSaltS negligible_inv_witnessPrime negligible_inv_witnessPrime A
    (.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_echoSchnorrOnline true)
    (.of_forall fun n O _ => by
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
        echo_fork_le_inv (q := n) (T := 1) (State := Unit)
          (one_ne_zero : (1 : ZMod (witnessPrime n)) ≠ 0) O true)

/-- Closed large-advice (`S n = 2 ^ n`, `Salt n = BitString n`, `T n = 0`) asymptotic non-vacuity
witness reusing `AIROM.negligible_bitString_two_pow`. -/
private example :
    let A (n : ℕ) : SchnorrAdversary (BitString n) (ZMod (witnessPrime n)) Bool Unit
        (witnessPrime n) (2 ^ n) :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.forge true ⟨0, 0⟩) }
    Negligible (fun n => Game.succProbability
      (saltedSchnorrGame (witnessPrime n) (1 : ZMod (witnessPrime n)) 1 (A n))) := by
  intro A
  have hSaltS : Negligible (fun n =>
      ((2 ^ n : ℕ) : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (witnessPrime n : ℝ≥0))) := by
    let bFrac : ℕ → ℝ≥0 := fun n => ((2 ^ n : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))
    have hbFrac : Negligible bFrac := negligible_bitString_two_pow
    have hle : ∀ n : ℕ,
        ((2 ^ n : ℕ) : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (witnessPrime n : ℝ≥0)) ≤
          bFrac n := fun n => by
      have hge : (Fintype.card (BitString n) : ℝ≥0) ≤ (witnessPrime n : ℝ≥0) := by
        simpa [BitString] using (show ((2 ^ n : ℕ) : ℝ≥0) ≤ (witnessPrime n : ℝ≥0) by
          exact_mod_cast witnessPrime_ge n)
      exact div_le_div_of_nonneg_left zero_le (by positivity)
        (mul_le_mul_of_nonneg_left hge zero_le)
    negligible using hle
  exact negligible_airom_saltedSchnorr_of_forkDLog_le
    (eps_fork := fun n => (1 : ℝ≥0) / (witnessPrime n : ℝ≥0))
    (fun n => (1 : ZMod (witnessPrime n))) (.of_forall fun _ => one_ne_zero)
    (.const 1) (.const 0) hSaltS negligible_inv_witnessPrime negligible_inv_witnessPrime A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0)
    (.of_forall fun n O _ => by
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
        succProbability_saltedSchnorrForkDLogExperiment_zero_queries_le (q := 1)
          (one_ne_zero : (1 : ZMod (witnessPrime n)) ≠ 0) O
          (fun _ => pure (.forge true ⟨0, 0⟩)) (fun _ => .pure _ 0))

end Cslib.Crypto.AIROM.SaltedSchnorr
