/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Forking
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SqrtExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `(P, T)`-`BF-ROM` Forking Reduction for Salted Schnorr Signatures

Proves the concrete `(P, T)`-`BF-ROM` adaptive `q`-signing-query `EUF-CMA` reduction bound
`bfrom_saltedSchnorr_le` for salted random-oracle Schnorr signatures over a prime-order
`ZMod p`-module `G` with nonzero generator `g`:

`Pr[bfromGame O (saltedSchnorrExperiment p g q) B] <=`
`  P / (|Salt| * p) + q * (q + Qro) / p + (Qro + 1) / p +`
`  sqrt ((Qro + 1) * Pr[bfromGame O (saltedSchnorrForkDLogExperiment p g q T) B])`,

where `Qro = (q + 1) * T`.

## Proof outline

1. Because `(a, sk) |-> (a, sk * g)` is injective for prime `p` and `g != 0`, at most `P` pairs
   `(a, sk) : Salt x ZMod p` have any point of their `(a, sk * g)`-slice inside `O.fixed`.
2. On every free `(a, sk * g)`-slice, `Cslib.Crypto.AIROM.toPMF_bind_plantOracle` resamples the
   slice independently and uniformly. For each fixed ambient oracle `H0`, `ProbOracleComp.simulate`
   and `RandomOracle.interpret_prob_eq_memoize` pass to the lazy random oracle of
   `ROMSignature.eufCmaGame` on `SigmaProtocol.fiatShamir` with `sliceForger a (sk * g) H0 q B`.
3. `SigmaProtocol.succProbability_eufCmaGame_le_fork_of_closeTo` (combined with
   `schnorr_specialHVZK`, `schnorr_commit_map_fst_le`, `eval_run_schnorrForkExtractor_eq_fork`, and
   `schnorrForkExtractor_sound`) bounds the fixed-`H0` slice probability directly at the
   forking-event level.
4. Averaging over `H0 <- O.toPMF` (`PMF.bind_apply_toReal_le_add_sqrt`) and then over uniform
   `(a, sk) <- Salt x ZMod p` (`PMF.tsum_mul_sqrt_le_sqrt_tsum`) yields `bfrom_saltedSchnorr_le`,
   valid at all boundaries (`P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, empty `M`, arbitrary `State`).

This is a concrete query-bounded reduction step to `saltedSchnorrForkDLogExperiment` (which embeds
`schnorrForkExtractor` without a PPT/TM runtime certificate), not a standalone computational
discrete-logarithm security theorem.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.bfrom_saltedSchnorr_le`: concrete `(P, T)`-`BF-ROM` adaptive
  `q`-signing-query `EUF-CMA` reduction bound.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal NNReal Probability

/-! ### Slice-to-Lazy-Oracle Bridge -/

section SliceBridge

variable {Salt G M State : Type} {p : ℕ}

private def sliceSimHandler [DecidableEq Salt] [DecidableEq G]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p) :
    SchnorrDomain Salt G M → ProbOracleComp (fun _ : G × M => ZMod p) (ZMod p)
  | (a', pk', x) =>
    if a' = a ∧ pk' = pk then ProbOracleComp.query x else pure (H₀ (a', pk', x))

private theorem uniform_plant_eq_lazy {α : Type}
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero p]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (prog : ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) α) :
    (uniformOracle (G × M) (ZMod p)).bind (fun f =>
        ProbComp.eval (prog.run fun d => pure (plantOracle a pk H₀ f d))) =
      (ProbOracleComp.runWith (ROMSignature.oracle (ZMod p))
        (ProbOracleComp.simulate (sliceSimHandler a pk H₀) prog) []).map Prod.fst := by
  have hrun : ∀ f : G × M → ZMod p,
      ProbComp.eval (prog.run fun d => pure (plantOracle a pk H₀ f d)) =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
          (ProbOracleComp.simulate (sliceSimHandler a pk H₀) prog) := fun f => by
    rw [ProbOracleComp.interpret_pure_eq_eval_run, ProbOracleComp.run_simulate]
    congr 2
    funext ⟨a', pk', x⟩
    by_cases h : a' = a ∧ pk' = pk <;> simp [sliceSimHandler, plantOracle, h]
  simp_rw [hrun]
  rw [uniformOracle, ← Probability.PMF.pi_uniformOfFintype]
  exact RandomOracle.interpret_prob_eq_memoize (fun _ => PMF.uniformOfFintype (ZMod p)) _

variable [AddCommGroup G] [Module (ZMod p) G] [NeZero p]
  [DecidableEq Salt] [DecidableEq G] [DecidableEq M]

private noncomputable abbrev schnorrFixedScheme (g : G) (sk : ZMod p) :
    ROMSignature.Scheme G (ZMod p × G) M (G × ZMod p) (G × M) (ZMod p) :=
  SigmaProtocol.fiatShamir (sliceHashPoint M G)
    (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) (PMF.pure (sk, sk • g))

private noncomputable def routedHandler (g : G) (a : Salt) (sk : ZMod p)
    (H₀ : SchnorrDomain Salt G M → ZMod p) :
    (r : M ⊕ SchnorrDomain Salt G M) →
      StateT (List ((G × M) × ZMod p) × List M) PMF
        (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p) r) :=
  fun r => OracleComp.runWith
    (ROMSignature.handler (schnorrFixedScheme (M := M) g sk) (sk, sk • g))
    (routeSlice a (sk • g) H₀ r)

private noncomputable abbrev schnorrFinishGame (g : G) (pk : G) :
    (M × (G × ZMod p)) × (List ((G × M) × ZMod p) × List M) → PMF Bool :=
  ForkingReduction.finishGame
    (FiatShamir.check (sliceHashPoint M G)
      (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) pk)

private theorem eufCmaGame_sliceForger_eq [Fintype G]
    (g : G) (a : Salt) (sk : ZMod p) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (q : ℕ) (B : SchnorrOnline Salt G M State p) :
    ROMSignature.eufCmaGame (schnorrFixedScheme (M := M) g sk)
        (sliceForger a (sk • g) H₀ q B) =
      (ProbOracleComp.runWith (routedHandler g a sk H₀)
        (toForgerLoop a (sk • g) B q none) ([], [])).bind
        (schnorrFinishGame g (sk • g)) := by
  let := ROMSignature.forgerSpecFintype (M := M) (Query := SchnorrDomain Salt G M)
    (Sig := G × ZMod p) (Digest := ZMod p)
  rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins (routedHandler g a sk H₀), PMF.bind_bind]
  simp only [ROMSignature.eufCmaGame, schnorrFixedScheme, SigmaProtocol.fiatShamir, sliceForger,
    pmf_norm, ← OracleComp.runWith_eq_run_interpret, OracleComp.runWith_substitute]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))
  simp only [schnorrFinishGame, ForkingReduction.finishGame, FiatShamir.check,
    OracleComp.runWith_eq_run_interpret, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, pmf_norm, ← PMF.bind_pure_comp]
  rfl

private theorem runWith_simulate_inr_eq {α : Type}
    (g : G) (a : Salt) (sk : ZMod p) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (prog : ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) α)
    (cache : List ((G × M) × ZMod p)) (log : List M) :
    ProbOracleComp.runWith (routedHandler g a sk H₀)
        (ProbOracleComp.simulate (fun d => ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
          (.inr d)) prog) (cache, log) =
      (ProbOracleComp.runWith (ROMSignature.oracle (ZMod p))
        (ProbOracleComp.simulate (sliceSimHandler a (sk • g) H₀) prog) cache).map
        fun (v, cache') => (v, (cache', log)) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  refine (ProbOracleComp.runWith_map_state _ _ (fun c => (c, log))
    (fun ⟨a', pk', x⟩ c => ?_) prog cache).symm
  by_cases h : a' = a ∧ pk' = sk • g <;>
    simp [sliceSimHandler, routedHandler, routeSlice, ROMSignature.handler, h,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, OracleComp.runWith_query,
      OracleComp.runWith_pure, PMF.map, Function.comp_def]

private theorem schnorr_verify_eq_decide (g pk R : G) (c z : ZMod p) (m : M) (log : List M) :
    decide (m ∉ log ∧ z • g = R + c • pk) =
      ((SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g).verify pk R c z &&
        !log.contains m) := by
  apply Bool.eq_iff_iff.mpr
  have hv : ((SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g).verify pk R c z = true) ↔
      z • g = R + c • pk := by
    simpa [SigmaProtocol.Accepts] using
      (SigmaProtocol.schnorr_accepts_iff (ι := Function.Embedding.refl (ZMod p))
        (g := g) (u := pk) (t := R) (c := c) (z := z))
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, hv, and_comm]

private theorem runWith_saltedSchnorrLoop_le
    (g : G) (a : Salt) (sk : ZMod p) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (B : SchnorrOnline Salt G M State p) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SchnorrSig G p))
      (cache : List ((G × M) × ZMod p)),
      Pr[(ProbOracleComp.runWith (ROMSignature.oracle (ZMod p))
        (ProbOracleComp.simulate (sliceSimHandler a (sk • g) H₀)
          (saltedSchnorrLoop g a sk B rem log st)) cache).map Prod.fst] ≤
      Pr[(ProbOracleComp.runWith (routedHandler g a sk H₀)
        (toForgerLoop a (sk • g) B rem st) (cache, log)).bind
        (schnorrFinishGame g (sk • g))]
  | rem, log, st, cache => ENNReal.toReal_mono (PMF.apply_ne_top _ _) <| by
    rw [saltedSchnorrLoop, toForgerLoop]
    simp only [simulate_bind, runWith_bind, PMF.map_bind, PMF.bind_bind,
      runWith_simulate_inr_eq, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun (resp, cache') _ => ?_
    cases resp with
    | forge m sig =>
      exact le_of_eq <| by
        simp only [simulate_bind, simulate_query, simulate_pure, sliceSimHandler, and_self,
          ↓reduceIte, runWith_bind, runWith_query, runWith_pure, PMF.bind_bind,
          PMF.pure_bind, schnorrFinishGame, ForkingReduction.finishGame, FiatShamir.check,
          sliceHashPoint, Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk,
          ← PMF.bind_pure_comp, Function.comp_def, schnorr_verify_eq_decide]
    | sign m st' =>
      cases rem with
      | zero => simp [simulate_pure, runWith_pure]
      | succ rem' =>
        simp only [simulate_bind, simulate_sample, simulate_query, sliceSimHandler, and_self,
          ↓reduceIte, runWith_bind, runWith_sample, runWith_query, ProbComp.eval_uniform,
          routedHandler, routeSlice, OracleComp.runWith_query, ROMSignature.handler,
          schnorrFixedScheme, SigmaProtocol.fiatShamir, SigmaProtocol.schnorr,
          SigmaProtocol.linear, LinearMap.toSpanSingleton_apply, Function.Embedding.refl_apply,
          smul_eq_mul, sliceHashPoint, Equiv.coe_toEmbedding, Equiv.prodComm_apply,
          Prod.swap_prod_mk, OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
          pmf_norm]
        refine Probability.PMF.bind_apply_mono_on_support _ _ fun r _ =>
          Probability.PMF.bind_apply_mono_on_support _ _ fun (c, cache'') _ =>
            (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
              (runWith_saltedSchnorrLoop_le g a sk H₀ B rem' (m :: log)
                (some (st', ⟨r • g, r + c * sk⟩)) cache'')

end SliceBridge

/-! ### Per-Slice Forking Bound and `BF-ROM` Averaging -/

section BFROMBound

variable {Salt G M State : Type} [AddCommGroup G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]

private noncomputable def extractAccept {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    (g : G) (q T : ℕ) (B : SchnorrOnline Salt G M State p) (a : Salt) (sk : ZMod p) :
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) Bool := do
  match ← schnorrForkExtractor g q T B a (sk • g) with
  | none => return false
  | some sk' => return decide (sk' • g = sk • g)

omit [Fintype Salt] [Nonempty Salt] [Fintype M] in
private theorem fork_isSome_le_extractAccept {p q T : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    (g : G) {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T)
    (H₀ : SchnorrDomain Salt G M → ZMod p) (a : Salt) (sk : ZMod p) :
    Pr[(Forking.fork
      ((PMF.pure (sk, sk • g)).bind fun key =>
        FiatShamir.coins (schnorrSimulate (p := p) g) (sliceForger a (sk • g) H₀ q B)
          (q + (q + 1) * T) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (ZMod p)) ((q + 1) * T + 1)
        (FiatShamir.forkingProgram (sliceHashPoint M G)
          (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g)
          (sliceForger a (sk • g) H₀ q B)))).map Option.isSome] ≤
      Pr[(extractAccept g q T B a sk).run fun d => pure (H₀ d)] := by
  let P := FiatShamir.forkingProgram (sliceHashPoint M G)
    (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) (sliceForger a (sk • g) H₀ q B)
  have halg : OracleComp.forkingAlgorithm (Classical.arbitrary (ZMod p)) ((q + 1) * T + 1) P =
      OracleComp.forkingAlgorithm (0 : ZMod p) ((q + 1) * T + 1) P := by
    funext ⟨y, ω, trs⟩ h
    simp only [OracleComp.forkingAlgorithm, P, FiatShamir.forkingProgram]
    rw [OracleComp.runWithAnswers_congr_default _ _ (ForkingReduction.isQueryBounded_program _ _
      (callBounded_sliceForger a (sk • g) H₀ hB y ω).2 trs) (by simp)]
  have his : (Option.isSome : Option _ → Bool) =
      Option.isSome ∘ extractForkResult (M := M) (G := G) (p := p) (n := (q + 1) * T + 1) :=
    funext fun | none => rfl | some _ => rfl
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.pure_bind, show OracleComp.forkingAlgorithm (Classical.arbitrary (ZMod p)) _ _ = _ from
    halg, his, ← PMF.map_comp, ← eval_run_schnorrForkExtractor_eq_fork, ← PMF.bind_pure_comp,
    extractAccept, run_bind, ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun res hres => ?_
  cases res with
  | none => simp
  | some sk' => simp [schnorrForkExtractor_sound g q T B H₀ a (sk • g) hres]

omit [Fintype Salt] [Nonempty Salt] in
private theorem fixed_oracle_slice_le {p q T : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    {g : G} (hg : g ≠ 0) {B : SchnorrOnline Salt G M State p}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (H₀ : SchnorrDomain Salt G M → ZMod p) (a : Salt) (sk : ZMod p) :
    (((uniformOracle (G × M) (ZMod p)).bind fun f =>
        ProbComp.eval ((saltedSchnorrLoop g a sk B q [] none).run
          fun d => pure (plantOracle a (sk • g) H₀ f d))) true).toReal ≤
      (((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ)) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) *
          Pr[(extractAccept g q T B a sk).run fun d => pure (H₀ d)]) := by
  have hreal : (((uniformOracle (G × M) (ZMod p)).bind fun f =>
      ProbComp.eval ((saltedSchnorrLoop g a sk B q [] none).run
        fun d => pure (plantOracle a (sk • g) H₀ f d))) true).toReal ≤
      (Game.succProbability (ROMSignature.eufCmaGame
        (schnorrFixedScheme (M := M) g sk) (sliceForger a (sk • g) H₀ q B)) : ℝ) := by
    rw [Game.coe_succProbability, uniform_plant_eq_lazy, eufCmaGame_sliceForger_eq]
    exact runWith_saltedSchnorrLoop_le g a sk H₀ B q [] none []
  have hfs := SigmaProtocol.succProbability_eufCmaGame_le_fork_of_closeTo
    (sliceHashPoint M G) (P := SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g)
    (keyGen := PMF.pure (sk, sk • g)) (R := fun x y => x • g = y)
    (simulate := schnorrSimulate (p := p) g) (simulate' := schnorrSimulate (p := p) g)
    (δ := (p : ℝ≥0)⁻¹) (δsim := 0)
    (fun key hk => by rw [(PMF.mem_support_pure_iff _ _).mp hk])
    (SigmaProtocol.schnorr_specialHVZK (ι := Function.Embedding.refl (ZMod p)) (g := g))
    (fun _ _ => CloseTo.refl _)
    (fun key _ t => (SigmaProtocol.schnorr_commit_map_fst_le hg key.1 key.2 t).trans_eq
      (by rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne p)), ENNReal.coe_natCast]))
    (sliceForger a (sk • g) H₀ q B) (callBounded_sliceForger a (sk • g) H₀ hB)
    (PMF.apply_ne_top _ _)
    ((ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (fork_isSome_le_extractAccept g hB H₀ a sk))
  refine (hreal.trans hfs).trans_eq ?_
  simp only [ZMod.card, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_zero, mul_zero, add_zero,
    div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

omit [Nonempty Salt] in
private theorem free_slice_bfrom_le {p P q T : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (sk : ZMod p) (hfree : ∀ x : G × M, (a, sk • g, x) ∉ O.fixed) :
    ((O.toPMF.bind fun H => ProbComp.eval ((saltedSchnorrLoop g a sk B q [] none).run
        fun d => pure (H d))) true).toReal ≤
      (((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ)) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) *
          ((O.toPMF.bind fun H => ProbComp.eval ((extractAccept g q T B a sk).run
            fun d => pure (H d))) true).toReal) := by
  conv_lhs => rw [← toPMF_bind_plantOracle O a (sk • g) hfree]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  exact Probability.PMF.bind_apply_toReal_le_add_sqrt O.toPMF _ _ true true (by positivity)
    fun H₀ _ => fixed_oracle_slice_le hg hB H₀ a sk

omit [Nonempty Salt] in
private theorem card_badPairs_le {p P : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P) :
    (Finset.univ.filter fun pair : Salt × ZMod p =>
      ∃ x : G × M, (pair.1, pair.2 • g, x) ∈ O.fixed).card ≤ P := by
  let φ : Salt × ZMod p → Salt × G := fun (a, sk) => (a, sk • g)
  have hφ : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    obtain ⟨rfl, hs⟩ := Prod.mk.inj h
    exact Prod.ext rfl (smul_left_injective (ZMod p) hg hs)
  rw [← Finset.card_image_of_injective _ hφ]
  refine (Finset.card_le_card (t := O.fixed.image fun (a, pk, _) => (a, pk)) ?_).trans
    (Finset.card_image_le.trans O.card_le)
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨a, sk⟩, hmem, rfl⟩
  rcases (Finset.mem_filter.mp hmem).2 with ⟨x, hx⟩
  exact Finset.mem_image.mpr ⟨(a, sk • g, x), hx, rfl⟩

omit [AddCommGroup G] in
private theorem evalAgainstOracle_sample_pair_eq {p P : ℕ} [NeZero p]
    (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P)
    (body : Salt → ZMod p → ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) Bool) :
    evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let sk ← ProbOracleComp.sample ($ᵗ ZMod p)
        body a sk) =
      (PMF.uniformOfFintype (Salt × ZMod p)).bind fun (a, sk) =>
        O.toPMF.bind fun H => ProbComp.eval ((body a sk).run fun d => pure (H d)) := by
  ext b
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sk _ => Finset.sum_congr rfl fun H _ => by ac_rfl

/-- **Concrete `(P, T)`-`BF-ROM` `EUF-CMA` reduction bound for salted Schnorr signatures.**
For every prime `p`, nonzero generator `g : G`, `P`-bit-fixing oracle `O`, signing budget `q`, and
per-round `T`-query online adversary `B`, setting `Qro := (q + 1) * T`, the `EUF-CMA` forgery
probability is at most
`P / (|Salt| * p) + q * (q + Qro) / p + (Qro + 1) / p + sqrt ((Qro + 1) * Pr[forkDLog])`,
where `forkDLog` is `bfromGame O (saltedSchnorrForkDLogExperiment p g q T) B` (embedding the
`2 * Qro`-query `schnorrForkExtractor`, with no PPT/TM runtime certificate). Valid at all
boundaries (`P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, empty `M`). -/
public theorem bfrom_saltedSchnorr_le {p P q T : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P)
    (B : SchnorrOnline Salt G M State p) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedSchnorrExperiment p g q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (p : ℝ)) +
        ((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) *
          (Game.succProbability
            (bfromGame O (saltedSchnorrForkDLogExperiment p g q T) B) : ℝ)) := by
  let μ := PMF.uniformOfFintype (Salt × ZMod p)
  let bad := Finset.univ.filter fun pair : Salt × ZMod p =>
    ∃ x : G × M, (pair.1, pair.2 • g, x) ∈ O.fixed
  let c : ℝ := ((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
    (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ)
  let k : ℝ := (((q + 1) * T + 1 : ℕ) : ℝ)
  let realP : Salt × ZMod p → ℝ := fun (a, sk) =>
    ((O.toPMF.bind fun H => ProbComp.eval ((saltedSchnorrLoop g a sk B q [] none).run
      fun d => pure (H d))) true).toReal
  let forkP : Salt × ZMod p → ℝ := fun (a, sk) =>
    ((O.toPMF.bind fun H => ProbComp.eval ((extractAccept g q T B a sk).run
      fun d => pure (H d))) true).toReal
  have hL : (Game.succProbability (bfromGame O (saltedSchnorrExperiment p g q) B) : ℝ) =
      ∑ pair, (μ pair).toReal * realP pair := by
    rw [Game.coe_succProbability, bfromGame, saltedSchnorrExperiment,
      evalAgainstOracle_sample_pair_eq, Probability.PMF.bind_apply_toReal]
  have hR : (Game.succProbability (bfromGame O (saltedSchnorrForkDLogExperiment p g q T) B) : ℝ) =
      ∑ pair, (μ pair).toReal * forkP pair := by
    rw [Game.coe_succProbability, bfromGame, saltedSchnorrForkDLogExperiment]
    exact (congrArg (fun ν : PMF Bool => (ν true).toReal)
      (evalAgainstOracle_sample_pair_eq O (extractAccept g q T B))).trans
      (Probability.PMF.bind_apply_toReal _ _ true)
  have hpt (pair : Salt × ZMod p) : (μ pair).toReal * realP pair ≤
      (μ pair).toReal * (if pair ∈ bad then 1 else 0) +
        (μ pair).toReal * c + (μ pair).toReal * Real.sqrt (k * forkP pair) := by
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hbad : pair ∈ bad
    · have h1 : realP pair ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
      have hc0 : 0 ≤ c := by positivity
      simp only [hbad, ↓reduceIte]
      linarith [Real.sqrt_nonneg (k * forkP pair)]
    · simp only [hbad, ↓reduceIte, zero_add]
      exact free_slice_bfrom_le hg O hB pair.1 pair.2 fun x hx =>
        hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩)
  have hbadSum : ∑ pair, (μ pair).toReal * (if pair ∈ bad then 1 else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (p : ℝ)) := by
    simp only [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Fintype.card_prod,
      ZMod.card, Nat.cast_mul, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_badPairs_le hg O)) (by positivity)
  have hsqrt : ∑ pair, (μ pair).toReal * Real.sqrt (k * forkP pair) ≤
      Real.sqrt (k * ∑ pair, (μ pair).toReal * forkP pair) := by
    have hj := Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum μ (f := fun pair => k * forkP pair) k
      (fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _))
    simp only [tsum_fintype, Finset.mul_sum] at hj ⊢
    exact hj.trans_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => by ring))
  have hcSum : ∑ pair, (μ pair).toReal * c = c := by
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal μ, one_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun pair _ => hpt pair
  simp only [Finset.sum_add_distrib, hcSum] at hsum
  rw [hL, hR]
  dsimp only [c, k] at hsum hsqrt ⊢
  linarith

end BFROMBound

end Cslib.Crypto.AIROM.SaltedSchnorr
