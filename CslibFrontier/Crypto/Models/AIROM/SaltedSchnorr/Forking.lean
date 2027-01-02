/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Adapter
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing.Sample
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Forking Discrete-Logarithm Extractor for Salted Schnorr Signatures

Constructs the explicit, secret-key-free, `2 * ((q + 1) * T)`-query forking discrete-logarithm
extractor `schnorrForkExtractor` and the corresponding `saltedSchnorrForkDLogExperiment` for salted
random-oracle Schnorr signatures.

Given a public salt `a`, public key `pk`, and online adversary `B`, the extractor samples the
private coin tree of `toForgerLoop a pk B q none` via `ProbOracleComp.sampleCoins` plus
`q + (q + 1) * T` simulated HVZK transcripts from `schnorrSimTranscript`, runs the coin-fixed
forger through `SigmaProtocol.ForkingReduction.handler` and `ForkingReduction.finish` on a fresh
uniform answer tape `h` for the `(a, pk)`-slice while forwarding out-of-slice queries directly to
the external random oracle (`runForkPass`), and on a valid named query index `j` rewinds with
`Forking.splice j h h'`, returning `some ((z1 - z2) / (c1 - c2))` when both runs name `j` and
`h j != h' j`.

The extractor is query-bounded (`2 * ((q + 1) * T)` external oracle queries) and type-level
secret-key-free, with no Turing-machine or PPT runtime certificate (`ProbOracleComp.sampleCoins`
samples the full finite coin tree of `ProbOracleComp.Coins`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSchnorr.runForkPass`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.extractForkResult`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrForkExtractor`: explicit forking extractor.
* `Cslib.Crypto.AIROM.SaltedSchnorr.saltedSchnorrForkDLogExperiment`: forking discrete-logarithm
  experiment embedding `schnorrForkExtractor`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_runForkPass`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.run_runForkPass_eq`: single-pass query bound and equivalence.
* `Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_schnorrForkExtractor`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_saltedSchnorrForkDLogExperiment`: exact
  `2 * ((q + 1) * T)` query bounds.
* `Cslib.Crypto.AIROM.SaltedSchnorr.eval_run_schnorrForkExtractor_eq_fork`: exact equivalence with
  `Forking.fork` on `FiatShamir.forkingProgram`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrForkExtractor_sound`: every `some sk'` in the support
  satisfies `sk' * g = pk`.
* `succProbability_saltedSchnorrForkDLogExperiment_zero_queries_le`: every zero-query online
  adversary succeeds in `saltedSchnorrForkDLogExperiment` with probability at most `1 / p`.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal NNReal Probability

/-! ### Single Forking Pass with External Out-of-Slice Queries -/

section ForkPass

variable {Salt G M : Type} {p : ℕ}

/-- Run a deterministic full-domain `ForgerSpec` program against `ForkingReduction.handler` (for
`FiatShamir.signer (sliceHashPoint M G)`) on the `(a, pk)`-slice using the supplied `answers` tape,
forwarding out-of-slice hash calls to the external random oracle. -/
private noncomputable def runForkBody {α : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M] [Nonempty G]
    (a : Salt) (pk : G) :
    OracleComp (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) α →
    ForkingReduction.State (G × M) (ZMod p) M (G × ZMod p × ZMod p) →
    List (ZMod p) →
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p)
      ((α × ForkingReduction.State (G × M) (ZMod p) M (G × ZMod p × ZMod p)) × List (G × M))
  | .pure x, st, _ => pure ((x, st), [])
  | .liftBind r cont, st, answers =>
    match r, cont with
    | .inl m, cont =>
      let ((reply, st'), qs₁) := OracleComp.runWithAnswers (0 : ZMod p)
        ((ForkingReduction.handler (FiatShamir.signer (sliceHashPoint M G)) (.inl m)).run st)
        answers
      (fun (res, qs₂) => (res, qs₁ ++ qs₂)) <$>
        runForkBody a pk (cont reply) st' (answers.drop qs₁.length)
    | .inr (a', pk', x), cont =>
      if a' = a ∧ pk' = pk then
        let ((reply, st'), qs₁) := OracleComp.runWithAnswers (0 : ZMod p)
          ((ForkingReduction.handler (FiatShamir.signer (sliceHashPoint M G)) (.inr x)).run st)
          answers
        (fun (res, qs₂) => (res, qs₁ ++ qs₂)) <$>
          runForkBody a pk (cont reply) st' (answers.drop qs₁.length)
      else do
        let reply ← ProbOracleComp.query (a', pk', x)
        runForkBody a pk (cont reply) st answers

/-- Complete one pass of `ForkingReduction.program` on a coin-fixed full-domain forger `det`,
forwarding only out-of-slice hash calls to the external random oracle. -/
public noncomputable def runForkPass
    [AddCommGroup G] [Module (ZMod p) G] [NeZero p]
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (g : G) (a : Salt) (pk : G)
    (det : OracleComp (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
      (M × (G × ZMod p)))
    (trs : List (G × ZMod p × ZMod p)) (answers : List (ZMod p)) :
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p)
      ((Option ℕ × ForkingReduction.Outcome M G (ZMod p) (ZMod p)) × List (G × M)) := do
  let (cand, qs₁) ← runForkBody a pk det ⟨[], [], 0, trs⟩ answers
  let (out, qs₂) := OracleComp.runWithAnswers (0 : ZMod p)
    (ForkingReduction.finish
      (FiatShamir.check (sliceHashPoint M G)
        (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) pk) cand)
    (answers.drop qs₁.length)
  return (out, qs₁ ++ qs₂)

private theorem isQueryBounded_runForkBody {α : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M] [Nonempty G]
    (a : Salt) (pk : G)
    (det : OracleComp
      (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) α) :
    ∀ {n : ℕ} (st : ForkingReduction.State (G × M) (ZMod p) M (G × ZMod p × ZMod p))
      (answers : List (ZMod p)),
      OracleComp.IsCostBounded ROMSignature.hashCost det n →
      (runForkBody a pk det st answers).IsQueryBounded n := by
  induction det with
  | pure x =>
    intro n st _ _
    exact .pure ((x, st), []) n
  | liftBind r cont ih =>
    intro n st answers hcost
    obtain ⟨hr, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hcost
    rcases r with m | ⟨a', pk', x⟩
    · simp only [runForkBody, ← bind_pure_comp]
      exact ((ih _ _ _ (hcont _)).bind fun _ => .pure _ 0).mono (by
        simp [ROMSignature.hashCost])
    · dsimp only [ROMSignature.hashCost] at hr hcont
      dsimp only [runForkBody]
      split_ifs
      · rw [← bind_pure_comp]
        exact ((ih _ _ _ (hcont _)).bind (m := 0) fun _ => .pure _ 0).mono (m := n) (by omega)
      · exact ((IsQueryBounded.query (a', pk', x)).bind (m := n - 1) fun y =>
          ih y st answers (hcont y)).mono (m := n) (by omega)

/-- `runForkPass` makes at most `n` external oracle queries whenever `det` has hash cost at most
`n`. -/
public theorem isQueryBounded_runForkPass
    [AddCommGroup G] [Module (ZMod p) G] [NeZero p]
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    {n : ℕ} (g : G) (a : Salt) (pk : G)
    {det : OracleComp (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
      (M × (G × ZMod p))}
    (hdet : OracleComp.IsCostBounded ROMSignature.hashCost det n)
    (trs : List (G × ZMod p × ZMod p)) (answers : List (ZMod p)) :
    (runForkPass g a pk det trs answers).IsQueryBounded n := by
  unfold runForkPass
  exact ((isQueryBounded_runForkBody a pk det ⟨[], [], 0, trs⟩ answers hdet).bind
    fun _ => .pure _ 0).mono (by omega)

private theorem run_runForkBody_eq {α : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M] [Nonempty G]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (det : OracleComp
      (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) α) :
    ∀ (st : ForkingReduction.State (G × M) (ZMod p) M (G × ZMod p × ZMod p))
      (answers : List (ZMod p)),
      (runForkBody a pk det st answers).run (fun d => pure (H₀ d)) =
        pure (OracleComp.runWithAnswers (0 : ZMod p)
          ((OracleComp.interpret (ForkingReduction.handler (FiatShamir.signer (sliceHashPoint M G)))
            (OracleComp.substitute (routeSlice a pk H₀) det)).run st) answers) := by
  induction det with
  | pure _ =>
    intro _ _
    rfl
  | liftBind r cont ih =>
    intro st answers
    have hsub : OracleComp.substitute (routeSlice a pk H₀) (PFunctor.FreeM.liftBind r cont) =
        (routeSlice a pk H₀ r >>= fun y =>
          OracleComp.substitute (routeSlice a pk H₀) (cont y)) := by
      have h0 := OracleComp.substitute_bind (routeSlice a pk H₀) (OracleComp.query r) cont
      rw [OracleComp.substitute_query] at h0
      exact h0
    rcases r with m | ⟨a', pk', x⟩
    · rw [hsub]
      simp only [runForkBody, routeSlice, run_map, ih, map_pure, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind, OracleComp.runWithAnswers_bind]
    · rw [hsub]
      by_cases h : a' = a ∧ pk' = pk
      · simp only [runForkBody, routeSlice, ite_eq_left h, run_map, ih, map_pure,
          OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          OracleComp.runWithAnswers_bind]
      · simp only [runForkBody, routeSlice, h, ↓reduceIte, run_bind, run_query, pure_bind, ih]

/-- Against any deterministic oracle `H0`, `runForkPass` returns the exact deterministic
`OracleComp.runWithAnswers 0` result of `ForkingReduction.program` on the `H0`-routed forger. -/
public theorem run_runForkPass_eq
    [AddCommGroup G] [Module (ZMod p) G] [NeZero p]
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (g : G) (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p)
    (det : OracleComp (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
      (M × (G × ZMod p)))
    (trs : List (G × ZMod p × ZMod p)) (answers : List (ZMod p)) :
    (runForkPass g a pk det trs answers).run (fun d => pure (H₀ d)) =
      pure (OracleComp.runWithAnswers (0 : ZMod p)
        (ForkingReduction.program (FiatShamir.signer (sliceHashPoint M G))
          (FiatShamir.check (sliceHashPoint M G)
            (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) pk)
          (OracleComp.substitute (routeSlice a pk H₀) det) trs) answers) := by
  simp only [runForkPass, ForkingReduction.program, run_bind, run_runForkBody_eq, pure_bind,
    run_pure, OracleComp.runWithAnswers_bind]

end ForkPass

/-! ### Forking Extractor and Discrete-Logarithm Experiment -/

/-- Extract `(z1 - z2) / (c1 - c2)` from a successful `Forking.fork` outcome pair. -/
@[expose] public def extractForkResult {M G : Type} {p n : ℕ} [Fact p.Prime] :
    Option (Fin n ×
      ((Option ℕ × ForkingReduction.Outcome M G (ZMod p) (ZMod p)) × List (G × M)) ×
      ((Option ℕ × ForkingReduction.Outcome M G (ZMod p) (ZMod p)) × List (G × M))) →
    Option (ZMod p)
  | none => none
  | some (_, ((_, out₁), _), ((_, out₂), _)) =>
    some ((out₁.response - out₂.response) / (out₁.challenge - out₂.challenge))

section Extractor

variable {Salt G M State : Type} [AddCommGroup G]

/-- Explicit, secret-key-free forking discrete-logarithm extractor for salted Schnorr signatures.
Samples the private coin tree of `toForgerLoop a pk B q none`, `q + (q + 1) * T` simulated HVZK
transcripts, and two uniform `(a, pk)`-slice answer tapes of length `(q + 1) * T + 1`, then runs
`runForkPass` at most twice (forwarding only out-of-slice queries to the external oracle) and
returns `some ((z1 - z2) / (c1 - c2))` on a successful fork. -/
@[expose] public noncomputable def schnorrForkExtractor {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    (g : G) (q T : ℕ) (B : SchnorrOnline Salt G M State p) (a : Salt) (pk : G) :
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) (Option (ZMod p)) := do
  let Qro := (q + 1) * T
  let prog := toForgerLoop a pk B q none
  let ω ← ProbOracleComp.sample
    (@ProbOracleComp.sampleCoins _ _ _ ROMSignature.forgerSpecFintype prog)
  let trsVec ← ProbOracleComp.sample
    (OracleComp.replicateFin (q + Qro) (schnorrSimTranscript (p := p) g pk))
  let h ← ProbOracleComp.sample ($ᵗ (Fin (Qro + 1) → ZMod p))
  let h' ← ProbOracleComp.sample ($ᵗ (Fin (Qro + 1) → ZMod p))
  let det := ProbOracleComp.fixCoins prog ω
  let trs := List.ofFn trsVec
  let ((pos₁, out₁), qs₁) ← runForkPass g a pk det trs (List.ofFn h)
  match OracleComp.validIndex (Qro + 1) qs₁.length pos₁ with
  | none => return none
  | some j =>
    let ((pos₂, out₂), qs₂) ← runForkPass g a pk det trs (List.ofFn (Forking.splice j h h'))
    if OracleComp.validIndex (Qro + 1) qs₂.length pos₂ = some j ∧ h j ≠ h' j then
      return some ((out₁.response - out₂.response) / (out₁.challenge - out₂.challenge))
    else
      return none

/-- `schnorrForkExtractor` makes at most `2 * ((q + 1) * T)` external random-oracle queries
whenever `B` makes at most `T` queries per round. -/
public theorem isQueryBounded_schnorrForkExtractor {p q T : ℕ}
    [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    (g : G) {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (pk : G) :
    (schnorrForkExtractor g q T B a pk).IsQueryBounded (2 * ((q + 1) * T)) := by
  unfold schnorrForkExtractor
  have htwo : 0 + (0 + (0 + (0 + ((q + 1) * T + (q + 1) * T)))) = 2 * ((q + 1) * T) := by omega
  refine ((IsQueryBounded.sample _).bind fun ω =>
    (IsQueryBounded.sample _).bind fun trsVec =>
    (IsQueryBounded.sample _).bind fun h =>
    (IsQueryBounded.sample _).bind fun h' => ?_).mono htwo.le
  have hdet := ProbOracleComp.isCostBounded_fixCoins
    (isCostBounded_toForgerLoop_hash a pk hB q none) ω
  refine (isQueryBounded_runForkPass g a pk hdet (List.ofFn trsVec) (List.ofFn h)).bind
    fun ((pos₁, out₁), qs₁) => ?_
  dsimp only
  cases OracleComp.validIndex ((q + 1) * T + 1) qs₁.length pos₁ with
  | none => exact .pure none ((q + 1) * T)
  | some j =>
    refine ((isQueryBounded_runForkPass g a pk hdet (List.ofFn trsVec)
      (List.ofFn (Forking.splice j h h'))).bind (m := 0) fun ((pos₂, _), qs₂) => ?_).mono
      (m := (q + 1) * T) (by omega)
    dsimp only
    split_ifs
    · exact .pure _ 0
    · exact .pure _ 0

private theorem eval_replicateFin_simTranscript {p : ℕ} [NeZero p] [Module (ZMod p) G]
    (g pk : G) (k : ℕ) :
    ProbComp.eval (OracleComp.replicateFin k (schnorrSimTranscript (p := p) g pk)) =
      Probability.PMF.iid
        (SigmaProtocol.simulateConversation (schnorrSimulate (p := p) g) pk) k := by
  rw [OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_eq_piFin]
  simp only [eval_schnorrSimTranscript_eq_simulateConversation, Probability.PMF.piFin_const]

/-- Against any deterministic oracle `H0`, `schnorrForkExtractor` has the exact output law of
`Forking.fork` applied to `FiatShamir.forkingProgram` on `sliceForger a pk H0 q B`, postprocessed
by `extractForkResult`. -/
public theorem eval_run_schnorrForkExtractor_eq_fork {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    (g : G) (q T : ℕ) (B : SchnorrOnline Salt G M State p)
    (H₀ : SchnorrDomain Salt G M → ZMod p) (a : Salt) (pk : G) :
    ProbComp.eval ((schnorrForkExtractor g q T B a pk).run fun d => pure (H₀ d)) =
      (Forking.fork
        (FiatShamir.coins (schnorrSimulate (p := p) g)
          (sliceForger a pk H₀ q B) (q + (q + 1) * T) pk)
        (OracleComp.forkingAlgorithm (0 : ZMod p) ((q + 1) * T + 1)
          (FiatShamir.forkingProgram (sliceHashPoint M G)
            (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g)
            (sliceForger a pk H₀ q B)))).map extractForkResult := by
  let := ROMSignature.forgerSpecFintype (M := M) (Query := SchnorrDomain Salt G M)
    (Sig := G × ZMod p) (Digest := ZMod p)
  simp only [schnorrForkExtractor, Forking.fork, FiatShamir.coins, sliceForger, run_bind,
    run_sample, ProbComp.eval_bind, ProbOracleComp.eval_sampleCoins,
    eval_replicateFin_simTranscript, ProbComp.eval_uniform, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ω => congrArg (PMF.bind _) (funext fun trsVec =>
    congrArg (PMF.bind _) (funext fun h => congrArg (PMF.bind _) (funext fun h' => ?_))))
  simp only [run_runForkPass_eq, ProbComp.eval_pure, PMF.pure_bind, Forking.onTapes,
    OracleComp.forkingAlgorithm, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
    FiatShamir.forkingProgram]
  set r₁ := OracleComp.runWithAnswers (0 : ZMod p)
    (ForkingReduction.program (FiatShamir.signer (sliceHashPoint M G))
      (FiatShamir.check (sliceHashPoint M G)
        (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) pk)
      (OracleComp.substitute (routeSlice a pk H₀)
        (ProbOracleComp.fixCoins (toForgerLoop a pk B q none) ω))
      (List.ofFn trsVec)) (List.ofFn h)
  rcases r₁ with ⟨⟨pos₁, out₁⟩, qs₁⟩
  dsimp only
  cases hv : OracleComp.validIndex ((q + 1) * T + 1) qs₁.length pos₁ with
  | none => simp only [run_pure, ProbComp.eval_pure, extractForkResult]
  | some j =>
    simp only [run_bind, run_runForkPass_eq, pure_bind]
    have hstep : ∀ (P : Prop) (d₁ d₂ : Decidable P) (pos₂ : Option ℕ)
        (out₂ : ForkingReduction.Outcome M G (ZMod p) (ZMod p)) (qs₂ : List (G × M)),
        ProbComp.eval ((@ite (ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) _) P d₁
          (pure (some ((out₁.response - out₂.response) / (out₁.challenge - out₂.challenge))))
          (pure none)).run fun d => pure (H₀ d)) =
        PMF.pure (extractForkResult (@ite _ P d₂
          (some (j, ((pos₁, out₁), qs₁), ((pos₂, out₂), qs₂))) none)) :=
      fun P _ _ _ _ _ => by
        by_cases hc : P
        · simp only [ite_eq_left hc, run_pure, ProbComp.eval_pure, extractForkResult]
        · simp only [ite_eq_right hc, run_pure, ProbComp.eval_pure, extractForkResult]
    exact hstep _ _ _ _ _ _

/-- **Extractor soundness.** Over prime `p`, every witness `some sk'` in the support of
`schnorrForkExtractor g q T B a pk` against any deterministic oracle `H0` satisfies
`sk' * g = pk`. -/
public theorem schnorrForkExtractor_sound {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    (g : G) (q T : ℕ) (B : SchnorrOnline Salt G M State p)
    (H₀ : SchnorrDomain Salt G M → ZMod p) (a : Salt) (pk : G) {sk' : ZMod p}
    (hmem : some sk' ∈
      (ProbComp.eval ((schnorrForkExtractor g q T B a pk).run fun d => pure (H₀ d))).support) :
    sk' • g = pk := by
  rw [eval_run_schnorrForkExtractor_eq_fork, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨res, hres, heq⟩
  rcases res with _ | ⟨j, ⟨⟨pos₁, out₁⟩, qs₁⟩, ⟨⟨pos₂, out₂⟩, qs₂⟩⟩
  · simp [extractForkResult] at heq
  · simp only [extractForkResult, Option.some.injEq] at heq
    obtain ⟨⟨y, _, _⟩, hs, hpt, hne, hv₁, hv₂⟩ := ForkingReduction.exists_of_mem_support_fork
      (FiatShamir.signer (sliceHashPoint M G))
      (fun (s : G × _ × _) => FiatShamir.check (sliceHashPoint M G)
        (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) s.1)
      (fun _ => FiatShamir.rejectsProgrammed (sliceHashPoint M G) _ _)
      (fun (y', ω, _) => (sliceForger a pk H₀ q B).forge y' ω)
      (fun (_, _, trs) => trs) hres
    simp only [FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs
    rcases hs with ⟨_, -, _, -, hy, -, -⟩
    dsimp only at hv₁ hv₂
    rw [hy] at hv₁ hv₂
    have hR : out₁.commitment = out₂.commitment :=
      congrArg Prod.snd ((sliceHashPoint M G).injective hpt)
    have ha₁ : out₁.response • g = out₁.commitment + out₁.challenge • pk := by
      simpa [FiatShamir.check, SigmaProtocol.Accepts, SigmaProtocol.schnorr_accepts_iff] using
        (SigmaProtocol.schnorr_accepts_iff.mp hv₁)
    have ha₂ : out₂.response • g = out₁.commitment + out₂.challenge • pk := by
      rw [hR]
      simpa [FiatShamir.check, SigmaProtocol.Accepts, SigmaProtocol.schnorr_accepts_iff] using
        (SigmaProtocol.schnorr_accepts_iff.mp hv₂)
    exact heq ▸ schnorr_extract_smul g pk out₁.commitment out₁.response out₂.response hne ha₁ ha₂

/-- Forking discrete-logarithm experiment for salted Schnorr signatures: samples a uniform public
salt `a <- Salt` and uniform secret key `sk <- ZMod p`, runs the secret-key-free extractor
`schnorrForkExtractor g q T B a (sk * g)`, and accepts iff it returns `some sk'` with
`sk' * g = sk * g`.

This experiment directly embeds the proof-built `schnorrForkExtractor` (bounded to
`2 * ((q + 1) * T)` external oracle queries, with no PPT/TM runtime certificate); bounds assuming
an upper bound on this experiment are therefore conditional reduction steps rather than standalone
computational discrete-logarithm security theorems. -/
@[expose] public noncomputable def saltedSchnorrForkDLogExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [DecidableEq M]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (g : G) (q T : ℕ)
    (B : SchnorrOnline Salt G M State p) :
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ ZMod p)
  let pk := sk • g
  match ← schnorrForkExtractor g q T B a pk with
  | none => return false
  | some sk' => return decide (sk' • g = pk)

/-- `saltedSchnorrForkDLogExperiment p g q T` makes at most `2 * ((q + 1) * T)` external
random-oracle queries whenever `B` makes at most `T` queries per round. -/
public theorem isQueryBounded_saltedSchnorrForkDLogExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [DecidableEq M]
    {p q T : ℕ} [Fact p.Prime] [Module (ZMod p) G] (g : G)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSchnorrForkDLogExperiment p g q T B).IsQueryBounded (2 * ((q + 1) * T)) := by
  unfold saltedSchnorrForkDLogExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod p)).bind fun sk =>
      (isQueryBounded_schnorrForkExtractor g hB a (sk • g)).bind (m := 0) fun res => ?_).mono
    (by omega)
  cases res with
  | none => exact .pure false 0
  | some _ => exact .pure _ 0

/-! ### Zero-Query (`T = 0`) Forking Bound -/

private theorem response_eq_of_zero_hashCost {p : ℕ} [NeZero p] [Module (ZMod p) G]
    [DecidableEq G] [DecidableEq M] (g pk : G)
    {A : OracleComp (ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p)) (M × (G × ZMod p))}
    (hA : OracleComp.IsCostBounded ROMSignature.hashCost A 0)
    (trs : List (G × ZMod p × ZMod p)) :
    ∃ z : ZMod p, ∀ answers,
      (let ((_, out), _) := OracleComp.runWithAnswers (0 : ZMod p)
        (ForkingReduction.program (FiatShamir.signer (sliceHashPoint M G))
          (FiatShamir.check (sliceHashPoint M G)
            (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod p)) g) pk) A trs) answers
      out.response) = z := by
  have hhandler : ∀ (r : M ⊕ G × M)
      (st : ForkingReduction.State (G × M) (ZMod p) M (G × ZMod p × ZMod p)),
      ((ForkingReduction.handler (FiatShamir.signer (sliceHashPoint M G)) r).run st).IsQueryBounded
        (ROMSignature.hashCost r)
    | .inl _, _ => .pure _ _
    | .inr x, st => by
      cases hl : List.lookup x st.table with
      | none =>
        simp only [ForkingReduction.handler, StateT.run, hl]
        exact .liftBind _ _ 0 fun _ => .pure _ 0
      | some _ =>
        simp only [ForkingReduction.handler, StateT.run, hl]
        exact .pure _ _
  have hbody := hA.run_interpret hhandler ⟨[], [], 0, trs⟩
  obtain ⟨⟨⟨m, R, z⟩, st⟩, hpure⟩ := OracleComp.exists_eq_pure_of_isQueryBounded_zero hbody
  refine ⟨z, fun answers => ?_⟩
  simp only [ForkingReduction.program, hpure, pure_bind, ForkingReduction.finish]
  cases hl : List.lookup (sliceHashPoint M G (m, R)) st.table with
  | none => simp [FiatShamir.check, hl, ForkingReduction.verdict]
  | some _ => simp [FiatShamir.check, hl, ForkingReduction.verdict]

private theorem eq_zero_of_mem_support_zero_queries {p q : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [DecidableEq M]
    {g : G} (hg : g ≠ 0) {B : SchnorrOnline Salt G M State p}
    (hB : ∀ c, (B c).IsQueryBounded 0)
    (H₀ : SchnorrDomain Salt G M → ZMod p) (a : Salt) (sk : ZMod p) {sk' : ZMod p}
    (hmem : some sk' ∈ (ProbComp.eval
      ((schnorrForkExtractor g q 0 B a (sk • g)).run fun d => pure (H₀ d))).support) :
    sk = 0 := by
  have hsound := schnorrForkExtractor_sound g q 0 B H₀ a (sk • g) hmem
  rw [eval_run_schnorrForkExtractor_eq_fork, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨res, hres, heq⟩
  rcases res with _ | ⟨j, ⟨⟨pos₁, out₁⟩, qs₁⟩, ⟨⟨pos₂, out₂⟩, qs₂⟩⟩
  · simp [extractForkResult] at heq
  · obtain ⟨⟨y, ω, trs⟩, -, h, h', -, -, hout₁, hout₂, -⟩ := OracleComp.mem_support_fork hres
    have hcost : OracleComp.IsCostBounded ROMSignature.hashCost
        ((sliceForger a (sk • g) H₀ q B).forge y ω) 0 := by
      simpa using (callBounded_sliceForger a (sk • g) H₀ hB y ω).2
    obtain ⟨z, hz⟩ := response_eq_of_zero_hashCost g y hcost trs
    dsimp only [FiatShamir.forkingProgram] at hout₁ hout₂
    have hz₁ : out₁.response = z := by simpa only [← hout₁] using hz (List.ofFn h)
    have hz₂ : out₂.response = z := by simpa only [← hout₂] using hz (List.ofFn h')
    simp only [extractForkResult, Option.some.injEq, hz₁, hz₂, sub_self, zero_div] at heq
    rw [← heq, zero_smul] at hsound
    exact (smul_eq_zero.mp hsound.symm).resolve_right hg

/-- For every zero-query (`T = 0`) online adversary `B`, every `P`-bit-fixing oracle `O`, and every
signing budget `q`, `saltedSchnorrForkDLogExperiment p g q 0 B` succeeds with probability at most
`1 / p` (a zero-query adversary's response cannot depend on the challenge tape, so a fork forces
`sk = 0`). -/
public theorem succProbability_saltedSchnorrForkDLogExperiment_zero_queries_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    {p P q : ℕ} [Fact p.Prime] [Module (ZMod p) G] {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P)
    (B : SchnorrOnline Salt G M State p) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedSchnorrForkDLogExperiment p g q 0) B) : ℝ) ≤
      1 / (p : ℝ) := by
  have hle : bfromGame O (saltedSchnorrForkDLogExperiment p g q 0) B true ≤ (p : ℝ≥0∞)⁻¹ := by
    simp only [bfromGame, evalAgainstOracle, saltedSchnorrForkDLogExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Probability.PMF.bind_apply_le_on_support _ fun H₀ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun a _ => ?_
    calc ((PMF.uniformOfFintype (ZMod p)).bind fun sk =>
          (ProbComp.eval ((schnorrForkExtractor g q 0 B a (sk • g)).run fun d => pure (H₀ d))).bind
            fun res => ProbComp.eval ((match res with
              | none => pure false
              | some sk' => pure (decide (sk' • g = sk • g)) :
                ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) Bool).run
              fun d => pure (H₀ d))) true
        ≤ ((PMF.uniformOfFintype (ZMod p)).bind fun sk => PMF.pure (decide (sk = 0))) true := by
          refine Probability.PMF.bind_apply_mono_on_support _ _ fun sk _ =>
            Probability.PMF.bind_apply_le_on_support _ fun res hres => ?_
          cases res with
          | none => simp
          | some sk' =>
            have hsk := eq_zero_of_mem_support_zero_queries hg hB H₀ a sk hres
            simp only [hsk, decide_true, PMF.pure_apply, ↓reduceIte]
            exact PMF.coe_le_one _ _
      _ = (p : ℝ≥0∞)⁻¹ := by
          rw [PMF.bind_apply, tsum_eq_single (0 : ZMod p)]
          · simp [PMF.uniformOfFintype_apply, ZMod.card]
          · intro sk hsk
            simp [hsk]
  rw [Game.coe_succProbability, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))) hle

end Extractor

end Cslib.Crypto.AIROM.SaltedSchnorr
