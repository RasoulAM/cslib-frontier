/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Hybrids
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation.Log
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Decoupling the implicit-rejection seed of `FO-notbot`

In Figure 12 of [HofheinzHoevelmannsKiltz2017], implicit rejection reads `H(s, c)` from the
ordinary key-derivation oracle at the secret fallback seed `s`. As in the first hop of Theorem 3.4
(§3.2.2, Figure 13), replace those rejection keys by an independent table `Hfb c`.

Fix the keys, coin table and challenge ciphertext. Among the entries `H(s, c)`, resample exactly
those for rejected ciphertexts other than the challenge. Thus real and hybrid decapsulation
agree for every request, including a ciphertext that decrypts to `s`; the challenge also keeps
its original key. A direct hash query at the seed can reveal the substitution. The hybrid ignores
the seed, so at most `qH` queries hit it with probability at most `qH * p` when the largest seed
probability is `p`.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.advantage_eagerIndCcaGame_eagerFbGame_le`:
  the advantage between `eagerIndCcaGame` and `eagerFbGame` is at most `qH * p`.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version dated
  2 November 2021).
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto

open Probability
open Probability.PMF
open scoped ENNReal NNReal

variable {PK SK M R CT K : Type}

namespace Scheme

/-! ### Splitting the key-derivation table at the seed -/

/-- Use the independent table on eligible entries of the seed row. -/
private def fbTable [DecidableEq M] (eligible : CT → Bool) (s : M) (H : Bool × M × CT → K)
    (Hfb : CT → K) : Bool × M × CT → K :=
  fun x => if x.1 = false ∧ x.2.1 = s ∧ eligible x.2.2 then Hfb x.2.2 else H x

/-- Resampling any fixed subset of the seed row preserves the product law. -/
private theorem pi_eq_bind_map_fbTable [DecidableEq M] [Fintype M] [Fintype CT] [Finite K]
    (κ : PMF K) (eligible : CT → Bool) (s : M) :
    pi (fun _ : Bool × M × CT => κ) =
      (pi fun _ : Bool × M × CT => κ).bind fun H =>
        (pi fun _ : CT => κ).map (fbTable eligible s H) :=
  pi_eq_bind_map_resample_injOn κ
    (fun x : Bool × M × CT => x.1 = false ∧ x.2.1 = s ∧ eligible x.2.2)
    (fun x : Bool × M × CT => x.2.2) fun ⟨_, _, _⟩ h₁ ⟨_, _, _⟩ h₂ hc => by
      simp_all

/-! ### The two oracles agree until the seed is queried -/

/-- Message component emitted by an `H`-query (empty for `G` and `decaps`). -/
private def logM : ROQuery M CT → List M
  | .H (_, m, _) => [m]
  | .G _ | .decaps _ => []

variable [DecidableEq CT]

section DecidableMessages

variable [DecidableEq M]

/-- Only rejected, unpunctured ciphertexts use a fallback key. -/
private def usesFallback (S : Scheme PK SK M R CT K) (G : M → R) (pk : PK) (sk : SK)
    (cStar c : CT) : Bool :=
  decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)

/-- Both handlers agree on decapsulation and on public hash queries away from the seed. -/
private theorem eagerHandler_fbTable (S : Scheme PK SK M R CT K) (G : M → R)
    (H : Bool × M × CT → K) (Hfb : CT → K) (pk : PK) (sk : SK) (s : M) (cStar : CT)
    (q : ROQuery M CT) (hq : ∀ x, q = .H x → x.2.1 ≠ s) :
    S.eagerHandler G (fbTable (S.usesFallback G pk sk cStar) s H Hfb) ⟨sk, pk, s⟩ cStar q =
      S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ cStar q := by
  cases q with
  | G m => rfl
  | H x => simp [eagerHandler, eagerFbHandler, fbTable, hq x rfl]
  | decaps c =>
    simp only [eagerHandler, eagerFbHandler, decapsNotBot_eq, ROQuery.dispatch]
    by_cases hc : c = cStar
    · simp [hc]
    · cases hdec : decT S.pke G pk sk c <;> simp [hc, hdec, usesFallback, fbTable]

/-! ### One run of each game -/

/-- The adversary's run in `eagerIndCcaGame` once all randomness is fixed, with its
rejection entries resampled using `Hfb`. -/
private noncomputable def runReal (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K)
    (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R) (H : Bool × M × CT → K) (Hfb : CT → K)
    (m : M) (kRand : K) : PMF Bool :=
  let c := encT S.pke G pk m
  let H' := fbTable (S.usesFallback G pk sk c) s H Hfb
  OracleComp.interpret (S.eagerHandler G H' ⟨sk, pk, s⟩ c)
    (A ⟨pk, c, if b then kRand else H (false, m, c)⟩)

/-- The adversary's run in `eagerFbGame` once all randomness is fixed. -/
private noncomputable def runFb (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K)
    (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R) (H : Bool × M × CT → K) (Hfb : CT → K)
    (m : M) (kRand : K) : PMF Bool :=
  OracleComp.interpret (S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ (encT S.pke G pk m))
    (A ⟨pk, encT S.pke G pk m, if b then kRand else H (false, m, encT S.pke G pk m)⟩)

/-- The logged run of `eagerFbGame`; the oracle ignores the fallback seed, set here to `m`. -/
private noncomputable def logRunFb (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K)
    (b : Bool) (pk : PK) (sk : SK) (G : M → R) (H : Bool × M × CT → K) (Hfb : CT → K)
    (m : M) (kRand : K) : PMF (Bool × List M) :=
  (OracleComp.interpret
    (OracleComp.traceHandler (S.eagerFbHandler G H Hfb ⟨sk, pk, m⟩ (encT S.pke G pk m))
      fun q _ => logM q)
    (A ⟨pk, encT S.pke G pk m, if b then kRand else H (false, m, encT S.pke G pk m)⟩)).run []

/-- Whether the logged run of `eagerFbGame` queries `H` at the seed `s`. -/
private noncomputable def hitSeed (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K)
    (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R) (H : Bool × M × CT → K) (Hfb : CT → K)
    (m : M) (kRand : K) : PMF Bool :=
  (S.logRunFb A b pk sk G H Hfb m kRand).map fun x => decide (s ∈ x.2)

private theorem closeTo_runReal_runFb (S : Scheme PK SK M R CT K)
    (A : ROAdversary PK M R CT K) (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R)
    (H : Bool × M × CT → K) (Hfb : CT → K) (m : M) (kRand : K) :
    CloseTo (S.runReal A b pk sk s G H Hfb m kRand) (S.runFb A b pk sk s G H Hfb m kRand)
      (S.hitSeed A b pk sk s G H Hfb m kRand true) := by
  set c := encT S.pke G pk m
  set prog := A ⟨pk, c, if b then kRand else H (false, m, c)⟩
  have h := OracleComp.identicalUntilBad_traceHandler
    (S.eagerHandler G (fbTable (S.usesFallback G pk sk c) s H Hfb) ⟨sk, pk, s⟩ c)
    (S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ c) (fun q _ => logM q) (s ∈ ·) (fun h hs => h hs)
    fun q _ hq => by
      rw [eagerHandler_fbTable S G H Hfb pk sk s c q fun ⟨_, _, _⟩ hx hs =>
        hq (by simpa [hx, logM] using hs.symm)]
  have hclose := (h.closeTo_run prog []).map Prod.fst
  have hdrop (o : ∀ q, PMF (ROResp R K q)) :
      ((OracleComp.interpret (OracleComp.traceHandler o fun q _ => logM q) prog).run []).map
        Prod.fst = OracleComp.interpret o prog :=
    OracleComp.map_fst_run_interpret_log o (fun q l => logM q ++ l) prog []
  rw [hdrop, hdrop, h.bad_eq] at hclose
  exact hclose.mono (le_of_eq (by rw [hitSeed, map_decide_apply_true]; rfl))

/-! ### Averaging over the randomness -/

/-- Average of `F` over the randomness of `eagerFbGame`: keys, seed, `G`, `H`, `Hfb`, challenge
message and random key. -/
private noncomputable def expect (S : Scheme PK SK M R CT K) [Fintype M] [Finite R] [Fintype CT]
    [Finite K]
    (F : PK → SK → M → (M → R) → (Bool × M × CT → K) → (CT → K) → M → K → PMF Bool) :
    PMF Bool :=
  (ProbComp.eval S.pke.keyGen).bind fun ks =>
  (ProbComp.eval S.sampleMsg).bind fun s =>
  S.coinTable.bind fun G =>
  (S.keyTable (Bool × M × CT)).bind fun H =>
  (S.keyTable CT).bind fun Hfb =>
  (ProbComp.eval S.sampleMsg).bind fun m =>
  (ProbComp.eval S.sampleKey).bind fun kRand => F ks.1 ks.2 s G H Hfb m kRand

omit [DecidableEq M] [DecidableEq CT] in
private theorem closeTo_expect [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K)
    (F₁ F₂ F₃ : PK → SK → M → (M → R) → (Bool × M × CT → K) → (CT → K) → M → K → PMF Bool)
    (h : ∀ pk sk s G H Hfb m kRand,
      CloseTo (F₁ pk sk s G H Hfb m kRand) (F₂ pk sk s G H Hfb m kRand)
        (F₃ pk sk s G H Hfb m kRand true)) :
    CloseTo (S.expect F₁) (S.expect F₂) (S.expect F₃ true) := by
  simp only [expect]
  iterate 7
    rw [PMF.bind_apply]
    refine CloseTo.bind_right_tsum _ fun _ _ => ?_
  exact h _ _ _ _ _ _ _ _

/-- The run of `eagerFbGame` queries `H` at the independent seed with probability at most
`qH * p`. -/
private theorem expect_hitSeed_le [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) {qG qH : ℕ}
    (hq : ROQueryBounds A qG qH) {p : ℝ≥0} (hp : ∀ m, ProbComp.eval S.sampleMsg m ≤ p)
    (b : Bool) : S.expect (S.hitSeed A b) true ≤ qH * p := by
  refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
  iterate 5
    rw [PMF.bind_comm (ProbComp.eval S.sampleMsg)]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
  dsimp only [hitSeed, PMF.map]
  rw [PMF.bind_comm (ProbComp.eval S.sampleMsg)]
  refine Probability.PMF.bind_apply_le_on_support _ fun x hx => ?_
  have hlen : x.2.length ≤ qH := by
    simpa using OracleComp.length_le_of_mem_support_traceHandler (hq _).2 _ (fun q _ => logM q)
      (fun q _ => by cases q <;> simp [logM]) hx
  have hμ : ∀ s, ((ProbComp.eval S.sampleMsg).map id) s ≤ p := fun s => by
    rw [PMF.map_id]; exact hp s
  calc ((ProbComp.eval S.sampleMsg).map fun s => decide (s ∈ x.2)) true
      ≤ (ProbComp.eval S.sampleMsg).toOuterMeasure {a | ∃ e ∈ x.2.map (·, ()), e.1 = id a} :=
        map_apply_le_toOuterMeasure _ _ _ fun a _ ha => by simpa using ha
    _ ≤ (x.2.map (·, ())).length * p := RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hμ _
    _ ≤ qH * p := by
        rw [List.length_map]
        gcongr

omit [DecidableEq M] in
private theorem eagerFbGame_eq_expect [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) (b : Bool) :
    S.eagerFbGame A b = S.expect (S.runFb A b) := by
  simp only [eagerFbGame, expect, coinTable, keyTable, keyGenNotBot, encapsNotBot, encapsBot,
    pmf_norm]
  peel_binds keys
  rfl

private theorem eagerIndCcaGame_eq_expect [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) (b : Bool) :
    S.eagerIndCcaGame A b = S.expect (S.runReal A b) := by
  simp only [eagerIndCcaGame, expect, coinTable, keyTable, keyGenNotBot, encapsNotBot, encapsBot,
    pmf_norm]
  peel_binds keys s G
  -- Fix the challenge before selecting the table entries used by rejection.
  pmf_hoist (ProbComp.eval S.sampleMsg)
  peel_binds m
  conv_lhs =>
    rw [pi_eq_bind_map_fbTable _ (S.usesFallback G keys.1 keys.2 (encT S.pke G keys.1 m)) s,
      PMF.bind_bind]
  peel_binds H
  rw [PMF.bind_map]
  peel_binds Hfb
  simp [runReal, fbTable, usesFallback]

end DecidableMessages

/-- **Hop 1 of the ROM IND-CCA proof for `FO-notbot`** (the first game hop in the proof of the
§3.2.2 IND-CCA theorem for `U-notbot` in [HofheinzHoevelmannsKiltz2017]): replacing the
implicit-rejection keys `H(s, c)` by an independent table `Hfb c` changes the output
distribution by at most `qH * p`, where `qH` bounds the adversary's `H`-queries and `p` bounds the
point probabilities of the seed sampler `S.sampleMsg`. -/
theorem advantage_eagerIndCcaGame_eagerFbGame_le [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) {qG qH : ℕ}
    (hq : ROQueryBounds A qG qH) {p : ℝ≥0} (hp : ∀ m, ProbComp.eval S.sampleMsg m ≤ p)
    (b : Bool) :
    (Game.advantage (S.eagerIndCcaGame A b) (S.eagerFbGame A b) : ℝ) ≤ qH * (p : ℝ) := by
  classical
  rw [eagerIndCcaGame_eq_expect, eagerFbGame_eq_expect]
  have hclose := Game.closeTo_iff_coe_advantage_le.mp <|
    (S.closeTo_expect _ _ _ (S.closeTo_runReal_runFb A b)).mono (S.expect_hitSeed_le A hq hp b)
  ennreal_to_real at hclose
  exact hclose

end Scheme

end Cslib.Crypto.Protocols.FujisakiOkamoto
