/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Hybrids
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PRHL

/-!
# Lazy/eager equivalence of the coupled `FO-notbot` game

The lazy coupled game `Scheme.coupledGame` of
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Hybrids` answers `G`, the ciphertext
table `Hq` and the raw table `Hraw` lazily on the three caches of `SimState`. This module proves
that it has the same output distribution as the eager coupled game `Scheme.eagerCoupledGame`, a
step in the IND-CCA proof for `FO-notbot` of [HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604,
full version dated 2 November 2021, §3.1 and §3.2.2).

The three lazy tables are one lazy random oracle `coupledLazyOracle` on the joined interface
`CoupledSpec`, read on the joined cache `SimState.coupledCache`, and every query of a filtered
coupled game is the oracle program `coupledProgram` over it (`coupledFilterHandler_eq_interpret`).
So `RandomOracle.eval_run_interpret_eq_complete_bind` replaces the three caches by complete tables
in one step, `RandomOracle.bind_complete_sum` splits the completed table into `G`, `Hraw` and `Hq`,
and `interpret_coupledProgram` reads the program on those tables. The same API serves the
approximate lazy/eager hop of `FO^⊥` (`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Bot`),
whose decapsulation filter depends on the cache.

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.CoupledSpec`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.SimState.coupledCache`: the joined random-oracle
  interface of the coupled games and the joined cache of a `SimState`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.coupledProgram`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.coupledLazyOracle`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.coupledDistribution`: the coupled game's queries
  as programs over the joined oracle, its lazy implementation and its sampling distributions.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.coupledFilterHandler_eq_interpret`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eval_coupledLazyOracle_map_coupledCache`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.interpret_coupledProgram`: every filtered coupled
  handler is `coupledProgram` against a lazy random oracle on the joined cache, and on a complete
  table it reads `G`, `coupledH` and `Hq`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eval_coupledFilterGame_eq_bind_query`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eagerCoupled_eq_bind_complete_query`: common
  outer-draw normal forms for lazy and eager coupled games, shared by `FO-notbot` and `FO^⊥`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eval_coupledGame_eq_eagerCoupledGame`: the lazy
  coupled game and the eager coupled game have the same output distribution.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version dated
  2 November 2021).
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto

open Probability
open Probability.PMF
open scoped Cslib

variable {PK SK M R CT K : Type}

/-- The random oracles `G : M → R`, `Hraw : Bool × M × CT → K` and `Hq : CT → K` of the coupled
game as one interface. -/
abbrev CoupledSpec (M R CT K : Type) :=
  ((fun _ : M => R) ⊕ₒ (fun _ : Bool × M × CT => K)) ⊕ₒ (fun _ : CT => K)

/-- The joined cache represented by the three list caches `gCache`, `hCache` and `hqCache` of a
`SimState`. -/
abbrev SimState.coupledCache [DecidableEq M] [DecidableEq CT] (st : SimState M R CT K) :
    RandomOracle.Cache (CoupledSpec M R CT K) :=
  RandomOracle.Cache.sum
    (RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) (RandomOracle.ofList st.hCache))
    (RandomOracle.ofList st.hqCache)

namespace Scheme

variable [DecidableEq M] [DecidableEq CT]

/-- Each query of a coupled game as a program over its random oracles: `G` is forwarded, `H` runs
the coupled key derivation `coupledH`, and decapsulation of `c ≠ cStar` reads `Hq c` when
`accept c` holds and answers `none` otherwise. -/
def coupledProgram (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (cStar : CT)
    (accept : CT → Bool) : (q : ROQuery M CT) → OracleComp (CoupledSpec M R CT K) (ROResp R K q) :=
  ROQuery.dispatch (fun m => OracleComp.query (spec := CoupledSpec M R CT K) (.inl (.inl m)))
    (fun
      | (false, m, c) => do
        let r : R ← OracleComp.query (spec := CoupledSpec M R CT K) (.inl (.inl m))
        if S.pke.encDet pk m r = c ∧ S.pke.dec sk c = some m then
          OracleComp.query (spec := CoupledSpec M R CT K) (.inr c)
        else
          OracleComp.query (spec := CoupledSpec M R CT K) (.inl (.inr (false, m, c)))
      | (true, m, c) => OracleComp.query (spec := CoupledSpec M R CT K) (.inl (.inr (true, m, c))))
    (fun c => cond (accept c)
      (do
        let k ← OracleComp.query (spec := CoupledSpec M R CT K) (.inr c)
        return some k)
      (return none))
    cStar

/-- The lazy random oracles `G`, `Hraw` and `Hq` of the coupled games on the caches of
`SimState`. -/
abbrev coupledLazyOracle (S : Scheme PK SK M R CT K) :
    (q : (M ⊕ (Bool × M × CT)) ⊕ CT) →
      StateT (SimState M R CT K) ProbComp (CoupledSpec M R CT K q) :=
  OracleComp.sumHandler
    (OracleComp.sumHandler (simHashG S.pke.sampleCoins) (simHashHRaw S.sampleKey))
    (simHashHq S.sampleKey)

/-- The sampling distributions of the coupled games' random oracles. -/
noncomputable abbrev coupledDistribution (S : Scheme PK SK M R CT K) :
    (q : (M ⊕ (Bool × M × CT)) ⊕ CT) → PMF (CoupledSpec M R CT K q) :=
  OracleComp.sumHandler
    (OracleComp.sumHandler (fun _ => ProbComp.eval S.pke.sampleCoins)
      (fun _ => ProbComp.eval S.sampleKey))
    (fun _ => ProbComp.eval S.sampleKey)

/-- Each lazy oracle call, read on the joined cache, is a lazy call of the joined oracle. -/
theorem eval_coupledLazyOracle_map_coupledCache (S : Scheme PK SK M R CT K)
    (q : (M ⊕ (Bool × M × CT)) ⊕ CT) (st : SimState M R CT K) :
    (ProbComp.eval (S.coupledLazyOracle q st)).map (fun z => (z.1, z.2.coupledCache)) =
      RandomOracle.answer S.coupledDistribution q st.coupledCache := by
  rcases q with (m | x) | c
  · rw [SimState.coupledCache, RandomOracle.answer_sum_inl, RandomOracle.answer_sum_inl,
      PMF.map_comp]
    exact RandomOracle.eval_zoom_memoize_map (fun st : SimState M R CT K => st.gCache)
      (fun st g => { st with gCache := g }) S.pke.sampleCoins m st id SimState.coupledCache
      (fun g => .sum (.sum g (RandomOracle.ofList st.hCache)) (RandomOracle.ofList st.hqCache))
      fun _ => rfl
  · rw [SimState.coupledCache, RandomOracle.answer_sum_inl, RandomOracle.answer_sum_inr,
      PMF.map_comp]
    exact RandomOracle.eval_zoom_memoize_map (fun st : SimState M R CT K => st.hCache)
      (fun st h => { st with hCache := h }) S.sampleKey x st id SimState.coupledCache
      (fun h => .sum (.sum (RandomOracle.ofList st.gCache) h) (RandomOracle.ofList st.hqCache))
      fun _ => rfl
  · rw [SimState.coupledCache, RandomOracle.answer_sum_inr]
    exact RandomOracle.eval_zoom_memoize_map SimState.hqCache
      (fun st q => { st with hqCache := q }) S.sampleKey c st id SimState.coupledCache
      (fun q => .sum (.sum (RandomOracle.ofList st.gCache) (RandomOracle.ofList st.hCache)) q)
      fun _ => rfl

/-- `coupledFilterHandler d` interprets `coupledProgram`, with the decapsulation filter read on
the current `G` cache, against the lazy oracles on `SimState`. -/
theorem coupledFilterHandler_eq_interpret (S : Scheme PK SK M R CT K)
    (d : List (M × R) → CT → Bool) (pk : PK) (sk : SK) (cStar : CT) (q : ROQuery M CT)
    (st : SimState M R CT K) :
    S.coupledFilterHandler d pk sk cStar q st =
      (OracleComp.interpret S.coupledLazyOracle
        (S.coupledProgram pk sk cStar (d st.gCache) q)).run st := by
  cases q with
  | G m => exact congrFun (OracleComp.interpret_query S.coupledLazyOracle (.inl (.inl m))).symm st
  | H x =>
    refine congrFun ?_ st
    rcases x with ⟨_ | _, m, c⟩
    · simp only [coupledFilterHandler, simFilterDispatch, coupledHashH, coupledProgram,
        ROQuery.dispatch, interp_norm]
      refine congrArg (simHashG S.pke.sampleCoins m >>= ·) (funext fun r => ?_)
      split_ifs <;> exact (OracleComp.interpret_query _ _).symm
    · exact (OracleComp.interpret_query S.coupledLazyOracle (.inl (.inr (true, m, c)))).symm
  | decaps c =>
    by_cases hc : c = cStar
    · simp only [coupledFilterHandler, simFilterDispatch, coupledProgram, ROQuery.dispatch, hc,
        ↓reduceIte, OracleComp.interpret_pure]
      rfl
    · simp only [coupledFilterHandler, simFilterDispatch, coupledProgram, ROQuery.dispatch, hc,
        ↓reduceIte, filterDecaps]
      cases d st.gCache c <;>
        simp only [Bool.cond_true, Bool.cond_false, interp_norm] <;> rfl

/-- Answering the coupled oracles from a complete table `T` turns `coupledProgram` into the
stateless dispatcher that reads `G`, `coupledH` and, for accepted ciphertexts, `Hq` from `T`. -/
theorem interpret_coupledProgram (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (cStar : CT)
    (accept : CT → Bool) (T : (q : (M ⊕ (Bool × M × CT)) ⊕ CT) → CoupledSpec M R CT K q)
    (q : ROQuery M CT) :
    OracleComp.interpret (fun q => PMF.pure (T q)) (S.coupledProgram pk sk cStar accept q) =
      ROQuery.dispatch (fun m => PMF.pure (T (.inl (.inl m))))
        (fun x => PMF.pure (S.coupledH (fun m => T (.inl (.inl m))) (fun c => T (.inr c))
          (fun x => T (.inl (.inr x))) pk sk x))
        (fun c => PMF.pure (cond (accept c) (some (T (.inr c))) none)) cStar q := by
  cases q with
  | G m => exact OracleComp.interpret_query (fun q => PMF.pure (T q)) (.inl (.inl m))
  | H x =>
    rcases x with ⟨_ | _, m, c⟩
    · simp only [coupledH, coupledProgram, ROQuery.dispatch, interp_norm, pmf_norm]
      split_ifs <;> exact OracleComp.interpret_query _ _
    · exact OracleComp.interpret_query (fun q => PMF.pure (T q)) (.inl (.inr (true, m, c)))
  | decaps c =>
    by_cases hc : c = cStar
    · simp [coupledProgram, hc]
    · simp only [coupledProgram, ROQuery.dispatch, hc, ↓reduceIte]
      cases accept c <;>
        simp only [Bool.cond_true, Bool.cond_false, interp_norm, pmf_norm]

/-- Running a program under `coupledHandler` has the law of completing the three caches into
tables `G`, `Hraw` and `Hq` and running it under `eagerCoupledHandler`. -/
private theorem eval_run_coupledHandler_eq_eager [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (cStar : CT) {α : Type}
    (prog : OracleComp (ROResp (M := M) (CT := CT) R K) α) (st : SimState M R CT K) :
    (ProbComp.eval ((OracleComp.interpret (S.coupledHandler pk sk cStar) prog).run st)).map
        Prod.fst =
      (RandomOracle.complete (fun _ => ProbComp.eval S.pke.sampleCoins)
          (RandomOracle.ofList st.gCache)).bind fun G =>
        (RandomOracle.complete (fun _ => ProbComp.eval S.sampleKey)
            (RandomOracle.ofList st.hCache)).bind fun Hraw =>
          (RandomOracle.complete (fun _ => ProbComp.eval S.sampleKey)
              (RandomOracle.ofList st.hqCache)).bind fun Hq =>
            OracleComp.interpret (S.eagerCoupledHandler G Hq Hraw pk sk cStar) prog := by
  have himpl : S.coupledHandler pk sk cStar = fun q =>
      OracleComp.interpret S.coupledLazyOracle (S.coupledProgram pk sk cStar (fun _ => true) q) :=
    funext fun q => funext fun st =>
      S.coupledFilterHandler_eq_interpret (fun _ _ => true) pk sk cStar q st
  simp only [himpl, ← OracleComp.interpret_interpret]
  rw [RandomOracle.eval_run_interpret_eq_complete_bind S.coupledDistribution S.coupledLazyOracle
      SimState.coupledCache S.eval_coupledLazyOracle_map_coupledCache,
    ← RandomOracle.bind_complete_sum, ← RandomOracle.bind_complete_sum]
  congr 1 with T : 1
  rw [OracleComp.interpret_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext (S.interpret_coupledProgram pk sk cStar (fun _ => true) T))

/-- Outer-draw normal form of `coupledFilterGame`: folding the initial `coupledHashH` call into a
leading `H(false, m*, c*)` query of the interpreted program from `{ gCache := [(m*, r*)] }`. -/
theorem eval_coupledFilterGame_eq_bind_query (S : Scheme PK SK M R CT K)
    (d : PK → SK → List (M × R) → CT → Bool) (A : ROAdversary PK M R CT K) (b : Bool) :
    ProbComp.eval (S.coupledFilterGame d A b) =
      (ProbComp.eval S.pke.keyGen).bind fun keys =>
      (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
      (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := S.pke.encDet keys.1 mStar rStar
        (ProbComp.eval ((OracleComp.interpret
          (S.coupledFilterHandler (d keys.1 keys.2) keys.1 keys.2 cStar)
          (OracleComp.query (spec := ROResp (M := M) (CT := CT) R K)
            (ROQuery.H (false, mStar, cStar)) >>= fun k =>
              A ⟨keys.1, cStar, if b then kRand else k⟩)).run
          { gCache := [(mStar, rStar)] })).map Prod.fst := by
  dsimp only [coupledFilterGame]
  simp only [pmf_norm]
  peel_binds keys mStar rStar
  rw [PMF.bind_comm]
  peel_binds kRand
  conv_rhs => rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
  simp only [pmf_norm]
  rfl

/-- Outer-draw normal form of an eager coupled game (`eagerCoupledGame` or `eagerCoupledBotGame`):
splitting out `r* = G(m*)` via `bind_pi_update` aligns its outer draws with
`eval_coupledFilterGame_eq_bind_query` and exposes the completed caches
`[(m*, r*)]`, `[]`, `[]` before a leading `H(false, m*, c*)` query. -/
theorem eagerCoupled_eq_bind_complete_query [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K)
    (handler : (M → R) → (CT → K) → (Bool × M × CT → K) → PK → SK → CT →
      (q : ROQuery M CT) → PMF (ROResp R K q))
    (hH : ∀ G Hq Hraw pk sk cStar x,
      handler G Hq Hraw pk sk cStar (.H x) = PMF.pure (S.coupledH G Hq Hraw pk sk x))
    (A : ROAdversary PK M R CT K) (b : Bool) :
    ((ProbComp.eval S.pke.keyGen).bind fun keys =>
      S.coinTable.bind fun G => (S.keyTable CT).bind fun Hq =>
      (S.keyTable (Bool × M × CT)).bind fun Hraw => (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.sampleKey).bind fun kRand =>
        OracleComp.interpret (handler G Hq Hraw keys.1 keys.2 (encT S.pke G keys.1 mStar))
          (A ⟨keys.1, encT S.pke G keys.1 mStar,
            if b then kRand else
              S.coupledH G Hq Hraw keys.1 keys.2 (false, mStar, encT S.pke G keys.1 mStar)⟩)) =
    (ProbComp.eval S.pke.keyGen).bind fun keys =>
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
    (ProbComp.eval S.sampleKey).bind fun kRand =>
      let cStar := S.pke.encDet keys.1 mStar rStar
      (RandomOracle.complete (fun _ => ProbComp.eval S.pke.sampleCoins)
          (RandomOracle.ofList [(mStar, rStar)])).bind fun G =>
        (RandomOracle.complete (fun _ => ProbComp.eval S.sampleKey)
            (RandomOracle.ofList ([] : List ((Bool × M × CT) × K)))).bind fun Hraw =>
          (RandomOracle.complete (fun _ => ProbComp.eval S.sampleKey)
              (RandomOracle.ofList ([] : List (CT × K)))).bind fun Hq =>
            OracleComp.interpret (handler G Hq Hraw keys.1 keys.2 cStar)
              (OracleComp.query (spec := ROResp (M := M) (CT := CT) R K)
                (ROQuery.H (false, mStar, cStar)) >>= fun k =>
                  A ⟨keys.1, cStar, if b then kRand else k⟩) := by
  simp only [RandomOracle.complete_ofList_singleton, RandomOracle.ofList_nil,
    RandomOracle.complete_empty, interp_norm, hH, pmf_norm, encT]
  rhl_swap left mStar after keys
  peel_binds keys mStar
  refine Eq.symm (Eq.trans ?_
    (bind_pi_update (fun _ : M => ProbComp.eval S.pke.sampleCoins) mStar
      (fun rStar G =>
        (S.keyTable CT).bind fun Hq =>
        (S.keyTable (Bool × M × CT)).bind fun Hraw =>
        (ProbComp.eval S.sampleKey).bind fun kRand =>
          OracleComp.interpret (handler G Hq Hraw keys.1 keys.2 (S.pke.encDet keys.1 mStar rStar))
            (A ⟨keys.1, S.pke.encDet keys.1 mStar rStar, if b then kRand else
              S.coupledH G Hq Hraw keys.1 keys.2
                (false, mStar, S.pke.encDet keys.1 mStar rStar)⟩))))
  peel_binds rStar
  unfold keyTable
  rhl_swap right kRand to_front
  rhl_swap right Hq after Hraw

/-- **Lazy/eager equivalence of the coupled game**: the lazy coupled game `S.coupledGame A b`
has the output distribution of the eager coupled game `S.eagerCoupledGame A b`. -/
theorem eval_coupledGame_eq_eagerCoupledGame [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) (b : Bool) :
    ProbComp.eval (S.coupledGame A b) = S.eagerCoupledGame A b := by
  rw [coupledGame, eval_coupledFilterGame_eq_bind_query]
  simp only [eagerCoupledGame, pmf_norm]
  rw [S.eagerCoupled_eq_bind_complete_query S.eagerCoupledHandler (fun _ _ _ _ _ _ _ => rfl) A b]
  peel_binds keys mStar rStar kRand
  exact S.eval_run_coupledHandler_eq_eager keys.1 keys.2 _ _ _

end Scheme

end Cslib.Crypto.Protocols.FujisakiOkamoto
