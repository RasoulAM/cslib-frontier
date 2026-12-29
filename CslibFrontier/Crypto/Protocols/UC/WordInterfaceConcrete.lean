/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete query-count and reply-length-cap security for UC `WordInterface`

This module equips typed-to-word lowering (`CslibFrontier.Crypto.Protocols.UC.WordInterface`,
`ProbOracleComp.lowerWith`, `WordInterface.encodeOracle`, `WordInterface.normalizeRequests`,
`WordInterface.exec`) with unconditional reply-truncation semantics, invariant-guarded all-events
`CloseTo` overflow tail bounds, concrete `Game.IndistinguishableWithin` transfers (over both exact
and tail-bounded reply length caps), UC execution transfers against `ucGame` and
`Computational.ReplyCap`, and a `1`-query truncation sharpness example.

## Model and scope

All bounds are statistical (`unbounded local computation`; concrete query counts and explicit
reply-length caps `limit : ℕ → ℕ`, fixed `n`-party static corruption, pull-only port model in
#6043 and #11047).

* **Truncated oracle semantics and tail bounds**: unconditionally, running `program.lowerWith I L`
  against `I.encodeOracle oracle` (or `I.toOracleCodec.functionOracle oracle`) equals running
  `program` against `I.truncOracle L oracle`. When every step on an invariant-preserving oracle
  overflows `L` with probability at most `δ`, a `q`-query program incurs at most `q * δ`
  statistical distance (`0` when all replies fit in `L`).
* **UC execution transfer and sharpness**: `ucWordGame` and `ucWordRunGame` lift these exact and
  `qZ * δ` tail transfers to `ucGame` and `Computational.ReplyCap` / `Computational.sampled`, and
  `exists_wordInterfaceLoweredGame_truncation_sharpness` / `exists_ucWordGame_truncation_sharpness`
  provide `(L + 1)`-bit-bounded `1`-query distinguishers achieving `0` error at every cap
  `limit ≥ L + 1` and advantage `= 1` at every cap `limit ≤ L` (for arbitrary corruption set `C`
  and auxiliary input `aux`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordInterface.truncOracle`: typed oracle obtained by encoding, taking
  `limit` bits, and decoding through `I`.
* `Cslib.Crypto.Protocols.UC.WithinOracleQueries`: concrete `(κ, q)` external-query budget on
  `ℕ → List Bool → ProbOracleComp E α`.
* `Cslib.Crypto.Protocols.UC.typedOracleGame`,
  `Cslib.Crypto.Protocols.UC.wordInterfaceLoweredGame`,
  `Cslib.Crypto.Protocols.UC.wordProgramEncodeGame`,
  `Cslib.Crypto.Protocols.UC.wordProgramFunctionOracleGame`: concrete `Game` views of typed and
  function oracle runs.
* `Cslib.Crypto.Protocols.UC.ucWordGame`,
  `Cslib.Crypto.Protocols.UC.ucWordRunGame`: word-lowered concrete `Game` adapters for UC execution.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_wordRunFrom`: external-query product budget `qM * qZ`
  of `wordRunFrom`.
* `Cslib.ProbOracleComp.runWith_encodeOracle_lowerWith`,
  `Cslib.ProbOracleComp.runWith_functionOracle_lowerWith`,
  `Cslib.ProbOracleComp.closeTo_runWith_lowerWith_of_inv`,
  `Cslib.ProbOracleComp.closeTo_runWith_lowerWith`: unconditional truncated semantics and
  `Q * δ` all-events `CloseTo` reply-truncation tail bounds.
* `Crypto.Protocols.UC.wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_fit`,
  `Crypto.Protocols.UC.wordInterfaceLoweredGame_functionOracle_indistinguishableWithin_of_fit`,
  `Crypto.Protocols.UC.wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_tail`,
  `Crypto.Protocols.UC.wordInterfaceLoweredGame_functionOracle_indistinguishableWithin_of_tail`:
  `0`-error exact and `q * δ` tail-bounded `Game.IndistinguishableWithin` transfers.
* `Cslib.Crypto.Protocols.UC.wordProgramGame_encodeOracle_eq_functionOracle`,
  `Cslib.Crypto.Protocols.UC.wordProgramGame_encodeOracle_to_functionOracle`,
  `Cslib.Crypto.Protocols.UC.wordProgramGame_functionOracle_to_encodeOracle`: canonical-request
  normalization transfers between `I.encodeOracle` and `I.toOracleCodec.functionOracle`.
* `Cslib.Crypto.Protocols.UC.ucWithinCalls_to_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ucWordGame_indistinguishableWithin_of_fit`,
  `Cslib.Crypto.Protocols.UC.ucWordGame_indistinguishableWithin_of_tail`,
  `Cslib.Crypto.Protocols.UC.ucWordGame_transfer`,
  `Cslib.Crypto.Protocols.UC.ucWordRunGame_indistinguishableWithin_of_replyCap`,
  `Cslib.Crypto.Protocols.UC.ucWordRun_sampled_indistinguishableWithin_of_replyCap`:
  concrete UC word-to-typed transfers under exact, tail-bounded, and `Computational.ReplyCap`
  reply caps.
* `Cslib.Crypto.Protocols.UC.WordInterface.exists_wordInterfaceLoweredGame_truncation_sharpness`,
  `Cslib.Crypto.Protocols.UC.WordInterface.exists_ucWordGame_truncation_sharpness`: `(L + 1)`-bit
  reply fit (`0` error for `L + 1 ≤ limit`) together with exact `= 1` advantage and concrete
  `IndistinguishableWithin` refutation on `1` query for every cap `limit ≤ L`.
-/

public section

namespace Cslib

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section QueryBudget

namespace Crypto.Protocols.UC

/-- Word-level execution multiplies external-query budgets: a machine making at most `qM` queries
per activation, run by an environment making at most `qZ` queries, makes at most `qM * qZ`. -/
theorem isQueryBounded_wordRunFrom {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out AdvQ AdvR : Type}
    (M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out AdvQ AdvR))
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out))
    (adv : WordPort AdvQ AdvR) (codec : StateCodec M) (Z : Environment n In Out AdvQ AdvR)
    (param : EnvParam → PPTParam n) (envParam : EnvParam → EnvParam) (e : EnvParam) {qM qZ : ℕ}
    (hM : ∀ q s, (((M (param e).secParam (param e).corrupted).handle q).run s).IsQueryBounded qM)
    (hZ : (Z (envParam e).secParam (envParam e).aux).IsQueryBounded qZ) (state : List Bool) :
    (wordRunFrom M iI party adv codec Z param envParam e state).IsQueryBounded (qM * qZ) :=
  ProbOracleComp.IsCostBounded.run_interpret (fun req st =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (WordInterface.isQueryBounded_lowerWith iI (param e).replyBound (hM _ _)))
    (by
      rw [Nat.mul_comm]
      exact (WordInterface.isQueryBounded_lowerWith (WordInterface.exec party adv)
        (envParam e).replyBound hZ).mul_of_le
        (cost' := Sum.elim (fun _ : ℕ => 0)
          fun _ : (WordInterface.exec party adv).Channel × List Bool => qM)
        fun q => by cases q <;> simp) state

end Crypto.Protocols.UC

end QueryBudget

section Truncation

namespace Crypto.Protocols.UC

/-- Typed stateful oracle induced by encoding each reply through `I`, truncating to `limit` bits,
and decoding back via `I.decodeReply`. -/
@[expose] noncomputable def WordInterface.truncOracle {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q)) (q : ι) : StateT σ PMF (E q) :=
  fun s => (oracle q s).map fun x => (I.decodeReply q (List.take limit (I.reply q x.1)), x.2)

private theorem runWith_encodeOracle_lowerQuery {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q)) (q : ι) (s : σ) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery limit q) s =
      I.truncOracle limit oracle q s := by
  simp only [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    WordInterface.encodeOracle_apply, PMF.map_comp, WordInterface.truncOracle]
  have hq := I.decodeQuery_request q
  generalize I.decodeQuery (I.channel q) (I.request q) = q' at hq ⊢
  subst hq
  rfl

end Crypto.Protocols.UC

namespace ProbOracleComp

open Crypto.Protocols.UC

/-- **Unconditional truncated word semantics (`I.encodeOracle`)**: lowering `program` with cap
`limit` and running against `I.encodeOracle oracle` has the exact same `(result, state)` law as
running `program` directly against `I.truncOracle limit oracle`. -/
theorem runWith_encodeOracle_lowerWith {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q))
    (program : ProbOracleComp E α) (s : σ) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (program.lowerWith I limit) s =
      ProbOracleComp.runWith (I.truncOracle limit oracle) program s := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.runWith_simulate]
  congr 1
  funext q s'
  exact runWith_encodeOracle_lowerQuery I limit oracle q s'

/-- **Unconditional truncated word semantics (`I.toOracleCodec.functionOracle`)**: running a lowered
program against `I.toOracleCodec.functionOracle oracle` matches `I.truncOracle limit oracle`. -/
theorem runWith_functionOracle_lowerWith {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q))
    (program : ProbOracleComp E α) (s : σ) :
    ProbOracleComp.runWith (I.toOracleCodec.functionOracle oracle) (program.lowerWith I limit) s =
      ProbOracleComp.runWith (I.truncOracle limit oracle) program s := by
  rw [← I.runWith_encodeOracle_eq_functionOracle_of_queriesSatisfy oracle
      (I.queriesSatisfy_lowerWith limit program) s,
    runWith_encodeOracle_lowerWith]

private theorem closeTo_truncOracle_step {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q)) {δ : ℝ≥0∞} (q : ι) (s : σ)
    (htail : (oracle q s).toOuterMeasure {x | limit < (I.reply q x.1).length} ≤ δ) :
    CloseTo (oracle q s) (I.truncOracle limit oracle q s) δ := by
  classical
  refine (CloseTo.of_le_off_event {x : E q × σ | limit < (I.reply q x.1).length}
    fun x hx => ?_).mono htail
  have hlen : (I.reply q x.1).length ≤ limit := Nat.le_of_not_lt hx
  rw [WordInterface.truncOracle, PMF.map_apply]
  refine le_trans (le_of_eq ?_) (le_tsum _ x)
  simp [List.take_of_length_le hlen, I.decodeReply_reply]

/-- **Invariant-guarded reply-truncation tail bound**: if `oracle` preserves `inv` and overflows
`limit` bits with probability at most `δ` on every `inv`-state, then any `Q`-query program starting
from an `inv`-state has all-events `CloseTo` distance at most `Q * δ` between its typed run and its
`limit`-capped lowered run against `I.encodeOracle oracle`. -/
theorem closeTo_runWith_lowerWith_of_inv {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q)) (inv : σ → Prop)
    (hinv : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, inv x.2)
    {δ : ℝ≥0∞}
    (htail : ∀ q s, inv s → (oracle q s).toOuterMeasure {x | limit < (I.reply q x.1).length} ≤ δ)
    {program : ProbOracleComp E α} {Q : ℕ} (hQ : program.IsQueryBounded Q)
    {s : σ} (hs : inv s) :
    CloseTo (ProbOracleComp.runWith oracle program s)
      (ProbOracleComp.runWith (I.encodeOracle oracle) (program.lowerWith I limit) s)
      (Q * δ) := by
  rw [runWith_encodeOracle_lowerWith]
  exact closeTo_runWith_of_isQueryBounded_of_inv oracle (I.truncOracle limit oracle) inv
    (fun q s hst _ s' hx => hinv q s hst (_, s') hx)
    (fun q s hst => closeTo_truncOracle_step I limit oracle q s (htail q s hst)) hQ hs

/-- **Reply-truncation tail bound** (global state invariant `True`): if every activation overflows
`limit` bits with probability at most `δ`, then a `Q`-query program has total variation distance
at most `Q * δ` between its typed run and its `limit`-capped lowered run against
`I.encodeOracle oracle`. -/
theorem closeTo_runWith_lowerWith {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : (q : ι) → StateT σ PMF (E q)) {δ : ℝ≥0∞}
    (htail : ∀ q s, (oracle q s).toOuterMeasure {x | limit < (I.reply q x.1).length} ≤ δ)
    {program : ProbOracleComp E α} {Q : ℕ} (hQ : program.IsQueryBounded Q) (s : σ) :
    CloseTo (ProbOracleComp.runWith oracle program s)
      (ProbOracleComp.runWith (I.encodeOracle oracle) (program.lowerWith I limit) s)
      (Q * δ) :=
  closeTo_runWith_lowerWith_of_inv I limit oracle (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun q s _ => htail q s) hQ trivial

end ProbOracleComp

end Truncation

section ConcreteGames

namespace Crypto.Protocols.UC

/-- Concrete query-count predicate for oracle programs with auxiliary input `aux`: at parameter
`κ`, `A κ aux` makes at most `q` external queries (specializing to `Game.WithinQueries` at `[]`).
-/
@[expose] def WithinOracleQueries {ι α : Type} {E : ι → Type} (aux : List Bool)
    (κ q : ℕ) (A : ℕ → List Bool → ProbOracleComp E α) : Prop :=
  (A κ aux).IsQueryBounded q

/-- `Game` view of running a typed program `A` against a typed stateful oracle from initial state
distribution `init κ`. -/
@[expose] noncomputable def typedOracleGame {ι σ : Type} {E : ι → Type}
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q)) (init : ℕ → PMF σ) (aux : List Bool)
    (A : ℕ → List Bool → ProbOracleComp E Bool) (κ : ℕ) : Game :=
  (init κ).bind fun s => (ProbOracleComp.runWith (oracle κ) (A κ aux) s).map Prod.fst

/-- `Game` view of lowering `A` with reply cap `limit κ` and running against a stateful function
oracle from initial state distribution `init κ`. -/
@[expose] noncomputable def wordInterfaceLoweredGame {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → I.Channel × List Bool → StateT σ PMF (List Bool))
    (init : ℕ → PMF σ) (limit : ℕ → ℕ) (aux : List Bool)
    (A : ℕ → List Bool → ProbOracleComp E Bool) (κ : ℕ) : Game :=
  (init κ).bind fun s =>
    (ProbOracleComp.runWith (oracle κ) ((A κ aux).lowerWith I (limit κ)) s).map Prod.fst

/-- `Game` view of running a native word program `W` against `I.encodeOracle (oracle κ)` from
initial state distribution `init κ`. -/
@[expose] noncomputable def wordProgramEncodeGame {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q)) (init : ℕ → PMF σ)
    (aux : List Bool) (W : ℕ → List Bool → FunctionOracleComp I.Channel Bool) (κ : ℕ) : Game :=
  typedOracleGame (fun κ => I.encodeOracle (oracle κ)) init aux W κ

/-- `Game` view of running a native word program `W` against
`I.toOracleCodec.functionOracle (oracle κ)` from initial state distribution `init κ`. -/
@[expose] noncomputable def wordProgramFunctionOracleGame {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q)) (init : ℕ → PMF σ)
    (aux : List Bool) (W : ℕ → List Bool → FunctionOracleComp I.Channel Bool) (κ : ℕ) : Game :=
  typedOracleGame (fun κ => I.toOracleCodec.functionOracle (oracle κ)) init aux W κ

private theorem wordInterfaceLoweredGame_functionOracle_eq_encodeOracle
    {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (limit : ℕ → ℕ) (aux : List Bool)
    (A : ℕ → List Bool → ProbOracleComp E Bool) (κ : ℕ) :
    wordInterfaceLoweredGame I (fun κ => I.toOracleCodec.functionOracle (oracle κ)) init limit aux
        A κ =
      wordInterfaceLoweredGame I (fun κ => I.encodeOracle (oracle κ)) init limit aux A κ := by
  unfold wordInterfaceLoweredGame
  refine congrArg (PMF.bind (init κ)) (funext fun s => ?_)
  rw [← I.runWith_encodeOracle_eq_functionOracle_of_queriesSatisfy (oracle κ)
    (I.queriesSatisfy_lowerWith (limit κ) (A κ aux)) s]

/-- **Exact `0`-error reply-cap equivalence (`I.encodeOracle`)**: whenever every supported reply of
`oracle κ` encodes within `limit κ` bits, `typedOracleGame` matches `wordInterfaceLoweredGame`
against `I.encodeOracle` with error `0` over any resource family `Within`. -/
theorem wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_fit
    {ι σ : Type} {E : ι → Type} {Resource : Type*}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (limit : ℕ → ℕ) (aux : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbOracleComp E Bool) → Prop)
    (hfit : ∀ κ q s, ∀ x ∈ (oracle κ q s).support, (I.reply q x.1).length ≤ limit κ) :
    Game.IndistinguishableWithin
      (typedOracleGame oracle init aux)
      (wordInterfaceLoweredGame I (fun κ => I.encodeOracle (oracle κ)) init limit aux)
      Within (fun _ _ => 0) := by
  intro κ r A _
  have heq :
      typedOracleGame oracle init aux A κ =
        wordInterfaceLoweredGame I (fun κ => I.encodeOracle (oracle κ)) init limit aux A κ := by
    unfold typedOracleGame wordInterfaceLoweredGame
    refine congrArg (PMF.bind (init κ)) (funext fun s => ?_)
    rw [ProbOracleComp.runWith_lowerWith I (oracle κ) (hfit κ) (A κ aux) s]
  rw [heq, Game.advantage_self]

/-- **Exact `0`-error reply-cap equivalence (`I.toOracleCodec.functionOracle`)**: whenever every
supported reply of `oracle κ` encodes within `limit κ` bits, `typedOracleGame` matches
`wordInterfaceLoweredGame` against `I.toOracleCodec.functionOracle` with error `0` over any
`Within`. -/
theorem wordInterfaceLoweredGame_functionOracle_indistinguishableWithin_of_fit
    {ι σ : Type} {E : ι → Type} {Resource : Type*}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (limit : ℕ → ℕ) (aux : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbOracleComp E Bool) → Prop)
    (hfit : ∀ κ q s, ∀ x ∈ (oracle κ q s).support, (I.reply q x.1).length ≤ limit κ) :
    Game.IndistinguishableWithin
      (typedOracleGame oracle init aux)
      (wordInterfaceLoweredGame I (fun κ => I.toOracleCodec.functionOracle (oracle κ)) init limit
        aux)
      Within (fun _ _ => 0) := by
  intro κ r A hw
  rw [wordInterfaceLoweredGame_functionOracle_eq_encodeOracle]
  exact wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_fit I oracle init limit aux
    Within hfit κ r A hw

private theorem advantage_wordInterfaceLoweredGame_encodeOracle_le_of_tail
    {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (inv : ℕ → σ → Prop)
    (hinit : ∀ κ, ∀ s ∈ (init κ).support, inv κ s)
    (hinv : ∀ κ q s, inv κ s → ∀ x ∈ (oracle κ q s).support, inv κ x.2)
    (limit : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (htail : ∀ κ q s, inv κ s →
      (oracle κ q s).toOuterMeasure {x | limit κ < (I.reply q x.1).length} ≤ (δ κ : ℝ≥0∞))
    (aux : List Bool) (κ q : ℕ) (A : ℕ → List Bool → ProbOracleComp E Bool)
    (hq : WithinOracleQueries aux κ q A) :
    Game.advantage
      (typedOracleGame oracle init aux A κ)
      (wordInterfaceLoweredGame I (fun κ => I.encodeOracle (oracle κ)) init limit aux A κ) ≤
      q * δ κ := by
  have hclose : CloseTo (typedOracleGame oracle init aux A κ)
      (wordInterfaceLoweredGame I (fun κ => I.encodeOracle (oracle κ)) init limit aux A κ)
      ((q * δ κ : ℝ≥0) : ℝ≥0∞) := by
    unfold typedOracleGame wordInterfaceLoweredGame
    refine Probability.CloseTo.bind_right (init κ) fun s hs => ?_
    simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (ProbOracleComp.closeTo_runWith_lowerWith_of_inv I (limit κ) (oracle κ) (inv κ) (hinv κ)
        (htail κ) hq (hinit κ s hs)).map Prod.fst
  exact Game.closeTo_iff_advantage_le.mp hclose

/-- **Query/length-cap truncation tail bound (`I.encodeOracle`)**: if `init` stays in `inv`,
`oracle` preserves `inv`, and each step overflows `limit κ` bits with probability at most `δ κ`,
then typed and `limit`-lowered word games are `q * δ κ`-indistinguishable under
`WithinOracleQueries aux`. -/
theorem wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_tail
    {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (inv : ℕ → σ → Prop)
    (hinit : ∀ κ, ∀ s ∈ (init κ).support, inv κ s)
    (hinv : ∀ κ q s, inv κ s → ∀ x ∈ (oracle κ q s).support, inv κ x.2)
    (limit : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (htail : ∀ κ q s, inv κ s →
      (oracle κ q s).toOuterMeasure {x | limit κ < (I.reply q x.1).length} ≤ (δ κ : ℝ≥0∞))
    (aux : List Bool) :
    Game.IndistinguishableWithin
      (typedOracleGame oracle init aux)
      (wordInterfaceLoweredGame I (fun κ => I.encodeOracle (oracle κ)) init limit aux)
      (WithinOracleQueries aux) (fun κ q => q * δ κ) := fun κ q A hq =>
  advantage_wordInterfaceLoweredGame_encodeOracle_le_of_tail I oracle init inv hinit hinv limit δ
    htail aux κ q A hq

/-- **Query/length-cap truncation tail bound (`I.toOracleCodec.functionOracle`)**: same `q * δ κ`
transfer when the function oracle is `I.toOracleCodec.functionOracle (oracle κ)`. -/
theorem wordInterfaceLoweredGame_functionOracle_indistinguishableWithin_of_tail
    {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (inv : ℕ → σ → Prop)
    (hinit : ∀ κ, ∀ s ∈ (init κ).support, inv κ s)
    (hinv : ∀ κ q s, inv κ s → ∀ x ∈ (oracle κ q s).support, inv κ x.2)
    (limit : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (htail : ∀ κ q s, inv κ s →
      (oracle κ q s).toOuterMeasure {x | limit κ < (I.reply q x.1).length} ≤ (δ κ : ℝ≥0∞))
    (aux : List Bool) :
    Game.IndistinguishableWithin
      (typedOracleGame oracle init aux)
      (wordInterfaceLoweredGame I (fun κ => I.toOracleCodec.functionOracle (oracle κ)) init limit
        aux)
      (WithinOracleQueries aux) (fun κ q => q * δ κ) := by
  intro κ q A hq
  rw [wordInterfaceLoweredGame_functionOracle_eq_encodeOracle]
  exact advantage_wordInterfaceLoweredGame_encodeOracle_le_of_tail I oracle init inv hinit hinv
    limit δ htail aux κ q A hq

/-- **Canonical-request normalization identity**: running any word program `W` against
`I.encodeOracle (oracle κ)` equals running `I.normalizeRequests (W κ aux)` against
`I.toOracleCodec.functionOracle (oracle κ)`. -/
theorem wordProgramGame_encodeOracle_eq_functionOracle
    {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (init : ℕ → PMF σ) (aux : List Bool)
    (W : ℕ → List Bool → FunctionOracleComp I.Channel Bool) (κ : ℕ) :
    wordProgramEncodeGame I oracle init aux W κ =
      wordProgramFunctionOracleGame I oracle init aux
        (fun κ' z' => I.normalizeRequests (W κ' z')) κ := by
  unfold wordProgramEncodeGame wordProgramFunctionOracleGame typedOracleGame
  refine congrArg (PMF.bind (init κ)) (funext fun s => ?_)
  rw [I.runWith_encodeOracle_eq_functionOracle_normalizeRequests (oracle κ) (W κ aux) s]

/-- Transfer `Game.IndistinguishableWithin` between two `I.toOracleCodec.functionOracle` games to
the corresponding `I.encodeOracle` games with unchanged query budget and error. -/
theorem wordProgramGame_functionOracle_to_encodeOracle
    {ι σ₁ σ₂ : Type} {E : ι → Type}
    (I : WordInterface E)
    (oracle₁ : ℕ → (q : ι) → StateT σ₁ PMF (E q))
    (oracle₂ : ℕ → (q : ι) → StateT σ₂ PMF (E q))
    (init₁ : ℕ → PMF σ₁) (init₂ : ℕ → PMF σ₂) (aux : List Bool) {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (wordProgramFunctionOracleGame I oracle₁ init₁ aux)
      (wordProgramFunctionOracleGame I oracle₂ init₂ aux)
      (WithinOracleQueries aux) ε) :
    Game.IndistinguishableWithin
      (wordProgramEncodeGame I oracle₁ init₁ aux)
      (wordProgramEncodeGame I oracle₂ init₂ aux)
      (WithinOracleQueries aux) ε := by
  refine (h.of_reduction
    (fun (W : ℕ → List Bool → FunctionOracleComp I.Channel Bool) κ z => I.normalizeRequests (W κ z))
    (fun _ q => q) (fun _ _ => 1) (fun _ _ => 0)
    (fun κ q W hq => I.isQueryBounded_normalizeRequests hq) (fun κ q W _ => ?_)).mono
    fun _ _ => by simp
  rw [wordProgramGame_encodeOracle_eq_functionOracle I oracle₁ init₁ aux W κ,
    wordProgramGame_encodeOracle_eq_functionOracle I oracle₂ init₂ aux W κ, one_mul, add_zero]

/-- Transfer `Game.IndistinguishableWithin` between two `I.encodeOracle` games (or identically along
`I.toOracleCodec.functionOracle` on canonical-request adversaries at `aux`). -/
theorem wordProgramGame_encodeOracle_to_functionOracle
    {ι σ₁ σ₂ : Type} {E : ι → Type}
    (I : WordInterface E)
    (oracle₁ : ℕ → (q : ι) → StateT σ₁ PMF (E q))
    (oracle₂ : ℕ → (q : ι) → StateT σ₂ PMF (E q))
    (init₁ : ℕ → PMF σ₁) (init₂ : ℕ → PMF σ₂) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → FunctionOracleComp I.Channel Bool) → Prop)
    (aux : List Bool)
    (hnorm : ∀ κ r W, Within κ r W →
      (W κ aux).QueriesSatisfy fun cw => ∃ q : ι, cw = (I.channel q, I.request q))
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (wordProgramEncodeGame I oracle₁ init₁ aux)
      (wordProgramEncodeGame I oracle₂ init₂ aux) Within ε) :
    Game.IndistinguishableWithin
      (wordProgramFunctionOracleGame I oracle₁ init₁ aux)
      (wordProgramFunctionOracleGame I oracle₂ init₂ aux) Within ε := by
  intro κ r W hw
  have hcanon := hnorm κ r W hw
  have h1 :
      wordProgramFunctionOracleGame I oracle₁ init₁ aux W κ =
        wordProgramEncodeGame I oracle₁ init₁ aux W κ := by
    unfold wordProgramFunctionOracleGame wordProgramEncodeGame typedOracleGame
    refine congrArg (PMF.bind (init₁ κ)) (funext fun s => ?_)
    exact congrArg (PMF.map Prod.fst)
      (I.runWith_encodeOracle_eq_functionOracle_of_queriesSatisfy (oracle₁ κ) hcanon s).symm
  have h2 :
      wordProgramFunctionOracleGame I oracle₂ init₂ aux W κ =
        wordProgramEncodeGame I oracle₂ init₂ aux W κ := by
    unfold wordProgramFunctionOracleGame wordProgramEncodeGame typedOracleGame
    refine congrArg (PMF.bind (init₂ κ)) (funext fun s => ?_)
    exact congrArg (PMF.map Prod.fst)
      (I.runWith_encodeOracle_eq_functionOracle_of_queriesSatisfy (oracle₂ κ) hcanon s).symm
  rw [h1, h2]
  exact h κ r W hw

end Crypto.Protocols.UC

end ConcreteGames

section UCTransfer

namespace Crypto.Protocols.UC

private noncomputable def execOracle {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) :
    (q : (Fin n × In) ⊕ AdvQ) →
      StateT (execMachine π A κ C).State PMF (execSpec n In Out AdvQ AdvR q) :=
  fun q s => Machine.closeEval (((execMachine π A κ C).handle q).run s)

/-- `Game` view of lowering a UC environment `test.env` through `WordInterface.exec party adv`
with reply cap `limit κ` and executing it against `(execMachine π A κ test.corrupted)` via
`encodeOracle`. -/
@[expose] noncomputable def ucWordGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  let iE := WordInterface.exec party adv
  ((execMachine π A κ test.corrupted).init.eval).bind fun s =>
    (ProbOracleComp.runWith
      (iE.encodeOracle fun q s' =>
        Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s'))
      ((test.env κ test.aux).lowerWith iE (limit κ)) s).map Prod.fst

private theorem ucGame_eq_bind_execOracle {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) :
    ucGame π A test κ =
      ((execMachine π A κ test.corrupted).init.eval).bind fun s =>
        (ProbOracleComp.runWith (execOracle π A κ test.corrupted)
          (test.env κ test.aux) s).map Prod.fst := by
  unfold ucGame exec
  rw [Machine.eval_run_eq_bind_closeEval]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [Machine.closeEval_runFrom]
  rfl

/-- Total-call budget `ucWithinCalls κ qZ test` yields an external-query budget
`(test.env κ test.aux).IsQueryBounded qZ`. -/
theorem ucWithinCalls_to_isQueryBounded {n : ℕ} {In Out AdvQ AdvR : Type}
    {κ qZ : ℕ} {test : UCTest n In Out AdvQ AdvR}
    (h : ucWithinCalls κ qZ test) :
    (test.env κ test.aux).IsQueryBounded qZ :=
  h.of_le fun q => by
    cases q with
    | inl _ => simp
    | inr _ => simp

/-- **Exact `0`-error UC word-lowering transfer**: when every supported activation of
`execMachine π A κ test.corrupted` encodes within `limit κ` bits under
`WordInterface.exec party adv`, `ucGame` matches `ucWordGame` with error `0` over any resource
family `Within`. -/
theorem ucWordGame_indistinguishableWithin_of_fit
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    (hfit : ∀ κ r (test : UCTest n In Out AdvQ AdvR), Within κ r test →
      ∀ q s x,
        x ∈ (Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s)).support →
        ((WordInterface.exec party adv).reply q x.1).length ≤ limit κ) :
    Game.IndistinguishableWithin (ucGame π A) (ucWordGame party adv limit π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  have heq : ucGame π A test κ = ucWordGame party adv limit π A test κ := by
    rw [ucGame_eq_bind_execOracle]
    unfold ucWordGame execOracle
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    rw [ProbOracleComp.runWith_lowerWith (WordInterface.exec party adv)
      (fun q s' => Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s'))
      (fun q s x hx => hfit κ r test hw q s x hx) (test.env κ test.aux) s]
  rw [heq, Game.advantage_self]

private theorem advantage_ucWordGame_le_of_tail
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (inv : ∀ κ C, (execMachine π A κ C).State → Prop)
    (hinit : ∀ κ C, ∀ s ∈ (execMachine π A κ C).init.eval.support, inv κ C s)
    (hinv : ∀ κ C q s, inv κ C s →
      ∀ r s', (r, s') ∈ (Machine.closeEval (((execMachine π A κ C).handle q).run s)).support →
        inv κ C s')
    (δ : ℕ → ℝ≥0)
    (htail : ∀ κ C q s, inv κ C s →
      (Machine.closeEval (((execMachine π A κ C).handle q).run s)).toOuterMeasure
        {x | limit κ < ((WordInterface.exec party adv).reply q x.1).length} ≤ (δ κ : ℝ≥0∞))
    (κ qZ : ℕ) (test : UCTest n In Out AdvQ AdvR) (hZ : ucWithinCalls κ qZ test) :
    Game.advantage (ucGame π A test κ) (ucWordGame party adv limit π A test κ) ≤ qZ * δ κ := by
  have hclose : CloseTo (ucGame π A test κ) (ucWordGame party adv limit π A test κ)
      ((qZ * δ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [ucGame_eq_bind_execOracle]
    unfold ucWordGame execOracle
    refine Probability.CloseTo.bind_right _ fun s hs => ?_
    simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (ProbOracleComp.closeTo_runWith_lowerWith_of_inv (WordInterface.exec party adv) (limit κ)
        (fun q s' => Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s'))
        (inv κ test.corrupted)
        (fun q s hst x hx => hinv κ test.corrupted q s hst x.1 x.2 hx)
        (fun q s hst => htail κ test.corrupted q s hst) (ucWithinCalls_to_isQueryBounded hZ)
        (hinit κ test.corrupted s hs)).map Prod.fst
  exact Game.closeTo_iff_advantage_le.mp hclose

/-- **Additive truncation tail bound for UC execution**: if `execMachine π A` preserves `inv` and
each activation overflows `limit κ` encoded bits with probability at most `δ κ`, then `ucGame π A`
and `ucWordGame party adv limit π A` have distinguishing advantage at most `qZ * δ κ` under
`ucWithinCalls`. -/
theorem ucWordGame_indistinguishableWithin_of_tail
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (inv : ∀ κ C, (execMachine π A κ C).State → Prop)
    (hinit : ∀ κ C, ∀ s ∈ (execMachine π A κ C).init.eval.support, inv κ C s)
    (hinv : ∀ κ C q s, inv κ C s →
      ∀ r s', (r, s') ∈ (Machine.closeEval (((execMachine π A κ C).handle q).run s)).support →
        inv κ C s')
    (δ : ℕ → ℝ≥0)
    (htail : ∀ κ C q s, inv κ C s →
      (Machine.closeEval (((execMachine π A κ C).handle q).run s)).toOuterMeasure
        {x | limit κ < ((WordInterface.exec party adv).reply q x.1).length} ≤ (δ κ : ℝ≥0∞)) :
    Game.IndistinguishableWithin (ucGame π A) (ucWordGame party adv limit π A)
      ucWithinCalls (fun κ qZ => qZ * δ κ) := fun κ qZ test hZ =>
  advantage_ucWordGame_le_of_tail party adv limit π A inv hinit hinv δ htail κ qZ test hZ

/-- **Real-to-ideal UC security transfer across word lowering**: transfer concrete `ucWithinCalls`
indistinguishability `ε` from typed `(ucGame π A, ucGame φ S)` to word-lowered
`(ucWordGame party adv limit₁ π A, ucWordGame party adv limit₂ φ S)`, paying only the two
truncation tails `qZ * δ₁ κ + qZ * δ₂ κ` (which vanish identically when `δ₁ = δ₂ = 0`). -/
theorem ucWordGame_transfer
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit₁ limit₂ : ℕ → ℕ)
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls ε)
    (inv₁ : ∀ κ C, (execMachine π A κ C).State → Prop)
    (hinit₁ : ∀ κ C, ∀ s ∈ (execMachine π A κ C).init.eval.support, inv₁ κ C s)
    (hinv₁ : ∀ κ C q s, inv₁ κ C s →
      ∀ r s', (r, s') ∈ (Machine.closeEval (((execMachine π A κ C).handle q).run s)).support →
        inv₁ κ C s')
    (δ₁ : ℕ → ℝ≥0)
    (htail₁ : ∀ κ C q s, inv₁ κ C s →
      (Machine.closeEval (((execMachine π A κ C).handle q).run s)).toOuterMeasure
        {x | limit₁ κ < ((WordInterface.exec party adv).reply q x.1).length} ≤ (δ₁ κ : ℝ≥0∞))
    (inv₂ : ∀ κ C, (execMachine φ S κ C).State → Prop)
    (hinit₂ : ∀ κ C, ∀ s ∈ (execMachine φ S κ C).init.eval.support, inv₂ κ C s)
    (hinv₂ : ∀ κ C q s, inv₂ κ C s →
      ∀ r s', (r, s') ∈ (Machine.closeEval (((execMachine φ S κ C).handle q).run s)).support →
        inv₂ κ C s')
    (δ₂ : ℕ → ℝ≥0)
    (htail₂ : ∀ κ C q s, inv₂ κ C s →
      (Machine.closeEval (((execMachine φ S κ C).handle q).run s)).toOuterMeasure
        {x | limit₂ κ < ((WordInterface.exec party adv).reply q x.1).length} ≤ (δ₂ κ : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (ucWordGame party adv limit₁ π A) (ucWordGame party adv limit₂ φ S)
      ucWithinCalls (fun κ qZ => ε κ qZ + qZ * δ₁ κ + qZ * δ₂ κ) := by
  have h1 := (ucWordGame_indistinguishableWithin_of_tail party adv limit₁ π A inv₁ hinit₁ hinv₁ δ₁
    htail₁).symm
  have h2 := ucWordGame_indistinguishableWithin_of_tail party adv limit₂ φ S inv₂ hinit₂ hinv₂ δ₂
    htail₂
  refine ((h1.trans hsec).trans h2).mono fun κ qZ => ?_
  rw [add_comm (qZ * δ₁ κ) (ε κ qZ), add_assoc]

/-- `Game` view of `PPT.wordRun` on `execMachine π A` closed against `WordInterface.empty` under
`StateCodec` and cap schedule `cap : EnvParam → ℕ`. -/
@[expose] noncomputable def ucWordRunGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (codec : StateCodec (fun κ C => execMachine π A κ C))
    (cap : EnvParam → ℕ)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith
    (fun (cw : WordInterface.empty.Channel × List Bool) =>
      (cw.1.elim : StateT (PUnit : Type) PMF (List Bool)))
    (wordRun (fun κ C => execMachine π A κ C) WordInterface.empty party adv codec test.env
      (fun e => ⟨e.secParam, e.replyBound, test.corrupted⟩)
      (fun e => ⟨e.secParam, cap e, e.aux⟩)
      ⟨κ, 0, test.aux⟩) (PUnit.unit : (PUnit : Type))).map Prod.fst

private theorem ucWordRunGame_eq_ucGame_of_repliesFit
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (codec : StateCodec (fun κ C => execMachine π A κ C))
    (cap : EnvParam → ℕ)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hreach : ∀ s0 ∈ (execMachine π A κ test.corrupted).init.eval.support,
      RepliesFitOn (execMachine π A κ test.corrupted) WordInterface.empty
        (WordInterface.exec party adv) 0 (cap ⟨κ, 0, test.aux⟩)
        (fun (cw : WordInterface.empty.Channel × List Bool) =>
          (cw.1.elim : StateT (PUnit : Type) PMF (List Bool)))
        (test.env κ test.aux) s0 (PUnit.unit : (PUnit : Type))) :
    ucWordRunGame party adv π A codec cap test κ = ucGame π A test κ := by
  let emptyOracle :
      WordInterface.empty.Channel × List Bool → StateT (PUnit : Type) PMF (List Bool) :=
    fun cw => cw.1.elim
  unfold ucWordRunGame wordRun wordRunFrom ucGame exec
  rw [Machine.eval_run_eq_bind_closeEval]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  have hstep := congrArg (PMF.map (Prod.map Prod.fst id))
    (runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
      (fun κ C => execMachine π A κ C) WordInterface.empty (WordInterface.exec party adv)
      codec ⟨κ, 0, test.corrupted⟩ (cap ⟨κ, 0, test.aux⟩) (test.env κ test.aux)
      emptyOracle s0 (PUnit.unit : (PUnit : Type)) (hreach s0 hs0))
  rw [runWith_lowerWith_empty] at hstep
  have hproj := congrArg (PMF.map Prod.fst) hstep
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_apply] using hproj

/-- **ReplyCap UC word-run equivalence**: whenever `cap` witnesses `RepliesFitOn` (as supplied by
`Computational.ReplyCap`) at `WordInterface.empty`, `ucWordRunGame` equals `ucGame` with error `0`
over any `{Resource : Type*}` and `Within`. -/
theorem ucWordRunGame_indistinguishableWithin_of_replyCap
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (codec : StateCodec (fun κ C => execMachine π A κ C))
    (cap : EnvParam → ℕ)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    (hreach : ∀ κ r (test : UCTest n In Out AdvQ AdvR), Within κ r test →
      ∀ s0 ∈ (execMachine π A κ test.corrupted).init.eval.support,
        RepliesFitOn (execMachine π A κ test.corrupted) WordInterface.empty
          (WordInterface.exec party adv) 0 (cap ⟨κ, 0, test.aux⟩)
          (fun (cw : WordInterface.empty.Channel × List Bool) =>
            (cw.1.elim : StateT (PUnit : Type) PMF (List Bool)))
          (test.env κ test.aux) s0 (PUnit.unit : (PUnit : Type))) :
    Game.IndistinguishableWithin (ucWordRunGame party adv π A codec cap) (ucGame π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  rw [ucWordRunGame_eq_ucGame_of_repliesFit party adv π A codec cap test κ (hreach κ r test hw),
    Game.advantage_self]

/-- **Computational `ReplyCap` to `Computational.sampled` bridge**: given support-guarded
`RepliesFitOn` caps on `(draw κ).eval.support` at `replyBound = 0`, `PUnit`, and the empty
oracle (satisfied in one line by `Computational.ReplyCap`), the auxiliary-sampled
`ucWordRunGame` execution matches `Computational.sampled (exec π A C Z)` identically (`0` error)
across `Within : ℕ → Resource → Computational.Sampler → Prop`. -/
theorem ucWordRun_sampled_indistinguishableWithin_of_replyCap
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (codec : StateCodec (fun κ C => execMachine π A κ C))
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (cap : EnvParam → ℕ)
    (Within : ℕ → Resource → Computational.Sampler → Prop)
    (hcap : ∀ κ r draw, Within κ r draw →
      ∀ z ∈ (draw κ).eval.support,
        ∀ s0 ∈ (execMachine π A κ C).init.eval.support,
          RepliesFitOn (execMachine π A κ C) WordInterface.empty
            (WordInterface.exec party adv) 0 (cap ⟨κ, 0, z⟩)
            (fun (cw : WordInterface.empty.Channel × List Bool) =>
              (cw.1.elim : StateT (PUnit : Type) PMF (List Bool)))
            (Z κ z) s0 (PUnit.unit : (PUnit : Type))) :
    Game.IndistinguishableWithin
      (fun draw κ => (draw κ).eval.bind fun z =>
        ucWordRunGame party adv π A codec cap ⟨C, Z, z⟩ κ)
      (Computational.sampled (exec π A C Z))
      Within (fun _ _ => 0) := by
  intro κ r draw hw
  dsimp only
  have heq :
      ((draw κ).eval.bind fun z =>
        ucWordRunGame party adv π A codec cap ⟨C, Z, z⟩ κ) =
        Computational.sampled (exec π A C Z) draw κ := by
    unfold Computational.sampled
    refine Probability.PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz => ?_
    exact ucWordRunGame_eq_ucGame_of_repliesFit party adv π A codec cap ⟨C, Z, z⟩ κ
      (hcap κ r draw hw z hz)
  rw [heq, Game.advantage_self]

end Crypto.Protocols.UC

end UCTransfer

section Sharpness

namespace Crypto.Protocols.UC.WordInterface

private def sharpnessPort : WordPort Unit (List Bool) where
  query := Turing.MultiTapeTM.encUnit
  queryDecoder := Turing.MultiTapeTM.Decoder.unit
  reply := Turing.MultiTapeTM.encBits
  replyDecoder := Turing.MultiTapeTM.Decoder.bits

private def sharpnessBoolPort : WordPort Unit Bool where
  query := Turing.MultiTapeTM.encUnit
  queryDecoder := Turing.MultiTapeTM.Decoder.unit
  reply := Turing.MultiTapeTM.encBool
  replyDecoder := Turing.MultiTapeTM.Decoder.bool

private noncomputable def sharpnessOracle (L : ℕ) : (q : Unit) → StateT PUnit PMF (List Bool)
  | (), s => PMF.pure (List.replicate (L + 1) true, s)

private def sharpnessEnv (L : ℕ) :
    ℕ → List Bool → ProbOracleComp (netSpec Unit (List Bool)) Bool :=
  fun _ _ => (fun r => decide (r.length = L + 1)) <$> ProbOracleComp.query ()

private theorem sharpnessEnv_isQueryBounded (L κ : ℕ) (aux : List Bool) :
    (sharpnessEnv L κ aux).IsQueryBounded 1 := by
  unfold sharpnessEnv
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query ())

private theorem sharpnessEnv_totalCallsBounded (L κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (sharpnessEnv L κ aux) 1 := by
  unfold sharpnessEnv
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (Sum.inr ()))

private theorem advantage_sharpnessEnv (L : ℕ) {limit : ℕ} (hlim : limit ≤ L)
    (κ : ℕ) (aux : List Bool) :
    Game.advantage
      (typedOracleGame (fun _ => sharpnessOracle L) (fun _ => PMF.pure PUnit.unit) aux
        (sharpnessEnv L) κ)
      (wordInterfaceLoweredGame (WordInterface.net sharpnessPort)
        (fun _ => (WordInterface.net sharpnessPort).encodeOracle (sharpnessOracle L))
        (fun _ => PMF.pure PUnit.unit) (fun _ => limit) aux (sharpnessEnv L) κ) =
      1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_)
    (fun b hb => ?_)
  · supp_cases hb [typedOracleGame, sharpnessEnv, sharpnessOracle, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query]
    simp
  · supp_cases hb [wordInterfaceLoweredGame, sharpnessEnv, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.runWith_map,
      runWith_encodeOracle_lowerQuery, truncOracle, sharpnessOracle]
    have hdec : Turing.MultiTapeTM.Decoder.bits.decode (List.replicate (min limit (L + 1)) true) =
        List.replicate (min limit (L + 1)) true :=
      Turing.MultiTapeTM.Decoder.bits.decode_enc _
    simp [WordInterface.net, sharpnessPort, Turing.MultiTapeTM.encBits_apply, List.take_replicate,
      hdec, show min limit (L + 1) ≠ L + 1 by omega]

private theorem sharpnessOracle_reply_le (L : ℕ) (q : Unit) (s : PUnit)
    (x : List Bool × PUnit) (hx : x ∈ (sharpnessOracle L q s).support) :
    ((WordInterface.net sharpnessPort).reply q x.1).length ≤ L + 1 := by
  rcases q with ⟨⟩
  simp only [sharpnessOracle, PMF.support_pure, Set.mem_singleton_iff] at hx
  rcases hx with rfl
  simp [WordInterface.net, sharpnessPort]

/-- **Sharpness of the `L`-bit reply cap (`1`-query oracle distinguisher)**: for every reply
length `L` and auxiliary input `aux`, there exist a `WordInterface`, stateful oracle whose encoded
replies fit in `L + 1` bits (`0`-error indistinguishable for `L + 1 ≤ limit`), and `1`-query
distinguisher `A` (`WithinOracleQueries aux` and total calls `OracleComp.IsQueryBounded`) that
attains distinguishing advantage `= 1` for every truncation cap `limit ≤ L`, refuting any concrete
error bound strictly below `1`. -/
theorem exists_wordInterfaceLoweredGame_truncation_sharpness (L : ℕ) (aux : List Bool) :
    ∃ (I : WordInterface (netSpec Unit (List Bool)))
      (oracle : (q : Unit) → StateT PUnit PMF (List Bool))
      (A : ℕ → List Bool → ProbOracleComp (netSpec Unit (List Bool)) Bool),
      (∀ κ, WithinOracleQueries aux κ 1 A) ∧
      (∀ κ, OracleComp.IsQueryBounded (A κ aux) 1) ∧
      (∀ q s, ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ L + 1) ∧
      (∀ {limit : ℕ}, L + 1 ≤ limit →
        Game.IndistinguishableWithin
          (typedOracleGame (fun _ => oracle) (fun _ => PMF.pure PUnit.unit) aux)
          (wordInterfaceLoweredGame I (fun _ => I.encodeOracle oracle)
            (fun _ => PMF.pure PUnit.unit) (fun _ => limit) aux)
          (WithinOracleQueries aux) (fun _ _ => 0)) ∧
      ∀ {limit : ℕ}, limit ≤ L →
        (∀ κ,
          Game.advantage
            (typedOracleGame (fun _ => oracle) (fun _ => PMF.pure PUnit.unit) aux A κ)
            (wordInterfaceLoweredGame I (fun _ => I.encodeOracle oracle)
              (fun _ => PMF.pure PUnit.unit) (fun _ => limit) aux A κ) = 1) ∧
        ∀ ε : ℕ → ℕ → ℝ≥0, (∃ κ', ε κ' 1 < 1) →
          ¬ Game.IndistinguishableWithin
            (typedOracleGame (fun _ => oracle) (fun _ => PMF.pure PUnit.unit) aux)
            (wordInterfaceLoweredGame I (fun _ => I.encodeOracle oracle)
              (fun _ => PMF.pure PUnit.unit) (fun _ => limit) aux)
            (WithinOracleQueries aux) ε := by
  refine ⟨WordInterface.net sharpnessPort, sharpnessOracle L, sharpnessEnv L,
    fun κ => sharpnessEnv_isQueryBounded L κ aux,
    fun κ => sharpnessEnv_totalCallsBounded L κ aux, sharpnessOracle_reply_le L,
    fun {limit} hlim => wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_fit
      (WordInterface.net sharpnessPort) (fun _ => sharpnessOracle L)
      (fun _ => PMF.pure PUnit.unit) (fun _ => limit) aux (WithinOracleQueries aux)
      (fun _ q s x hx => (sharpnessOracle_reply_le L q s x hx).trans hlim),
    fun {limit} hlim => ⟨fun κ => advantage_sharpnessEnv L hlim κ aux, ?_⟩⟩
  rintro ε ⟨κ', hlt⟩
  exact Game.IndistinguishableWithin.not_of_lt κ' 1 (sharpnessEnv L)
    (sharpnessEnv_isQueryBounded L κ' aux)
    (by simpa only [advantage_sharpnessEnv L hlim κ' aux] using hlt)

private def sharpnessUcProtocol (L : ℕ) : Protocol 1 Unit Bool Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure (List.replicate (L + 1) true, s) }

private def sharpnessUcAdv : ExecAdversary 1 Unit Bool Unit (List Bool) Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle _ := StateT.lift do
      let r ← queryNet (.inr ())
      match r with
      | .inl _ => pure []
      | .inr bits => pure bits }

private def sharpnessUcTest (L : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    UCTest 1 Unit Bool Unit (List Bool) where
  corrupted := C
  env _ _ := (fun r => decide (r.length = L + 1)) <$> queryAdv ()
  aux := aux

private theorem sharpnessUcTest_ucWithinCalls (L κ : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ucWithinCalls κ 1 (sharpnessUcTest L C aux) := by
  unfold ucWithinCalls sharpnessUcTest queryAdv
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ())))

private theorem advantage_uc_sharpnessEnv (L : ℕ) {limit : ℕ} (hlim : limit ≤ L) (κ : ℕ)
    (C : Finset (Fin 1)) (aux : List Bool) :
    Game.advantage
      (ucGame (sharpnessUcProtocol L) sharpnessUcAdv (sharpnessUcTest L C aux) κ)
      (ucWordGame (WordPort.party (n := 1) sharpnessBoolPort) sharpnessPort (fun _ => limit)
        (sharpnessUcProtocol L) sharpnessUcAdv (sharpnessUcTest L C aux) κ) =
      1 := by
  have hstep : ∀ s : (execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).State,
      Machine.closeEval
        (((execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).handle (.inr ())).run s) =
        PMF.pure (List.replicate (L + 1) true, s) := fun ⟨⟨⟩, ⟨⟩⟩ => rfl
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_)
    (fun b hb => ?_)
  · supp_cases hb [ucGame_eq_bind_execOracle, execOracle, sharpnessUcTest, queryAdv,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hstep]
    simp
  · supp_cases hb [ucWordGame, sharpnessUcTest, queryAdv, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.runWith_map,
      runWith_encodeOracle_lowerQuery, truncOracle, hstep]
    have hdec : Turing.MultiTapeTM.Decoder.bits.decode (List.replicate (min limit (L + 1)) true) =
        List.replicate (min limit (L + 1)) true :=
      Turing.MultiTapeTM.Decoder.bits.decode_enc _
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, sharpnessPort,
      Turing.MultiTapeTM.encBits_apply, List.take_replicate, hdec,
      show min limit (L + 1) ≠ L + 1 by omega]

private theorem sharpnessUc_reply_le (L κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).State)
    (x : execSpec 1 Unit Bool Unit (List Bool) q ×
      (execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).State)
    (hx : x ∈ (Machine.closeEval
      (((execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).handle q).run s)).support) :
    ((WordInterface.exec (WordPort.party (n := 1) sharpnessBoolPort) sharpnessPort).reply
      q x.1).length ≤ L + 1 := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
  · have hstep :
        Machine.closeEval
          (((execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).handle (.inl (i, ()))).run
            s) =
          PMF.pure ((none : execSpec 1 Unit Bool Unit (List Bool) (.inl (i, ()))), s) := by
      by_cases hi : i ∈ C
      · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure, Machine.closeEval_pure]
      · rw [execMachine_handle_inl_of_notMem (hi := hi), Machine.closeEval_map]
        rcases s with ⟨⟨⟩, ⟨⟩⟩
        change PMF.map (fun p : Option Bool × PUnit => (p.1, (PUnit.unit, p.2)))
          (Machine.closeEval (pure (none, PUnit.unit))) = _
        rw [Machine.closeEval_pure, PMF.pure_map]
        rfl
    rw [hstep] at hx
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
    rcases hx with rfl
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party]
  · have hstep :
        Machine.closeEval
          (((execMachine (sharpnessUcProtocol L) sharpnessUcAdv κ C).handle (.inr ())).run s) =
          PMF.pure
            ((List.replicate (L + 1) true : execSpec 1 Unit Bool Unit (List Bool) (.inr ())),
              s) := by
      rcases s with ⟨⟨⟩, ⟨⟩⟩
      rfl
    rw [hstep] at hx
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
    rcases hx with rfl
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, sharpnessPort]

/-- **UC `1`-query sharpness of the `L`-bit reply cap**: for every reply length `L`, corruption set
`C`, and auxiliary input `aux`, there exist UC word ports, protocol, adversary, and `1`-call
environment bundle `test` (`ucWithinCalls κ 1 test`) whose supported machine replies fit in `L + 1`
bits (`0`-error indistinguishable between `ucGame` and `ucWordGame` for `L + 1 ≤ limit`), while
achieving distinguishing advantage `= 1` for every truncation cap `limit ≤ L`, refuting any
concrete error bound strictly below `1`. -/
theorem exists_ucWordGame_truncation_sharpness (L : ℕ) (C : Finset (Fin 1)) (aux : List Bool) :
    ∃ (party : WordPort (Fin 1 × Unit) (Option Bool))
      (adv : WordPort Unit (List Bool))
      (π : Protocol 1 Unit Bool Unit (List Bool))
      (A : ExecAdversary 1 Unit Bool Unit (List Bool) Unit (List Bool))
      (test : UCTest 1 Unit Bool Unit (List Bool)),
      test.corrupted = C ∧
      test.aux = aux ∧
      (∀ κ, ucWithinCalls κ 1 test) ∧
      (∀ κ C' q s x,
        x ∈ (Machine.closeEval (((execMachine π A κ C').handle q).run s)).support →
        ((WordInterface.exec party adv).reply q x.1).length ≤ L + 1) ∧
      (∀ {limit : ℕ}, L + 1 ≤ limit →
        Game.IndistinguishableWithin (ucGame π A)
          (ucWordGame party adv (fun _ => limit) π A) ucWithinCalls (fun _ _ => 0)) ∧
      ∀ {limit : ℕ}, limit ≤ L →
        (∀ κ,
          Game.advantage (ucGame π A test κ)
            (ucWordGame party adv (fun _ => limit) π A test κ) = 1) ∧
        ∀ ε : ℕ → ℕ → ℝ≥0, (∃ κ', ε κ' 1 < 1) →
          ¬ Game.IndistinguishableWithin (ucGame π A) (ucWordGame party adv (fun _ => limit) π A)
            ucWithinCalls ε := by
  refine ⟨WordPort.party (n := 1) sharpnessBoolPort, sharpnessPort, sharpnessUcProtocol L,
    sharpnessUcAdv, sharpnessUcTest L C aux, rfl, rfl,
    fun κ => sharpnessUcTest_ucWithinCalls L κ C aux, sharpnessUc_reply_le L,
    fun {limit} hlim => ucWordGame_indistinguishableWithin_of_fit
      (WordPort.party (n := 1) sharpnessBoolPort) sharpnessPort (fun _ => limit)
      (sharpnessUcProtocol L) sharpnessUcAdv ucWithinCalls
      fun κ _ test' _ q s x hx => (sharpnessUc_reply_le L κ test'.corrupted q s x hx).trans hlim,
    fun {limit} hlim => ⟨fun κ => advantage_uc_sharpnessEnv L hlim κ C aux, ?_⟩⟩
  rintro ε ⟨κ', hlt⟩
  exact Game.IndistinguishableWithin.not_of_lt κ' 1 (sharpnessUcTest L C aux)
    (sharpnessUcTest_ucWithinCalls L κ' C aux)
    (by simpa only [advantage_uc_sharpnessEnv L hlim κ' C aux] using hlt)

end Crypto.Protocols.UC.WordInterface

end Sharpness

end Cslib
