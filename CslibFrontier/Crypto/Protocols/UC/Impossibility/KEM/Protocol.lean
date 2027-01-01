/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KEM
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Plain-Model KEM Protocol Wrappers and Session-Guessing Environments

This module defines the plain-model two-party KEM scheme interface (`PlainKEMScheme`), its
pull-port UC protocol wrapper matching `fkem`'s `(KEMInput, KEMOutput)` interface (`toProtocol`,
where `deliverKeyGen` ignores its parameter and outputs receiver `0`'s own sampled public key
`pk0`), call-budget theorems, exact honest completeness (`honestKEMEnv`), and the generic two-phase
session key-guessing environment (`kemSessionGuessEnv`) with both total and external-query budgets.

These definitions support the statistical call-bounded UC impossibility results proved in
`CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM.lean` (distinct from computational PPT
IND-CCA realization).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainKEMScheme`, `PlainKEMScheme.correctProb`: plain-model KEM
  algorithms and correctness.
* `Cslib.Crypto.Protocols.UC.PlainKEMPending0`, `PlainKEMBackPending0`, `PlainKEMNetQ`,
  `PlainKEMNetR`, `PlainKEMState`: pull-port interface and state for `toProtocol`.
* `Cslib.Crypto.Protocols.UC.plainKEMOnInput`, `plainKEMOnNet`, `PlainKEMScheme.toProtocol`:
  transitions and protocol wrapper matching `fkem`'s `(KEMInput, KEMOutput)` interface.
* `Cslib.Crypto.Protocols.UC.honestKEMEnv`, `kemSessionGuessEnv`: honest completeness and generic
  post-encapsulation key-guessing environments.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocol_isBounded`,
  `PlainKEMScheme.toProtocol_polyBounded`: call budgets.
* `Cslib.Crypto.Protocols.UC.eval_exec_dummy_toProtocol`,
  `Cslib.Crypto.Protocols.UC.eval_exec_honestKEMEnv_toProtocol`: dummy-adversary unfolding and
  exact honest completeness equal to `correctProb`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_kemSessionGuessEnv`,
  `isExtQueryBounded_kemSessionGuessEnv`: explicit total and external-query call budgets.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

/-! ### Plain-model KEM scheme and pull-port protocol wrapper -/

/-- Plain-model two-party KEM scheme with receiver secret state `SK` and bit-list public keys,
ciphertexts, and session keys matching `fkem`. -/
structure PlainKEMScheme (SK : Type) : Type where
  /-- Key-generation sampler outputting `(pk, sk)`. -/
  keyGen : ℕ → ProbComp (List Bool × SK)
  /-- Encapsulation sampler taking `pk` and outputting `(c, k)`. -/
  encap : ℕ → List Bool → ProbComp (List Bool × List Bool)
  /-- Decapsulation sampler taking `(sk, c)` and outputting `k?`. -/
  decap : ℕ → SK → List Bool → ProbComp (Option (List Bool))

/-- Honest encapsulation/decapsulation correctness probability of `scheme` at parameter
`kappa`. -/
noncomputable def PlainKEMScheme.correctProb {SK : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) : ℝ≥0 :=
  Game.succProbability
    (do
      let (pk, sk) ← scheme.keyGen κ
      let (c, k) ← scheme.encap κ pk
      let k' ← scheme.decap κ sk c
      pure (decide (k' = some k))).eval

/-- Pending request slot for receiver `0` in `PlainKEMScheme.toProtocol`. -/
inductive PlainKEMPending0 : Type
  | keyGen (pk : List Bool)
  | decap (c : List Bool) (k? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Network-visible pending request slot for receiver `0` (hides `sk` and decapsulated keys). -/
inductive PlainKEMBackPending0 : Type
  | keyGen (pk : List Bool)
  | decap (c : List Bool)
  deriving DecidableEq, Repr

/-- Network queries for `PlainKEMScheme.toProtocol`. -/
inductive PlainKEMNetQ : Type
  | readPending0
  | readPending1
  | deliverKeyGen (pk : List Bool)
  | deliverEncap
  | deliverDecap
  deriving DecidableEq, Repr

/-- Network replies for `PlainKEMScheme.toProtocol`. -/
inductive PlainKEMNetR : Type
  | pending0 (p : Option PlainKEMBackPending0)
  | pending1 (pk? : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Machine state for `PlainKEMScheme.toProtocol`. -/
structure PlainKEMState (SK : Type) : Type where
  /-- Receiver `0`'s secret key, latched when `keyGen` is submitted. -/
  sk : Option SK := none
  /-- Public key registered for receiver `0` when `deliverKeyGen` completes. -/
  pk : Option (List Bool) := none
  /-- Receiver `0`'s pending operation awaiting network delivery. -/
  pending0 : Option PlainKEMPending0 := none
  /-- Receiver `0`'s delivered output awaiting `poll`. -/
  ready0 : Option KEMOutput := none
  /-- Sender `1`'s pending `(pk', c, k)` awaiting network delivery. -/
  pending1 : Option (List Bool × List Bool × List Bool) := none
  /-- Sender `1`'s delivered `(c, k)` awaiting `poll`. -/
  ready1 : Option (List Bool × List Bool) := none

/-- Party-port transition for `PlainKEMScheme.toProtocol`. -/
def plainKEMOnInput {SK : Type} (scheme : PlainKEMScheme SK) (κ : ℕ) (i : Fin 2) (x : KEMInput)
    (s : PlainKEMState SK) : ProbComp (Option KEMOutput × PlainKEMState SK) :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.pk.isNone && s.pending0.isNone && s.ready0.isNone then do
        let (pk0, sk0) ← scheme.keyGen κ
        pure (none, { s with sk := some sk0, pending0 := some (.keyGen pk0) })
      else pure (none, s)
    | .decap c =>
      match s.sk with
      | some sk0 =>
        if s.pending0.isNone && s.ready0.isNone then do
          let k? ← scheme.decap κ sk0 c
          pure (none, { s with pending0 := some (.decap c k?) })
        else pure (none, s)
      | none => pure (none, s)
    | .poll =>
      match s.ready0 with
      | none => pure (none, s)
      | some out => pure (some out, { s with ready0 := none })
    | .encap _ => pure (none, s)
  else
    match x with
    | .encap pk' =>
      if s.pending1.isNone && s.ready1.isNone then do
        let (c, k) ← scheme.encap κ pk'
        pure (none, { s with pending1 := some (pk', c, k) })
      else pure (none, s)
    | .poll =>
      match s.ready1 with
      | none => pure (none, s)
      | some (c, k) => pure (some (.encapped c k), { s with ready1 := none })
    | _ => pure (none, s)

/-- Pure network transition for `PlainKEMScheme.toProtocol`: `deliverKeyGen` ignores its
parameter and releases receiver `0`'s own sampled public key `pk0`. -/
def plainKEMOnNet {SK : Type} (q : PlainKEMNetQ)
    (s : PlainKEMState SK) : PlainKEMNetR × PlainKEMState SK :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some (.keyGen pk0) => (.pending0 (some (.keyGen pk0)), s)
    | some (.decap c _) => (.pending0 (some (.decap c)), s)
  | .readPending1 => (.pending1 (s.pending1.map fun (pk', _, _) => pk'), s)
  | .deliverKeyGen _ =>
    match s.pending0 with
    | some (.keyGen pk0) =>
      if s.pk.isNone then
        (.ack, { s with pk := some pk0, pending0 := none, ready0 := some (.publicKey pk0) })
      else (.ack, s)
    | _ => (.ack, s)
  | .deliverEncap =>
    match s.pending1 with
    | some (_, c, k) => (.ack, { s with pending1 := none, ready1 := some (c, k) })
    | none => (.ack, s)
  | .deliverDecap =>
    match s.pending0 with
    | some (.decap _ k?) => (.ack, { s with pending0 := none, ready0 := some (.key k?) })
    | _ => (.ack, s)

/-- Plain-model KEM protocol wrapper matching `fkem`'s `(KEMInput, KEMOutput)` interface, where
`deliverKeyGen` ignores its parameter and outputs receiver `0`'s own sampled public key `pk0`. -/
def PlainKEMScheme.toProtocol {SK : Type} (scheme : PlainKEMScheme SK) :
    Protocol 2 KEMInput KEMOutput PlainKEMNetQ PlainKEMNetR :=
  fun κ _ =>
    { State := PlainKEMState SK
      init := pure {}
      handle := fun q s =>
        match q with
        | .inl (i, x) => ProbOracleComp.sample (plainKEMOnInput scheme κ i x s)
        | .inr nq => pure (plainKEMOnNet nq s) }

end Cslib.Crypto.Protocols.UC

end

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

/-! ### Call budgets for `toProtocol` -/

private theorem plainKEMOnInput_isQueryBounded {SK : Type} (scheme : PlainKEMScheme SK)
    {κ bKG bE bD : ℕ} (i : Fin 2) (x : KEMInput) (s : PlainKEMState SK)
    (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hE : ∀ pk, (scheme.encap κ pk).IsQueryBounded bE)
    (hD : ∀ sk c, (scheme.decap κ sk c).IsQueryBounded bD) :
    (plainKEMOnInput scheme κ i x s).IsQueryBounded (max bKG (max bE bD)) := by
  have hp : ∀ x : Option KEMOutput × PlainKEMState SK, (pure x : ProbComp _).IsQueryBounded 0 :=
    fun x => .pure x 0
  dsimp only [plainKEMOnInput]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> cases x <;> dsimp only
  · split_ifs
    · exact (hKG.bind fun _ => hp _).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _
  · rcases s.sk with _ | sk0
    · exact .pure _ _
    · split_ifs
      · exact ((hD sk0 _).bind fun _ => hp _).mono (by omega)
      · exact .pure _ _
  · rcases s.ready0 with _ | _ <;> exact .pure _ _
  · exact .pure _ _
  · split_ifs
    · exact ((hE _).bind fun _ => hp _).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _
  · rcases s.ready1 with _ | _ <;> exact .pure _ _

/-- Per-activation call budget for `scheme.toProtocol`. -/
theorem PlainKEMScheme.toProtocol_isBounded {SK : Type} (scheme : PlainKEMScheme SK)
    {bKG bE bD : ℕ} (κ : ℕ) (C : Finset (Fin 2))
    (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hE : ∀ pk, (scheme.encap κ pk).IsQueryBounded bE)
    (hD : ∀ sk c, (scheme.decap κ sk c).IsQueryBounded bD) :
    (scheme.toProtocol κ C).IsBounded (max bKG (max bE bD)) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · exact Machine.isQueryBounded_sample (plainKEMOnInput_isQueryBounded scheme i x s hKG hE hD)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Polynomial call budget for `scheme.toProtocol`. -/
theorem PlainKEMScheme.toProtocol_polyBounded {SK : Type} (scheme : PlainKEMScheme SK)
    {pKG pE pD : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hE : ∀ κ pk, (scheme.encap κ pk).IsQueryBounded (pE.eval κ))
    (hD : ∀ κ sk c, (scheme.decap κ sk c).IsQueryBounded (pD.eval κ)) :
    scheme.toProtocol.PolyBounded (pKG + pE + pD) := fun κ C =>
  (scheme.toProtocol_isBounded κ C (hKG κ) (hE κ) (hD κ)).mono (by
    simp only [Polynomial.eval_add]
    omega)

/-! ### Honest completeness and generic session-guessing environments -/

/-- Honest relaying environment at `C = empty`: forwards `pk` from `readPending0` into
`deliverKeyGen pk`, relays `encap` and `decap`, and checks that receiver `0` recovers sender `1`'s
key. -/
@[expose] def honestKEMEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let r0 ← queryAdv (.inr .readPending0)
    match r0 with
    | .inr (.pending0 (some (.keyGen pk))) =>
      let _ ← queryAdv (.inr (.deliverKeyGen pk))
      let out0 ← queryParty 0 .poll
      match out0 with
      | some (.publicKey pkOut) =>
        let _ ← queryParty 1 (.encap pkOut)
        let _ ← queryAdv (.inr .deliverEncap)
        let out1 ← queryParty 1 .poll
        match out1 with
        | some (.encapped c k) =>
          let _ ← queryParty 0 (.decap c)
          let _ ← queryAdv (.inr .deliverDecap)
          let out2 ← queryParty 0 .poll
          return decide (out2 = some (.key (some k)))
        | _ => return false
      | _ => return false
    | _ => return false

/-- Coerce `PlainKEMState SK` to `corruptRouter empty (scheme.toProtocol kappa empty)`. -/
@[expose] def plainKEMRouterState {SK : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) (s : PlainKEMState SK) :
    (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).State := s

/-- Party-port `closeEval` stepping equation for
`corruptRouter empty (scheme.toProtocol kappa empty)`. -/
theorem plainRouter_closeEval_inl_bind {SK α : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) (i : Fin 2) (x : KEMInput)
    (k : Option KEMOutput → ProbOracleComp
      (protocolSpec 2 KEMInput KEMOutput
        (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR)) α)
    (s : PlainKEMState SK) :
    Machine.closeEval
      ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainKEMRouterState scheme κ s)) =
      (plainKEMOnInput scheme κ i x s).eval.bind fun (out, s') =>
        Machine.closeEval
          ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
            (k out) (plainKEMRouterState scheme κ s')) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  change (Machine.closeEval (ProbOracleComp.sample (plainKEMOnInput scheme κ i x s))).bind _ = _
  simp only [Machine.closeEval, Machine.closeProgram_sample]
  rfl

/-- Network-port `closeEval` stepping equation for
`corruptRouter empty (scheme.toProtocol kappa empty)`. -/
theorem plainRouter_closeEval_inr_bind {SK α : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) (nq : PlainKEMNetQ)
    (k : RoutedNetR KEMOutput PlainKEMNetR → ProbOracleComp
      (protocolSpec 2 KEMInput KEMOutput
        (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR)) α)
    (s : PlainKEMState SK) :
    Machine.closeEval
      ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
        (queryAdv (.inr nq) >>= k) (plainKEMRouterState scheme κ s)) =
      Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (k (.inr (plainKEMOnNet nq s).1))
          (plainKEMRouterState scheme κ (plainKEMOnNet nq s).2)) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind, corruptRouter_handle_inr_inr]
  exact PMF.pure_bind _ _

/-- Unfold dummy-adversary execution against `scheme.toProtocol` at `C = empty` to `closeEval`
from the empty `PlainKEMState`. -/
theorem eval_exec_dummy_toProtocol {SK : Type} (scheme : PlainKEMScheme SK)
    (Z : Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ Z κ z).eval =
      (Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (Z κ z) (plainKEMRouterState scheme κ {}))).map Prod.fst := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).init =
      pure (plainKEMRouterState scheme κ {}) from rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- Exact honest completeness of `honestKEMEnv` against `scheme.toProtocol`: recovers
`scheme.correctProb kappa`. -/
theorem eval_exec_honestKEMEnv_toProtocol {SK : Type} (scheme : PlainKEMScheme SK)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ honestKEMEnv κ z).eval =
      scheme.correctProb κ := by
  have heq :
      (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ honestKEMEnv κ z).eval =
        (do
          let (pk, sk) ← scheme.keyGen κ
          let (c, k) ← scheme.encap κ pk
          let k' ← scheme.decap κ sk c
          pure (decide (k' = some k))).eval := by
    rw [eval_exec_dummy_toProtocol]
    dsimp only [honestKEMEnv]
    rw [plainRouter_closeEval_inl_bind]
    simp only [plainKEMOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
    rw [plainRouter_closeEval_inr_bind]
    dsimp only [plainKEMOnNet]
    rw [plainRouter_closeEval_inr_bind]
    simp only [plainKEMOnNet, Option.isNone_none, ↓reduceIte]
    rw [plainRouter_closeEval_inl_bind]
    simp only [plainKEMOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    rw [plainRouter_closeEval_inl_bind]
    simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      Option.isNone_none, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨c, k⟩ => ?_)
    rw [plainRouter_closeEval_inr_bind]
    dsimp only [plainKEMOnNet]
    rw [plainRouter_closeEval_inl_bind]
    simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind]
    rw [plainRouter_closeEval_inl_bind]
    simp only [plainKEMOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun k' => ?_)
    rw [plainRouter_closeEval_inr_bind]
    dsimp only [plainKEMOnNet]
    rw [plainRouter_closeEval_inl_bind]
    simp only [plainKEMOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, Option.some.injEq,
      KEMOutput.key.injEq]
  rw [heq]
  rfl

/-- Generic two-phase session key-guessing environment at `C = empty`: samples
`st <- setup kappa z`, triggers `0.keyGen`, invokes `adv1 st`, polls `0` for `pkOut`, triggers
`1.encap pkOut`, invokes `adv2 st pkOut`, polls `1` for `(c, k)`, runs `guess kappa st pkOut c`,
and tests equality with `some k`. -/
@[expose] def kemSessionGuessEnv {AdvQ AdvR stZ : Type}
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool))) :
    Environment 2 KEMInput KEMOutput AdvQ AdvR :=
  fun κ z => do
    let st ← ProbOracleComp.sample (setup κ z)
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (adv1 st)
    let out0 ← queryParty 0 .poll
    match out0 with
    | some (.publicKey pkOut) =>
      let _ ← queryParty 1 (.encap pkOut)
      let _ ← queryAdv (adv2 st pkOut)
      let out1 ← queryParty 1 .poll
      match out1 with
      | some (.encapped c k) =>
        let k? ← ProbOracleComp.sample (guess κ st pkOut c)
        return decide (k? = some k)
      | _ => return false
    | _ => return false

/-- Total sampling + external-query call budget for `kemSessionGuessEnv`. -/
theorem isQueryBounded_kemSessionGuessEnv {AdvQ AdvR stZ : Type}
    {setup : ℕ → List Bool → ProbComp stZ}
    {adv1 : stZ → AdvQ} {adv2 : stZ → List Bool → AdvQ}
    {guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool))}
    {κ tSetup tGuess : ℕ} (z : List Bool)
    (hSetup : (setup κ z).IsQueryBounded tSetup)
    (hGuess : ∀ st pk c, (guess κ st pk c).IsQueryBounded tGuess) :
    OracleComp.IsQueryBounded (kemSessionGuessEnv (AdvR := AdvR) setup adv1 adv2 guess κ z)
      (tSetup + tGuess + 6) := by
  dsimp only [kemSessionGuessEnv, queryParty, queryAdv]
  have h1 := Machine.isQueryBounded_sample (I := execSpec 2 KEMInput KEMOutput AdvQ AdvR) hSetup
  refine (h1.bind (m := tGuess + 6) fun st => ?_).mono (by omega)
  refine ((OracleComp.IsCostBounded.query (spec := _) _).bind (m := tGuess + 5) fun _ => ?_).mono
    (by omega)
  refine ((OracleComp.IsCostBounded.query (spec := _) _).bind (m := tGuess + 4) fun _ => ?_).mono
    (by omega)
  refine ((OracleComp.IsCostBounded.query (spec := _) _).bind (m := tGuess + 3)
    fun out0 => ?_).mono (by omega)
  rcases out0 with _ | (pkOut | _ | _)
  · exact .pure _ _
  · refine ((OracleComp.IsCostBounded.query (spec := _) _).bind (m := tGuess + 2)
      fun _ => ?_).mono (by omega)
    refine ((OracleComp.IsCostBounded.query (spec := _) _).bind (m := tGuess + 1)
      fun _ => ?_).mono (by omega)
    refine ((OracleComp.IsCostBounded.query (spec := _) _).bind (m := tGuess)
      fun out1 => ?_).mono (by omega)
    rcases out1 with _ | (_ | ⟨c, _⟩ | _)
    · exact .pure _ _
    · exact .pure _ _
    · exact ((Machine.isQueryBounded_sample (hGuess st pkOut c)).bind (m := 0) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _

/-- External-query budget `6` for `kemSessionGuessEnv` (private draws inside `setup` and `guess`
carry cost `0`). -/
theorem isExtQueryBounded_kemSessionGuessEnv {AdvQ AdvR stZ : Type}
    {setup : ℕ → List Bool → ProbComp stZ}
    {adv1 : stZ → AdvQ} {adv2 : stZ → List Bool → AdvQ}
    {guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool))}
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (kemSessionGuessEnv (AdvR := AdvR) setup adv1 adv2 guess κ z)
      6 := by
  dsimp only [kemSessionGuessEnv, queryParty, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.sample (setup κ z)).bind (m := 6) fun st => ?_).mono
    (by omega)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 5) fun _ => ?_).mono (by omega)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 4) fun _ => ?_).mono (by omega)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun out0 => ?_).mono (by omega)
  rcases out0 with _ | (pkOut | _ | _)
  · exact .pure _ _
  · refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ => ?_).mono (by omega)
    refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ => ?_).mono (by omega)
    refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun out1 => ?_).mono (by omega)
    rcases out1 with _ | (_ | ⟨c, _⟩ | _)
    · exact .pure _ _
    · exact .pure _ _
    · exact ((ProbOracleComp.IsQueryBounded.sample (guess κ st pkOut c)).bind (m := 0)
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _

end Cslib.Crypto.Protocols.UC
