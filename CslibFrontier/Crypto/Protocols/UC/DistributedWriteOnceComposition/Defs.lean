/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedConcrete
public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnce
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Per-party write-once distributed hybrid protocols: definitions and call budgets

Defines oracle-importing private-coin logging (`recordOracleCoins`), write-once instrumentation for
`AdaptiveHybridProtocol` (`AdaptiveHybridProtocol.withWriteOnce`), the structurally isolated hybrid
protocol builder `DistributedHybridProtocol` (with own-party subroutine queries via `ownPartySpec`
and `liftOwnParty`), its per-party write-once compiler
`DistributedHybridProtocol.toWriteOnceAdaptiveHybrid`, view-level projection/erasure helpers, and
tight heterogeneous and polynomial total-call budgets (including the init/step-separated
`DistributedHybridProtocol.distAbsorbBound`).

All definitions and theorems are original library infrastructure extending
`CslibFrontier.Crypto.Protocols.UC.DistributedProtocol`,
`CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnce`,
`CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage`, and
`CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition`, motivated by [Canetti2020], Section 7.1.1
(p. 28:71), as background context only.

## Scope

Statistical, call-bounded, fixed-`n`-party, single-subroutine, pull-only adaptive port model —
**not** the PPT interactive Turing machine model with write-once worktapes of [Canetti2020] §7.1.1:

* Budgets use `OracleComp.IsQueryBounded` / `Machine.IsBounded`, charging `1` per external
  subroutine query and `1` per private `ProbComp.unifFin` draw; local computation is unbounded.
* `DistributedHybridProtocol.onInput` restricts party `i` to `(parties i, net)` and its own
  subroutine port `(i, subX)` (`liftOwnParty i`); `onNet` accesses only `net` with no subroutine
  party queries. Shared `NetState` is not isolated across handlers.
* `toWriteOnceAdaptiveHybrid` reuses `PartyInitRecord`, `InitLoggedState`, `WriteOnceState`,
  `PartyActivationRecord`, and `DistributedWriteOnceView`, setting `memory := .erasing` so
  `CorruptionReport.history` is always `none` (no global `recordSnapshot` leakage) and
  `ViewStableOnCorrupt` holds unconditionally even when `onCorrupt` mutates `PartyState`.
* Outer `PartyActivationRecord.coins` logs only `ρ.onInput`'s private `ProbComp.unifFin` draws —
  not subroutine-internal coins, `initNet`/`onNet` coins, or a separate outer copy of discarded
  `(subX, subOut)` subroutine-call pairs (which live in `AdaptiveHybridView.sub` when `σ` exposes
  them, e.g. `DistributedProtocol.toWriteOnceAdaptive .nonErasing`, or in `PartyState`). Both
  honest and adversary-driven corrupted-party inputs append to `tapes i`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.recordOracleCoinsFrom`,
  `Cslib.Crypto.Protocols.UC.recordOracleCoins`: non-intrusive `ProbComp.unifFin` logging for
  oracle-importing `ProbOracleComp` programs.
* `Cslib.Crypto.Protocols.UC.ownPartySpec`, `Cslib.Crypto.Protocols.UC.liftOwnParty`: single-party
  subroutine interface and routing to `(i, subX)` in `partySpec`.
* `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.withWriteOnce`: write-once per-party activation
  and outer-coin wrapper for `AdaptiveHybridProtocol`.
* `Cslib.Crypto.Protocols.UC.DistWriteOnceState`,
  `Cslib.Crypto.Protocols.UC.CompWriteOnceRouterState`: state abbreviations for write-once
  distributed protocols and their `composeAdaptive` router states.
* `Cslib.Crypto.Protocols.UC.DistributedHybridProtocol`, `.toMachine`, `.toAdaptiveHybrid`,
  `.IsBoundedAt`, `.PolyBounded`, `.distAbsorbBound`, `.withInitRecord`,
  `.toWriteOnceAdaptiveHybrid`: distributed hybrid builder, budgets, and write-once compiler.
* `Cslib.Crypto.Protocols.UC.DistributedWriteOnceView.ofErasing`,
  `Cslib.Crypto.Protocols.UC.DistributedWriteOnceView.erase`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridView.bimap`: view-level lifting, erasure, and mapping.

## Main results

* `Cslib.Crypto.Protocols.UC.recordOracleCoins_bind`,
  `Cslib.Crypto.Protocols.UC.recordOracleCoins_sample`,
  `Cslib.Crypto.Protocols.UC.recordOracleCoins_empty`,
  `Cslib.Crypto.Protocols.UC.fst_map_recordOracleCoins`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_recordOracleCoins`,
  `Cslib.Crypto.Protocols.UC.queriesSatisfy_recordOracleCoins`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_liftOwnParty`,
  `Cslib.Crypto.Protocols.UC.queriesSatisfy_liftOwnParty`: coin-logging and own-party routing laws.
* `Cslib.Crypto.Protocols.UC.DistributedHybridProtocol.withInitRecord_isBoundedAt`,
  `Cslib.Crypto.Protocols.UC.DistributedHybridProtocol.withInitRecord_polyBounded`,
  `Cslib.Crypto.Protocols.UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_isBounded`,
  `Cslib.Crypto.Protocols.UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.DistributedHybridProtocol.mem_support_toWriteOnce_init_iff`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at`: zero-overhead
  call budgets, init/step-separated absorption budget, and initial-support characterization.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 7.1.1 (p. 28:71), background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)

/-! ### 1. Private-coin recording for oracle-importing computations -/

section OracleCoinTape

variable {ι : Type} {spec : ι → Type} {α β : Type}

/-- Execute a `ProbOracleComp spec` program from initial coin `tape`, appending every private
`ProbComp.unifFin k` draw `⟨k, r⟩` in oldest-first order and forwarding `spec` queries untouched. -/
@[expose] def recordOracleCoinsFrom (tape : OracleComp.Transcript unifSpec)
    (program : ProbOracleComp spec α) :
    ProbOracleComp spec (α × OracleComp.Transcript unifSpec) :=
  (OracleComp.interpret
    (m := StateT (OracleComp.Transcript unifSpec) (ProbOracleComp spec))
    (sumHandler
      (fun (k : ℕ) (t : OracleComp.Transcript unifSpec) => do
        let r ← ProbOracleComp.sample (ProbComp.unifFin k)
        pure (r, t ++ [Sigma.mk k r]))
      (fun (q : ι) (t : OracleComp.Transcript unifSpec) => do
        let r ← ProbOracleComp.query (spec := spec) q
        pure (r, t)))
    program).run tape

/-- Execute a `ProbOracleComp spec` program while logging every private `ProbComp.unifFin` draw in
oldest-first order and forwarding external `spec` queries without logging oracle-internal coins. -/
@[expose] def recordOracleCoins (program : ProbOracleComp spec α) :
    ProbOracleComp spec (α × OracleComp.Transcript unifSpec) :=
  recordOracleCoinsFrom [] program

/-- Pure values append no coins under `recordOracleCoinsFrom`. -/
@[simp] theorem recordOracleCoinsFrom_pure (tape : OracleComp.Transcript unifSpec) (a : α) :
    recordOracleCoinsFrom (spec := spec) tape (pure a) = pure (a, tape) := rfl

/-- Sequencing commutes with `recordOracleCoinsFrom` by threading the accumulated coin tape. -/
theorem recordOracleCoinsFrom_bind (tape : OracleComp.Transcript unifSpec)
    (program : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    recordOracleCoinsFrom tape (program >>= next) =
      recordOracleCoinsFrom tape program >>= fun p => recordOracleCoinsFrom p.2 (next p.1) := by
  dsimp only [recordOracleCoinsFrom]
  rw [OracleComp.interpret_bind, StateT.run_bind]

/-- A private `ProbComp.unifFin k` draw appends `⟨k, r⟩` to the accumulated coin tape. -/
@[simp] theorem recordOracleCoinsFrom_sample_unifFin (tape : OracleComp.Transcript unifSpec)
    (k : ℕ) :
    recordOracleCoinsFrom (spec := spec) tape (ProbOracleComp.sample (ProbComp.unifFin k)) =
      (fun r => (r, tape ++ [⟨k, r⟩])) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
  dsimp only [recordOracleCoinsFrom, ProbOracleComp.sample]
  rw [ProbComp.unifFin, OracleComp.substitute_query, OracleComp.interpret_query]
  exact bind_pure_comp _ _

/-- An external oracle query leaves the accumulated outer coin tape unchanged. -/
@[simp] theorem recordOracleCoinsFrom_query (tape : OracleComp.Transcript unifSpec) (q : ι) :
    recordOracleCoinsFrom tape (ProbOracleComp.query (spec := spec) q) =
      (fun r => (r, tape)) <$> ProbOracleComp.query (spec := spec) q := by
  dsimp only [recordOracleCoinsFrom, ProbOracleComp.query]
  rw [OracleComp.interpret_query]
  exact bind_pure_comp _ _

private theorem recordOracleCoinsFrom_append (t₁ t₂ : OracleComp.Transcript unifSpec)
    (program : ProbOracleComp spec α) :
    recordOracleCoinsFrom (t₁ ++ t₂) program =
      (fun p => (p.1, t₁ ++ p.2)) <$> recordOracleCoinsFrom t₂ program := by
  induction program using OracleComp.induction generalizing t₂ with
  | pure a => simp only [recordOracleCoinsFrom_pure, map_pure]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, recordOracleCoinsFrom_bind, recordOracleCoinsFrom_bind,
      map_bind]
    rcases q with k | q
    · have hq (t) : recordOracleCoinsFrom (spec := spec) t (OracleComp.query (.inl k)) =
          (fun r => (r, t ++ [⟨k, r⟩])) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        recordOracleCoinsFrom_sample_unifFin t k
      rw [hq (t₁ ++ t₂), hq t₂, bind_map_left, bind_map_left]
      refine bind_congr fun r => ?_
      rw [List.append_assoc]
      exact ih r (t₂ ++ [⟨k, r⟩])
    · change (recordOracleCoinsFrom (t₁ ++ t₂) (ProbOracleComp.query q) >>= _) =
        (recordOracleCoinsFrom t₂ (ProbOracleComp.query q) >>= _)
      rw [recordOracleCoinsFrom_query, recordOracleCoinsFrom_query, bind_map_left, bind_map_left]
      exact bind_congr fun r => ih r t₂

/-- Sequencing `recordOracleCoins` over a bind concatenates outer coin transcripts in order. -/
theorem recordOracleCoins_bind (program : ProbOracleComp spec α)
    (next : α → ProbOracleComp spec β) :
    recordOracleCoins (program >>= next) = do
      let (a, c₁) ← recordOracleCoins program
      let (b, c₂) ← recordOracleCoins (next a)
      return (b, c₁ ++ c₂) := by
  dsimp only [recordOracleCoins]
  rw [recordOracleCoinsFrom_bind]
  refine bind_congr fun ⟨a, c₁⟩ => ?_
  have h := recordOracleCoinsFrom_append c₁ [] (next a)
  rw [List.append_nil] at h
  rw [h, map_eq_pure_bind]

/-- On a closed `ProbComp` lifted via `ProbOracleComp.sample`, `recordOracleCoins` agrees with
`recordInitCoins`. -/
theorem recordOracleCoins_sample (p : ProbComp α) :
    recordOracleCoins (spec := spec) (ProbOracleComp.sample p) =
      ProbOracleComp.sample (recordInitCoins p) := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind k cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, recordOracleCoins_bind,
      recordInitCoins_bind, ProbOracleComp.sample_bind,
      show OracleComp.query (spec := unifSpec) k = ProbComp.unifFin k from rfl,
      recordInitCoins_unifFin, ProbOracleComp.sample_map, recordOracleCoins,
      recordOracleCoinsFrom_sample_unifFin, bind_map_left, bind_map_left]
    refine bind_congr fun r => ?_
    dsimp only
    rw [List.nil_append, ih r, ProbOracleComp.sample_bind]
    exact bind_congr fun ⟨_, _⟩ => rfl

/-- Over `OracleSpec.empty`, `recordOracleCoins` coincides identically with `recordCoins`. -/
theorem recordOracleCoins_empty (program : ProbOracleComp OracleSpec.empty α) :
    recordOracleCoins program = recordCoins program := by
  dsimp only [recordOracleCoins, recordOracleCoinsFrom, recordCoins, recordCoinsFrom]
  congr 2
  exact congrArg (sumHandler _) (funext fun q => q.elim)

private theorem fst_map_recordOracleCoinsFrom (tape : OracleComp.Transcript unifSpec)
    (program : ProbOracleComp spec α) :
    Prod.fst <$> recordOracleCoinsFrom tape program = program := by
  induction program using OracleComp.induction generalizing tape with
  | pure a => simp only [recordOracleCoinsFrom_pure, map_pure]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, recordOracleCoinsFrom_bind]
    rcases q with k | q
    · have hq : recordOracleCoinsFrom (spec := spec) tape (OracleComp.query (.inl k)) =
          (fun r => (r, tape ++ [⟨k, r⟩])) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        recordOracleCoinsFrom_sample_unifFin tape k
      rw [hq, bind_map_left, map_bind]
      exact bind_congr fun r => ih r (tape ++ [⟨k, r⟩])
    · change Prod.fst <$> (recordOracleCoinsFrom tape (ProbOracleComp.query q) >>= _) = _
      rw [recordOracleCoinsFrom_query, bind_map_left, map_bind]
      exact bind_congr fun r => ih r tape

/-- Forgetting the recorded coin tape from `recordOracleCoins` recovers `program` identically. -/
theorem fst_map_recordOracleCoins (program : ProbOracleComp spec α) :
    Prod.fst <$> recordOracleCoins program = program :=
  fst_map_recordOracleCoinsFrom [] program

/-- `recordOracleCoinsFrom` preserves any `OracleComp.IsCostBounded` budget with zero overhead. -/
theorem isCostBounded_recordOracleCoinsFrom {cost : ℕ ⊕ ι → ℕ}
    (tape : OracleComp.Transcript unifSpec) {program : ProbOracleComp spec α} {m : ℕ}
    (h : OracleComp.IsCostBounded cost program m) :
    OracleComp.IsCostBounded cost (recordOracleCoinsFrom tape program) m := by
  refine OracleComp.IsCostBounded.run_interpret (fun q t => ?_) h tape
  rcases q with k | q
  · have hq : ProbOracleComp.sample (spec := spec) (ProbComp.unifFin k) =
        OracleComp.query (spec := probOracleSpec spec) (.inl k) := by
      dsimp only [ProbOracleComp.sample, ProbComp.unifFin]
      exact OracleComp.substitute_query _ _
    change OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun r => pure (r, t ++ [⟨k, r⟩])) _
    rw [hq]
    exact (OracleComp.IsCostBounded.query (Sum.inl k)).bind_pure
  · exact (OracleComp.IsCostBounded.query (Sum.inr q)).bind_pure

/-- `recordOracleCoins` preserves total-call budgets (`OracleComp.IsQueryBounded`, counting both
private coins and external queries) with zero overhead. -/
theorem isQueryBounded_recordOracleCoins {program : ProbOracleComp spec α} {m : ℕ}
    (h : OracleComp.IsQueryBounded program m) :
    OracleComp.IsQueryBounded (recordOracleCoins program) m :=
  isCostBounded_recordOracleCoinsFrom [] h

/-- `recordOracleCoins` preserves every syntactic query predicate `OracleComp.QueriesSatisfy`. -/
theorem queriesSatisfy_recordOracleCoins {p : ℕ ⊕ ι → Prop} {program : ProbOracleComp spec α}
    (h : OracleComp.QueriesSatisfy p program) :
    OracleComp.QueriesSatisfy p (recordOracleCoins program) :=
  isCostBounded_recordOracleCoinsFrom [] h

end OracleCoinTape

/-! ### 2. Own-party subroutine routing and `AdaptiveHybridProtocol.withWriteOnce` -/

section OwnParty

variable {n : ℕ} {SubIn SubOut α β : Type}

/-- Single-party subroutine interface for `DistributedHybridProtocol.onInput`: each `subX : SubIn`
returns `Option SubOut`, routed exclusively to `(i, subX)` by `liftOwnParty i`. -/
abbrev ownPartySpec (SubIn SubOut : Type) : SubIn → Type := fun _ => Option SubOut

/-- Route a single-party subroutine computation exclusively to party `i`'s own port `(i, subX)` in
`partySpec n SubIn SubOut`, forwarding private coin draws unchanged. -/
@[expose] def liftOwnParty (i : Fin n) (program : ProbOracleComp (ownPartySpec SubIn SubOut) α) :
    ProbOracleComp (partySpec n SubIn SubOut) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (partySpec n SubIn SubOut)) (.inl k))
      fun subX => ProbOracleComp.query (spec := partySpec n SubIn SubOut) (i, subX))
    program

/-- A returned value passes through `liftOwnParty` unchanged. -/
@[simp] theorem liftOwnParty_pure (i : Fin n) (a : α) :
    liftOwnParty (SubIn := SubIn) (SubOut := SubOut) i (pure a) = pure a := rfl

/-- Sequencing commutes with `liftOwnParty`. -/
@[simp] theorem liftOwnParty_bind (i : Fin n)
    (program : ProbOracleComp (ownPartySpec SubIn SubOut) α)
    (next : α → ProbOracleComp (ownPartySpec SubIn SubOut) β) :
    liftOwnParty i (program >>= next) =
      liftOwnParty i program >>= fun a => liftOwnParty i (next a) :=
  OracleComp.interpret_bind _ _ _

/-- A single-party subroutine query `subX` routes to `(i, subX)` under `liftOwnParty i`. -/
@[simp] theorem liftOwnParty_query (i : Fin n) (subX : SubIn) :
    liftOwnParty i (ProbOracleComp.query (spec := ownPartySpec SubIn SubOut) subX) =
      ProbOracleComp.query (spec := partySpec n SubIn SubOut) (i, subX) :=
  OracleComp.interpret_query _ _

/-- A private coin computation passes through `liftOwnParty` unchanged. -/
@[simp] theorem liftOwnParty_sample (i : Fin n) (program : ProbComp α) :
    liftOwnParty (SubIn := SubIn) (SubOut := SubOut) i (ProbOracleComp.sample program) =
      ProbOracleComp.sample program := by
  dsimp only [liftOwnParty]
  exact (ProbOracleComp.interpret_sample _ _ program).trans
    (OracleComp.substitute_eq_interpret _ _).symm

/-- `liftOwnParty` preserves total-call budgets (`OracleComp.IsQueryBounded`) with zero overhead. -/
theorem isQueryBounded_liftOwnParty (i : Fin n)
    {program : ProbOracleComp (ownPartySpec SubIn SubOut) α} {m : ℕ}
    (h : OracleComp.IsQueryBounded program m) :
    OracleComp.IsQueryBounded (liftOwnParty i program) m :=
  OracleComp.IsCostBounded.interpret (fun q => by cases q <;> exact .query _) h

/-- Every external query emitted by `liftOwnParty i program` targets party `i`'s port `(i, _)`. -/
theorem queriesSatisfy_liftOwnParty (i : Fin n)
    (program : ProbOracleComp (ownPartySpec SubIn SubOut) α) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => q.1 = i)
      (liftOwnParty i program) := by
  induction program using OracleComp.induction with
  | pure a => exact .pure a
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, liftOwnParty_bind]
    refine OracleComp.QueriesSatisfy.bind ?_ ih
    rcases q with k | subX
    · dsimp only [liftOwnParty]
      rw [OracleComp.interpret_query]
      exact OracleComp.QueriesSatisfy.query trivial
    · exact (liftOwnParty_query i subX).symm ▸ OracleComp.QueriesSatisfy.query rfl

end OwnParty

section HybridWriteOnce

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View : Type}

/-- Wrap an `AdaptiveHybridProtocol` in per-party write-once activation and outer-coin storage,
mirroring `AdaptiveProtocol.withWriteOnce` via `recordOracleCoins` (retaining `memory := mem`;
`DistributedHybridProtocol.toWriteOnceAdaptiveHybrid` overrides `memory := .erasing`). -/
@[expose] def AdaptiveHybridProtocol.withWriteOnce
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View) (mem : PartyMemory) :
    AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut (WriteOnceView In Out View) where
  machine κ := {
    State := WriteOnceState (ρ.machine κ).State In Out View n
    init := (fun s₀ => { inner := s₀, tapes := fun _ => [] }) <$> (ρ.machine κ).init
    handle
      | .inl (i, x) => fun s => do
          let (res, coins) ← recordOracleCoins (((ρ.machine κ).handle (.inl (i, x))).run s.inner)
          let rec_ : PartyActivationRecord In Out View :=
            { input := x, output := res.1, coins := coins, postView := ρ.view κ i res.2 }
          pure (res.1, { s with
            inner := res.2
            tapes := fun j => if j = i then s.tapes i ++ [rec_] else s.tapes j })
      | .inr q => fun s => do
          let res ← ((ρ.machine κ).handle (.inr q)).run s.inner
          pure (res.1, { s with inner := res.2 }) }
  view κ i s :=
    { current := ρ.view κ i s.inner
      tape := if mem = .nonErasing then some (s.tapes i) else none }
  onCorrupt κ i s := { s with inner := ρ.onCorrupt κ i s.inner }
  memory := mem

/-- Applying initial corruptions `C₀` to `ρ.withWriteOnce mem` modifies only `inner` and keeps all
per-party write-once tapes unchanged. -/
theorem AdaptiveHybridProtocol.withWriteOnce_applyInitialCorruptions_eq
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View) (mem : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) (s : WriteOnceState (ρ.machine κ).State In Out View n) :
    (ρ.withWriteOnce mem).applyInitialCorruptions κ C₀ s =
      { s with inner := ρ.applyInitialCorruptions κ C₀ s.inner } := by
  have hfold : ∀ (is : List (Fin n)) (acc : WriteOnceState (ρ.machine κ).State In Out View n),
      is.foldl (fun a i => if i ∈ C₀ then (ρ.withWriteOnce mem).onCorrupt κ i a else a) acc =
        { acc with
          inner := is.foldl (fun a i => if i ∈ C₀ then ρ.onCorrupt κ i a else a) acc.inner } := by
    intro is
    induction is with
    | nil => exact fun _ => rfl
    | cons i rest ih =>
      intro acc
      dsimp only [List.foldl]
      by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte] <;> exact ih _
  exact hfold (List.finRange n) s

end HybridWriteOnce

/-! ### 3. `DistributedHybridProtocol`, write-once compilation, budgets, and view helpers -/

/-- Machine state of `DistributedProtocol.toWriteOnceAdaptive` and
`DistributedHybridProtocol.toWriteOnceAdaptiveHybrid`. -/
abbrev DistWriteOnceState (n : ℕ) (In Out PartyState NetState : Type) : Type :=
  WriteOnceState (DistributedState n (InitLoggedState PartyState) NetState) In Out PartyState n

/-- An `n`-party hybrid protocol with structurally isolated per-party local states, independent
`initParty` samplers, and own-party subroutine queries (`ownPartySpec SubIn SubOut`). -/
structure DistributedHybridProtocol
    (n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) : Type 1 where
  /-- Local state type of each individual party. -/
  PartyState : Type
  /-- Shared network or channel state type. -/
  NetState : Type
  /-- Independent initial local-state sampler for party `i` at security parameter `κ`. -/
  initParty : ℕ → Fin n → ProbComp PartyState
  /-- Initial shared network-state sampler at security parameter `κ`. -/
  initNet : ℕ → ProbComp NetState
  /-- Party `i`'s input handler, accessing only `(parties i, net)` and its own subroutine port. -/
  onInput : ℕ → Fin n → In →
    StateT (PartyState × NetState) (ProbOracleComp (ownPartySpec SubIn SubOut)) (Option Out)
  /-- Adversary network handler, accessing only `net` with no subroutine party queries. -/
  onNet : ℕ → NetQ → StateT NetState ProbComp NetR
  /-- Local state transformation applied when party `i` is corrupted (defaults to identity). -/
  onCorrupt : ℕ → Fin n → PartyState → PartyState := fun _ _ s => s

namespace DistributedHybridProtocol

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}

/-- Compile `ρ` at `κ` into a hybrid `Machine` importing `partySpec n SubIn SubOut`. -/
@[expose] def toMachine (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) (κ : ℕ) :
    Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR) where
  State := DistributedState n ρ.PartyState ρ.NetState
  init := do
    let parties ← OracleComp.pi (ρ.initParty κ)
    let net ← ρ.initNet κ
    return { parties, net }
  handle
    | .inl (i, x) => fun s => do
        let (out, (ps', ns')) ← liftOwnParty i ((ρ.onInput κ i x).run (s.parties i, s.net))
        return (out, { parties := Function.update s.parties i ps', net := ns' })
    | .inr q => fun s => do
        let (r, ns') ← ProbOracleComp.sample ((ρ.onNet κ q).run s.net)
        return (r, { s with net := ns' })

/-- Compile `ρ` into an unlogged `AdaptiveHybridProtocol` with view `fun _ i s => s.parties i`. -/
@[expose] def toAdaptiveHybrid (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (mem : PartyMemory := .erasing) :
    AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut ρ.PartyState where
  machine := ρ.toMachine
  view _ i s := s.parties i
  onCorrupt κ i s :=
    { s with parties := Function.update s.parties i (ρ.onCorrupt κ i (s.parties i)) }
  memory := mem

/-- Componentwise heterogeneous total-call budget at `κ` (`OracleComp.IsQueryBounded`, charging `1`
per private `ProbComp.unifFin` draw and `1` per subroutine query). -/
structure IsBoundedAt (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (κ : ℕ) (bInitP : Fin n → ℕ) (bInitN bIn bNet : ℕ) : Prop where
  /-- Per-party initialization coin-draw budget. -/
  initParty : ∀ i, OracleComp.IsQueryBounded (ρ.initParty κ i) (bInitP i)
  /-- Shared network initialization coin-draw budget. -/
  initNet : OracleComp.IsQueryBounded (ρ.initNet κ) bInitN
  /-- Per-activation party input total-call budget (private coins plus subroutine queries). -/
  onInput : ∀ i x ps ns, OracleComp.IsQueryBounded ((ρ.onInput κ i x).run (ps, ns)) bIn
  /-- Per-activation network query coin-draw budget. -/
  onNet : ∀ q ns, OracleComp.IsQueryBounded ((ρ.onNet κ q).run ns) bNet

/-- Polynomial total-call budget witness for `ρ`, mirroring `DistributedProtocol.PolyBounded` and
charging `1` per private coin draw and `1` per subroutine query. -/
structure PolyBounded (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (pInitP pInitN pIn pNet : Polynomial ℕ) : Prop where
  /-- Per-party initialization coin-draw budget. -/
  initParty : ∀ κ i, OracleComp.IsQueryBounded (ρ.initParty κ i) (pInitP.eval κ)
  /-- Shared network initialization coin-draw budget. -/
  initNet : ∀ κ, OracleComp.IsQueryBounded (ρ.initNet κ) (pInitN.eval κ)
  /-- Per-activation party input total-call budget (private coins plus subroutine queries). -/
  onInput : ∀ κ i x ps ns,
    OracleComp.IsQueryBounded ((ρ.onInput κ i x).run (ps, ns)) (pIn.eval κ)
  /-- Per-activation network query coin-draw budget. -/
  onNet : ∀ κ q ns, OracleComp.IsQueryBounded ((ρ.onNet κ q).run ns) (pNet.eval κ)

/-- Tight init/step-separated absorbed-environment call budget under `CorruptSync`: pays
`(∑ i, bInitP i) + bInitN` once at initialization and `max (max bIn bNet) 1` per query. -/
@[expose] def distAbsorbBound (qZ : ℕ) (bInitP : Fin n → ℕ) (bInitN bIn bNet : ℕ) : ℕ :=
  (∑ i : Fin n, bInitP i) + bInitN + qZ * max (max bIn bNet) 1

/-- Instrument `ρ` so each party `i` independently records its `initParty` state and
`ProbComp.unifFin` draws in `InitLoggedState.initRecord` via `recordInitCoins`. -/
@[expose] def withInitRecord (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) :
    DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut where
  PartyState := InitLoggedState ρ.PartyState
  NetState := ρ.NetState
  initParty κ i := do
    let (ps, coins) ← recordInitCoins (ρ.initParty κ i)
    return { state := ps, initRecord := { initState := ps, initCoins := coins } }
  initNet κ := ρ.initNet κ
  onInput κ i x := fun (ps, ns) => do
    let (out, (ps', ns')) ← (ρ.onInput κ i x).run (ps.state, ns)
    return (out, ({ ps with state := ps' }, ns'))
  onNet κ q := ρ.onNet κ q
  onCorrupt κ i ps := { ps with state := ρ.onCorrupt κ i ps.state }

/-- `withInitRecord` preserves pointwise heterogeneous total-call budgets with zero overhead. -/
theorem withInitRecord_isBoundedAt {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
    {κ bInitN bIn bNet : ℕ} {bInitP : Fin n → ℕ}
    (h : ρ.IsBoundedAt κ bInitP bInitN bIn bNet) :
    ρ.withInitRecord.IsBoundedAt κ bInitP bInitN bIn bNet where
  initParty i := (isQueryBounded_recordInitCoins (h.initParty i)).bind_pure
  initNet := h.initNet
  onInput i x ps ns := (h.onInput i x ps.state ns).bind_pure
  onNet q ns := h.onNet q ns

/-- `withInitRecord` preserves polynomial total-call budgets with zero overhead. -/
theorem withInitRecord_polyBounded {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
    {pInitP pInitN pIn pNet : Polynomial ℕ}
    (h : ρ.PolyBounded pInitP pInitN pIn pNet) :
    ρ.withInitRecord.PolyBounded pInitP pInitN pIn pNet where
  initParty κ i := (isQueryBounded_recordInitCoins (h.initParty κ i)).bind_pure
  initNet κ := h.initNet κ
  onInput κ i x ps ns := (h.onInput κ i x ps.state ns).bind_pure
  onNet κ q ns := h.onNet κ q ns

/-- Compile `ρ` into an `AdaptiveHybridProtocol` with per-party write-once initialization and
activation histories, composing `withInitRecord` and `AdaptiveHybridProtocol.withWriteOnce` with
`memory := .erasing` so `CorruptionReport.history` is always `none`. Under `.nonErasing`,
corrupting `i` exposes `{ current, initRecord := some _, tape := some (s.tapes i) }`; under
`.erasing`, `initRecord` and `tape` are both `none`. -/
@[expose] def toWriteOnceAdaptiveHybrid
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (mem : PartyMemory := .nonErasing) :
    AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut
      (DistributedWriteOnceView In Out ρ.PartyState) :=
  let base : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut ρ.PartyState :=
    { machine := ρ.withInitRecord.toMachine
      view := fun _ i s => (s.parties i).state
      onCorrupt := (ρ.withInitRecord.toAdaptiveHybrid .erasing).onCorrupt
      memory := .erasing }
  let wo := base.withWriteOnce mem
  { machine := wo.machine
    view := fun κ i s =>
      { current := (s.inner.parties i).state
        initRecord := if mem = .nonErasing then some (s.inner.parties i).initRecord else none
        tape := (wo.view κ i s).tape }
    onCorrupt := wo.onCorrupt
    memory := .erasing }

/-- Global outer `recordSnapshot` history is always `none` for `toWriteOnceAdaptiveHybrid`. -/
@[simp] theorem toWriteOnceAdaptiveHybrid_corruptionReport_history
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (mem : PartyMemory) (κ : ℕ) (i : Fin n)
    (s : AdaptiveRouterState (DistWriteOnceState n In Out ρ.PartyState ρ.NetState)
      (DistributedWriteOnceView In Out ρ.PartyState) n) :
    ((ρ.toWriteOnceAdaptiveHybrid mem).corruptionReport κ i s).history = none := rfl

/-- `current` field of a `toWriteOnceAdaptiveHybrid` corruption report for party `i`. -/
@[simp] theorem toWriteOnceAdaptiveHybrid_corruptionReport_current
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (mem : PartyMemory) (κ : ℕ) (i : Fin n)
    (s : AdaptiveRouterState (DistWriteOnceState n In Out ρ.PartyState ρ.NetState)
      (DistributedWriteOnceView In Out ρ.PartyState) n) :
    ((ρ.toWriteOnceAdaptiveHybrid mem).corruptionReport κ i s).current =
      { current := (s.inner.inner.parties i).state
        initRecord :=
          if mem = .nonErasing then some (s.inner.inner.parties i).initRecord else none
        tape := if mem = .nonErasing then some (s.inner.tapes i) else none } := rfl

/-- `ρ.toWriteOnceAdaptiveHybrid mem` satisfies `ViewStableOnCorrupt` unconditionally for both
`.erasing` and `.nonErasing`, even when `ρ.onCorrupt` mutates `PartyState`. -/
theorem toWriteOnceAdaptiveHybrid_viewStableOnCorrupt
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) (mem : PartyMemory) :
    (ρ.toWriteOnceAdaptiveHybrid mem).ViewStableOnCorrupt :=
  .of_erasing rfl

private theorem toWriteOnce_init_isQueryBounded
    {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut} (mem : PartyMemory)
    {κ bInitN bIn bNet : ℕ} {bInitP : Fin n → ℕ}
    (h : ρ.IsBoundedAt κ bInitP bInitN bIn bNet) :
    OracleComp.IsQueryBounded ((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).init
      ((∑ i : Fin n, bInitP i) + bInitN) := by
  have hw := withInitRecord_isBoundedAt h
  dsimp only [toWriteOnceAdaptiveHybrid, AdaptiveHybridProtocol.withWriteOnce, toMachine]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_pi_sum hw.initParty).bind fun _ => hw.initNet.bind_pure)

private theorem toWriteOnce_handle_isQueryBounded
    {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut} (mem : PartyMemory)
    {κ bInitN bIn bNet : ℕ} {bInitP : Fin n → ℕ}
    (h : ρ.IsBoundedAt κ bInitP bInitN bIn bNet)
    (q : (Fin n × In) ⊕ NetQ) (s : DistWriteOnceState n In Out ρ.PartyState ρ.NetState) :
    OracleComp.IsQueryBounded ((((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).handle q).run s)
      (max bIn bNet) := by
  have hw := withInitRecord_isBoundedAt h
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [toWriteOnceAdaptiveHybrid, AdaptiveHybridProtocol.withWriteOnce, toMachine,
      StateT.run]
  · exact (isQueryBounded_recordOracleCoins
      ((isQueryBounded_liftOwnParty i (hw.onInput i x (s.inner.parties i) s.inner.net)).bind_pure)
      ).bind_pure.mono (le_max_left _ _)
  · exact (Machine.isQueryBounded_sample (hw.onNet q s.inner.net)).bind_pure.bind_pure.mono
      (le_max_right _ _)

/-- Tight heterogeneous total-call budget for `(ρ.toWriteOnceAdaptiveHybrid mem).machine κ`,
reusing `DistributedProtocol.distMachineBound` with zero coin-logging overhead. -/
theorem toWriteOnceAdaptiveHybrid_isBounded
    {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut} (mem : PartyMemory)
    {κ bInitN bIn bNet : ℕ} {bInitP : Fin n → ℕ}
    (h : ρ.IsBoundedAt κ bInitP bInitN bIn bNet) :
    ((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).IsBounded
      (DistributedProtocol.distMachineBound bInitP bInitN bIn bNet) :=
  ⟨(toWriteOnce_init_isQueryBounded mem h).mono (le_max_left _ _),
   fun q s => (toWriteOnce_handle_isQueryBounded mem h q s).mono (le_max_right _ _)⟩

/-- Polynomial total-call budgets propagate to `ρ.toWriteOnceAdaptiveHybrid mem` with the same
polynomial as `DistributedProtocol.toWriteOnceAdaptive_polyBounded`. -/
theorem toWriteOnceAdaptiveHybrid_polyBounded
    {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
    {pInitP pInitN pIn pNet : Polynomial ℕ}
    (h : ρ.PolyBounded pInitP pInitN pIn pNet) (mem : PartyMemory := .nonErasing) :
    (ρ.toWriteOnceAdaptiveHybrid mem).PolyBounded
      (Polynomial.C n * pInitP + pInitN + pIn + pNet) := fun κ =>
  (toWriteOnceAdaptiveHybrid_isBounded mem
    ⟨h.initParty κ, h.initNet κ, h.onInput κ, h.onNet κ⟩).mono (by
      simp only [DistributedProtocol.distMachineBound, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega)

/-- Exact support characterization of `((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).init`. -/
theorem mem_support_toWriteOnce_init_iff
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (mem : PartyMemory) (κ : ℕ) (s : DistWriteOnceState n In Out ρ.PartyState ρ.NetState) :
    s ∈ (ProbComp.eval ((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).init).support ↔
      (∀ i, ((s.inner.parties i).state, (s.inner.parties i).initRecord.initCoins) ∈
          (ProbComp.eval (recordInitCoins (ρ.initParty κ i))).support ∧
        (s.inner.parties i).initRecord.initState = (s.inner.parties i).state) ∧
      s.inner.net ∈ (ProbComp.eval (ρ.initNet κ)).support ∧
      s.tapes = fun _ => [] :=
  let P : DistributedProtocol n In Out Unit Unit :=
    { PartyState := ρ.PartyState, NetState := ρ.NetState, initParty := ρ.initParty
      initNet := ρ.initNet, onInput := fun _ _ _ => pure none, onNet := fun _ _ => pure ()
      onCorrupt := ρ.onCorrupt }
  P.mem_support_toWriteOnceAdaptive_init_iff mem κ s

end DistributedHybridProtocol

/-- `P.toWriteOnceAdaptive mem` satisfies `ViewStableOnCorrupt` unconditionally for both `.erasing`
and `.nonErasing`, even when `P.onCorrupt` mutates `PartyState`. -/
theorem DistributedProtocol.toWriteOnceAdaptive_viewStableOnCorrupt
    {n : ℕ} {In Out NetQ NetR : Type} (P : DistributedProtocol n In Out NetQ NetR)
    (mem : PartyMemory) : (P.toWriteOnceAdaptive mem).ViewStableOnCorrupt :=
  .of_erasing rfl

/-- Tight init/step-separated pointwise total-call budget for
`absorbAdaptiveHybrid mode C₀ (ρ.toWriteOnceAdaptiveHybrid mem) Z`: pays `(∑ i, bInitP i) + bInitN`
once at initialization and `max (max bIn bNet) 1` per environment query. -/
theorem absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut} (mem : PartyMemory)
    {Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)
        (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) View₁))}
    {κ bInitN bIn bNet qZ : ℕ} {bInitP : Fin n → ℕ} {z : List Bool}
    (hρ : ρ.IsBoundedAt κ bInitP bInitN bIn bNet)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded
      (absorbAdaptiveHybrid mode C₀ (ρ.toWriteOnceAdaptiveHybrid mem) Z κ z)
      (DistributedHybridProtocol.distAbsorbBound qZ bInitP bInitN bIn bNet) := by
  let M := absorbAdaptiveMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁)
    mode (C₀ κ) (ρ.toWriteOnceAdaptiveHybrid mem) κ
  have hInit : OracleComp.IsQueryBounded M.init ((∑ i : Fin n, bInitP i) + bInitN) :=
    (DistributedHybridProtocol.toWriteOnce_init_isQueryBounded mem hρ).bind_pure
  have hHandle : ∀ q s,
      OracleComp.IsQueryBounded ((M.handle q).run s) (max (max bIn bNet) 1) := by
    intro q s
    have hlift (qρ') : OracleComp.IsQueryBounded (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ₁)
        (AdvR := AdaptiveNetR SubOut NR₁ View₁)
        ((((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).handle qρ').run s.inner))
        (max bIn bNet) :=
      isQueryBounded_liftSubParty
        (DistributedHybridProtocol.toWriteOnce_handle_isQueryBounded mem hρ qρ' _)
    rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q))
    · dsimp only [M, absorbAdaptiveMachine, StateT.run]
      split_ifs
      · exact .pure _ _
      · exact (hlift (.inl (i, x))).bind_pure.mono (le_max_left _ _)
    · exact .pure _ _
    · dsimp only [M, absorbAdaptiveMachine, StateT.run]
      split_ifs
      · exact (hlift (.inl (i, x))).bind_pure.mono (le_max_left _ _)
      · exact .pure _ _
    · dsimp only [M]
      uc_norm! [absorbAdaptiveMachine_handle_inr_corrupt]
      split_ifs
      · exact .pure _ _
      · exact (OracleComp.IsCostBounded.query _).bind_pure.mono (le_max_right _ _)
    · exact (hlift (.inr q)).bind_pure.mono (le_max_left _ _)
    · exact ((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).mono (le_max_right _ _)
  have hRun := isQueryBounded_runFrom_max hHandle hZ
  rw [max_eq_left (le_max_right (max bIn bNet) 1)] at hRun
  rw [absorbAdaptiveHybrid_apply, Machine.link]
  exact (Machine.isQueryBounded_sample hInit).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hRun s)

/-- Embed a bare party state as an `.erasing` `DistributedWriteOnceView`. -/
@[expose] def DistributedWriteOnceView.ofErasing {In Out PartyState : Type} (s : PartyState) :
    DistributedWriteOnceView In Out PartyState :=
  { current := s, initRecord := none, tape := none }

/-- Strip `initRecord` and `tape` from a `DistributedWriteOnceView`, retaining only `current`. -/
@[expose] def DistributedWriteOnceView.erase {In Out PartyState : Type}
    (v : DistributedWriteOnceView In Out PartyState) :
    DistributedWriteOnceView In Out PartyState :=
  .ofErasing v.current

/-- Map the outer and subroutine view components of an `AdaptiveHybridView` via
`mapCorruptionReport`. -/
@[expose] def AdaptiveHybridView.bimap {Viewρ₁ Viewρ₂ Viewσ₁ Viewσ₂ : Type}
    (fOuter : Viewρ₁ → Viewρ₂) (fSub : Viewσ₁ → Viewσ₂)
    (v : AdaptiveHybridView Viewρ₁ Viewσ₁) : AdaptiveHybridView Viewρ₂ Viewσ₂ :=
  { outer := mapCorruptionReport fOuter v.outer, sub := mapCorruptionReport fSub v.sub }

/-- Router state of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ` at `κ`. -/
abbrev CompWriteOnceRouterState {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR Viewσ : Type}
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) : Type :=
  AdaptiveRouterState
    ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).State
    (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) Viewσ) n

end Cslib.Crypto.Protocols.UC
